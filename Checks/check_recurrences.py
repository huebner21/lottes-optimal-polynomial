"""Verify the recurrences and weight bounds with the Python standard library.

Run python3 -I -B check_recurrences.py with check_lottes.py beside this file.
The exact checks use integer coefficients in increasing powers of t. Decimal
checks use 96 working digits and do not require a PETSc source tree.
"""

from decimal import Decimal as D, localcontext
from math import comb, factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O or -OO so all checks are active.")


def apply_matrix(v):
    """Multiply by the dilation generator M in one reverse pass."""
    result = [0] * len(v)
    suffix = 0
    for i in reversed(range(len(v))):
        result[i] = i * v[i] + (2 * i + 1) * suffix
        suffix += v[i]
    return result


def check_dilation(limit):
    # W_{-1} = -1, W_0 = 1. Each row is padded to the same length.
    prev = [-1] + [0] * limit
    cur = [1] + [0] * limit
    basis = []
    for j in range(limit + 1):
        basis.append(cur)
        column = apply_matrix([0] * j + [1])
        assert column == [2 * i + 1 for i in range(j)] + [j]
        # Compare (1+t) W'_j and the expansion in W_i coefficient by coefficient.
        derivative = [n * cur[n] for n in range(1, limit + 1)] + [0]
        for n in range(limit + 1):
            lhs = derivative[n] + (derivative[n - 1] if n else 0)
            rhs = sum(c * row[n] for c, row in zip(column, basis))
            assert lhs == rhs, (j, n)
        square = apply_matrix(column)
        for i in range(j + 1):
            ratio = j if i == j else j * (j + 1) - i * (i + 1) - 1
            assert square[i] == ratio * column[i], (i, j)
            assert 0 <= square[i] <= j * (j + 1) * column[i], (i, j)
        prev, cur = cur, [2 * a - b for a, b in zip([0] + cur, prev)]


def check_impulses(limit):
    # Independent formula for U_n(t) in the monomial basis.
    second_kind = []
    for n in range(limit):
        coeff = [0] * limit
        for r in range(n // 2 + 1):
            coeff[n - 2 * r] = (-1)**r * comb(n - r, r) * 2**(n - 2 * r)
        second_kind.append(coeff)
        assert sum((-1)**j * x for j, x in enumerate(coeff)) == (-1)**n * (n + 1)

    # In y_j = b_j e_j give b_i d_i a unit impulse at each possible i.
    # Check every terminal degree k >= i, including an impulse on the last step.
    zero = [0] * limit
    for i in range(1, limit + 1):
        prev, cur = zero, zero
        for k in range(1, limit + 1):
            nxt = [2 * a - b for a, b in zip([0] + cur, prev)]
            nxt[0] += int(k == i)
            assert nxt == (second_kind[k - i] if k >= i else zero), (i, k)
            prev, cur = cur, nxt


def check_equality(k, s, b, tol):
    # Direct, unscaled scalar iteration with BA = 1 and zero initial error.
    # Test the unit budget and a nonuniform profile allowing zero perturbations.
    for norms in ([D(1)] * k, [D((7 * i + 3) % 11) / 11 for i in range(1, k + 1)]):
        perturb = [(-1)**(k - i) * size for i, size in enumerate(norms, 1)]
        prev, cur = D(0), perturb[0]
        for j in range(1, k):
            momentum = b[j - 1] / b[j + 1]
            step = 4 * s * b[j] / b[j + 1]
            prev, cur = cur, cur + momentum * (cur - prev) - step * cur + perturb[j]
        bound = sum((k - i + 1) * b[i] * size for i, size in enumerate(norms, 1))
        assert abs(cur - bound) <= tol, (k, cur, bound)


def weight_rows(k, w, order):
    """Yield the truncations of orders 1 through order in O(k) work per row."""
    h = -(1 - w * w).ln()
    v = [D(0)] * k + [D(1)]
    total = [D(0)] * k
    for r in range(1, order + 1):
        v = [-h * x / r for x in apply_matrix(v)]
        row = []
        prefix = D(0)
        for i in range(k):
            total[i] += v[i]
            prefix += (2 * i + 1) * total[i]
            row.append(1 - w * prefix)
        yield row


def check_numerical():
    reference = run_path(str(Path(__file__).with_name("check_lottes.py")))
    atan = reference["inverse_tangent"]
    sine = reference["sine"]
    pi = 16 * atan(D(1) / 5) - 4 * atan(D(1) / 239)
    tol = D("1e-70")
    worst = {28: D(0), 29: D(0)}
    count = 0
    for k in (*range(1, 65), 128, 256):
        theta = pi / (4 * k + 2)
        b = [sine((2 * i + 1) * theta) for i in range(k + 1)]
        w = b[0]
        s = 1 - w * w
        assert abs(b[k] - 1) <= tol
        check_equality(k, s, b, tol)
        exact_row = reference["polynomial"](k, w)
        if k == 1:
            assert abs(exact_row[0] - D(9) / 8) <= tol
        if k == 2:
            assert abs(w * w / s - (1 - 2 / D(5).sqrt())) <= tol
        assert 1 < exact_row[0] and exact_row[-1] < pi / 2
        assert all(x < y for x, y in zip(exact_row, exact_row[1:]))
        assert abs(exact_row[-1] - (2 * k + 1) * w * s**k) <= tol
        count += k
        for r, row in enumerate(weight_rows(k, w, 29), 1):
            # Even truncations give lower bounds, odd ones upper bounds.
            limit = D(1) / factorial(r + 1)
            assert len(row) == len(exact_row) == k
            for j, (beta, approx) in enumerate(zip(exact_row, row), 1):
                signed = (approx - beta) if r % 2 else (beta - approx)
                assert -tol <= signed <= limit + tol, (k, j, r, signed)
                if r in worst:
                    worst[r] = max(worst[r], abs(signed))
    print("Scalar equality passed for two norm profiles at k = 1..64, 128, 256.")
    print(f"Checked {count} weights against the Fourier recurrence at orders 1..29.")
    for r, error in worst.items():
        print(f"Order {r} largest observed absolute difference = {error:.8E}")


if __name__ == "__main__":
    check_dilation(64)
    check_impulses(64)
    print("Exact dilation, matrix square and impulse checks passed through degree 64.")
    with localcontext() as ctx:
        ctx.prec = 96
        check_numerical()

"""Exact coefficient checks of the Zernike identification in Section 3.

Fix k and let s = rho^2.  Write Z_i(s) = R_{2k}^{2i}(rho), in radial
normalization R_n^m(1) = 1.  The unscaled Fourier coefficients of
W_k(s(1+cos(t))-1) are checked by the fourth-kind recurrence in k,
independently of the radial factorial formula.  The descending recurrence
in i is checked after clearing denominators. No sampling or rounding.
"""

from math import comb


def radial(k, i, j):
    """Coefficient of s^j, with zero padding and even Fourier indexing."""
    i = abs(i)
    if k == -1:  # W_{-1} = -1 from W_1 = 2t W_0 - W_{-1}
        return -int(i == 0 and j == 0)
    if not i <= j <= k:
        return 0
    return (-1) ** (k - j) * comb(k + j, k - j) * comb(2 * j, j - i)


def numerator(k, i, j):
    """Coefficient in (2i+1) H_i where H_k=0, H_i defined below."""
    return (k - i) * (k + i + 1) * (radial(k, i + 1, j) - radial(k, i, j))


def check(limit):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    descending = 0
    assert radial(0, 0, 0) == 1
    for k in range(1, limit + 1):
        for i in range(k + 1):
            assert sum(radial(k, i, j) for j in range(k + 1)) == 1
            for j in range(k + 1):
                # Multiply Laurent polynomial by 2(s-1)+s*(z+1/z).
                expected = (
                    2 * (radial(k - 1, i, j - 1) - radial(k - 1, i, j))
                    + radial(k - 1, i - 1, j - 1)
                    + radial(k - 1, i + 1, j - 1)
                    - radial(k - 2, i, j)
                )
                assert radial(k, i, j) == expected, (k, i, j)
                count += 1
            if i == k:
                assert radial(k, k, k) == 1  # Z_k = s^k by support
                continue
            # H_i=(k-i)(k+i+1)(Z_{i+1}-Z_i)/(2i+1).
            # Check s(H_i-H_{i+1})=2(i+1)(1-s)Z_{i+1}.
            for j in range(k + 2):
                lhs = (2 * i + 3) * numerator(k, i, j - 1)
                lhs -= (2 * i + 1) * numerator(k, i + 1, j - 1)
                rhs = 2 * (i + 1) * (2 * i + 1) * (2 * i + 3)
                rhs *= radial(k, i + 1, j) - radial(k, i + 1, j - 1)
                assert lhs == rhs, (k, i, j)
                descending += 1
    print(f"Radial normalization and Fourier identity passed at k = 1..{limit}.")
    print(f"Fourier coefficients checked in the power basis: {count}")
    print(f"Descending recurrence coefficient checks: {descending}")


if __name__ == "__main__":
    check(64)

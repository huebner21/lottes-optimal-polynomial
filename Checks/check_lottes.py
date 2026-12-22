"""Numerical cross-check of the polynomial formula. No PETSc execution.
Pass the unmodified PETSc v3.26.1 file src/ksp/ksp/impls/cheby/betas.c.
Python standard library only. Keep assertions enabled.
"""
from decimal import Decimal as D, localcontext
from hashlib import sha256
from pathlib import Path
from math import comb
import re
import sys


def inverse_tangent(x):
    return sum((-1)**i * x**(2*i+1)/(2*i+1) for i in range(90))


def sine(x):
    value = term = x
    for i in range(1, 45):
        term *= -x*x/(2*i*(2*i+1))
        value += term
    return value


def polynomial(k, w):
    # Coefficients in t=exp(i phi), represented as a symmetric Laurent series
    # q[0] + sum_{j=1}^k q[j]*(t^j + t^-j).
    # At lambda = (1-cos phi)/2 the optimal polynomial equals
    # w*W_k(s*cos phi - w^2); W_1(x) = 1+2x.
    # Start W_-1=-1, W_0=1.
    s = 1-w*w
    a = [-w]+[D(0)]*(k+1)
    b = [w]+[D(0)]*(k+1)
    for _ in range(k):
        a,b = b,[s*(b[abs(j-1)]+b[j+1])-2*w*w*b[j]-a[j] for j in range(k+1)]+[D(0)]
    assert abs(b[0]+2*sum(b[1:])-1)<D('1e-70')
    return [(2*j+1)*b[j]+2*sum(b[j+1:]) for j in range(1,k+1)]


def compare(k, w, betas):
    # Compare against a separate scalar update in ordinary fourth-kind increments.
    s = 1-w*w
    for i in range(65):
        lam = D(i)/64
        d = D(4)*lam/3
        residual = unweighted = D(1)
        for j,beta in enumerate(betas,1):
            residual -= beta*d
            unweighted -= d
            d = ((8*j+4)*lam*unweighted+(2*j-1)*d)/(2*j+3)
        y = 1-2*(w*w+s*lam)
        a,b = -w,w
        for _ in range(k):
            a,b=b,2*y*b-a
        assert abs(b-residual)<D('1e-70')
        assert b*b*(w*w+s*lam)<=w*w+D('1e-70')


def riesz_identity(k):
    # With v = sin(t)^2 compare W_k(1-2v) with Im exp(i(2k+1)t)/sin(t).
    # Both sides have degree at most k in v, so k+1 integer nodes suffice.
    for v in range(k + 1):
        a, b = -1, 1
        for _ in range(k):
            a, b = b, 2 * (1 - 2 * v) * b - a
        rhs = sum((-v)**j * comb(2 * k + 1, 2 * j + 1) * (1 - v)**(k - j)
                  for j in range(k + 1))
        assert b == rhs, (k, v)


def main(path):
    for k in range(1, 65):
        riesz_identity(k)
    print("Riesz substitution identity checked exactly for degrees 1 through 64.")
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == 'f785b7949a42c1630354959d281615a213be209a011054ac5f29b8cdbe435c8a'
    pairs = re.findall(r'betas\[(\d+)\]\s*=\s*([0-9.]+);',data.decode('utf-8'))
    assert len(pairs)==136
    with localcontext() as ctx:
        ctx.prec=96
        pi=16*inverse_tangent(D(1)/5)-4*inverse_tangent(D(1)/239)
        worst = D(0)
        for k in range(1,17):
            w=sine(pi/(4*k+2))
            values=polynomial(k,w)
            compare(k,w,values)
            base=k*(k-1)//2
            for j,beta in enumerate(values):
                n,original=pairs[base+j]
                assert int(n)==j
                worst=max(worst,abs(beta-D(original)))
        print('Table entries checked: 136. Largest absolute difference: %.8g'%worst)
        print('65 sample eigenvalues for each of degrees 1 through 16 passed.')
        assert worst<D('1.16e-14')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    main(sys.argv[1])

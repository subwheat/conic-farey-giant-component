"""Generate the conic family (fibre) of first trace S up to height X.

A *departure* is a fraction a/c with c = a + b, 0 < a < b, gcd(a, b) = 1,
c odd and 5 not dividing abc.  With d = b - a one has c, d odd,
gcd(c, d) = 1, 0 < d < c, and c^2 - 2 d^2 = sigma * S * u^2 with S > 0
squarefree, u > 0.  The pair (S, sigma) is the *first trace*.

Two independent generators are provided:
  * brute(S, X): direct enumeration over (c, u);
  * param(S, X): the parametrisation of Section 2 of the paper,
        C + D sqrt2 = Z0 (q + p sqrt2)^2,  (c, d) = (C, D)/gcd(C, D).
"""
import math
from math import gcd, isqrt
import numpy as np

SQ2 = math.sqrt(2.0)


def sigma_of(S):
    """sigma*S must be 7 mod 8 (c, d, u odd)."""
    if S % 8 == 7:
        return 1
    if S % 8 == 1:
        return -1
    raise ValueError("S must be 1 or 7 mod 8")


def admissible(c, d):
    return (0 < d < c and c % 2 == 1 and d % 2 == 1 and gcd(c, d) == 1
            and (((c - d) // 2) * ((c + d) // 2) * c) % 5 != 0)


def squarefree_part(n):
    n = abs(n)
    s, p = 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e % 2:
            s *= p
        p += 1
    return s * n


def brute(S, X):
    """All departures (c, d, u) of first trace S with c <= X, by (u, d) loops."""
    sig = sigma_of(S)
    out = []
    for u in range(1, isqrt(2 * X * X // S) + 2, 2):
        for d in range(1, X, 2):
            c2 = 2 * d * d + sig * S * u * u
            if c2 <= 0:
                continue
            c = isqrt(c2)
            if c > X:
                break
            if c * c == c2 and admissible(c, d):
                out.append((c, d, u))
    return sorted(set(out))


def base_point(S):
    """Smallest departure Z0 = c0 + d0 sqrt2 of trace S (used as anchor)."""
    X = 50
    while True:
        L = brute(S, X)
        if L:
            return L[0]
        X *= 2


def param(S, X, Z0=None):
    """Departures with c <= X via the parametrisation (numpy, vectorised)."""
    if Z0 is None:
        Z0 = base_point(S)
    c0, d0, u0 = Z0
    Delta = c0 * c0 - 2 * d0 * d0
    # minimum of C0(t) = c0(1+2t^2) + 4 d0 t on the retained sector 0 < D0 < C0
    ts = np.linspace(-1 / SQ2, 1 / SQ2, 400001)[1:-1]
    C0 = c0 * (1 + 2 * ts * ts) + 4 * d0 * ts
    D0 = d0 * (1 + 2 * ts * ts) + 2 * c0 * ts
    keep = (D0 > 0) & (D0 < C0)
    cmin = C0[keep].min() * 0.98
    Qmax = int(math.sqrt(2 * abs(Delta) * X / cmin)) + 2
    res = []
    for q in range(1, Qmax + 1):
        pmax = int(q / SQ2)
        p = np.arange(-pmax, pmax + 1, dtype=np.int64)
        p = p[np.gcd(p, q) == 1]
        qq = np.int64(q)
        A = qq * qq + 2 * p * p
        Bq = 2 * qq * p
        C = c0 * A + 2 * d0 * Bq
        D = d0 * A + c0 * Bq
        m = (C > 0) & (D > 0) & (D < C)
        C, D, p = C[m], D[m], p[m]
        h = np.gcd(C, D)
        c, d = C // h, D // h
        U = qq * qq - 2 * p * p
        m = (c <= X) & (c % 2 == 1) & (d % 2 == 1) & \
            ((((c - d) // 2) * ((c + d) // 2) % 5 != 0) & (c % 5 != 0))
        if m.any():
            u = (u0 * U[m]) // h[m]
            res.append(np.stack([c[m], d[m], u], axis=1))
    arr = np.concatenate(res) if res else np.zeros((0, 3), np.int64)
    # sort by position x = a/c, i.e. by decreasing t = d/c
    order = np.argsort(-(arr[:, 1] / arr[:, 0]), kind="stable")
    return arr[order]


if __name__ == "__main__":
    import sys
    for S in (7, 23, 31, 1, 17, 41):
        X = 3000
        b = brute(S, X)
        p = param(S, X)
        ok = sorted(map(tuple, p.tolist())) == b
        print(f"S={S}: Z0={base_point(S)}  brute={len(b)}  param={len(p)}  identical={ok}")
        assert ok

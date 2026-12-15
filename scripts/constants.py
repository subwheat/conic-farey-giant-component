"""Limit constants of the paper (Sections 2, 5, 6).  Output: data/constants.json"""
import json, math, sys
from math import gcd
import numpy as np
from scipy import integrate, optimize, special
from fibre import base_point, sigma_of

SQ2 = math.sqrt(2)
XI = (1 - 1 / SQ2) / 2
J = {1: math.pi / (4 * SQ2), -1: math.log(1 + SQ2) / (2 * SQ2)}
PSIM = math.log(1 + SQ2)


def primes_of(n):
    n = abs(n); out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def Wstar(S):
    """W* = (6/pi^2) * mean over primitive classes v mod M of w(v),
    w(v) = h = gcd(C, D) if the class is admitted, 0 otherwise; M = 20|Delta|.
    The mean is a product of local means (CRT): h is a product of local
    factors, and the admission conditions (c, d odd; 5 does not divide
    c(c-d)(c+d)) are invariant under multiplying (c, d) by a common unit."""
    c0, d0, u0 = base_point(S)
    Delta = c0 * c0 - 2 * d0 * d0
    M = 20 * abs(Delta)
    mean = 1.0
    for l in primes_of(M):
        k = 0; m = M
        while m % l == 0:
            m //= l; k += 1
        Ml = l ** k
        q = np.arange(Ml, dtype=np.int64)[:, None]
        p = np.arange(Ml, dtype=np.int64)[None, :]
        prim = ~((q % l == 0) & (p % l == 0))
        A = q * q + 2 * p * p
        Bq = 2 * q * p
        C = c0 * A + 2 * d0 * Bq
        D = d0 * A + c0 * Bq
        h = np.gcd(np.gcd(C, D), Ml)          # local part of gcd(C, D, 2|Delta|)
        if l == 5 and abs(Delta) % 5 != 0:
            h = np.ones_like(h)
        c = C // h; d = D // h
        if l == 2:
            adm = (c % 2 == 1) & (d % 2 == 1)
        elif l == 5:
            adm = (c % 5 != 0) & ((c - d) % 5 != 0) & ((c + d) % 5 != 0)
        else:
            adm = np.ones_like(prim)
        w = np.where(adm & prim, h, 0)
        mean *= w.sum() / prim.sum()
    return 6 / math.pi ** 2 * mean, Delta, mean


def F(z, sig):
    """F_sigma(z) = int f(x) int_0^1 [1 - exp(-2 z f(x)/y)] dy dx  (angular form)."""
    if sig > 0:
        g = lambda ph: 1 - special.expn(2, 2 * z * 4 * SQ2 / (math.pi * math.cos(ph)))
        return integrate.quad(g, 0, math.pi / 2, limit=400)[0] * 2 / math.pi
    g = lambda ps: 1 - special.expn(2, 2 * z / (J[-1] * math.sinh(ps)))
    return integrate.quad(g, 0, PSIM, limit=400)[0] / PSIM


def Finv(r, sig):
    return optimize.brentq(lambda z: F(z, sig) - r, 1e-9, 50, xtol=1e-15)


def main():
    out = {}
    # J_sigma: closed forms against quadrature in x
    B = lambda x: math.sqrt(abs(1 - 2 * (1 - 2 * x) ** 2))
    out["J_plus"] = J[1]; out["J_plus_quad"] = integrate.quad(lambda x: 1 / B(x), XI, .5, limit=200)[0]
    out["J_minus"] = J[-1]; out["J_minus_quad"] = integrate.quad(lambda x: 1 / B(x), 0, XI, limit=200)[0]
    fib = {}
    for S in (7, 23, 31, 1, 17, 41):
        W, Delta, mean = Wstar(S)
        sig = sigma_of(S)
        nu = W * J[sig] / (2 * math.sqrt(abs(Delta)))
        fib[S] = dict(sigma=sig, Delta=Delta, Wstar=W, mean_w=mean, nu=nu)
    out["fibres"] = fib
    out["Wstar7_formula"] = 28 / (3 * math.pi ** 2)
    out["nu7_formula"] = math.sqrt(14) / (12 * math.pi)
    for sig, key in ((1, "plus"), (-1, "minus")):
        for r in (0.05, 0.25, 0.5, 0.75, 0.9):
            out[f"Finv_{key}_{int(round(100*r))}"] = Finv(r, sig)
    nu7 = out["nu7_formula"]
    out["lambda25_S7"] = out["Finv_plus_25"] / nu7
    out["lambda50_S7"] = out["Finv_plus_50"] / nu7
    out["lambda25_S7_sqrt2"] = SQ2 * out["lambda25_S7"]
    # Corollary (sqrt 2): H_D(mu) = H_1(mu / sqrt2), checked by direct quadrature
    beta = 4 * math.sqrt(7) / (3 * math.pi ** 2)
    out["beta"] = beta
    H1 = lambda lam: 2 / math.pi * integrate.quad(lambda ph: 1 - special.expn(2, beta * lam / math.cos(ph)), 0, math.pi / 2, limit=400)[0]
    HD = lambda mu: 2 / math.pi * integrate.quad(lambda ph: 1 - special.expn(2, beta * mu / (SQ2 * math.sin(2 * ph))), 0, math.pi / 2, limit=400)[0]
    out["check_H1_equals_F"] = abs(H1(0.3) - F(nu7 * 0.3, 1))
    out["check_HD_vs_H1"] = max(abs(HD(m) - H1(m / SQ2)) for m in (0.05, 0.2, 0.5, 1.0))
    # Corollary (30 degrees): I_r / r
    lam = out["lambda25_S7"]; A = beta * lam
    P = lambda th: 1 - special.expn(2, A / math.cos(th))
    r = 2 / math.pi * integrate.quad(P, 0, math.pi / 2, limit=400)[0]
    Br = 2 / math.pi * integrate.quad(P, 0, math.pi / 6, limit=400)[0]
    out["r_check"] = r; out["B_quarter"] = Br
    out["I_quarter"] = (r + 3 * Br) / 2; out["I_over_r"] = (r + 3 * Br) / (2 * r)
    json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else "../data/constants.json", "w"), indent=1, default=float)
    for k, v in out.items():
        print(k, v)


if __name__ == "__main__":
    main()

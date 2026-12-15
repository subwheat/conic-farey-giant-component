"""Theorem 7.1 (classes at the first fold): exact criterion against enumeration.

For each trace S, departures are enumerated along Pell orbits (multiplication
by 3 + 2 sqrt2) for all odd depths u <= UM; for every pair of labels the set of
observed determinants K <= KM is compared with the set allowed by the
criterion.  Also checks #classes = 2^(1+omega(S)) and K_min <= 5S.
Output: data/classes_check.csv and the S = 7 minima table on stdout.
"""
import sys, csv, collections
from math import gcd, isqrt


def primes(n):
    r = []; p = 2
    while p * p <= n:
        if n % p == 0:
            r.append(p)
        while n % p == 0:
            n //= p
        p += 1
    if n > 1:
        r.append(n)
    return r


def adm(d, c):
    return (0 < d < c and c % 2 == 1 and d % 2 == 1 and gcd(d, c) == 1
            and ((c - d) // 2) * ((c + d) // 2) * c % 5 != 0)


def ok_r(r):
    return all(p % 8 in (1, 7) for p in primes(r))


def criterion(S, X, Y, K):
    """Theorem 7.1: is K realisable between labels X = (e, rho) and Y?"""
    ps = primes(S) if S > 1 else []
    g = 1
    for p, a, b in zip(ps, X[1], Y[1]):
        if a == b:
            g *= p
    f = S // g
    if K % g:
        return False
    N = K // g
    fp = [(p, a) for p, a, b in zip(ps, X[1], Y[1]) if a != b]
    for m in range(1, N + 1, 2):
        if N % m:
            continue
        n0 = N // m
        if (m * m > 2 * n0 * n0) != (X[0] == Y[0]):
            continue
        r = gcd(m, n0)
        if gcd(r, f) != 1 or not ok_r(r):
            continue
        if S % 5 in (1, 4) and (m * n0) % 5:
            continue
        for n in (n0, -n0):
            if all((m - a * n) % p == 0 for p, a in fp):
                return True
    return False


def departures(S, DM, UM):
    eps = 1 if S % 8 == 7 else -1
    ps = primes(S) if S > 1 else []
    deps = collections.defaultdict(list); seen = set()
    for u in range(1, UM + 1, 2):
        D0 = int(8 * (S ** 0.5) * u) + 3
        for d0 in range(1, D0 + 1):
            c2 = 2 * d0 * d0 + eps * S * u * u
            if c2 <= 0:
                continue
            c0 = isqrt(c2)
            if c0 * c0 != c2 or gcd(c0, d0) != 1:
                continue
            for sg in (1, -1):
                c, d = c0, sg * d0
                for _ in range(DM):
                    if adm(d, c) and (d, c) not in seen:
                        seen.add((d, c))
                        lab = ((c * u) % 4, tuple(c * pow(d, -1, p) % p for p in ps))
                        deps[lab].append((d, c, u))
                    c, d = 3 * c + 4 * d, 2 * c + 3 * d
    return deps


def check(S, DM=16, UM=301, KM=60):
    ps = primes(S) if S > 1 else []
    deps = departures(S, DM, UM)
    labs = sorted(deps)
    obs = collections.defaultdict(set); npairs = 0; viol = 0
    for i, X in enumerate(labs):
        for Y in labs[i:]:
            for (d, c, u) in deps[X]:
                for (d2, c2, u2) in deps[Y]:
                    if (d, c) == (d2, c2):
                        continue
                    K = abs(d * c2 - d2 * c) // 2
                    if K <= KM:
                        npairs += 1; obs[(X, Y)].add(K)
                        if not criterion(S, X, Y, K):
                            viol += 1
    allowed = 0; unseen = 0; kmin_max = 0
    for i, X in enumerate(labs):
        for Y in labs[i:]:
            P = {K for K in range(1, KM + 1) if criterion(S, X, Y, K)}
            allowed += len(P); unseen += len(P - obs[(X, Y)])
            # K_min over all K (no cap) by the criterion
            K = 1
            while not criterion(S, X, Y, K):
                K += 1
            kmin_max = max(kmin_max, K)
    return dict(S=S, departures=sum(len(v) for v in deps.values()),
                classes=len(labs), expected_classes=2 ** (1 + len(ps)),
                K_max_tested=KM, pairs=npairs, refused=viol, allowed=allowed,
                allowed_unseen=unseen, max_Kmin=kmin_max, bound_5S=5 * S)


if __name__ == "__main__":
    rows = []
    for S, KM in ((1, 12), (7, 30), (17, 51), (23, 69), (31, 60), (47, 60), (119, 60), (161, 60)):
        R = check(S, KM=KM); rows.append(R); print(R, flush=True)
    with open(sys.argv[1] if len(sys.argv) > 1 else "../data/classes_check.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
    labs = [(1, (3,)), (1, (4,)), (3, (3,)), (3, (4,))]
    print("S = 7 minima of K between labels (e, c/d mod 7):")
    for X in labs:
        print(X, [next(K for K in range(1, 200) if criterion(7, X, Y, K)) for Y in labs])
    print("allowed K <= 30 from (1,3) to (3,4):",
          [K for K in range(1, 31) if criterion(7, (1, (3,)), (3, (4,)), K)])
    # K_min <= 5S for all admissible squarefree S < 400 (criterion only)
    worst = []
    for S in range(1, 400, 2):
        ps = primes(S)
        if any(S % (p * p) == 0 for p in ps) or any(p % 8 not in (1, 7) for p in ps):
            continue
        if S % 8 not in (1, 7):
            continue
        import itertools
        L = [(e, rho) for e in (1, 3) for rho in itertools.product(*[[r for r in range(p) if (r * r - 2) % p == 0] for p in ps])]
        m = max(next(K for K in range(1, 6 * S + 1) if criterion(S, X, Y, K)) for X in L for Y in L)
        worst.append((S, m, m <= 5 * S))
    print("K_min <= 5S for all", len(worst), "traces S < 400:", all(w[2] for w in worst),
          "| equality at", [w[0] for w in worst if w[1] == 5 * w[0]])

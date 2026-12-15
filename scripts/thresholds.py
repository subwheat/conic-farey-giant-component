"""Exact component thresholds of the graph |a c' - a' c| <= K on a fibre.

Pruning (Lemma 8.1 of the paper): if x_i < x_j < x_k and c_j <= min(c_i, c_k)
then both determinants through j are strictly smaller than that of (i, k), so
the edge (i, k) changes neither activity nor components at any threshold.
The surviving pairs are found by scanning outwards from each vertex.
The same pruning is valid for the cost D = c c' |tau^2 - tau'^2| (tau = d/c),
because tau^2 is monotone in x.

Usage: python3 thresholds.py S X1 X2 ... [--r 0.25] [--allpairs]
"""
import sys, math, argparse
import numpy as np
from fibre import param, brute


def visible_pairs(c):
    """Pairs (i, k), i < k, with no intermediate j having c_j <= min(c_i, c_k).
    From each vertex we scan in both directions over strictly higher points,
    up to and including the first point of height <= its own (ties counted
    once)."""
    n = len(c)
    I, J = [], []
    for i in range(n):
        ci = c[i]
        k = i + 1
        while k < n:
            ck = c[k]
            if ck > ci:
                I.append(i); J.append(k)
            else:
                if ck < ci:            # pair with min c_k: found from k leftwards
                    pass
                else:                  # tie: record once, from the left end
                    I.append(i); J.append(k)
                break
            k += 1
        k = i - 1
        while k >= 0:
            ck = c[k]
            if ck > ci:
                I.append(k); J.append(i)
            else:
                break
            k -= 1
    return np.array(I, dtype=np.int64), np.array(J, dtype=np.int64)


class DSU:
    def __init__(self, n):
        self.p = list(range(n)); self.s = [1] * n; self.big = 1
    def find(self, x):
        p = self.p
        while p[x] != x:
            p[x] = p[p[x]]; x = p[x]
        return x
    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return
        if self.s[a] < self.s[b]:
            a, b = b, a
        self.p[b] = a; self.s[a] += self.s[b]
        if self.s[a] > self.big:
            self.big = self.s[a]


def threshold(n, I, J, w, r):
    """Smallest weight K with largest component >= r n (ties enter together).
    Returns K, C(K-), C(K), V(K)."""
    order = np.argsort(w, kind="stable")
    I, J, w = I[order], J[order], w[order]
    dsu = DSU(n)
    act = np.zeros(n, bool)
    target = math.ceil(r * n - 1e-12)
    e = 0; m = len(w)
    while e < m:
        f = e
        before = dsu.big
        while f < m and w[f] == w[e]:
            dsu.union(int(I[f]), int(J[f])); act[I[f]] = True; act[J[f]] = True
            f += 1
        if dsu.big >= target:
            roots = np.array([dsu.find(k) for k in range(n)])
            vals, cnt = np.unique(roots, return_counts=True)
            member = roots == vals[np.argmax(cnt)]
            return w[e], before, dsu.big, int(act.sum()), member
        e = f
    return None


def analyse(S, X, r=0.25, arr=None):
    if arr is None:
        arr = param(S, X)
    c = arr[:, 0]; d = arr[:, 1]
    a = (c - d) // 2
    n = len(c)
    I, J = visible_pairs(c.tolist())
    K1 = np.abs(a[I] * c[J] - a[J] * c[I])
    tau = d / c
    D = 2.0 * K1 * (tau[I] + tau[J])
    Q1 = threshold(n, I, J, K1, r)
    QD = threshold(n, I, J, D, r)
    m1, mD = Q1[4], QD[4]
    phi_small = 8 * d * d < c * c          # angle below 30 degrees
    entries = mD & ~m1; exits = m1 & ~mD
    return dict(common=int((m1 & mD).sum()), kept_frac=float((m1 & mD).sum() / m1.sum()),
                entries=int(entries.sum()), exits=int(exits.sum()),
                wrong_side=int((entries & ~phi_small).sum() + (exits & phi_small).sum()),
                **dict(S=S, X=X, N=n, edges=len(I), Q1=int(Q1[0]), C_before=Q1[1],
                C_at=Q1[2], V_at=Q1[3], QD=float(QD[0]),
                norm1=Q1[0] * math.log(X) / X,
                normN=n * Q1[0] * math.log(X) / X ** 2))


def allpairs_check(S, X, r=0.25):
    """Same thresholds from all pairs (slow; small X only)."""
    arr = np.array(brute(S, X), dtype=np.int64)
    arr = arr[np.argsort(-(arr[:, 1] / arr[:, 0]), kind="stable")]
    c = arr[:, 0]; d = arr[:, 1]; a = (c - d) // 2; n = len(c)
    I, J = np.triu_indices(n, 1)
    K1 = np.abs(a[I] * c[J] - a[J] * c[I])
    tau = d / c
    D = 2.0 * K1 * (tau[I] + tau[J])
    return int(threshold(n, I, J, K1, r)[0]), float(threshold(n, I, J, D, r)[0])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("S", type=int); ap.add_argument("X", type=int, nargs="+")
    ap.add_argument("--r", type=float, default=0.25)
    ap.add_argument("--allpairs", action="store_true")
    ap.add_argument("--csv")
    A = ap.parse_args()
    rows = []
    for X in A.X:
        R = analyse(A.S, X, A.r)
        if A.allpairs:
            q1, qd = allpairs_check(A.S, X, A.r)
            R["allpairs_ok"] = (q1 == R["Q1"] and abs(qd - R["QD"]) < 1e-6)
        rows.append(R)
        print(R, flush=True)
    if A.csv:
        import csv
        with open(A.csv, "w", newline="") as fh:
            wr = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
            wr.writeheader(); wr.writerows(rows)

"""Numerical check of Proposition 4.1 (connectivity without Poisson), fibre 7.

For a 'good' vertex (c >= eta X, x in a fixed compact of I_+), every neighbour
at threshold K satisfies c' <= A K^2 / X, hence is joined to the anchor 1/3.
We report max c' X / K^2 over such edges, whether all such neighbours are
adjacent to 1/3, and V(K) - |component of 1/3|.  All pairs are examined.
"""
import sys, csv
import numpy as np
from fibre import param


def run(X, Ks, cases=((0.5, 0.6), (0.2, 0.65))):
    arr = param(7, X); c = arr[:, 0]; d = arr[:, 1]; a = (c - d) // 2; n = len(c)
    t = d / c
    i13 = int(np.where((c == 3) & (a == 1))[0][0])
    rows = []
    for K in Ks:
        I, J = [], []
        for i in range(n - 1):
            det = np.abs(a[i] * c[i + 1:] - a[i + 1:] * c[i])
            j = np.nonzero(det <= K)[0] + i + 1
            I.extend([i] * len(j)); J.extend(j.tolist())
        I = np.array(I); J = np.array(J)
        hi = np.where(c[I] >= c[J], I, J); lo = np.where(c[I] >= c[J], J, I)
        par = list(range(n))
        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for p, q in zip(I, J):
            par[f(int(p))] = f(int(q))
        act = np.zeros(n, bool); act[I] = True; act[J] = True
        roots = np.array([f(k) for k in range(n)])
        comp13 = int((roots == roots[i13]).sum()); V = int(act.sum())
        for eta, tmax in cases:
            good = (c[hi] >= eta * X) & (t[hi] <= tmax)
            A = float((c[lo][good] * X / K ** 2).max()) if good.any() else 0.0
            k13 = np.abs(a[lo][good] * 3 - c[lo][good])
            linked = bool(np.all((k13 <= K) | (lo[good] == i13)))
            rows.append(dict(X=X, K=K, eta=eta, t_max=tmax, good_edges=int(good.sum()),
                             max_cprime_X_over_K2=round(A, 3), all_linked_to_1_3=linked,
                             V=V, comp_1_3=comp13, V_minus_comp=V - comp13, N=n))
            print(rows[-1], flush=True)
    return rows


if __name__ == "__main__":
    rows = run(30000, [462, 4 * 462, 16 * 462]) + run(100000, [1316, 4 * 1316, 16 * 1316])
    with open(sys.argv[1] if len(sys.argv) > 1 else "../data/connectivity_check.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)

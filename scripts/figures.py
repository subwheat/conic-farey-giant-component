"""Figures of the paper (vector PDF in paper/fig/, data behind each in data/fig_*.csv).

Usage: python3 figures.py            (about two minutes)
"""
import csv, json, math, os, itertools
import numpy as np
from scipy import special, integrate
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from fibre import param, brute
from thresholds import visible_pairs, analyse
from constants import F, Finv
import classes

HERE = os.path.dirname(os.path.abspath(__file__))
FIG = os.path.join(HERE, "..", "paper", "fig")
DATA = os.path.join(HERE, "..", "data")
os.makedirs(FIG, exist_ok=True)
CONST = json.load(open(os.path.join(DATA, "constants.json")))
NU = {int(k): v["nu"] for k, v in CONST["fibres"].items()}
SIG = {int(k): v["sigma"] for k, v in CONST["fibres"].items()}
SQ2 = math.sqrt(2)

plt.rcParams.update({"font.family": "serif", "font.size": 9, "axes.titlesize": 9,
                     "legend.fontsize": 8, "axes.spines.top": False,
                     "axes.spines.right": False, "savefig.bbox": "tight"})
BLUE, ORANGE, GREY, GREEN, RED, PURPLE = "#1f5fa8", "#d9822b", "#8a8a8a", "#2e8b57", "#b03a2e", "#6a4c93"
COL = {7: BLUE, 23: GREEN, 31: PURPLE, 1: ORANGE, 17: RED, 41: "#8c6d1f"}


def write_csv(name, header, rows):
    with open(os.path.join(DATA, name), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(header); w.writerows(rows)


def save(fig, name):
    fig.savefig(os.path.join(FIG, name)); plt.close(fig)


def B(x):
    return np.sqrt(np.abs(1 - 2 * (1 - 2 * x) ** 2))


# ---------------------------------------------------------------- figure 1
def fig_fibre():
    """(a) the graph at the threshold K_{1/4}, S = 7, X = 3000; (b) positions x."""
    S, X = 7, 3000
    arr = param(S, X); c, d = arr[:, 0], arr[:, 1]; a = (c - d) // 2
    n = len(c); x = a / c; y = c / X
    K = analyse(S, X)["Q1"]
    I, J = np.triu_indices(n, 1)
    k1 = np.abs(a[I] * c[J] - a[J] * c[I])
    m = k1 <= K; I, J = I[m], J[m]
    p = list(range(n))
    def find(u):
        while p[u] != u:
            p[u] = p[p[u]]; u = p[u]
        return u
    for i, j in zip(I, J):
        p[find(i)] = find(j)
    roots = np.array([find(i) for i in range(n)])
    vals, cnt = np.unique(roots, return_counts=True)
    big = roots == vals[np.argmax(cnt)]
    deg = np.bincount(np.concatenate([I, J]), minlength=n)

    X2 = 10 ** 6
    arr2 = param(S, X2); x2 = ((arr2[:, 0] - arr2[:, 1]) // 2) / arr2[:, 0]
    lo = (1 - 1 / SQ2) / 2
    fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.7), gridspec_kw=dict(width_ratios=[1.5, 1]))
    for i, j in zip(I, J):
        inb = big[i] and big[j]
        ax[0].plot([x[i], x[j]], [y[i], y[j]], color=BLUE if inb else GREY,
                   lw=0.5 if inb else 0.4, alpha=0.7 if inb else 0.5, zorder=1)
    iso = deg == 0
    ax[0].scatter(x[iso], y[iso], s=5, facecolor="white", edgecolor=GREY, lw=0.5, zorder=2, label="isolated")
    oth = ~iso & ~big
    ax[0].scatter(x[oth], y[oth], s=5, color=GREY, zorder=2, label="other components")
    ax[0].scatter(x[big], y[big], s=6, color=BLUE, zorder=3, label="largest component")
    ax[0].set_xlabel(r"$x=a/c$"); ax[0].set_ylabel(r"$y=c/X$")
    ax[0].set_title(rf"(a) $S=7$, $X=3000$, $K=K_{{1/4}}={K}$ ({big.sum()} of {n} departures)")
    ax[0].legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="none", markerscale=1.5)
    ax[0].set_xlim(lo - 0.005, 0.505)
    h, e = np.histogram(x2, bins=60, range=(lo, 0.5), density=True)
    ax[1].bar(e[:-1], h, width=np.diff(e), align="edge", color=BLUE, alpha=0.35, lw=0,
              label=rf"$X=10^6$, $N={len(x2)}$")
    xs = np.linspace(lo + 1e-6, 0.5, 600)
    ax[1].plot(xs, 1 / (CONST["J_plus"] * B(xs)), color=BLUE, lw=1.2, label=r"$f_+(x)=1/(J_+B(x))$")
    ax[1].set_ylim(0, 12); ax[1].set_xlabel(r"$x$"); ax[1].set_ylabel("density")
    ax[1].set_title("(b) positions of the departures")
    ax[1].legend(frameon=False, loc="upper center")
    save(fig, "fig_fibre.pdf")
    write_csv("fig_fibre.csv", ["x", "y", "degree", "largest"],
              [(f"{x[i]:.8f}", f"{y[i]:.6f}", int(deg[i]), int(big[i])) for i in range(n)])


# ---------------------------------------------------------------- figure 2
def sweep(S, X):
    """C(K)/N and V(K)/N along the whole sweep (pruned pairs: Lemma 8.1)."""
    arr = param(S, X); c = arr[:, 0]; d = arr[:, 1]; a = (c - d) // 2; n = len(c)
    I, J = visible_pairs(c.tolist())
    w = np.abs(a[I] * c[J] - a[J] * c[I])
    o = np.argsort(w, kind="stable"); I, J, w = I[o], J[o], w[o]
    p = np.arange(n); s = np.ones(n, np.int64); act = np.zeros(n, bool)
    big = 1; nact = 0; out = []
    def find(u):
        while p[u] != u:
            p[u] = p[p[u]]; u = p[u]
        return u
    e = 0; m = len(w); L = math.log(X)
    while e < m:
        f = e
        while f < m and w[f] == w[e]:
            i, j = int(I[f]), int(J[f])
            for v in (i, j):
                if not act[v]:
                    act[v] = True; nact += 1
            ri, rj = find(i), find(j)
            if ri != rj:
                if s[ri] < s[rj]:
                    ri, rj = rj, ri
                p[rj] = ri; s[ri] += s[rj]; big = max(big, s[ri])
            f += 1
        out.append((NU[S] * w[e] * L / X, big / n, nact / n))
        e = f
        if big == n:
            break
    out = np.array(out)
    keep = np.unique(np.searchsorted(out[:, 0], np.geomspace(out[0, 0], out[-1, 0], 400)).clip(0, len(out) - 1))
    return out[keep]


def fig_sweep():
    fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.6), sharey=True)
    rows = []
    for k, (S, title) in enumerate([(7, r"(a) $S=7$ ($\sigma=+$)"), (1, r"(b) $S=1$ ($\sigma=-$)")]):
        sig = SIG[S]
        zmax = 0.12 if sig > 0 else 0.05
        zs = np.linspace(1e-4, zmax, 200)
        ax[k].plot(zs, [F(z, sig) for z in zs], color="black", lw=1.3,
                   label=rf"limit $F_{{{'+' if sig > 0 else '-'}}}(z)$")
        for X, ls, al in [(10 ** 4, ":", 0.6), (10 ** 5, "--", 0.8), (10 ** 6, "-", 1.0)]:
            sw = sweep(S, X)
            col = COL[S]
            ax[k].plot(sw[:, 0], sw[:, 1], color=col, ls=ls, lw=1.6 if X == 10 ** 6 else 1.0, alpha=al,
                       label=rf"$C/N$, $X=10^{{{int(math.log10(X))}}}$")
            if X == 10 ** 6:
                ax[k].plot(sw[:, 0], sw[:, 2], color=GREY, ls="-.", lw=0.9, label=r"$V/N$, $X=10^6$")
            rows += [(S, X, f"{z:.6g}", f"{cc:.6f}", f"{v:.6f}") for z, cc, v in sw]
        z4 = Finv(0.25, sig)
        ax[k].axhline(0.25, color=GREY, lw=0.5, ls=":")
        ax[k].axvline(z4, color=GREY, lw=0.5, ls=":")
        ax[k].set_xlim(0, zmax); ax[k].set_ylim(0, 1)
        ax[k].set_xlabel(r"$z=\nu_S\,K\log X/X$"); ax[k].set_title(title)
        ax[k].legend(frameon=False, loc="lower right")
    ax[0].set_ylabel("proportion of departures")
    save(fig, "fig_sweep.pdf")
    write_csv("fig_sweep.csv", ["S", "X", "z", "C_over_N", "V_over_N"], rows)


# ---------------------------------------------------------------- figure 3
def degrees_allpairs(S, X, K):
    arr = param(S, X); c = arr[:, 0]; d = arr[:, 1]; a = (c - d) // 2; n = len(c)
    deg = np.zeros(n, np.int64)
    for i0 in range(0, n, 500):
        ai, ci = a[i0:i0 + 500, None], c[i0:i0 + 500, None]
        M = np.abs(ai * c[None, :] - a[None, :] * ci) <= K
        deg[i0:i0 + 500] = M.sum(1) - 1          # remove the diagonal
    return deg


def poisson_mix(lam, beta, kmax):
    """P(deg = k) for the mixed Poisson law beta*lam/(y cos phi), y, 2phi/pi uniform."""
    def pk(k):
        g = lambda y, ph: math.exp(-(t := beta * lam / (y * math.cos(ph)))) * t ** k / math.factorial(k)
        return integrate.dblquad(g, 0, math.pi / 2, 0, 1, epsabs=1e-10)[0] * 2 / math.pi
    return np.array([pk(k) for k in range(kmax + 1)])


def fig_degree():
    S, X = 7, 10 ** 5
    beta = CONST["beta"]["7"] if isinstance(CONST["beta"], dict) else CONST["beta"]
    fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.5), sharey=True)
    rows = []
    for k, lam in enumerate([CONST["lambda25_S7"], CONST["lambda50_S7"]]):
        K = int(lam * X / math.log(X))
        deg = degrees_allpairs(S, X, K)
        kmax = 8
        emp = np.array([(deg == j).mean() for j in range(kmax)] + [(deg >= kmax).mean()])
        th = poisson_mix(K * math.log(X) / X, beta, kmax - 1)
        th = np.append(th, 1 - th.sum())
        js = np.arange(kmax + 1)
        ax[k].bar(js, emp, width=0.7, color=BLUE, alpha=0.4, label=rf"$X=10^5$, $K={K}$")
        ax[k].plot(js, th, "o", color="black", ms=3.5, label="mixed Poisson limit")
        ax[k].set_xticks(js); ax[k].set_xticklabels([str(j) for j in js[:-1]] + [rf"$\geq${kmax}"])
        ax[k].set_xlabel("degree in $G_K$")
        ax[k].set_title(rf"({'ab'[k]}) $S=7$, $\lambda=\lambda_{{{['1/4', '1/2'][k]}}}$")
        ax[k].legend(frameon=False)
        rows += [(lam, K, j, f"{emp[j]:.6f}", f"{th[j]:.6f}") for j in js]
    ax[0].set_ylabel("proportion")
    save(fig, "fig_degree.pdf")
    write_csv("fig_degree.csv", ["lambda", "K", "degree", "empirical", "limit"], rows)


# ---------------------------------------------------------------- figure 4
ATLAS_S7 = {10 ** 7: 84731, 3 * 10 ** 7: 234255}   # C++ runs of the atlas (Table 2, starred)


def fig_rate():
    Xs = [3 * 10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6, 3 * 10 ** 6]
    rows = []
    for S in (7, 23, 31, 1, 17, 41):
        for X in Xs:
            fn = os.path.join(DATA, f"thresholds_S{S}.csv")
            got = None
            for r in csv.DictReader(open(fn)):
                if int(r["X"]) == X:
                    got = int(r["Q1"])
            if got is None:
                got = analyse(S, X)["Q1"]
            rows.append((S, X, got, 0))
    rows += [(7, X, K, 1) for X, K in ATLAS_S7.items()]
    fig, ax = plt.subplots(figsize=(5.0, 3.0))
    for S in (7, 23, 31, 1, 17, 41):
        lam = Finv(0.25, SIG[S]) / NU[S]
        R = [(X, K * math.log(X) / X / lam, at) for s, X, K, at in rows if s == S]
        R.sort()
        xs = [math.log10(X) for X, _, _ in R]; ys = [v for _, v, _ in R]
        ax.plot(xs, ys, "-", color=COL[S], lw=0.9,
                label=rf"$S={S}$ ($\sigma={'+' if SIG[S] > 0 else '-'}$)")
        for (X, v, at), xv in zip(R, xs):
            ax.plot(xv, v, "o", ms=3.5, color=COL[S], mfc="white" if at else COL[S])
    ax.axhline(1, color="black", lw=0.8, ls="--")
    ax.text(4.45, 1.03, "limit (Theorem 4.3)", fontsize=8)
    ax.set_xlabel(r"$\log_{10}X$"); ax.set_ylabel(r"$K_{1/4}(X)\log X\,/\,(\lambda_{1/4}X)$")
    ax.set_ylim(0.9, 3.45)
    ax.legend(frameon=False, ncol=3, loc="upper center", bbox_to_anchor=(0.5, -0.22))
    save(fig, "fig_rate.pdf")
    write_csv("fig_rate.csv", ["S", "X", "K_quarter", "from_atlas"], rows)


# ---------------------------------------------------------------- figure 5
def fig_classes():
    worst = []
    for S in range(1, 400, 2):
        ps = classes.primes(S)
        if any(S % (p * p) == 0 for p in ps) or any(p % 8 not in (1, 7) for p in ps) or S % 8 not in (1, 7):
            continue
        L = [(e, rho) for e in (1, 3) for rho in itertools.product(
            *[[r for r in range(p) if (r * r - 2) % p == 0] for p in ps])]
        m = max(next(K for K in range(1, 6 * S + 1) if classes.criterion(S, X, Y, K)) for X in L for Y in L)
        worst.append((S, m, len(L)))
    fig, ax = plt.subplots(figsize=(4.6, 2.6))
    for nc, mk, lab in [(2, "s", r"2 classes ($S=1$)"), (4, "o", "4 classes"),
                        (8, "^", "8 classes"), (16, "D", "16 classes")]:
        P = [(S, m / S) for S, m, l in worst if l == nc]
        if P:
            ax.plot(*zip(*P), mk, ms=4, color=BLUE, mfc="white" if nc == 4 else BLUE, ls="", label=lab)
    ax.axhline(5, color=RED, lw=0.8, ls="--"); ax.text(300, 5.12, r"$K_{\min}=5S$", color=RED, fontsize=8)
    ax.set_xlabel("first trace $S$"); ax.set_ylabel(r"$\max K_{\min}\,/\,S$")
    ax.set_ylim(0, 5.8); ax.legend(frameon=False, loc="lower right")
    save(fig, "fig_classes.pdf")
    write_csv("fig_classes.csv", ["S", "max_Kmin", "classes"], worst)


if __name__ == "__main__":
    for f in (fig_fibre, fig_sweep, fig_degree, fig_rate, fig_classes):
        print(f.__name__, flush=True); f()

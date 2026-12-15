"""Write paper/gen/*.tex from data/*.csv and data/constants.json."""
import csv, json, math, os
D = os.path.join(os.path.dirname(__file__), "..", "data")
G = os.path.join(os.path.dirname(__file__), "..", "paper", "gen")
os.makedirs(G, exist_ok=True)


def num(x, k=0):
    s = f"{x:,.{k}f}".replace(",", "\\,")
    return s


C = json.load(open(os.path.join(D, "constants.json")))
with open(os.path.join(G, "numbers.tex"), "w") as f:
    m = {
        "Jplus": f"{C['J_plus']:.10f}", "Jminus": f"{C['J_minus']:.10f}",
        "Wseven": f"{C['Wstar7_formula']:.10f}", "nuseven": f"{C['nu7_formula']:.10f}",
        "Finvplus": f"{C['Finv_plus_25']:.8f}", "Finvminus": f"{C['Finv_minus_25']:.8f}",
        "Finvplushalf": f"{C['Finv_plus_50']:.8f}",
        "lambdaq": f"{C['lambda25_S7']:.8f}", "lambdah": f"{C['lambda50_S7']:.8f}",
        "lambdaqD": f"{C['lambda25_S7_sqrt2']:.8f}", "betaseven": f"{C['beta']:.8f}",
        "Bquarter": f"{C['B_quarter']:.8f}", "Iquarter": f"{C['I_quarter']:.6f}",
        "Ioverr": f"{100*C['I_over_r']:.4f}", "checkHD": f"{C['check_HD_vs_H1']:.0e}",
    }
    for k, v in m.items():
        f.write(f"\\newcommand{{\\{k}}}{{{v}}}\n")

# Table: thresholds of fibre 7
rows = list(csv.DictReader(open(os.path.join(D, "thresholds_S7.csv"))))
lam = C["lambda25_S7"]; Fp = C["Finv_plus_25"]
with open(os.path.join(G, "tab_thresholds.tex"), "w") as f:
    for r in rows:
        X = int(r["X"]); N = int(r["N"]); Q1 = int(r["Q1"]); QD = float(r["QD"])
        L = math.log(X)
        f.write(f"{num(X)} & {num(N)} & {num(Q1)} & {num(int(r['C_before']))} & {num(int(r['C_at']))} & "
                f"{num(int(r['V_at']))} & {Q1*L/X:.4f} & {num(QD, 2)} & {QD/Q1:.3f}\\\\\n")
    # rows computed with the atlas C++ code (not re-run in this bundle)
    for X, N, Q1, Cb, Ca, V in ((10**7, 992528, 84731, 248131, 248133, 248137),
                                (3 * 10**7, 2977531, 234255, 744363, 744384, 744388)):
        L = math.log(X)
        f.write(f"{num(X)}$^\\ast$ & {num(N)} & {num(Q1)} & {num(Cb)} & {num(Ca)} & {num(V)} & "
                f"{Q1*L/X:.4f} & -- & --\\\\\n")
    f.write("\\midrule\n")
    f.write(f"limit & $\\sim\\nu_7X$ & & & & & {lam:.4f} & & {math.sqrt(2):.3f}\\\\\n")

# Table: six fibres at X = 3e6
with open(os.path.join(G, "tab_fibres.tex"), "w") as f:
    for S in (7, 23, 31, 1, 17, 41):
        r = list(csv.DictReader(open(os.path.join(D, f"thresholds_S{S}.csv"))))[-1]
        fb = C["fibres"][str(S)]
        sig = "+" if fb["sigma"] > 0 else "-"
        lim = C["Finv_plus_25"] if fb["sigma"] > 0 else C["Finv_minus_25"]
        X = int(r["X"]); N = int(r["N"])
        f.write(f"{S} & ${sig}$ & {fb['Delta']} & {fb['Wstar']:.5f} & {fb['nu']:.5f} & {N/X:.5f} & "
                f"{num(N)} & {num(int(r['Q1']))} & {float(r['normN']):.6f} & {lim:.6f}\\\\\n")

# Table: classes check
with open(os.path.join(G, "tab_classes.tex"), "w") as f:
    for r in csv.DictReader(open(os.path.join(D, "classes_check.csv"))):
        f.write(f"{r['S']} & {r['departures']} & {r['classes']} & {r['K_max_tested']} & {r['pairs']} & "
                f"{r['refused']} & {r['allowed']} & {r['allowed_unseen']} & {r['max_Kmin']} & {r['bound_5S']}\\\\\n")

# Table: connectivity check
with open(os.path.join(G, "tab_connect.tex"), "w") as f:
    for r in csv.DictReader(open(os.path.join(D, "connectivity_check.csv"))):
        f.write(f"{num(int(r['X']))} & {num(int(r['K']))} & {r['eta']} & {r['t_max']} & {r['good_edges']} & "
                f"{float(r['max_cprime_X_over_K2']):.1f} & {'yes' if r['all_linked_to_1_3']=='True' else 'no'} & "
                f"{num(int(r['V']))} & {r['V_minus_comp']}\\\\\n")
for name in ("tab_thresholds", "tab_fibres", "tab_classes", "tab_connect"):
    with open(os.path.join(G, name + ".tex"), "a") as f:
        f.write("\\bottomrule\n")
print("ok")

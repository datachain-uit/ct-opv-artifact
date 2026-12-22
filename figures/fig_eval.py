# Fig. 7 of the paper (experimental results). Petrol = our scheme, grey = direct verification (dark: our format, light: production).
# Every number is read from the CSV files in data/ at run time.
# Run: python3 figures/fig_eval.py [data_dir] [out.pdf]
import csv, sys, os, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__))
R = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "data")
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "fig_eval.pdf")
SYS = "our scheme"
CAP = 2 ** 24; RES = 8192; PAIR = 200804 + 21000  # st.pairing.prague: the EIP-7623 floor does not bind (floor-fix report, section 5)
rd = lambda f: list(csv.DictReader(open(f"{R}/{f}")))
NAVY, ORANGE, AMBER, GREY, INK, MUTE = "#09637E", "#5F6670", "#9AA0A8", "#6E6E6E", "#2B2B2B", "#6E6E6E"
TXT = lambda col: "#6E7379" if col == AMBER else col   # darker text for the light grey series
plt.rcParams.update({"font.family": "sans-serif", "font.sans-serif": ["Liberation Sans", "Arial", "DejaVu Sans"],
                     "mathtext.fontset": "custom", "mathtext.rm": "sans", "mathtext.it": "sans:italic", "mathtext.default": "regular",
                     "font.size": 7.5, "axes.titlesize": 8.5, "axes.titleweight": "bold", "axes.titlelocation": "left",
                     "axes.linewidth": 0.8, "axes.edgecolor": INK, "axes.labelcolor": INK,
                     "xtick.major.width": 0.8, "ytick.major.width": 0.8, "xtick.color": INK, "ytick.color": INK,
                     "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42})
fig, ax = plt.subplots(2, 2, figsize=(516 / 72, 5.3))
sets = [("Ss", 6), ("Ms", 12), ("Ls", 16), ("XLs", 20)]
XT = ([6, 12, 16, 20], [r"$2^{6}$", r"$2^{12}$", r"$2^{16}$", r"$2^{20}$"])
# (b) accepting one proof
A = []
for s, lg in sets:
    m = rd(f"20261222-e22e-{s}-meta.csv")[0]; tx = rd(f"20261222-e22e-{s}.csv")
    post = int(next(r for r in tx if r["tx"] == "post")["tx_7976"])
    settle = int(next(r for r in tx if r["tx"] == "settle" and r["detail"] == "no demands")["tx_7976"])
    A.append((lg, int(m["floor_7623"]), int(m["floor_7976"]), post + settle + int(m["blobs"]) * RES + 21000 * ((int(m["blobs"]) - 1) // 6)))  # EIP-7594: 6 blobs per transaction
e17 = [r for r in rd("20261220-e17-all.csv") if r["status"] == "ok" and r["set"] == "J100"]
P = []
for lg in (12, 16, 20):
    best = min((r for r in e17 if int(r["logn"]) == lg), key=lambda r: int(r["proof_bytes"]))
    P.append((lg, int(best["eip7623_floor"]), int(best["eip7976_floor"])))
a = ax[0, 1]
def line(xs, ys, mk, col, ls, lab, fill=True, lw=1.1, dy=1.0, va="center"):
    a.plot(xs, ys, mk + ls, color=col, mfc=col if fill else "white", ms=3.6, lw=lw)
    a.text(xs[-1] + 0.6, ys[-1] * dy, lab, color=TXT(col), va=va, fontsize=7)
X = [x[0] for x in A]
line(X, [x[2] for x in A], "s", ORANGE, "-", "direct, our format, EIP-7976", dy=1.0)
line(X, [x[1] for x in A], "s", ORANGE, "--", "direct, our format, EIP-7623", fill=False, dy=1.0)
line([x[0] for x in P], [x[2] for x in P], "D", AMBER, "-", "direct, production, EIP-7976", dy=1.0)
line([x[0] for x in P], [x[1] for x in P], "D", AMBER, "--", "direct, production, EIP-7623", fill=False, dy=1.0)
a.hlines(PAIR, 5, 21, color=INK, lw=0.8, ls="-.")
a.text(21.3, PAIR * 0.93, "pairing wrap", color=INK, va="top", fontsize=7)
line(X, [x[3] for x in A], "o", NAVY, "-", f"{SYS}, accept", lw=1.8, dy=1.05, va="bottom")
a.hlines(CAP, 5, 21, color=INK, lw=0.7, ls=":"); a.text(21.3, CAP, "per-transaction cap", va="center", fontsize=7, color=INK)
a.set_yscale("log"); a.set_ylim(8e4, 1.2e8); a.set_xlim(5, 30); a.set_xticks(*XT)
a.spines["bottom"].set_bounds(5, 21)
a.set_xlabel("trace rows"); a.set_ylabel("gas"); a.set_title("(b) Accepting one proof")
# (d) one objection, by check kind
order = ["PUB", "TTR", "TCO", "TOOD", "T", "FIN", "QI", "AIR", "TPATH", "CPATH", "DEEP", "PATH", "FOLD"]
def worst(rows):
    g = {}
    for r in rows:
        if r["tx"] == "reveal" and r["ok"] == "1":
            g[r["gate"]] = max(g.get(r["gate"], 0), int(r["tx_7976"]))
    return g
g2, g8 = worst(rd("20261222-e22e-XLs.csv")), worst(rd("20261222-e24e-Lw.csv"))
b = ax[1, 1]; xs = range(len(order)); w = 0.4
b.bar([x - w / 2 for x in xs], [g2.get(k, 0) / 1e3 for k in order], w, color=NAVY, label=r"2 columns, $2^{20}$ rows")
b.bar([x + w / 2 for x in xs], [g8.get(k, 0) / 1e3 for k in order], w, color="white", edgecolor=NAVY, hatch="////", lw=0.6,
      label=r"8 columns, $2^{16}$ rows")
b.set_xticks(list(xs)); b.set_xticklabels(order, rotation=60, fontsize=6.5)
b.set_ylabel("gas (thousands), EIP-7976"); b.set_title("(d) One objection, by kind of check")
sec = b.secondary_yaxis("right", functions=(lambda v: v * 1e3 / CAP * 100, lambda p: p * CAP / 100 / 1e3))
sec.set_ylabel("% of the cap"); b.spines["right"].set_visible(True)
b.legend(frameon=False, fontsize=7, loc="upper left")
# (c) sizes
c = ax[1, 0]
def cl(xs, ys, mk, col, lab, lw=1.1, dy=1.0):
    c.plot(xs, ys, mk + "-", color=col, ms=3.6, lw=lw); c.text(xs[-1] + 0.6, ys[-1] * dy, lab, color=TXT(col), va="center", fontsize=7)
meta = {s: rd(f"20261222-e22e-{s}-meta.csv")[0] for s, _ in sets}
cl([lg for _, lg in sets], [int(meta[s]["body_bytes"]) / 1e3 for s, _ in sets], "o", NAVY, "CT-STARK body", lw=1.8, dy=1.04)
cl([lg for _, lg in sets], [int(meta[s]["proof_bytes"]) / 1e3 for s, _ in sets], "s", ORANGE, "proof,\nour format", dy=0.95)
cl([lg for lg, _, _ in P], [min(int(r["proof_bytes"]) for r in e17 if int(r["logn"]) == lg) / 1e3 for lg, _, _ in P], "D", AMBER,
   "proof,\nproduction")
for k in (1, 6): c.hlines(k * 126976 / 1e3, 5, 21, color=GREY, lw=0.6, ls=":")
c.text(9.3, 126976 / 1e3 + 14, "1 blob", fontsize=7, color=GREY, va="bottom"); c.text(21.3, 6 * 126976 / 1e3, "6 blobs", fontsize=7, color=GREY, va="center")
c.set_xlim(5, 25.5); c.set_xticks(*XT); c.spines["bottom"].set_bounds(5, 21)
c.set_xlabel("trace rows"); c.set_ylabel("kB"); c.set_title("(c) Size of what is published")
# (a) cheating provers caught
names = [("i_bad_step", "wrong step"), ("ii_bad_step_lowdeg", "wrong step,\nlow-deg. quotient"), ("iii_wrong_output", "wrong output"),
         ("iv_ood_lie", "false values at z"), ("v_deep_mismatch", "DEEP mismatch"), ("fri_B", "FRI layer far\nfrom code"),
         ("fri_A", "one corrupted\nFRI leaf")]
src = [("Ss", "20261222-e22b-Ss-classes.csv"), ("Ms", "20261222-e22b-Ms-classes.csv"), ("Ls", "20261222-e22b-Ls-classes.csv"),
       ("XLs", "20261222-e23b-XLs-classes.csv")]
d = ax[0, 0]
for j, (s, f) in enumerate(src):
    cls = {r["class"]: r for r in rd(f)}
    for i, (k, _) in enumerate(names):
        r = cls[k]; n, ref = int(r["n"]), int(r["refuted"])
        full = ref == n
        d.scatter(j, i, s=300, color=NAVY if full else "white", edgecolor=NAVY if full else ORANGE, lw=1.0, zorder=3)
        d.text(j, i, f"{ref}/{n}", ha="center", va="center", fontsize=6, color="white" if full else ORANGE, zorder=4)
d.set_xticks(range(len(src))); d.set_xticklabels([s for s, _ in src]); d.set_yticks(range(len(names)))
d.set_yticklabels([n for _, n in names], fontsize=6.8)
d.set_xlim(-0.6, 3.6); d.set_ylim(len(names) - 0.4, -0.6); d.set_xlabel("proof size set")
d.set_title("(a) Cheating proofs refuted on chain"); d.tick_params(length=0)
for s in ("left", "bottom"): d.spines[s].set_visible(False)
fig.tight_layout(pad=0.4, h_pad=1.2, w_pad=1.4)
fig.savefig(OUT); print("ok", OUT)

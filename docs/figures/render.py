"""Regenerate the report figures from the archived inputs, using Matplotlib's Agg backend."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
from string import ascii_uppercase

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

ROOT = Path(__file__).resolve().parents[2]
BLACK, SURFACE, LINE, GRAY, WHITE = "#000000", "#0D0D0D", "#303030", "#808080", "#FFFFFF"
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 12, "text.color": WHITE,
    "figure.facecolor": BLACK, "axes.facecolor": BLACK, "axes.edgecolor": LINE,
    "axes.labelcolor": WHITE, "xtick.color": WHITE, "ytick.color": WHITE,
    "savefig.facecolor": BLACK,
})


def read(path):
    return json.loads((ROOT / path).read_text())


def figure(height, title, subtitle):
    fig = plt.figure(figsize=(8.4, height))
    fig.text(.055, 1 - .26/height, title, va="top", fontsize=20, weight="bold")
    fig.text(.055, 1 - .72/height, subtitle, va="top", fontsize=11.5)
    return fig


def packed():
    correct = read("examples/qkv-correct.json")["right"]
    faulty = read("examples/qkv-missing-three.json")["right"]
    width = correct["shape"][1] * correct["shape"][3]
    start = correct["offset"]
    fig = figure(3.75, "Two tokens in one allocation", "K starts at element 128. The token stride determines which block is read next.")
    ax = fig.add_axes([.055, .08, .89, .60])
    ax.set(xlim=(-4, 6*width+4), ylim=(-1.65, 1.7))
    ax.axis("off")
    for token in range(2):
        left = token*3*width
        ax.text(left+1.5*width, 1.48, f"Token {token}", color=WHITE, ha="center", va="center")
        ax.plot([left+4, left+3*width-4], [1.24]*2, color=GRAY, lw=1)
        for j, block in enumerate("QKV"):
            low = left+j*width
            fill = LINE if block == "K" else SURFACE
            ax.add_patch(Rectangle((low,.17), width, .88, facecolor=fill, edgecolor=GRAY, linewidth=.8))
            ax.text(low+width/2,.76,block,ha="center",va="center",weight="bold")
            ax.text(low+width/2,.39,f"{low}–{low+width-1}",ha="center",va="center",fontsize=9)
    for spec, y, label, style in [(faulty,-.42,"Faulty stride","--"),(correct,-1.20,"Correct stride","-")]:
        end = start + spec["strides"][2]
        ax.plot([start,start],[.16,y], color=GRAY, lw=1, zorder=0)
        ax.annotate("", xy=(end,y), xytext=(start,y), arrowprops=dict(
            arrowstyle="-|>", color=WHITE, linewidth=1.4, linestyle=style, shrinkA=0, shrinkB=0))
        ax.plot([end,end],[y,.17], linestyle=":", color=GRAY, lw=1)
        ax.text(end+8,y-.01,f"{label}  +{end-start} → {end}",va="center",fontsize=10)
    return fig


def swizzle():
    spec = read("reports/conditional-coq-square/spec.json")
    size = spec["height"] - 1
    formulas = spec["smaller_square_formulas"]
    fig = figure(5.75, "Six formulas cover the 11 × 11 swizzle", "Each letter selects a formula that gives the exact address for that cell.")
    ax = fig.add_axes([.095,.13,.51,.64], aspect="equal")
    ax.set(xlim=(-.5,size-.5),ylim=(size-.5,-.5),xlabel="Column  y",ylabel="Row  x")
    ax.set_xticks(range(0,size,2))
    ax.set_yticks(range(0,size,2))
    ax.tick_params(length=0, pad=6, labelsize=10)
    for x in range(size):
        for y in range(size):
            address = size*x + (y ^ (x % (2**spec["bits"])))
            i = next(i for i,(c,a,b) in enumerate(formulas) if c+a*x+b*y==address)
            ax.add_patch(Rectangle((y-.5,x-.5),1,1,facecolor=SURFACE if i<3 else LINE,
                                   edgecolor=GRAY,linewidth=.4))
            ax.text(y,x,ascii_uppercase[i],ha="center",va="center",fontsize=9)
    fig.text(.66,.74,"Selected formula",weight="bold")
    for i,(c,a,b) in enumerate(formulas):
        term = f"{a}x + " + ("y" if b==1 else f"{b}y")
        if c:
            term += f" {'+' if c>0 else '−'} {abs(c)}"
        y = .655 - .081*i
        fig.text(.66,y,ascii_uppercase[i],weight="bold")
        fig.text(.72,y,term,fontsize=12)
    fig.text(.66,.12,"Pitch = 11 elements",fontsize=10,color=GRAY)
    return fig


def alias():
    # A small analogue of the archived (p,p+1) construction preserves its exact divisibility argument.
    spec = read("reports/periodic-alias.json")["huge"]["tight"]["spec"]
    assert spec["strides"] == [1,-1] and spec["residues"] == [[0,0]]
    assert spec["periods"][1] == spec["periods"][0] + 1
    p,q = 2,3
    last = p*q
    fig = figure(5.3,"A single row creates a collision","Scaled example with live rows divisible by 2 and live columns divisible by 3.")
    for left, height, title in [(.10,last,"6 rows · unique"),(.56,last+1,"7 rows · alias")]:
        ax = fig.add_axes([left,.16,.35,.56],aspect="equal")
        ax.set(xlim=(-.5,last+.5),ylim=(last+.5,-.5),xlabel="Column")
        ax.set_ylabel("Row")
        ax.set_title(title,fontsize=13,color=WHITE,loc="left",pad=10)
        ax.set_xticks(range(last+1))
        ax.set_yticks(range(height))
        ax.tick_params(length=0,labelsize=9,pad=4)
        for r in range(height):
            for c in range(last+1):
                live = r%p==0 and c%q==0
                addr = r*spec["strides"][0]+c*spec["strides"][1]
                zero = live and addr==0
                ax.add_patch(Rectangle((c-.5,r-.5),1,1,facecolor=WHITE if zero else LINE if live else SURFACE,
                                       edgecolor=GRAY,linewidth=.45))
                if live:
                    ax.text(c,r,str(addr).replace("-","−"),ha="center",va="center",
                            color=BLACK if zero else WHITE,fontsize=10)
        for spine in ax.spines.values():
            spine.set_visible(False)
    fig.text(.10,.055,"Numbers are live addresses (row − column). White cells read address zero.",fontsize=10)
    return fig


def outcomes():
    cases = read("reports/ptx/evidence/manifest.json")["cases"]
    counts = defaultdict(Counter)
    for case in cases.values():
        for check in case["checks"].values():
            for field in ("result","cvc5"):
                counts[case["entry"]][field,check[field]] += 1
    names = {"transpose_causal":"Causal transpose","xor_gather":"XOR gather",
             "column_halo":"Column halo","copy_quads":"Vector copy"}
    assert counts.keys()==names.keys()
    total = sum(n for c in counts.values() for (field,_),n in c.items() if field=="result")
    fig = figure(4.25,"Which PTX queries timed out?",f"{total} trace queries per solver, with a 2.5-second limit per query.")
    ax = fig.add_axes([.28,.22,.65,.48])
    ax.set(xlim=(-.2,5.4),ylim=(3.5,-.6),xlabel="Inconclusive queries")
    ax.set_yticks(range(len(names)),names.values())
    ax.set_xticks(range(6))
    ax.tick_params(length=0,pad=6,labelsize=10)
    ax.set_axisbelow(True)
    ax.grid(axis="x",color=LINE,linewidth=.8)
    for spine in ax.spines.values():
        spine.set_visible(False)
    for i,name in enumerate(names):
        left,right = [counts[name][f,"unknown"] for f in ("result","cvc5")]
        ax.plot([left,right],[i,i],color=GRAY,lw=1.5)
        ax.plot(left,i,"o",mfc=BLACK,mec=WHITE,ms=9,label="Z3" if i==0 else None)
        ax.plot(right,i,"s",color=WHITE,ms=8,label="cvc5" if i==0 else None)
    ax.legend(loc="lower right",bbox_to_anchor=(1,1.0),ncol=2,frameon=False,fontsize=10,
              handlelength=.9,columnspacing=1.5)
    return fig


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    for name, draw in [("packed-attention",packed),("swizzle-cover",swizzle),("periodic-alias",alias),
                       ("solver-outcomes",outcomes)]:
        fig = draw()
        fig.savefig(args.output / (name+".png"),dpi=168,metadata={"Software":"Tensor Layout Lab"})
        plt.close(fig)

"""Turn the NoBLE notebooks in notebooks/ into Wolfram Language files that Mathics3 runs, in build/.

    python3 build_mathics_sources.py

Writes
  build/srw.m                     SRW.nb with d = DIM, param = PARAM (set by the driver) and the length of the
                                  explicitly counted walks ComputedSteps = STEPS (default 10, as in the notebook)
  build/general.m                 General.nb
  build/percolation-notebook.m    Percolation.nb up to its Results section, without the cell that fixes the
                                  assumed constants (the drivers set them), formulas as in the notebook
  build/percolation-corrected.m   the same with the corrections in CORRECTIONS
  build/percolation-corrected-kappa.m  the corrected version in which the general analysis reads every bound on
                                  a NoBLE coefficient multiplied by KAPPA (a diagnostic, not a bound)
  build/percolation-corrected-nonrep.m  the corrected version in which the four non-repulsive blocks A*_{a,b}
                                  with b != 0 that reuse a repulsive bound, (a, b) = (0, 1), (0, 2), (1, 1),
                                  (1, 2), are multiplied by NONREP (a sensitivity test, not a bound)
  build/data/*.nb                 the two data notebooks with machine-precision numbers
  build/data-green-identity/*.nb  the same, with the tabulated G(0) = I_{1,0}(0) replaced by 1 + G(e_1)
A line Print["CELL <file> <k> ", DateString[]] before each input cell reports progress.
"""
import re
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
notebooks = here / "notebooks"
build = here / "build"

# Mathics3 10.0.1 evaluates the body of Product once with the iterator still symbolic, so a body such as
# x[[s]]! yields a wrong closed form (the L_n routine then never finishes).  Every Product in the notebooks has
# numeric bounds, where a product over a Table gives the value Mathematica gives.
TABLE_PRODUCT = "SetAttributes[TableProduct, HoldAll];\nTableProduct[f_, iters__List] := Times @@ Flatten[{Table[f, iters]}];\n"

# Corrections of the percolation notebook.  The open-diagram bounds follow (5.40)-(5.42) of Fitzner and
# van der Hofstad, arXiv:1506.07969, with M = ComputedSteps + 1: the explicit part and the first remainder term
# are added (the notebook multiplies them), the first remainder of the bubble carries the factor VarGamma2 that
# bounds G by the SRW Green function, and the remainder coefficients of the square use M (the notebook has a
# fixed 10).  With q = M - m, the remainder with one G (triangle) or two (square) occurs once for each choice of
# the explicit lengths of the legs before it, that is (q + 1) q / 2 times, as the middle line of (5.41) sums;
# the last lines of (5.41) and (5.42), and the notebook, have q (q - 1) / 2.  The same holds for the closed
# triangle and square with M = RSteps.  The remainders of the weighted bubbles carry VarGamma2 as well (11
# terms).  The matrix Bbar uses the non-repulsive blocks A* of (5.5) of 1506.07977, which the notebook defines
# but does not use, and their entry with three two-point functions carries VarGamma2^3.  The lower bound on the
# NoBLE remainder receives the even part of Delta XiIota at 0 where the notebook passes the odd part twice; the
# technical condition on the denominator of the bound on f2 tests the denominator that the bound uses (the
# notebook subtracts the negative term that the denominator adds); and the bound on f3 receives beta[Rf] and
# beta[Rp] in the order of its parameters (the notebook swaps them).  Each entry is (old, new) or
# (old, new, number of occurrences).
CORRECTIONS = [
    ("]]*\n((1)/(2))(ComputedSteps+1-m)(ComputedSteps+1-1-m)", "]]+\n((1)/(2))(ComputedSteps+1-m)(ComputedSteps+2-m)"),
    ("]]*\n((1)/(6))(10+1-m)(10+2-m)(10+3-m)", "]]+\n((1)/(6))(10+1-m)(10+2-m)(10+3-m)"),
    ("+(ComputedSteps+1-m)(((2d z[s]))^((ComputedSteps+1))) K[1,ComputedSteps+1,{1}]",
     "+(ComputedSteps+1-m)(((2d z[s]))^((ComputedSteps+1))) VarGamma2[s] K[1,ComputedSteps+1,{1}]"),
    ("((1)/(6))(10+1-m)(10+2-m)(10+3-m)(((2d z[s]))^((ComputedSteps+1)))",
     "((1)/(6))(ComputedSteps+2-m)(ComputedSteps+3-m)(ComputedSteps+4-m)(((2d z[s]))^((ComputedSteps+1)))"),
    ("((1)/(2))(10-m)(10-1-m)(((2d z[s]))^((ComputedSteps+1)))",
     "((1)/(2))(ComputedSteps+1-m)(ComputedSteps+2-m)(((2d z[s]))^((ComputedSteps+1)))"),
    ("+(10-m)(((2d z[s]))^((ComputedSteps+1)))((VarGamma2[s])^(3)) K[3",
     "+(ComputedSteps+1-m)(((2d z[s]))^((ComputedSteps+1)))((VarGamma2[s])^(3)) K[3"),
    ("((1)/(2))(RSteps-m)(RSteps-1-m)(((2d z[s]))^(RSteps)) VarGamma2[s]Ivalue[1",
     "((1)/(2))(RSteps-m)(RSteps+1-m)(((2d z[s]))^(RSteps)) VarGamma2[s]Ivalue[1"),
    ("((1)/(2))(RSteps-m)(RSteps-1-m)(((2d z[s]))^(RSteps)) ((VarGamma2[s])^(2))Ivalue[2",
     "((1)/(2))(RSteps-m)(RSteps+1-m)(((2d z[s]))^(RSteps)) ((VarGamma2[s])^(2))Ivalue[2"),
    ("Bound[XiIota, Odd,Delta,0, s],Bound[XiIota, Odd,Delta,0, s]", "Bound[XiIota, Odd,Delta,0, s],Bound[XiIota, Even,Delta,0, s]"),
    ("TechCondition[II,s]=(beta[af,Lower,s]-beta[Rf,Lower,Delta,s])>0", "TechCondition[II,s]=(beta[af,Lower,s]+beta[Rf,Lower,Delta,s])>0"),
    ("(((2d z[s]))^(rem))K[1,rem,", "(((2d z[s]))^(rem))VarGamma2[s]K[1,rem,", 11),
    ("Matrix[ANonRep,s]=Table[Bound[A,a,b,s]", "Matrix[ANonRep,s]=Table[Bound[ANonRep,a,b,s]"),
    ("Bound[ANonRep,2,2,s]=(((2d z[s]))^(3))((VarGamma2[s])^(2)) K[3,3,{1}]",
     "Bound[ANonRep,2,2,s]=(((2d z[s]))^(3))((VarGamma2[s])^(3)) K[3,3,{1}]"),
    ("beta[ap,o],beta[Rp,o],beta[Rf,o]", "beta[ap,o],beta[Rf,o],beta[Rp,o]"),
]

COEFFICIENT_HEADS = ("Xi", "XiIota", "Psi", "Pi")


def scale_coefficients(text):
    """Multiply every read of a NoBLE coefficient bound Bound[Xi|XiIota|Psi|Pi, ...] in text by KAPPA."""
    out, pos = [], 0
    pattern = re.compile(r"Bound\[\s*(" + "|".join(COEFFICIENT_HEADS) + r")\s*,")
    while (m := pattern.search(text, pos)):
        depth, end = 0, m.start() + len("Bound")
        while True:
            depth += {"[": 1, "]": -1}.get(text[end], 0)
            end += 1
            if depth == 0:
                break
        out.append(text[pos:m.start()] + "(KAPPA " + text[m.start():end] + ")")
        pos = end
    return "".join(out) + text[pos:]


def linear(name):
    return subprocess.run([sys.executable, "-I", str(here / "linearize_notebook.py"), str(notebooks / f"{name}.nb")],
                          check=True, capture_output=True, text=True).stdout


def instrument(name, src):
    parts = src.split("(* ---- In ---- *)")
    out = parts[0]
    for k, part in enumerate(parts[1:], 1):
        out += f'\nPrint["CELL {name} {k} ", DateString[]];\n(* ---- In ---- *)' + part
    return out


def replace_once(text, old, new, count=1):
    assert text.count(old) == count, old
    return text.replace(old, new)


def machine_numbers(text):
    """Write every decimal number as a 17-digit machine number in Wolfram syntax (mantissa*^exponent).

    Mathics3 slows to a crawl on the notebooks' 30- to 60-digit numbers; double precision is what the
    notebooks' own numerics deliver anyway."""
    text = text.replace("\r\n", "\n")
    text = re.sub(r"\\\n", "", text)
    text = re.sub(r"`[0-9.]*", "", text)

    def short(m):
        mantissa, exponent = m.group(1), m.group(2) or ""
        value = float(mantissa + ("e" + exponent[2:] if exponent else ""))
        return f"{value:.17e}".replace("e", "*^")

    return re.sub(r"(?<![\w.])(\d+\.\d+)(\*\^-?\d+)?", short, text)


def green_identity(text):
    """Set SRWIntegral[{0}, 1, d] = G(0) to 1 + SRWIntegral[{1}, 1, d] = 1 + G(e_1) for every d."""
    entry = r"SRWIntegral\[\{%s\}, 1, (\d+)\] = \n\s*(\S+)"
    neighbour = {dim: float(value.replace("*^", "e")) for dim, value in re.findall(entry % "1", text)}

    def origin(m):
        value = f"{1 + neighbour[m.group(1)]:.17e}".replace("e", "*^")
        return f"SRWIntegral[{{0}}, 1, {m.group(1)}] = \n    {value}"

    out, count = re.subn(entry % "0", origin, text)
    assert count == len(neighbour) > 0, (count, len(neighbour))
    return out


def main():
    build.mkdir(exist_ok=True)
    (build / "data").mkdir(exist_ok=True)
    srw = linear("SRW")
    srw = replace_once(srw, "d=16;", "d=DIM;")
    srw = replace_once(srw, "param=5;", "param=PARAM;")
    srw = replace_once(srw, "ComputedSteps=10;", "ComputedSteps=If[ValueQ[STEPS],STEPS,10];")
    srw = TABLE_PRODUCT + srw.replace("Product[", "TableProduct[")
    (build / "srw.m").write_text(instrument("SRW", srw))
    (build / "general.m").write_text(instrument("General", linear("General")))

    perc = linear("Percolation")
    body = instrument("Percolation", perc[:perc.index("(* ==== Section: Results ==== *)")])
    start = body.index('Print["CELL Percolation 1 "')
    stop = body.index('Print["CELL Percolation 2 "')
    notebook = body[:start] + body[stop:]
    (build / "percolation-notebook.m").write_text(notebook)
    corrected = notebook
    for correction in CORRECTIONS:
        corrected = replace_once(corrected, *correction)
    (build / "percolation-corrected.m").write_text(corrected)
    # The general analysis starts at cell 42; from there on every coefficient bound is read times KAPPA.
    split = corrected.index('Print["CELL Percolation 42 "')
    (build / "percolation-corrected-kappa.m").write_text(corrected[:split] + scale_coefficients(corrected[split:]))
    nonrep = corrected
    for block in ("0,1,s]=", "0,2,s]=", "1,1,s]=", "1,2,s]="):
        nonrep = replace_once(nonrep, "Bound[ANonRep," + block, "Bound[ANonRep," + block + "NONREP ")
    (build / "percolation-corrected-nonrep.m").write_text(nonrep)

    data = {name: machine_numbers((notebooks / name).read_text(encoding="utf-8"))
            for name in ("SRWIntegralsData.nb", "SRWCountData.nb")}
    for name, text in data.items():
        (build / "data" / name).write_text(text)
    (build / "data-green-identity").mkdir(exist_ok=True)
    (build / "data-green-identity" / "SRWCountData.nb").write_text(data["SRWCountData.nb"])
    (build / "data-green-identity" / "SRWIntegralsData.nb").write_text(green_identity(data["SRWIntegralsData.nb"]))
    print("wrote", ", ".join(sorted(p.name for p in build.rglob("*") if p.is_file())))


if __name__ == "__main__":
    main()

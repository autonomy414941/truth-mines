"""Compile the standalone C++20 certificate checker and pin the reported census."""

from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

# B -> (shortened word format, t, d, n, r, leaves, maximum extension histogram)
CASES = {
    6: ("five-bits-six-trits", 6, 7, 10, 8, 7072, "3=4 4=38 5=605 6=751 7=39"),
    8: ("seven-bits-six-trits", 6, 8, 11, 10, 98420,
        "3=10 4=309 5=7785 6=3572 7=243 8=32 9=23"),
    10: ("nine-bits-three-trits", 3, 7, 9, 8, 2592, "4=16 5=58 6=15 7=74"),
    12: ("eleven-bits-two-trits", 2, 7, 11, 10, 269896,
         "4=3 5=5502 6=11951 7=620 8=73 9=70"),
    13: ("twelve-bits-one-trit", 1, 7, 9, 8, 14908, "4=15 5=135 6=48 7=44"),
}


def build(target, source="main.cpp"):
    subprocess.run(
        ["g++", "-std=c++20", "-O3", "-march=native", "-pthread", "-Wall", "-Wextra",
         "-pedantic", HERE / source, "-o", target],
        check=True,
    )


def replay(*cases):
    with tempfile.TemporaryDirectory() as directory:
        checker = Path(directory) / "completion"
        build(checker)
        for bits in cases:
            name, t, d, n, r, leaves, census = CASES[bits]
            with (HERE / f"{name}.txt").open("rb") as data:
                output = subprocess.check_output([checker, str(bits)], stdin=data, text=True)
            print(output, end="")
            expected = (f"NoCompletion {bits} {t} {d} {n} {r} verified. Leaves {leaves}. "
                        f"Maximum sizes and orbit counts {census}\n")
            if output != expected:
                raise ValueError(f"unexpected census for {name}")

"""Build and replay the two finite certificates. Run each executable sequentially."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
RESIDUALS = [
    (298921, 558541), (398037, 492083), (429588, 470024), (441579, 460560),
    (446954, 456130), (449514, 453998), (450760, 452962), (451372, 452456),
    (451672, 452208), (451821, 452086),
]


def run(source, args, folder):
    binary = folder / source.stem
    subprocess.run(
        [os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-fopenmp",
         "-march=native", str(source), "-o", str(binary)], check=True)
    result = subprocess.run([str(binary), *args], text=True, stdout=subprocess.PIPE, check=True)
    print(result.stdout, end="", flush=True)
    return result.stdout


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(folder, independent):
    source = ROOT / ("independent/window/markov_cert.cpp" if independent else "upper.cpp")
    upper = run(source, ["13", "3", "3", "2", "10"], folder)
    if independent:
        pattern = r"iter=(\d+) swept_rows=4629252852 epoch_rows=2249394 min_residual=(\d+) max_residual=(\d+)"
    else:
        require("transient rows 4629252852 epoch rows 2249394\n" in upper, "upper state counts")
        pattern = r"pass (\d+) min (\d+) max (\d+) / 1000000"
    observed = [tuple(map(int, row)) for row in re.findall(pattern, upper)]
    require(observed == [(i, *pair) for i, pair in enumerate(RESIDUALS, 1)], "upper residuals")

    if independent:
        source = ROOT / "independent/colony/src/colony_verifier.cpp"
        args = "--L 1 --R 13 --H 7 --D 4 --theta 11/4 --s 63/25 --scale 10000000".split()
        report = json.loads(run(source, args, folder))
        require(report["verified"] and report["V_upper_scaled"] == 9891396
                and report["scale"] == 10000000, "independent lower certificate")
    else:
        lower = run(ROOT / "lower.cpp", "1 13 7 4 11 4 63 25 10000000".split(), folder)
        columns = [(int(k), int(count)) for k, count in re.findall(r"column (\d+) rows (\d+)", lower)]
        expected = [(k, 127 * 128 ** (min(4, k + 2) - 1)) for k in range(13, -1, -1)]
        require(columns == expected, "lower state counts")
        require("exit mass at seed <= 9891384 / 10000000\n" in lower, "primary lower certificate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primary", action="store_true", help="use the primary verifiers (18 GiB peak)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        verify(Path(temporary), independent=not args.primary)
    print("Both certificates passed.")

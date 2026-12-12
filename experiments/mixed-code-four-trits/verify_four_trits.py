"""Replay the eleven-row cover and completion witnesses for N(9,4,7)."""

from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DATA = HERE / "eight-bits-four-trits.txt"


def build(target):
    subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-pthread", "-Wall",
                    "-Wextra", "-pedantic", HERE / "four_trits.cpp", "-o", target],
                   check=True)


def replay():
    with tempfile.TemporaryDirectory() as directory:
        checker = Path(directory) / "four_trits"
        build(checker)
        with DATA.open("rb") as data:
            result = subprocess.check_output([checker], stdin=data, text=True)
        print(result, end="")
        if result != ("NoCompletion 9 4 7 11 8 verified. Leaves 3420430. Distinct sets 433582. "
                      "Maximum sizes and orbit counts 2=2 3=44 4=569 5=4801 6=1356 7=440\n"):
            raise ValueError("unexpected census")


if __name__ == "__main__":
    replay()

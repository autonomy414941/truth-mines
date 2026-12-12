"""Compile the two exhaustive searches with integer overflow checks."""

from pathlib import Path
import subprocess
import tempfile


def replay(program, *args):
    with tempfile.TemporaryDirectory() as work:
        source = Path(__file__).with_name(program + ".cpp")
        binary = Path(work) / program
        subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra",
                        "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all",
                        str(source), "-o", str(binary)], check=True)
        subprocess.run([str(binary), *args], check=True)

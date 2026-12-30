"""Positive real parts and D < 3 in three additional exact integer checks."""

import subprocess, sys
from pathlib import Path
from starchain import proof
from boxstar import Program


def run():
    root = Path(__file__).resolve()
    if sys.argv[1:] == ["link"]:
        from linkstar import configure, Link

        configure()
        proof(Link().build(300, 320, 4, 2, 100), "north300")
        return
    if sys.argv[1:] == ["face"]:
        for lo, hi in [(100, 115), (95, 100)]:
            proof(Program().setup(lo, hi, 4, 3, cap=(320, 100)), f"north{lo:03d}")
        return
    flag = sys.argv[1:]
    if flag not in ([], ["tail"]):
        raise ValueError(flag)
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if not flag:
        subprocess.run(args + [str(root.with_name("starchain.py"))], check=True)
    for n in ["face", "link"]:
        subprocess.run(args + [str(root), n], check=True)
    print(
        "PASS",
        "from the LXXI caps" if flag else "from the critical action cap",
        "to s_max < 19/20 and D_max < 3",
    )


if __name__ == "__main__":
    run()

"""Probe Lean visibility in a temporary library using the repository toolchain."""

import os
from pathlib import Path
import subprocess
import tempfile


def main() -> None:
    repo = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        (root / "lean-toolchain").write_bytes((repo / "lean-toolchain").read_bytes())

        def compile_module(name: str, source: str, hidden: str | None = None) -> None:
            path = Path(*name.split(".")).with_suffix(".lean")
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text("module\n" + source + "\n", encoding="utf-8")
            proc = subprocess.run(
                ["lean", "-o", str(path.with_suffix(".olean")), str(path)],
                cwd=root, env={**os.environ, "LEAN_PATH": temp},
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=30,
            )
            if hidden is None:
                if proc.returncode:
                    raise RuntimeError(proc.stdout)
            elif (proc.returncode != 1 or hidden.lower() not in proc.stdout.lower()
                  or (hidden.startswith("TruthMines.") and "unknown" not in proc.stdout.lower())):
                raise RuntimeError(f"Expected a hidden name {hidden} in {name}, got {proc.stdout!r}")
            print(f"PASS {name}" + (f" hides {hidden}" if hidden else ""))

        owner = "TruthMines.Analysis.Example"
        compile_module(owner + ".Statement", f"""@[expose] public section
namespace {owner}
class Tag : Prop where
  ok : True
def mark (x : Nat) := 0 + x
def Claim.law : Prop := ∀ n : Nat, mark n = n
end {owner}""")
        compile_module(owner + ".Proof.Witness", f"""public import {owner}.Statement
namespace {owner}
public instance internalTag : Tag := ⟨trivial⟩
@[simp] public theorem reduceMark (x : Nat) : mark x = x := Nat.zero_add x
public theorem internalWitness : Claim.law := by
  have : Tag := inferInstance
  intro n
  simp
end {owner}""")
        compile_module(owner + ".Theorem", f"""public import {owner}.Statement
import {owner}.Proof.Witness
namespace {owner}
public theorem law : Claim.law := internalWitness
end {owner}""")
        compile_module("Use", f"import {owner}.Theorem\nexample : {owner}.Claim.law := {owner}.law")
        compile_module("Spec", f"import {owner}.Statement\n#check {owner}.law", owner + ".law")
        helper = owner + ".internalWitness"
        compile_module("Gateway", f"import {owner}.Theorem\n#check {helper}", helper)
        # This compiles. Only the ownership check forbids this direct import.
        compile_module("Direct", f"import {owner}.Proof.Witness\n#check {helper}")
        for target, mode in [("Theorem", "Consumer"), ("Proof.Witness", "Control")]:
            prefix = f"import {owner}.{target}\nopen {owner}\n"
            compile_module(mode + "Instance", prefix + "example : Tag := inferInstance",
                           "failed to synthesize" if mode == "Consumer" else None)
            compile_module(mode + "Simp", prefix + "example (n : Nat) : mark n = n := by simp",
                           "made no progress" if mode == "Consumer" else None)


if __name__ == "__main__":
    main()

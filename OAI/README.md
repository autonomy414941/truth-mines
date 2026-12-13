# Arithmetic tensor sources from OpenAI

The Lean modules here come from the solution tree in
[openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI).
They retain their upstream module names, namespace, copyright notices and
[Apache License 2.0](LICENSE). The license in this directory applies to
these sources independently of the MIT license at the repository root.
A comment in each changed source marks the port to Lean and Mathlib v4.35.0.
The release used Lean v4.34.1 and Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The separate Lake library `OAI` lets Truth Mines proofs import individual
modules. There is no umbrella import or dependency on the upstream Lake
project. The arithmetic tensor intersection consists of 109 tensor modules,
15 arithmetic modules, 14 shared modules, `Basic` and `MatrixApprox.Defs`.
It is closed under imports. It includes the proof automation on which these
sources depend. No file comes from the comparator challenges.

## Reproducing the selection

Set `OPENAI_MATH` to a clean checkout of the linked revision. From the
Truth Mines root, run

```sh
python3 -E -B OAI/closure.py "$OPENAI_MATH" --target shared --compare --list modules > shared.modules
python3 -E -B OAI/closure.py "$OPENAI_MATH" --target shared --list files > shared.files
lake build $(cat shared.modules)
python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems --timeout 600 $(cat shared.files)
```

The script takes the intersection of the solution closures for ordinary
and effective abc together, ERH including its formal conjectures, the
Hoffman basis and Vojta. Use `--target abc`, `--target erh`, `--target hoffman`
or `--target vojta` to examine one closure. The upstream counts include
private imports and imports used only during elaboration. In particular,
counting only lines that begin with `import` or `public import` overlooks
`Arith.Scl.AppKey` and `Arith.Scl.Simplex` in the abc closure.

The digest is SHA-256 of the UTF-8 output of `--list hashes`, sorted by
module name, with one LF-terminated line per source. Each line contains
the upstream file's hex SHA-256, two spaces and its path relative to
`lean/`. Use `--compare` to check the local license and change notices and
to list every source that differs. Inspect the diffs and run the compiled
audit separately. A source comparison alone cannot establish soundness.

## Audit on Lean 4.35.0

The shared closure has 140 modules, 48,061 upstream lines and manifest SHA-256
`768bf5a9fee163ab52adfa70bffc0a497342cc4033e7c8edf43a2f3159d57041`.
The compiled audit reported 3,943 declarations across all 140 files,
with no missing reports and no axiom outside `propext`, `Classical.choice`
and `Quot.sound`. In the shared subset only four sources changed.
`Arith.Place.Defs` and `Arith.Place.Value` track algebra API changes,
`Shared.Batcher` adjusts a natural-number xor simplification, and
`Tensor.Diagonal.HostCargo` imports the order lemmas it uses.

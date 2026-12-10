# Independent integration audit

The classification concerns lifts of the quartic and Glynn ten-arcs over the order-nine subfield of the field of order 81. Independent enumeration recovered 1,554,192 and 1,387,584 admissible projective heights respectively. For each of the 72 nonrational poles, a separate construction of the 462-by-6,930 Chowdhury matrix found left nullity one. Ordinary admissible samples from both families had full rank.

The accompanying edits put the condition `k ≤ m` back into the description of the vanishing theorem and state the projected-arc hypothesis and the direction of the normal-curve implication explicitly. The three-point family `e₀, e₁, e₀ + e₁` in four coordinates shows why omitting the size condition is unsound. Fan's Theorem 4.4 covers at most ten points at these parameters. The submission addresses the two specified families of eleven-point arcs. [Fan, Theorem 4.4](https://arxiv.org/html/2610.03740v2#S4.SS4)

The submission checker passed with zero errors and zero warnings. The compiled Lean verifier passed on 187 of the 194 submitted files (945 theorems). At the end of this integration window the complete compiled audit was still pending. The independent numerical checks support the stated results. The complete package still needs a passing compiled audit before integration.

## Remaining verification

The following files were outside the completed compiled audit at 09:07 UTC. Some may already have build artifacts.

- `TruthMines/FanSubfieldObstruction/Main.lean`
- `TruthMines/FanSubfieldObstruction/NrcFullHeightRigidity.lean`
- `TruthMines/FanSubfieldObstruction/NrcRepresentativeRigidity.lean`
- `TruthMines/FanSubfieldObstruction/NrcSplit/Products10013.lean`
- `TruthMines/FanSubfieldObstruction/NrcSplit/Products10015.lean`
- `TruthMines/FanSubfieldObstruction/NrcSplit/Products10035.lean`
- `TruthMines/FanSubfieldObstruction/Questions.lean`

Run the build and verifier from the repository root, then import each package's `Questions` module and evaluate `#frontier`.

```bash
export LEAN_NUM_THREADS=2
packages=(ArcMatrixKernelRigidity FanSystemConicRigidity FanSubfieldObstruction)
paths=()
for package in "${packages[@]}"; do
  while IFS= read -r file; do paths+=("$file"); done < <(git ls-files "TruthMines/$package/*.lean")
done
for file in "${paths[@]}"; do
  module=${file%.lean}
  nice -n 19 ionice -c 3 lake build "${module//\//.}:olean" || exit 1
done
nice -n 19 ionice -c 3 python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json "${paths[@]}"
python3 -E -B tools/check_submission.py --diff origin/main
```

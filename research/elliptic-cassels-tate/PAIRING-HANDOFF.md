# Cassels–Tate pairing on elliptic Tate–Shafarevich groups

This branch preserves an author-checked research package. It is not a
Ready submission, an independent review, or a result on BSD itself.

## Statement and mathematical scope

The entry point is `CasselsTateActualPairingScratch.lean`. For an embedded
number field `K : IntermediateField ℚ ℂ` and any elliptic Weierstrass model
`W` over `K`, the pairing has type

```lean
pointSha K W →+ (pointSha K W →+ rationalModIntegers)
```

Here `pointSha` is the existing kernel of localization on continuous H¹
with genuine geometric Weierstrass points at all places. There is no
finiteness or exponent assumption on it. `casselsTate_formula` and
`casselsTate_eq_lineSum` characterize its unique value by the actual
finite sum of the normalized local invariants. `casselsTate_alternating`
gives a zero diagonal, including at 2; `casselsTate_skew` gives the usual
skew symmetry. No statement about its maximal divisible radical,
the finiteness of Sha, or the BSD leading coefficient is included.

The formula is the homogeneous-space construction in
[Poonen–Stoll, §3.1](https://arxiv.org/pdf/math/9911267#page=7).
The torsor is modeled by translation-twisted descent on the actual
Weierstrass function field. The canonical polarization uses the
divisor [-b_g]−[0] lifting the second cocycle. The corrected chord unit
has the differential of this divisor lift. Instead of assuming a global
H³-vanishing theorem, the development constructs the scalar primitive
for *this* obstruction after passing to a genuine finite Galois stage.
Local residual classes at the true completions have finite support,
and the construction uses the arithmetic-Frobenius normalization,
the real half-integer sign and the zero complex invariant.

## Proof and resume points

- `CasselsTateActualValueScratch.lean`: actual continuous H¹ representatives,
  finite-stage value predicate and existence. The geometric support and
  reciprocity comparisons use `CasselsTateNativeResidualFamilyScratch.lean`
  and `CasselsGlobalBrauerReciprocityScratch.lean`.
- `CasselsTateStageEvaluationScratch.lean` and
  `CasselsTateChoiceUniquenessScratch.lean`: common finite stage
  and comparison of choices; finite tower compatibility is discharged
  in `CasselsTateNativeNormalizerTowerScratch.lean` and
  `CasselsTateNativeFamilyTowerScratch.lean`. The resulting
  uniqueness statement is in `CasselsTateActualChoiceScratch.lean`.
- `CasselsTateLeftSumScratch.lean`: left additivity from the one scalar
  defect and its zero total local invariant. The right sum and the
  diagonal also use genuine corrected local line classes.
- `CasselsTateActualPairingScratch.lean`: unconditional interface, both
  additivities, characterization and alternation. The axiom queries
  are at the end of this file and of the stage comparison.

The arithmetic appears with different data types in
[NYLL's Brauer–Hasse–Noether exact sequence](https://github.com/n-yamaguchi-0729/NYLL/blob/62bbd45d58434d117905b0afd54fd487db8dd101/Nyll/ClassFieldTheory/GlobalClassFieldTheory/Brauer/HasseNoether.lean);
this branch does not add that library or claim novelty for reciprocity.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/NumberTheory/ClassFieldTheory)
also contains related class-field-theory infrastructure. Neither source
is incorporated as a dependency.

## Replaying the entry point

Use the branch's pinned toolchain and dependencies. These sources lie
outside the official module globs. The sequence below resolves only
imports of the terminal theorem, compiles the actual sources with an
empty output directory, and checks the axiom statements. Its build
ordering is not part of the mathematical evidence.

```bash
set -eu
src="$PWD/research/elliptic-cassels-tate"
out="$PWD/.lake/ct-replay-$(date -u +%Y%m%dT%H%M%S)"
mkdir -p "$out"
python3 - "$src" "$out" <<'PY'
from pathlib import Path
import re
import sys

src, out = map(Path, sys.argv[1:])
seen, active, foreign, order = set(), set(), set(), []

def visit(name):
    if name in seen:
        return
    if name in active:
        raise ValueError(f"Cycle at {name}")
    active.add(name)
    path = src / (name + ".lean")
    for row in re.findall(r"^import[ \t]+([^\n]+)", path.read_text(), re.M):
        for dep in row.split("--", 1)[0].split():
            if (src / (dep + ".lean")).is_file():
                visit(dep)
            else:
                if dep.startswith("Cassels"):
                    raise FileNotFoundError(dep)
                foreign.add(dep)
    active.remove(name)
    seen.add(name)
    order.append(name)

visit("CasselsTateActualPairingScratch")
(out / "order").write_text("\n".join(order) + "\n")
(out / "external").write_text("\n".join(sorted(foreign)) + "\n")
PY
(cd "$src" && sha256sum -c PAIRING-SHA256SUMS)
targets=$(grep -E '^TruthMines[.][[:alnum:]_.]+$' "$out/external")
set -- $targets
if [ "$#" -ne 36 ]; then
  printf 'Expected 36 explicit Core module targets; refusing a default build.\n' >&2
  exit 1
fi
lake build "$@"
export LEAN_PATH="$out"
while IFS= read -r module; do
  lake env lean -DElab.async=false --root="$src" \
    -o "$out/$module.olean" "$src/$module.lean" > "$out/$module.log" 2>&1 ||
    { cat "$out/$module.log"; exit 1; }
done < "$out/order"
cat "$out/CasselsTateActualPairingScratch.log"
```

A cold whole-archive replay is distinct from the author check using
already compiled prerequisites. The current implementation is larger
than the normal review budget. No Ready PR is claimed; a smaller
integration or a deliberately approved, mathematically coherent staged
integration is needed before submission.

## Author verification and review footprint

The actual finite and infinite arithmetic normalization, native residual
inflation, value uniqueness, and the unconditional endpoint each compiled
with the standard three axioms. The author used the pinned dependencies
and already compiled prerequisites; a clean whole-archive replay and
independent review are not claimed.

The measured dependency trace has 3,701 project declarations in 326
modules. The mapped declaration ranges cover 24,614 lines (1,312,263
UTF-8 bytes); 1,424 generated or otherwise unmapped declarations are
not included in those byte spans. This is the footprint of this proof,
not a lower bound on a different implementation. The replay manifest
includes 337 source modules and 36 explicitly referenced Core targets.

| Author check | Principal declarations |
|---|---|
| Local normalization at finite and infinite places | `actualNativeTower_fin`, `actualNativeTower_inf` |
| Native geometric inflation and finite-sum preservation | `namedDirectResidue`, `actualNativeTower_residue`, `IsLineValue_inflated` |
| Independence of finite-stage representation and corrections | `existsUnique_casselsTate_value` |
| Unconditional pairing on actual elliptic Sha | `casselsTate_formula`, `casselsTate_eq_lineSum`, `casselsTate_alternating`, `casselsTate_skew` |

The four manually cross-matched source modules for idele classes and
left additivity were also recompiled separately from the archived
sources. All four passed; one produced an identical binary, while
the other three were not bit-identical to the earlier build. This is
not a clean full transitive replay.

Trailing whitespace was normalized in the archived sources (extra terminal
blank lines and two end-of-line spaces); the proof code is unchanged.

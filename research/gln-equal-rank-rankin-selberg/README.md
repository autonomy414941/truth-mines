# Equal-rank unramified local Rankin–Selberg: verified working components

This is a preservation branch, not a completed integral evaluation or a
proposed PR. It uses the genuine finite completions and matrix groups
already in Core and does not import an unmerged branch.

## Target and verified evidence

For two normalized same-rank spherical Whittaker functions with opposite
characters, evaluate the integral of their product times the characteristic
function of the integral last-row lattice and the true determinant module
raised to (s), against the normalized left-unipotent quotient measure.
The expected value is the tensor Satake Euler factor, with independent
alphabets and no distinct-root restriction. This is the local integral in
Jacquet–Piatetski-Shapiro–Shalika, *Rankin–Selberg Convolutions*, §2.4(1);
it is not the adjacent-rank integral.

The eleven source modules prove: the genuinely locally constant,
compactly supported row test; invariance under actual unipotents and
hyperspecial compacts; the exact last-exponent cutoff in genuine Iwasawa
coordinates; the equal-rank group integrand and its determinant module
without a half shift; the maximum cross-product abscissa and balanced
square radii; the chamber restriction; and the complex and absolute
weighted cell identities given the diagonal Whittaker values and
determinant degree. Every queried declaration uses only
`propext`, `Classical.choice`, and `Quot.sound`.
All eleven archive sources were rebuilt in a new output directory against
the pinned Core, without warning or error.

The additional checked modules `EqualRankCellSeriesScratch.lean` and
`EqualRankDegreeTransportScratch.lean` link the complex and absolute
weighted chamber sums to degreewise partition families.
`EqualRankSatakeAdapterScratch.lean` identifies the resulting Euler
product with the reciprocal of the existing Core tensor Satake
denominator, without conjugating the second alphabet.

## Remaining actual assembly

1. Use the normalized same-rank Whittaker vectors with characters
   `ψ` and `ψ⁻¹`. Their Satake alphabets are independent; do not
   conjugate the second alphabet. The group test descends using the
   shared left quotient, not a second measure.
2. Use the actual right-fixed quotient integral and integrability
   theorems. Substitute the existing Casselman–Shalika diagonal
   values, determinant degree and unipotent stabilizer mass. The
   two half-moduli cancel, and the row cutoff makes a dominant
   weight nonnegative.
3. Reindex using the common partition equivalence, combine the two
   square-degree estimates at the verified separate radii, and use
   the common Schur Cauchy and Euler evaluation lemmas.

The common normalization, quotient Haar measure, and Cauchy proof are
not duplicated here. At this checkpoint #1017 and #1245 are not adopted;
the other common ingredients are preserved separately at `89b8de136`.
No full local integral, global functional equation, converse theorem,
or independent review is claimed by this archive.

## Replay

Use the checked-out commit's toolchain and dependency lock.
Run from its repository root. All eight Core targets are explicit;
the eleven components are rebuilt in a fresh output directory.

```bash
set -eu
src="$PWD/research/gln-equal-rank-rankin-selberg"
out="$PWD/.lake/equal-rank-replay-$(date -u +%Y%m%dT%H%M%S)"
mkdir -p "$out"
(cd "$src" && sha256sum -c SHA256SUMS)
targets=(
  TruthMines.Core.NumberTheory.Automorphic.Iwasawa
  TruthMines.Core.NumberTheory.Automorphic.LocalTopology
  TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
  TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
  TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
  TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
  TruthMines.Core.NumberTheory.Automorphic.BaseChange
  TruthMines.Core.NumberTheory.Automorphic.Minuscule.Specification
)
test "${#targets[@]}" -eq 8
lake build "${targets[@]}"
export LEAN_PATH="$out"
while IFS= read -r module; do
  test -n "$module"
  lake env lean -DElab.async=false --root="$src" \
    -o "$out/$module.olean" "$src/$module.lean" > "$out/$module.log" 2>&1 ||
    { cat "$out/$module.log"; exit 1; }
  cat "$out/$module.log"
done < "$src/REPLAY-ORDER"
```

# Corrected scalar E-prime to R-prime: author checkpoint

This branch is a non-PR preservation copy, not a submission for adoption.
Its Lean inputs are the exact author-checked proof sources, with the
repository prerequisites at ec3350b881b61c404368ef2d28ab155c852cfe49.
The endpoint is `OSWCorrectedScalarRprimeBundleProbe.lean`.
It constructs the unique full normalized scalar Wightman family from the
corrected scalar Osterwalder-Schrader II hypotheses, including the real
Schwinger trace, full independent-regulator Wick boundary, R0-prime and
R0 through R5. The Wilson application assumes the specified continuum
scale estimates and reflected sampling; it does not establish a
continuum model, a nonzero continuum sector, or a physical mass gap.

Primary source: Osterwalder and Schrader, *Axioms for Euclidean Green's
Functions II* (1975), Sections IV-VI, corrected scalar E-prime to
R-prime direction. This is an author check only, not an independent
audit or a rebuild at a newer upstream revision.

## Replay
Run from the root of this branch with the repository's pinned Lean
toolchain and dependencies. Build the repository imports and then
compile the preserved modules in their dependency order:

```sh
set -e
d=research/osw-corrected-scalar
(cd "$d" && sha256sum -c SHA256SUMS)
targets=$(sed -n 's/^import \(TruthMines\.[A-Za-z0-9_.]*\)$/\1/p' "$d"/*.lean | sort -u)
lake build $targets
export LEAN_PATH="$PWD/$d:$(lake env printenv LEAN_PATH)"
while IFS= read -r file; do
  module="${file%.lean}"
  lean --root="$PWD/$d" -o "$d/$module.olean" "$d/$file"
done < "$d/lean-order.txt"
```

The final file prints the axioms of both endpoints. These were
`propext`, `Classical.choice`, and `Quot.sound` in the author run.

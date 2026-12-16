# THR o THR Lower Bounds (Linear Threshold Circuit Depth-2)

Status: parked

## Target
Prove super-polynomial lower bounds (or an explicit concrete separation beyond the known $n^{3/2}$ / $n^{5/2}$ barriers) for depth-2 linear threshold circuits (`THR o THR`) on an explicit Boolean function (e.g., inner product mod 2 / set disjointness / Andreev-like targets), exploring whether Euclidean/metric tensor-price machinery yields a new barrier-breaking method.

## Central gap
Standard tensor-rank / spectral-price inequalities control bilinear or multilinear algebraic complexity over fields, whereas `THR o THR` involves arbitrary real-weighted sign gates whose sign-rank / margin structure does not directly factor through submultiplicative asymptotic spectrum prices.

## Ruled out
- Direct reduction from `THR o THR` circuit size to standard Strassen / Hilbert tensor-price lower bounds without a sign-rank bridge (`argument`: real threshold gates allow unbounded weights and non-bilinear sign cancellations that invalidate direct multilinear tensor-price bounds).
- Immediate translation of `openai/math` Family 379/382 algebraic circuit separations to `THR o THR` (`argument`: algebraic circuit lower bounds rely on polynomial degree / rank invariants not preserved by real threshold functions).

## Next
Parked after 2 consecutive turns without a viable Lean-formalizable bridge. Resume only with a genuinely new mechanism connecting threshold/sign-rank geometry to a verifiable complexity lower bound, after independently re-checking the obstruction above.

## Branch / PR
None (exploratory analysis only).

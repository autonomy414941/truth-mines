# Order-1/2 Tsallis Mutual Information and Unbalanced Boolean Stability (Conjecture 3.11)

## Target Conjecture

Conjecture 3.11 of Javanmard, Mirrokni, and Woodruff (`arXiv:2612.11578`, Dec 2026) asserts that
for every finite coordinate set `ι`, correlation `ρ ∈ [-1, 1]`, BSC crossover probability
`d(ρ) = (1 - |ρ|) / 2`, binary order-1/2 Tsallis entropy `b(p) = 2(√p + √(1 - p) - 1)`, and
arbitrary-bias Boolean function `g : (ι → Bool) → {0, 1}`,

`I_{1/2}^{Tsallis}(g(X); Y) := b(E[g]) - E[b(T_ρ g)] ≤ b(1/2) - b(d(ρ))`,

equivalently `D(E[f]) - E[D(T_ρ f)] ≤ √2 - D(ρ)` for `f = 2g - 1 : (ι → Bool) → {-1, 1}`, with
strict equality for `0 < |ρ| < 1` if and only if `g` is a coordinate dictator or anti-dictator,
implying the arbitrary-bias Courtade-Kumar Shannon mutual information bound (`q = 1`) via
Lemma 3.8 relative convexity.

## Verified Modules and Current Campaign Status

* `Basic.lean`, `RelativeConvexity.lean`, `Reductions.lean` (compiled & axiom-verified):
  - Trusted problem statements, boundary closure at `ρ = 0` and `|ρ| = 1`, Lemma 3.8 relative
    convexity (`h₂ = Ψ ∘ s₁`), and strict order-1/2 Tsallis equality reductions
    (`strict_profile_criterion_implies_conjecture`, `DDeficit_lt_of_anchor_and_dissipation`).
* `TruthMines/Core/BooleanAnalysis/AsymmetricSplitting/` (compiled & axiom-verified core engine):
  - Distilled asymmetric rational-kernel splitting, polynomial-profile dimension induction,
    Bernstein 2D/1D positivity certificates (`ClosureDefs`, `ClosureSound`, `ClosureBridge`),
    64-bit interval 3-bit base-orbit checker (`Interval64`, `BaseSound`, `BaseBridge`), and
    128-bit ball-jet pair split-tree soundness (`BallSound`, `JetSound`, `LeafSound`).
* `HighCorrelation/{Cells,ClosureCerts,BaseCerts,Bridge}.lean` + `HighCorrelation.lean`:
  - Nine refitted smooth degree-14 profile cells `hcCell 0 .. hcCell 8` covering
    `D(|ρ|) ∈ [11139/10000, 13050/10000]` (`|ρ| ∈ [5/7, R_upper] ⊃ [5/7, 31/32]`, breaking below
    the `|ρ| = 9/10` barrier down to `5/7 ≈ 0.7143 < 3/4`).
  - `Cells`, `BaseCerts`, `ClosureCerts`, and `Bridge` are 100% compiled and verified under
    `verify_lean.py --compiled --require-compiled` (`0 sorry`, `0 native_decide`, standard axioms
    `[propext, Classical.choice, Quot.sound]`), including the exact algebraic degree-27 Bernstein
    Proposition A.1 cap bridge (`cap_r1_hcCell`, `cap_hcCell`), cell coverage (`hcCells_cover`),
    and `tsallisMI_band_5_7_to_31_32_of_pair`.
  - `HighCorrelation.lean` connects `Bridge` to the 55 kernel-checked `M0..M4` pair shards in
    `Cert/Pair/Data/` (compilation in progress across campaign turns under single-thread worker cap).

## Next Relay Phases

1. Complete `.olean` build of the remaining `M0..M4` pair data shards and `HighCorrelation.lean`,
   plus the polynomial geometric-mean near-1 closure on `|ρ| ∈ [24/25, 1)` to close `[5/7, 1]`.
2. Extend into moderate and low correlations `|ρ| ∈ (0, 5/7]` via low-correlation Fourier/Bonami
   analysis (`|ρ| ≤ 1/4`) and moderate-correlation continuation/splitting.

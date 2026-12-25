# Integer group determinants for the metacyclic group `C_{p^2} ⋊ C_p`

This directory formalizes a complete, self-contained, uniform-`p` resolution of the Section 8 open question of Chatchawan Panraksa, *Integer group determinants for the metacyclic group `C_{p^2} ⋊ C_p`* (`arXiv:2611.38870`), together with the divisibility lower bound of Theorem A(c) (`p ∣ D_{G_p}(F) → p^(2*p + 3) ∣ D_{G_p}(F)`).

## Source problem

For an odd prime `p`, let `G_p = C_{p^2} ⋊ C_p = ⟨x, y | x^(p^2) = y^p = 1, y x y⁻¹ = x^(1 + p)⟩` be the nonabelian metacyclic group of order `p^3` and exponent `p^2`. To each `F : G_p → ℤ` corresponds the integral group matrix `(F (g * h⁻¹))_{g, h ∈ G_p}` and its integer group determinant `D_{G_p}(F) = det (F (g * h⁻¹))`.

In `arXiv:2611.38870`, Panraksa proves that every group determinant divisible by `p` is divisible by `p^(2*p + 3)` (Theorem A(c)), shows that `3^9` occurs for `p = 3` (Theorem B(b)) while `5^13` does not occur for `p = 5` (Theorem C(b)), and asks in Section 8 (*Further questions*) whether `p^(2*p + 3)` is a group determinant of `G_p` for primes `p ≥ 7`.

We settle this question negatively for **every** prime `p ≥ 5` uniformly, using `ℚ(ζ_{p^2})` for the Frobenius block-diagonalization and then working inside the `p`-th cyclotomic ring of integers `O = ℤ[ω]` with uniformizer `π = 1 - ω` (with no `p`-adic completions):

1. **Frobenius factorization & character orthogonality**: an explicit `p^3 × p^3` partial Fourier block-diagonalization over `ℚ(ζ_{p^2})` proves
   `D_{G_p}(F) = aug(F) * (∏_{L ∈ P^1(F_p)} Nm(α_L)) * Nm(Δ(F))^p`
   and `p^2 * θ(f) = aug(F)^p + ∑_{L ∈ P^1(F_p)} Tr(α_L^p)`.
2. **Newton-recursion pairing & cyclic-orbit lift congruence**: for every odd prime `p`, pairing `j` with `p - j` in Newton's identities gives `p^2 ∣ det(M) - tr(M^p)/p` on the crossed-product order, and cyclic-orbit perturbation yields
   `π^p ∣ Δ(F) - (α_∞ + θ(f) - aug(F))`.
3. **Wolstenholme trace divisibility & Kronecker unit trace vanishing**: for `p ≥ 5`, Wolstenholme's theorem `p^3 ∣ C(2p, p) - 2` gives `p^4 ∣ Tr((π^2 γ)^p)` for all `γ ∈ O`, while Kronecker's theorem on CM units gives `ε = ω^s * conj(ε)` and hence `Tr((π ε)^p) = 0` identically in `ℤ` for every global unit `ε ∈ Oˣ`.
4. **Uniform-`p` contradiction**: when `D_{G_p}(F) = ± p^(2*p + 3)`, all factors other than the unique `π^2`-divisible line `α_{L_*}` are forced to be global units up to single powers of `π`: when `L_* = L_∞`, `π^2 ∣ α_∞` forces `π^2 ∣ Δ(F)`, directly contradicting that `Δ(F)/π` is a unit; when `L_* ≠ L_∞`, `p^2 ∣ θ(f)` and the boundary unit-shift theorem contradict `v_p(aug(F)) = 1`.

## Main results

Every theorem below depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

- `dvd_pow_two_mul_add_three_of_dvd_groupDet` (`Solution.lean`): for every odd prime `p` and every `F : MetacyclicGroup p → ℤ`, `p ∣ groupDet F → p^(2*p + 3) ∣ groupDet F` (Panraksa Theorem A(c)).
- `not_isGroupDeterminant_pow_two_mul_add_three` (`Solution.lean`): for every prime `p ≥ 5`, `¬ IsGroupDeterminant p ((p : ℤ)^(2*p + 3))`.
- `not_isGroupDeterminant_neg_pow_two_mul_add_three` (`Solution.lean`): for every prime `p ≥ 5`, `¬ IsGroupDeterminant p (-((p : ℤ)^(2*p + 3)))`.

## File inventory

- `Defs.lean`: defines `MetacyclicGroup p`, proves the group axioms, generator orders and conjugation relation, defines `groupMatrix`, `groupDet`, `IsGroupDeterminant`, `abelianSum`, `aug`, and `thetaVal`.
- `FrobeniusFactorization.lean`: constructs `LineP p`, `charLineVal`, the degree-`p` matrices `matT`, `matU`, `degPRep`, and `deltaVal`, and proves `p_sq_mul_thetaVal_eq` and `frobenius_factorization`.
- `NewtonTraceCongruence.lean`: establishes `π`-arithmetic in `CycInt p`, the crossed-product order `InLambda` and `normTrace`, matrix Newton identities via upper-triangularization, the 4-line pairing congruence `p_sq_dvd_det_sub_normTrace_pow`, the cyclic-orbit divisibility lemma, and `piElem_pow_prime_dvd_deltaVal_sub`.
- `WolstenholmeGaloisLog.lean`: proves Wolstenholme's theorem `wolstenholme_choose_two_mul`, exact trace formulas for `π^n`, `p_pow_four_dvd_trace_piElem_sq_mul_pow`, exact Kronecker unit trace vanishing `trace_piElem_mul_unit_pow_eq_zero`, and the boundary unit-shift theorem `p_dvd_of_piElem_pow_prime_dvd_unit_shift`.
- `MainTheorems.lean`: proves the divisibility threshold `dvd_pow_two_mul_add_three_of_dvd_groupDet` and the exclusion theorems `not_isGroupDeterminant_pow_two_mul_add_three` and `not_isGroupDeterminant_neg_pow_two_mul_add_three`.
- `Statement.lean`: core definitions (`MetacyclicGroup p`, `groupMatrix`, `groupDet`, `IsGroupDeterminant`) and all five headline `Claim.*` propositions.
- `Solution.lean`: proves `metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved`, `metacyclicGroupDeterminantDivisibilityThreshold_proved`, `dvd_pow_two_mul_add_three_of_dvd_groupDet`, `not_isGroupDeterminant_pow_two_mul_add_three`, and `not_isGroupDeterminant_neg_pow_two_mul_add_three`.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.MetacyclicGroupDeterminants.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/MetacyclicGroupDeterminants/*.lean
```

module

public import TruthMines.Results.ToeplitzSpectralValueJumps.CubicCounterexample
public import TruthMines.Results.ToeplitzSpectralValueJumps.ConnectedResolvent
public import TruthMines.Results.ToeplitzSpectralValueJumps.HoleSelection

/-!
# Sharp Bandwidth Threshold and Hole Selection for Toeplitz Spectral Value Jumps

This module bundles the three main theorems formalized from
`experiments/toeplitz-spectral-value-jumps/README.md`:

1. **`cubic_bgConjecture23_counterexample`** and **`cubic_orthogonalProjection_counterexample`**:
   For the cubic polynomial `a(z) = (z + 11/10)^3 + (z + 11/10)/16` of Laurent band span `3`,
   rank-one compact channels `cubicB`, `cubicC` (and orthogonal projections `P_{e₀}`, `P_v` with
   `v ⊥ e₀`) produce a positive locally constant transfer norm on the bounded resolvent component
   containing `0`, disproving Böttcher–Grudsky Conjecture 2.3. The structured spectral value sets
   `U_<(ε)` and `U_≤(ε)` jump from `K` to `K ∪ D_J` at one feedback threshold with Hausdorff
   distance at least `1 / 1000`.
2. **`sharp_bandSpan_3_threshold`**:
   Every banded half-line Toeplitz operator `T(a)` whose Laurent symbol is supported in `[-p, q]`
   with band span `p + q ≤ 2` has connected resolvent set and satisfies Böttcher–Grudsky
   Conjecture 2.3 for all compact-channel pairs `(B, C)`, whereas band span `3` admits a
   rank-one compact counterexample.
3. **`analytic_toeplitz_hole_selection_criterion`**:
   For every complex polynomial `a : Polynomial ℂ` and every bounded connected component `G` of
   `(σ(a(S)))ᶜ`, there exist rank-one compact channels with `C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}`
   on `(σ(a(S)))ᶜ`. Consequently, compact channels violating Conjecture 2.3 exist for `a(S)` if
   and only if `(σ(a(S)))ᶜ` is disconnected.
-/

set_option autoImplicit false

open scoped InnerProductSpace

@[expose] public section

namespace TruthMines.Results.ToeplitzSpectralValueJumps

/-! ## Exact Laurent band span of the cubic counterexample -/

/-- The cubic symbol `a(z) = (z + 11/10)^3 + (z + 11/10)/16` has Laurent support inside `[0, 3]`. -/
theorem laurentBandBound_cubicPoly :
    laurentBandBound (laurentOfPoly cubicPoly) 0 3 := by
  intro k hk
  have h := laurentBandBound_laurentOfPoly cubicPoly k hk
  have hdeg := cubicPoly_natDegree_le
  omega

/-- No Laurent window `[-p, q]` of band span `p + q ≤ 2` contains `laurentOfPoly cubicPoly`. -/
theorem bandSpan_cubicPoly_ge_3 {p q : ℕ}
    (hb : laurentBandBound (laurentOfPoly cubicPoly) p q) : 3 ≤ p + q := by
  by_contra hlt
  have hle : p + q ≤ 2 := by omega
  have hsat := satisfiesBGConjecture23_of_bandSpan_le_2 hb hle cubicB cubicC
    (Or.inl isCompactOperator_cubicB)
  rw [toeplitzOp_laurentOfPoly] at hsat
  exact not_satisfiesBGConjecture23_cubic hsat

/-! ## Bundled flagship theorems -/

/-- **Counterexample to Böttcher–Grudsky Conjecture 2.3 and exact spectral value set jump**:
for the cubic analytic Toeplitz operator `A = a(S)` with `a(z) = (z + 11/10)^3 + (z + 11/10)/16`
(Laurent band span `3`) and rank-one compact channels `cubicB`, `cubicC`:
- `C (A - λI)⁻¹ B = 1_{D_J}(λ) • P_{e₀}` on `(σ(A))ᶜ`, violating Conjecture 2.3;
- `U_<(ε) = U_≤(ε) = K` for `0 < ε < 1`, `U_<(1) = K` and `U_≤(1) = K ∪ D_J`, and
  `U_<(ε) = U_≤(ε) = K ∪ D_J` for `ε > 1`;
- both `K` and `K ∪ D_J` are compact, with Hausdorff jump `≥ 1 / 1000`. -/
theorem cubic_bgConjecture23_counterexample :
    laurentBandBound (laurentOfPoly cubicPoly) 0 3 ∧
    IsCompactOperator cubicB ∧
    IsCompactOperator cubicC ∧
    (∀ lam ∈ cubicSpecᶜ,
      transferOp (toeplitzPolyOp cubicPoly) cubicB cubicC lam =
        Set.indicator loopInterior (fun _ => (1 : ℂ)) lam • projE0) ∧
    ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) cubicB cubicC ∧
    ((∀ ε : ℝ, 0 < ε → ε < 1 →
      spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC ε = cubicSpec ∧
      spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC ε = cubicSpec) ∧
    (spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC 1 = cubicSpec ∧
      spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC 1 =
        cubicSpec ∪ loopInterior) ∧
    (∀ ε : ℝ, 1 < ε →
      spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC ε =
        cubicSpec ∪ loopInterior ∧
      spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC ε =
        cubicSpec ∪ loopInterior)) ∧
    (1 / 1000 : ℝ) ≤ Metric.hausdorffDist cubicSpec (cubicSpec ∪ loopInterior) ∧
    IsCompact cubicSpec ∧
    IsCompact (cubicSpec ∪ loopInterior) :=
  ⟨laurentBandBound_cubicPoly, isCompactOperator_cubicB, isCompactOperator_cubicC,
    fun _ hlam => transferOp_cubic_eq hlam, not_satisfiesBGConjecture23_cubic,
    spectralValueSets_cubic_table, hausdorffDist_cubic_jump_ge, isCompact_cubicSpec,
    isCompact_cubicSpec_union_loopInterior⟩

/-- **Orthogonal-projection realization of the cubic counterexample**:
with `B = P_{e₀}` and `C = P_v` where `v = cubicRieszVec ≠ 0` and `v ⊥ e₀`, both channels are
rank-one orthogonal projections (hence compact), `‖P_v (A - λI)⁻¹ P_{e₀}‖ = 1_{D_J}(λ) / ‖v‖`
on `(σ(A))ᶜ`, Conjecture 2.3 fails, and the spectral value sets jump from `K` to `K ∪ D_J` at
feedback radius `‖v‖`. -/
theorem cubic_orthogonalProjection_counterexample :
    cubicRieszVec ≠ 0 ∧
    ⟪cubicRieszVec, e0⟫_ℂ = 0 ∧
    IsCompactOperator cubicB ∧
    IsCompactOperator cubicCProj ∧
    cubicB = (Submodule.span ℂ ({e0} : Set Ell2Nat)).starProjection ∧
    cubicCProj = (Submodule.span ℂ ({cubicRieszVec} : Set Ell2Nat)).starProjection ∧
    (∀ lam ∈ cubicSpecᶜ,
      ‖transferOp (toeplitzPolyOp cubicPoly) cubicB cubicCProj lam‖ =
        Set.indicator loopInterior (fun _ => (‖cubicRieszVec‖)⁻¹) lam) ∧
    ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) cubicB cubicCProj ∧
    (∀ ε : ℝ, 0 < ε → ∀ lam : ℂ,
      lam ∈ spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicCProj ε ↔
        lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖cubicRieszVec‖ < ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ lam : ℂ,
      lam ∈ spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicCProj ε ↔
        lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖cubicRieszVec‖ ≤ ε)) :=
  ⟨cubicRieszVec_ne_zero, inner_cubicRieszVec_e0, isCompactOperator_cubicB,
    isCompactOperator_cubicCProj, projOnVec_eq_starProjection e0,
    projOnVec_eq_starProjection cubicRieszVec, fun _ hlam => norm_transferOp_cubicProj_eq hlam,
    not_satisfiesBGConjecture23_cubicProj,
    fun _ hε => mem_spectralValueSetOpen_cubicProj_iff hε,
    fun _ hε => mem_spectralValueSetClosed_cubicProj_iff hε⟩

/-- **Sharpness of Laurent band span 3**:
1. Every banded half-line Toeplitz operator `T(a)` with Laurent support in `[-p, q]` and band
   span `p + q ≤ 2` has connected resolvent set and satisfies Böttcher–Grudsky Conjecture 2.3 for
   every pair of bounded channels `(B, C)` with at least one compact member.
2. Band span `3` admits a rank-one compact counterexample. -/
theorem sharp_bandSpan_3_threshold :
    (∀ (a : ℤ →₀ ℂ) (p q : ℕ), laurentBandBound a p q → p + q ≤ 2 →
      IsConnected (spectrum ℂ (toeplitzOp a))ᶜ ∧
      ∀ (B C : Ell2Nat →L[ℂ] Ell2Nat),
        (IsCompactOperator B ∨ IsCompactOperator C) →
        SatisfiesBGConjecture23 (toeplitzOp a) B C) ∧
    (∃ (a : ℤ →₀ ℂ), laurentBandBound a 0 3 ∧
      ∃ (B C : Ell2Nat →L[ℂ] Ell2Nat),
        IsCompactOperator B ∧ IsCompactOperator C ∧
        ¬ SatisfiesBGConjecture23 (toeplitzOp a) B C) := by
  refine ⟨fun a p q ha hpq =>
      ⟨isConnected_resolventSet_of_bandSpan_le_2 ha hpq,
        fun B C hcomp => satisfiesBGConjecture23_of_bandSpan_le_2 ha hpq B C hcomp⟩,
    ⟨laurentOfPoly cubicPoly, laurentBandBound_cubicPoly, cubicB, cubicC,
      isCompactOperator_cubicB, isCompactOperator_cubicC, ?_⟩⟩
  rw [toeplitzOp_laurentOfPoly]
  exact not_satisfiesBGConjecture23_cubic

/-- **Single-hole selection and exact criterion for analytic polynomial Toeplitz operators**:
for every complex polynomial `a : Polynomial ℂ`:
1. every bounded connected component `G` of `(σ(a(S)))ᶜ` is selected individually by rank-one
   compact channels `B = P_{e₀}` and `C = rankOneOp e₀ L`, giving
   `C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}` on `(σ(a(S)))ᶜ`;
2. compact channels violating Böttcher–Grudsky Conjecture 2.3 exist for `a(S)` if and only if
   `(σ(a(S)))ᶜ` is disconnected. -/
theorem analytic_toeplitz_hole_selection_criterion (a : Polynomial ℂ) :
    (∀ lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ,
      Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀) →
      ∃ L : Ell2Nat →L[ℂ] ℂ,
        let B : Ell2Nat →L[ℂ] Ell2Nat := projE0
        let C : Ell2Nat →L[ℂ] Ell2Nat := rankOneOp e0 L
        IsCompactOperator B ∧ IsCompactOperator C ∧
        ∀ lam ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ,
          transferOp (toeplitzPolyOp a) B C lam =
            (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀).indicator
              (fun _ => (1 : ℂ)) lam • projE0) ∧
    ((∃ B C : Ell2Nat →L[ℂ] Ell2Nat,
        (IsCompactOperator B ∨ IsCompactOperator C) ∧
        ¬ SatisfiesBGConjecture23 (toeplitzPolyOp a) B C) ↔
      ¬ IsConnected (spectrum ℂ (toeplitzPolyOp a))ᶜ) :=
  ⟨fun _ hlam₀ hG_bdd => exists_rankOne_compact_hole_selector a hlam₀ hG_bdd,
    exists_compact_counterexample_iff_not_isConnected_resolventSet a⟩

end TruthMines.Results.ToeplitzSpectralValueJumps

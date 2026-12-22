module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffinePointCoordinates
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Proper affine x-coordinate and reciprocal coordinate at infinity

These are coordinate statements on the native elliptic curve. Properness
of the affine x-coordinate makes its reciprocal tend to zero at infinity.
The reverse limit criterion additionally excludes affine x-coordinate zero.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open Set Filter WeierstrassCurve
open scoped Classical Matrix Topology

variable {F : Type*} [NormedField F] (W : WeierstrassCurve F)

section Proper

variable [ProperSpace F]

omit [ProperSpace F] in
private theorem norm_y_le (R : ℝ) (hR : 0 ≤ R) {x y : F}
    (hx : ‖x‖ ≤ R) (hEq : W.toAffine.Equation x y) :
    ‖y‖ ≤ max 1 ((‖W.a₁‖ * R + ‖W.a₃‖) +
      (R ^ 3 + ‖W.a₂‖ * R ^ 2 + ‖W.a₄‖ * R + ‖W.a₆‖)) := by
  let A := ‖W.a₁‖ * R + ‖W.a₃‖
  let B := R ^ 3 + ‖W.a₂‖ * R ^ 2 + ‖W.a₄‖ * R + ‖W.a₆‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let f := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  let g := W.a₁ * x * y + W.a₃ * y
  have hY : y ^ 2 = f - g := by
    have he := (Affine.equation_iff x y).mp hEq
    change y ^ 2 + W.a₁ * x * y + W.a₃ * y = f at he
    dsimp [g]
    linear_combination he
  have hF : ‖f‖ ≤ B := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have h₃ := pow_le_pow_left₀ (norm_nonneg x) hx 3
    calc
      ‖f‖ ≤ ‖x ^ 3‖ + ‖W.a₂ * x ^ 2‖ + ‖W.a₄ * x‖ + ‖W.a₆‖ := by
        dsimp [f]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ B := by
        dsimp [B]
        simp only [norm_mul, norm_pow]
        exact add_le_add (add_le_add
          (add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) le_rfl
  have hG : ‖g‖ ≤ A * ‖y‖ := by
    calc
      ‖g‖ ≤ ‖W.a₁ * x * y‖ + ‖W.a₃ * y‖ := norm_add_le _ _
      _ ≤ A * ‖y‖ := by
        dsimp [A]
        simp only [norm_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) le_rfl) (norm_nonneg _)
  have hS : ‖y‖ ^ 2 ≤ B + A * ‖y‖ := by
    rw [← norm_pow, hY]
    exact (norm_sub_le _ _).trans (add_le_add hF hG)
  change ‖y‖ ≤ max 1 (A + B)
  by_cases hy : ‖y‖ ≤ 1
  · exact hy.trans (le_max_left _ _)
  · have hOne : 1 ≤ ‖y‖ := (not_le.mp hy).le
    have hPos : 0 < ‖y‖ := zero_lt_one.trans_le hOne
    have hEst : ‖y‖ * ‖y‖ ≤ (A + B) * ‖y‖ := by
      rw [← pow_two, add_mul]
      exact hS.trans (by
        rw [add_comm B]
        exact add_le_add le_rfl (le_mul_of_one_le_right hB hOne))
    exact ((mul_le_mul_iff_of_pos_right hPos).mp hEst).trans (le_max_right _ _)

/-- The projection onto the x-coordinate is proper on the actual affine locus. -/
theorem nativeAffineX_isProperMap :
    IsProperMap (fun P : NativeAffineLocus W ↦ P.val.1) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_fst.comp continuous_subtype_val, ?_⟩
  intro s hs
  obtain ⟨R', hR'⟩ := hs.bddAbove_image (continuous_norm : Continuous (fun x : F ↦ ‖x‖)).continuousOn
  let R := max 0 R'
  let M := max 1 ((‖W.a₁‖ * R + ‖W.a₃‖) +
    (R ^ 3 + ‖W.a₂‖ * R ^ 2 + ‖W.a₄‖ * R + ‖W.a₆‖))
  let S : Set (F × F) := Prod.fst ⁻¹' s ∩ {P | W.toAffine.Equation P.1 P.2}
  have hS : IsClosed S := (hs.isClosed.preimage continuous_fst).inter (nativeAffineLocus_isClosed W)
  have hBound : S ⊆ s ×ˢ Metric.closedBall 0 M := by
    intro P hP
    have hmem : P.1 ∈ s := hP.1
    have hx : ‖P.1‖ ≤ R := (hR' (Set.mem_image_of_mem _ hmem)).trans (le_max_right _ _)
    refine ⟨hmem, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact norm_y_le W R (le_max_left _ _) hx hP.2
  have hCompact := (hs.prod (isCompact_closedBall (0 : F) M)).of_isClosed_subset hS hBound
  have hPre : IsCompact ((Subtype.val : NativeAffineLocus W → F × F) ⁻¹' S) :=
    (nativeAffineLocus_isClosed W).isClosedEmbedding_subtypeVal.isCompact_preimage hCompact
  have heq : ((fun P : NativeAffineLocus W ↦ P.val.1) ⁻¹' s) =
      ((Subtype.val : NativeAffineLocus W → F × F) ⁻¹' S) := by
    ext P
    exact ⟨fun hP ↦ ⟨hP, P.property⟩, fun hP ↦ hP.1⟩
  rw [heq]
  exact hPre

/-- Properness extends the x-coordinate continuously to the point at infinity. -/
theorem nativeAffineX_onePoint_continuous :
    Continuous (OnePoint.map (fun P : NativeAffineLocus W ↦ P.val.1)) := by
  have hp := (isProperMap_iff_tendsto_cocompact.mp (nativeAffineX_isProperMap W))
  refine OnePoint.continuous_map hp.1 ?_
  simpa only [coclosedCompact_eq_cocompact] using hp.2

end Proper

section Points

variable [W.IsElliptic]
local notation "G" => W.toAffine.Point

/-- The x-coordinate on the affine part, extended by infinity at the identity. -/
def nativePointCompactifiedX (P : G) : OnePoint F :=
  OnePoint.map (fun Q : NativeAffineLocus W ↦ Q.val.1) (nativePointAffineCompactificationEquiv W P)

/-- The reciprocal x-coordinate. Its value at the identity is zero.
Finite points with x-coordinate zero are not in the reciprocal chart. -/
noncomputable def nativePointReciprocalX (P : G) : F := P.xRep 1 / P.xRep 0

/-- The homogeneous representative in the reciprocal x-chart. -/
noncomputable def nativePointInfinityRep (P : G) : Fin 2 → F := ![1, nativePointReciprocalX W P]

omit [W.IsElliptic] in
/-- The infinity-chart representative differs by a nonzero scale wherever
the first component of the native representative is nonzero. -/
theorem nativePointInfinityRep_eq_smul {P : G} (h : P.xRep 0 ≠ 0) :
    nativePointInfinityRep W P = (P.xRep 0)⁻¹ • P.xRep := by
  ext i : 1
  fin_cases i
  · simp [nativePointInfinityRep, Pi.smul_apply, smul_eq_mul, h]
  · simp [nativePointInfinityRep, nativePointReciprocalX, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

omit [W.IsElliptic] in
@[simp]
theorem nativePointInfinityRep_zero :
    nativePointInfinityRep W (0 : G) = (0 : G).xRep := by
  ext i : 1
  fin_cases i
  · rfl
  · change (0 : F) / 1 = 0
    exact zero_div _

/-- The affine compactification equivalence induces the ordinary point topology. -/
theorem nativePointAffineCompactification_isInducing :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Topology.IsInducing (nativePointAffineCompactificationEquiv W) := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  exact ⟨rfl⟩

/-- The actual point type with its coordinate topology is homeomorphic to
the one-point compactification of its ordinary affine equation locus. -/
def nativePointAffineCompactificationHomeomorph :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    G ≃ₜ OnePoint (NativeAffineLocus W) := by
  letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
  exact (nativePointAffineCompactificationEquiv W).toHomeomorphOfIsInducing
    (nativePointAffineCompactification_isInducing W)

/-- The ordinary point topology is compact. -/
theorem nativePointAffineCompactification_compactSpace :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    CompactSpace G := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let e := nativePointAffineCompactificationHomeomorph W
  refine ⟨?_⟩
  rw [← e.symm.surjective.range_eq]
  exact isCompact_range e.symm.continuous

/-- Ordinary affine coordinates are continuous at every point of the affine chart. -/
theorem nativeAffineCoordinates_continuousAt (P : G) (hP : P ≠ 0) :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    ContinuousAt (nativeAffineCoordinates W) P := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let chart (Q : OnePoint (NativeAffineLocus W)) : F × F := Q.elim (0, 0) Subtype.val
  have hEq : nativeAffineCoordinates W = chart ∘ nativePointAffineCompactificationEquiv W := by
    funext Q
    cases Q <;> rfl
  rw [hEq]
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    let Q : NativeAffineLocus W := ⟨(x, y), h.1⟩
    have hc : ContinuousAt chart (Q : OnePoint (NativeAffineLocus W)) :=
      OnePoint.continuousAt_coe.mpr continuous_subtype_val.continuousAt
    have he : ContinuousAt (nativePointAffineCompactificationEquiv W) (Affine.Point.some x y h) :=
      (nativePointAffineCompactification_isInducing W).continuous.continuousAt
    exact hc.tendsto.comp he.tendsto

/-- The compactified x-coordinate is continuous in the usual coordinate topology. -/
theorem nativePointCompactifiedX_continuous [ProperSpace F] :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Continuous (nativePointCompactifiedX W) := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  exact (nativeAffineX_onePoint_continuous W).comp (nativePointAffineCompactification_isInducing W).continuous

private def onePointInv (a : OnePoint F) : F := a.elim 0 Inv.inv

private theorem onePointInv_continuousAt_infty [ProperSpace F] :
    ContinuousAt (onePointInv : OnePoint F → F) OnePoint.infty := by
  change Tendsto (onePointInv : OnePoint F → F) (𝓝 OnePoint.infty) (𝓝 (0 : F))
  refine Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)
  let B := Metric.closedBall (0 : F) ε⁻¹
  have hB : IsClosed B ∧ IsCompact B := ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  filter_upwards [OnePoint.hasBasis_nhds_infty.mem_of_mem hB] with P hP
  rcases hP with ⟨x, hx, rfl⟩ | hP
  · have hx' : ε⁻¹ < ‖x‖ := by
      apply lt_of_not_ge
      simpa only [B, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hx
    change dist x⁻¹ (0 : F) < ε
    rw [dist_zero_right, norm_inv]
    simpa only [one_div, inv_inv] using one_div_lt_one_div_of_lt (inv_pos.mpr hε) hx'
  · obtain rfl := hP
    simpa [onePointInv] using hε

/-- The reciprocal x-coordinate is continuous at the identity. -/
theorem nativePointReciprocalX_continuousAt_zero [ProperSpace F] :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    ContinuousAt (nativePointReciprocalX W) 0 := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  have hEq : nativePointReciprocalX W = onePointInv ∘ nativePointCompactifiedX W := by
    funext P
    cases P with
    | zero =>
      change (0 : F) / 1 = 0
      exact zero_div _
    | some x y h => simp [nativePointReciprocalX, nativePointCompactifiedX, nativePointAffineCompactificationEquiv, onePointInv, one_div]
  rw [hEq]
  have hInv : ContinuousAt onePointInv (nativePointCompactifiedX W (0 : G)) :=
    onePointInv_continuousAt_infty
  exact hInv.tendsto.comp (nativePointCompactifiedX_continuous W).continuousAt.tendsto

/-- In the reciprocal chart, reciprocal x tending to zero forces the actual
points to tend to the identity. No properness assumption is needed in
this direction: the x projection is bounded on each compact affine set. -/
theorem nativePoint_tendsto_zero_of_reciprocalX {β : Type*} {l : Filter β} {P : β → G}
    (hNZ : ∀ᶠ i in l, (P i).xRep 0 ≠ 0)
    (hRec : Tendsto (fun i ↦ nativePointReciprocalX W (P i)) l (𝓝 0)) :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Tendsto P l (𝓝 (0 : G)) := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  apply (nativePointAffineCompactification_isInducing W).tendsto_nhds_iff.mpr
  change Tendsto (fun i ↦ nativePointAffineCompactificationEquiv W (P i)) l
    (𝓝 (OnePoint.infty : OnePoint (NativeAffineLocus W)))
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr ?_
  intro s hs
  let xNorm (Q : NativeAffineLocus W) : ℝ := ‖Q.val.1‖
  have hxNorm : Continuous xNorm := by unfold xNorm; fun_prop
  obtain ⟨C, hC⟩ := hs.2.bddAbove_image hxNorm.continuousOn
  have hCpos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hNorm : Tendsto (fun i ↦ ‖nativePointReciprocalX W (P i)‖) l (𝓝 0) := by
    simpa only [norm_zero] using hRec.norm
  filter_upwards [hNZ, hNorm.eventually (Iio_mem_nhds (inv_pos.mpr hCpos))] with i hi hSmall
  cases hP : P i with
  | zero => exact Or.inr rfl
  | some x y h =>
    let Q : NativeAffineLocus W := ⟨(x, y), h.1⟩
    have hx : x ≠ 0 := by simpa [hP] using hi
    have hSmall' : ‖x‖⁻¹ < (max C 1)⁻¹ := by
      simpa [hP, nativePointReciprocalX, one_div, norm_inv] using hSmall
    have hOut : Q ∉ s := by
      intro hQ
      have hxC : ‖x‖ ≤ C := hC (Set.mem_image_of_mem xNorm hQ)
      exact (not_lt_of_ge (inv_anti₀ (norm_pos_iff.mpr hx) (hxC.trans (le_max_left _ _)))) hSmall'
    exact Or.inl ⟨Q, hOut, rfl⟩

/-- The affine chart is an open neighborhood of every nonidentity point. -/
theorem nativePoint_eventually_ne_identity (P₀ : G) (h₀ : P₀ ≠ 0) :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    ∀ᶠ P in 𝓝 P₀, P ≠ 0 := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let e := nativePointAffineCompactificationEquiv W
  have he₀ : e P₀ ≠ (OnePoint.infty : OnePoint (NativeAffineLocus W)) := by
    intro he
    exact h₀ (e.injective he)
  have hNear := (nativePointAffineCompactification_isInducing W).continuous.continuousAt.tendsto.eventually
    (isOpen_compl_singleton.mem_nhds he₀)
  filter_upwards [hNear] with P hP
  intro hp
  subst P
  exact hP rfl

/-- On the affine chart, both components of the native x-representative
are continuous. -/
theorem nativePoint_xRep_continuousAt (P₀ : G) (h₀ : P₀ ≠ 0) (i : Fin 2) :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    ContinuousAt (fun P : G ↦ P.xRep i) P₀ := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  fin_cases i
  · refine (nativeAffineCoordinates_continuousAt W P₀ h₀).fst.congr ?_
    filter_upwards [nativePoint_eventually_ne_identity W P₀ h₀] with P hP
    cases P with
    | zero => exact (hP rfl).elim
    | some => rfl
  · refine (continuousAt_const : ContinuousAt (fun _ : G ↦ (1 : F)) P₀).congr ?_
    filter_upwards [nativePoint_eventually_ne_identity W P₀ h₀] with P hP
    cases P with
    | zero => exact (hP rfl).elim
    | some => rfl

/-- In a neighborhood of the identity the reciprocal x-chart is valid. -/
theorem nativePoint_eventually_xRep0_ne_zero [ProperSpace F] :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    ∀ᶠ P in 𝓝 (0 : G), P.xRep 0 ≠ 0 := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let X := nativePointCompactifiedX W
  have hX : ContinuousAt X (0 : G) := (nativePointCompactifiedX_continuous W).continuousAt
  have h₀ : X (0 : G) ≠ ((0 : F) : OnePoint F) := by
    change (OnePoint.infty : OnePoint F) ≠ ↑(0 : F)
    simp
  filter_upwards [hX.tendsto.eventually (isOpen_compl_singleton.mem_nhds h₀)] with P hP
  cases P with
  | zero =>
    change (1 : F) ≠ 0
    exact one_ne_zero
  | some x y h =>
    change x ≠ 0
    simpa [X, nativePointCompactifiedX, nativePointAffineCompactificationEquiv] using hP

/-- Convergence of affine coordinates of eventually affine points yields
convergence in the actual point topology at an affine target. -/
theorem nativePoint_tendsto_of_affineCoordinates {β : Type*} {l : Filter β} {P : β → G}
    {Q : G} (hQ : Q ≠ 0) (hP : ∀ᶠ i in l, P i ≠ 0)
    (hCoords : Tendsto (fun i ↦ nativeAffineCoordinates W (P i)) l
      (𝓝 (nativeAffineCoordinates W Q))) :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Tendsto P l (𝓝 Q) := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    let q : NativeAffineLocus W := ⟨(x, y), h.1⟩
    let chart (R : G) : NativeAffineLocus W := match R with
      | .zero => q
      | .some a b he => ⟨(a, b), he.1⟩
    have ht : Tendsto (fun i ↦ chart (P i)) l (𝓝 q) := by
      apply Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
      refine hCoords.congr' ?_
      filter_upwards [hP] with i hi
      cases hE : P i with
      | zero => exact (hi hE).elim
      | some a b he => simp [chart, hE, nativeAffineCoordinates]
    apply (nativePointAffineCompactification_isInducing W).tendsto_nhds_iff.mpr
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp ht).congr' ?_
    filter_upwards [hP] with i hi
    cases hE : P i with
    | zero => exact (hi hE).elim
    | some a b he => simp [chart, hE, nativePointAffineCompactificationEquiv]

end Points

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end

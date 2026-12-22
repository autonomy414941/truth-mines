module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FinitePlacePointTopology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineTranslation

/-!
# Affine charts of the finite-place elliptic point group

The identity disc is open in the native metric. Near any affine point,
the affine coordinates are continuous by the secant formulas with the
negative powers of the formal parameter canceled.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers residue_eq_zero_iff_norm)
open Set Filter
open scoped Classical Padic Topology

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K

variable (W : WeierstrassCurve v.place.Completion)
  [W.IsElliptic] [W.IsMinimal (integers v.place.Completion)]
local notation "G" => W.toAffine.Point

local instance gMetric : MetricSpace G := finitePlacePointMetric v W
local instance gAddTopology : IsTopologicalAddGroup G :=
  finitePlacePointMetric_topologicalGroup v W

/-- The native formal disc is the open unit ball in the compact point metric. -/
theorem finitePlaceFormalDisc_eq_ball :
    letI : MetricSpace G := finitePlacePointMetric v W
    (placeNativeFormalDisc v W : Set G) = Metric.ball 0 1 := by
  ext P
  change P ∈ placeNativeFormalDisc v W ↔ dist P 0 < 1
  change P ∈ placeNativeFormalDisc v W ↔ finitePlacePointDist v W P 0 < 1
  unfold finitePlacePointDist
  rw [sub_zero]
  by_cases hP : P ∈ placeNativeFormalDisc v W
  · rw [ite_eq_left hP]
    have h := (nativeProjectiveSpecializesInfinity_iff W P).mp hP
    exact ⟨fun _ ↦ (nativeChart_small_fixed W h).1, fun _ ↦ hP⟩
  · simp [hP]

/-- The formal parameter covers the maximal ideal, written as the open
unit ball in the actual completion. Together with the isometry, this
identifies the open identity disc with the usual local parameter chart. -/
theorem finitePlaceFormalDisc_nativeZ_range :
    Set.range (fun P : placeNativeFormalDisc v W ↦ nativeZ W P.val) = Metric.ball (0 : K) 1 := by
  ext t
  constructor
  · rintro ⟨P, rfl⟩
    have hP : nativeProjectiveSpecializesInfinity W P.val := P.property
    have hn := (nativeChart_small_fixed W ((nativeProjectiveSpecializesInfinity_iff W P.val).mp hP)).1
    exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hn)
  · intro ht
    have hnorm : ‖t‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    let T : O := ⟨t, mem_integers.mpr hnorm.le⟩
    have hT : T ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.residue_eq_zero_iff T).mp ((residue_eq_zero_iff_norm (x := T)).mpr hnorm)
    obtain ⟨P, hP, hZ⟩ := (nativeSpecializationKernel_parameter W T hT).exists
    exact ⟨⟨P, hP⟩, hZ⟩

/-- The formal parameter is continuous at the identity in the native point metric. -/
theorem finitePlaceNativeZ_continuousAt_zero :
    letI : MetricSpace G := finitePlacePointMetric v W
    ContinuousAt (nativeZ W) (0 : G) := by
  change Tendsto (nativeZ W) (𝓝 (0 : G)) (𝓝 (nativeZ W 0))
  rw [show nativeZ W 0 = 0 from rfl]
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : G) (lt_min zero_lt_one hε)] with P hP
  have hd : dist P 0 < min 1 ε := hP
  have hB : P ∈ Metric.ball (0 : G) 1 := (lt_min_iff.mp hd).1
  have h₁ : P ∈ placeNativeFormalDisc v W := by
    change P ∈ (placeNativeFormalDisc v W : Set G)
    rwa [finitePlaceFormalDisc_eq_ball]
  have hEq : dist P 0 = ‖nativeZ W P‖ := by
    change finitePlacePointDist v W P 0 = _
    unfold finitePlacePointDist
    rw [sub_zero, ite_eq_left h₁]
  rw [dist_zero_right, ← hEq]
  exact (lt_min_iff.mp hd).2

/-- The usual affine coordinate pair is continuous away from the identity.
The proof applies to singular reduction as well as the smooth subgroup. -/
theorem finitePlaceAffineCoordinates_continuousOn :
    letI : MetricSpace G := finitePlacePointMetric v W
    ContinuousOn (nativeAffineCoordinates W) ({0}ᶜ : Set G) := by
  intro P hP
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    let P : G := Affine.Point.some x y h
    let Q (R : G) := R - P
    have hQ : Tendsto Q (𝓝 P) (𝓝 0) := by
      have hc : ContinuousAt Q P := continuous_id.continuousAt.sub continuous_const.continuousAt
      simpa [Q] using hc.tendsto
    have hNear : ∀ᶠ R in 𝓝 P, nativeProjectiveSpecializesInfinity W (Q R) := by
      filter_upwards [hQ.eventually (Metric.ball_mem_nhds (0 : G) one_pos)] with R hR
      change Q R ∈ (placeNativeFormalDisc v W : Set G)
      rwa [finitePlaceFormalDisc_eq_ball]
    have hParam : Tendsto (fun R ↦ nativeZ W (Q R)) (𝓝 P) (𝓝 0) := by
      simpa [Function.comp_def, nativeZ] using (finitePlaceNativeZ_continuousAt_zero v W).tendsto.comp hQ
    apply ContinuousAt.continuousWithinAt
    have hLimit := tendsto_nativeAffineCoords_add_of_nativeZ_tendsto_zero W h hNear hParam
    have hEq (R : G) : Affine.Point.some x y h + Q R = R := by
      change P + (R - P) = R
      abel
    simp_rw [hEq] at hLimit
    exact hLimit

private theorem finitePlacePointAffineCompactification_continuousAt_zero :
    ContinuousAt (nativePointAffineCompactificationEquiv W) 0 := by
  change Tendsto (nativePointAffineCompactificationEquiv W) (𝓝 (0 : G))
    (𝓝 (OnePoint.infty : OnePoint (NativeAffineLocus W)))
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr ?_
  intro s hs
  let yNorm (P : NativeAffineLocus W) : ℝ := ‖P.val.2‖
  have hyNorm : Continuous yNorm := by unfold yNorm; fun_prop
  obtain ⟨C, hC⟩ := hs.2.bddAbove_image hyNorm.continuousOn
  have hCpos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hSmall : ∀ᶠ P in 𝓝 (0 : G), ‖nativeZ W P‖ ^ 3 < (max C 1)⁻¹ := by
    have hZ : Tendsto (fun P : G ↦ ‖nativeZ W P‖ ^ 3) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : K ↦ ‖t‖ ^ 3) 0 := by fun_prop
      have ht : Tendsto (nativeZ W) (𝓝 (0 : G)) (𝓝 (0 : K)) := by
        simpa only [nativeZ] using (finitePlaceNativeZ_continuousAt_zero v W).tendsto
      simpa [Function.comp_def] using hc.tendsto.comp ht
    exact hZ.eventually (Iio_mem_nhds (inv_pos.mpr hCpos))
  filter_upwards [Metric.ball_mem_nhds (0 : G) one_pos, hSmall] with P hP hnear
  have hDisc : P ∈ placeNativeFormalDisc v W := by
    change P ∈ (placeNativeFormalDisc v W : Set G)
    rwa [finitePlaceFormalDisc_eq_ball]
  cases P with
  | zero => exact Or.inr rfl
  | some x y h =>
    let Q : NativeAffineLocus W := ⟨(x, y), h.1⟩
    have hS : nativeProjectiveSpecializesInfinity W (Affine.Point.some x y h) := hDisc
    have hR := (nativeProjectiveSpecializesInfinity_iff W _).mp hS
    have hyPos : 0 < ‖y‖ := zero_lt_one.trans (reduces_infinity_affine_iff.mp hR).1
    have hNorm : ‖y‖⁻¹ = ‖nativeZ W (Affine.Point.some x y h)‖ ^ 3 := by
      simpa only [nativeW, norm_neg, norm_inv] using
        nativeW_norm_of_reducesInfinity W (normIntegral_of_isIntegral W) hR
    have hOut : Q ∉ s := by
      intro hQ
      have hYC' : ‖y‖ ≤ C := hC (Set.mem_image_of_mem yNorm hQ)
      have hYC : ‖y‖ ≤ max C 1 := hYC'.trans (le_max_left _ _)
      rw [← hNorm] at hnear
      exact (not_lt_of_ge (inv_anti₀ hyPos hYC)) hnear
    exact Or.inl ⟨Q, hOut, rfl⟩

private theorem finitePlacePointAffineCompactification_continuousOn :
    ContinuousOn (nativePointAffineCompactificationEquiv W) ({0}ᶜ : Set G) := by
  have hAffine (P : {P : G // P ≠ 0}) :
      W.toAffine.Equation (nativeAffineCoordinates W P.val).1 (nativeAffineCoordinates W P.val).2 := by
    obtain ⟨P, hP⟩ := P
    cases P with
    | zero => exact (hP rfl).elim
    | some x y h => exact h.1
  let a (P : {P : G // P ≠ 0}) : NativeAffineLocus W := ⟨_, hAffine P⟩
  have hc : Continuous (fun P : {P : G // P ≠ 0} ↦ nativeAffineCoordinates W P.val) :=
    continuousOn_iff_continuous_domRestrict.mp (finitePlaceAffineCoordinates_continuousOn v W)
  have ha : Continuous a := hc.subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun P : {P : G // P ≠ 0} ↦ nativePointAffineCompactificationEquiv W P.val)
  convert OnePoint.continuous_coe.comp ha using 1
  funext P
  obtain ⟨P, hP⟩ := P
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h => rfl

/-- The actual coordinate map is continuous on the full finite-place curve. -/
theorem finitePlacePointAffineCompactification_continuous :
    letI : MetricSpace G := finitePlacePointMetric v W
    Continuous (nativePointAffineCompactificationEquiv W) := by
  refine continuous_iff_continuousAt.2 (fun P ↦ ?_)
  by_cases hP : P = 0
  · rw [hP]
    exact finitePlacePointAffineCompactification_continuousAt_zero v W
  · exact (finitePlacePointAffineCompactification_continuousOn v W).continuousAt
      (isOpen_compl_singleton.mem_nhds hP)

/-- The compact metric is the ordinary coordinate topology on the actual
finite-place Weierstrass curve: the closed affine locus carries the
subspace topology, and its one-point compactification adds the identity.
The homeomorphism is exactly the affine-coordinate/identity equivalence. -/
def finitePlacePointAffineHomeomorph :
    letI : MetricSpace G := finitePlacePointMetric v W
    G ≃ₜ OnePoint (NativeAffineLocus W) := by
  let : CompactSpace G := finitePlacePointMetric_compact v W
  let : LocallyCompactSpace (NativeAffineLocus W) := (nativeAffineLocus_isClosed W).locallyCompactSpace
  exact Continuous.homeoOfEquivCompactToT2 (finitePlacePointAffineCompactification_continuous v W)

@[simp]
theorem finitePlacePointAffineHomeomorph_toEquiv :
    (finitePlacePointAffineHomeomorph v W).toEquiv = nativePointAffineCompactificationEquiv W :=
  rfl

/-- The intrinsic finite-place point metric induces the ordinary topology
of the local Weierstrass curve. -/
theorem finitePlacePointTopology_eq_affineCompactification :
    letI : MetricSpace G := finitePlacePointMetric v W
    (inferInstance : TopologicalSpace G) = nativePointAffineCompactificationTopology W := by
  unfold nativePointAffineCompactificationTopology
  rw [← finitePlacePointAffineHomeomorph_toEquiv v W]
  exact (finitePlacePointAffineHomeomorph v W).isInducing.eq_induced

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end

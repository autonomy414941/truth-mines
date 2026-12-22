module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.GaugeMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Compatibility of the two smooth affine charts

A smooth residue disk is parameterized by a free affine coordinate when
the complementary partial derivative is a unit. Divided differences
show that the complementary-coordinate map is 1-Lipschitz, and that the
two chart coordinates on their overlap are related by an isometry.
This comparison is intrinsic to the residue disk, not an assertion
about the ambient Borel structure of the full point group.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open TruthMines.Core.NumberTheory.Arith.Local (integers norm_coe_le_one isUnit_iff_norm residue_eq_iff_norm)
open WeierstrassCurve IsLocalRing Set Metric TopologicalSpace MeasureTheory

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
local notation "O" => integers K

omit [CompleteSpace K] in
theorem affine_disk_distance_comparison (V : WeierstrassCurve O)
    {xbar ybar : ResidueField O} {x₁ y₁ x₂ y₂ : O}
    (hx₁ : residue O x₁ = xbar) (hx₂ : residue O x₂ = xbar)
    (hy₁ : residue O y₁ = ybar) (hy₂ : residue O y₂ = ybar)
    (hP₁ : V.toAffine.Equation x₁ y₁) (hP₂ : V.toAffine.Equation x₂ y₂) :
    (affineGradientY (V.map (residue O)) xbar ybar ≠ 0 →
      ‖(y₁ : K)-(y₂ : K)‖ ≤ ‖(x₁ : K)-(x₂ : K)‖) ∧
    (affineGradientX (V.map (residue O)) xbar ybar ≠ 0 →
      ‖(x₁ : K)-(x₂ : K)‖ ≤ ‖(y₁ : K)-(y₂ : K)‖) := by
  let A := V.a₁*y₁ - (x₁^2+x₁*x₂+x₂^2+V.a₂*(x₁+x₂)+V.a₄)
  let B := y₁+y₂+V.a₁*x₂+V.a₃
  have hA : residue O A = affineGradientX (V.map (residue O)) xbar ybar := by
    simp only [A,affineGradientX,map_sub,map_add,map_mul,map_pow,map_a₁,map_a₂,map_a₄,
      hx₁,hx₂,hy₁]
    ring
  have hB : residue O B = affineGradientY (V.map (residue O)) xbar ybar := by
    simp only [B,affineGradientY,map_add,map_mul,map_a₁,map_a₃,hx₂,hy₁,hy₂]
    ring
  have h₁ := (affineError_zero_iff V x₁ y₁).mpr hP₁
  have h₂ := (affineError_zero_iff V x₂ y₂).mpr hP₂
  have he : (x₁-x₂)*A = -((y₁-y₂)*B) := by
    dsimp only [A,B]
    unfold affineError at h₁ h₂
    linear_combination h₁-h₂
  have hn := congrArg (fun r : O => ‖(r : K)‖) he
  change ‖((x₁ : K)-(x₂ : K))*(A : K)‖ = ‖-(((y₁ : K)-(y₂ : K))*(B : K))‖ at hn
  rw [norm_neg,norm_mul,norm_mul] at hn
  constructor
  · intro h
    have hb : ‖(B : K)‖ = 1 := isUnit_iff_norm.mp <|
      (IsLocalRing.residue_ne_zero_iff_isUnit B).mp (hB.symm ▸ h)
    rw [hb, mul_one] at hn
    exact hn.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) (norm_coe_le_one A))
  · intro h
    have ha : ‖(A : K)‖ = 1 := isUnit_iff_norm.mp <|
      (IsLocalRing.residue_ne_zero_iff_isUnit A).mp (hA.symm ▸ h)
    rw [ha, mul_one] at hn
    exact hn.trans_le (mul_le_of_le_one_right (norm_nonneg _) (norm_coe_le_one B))

/-- Change from the x-coordinate to the y-coordinate on an actual affine
residue disk where both partial derivatives are units. -/
def affineChartCoordinateTransition (V : WeierstrassCurve O)
    {xbar ybar : ResidueField O} (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hx : affineGradientX (V.map (residue O)) xbar ybar ≠ 0)
    (hy : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) :
    {x : O // x ∈ residueFiber xbar} ≃ {y : O // y ∈ residueFiber ybar} :=
  (affineYChartEquiv V he hy).trans (affineXChartEquiv V he hx).symm

/-- When both complementary partial derivatives are units, coordinate
change on the residue disk is an isometry. -/
theorem affineChartCoordinateTransition_isometry (V : WeierstrassCurve O)
    {xbar ybar : ResidueField O} (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hx : affineGradientX (V.map (residue O)) xbar ybar ≠ 0)
    (hy : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) :
    Isometry (affineChartCoordinateTransition V he hx hy) := by
  apply Isometry.of_dist_eq
  intro x₁ x₂
  let y₁ := affineChosenY V he hy x₁.val
  let y₂ := affineChosenY V he hy x₂.val
  have p₁ := affineChosenY_spec V he hy x₁.val x₁.prop
  have p₂ := affineChosenY_spec V he hy x₂.val x₂.prop
  change dist (y₁ : K) (y₂ : K) = dist (x₁.val : K) (x₂.val : K)
  rw [dist_eq_norm,dist_eq_norm]
  have h := affine_disk_distance_comparison V x₁.prop x₂.prop p₁.1 p₂.1 p₁.2 p₂.2
  exact le_antisymm (h.1 hy) (h.2 hx)


local notation "C" r => {x : O // x ∈ residueFiber r}

omit [CompleteSpace K] in
private theorem image_residueBall {r : ResidueField O} (x : C r) (s : ℝ) :
    Subtype.val '' Metric.ball x s = Metric.ball x.val (min s 1) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h₁ : dist t.val x.val < s := ht
    have h₂ : dist t.val x.val < 1 := by
      rw [dist_eq_norm]
      exact residue_eq_iff_norm.mp (show residue O t.val = residue O x.val from
        t.prop.trans x.prop.symm)
    exact lt_min h₁ h₂
  · intro hy
    have h₁ : dist y x.val < s := (lt_min_iff.mp hy).1
    have h₂ : dist y x.val < 1 := (lt_min_iff.mp hy).2
    have hr : residue O y = r := calc
      _ = residue O x.val := residue_eq_iff_norm.mpr (by rwa [← dist_eq_norm])
      _ = r := x.prop
    exact ⟨⟨y,hr⟩,h₁,rfl⟩

omit [CompleteSpace K] in
private theorem residueFiber_isOpen (r : ResidueField O) :
    IsOpen (residueFiber r) := by
  obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective (R := O) r
  have h : residueFiber r = Metric.ball z 1 := by
    ext x
    change residue O x = r ↔ dist x z < 1
    rw [← hz, residue_eq_iff_norm, dist_eq_norm]
  rw [h]
  exact isOpen_ball

omit [CompleteSpace K] in
private theorem residueBall_center_invariant
    [MeasurableSpace O] [BorelSpace O] [MeasurableAdd O] (μ : Measure O)
    [Measure.IsAddLeftInvariant μ] (x y : O) (r : ℝ) :
    μ (Metric.ball x r) = μ (Metric.ball y r) := by
  have he : (fun z : O => (y-x)+z) ⁻¹' Metric.ball y r = Metric.ball x r := by
    ext z
    change dist (y-x+z) y < r ↔ dist z x < r
    rw [dist_eq_norm,dist_eq_norm, show y-x+z-y = z-x by ring]
  rw [← he]
  exact (measurePreserving_add_left μ (y-x)).measure_preimage
    isOpen_ball.measurableSet.nullMeasurableSet

omit [CompleteSpace K] in
private theorem residueChart_measurePreserving_of_isometricEquiv
    [MeasurableSpace O] [BorelSpace O] [SecondCountableTopology O] [MeasurableAdd O] (μ : Measure O)
    [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    {r q : ResidueField O} (e : (C r) ≃ (C q)) (hIso : Isometry e) :
    MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val μ) := by
  have he : Measurable e := hIso.continuous.measurable
  refine ⟨he, ?_⟩
  let μr : Measure (C r) := Measure.comap Subtype.val μ
  let μq : Measure (C q) := Measure.comap Subtype.val μ
  let S : Set (Set (C q)) := {s | ∃ (x : C q) (a : ℝ), 0 < a ∧ s = Metric.ball x a}
  have hBasis : IsTopologicalBasis S := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨x,a,ha,rfl⟩
      exact isOpen_ball
    · intro x U hx hU
      obtain ⟨a,ha,haU⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨Metric.ball x a,⟨x,a,ha,rfl⟩,Metric.mem_ball_self ha,haU⟩
  have hGen : (inferInstance : MeasurableSpace (C q)) = MeasurableSpace.generateFrom S := by
    have hB : (inferInstance : MeasurableSpace (C q)) = borel (C q) :=
      BorelSpace.measurable_eq
    exact hB.trans hBasis.borel_eq_generateFrom
  have hPi : IsPiSystem S := by
    rintro _ ⟨x,a,ha,rfl⟩ _ ⟨y,b,hb,rfl⟩ h
    rcases IsUltrametricDist.ball_subset_trichotomy (x := x) (r := a) (y := y) (s := b) with
      hxy | hyx | hd
    · exact ⟨x,a,ha,Set.inter_eq_left.mpr hxy⟩
    · exact ⟨y,b,hb,Set.inter_eq_right.mpr hyx⟩
    · obtain ⟨w,hw⟩ := h
      have h0 : w ∈ (∅ : Set (C q)) := (Set.disjoint_iff_inter_eq_empty.mp hd) ▸ hw
      exact h0.elim
  have hUniv : (Set.univ : Set (C q)) ∈ S := by
    obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective (R := O) q
    let zq : C q := ⟨z,hz⟩
    refine ⟨zq,1,zero_lt_one, Set.eq_univ_of_forall ?_ |>.symm⟩
    intro x
    change dist x.val zq.val < 1
    rw [dist_eq_norm]
    exact residue_eq_iff_norm.mp (show residue O x.val = residue O zq.val from
      x.prop.trans zq.prop.symm)
  have hrEmb := MeasurableEmbedding.subtype_coe (residueFiber_isOpen r).measurableSet
  have hqEmb := MeasurableEmbedding.subtype_coe (residueFiber_isOpen q).measurableSet
  have hfin : Measure.map e μr Set.univ ≠ ⊤ := by
    rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ]
    change Measure.comap Subtype.val μ Set.univ ≠ ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => hrEmb.measurableSet_image.mpr hs) _ MeasurableSet.univ]
    exact ne_top_of_le_ne_top (by rw [hμ]; exact ENNReal.one_ne_top) (measure_mono (subset_univ _))
  have hcover : (⋃ _ : ℕ, (Set.univ : Set (C q))) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨0, trivial⟩
  apply Measure.ext_of_generateFrom_of_iUnion S (fun _ : ℕ => (Set.univ : Set (C q))) hGen hPi
    hcover (fun _ => hUniv) (fun _ => hfin)
  rintro U ⟨z,b,hb,rfl⟩
  let x := e.symm z
  have hz : e x = z := e.apply_symm_apply z
  rw [← hz, Measure.map_apply he isOpen_ball.measurableSet, hIso.preimage_ball]
  change Measure.comap Subtype.val μ (Metric.ball x b) =
    Measure.comap Subtype.val μ (Metric.ball (e x) b)
  rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hrEmb.measurableSet_image.mpr hs)
    _ isOpen_ball.measurableSet,
    Measure.comap_apply _ Subtype.val_injective (fun s hs => hqEmb.measurableSet_image.mpr hs)
    _ isOpen_ball.measurableSet,
    image_residueBall, image_residueBall]
  exact residueBall_center_invariant μ x.val (e x).val (min b 1)

/-- On the overlap of the two affine gauges the coordinate transition
preserves the restricted additive Haar measure, not just the total mass. -/
theorem affineChartCoordinateTransition_measurePreserving (V : WeierstrassCurve O)
    [MeasurableSpace O] [BorelSpace O] [SecondCountableTopology O] [MeasurableAdd O] (μ : Measure O)
    [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    {xbar ybar : ResidueField O} (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hx : affineGradientX (V.map (residue O)) xbar ybar ≠ 0)
    (hy : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) :
    MeasurePreserving (affineChartCoordinateTransition V he hx hy)
      (Measure.comap (fun x : C xbar => x.val) μ)
      (Measure.comap (fun y : C ybar => y.val) μ) :=
  residueChart_measurePreserving_of_isometricEquiv μ hμ _
    (affineChartCoordinateTransition_isometry V he hx hy)

section AllSmoothResidueCharts
open Set IsLocalRing WeierstrassCurve
open scoped Classical

variable [IsDiscreteValuationRing (integers K)]

omit [CompleteSpace K] in
private theorem nativeChartSet_is_residueFiber (W : WeierstrassCurve K) [W.IsMinimal O]
    (q : (W.reduction O).toAffine.Point) :
    ∃ r : ResidueField O, nativeSmoothFiberChartSet W q = residueFiber r := by
  cases q with
  | zero =>
    refine ⟨0, ?_⟩
    ext t
    exact (IsLocalRing.residue_eq_zero_iff t).symm
  | some x y h =>
    by_cases hY : affineGradientY (W.reduction O) x y ≠ 0
    · exact ⟨x,ite_eq_left hY⟩
    · exact ⟨y,ite_eq_right hY⟩

omit [CompleteSpace K] in
/-- A surjective isometry between two genuine smooth residue charts also
preserves their restricted chart measures. This includes the maximal ideal
as the identity chart and uses the existing residue-ball Haar proof. -/
theorem nativeChart_measurePreserving_of_isometricEquiv
    [MeasurableSpace O] [BorelSpace O] [SecondCountableTopology O] [MeasurableAdd O]
    (μ : Measure O) [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    (W : WeierstrassCurve K) [W.IsMinimal O] (q r : (W.reduction O).toAffine.Point)
    (e : {t : O // t ∈ nativeSmoothFiberChartSet W q} ≃ {t : O // t ∈ nativeSmoothFiberChartSet W r})
    (hIso : Isometry e) :
    MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val μ) := by
  obtain ⟨a,ha⟩ := nativeChartSet_is_residueFiber W q
  obtain ⟨b,hb⟩ := nativeChartSet_is_residueFiber W r
  have aux {A B : Set O} (hA : A = residueFiber a) (hB : B = residueFiber b)
      (f : A ≃ B) (hf : Isometry f) :
      MeasurePreserving f (Measure.comap Subtype.val μ) (Measure.comap Subtype.val μ) := by
    subst A
    subst B
    exact residueChart_measurePreserving_of_isometricEquiv μ hμ f hf
  exact aux ha hb e hIso

end AllSmoothResidueCharts

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

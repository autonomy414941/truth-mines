/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.LocalChangeOfVariables
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Adapted ultrametric coordinates of a compact open unit subgroup

A sufficiently small coordinate ball about identity is a genuine
compact open subgroup, for any finite-dimensional linear coordinates
(in particular coordinates adapted to a centralizer and complement).
Left multiplication is an exact isometry of the coordinate ball, and
therefore preserves its restricted additive Haar measure.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {k A V : Type*} [NontriviallyNormedField k]
variable [NormedRing A] [NormedAlgebra k A] [CompleteSpace A]
variable [NormedAddCommGroup V] [NormedSpace k V] [IsUltrametricDist V]
variable [CompleteSpace V] [ProperSpace V]

/-- The explicit bound for multiplication in the adapted coordinates. -/
def coordMulBound (e : V ≃L[k] A) : ℝ :=
  ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖^2

/-- The small-radius conditions, ensuring invertibility and contractive
multiplication errors in the actual coordinate norm. -/
structure SmallUnitBallData (e : V ≃L[k] A) (r : ℝ) : Prop where
  pos : 0 < r
  unitSmall : ‖e.toContinuousLinearMap‖ * r < 1
  mulSmall : coordMulBound e * r ≤ 1/2

omit [CompleteSpace A] [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem smallUnitBallData_exists (e : V ≃L[k] A) (ε : ℝ) (hε : 0 < ε) :
    ∃ r>0, r≤ε ∧ SmallUnitBallData e r := by
  let M := 1+‖e.toContinuousLinearMap‖+coordMulBound e
  have hC : 0≤coordMulBound e := by unfold coordMulBound; positivity
  have hM : 0<M := by dsimp [M]; positivity
  let r := min ε (1/(2*M))
  have hr : 0<r := lt_min hε (by positivity)
  have hr' : r≤1/(2*M) := min_le_right _ _
  have hbound : M*r≤1/2 := by
    have hh := mul_le_mul_of_nonneg_left hr' hM.le
    calc
      M*r ≤ M*(1/(2*M)) := hh
      _ = 1/2 := by field_simp
  refine ⟨r,hr,min_le_left _ _,⟨hr,?_,?_⟩⟩
  · have hle : ‖e.toContinuousLinearMap‖≤M := by dsimp [M]; linarith [norm_nonneg e.toContinuousLinearMap]
    exact ((mul_le_mul_of_nonneg_right hle hr.le).trans hbound).trans_lt (by norm_num)
  · have hle : coordMulBound e≤M := by dsimp [M]; linarith [norm_nonneg e.toContinuousLinearMap]
    exact (mul_le_mul_of_nonneg_right hle hr.le).trans hbound

variable (e : V ≃L[k] A)

def unitCoord (g : Aˣ) : V := e.symm (g.val-1)

def coordUnit (x : V) : Aˣ :=
  if h : IsUnit (1+e x) then h.unit else 1

omit [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
private theorem isUnit_coord {r : ℝ} (h : SmallUnitBallData e r)
    {x : V} (hx : x ∈ closedBall 0 r) : IsUnit (1+e x) := by
  have hnorm : ‖e x‖ < 1 := (e.toContinuousLinearMap.le_opNorm x).trans_lt
    ((mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hx) (norm_nonneg _)).trans_lt h.unitSmall)
  let g := Units.oneSub (-e x) (by simpa using hnorm)
  have he : g.val = 1+e x := by
    change 1 - (-e x) = _
    rw [sub_neg_eq_add]
  exact he ▸ g.isUnit

omit [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem coordUnit_val {r : ℝ} (h : SmallUnitBallData e r)
    {x : V} (hx : x ∈ closedBall 0 r) : (coordUnit e x).val = 1+e x := by
  rw [coordUnit,dite_eq_left (isUnit_coord e h hx),IsUnit.unit_spec]

omit [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem unitCoord_coordUnit {r : ℝ} (h : SmallUnitBallData e r)
    {x : V} (hx : x ∈ closedBall 0 r) : unitCoord e (coordUnit e x) = x := by
  rw [unitCoord,coordUnit_val e h hx,add_sub_cancel_left,e.symm_apply_apply]

omit [CompleteSpace A] [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem unitCoord_injective : Function.Injective (unitCoord e) := by
  intro g h he
  apply Units.ext
  exact add_right_cancel (by simpa only [unitCoord,sub_eq_add_neg] using e.symm.injective he)

omit [CompleteSpace A] [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem coordUnit_unitCoord (g : Aˣ) : coordUnit e (unitCoord e g)=g := by
  have he : 1+e (unitCoord e g)=g.val := by
    rw [unitCoord,e.apply_symm_apply]; abel
  have hg : IsUnit (1+e (unitCoord e g)) := he.symm ▸ g.isUnit
  apply Units.ext
  rw [coordUnit,dite_eq_left hg,IsUnit.unit_spec,he]

def coordMul (x y : V) : V := e.symm (e x * e y)

omit [CompleteSpace A] [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem norm_coordMul_le (x y : V) : ‖coordMul e x y‖ ≤ coordMulBound e * ‖x‖ * ‖y‖ := by
  calc
    ‖coordMul e x y‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x * e y‖ :=
      e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ *
        ((‖e.toContinuousLinearMap‖*‖x‖)*(‖e.toContinuousLinearMap‖*‖y‖)) :=
      mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul
          (e.toContinuousLinearMap.le_opNorm x) (e.toContinuousLinearMap.le_opNorm y)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (norm_nonneg _)
    _ = _ := by unfold coordMulBound; ring

def coordLeft (x y : V) : V := x+y+coordMul e x y

omit [CompleteSpace A] [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem coordLeft_apply_zero (x : V) : coordLeft e x 0 = x := by simp [coordLeft,coordMul]

omit [CompleteSpace A] [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem unitCoord_mul (g h : Aˣ) :
    unitCoord e (g*h) = coordLeft e (unitCoord e g) (unitCoord e h) := by
  unfold unitCoord coordLeft coordMul
  rw [← map_add,← map_add,e.apply_symm_apply,e.apply_symm_apply]
  congr 1
  change g.val * h.val - 1 = (g.val-1)+(h.val-1)+(g.val-1)*(h.val-1)
  noncomm_ring

omit [CompleteSpace A] [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] in
theorem coordLeft_approximates {r : ℝ} (h : SmallUnitBallData e r) {x : V}
    (hx : x ∈ closedBall 0 r) :
    ApproximatesLinearOn (coordLeft e x) (ContinuousLinearMap.id k V) (closedBall 0 r) (1/2) := by
  intro y hy z hz
  change ‖coordLeft e x y-coordLeft e x z-(y-z)‖ ≤ (↑(1/2 : ℝ≥0):ℝ)*‖y-z‖
  have he : coordLeft e x y-coordLeft e x z-(y-z) = coordMul e x (y-z) := by
    simp only [coordLeft,coordMul,map_sub,mul_sub]
    abel
  rw [he]
  have hx' : ‖x‖≤r := by simpa [mem_closedBall,dist_zero_right] using hx
  have hbound : coordMulBound e * ‖x‖ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hx' (by unfold coordMulBound; positivity)).trans h.mulSmall
  exact (norm_coordMul_le e x (y-z)).trans (by
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    gcongr)

omit [CompleteSpace A] [ProperSpace V] in
theorem coordLeft_ball_bijective {r : ℝ} (h : SmallUnitBallData e r) {x : V}
    (hx : x ∈ closedBall 0 r) :
    (∀ y ∈ closedBall 0 r, ∀ z ∈ closedBall 0 r, dist (coordLeft e x y) (coordLeft e x z) = dist y z) ∧
      Set.BijOn (coordLeft e x) (closedBall 0 r) (closedBall 0 r) := by
  have ha := coordLeft_approximates e h hx
  have hi (y) (hy : y ∈ closedBall 0 r) (z) (hz : z ∈ closedBall 0 r) :=
    dist_eq_of_approximates_id ha (by norm_num) hy hz
  have hball : closedBall (coordLeft e x 0) r = closedBall 0 r := by
    rw [coordLeft_apply_zero]
    ext z
    exact ⟨fun hz => (dist_triangle_max z x 0).trans (max_le hz hx),
      fun hz => (dist_triangle_max z 0 x).trans (max_le hz (by simpa [dist_comm] using hx))⟩
  refine ⟨hi,?_,?_,?_⟩
  · intro y hy
    rw [← hball]
    rw [mem_closedBall,hi y hy 0 (mem_closedBall_self h.pos.le)]
    exact hy
  · intro y hy z hz he
    exact dist_eq_zero.mp (by rw [← hi y hy z hz,he,dist_self])
  · intro y hy
    exact surjOn_closedBall_of_approximates_id h.pos.le (by norm_num) ha (by rwa [hball])

/-- The adapted coordinate ball is an actual subgroup of the unit group. -/
def coordinateUnitBall {r : ℝ} (h : SmallUnitBallData e r) : Subgroup Aˣ where
  carrier := unitCoord e ⁻¹' closedBall 0 r
  one_mem' := by simp [unitCoord,h.pos.le]
  mul_mem' {a b} ha hb := by
    rw [Set.mem_preimage,unitCoord_mul]
    exact (coordLeft_ball_bijective e h ha).2.mapsTo hb
  inv_mem' {g} hg := by
    obtain ⟨w,hw,he⟩ := (coordLeft_ball_bijective e h hg).2.surjOn
      (mem_closedBall_self h.pos.le)
    have hc : g*coordUnit e w = 1 := unitCoord_injective e (by
      rw [unitCoord_mul,unitCoord_coordUnit e h hw,he]
      simp [unitCoord])
    have hgi : coordUnit e w = g⁻¹ := eq_inv_of_mul_eq_one_right hc
    change unitCoord e g⁻¹ ∈ closedBall 0 r
    rwa [← hgi,unitCoord_coordUnit e h hw]

omit [ProperSpace V] in
theorem isOpen_coordinateUnitBall {r : ℝ} (h : SmallUnitBallData e r) :
    IsOpen (coordinateUnitBall e h : Set Aˣ) :=
  (IsUltrametricDist.isOpen_closedBall _ h.pos.ne').preimage
    (e.symm.continuous.comp (Units.continuous_val.sub continuous_const))

/-- The coordinate map and its actual unit inverse give a homeomorphism
of the full compact coordinate ball with the actual small subgroup. -/
def coordinateUnitHomeomorph {r : ℝ} (h : SmallUnitBallData e r) :
    closedBall (0 : V) r ≃ₜ coordinateUnitBall e h where
  toFun x := ⟨coordUnit e x.val,by change unitCoord e (coordUnit e x.val) ∈ closedBall (0:V) r; rw [unitCoord_coordUnit e h x.prop]; exact x.prop⟩
  invFun g := ⟨unitCoord e g.val,g.prop⟩
  left_inv x := Subtype.ext (unitCoord_coordUnit e h x.prop)
  right_inv g := Subtype.ext (unitCoord_injective e (unitCoord_coordUnit e h g.prop))
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    have hc : Continuous (fun x : closedBall (0 : V) r => 1+e x.val) :=
      continuous_const.add (e.continuous.comp continuous_subtype_val)
    exact hc.congr (fun x => (coordUnit_val e h x.prop).symm)
  continuous_invFun := ((e.symm.continuous.comp (Units.continuous_val.sub continuous_const)).comp
    continuous_subtype_val).subtype_mk _

theorem isCompact_coordinateUnitBall {r : ℝ} (h : SmallUnitBallData e r) :
    IsCompact (coordinateUnitBall e h : Set Aˣ) := by
  have : CompactSpace (closedBall (0 : V) r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcmp := isCompact_univ.image (coordinateUnitHomeomorph e h).continuous
  rw [Set.image_univ,(coordinateUnitHomeomorph e h).surjective.range_eq] at hcmp
  have hRange : Set.range (Subtype.val : coordinateUnitBall e h → Aˣ) =
      (coordinateUnitBall e h : Set Aˣ) := by
    ext x
    exact ⟨fun ⟨g,hg⟩ => hg ▸ g.prop,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  simpa only [Set.image_univ,hRange] using hcmp.image
    (continuous_subtype_val : Continuous (Subtype.val : coordinateUnitBall e h → Aˣ))

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

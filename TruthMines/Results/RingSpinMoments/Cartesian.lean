module

public import TruthMines.Results.RingSpinMoments.Statement.Line
public import TruthMines.Results.RingSpinMoments.Series
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! Inversion preserves the commutation relations of Cartesian derivatives. -/
@[expose] public noncomputable section
open Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma radius_ne {p : Point} (hp : p ≠ 0) : radiusSq p ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  exact (Finset.sum_pos' (fun j _ => sq_nonneg (p j))
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩).ne'

lemma value_t (p : Point) : value p t = radiusSq p := by
  simp [t,radiusSq]

lemma value_euler (f : FieldFn) (p : Point) :
    value p (euler f) = fderiv ℝ f.val p p := by
  have h : fderiv ℝ f.val p (∑ i, p i • basis i) = fderiv ℝ f.val p p := by rw [decompose]
  rw [← h]
  simp only [euler,map_sum,map_mul,value_coord,value_pd,map_smul,Complex.real_smul]

lemma value_cart (f : FieldFn) (i : Axis) (p : Point) :
    value p (cart i f) = fderiv ℝ f.val p (frame i p) := by
  simp [cart,frame,value_t,value_euler,value_pd,Complex.real_smul,map_ofNat]

lemma proj_diff (p : Point) (j : Axis) :
    DifferentiableAt ℝ (fun q : Point => q j) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) j).differentiableAt

lemma proj_deriv (p : Point) (j : Axis) (v : Point) :
    fderiv ℝ (fun q : Point => q j) p v = v j := by
  exact DFunLike.congr_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) j).fderiv _

lemma radius_diff (p : Point) : DifferentiableAt ℝ radiusSq p := by
  unfold radiusSq
  simp_rw [pow_two]
  exact DifferentiableAt.fun_sum (A := fun i (q : Point) => q i * q i)
    fun i _ => (proj_diff p i).mul (proj_diff p i)

lemma radius_deriv (p v : Point) :
    fderiv ℝ radiusSq p v = 2 * ∑ j, p j * v j := by
  unfold radiusSq
  simp_rw [pow_two]
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun i (q : Point) => q i * q i)
    (fun i _ => (proj_diff p i).mul (proj_diff p i)), sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (proj_diff p j) (proj_diff p j)]
  simp [proj_deriv,two_mul]

lemma radius_frame (p : Point) (i : Axis) :
    fderiv ℝ radiusSq p (frame i p) = -2 * p i * radiusSq p := by
  rw [radius_deriv]
  simp only [frame, Pi.sub_apply, Pi.smul_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib]
  have h : ∑ j, p j * (radiusSq p * basis i j) = radiusSq p * p i := by
    simp [basis, Pi.single_apply, mul_comm]
  have e : ∑ j, p j * (2 * p i * p j) = 2 * p i * radiusSq p := by
    simp only [radiusSq, Finset.mul_sum, pow_two]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [h,e]
  ring

lemma frame_diff (p : Point) (i : Axis) : DifferentiableAt ℝ (frame i) p :=
  ((radius_diff p).smul (differentiableAt_const (basis i))).sub
    (((proj_diff p i).const_mul 2).smul differentiableAt_id)

lemma frame_deriv (p v : Point) (i : Axis) :
    fderiv ℝ (frame i) p v = fderiv ℝ radiusSq p v • basis i -
      ((2 * p i) • v + (2 * v i) • p) := by
  unfold frame
  have h₁ : DifferentiableAt ℝ (fun q => radiusSq q • basis i) p :=
    (radius_diff p).smul (differentiableAt_const _)
  have h₂ : DifferentiableAt ℝ (fun q : Point => (2 * q i) • q) p :=
    ((proj_diff p i).const_mul 2).smul differentiableAt_id
  have he : DifferentiableAt ℝ (fun q : Point => q) p := differentiableAt_id
  rw [fderiv_fun_sub h₁ h₂,
    fderiv_fun_smul (radius_diff p) (differentiableAt_const (basis i)),
    fderiv_fun_smul ((proj_diff p i).const_mul 2) he,
    fderiv_const_mul (proj_diff p i)]
  simp [proj_deriv]

lemma frame_commute (p : Point) (i j : Axis) :
    fderiv ℝ (frame j) p (frame i p) = fderiv ℝ (frame i) p (frame j p) := by
  rw [frame_deriv,frame_deriv,radius_frame,radius_frame]
  have h : basis i j = basis j i := by simp [basis,Pi.single_apply,eq_comm]
  funext l
  simp only [frame,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,h]
  ring

lemma cart_commute {ψ : Point → Vec} {p : Point} (hψ : ContDiffAt ℝ 2 ψ p)
    (i j : Axis) :
    fderiv ℝ (fun q => fderiv ℝ ψ q (frame j q)) p (frame i p) =
      fderiv ℝ (fun q => fderiv ℝ ψ q (frame i q)) p (frame j p) := by
  have h := (hψ.fderiv_right (m := 1) (by exact le_rfl)).differentiableAt (by simp)
  rw [fderiv_clm_apply h (frame_diff p j), fderiv_clm_apply h (frame_diff p i)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, frame_commute p i j,
    (hψ.isSymmSndFDerivAt (by simp)).eq (frame i p) (frame j p)]

end Kelvin

end TruthMines.Results.RingSpinMoments

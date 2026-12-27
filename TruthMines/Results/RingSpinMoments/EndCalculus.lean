module

public import TruthMines.Results.RingSpinMoments.Statement.RingEnd
public import TruthMines.Results.RingSpinMoments.Compare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Euclidean pairings and physical derivatives on the two radial
and two angular directions of the chart. -/
@[expose] public noncomputable section
open Matrix Filter PowerSeries
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def w : FieldFn := coord 0 ^ 2 + coord 1 ^ 2

def planeEuler (x : FieldFn) : FieldFn :=
  coord 0 * pd (basis 0) x + coord 1 * pd (basis 1) x

lemma Near.jet_eq {f g : FieldFn} (h : Near f g) (n : Vec) : jet n f = jet n g :=
  jet_punctured n h

lemma Near.cancel {f g : FieldFn} (h : Near (t*f) (t*g)) : Near f g := by
  unfold Near at *
  filter_upwards [h,self_mem_nhdsWithin] with p hp hn
  rw [map_mul,map_mul] at hp
  exact mul_left_cancel₀ (value_t_ne hn) hp

lemma Near.cancel_jet {f g b : FieldFn} {n : Vec}
    (hb : jet n b ≠ 0) (h : Near (t*b*f) (t*b*g)) : jet n f = jet n g := by
  rw [mul_assoc,mul_assoc] at h
  have e := h.cancel.jet_eq n
  rw [map_mul,map_mul] at e
  exact mul_left_cancel₀ hb e

lemma eval_full (H : SymmetricField) (v q : Moving) :
    evaluate (full H) v q = ∑ i, v i*q i + t * evaluate H.coeffs v q := by
  simp only [full,evaluate,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma eval_coord (H : SymmetricField) :
    evaluate (full H) coord coord = t * (1 + evaluate H.coeffs coord coord) := by
  rw [eval_full, mul_add, mul_one]
  simp only [t,pow_two]

lemma eval_mixed (H : SymmetricField) :
    evaluate (full H) coord radialOne = w + t * evaluate H.coeffs coord radialOne := by
  rw [eval_full]
  simp [w,radialOne,Fin.sum_univ_four,pow_two]

lemma eval_angle (H : SymmetricField) (s : ℂ) :
    evaluate (full H) (angular s) (angular s) =
      w + algebraMap ℂ FieldFn s ^ 2 * (t-w) + t * evaluate H.coeffs (angular s) (angular s) := by
  rw [eval_full]
  simp only [w,t,Fin.sum_univ_four,angular,Algebra.smul_def]
  simp
  ring

lemma direction_coord (x : FieldFn) : directional coord x = -t * euler x := by
  simp only [directional,cart,euler,t,Fin.sum_univ_four]
  ring

lemma direction_one (x : FieldFn) :
    directional radialOne x = t * planeEuler x - 2*w*euler x := by
  simp [directional,cart,planeEuler,w,radialOne,Fin.sum_univ_four]
  ring

lemma pd_t (i : Axis) : pd (basis i) t = 2 * coord i := by
  simp only [t,Fin.sum_univ_four,pow_two,map_add,Derivation.leibniz,
    smul_eq_mul,pd_coord]
  fin_cases i <;> simp [basis] <;> ring

lemma euler_product (d : FieldFn) : euler (t*d) = t*(2*d + euler d) := by
  simp only [euler,Derivation.leibniz,smul_eq_mul,pd_t]
  simp only [t, Fin.sum_univ_four]
  ring

lemma directional_diff (d x : FieldFn) (v : Moving) :
    directional v (x-t*d) = directional v x -
      t * (directional v d - 2 * (∑ i, v i*coord i)*d) := by
  have he : euler (x-t*d) = euler x - t*(2*d + euler d) := by
    rw [← euler_product]
    simp only [euler,map_sub,mul_sub,Finset.sum_sub_distrib]
  simp only [directional,cart,he,map_sub,Derivation.leibniz,smul_eq_mul]
  simp only [pd_t,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end Kelvin

end TruthMines.Results.RingSpinMoments

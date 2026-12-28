module

public import TruthMines.Results.VacuumHarmonicContinuation.SpatialError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiating the spatial squared lengths without a singular norm quotient -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

theorem SpinStep.side_rate {A : Field (r+1)} {B : Arr (r+1)}
    (ha : SpinStep g p d A B) (h : Region g U) (hp : p ∈ U) :
    Rate g p d (fun q => side (A q)^2)
      (2 * ∑ i : J, ip (row (A p) i.succ) (row B i.succ)) := by
  have he := (ha.sq h hp).sub (ha.time.sq h hp)
  simp_rw [fun q => size_split (A q),add_sub_cancel_left] at he
  refine he.congr ?_
  rw [rows_pair,Fin.sum_univ_succ]
  ring

def F2 (g : Sym2Field4) (q : V) := side (T g 3 q)^2

def F2D (g : Sym2Field4) (p : V) (d : Idx) :=
  2 * ∑ i : J, ip (row (T g 3 p) i.succ) (row (delta g 3 p d) i.succ)

theorem F2_rate (h : Region g U) (hp : p ∈ U) (d : Idx) :
    Rate g p d (F2 g) (F2D g p d) := (spinT h hp 3 d).side_rate h hp

theorem Patch.three {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R) (d : Idx) :
    8 * size (delta g 3 p d) ≤ trackK Λ * sourceJ g p := by
  refine (mul_le_mul_of_nonneg_left (delta_bound b.geo (b.mem hp) (b.lapse_pos hp)
    (b.upper hp) 3 d) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  have hl := b.pos
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hj := mag_nn g 4 p
  apply sub_nonneg.mp
  unfold trackK sourceJ
  push_cast
  ring_nf
  positivity

theorem Patch.F2_bound {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R) (d : Idx) :
    |F2D g p d| ≤ trackK Λ * side (T g 3 p) * sourceJ g p := by
  have he (i : J) := (ip_size (row (T g 3 p) i.succ) (row (delta g 3 p d) i.succ)).trans
    (mul_le_mul (cut_spatial _ _) (cut_size _ _) (size_nn _) (side_nn _))
  refine (bound_mul (le_refl |(2:ℝ)|) (sum_abs3 he)).trans ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh : 6 * size (delta g 3 p d) ≤ trackK Λ * sourceJ g p :=
    (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 8) (size_nn _)).trans (b.three hp d)
  linarith only [mul_le_mul_of_nonneg_left hh (side_nn (T g 3 p))]

def normSq (X : Direction) := ∑ i, X i ^ 2

theorem VecStep.square {F : Current} {X : Direction} (hd : VecStep g p d F X)
    (h : Region g U) (hp : p ∈ U) :
    Rate g p d (fun q => normSq (F q)) (2 * ∑ a, F p a * X a) := by
  have hz : (∑ a, ∑ b, F p a * (rotation g p d a b * F p b)) = 0 := by
    let e (a b : Idx) := F p a * (rotation g p d a b * F p b)
    have he (a b : Idx) : e a b + e b a = 0 := by
      unfold e
      rw [eq_neg_of_add_eq_zero_left (rot_skew h hp d a b)]
      ring
    have hh : (∑ a, ∑ b, e b a) + (∑ a, ∑ b, e a b) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun b _ => he b a
    rw [Finset.sum_comm (f := fun a b => e b a)] at hh
    change (∑ a, ∑ b, e a b) = 0
    linarith only [hh]
  refine (Rate.sum fun a => along_pow (hd a) 2).congr ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  simp_rw [← Finset.mul_sum (a := (2:ℝ)),hz,mul_zero,add_zero]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

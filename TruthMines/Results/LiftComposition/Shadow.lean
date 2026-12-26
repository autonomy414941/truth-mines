module

public import TruthMines.Results.LiftComposition.Frame
public import TruthMines.Results.LiftComposition.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Tensor-product reconstruction with a uniform bound for positive contractions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Frame
open Matrix
open scoped ComplexOrder
variable {k : ℕ}

def vector (o : Record k) (s : Bits k) : Bits k → ℂ :=
  tensor fun i => ket (turn (o i) (s i))

def coef (s : Bits k) : ℝ := ∏ i, weight (s i)

theorem coef_mass (k : ℕ) : (∑ s : Bits k, |coef s|) = (3:ℝ)^k := by
  simp only [coef, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun s => |weight s|)]
  norm_num [weight,Fintype.sum_bool]

def value (E : Matrix (Bits k) (Bits k) ℂ) (v : Bits k → ℂ) : ℂ := star v ⬝ᵥ E *ᵥ v

private theorem normalized (v : Bits k → ℂ) (hv : unit v) : star v ⬝ᵥ v = 1 := by
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    ← Complex.ofReal_sum,show ∑ i, ‖v i‖^2 = 1 from hv,Complex.ofReal_one]

private theorem value_bounds {E : Matrix (Bits k) (Bits k) ℂ}
    (hp : E.PosSemidef) (hb : (1-E).PosSemidef) (o : Record k) (s : Bits k) :
    |(value E (vector o s)).re| ≤ 1 := by
  have hu : unit (vector o s) := tensor_unit _ fun _ => ket_unit _
  have h := hb.dotProduct_mulVec_nonneg (vector o s)
  rw [sub_mulVec,one_mulVec,dotProduct_sub,normalized _ hu,sub_nonneg] at h
  have hl : 0 ≤ value E (vector o s) := hp.dotProduct_mulVec_nonneg _
  rw [abs_of_nonneg (Complex.nonneg_iff.mp hl).1]
  exact (Complex.le_def.mp h).1

private theorem real_value {E : Matrix (Bits k) (Bits k) ℂ}
    (hp : E.PosSemidef) (v : Bits k → ℂ) :
    ((value E v).re : ℂ) = value E v := by
  have h : 0 ≤ value E v := hp.dotProduct_mulVec_nonneg _
  apply Complex.ext
  · exact Complex.ofReal_re _
  exact (Complex.nonneg_iff.mp h).2

theorem value_eq (E : Matrix (Bits k) (Bits k) ℂ) (v : Bits k → ℂ) :
    value E v = ∑ a, ∑ b, E a b * (star (v a) * v b) := by
  simp only [value, dotProduct,mulVec,Pi.star_apply,mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm ..

def score (E : Matrix (Bits k) (Bits k) ℂ) (o : Record k) : ℝ :=
  ∑ s : Bits k, coef s * (value E (vector o s)).re

theorem score_bound {E : Matrix (Bits k) (Bits k) ℂ}
    (hp : E.PosSemidef) (hb : (1-E).PosSemidef) (o : Record k) : |score E o| ≤ 3^k := by
  apply (abs_sum_le_sum_abs ..).trans
  rw [← coef_mass k]
  exact sum_le_sum fun s _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (value_bounds hp hb o s)

private theorem dual_prod (o : Record k) (a b : Bits k) :
    ∏ i, dual (o i) (a i) (b i) =
    ∑ s : Bits k, (coef s : ℂ) * (star (vector o s a) * vector o s b) := by
  unfold dual
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [coef,Complex.ofReal_prod,vector,tensor,star_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← outer,mul_comm (ket _ (b i))]

theorem score_eq {E : Matrix (Bits k) (Bits k) ℂ} (hp : E.PosSemidef) (o : Record k) :
    (score E o : ℂ) = ∑ a, ∑ b, E a b * ∏ i, dual (o i) (a i) (b i) := by
  simp only [score, Complex.ofReal_sum, Complex.ofReal_mul,real_value hp]
  simp only [value_eq,dual_prod, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun _ _ => mul_left_comm ..

end Frame

end TruthMines.Results.LiftComposition

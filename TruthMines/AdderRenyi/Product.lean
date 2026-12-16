module

public import TruthMines.Sandglass.Law

/-!
# Resampling a coordinate under a product law
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

variable {I Ω Γ : Type} [Fintype I] [Fintype Ω] [Fintype Γ]

theorem mean_comm (p : Law Ω) (q : Law Γ) (f : Ω → Γ → ℝ) :
    p.mean (fun x ↦ q.mean (f x)) = q.mean (fun y ↦ p.mean (fun x ↦ f x y)) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

def iid (I : Type) [Fintype I] [DecidableEq I] (p : Law Ω) : Law (I → Ω) where
  w x := ∏ i, p.w (x i)
  nonneg x := prod_nonneg fun _ _ ↦ p.nonneg _
  total := by
    rw [← Fintype.prod_sum (fun (_ : I) (x : Ω) ↦ p.w x)]
    simp [p.total]

variable [DecidableEq I]

private def exchange (i : I) : ((I → Ω) × Ω) ≃ ((I → Ω) × Ω) where
  toFun z := (update z.1 i z.2, z.1 i)
  invFun z := (update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

private theorem update_mass (p : Law Ω) (x : I → Ω) (y : Ω) (i : I) :
    (iid I p).w (update x i y) * p.w (x i) = (iid I p).w x * p.w y := by
  have he : ∏ j ∈ univ.erase i, p.w (update x i y j) = ∏ j ∈ univ.erase i, p.w (x j) := by
    exact prod_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]
  change (∏ j, p.w (update x i y j)) * _ = (∏ j, p.w (x j)) * _
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j ↦ p.w (x j))
    (mem_univ i), update_self, he]
  ring

theorem resample (p : Law Ω) (f : (I → Ω) → ℝ) (i : I) :
    (iid I p).mean (fun x ↦ p.mean (fun y ↦ f (update x i y))) = (iid I p).mean f := by
  have h := (exchange (Ω := Ω) i).sum_comp
    (fun z ↦ (iid I p).w z.1 * p.w z.2 * f z.1)
  simp only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk, update_mass] at h
  simp only [Law.mean, mul_sum, ← mul_assoc]
  refine h.trans ?_
  simp only [← sum_mul, ← mul_sum, p.total, mul_one]

theorem marginal (p : Law Ω) (f : Ω → ℝ) (i : I) :
    (iid I p).mean (fun x ↦ f (x i)) = p.mean f := by
  rw [← resample p _ i]
  simp

end TruthMines.AdderRenyi

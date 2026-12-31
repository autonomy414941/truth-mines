module
public import TruthMines.Results.ParityExtensionBarrier.Scaling
public import TruthMines.Results.ParityExtensionBarrier.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A Walsh support lower bound, including matrices with additional zeros. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open Module
variable {n d : ℕ}
private theorem trace_bound (B : Label n → Label n → ℝ) {a : ℝ}
    (hb : ∀ s t, 0 ≤ B s t) (hr : ∀ s, ∑ t, B s t = 1) (hc : ∀ t, ∑ s, B s t ≤ a)
    (hh : ∀ s t, pattern s t * B s t = B s t)
    (e : Fin d → Label n → ℝ) (he : ∀ i, ∑ t, e i t^2 = 1)
    (hw : ∀ s t, ∑ i, (∑ u, B s u * e i u) * e i t = B s t) :
    (2:ℝ)^n ≤ (d:ℝ)^2 * a := by
  let u := fun x : Fin d × Label n => ∑ t, B x.2 t * e x.1 t
  let v := fun x : Fin d × Label n => ∑ t, pattern x.2 t * e x.1 t
  have hu : ∑ x, (u x)^2 ≤ (d:ℝ) * a := by
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum fun i _ => balanced_moment B hb hr hc (e i) (he i)).trans_eq (by simp)
  have hv : ∑ x, (v x)^2 = (d:ℝ) * 2^n := by
    rw [Fintype.sum_prod_type]
    simp only [v,fun i => pattern_moment (e i) (he i)]
    simp
  have ht : ∑ x, u x * v x = (2:ℝ)^n := by
    rw [Fintype.sum_prod_type,sum_comm]
    have h (s : Label n) : ∑ i, u (i,s) * v (i,s) = 1 := by
      calc
        _ = ∑ t, pattern s t * ∑ i, (∑ j, B s j * e i j) * e i t := by
          simp only [u,v,mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = 1 := by simp only [hw,hh,hr]
    simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_one]
    simp [Label]
  have h := sum_mul_sq_le_sq_mul_sq univ u v
  rw [ht,hv,sq] at h
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^n by positivity)
  exact (h.trans (mul_le_mul_of_nonneg_right hu (by positivity))).trans_eq (by ring)

public theorem support_verified : Claim.support := by
  intro n F _ _ _ v f hm
  let D := finrank ℝ F
  have h (a : ℝ) (ha : 1 < a) : (2:ℝ)^n ≤ (D:ℝ)^2 * a := by
    obtain ⟨r,c,hp,hq,hr,hc⟩ := scaling_verified _ _ hm.1 hm.2.1 a ha
    let B := fun s t => r s * f t (v s) * c t
    have hb : ∀ s t, 0 ≤ B s t := fun s t =>
      mul_nonneg (mul_nonneg (hp s).le (hm.1 s t)) (hq t).le
    have hh (s t) : pattern s t * B s t = B s t := by
      unfold B
      rw [← mul_assoc, mul_left_comm (pattern s t),hm.2.2]
    obtain ⟨d,hd,e,he,hw⟩ := rows v f r c B (fun _ _ => rfl)
    have hle : (d:ℝ) ≤ D := by exact_mod_cast hd
    exact (trace_bound B hb hr hc hh e he hw).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2) (by linarith))
  have ht : (2:ℝ)^n ≤ (D:ℝ)^2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h₁ : 0 < (D:ℝ)^2 + 1 := by positivity
    have h₂ : 0 < ε / ((D:ℝ)^2+1) := div_pos hε h₁
    apply (h (1+ε/((D:ℝ)^2+1)) (by linarith)).trans
    have h₃ := div_mul_cancel₀ ε h₁.ne'
    nlinarith only [h₂,h₃]
  exact_mod_cast ht

end
end TruthMines.Results.ParityExtensionBarrier

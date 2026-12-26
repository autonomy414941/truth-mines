/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.TensorSpectrum
import TruthMines.Results.TripleProductFiberObstruction.Compatibility

/-!
# At most eight times the third rank

At a successful input use one moving root, with the first plane in each
GL₄ block and the first eigenvalue in the third block. Another successful
input must account for this root, up to a sign, in some tensor block.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory

variable {k : ℕ} {x y r : Circle} {w : Twists} {β : Fin (k+1) → Circle}

private lemma locate {i j : Fin 2} {l : Fin (k+1)}
    (h : (ratio (inducing x r) w β 0 0 0 : ℂ)^2 =
      (ratio (inducing y r) w β i j l : ℂ)^2) :
    y ∈ candidates x r w β := by
  classical
  let u := x * w j * β 0 / (w 0 * β l)
  have he : inducing y r i = u ∨ inducing y r i = -u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with hu|hu
    · left
      apply Circle.coe_injective
      change ((inducing y r i * β l / w j : Circle) : ℂ) =
        ((x * β 0 / w 0 : Circle) : ℂ) at hu
      simp only [u, Circle.coe_div, Circle.coe_mul] at hu ⊢
      apply (eq_div_iff (mul_ne_zero (w 0).coe_ne_zero (β l).coe_ne_zero)).mpr
      rw [div_eq_div_iff (w j).coe_ne_zero (w 0).coe_ne_zero] at hu
      linear_combination hu
    · right
      apply Circle.coe_injective
      change ((inducing y r i * β l / w j : Circle) : ℂ) =
        -((x * β 0 / w 0 : Circle) : ℂ) at hu
      simp only [u, Circle.coe_div, Circle.coe_mul, Circle.coe_neg] at hu ⊢
      rw [← neg_div]
      apply (eq_div_iff (mul_ne_zero (w 0).coe_ne_zero (β l).coe_ne_zero)).mpr
      rw [← neg_div, div_eq_div_iff (w j).coe_ne_zero (w 0).coe_ne_zero] at hu
      linear_combination hu
  have hs : ∃ b : Bool, inducing y r i = if b then -u else u := by
    rcases he with h'|h'
    · exact ⟨false,h'⟩
    · exact ⟨true,h'⟩
  obtain ⟨b,hb⟩ := hs
  apply Finset.mem_image.mpr
  fin_cases i
  · exact ⟨(j,l,b,false), Finset.mem_univ _, hb.symm⟩
  · refine ⟨(j,l,b,true), Finset.mem_univ _, ?_⟩
    change r / (if b then -u else u) = y
    rw [← hb]
    change r / (r/y) = y
    exact div_div_cancel _ _

public theorem recovered {ζ : Fifth} {response : ℕ → ℂ}
    (hx : Realizes (triple ζ (inducing x r) w β) response)
    (hy : Realizes (triple ζ (inducing y r) w β) response) :
    y ∈ candidates x r w β := by
  let t := ratio (inducing x r) w β 0 0 0
  have ht := inv_ne_zero t.coe_ne_zero
  have hn : (euler (triple ζ (inducing x r) w β).dual).eval
      (((t : ℂ)⁻¹)⁻¹ / 19) ≠ 0 := by
    rw [inv_inv]
    exact tensor_reflected_ne _ _ _ _ _
  have hr := compatible hx hy ht (tensor_root _ _ _ _ 0 0 0) hn
  obtain ⟨v,hv,_,he⟩ := (euler_root_iff _ ht).mp hr
  rw [inv_inv] at he
  obtain ⟨l,i,j,hij⟩ := eigen_square hv he
  exact locate hij

public theorem candidates_card (x r : Circle) (w : Twists) (β : Fin (k+1) → Circle) :
    (candidates x r w β).card ≤ 8 * (k+1) := by
  classical
  unfold candidates
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

end TruthMines.Results.TripleProductFiberObstruction

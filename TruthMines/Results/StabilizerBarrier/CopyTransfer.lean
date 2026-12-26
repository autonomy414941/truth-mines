module

public import TruthMines.Results.StabilizerBarrier.Protection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix units on a protected factor
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {ρ ν : Type} [Fintype ρ] [Fintype ν]
  {l m g : ℕ} {b : ℝ}

theorem row_copy (a c : Fin 3) (y : Vec ρ) :
    row (ν := ν) a (copy c y) = if a = c then y else 0 := by
  ext i
  by_cases h : a = c <;> simp [h]

theorem copy_norm (a : Fin 3) (y : Vec ρ) :
    ‖copy (ν := ν) a y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),ortho_copy,row_copy,ite_eq_left rfl,
    inner_self_eq_norm_sq]

def moveCopy (a c : Fin 3) : Op (Sector ρ ν) := (col a).comp (row c)

theorem move_apply (a c : Fin 3) (x : Vec (Sector ρ ν)) :
    moveCopy a c x = copy a (row c x) := rfl

theorem move_inner (a c : Fin 3) (x y : Vec (Sector ρ ν)) :
    ⟪moveCopy a c x,y⟫_ℂ = ⟪x,moveCopy c a y⟫_ℂ := by
  rw [move_apply,move_apply,ortho_copy,← inner_conj_symm x _,ortho_copy,inner_conj_symm]

theorem move_norm (a c : Fin 3) (x : Vec (Sector ρ ν)) :
    ‖moveCopy a c x‖ ≤ ‖x‖ := by
  rw [move_apply,copy_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : ‖row c x‖ ^ 2 ≤ ∑ i, ‖row i x‖^2 :=
    single_le_sum (f := fun i => ‖row i x‖^2) (fun i _ => sq_nonneg _) (mem_univ c)
  rw [← inside_norm] at h
  have he := split_norm x
  have hn : 0 ≤ outside x := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h,he,hn]

theorem identical.row_inner {A : Op (Sector ρ ν)} (hi : identical A)
    {x : Vec (Sector ρ ν)} (hx : inside x = x) (c : Fin 3) (y : Vec ρ) :
    ⟪copy c y,A x⟫_ℂ = ⟪copy 0 y,A (copy 0 (row c x))⟫_ℂ := by
  calc
    _ = ⟪copy c y,A (inside x)⟫_ℂ := by rw [hx]
    _ = _ := by
      rw [inside,map_sum,inner_sum,sum_eq_single c]
      · rw [hi c c,ite_eq_left rfl]
      · intro d _ hd
        rw [hi c d,ite_eq_right (Ne.symm hd)]
      · simp

theorem transfer_fixed {A : Op (Sector ρ ν)} (hi : identical A)
    (hu : ∀ z, ‖A z‖ = ‖z‖) {x : Vec (Sector ρ ν)}
    (hx : inside x = x) (ha : A x = x) (a c : Fin 3) :
    A (moveCopy a c x) = moveCopy a c x := by
  have he : ⟪moveCopy a c x, A (moveCopy a c x)⟫_ℂ =
      ⟪moveCopy a c x, moveCopy a c x⟫_ℂ := by
    rw [move_apply,hi a a,ite_eq_left rfl,← hi.row_inner hx c,ha,
      ortho_copy,ortho_copy a,row_copy,ite_eq_left rfl]
  apply sub_eq_zero.mp
  have hz : ‖moveCopy a c x - A (moveCopy a c x)‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),hu,he,inner_self_eq_norm_sq]
    ring
  exact neg_eq_zero.mp (by rw [neg_sub]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem identical.same_diag {h : Sector ρ ν → ℝ} (hi : identical (diag h))
    (a c : Fin 3) (i : ρ) : h (.inl (a,i)) = h (.inl (c,i)) := by
  let y : Vec ρ := WithLp.toLp 2 fun _ => (1 : ℂ)
  have he : row a (diag h (copy a y)) = row c (diag h (copy c y)) := by
    apply ext_inner_left ℂ
    intro z
    rw [← ortho_copy,← ortho_copy,hi a a,hi c c,ite_eq_left rfl,ite_eq_left rfl]
  have hd := congrArg (fun v : Vec ρ => v i) he
  simpa [y] using hd

theorem move_diag {h : Sector ρ ν → ℝ}
    (hh : ∀ a c i, h (.inl (a,i)) = h (.inl (c,i)))
    (a c : Fin 3) (x : Vec (Sector ρ ν)) :
    diag h (moveCopy a c x) = moveCopy a c (diag h x) := by
  ext i
  cases i with
  | inl p =>
    by_cases he : p.1 = a
    · simp [move_apply,he]
      exact Or.inl (hh p.1 c p.2)
    · simp [move_apply,he]
  | inr p => simp [move_apply]

namespace Model

variable (M : Model (Sector ρ ν) l m)

theorem same_total (hp : Protected M b) (a c : Fin 3) (i : ρ) :
    M.total (.inl (a,i)) = M.total (.inl (c,i)) :=
  sum_congr rfl fun j _ => (M.block_identical hp j (M.local_term j)).same_diag a c i

theorem same_changed (hp : Protected M b) (p : Label l) (a c : Fin 3) (i : ρ) :
    M.changed p (.inl (a,i)) = M.changed p (.inl (c,i)) :=
  sum_congr rfl fun j _ => (M.block_identical hp j (M.local_term j)).same_diag a c i

theorem identical_signed (hp : Protected M b) {p : Label l} (hw : p ∈ M.words)
    (v : Vec (Sector ρ ν)) : identical (M.frame.signed v p) := by
  obtain ⟨i,hi⟩ := (M.mem_words p).mp hw
  rcases M.frame.signed_cases v p with h|h
  · rw [h]; exact hp.2 i p hi
  · rw [h]
    intro a c x y
    simp only [LinearMap.neg_apply,inner_neg_right,hp.2 i p hi a c]
    by_cases he : a = c <;> simp [he]

end Model

end TruthMines.Results.StabilizerBarrier

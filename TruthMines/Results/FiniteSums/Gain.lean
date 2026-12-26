module

public import TruthMines.Results.FiniteSums.Reward

/-!
# Diminishing Shannon gains under independent additive noise
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

private theorem optimal (q : Law G) (b : G) :
    ∃ l m : G → ℝ, (∀ x, 0 ≤ l x) ∧ (∀ x, 0 ≤ m x) ∧ (∀ x, l x + m x ≤ 2) ∧
      (∀ x ∈ q.s, 0 < l x ∧ 0 < m (b+x)) ∧ q.gain b = q.E (reward b l m) := by
  let r := (coin b).plus q
  let l := fun x ↦ q.p x / r.p x
  let m := fun x ↦ q.p (x-b) / r.p x
  have ht (x : G) (hx : x ∈ q.s) : 0 < r.p x ∧ 0 < r.p (b+x) := by
    simp only [r, p_step, add_sub_cancel_left]
    constructor <;> linarith [q.pos hx,q.nn (x-b),q.nn (b+x)]
  refine ⟨l,m,fun _ ↦ div_nonneg (q.nn _) (r.nn _),
    fun _ ↦ div_nonneg (q.nn _) (r.nn _),?_,?_,?_⟩
  · intro x
    unfold l m
    rw [← add_div]
    rcases (r.nn x).eq_or_lt with h | h
    · simp [← h]
    · rw [div_le_iff₀ h, show r.p x = _ from p_step q b x]
      linarith
  · intro x hx
    unfold l m
    rw [add_sub_cancel_left]
    exact ⟨div_pos (q.pos hx) (ht x hx).1,div_pos (q.pos hx) (ht x hx).2⟩
  · rw [gain, H, E_step, H, ← split, ← sub]
    apply q.congr
    intro x hx
    unfold reward l m r
    rw [add_sub_cancel_left,log_div (q.pos hx).ne' (ht x hx).1.ne',
      log_div (q.pos hx).ne' (ht x hx).2.ne']
    ring

theorem gain_le (q : Law G) (b : G) : q.gain b ≤ log 2 := by
  obtain ⟨l,m,hl,hm,hw,hp,he⟩ := optimal q b
  rw [he]
  apply q.bound
  intro x hx
  unfold reward
  have h₀ := log_le_log (hp x hx).1 (show l x ≤ 2 by linarith [hw x,hm x])
  have h₁ := log_le_log (hp x hx).2 (show m (b+x) ≤ 2 by linarith [hw (b+x),hl (b+x)])
  linarith

theorem diminish (p q : Law G) (b : G) : (p.plus q).gain b ≤ q.gain b := by
  obtain ⟨l,m,hl,hm,hw,hp,he⟩ := optimal (p.plus q) b
  rw [he, E_plus]
  apply p.bound
  intro x hx
  have h := reward_le q b (fun y ↦ l (x+y)) (fun y ↦ m (x+y))
    (fun _ ↦ hl _) (fun _ ↦ hm _) (fun _ ↦ hw _) (fun y hy ↦ by
      rw [add_left_comm x b]
      exact hp _ (p.mem_plus q hx hy))
  have ee : reward b (fun y ↦ l (x+y)) (fun y ↦ m (x+y)) =
      (fun y ↦ reward b l m (x+y)) := by
    funext y
    simp only [reward, add_left_comm x b]
  rwa [ee] at h

end Law

end TruthMines.Results.FiniteSums

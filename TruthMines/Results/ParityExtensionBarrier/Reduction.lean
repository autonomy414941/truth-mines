module
public import TruthMines.Results.ParityExtensionBarrier.Common
public import TruthMines.Results.ParityExtensionBarrier.Blocks
public import TruthMines.Results.ParityExtensionBarrier.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Extract a nonnegative low-rank matrix from low-rank accepting restrictions. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open Module
variable {n : ℕ} {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem pick_block {p : ℕ} (m : Label p → Label n) (U : Label p → Submodule ℝ E)
    {V : Label n → E} (hU : ∀ s t, U t ≤ sector V (m s) (-pattern s t))
    {r : ℕ} (big : ∀ t, finrank ℝ F * r < finrank ℝ (U t))
    (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (A : Label n → F)
    (hr : ∀ s, finrank ℝ ((sector V s 1).map (T (A s))) ≤ r)
    (t : Label p) :
    ∃ z ∈ U t, z ≠ 0 ∧ ∀ s, pattern s t = -1 → T (A (m s)) z = 0 := by
  let S := (A ∘ m) '' {s | pattern s t = -1}
  have hl : ∀ a ∈ S, finrank ℝ ((U t).map (T a)) ≤ r := by
    rintro _ ⟨s, hs, rfl⟩
    have h : U t ≤ sector V (m s) 1 := by
      simpa only [show pattern s t = -1 from hs,neg_neg] using hU s t
    exact (Submodule.finrank_mono (Submodule.map_mono h)).trans (hr (m s))
  obtain ⟨z,hz,hn,hk⟩ := common_null T (U t) S (big t) hl
  exact ⟨z,hz,hn,fun s hs => hk _ ⟨s,hs,rfl⟩⟩

public theorem reduce_to_support (hs : Claim.support) {p l r : ℕ}
    (hn : n = p + (l+1)) {V : Label n → E} (hi : LinearIndependent ℝ V)
    (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (A : Label n → F) (hl : finrank ℝ F * r < 2^l)
    (hr : ∀ s, finrank ℝ ((sector V s 1).map (T (A s))) ≤ r)
    (hd : ∀ s, rejects (T (A s)) (sector V s (-1))) :
    2^p ≤ (finrank ℝ F)^2 := by
  obtain ⟨m,U,hu,hU⟩ := blocks hn hi
  choose z hz hne hk using pick_block m U hU (r := r) (fun t => by rw [hu]; exact hl) T A hr
  let f : Label p → F →ₗ[ℝ] ℝ := fun t => (innerₗ E (z t)).comp (T.flip (z t))
  have reject (s t : Label p) (he : pattern s t = 1) : 0 < f t (A (m s)) := by
    apply hd _ _ _ (hne t)
    simpa only [he] using hU s t (hz t)
  have kill (s t : Label p) (he : pattern s t = -1) : f t (A (m s)) = 0 := by
    change ⟪z t,T (A (m s)) (z t)⟫_ℝ = 0
    rw [hk t s he,inner_zero_right]
  refine hs p F (A ∘ m) f ⟨?_,fun s => reject s s (pattern_diag s),?_⟩
  · intro s t
    rcases pattern_cases s t with h|h
    · exact (reject s t h).le
    · exact (kill s t h).ge
  · intro s t
    rcases pattern_cases s t with h|h
    · rw [h,one_mul]
    · simp only [Function.comp_apply,kill s t h,mul_zero]

public theorem selective_from_support (hs : Claim.support) : Claim.selective := by
  intro n E _ _ _ F _ _ _ T V hD hi h
  let D := finrank ℝ F
  have hd : 1 ≤ D^2 := Nat.one_le_pow _ _ hD
  obtain ⟨l,lo,up⟩ := exists_nat_pow_near hd (show (1:ℕ) < 2 by decide)
  change 2^n ≤ 4 * D^4
  by_cases hh : n < l + 2
  · calc
      _ ≤ 2^(l+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ D^2 * 2 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ lo
      _ ≤ 4 * D^4 := by nlinarith [Nat.mul_le_mul_left (D^2) hd]
  obtain ⟨A,hr,hj⟩ := choose_small h
  have hm := reduce_to_support hs (l := l+1) (p := n - (l+2))
    (by omega) hi T A (by simpa [D,sq] using up) hr hj
  calc
    2^n = 2^(n-(l+2)) * (2^l * 2 * 2) := by
      rw [← pow_succ, ← pow_succ, ← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ D^2 * (D^2 * 2 * 2) := Nat.mul_le_mul hm
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo))
    _ = _ := by ring

public theorem simultaneous_from_support (hs : Claim.support) : Claim.simultaneous := by
  intro n E _ _ _ F _ _ _ T V hD hi h
  choose A ha hd using h
  have hr (s) : finrank ℝ ((sector V s 1).map (T (A s))) ≤ 0 := by
    have he : (sector V s 1).map (T (A s)) = ⊥ := by
      apply bot_unique
      rintro _ ⟨x,hx,rfl⟩
      exact (Submodule.mem_bot ℝ).mpr (ha s x hx)
    simp [he]
  rcases n with _|p
  · rw [pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm := reduce_to_support hs (l := 0) (p := p) rfl hi T A (by simp) hr hd
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hm

end
end TruthMines.Results.ParityExtensionBarrier

module

public import TruthMines.Results.ErasureMAC.Support

/-!
# Completing a subprobability by splitting the erasure event
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

variable {I : Type} [Fintype I] {s : ℕ} {p : I → ℝ} {x : ℝ}

def extend (p : I → ℝ) (i : Option I) : ℝ := i.elim (1-∑ j, p j) p

theorem extended (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) : IsLaw (extend p) := by
  constructor
  · intro j
    cases j
    · exact sub_nonneg.mpr hs
    · exact hp _
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

theorem split_strict {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    negMulLog (u+v) < negMulLog u + negMulLog v := by
  have hh := mul_lt_mul_of_pos_left (log_lt_log hu (lt_add_of_pos_right _ hv)) hu
  have he := mul_lt_mul_of_pos_left (log_lt_log hv (lt_add_of_pos_left _ hu)) hv
  unfold negMulLog
  linarith

theorem power_strict {u v : ℝ} (hs : 2 ≤ s) (hu : 0 < u) (hv : 0 < v) :
    u^s + v^s < (u+v)^s := by
  have hn : s-1 ≠ 0 := by omega
  have hl := pow_lt_pow_left₀ (lt_add_of_pos_right u hv) hu.le hn
  have hr := pow_lt_pow_left₀ (lt_add_of_pos_left v hu) hv.le hn
  have hi := add_lt_add (mul_lt_mul_of_pos_right hl hu) (mul_lt_mul_of_pos_right hr hv)
  rw [← mul_add,← pow_succ,← pow_succ,← pow_succ,Nat.sub_add_cancel (by omega)] at hi
  exact hi

theorem improve (hs : 2 ≤ s) (hp : ∀ i, 0 ≤ p i) (hl : 0 < ∑ i, p i)
    (hu : ∑ i, p i < 1) : score s univ p < score s univ (extend p) := by
  let d := 1-∑ i, p i
  have hd : 0 < d := sub_pos.mpr hu
  have hh := power_strict hs hd hl
  have h1 : d + ∑ i, p i = 1 := sub_add_cancel _ _
  rw [h1,one_pow] at hh
  have he := powers_le univ p (fun i _ ↦ hp i) (show s ≠ 0 by omega)
  have hr : 0 < 1-(d^s+∑ i, p i^s) := by linarith
  have hi := split_strict hr (pow_pos hd s)
  rw [show 1-(d^s+∑ i, p i^s)+d^s = 1-∑ i, p i^s by ring] at hi
  unfold score
  rw [Fintype.sum_option,Fintype.sum_option]
  change _ < negMulLog (1-(d^s+∑ i, p i^s)) +
    (negMulLog (d^s)+∑ i, negMulLog (p i^s))
  linarith

theorem sub_bound (hs : 2 ≤ s) (h : Best s x) (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i ≤ 1) :
    score s univ p ≤ binary s x ∧
    (score s univ p = binary s x → ∑ i, p i = 1 ∧ ∃ i j : I, i ≠ j ∧ p = two x i j) := by
  rcases hu.eq_or_lt with he|hl
  · have hh := support_bound hs h (show IsLaw p from ⟨hp,he⟩)
    exact ⟨hh.1,fun e ↦ ⟨he,hh.2 e⟩⟩
  suffices hh : score s univ p < binary s x from ⟨hh.le,fun hn ↦ (hh.ne hn).elim⟩
  rcases (sum_nonneg (s := univ) (fun i _ ↦ hp i)).eq_or_lt with hz|hh
  · have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hp i)).mp hz.symm
    have he : p = fun _ ↦ 0 := funext (fun i ↦ h0 i (mem_univ i))
    rw [he]
    simpa [score,show s ≠ 0 by omega] using h.positive hs
  exact (improve hs hp hh hl).trans_le (support_bound hs h (extended hp hl.le)).1

end TruthMines.Results.ErasureMAC

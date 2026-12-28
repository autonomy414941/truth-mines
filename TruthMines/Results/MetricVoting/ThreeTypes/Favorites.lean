module

public import TruthMines.Results.MetricVoting.ThreeTypes.Bias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lotteries supported on favorites -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {C : Type} [Fintype C] {P : I → C → ℕ} {a : Vec} {L : ℝ} {X : I → C}

theorem image_lottery {T : Type} [Fintype T] (e : T → C) (p : Lottery T) :
    ∃ q : Lottery C, ∀ f : C → ℝ, expect q f = expect p (fun i => f (e i)) := by
  let u (j : C) := ∑ i, if e i = j then p.prob i else 0
  have hu (j : C) : 0 ≤ u j := sum_nonneg fun i _ => by split <;> simp [p.nonneg]
  have hs : ∑ j, u j = 1 := by unfold u; rw [sum_comm]; simpa using p.total
  refine ⟨⟨u,hu,hs⟩,fun f => ?_⟩
  change ∑ j, u j * f j = ∑ i, p.prob i * f (e i)
  simp only [u,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def share (X : I → C) (a : Vec) (i : I) := ∑ v, a v * mark (X v = X i)

omit [Fintype C] in
theorem share_ge (X : I → C) (ha : ∀ i, 0 ≤ a i) (i : I) : a i ≤ share X a i := by
  simpa [share,mark] using
    single_le_sum (f:=fun v => a v * mark (X v = X i))
      (fun v _ => mul_nonneg (ha v) (mark_nonneg _)) (mem_univ i)

/-- The weights need not be normalized. -/
theorem favorites (top : ∀ v j, P v (X v) ≤ P v j)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hl : 0 ≤ L)
    (q : Vec) (hq : ∀ i, 0 ≤ q i) (mass : 1 ≤ ∑ i, q i)
    (test : ∀ i, q i * (1-share X a i) ≤ L*a i) :
    ∃ p, Good P a L p := by
  let Q := ∑ i, q i
  have pos : 0 < Q := zero_lt_one.trans_le mass
  let w : Lottery I := ⟨fun i => q i / Q,fun i => div_nonneg (hq i) pos.le,
    by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ pos.ne'⟩
  obtain ⟨p,hp⟩ := image_lottery X w
  refine ⟨p,fun x D f bias => ?_⟩
  obtain ⟨k,hk⟩ := bias.zero
  rw [hp]
  unfold expect
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h : (∑ v, a v * f v (X i)) ≤ (1-share X a i) * x (X i) := by
    conv_rhs => lhs; lhs; rw [← hs]
    unfold share
    rw [← sum_sub_distrib,sum_mul]
    refine sum_le_sum fun v _ => ?_
    by_cases he : X v = X i
    · have h₀ : f v (X i) ≤ 0 := (bias.suffix v _ k (he ▸ top v k)).trans_eq hk
      simpa [mark,he] using mul_nonpos_of_nonneg_of_nonpos (ha v) h₀
    simpa [mark,he] using mul_le_mul_of_nonneg_left (bias.suffix v (X i) (X i) le_rfl) (ha v)
  have he : x (X i) ≤ D i := by simpa [hk] using bias.drop i _ k (top i k)
  have hw : w.prob i * (1-share X a i) ≤ L*a i := by
    change q i / Q * _ ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    exact (test i).trans (le_mul_of_one_le_right (mul_nonneg hl (ha i)) mass)
  linarith only [mul_le_mul_of_nonneg_left h (w.nonneg i),
    mul_le_mul_of_nonneg_right hw (bias.nn (X i)),
    mul_le_mul_of_nonneg_left he (mul_nonneg hl (ha i))]

theorem odds (top : ∀ v j, P v (X v) ≤ P v j)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hl : ref ≤ L)
    (lead : 1 ≤ ref * ∑ i, a i / (1-a i)) : ∃ p, Good P a L p := by
  let q (i : I) := ref * (a i / (1-a i))
  have hr : 0 ≤ ref := by norm_num [ref]
  have hle (i : I) : 0 ≤ 1-a i := sub_nonneg.mpr
    ((single_le_sum (f:=a) (fun v _ => ha v) (mem_univ i)).trans hs.le)
  have hq (i : I) : 0 ≤ q i := mul_nonneg hr (div_nonneg (ha i) (hle i))
  rw [mul_sum] at lead
  refine favorites top ha hs (hr.trans hl) q hq lead fun i => ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (share_ge X ha i) 1) (hq i)).trans ?_
  rcases (hle i).eq_or_lt with he|hp
  · rw [← he,mul_zero]
    exact mul_nonneg (hr.trans hl) (ha i)
  unfold q
  rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_right hl (ha i)

end TruthMines.MetricVoting.ThreeTypes

end

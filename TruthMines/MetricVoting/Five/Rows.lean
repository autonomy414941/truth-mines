module

public import TruthMines.MetricVoting.Five.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Suffix minima and drops on a ballot -/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

variable {V : Type} [Fintype V] {P : V → C → ℕ} {r : C → ℕ} {x : C → ℝ} {a b : C}

theorem suffix_le (x : C → ℝ) (h : r a ≤ r b) : suffix r x a ≤ x b :=
  inf'_le x (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem le_suffix {t : ℝ} (h : ∀ b, r a ≤ r b → t ≤ x b) : t ≤ suffix r x a :=
  le_inf' _ _ fun b hb => h b (mem_filter.mp hb).2

theorem le_drop (r : C → ℕ) (x : C → ℝ) (a : C) :
    x a - suffix r x a ≤ drop r x :=
  le_sup' (fun j => x j - suffix r x j) (mem_univ a)

theorem drop_nonneg (r : C → ℕ) (x : C → ℝ) : 0 ≤ drop r x :=
  (sub_nonneg.mpr (suffix_le x (le_refl (r (.inl 0))))).trans (le_drop r x _)

theorem diff_le_drop (x : C → ℝ) (h : r a ≤ r b) : x a - x b ≤ drop r x :=
  (sub_le_sub_left (suffix_le x h) _).trans (le_drop r x a)

theorem drop_le {t : ℝ} (h : ∀ a b, r a ≤ r b → x a - x b ≤ t) : drop r x ≤ t := by
  refine sup'_le _ _ fun j _ => sub_le_comm.mp ?_
  exact le_suffix fun k hk => sub_le_comm.mpr (h j k hk)

noncomputable def entry (L : ℝ) (r : C → ℕ) (x : C → ℝ) (j : C) : ℝ :=
  suffix r x j - L * drop r x

noncomputable def score (L : ℝ) (P : V → C → ℕ) (x : C → ℝ) (j : C) : ℝ :=
  ∑ v, entry L (P v) x j

def Pass (L : ℝ) (P : V → C → ℕ) (p : Lottery C) (x : C → ℝ) : Prop :=
  ∑ j, p.prob j * score L P x j ≤ 0

def Feasible (L : ℝ) (P : V → C → ℕ) : Prop :=
  ∃ p : Lottery C, ∀ x, (∀ j, 0 ≤ x j) → (∃ j, x j = 0) → Pass L P p x

theorem Pass.mono {L L' : ℝ} {p : Lottery C} (h : Pass L P p x) (hL : L ≤ L') :
    Pass L' P p x := by
  refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg j)) h
  exact sum_le_sum fun v _ => sub_le_sub_left
    (mul_le_mul_of_nonneg_right hL (drop_nonneg (P v) x)) _

private theorem scale_suffix (r : C → ℕ) (x : C → ℝ) (j : C) {s : ℝ} (hs : 0 ≤ s) :
    suffix r (fun i => s * x i) j = s * suffix r x j := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_inf'
      (s := univ.filter fun k => r j ≤ r k) ⟨j,by simp⟩ x
    unfold suffix
    rw [he]
    exact inf'_le _ hi
  exact le_suffix fun k hk => mul_le_mul_of_nonneg_left (suffix_le x hk) hs

theorem scale_entry (L : ℝ) (r : C → ℕ) (x : C → ℝ) (j : C) {s : ℝ} (hs : 0 ≤ s) :
    entry L r (fun i => s * x i) j = s * entry L r x j := by
  have hd : drop r (fun i => s * x i) = s * drop r x := by
    refine le_antisymm (drop_le fun a b hab => ?_) ?_
    · rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (diff_le_drop x hab) hs
    obtain ⟨i,_,he⟩ := exists_mem_eq_sup' univ_nonempty (fun a => x a - suffix r x a)
    change drop r x = _ at he
    rw [he,mul_sub,← scale_suffix _ _ _ hs]
    exact le_drop r (fun i => s * x i) _
  rw [entry,hd,scale_suffix _ _ _ hs,entry]
  ring

theorem pass_of_normalized {L : ℝ} {p : Lottery C}
    (h : ∀ x, Normalized x → Pass L P p x)
    (hx : ∀ j, 0 ≤ x j) (hz : ∃ i, x i = 0) : Pass L P p x := by
  let s := ∑ i, x i
  have hs : 0 ≤ s := sum_nonneg fun i _ => hx i
  rcases hs.eq_or_lt with he | hp
  · have h0 := (sum_eq_zero_iff_of_nonneg (s := univ) (f := x) (fun i _ => hx i)).mp he.symm
    rw [show x = (fun j => 0 * x j) from funext fun j => by simp [h0 j (mem_univ j)]]
    simp only [Pass,score,scale_entry _ _ _ _ le_rfl]
    simp
  obtain ⟨a,ha⟩ := hz
  have hh := h (fun i => s⁻¹ * x i) ⟨fun i => mul_nonneg (inv_nonneg.mpr hp.le) (hx i),
    ⟨a,by simp [ha]⟩,by rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne'⟩
  simp only [Pass,score,scale_entry _ _ _ _ (inv_nonneg.mpr hp.le),
    ← mul_sum,mul_left_comm (p.prob _) s⁻¹] at hh
  exact nonpos_of_mul_nonpos_right hh (inv_pos.mpr hp)

end TruthMines.MetricVoting.Five

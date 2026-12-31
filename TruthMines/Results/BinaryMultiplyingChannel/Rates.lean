module

public import TruthMines.Results.BinaryMultiplyingChannel.Tasks
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Rates

/-!
# Time per nat and simultaneous compression

`price` is the optimal asymptotic number of channel uses per nat in each
direction. A paired source consists of two independent copies with the
roles of the terminals reversed in the second. This lets a disclosure in
one direction in a single copy use both directions in the actual code.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real Topology
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- An asymptotic upper bound in channel uses per message bit per terminal. -/
def TimeBound (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∃ k : ℕ, (k : ℝ) ≤ m * (r + ε) ∧ Code m k ε

theorem TimeBound.trivial : TimeBound 2 := by
  intro ε hε
  filter_upwards with m
  refine ⟨m + m, ?_, fun _ b ↦ b, fun a _ ↦ a, ?_, ?_⟩
  · push_cast
    nlinarith [(show (0 : ℝ) ≤ m by positivity)]
  · simpa [Exact, two_mul] using Exact.bits m
  · simpa [error, ind] using hε.le

theorem TimeBound.nonneg {r : ℝ} (h : TimeBound r) : 0 ≤ r := by
  by_contra! hr
  obtain ⟨n, hn, k, hk, _⟩ := ((eventually_gt_atTop 0).and
    (h (-r / 2) (by linarith))).exists
  exact (not_lt.mpr (Nat.cast_nonneg k)) (hk.trans_lt
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (by linarith)))

def price : ℝ := sInf {r | TimeBound r} / log 2

private theorem price_mul : price * log 2 = sInf {r | TimeBound r} :=
  div_mul_cancel₀ _ ln2_pos.ne'

theorem price_nonneg : 0 ≤ price :=
  div_nonneg (Real.sInf_nonneg fun _ h ↦ TimeBound.nonneg h) ln2_pos.le

theorem price_le {r : ℝ} (h : TimeBound r) : price * log 2 ≤ r := by
  rw [price_mul]
  exact csInf_le ⟨0, fun _ ht ↦ TimeBound.nonneg ht⟩ h

theorem price_possible : TimeBound (price * log 2) := by
  rw [price_mul]
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt
    (show {r | TimeBound r}.Nonempty from ⟨2, .trivial⟩)
    (lt_add_of_pos_right (sInf {r | TimeBound r}) (half_pos hε))
  filter_upwards [(show TimeBound t from ht) _ (half_pos hε)] with m hm
  obtain ⟨k, hk, p, q, h, h'⟩ := hm
  refine ⟨k, hk.trans ?_, p, q, h, by linarith⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  linarith

theorem price_codes {a r ε : ℝ} (ha : 0 ≤ a) (hr : price * a < r) (hε : 0 < ε) :
    ∃ s : ℝ, a < s ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m k : ℕ, (k : ℝ) ≤ n * r ∧ exp (n * s) ≤ Fintype.card (Word Bool m) ∧ Code m k ε := by
  have h : a / log 2 * (price * log 2) < r := by
    rwa [mul_comm price, ← mul_assoc, div_mul_cancel₀ _ ln2_pos.ne', mul_comm]
  obtain ⟨s, t, hs, ht, hround⟩ :=
    round_budget (div_nonneg ha ln2_pos.le) (mul_nonneg price_nonneg ln2_pos.le) h
  let δ := min ε (t - price * log 2)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr ht)
  refine ⟨s * log 2, (div_lt_iff₀ ln2_pos).mp hs, ?_⟩
  filter_upwards [hround, (scale_tendsto ((div_nonneg ha ln2_pos.le).trans_lt hs)).eventually
    (price_possible δ hδ)] with n hn hc
  obtain ⟨k, hk, p, q, hp, he⟩ := hc
  refine ⟨⌈n * s⌉₊, k, le_trans (hk.trans ?_) hn, ?_, p, q, hp, he.trans (min_le_left _ _)⟩
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (le_sub_iff_add_le'.mp (min_le_right ε (t - price * log 2)))
  · simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    have hpow (m : ℕ) : (2 : ℝ) ^ m = exp (m * log 2) := by
      rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hpow, ← mul_assoc, exp_le_exp]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) ln2_pos.le

abbrev Twin (Ω : Type) (n : ℕ) := Word Ω n × Word Ω n

variable {Ω X Y : Type} [Fintype Ω] [Nonempty Ω]

def samples (x : Ω → X) (y : Ω → Y) (n : ℕ) (z : Twin Ω n) :
    Word X n × Word Y n := (x ∘ z.1, y ∘ z.2)

def first (x : Ω → X) (n : ℕ) (z : Twin Ω n) : Word X n := x ∘ z.1

def second (x : Ω → X) (n : ℕ) (z : Twin Ω n) : Word X n := x ∘ z.2

theorem communicate [Fintype X] (x : Ω → X) (y : Ω → Y) :
    Within (samples x y) (samples y x) (second x) (first x)
      (price * avg (surprise x y)) := by
  intro r hr ε hε
  have : Nonempty X := Nonempty.map x inferInstance
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨s, hs, hp⟩ := price_codes (avg_nonneg (surprise_nonneg x y)) hr hδ
  filter_upwards [hp, short_lists x y hs hδ] with n hn hlist
  obtain ⟨m, k, hk, hm, f, g, hfg, he⟩ := hn
  obtain ⟨L, hL⟩ := hlist
  obtain ⟨p, q, h, hl⟩ := bin_talk hfg (fun w : Word Ω n ↦ x ∘ w)
    (fun w : Word Ω n ↦ x ∘ w) (fun w ↦ L (y ∘ w)) (fun w ↦ L (y ∘ w))
  refine ⟨k, hk, k, _, _, le_rfl,
    h.pre (fun a : Word X n × Word Y n ↦ (a.1, L a.2))
      (fun b : Word Y n × Word X n ↦ (L b.1, b.2)), ?_⟩
  rw [loss, avg_prod]
  exact hl.trans (by linarith [hL (Word Bool m) hm])

end TruthMines.BMC

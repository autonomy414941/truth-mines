module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.RandomTranslateCoverage.Concentration
public import TruthMines.Results.RandomTranslateCoverage.Mixing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A deterministic family of representatives

Each nonempty shift set is encoded by its size and a short word approximating
all its Fourier coefficients at once. For each realized code we choose one
actual set, preserving cardinalities exactly.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real ZMod
open scoped BigOperators

variable {α : Type*} [Fintype α] [Nonempty α] {N n : ℕ} [NeZero N] {η : ℝ}

/-- Word count for one character, also applicable to the prefix sums. -/
theorem word_deviation (f : α → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) {r m : ℝ}
    (hm : 0 < m) (hn : (n : ℝ) ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 8 * m)
    (bad : Finset (Fin n → α))
    (hbad : ∀ x ∈ bad, r ≤ ‖(∑ i, f (x i)) - n * (𝔼 a, f a)‖) :
    (bad.card : ℝ) ≤ 4 * ((Fintype.card α : ℝ) ^ n * exp (-(r ^ 2) / (64 * m))) := by
  let g (x : Fin n → α) := ∑ i, f (x i)
  have hg (i : Fin n) (x y : Fin n → α) (h : ∀ j, j ≠ i → x j = y j) :
      ‖g x - g y‖ ≤ 2 := by
    unfold g
    rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)
      (fun j _ hj => by rw [h _ hj, sub_self])]
    exact (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans (by norm_num))
  rw [show 64 * m = 16 * m * 2 ^ 2 by ring]
  apply complex_diff_tail g hg (by norm_num) hm hn hr (by linarith) bad
  simpa only [g, expect_word_sum] using hbad

private lemma empirical_word (f : ZMod N → α → ℂ) (hf : ∀ j a, ‖f j a‖ ≤ 1)
    (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1)
    (hsize : 4 * N * exp (-(n * η ^ 2) / 64) < 1) :
    ∃ x : Fin n → α, ∀ j, ‖(∑ i, f j (x i)) - n * (𝔼 a, f j a)‖ ≤ n * η := by
  classical
  let D (j : ZMod N) := univ.filter fun x : Fin n → α =>
    n * η < ‖(∑ i, f j (x i)) - n * (𝔼 a, f j a)‖
  let Ω := (univ : Finset (Fin n → α))
  have hn' : 0 < (n : ℝ) := by positivity
  have hc : (Ω.card : ℝ) = (Fintype.card α : ℝ) ^ n := by simp [Ω]
  have hD (j : ZMod N) : ((D j).card : ℝ) ≤
      4 * (Ω.card * exp (-(n * η ^ 2) / 64)) := by
    have hu := word_deviation _ (hf j) hn' le_rfl (show 0 ≤ n * η by positivity)
      (by nlinarith) (D j) (fun x hx => (mem_filter.mp hx).2.le)
    rwa [hc, ← show -((n * η) ^ 2) / (64 * n) = -(n * η ^ 2) / 64 by field_simp]
  have hs : ((univ.biUnion D).card : ℝ) < Ω.card := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    apply lt_of_le_of_lt (sum_le_sum (fun j _ => hD j))
    rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card]
    have hΩ : 0 < (Ω.card : ℝ) := by rw [hc]; positivity
    linarith only [mul_lt_mul_of_pos_right hsize hΩ]
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hs)
  exact ⟨x, fun j => le_of_not_gt fun h => hx
    (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)⟩

private noncomputable def empirical (w : Fin n → ZMod N) (j : ZMod N) : ℂ :=
  (∑ i, stdAddChar (w i * j)) / (n : ℂ)

private lemma encode_set (B : Finset (ZMod N)) (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1)
    (hsize : 4 * N * exp (-(n * η ^ 2) / 64) < 1) :
    ∃ w : Fin n → ZMod N, ∀ j, ‖phaseSum B j - B.card * empirical w j‖ ≤ B.card * η := by
  by_cases hb : B.Nonempty
  · let _ : Nonempty ↥B := hb.to_subtype
    let f (j : ZMod N) (a : B) : ℂ := stdAddChar (a.val * j)
    obtain ⟨x, hx⟩ := empirical_word f (fun _ _ => (AddChar.norm_apply _ _).le) hn hη hη' hsize
    let w (i : Fin n) : ZMod N := (x i).val
    refine ⟨w, fun j => ?_⟩
    have hm : (𝔼 a, f j a) = phaseSum B j / (B.card : ℂ) := by
      rw [expect_eq_sum_div_card, card_univ, Fintype.card_coe]
      exact congrArg (· / (B.card : ℂ)) (sum_coe_sort B fun a => stdAddChar (a * j))
    have hc : (B.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hb).ne'
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hdiff : phaseSum B j - B.card * empirical w j =
        -((B.card : ℂ) / n) * ((∑ i, f j (x i)) - n * (𝔼 a, f j a)) := by
      rw [hm]
      change phaseSum B j - B.card * ((∑ i, f j (x i)) / (n : ℂ)) = _
      field_simp
      ring
    rw [hdiff, norm_mul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (hx j) (by positivity : 0 ≤ (B.card : ℝ) / n)).trans_eq
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp hb]
    exact ⟨fun _ => 0, fun j => by simp [phaseSum]⟩

/-- Finite form of (4). The single representative map works at all budgets.
For each T only (T+1)N^n different sets occur among inputs of size at most T. -/
theorem representatives (N : ℕ) [NeZero N] (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1)
    (hsize : 4 * N * exp (-(n * η ^ 2) / 64) < 1) :
    ∃ rep : Finset (ZMod N) → Finset (ZMod N),
      (∀ B, (rep B).card = B.card) ∧
      (∀ B j, ‖phaseSum B j - phaseSum (rep B) j‖ ≤ 2 * B.card * η) ∧
      ∀ T : ℕ, ∃ family : Finset (Finset (ZMod N)),
        family.card ≤ (T + 1) * N ^ n ∧ ∀ B, B.card ≤ T → rep B ∈ family := by
  classical
  choose w hw using (fun B : Finset (ZMod N) => encode_set B hn hη hη' hsize)
  let code (B : Finset (ZMod N)) := (B.card, w B)
  let get := Function.invFun code
  let rep (B : Finset (ZMod N)) := get (code B)
  have he (B : Finset (ZMod N)) : code (rep B) = code B := Function.invFun_eq ⟨B, rfl⟩
  have hc (B : Finset (ZMod N)) : (rep B).card = B.card := congrArg Prod.fst (he B)
  refine ⟨rep, hc, ?_, ?_⟩
  · intro B j
    have hword : w (rep B) = w B := congrArg Prod.snd (he B)
    have h := hw (rep B) j
    rw [hc, hword, norm_sub_rev] at h
    apply (norm_sub_le_norm_sub_add_norm_sub _ (B.card * empirical (w B) j) _).trans
    exact (add_le_add (hw B j) h).trans_eq (by ring)
  · intro T
    let S := (range (T + 1)) ×ˢ (univ : Finset (Fin n → ZMod N))
    refine ⟨S.image get, card_image_le.trans ?_, ?_⟩
    · simp [S, ZMod.card]
    · intro B hB
      exact mem_image.mpr ⟨code B, mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hB),
        mem_univ _⟩, rfl⟩

/-- The uniform deterministic inputs for the probability argument. -/
def Approximates (k : ℕ) (rep : Finset (ZMod N) → Finset (ZMod N)) : Prop :=
  (∀ B, (rep B).card = B.card) ∧
  (∀ B j, ‖phaseSum B j - phaseSum (rep B) j‖ ≤ 2 * B.card * (k : ℝ) ^ (-1 / 8 : ℝ)) ∧
  ∀ T : ℕ, ∃ family : Finset (Finset (ZMod N)),
    family.card ≤ (T + 1) * N ^ ⌈(k : ℝ) ^ (1 / 3 : ℝ)⌉₊ ∧ ∀ B, B.card ≤ T → rep B ∈ family

open Filter

/-- At the specific word length and tolerance in (4), a single asymptotic
threshold works simultaneously for the whole range of group sizes. -/
theorem eventually_approximates :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], (N : ℝ) ≤ (k : ℝ) ^ 3 →
      ∃ rep : Finset (ZMod N) → Finset (ZMod N), Approximates k rep := by
  have he : ∀ᶠ k : ℕ in atTop,
      log (k : ℝ) / (k : ℝ) ^ (1 / 12 : ℝ) < 1 / 256 :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [he, eventually_ge_atTop 4] with k hk h4
  intro N _ hN
  have h4' : 4 ≤ (k : ℝ) := by exact_mod_cast h4
  have hk' : (0 : ℝ) < k := by linarith
  have hn := Nat.ceil_pos.mpr (rpow_pos_of_pos hk' (1 / 3 : ℝ))
  have hη := rpow_pos_of_pos hk' (-1 / 8 : ℝ)
  refine representatives N hn hη
    (rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) ?_
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have hu : 4 * (N : ℝ) ≤ (k : ℝ) ^ 4 := by
    rw [pow_succ, mul_comm _ (k : ℝ)]
    exact mul_le_mul h4' hN (by positivity) hk'.le
  apply lt_of_le_of_lt hu
  rw [← log_lt_iff_lt_exp (by positivity), log_pow]
  have hr := mul_le_mul_of_nonneg_right (Nat.le_ceil ((k : ℝ) ^ (1 / 3 : ℝ)))
    (sq_nonneg ((k : ℝ) ^ (-1 / 8 : ℝ)))
  conv_lhs at hr =>
    rw [← rpow_mul_natCast hk'.le, ← rpow_add hk', show
      (1 / 3 : ℝ) + -1 / 8 * (↑(2 : ℕ) : ℝ) = 1 / 12 by norm_num]
  rw [div_lt_iff₀ (rpow_pos_of_pos hk' _)] at hk
  norm_num
  linarith only [hk, hr]

end TruthMines.Results.RandomTranslateCoverage

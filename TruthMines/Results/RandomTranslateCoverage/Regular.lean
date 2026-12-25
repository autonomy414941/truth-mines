module

public import TruthMines.Results.RandomTranslateCoverage.Frequency
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on the Fourier coefficients and differences of a prefix
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section

open ZMod

variable {N n : ℕ} [NeZero N] {k L : ℝ}

private def pairs (P : Finset (ZMod N)) (v : ZMod N) : ℝ :=
  (P.filter fun a => a + v ∈ P).card

/-- Adding a point changes the count by at most two, and only if the
point is among at most twice as many choices as there are old points. -/
private lemma pair_step (P : Finset (ZMod N)) (v : ZMod N) (hv : v ≠ 0) :
    (𝔼 b, exp (pairs (insert b P) v)) ≤ exp (pairs P v) * exp (16 * P.card / N) := by
  let E := P.image (fun a => a + v) ∪ P.image (fun a => a - v)
  let A := P.filter fun a => a + v ∈ P
  have he : (E.card : ℝ) ≤ 2 * P.card := by
    have hc : E.card ≤ P.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rw [two_mul, ← Nat.cast_add]
    exact_mod_cast hc
  have hpt (b : ZMod N) : exp (pairs (insert b P) v) ≤
      exp (pairs P v) * (1 + if b ∈ E then 8 else 0) := by
    let B := (insert b P).filter fun a => a + v ∈ insert b P
    have hs (a : ZMod N) (ha : a ∈ B) :
        a ∈ A ∨ (b ∈ E ∧ (a = b ∨ a = b - v)) := by
      obtain ⟨hb,hc⟩ := mem_filter.mp ha
      rcases mem_insert.mp hb with rfl|ha'
      · have hh := (mem_insert.mp hc).resolve_left (by simpa using hv)
        exact Or.inr ⟨mem_union_right _ (mem_image.mpr ⟨_, hh, add_sub_cancel_right ..⟩),
          Or.inl rfl⟩
      rcases mem_insert.mp hc with heq|hp
      · exact Or.inr ⟨mem_union_left _ (mem_image.mpr ⟨a,ha',heq⟩),
          Or.inr (eq_sub_iff_add_eq.mpr heq)⟩
      · exact Or.inl (mem_filter.mpr ⟨ha',hp⟩)
    by_cases h : b ∈ E
    · have hsub : B ⊆ insert b (insert (b-v) A) := by
        intro a ha
        simp only [mem_insert]
        rcases hs a ha with h'|⟨_,h'⟩ <;> tauto
      have hh := (card_le_card hsub).trans ((card_insert_le ..).trans
        (Nat.add_le_add_right (card_insert_le ..) _))
      have hc : pairs (insert b P) v ≤ pairs P v + 2 := by
        change (B.card : ℝ) ≤ A.card + 2
        exact_mod_cast (show B.card ≤ A.card + 2 from hh)
      rw [ite_eq_left h]
      apply (exp_le_exp.mpr hc).trans
      rw [exp_add, show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      nlinarith [exp_one_lt_three, exp_pos 1]
    · rw [ite_eq_right h, add_zero, mul_one, exp_le_exp]
      exact Nat.cast_le.mpr (card_le_card (show B ⊆ A from fun a ha =>
        (hs a ha).resolve_right (fun hc => h hc.1)))
  apply (expect_le_expect (s := univ) (fun b _ => hpt b)).trans
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans _ (add_one_le_exp _)
  rw [expect_eq_sum_div_card, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, card_univ, ZMod.card, add_comm]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

private lemma pair_moment (v : ZMod N) (hv : v ≠ 0) (hn : (n : ℝ) ≤ k) :
    (𝔼 y : Word N n, exp (pairs (univ.image y) v)) ≤ exp (n * (16 * k / N)) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    have hn' : (n : ℝ) ≤ k := by push_cast at hn; linarith
    rw [expect_cons, expect_comm]
    simp_rw [cons_rows]
    have hpt (y : Word N n) : (𝔼 a, exp (pairs (insert a (univ.image y)) v)) ≤
        exp (pairs (univ.image y) v) * exp (16 * k / N) := by
      apply (pair_step _ v hv).trans
      have h : ((univ.image y).card : ℝ) ≤ k :=
        (Nat.cast_le.mpr card_image_le).trans (by simpa using hn')
      gcongr
    apply (expect_le_expect (s := univ) (fun y _ => hpt y)).trans
    rw [← expect_mul, Nat.cast_succ, add_mul, one_mul, exp_add]
    exact mul_le_mul_of_nonneg_right (ih hn') (exp_pos _).le

private lemma pair_tail (v : ZMod N) (hv : v ≠ 0) (hk : 0 < k)
    (hn : (n : ℝ) ≤ k) (hN : k ^ 2 ≤ N) (hL : 1024 ≤ L) :
    Typically (fun y : Word N n => pairs (univ.image y) v ≤ L ^ 2) (exp (-12 * L)) := by
  intro bad hb
  have hn' := NeZero.pos N
  have h := pair_moment v hv hn
  have hu : n * (16 * k / N) ≤ 16 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  replace h := h.trans (exp_le_exp.mpr hu)
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀] at h <;> try positivity
  apply (mul_le_mul_iff_left₀ (exp_pos (L^2))).mp
  rw [mul_assoc, ← exp_add]
  calc
    _ = ∑ _y ∈ bad, exp (L^2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ bad, exp (pairs (univ.image y) v) := by
      exact sum_le_sum fun y hy => exp_le_exp.mpr (not_le.mp (hb y hy)).le
    _ ≤ ∑ y : Word N n, exp (pairs (univ.image y) v) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := h.trans (by rw [mul_comm]; gcongr; nlinarith)


def Regular (P : Finset (ZMod N)) (k L : ℝ) : Prop :=
  DifferenceBound P (L ^ 2) ∧ ∀ j ≠ 0, ‖phaseSum P j‖ ≤ √k * L

/-- Prefix regularity is tested only once per cut. Its failure probability
does not have to pay for a union over representative assignments. -/
theorem regular_typically (hk : 0 < k) (hn : (n : ℝ) ≤ k) (hN : k ^ 2 ≤ N)
    (hu : (N : ℝ) ≤ exp (3 * L)) (hL : 1024 ≤ L) (hl : L ^ 2 ≤ k) :
    Typically (fun y : Word N n => Function.Injective y → Regular (univ.image y) k L)
      (exp (-8 * L)) := by
  let I := (univ : Finset (ZMod N)).erase 0
  have hp := Typically.all I (p := fun v y => pairs (univ.image y) v ≤ L ^ 2)
    (fun v hv => pair_tail v (mem_erase.mp hv).1 hk hn hN hL)
  have hf (v : ZMod N) (hv : v ∈ I) :
      Typically (fun y : Word N n => Function.Injective y →
        ‖phaseSum (univ.image y) v‖ ≤ √k * L) (4 * exp (-12 * L)) := by
    intro bad hb
    let f (x : ZMod N) := stdAddChar (x * v)
    have hzero : (𝔼 x, f x) = 0 := by
      simp [expect_eq_sum_div_card, f, AddChar.sum_mulShift v (isPrimitive_stdAddChar N),
        (mem_erase.mp hv).1]
    have hsl : L ≤ √k := (Real.le_sqrt (by linarith) hk.le).mpr hl
    have hr : √k * L ≤ 8 * k := by
      nlinarith [Real.mul_self_sqrt hk.le, Real.sqrt_nonneg k]
    have hl' : 0 < L := by linarith
    have hh := word_deviation f (fun _ => (AddChar.norm_apply _ _).le) hk hn
      (by positivity) hr bad (by
        intro y hy
        obtain ⟨hi,h⟩ := not_forall.mp (hb y hy)
        rw [hzero, mul_zero, sub_zero]
        rw [phaseSum, sum_image hi.injOn] at h
        exact (not_le.mp h).le)
    rw [word_size, mul_left_comm]
    rw [ZMod.card, mul_pow, Real.sq_sqrt hk.le] at hh
    apply hh.trans
    have he : -(k * L ^ 2) / (64 * k) ≤ -12 * L := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_nonneg hk.le (show 0 ≤ L ^ 2 - 768 * L by nlinarith)]
    gcongr
  refine ((hp.and (Typically.all I hf)).mono ?_).weaken ?_
  · rintro y ⟨h₁,h₂⟩ hy
    refine ⟨fun b c hc => ?_, fun j hj => h₂ j (mem_erase.mpr ⟨hj,mem_univ _⟩) hy⟩
    simpa only [pairs, ← add_sub_assoc] using
      h₁ (b-c) (mem_erase.mpr ⟨sub_ne_zero.mpr hc.symm, mem_univ _⟩)
  · have hi : (I.card : ℝ) ≤ exp (3 * L) :=
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (ZMod.card N))).trans hu
    have he : 5 ≤ exp L := by linarith [add_one_le_exp L]
    calc
      _ = 5 * I.card * exp (-12 * L) := by ring
      _ ≤ exp L * exp (3 * L) * exp (-12 * L) := by gcongr
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

end

end TruthMines.Results.RandomTranslateCoverage

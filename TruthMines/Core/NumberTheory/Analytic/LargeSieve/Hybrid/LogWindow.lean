-- SPDX-License-Identifier: Apache-2.0
-- Logarithmic diameter estimates adapted from openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- The weighted character estimate below instead uses the existing Core multiplicative large sieve.
module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The weighted multiplicative sieve restricted to the logarithmic window -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid
open scoped BigOperators Classical

/-- Zero-extension to the interval permits the sharp integer-interval bound of the Core sieve. -/
private theorem packed_sum {A : Type*} [AddCommMonoid A] (S : Finset ℕ) (J M : ℕ)
    (hS : ∀ n ∈ S, J ≤ n ∧ n < J + M) (f : ℕ → A) :
    (∑ n ∈ S, f n) = ∑ z ∈ Finset.Ioc ((J : ℤ) - 1) ((J : ℤ) - 1 + M),
        if z.toNat ∈ S then f z.toNat else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    have := hS n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc, Int.toNat_natCast]
    exact ⟨⟨by omega, by omega⟩, hn⟩
  · intro a _ b _ hab
    exact_mod_cast hab
  · intro z hz
    obtain ⟨hI, hzS⟩ := Finset.mem_filter.mp hz
    have := (Finset.mem_Ioc.mp hI).1
    exact ⟨z.toNat, hzS, by omega⟩
  · intro n _
    simp

/-- Restrict an integer-interval sieve to a finite set of natural numbers by
zero extension; the same conductor weights are retained. -/
theorem packed_sieve_of_bound (S : Finset ℕ) (J M Q : ℕ)
    (hS : ∀ n ∈ S, J ≤ n ∧ n < J+M) (a : ℕ → ℂ) (w : ℕ → ℝ)
    (hbound : (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ z ∈ Finset.Ioc ((J:ℤ)-1) ((J:ℤ)-1+M),
          (if z.toNat ∈ S then a z.toNat else 0) * χ (z : ZMod q)‖ ^ 2) ≤
      ((M:ℝ)-1+(Q:ℝ)^2) * ∑ z ∈ Finset.Ioc ((J:ℤ)-1) ((J:ℤ)-1+M),
          ‖(if z.toNat ∈ S then a z.toNat else 0)‖ ^ 2) :
    (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) ≤
      ((M:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let b : ℤ → ℂ := fun z => if z.toNat ∈ S then a z.toNat else 0
  have hP (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ S, a n * χ (n : ZMod q)) =
      ∑ z ∈ Finset.Ioc ((J : ℤ) - 1) ((J : ℤ) - 1 + M), b z * χ (z : ZMod q) := by
    rw [packed_sum S J M hS]
    apply Finset.sum_congr rfl
    intro z hz
    have hz0 : 0 ≤ z := by have := (Finset.mem_Ioc.mp hz).1; omega
    have he : (z.toNat : ZMod q) = (z : ZMod q) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
    simp only [b, he]
    split_ifs <;> simp
  have hE : (∑ n ∈ S, ‖a n‖ ^ 2) =
      ∑ z ∈ Finset.Ioc ((J : ℤ) - 1) ((J : ℤ) - 1 + M), ‖b z‖ ^ 2 := by
    rw [packed_sum S J M hS]
    apply Finset.sum_congr rfl
    intro z _
    simp only [b]
    split_ifs <;> simp
  simp_rw [hP]
  rw [hE]
  exact hbound

private theorem weighted_packed_sieve (S : Finset ℕ) (J M Q : ℕ)
    (hS : ∀ n ∈ S, J ≤ n ∧ n < J + M) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) ≤
      ((M : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  exact packed_sieve_of_bound S J M Q hS a (fun q => q / q.totient)
    (multiplicative_large_sieve Q ((J:ℤ)-1) M (fun z => if z.toNat ∈ S then a z.toNat else 0))

private theorem sub_le_mul_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * (Real.log y - Real.log x) := by
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne'] at h
  field_simp at h
  nlinarith

 private theorem log_window_diameter {n m N : ℕ} {x h : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnN : n ≤ N) (hmN : m ≤ N) (hh : 0 ≤ h)
    (hln : |Real.log n - x| ≤ h) (hlm : |Real.log m - x| ≤ h) :
    |(n : ℝ) - m| ≤ 2 * N * h := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hmR : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hdn := abs_le.mp hln
  have hdm := abs_le.mp hlm
  rcases le_total (m : ℝ) n with hmn | hnm
  · rw [abs_of_nonneg (sub_nonneg.mpr hmn)]
    have hlog : Real.log n - Real.log m ≤ 2 * h := by linarith
    have hl := sub_le_mul_log_sub hmpos hnpos
    have hprod := mul_le_mul_of_nonneg_left hlog hnpos.le
    have hsize := mul_le_mul_of_nonneg_right hnR (by linarith : 0 ≤ 2 * h)
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hnm)]
    have hlog : Real.log m - Real.log n ≤ 2 * h := by linarith
    have hl := sub_le_mul_log_sub hnpos hmpos
    have hprod := mul_le_mul_of_nonneg_left hlog hmpos.le
    have hsize := mul_le_mul_of_nonneg_right hmR (by linarith : 0 ≤ 2 * h)
    nlinarith

 private theorem log_window_integer_interval (S : Finset ℕ) (N : ℕ) (x h : ℝ)
    (hh : 0 ≤ h)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ |Real.log n - x| ≤ h) :
    ∃ J : ℕ, ∀ n ∈ S, J ≤ n ∧ n < J + (⌈2 * N * h⌉₊ + 1) := by
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne, ?_⟩
    intro n hn
    have hm := hS (S.min' hne) (Finset.min'_mem S hne)
    have hnn := hS n hn
    have hmin := Finset.min'_le S n hn
    refine ⟨hmin, ?_⟩
    have hd := log_window_diameter hnn.1 hm.1 hnn.2.1 hm.2.1 hh hnn.2.2 hm.2.2
    have hc := Nat.le_ceil (2 * (N : ℝ) * h)
    have hb : (n : ℝ) - S.min' hne ≤ ⌈2 * (N : ℝ) * h⌉₊ := (le_abs_self _).trans (hd.trans hc)
    have hi : n ≤ S.min' hne + ⌈2 * (N : ℝ) * h⌉₊ := by exact_mod_cast (by linarith : (n : ℝ) ≤ (S.min' hne : ℝ) + ⌈2 * (N : ℝ) * h⌉₊)
    omega
  · exact ⟨0, by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩

/-- A logarithmic window of radius h fits in an integer interval whose length is
bounded by the same local scale at each of its occupied integers. -/
private theorem log_window_packed_support (S : Finset ℕ) (N : ℕ)
    (x h : ℝ) (hh : 0 < h) (hsmall : h ≤ 1)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ |Real.log n - x| ≤ h) :
    ∃ J M : ℕ, (∀ n ∈ S, J ≤ n ∧ n < J+M) ∧
      (∀ n ∈ S, (M : ℝ) ≤ 2 * Real.exp 2 * n * h + 2) := by
  let B : ℕ := if hne : S.Nonempty then S.max' hne else 0
  have hb (n : ℕ) (hn : n ∈ S) : n ≤ B := by
    have hne : S.Nonempty := ⟨n, hn⟩
    simpa only [B, dite_eq_left hne] using Finset.le_max' S n hn
  have hbsize (n : ℕ) (hn : n ∈ S) : (B : ℝ) ≤ Real.exp 2 * n := by
    have hne : S.Nonempty := ⟨n, hn⟩
    have hmem : B ∈ S := by simp only [B, dite_eq_left hne]; exact Finset.max'_mem S hne
    have hBn := hS B hmem
    have hnn := hS n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    calc
      (B : ℝ) = Real.exp (Real.log B) := (Real.exp_log hBpos).symm
      _ ≤ Real.exp (2 + Real.log n) := by
        apply Real.exp_le_exp.mpr
        have := abs_le.mp hBn.2.2
        have := abs_le.mp hnn.2.2
        linarith
      _ = _ := by rw [Real.exp_add, Real.exp_log hnpos]
  obtain ⟨J, hJ⟩ := log_window_integer_interval S B x h hh.le
    (fun n hn => ⟨(hS n hn).1, hb n hn, (hS n hn).2.2⟩)
  let M := ⌈2 * (B : ℝ) * h⌉₊ + 1
  refine ⟨J,M,hJ,?_⟩
  intro n hn
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (B : ℝ) * h)
  have hs := mul_le_mul_of_nonneg_right (hbsize n hn) hh.le
  dsimp only [M]
  push_cast
  linarith

/-- Transfer any packed interval sieve for the windowed coefficients to a
coefficient-wise logarithmic-window estimate. -/
theorem localized_sieve_of_packed_bound (N Q : ℕ)
    (x h : ℝ) (hh : 0 < h) (hsmall : h ≤ 1) (W : ℝ → ℂ)
    (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ) (w : ℕ → ℝ)
    (hpacked : ∀ (S : Finset ℕ) (J M : ℕ), S ⊆ Finset.Icc 1 N →
      (∀ n ∈ S, J ≤ n ∧ n < J+M) →
      (∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ S, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
      ((M:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ S, ‖a n * W ((x - Real.log n) / h)‖ ^ 2) :
    (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 N, (2 * Real.exp 2 * n * h + (Q:ℝ)^2 + 2) *
          ‖a n * W ((x - Real.log n) / h)‖ ^ 2 := by
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun n : ℕ => W ((x - Real.log n) / h) ≠ 0
  have hS (n : ℕ) (hn : n ∈ S) :
      1 ≤ n ∧ n ≤ N ∧ |Real.log n - x| ≤ h := by
    obtain ⟨hnN, hne⟩ := Finset.mem_filter.mp hn
    have hw : |(x - Real.log n) / h| < 1 := lt_of_not_ge (fun hy => hne (hW _ hy))
    have hh' : |x - Real.log n| < h := by
      rw [abs_div, abs_of_pos hh, div_lt_one hh] at hw
      exact hw
    exact ⟨(Finset.mem_Icc.mp hnN).1, (Finset.mem_Icc.mp hnN).2,
      by rw [abs_sub_comm]; exact hh'.le⟩
  have hsum {A : Type} [AddCommMonoid A] (g : ℕ → A)
      (hg : ∀ n ∈ Finset.Icc 1 N, W ((x - Real.log n) / h) = 0 → g n = 0) :
      (∑ n ∈ S, g n) = ∑ n ∈ Finset.Icc 1 N, g n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    apply hg n hn
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
  have hpoly (q : ℕ) (χ : DirichletCharacter ℂ q) := hsum (A := ℂ)
    (fun n => a n * W ((x - Real.log n) / h) * χ (n : ZMod q))
    (by intro n _ hn; simp only [hn, mul_zero, zero_mul])
  obtain ⟨J,M,hJ,hM⟩ := log_window_packed_support S N x h hh hsmall hS
  have hp := hpacked S J M (Finset.filter_subset _ _) hJ
  simp_rw [hpoly] at hp
  apply hp.trans
  rw [Finset.mul_sum]
  let term := fun n : ℕ => (2 * Real.exp 2 * n * h + (Q : ℝ) ^ 2 + 2) *
    ‖a n * W ((x - Real.log n) / h)‖ ^ 2
  have he := hsum (A := ℝ) term (by intro n _ hz; simp [term, hz])
  apply le_trans _ he.le
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm := hM n hn
  linarith

theorem localized_multiplicative_sieve (N Q : ℕ)
    (x h : ℝ) (hh : 0 < h) (hsmall : h ≤ 1) (W : ℝ → ℂ)
    (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 N, (2 * Real.exp 2 * n * h + (Q : ℝ) ^ 2 + 2) *
          ‖a n * W ((x - Real.log n) / h)‖ ^ 2 := by
  exact localized_sieve_of_packed_bound N Q x h hh hsmall W hW a (fun q => q / q.totient)
    (fun S J M _ hJ => weighted_packed_sieve S J M Q hJ (fun n => a n * W ((x - Real.log n) / h)))

end TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid

module

public import TruthMines.Core.NumberTheory.Analytic.Waring.Asymptotic
public import TruthMines.Core.NumberTheory.Analytic.Waring.SingularSeriesPositive
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hilbert–Waring from the complete classical asymptotic

The uniform positive singular series guarantees the main term dominates
the fixed power-saving error. Every sufficiently large integer has a
representation by exactly 2^k+1 positive powers. Padding and the trivial
representations of finitely many small integers give a global bound.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace TruthMines.Core.NumberTheory.Analytic

/-- The full real-valued Hardy–Littlewood formula, with a uniformly
positive and bounded arithmetic singular series. -/
theorem waring_asymptotic_real (k s : ℕ) (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) :
    ∃ C δ c B : ℝ, 0 < C ∧ 0 < δ ∧ 0 < c ∧ 0 < B ∧
      (∀ n, c ≤ waringRealSingularSeries k s n ∧ waringRealSingularSeries k s n ≤ B) ∧
      ∀ n : ℕ, 0 < n →
        |(waringRepresentationCount k s n : ℝ) -
          waringRealSingularSeries k s n *
            (Real.Gamma (1+1/(k:ℝ))^s / Real.Gamma ((s:ℝ)/k) *
              (n:ℝ)^((s:ℝ)/k-1))| ≤ C*(n:ℝ)^((s:ℝ)/k-1-δ) := by
  obtain ⟨C,δ,hC,hδ,hbound⟩ := waring_asymptotic k s hk hs
  obtain ⟨c,B,hc,hB,hseries⟩ := waring_singular_series_uniform_bounds hk hs
  refine ⟨C,δ,c,B,hC,hδ,hc,hB,hseries,?_⟩
  intro n hn
  have h := hbound n hn
  rw [waringSingularSeries_real, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Every sufficiently large positive integer is a sum of the prescribed
number of positive powers, in the full classical Hua range. -/
theorem waring_large_representation (k s : ℕ) (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x : Fin s → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i ^ k = n := by
  obtain ⟨C,δ,c,B,hC,hδ,hc,hB,hseries,hbound⟩ := waring_asymptotic_real k s hk hs
  let G := Real.Gamma (1+1/(k:ℝ))^s / Real.Gamma ((s:ℝ)/k)
  have hs0 : 0<s := (Nat.succ_pos (2^k)).trans_le hs
  have hG : 0 < G := by
    dsimp [G]
    apply div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _)
    exact Real.Gamma_pos_of_pos (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_atTop (C/(c*G))))
  refine ⟨max 1 M,?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hmain : C*(n:ℝ)^((s:ℝ)/k-1-δ) < c*(G*(n:ℝ)^((s:ℝ)/k-1)) := by
    have h := hM n ((le_max_right _ _).trans hn)
    have ht : C < (n:ℝ)^δ*(c*G) := (div_lt_iff₀ (by positivity)).mp h
    rw [Real.rpow_sub hn0, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right ht (show 0<(n:ℝ)^((s:ℝ)/k-1) by positivity)]
  have hcount : 0 < (waringRepresentationCount k s n : ℝ) := by
    have hlow := (hseries n).1
    have h := (abs_le.mp (hbound n (by omega))).1
    change -(C*(n:ℝ)^((s:ℝ)/k-1-δ)) ≤
      (waringRepresentationCount k s n : ℝ) -
        waringRealSingularSeries k s n * (G*(n:ℝ)^((s:ℝ)/k-1)) at h
    linarith [mul_le_mul_of_nonneg_right hlow (show 0≤G*(n:ℝ)^((s:ℝ)/k-1) by positivity)]
  have hcount' : 0 < waringRepresentationCount k s n := by exact_mod_cast hcount
  rw [waringRepresentationCount, Fintype.card_pos_iff] at hcount'
  obtain ⟨⟨x,hx⟩⟩ := hcount'
  refine ⟨fun i ↦ (x i).val+1,fun i ↦ Nat.succ_pos ((x i).val),?_⟩
  unfold waringTupleValue at hx
  exact_mod_cast hx

/-- **Hilbert–Waring.** For each k≥2 there is a fixed finite number of
nonnegative kth powers sufficient to represent every natural number. -/
theorem hilbert_waring (k : ℕ) (hk : 2 ≤ k) :
    ∃ S : ℕ, ∀ n : ℕ, ∃ x : Fin S → ℕ, ∑ i, x i ^ k = n := by
  let s := 2^k+1
  obtain ⟨N,hN⟩ := waring_large_representation k s hk le_rfl
  refine ⟨s+N,?_⟩
  intro n
  by_cases hn : N≤n
  · obtain ⟨x,hx,hxsum⟩ := hN n hn
    refine ⟨Fin.append x (fun _ ↦ 0),?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append,zero_pow (show k≠0 by omega),hxsum]
  · refine ⟨fun i ↦ if i.val<n then 1 else 0,?_⟩
    exact sum_ones (show 0<k by omega) (show n≤s+N from (le_of_lt (lt_of_not_ge hn)).trans (Nat.le_add_left N s))

end TruthMines.Core.NumberTheory.Analytic

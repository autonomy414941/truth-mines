module

public import TruthMines.Results.TwistDensity.Statement
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid
import all TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative
import all TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid.LogWindow

/-! # A localized sieve retaining the spacing of the chosen denominators -/

public section

namespace TruthMines.Results.TwistDensity

open Finset TruthMines.Core.NumberTheory.Analytic.LargeSieve
open scoped Classical

private theorem box_sieve (B : Box) (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    (∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Ioc M (M + N), a n * χ (n : ZMod q)‖ ^ 2) ≤
    (N - 1 + B.L) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  have hL := B.one_le
  have hs := additive_large_sieve
    (B.D.sigma fun q => (range q).filter fun b => b.Coprime q)
    (fun p => ((p.2 / p.1 : ℝ) : UnitAddCircle)) (δ := B.L⁻¹)
    (by positivity) (inv_le_one_of_one_le₀ hL) (by
      rintro ⟨q,i⟩ hqi ⟨r,j⟩ hrj hne
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_range] at hqi hrj
      rw [← AddCircle.coe_sub]
      exact B.spacing q hqi.1 r hrj.1 i hqi.2.1 j hrj.2.1 hqi.2.2 hrj.2.2
        (by rintro ⟨rfl,rfl⟩; exact hne rfl)) M N a
  rw [inv_inv, sum_sigma] at hs
  refine le_trans (sum_le_sum fun q hq => ?_) hs
  have hq0 := B.positive q hq
  let : NeZero q := ⟨by omega⟩
  have ht : (1 : ℝ) ≤ q / (q.totient : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)), one_mul]
    exact_mod_cast Nat.totient_le q
  exact (le_mul_of_one_le_left (by positivity) ht).trans
    ((sum_primitive_le _ a).trans_eq (sum_units_eq_sum_coprime _ a))

private theorem packed (B : Box) (S : Finset ℕ) (J M : ℕ)
    (hS : ∀ n ∈ S, J ≤ n ∧ n < J + M) (a : ℕ → ℂ) :
    (∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) ≤
    (M - 1 + B.L) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let b : ℤ → ℂ := fun z => if z.toNat ∈ S then a z.toNat else 0
  have h := box_sieve B ((J:ℤ)-1) M b
  have hp (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ S, a n * χ (n : ZMod q)) =
      ∑ z ∈ Ioc ((J : ℤ)-1) ((J : ℤ)-1+M), b z * χ (z : ZMod q) := by
    rw [Hybrid.packed_sum S J M hS]
    refine sum_congr rfl fun z hz => ?_
    have hz0 : 0 ≤ z := by have := (mem_Ioc.mp hz).1; omega
    rw [show (z.toNat : ZMod q) = (z : ZMod q) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]]
    simp [b, ite_mul]
  simp_rw [hp]
  refine h.trans_eq (congrArg (fun x : ℝ => (M - 1 + B.L) * x) ?_)
  rw [Hybrid.packed_sum S J M hS]
  exact sum_congr rfl fun z _ => by by_cases hz : z.toNat ∈ S <;> simp [b,hz]

theorem localized (B : Box) (N : ℕ) (x h : ℝ) (hh : 0 < h) (hsmall : h ≤ 1)
    (W : ℝ → ℂ) (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ) :
    (∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
    ∑ n ∈ Icc 1 N, (2 * Real.exp 2 * n * h + B.L + 2) *
      ‖a n * W ((x - Real.log n) / h)‖ ^ 2 := by
  let S := (Icc 1 N).filter fun n : ℕ => W ((x - Real.log n) / h) ≠ 0
  have hs (n : ℕ) (hn : n ∈ S) : 1 ≤ n ∧ n ≤ N ∧ |Real.log n - x| ≤ h := by
    obtain ⟨hn',hw⟩ := mem_filter.mp hn
    have hl : |(x - Real.log n) / h| < 1 := lt_of_not_ge (fun he => hw (hW _ he))
    rw [abs_div, abs_of_pos hh, div_lt_one hh, abs_sub_comm] at hl
    exact ⟨(mem_Icc.mp hn').1,(mem_Icc.mp hn').2,hl.le⟩
  obtain ⟨J,M,hJ,hM⟩ := Hybrid.log_window_packed_support S N x h hh hsmall hs
  have hp := packed B S J M hJ (fun n => a n * W ((x - Real.log n) / h))
  have he (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ S, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)) =
      ∑ n ∈ Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q) := by
    refine sum_subset (filter_subset _ _) fun n hn hn' => ?_
    simp [show W ((x - Real.log n) / h) = 0 by
      by_contra hn0; exact hn' (mem_filter.mpr ⟨hn,hn0⟩)]
  simp_rw [he] at hp
  refine hp.trans ?_
  rw [mul_sum]
  have hL := B.one_le
  refine le_trans (sum_le_sum fun n hn => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith [hM n hn]) (sq_nonneg _)

end TruthMines.Results.TwistDensity

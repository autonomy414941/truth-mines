module

public import TruthMines.HeckeBoundary.Schedule
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Many distinct ratios on geometric shells

Use the divergence part of Dirichlet's theorem in Mathlib. This avoids
assuming any prime-counting estimate on short intervals.
-/

@[expose] public noncomputable section

open ArithmeticFunction vonMangoldt Filter

namespace TruthMines.HeckeBoundary

/-- All rational primes congruent to one modulo four on one shell. -/
def shell (B k : ℕ) : Finset ℕ :=
  (Finset.range (B^(k+1))).filter fun p => p.Prime ∧ (p : ZMod 4) = 1 ∧ Nat.log B p = k

variable {B : ℕ}

theorem shell_prime {k p : ℕ} (h : p ∈ shell B k) : p.Prime ∧ p ≡ 1 [MOD 4] := by
  obtain ⟨_,hp,hq,_⟩ := Finset.mem_filter.mp h
  exact ⟨hp,(ZMod.natCast_eq_natCast_iff p 1 4).mp (by simpa using hq)⟩

theorem shell_bounds {k p : ℕ} (h : p ∈ shell B k) : B^k ≤ p ∧ p < B^(k+1) := by
  obtain ⟨hr,hp,_,rfl⟩ := Finset.mem_filter.mp h
  exact ⟨Nat.pow_log_le_self _ hp.ne_zero, Finset.mem_range.mp hr⟩

theorem shell_points (B k : ℕ) :
    ∃ x : ↥(shell B k) → Point, ∀ i, (x i).p = i.val := by
  exact Classical.axiomOfChoice fun i : ↥(shell B k) =>
    point_exists ⟨i.val, shell_prime i.property⟩

private def weight (n : ℕ) : ℝ :=
  (if n.Prime then residueClass (1 : ZMod 4) n else 0) / n

private theorem wnn (n : ℕ) : 0 ≤ weight n := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  split
  · exact residueClass_nonneg _ _
  · exact le_rfl

private theorem at_shell (hB : 1 < B) (n : ℕ) :
    (if n ∈ shell B (Nat.log B n) then weight n else 0) = weight n := by
  by_cases hn : n.Prime
  · by_cases h : (n : ZMod 4) = 1
    · simp [shell,hn,h,Nat.lt_pow_succ_log_self hB]
    · simp [weight,hn,residueClass,Set.indicator,h]
  · simp [weight,hn]

private theorem divergent (hB : 1 < B) :
    ¬ Summable fun k => ∑ n ∈ shell B k, weight n := by
  intro h
  let f (z : ℕ × ℕ) := if z.2 ∈ shell B z.1 then weight z.2 else 0
  have hn : 0 ≤ f := by
    intro z
    dsimp [f]
    split
    · exact wnn _
    · exact le_rfl
  have he (k n : ℕ) (hn : n ∉ shell B k) : f (k,n) = 0 := ite_eq_right hn
  have s : Summable f := by
    refine (summable_prod_of_nonneg hn).mpr ⟨fun k => summable_of_ne_finset_zero (he k),?_⟩
    refine h.congr fun k => ?_
    rw [tsum_eq_sum (he k)]
    exact Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm
  have t := s.comp_injective (i := fun n => (Nat.log B n,n)) (fun _ _ h => congrArg Prod.snd h)
  exact not_summable_residueClass_prime_div (a := (1 : ZMod 4)) isUnit_one
    (t.congr (at_shell hB))

private theorem sum_bound (hB : 1 < B) (k : ℕ) :
    ∑ n ∈ shell B k, weight n ≤
      ((shell B k).card : ℝ) * (((k:ℝ)+1) * Real.log B / (B:ℝ)^k) := by
  have b : 1 < (B:ℝ) := by exact_mod_cast hB
  have hn (n : ℕ) (h : n ∈ shell B k) :
      weight n ≤ ((k:ℝ)+1) * Real.log B / (B:ℝ)^k := by
    obtain ⟨hl,hu⟩ := shell_bounds h
    have pn := (shell_prime h).1
    have n0 : (0:ℝ) < n := Nat.cast_pos.mpr pn.pos
    have ln := Real.log_le_log n0 (show (n:ℝ) ≤ (B:ℝ)^(k+1) by exact_mod_cast hu.le)
    rw [Real.log_pow,Nat.cast_succ] at ln
    rw [weight, ite_eq_left pn]
    exact div_le_div₀ (mul_nonneg (by positivity) (Real.log_pos b).le)
      (((residueClass_le (1 : ZMod 4) n).trans vonMangoldt_le_log).trans ln)
      (by positivity) (by exact_mod_cast hl)
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hn

/-- Even a very weak eventual upper bound on the number of split
primes relative to the shell scale would contradict divergence. -/
theorem no_sparse (hB : 1 < B) (g : ℕ → ℝ)
    (hs : Summable fun k : ℕ => g k * ((k:ℝ)+1)) :
    ¬ ∀ᶠ k in atTop, ((shell B k).card : ℝ) ≤ g k * (B:ℝ)^k := by
  intro h
  refine divergent hB ((hs.mul_right (Real.log B)).of_norm_bounded_eventually ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ => wnn n)]
  have b : 1 < (B:ℝ) := by exact_mod_cast hB
  refine (sum_bound hB k).trans ?_
  have hlog := Real.log_pos b
  refine (mul_le_mul_of_nonneg_right hk (by positivity :
    0 ≤ ((k:ℝ)+1)*Real.log B / (B:ℝ)^k)).trans_eq ?_
  field_simp

end TruthMines.HeckeBoundary

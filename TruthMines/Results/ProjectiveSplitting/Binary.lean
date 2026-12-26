module

public import TruthMines.Results.ProjectiveSplitting.BinaryCircle
public import TruthMines.Results.ProjectiveSplitting.Small

/-!
# The prime two

The projective equation with e = −1 and c = 1 gives
2X³+X²−X+2. Its height sum is at most log(14/5).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Finset Real
open scoped Classical

abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

private lemma binary : Coeff two (-1) 1 where
  localData σ := ⟨-1,1,by simp⟩
  finite v _ := by simp

private lemma arch_root {x : A} (hx : x ∈ rootsIn 2 (-1) 1) (σ : A →+* ℂ) :
    equation 2 1 (-1) 1 (σ x) := by
  simpa only [map_one,map_neg] using (mem_rootsIn.mp hx).map σ

private lemma binary_nt {x : A} (hx : x ∈ rootsIn 2 (-1) 1) : Nontorsion x := by
  obtain ⟨⟨q,σ⟩,hq⟩ := Emb.base_surjective (L := A) none
  change q = none at hq
  subst q
  constructor
  · intro he
    have H := mem_rootsIn.mp hx
    norm_num [equation,he] at H
  · intro j hj he
    have hh : ‖σ x‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hj.ne',← norm_pow,← map_pow,he,
        map_one,norm_one]
    exact hh.not_gt (outer_size (arch_root hx σ) hh.ge).1

private lemma binary_sum (σ : A →+* ℂ) :
    ∑ x ∈ rootsIn 2 (-1) 1, localHeight x ⟨none,σ⟩ ≤ log (7/5) := by
  by_cases h : ∃ x ∈ rootsIn 2 (-1:A) 1, 1 ≤ ‖σ x‖
  · obtain ⟨x,hx,hs⟩ := h
    have hz (y) (hy : y ∈ rootsIn 2 (-1:A) 1) (hne : y ≠ x) :
        localHeight y ⟨none,σ⟩ = 0 := by
      apply local_low
      change ‖σ y‖ ≤ 1
      by_contra! hlt
      exact hne (σ.injective (outer_unique (arch_root hy σ) hlt.le (arch_root hx σ) hs))
    rw [sum_eq_single_of_mem x hx hz,local_high hs]
    exact log_le_log (zero_lt_one.trans_le hs) (outer_size (arch_root hx σ) hs).2.le
  · push Not at h
    rw [sum_eq_zero (fun x hx ↦ local_low (h x hx).le)]
    exact log_nonneg (by norm_num)

private lemma binary_strict : (log 2 + log (7/5)) / 3 < log 2 / 2 := by
  have hh := log_lt_log (by norm_num : (0:ℝ) < (7/5)^2) (by norm_num : (7/5:ℝ)^2 < 2)
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

theorem binary_point : ∃ x ∈ totallyPadic two, Nontorsion x ∧ height x < log 2 / 2 := by
  obtain ⟨x,hx,hs⟩ := binary.average (log (7/5)) binary_sum
  have h : (two.val:ℝ) = 2 := by norm_num [two]
  rw [h,show (2:ℝ)+1=3 by norm_num] at hs
  exact ⟨x,binary.totally hx,binary_nt hx,hs.trans_lt binary_strict⟩

end TruthMines.Results.ProjectiveSplitting

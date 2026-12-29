/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Block
public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.FirstDifference
public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Late

/-!
# Infinitely many ties between the two constructions

The m-minimum construction maximizes over all initial intervals
of binary prefixes. The Zero Block construction uses intervals
specified by a fixed run of zeros and suffixes avoiding that run.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

namespace Family
variable (p : Family z k d t)
include p

lemma compare_threshold (hm : 1 ≤ m) (hm' : m ≤ 2^(k-1)) :
    m * (allowed k m k).card ≤ 2^(k-z) * (tails z k).card := by
  have hk := p.room
  have hz : 1 ≤ z := by have := p.big; omega
  have hl : m-1 < 2^(k-1) := by omega
  obtain ⟨w,hw,he⟩ := val_surj (k := k)
    (hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have he' : val w+1 = m := by omega
  have f := places_bits hw (by omega) (by omega)
  have hh := p.optimal f
  have hv := places_share w
  rw [hw] at hv
  have h1 : share (places w) k * 2^k = (m:ℝ) := by rw [← he',Nat.cast_add,Nat.cast_one,hv]
  have h2 : share (initial z) k * 2^k = (2:ℝ)^(k-z) := by
    rw [initial_share p.z_le,div_pow,one_pow]
    conv_lhs => rhs; rw [← Nat.add_sub_of_le p.z_le,pow_add]
    field_simp
  have he'' : (m:ℝ) * count (places w) k ≤ (2:ℝ)^(k-z) * count (initial z) k := by
    rw [← h1,← h2,mul_right_comm,mul_right_comm _ ((2:ℝ)^k)]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hn : m * count (places w) k ≤ 2^(k-z) * comp z k := by
    change m * count (places w) k ≤ 2^(k-z) * count (initial z) k
    exact_mod_cast he''
  exact (Nat.mul_le_mul_left m (suffix_bound hw he' le_rfl)).trans
    (hn.trans (Nat.mul_le_mul_left _ (comp_le_tails hz _)))

lemma tie (n : ℕ) :
    minimumSize k n = blockSize k n ∧
    blockSize k n = 2^(k-z) * (tails z k).card * 2^(n-2*k) := by
  have hz : z ∈ Icc 1 (k-1) := by
    have := p.room
    have := p.big
    rw [mem_Icc]
    omega
  have he : minimumSize k n ≤ 2^(k-z) * (tails z k).card * 2^(n-2*k) := by
    exact Nat.mul_le_mul_right _ (Finset.sup_le fun m hm =>
      p.compare_threshold (mem_Icc.mp hm).1 (mem_Icc.mp hm).2)
  have hh : 2^(k-z) * (tails z k).card * 2^(n-2*k) ≤ blockSize k n :=
    Nat.mul_le_mul_right _ (Finset.le_sup (f := fun i => 2^(k-i) * (tails i k).card) hz)
  have hb := block_le_minimum k n
  exact ⟨le_antisymm (he.trans hh) hb,le_antisymm (hb.trans he) hh⟩
end Family

/-- At each of these cutoffs, a run of z zeros attains both optima. -/
theorem explicit_tie (hz : 10^16 ≤ z) (n : ℕ) :
    let k := 2^(z+1)-z-5
    minimumSize k n = blockSize k n ∧
      blockSize k n = 2^(k-z) * (tails z k).card * 2^(n-2*k) := by
  obtain ⟨d,t,p⟩ := family hz
  exact p.tie n

/-- Blackburn, Nasr Esfahani, Kreher and Stinson, Section VII.
Infinitely many distinct cutoffs k work for every length n at least 2k. -/
theorem infinite_ties :
    {k : ℕ | 2 ≤ k ∧ ∀ n : ℕ, 2*k ≤ n → minimumSize k n = blockSize k n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  let z := a+10^16
  have hz : 10^16 ≤ z := by unfold z; omega
  obtain ⟨d,t,p⟩ := family hz
  have hr := p.room
  have ha : a ≤ z := by unfold z; omega
  refine ⟨2^(z+1)-z-5,⟨by omega,fun n _ => (explicit_tie hz n).1⟩,by omega⟩

end

end TruthMines.NonOverlappingCodes.ZeroBlock

module

public import TruthMines.Results.PrescribedBases.Prescribed
import Mathlib.Algebra.Field.ZMod

/-! # Every direction from secants of the parabola and a vertical pair -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis TruthMines.Core.Combinatorics.PowerScaleCounting
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {p : ℕ}

private lemma secants [Fact p.Prime] {A : Finset (ZMod p)} (ha : Restricted 2 A) :
    ∃ S : Finset (ZMod p × ZMod p), AllDirections S ∧ S.card ≤ A.card + 2 := by
  let f (x : ZMod p) := (x, x^2)
  let T := A.image f
  let S := insert ((0,0) : ZMod p × ZMod p) (insert (0,1) T)
  refine ⟨S, ?_, ?_⟩
  · intro a b _
    by_cases h : a = 0
    · exact ⟨(0,0),by simp [S],(0,1),by simp [S],by simp,by simp [h]⟩
    obtain ⟨w, hw, he⟩ := ha (b/a)
    have hm (i) : f (w i) ∈ S :=
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem f (hw i)))
    refine ⟨f (w 0),hm _,f (w 1),hm _,?_,?_⟩
    · exact fun he => (show (0 : Fin 2) ≠ 1 by decide) (w.injective (congrArg Prod.fst he))
    · rw [Fin.sum_univ_two] at he
      have hh := (eq_div_iff h).mp he
      change a * (w 0 ^ 2 - w 1 ^ 2) = b * (w 0 - w 1)
      linear_combination (w 0 - w 1) * hh
  · have h₁ := card_insert_le ((0,0) : ZMod p × ZMod p) (insert (0,1) T)
    have h₂ := card_insert_le ((0,1) : ZMod p × ZMod p) T
    have h₃ : T.card ≤ A.card := card_image_le
    unfold S
    omega

/-- Asymptotically sharp sets determining all directions in the prime plane. -/
theorem sharp_directions_proof (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      ∃ S : Finset (ZMod p × ZMod p), AllDirections S ∧
        (S.card : ℝ) ^ 2 ≤ (2 + ε) * p := by
  have he : 0 < ε / 2 := by positivity
  obtain ⟨N,hN⟩ := sharp_prescribed_proof 2 le_rfl _ he
  obtain ⟨K,hK⟩ := absorb 2 2 (show 0 < 2+ε/2 by positivity)
    (show 2 + ε/2 < 2 + ε by linarith)
  refine ⟨max N ((K+2)^2), fun q hq hp => ?_⟩
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨A,ha,hA⟩ := hN q ((le_max_left ..).trans hq)
  obtain ⟨S,hs,hS⟩ := secants ha
  refine ⟨S,hs,?_⟩
  by_cases hk : K < A.card
  · norm_num [Nat.factorial] at hA
    have hu := hK A.card hk
    norm_num at hu
    have hc : (S.card : ℝ) ≤ A.card + (2 : ℝ) := by exact_mod_cast hS
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 + ε/2 by positivity)
    calc
      _ ≤ (2 + ε/2) * (A.card + (2 : ℝ)) ^ 2 := by gcongr
      _ ≤ _ := hu.trans ((mul_le_mul_of_nonneg_left hA (by positivity)).trans (by ring_nf; exact le_rfl))
  · have hh : S.card ^ 2 ≤ q :=
      (Nat.pow_le_pow_left (show S.card ≤ K+2 by omega) 2).trans ((le_max_right ..).trans hq)
    exact (show (S.card : ℝ) ^ 2 ≤ q by exact_mod_cast hh).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))

end TruthMines.Results.PrescribedBases

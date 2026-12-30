module
public import TruthMines.Results.DistributedReadoutBarrier.PhaseTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Independently choose each local phase for the ensemble and charge each endpoint once. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace SymmetricEnergy

variable {α : Type} [Fintype α] [DecidableEq α]
  {q r m : ℕ} {H : ℕ → Fin m → Op α} {ends : Fin m → Finset ℕ} {p : Fin m → ℝ}

private def cost (q j : ℕ) (s : Finset ℕ) := if j ∈ s then chord q ^ 2 else 0

private theorem silent {U V G : Op α} (hu : U.IsHermitian) (u2 : U*U=1)
    (hv : V.IsHermitian) (v2 : V*V=1) (h : G*U=U*G ∧ G*V=V*G) :
    twoPhases U V G G 0 := by
  intro x
  have e (A : Op α) (ha : A.IsHermitian) (h2 : A*A=1) (hc : G*A=A*G) :
      energy G (A *ᵥ x) = energy G x := by
    unfold energy overlap
    rw [Matrix.mulVec_mulVec,hc,← Matrix.mulVec_mulVec,
      Matrix.star_mulVec,ha.eq,← Matrix.dotProduct_mulVec,SharpAngle.twice h2]
  rw [e U hu u2 h.1, e V hv v2 h.2, two_mul (energy G x),sub_self,abs_zero,zero_mul,mul_zero]

private theorem advance (hg : privateGraph q r H ends) (hq : 0 < q) (hp : ∀ i, 0 ≤ p i)
    (j : ℕ) (hj : j < r) :
    let a := ∑ i, p i * cost q j (ends i)
    transfer (program (H j) p) (program (H (j+1)) p) a ∧
      transfer (program (H (j+1)) p) (program (H j) p) a := by
  obtain ⟨β,fb,db,M,E,hM,ht⟩ := hg.2 j hj
  obtain ⟨U,V,hu,u2,hv,v2,hs,hb⟩ := paired_change_verified α β q M E hq hM
  have h (i : Fin m) : twoPhases U V (H j i) (H (j+1) i) (cost q j (ends i)) ∧
      twoPhases U V (H (j+1) i) (H j i) (cost q j (ends i)) := by
    rcases ht i with ⟨hi,h⟩ | ⟨he,h⟩
    · rw [cost,ite_eq_left hi]
      exact hb _ _ h
    · have h0 : 0 ≤ cost q j (ends i) := by unfold cost; split <;> positivity
      have hc := (silent hu u2 hv v2 (hs _ h)).mono h0
      rw [← he]
      exact ⟨hc,hc⟩
  exact ⟨from_pair hp hu u2 hv v2 (fun i => (h i).1),
    from_pair hp hu u2 hv v2 (fun i => (h i).2)⟩

private theorem telescope (hg : privateGraph q r H ends) (hq : 0 < q) (hp : ∀ i, 0 ≤ p i) :
    let e := ∑ j ∈ range r, ∑ i, p i * cost q j (ends i)
    transfer (program (H 0) p) (program (H r) p) e ∧
      transfer (program (H r) p) (program (H 0) p) e := by
  induction r with
  | zero =>
    simp only [range_zero, sum_empty]
    exact ⟨transfer_refl _,transfer_refl _⟩
  | succ r ih =>
    have hi := ih ⟨hg.1,fun j hj => hg.2 j (Nat.lt_succ_of_lt hj)⟩
    have hx := advance hg hq hp r (Nat.lt_succ_self r)
    simp only [sum_range_succ]
    refine ⟨hi.1.trans hx.1,?_⟩
    rw [add_comm (∑ j ∈ range r, ∑ i, p i * cost q j (ends i))]
    exact hx.2.trans hi.2

public theorem both (hg : privateGraph q r H ends) (hq : 0 < q) (hp : ∀ i, 0 ≤ p i) :
    transfer (program (H 0) p) (program (H r) p) (price q ends p) ∧
      transfer (program (H r) p) (program (H 0) p) (price q ends p) := by
  have he : (∑ j ∈ range r, ∑ i, p i * cost q j (ends i)) ≤ price q ends p := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    simp only [cost,← sum_filter,sum_const,nsmul_eq_mul]
    have hi : (range r).filter (fun j => j ∈ ends i) ⊆ ends i := fun _ hj => (mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hi) (sq_nonneg _)
  have hh := telescope hg hq hp
  exact ⟨hh.1.weaken he,hh.2.weaken he⟩

public theorem total (q : ℕ) {t : ℕ} (he : ∀ i, (ends i).card ≤ t)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    price q ends p ≤ t * (Real.pi/(2*q))^2 := by
  calc
    _ ≤ ∑ i, p i * (t * (Real.pi/(2*q))^2) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      exact mul_le_mul (by exact_mod_cast he i) (pow_le_pow_left₀ (Interlace.chord_pos _)
        (Interlace.chord_bound q) 2) (sq_nonneg _) (by positivity)
    _ = _ := by rw [← sum_mul,hm,one_mul]

end SymmetricEnergy

end
end TruthMines.Results.DistributedReadoutBarrier

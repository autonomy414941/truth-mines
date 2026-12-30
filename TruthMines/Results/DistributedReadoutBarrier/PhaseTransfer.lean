module
public import TruthMines.Results.DistributedReadoutBarrier.PairedProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Choose one unitary for a finite ensemble, with no loss in its number of vectors. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


variable {α : Type} [Fintype α] [DecidableEq α]
  {G H L U V : Op α} {e a : ℝ} {k m : ℕ} {Y N : Fin m → Op α}

public theorem transfer_refl (G : Op α) : transfer G G 0 := by
  intro k v
  exact ⟨1,by simp,by simp,by simp⟩

public theorem transfer.trans (h1 : transfer G H e) (h2 : transfer H L a) :
    transfer G L (e+a) := by
  intro k v
  obtain ⟨U,hu,hu',hg⟩ := h1 k v
  obtain ⟨V,hv,hv',hh⟩ := h2 k (fun i => U *ᵥ v i)
  refine ⟨V*U,?_,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ V,hv,mul_one,hu]
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc V U Uᴴ,hu',mul_one,hv']
  · have hi (i : Fin k) : vectorNormSq (U *ᵥ v i) = vectorNormSq (v i) := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        FormNorm.pulled (U := Uᴴ) (by rw [Matrix.conjTranspose_conjTranspose,hu]) (v i)
    simp only [hi,Matrix.mulVec_mulVec] at hh
    linarith

public theorem transfer.weaken (h : transfer G H e) (he : e ≤ a) : transfer G H a := by
  intro k v
  obtain ⟨U,h1,h2,hv⟩ := h k v
  exact ⟨U,h1,h2,hv.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right he (sum_nonneg (fun _ _ => vnorm_nonneg _))))⟩

omit [DecidableEq α] in
private theorem sum_one {p c : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, twoPhases U V (Y i) (N i) (c i)) (v : α → ℂ) :
    energy (program N p) (U *ᵥ v) + energy (program N p) (V *ᵥ v) ≤
      2 * (energy (program Y p) v + (∑ i, p i * c i) * vectorNormSq v) := by
  unfold program
  rw [energy_weighted, energy_weighted,energy_weighted,← sum_add_distrib,
    sum_mul, ← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have he := mul_le_mul_of_nonneg_left (abs_le.mp (h i v)).2 (hp i)
  linarith

public theorem from_unitaries {p c : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hv : Vᴴ*V=1) (hv' : V*Vᴴ=1)
    (ht : ∀ i, twoPhases U V (Y i) (N i) (c i)) :
    transfer (program Y p) (program N p) (∑ i, p i * c i) := by
  intro k v
  have h := sum_le_sum (s := univ) (fun i _ => sum_one hp ht (v i))
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,← mul_sum] at h
  unfold ensemble
  by_cases hU : (∑ i,energy (program N p) (U *ᵥ v i)) ≤
      (∑ i, energy (program Y p) (v i)) + (∑ i,p i * c i) * ∑ i, vectorNormSq (v i)
  · exact ⟨U,hu,hu',hU⟩
  · exact ⟨V,hv,hv',by linarith⟩

public theorem from_pair {p c : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hu : U.IsHermitian) (hu' : U * U = 1) (hv : V.IsHermitian) (hv' : V * V = 1)
    (ht : ∀ i, twoPhases U V (Y i) (N i) (c i)) :
    transfer (program Y p) (program N p) (∑ i, p i * c i) := by
  exact from_unitaries hp (U := U) (V := V) (by rw [hu.eq,hu']) (by rw [hu.eq,hu'])
    (by rw [hv.eq,hv']) (by rw [hv.eq,hv']) ht

omit [DecidableEq α] in
public theorem twoPhases.mono (h : twoPhases U V G H e) (he : e ≤ a) :
    twoPhases U V G H a := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (vnorm_nonneg _)) (by norm_num))

end
end TruthMines.Results.DistributedReadoutBarrier

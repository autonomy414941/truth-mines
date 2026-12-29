module

public import TruthMines.Results.StabilizerBarrier.System
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.BinaryWeylComparison
import Mathlib.Tactic.Ring

/-!
# Concrete qubits in the joint spectral basis
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate
open TruthMines.Results.StabilizerEnergy (Stabilizer Compatible)
open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl (spin Definite pauli spin_inner spin_sq spin_flip spin_commute
  spin_apply phase spin_link)

variable {n : ℕ} {Ω Λ Γ : Type} [Fintype Ω] [Fintype Λ] [Fintype Γ]

@[simp] theorem through_apply (U : Vec Ω ≃ₗᵢ[ℂ] Vec Λ) (A : Op Ω) (x : Vec Λ) :
    through U A x = U (A (U.symm x)) := rfl

theorem through_symm (U : Vec Ω ≃ₗᵢ[ℂ] Vec Λ) (A : Op Λ) :
    through U (through U.symm A) = A := by
  apply LinearMap.ext
  intro x
  simp

theorem through_comm (U : Vec Ω ≃ₗᵢ[ℂ] Vec Λ) {A B : Op Ω} (h : Commute A B) :
    Commute (through U A) (through U B) := by
  show _ * _ = _ * _
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply,through_apply,LinearIsometryEquiv.symm_apply_apply]
  rw [← Module.End.mul_apply,h.eq,Module.End.mul_apply]

theorem spin_definite {v : Input n} {p : Label n}
    (h : ∃ c : ℂ, pauli p v = c • v) : Definite p v := by
  obtain ⟨c,hc⟩ := h
  by_cases hz : v = 0
  · exact Or.inl (by rw [hz,map_zero])
  let z := phase p*c
  have he : spin p v = z • v := by rw [spin_apply,hc,smul_smul]
  have he' := spin_sq p v
  rw [he,map_smul,he,smul_smul] at he'
  have ht : z^2 = 1 := by
    rw [sq]
    exact (smul_left_injective ℂ hz) (he'.trans (one_smul ℂ v).symm)
  rcases sq_eq_one_iff.mp ht with h|h
  · exact Or.inl (by rw [he,h,one_smul])
  · exact Or.inr (by rw [he,h,neg_smul,one_smul])

theorem spin_signs (p q : Label n) :
    (∀ v, spin p (spin q v) = spin q (spin p v)) ∨
    (∀ v, spin p (spin q v) = -spin q (spin p v)) := by
  by_cases h : Compatible q p
  · exact Or.inl (spin_commute h)
  · right
    intro v
    rw [spin_apply p,spin_flip h,smul_neg,← map_smul,← spin_apply]

variable (U : Input n ≃ₗᵢ[ℂ] Vec Ω)

def qubits : Frame Ω n where
  W p := through U (spin p)
  symmetric p := by
    intro x y
    have he := spin_inner p (U.symm x) (spin p (U.symm y))
    rw [spin_sq] at he
    have ht := U.inner_map_map (spin p (U.symm x)) (U.symm y)
    have hs := U.inner_map_map (U.symm x) (spin p (U.symm y))
    simpa using ht.trans (he.trans hs.symm)
  involution p := by
    apply LinearMap.ext
    intro x
    simp [spin_sq]
  signs p q := by
    rcases spin_signs p q with h|h
    · left
      show _ * _ = _ * _
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply,through_apply,LinearIsometryEquiv.symm_apply_apply,h]
    · right
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply,through_apply,LinearIsometryEquiv.symm_apply_apply,
        LinearMap.neg_apply,h,map_neg]
  link := by
    intro x y hx hy
    obtain ⟨p,hp⟩ := spin_link (show U.symm x ≠ 0 by simpa using hx)
      (show U.symm y ≠ 0 by simpa using hy)
    refine ⟨p,?_⟩
    have hm := U.inner_map_map (U.symm x) (spin p (U.symm y))
    rw [U.apply_symm_apply] at hm
    exact ne_of_eq_of_ne hm hp

theorem seed_of_stabilizer {v : Input n} (hv : Stabilizer v) : Seed (qubits U) (U v) := by
  obtain ⟨hn,T,ht,hs⟩ := hv
  refine ⟨by rw [U.norm_map,hn],fun p => ?_⟩
  change ⟪U v,through U (spin p) (U v)⟫_ℂ = 0 ∨ through U (spin p) (U v) = U v ∨
    through U (spin p) (U v) = -U v
  rw [through_apply,U.symm_apply_apply,U.inner_map_map]
  by_cases h : p ∈ T
  · right
    rcases spin_definite (hs p h) with h|h
    · exact Or.inl (congrArg U h)
    · exact Or.inr ((congrArg U h).trans (map_neg U v))
  left
  rw [ht] at h
  push Not at h
  obtain ⟨q,hq,hc⟩ := h
  rw [spin_apply,inner_smul_right,(spin_definite (hs q hq)).zero (fun e => hc e.symm),
    mul_zero]

end TruthMines.Results.StabilizerBarrier

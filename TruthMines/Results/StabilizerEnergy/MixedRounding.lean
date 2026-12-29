module

public import TruthMines.Results.StabilizerEnergy.ReadoutEntropy
public import TruthMines.Results.StabilizerEnergy.Rounding
import Mathlib.Tactic.Linarith

/-!
# Rounding an arbitrary state with a cost proportional to its relative entropy of coherence
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n m g : ℕ} {α β : Type} [Fintype α] [Fintype β]

theorem pinch_join (f : Bits n → α) (k : Bits n → β) (T : Op n) :
    pinch (Law.join f k) T = pinch k (pinch f T) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [pinch_row]
  suffices mask v (Law.join f k) (Law.join f k x) = mask (mask v k (k x)) f (f x) by rw [this]
  apply PiLp.ext
  intro y
  by_cases hf : f y = f x <;> by_cases hk : k y = k x <;> simp [mask_apply, Law.join, hf, hk]

theorem dephased_eq (v : Vec n) (hv : ‖v‖ = 1) (f : Bits n → α) (T : Op n) :
    dephased v hv f T = energy (pinch f T) v := by
  simp only [dephased_sum, pinch_energy, slit_ap]

namespace Model

variable (S : Model n m) (h : S.Effects) (ρ : Density n) {s : ℝ} {A B : Block n}

theorem joint_price (h : S.Effects) (hs : 0 < s) (i : Fin m)
    (hl : ρ.price A - ρ.price (A ⊔ S.block i) ≤ s ^ 2)
    (hr : ρ.price B - ρ.price (B ⊔ S.block i) ≤ s ^ 2) :
    ρ.avg (pinch (Law.join (fiber A) (fiber B)) (S.term i)) ≤ ρ.avg (S.term i) + 4*s := by
  have h₁ := ρ.price_change hs (h.symmetric i) (h.contract i) hl (fixed_input S A i)
  have h₂ := ρ.price_change hs (pinch_symm (fiber A) (h.symmetric i))
    (pinch_contraction _ (h.contract i)) hr (by rw [pinch_comm, fixed_input])
  rw [pinch_join]
  linarith only [h₁, h₂]

theorem mixed_available (h : S.Effects) {I : Finset (Fin m)} (hs : 0 < s)
    (ha : S.Admissible ρ.price g (s ^ 2) I A B)
    (hl : ∀ i ∈ I, ρ.price A - ρ.price (A ⊔ S.block i) ≤ s ^ 2)
    (hr : ∀ i ∈ I, ρ.price B - ρ.price (B ⊔ S.block i) ≤ s ^ 2) :
    ∃ u : Vec n, Stabilizer u ∧
      ∑ i ∈ I, energy (S.term i) u ≤ ∑ i ∈ I, (ρ.avg (S.term i) + 4 * s) := by
  let f := Law.join (fiber A) (fiber B)
  let K := fun j i => energy (pinch f (S.term i)) (ρ.b j)
  obtain ⟨j, _, hj⟩ := below_mean ρ.law (fun j => ∑ i ∈ I, K j i)
  rw [ρ.law.sum_mean I K] at hj
  let v := ρ.b j
  have hv : ‖v‖ = 1 := ρ.b.orthonormal.1 _
  let F := fun x i => energy (S.term i) (normalized (mask v f (f x)))
  obtain ⟨x, hx, he⟩ := below_mean (born v hv) (fun x => ∑ i ∈ I, F x i)
  rw [(born v hv).sum_mean I F] at he
  obtain ⟨u, hu, hb⟩ := ha.round _ (norm_normalized (mask_ne v hv hx f)) (mask_fiber v f _)
  have heq i : (born v hv).mean (fun x => F x i) = K j i := dephased_eq v hv f (S.term i)
  simp_rw [heq] at he
  refine ⟨u, hu, hb.trans (he.trans (hj.trans ?_))⟩
  apply sum_le_sum
  intro i hi
  have hp := S.joint_price ρ h hs i (hl i hi) (hr i hi)
  rw [ρ.avg_spec] at hp
  exact hp

/-- The mixed-state rounding bound. The discarded effects cost at most one each. -/
theorem mixed_mean (h : S.Effects) (hd : S.Degree g) (hs : 0 < s) :
    ∃ u : Vec n, Stabilizer u ∧ energy S.hamiltonian u ≤
      ρ.avg S.hamiltonian + 4 * m * s + 2 * g * ρ.coherence / s ^ 2 := by
  have hs' := pow_pos hs 2
  obtain ⟨I, A, B, ha, hi, hl, hr⟩ := S.select_blocks ρ.price ρ.price_nonneg hd hs'
  rw [ρ.price_bot] at hi
  obtain ⟨u, hu, he⟩ := S.mixed_available ρ h hs ha hl hr
  have hcard : (I.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin _)
  have hc : ((Iᶜ : Finset (Fin m)).card : ℝ) + I.card = m := by
    exact_mod_cast (card_compl_add_card I).trans (Fintype.card_fin _)
  have hu' : ∑ i ∈ Iᶜ, energy (S.term i) u ≤ (Iᶜ : Finset (Fin m)).card := by
    calc
      _ ≤ ∑ _i ∈ Iᶜ, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        exact (le_abs_self _).trans (by simpa [hu.1] using energy_bound (h.contract i) u)
      _ = _ := by simp
  have hv' : 0 ≤ ∑ i ∈ Iᶜ, ρ.avg (S.term i) :=
    sum_nonneg fun i _ => ρ.avg_nonneg (h.nonneg i)
  have hi' := (le_div_iff₀ hs').mpr hi
  have hc' := mul_le_mul_of_nonneg_right hcard hs.le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at he
  refine ⟨u, hu, ?_⟩
  rw [hamiltonian, energy_sum, ρ.avg_sum, ← sum_add_sum_compl I, ← sum_add_sum_compl I
    (fun i => ρ.avg (S.term i))]
  linarith only [he, hu', hv', hc, hi', hc']

end Model

end TruthMines.Results.StabilizerEnergy

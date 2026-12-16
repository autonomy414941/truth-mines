import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Boolean points of a subspace

A real subspace of dimension d admits an injective projection on
at most d coordinates, hence contains at most 2^d indicator vectors.
-/

open Finset Module

namespace TruthMines.EulerianBound

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

private lemma coordinates (V : Submodule ℝ (Q → ℝ)) :
    ∃ T : Finset Q, #T ≤ finrank ℝ V ∧
      ∀ f ∈ V, (∀ x ∈ T, f x = 0) → f = 0 := by
  by_cases hz : ∀ f ∈ V, f = 0
  · exact ⟨∅,by simp,fun f hf _ => hz f hf⟩
  push Not at hz
  obtain ⟨g,hg,hne⟩ := hz
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let W := V ⊓ LinearMap.ker (LinearMap.proj x : (Q → ℝ) →ₗ[ℝ] ℝ)
  have hl : W < V := lt_of_le_not_ge inf_le_left (fun h => hx (h hg).2)
  have hr := Submodule.finrank_lt_finrank_of_lt hl
  obtain ⟨T,ht,he⟩ := coordinates W
  refine ⟨insert x T,(card_insert_le ..).trans (by omega),?_⟩
  intro f hf hv
  exact he f ⟨hf,hv x (mem_insert_self ..)⟩ (fun y hy => hv y (mem_insert_of_mem hy))
termination_by finrank ℝ V

noncomputable def bit (S : Finset Q) (x : Q) : ℝ := if x ∈ S then 1 else 0

lemma cube (V : Submodule ℝ (Q → ℝ)) (F : Finset (Finset Q))
    (hf : ∀ S ∈ F, bit S ∈ V) : #F ≤ 2 ^ finrank ℝ V := by
  obtain ⟨T,ht,he⟩ := coordinates V
  have hc : #F ≤ #T.powerset := by
    apply card_le_card_of_injOn (fun S => S ∩ T)
    · exact fun _ _ => mem_powerset.mpr inter_subset_right
    intro S hS R hR h
    have hh : bit S = bit R := by
      apply sub_eq_zero.mp
      apply he _ (V.sub_mem (hf S hS) (hf R hR))
      intro x hx
      have hm : x ∈ S ↔ x ∈ R := by
        change S ∩ T = R ∩ T at h
        simpa [hx] using (Finset.ext_iff.mp h x)
      simp [bit,hm]
    ext x
    have hh' := congrFun hh x
    by_cases hs : x ∈ S <;> by_cases hr : x ∈ R <;> simp [bit,hs,hr] at hh' ⊢
  rw [card_powerset] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) ht)

end TruthMines.EulerianBound

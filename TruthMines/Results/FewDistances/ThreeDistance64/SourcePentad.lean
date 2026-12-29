module

public import TruthMines.Results.FewDistances.ThreeDistance64.GroupProfile
public import Mathlib.Analysis.Normed.Group.Basic

/-! # Site overflow produces a source equilateral pentad -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E]

/-- A partition with a site overflow produces an equilateral
pentad at the fine or medium scale. This uses only the two partition
distances and no geometric assumption on the cloud. -/
theorem exists_source_pentad_of_overflow (S : Finset E) (C : Finset (Finset E)) {r b : ℝ} (hb : 0 < b)
    (hOverflow : (∃ I ∈ C, 5 ≤ I.card) ∨ 5 ≤ C.card)
    (hne : ∀ I ∈ C, I.Nonempty) (hsub : ∀ I ∈ C, I ⊆ S)
    (hin : ∀ I ∈ C, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ‖x-y‖ = r)
    (hout : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → ∀ x ∈ I, ∀ y ∈ J, ‖x-y‖ = b) :
    ∃ P ⊆ S, P.card = 5 ∧ ∃ d : ℝ, (d = r ∨ d = b) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ‖x-y‖ = d := by
  classical
  rcases hOverflow with hbig | hC
  · obtain ⟨I,hI,hlarge⟩ := hbig
    obtain ⟨P,hPI,hPc⟩ := Finset.exists_subset_card_eq hlarge
    exact ⟨P,hPI.trans (hsub I hI),hPc,r,Or.inl rfl,
      fun x hx y hy hxy => hin I hI x (hPI hx) y (hPI hy) hxy⟩
  · obtain ⟨D,hDC,hD⟩ := Finset.exists_subset_card_eq hC
    let f (I : Finset E) : E :=
      if hI : I ∈ D then Classical.choose (hne I (hDC hI)) else 0
    have hf (I) (hI : I ∈ D) : f I ∈ I := by
      have hg := Classical.choose_spec (hne I (hDC hI))
      simpa [f, hI] using hg
    have hfi : Set.InjOn f (D : Set (Finset E)) := by
      intro I hI J hJ he
      by_contra hij
      have hd := hout I (hDC hI) J (hDC hJ) hij (f I) (hf I hI) (f J) (hf J hJ)
      rw [he, sub_self, norm_zero] at hd
      linarith
    have hDc : (D.image f).card = 5 := (Finset.card_image_of_injOn hfi).trans hD
    refine ⟨D.image f,?_,hDc,b,Or.inr rfl,?_⟩
    · intro y hy
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hy
      exact hsub I (hDC hI) (hf I hI)
    · intro x hx y hy hxy
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hy
      exact hout I (hDC hI) J (hDC hJ) (fun he => hxy (congrArg f he)) (f I) (hf I hI) (f J) (hf J hJ)

end TruthMines.FewDistances.ThreeDistance64

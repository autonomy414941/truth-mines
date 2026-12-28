module

public import TruthMines.Results.FewDistances.ThreeDistance64.PlanarQuad

/-! # A source pentad in a strict outer group is in general position -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In an exactly sixty-five mark strict configuration, a source pentad has every four vertices affinely independent.
The exterior has at least thirty-eight marks, so an affine-dependent source
quadruple would violate the planar exterior bound. -/
theorem StrictConfiguration.independent_source_pentad_of_exists
    {S G : Finset E} {b c : ℝ} (h : StrictConfiguration S b c)
    (hdim : Module.finrank ℝ E = 3) (hS : S.card = 65)
    (hG : G ∈ distanceCells S b) (hPentad : ∃ P ⊆ G, P.card = 5 ∧ ∃ d : ℝ, (d = 1 ∨ d = b) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ‖x-y‖ = d) :
    ∃ A : Fin 5 → E, ∃ d : ℝ, 0 < d ∧ 2*d < c ∧ (∀ i,A i ∈ G) ∧
      (∀ i j,i≠j → ‖A i-A j‖=d) ∧
      ∀ j : Fin 5, AffineIndependent ℝ (fun i : Fin 4 => A (j.succAbove i)) := by
  classical
  obtain ⟨P,hPG,hPc,d,hd,heq⟩ := hPentad
  have hd' : 0 < d ∧ 2*d < c := by
    rcases hd with rfl | rfl <;> constructor <;> linarith [h.middle,h.top]
  let e : ↥P ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hPc)
  let A (i : Fin 5) : E := (e.symm i : E)
  have hA (i : Fin 5) : A i ∈ G := hPG (e.symm i).property
  have hAe (i j) (hij : i ≠ j) : ‖A i-A j‖ = d :=
    heq _ (e.symm i).property _ (e.symm j).property (fun he => hij (e.symm.injective (Subtype.ext he)))
  refine ⟨A,d,hd'.1,hd'.2,hA,hAe,?_⟩
  intro j
  by_contra hdep
  let T := S \ G
  let D : Finset ℝ := {1,b,c}
  have hsub : T ⊆ S := Finset.sdiff_subset
  have hGsub := carrierCell_subset hG
  have hcardG := h.group_card_le27 hdim hG
  have hcardT' : T.card+G.card=S.card := Finset.card_sdiff_add_card_eq_card hGsub
  have hcardT : 38 ≤ T.card := by omega
  have hDcard : D.card ≤ 3 := Finset.card_le_three
  have hdiam (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) : ‖x-y‖ ≤ c := by
    rcases h.palette x hx y hy with t | t | t | t <;> linarith [h.middle,h.top]
  have hTpal (x : E) (hx : x ∈ T) (y : E) (hy : y ∈ T) (hxy : x ≠ y) : ‖x-y‖ ∈ D := by
    rcases h.palette x (hsub hx) y (hsub hy) with t | t | t | t
    · exact (hxy (sub_eq_zero.mp (norm_eq_zero.mp t))).elim
    · simp [D,t]
    · simp [D,t]
    · simp [D,t]
  have hTU : UltrametricMarks T := by
    intro x hx y hy z hz
    exact strict_palette_on_set (S := (S : Set E)) h.middle h.top h.palette
      (hsub hx) (hsub hy) (hsub hz)
  have hcap : T.card ≤ D.card+3 :=
    affine_dependent_quad_exterior_card_le_levels_add_three (S := (S : Set E)) hdim.le T D
      (fun i => A (j.succAbove i)) hd'.1 (by linarith [hd'.2])
      (fun i => hGsub (hA (j.succAbove i))) hdep
      (fun i k hik => hAe _ _ (fun he => hik (Fin.succAbove_right_injective he)))
      (fun x hx => hsub hx) hdiam (by
        intro x hx i
        rw [norm_sub_rev]
        exact h.exterior_distance hG (hA (j.succAbove i)) (hsub hx) (Finset.mem_sdiff.mp hx).2)
      (fun x hx y hy => (hdiam x (hsub hx) y (hsub hy)).trans_lt (by linarith [hd'.1,hd'.2]))
      hTpal hTU
  omega

end TruthMines.FewDistances.ThreeDistance64

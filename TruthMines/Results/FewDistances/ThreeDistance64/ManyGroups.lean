module

public import TruthMines.Results.FewDistances.ThreeDistance64.FixedForeignCap

/-! # Six or more outer groups cannot yield sixty-five marks -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The strict configuration branch with at least six outer groups has
at most forty-eight marks. Five fixed foreign representatives suffice
for each group; the six-point split may vary with the sixth point. -/
theorem StrictConfiguration.card_le48_of_six_groups {S : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hdim : Module.finrank ℝ E=3)
    (h6 : 6 ≤ (distanceCells S b).card) : S.card ≤ 48 := by
  classical
  let C := distanceCells S b
  have hC8 : C.card ≤ 8 := h.group_count_le_eight hdim
  have h6' : 6 ≤ C.card := h6
  have hb : 0 ≤ b := by linarith [h.middle]
  have hc : 0 < c := by linarith [h.middle,h.top]
  have hbc : b < c := by linarith [h.middle,h.top]
  have hdiam (x : E) (hx : x∈S) (y : E) (hy : y∈S) : ‖x-y‖≤c := by
    rcases h.palette x hx y hy with t|t|t|t <;> linarith [h.middle,h.top]
  have hGcap (G : Finset E) (hG : G∈C) : G.card≤6 := by
    have hGsub := carrierCell_subset hG
    have hGd := h.group_diameter hG
    have hGU : UltrametricMarks G := by
      intro x hx y hy z hz
      exact strict_palette_on_set (S := (S : Set E)) h.middle h.top h.palette
        (hGsub hx) (hGsub hy) (hGsub hz)
    have hO := Finset.card_erase_add_one hG
    obtain ⟨I,hI,hIc⟩ := Finset.exists_subset_card_eq (by omega : 5≤(C.erase G).card)
    let e : ↥I ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hIc)
    let K (i : Fin 5) : Finset E := (e.symm i).val
    have hKm (i) : K i∈C := (Finset.mem_erase.mp (hI (e.symm i).property)).2
    have hKG (i) : K i≠G := (Finset.mem_erase.mp (hI (e.symm i).property)).1
    have hKi : Function.Injective K := fun i j he => e.symm.injective (Subtype.ext he)
    let A (i : Fin 5) : E := Classical.choose (distanceCell_nonempty (hKm i) hb)
    have hAm (i) : A i∈K i := Classical.choose_spec (distanceCell_nonempty (hKm i) hb)
    have hAS (i) : A i∈S := carrierCell_subset (hKm i) (hAm i)
    have hAe (i j) (hij : i≠j) : ‖A i-A j‖=c :=
      h.group_cross (hKm i) (hKm j) (fun he => hij (hKi he)) _ (hAm i) _ (hAm j)
    have hAx (x : E) (hx : x∈G) (i : Fin 5) : ‖x-A i‖=c :=
      h.group_cross hG (hKm i) (hKG i).symm x hx _ (hAm i)
    by_cases hind : ∀ j : Fin 5,AffineIndependent ℝ (fun i : Fin 4 => A (j.succAbove i))
    · exact fixed_foreign_cap_of_independent_quads (S := (S : Set E)) G A hdim hc hAS
        (fun x hx => hGsub hx) hdiam hAe hAx
        (fun x hx y hy => (hGd x hx y hy).trans_lt hbc) hGU hind
    · push Not at hind
      obtain ⟨j,hj⟩ := hind
      let D : Finset ℝ := {1,b,c}
      have hDcard : D.card≤3 := Finset.card_le_three
      have hD (x : E) (hx : x ∈ G) (y : E) (hy : y ∈ G) (hxy : x ≠ y) : ‖x-y‖∈D := by
        rcases h.palette x (hGsub hx) y (hGsub hy) with t|t|t|t
        · exact (hxy (sub_eq_zero.mp (norm_eq_zero.mp t))).elim
        · simp [D,t]
        · simp [D,t]
        · simp [D,t]
      have hG' : G.card ≤ D.card+3 :=
        affine_dependent_quad_exterior_card_le_levels_add_three (S := (S : Set E)) hdim.le G D
          (fun i => A (j.succAbove i)) hc (by linarith) (fun i => hAS (j.succAbove i)) hj
          (fun i k hik => hAe _ _ (fun he => hik (Fin.succAbove_right_injective he)))
          (fun x hx => hGsub hx) hdiam (fun x hx i => hAx x hx (j.succAbove i))
          (fun x hx y hy => (hGd x hx y hy).trans_lt (by linarith))
          hD hGU
      omega
  have hsum : (∑ G ∈ C,G.card)=S.card :=
    carrierCells_sum_card (h.threshold_equivalence hb)
  calc
    S.card = ∑ G ∈ C,G.card := hsum.symm
    _ ≤ ∑ _G ∈ C,6 := Finset.sum_le_sum hGcap
    _ = C.card*6 := by simp
    _ ≤ 48 := by omega

end TruthMines.FewDistances.ThreeDistance64

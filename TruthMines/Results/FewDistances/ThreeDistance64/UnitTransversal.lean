module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitProfile

/-! # An affine chart exists for the exact five-color profile -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators
open TruthMines.FewDistances.FiniteRatio.SWFive (TransversalMax maximal_transversal_exists)

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [DecidableEq κ] {S : Finset E} {label : E → κ} {D : Finset ℝ}

/-- Start from any color with more than six marks. A coplanar choice
of one mark from each of the other four colors would confine all
marks of the chosen color to a plane and cap it at six. -/
theorem UnitFiveColors.exists_maximal_transversal (h : UnitFiveColors S label D)
    (hdim : Module.finrank ℝ E=3) :
    ∃ A B : AffineBasis (Fin 4) ℝ E, TransversalMax S label A B := by
  classical
  let Q := S.image label
  have hQ : Q.card=5 := exactly_five_groups_of_65 Q (fun k => (unitColor S label k).card)
    h.colorCount h.sum_color_card h.colorCap
  have hL : ∃ j∈Q,6<(unitColor S label j).card := by
    by_contra! he
    have hs : (∑ k∈Q,(unitColor S label k).card) ≤ ∑ _k∈Q,6 :=
      Finset.sum_le_sum he
    rw [show (∑ k∈Q,(unitColor S label k).card)=65 from h.sum_color_card] at hs
    simp [hQ] at hs
  obtain ⟨j,hj,hJL⟩ := hL
  have hJ : (Q.erase j).card=4 := by
    have hc := Finset.card_erase_add_one hj
    omega
  let e : ↥(Q.erase j) ≃ Fin 4 := Finset.equivFinOfCardEq hJ
  let colors (i : Fin 4) : κ := (e.symm i).val
  have hci : Function.Injective colors := fun i k hh => e.symm.injective (Subtype.ext hh)
  have hcm (i : Fin 4) : colors i ≠ j ∧ colors i∈Q := Finset.mem_erase.mp (e.symm i).property
  let p (i : Fin 4) : E := Classical.choose (Finset.mem_image.mp (hcm i).2)
  have hpm (i : Fin 4) : p i∈S ∧ label (p i)=colors i :=
    Classical.choose_spec (Finset.mem_image.mp (hcm i).2)
  have hpi : Function.Injective (label ∘ p) := by
    intro i k hh
    exact hci ((hpm i).2.symm.trans (hh.trans (hpm k).2))
  have hpA : AffineIndependent ℝ p := by
    by_contra hd
    let V := unitColor S label j
    have hVs : V ⊆ S := Finset.filter_subset _ _
    have hVl (x : E) (hx : x∈V) : label x=j := (Finset.mem_filter.mp hx).2
    have hVe (x : E) (hx : x∈V) (i : Fin 4) : ‖x-p i‖=1 :=
      h.long x (hVs hx) _ (hpm i).1 (fun hh => (hcm i).1 ((hpm i).2.symm.trans (hh.symm.trans (hVl x hx))))
    have hVr (x : E) (hx : x∈V) (y : E) (hy : y∈V) : ‖x-y‖<2*(1:ℝ)-1 := by
      have hd' := h.short x (hVs hx) y (hVs hy) ((hVl x hx).trans (hVl y hy).symm)
      linarith only [hd']
    have hb := affine_dependent_quad_exterior_card_le_levels_add_three (S := (S : Set E))
      hdim.le V D p (r := 1) (R := 1) (by norm_num) (by norm_num)
      (fun i => (hpm i).1) hd
      (fun i k hik => h.long _ (hpm i).1 _ (hpm k).1 (fun hh => hik (hpi hh)))
      (fun x hx => hVs hx) h.diameter hVe hVr
      (fun x hx y hy hh => h.palette x (hVs hx) y (hVs hy) hh) (h.ultra.restrict hVs)
    exact (by have hh := h.levelCount; change 6 < V.card at hJL; omega : False)
  have hspan := hpA.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])
  let A : AffineBasis (Fin 4) ℝ E := ⟨p,hpA,hspan⟩
  obtain ⟨B,hB⟩ := maximal_transversal_exists S label A (fun i => (hpm i).1) hpi
  exact ⟨A,B,hB⟩

/-- The sixteen-mark group cap forces the exact five-color profile,
with no separate affine-chart hypothesis. -/
theorem UnitFiveColors.exists_unconditional_profile (h : UnitFiveColors S label D)
    (hdim : Module.finrank ℝ E=3) :
    ∃ k∈S.image label,(unitColor S label k).card=1 ∧
      ∀ j∈(S.image label).erase k,(unitColor S label j).card=16 := by
  obtain ⟨A,B,hM⟩ := h.exists_maximal_transversal hdim
  obtain ⟨k,hk,_,hn,hfull⟩ := h.exists_singleton_omitted hdim hM
  exact ⟨k,hk,hn,hfull⟩

end TruthMines.FewDistances.ThreeDistance64

module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitOmittedCap
public import TruthMines.Results.FewDistances.ThreeDistance64.GroupProfile

/-! # The maximal-transversal swap fixes the exact five-color profile -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators
open TruthMines.FewDistances.FiniteRatio.SWFive (TransversalMax)

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [DecidableEq κ]

/-- The finite color class, after normalizing the largest distance to one. -/
def unitColor (S : Finset E) (label : E → κ) (k : κ) : Finset E :=
  S.filter (fun x => label x=k)

/-- The data after the sixteen-mark cap, before selecting a maximal chart. -/
structure UnitFiveColors (S : Finset E) (label : E → κ) (D : Finset ℝ) : Prop where
  total : S.card=65
  colorCount : (S.image label).card≤5
  colorCap : ∀ k∈S.image label,(unitColor S label k).card≤16
  levelCount : D.card≤3
  palette : ∀ x∈S,∀ y∈S,x≠y → ‖x-y‖∈D
  ultra : UltrametricMarks S
  diameter : ∀ x∈S,∀ y∈S,‖x-y‖≤1
  long : ∀ x∈S,∀ y∈S,label x≠label y → ‖x-y‖=1
  short : ∀ x∈S,∀ y∈S,label x=label y → ‖x-y‖<1/2

variable {S : Finset E} {label : E → κ} {D : Finset ℝ}

theorem UnitFiveColors.sum_color_card (h : UnitFiveColors S label D) :
    ∑ k∈S.image label,(unitColor S label k).card=65 := by
  rw [← h.total]
  exact (Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem label hx)).symm

theorem UnitFiveColors.omitted_frame (h : UnitFiveColors S label D)
    {A B : AffineBasis (Fin 4) ℝ E} (M : TransversalMax S label A B)
    {k : κ} (hk : ∀ i,k≠label (B i)) : UnitOmittedFrame B S (unitColor S label k) := by
  have hv (x : E) (hx : x∈unitColor S label k) : x∈S ∧ label x=k := Finset.mem_filter.mp hx
  refine ⟨Finset.filter_subset _ _,M.inside,h.diameter,?_,?_,?_,?_⟩
  · intro i j hij
    exact h.long _ (M.inside i) _ (M.inside j) (fun he => hij (M.label_injective he))
  · intro x hx i
    exact h.long x (hv x hx).1 _ (M.inside i) (fun he => hk i ((hv x hx).2.symm.trans he))
  · intro x hx y hy
    exact h.short x (hv x hx).1 y (hv y hy).1 ((hv x hx).2.trans (hv y hy).2.symm)
  · intro x hx i
    exact M.cap x (hv x hx).1 (fun j he => hk j ((hv x hx).2.symm.trans he)) i

variable [FiniteDimensional ℝ E]

/-- With two small omitted colors the total would be at most sixty-four.
A saturated determinant-preserving replacement makes exactly such a
second omission, so the actual omitted color is unsaturated. -/
theorem UnitFiveColors.omitted_unsaturated (h : UnitFiveColors S label D)
    (hdim : Module.finrank ℝ E=3)
    {A B : AffineBasis (Fin 4) ℝ E} (M : TransversalMax S label A B)
    {k : κ} (hk : k∈S.image label) (hmiss : ∀ i,k≠label (B i)) :
    ∀ x∈unitColor S label k,∀ i,|B.coord i x|<1 := by
  classical
  have hframe := h.omitted_frame M hmiss
  intro x hx i
  by_contra! hsat
  have hcap := hframe.cap x hx i
  have hOne := le_antisymm hcap hsat
  have hx' := Finset.mem_filter.mp hx
  obtain ⟨B',hB',M'⟩ := M.swap x hx'.1 (fun j e => hmiss j (hx'.2.symm.trans e)) i hOne
  let k' := label (B i)
  have hk' : k'∈S.image label := Finset.mem_image_of_mem _ (M.inside i)
  have hkk' : k≠k' := hmiss i
  have hmiss' (j : Fin 4) : k'≠label (B' j) := by
    by_cases he : j=i
    · subst j
      rw [hB' i,Function.update_self,hx'.2]
      exact hkk'.symm
    · rw [hB' j,Function.update_of_ne he]
      exact fun hh => he (M.label_injective hh).symm
  have hframe' := h.omitted_frame M' hmiss'
  have hsmall (j : κ) (F : AffineBasis (Fin 4) ℝ E) (M₀ : UnitOmittedFrame F S (unitColor S label j)) :
      (unitColor S label j).card ≤ 8 := by
    have hsub : unitColor S label j ⊆ S := Finset.filter_subset _ _
    have H := M₀.card_le_levels_add_five hdim D
      (fun x hx y hy hxy => h.palette x (hsub hx) y (hsub hy) hxy) (h.ultra.restrict hsub)
    have hc := h.levelCount
    omega
  exact group_profile_not_two_small (S.image label) (fun j => (unitColor S label j).card)
    h.colorCount h.sum_color_card h.colorCap hk hk' hkk'
    (hsmall k B hframe) (hsmall k' B' hframe')

/-- A determinant-maximal four-color transversal omits one singleton
color, and its other four colors all attain sixteen marks. -/
theorem UnitFiveColors.exists_singleton_omitted (h : UnitFiveColors S label D)
    (hdim : Module.finrank ℝ E=3)
    {A B : AffineBasis (Fin 4) ℝ E} (M : TransversalMax S label A B) :
    ∃ k∈S.image label, (∀ i,k≠label (B i)) ∧ (unitColor S label k).card=1 ∧
      ∀ j∈(S.image label).erase k,(unitColor S label j).card=16 := by
  classical
  let Q := S.image label
  let P : Finset κ := Finset.univ.image (label ∘ B)
  have hQ : Q.card=5 := exactly_five_groups_of_65 Q (fun k => (unitColor S label k).card)
    h.colorCount h.sum_color_card h.colorCap
  have hP : P.card=4 := by
    rw [show P=Finset.univ.image (label ∘ B) from rfl,
      Finset.card_image_of_injective _ M.label_injective,Finset.card_univ,Fintype.card_fin]
  have hsub : P ⊆ Q := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image_of_mem _ (M.inside i)
  have hAb : (Q \ P).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hsub,hP,hQ]
    decide
  obtain ⟨k,hk⟩ := hAb
  have hkparts := Finset.mem_sdiff.mp hk
  have hm (i : Fin 4) : k≠label (B i) := by
    intro he
    exact hkparts.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩)
  have hne : (unitColor S label k).Nonempty := by
    obtain ⟨x,hx,hxk⟩ := Finset.mem_image.mp hkparts.1
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hxk⟩⟩
  have h1 := (h.omitted_frame M hm).card_eq_one_of_unsaturated hne
    (h.omitted_unsaturated hdim M hkparts.1 hm)
  exact ⟨k,hkparts.1,hm,h1,group_profile_full_off_singleton Q (fun k => (unitColor S label k).card)
    h.colorCount h.sum_color_card h.colorCap hkparts.1 h1⟩

end TruthMines.FewDistances.ThreeDistance64

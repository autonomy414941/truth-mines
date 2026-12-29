module

public import TruthMines.Results.FewDistances.ThreeDistance64.SiteCaps
public import TruthMines.Results.FewDistances.ThreeDistance64.UnitTransversal

/-! # Normalize a strict candidate to the unit top scale -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance : DecidableEq E := Classical.decEq E

noncomputable def scaleMarks (S : Finset E) (c : ℝ) : Finset E :=
  S.image (fun x => c⁻¹ • x)

theorem rescale_left_inverse {c : ℝ} (hc : c≠0) (x : E) : c • (c⁻¹ • x)=x := by
  rw [smul_smul,mul_inv_cancel₀ hc,one_smul]

theorem scaleMarks_card (S : Finset E) {c : ℝ} (hc : c≠0) :
    (scaleMarks S c).card=S.card := by
  unfold scaleMarks
  apply Finset.card_image_of_injective
  intro x y h
  have H := congrArg (fun z : E => c • z) h
  simpa only [rescale_left_inverse hc] using H

theorem scale_distance {c : ℝ} (hc : 0<c) (x y : E) :
    ‖c⁻¹ • x-c⁻¹ • y‖=‖x-y‖/c := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le),div_eq_inv_mul]

noncomputable def originalGroup (S : Finset E) (b : ℝ) (x : E) :=
  carrierCell S (fun x y => ‖x-y‖≤b) x

noncomputable def scaledLabel (S : Finset E) (b c : ℝ) (x : E) : Finset E :=
  originalGroup S b (c • x)

theorem StrictConfiguration.originalGroup_eq_iff {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G∈distanceCells S b)
    {x : E} (hx : x∈S) : originalGroup S b x=G ↔ x∈G := by
  have hb : 0≤b := by linarith only [h.middle]
  constructor
  · intro he
    rw [← he]
    exact mem_carrierCell.mpr ⟨hx,by simpa only [sub_self,norm_zero] using hb⟩
  · intro hxG
    obtain ⟨a,ha,rfl⟩ := mem_carrierCells.mp hG
    obtain ⟨_,hax⟩ := mem_carrierCell.mp hxG
    have hR := h.threshold_equivalence hb
    ext y
    simp only [originalGroup,mem_carrierCell]
    exact ⟨fun hy => ⟨hy.1,hR.trans_mem a ha x hx y hy.1 hax hy.2⟩,
      fun hy => ⟨hy.1,hR.trans_mem x hx a ha y hy.1 (hR.symm_mem a ha x hx hax) hy.2⟩⟩

theorem scaledLabel_image (S : Finset E) (b : ℝ) {c : ℝ} (hc : c≠0) :
    (scaleMarks S c).image (scaledLabel S b c)=distanceCells S b := by
  unfold scaleMarks
  rw [Finset.image_image]
  ext G
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    change scaledLabel S b c (c⁻¹ • x)∈_
    rw [scaledLabel,rescale_left_inverse hc]
    exact mem_carrierCells.mpr ⟨x,hx,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_carrierCells.mp h
    exact Finset.mem_image.mpr ⟨x,hx,by simp only [Function.comp_apply,scaledLabel,rescale_left_inverse hc]; rfl⟩

theorem StrictConfiguration.scaledColor_eq_scaled_group {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G∈distanceCells S b) :
    unitColor (scaleMarks S c) (scaledLabel S b c) G=scaleMarks G c := by
  have hc : c≠0 := (by linarith only [h.middle,h.top] : 0<c).ne'
  ext z
  constructor
  · intro hz
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    rw [scaledLabel,rescale_left_inverse hc] at hl
    exact Finset.mem_image.mpr ⟨x,(h.originalGroup_eq_iff hG hx).1 hl,rfl⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hxS := carrierCell_subset hG hx
    have hl := (h.originalGroup_eq_iff hG hxS).2 hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hxS,rfl⟩,by
      rw [scaledLabel,rescale_left_inverse hc]; exact hl⟩

theorem StrictConfiguration.scaled_palette4 {S : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) :
    ∀ x∈scaleMarks S c,∀ y∈scaleMarks S c,
      ‖x-y‖=0 ∨ ‖x-y‖=1/c ∨ ‖x-y‖=b/c ∨ ‖x-y‖=1 := by
  intro X hX Y hY
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
  have hc : 0<c := by linarith only [h.middle,h.top]
  rw [scale_distance hc]
  rcases h.palette x hx y hy with t|t|t|t <;> rw [t] <;> simp [hc.ne']

theorem StrictConfiguration.scaled_group_top_dist {S G H : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G∈distanceCells S b) (hH : H∈distanceCells S b)
    (hne : G≠H) : ∀ x∈scaleMarks G c,∀ y∈scaleMarks H c,‖x-y‖=1 := by
  intro X hX Y hY
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
  have hc : 0<c := by linarith only [h.middle,h.top]
  rw [scale_distance hc,h.group_cross hG hH hne x hx y hy,div_self hc.ne']

theorem StrictConfiguration.scaled_group_diameter {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G∈distanceCells S b) :
    ∀ x∈scaleMarks G c,∀ y∈scaleMarks G c,‖x-y‖≤b/c := by
  intro X hX Y hY
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
  have hc : 0<c := by linarith only [h.middle,h.top]
  rw [scale_distance hc]
  exact div_le_div_of_nonneg_right (h.group_diameter hG x hx y hy) hc.le

theorem StrictConfiguration.scaled_UnitFiveColors [FiniteDimensional ℝ E]
    {S : Finset E} {b c : ℝ} (h : StrictConfiguration S b c)
    (hdim : Module.finrank ℝ E=3) (hS : S.card=65) (hC : (distanceCells S b).card≤5) :
    UnitFiveColors (scaleMarks S c) (scaledLabel S b c) ({1/c,b/c,1} : Finset ℝ) := by
  have hc : 0<c := by linarith only [h.middle,h.top]
  have hb : 0≤b := by linarith only [h.middle]
  have ht : b/c<1/2 := (div_lt_iff₀ hc).2 (by linarith only [h.top])
  have hr : 1/c<b/c := (div_lt_div_iff_of_pos_right hc).2 (by linarith only [h.middle])
  have hCol := scaledLabel_image S b hc.ne'
  have hMem (x : E) (hx : x∈scaleMarks S c) : scaledLabel S b c x∈distanceCells S b := by
    rw [← hCol]
    exact Finset.mem_image_of_mem _ hx
  have hOwn (x : E) (hx : x∈scaleMarks S c) : x∈scaleMarks (scaledLabel S b c x) c := by
    rw [← h.scaledColor_eq_scaled_group (hMem x hx)]
    exact Finset.mem_filter.mpr ⟨hx,rfl⟩
  refine ⟨(scaleMarks_card S hc.ne').trans hS,by rwa [hCol],?_,Finset.card_le_three,?_,?_,?_,?_,?_⟩
  · intro G hG
    rw [hCol] at hG
    rw [h.scaledColor_eq_scaled_group hG,scaleMarks_card G hc.ne']
    exact h.group_card_le16 hdim hS hG
  · intro x hx y hy hxy
    rcases h.scaled_palette4 x hx y hy with H|H|H|H
    · exact (hxy (sub_eq_zero.mp (norm_eq_zero.mp H))).elim
    all_goals simp [H]
  · intro x hx y hy z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    rw [scale_distance hc,scale_distance hc,scale_distance hc,max_div_div_right hc.le]
    exact div_le_div_of_nonneg_right
      (strict_palette_on_set (S := (S : Set E)) h.middle h.top h.palette ha hu hv) hc.le
  · intro x hx y hy
    rcases h.scaled_palette4 x hx y hy with H|H|H|H <;> linarith only [H,ht,hr]
  · intro x hx y hy hne
    exact h.scaled_group_top_dist (hMem x hx) (hMem y hy) hne x (hOwn x hx) y (hOwn y hy)
  · intro x hx y hy he
    have hym : y∈scaleMarks (scaledLabel S b c x) c := by rw [he]; exact hOwn y hy
    exact (h.scaled_group_diameter (hMem x hx) x (hOwn x hx) y hym).trans_lt ht

end TruthMines.FewDistances.ThreeDistance64

module

public import TruthMines.Results.FewDistances.ThreeDistance64.SupportPlane
public import TruthMines.Results.FewDistances.ThreeDistance64.UltrametricLines
public import TruthMines.Results.FewDistances.LargeRatio.SixGeometry

/-! # The planar ultrametric target bound used by the two pentad applications

This boundary module reuses the earlier planar equilateral theorem.
-/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open TruthMines.FewDistances.LargeRatio.SWSixGeometry (planar_equilateral_card_le_four)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An ultrametric set in a normed plane with at most k positive
distance labels has at most k+3 marks. -/
theorem planar_ultrametric_card_le_levels_add_three (hdim : Module.finrank ℝ E ≤ 2)
    (D : Finset ℝ) :
    ∀ (S : Finset E),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x-y‖ ∈ D) →
      UltrametricMarks S → S.card ≤ D.card+3 := by
  classical
  refine Finset.strongInductionOn (p := fun D => ∀ (S : Finset E),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x-y‖ ∈ D) → UltrametricMarks S → S.card ≤ D.card+3) D ?_
  intro D ih S hpal hU
  by_cases hS : S.card ≤ 1
  · omega
  have hs : 1 < S.card := by omega
  obtain ⟨x₀,hx₀,y₀,hy₀,h₀⟩ := Finset.one_lt_card.mp hs
  have hD : D.Nonempty := ⟨‖x₀-y₀‖,hpal x₀ hx₀ y₀ hy₀ h₀⟩
  let R := D.max' hD
  have hRm : R ∈ D := Finset.max'_mem _ _
  have hRmax (d : ℝ) (hd : d ∈ D) : d ≤ R := Finset.le_max' D d hd
  have hR : 0 < R := (norm_pos_iff.mpr (sub_ne_zero.mpr h₀)).trans_le
    (hRmax _ (hpal x₀ hx₀ y₀ hy₀ h₀))
  have hdiam (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) : ‖x-y‖ ≤ R := by
    by_cases hxy : x=y
    · simpa [hxy] using hR.le
    · exact hRmax _ (hpal x hx y hy hxy)
  by_cases hpair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ‖x-y‖ < R
  · obtain ⟨x,hx,y,hy,hxy,hxy'⟩ := hpair
    let A := S.filter (fun z => ‖x-z‖ < R)
    let B := S \ A
    have hAs : A ⊆ S := Finset.filter_subset _ _
    have hBs : B ⊆ S := Finset.sdiff_subset
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx,by simpa using hR⟩
    have hyA : y ∈ A := Finset.mem_filter.mpr ⟨hy,hxy'⟩
    have hAd (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ A) : ‖a-b‖ < R := by
      obtain ⟨haS,hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS,hxb⟩ := Finset.mem_filter.mp hb
      exact (hU a haS x hx b hbS).trans_lt (max_lt (by simpa only [norm_sub_rev] using hxa) hxb)
    have hcross (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ B) : ‖a-b‖ = R := by
      refine le_antisymm (hdiam a (hAs ha) b (hBs hb)) (le_of_not_gt ?_)
      intro hab
      have hxab := (hU x hx a (hAs ha) b (hBs hb)).trans_lt
        (max_lt (Finset.mem_filter.mp ha).2 hab)
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hBs hb,hxab⟩)
    have hsplit : B.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hAs
    by_cases hB : B.card ≤ 1
    · have hA := ih (D.erase R) (Finset.erase_ssubset hRm) A
        (fun u hu v hv hne => Finset.mem_erase.mpr
          ⟨ne_of_lt (hAd u hu v hv),hpal u (hAs hu) v (hAs hv) hne⟩)
        (hU.restrict hAs)
      have hc := Finset.card_erase_add_one hRm
      omega
    · have hline {p q : E} (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q) :
          ∃ o ∈ A, ∀ z ∈ A, ∃ t : ℝ, z=o+t • (p-q) := by
        obtain ⟨o,ho,hl⟩ := planar_two_anchor_collinear (S := (S : Set E)) (T := (A : Set E))
          hdim (hBs hp) (hBs hq) hpq hAs ⟨x,hxA⟩ hdiam hAd
          (fun z hz => ⟨hcross z hz p hp,hcross z hz q hq⟩)
        refine ⟨o,ho,?_⟩
        intro z hz
        obtain ⟨t,ht⟩ := hl z hz
        exact ⟨t,by rw [← ht]; abel⟩
      obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      obtain ⟨o,_,hl⟩ := hline hp hq hpq
      have hA2 : A.card ≤ 2 := card_le_two_of_ultrametric_line (hU.restrict hAs) (o := o) hl
      have hBL (z : E) (hz : z ∈ B) : ∃ t : ℝ, z=p+t • (y-x) := by
        by_cases hzp : z=p
        · exact ⟨0,by simp [hzp]⟩
        obtain ⟨w,_,hw⟩ := hline hp hz (fun h => hzp h.symm)
        obtain ⟨r,hr⟩ := hw x hxA
        obtain ⟨t,ht⟩ := hw y hyA
        have hne : t-r ≠ 0 := sub_ne_zero.mpr (fun he => hxy (by rw [hr,ht,he]))
        have hyx : y-x = (t-r) • (p-z) := by rw [hr,ht]; module
        refine ⟨-((t-r)⁻¹),?_⟩
        rw [hyx, smul_smul, neg_mul, inv_mul_cancel₀ hne, neg_one_smul]
        abel
      have hB2 : B.card ≤ 2 := card_le_two_of_ultrametric_line (hU.restrict hBs) hBL
      have hDc := Finset.card_pos.mpr hD
      omega
  · have heq (x y : S) (hne : x ≠ y) : ‖(x:E)-(y:E)‖=R := by
      have hn : (x:E) ≠ (y:E) := fun h => hne (Subtype.ext h)
      exact le_antisymm (hdiam _ x.property _ y.property)
        (le_of_not_gt (fun h => hpair ⟨x,x.property,y,y.property,hn,h⟩))
    have hcard : S.card ≤ 4 := by
      simpa only [Fintype.card_coe] using planar_equilateral_card_le_four hdim
        ((↑) : S → E) R hR heq
    have hDc := Finset.card_pos.mpr hD
    omega

end TruthMines.FewDistances.ThreeDistance64

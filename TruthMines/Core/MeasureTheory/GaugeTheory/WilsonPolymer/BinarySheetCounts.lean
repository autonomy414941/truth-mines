module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySheetAlgebra
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinaryComponentRestriction

/-! # Actual sheet-boundary counts

Only the degree-four and degree-six links can support a sheet
boundary; every nonclosed sheet has at least four such links.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]
variable (A : Finset (Plaquette4D L))

/-- The count of actual links of a prescribed degree in the support. -/
def degreeLinkCount (d : ℕ) : ℕ :=
  ((univ : Finset (Link4D L)).filter (fun e => edgeMultiplicity A e=d)).card

theorem singularitySurplus_eq_four_six (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A) :
    singularitySurplus A = degreeLinkCount A 4 + 2*degreeLinkCount A 6 := by
  classical
  rw [singularitySurplus_eq_sum hL A hA]
  have he (e : Link4D L) (he : e ∈ occupiedLinks A) :
      edgeMultiplicity A e/2-1 = (if edgeMultiplicity A e=4 then 1 else 0)+
        2*(if edgeMultiplicity A e=6 then 1 else 0) := by
    rcases evenMultiplicity_cases A hA he with h | h | h <;> simp [h]
  calc
    _ = ∑ e ∈ occupiedLinks A,((if edgeMultiplicity A e=4 then 1 else 0)+
        2*(if edgeMultiplicity A e=6 then 1 else 0)) := sum_congr rfl he
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← card_filter,← card_filter]
      unfold degreeLinkCount
      congr 1
      · congr 1
        ext e
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨And.right,fun h => ⟨edgeMultiplicity_pos_iff.mp (by rw [h]; decide),h⟩⟩
      · congr 2
        ext e
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨And.right,fun h => ⟨edgeMultiplicity_pos_iff.mp (by rw [h]; decide),h⟩⟩

omit [∀ i : Fin 4,NeZero (L i)] in
theorem sheetIndicator_boundary_zero_of_degree_two (s : Sheets A) {e : Link4D L}
    (he : edgeMultiplicity A e=2) :
    binaryFaceBoundary A (sheetIndicator A s) e=0 := by
  classical
  have h := (incidentFaces_card A e).trans he
  obtain ⟨p,q,hpq,hpair⟩ := Finset.card_eq_two.mp h
  have heq := sheetOf_eq_of_adjacent A (show sheetAdjacent A p q from ⟨hpq,e,hpair⟩)
  rw [binaryFaceBoundary_eq_incident_sum,hpair,sum_insert (by simpa using hpq),sum_singleton]
  simp only [sheetIndicator,heq]
  rw [← two_mul,show (2:F₂)=0 by decide,zero_mul]

omit [∀ i : Fin 4,NeZero (L i)] in
private theorem sheetIndicator_boundary_zero_of_degree_zero (s : Sheets A) {e : Link4D L}
    (he : edgeMultiplicity A e=0) :
    binaryFaceBoundary A (sheetIndicator A s) e=0 := by
  rw [binaryFaceBoundary_eq_incident_sum,card_eq_zero.mp ((incidentFaces_card A e).trans he),sum_empty]

/-- Number of sheets having a nonzero boundary at a given actual link. -/
def nonzeroSheetCount (e : Link4D L) : ℕ :=
  (univ.filter (fun s : Sheets A => binaryFaceBoundary A (sheetIndicator A s) e≠0)).card

omit [∀ i : Fin 4,NeZero (L i)] in
private theorem nonzeroSheetCount_le_degree (e : Link4D L) :
    nonzeroSheetCount A e ≤ edgeMultiplicity A e := by
  classical
  have hsub : (univ.filter (fun s : Sheets A => binaryFaceBoundary A (sheetIndicator A s) e≠0)) ⊆
      (incidentFaces A e).image (sheetOf A) := by
    intro s hs
    by_contra hn
    have hz : binaryFaceBoundary A (sheetIndicator A s) e=0 := by
      rw [binaryFaceBoundary_eq_incident_sum]
      apply sum_eq_zero
      intro p hp
      have hp' : sheetOf A p ≠ s := fun h => hn (mem_image.mpr ⟨p,hp,h⟩)
      simp [sheetIndicator,hp']
    exact (mem_filter.mp hs).2 hz
  exact (card_le_card hsub).trans (card_image_le.trans (incidentFaces_card A e).le)

omit [∀ i : Fin 4,NeZero (L i)] in
private theorem nonzeroSheetCount_zero_of_zero_or_two {e : Link4D L}
    (he : edgeMultiplicity A e=0 ∨ edgeMultiplicity A e=2) :
    nonzeroSheetCount A e=0 := by
  classical
  unfold nonzeroSheetCount
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  rcases he with h | h
  · exact (mem_filter.mp hs).2 (sheetIndicator_boundary_zero_of_degree_zero A s h)
  · exact (mem_filter.mp hs).2 (sheetIndicator_boundary_zero_of_degree_two A s h)

private theorem sum_sheetBoundarySupport :
    (∑ s : Sheets A,(binaryLinkSupport (binaryFaceBoundary A (sheetIndicator A s))).card) =
      ∑ e : Link4D L,nonzeroSheetCount A e := by
  classical
  simp only [binaryLinkSupport,nonzeroSheetCount,card_filter]
  rw [sum_comm]

/-- Every nonclosed sheet contributes at least four boundary links,
while each singular link contributes at most its actual degree. -/
theorem four_sheet_count_le_singular (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A)
    (hconnected : ∀ u : stabilizer (binaryKernel A) hA,∀ p q : A,u.val p=u.val q)
    (hk : 2 ≤ Module.finrank F₂ (binaryKernel A)) :
    4*Fintype.card (Sheets A) ≤ 4*degreeLinkCount A 4+6*degreeLinkCount A 6 := by
  classical
  have hlo : (∑ s : Sheets A,4) ≤
      ∑ s : Sheets A,(binaryLinkSupport (binaryFaceBoundary A (sheetIndicator A s))).card :=
    sum_le_sum (fun s _ => binaryClosedLink_support_ge_four hL _
      (sheetBoundary_indicator_ne_zero A hA hconnected hk s) (binary_boundary_squared hL A _))
  rw [sum_const,smul_eq_mul,card_univ,sum_sheetBoundarySupport A] at hlo
  have hhi : (∑ e : Link4D L,nonzeroSheetCount A e) ≤
      ∑ e : Link4D L, (4*(if edgeMultiplicity A e=4 then 1 else 0)+
        6*(if edgeMultiplicity A e=6 then 1 else 0)) := by
    apply sum_le_sum
    intro e _
    by_cases he : e ∈ occupiedLinks A
    · rcases evenMultiplicity_cases A hA he with h | h | h
      · simp [h,nonzeroSheetCount_zero_of_zero_or_two A (Or.inr h)]
      · simpa [h] using nonzeroSheetCount_le_degree A e
      · simpa [h] using nonzeroSheetCount_le_degree A e
    · have h : edgeMultiplicity A e=0 := by
        have hh := mt edgeMultiplicity_pos_iff.mp he
        omega
      simp [h,nonzeroSheetCount_zero_of_zero_or_two A (Or.inl h)]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← card_filter,← card_filter] at hhi
  change _ ≤ 4*degreeLinkCount A 4+6*degreeLinkCount A 6 at hhi
  omega

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

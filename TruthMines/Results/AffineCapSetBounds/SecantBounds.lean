module

public import TruthMines.Results.AffineCapSetBounds.HillColourings
public import TruthMines.Results.AffineCapSetBounds.OvoidColourings

/-!
# Affine ternary caps from secant extensions and products

The comparisons below use the 12-dimensional Edel cap and nine
sizes certified in `NoncentralSubstitutionRecords`. In dimensions 16 and
22 the witnesses also consist of nonzero antipodal pairs.
-/

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.SecantExtension

theorem ExtendableTriple.layers {d a b : ℕ} (T : ExtendableTriple d a b) :
    ∃ S : Finset (TernarySpace (d + 1)), IsCapSet S ∧ S.card = a + b + a :=
  ⟨threeLayerSet T.pos T.mid T.neg,
    threeLayerCap_isCapSet T.pos_cap T.mid_cap T.neg_cap T.mixed, by
      rw [card_threeLayerSet, T.pos_card, T.mid_card, T.neg_card]⟩

theorem hillSymmetric : hillTriple.Symmetric :=
  ⟨hillCap_negClosed, hillCompCap_negClosed, axisCap6_negClosed⟩

theorem cap12 : ∃ S : Finset (TernarySpace 12), IsCapSet S ∧ S.card = 13048 :=
  ⟨hillTriple.attach, hillTriple.attach_cap, hillTriple.attach_card⟩

theorem cap14 : ∃ S : Finset (TernarySpace 14), IsCapSet S ∧ S.card = 60704 :=
  ⟨liftedTriple.attach, liftedTriple.attach_cap, liftedTriple.attach_card⟩

theorem cap15 : ∃ S : Finset (TernarySpace 15), IsCapSet S ∧ S.card = 129792 :=
  (hillTriple.product liftedTriple).layers

theorem Ovoid.exists_symmetric {d n a b k l : ℕ} {T : ExtendableTriple d a b}
    {U : ExtendableTriple n k l} (hT : T.Symmetric) (hU : U.Symmetric) :
    ∃ S : Finset (TernarySpace (d + n + 4)), IsCapSet S ∧
      S.card = a * k * 20 + (b * k + a * l + b * l) * 16 ∧ 0 ∉ S ∧ ∀ x ∈ S, -x ∈ S :=
  ⟨Ovoid.pattern.cap T U, Ovoid.pattern.isCapSet T U, Ovoid.card T U, Ovoid.zero_notMem T U,
    (Ovoid.symmetric T U hT hU).mem_neg⟩

theorem cap16 : ∃ S : Finset (TernarySpace 16), IsCapSet S ∧ S.card = 296192 ∧
    0 ∉ S ∧ ∀ x ∈ S, -x ∈ S :=
  Ovoid.exists_symmetric hillSymmetric hillSymmetric

/-- The noncentral hyperplane on which the first six coordinates sum to one. -/
theorem cap12_section :
    (hillTriple.attach.filter
      (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0)).card = 5292 := by
  change ((threeProductSet hillCap hillCompCap axisCap6 red blue extra).filter
    (fun w => (fun a => hillAlphaAll a = 0) (leftProj (m := 6) (r := 6) w))).card = _
  rw [filter_leftProj_threeProductSet (p := fun a => hillAlphaAll a = 0),
    card_threeProductSet _ _ _ red_blue red_extra blue_extra,
    card_hillCap_alphaAll, card_hillCompCap_alphaAll, card_axisCap6_alphaAll,
    red_card, blue_card, extra_card]

theorem cap17 : ∃ S : Finset (TernarySpace 17), IsCapSet S ∧ S.card = 671552 :=
  exists_subst6_card (m := 11) (d := 17) rfl hillTriple.attach_cap 0 weightsFirst5Of11 2
    (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0)
    (fun x => by rw [sum_weightsFirst5Of11]) hillTriple.attach_card cap12_section rfl

theorem cap18 : ∃ S : Finset (TernarySpace 18), IsCapSet S ∧ S.card = 1520272 :=
  ⟨Hill.pattern.cap hillTriple hillTriple, Hill.pattern.isCapSet _ _, Hill.card _ _⟩

theorem cap19 : ∃ S : Finset (TernarySpace 19), IsCapSet S ∧ S.card = 3261440 :=
  ((hillTriple.product hillTriple).product hillTriple).layers

theorem cap20 : ∃ S : Finset (TernarySpace 20), IsCapSet S ∧ S.card = 7073216 :=
  ⟨Hill.pattern.cap hillTriple liftedTriple, Hill.pattern.isCapSet _ _, Hill.card _ _⟩

namespace Ovoid

open TwoColourings

def tangent (x : TernarySpace 4) : ZMod 3 := x 0 + 2 * x 1 + 2 * x 2 + 2 * x 3 + 1

private def onTangent (c : Fin 81) : Bool := decide (tangent (decode4 c) = 0)

private lemma tangent_iff (x : TernarySpace 4) :
    tangent x = 0 ↔ onTangent (encode4 x) = true := by
  simp [onTangent, decode4_encode4]

theorem section_card {d n a b k l : ℕ} (T : ExtendableTriple d a b) (U : ExtendableTriple n k l) :
    ((pattern.cap T U).filter
      (fun w => tangent (rightProj (m := d+n) (r := 4) w) = 0)).card =
      a * k * 9 + (b * k + a * l) * 6 + b * l * 4 := by
  have count : ∀ i, ((List.finRange 81).filter (fun c => pred i c && onTangent c)).length =
      (![4, 4, 2, 4, 4, 2, 2, 2, 1] : Fin 9 → ℕ) i := by decide +kernel
  rw [Pattern.cap, Finset.filter_biUnion, Finset.card_biUnion]
  · simp only [Pattern.box, filter_rightProj_concatSet (q := fun x => tangent x = 0)]
    simp only [card_concatSet, ExtendableTriple.part_card, pattern, tangent_iff, card_filter_lift4, count]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change b*l*4 + (b*k*4 + (b*k*2 + (a*l*4 + (a*k*4 + (a*k*2 +
      (a*l*2 + (a*k*2 + a*k*1))))))) = _
    ring
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hu := (Finset.mem_filter.mp hx).1
    have hv := (Finset.mem_filter.mp hy).1
    exact hne (pattern.index_eq T U hu hv hv (funext fun s => zmod3_add_self_three (x s))).1

private def weights (j : Fin 15) : ZMod 3 := if j.val < 12 then 0 else 2

private lemma sum_weights (x : TernarySpace 16) :
    x 12 + (∑ j : Fin 15, weights j * x ((12 : Fin 16).succAbove j)) + 1 =
      tangent (rightProj (m := 12) (r := 4) x) := by
  have he : (∑ j : Fin 15, weights j * x ((12 : Fin 16).succAbove j)) =
      2 * x 13 + (2 * x 14 + 2 * x 15) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({12, 13, 14} : Finset (Fin 15)))]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rfl
    · intro i _ hi
      have h : i.val < 12 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      simp [weights, h]
  rw [he]
  change x 12 + _ + 1 = x 12 + 2 * x 13 + 2 * x 14 + 2 * x 15 + 1
  simp only [add_assoc]

end Ovoid

theorem cap21 : ∃ S : Finset (TernarySpace 21), IsCapSet S ∧ S.card = 15698944 :=
  exists_subst6_card (m := 15) (d := 21) rfl (Ovoid.pattern.isCapSet hillTriple hillTriple)
    12 Ovoid.weights 1 (fun w => Ovoid.tangent (rightProj (m := 12) (r := 4) w) = 0)
    (fun x => by rw [Ovoid.sum_weights]) (Ovoid.card _ _) (Ovoid.section_card _ _) rfl

theorem cap22 : ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ S.card = 35840000 ∧
    0 ∉ S ∧ ∀ x ∈ S, -x ∈ S :=
  Ovoid.exists_symmetric (hillSymmetric.product hillSymmetric) hillSymmetric

/-- Strict comparisons for the ten exact sizes above. -/
theorem comparisons :
    12928 < 13048 ∧ 59904 < 60704 ∧ 129088 < 129792 ∧
    294400 < 296192 ∧ 664832 < 671552 ∧ 1490944 < 1520272 ∧ 3137024 < 3261440 ∧
    6905856 < 7073216 ∧ 15051776 < 15698944 ∧ 34068736 < 35840000 := by decide

end TruthMines.Results.AffineCapSetBounds.SecantExtension

module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Lefschetz
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Real shuffle signs for the flat Hodge–Riemann pairing

The ordinary exterior product of continuous alternating covectors is
Mathlib's shuffle product followed by multiplication of the two complex
coefficients. We give its signed top-degree evaluation on ordered
complementary subsets and compute the sign of the real slot rotation by
multiplication by i. The interleaved real order is the existing
flat Kähler frame order.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TorusLefschetzFrame
open Module

noncomputable section

section Covectors
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The algebraic shuffle product of two continuous alternating covectors. -/
def wedgeAlt {k l : ℕ} (a : Alt k E) (b : Alt l E) :
    E [⋀^Fin (k+l)]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap
    ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domDomCongr finSumFinEquiv)

/-- The ordinary exterior product of covectors, using the Mathlib shuffle product. -/
def wedgeCovector {k l : ℕ} (a : Alt k E) (b : Alt l E) : Alt (k+l) E :=
  { (wedgeAlt a b) with
    cont := by
      classical
      change Continuous (fun v => wedgeAlt a b v)
      simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
        AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum]
      apply continuous_finset_sum
      intro q _
      induction q using Quotient.inductionOn' with
      | _ σ =>
        simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.smul_apply,
          MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
          LinearMap.mul'_apply, Function.comp_apply, ContinuousAlternatingMap.coe_toAlternatingMap]
        refine Continuous.const_smul ?_ _
        apply Continuous.mul
        · exact a.cont.comp (continuous_pi fun _ => continuous_apply _)
        · exact b.cont.comp (continuous_pi fun _ => continuous_apply _) }

end Covectors

section Subsets
open Set Equiv Function

variable {k l : ℕ}

private def leftOfPerm (σ : Perm (Fin k ⊕ Fin l)) : powersetCard (Fin (k+l)) k :=
  ⟨Finset.univ.image (fun i : Fin k => finSumFinEquiv (σ (Sum.inl i))), by
    change (Finset.univ.image (finSumFinEquiv ∘ σ ∘ fun i : Fin k => Sum.inl i)).card=k
    rw [Finset.card_image_of_injective _ (finSumFinEquiv.injective.comp
      (σ.injective.comp Sum.inl_injective)), Finset.card_univ, Fintype.card_fin]⟩

private theorem mem_leftOfPerm (σ : Perm (Fin k ⊕ Fin l)) (i : Fin (k+l)) :
    i ∈ (leftOfPerm σ).val ↔ ∃ j : Fin k, finSumFinEquiv (σ (Sum.inl j)) = i := by
  simp [leftOfPerm]

private theorem leftImage_same_of_related (σ τ : Perm (Fin k ⊕ Fin l))
    (h : QuotientGroup.leftRel ((Perm.sumCongrHom (Fin k) (Fin l)).range) σ τ) :
    leftOfPerm σ = leftOfPerm τ := by
  rw [QuotientGroup.leftRel_apply] at h
  obtain ⟨⟨p,q⟩,hpq⟩ := h
  have he : τ = σ * (Perm.sumCongrHom (Fin k) (Fin l)) (p,q) := by
    rw [hpq, mul_inv_cancel_left]
  apply Subtype.ext
  ext i
  rw [mem_leftOfPerm, mem_leftOfPerm, he]
  simp only [Perm.coe_mul, Function.comp_apply, Perm.sumCongrHom_apply, Equiv.sumCongr_apply,
    Sum.map_inl]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨p.symm j, by simpa using hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨p j,hj⟩

private theorem related_of_leftImage_same (σ τ : Perm (Fin k ⊕ Fin l))
    (h : leftOfPerm σ = leftOfPerm τ) :
    QuotientGroup.leftRel ((Perm.sumCongrHom (Fin k) (Fin l)).range) σ τ := by
  rw [QuotientGroup.leftRel_apply]
  apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
  rintro _ ⟨j,rfl⟩
  have hmem : finSumFinEquiv (τ (Sum.inl j)) ∈ (leftOfPerm σ).val := by
    rw [h, mem_leftOfPerm]
    exact ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := (mem_leftOfPerm σ _).mp hmem
  refine ⟨i,?_⟩
  change Sum.inl i = σ.symm (τ (Sum.inl j))
  rw [← finSumFinEquiv.injective hi, σ.symm_apply_apply]

private def collapseShuffle (q : Perm.ModSumCongr (Fin k) (Fin l)) :
    powersetCard (Fin (k+l)) k :=
  Quotient.liftOn' q leftOfPerm leftImage_same_of_related

private theorem collapseShuffle_injective : Injective (collapseShuffle (k:=k) (l:=l)) := by
  intro a b
  refine Quotient.inductionOn₂' a b (fun σ τ h => ?_)
  exact Quotient.sound' (related_of_leftImage_same σ τ h)

private def orderedLeft (s : powersetCard (Fin (k+l)) k) :
    Fin k ≃ {i : Fin (k+l) // i ∈ (s.val : Set (Fin (k+l)))} :=
  (s.val.orderIsoOfFin s.property).toEquiv

private def orderedRight (s : powersetCard (Fin (k+l)) k) :
    Fin l ≃ {i : Fin (k+l) // i ∈ ((s.val : Set (Fin (k+l)))ᶜ : Set (Fin (k+l)))} :=
  let hc : s.valᶜ.card = l := by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega
  (s.valᶜ.orderIsoOfFin hc).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by
      change i ∈ s.valᶜ ↔ i ∉ s.val
      exact Finset.mem_compl))

private def sortedShuffle (s : powersetCard (Fin (k+l)) k) : Perm (Fin k ⊕ Fin l) :=
  ((orderedLeft s).sumCongr (orderedRight s)).trans
    ((s.val : Set (Fin (k+l))).sumCompl.trans finSumFinEquiv.symm)

private theorem collapse_sorted (s : powersetCard (Fin (k+l)) k) :
    leftOfPerm (sortedShuffle s) = s := by
  apply Subtype.ext
  ext i
  rw [mem_leftOfPerm]
  simp only [sortedShuffle, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Set.sumCompl_apply_inl, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨j,rfl⟩
    exact ((orderedLeft s) j).property
  · intro hi
    exact ⟨(orderedLeft s).symm ⟨i,hi⟩,
      congrArg Subtype.val ((orderedLeft s).apply_symm_apply ⟨i,hi⟩)⟩

private def shuffleEquiv : Perm.ModSumCongr (Fin k) (Fin l) ≃ powersetCard (Fin (k+l)) k :=
  Equiv.ofBijective collapseShuffle ⟨collapseShuffle_injective, fun s => ⟨
    Quotient.mk'' (sortedShuffle s), collapse_sorted s⟩⟩

private theorem shuffleEquiv_symm_apply (s : powersetCard (Fin (k+l)) k) :
    shuffleEquiv.symm s = Quotient.mk'' (sortedShuffle s) :=
  (Equiv.symm_apply_eq _).2 (collapse_sorted s).symm


open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private theorem wedge_eval_by_subsets (a : Alt k E) (b : Alt l E) (v : Fin (k+l) → E) :
    wedgeCovector a b v =
      ∑ s : powersetCard (Fin (k+l)) k,
        (sortedShuffle s).sign • (a (v ∘ Subtype.val ∘ orderedLeft s) *
          b (v ∘ Subtype.val ∘ orderedRight s)) := by
  classical
  change wedgeAlt a b v = _
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum]
  refine (Equiv.sum_comp shuffleEquiv.symm _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro s _
  rw [shuffleEquiv_symm_apply, AlternatingMap.domCoprod.summand_mk'']
  simp only [MultilinearMap.smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, map_zsmul_unit, LinearMap.mul'_apply, Function.comp_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap, sortedShuffle, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Set.sumCompl_apply_inl,
    Set.sumCompl_apply_inr, Equiv.apply_symm_apply]
  rfl


private def shuffleOnFin (s : powersetCard (Fin (k+l)) k) : Perm (Fin (k+l)) :=
  finSumFinEquiv.permCongr (sortedShuffle s)

private theorem shuffleOnFin_left (s : powersetCard (Fin (k+l)) k) (i : Fin k) :
    shuffleOnFin s (i.castAdd l) = (orderedLeft s i).val := by
  simp [shuffleOnFin, Equiv.permCongr_apply, sortedShuffle, finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem shuffleOnFin_right (s : powersetCard (Fin (k+l)) k) (j : Fin l) :
    shuffleOnFin s (j.natAdd k) = (orderedRight s j).val := by
  simp [shuffleOnFin, Equiv.permCongr_apply, sortedShuffle, finSumFinEquiv_symm_apply_natAdd]
  rfl

private theorem orderedLeft_mono (s : powersetCard (Fin (k+l)) k) :
    StrictMono (fun i => (orderedLeft s i).val) :=
  (s.val.orderEmbOfFin s.property).strictMono

private theorem orderedRight_mono (s : powersetCard (Fin (k+l)) k) :
    StrictMono (fun j => (orderedRight s j).val) := by
  let hc : s.valᶜ.card=l := by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega
  exact (s.valᶜ.orderEmbOfFin hc).strictMono

private theorem sign_matrix {m : ℕ} (σ : Perm (Fin m)) :
    σ.sign = ∏ i, ∏ j, (if i < j ∧ σ j < σ i then (-1 : ℤˣ) else 1) := by
  rw [σ.sign_eq_prod_prod_Ioi]
  apply Finset.prod_congr rfl
  intro i _
  have he : Finset.Ioi i = Finset.univ.filter (fun j => i<j) := by ext j; simp
  rw [he, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hi : i<j
  · by_cases hj : σ j < σ i
    · simp [hi,hj,not_lt_of_ge hj.le]
    · have hh := lt_of_le_of_ne (le_of_not_gt hj) (σ.injective.ne hi.ne)
      simp [hi,hj,hh]
  · simp [hi]

private theorem castAdd_lt_natAdd (i : Fin k) (j : Fin l) : i.castAdd l < j.natAdd k := by
  change i.val < k+j.val
  omega

private theorem sortedShuffle_sign_product (s : powersetCard (Fin (k+l)) k) :
    (sortedShuffle s).sign =
      ∏ i : Fin k, ∏ j : Fin l,
        if (orderedRight s j).val < (orderedLeft s i).val then (-1 : ℤˣ) else 1 := by
  let σ := shuffleOnFin s
  have hsign : σ.sign = (sortedShuffle s).sign :=
    Equiv.Perm.sign_permCongr finSumFinEquiv (sortedShuffle s)
  rw [← hsign, sign_matrix, Fin.prod_univ_add]
  have hright : (∏ i : Fin l, ∏ j : Fin (k+l),
      (if i.natAdd k < j ∧ σ j < σ (i.natAdd k) then (-1 : ℤˣ) else 1))=1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [Fin.prod_univ_add]
    have hf : (∏ j : Fin k,
        (if i.natAdd k < j.castAdd l ∧ σ (j.castAdd l) < σ (i.natAdd k) then (-1 : ℤˣ) else 1))=1 := by
      apply Finset.prod_eq_one
      intro j _
      simp [not_lt_of_ge (castAdd_lt_natAdd j i).le]
    have hg : (∏ j : Fin l,
        (if i.natAdd k < j.natAdd k ∧ σ (j.natAdd k) < σ (i.natAdd k) then (-1 : ℤˣ) else 1))=1 := by
      apply Finset.prod_eq_one
      intro j _
      change (if _ ∧ shuffleOnFin s _ < shuffleOnFin s _ then (-1 : ℤˣ) else 1)=1
      rw [shuffleOnFin_right, shuffleOnFin_right]
      by_cases h : i<j
      · simp [not_lt_of_ge ((orderedRight_mono s) h).le]
      · have h' : ¬ i.natAdd k < j.natAdd k := by
          change ¬ k+i.val < k+j.val
          change ¬ i.val < j.val at h
          omega
        simp [h']
    rw [hf,hg,mul_one]
  rw [hright,mul_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_add]
  have hf : (∏ j : Fin k,
      (if i.castAdd l < j.castAdd l ∧ σ (j.castAdd l) < σ (i.castAdd l) then (-1 : ℤˣ) else 1))=1 := by
    apply Finset.prod_eq_one
    intro j _
    change (if _ ∧ shuffleOnFin s _ < shuffleOnFin s _ then (-1 : ℤˣ) else 1)=1
    rw [shuffleOnFin_left, shuffleOnFin_left]
    by_cases h : i<j
    · simp [not_lt_of_ge ((orderedLeft_mono s) h).le]
    · have h' : ¬ i.castAdd l < j.castAdd l := h
      simp [h']
  rw [hf,one_mul]
  apply Finset.prod_congr rfl
  intro j _
  change (if i.castAdd l < j.natAdd k ∧ shuffleOnFin s _ < shuffleOnFin s _ then (-1 : ℤˣ) else 1)=_
  rw [shuffleOnFin_right, shuffleOnFin_left]
  simp [castAdd_lt_natAdd]


private theorem cross_count_add (s : powersetCard (Fin (k+l)) k) (i : Fin k) :
    i.val + (Finset.univ.filter (fun j : Fin l => (orderedRight s j).val < (orderedLeft s i).val)).card =
      (orderedLeft s i).val.val := by
  let S := s.val
  let x := (orderedLeft s i).val
  have hleft : (Finset.Iio i).image (fun j => (orderedLeft s j).val) =
      (Finset.Iio x).filter (fun y => y ∈ S) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨orderedLeft_mono s hj, ((orderedLeft s) j).property⟩
    · rintro ⟨hy, hS⟩
      let j := (orderedLeft s).symm ⟨y,hS⟩
      have hj : (orderedLeft s j).val = y :=
        congrArg Subtype.val ((orderedLeft s).apply_symm_apply ⟨y,hS⟩)
      exact ⟨j, (orderedLeft_mono s).lt_iff_lt.mp (hj.symm ▸ hy), hj⟩
  have hright : (Finset.univ.filter (fun j : Fin l => (orderedRight s j).val < x)).image
      (fun j => (orderedRight s j).val) = (Finset.Iio x).filter (fun y => y ∉ S) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj, ((orderedRight s) j).property⟩
    · rintro ⟨hy, hS⟩
      let j := (orderedRight s).symm ⟨y,hS⟩
      have hj : (orderedRight s j).val = y :=
        congrArg Subtype.val ((orderedRight s).apply_symm_apply ⟨y,hS⟩)
      exact ⟨j,hj.symm ▸ hy,hj⟩
  have hl : ((Finset.Iio x).filter (· ∈ S)).card = i.val := by
    rw [← hleft, Finset.card_image_of_injective _ (orderedLeft_mono s).injective]
    simp
  have hr : ((Finset.Iio x).filter (· ∉ S)).card =
      (Finset.univ.filter (fun j : Fin l => (orderedRight s j).val < x)).card := by
    rw [← hright, Finset.card_image_of_injective _ (orderedRight_mono s).injective]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Iio x) (fun y => y ∈ S)
  rw [hl, hr, Fin.card_Iio] at hc
  exact hc

private theorem cross_count (s : powersetCard (Fin (k+l)) k) (i : Fin k) :
    (Finset.univ.filter (fun j : Fin l => (orderedRight s j).val < (orderedLeft s i).val)).card =
      (orderedLeft s i).val.val - i.val := by
  have := cross_count_add s i
  omega

private theorem sortedShuffle_sign_pow (s : powersetCard (Fin (k+l)) k) :
    (sortedShuffle s).sign = (-1 : ℤˣ) ^ (∑ i : Fin k, ((orderedLeft s i).val.val-i.val)) := by
  rw [sortedShuffle_sign_product, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter, Finset.prod_const, cross_count s i]

private theorem sortedShuffle_sign_degree (s : powersetCard (Fin (k+l)) k) :
    (sortedShuffle s).sign * (-1 : ℤˣ)^(k*(k-1)/2) =
      (-1 : ℤˣ)^(∑ i : Fin k, (orderedLeft s i).val.val) := by
  rw [sortedShuffle_sign_pow, ← pow_add]
  congr 1
  have hs : (∑ i : Fin k, i.val) = k*(k-1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := cross_count_add s i
  omega


section PairFlip

open TorusLefschetzFrame

variable {n k : ℕ}

/-- The simultaneous swap of the two real slots in every tangent coordinate pair. -/
def swapSlots (n : ℕ) : Perm (Fin (n*2)) :=
  (pairIndex n).permCongr
    { toFun := fun p => (p.1,!p.2)
      invFun := fun p => (p.1,!p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

private theorem swapSlots_pair (i : Fin n) (b : Bool) :
    swapSlots n (pairIndex n (i,b)) = pairIndex n (i,!b) := by
  simp [swapSlots, Equiv.permCongr_apply]

private def pairId (i : Fin (n*2)) : Fin n := ((pairIndex n).symm i).1

private theorem pairId_pair (i : Fin n) (b : Bool) : pairId (pairIndex n (i,b)) = i := by
  simp [pairId]

private theorem swapSlots_reverse_iff {x y : Fin (n*2)} (h : x<y) :
    swapSlots n y < swapSlots n x ↔ pairId x = pairId y := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (pairIndex n).surjective x
  obtain ⟨⟨j,c⟩,rfl⟩ := (pairIndex n).surjective y
  rw [swapSlots_pair, swapSlots_pair, pairId_pair, pairId_pair]
  change (pairIndex n (j,!c)).val < (pairIndex n (i,!b)).val ↔ _
  change (pairIndex n (i,b)).val < (pairIndex n (j,c)).val at h
  cases b <;> cases c <;> simp only [pairIndex_val, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, add_zero] at h ⊢ <;> constructor <;> intro h' <;>
      first | exact Fin.ext (by omega) | have := congrArg Fin.val h'; omega

private theorem pair_eq_left_right {x y : Fin (n*2)} (h : x<y) (he : pairId x = pairId y) :
    x = pairIndex n (pairId x,false) ∧ y = pairIndex n (pairId x,true) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (pairIndex n).surjective x
  obtain ⟨⟨j,c⟩,rfl⟩ := (pairIndex n).surjective y
  rw [pairId_pair, pairId_pair] at he
  subst j
  rw [pairId_pair]
  cases b <;> cases c
  · exact False.elim ((lt_irrefl _) h)
  · exact ⟨rfl,rfl⟩
  · exact False.elim ((not_lt_of_ge (pair_lt i).le) h)
  · exact False.elim ((lt_irrefl _) h)

private def selected (s : powersetCard (Fin (n*2)) k) : Fin k ≃ s.val :=
  (s.val.orderIsoOfFin s.property).toEquiv

private theorem selected_mono (s : powersetCard (Fin (n*2)) k) :
    StrictMono (fun j => (selected s j).val) :=
  (s.val.orderEmbOfFin s.property).strictMono

/-- The subset obtained by exchanging the two slots within every pair. -/
def swapped (s : powersetCard (Fin (n*2)) k) : powersetCard (Fin (n*2)) k :=
  ⟨s.val.map (swapSlots n).toEmbedding, by change (s.val.map _).card=k; simpa using s.property⟩

private def swapSelected (s : powersetCard (Fin (n*2)) k) : Perm (Fin k) :=
  (selected s).trans (((swapSlots n).subtypeEquiv
    (fun i => by simp [swapped])).trans (selected (swapped s)).symm)

private theorem selected_swapSelected (s : powersetCard (Fin (n*2)) k) (i : Fin k) :
    (selected (swapped s) (swapSelected s i)).val = swapSlots n (selected s i).val := by
  simp [swapSelected]

/-- The complex indices for which both real tangent slots are selected. -/
def completePairs (s : powersetCard (Fin (n*2)) k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => pairIndex n (i,false) ∈ s.val ∧ pairIndex n (i,true) ∈ s.val)

private theorem inversionPairs_card (s : powersetCard (Fin (n*2)) k) :
    (Finset.univ.filter (fun p : Fin k × Fin k => p.1<p.2 ∧
      pairId (selected s p.1).val = pairId (selected s p.2).val)).card = (completePairs s).card := by
  let q := fun p : Fin k × Fin k => pairId (selected s p.1).val
  have hpair (p : Fin k × Fin k) (hp : p.1<p.2 ∧
      pairId (selected s p.1).val = pairId (selected s p.2).val) :
      (selected s p.1).val = pairIndex n (q p,false) ∧
        (selected s p.2).val = pairIndex n (q p,true) :=
    pair_eq_left_right ((selected_mono s) hp.1) hp.2
  apply Finset.card_bij (fun p _ => q p)
  · intro p hp
    have hh := hpair p (Finset.mem_filter.mp hp).2
    rw [completePairs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _,hh.1 ▸ (selected s p.1).property,hh.2 ▸ (selected s p.2).property⟩
  · intro p hp r hr he
    have hh := hpair p (Finset.mem_filter.mp hp).2
    have hg := hpair r (Finset.mem_filter.mp hr).2
    exact Prod.ext ((selected_mono s).injective (hh.1.trans (he ▸ hg.1).symm))
      ((selected_mono s).injective (hh.2.trans (he ▸ hg.2).symm))
  · intro i hi
    obtain ⟨_,h₀,h₁⟩ := Finset.mem_filter.mp hi
    let u := (selected s).symm ⟨pairIndex n (i,false),h₀⟩
    let v := (selected s).symm ⟨pairIndex n (i,true),h₁⟩
    have hu : (selected s u).val = pairIndex n (i,false) :=
      congrArg Subtype.val ((selected s).apply_symm_apply ⟨_,h₀⟩)
    have hv : (selected s v).val = pairIndex n (i,true) :=
      congrArg Subtype.val ((selected s).apply_symm_apply ⟨_,h₁⟩)
    refine ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
    · apply (selected_mono s).lt_iff_lt.mp
      rw [hu,hv]
      exact pair_lt i
    · simp [hu,hv,pairId_pair]
    · simp [q,hu,pairId_pair]

private theorem swapSelected_sign (s : powersetCard (Fin (n*2)) k) :
    (swapSelected s).sign = (-1 : ℤˣ)^(completePairs s).card := by
  rw [sign_matrix]
  have hh (i j : Fin k) :
      i<j ∧ swapSelected s j < swapSelected s i ↔
        i<j ∧ pairId (selected s i).val = pairId (selected s j).val := by
    by_cases h : i < j
    · simp only [h, true_and]
      rw [← (selected_mono (swapped s)).lt_iff_lt, selected_swapSelected, selected_swapSelected]
      exact swapSlots_reverse_iff ((selected_mono s) h)
    · simp [h]
  simp_rw [hh]
  refine (Fintype.prod_prod_type (fun p : Fin k × Fin k =>
    if p.1<p.2 ∧ pairId (selected s p.1).val = pairId (selected s p.2).val then
      (-1 : ℤˣ) else 1)).symm.trans ?_
  rw [← Finset.prod_filter, Finset.prod_const, inversionPairs_card]

end PairFlip
end Subsets

section GeometricCoefficients

open Set Equiv Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

section Frame
variable {n : ℕ} (B : Basis (Fin n) ℂ E)

private theorem realFrame_apply (i : Fin n) (j : Bool) :
    realFrame B (pairIndex n (i,j)) = Complex.basisOneI (boolToFin j) • B i := by
  have h : finProdFinEquiv.symm (pairIndex n (i,j)) = (i,boolToFin j) :=
    finProdFinEquiv.symm_apply_apply (i,boolToFin j)
  rw [realFrame, Basis.reindex_apply, h, Basis.smulTower'_apply]

/-- Multiplication by i sends the left real frame vector to the right one. -/
theorem J_frame_left (i : Fin n) :
    Slots.J E (realFrame B (pairIndex n (i,false))) = realFrame B (pairIndex n (i,true)) := by
  rw [Slots.J_apply, realFrame_apply B i false, realFrame_apply B i true]
  simp

/-- Multiplication by i sends the right real frame vector to minus the left one. -/
theorem J_frame_right (i : Fin n) :
    Slots.J E (realFrame B (pairIndex n (i,true))) = (-1 : ℝ) • realFrame B (pairIndex n (i,false)) := by
  rw [Slots.J_apply, realFrame_apply B i false, realFrame_apply B i true]
  simp [smul_smul]

end Frame

/-- Read a subset of an ordered frame in increasing order. -/
def takeSorted {d k : ℕ} (s : powersetCard (Fin d) k) : Fin k → Fin d :=
  s.val.orderEmbOfFin s.property

/-- Read the complement of a subset in increasing order. -/
def takeComplement {d k l : ℕ} (h : k+l=d) (s : powersetCard (Fin d) k) :
    Fin l → Fin d :=
  s.valᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin,s.property, ← h]; omega)

/-- The signed top wedge evaluated by complementary ordered subsets. -/
theorem signed_wedge_formula {d k l : ℕ} (h : k+l=d) (a : Alt k E) (b : Alt l E)
    (v : Fin d → E) :
    (-1 : ℂ)^(k*(k-1)/2) * (cast (congrArg (fun j => Alt j E) h) (wedgeCovector a b)) v =
      ∑ s : powersetCard (Fin d) k,
        (-1 : ℂ)^(∑ j : Fin k, (takeSorted s j).val) *
          (a (v ∘ takeSorted s) * b (v ∘ takeComplement h s)) := by
  subst d
  change _ * wedgeCovector a b v = _
  rw [wedge_eval_by_subsets, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) (sortedShuffle_sign_degree s)
  change (-1 : ℂ)^(k*(k-1)/2) * ((sortedShuffle s).sign •
    (a (v ∘ takeSorted s) * b (v ∘ takeComplement rfl s))) = _
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hs
  simp only [Units.smul_def,zsmul_eq_mul]
  rw [← mul_assoc, mul_comm ((-1 : ℂ)^(k*(k-1)/2)), hs]
  rfl

variable {n k : ℕ} (B : Basis (Fin n) ℂ E)

/-- The ordered subtuple of a flat complex frame's underlying real frame. -/
def selectedCovTuple (s : powersetCard (Fin (n*2)) k) : Fin k → E :=
  (realFrame B) ∘ takeSorted s

private theorem J_slot (i : Fin (n*2)) :
    Slots.J E (realFrame B i) = (-1 : ℝ)^i.val • realFrame B (swapSlots n i) := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (pairIndex n).surjective i
  rw [swapSlots_pair,pairIndex_val]
  cases b
  · rw [J_frame_left]
    simp [pow_mul]
  · rw [J_frame_right]
    simp [pow_add,pow_mul]

/-- Coefficients under rotation by i, with the exact real shuffle signs. -/
theorem rotated_selected_coeff (a : Alt k E) (s : powersetCard (Fin (n*2)) k) :
    a (rotateSlots (selectedCovTuple B s) (Real.pi/2)) =
      (-1 : ℂ)^(∑ j : Fin k, (takeSorted s j).val) *
        ((-1 : ℂ)^(completePairs s).card * a (selectedCovTuple B (swapped s))) := by
  have hI : Complex.exp ((Real.pi/2 : ℝ) • Complex.I) = Complex.I := by
    simpa only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
      using Complex.exp_pi_div_two_mul_I
  have hv : rotateSlots (selectedCovTuple B s) (Real.pi/2) =
      fun j => (-1 : ℝ)^(takeSorted s j).val •
        (selectedCovTuple B (swapped s) ∘ swapSelected s) j := by
    funext j
    unfold rotateSlots selectedCovTuple
    simp only [hI, ← Slots.J_apply, Function.comp_apply, J_slot]
    congr 2
    exact (selected_swapSelected s j).symm
  rw [hv]
  change a.toAlternatingMap _ = _
  rw [a.toAlternatingMap.map_smul_univ, a.toAlternatingMap.map_perm, swapSelected_sign,
    Finset.prod_pow_eq_pow_sum]
  simp [Units.smul_def, zsmul_eq_mul, Complex.real_smul]



/-- Undoing the paired slot swap exchanges the two labels. -/
theorem swapSlots_symm_pair (i : Fin n) (j : Bool) :
    (swapSlots n).symm (pairIndex n (i,j)) = pairIndex n (i,!j) := by
  apply (swapSlots n).injective
  rw [Equiv.apply_symm_apply, swapSlots_pair, Bool.not_not]

end GeometricCoefficients
end
end TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
end

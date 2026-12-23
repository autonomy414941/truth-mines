module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteWeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matching intrinsic finite norm classes

Positive normalized orbit masses turn the injection obtained from
polynomial norm representatives into a bijection.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MulAction
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

section FiniteMasses

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A weight-preserving injection between two finite probability
spaces with positive target masses is already onto. -/
theorem surjective_of_injective_of_normalized_weight
    (f : A → B) (hf : Function.Injective f) (a : A → ℚ) (b : B → ℚ)
    (hb : ∀ y, 0 < b y) (hmatch : ∀ x, a x = b (f x))
    (htotal : ∑ x, a x = ∑ y, b y) : Function.Surjective f := by
  classical
  intro y
  by_contra! hy
  let s : Finset B := Finset.univ.map ⟨f, hf⟩
  have hy' : y ∉ s := by
    intro h
    obtain ⟨x, _, e⟩ := Finset.mem_map.mp h
    exact hy x e
  have hsum : ∑ z ∈ s, b z = ∑ z, b z := by
    calc
      ∑ z ∈ s, b z = ∑ x, b (f x) := Finset.sum_map _ _ _
      _ = ∑ x, a x := Finset.sum_congr rfl fun x _ ↦ (hmatch x).symm
      _ = _ := htotal
  have hs : s ⊆ Finset.univ.erase y := fun z hz ↦
    Finset.mem_erase.mpr ⟨fun e ↦ hy' (e ▸ hz), Finset.mem_univ z⟩
  have hle : ∑ z ∈ s, b z ≤ ∑ z ∈ Finset.univ.erase y, b z :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun z _ _ ↦ (hb z).le
  have hlt : ∑ z ∈ Finset.univ.erase y, b z < ∑ z, b z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    exact lt_add_of_pos_left _ (hb y)
  exact (lt_of_le_of_lt hle hlt).ne hsum

/-- Normalize the sizes of the fibres of any finite quotient. -/
theorem sum_normalized_fibre_weights [Nonempty A] (π : A → B) :
    ∑ y : B, (Nat.card {x : A // π x = y} : ℚ) / Nat.card A = 1 := by
  classical
  have hc : (∑ y : B, Nat.card {x : A // π x = y}) = Nat.card A := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv π)
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hc]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end FiniteMasses

section Matching

variable {G H : Type*} [Group G] [Group H]

/-- If the chosen norm preimage belongs to the center of the ambient
centralizer of the norm, then the two finite group stabilizers agree. -/
theorem twistedCentralizer_eq_fixedCentralizer_of_commuting_norm
    (F : MulAut G) (m : ℕ) (hF : F ^ m = 1) (x : fixedGroup (F ^ m)) (y : fixedGroup F)
    (hN : twistedNorm F m x = (y : G))
    (hc : ∀ u : G, Commute (y : G) u → Commute (x : G) u) :
    twistedCentralizer F m x = fixedCentralizer F y := by
  ext u
  change ((F ^ m) u = u ∧ (x : G) * F u * (x : G)⁻¹ = u) ↔
    (F u = u ∧ u ∈ Subgroup.centralizer ({(y : G)} : Set G))
  rw [Subgroup.mem_centralizer_iff]
  simp only [hF, MulAut.one_apply, true_and, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hu
    have ht : u⁻¹ * (x : G) * F u = (x : G) := by
      calc
        u⁻¹ * (x : G) * F u = u⁻¹ * ((x : G) * F u * (x : G)⁻¹) * x := by group
        _ = x := by rw [hu, inv_mul_cancel, one_mul]
    have hn := congrArg (twistedNorm F m) ht
    have hperiod : (F ^ m) u = u := by rw [hF, MulAut.one_apply]
    rw [orderedNorm_twisted_conjugate, hperiod, hN] at hn
    have hnu : Commute (y : G) u := by
      change (y : G) * u = u * (y : G)
      calc
        (y : G) * u = u * (u⁻¹ * (y : G) * u) := by group
        _ = _ := by rw [hn]
    have hfoo := mul_inv_eq_iff_eq_mul.mp hu
    exact ⟨mul_left_cancel (hfoo.trans (hc u hnu).eq.symm), hnu.eq⟩
  · rintro ⟨hu, hy⟩
    rw [hu, (hc u hy).eq]
    group

private theorem twistedCentralizer_of_period (F : MulAut G) (m : ℕ) (hF : F ^ m = 1)
    (x : fixedGroup (F ^ m)) :
    twistedCentralizer F m x = fixedGroup (MulAut.conj (x : G) * F) := by
  ext z
  change ((F ^ m) z = z ∧ _) ↔ _
  simp only [hF, MulAut.one_apply, true_and]
  rfl

private theorem twistedCentralizerRelatedEquiv (F : MulAut G) (m : ℕ) (hF : F ^ m = 1)
    {x y : fixedGroup (F ^ m)} (h : TwistedRelated F m x y) :
    Nonempty (twistedCentralizer F m x ≃* twistedCentralizer F m y) := by
  obtain ⟨a, ha⟩ := h
  let e := MulAut.conj ((a : G)⁻¹)
  have hiff (z : G) : z ∈ twistedCentralizer F m x ↔ e z ∈ twistedCentralizer F m y := by
    rw [twistedCentralizer_of_period F m hF, twistedCentralizer_of_period F m hF]
    change (x : G) * F z * (x : G)⁻¹ = z ↔ (y : G) * F (e z) * (y : G)⁻¹ = e z
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    have hk₁ : (y : G) * F (e z) = (a : G)⁻¹ * ((x : G) * F z) * F (a : G) := by
      rw [← ha]
      dsimp [e]
      simp only [map_mul, map_inv, inv_inv]
      group
    have hk₂ : e z * (y : G) = (a : G)⁻¹ * (z * (x : G)) * F (a : G) := by
      rw [← ha]
      dsimp [e]
      simp only [inv_inv]
      group
    rw [hk₁, hk₂, mul_right_cancel_iff, mul_left_cancel_iff]
  have hmap : (twistedCentralizer F m x).map e.toMonoidHom = twistedCentralizer F m y := by
    ext z
    rw [Subgroup.mem_map_equiv, hiff, MulEquiv.apply_symm_apply]
  exact ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)⟩

private theorem norm_isConj_of_related (F : MulAut G) (d : ℕ)
    {x y : fixedGroup (F ^ d)} (hxy : TwistedRelated F d x y) :
    IsConj (twistedNorm F d (x : G)) (twistedNorm F d (y : G)) := by
  obtain ⟨a, ha⟩ := hxy
  apply isConj_iff.mpr
  refine ⟨(a : G)⁻¹, ?_⟩
  have hap : (F ^ d) (a : G) = a := a.property
  rw [← ha, orderedNorm_twisted_conjugate, hap, inv_inv]

private def fixedCentralizerBaseEquiv (F : MulAut G) (i : H →* G)
    (hi : Function.Injective i) (hfix : ∀ z : G, F z = z ↔ ∃ a : H, i a = z) (a : H) :
    Subgroup.centralizer ({a} : Set H) ≃*
      fixedCentralizer F ⟨i a, (hfix (i a)).mpr ⟨a, rfl⟩⟩ := by
  let A := Subgroup.centralizer ({a} : Set H)
  let a' : fixedGroup F := ⟨i a, (hfix (i a)).mpr ⟨a, rfl⟩⟩
  let B := fixedCentralizer F a'
  have hA (z : H) : z ∈ A ↔ a * z = z * a := by
    rw [Subgroup.mem_centralizer_iff]
    simp
  have hB (z : G) : z ∈ B ↔ F z = z ∧ i a * z = z * i a := by
    change (F z = z ∧ z ∈ Subgroup.centralizer ({i a} : Set G)) ↔ _
    simp [Subgroup.mem_centralizer_iff]
  let f : A →* B := (i.comp A.subtype).codRestrict B fun z =>
    (hB (i z.val)).mpr ⟨(hfix _).mpr ⟨z, rfl⟩, by
       rw [← map_mul, ← map_mul, (hA _).mp z.property]⟩
  apply MulEquiv.ofBijective f
  refine ⟨fun x y he => Subtype.ext (hi (congrArg Subtype.val he)), ?_⟩
  intro z
  obtain ⟨hz, hzcomm⟩ := (hB z.val).mp z.property
  obtain ⟨b, hb⟩ := (hfix z.val).mp hz
  refine ⟨⟨b,(hA _).mpr (hi ?_)⟩, Subtype.ext hb⟩
  simpa only [map_mul, hb] using hzcomm

/-- If every base element has a central norm preimage, and ordinary
conjugacy descends, the intrinsic norm gives a bijection and identifies
stabilizers and class masses. -/
theorem intrinsicCyclicNormClasses [Finite G] [Finite H] (F : MulAut G) (d : ℕ)
    (hF : F ^ d = 1) (i : H →* G) (hi : Function.Injective i)
    (hfix : ∀ z : G, F z = z ↔ ∃ a : H, i a = z)
    (hdesc : ∀ a b : H, IsConj (i a) (i b) → IsConj a b)
    (hroot : ∀ a : H, ∃ x : G, twistedNorm F d x = i a ∧
      ∀ g : G, Commute (i a) g → Commute x g) :
    ∃ e : Quotient (twistedSetoid F d) ≃ ConjClasses H,
      (∀ (X : fixedGroup (F ^ d)) (Y : H),
        e (Quotient.mk _ X) = ConjClasses.mk Y ↔ IsConj (twistedNorm F d X) (i Y)) ∧
      ∀ X : fixedGroup (F ^ d), ∃ Y : H,
        e (Quotient.mk _ X) = ConjClasses.mk Y ∧
        Nonempty (twistedCentralizer F d X ≃* Subgroup.centralizer ({Y} : Set H)) ∧
        (Nat.card {Z // (twistedSetoid F d).r X Z} : ℚ) / Nat.card G =
          (Nat.card (ConjClasses.mk Y).carrier : ℚ) / Nat.card H := by
  classical
  let U := fixedGroup (F ^ d)
  let T := Quotient (twistedSetoid F d)
  let : Fintype T := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite _
  let : Fintype H := Fintype.ofFinite _
  let : Finite (ConjClasses H) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  let : Fintype (ConjClasses H) := Fintype.ofFinite _
  let asU (x : G) : U := ⟨x, by change (F ^ d) x = x; simp [hF]⟩
  have hasU (x : U) : asU x.val = x := Subtype.ext rfl
  let π₀ : U → T := Quotient.mk _
  let π (x : G) : T := π₀ (asU x)
  have hπ : Function.Surjective π := by
    intro q
    refine Quotient.inductionOn q ?_
    exact fun x => ⟨x.val, congrArg π₀ (hasU x)⟩
  choose rep hrep using fun c : ConjClasses H => c.exists_rep
  choose lift hlift hcomm using hroot
  let P (c : ConjClasses H) : T := π (lift (rep c))
  have hP : Function.Injective P := by
    intro c c' h
    have hrel : TwistedRelated F d (asU (lift (rep c))) (asU (lift (rep c'))) :=
      Quotient.exact h
    have hh := norm_isConj_of_related F d hrel
    change IsConj (twistedNorm F d (lift (rep c))) (twistedNorm F d (lift (rep c'))) at hh
    rw [hlift, hlift] at hh
    rw [← hrep c, ← hrep c']
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (hdesc _ _ hh)
  let stab (a : H) : twistedCentralizer F d (asU (lift a)) ≃* Subgroup.centralizer ({a} : Set H) :=
    (MulEquiv.subgroupCongr (twistedCentralizer_eq_fixedCentralizer_of_commuting_norm F d hF
      (asU (lift a)) ⟨i a, (hfix _).mpr ⟨a,rfl⟩⟩ (hlift a) (hcomm a))).trans
      (fixedCentralizerBaseEquiv F i hi hfix a).symm
  have horbit (x z : G) : π z = π x ↔ z ∈ frobOrbit F x := by
    rw [eq_comm]
    constructor
    · intro he
      obtain ⟨a, ha⟩ := (Quotient.exact he : TwistedRelated F d (asU x) (asU z))
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact Quotient.sound (show TwistedRelated F d (asU x) (asU z) from ⟨asU a, ha⟩)
  let aMass (c : ConjClasses H) := (Nat.card {y : H // ConjClasses.mk y = c} : ℚ) / Nat.card H
  let bMass (c : T) := (Nat.card {x : G // π x = c} : ℚ) / Nat.card G
  have haMass (c : ConjClasses H) : aMass c = (Nat.card c.carrier : ℚ) / Nat.card H := by
    change (Nat.card {y : H // ConjClasses.mk y = c} : ℚ) / Nat.card H = _
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y => (ConjClasses.mem_carrier_iff_mk_eq).symm))]
  have hbMass (x : G) : bMass (π x) = (Nat.card (frobOrbit F x) : ℚ) / Nat.card G := by
    change (Nat.card {z : G // π z = π x} : ℚ) / Nat.card G = _
    rw [Nat.card_congr (Equiv.subtypeEquivRight (horbit x))]
  have hpos (q : T) : 0 < bMass q := by
    obtain ⟨x, hx⟩ := hπ q
    let : Nonempty {z : G // π z = q} := ⟨⟨x, hx⟩⟩
    exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  have hmatch (c : ConjClasses H) : aMass c = bMass (P c) := by
    rw [haMass, show P c = π (lift (rep c)) from rfl, hbMass]
    conv_lhs => rw [← hrep c]
    let e := (MulEquiv.subgroupCongr (twistedCentralizer_of_period F d hF (asU (lift (rep c))))).symm
      |>.trans (stab (rep c))
    exact (normalized_frobOrbit_of_centralizerEquiv F (lift (rep c)) (rep c) e).symm
  have hMass : ∑ c, aMass c = ∑ q, bMass q :=
    (sum_normalized_fibre_weights ConjClasses.mk).trans (sum_normalized_fibre_weights π).symm
  let ep := Equiv.ofBijective P ⟨hP,
    surjective_of_injective_of_normalized_weight P hP aMass bMass hpos hmatch hMass⟩
  let e := ep.symm
  have heL (X : U) : P (e (π₀ X)) = π₀ X := ep.apply_symm_apply _
  have hrelated (X : U) :
      TwistedRelated F d (asU (lift (rep (e (π₀ X))))) X := Quotient.exact (heL X)
  have hconj (X : U) : IsConj (twistedNorm F d X) (i (rep (e (π₀ X)))) := by
    have hh := (norm_isConj_of_related F d (hrelated X)).symm
    change IsConj _ (twistedNorm F d (lift (rep (e (π₀ X))))) at hh
    rwa [hlift] at hh
  refine ⟨e, ?_, ?_⟩
  · intro X Y
    change e (π₀ X) = ConjClasses.mk Y ↔ _
    rw [← hrep (e (π₀ X)), ConjClasses.mk_eq_mk_iff_isConj]
    exact ⟨fun hh => (hconj X).trans (i.map_isConj hh),
      fun hh => hdesc _ _ ((hconj X).symm.trans hh)⟩
  · intro X
    let c := e (π₀ X)
    refine ⟨rep c, (hrep c).symm, ?_, ?_⟩
    · obtain ⟨es⟩ := twistedCentralizerRelatedEquiv F d hF (hrelated X)
      exact ⟨es.symm.trans (stab (rep c))⟩
    · have hWeight := hmatch c
      have hcmp : Nat.card {Z // (twistedSetoid F d).r X Z} = Nat.card {z : G // π z = π₀ X} := by
        exact Nat.card_congr
          { toFun := fun Z => ⟨Z.val.val, by
              change π₀ (asU Z.val.val) = π₀ X
              rw [hasU]
              exact (Quotient.sound Z.property).symm⟩
            invFun := fun Z => ⟨asU Z.val, Quotient.exact Z.property.symm⟩
            left_inv := fun Z => Subtype.ext (hasU Z.val)
            right_inv := fun _ => rfl }
      rw [hcmp]
      change bMass (π₀ X) = _
      rw [← heL X, ← hWeight, haMass, hrep c]

end Matching

section Natural

variable {G G' H H' : Type*} [Group G] [Group G'] [Group H] [Group H']

/-- An intertwining group map reduces the actual Frobenius-fixed subgroup. -/
def twistedFixedMap (F : MulAut G) (F' : MulAut G') (r : G →* G')
    (hr : ∀ x, r (F x) = F' (r x)) (d : ℕ)
    (x : fixedGroup (F ^ d)) : fixedGroup (F' ^ d) :=
  ⟨r x, (mulAut_pow_map_intertwining F F' r hr d (x : G)).symm.trans (congrArg r x.property)⟩

/-- The corresponding map on twisted conjugacy quotients. -/
def twistedClassMap (F : MulAut G) (F' : MulAut G') (r : G →* G')
    (hr : ∀ x, r (F x) = F' (r x)) (d : ℕ) :
    Quotient (twistedSetoid F d) → Quotient (twistedSetoid F' d) :=
  Quotient.map (twistedFixedMap F F' r hr d) fun x y h => by
    obtain ⟨a, ha⟩ := h
    refine ⟨twistedFixedMap F F' r hr d a, ?_⟩
    change (r (a : G))⁻¹ * r (x : G) * F' (r a) = r y
    simpa only [map_mul, map_inv, hr] using congrArg r ha

/-- If both norm maps have the intrinsic ordinary-conjugacy
characterization, they necessarily commute with any compatible
scalar reduction. -/
theorem normClassMap_natural
    (F : MulAut G) (F' : MulAut G') (r : G →* G') (s : H →* H')
    (hr : ∀ x, r (F x) = F' (r x)) (d : ℕ)
    (i : H →* G) (i' : H' →* G') (hs : ∀ y, r (i y) = i' (s y))
    (e : Quotient (twistedSetoid F d) → ConjClasses H)
    (e' : Quotient (twistedSetoid F' d) → ConjClasses H')
    (he : ∀ (x : fixedGroup (F ^ d)) (y : H),
      e (Quotient.mk _ x) = ConjClasses.mk y ↔ IsConj (twistedNorm F d x) (i y))
    (he' : ∀ (x : fixedGroup (F' ^ d)) (y : H'),
      e' (Quotient.mk _ x) = ConjClasses.mk y ↔ IsConj (twistedNorm F' d x) (i' y))
    (x : Quotient (twistedSetoid F d)) :
    e' (twistedClassMap F F' r hr d x) = ConjClasses.map s (e x) := by
  refine Quotient.inductionOn x ?_
  intro X
  obtain ⟨y, hy⟩ := (e (Quotient.mk _ X)).exists_rep
  rw [← hy]
  change e' (Quotient.mk _ (twistedFixedMap F F' r hr d X)) = ConjClasses.mk (s y)
  apply (he' _ _).mpr
  change IsConj (twistedNorm F' d (r (X : G))) (i' (s y))
  rw [← hs, ← twistedNorm_map_intertwining r F F' hr]
  exact r.map_isConj ((he X y).mp hy.symm)

end Natural

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

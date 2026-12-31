/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.PrimeIdeal
import Mathlib.Order.PrimeSeparator

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Order.PriestleyStoneDuality

/-!
# Prime Pairs, `Bool`-Valued Lattice Homomorphisms, and Separation Corollaries

This module bridges Mathlib's `Order.Ideal.PrimePair` and `Mathlib.Order.PrimeSeparator`
(`DistribLattice.prime_ideal_of_disjoint_filter_ideal`) to `BoundedLatticeHom L Bool` for
Priestley and Stone duality (M. H. Stone, 1936; G. Birkhoff, 1937; Davey & Priestley,
*Introduction to Lattices and Order*, 2nd ed., Ch. 10; Johnstone, *Stone Spaces*, Ch. I §2.3):

- `primePairEquivBoolHom`: canonical bijection between `Order.Ideal.PrimePair L` and
  `BoundedLatticeHom L Bool` for any bounded lattice `L`, together with `primeIdealEquivBoolHom`
  and `primeFilterEquivBoolHom`.
- `exists_primePair_of_disjoint`: `Order.Ideal.PrimePair` packaging of Mathlib's
  `DistribLattice.prime_ideal_of_disjoint_filter_ideal`.
- `exists_boolHom_of_disjoint`, `exists_primePair_of_not_le`, `exists_boolHom_of_not_le`, and
  `exists_boolHom_ne_of_ne`: `BoundedLatticeHom L Bool` separation corollaries used to construct
  the Priestley and Stone spectra.
-/

universe u

section PrimePairBoolHom

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- The bounded lattice homomorphism `L → Bool` associated with a prime ideal/filter pair `P`,
mapping `a` to `true` iff `a ∈ P.F`. -/
noncomputable def primePairToBoolHom (P : Order.Ideal.PrimePair L) : BoundedLatticeHom L Bool where
  toFun a := open Classical in if a ∈ P.F then true else false
  map_sup' a b := by
    by_cases ha : a ∈ P.F
    · have hab : a ⊔ b ∈ P.F := Order.PFilter.mem_of_le le_sup_left ha
      simp [ha, hab]
    · by_cases hb : b ∈ P.F
      · have hab : a ⊔ b ∈ P.F := Order.PFilter.mem_of_le le_sup_right hb
        simp [ha, hb, hab]
      · have haI : a ∈ P.I := by
          rw [← SetLike.mem_coe, ← P.compl_F_eq_I]
          exact ha
        have hbI : b ∈ P.I := by
          rw [← SetLike.mem_coe, ← P.compl_F_eq_I]
          exact hb
        have habI : a ⊔ b ∈ P.I := Order.Ideal.sup_mem haI hbI
        have hab : a ⊔ b ∉ P.F := Set.disjoint_left.mp P.disjoint habI
        simp [ha, hb, hab]
  map_inf' a b := by
    by_cases ha : a ∈ P.F
    · by_cases hb : b ∈ P.F
      · have hab : a ⊓ b ∈ P.F := Order.PFilter.inf_mem ha hb
        simp [ha, hb, hab]
      · have hab : a ⊓ b ∉ P.F := fun h => hb (Order.PFilter.mem_of_le inf_le_right h)
        simp [ha, hb, hab]
    · have hab : a ⊓ b ∉ P.F := fun h => ha (Order.PFilter.mem_of_le inf_le_left h)
      simp [ha, hab]
  map_top' := by
    obtain ⟨w, hw⟩ := P.F.nonempty
    have htop : (⊤ : L) ∈ P.F := Order.PFilter.mem_of_le le_top hw
    simp [htop]
  map_bot' := by
    obtain ⟨w, hw⟩ := P.I.nonempty
    have hbotI : (⊥ : L) ∈ P.I := Order.Ideal.lower P.I bot_le hw
    have hbotF : (⊥ : L) ∉ P.F := Set.disjoint_left.mp P.disjoint hbotI
    simp [hbotF]

@[simp]
theorem primePairToBoolHom_eq_true_iff (P : Order.Ideal.PrimePair L) (a : L) :
    primePairToBoolHom P a = true ↔ a ∈ P.F := by
  classical
  change (if a ∈ P.F then true else false) = true ↔ a ∈ P.F
  by_cases h : a ∈ P.F <;> simp [h]

@[simp]
theorem primePairToBoolHom_eq_false_iff (P : Order.Ideal.PrimePair L) (a : L) :
    primePairToBoolHom P a = false ↔ a ∈ P.I := by
  rw [← Bool.not_eq_true, primePairToBoolHom_eq_true_iff]
  have h : (a ∉ (P.F : Set L)) ↔ a ∈ (P.I : Set L) := by
    rw [← P.compl_F_eq_I]
    rfl
  exact h

/-- The kernel ideal `{a | f a = false}` of a bounded lattice homomorphism `f : L → Bool`. -/
def boolHomIdeal (f : BoundedLatticeHom L Bool) : Order.Ideal L where
  carrier := {a | f a = false}
  lower' := fun {a b} hba ha => by
    have hle : f b ≤ f a := OrderHomClass.monotone f hba
    change f a = false at ha
    change f b = false
    rw [ha] at hle
    exact le_bot_iff.mp hle
  nonempty' := ⟨⊥, map_bot f⟩
  directed' := fun a ha b hb =>
    ⟨a ⊔ b, by
      change f (a ⊔ b) = false
      rw [map_sup, ha, hb]
      rfl, le_sup_left, le_sup_right⟩

/-- The support filter `{a | f a = true}` of a bounded lattice homomorphism `f : L → Bool`. -/
def boolHomPFilter (f : BoundedLatticeHom L Bool) : Order.PFilter L :=
  (Order.IsPFilter.of_def
    (F := {a | f a = true})
    ⟨⊤, map_top f⟩
    (fun a ha b hb => ⟨a ⊓ b, by
      change f (a ⊓ b) = true
      rw [map_inf, ha, hb]
      rfl, inf_le_left, inf_le_right⟩)
    (fun {a b} hab ha => by
      have hle : f a ≤ f b := OrderHomClass.monotone f hab
      change f a = true at ha
      change f b = true
      rw [ha] at hle
      exact top_le_iff.mp hle)).toPFilter

@[simp]
theorem mem_boolHomIdeal (f : BoundedLatticeHom L Bool) (a : L) :
    a ∈ boolHomIdeal f ↔ f a = false :=
  Iff.rfl

@[simp]
theorem mem_boolHomPFilter (f : BoundedLatticeHom L Bool) (a : L) :
    a ∈ boolHomPFilter f ↔ f a = true :=
  Iff.rfl

/-- The prime ideal/filter pair `(f⁻¹(false), f⁻¹(true))` associated with
`f : BoundedLatticeHom L Bool`. -/
def boolHomToPrimePair (f : BoundedLatticeHom L Bool) : Order.Ideal.PrimePair L where
  I := boolHomIdeal f
  F := boolHomPFilter f
  isCompl_I_F := by
    constructor
    · rw [Set.disjoint_left]
      intro a ha hf
      rw [SetLike.mem_coe, mem_boolHomIdeal] at ha
      rw [SetLike.mem_coe, mem_boolHomPFilter] at hf
      rw [ha] at hf
      exact Bool.false_ne_true hf
    · rw [codisjoint_iff]
      ext a
      simp only [Set.sup_eq_union, Set.mem_union, SetLike.mem_coe, mem_boolHomIdeal,
        mem_boolHomPFilter, Set.top_eq_univ, Set.mem_univ, iff_true]
      cases f a <;> simp

theorem boolHomIdeal_isPrime (f : BoundedLatticeHom L Bool) :
    Order.Ideal.IsPrime (boolHomIdeal f) :=
  (boolHomToPrimePair f).I_isPrime

theorem boolHomPFilter_isPrime (f : BoundedLatticeHom L Bool) :
    Order.PFilter.IsPrime (boolHomPFilter f) :=
  (boolHomToPrimePair f).F_isPrime

/-- Canonical equivalence between prime ideal/filter pairs of `L` and bounded lattice
homomorphisms `L → Bool`. -/
noncomputable def primePairEquivBoolHom :
    Order.Ideal.PrimePair L ≃ BoundedLatticeHom L Bool where
  toFun := primePairToBoolHom
  invFun := boolHomToPrimePair
  left_inv P := by
    cases P with
    | mk I F h =>
      have hI : boolHomIdeal (primePairToBoolHom ⟨I, F, h⟩) = I := by
        ext a
        exact primePairToBoolHom_eq_false_iff ⟨I, F, h⟩ a
      have hF : boolHomPFilter (primePairToBoolHom ⟨I, F, h⟩) = F := by
        ext a
        exact primePairToBoolHom_eq_true_iff ⟨I, F, h⟩ a
      change Order.Ideal.PrimePair.mk (boolHomIdeal _) (boolHomPFilter _) _ = ⟨I, F, h⟩
      congr 1
  right_inv f := by
    ext a
    cases h : f a
    · exact (primePairToBoolHom_eq_false_iff (boolHomToPrimePair f) a).mpr h
    · exact (primePairToBoolHom_eq_true_iff (boolHomToPrimePair f) a).mpr h

/-- Canonical equivalence between prime ideals of `L` and bounded lattice homomorphisms
`L → Bool`. -/
noncomputable def primeIdealEquivBoolHom :
    {I : Order.Ideal L // Order.Ideal.IsPrime I} ≃ BoundedLatticeHom L Bool where
  toFun I := primePairToBoolHom I.2.toPrimePair
  invFun f := ⟨boolHomIdeal f, boolHomIdeal_isPrime f⟩
  left_inv I := by
    ext a
    exact primePairToBoolHom_eq_false_iff I.2.toPrimePair a
  right_inv f := by
    ext a
    cases h : f a
    · exact (primePairToBoolHom_eq_false_iff (boolHomIdeal_isPrime f).toPrimePair a).mpr h
    · exact (primePairToBoolHom_eq_true_iff (boolHomIdeal_isPrime f).toPrimePair a).mpr
        (by
          change a ∉ (boolHomIdeal f : Set L)
          simp [h])

/-- Canonical equivalence between prime filters of `L` and bounded lattice homomorphisms
`L → Bool`. -/
noncomputable def primeFilterEquivBoolHom :
    {F : Order.PFilter L // Order.PFilter.IsPrime F} ≃ BoundedLatticeHom L Bool where
  toFun F := primePairToBoolHom F.2.toPrimePair
  invFun f := ⟨boolHomPFilter f, boolHomPFilter_isPrime f⟩
  left_inv F := by
    ext a
    exact primePairToBoolHom_eq_true_iff F.2.toPrimePair a
  right_inv f := by
    ext a
    cases h : f a
    · exact (primePairToBoolHom_eq_false_iff (boolHomPFilter_isPrime f).toPrimePair a).mpr
        (by
          change a ∉ (boolHomPFilter f : Set L)
          simp [h])
    · exact (primePairToBoolHom_eq_true_iff (boolHomPFilter_isPrime f).toPrimePair a).mpr h

end PrimePairBoolHom

section PrimeIdealTheorem

/-- **Birkhoff–Stone Prime Ideal Theorem** (`Order.Ideal.PrimePair` form), derived directly from
Mathlib's `DistribLattice.prime_ideal_of_disjoint_filter_ideal`: in any distributive lattice `L`,
disjoint `I : Order.Ideal L` and `F : Order.PFilter L` extend to a prime ideal/filter pair `P`
with `I ≤ P.I` and `F ≤ P.F`. -/
theorem exists_primePair_of_disjoint {L : Type u} [DistribLattice L]
    (I : Order.Ideal L) (F : Order.PFilter L) (hdisj : Disjoint (I : Set L) (F : Set L)) :
    ∃ P : Order.Ideal.PrimePair L, I ≤ P.I ∧ F ≤ P.F := by
  obtain ⟨J, hJp, hIJ, hJF⟩ :=
    DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj.symm
  refine ⟨hJp.toPrimePair, hIJ, fun x hxF => ?_⟩
  change x ∈ (J : Set L)ᶜ
  exact Set.disjoint_left.mp hJF hxF

/-- Separation of disjoint ideals and filters in a bounded distributive lattice by a bounded
lattice homomorphism into `Bool`. -/
theorem exists_boolHom_of_disjoint {L : Type u} [DistribLattice L] [BoundedOrder L]
    (I : Order.Ideal L) (F : Order.PFilter L) (hdisj : Disjoint (I : Set L) (F : Set L)) :
    ∃ f : BoundedLatticeHom L Bool, (∀ a ∈ I, f a = false) ∧ (∀ b ∈ F, f b = true) := by
  obtain ⟨P, hIP, hFP⟩ := exists_primePair_of_disjoint I F hdisj
  refine ⟨primePairToBoolHom P, fun a ha => ?_, fun b hb => ?_⟩
  · exact (primePairToBoolHom_eq_false_iff P a).mpr (hIP ha)
  · exact (primePairToBoolHom_eq_true_iff P b).mpr (hFP hb)

/-- Element separation by prime ideal/filter pairs in a distributive lattice: if `¬ a ≤ b`, there
exists a prime pair `P` with `a ∈ P.F` and `b ∈ P.I`. -/
theorem exists_primePair_of_not_le {L : Type u} [DistribLattice L] {a b : L} (h : ¬ a ≤ b) :
    ∃ P : Order.Ideal.PrimePair L, a ∈ P.F ∧ b ∈ P.I := by
  have hdisj : Disjoint (Order.Ideal.principal b : Set L) (Order.PFilter.principal a : Set L) := by
    rw [Set.disjoint_left]
    intro x hxb hax
    exact h ((Order.PFilter.mem_principal.mp hax).trans (Order.Ideal.mem_principal.mp hxb))
  obtain ⟨P, hIP, hFP⟩ := exists_primePair_of_disjoint
    (Order.Ideal.principal b) (Order.PFilter.principal a) hdisj
  exact ⟨P, hFP (Order.PFilter.mem_principal.mpr le_rfl),
    hIP (Order.Ideal.mem_principal.mpr le_rfl)⟩

/-- Element separation by `Bool`-valued homomorphisms in a bounded distributive lattice: if
`¬ a ≤ b`, there exists `f : BoundedLatticeHom L Bool` with `f a = true` and `f b = false`. -/
theorem exists_boolHom_of_not_le {L : Type u} [DistribLattice L] [BoundedOrder L] {a b : L}
    (h : ¬ a ≤ b) :
    ∃ f : BoundedLatticeHom L Bool, f a = true ∧ f b = false := by
  obtain ⟨P, ha, hb⟩ := exists_primePair_of_not_le h
  exact ⟨primePairToBoolHom P,
    (primePairToBoolHom_eq_true_iff P a).mpr ha,
    (primePairToBoolHom_eq_false_iff P b).mpr hb⟩

/-- Distinct elements of a bounded distributive lattice are separated by a bounded lattice
homomorphism into `Bool`. -/
theorem exists_boolHom_ne_of_ne {L : Type u} [DistribLattice L] [BoundedOrder L] {a b : L}
    (h : a ≠ b) :
    ∃ f : BoundedLatticeHom L Bool, f a ≠ f b := by
  rcases h.not_le_or_not_ge with hab | hba
  · obtain ⟨f, ha, hb⟩ := exists_boolHom_of_not_le hab
    exact ⟨f, by rw [ha, hb]; decide⟩
  · obtain ⟨f, hb, ha⟩ := exists_boolHom_of_not_le hba
    exact ⟨f, by rw [ha, hb]; decide⟩

end PrimeIdealTheorem

end TruthMines.Core.Order.PriestleyStoneDuality

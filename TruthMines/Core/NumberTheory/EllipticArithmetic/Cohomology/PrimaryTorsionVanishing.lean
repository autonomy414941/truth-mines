/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Representation

/-!
# Reduction to prime-torsion coefficients

Vanishing in a positive degree for all discrete modules killed by a prime
extends to modules with elementwise primary torsion, by multiplication
exact sequences and compactness of continuous homogeneous cochains.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
variable (p : ℕ)

private abbrev pMultiplyRange (A : Rep.{0,0,0} ℤ G) :=
  (repMultiplication A p).hom.range

private abbrev pMultiplyImage (A : Rep.{0,0,0} ℤ G) :=
  A.subrepresentation (pMultiplyRange p A).toSubmodule
    (fun g a ha => (pMultiplyRange p A).apply_mem_toSubmodule g ha)

private def pMultiplyImageMap (A : Rep.{0,0,0} ℤ G) : A ⟶ pMultiplyImage p A := by
  letI : Module ℤ (pMultiplyImage p A : Type) := (pMultiplyImage p A).hV2
  let f := (repMultiplication A p).hom
  refine Rep.ofHom {
    toLinearMap := {
      toFun := fun a => ⟨f a,⟨a,rfl⟩⟩
      map_add' := by intro a b; apply Subtype.ext; exact map_add f _ _
      map_smul' := by intro r a; apply Subtype.ext; exact f.toLinearMap.map_smul _ _ }
    isIntertwining' := fun g => by
      ext a
      change p • (A.ρ g a) = A.ρ g (p • a)
      exact (map_nsmul _ _ _).symm }

private def pMultiplyImageSequence (A : Rep.{0,0,0} ℤ G) : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (repTorsionInclusion A p) (pMultiplyImageMap p A) (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    apply Subtype.ext
    change p • a.val = 0
    exact a.prop)

private theorem pMultiplyImageSequence_shortExact (A : Rep.{0,0,0} ℤ G) :
    (pMultiplyImageSequence p A).ShortExact := by
  let S := pMultiplyImageSequence p A
  refine ShortComplex.ShortExact.mk' ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    intro a
    change (⟨p • a, _⟩ : pMultiplyImage p A) = 0 ↔ ∃ b : repTorsion A p, b.val = a
    constructor
    · intro h
      exact ⟨⟨a,congrArg Subtype.val h⟩,rfl⟩
    · rintro ⟨b,rfl⟩
      exact Subtype.ext b.prop
  · exact (Rep.mono_iff_injective _).2 Subtype.val_injective
  · exact (Rep.epi_iff_surjective _).2 fun b => by
      obtain ⟨a,ha⟩ := b.prop
      exact ⟨a,Subtype.ext ha⟩

private theorem pMultiplyImage_orbit (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (a : pMultiplyImage p A) :
    IsLocallyConstant (fun g : G => (pMultiplyImage p A).ρ g a) :=
  IsLocallyConstant.desc _ Subtype.val (hA a.val) Subtype.val_injective

variable (n : ℕ)
variable (hvanish : ∀ (A : Rep.{0,0,0} ℤ G),
    (∀ a : A, p • a = 0) →
    (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)))

include hvanish in
/-- Vanishing in the fixed positive degree extends to all coefficients
killed by a power of p. -/
theorem boundedPrimaryCohomology_succ_subsingleton (r : ℕ)
    (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, (p^r) • a = 0) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  induction r generalizing A with
  | zero =>
    apply hvanish A _ hA
    intro a
    have h : a = 0 := by simpa using ht a
    rw [h,nsmul_zero]
  | succ r ih =>
    let S := pMultiplyImageSequence p A
    let hS := pMultiplyImageSequence_shortExact p A
    have h₁ : Subsingleton (continuousCohomology (n+1) (discreteTopRep (repTorsion A p))) :=
      hvanish (repTorsion A p)
        (fun a => Subtype.ext a.prop) (repTorsion_locallyConstant A p hA)
    have h₃ : Subsingleton (continuousCohomology (n+1) (discreteTopRep (pMultiplyImage p A))) := by
      apply ih _ (pMultiplyImage_orbit p A hA)
      intro b
      obtain ⟨a,ha⟩ := b.prop
      apply Subtype.ext
      change (p^r) • b.val = 0
      change p • a = b.val at ha
      rw [← ha,← mul_nsmul,← pow_succ']
      exact ht a
    have he := (nativeContinuousLongExact hS hA (n+1)).1
    have hz (x : continuousCohomology (n+1) (discreteTopRep A)) : x = 0 := by
      have hx : nativeDiscreteCohomologyMap S.g (n+1) x = 0 := h₃.elim _ _
      obtain ⟨y,hy⟩ := (he x).1 hx
      have hy0 : y = 0 := h₁.elim _ _
      rw [hy0,map_zero] at hy
      exact hy.symm
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem commonPrimaryExponent {V : Type} [AddCommGroup V]
    (s : Finset V) (ht : ∀ a ∈ s, ∃ r : ℕ, (p^r) • a = 0) :
    ∃ r : ℕ, ∀ a ∈ s, (p^r) • a = 0 := by
  classical
  have hmono {a : V} {r s : ℕ} (h : r ≤ s) (hz : (p^r) • a = 0) :
      (p^s) • a = 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_nsmul,hz,nsmul_zero]
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨r,hr⟩ := ht a (Finset.mem_insert_self _ _)
    obtain ⟨t,ht'⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    refine ⟨max r t,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmono (le_max_left _ _) hr
    · exact hmono (le_max_right _ _) (ht' _ hx)

private theorem tupleBoundary_of_annihilator (m : ℕ)
    (A : Rep.{0,0,0} ℤ G)
    (hB : Subsingleton (continuousCohomology (n+1) (discreteTopRep (repTorsion A m))))
    (c : equivariantTupleSubmodule A G (n+1))
    (hc : (equivariantTupleComplex A G).d (n+1) (n+2) c = 0)
    (ht : ∀ v, m • c.val v = 0) :
    ∃ b, (equivariantTupleComplex A G).d (n) (n+1) b = c := by
  let B := repTorsion A m
  let ι := repTorsionInclusion A m
  let cbar : (Fin (n+2) → G) → B := fun v =>
    ⟨c.val v,ht v⟩
  let c' : equivariantTupleSubmodule B G (n+1) :=
    ⟨cbar,IsLocallyConstant.desc _ Subtype.val c.prop.1 Subtype.val_injective,
      fun g v => Subtype.ext (c.prop.2 g v)⟩
  let C := equivariantTupleComplex B G
  have hc' : C.d (n+1) (n+2) c' = 0 := by
    apply Subtype.ext
    funext v
    apply Subtype.ext
    have hz := congrArg (fun z : equivariantTupleSubmodule A G (n+2) => z.val v) hc
    rw [equivariantTupleComplex_d_apply] at hz
    change (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) • c.val (v ∘ i.succAbove)) = 0 at hz
    change ((C.d (n+1) (n+2) c').val v).val = 0
    rw [equivariantTupleComplex_d_apply]
    change ι.hom (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) • c'.val (v ∘ i.succAbove)) = 0
    rw [map_sum]
    simp only [map_zsmul]
    exact hz
  obtain ⟨b',hb'⟩ := (nativeTupleBoundary_iff B n).1 hB c' hc'
  let b : equivariantTupleSubmodule A G (n) :=
    ⟨fun v => (b'.val v).val,b'.prop.1.comp Subtype.val,fun g v => congrArg Subtype.val (b'.prop.2 g v)⟩
  refine ⟨b,?_⟩
  apply Subtype.ext
  funext v
  have hy := congrArg (fun z : equivariantTupleSubmodule B G (n+1) => (z.val v).val) hb'
  rw [equivariantTupleComplex_d_apply] at hy ⊢
  change ι.hom (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) • b'.val (v ∘ i.succAbove)) = c.val v at hy
  rw [map_sum] at hy
  simp only [map_zsmul] at hy
  exact hy

include hvanish in
private theorem primaryTuple_boundary (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, ∃ r : ℕ, (p^r) • a = 0)
    (c : equivariantTupleSubmodule A G (n+1))
    (hc : (equivariantTupleComplex A G).d (n+1) (n+2) c = 0) :
    ∃ b, (equivariantTupleComplex A G).d (n) (n+1) b = c := by
  have hfin := c.prop.1.range_finite
  obtain ⟨r,hr⟩ := commonPrimaryExponent p hfin.toFinset
    (fun a _ => ht a)
  have hB := boundedPrimaryCohomology_succ_subsingleton p n hvanish r (repTorsion A (p^r))
    (repTorsion_locallyConstant A (p^r) hA) (fun a => Subtype.ext a.prop)
  exact tupleBoundary_of_annihilator n (p^r) A hB c hc
    (fun v => hr _ (hfin.mem_toFinset.mpr ⟨v,rfl⟩))

include hvanish in
/-- Vanishing in a fixed positive degree for coefficients killed by p
implies vanishing for every discrete p-primary torsion coefficient module. -/
theorem primaryCohomology_succ_subsingleton (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, ∃ r : ℕ, (p^r) • a = 0) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) :=
  (nativeTupleBoundary_iff A n).2 (primaryTuple_boundary p n hvanish A hA ht)

private theorem boundedTorsionCohomology_succ_subsingleton
    (hvanish : ∀ p : ℕ, p.Prime → ∀ (A : Rep.{0,0,0} ℤ G),
      (∀ a : A, p • a = 0) →
      (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
      Subsingleton (continuousCohomology (n+1) (discreteTopRep A)))
    (m : ℕ) (hm : 0 < m) (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, m • a = 0) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_cases h1 : m = 1
    · apply hvanish 2 Nat.prime_two A _ hA
      intro a
      have ha : a = 0 := by simpa [h1] using ht a
      rw [ha,nsmul_zero]
    · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨r,hr⟩ := hpd
      have hrpos : 0 < r := by
        by_contra! hn
        have : r = 0 := by omega
        simp [this] at hr
        omega
      have hrlt : r < m := by
        rw [hr,Nat.mul_comm]
        simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hrpos
      let S := pMultiplyImageSequence p A
      let hS := pMultiplyImageSequence_shortExact p A
      have h₁ : Subsingleton (continuousCohomology (n+1) (discreteTopRep (repTorsion A p))) :=
        hvanish p hp (repTorsion A p)
          (fun a => Subtype.ext a.prop) (repTorsion_locallyConstant A p hA)
      have h₃ : Subsingleton (continuousCohomology (n+1) (discreteTopRep (pMultiplyImage p A))) := by
        apply ih r hrlt hrpos _ (pMultiplyImage_orbit p A hA)
        intro b
        obtain ⟨a,ha⟩ := b.prop
        apply Subtype.ext
        change r • b.val = 0
        change p • a = b.val at ha
        rw [← ha,← mul_nsmul,Nat.mul_comm r p,← hr]
        exact ht a
      have he := (nativeContinuousLongExact hS hA (n+1)).1
      have hz (x : continuousCohomology (n+1) (discreteTopRep A)) : x = 0 := by
        have hx : nativeDiscreteCohomologyMap S.g (n+1) x = 0 := h₃.elim _ _
        obtain ⟨y,hy⟩ := (he x).1 hx
        rw [h₁.elim y 0,map_zero] at hy
        exact hy.symm
      exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem commonTorsionAnnihilator {V : Type} [AddCommGroup V]
    (s : Finset V) (ht : ∀ a ∈ s, ∃ m : ℕ, 0 < m ∧ m • a = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ a ∈ s, m • a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m,hm,ha'⟩ := ht a (Finset.mem_insert_self _ _)
    obtain ⟨r,hr,hr'⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    refine ⟨m*r,Nat.mul_pos hm hr,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [Nat.mul_comm,mul_nsmul,ha',nsmul_zero]
    · rw [mul_nsmul,hr' _ hx,nsmul_zero]


/-- If every prime-primary coefficient module has vanishing positive
cohomology in degree n+1, the same holds for every discrete torsion
module, with no hypothesis of bounded torsion. -/
theorem torsionCohomology_succ_subsingleton
    (hvanishAll : ∀ p : ℕ, p.Prime → ∀ (A : Rep.{0,0,0} ℤ G),
      (∀ a : A, p • a = 0) →
      (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
      Subsingleton (continuousCohomology (n+1) (discreteTopRep A)))
    (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, ∃ m : ℕ, 0 < m ∧ m • a = 0) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  apply (nativeTupleBoundary_iff A n).2
  intro c hc
  have hfin := c.prop.1.range_finite
  obtain ⟨m,hm,hmt⟩ := commonTorsionAnnihilator hfin.toFinset (fun a _ => ht a)
  have hB := boundedTorsionCohomology_succ_subsingleton n hvanishAll m hm
    (repTorsion A m) (repTorsion_locallyConstant A m hA) (fun a => Subtype.ext a.prop)
  exact tupleBoundary_of_annihilator n m A hB c hc
    (fun v => hmt _ (hfin.mem_toFinset.mpr ⟨v,rfl⟩))

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

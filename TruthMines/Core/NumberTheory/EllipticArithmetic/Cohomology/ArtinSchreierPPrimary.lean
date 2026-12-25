/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierTensor
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Representation

/-!
# Characteristic-p cohomological dimension

The Artin–Schreier vanishing for modules killed by p extends first to
modules killed by any power of p via the multiplication exact sequences,
then to arbitrary elementwise p-primary torsion modules using compactness
of continuous homogeneous cochains.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable (p : ℕ) [Fact p.Prime] [CharP L p] [IsSepClosed L]

local notation "AG" => (L ≃ₐ[K] L)

private abbrev pMultiplyRange (A : Rep.{0,0,0} ℤ AG) :=
  (repMultiplication A p).hom.range

private abbrev pMultiplyImage (A : Rep.{0,0,0} ℤ AG) :=
  A.subrepresentation (pMultiplyRange p A).toSubmodule
    (fun g a ha => (pMultiplyRange p A).apply_mem_toSubmodule g ha)

private def pMultiplyImageMap (A : Rep.{0,0,0} ℤ AG) : A ⟶ pMultiplyImage p A := by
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

private def pMultiplyImageSequence (A : Rep.{0,0,0} ℤ AG) : ShortComplex (Rep ℤ AG) :=
  ShortComplex.mk (repTorsionInclusion A p) (pMultiplyImageMap p A) (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    apply Subtype.ext
    change p • a.val = 0
    exact a.prop)

private theorem pMultiplyImageSequence_shortExact (A : Rep.{0,0,0} ℤ AG) :
    (pMultiplyImageSequence p A).ShortExact := by
  let S := pMultiplyImageSequence p A
  refine ShortComplex.ShortExact.mk' ((forget₂ (Rep ℤ AG) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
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

private theorem pMultiplyImage_orbit (A : Rep.{0,0,0} ℤ AG)
    (hA : ∀ a : A, IsLocallyConstant (fun g : AG => A.ρ g a))
    (a : pMultiplyImage p A) :
    IsLocallyConstant (fun g : AG => (pMultiplyImage p A).ρ g a) :=
  IsLocallyConstant.desc _ Subtype.val (hA a.val) Subtype.val_injective

/-- Vanishing above degree one for discrete modules killed by a power
of the field characteristic. -/
theorem boundedPrimaryGaloisCohomology_succ_succ_subsingleton (r n : ℕ)
    (A : Rep.{0,0,0} ℤ AG)
    (hA : ∀ a : A, IsLocallyConstant (fun g : AG => A.ρ g a))
    (ht : ∀ a : A, (p^r) • a = 0) :
    Subsingleton (continuousCohomology (n+2) (discreteTopRep A)) := by
  induction r generalizing A with
  | zero =>
    apply primeTorsionGaloisCohomology_succ_succ_subsingleton p A _ hA n
    intro a
    have h : a = 0 := by simpa using ht a
    rw [h,nsmul_zero]
  | succ r ih =>
    let S := pMultiplyImageSequence p A
    let hS := pMultiplyImageSequence_shortExact p A
    have h₁ : Subsingleton (continuousCohomology (n+2) (discreteTopRep (repTorsion A p))) :=
      primeTorsionGaloisCohomology_succ_succ_subsingleton p (repTorsion A p)
        (fun a => Subtype.ext a.prop) (repTorsion_locallyConstant A p hA) n
    have h₃ : Subsingleton (continuousCohomology (n+2) (discreteTopRep (pMultiplyImage p A))) := by
      apply ih _ (pMultiplyImage_orbit p A hA)
      intro b
      obtain ⟨a,ha⟩ := b.prop
      apply Subtype.ext
      change (p^r) • b.val = 0
      change p • a = b.val at ha
      rw [← ha,← mul_nsmul,← pow_succ']
      exact ht a
    have he := (nativeContinuousLongExact hS hA (n+2)).1
    have hz (x : continuousCohomology (n+2) (discreteTopRep A)) : x = 0 := by
      have hx : nativeDiscreteCohomologyMap S.g (n+2) x = 0 := h₃.elim _ _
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

private theorem primaryTuple_boundary (A : Rep.{0,0,0} ℤ AG)
    (hA : ∀ a : A, IsLocallyConstant (fun g : AG => A.ρ g a))
    (ht : ∀ a : A, ∃ r : ℕ, (p^r) • a = 0) (n : ℕ)
    (c : equivariantTupleSubmodule A AG (n+2))
    (hc : (equivariantTupleComplex A AG).d (n+2) (n+3) c = 0) :
    ∃ b, (equivariantTupleComplex A AG).d (n+1) (n+2) b = c := by
  have hfin := c.prop.1.range_finite
  obtain ⟨r,hr⟩ := commonPrimaryExponent p hfin.toFinset
    (fun a _ => ht a)
  let B := repTorsion A (p^r)
  let ι := repTorsionInclusion A (p^r)
  let cbar : (Fin (n+3) → AG) → B := fun v =>
    ⟨c.val v,hr _ (hfin.mem_toFinset.mpr ⟨v,rfl⟩)⟩
  let c' : equivariantTupleSubmodule B AG (n+2) :=
    ⟨cbar,IsLocallyConstant.desc _ Subtype.val c.prop.1 Subtype.val_injective,
      fun g v => Subtype.ext (c.prop.2 g v)⟩
  let C := equivariantTupleComplex B AG
  have hc' : C.d (n+2) (n+3) c' = 0 := by
    apply Subtype.ext
    funext v
    apply Subtype.ext
    have hz := congrArg (fun z : equivariantTupleSubmodule A AG (n+3) => z.val v) hc
    rw [equivariantTupleComplex_d_apply] at hz
    change (∑ i : Fin (n+4), (-1 : ℤ)^(i:ℕ) • c.val (v ∘ i.succAbove)) = 0 at hz
    change ((C.d (n+2) (n+3) c').val v).val = 0
    rw [equivariantTupleComplex_d_apply]
    change ι.hom (∑ i : Fin (n+4), (-1 : ℤ)^(i:ℕ) • c'.val (v ∘ i.succAbove)) = 0
    rw [map_sum]
    simp only [map_zsmul]
    exact hz
  have hB := boundedPrimaryGaloisCohomology_succ_succ_subsingleton p r n B
    (repTorsion_locallyConstant A (p^r) hA) (fun a => Subtype.ext a.prop)
  let e := nativeContinuousTupleCohomologyEquiv B (n+2)
  have hZ : Subsingleton (C.sc (n+2)).homology := e.symm.injective.subsingleton
  have hex : (C.sc (n+2)).Exact := (C.sc (n+2)).exact_iff_isZero_homology.2
    ((ModuleCat.isZero_iff_subsingleton).2 hZ)
  have he : Function.Exact (C.d (n+1) (n+2)) (C.d (n+2) (n+3)) := by
    have he' := (ShortComplex.exact_iff_of_iso (C.isoSc' (i := n+1) (j := n+2) (k := n+3)
      (CochainComplex.prev_nat_succ (n+1)) (CochainComplex.next ℕ (n+2)))).1 hex
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (C.sc' (n+1) (n+2) (n+3))).1 he'
  obtain ⟨b',hb'⟩ := (he c').1 hc'
  let b : equivariantTupleSubmodule A AG (n+1) :=
    ⟨fun v => (b'.val v).val,b'.prop.1.comp Subtype.val,fun g v => congrArg Subtype.val (b'.prop.2 g v)⟩
  refine ⟨b,?_⟩
  apply Subtype.ext
  funext v
  have hy := congrArg (fun z : equivariantTupleSubmodule B AG (n+2) => (z.val v).val) hb'
  rw [equivariantTupleComplex_d_apply] at hy ⊢
  change ι.hom (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) • b'.val (v ∘ i.succAbove)) = c.val v at hy
  rw [map_sum] at hy
  simp only [map_zsmul] at hy
  exact hy

/-- Characteristic-p Galois cohomological dimension at most one, for every
discrete Galois module with elementwise p-primary torsion. No uniform torsion
exponent or finite-dimensional coefficient hypothesis is imposed. -/
theorem primaryGaloisCohomology_succ_succ_subsingleton (A : Rep.{0,0,0} ℤ AG)
    (hA : ∀ a : A, IsLocallyConstant (fun g : AG => A.ρ g a))
    (ht : ∀ a : A, ∃ r : ℕ, (p^r) • a = 0) (n : ℕ) :
    Subsingleton (continuousCohomology (n+2) (discreteTopRep A)) := by
  let C := equivariantTupleComplex A AG
  have he : (C.sc (n+2)).Exact := by
    apply (ShortComplex.exact_iff_of_iso (C.isoSc' (i := n+1) (j := n+2) (k := n+3)
      (CochainComplex.prev_nat_succ (n+1)) (CochainComplex.next ℕ (n+2)))).2
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    change Function.Exact (C.d (n+1) (n+2)) (C.d (n+2) (n+3))
    intro c
    constructor
    · exact primaryTuple_boundary p A hA ht n c
    · rintro ⟨b,rfl⟩
      exact congrArg (fun f => f b) (C.d_comp_d (n+1) (n+2) (n+3))
  have h := (ModuleCat.isZero_iff_subsingleton).1 ((C.sc (n+2)).exact_iff_isZero_homology.1 he)
  let e := nativeContinuousTupleCohomologyEquiv A (n+2)
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

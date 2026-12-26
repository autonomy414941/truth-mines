/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleTransport
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.GroupTheory.Sylow

/-!
# Finite coefficient reduction for cohomological dimension

A finite coefficient module killed by p has finite action image. Over the
preimage of a p-Sylow subgroup, the module has a filtration with constant
prime-order factors. Restriction to this open subgroup detects cohomology,
because its index is prime to p.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Filter
open scoped Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]

private theorem cohom_subsingleton_of_coeff_subsingleton
    (A : Rep.{0,0,0} ℤ G) [Subsingleton A] (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  apply (nativeTupleBoundary_iff A n).2
  intro c _
  refine ⟨0,?_⟩
  apply Subtype.ext
  funext v
  exact Subsingleton.elim _ _

/-- If a natural number kills the coefficients, it kills the actual
continuous cohomology in every degree. -/
theorem continuousCohomology_nsmul_eq_zero_of_coeff
    (A : Rep.{0,0,0} ℤ G) (p n : ℕ) (h : ∀ a : A, p • a = 0)
    (x : continuousCohomology n (discreteTopRep A)) : p • x = 0 := by
  let C := equivariantTupleComplex A G
  let e := nativeContinuousTupleCohomologyEquiv A n
  have hc (c : C.X n) : p • c = 0 := by
    apply Subtype.ext
    funext v
    exact h (c.val v)
  apply e.injective
  rw [map_nsmul, map_zero]
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1
    (inferInstance : Epi (C.homologyπ n)) (e x)
  rw [← hz, ← map_nsmul]
  have hz0 : p • z = 0 := by
    have hf := (ModuleCat.mono_iff_injective (C.iCycles n)).1
      (inferInstance : Mono (C.iCycles n))
    apply hf
    rw [map_nsmul, map_zero]
    exact hc _
  rw [hz0,map_zero]

private theorem middle_vanish {X : ShortComplex (Rep.{0,0,0} ℤ G)}
    (hX : X.ShortExact) (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
    (n : ℕ)
    (h₁ : Subsingleton (continuousCohomology n (discreteTopRep X.X₁)))
    (h₃ : Subsingleton (continuousCohomology n (discreteTopRep X.X₃))) :
    Subsingleton (continuousCohomology n (discreteTopRep X.X₂)) := by
  have he := (nativeContinuousLongExact hX hB n).1
  have hz (x : continuousCohomology n (discreteTopRep X.X₂)) : x = 0 := by
    obtain ⟨y,hy⟩ := (he x).1 (h₃.elim _ _)
    rw [h₁.elim y 0,map_zero] at hy
    exact hy.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

variable (p : ℕ) [Fact p.Prime]

private def fixedVectorMap {P : Type} [Group P]
    (B : Rep.{0,0,0} ℤ P)
    (ht : ∀ b : B, p • b = 0) (b : B) :
    ZMod p →ₗ[ℤ] B := by
  letI : Module (ZMod p) B := AddCommGroup.zmodModule ht
  let f := (LinearMap.toSpanSingleton (ZMod p) B b).toAddMonoidHom
  refine {
    toFun := f
    map_add' := map_add f
    map_smul' := ?_ }
  intro z x
  simp only [RingHom.id_apply]
  exact (f.map_zsmul z x).trans (int_smul_eq_zsmul B.hV2 z (f x)).symm

private theorem fixedVectorMap_injective {P : Type} [Group P]
    (B : Rep.{0,0,0} ℤ P)
    (ht : ∀ b : B, p • b = 0) {b : B} (hb : b ≠ 0) :
    Function.Injective (fixedVectorMap p B ht b) := by
  letI : Module (ZMod p) B := AddCommGroup.zmodModule ht
  have hz (r : ZMod p) (h : fixedVectorMap p B ht b r = 0) : r = 0 := by
    change r • b = 0 at h
    by_contra hr
    have e := congrArg (fun y : B => r⁻¹ • y) h
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul, smul_zero] at e
    exact hb e
  intro r t h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,h,sub_self]

private theorem finite_pgroup_module_vanishing {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (φ : G →* P) (hφ : IsLocallyConstant φ)
    (n : ℕ)
    (h₀ : Subsingleton (continuousCohomology (n+1)
      (discreteTopRep (Rep.trivial ℤ G (ZMod p)))))
    (B : Rep.{0,0,0} ℤ P) [Finite B] (ht : ∀ b : B, p • b = 0) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (Rep.res φ B))) := by
  classical
  let pred (m : ℕ) := ∀ (D : Rep.{0,0,0} ℤ P) [Finite D],
    Nat.card D = m → (∀ a : D, p • a = 0) →
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (Rep.res φ D)))
  have step (m : ℕ) (ih : ∀ k < m, pred k) : pred m := by
    intro D inst hm htD
    by_cases hsub : Subsingleton D
    · letI : Subsingleton (Rep.res φ D : Type) := hsub
      exact cohom_subsingleton_of_coeff_subsingleton _ n
    letI : Nontrivial D := not_subsingleton_iff_nontrivial.mp hsub
    letI : MulAction P D := {
      smul := fun g a => D.ρ g a
      one_smul := by intro a; change D.ρ 1 a = a; rw [map_one]; rfl
      mul_smul := by intro g h a; change D.ρ (g*h) a = D.ρ g (D.ρ h a); rw [map_mul]; rfl }
    obtain ⟨a,ha⟩ := exists_ne (0 : D)
    have hpD : p ∣ Nat.card D := by
      have hh := AddSubgroup.card_dvd_of_injective
        (fixedVectorMap p D htD a).toAddMonoidHom
        (fixedVectorMap_injective p D htD ha)
      simpa using hh
    have hzero : (0 : D) ∈ MulAction.fixedPoints P D := by
      intro g; exact map_zero _
    obtain ⟨b,hb,hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hpD hzero
    let f := fixedVectorMap p D htD b
    have hf : Function.Injective f := fixedVectorMap_injective p D htD hb0.symm
    have hfix (g : P) (z : ZMod p) : D.ρ g (f z) = f z := by
      letI : Module (ZMod p) D := AddCommGroup.zmodModule htD
      change D.ρ g (z • b) = z • b
      rw [ZMod.map_smul]
      exact congrArg (z • ·) (hb g)
    let W := f.range
    have hW (g : P) : W ≤ W.comap (D.ρ g) := by
      rintro _ ⟨z,rfl⟩
      exact ⟨z,(hfix g z).symm⟩
    let D' := D.quotient W hW
    let ι : Rep.trivial ℤ P (ZMod p) ⟶ D := Rep.ofHom ⟨f,fun g => by
      ext z; exact (hfix g z).symm⟩
    let S : ShortComplex (Rep.{0,0,0} ℤ P) :=
      ShortComplex.mk ι (D.mkQ W hW) (by
        apply Rep.hom_ext
        apply DFunLike.ext
        intro z
        exact (Submodule.Quotient.mk_eq_zero W).2 ⟨z,rfl⟩)
    have hS : S.ShortExact := by
      refine ShortComplex.ShortExact.mk'
        ((forget₂ (Rep ℤ P) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
      · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        intro x
        exact (Submodule.Quotient.mk_eq_zero W).trans Iff.rfl
      · exact (Rep.mono_iff_injective _).2 hf
      · exact (Rep.epi_iff_surjective _).2 W.mkQ_surjective
    letI : Finite D' := Finite.of_surjective W.mkQ W.mkQ_surjective
    have hD' : Nat.card D' < m := by
      have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W.toAddSubgroup
      have hWcard : Nat.card W = p := by
        let e : ZMod p ≃ W := Equiv.ofBijective
          (fun z => (⟨f z,⟨z,rfl⟩⟩ : W))
          ⟨fun z t h => hf (congrArg Subtype.val h), fun w => by
            obtain ⟨z,hz⟩ := w.prop
            exact ⟨z,Subtype.ext hz⟩⟩
        rw [← Nat.card_congr e]
        simp
      change Nat.card D = Nat.card D' * Nat.card W at hcard
      rw [hm,hWcard] at hcard
      have hpos : 0 < Nat.card D' := Nat.card_pos
      have hp := (Fact.out : p.Prime).one_lt
      rw [hcard]
      exact (Nat.lt_mul_iff_one_lt_right hpos).2 hp
    have htD' (a : D') : p • a = 0 := by
      obtain ⟨x,rfl⟩ := W.mkQ_surjective a
      rw [← map_nsmul,htD,map_zero]
    let S' := S.map (Rep.resFunctor φ)
    have hS' : S'.ShortExact := (Rep.shortExact_res φ).2 hS
    have hD'orbit (a : S'.X₂) : IsLocallyConstant (fun g : G => S'.X₂.ρ g a) :=
      hφ.comp (fun g : P => D.ρ g a)
    exact middle_vanish hS' hD'orbit (n+1) h₀
      (ih (Nat.card D') hD' D' rfl htD')
  exact Nat.strong_induction_on (p := pred) (Nat.card B) step B rfl ht

private theorem coprime_smul_zero {M : Type} [AddCommGroup M]
    (a b : ℕ) (h : Nat.Coprime a b) (x : M)
    (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have h₁ : addOrderOf x ∣ a := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  have h₂ : addOrderOf x ∣ b := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb
  have hd : addOrderOf x ∣ Nat.gcd a b := Nat.dvd_gcd h₁ h₂
  rw [h.gcd_eq_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- Restriction to an open subgroup of index coprime to the annihilator
of the coefficient module is injective in each degree. -/
theorem continuousRestriction_injective_of_coprime (S : OpenSubgroup G)
    (A : Rep.{0,0,0} ℤ G) (r n : ℕ)
    (hidx : Nat.Coprime r S.toSubgroup.index) (ht : ∀ a : A, r • a = 0) :
    Function.Injective (nativeOpenSubgroupRestriction S A n) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hres : nativeOpenSubgroupRestriction S A n (x-y) = 0 := by
    rw [map_sub,hxy,sub_self]
  have hkill := continuousCorestriction_restriction S A n (x-y)
  rw [hres,map_zero] at hkill
  exact coprime_smul_zero r S.toSubgroup.index hidx (x-y)
    (continuousCohomology_nsmul_eq_zero_of_coeff A r n ht (x-y)) hkill.symm

/-- The actual finite action image of a finite discrete continuous
representation has locally constant quotient projection. -/
theorem finiteRepresentationImage_locallyConstant (A : Rep.{0,0,0} ℤ G) [Finite A]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    IsLocallyConstant A.ρ.asGroupHom.rangeRestrict := by
  classical
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h : ∀ᶠ u in 𝓝 g, ∀ a : A, A.ρ u a = A.ρ g a :=
    Filter.eventually_all.mpr fun a => (hA a).eventually_eq g
  filter_upwards [h] with u hu
  apply Subtype.ext
  apply Units.ext
  ext a
  exact hu a

/-- Vanishing on constant prime-order coefficients detects all finite
p-torsion modules when the actual finite action image is a p-group. -/
theorem finitePrimeTorsion_vanish_of_actionPGroup (n : ℕ)
    (h₀ : Subsingleton (continuousCohomology (n+1)
      (discreteTopRep (Rep.trivial ℤ G (ZMod p)))))
    (A : Rep.{0,0,0} ℤ G) [Finite A]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, p • a = 0)
    (hP : IsPGroup p A.ρ.asGroupHom.range) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  classical
  let ρ := A.ρ.asGroupHom
  let Q := ρ.range
  let π : G →* Q := ρ.rangeRestrict
  letI : Finite (A →ₗ[ℤ] A) := Finite.of_injective _ DFunLike.coe_injective
  letI : Finite (Units (A →ₗ[ℤ] A)) := Finite.of_injective _ Units.val_injective
  letI : Finite Q := inferInstanceAs (Finite ρ.range)
  let B : Rep.{0,0,0} ℤ Q := Rep.of ((Units.coeHom _).comp ρ.range.subtype)
  letI : Finite B := inferInstanceAs (Finite A)
  have hπ : IsLocallyConstant π := finiteRepresentationImage_locallyConstant A hA
  change Subsingleton (continuousCohomology (n+1) (discreteTopRep (Rep.res π B)))
  exact finite_pgroup_module_vanishing p hP π hπ n h₀ B ht

set_option maxHeartbeats 800000 in
/-- Vanishing for constant prime-order coefficients on every open subgroup
implies vanishing in the same positive degree for every finite discrete
module killed by p. A Sylow subgroup of the actual action image is used,
not a Sylow subgroup of an unrelated ambient automorphism group. -/
theorem finitePrimeTorsion_vanish_of_openSubgroups (n : ℕ)
    (h₀ : ∀ S : OpenSubgroup G, Subsingleton (continuousCohomology (n+1)
      (discreteTopRep (Rep.trivial ℤ S (ZMod p)))))
    (A : Rep.{0,0,0} ℤ G) [Finite A]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, p • a = 0) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  classical
  let ρ := A.ρ.asGroupHom
  let Q := ρ.range
  let π : G →* Q := ρ.rangeRestrict
  letI : Finite (A →ₗ[ℤ] A) := Finite.of_injective _ DFunLike.coe_injective
  letI : Finite (Units (A →ₗ[ℤ] A)) := Finite.of_injective _ Units.val_injective
  letI : Finite Q := inferInstanceAs (Finite ρ.range)
  have hπ : IsLocallyConstant π := finiteRepresentationImage_locallyConstant A hA
  let P : Sylow p Q := Classical.choice inferInstance
  let S : OpenSubgroup G := ⟨P.toSubgroup.comap π,hπ (P.toSubgroup : Set Q)⟩
  letI : CompactSpace S := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  have hidx : ¬ p ∣ S.toSubgroup.index := by
    change ¬ p ∣ (P.toSubgroup.comap π).index
    rw [P.toSubgroup.index_comap_of_surjective ρ.rangeRestrict_surjective]
    exact P.not_dvd_index
  let φ : S →* P := {
    toFun := fun g => ⟨π g.val,g.prop⟩
    map_one' := Subtype.ext (map_one π)
    map_mul' := fun a b => Subtype.ext (map_mul π a.val b.val) }
  have hφ : IsLocallyConstant φ :=
    IsLocallyConstant.desc _ Subtype.val
      (hπ.comp_continuous continuous_subtype_val) Subtype.val_injective
  let B : Rep.{0,0,0} ℤ P :=
    Rep.of ((Units.coeHom _).comp (ρ.range.subtype.comp P.toSubgroup.subtype))
  letI : Finite B := inferInstanceAs (Finite A)
  have hS : Subsingleton (continuousCohomology (n+1)
      (discreteTopRep (openSubgroupRestricted S A))) := by
    change Subsingleton (continuousCohomology (n+1) (discreteTopRep (Rep.res φ B)))
    exact finite_pgroup_module_vanishing p P.isPGroup' φ hφ n (h₀ S) B ht
  have hc : Nat.Coprime p S.toSubgroup.index :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hidx
  exact ⟨fun x y => continuousRestriction_injective_of_coprime S A p (n+1) hc ht
    (hS.elim (nativeOpenSubgroupRestriction S A (n+1) x)
      (nativeOpenSubgroupRestriction S A (n+1) y))⟩

/-- A continuous cocycle with discrete coefficients killed by p takes
values in a finite stable coefficient submodule: compactness first gives
a finite image and then finitely many finite action orbits. -/
theorem primeTorsion_vanish_of_finite (n : ℕ)
    (hfinite : ∀ (A : Rep.{0,0,0} ℤ G) [Finite A],
      (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
      (∀ a : A, p • a = 0) →
      Subsingleton (continuousCohomology (n+1) (discreteTopRep A)))
    (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, p • a = 0) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  classical
  apply (nativeTupleBoundary_iff A n).2
  intro c hc
  letI : Module (ZMod p) A := AddCommGroup.zmodModule ht
  let U : Set A := ⋃ a ∈ Set.range c.val, Set.range (fun g : G => A.ρ g a)
  have hU : U.Finite := c.prop.1.range_finite.biUnion fun a _ => (hA a).range_finite
  let V := Submodule.span (ZMod p) U
  let W : Submodule ℤ A := {
    carrier := V.carrier
    zero_mem' := V.zero_mem
    add_mem' := V.add_mem
    smul_mem' := by
      intro z x hx
      change A.hV2.smul z x ∈ V
      rw [int_smul_eq_zsmul]
      exact V.toAddSubgroup.zsmul_mem hx z }
  letI : Fintype U := hU.fintype
  letI : Finite (U →₀ ZMod p) :=
    Finite.of_injective (fun f : U →₀ ZMod p => (f : U → ZMod p)) DFunLike.coe_injective
  have hex (w : W) := (Finsupp.mem_span_iff_linearCombination (ZMod p) U w.val).1 w.prop
  choose f hf using hex
  letI : Finite W := Finite.of_injective f (fun a b hab => by
    apply Subtype.ext
    have ha := hf a
    rw [hab] at ha
    exact ha.symm.trans (hf b))
  have hW (g : G) : W ≤ W.comap (A.ρ g) := by
    intro x hx
    change V.carrier (A.ρ g x)
    change V.carrier x at hx
    refine Submodule.span_induction (R := ZMod p) (M := A) (s := U)
      (p := fun x _ => V.carrier (A.ρ g x)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      apply Submodule.subset_span
      obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨h,rfl⟩ := hx
      exact Set.mem_iUnion₂.mpr ⟨a,ha,⟨g*h,by change A.ρ (g*h) a = A.ρ g (A.ρ h a); rw [map_mul]; rfl⟩⟩
    · rw [map_zero]
      exact V.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact V.add_mem ha hb
    · intro z a _ ha
      rw [ZMod.map_smul]
      exact V.smul_mem z ha
  let B := A.subrepresentation W hW
  letI : Finite B := inferInstanceAs (Finite W)
  have hB (b : B) : IsLocallyConstant (fun g : G => B.ρ g b) :=
    IsLocallyConstant.desc _ Subtype.val (hA b.val) Subtype.val_injective
  have htB (b : B) : p • b = 0 := Subtype.ext (ht b.val)
  have hcW (v : Fin (n+2) → G) : c.val v ∈ W := by
    apply Submodule.subset_span
    exact Set.mem_iUnion₂.mpr ⟨c.val v,⟨v,rfl⟩,⟨1,by change A.ρ 1 (c.val v) = c.val v; rw [map_one]; rfl⟩⟩
  let c' : equivariantTupleSubmodule B G (n+1) :=
    ⟨fun v => ⟨c.val v,hcW v⟩,
      IsLocallyConstant.desc _ Subtype.val c.prop.1 Subtype.val_injective,
      fun g v => Subtype.ext (c.prop.2 g v)⟩
  have hc' : (equivariantTupleComplex B G).d (n+1) (n+2) c' = 0 := by
    apply Subtype.ext
    funext v
    apply Subtype.ext
    have hz := congrArg (fun z : equivariantTupleSubmodule A G (n+2) => z.val v) hc
    rw [equivariantTupleComplex_d_apply] at hz
    change (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) • c.val (v ∘ i.succAbove)) = 0 at hz
    rw [equivariantTupleComplex_d_apply]
    change W.subtype (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) • c'.val (v ∘ i.succAbove)) = 0
    rw [map_sum]
    simp only [map_zsmul]
    exact hz
  obtain ⟨b',hb'⟩ := (nativeTupleBoundary_iff B n).1 (hfinite B hB htB) c' hc'
  let b : equivariantTupleSubmodule A G n :=
    ⟨fun v => (b'.val v).val,b'.prop.1.comp Subtype.val,
      fun g v => congrArg Subtype.val (b'.prop.2 g v)⟩
  refine ⟨b,?_⟩
  apply Subtype.ext
  funext v
  have hy := congrArg (fun z : equivariantTupleSubmodule B G (n+1) => (z.val v).val) hb'
  rw [equivariantTupleComplex_d_apply] at hy ⊢
  change W.subtype (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) • b'.val (v ∘ i.succAbove)) = c.val v at hy
  rw [map_sum] at hy
  simp only [map_zsmul] at hy
  exact hy

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

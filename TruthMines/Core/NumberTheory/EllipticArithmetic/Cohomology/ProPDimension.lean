/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteSylow
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section
open CategoryTheory Representation
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]
set_option backward.isDefEq.respectTransparency false

/-- Every locally constant group homomorphism of an intrinsic pro-p
group has actual p-group image, by its open normal kernel. -/
theorem locallyConstantImage_isPGroup (p : ℕ)
    (hG : ProfiniteSylow.IsProPGroup p G) {P : Type} [Group P]
    (φ : G →* P) (hφ : IsLocallyConstant φ) : IsPGroup p φ.range := by
  let U : OpenNormalSubgroup G := ⟨⟨φ.ker,hφ ({1}:Set P)⟩,inferInstance⟩
  exact (hG.2.2.2.2 U).of_equiv (QuotientGroup.quotientKerEquivRange φ)

/-- NSW III.3.3.2: the single group, single degree test for ordinary
p-cohomological dimension of an arbitrary actual pro-p group. -/
theorem hasPCohomologicalDimensionLE_iff_proP_constant (p n : ℕ) [Fact p.Prime]
    (hG : ProfiniteSylow.IsProPGroup p G) :
    HasPCohomologicalDimensionLE p G n ↔ Subsingleton
      (continuousCohomology (n+1) (discreteTopRep (Rep.trivial ℤ G (ZMod p)))) := by
  constructor
  · intro h
    exact h (Rep.trivial ℤ G (ZMod p)) (fun a => IsLocallyConstant.const a)
      (fun a => ⟨1,by simpa using ZModModule.char_nsmul_eq_zero p a⟩) (n+1) (Nat.lt_succ_self _)
  · intro h₀
    apply hasPCohomologicalDimensionLE_of_primeTorsion p n
    apply primeTorsion_vanish_of_finite p n
    intro A inst hA ht
    have hπ := finiteRepresentationImage_locallyConstant A hA
    have hφ : IsLocallyConstant A.ρ.asGroupHom := by
      exact hπ.comp Subtype.val
    exact finitePrimeTorsion_vanish_of_actionPGroup p n h₀ A hA ht
      (locallyConstantImage_isPGroup p hG A.ρ.asGroupHom hφ)

section FiniteGroup

variable (p : ℕ) [Fact p.Prime]
variable {P : Type} [Group P] [Finite P]

/-- A nonzero finite module killed by p over a finite p-group has a
genuine equivariant quotient isomorphic to the trivial prime-order
module. Use the fixed vector in the contragredient dual rather than
assuming semisimplicity in characteristic p. -/
theorem finitePGroup_trivialQuotient (hP : IsPGroup p P)
    (B : Rep.{0,0,0} ℤ P) [Finite B] [Nontrivial B]
    (ht : ∀ b : B, p • b = 0) :
    ∃ f : B ⟶ Rep.trivial ℤ P (ZMod p), Function.Surjective f.hom := by
  classical
  -- The prime-field dual is equivalently the integer-linear dual into F_p.
  -- Its conjugation action is the existing representation linHom.
  letI : Module ℤ (B : Type) := B.hV2
  letI : Module (ZMod p) B := AddCommGroup.zmodModule ht
  let v := Module.Basis.ofVectorSpace (ZMod p) ↥B
  obtain ⟨j⟩ := v.index_nonempty
  let y := v.repr.symm.toFun (Finsupp.single j 1)
  have hval : (v.coord j).toFun y = 1 := by
    exact (v.coord_repr_symm j (Finsupp.single j 1)).trans Finsupp.single_eq_same
  let fa := (v.coord j).toAddMonoidHom
  let f₀ : ↥B →ₗ[ℤ] ZMod p := {
    toFun := fa
    map_add' := map_add fa
    map_smul' := fun z x => by
      simp only [RingHom.id_apply]
      exact (congrArg fa (int_smul_eq_zsmul B.hV2 z x)).trans
        ((fa.map_zsmul z x).trans (int_smul_eq_zsmul _ z (fa x)).symm) }
  have hf₀ : f₀ y = 1 := hval
  letI : Finite (↥B →ₗ[ℤ] ZMod p) := Finite.of_injective _ DFunLike.coe_injective
  let line : ZMod p →+ (↥B →ₗ[ℤ] ZMod p) := {
    toFun := fun a => a • f₀
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_smul a b f₀ }
  have hline : Function.Injective line := by
    intro a b hab
    have h := congrArg (fun f : ↥B →ₗ[ℤ] ZMod p => f y) hab
    change a * f₀ y = b * f₀ y at h
    rwa [hf₀,mul_one,mul_one] at h
  have hpD : p ∣ Nat.card (↥B →ₗ[ℤ] ZMod p) := by
    have he := AddSubgroup.card_dvd_of_injective line hline
    simpa using he
  let C := Rep.trivial ℤ P (ZMod p)
  let d := Representation.linHom B.ρ C.ρ
  letI : MulAction P (↥B →ₗ[ℤ] ZMod p) := {
    smul := fun g x => d g x
    one_smul := by intro x; change d 1 x = x; rw [map_one]; rfl
    mul_smul := by intro g h x; change d (g*h) x = d g (d h x); rw [map_mul]; rfl }
  have hzero : (0:(↥B →ₗ[ℤ] ZMod p)) ∈ MulAction.fixedPoints P (↥B →ₗ[ℤ] ZMod p) := by
    intro g
    exact map_zero (d g)
  obtain ⟨ℓ,hℓ,hℓ0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point (↥B →ₗ[ℤ] ZMod p) hpD hzero
  let q : B ⟶ C := (Representation.linHom.invariantsEquivRepHom B C) ⟨ℓ,hℓ⟩
  refine ⟨q,?_⟩
  intro a
  have hne : ℓ ≠ 0 := hℓ0.symm
  have he : ∃ x : B, ℓ x ≠ 0 := by
    by_contra h
    apply hne
    ext x
    push_neg at h
    exact h x
  obtain ⟨x,hx⟩ := he
  refine ⟨(a*(ℓ x)⁻¹) • x,?_⟩
  change ℓ ((a*(ℓ x)⁻¹) • x) = a
  rw [ZMod.map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one]

end FiniteGroup


/-- Every nonzero finite prime-torsion discrete module of an actual
pro-p group has an equivariant quotient onto the trivial prime-order
module; pass through its actual finite p-group action image. -/
theorem finiteProP_trivialQuotient (p : ℕ) [Fact p.Prime]
    (hG : ProfiniteSylow.IsProPGroup p G) (A : Rep.{0,0,0} ℤ G) [Finite A] [Nontrivial A]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, p • a = 0) :
    ∃ f : A ⟶ Rep.trivial ℤ G (ZMod p), Function.Surjective f.hom := by
  classical
  let ρ := A.ρ.asGroupHom
  let Q := ρ.range
  let π : G →* Q := ρ.rangeRestrict
  letI : Finite (A →ₗ[ℤ] A) := Finite.of_injective _ DFunLike.coe_injective
  letI : Finite (Units (A →ₗ[ℤ] A)) := Finite.of_injective _ Units.val_injective
  letI : Finite Q := inferInstanceAs (Finite ρ.range)
  have hπ : IsLocallyConstant π := finiteRepresentationImage_locallyConstant A hA
  have hρ : IsLocallyConstant ρ := hπ.comp Subtype.val
  have hQ : IsPGroup p Q := locallyConstantImage_isPGroup p hG ρ hρ
  let B : Rep.{0,0,0} ℤ Q := Rep.of ((Units.coeHom _).comp ρ.range.subtype)
  letI : Finite B := inferInstanceAs (Finite A)
  letI : Nontrivial B := inferInstanceAs (Nontrivial A)
  obtain ⟨f,hf⟩ := finitePGroup_trivialQuotient p hQ B ht
  exact ⟨(Rep.resFunctor π).map f, hf⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

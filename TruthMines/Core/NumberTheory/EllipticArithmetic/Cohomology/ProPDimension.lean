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
  letI : Module (ZMod p) B := AddCommGroup.zmodModule ht
  let ρg (g : P) : Module.End (ZMod p) (B : Type) := {
    toFun := B.ρ g
    map_add' := map_add (B.ρ g)
    map_smul' := fun r x => ZMod.map_smul (B.ρ g) r x }
  let D : Type := (B : Type) →ₗ[ZMod p] ZMod p
  let evalFun : D → (↥B → ZMod p) := fun f b => f b
  have heval : Function.Injective evalFun := by
    intro f g h
    apply LinearMap.ext
    intro b
    exact congrFun h b
  letI : Finite D := Finite.of_injective evalFun heval
  obtain ⟨b,hb⟩ := exists_ne (0:B)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hb
  have hf0 : f ≠ 0 := by intro e; apply hf; rw [e]; rfl
  let fline : ZMod p →ₗ[ZMod p] D := LinearMap.toSpanSingleton (ZMod p) D f
  have hline : Function.Injective fline := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hz : (x-y) • f = 0 := by
      change fline (x-y) = 0
      rw [map_sub,hxy,sub_self]
    by_contra hn
    have he := congrArg (fun z : D => (x-y)⁻¹ • z) hz
    rw [smul_smul,inv_mul_cancel₀ hn,one_smul,smul_zero] at he
    exact hf0 he
  have hpD : p ∣ Nat.card D := by
    have he := AddSubgroup.card_dvd_of_injective fline.toAddMonoidHom hline
    simpa using he
  -- This is the contragredient action on the actual prime-field dual:
  -- precompose a functional with the inverse of the original action.
  letI : MulAction P D := {
    smul := fun g x => x.comp (ρg g⁻¹)
    one_smul := by
      intro x
      ext a
      change x (B.ρ ((1:P)⁻¹) a) = x a
      rw [inv_one,map_one]
      rfl
    mul_smul := by
      intro g h x
      ext a
      change x (B.ρ ((g*h)⁻¹) a) = x (B.ρ h⁻¹ (B.ρ g⁻¹ a))
      rw [mul_inv_rev,map_mul]
      rfl }
  have hzero : (0:D) ∈ MulAction.fixedPoints P D := by
    intro g
    ext x
    rfl
  obtain ⟨ℓ,hℓ,hℓ0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hpD hzero
  have hℓinv (g : P) (x : B) : ℓ (B.ρ g x) = ℓ x := by
    have h := congrArg (fun a : D => a x) (hℓ g⁻¹)
    change ℓ (B.ρ (g⁻¹)⁻¹ x) = ℓ x at h
    rwa [inv_inv] at h
  let fℓ : B →ₗ[ℤ] ZMod p := {
    toFun := ℓ
    map_add' := map_add _
    map_smul' := fun z x => by
      simp only [RingHom.id_apply]
      exact (ℓ.toAddMonoidHom.map_zsmul z x).trans (int_smul_eq_zsmul _ z (ℓ x)).symm }
  let q : B ⟶ Rep.trivial ℤ P (ZMod p) := Rep.ofHom ⟨fℓ,fun g => by
    ext x; exact hℓinv g x⟩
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
  rw [map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one]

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

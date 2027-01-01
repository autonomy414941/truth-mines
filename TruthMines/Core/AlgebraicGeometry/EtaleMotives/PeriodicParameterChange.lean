/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NilpotentPeriodicMultiplicity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LatticeRelativeLength

/-! # Change of a scalar in a two-periodic factorization

The two correction terms are the genuine kernel and quotient of the modifying scalar x
on the actual image of the differential. They arise from nested submodules; x need not
be injective on the ambient module. Stacks Project, Lemma 42.3.4. -/

@[expose] public noncomputable section
open CategoryTheory Module LinearMap
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u v
variable {R : Type u} [CommRing R]
abbrev scalarOp (a : R) (M : ModuleCat.{v} R) : M →ₗ[R] M := a • LinearMap.id

def shortHomologyRelative (D : ShortComplex (ModuleCat.{v} R)) :
    D.homology ≅ ModuleCat.of R (RelativeQuotient D.f.hom.range D.g.hom.ker) := by
  have H : D.moduleCatToCycles.range = D.f.hom.range.comap D.g.hom.ker.subtype := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,congrArg Subtype.val hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,Subtype.ext hy⟩
  exact D.moduleCatHomologyIso ≪≫ (Submodule.quotEquivOfEq _ _ H).toModuleIso

variable (a b x : R) (M : ModuleCat.{v} R)
    (h : ∀ y : M, (a*b) • y = 0)

def evenHomologyRelative :
    (scalarComplex a b M h).homology 0 ≅ ModuleCat.of R
      (RelativeQuotient (scalarOp a M).range (scalarOp b M).ker) := by
  let K := scalarComplex a b M h
  have h10 : (ComplexShape.down (ZMod 2)).Rel 1 0 := by decide
  have h01 : (ComplexShape.down (ZMod 2)).Rel 0 1 := by decide
  exact (K.homologyIsoSc' 1 0 1 ((ComplexShape.down _).prev_eq' h10) ((ComplexShape.down _).next_eq' h01))
    ≪≫ shortHomologyRelative _

def oddHomologyRelative :
    (scalarComplex a b M h).homology 1 ≅ ModuleCat.of R
      (RelativeQuotient (scalarOp b M).range (scalarOp a M).ker) := by
  let K := scalarComplex a b M h
  have h10 : (ComplexShape.down (ZMod 2)).Rel 1 0 := by decide
  have h01 : (ComplexShape.down (ZMod 2)).Rel 0 1 := by decide
  exact (K.homologyIsoSc' 0 1 0 ((ComplexShape.down _).prev_eq' h01) ((ComplexShape.down _).next_eq' h10))
    ≪≫ shortHomologyRelative _

include h in
theorem changeAnnihilator : ∀ y : M, ((x*a)*b) • y = 0 := by
  intro y; rw [mul_assoc,mul_smul,h,smul_zero]

include h in
private theorem image_into_kernel :
    (scalarOp a M).range ≤ (scalarOp b M).ker := by
  rintro y ⟨u,rfl⟩
  change b • (a • u) = 0
  rw [←mul_smul,mul_comm b a]; exact h u

private theorem image_scaled_le : (scalarOp (x*a) M).range ≤ (scalarOp a M).range := by
  rintro _ ⟨y,rfl⟩
  exact ⟨x • y,by change a • (x • y) = (x*a) • y; rw [←mul_smul,mul_comm]⟩

private theorem kernel_le_scaled : (scalarOp a M).ker ≤ (scalarOp (x*a) M).ker := by
  intro y hy
  change a • y = 0 at hy
  change (x*a) • y = 0
  rw [mul_smul,hy,smul_zero]

/-- The cokernel of x acting on im(a), with no injectivity hypothesis on x. -/
def scaledImageQuotient :
    RelativeQuotient (scalarOp (x*a) M).range (scalarOp a M).range ≃ₗ[R]
      scalarQuotient x (scalarOp a M).range := by
  apply Submodule.quotEquivOfEq
  ext y
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨(scalarOp a M).rangeRestrict w,Subtype.ext ?_⟩
    change x • (a • w) = y.val
    rw [←mul_smul]; exact hw
  · rintro ⟨w,hw⟩
    obtain ⟨v,hv⟩ := w.property
    refine ⟨v,?_⟩
    change (x*a) • v = y.val
    change a • v = w.val at hv
    rw [mul_smul,hv]
    exact congrArg Subtype.val hw

/-- The other correction is the kernel of x on im(a). -/
def scaledKernelQuotient :
    RelativeQuotient (scalarOp a M).ker (scalarOp (x*a) M).ker ≃ₗ[R]
      scalarKernel x (scalarOp a M).range := by
  let A := scalarOp a M
  let F := scalarOp (x*a) M
  let f : F.ker →ₗ[R] scalarKernel x A.range :=
    (A.rangeRestrict.comp F.ker.subtype).codRestrict _ fun t ↦ by
      apply Subtype.ext
      change x • (a • t.val) = 0
      rw [←mul_smul]; exact t.property
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨m,hm⟩ := z.val.property
    have hzero : x • z.val.val = 0 := congrArg Subtype.val z.property
    refine ⟨⟨m,?_⟩,Subtype.ext (Subtype.ext hm)⟩
    change (x*a) • m = 0
    change a • m = z.val.val at hm
    rw [mul_smul,hm,hzero]
  have e : A.ker.comap F.ker.subtype = f.ker := by
    ext m
    constructor
    · intro hm
      exact Subtype.ext (Subtype.ext hm)
    · intro hm
      exact congrArg (fun z : scalarKernel x A.range ↦ z.val.val) hm
  exact (Submodule.quotEquivOfEq _ _ e).trans (f.quotKerEquivOfSurjective hf)

theorem changed_even_length :
    length R ((scalarComplex (x*a) b M (changeAnnihilator a b x M h)).homology 0) =
      length R (scalarQuotient x (scalarOp a M).range) +
      length R ((scalarComplex a b M h).homology 0) := by
  rw [(evenHomologyRelative (x*a) b M _).toLinearEquiv.length_eq,
    (evenHomologyRelative a b M h).toLinearEquiv.length_eq]
  exact (length_relativeQuotient_chain (image_scaled_le a x M) (image_into_kernel a b M h)).trans
    (congrArg (· + _) (scaledImageQuotient a x M).length_eq)

theorem changed_odd_length :
    length R ((scalarComplex (x*a) b M (changeAnnihilator a b x M h)).homology 1) =
      length R ((scalarComplex a b M h).homology 1) + length R (scalarKernel x (scalarOp a M).range) := by
  rw [(oddHomologyRelative (x*a) b M _).toLinearEquiv.length_eq,
    (oddHomologyRelative a b M h).toLinearEquiv.length_eq]
  have hb : (scalarOp b M).range ≤ (scalarOp a M).ker :=
    image_into_kernel b a M (by simpa [mul_comm] using h)
  exact (length_relativeQuotient_chain hb (kernel_le_scaled a x M)).trans
    (congrArg (_ + ·) (scaledKernelQuotient a x M).length_eq)

theorem scaledFirst_finite
    (hf : ∀ i, IsFiniteLength R ((scalarComplex a b M h).homology i))
    (hker : IsFiniteLength R (scalarKernel x (scalarOp a M).range))
    (hcok : IsFiniteLength R (scalarQuotient x (scalarOp a M).range)) (i : ZMod 2) :
    IsFiniteLength R ((scalarComplex (x*a) b M (changeAnnihilator a b x M h)).homology i) := by
  rw [←length_ne_top_iff]
  rcases twoCases i with rfl|rfl
  · rw [changed_even_length a b x M h]
    exact WithTop.add_ne_top.mpr ⟨length_ne_top_iff.mpr hcok,length_ne_top_iff.mpr (hf 0)⟩
  · rw [changed_odd_length a b x M h]
    exact WithTop.add_ne_top.mpr ⟨length_ne_top_iff.mpr (hf 1),length_ne_top_iff.mpr hker⟩

/-- Stacks' sign convention has positive cokernel and negative kernel when a=0.
Our chain differential in odd degree is multiplication by a; hence its signed
Herbrand index is the negative of the even-minus-odd chain Euler characteristic when both
homologies have finite length. No index interpretation is asserted for infinite length. -/
def herbrand : ℤ := -euler (scalarComplex a b M h)

theorem herbrand_swap (h' : ∀ y : M, (b*a) • y = 0) :
    herbrand a b M h = -herbrand b a M h' := by
  have he := (swapParity M a b h h' ).toLinearEquiv.length_eq
  have ho := (swapParity M b a h' h).toLinearEquiv.length_eq
  unfold herbrand euler
  rw [he,ho]
  omega

private theorem differenceAdd {u v A B : ℕ∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤)
    (ha : A ≠ ⊤) (hb : B ≠ ⊤) :
    -((↑(A+u).toNat : ℤ) - ↑(v+B).toNat) = -((↑u.toNat : ℤ) - ↑v.toNat) -
      ((↑A.toNat : ℤ) - ↑B.toNat) := by
  lift u to ℕ using hu
  lift v to ℕ using hv
  lift A to ℕ using ha
  lift B to ℕ using hb
  change -((↑(A+u) : ℤ) - ↑(v+B)) = -((↑u:ℤ) - ↑v) - ((↑A:ℤ) - ↑B)
  push_cast
  ring

/-- Scaling the first arrow subtracts the one-parameter Koszul index on its *image*.
There is no regularity assumption on x and the module need not have finite length. -/
theorem herbrand_scaledFirst
    (hf : ∀ i, IsFiniteLength R ((scalarComplex a b M h).homology i))
    (hker : IsFiniteLength R (scalarKernel x (scalarOp a M).range))
    (hcok : IsFiniteLength R (scalarQuotient x (scalarOp a M).range)) :
    herbrand (x*a) b M (changeAnnihilator a b x M h) = herbrand a b M h -
      localEquationIndex x (scalarOp a M).range := by
  unfold herbrand euler localEquationIndex
  rw [changed_even_length, changed_odd_length]
  exact differenceAdd (length_ne_top_iff.mpr (hf 0)) (length_ne_top_iff.mpr (hf 1))
    (length_ne_top_iff.mpr hcok) (length_ne_top_iff.mpr hker)

theorem herbrand_scaledSecond
    (hf : ∀ i, IsFiniteLength R ((scalarComplex a b M h).homology i))
    (hker : IsFiniteLength R (scalarKernel x (scalarOp b M).range))
    (hcok : IsFiniteLength R (scalarQuotient x (scalarOp b M).range)) :
    herbrand a (x*b) M (by intro y; rw [mul_left_comm a x b,mul_smul,h,smul_zero]) =
      herbrand a b M h + localEquationIndex x (scalarOp b M).range := by
  have h' : ∀ y : M, (b*a) • y = 0 := by simpa [mul_comm] using h
  have hrev (i : ZMod 2) : IsFiniteLength R ((scalarComplex b a M h').homology i) := by
    rcases twoCases i with rfl|rfl
    · exact (hf 1).of_injective (swapParity M b a h' h).toLinearEquiv.injective
    · exact (hf 0).of_surjective (swapParity M a b h h').toLinearEquiv.surjective
  have h'₁ := herbrand_swap a (x*b) M
    (by intro y; rw [mul_left_comm a x b,mul_smul,h,smul_zero]) (changeAnnihilator b a x M h')
  rw [h'₁,herbrand_scaledFirst b a x M h' hrev hker hcok,herbrand_swap b a M h' h]
  omega

/-- The one-parameter normalization agrees with the canonical local equation index
already used for Cartier divisors in the Chow library. -/
theorem herbrand_zeroLeft (t : R) :
    herbrand 0 t M (by simp) = localEquationIndex t M := by
  let K := scalarComplex 0 t M (by simp)
  have h10 : (ComplexShape.down (ZMod 2)).Rel 1 0 := by decide
  have h01 : (ComplexShape.down (ZMod 2)).Rel 0 1 := by decide
  let D := K.sc' 1 0 1
  let E := K.sc' 0 1 0
  let hD : K.homology 0 ≅ D.homology :=
    K.homologyIsoSc' 1 0 1 ((ComplexShape.down _).prev_eq' h10) ((ComplexShape.down _).next_eq' h01)
  let hE : K.homology 1 ≅ E.homology :=
    K.homologyIsoSc' 0 1 0 ((ComplexShape.down _).prev_eq' h01) ((ComplexShape.down _).next_eq' h10)
  have DF : D.f = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    exact zero_smul R (y : M)
  have EG : E.g = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    exact zero_smul R (y : M)
  have hπ := D.isIso_homologyπ DF
  have hι := E.isIso_homologyι EG
  let e₀ : K.homology 0 ≅ ModuleCat.of R (scalarKernel t M) :=
    hD ≪≫ (@asIso _ _ _ _ D.homologyπ hπ).symm ≪≫ D.moduleCatCyclesIso
  let e₁ : K.homology 1 ≅ ModuleCat.of R (scalarQuotient t M) :=
    hE ≪≫ (@asIso _ _ _ _ E.homologyι hι) ≪≫ E.moduleCatOpcyclesIso
  change -((↑(length R (K.homology 0)).toNat : ℤ) - ↑(length R (K.homology 1)).toNat) = _
  rw [e₀.toLinearEquiv.length_eq,e₁.toLinearEquiv.length_eq]
  unfold localEquationIndex
  change -((↑(length R (scalarKernel t M)).toNat : ℤ) - ↑(length R (scalarQuotient t M)).toNat) =
    ↑(length R (scalarQuotient t M)).toNat - ↑(length R (scalarKernel t M)).toNat
  omega

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex

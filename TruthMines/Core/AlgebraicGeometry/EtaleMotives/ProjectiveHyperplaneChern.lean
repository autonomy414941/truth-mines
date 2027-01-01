/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneEquation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpaceDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.MarkedLineCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleZeroFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorPresentation

/-! # The first Chern class of the hyperplane quotient line

The zero section formula is used with the positive tautological bundle; the
embedded hyperplane carries its actual fundamental cycle. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u

namespace ProjTwist
variable {A σ : Type u} [CommRing A] [IsDomain A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The zero homogeneous ideal is a genuine generic point as soon as a
positive-degree form is nonzero. The structure sheaf is reduced since its
sections embed in products of ordinary localizations of the domain. -/
theorem integral_of_positive_form {d : ℕ} (hd : 0 < d) (a : 𝒜 d) (ha : a.val ≠ 0) :
    IsIntegral (Proj 𝒜) := by
  classical
  let z : ProjectiveSpectrum 𝒜 := ⟨⊥,Ideal.isPrime_bot,fun h ↦ ha <|
    show a.val = 0 from h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd a.prop)⟩
  have hg : closure ({z} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (ProjectiveSpectrum.le_iff_mem_closure 𝒜 z x).mp (show z.asHomogeneousIdeal ≤ _ from bot_le)
  have _ : IrreducibleSpace (Proj 𝒜) := (irreducibleSpace_def _).mpr <|
    show IsIrreducible (Set.univ : Set (ProjectiveSpectrum 𝒜)) from hg ▸ (show IsIrreducible ({z} : Set (ProjectiveSpectrum 𝒜)) from isIrreducible_singleton).closure
  have _ : _root_.AlgebraicGeometry.IsReduced (Proj 𝒜) := ⟨fun U ↦ by
    apply isReduced_of_injective (evaluate 𝒜 (op U))
    intro r s e
    apply Subtype.ext
    funext x
    apply HomogeneousLocalization.val_injective
    exact congrFun e x⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end ProjTwist

namespace ProjectiveSpace
variable (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

instance [Nonempty ι] : IsIntegral (scheme ι k) :=
  ProjTwist.integral_of_positive_form _ Nat.zero_lt_one (coordinate ι k (Classical.arbitrary ι))
    (MvPolynomial.X_ne_zero _)

instance : _root_.AlgebraicGeometry.IsNoetherian (scheme ι k) := noetherianOverField (projection ι k)

omit [Fintype ι] [DecidableEq ι] in
/-- The positive homogeneous section X₀ is not zero, even in relative dimension zero. -/
theorem coordinateSection_ne_zero (i : ι) :
    ProjTwist.polynomialSection (homogeneous k ι) 1 (op ⊤) (coordinate ι k i) ≠ 0 := by
  classical
  let z : ProjectiveSpectrum (homogeneous k ι) :=
    ⟨⊥,Ideal.isPrime_bot,fun e ↦ MvPolynomial.X_ne_zero i <|
      show MvPolynomial.X i = (0 : MvPolynomial ι k) from
        e (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (coordinate ι k i).prop)⟩
  intro e
  have eq := congrArg (fun v : ProjTwist.sections (homogeneous k ι) 1 (op ⊤) ↦ v.val ⟨z,trivial⟩) e
  change algebraMap _ (ProjTwist.fiber (homogeneous k ι) z) (MvPolynomial.X i) = 0 at eq
  apply MvPolynomial.X_ne_zero (R := k) i
  let : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime
  have hi : Function.Injective (algebraMap (MvPolynomial ι k) (ProjTwist.fiber (homogeneous k ι) z)) :=
    IsLocalization.injective (ProjTwist.fiber (homogeneous k ι) z) z.asHomogeneousIdeal.toIdeal.primeCompl_le_nonZeroDivisors
  exact hi (eq.trans (map_zero _).symm)

/-- Identification of the full multiplicity cycle is independent of the
closed presentation chosen by the image construction. -/
theorem closedSubschemeCycle_kernel {T X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    (i : T ⟶ X) [IsClosedImmersion i] :
    letI := noetherian_of_immersion i
    closedSubschemeCycle i.ker =
      cycleExtend (X := T) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle T) :=
  (cycleExtend_fundamental_iso i i.imageι (asIso i.toImage) i.toImage_imageι).symm

omit [DecidableEq ι] in
/-- The first Chow class of the quotient line is the hyperplane with its
fundamental multiplicities, not the negative hyperplane. -/
theorem hyperplane_first_class
    (δ : CycleDimensionFunction (scheme (Option ι) k))
    (b : degreeCycles δ (δ.dim (genericPoint (scheme (Option ι) k))-1))
    (hb : b.val = cycleExtend (X := scheme ι k) (Y := scheme (Option ι) k)
      ⟨hyperplane ι k,(hyperplane ι k).isClosedEmbedding.injective⟩ (fundamentalCycle _)) :
    lineBundleChowClass δ (twistOne_rankOne (Option ι) k) = QuotientAddGroup.mk' _ b := by
  let s := ProjTwist.polynomialSection (homogeneous k (Option ι)) 1 (op ⊤) (coordinate (Option ι) k none)
  have h := lineBundleChowClass_eq_zeroScheme δ (twistOne_rankOne (Option ι) k) s
    (coordinateSection_ne_zero (Option ι) k none)
  refine h.trans (congrArg (QuotientAddGroup.mk' _) (Subtype.ext ?_))
  change closedSubschemeCycle (sectionZeroIdeal (twistOne_rankOne (Option ι) k) s) = b.val
  dsimp only [s]
  rw [hyperplane_zero_ideal,closedSubschemeCycle_kernel,hb]

omit [DecidableEq ι] in
/-- Integral normalization of the quotient-line Chern cap on projective
space, in the form directly usable by flat base change of Chow classes. -/
theorem cap_hyperplane_fundamental (p : ℤ)
    (hd : (CycleDimensionFunction.ofField (projection (Option ι) k)).dim
      (genericPoint (scheme (Option ι) k)) = p+1)
    (a : degreeCycles (.ofField (projection (Option ι) k)) (p+1))
    (ha : a.val = fundamentalCycle (scheme (Option ι) k))
    (b : degreeCycles (.ofField (projection (Option ι) k)) p)
    (hb : b.val = cycleExtend (X := scheme ι k) (Y := scheme (Option ι) k)
      ⟨hyperplane ι k,(hyperplane ι k).isClosedEmbedding.injective⟩ (fundamentalCycle _)) :
    lineBundleCapCycles (.ofField (projection (Option ι) k)) p (twistOne_rankOne (Option ι) k) a =
      QuotientAddGroup.mk' _ b := by
  let δ := CycleDimensionFunction.ofField (projection (Option ι) k)
  let x := genericPoint (scheme (Option ι) k)
  have hp : p = δ.dim x-1 := by change δ.dim x = p+1 at hd; omega
  subst p
  have H := ChowPush.lineBundleCapCycles_integral_fundamental (projection (Option ι) k) _ hd (twistOne_rankOne (Option ι) k)
  have he : a = ⟨pointBasisOne _ x,pointBasisOne_mem_degree δ _ x hd⟩ :=
    Subtype.ext (ha.trans (fundamentalCycle_eq_pointBasisOne _))
  rw [he]
  exact H.trans (hyperplane_first_class ι k δ b hb)

end ProjectiveSpace
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.IntrinsicProjectiveHyperplane
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneChern

/-! # The actual divisor class of a quotient projective subbundle

Over an integral base the kernel generator remains nonzero in the true
symmetric algebra. Thus the kernel hyperplane section does not vanish
identically. Its full fundamental divisor class, with scheme-theoretic
multiplicities, is c₁(O(1)) − c₁(π*L). -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule localBasis)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProjTwist
/-- At the homogeneous generic point of an integral graded ring the
positive-degree polynomial section of a nonzero form cannot vanish. -/
theorem polynomialSection_ne_zero {R σ : Type u} [CommRing R] [IsDomain R] [SetLike σ R] [AddSubgroupClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} (hd : 0 < d) (a : 𝒜 d) (ha : a.val ≠ 0) :
    polynomialSection 𝒜 d (op ⊤) a ≠ 0 := by
  let z : ProjectiveSpectrum 𝒜 := ⟨⊥,Ideal.isPrime_bot,fun h ↦ ha <|
    show a.val = 0 from h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd a.prop)⟩
  intro h
  have eq := congrArg (fun s : sections 𝒜 d (op ⊤) ↦ s.val ⟨z,trivial⟩) h
  change algebraMap R (fiber 𝒜 z) a.val = 0 at eq
  let : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime
  have hi : Function.Injective (algebraMap R (fiber 𝒜 z)) :=
    IsLocalization.injective (fiber 𝒜 z) z.asHomogeneousIdeal.toIdeal.primeCompl_le_nonZeroDivisors
  exact ha (hi (eq.trans (map_zero _).symm))
end ProjTwist

namespace Projectivization.Quotient
open Relative
variable {X : Scheme.{u}} (S : ShortComplex X.Modules) (h : S.ShortExact)
variable {e f : ℕ} (he : HasLocalFrames S.X₂ e) (hf : HasLocalFrames S.X₃ f)
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

private theorem symmetric_injective {R M I : Type u} [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis I R M) :
    Function.Injective (ι R M) := by
  intro x y hxy
  apply b.repr.injective
  ext i
  exact (lift_ι_apply (b.coord i) x).symm.trans <|
    (congrArg (SymmetricAlgebra.lift (b.coord i)) hxy).trans (lift_ι_apply (b.coord i) y)

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
include h in
private theorem nonzeroEquation {U : X.Opens} (L : OpenModuleFrame S.X₁ U)
    (A : Index S.X₂ S.X₃ e f) (ha : A.tgt.val.val ≤ U) [Nontrivial (sectionRing S.X₂ e A.tgt)] :
    (degreeOne S.X₂ e A.tgt (equationVector S L ha)).val ≠ 0 := by
  let _ := h.mono_f
  let G := SheafOfModules.evaluation (R := X.ringCatSheaf) (op A.tgt.val.val)
  have hm : Function.Injective ((G.map S.f).hom) := (ModuleCat.mono_iff_injective _).mp inferInstance
  let a := openFrameEquiv L ha
  let b := localBasis S.X₂ e (le_refl A.tgt)
  intro hz
  have hz' : ι _ _ ((G.map S.f).hom (a 1)) = 0 := hz
  have h0 := symmetric_injective b (hz'.trans (map_zero _).symm)
  have h1 := hm (h0.trans (map_zero _).symm)
  exact one_ne_zero (a.injective (h1.trans (map_zero _).symm))

variable [_root_.AlgebraicGeometry.IsNoetherian (projectivization S.X₂ e he)] [IsIntegral X]

include h hf in
theorem hyperplaneSection_ne_zero (hL : IsRankOneSchemeModule S.X₁)
    (D : SchemeLineInverse ((Scheme.Modules.pullback (projection S.X₂ e he)).obj S.X₁)) :
    D.mapSection (hyperplaneMap S he) ≠ 0 := by
  let _ := h.epi_g
  let x := genericPoint X
  let L := pointFrame hL x
  obtain ⟨_,⟨A,rfl⟩,hA,ha⟩ := Opens.isBasis_iff_nbhd.mp (index_basis he hf) (mem_pointFrame hL x)
  let v := equationVector S L.frame ha
  let a := degreeOne S.X₂ e A.tgt v
  let G := gradedPiece (sectionRing S.X₂ e A.tgt) (sectionModule S.X₂ e A.tgt)
  have : Nonempty A.tgt.val.val := ⟨⟨x,hA⟩⟩
  have : IsDomain (sectionRing S.X₂ e A.tgt) := IsIntegral.component_integral A.tgt.val.val
  have : Module.Free (sectionRing S.X₂ e A.tgt) (sectionModule S.X₂ e A.tgt) :=
    Module.Free.of_basis (localBasis S.X₂ e (le_refl A.tgt))
  let j := chartIn S.X₂ e he A.tgt
  have : _root_.AlgebraicGeometry.IsNoetherian (affineProjectivization (sectionRing S.X₂ e A.tgt) (sectionModule S.X₂ e A.tgt)) :=
    noetherian_of_immersion j
  have : _root_.AlgebraicGeometry.IsNoetherian (Proj G) := noetherian_of_immersion j
  let hB := twist_isLine S.X₂ e he 1
  let pol := ProjTwist.isLine G (degreeOne S.X₂ e A.tgt) (generator_cover _ _) 1
  intro hz
  have hI := hyperplaneIdeal_on_chart S h he hf hL D L.frame A ha
  have hzI := (sectionZeroIdeal_eq_bot_iff (isRankOneSchemeModule_tensor hB D.line) _).mpr hz
  rw [hzI,Scheme.IdealSheafData.comap_bot] at hI
  have hP := (chart_zero_ideal S h he hf L.frame A ha).trans hI.symm
  have hZ := (sectionZeroIdeal_eq_bot_iff pol (ProjTwist.polynomialSection G 1 (op ⊤) a)).mp hP
  exact ProjTwist.polynomialSection_ne_zero G Nat.zero_lt_one a (nonzeroEquation S h L.frame A ha) hZ

/-- On the integral projectivization the fundamental divisor of P(F)
represents the first class of O(1) minus that of the kernel line. -/
theorem hyperplane_first_class [IsIntegral (projectivization S.X₂ e he)]
    (hL : IsRankOneSchemeModule S.X₁) (δ : CycleDimensionFunction (projectivization S.X₂ e he))
    (b : degreeCycles δ (δ.dim (genericPoint (projectivization S.X₂ e he))-1))
    (hb : letI := h.epi_g
      let i := map he hf S.g
      letI := noetherian_of_immersion i
      b.val = cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle _)) :
    lineBundleChowClass δ (twist_isLine S.X₂ e he 1) -
      lineBundleChowClass δ (isRankOneSchemeModule_pullback (projection S.X₂ e he) hL) = QuotientAddGroup.mk' _ b := by
  let _ := h.epi_g
  let A := isRankOneSchemeModule_pullback (projection S.X₂ e he) hL
  let B := twist_isLine S.X₂ e he 1
  let D := schemeLineInverseOf A
  let β := hyperplaneMap S he
  rw [←D.quotient_chowClass δ A B,lineBundleChowClass_eq_zeroScheme δ _ _ (hyperplaneSection_ne_zero S h he hf hL D)]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change closedSubschemeCycle (sectionZeroIdeal _ (D.mapSection β)) = b.val
  rw [hyperplaneIdeal S h he hf hL D,ProjectiveSpace.closedSubschemeCycle_kernel,hb]

end Projectivization.Quotient
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

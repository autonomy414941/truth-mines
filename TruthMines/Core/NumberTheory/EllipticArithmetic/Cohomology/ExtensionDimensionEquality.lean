/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ExtensionDimension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ExtensionSubgroups
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProPDimension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedNeighborhoodContinuity
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimensionFunctorial
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits TopRep
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedNeighborhood
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteSylow
open Topology
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
set_option backward.isDefEq.respectTransparency false

section Helpers
variable {J K : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

abbrev constantPrimeRep (p : ℕ) (J : Type) [Group J] :=
  Rep.trivial ℤ J (ZMod p)

/-- Ordinary continuous cohomology with genuine constant prime-order
coefficients. -/
abbrev constantPrimeCohomology (p : ℕ) (J : Type) [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] (n : ℕ) :=
  continuousCohomology n (discreteTopRep (constantPrimeRep p J))

def constantPrimeCohomologyEquiv (p n : ℕ) (e : J ≃ₜ* K) :
    (constantPrimeCohomology p J n : Type) ≃ₗ[ℤ]
      (constantPrimeCohomology p K n : Type) :=
  continuousGroupRestrictEquiv e.symm (discreteTopRep (constantPrimeRep p J)) n

theorem dimensionExact_of_equiv (p n : ℕ) (e : J ≃ₜ* K)
    (h : ∀ k, HasPCohomologicalDimensionLE p J k ↔ n ≤ k) :
    ∀ k, HasPCohomologicalDimensionLE p K k ↔ n ≤ k := by
  intro k
  exact ⟨fun hK => (h k).mp (hasPCohomologicalDimensionLE_of_equiv p k e.symm hK),
    fun hk => hasPCohomologicalDimensionLE_of_equiv p k e ((h k).mpr hk)⟩

variable [CompactSpace J] [T2Space J]

private theorem constantPrimeH0_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial (constantPrimeCohomology p J 0) := by
  let A : DiscreteContinuousRep J := ⟨constantPrimeRep p J,fun a => IsLocallyConstant.const a⟩
  let e := (((discreteContinuousInvariants J).rightDerivedZeroIsoSelf.app A).symm ≪≫
    discreteContinuousRightDerivedIso J A 0).toLinearEquiv
  let u : (discreteContinuousInvariants J).obj A := ⟨(show ((discreteContinuousInclusion J).obj A : Type) from (1 : ZMod p)),fun g => rfl⟩
  have hu : u ≠ 0 := by
    intro h
    have e : (1 : ZMod p) = 0 := congrArg
      (fun x : (discreteContinuousInvariants J).obj A => (x.val : ZMod p)) h
    exact one_ne_zero e
  exact ⟨⟨e u,e 0,fun h => hu (e.injective h)⟩⟩

/-- Exact ordinary dimension is detected by nonzero top cohomology of
some genuine open subgroup with constant prime-order coefficients. -/
theorem exists_open_top_nontrivial (p n : ℕ) [Fact p.Prime]
    (h : ∀ k, HasPCohomologicalDimensionLE p J k ↔ n ≤ k) :
    ∃ U : OpenSubgroup J, Nontrivial (constantPrimeCohomology p U n) := by
  cases n with
  | zero => exact ⟨⊤,constantPrimeH0_nontrivial p⟩
  | succ n =>
    have hn : ¬ HasPCohomologicalDimensionLE p J n := fun hn => (by omega : ¬ n+1 ≤ n) ((h n).mp hn)
    have h' : ¬ ∀ U : OpenSubgroup J, Subsingleton (constantPrimeCohomology p U (n+1)) :=
      fun h' => hn ((hasPCohomologicalDimensionLE_iff_openSubgroups p n).mpr h')
    push_neg at h'
    obtain ⟨U,hU⟩ := h'
    exact ⟨U,hU⟩

/-- For an actual pro-p group, the top cohomology of the group itself
detects exact finite ordinary dimension. -/
theorem proP_top_nontrivial (p n : ℕ) [Fact p.Prime] (hP : IsProPGroup p J)
    (h : ∀ k, HasPCohomologicalDimensionLE p J k ↔ n ≤ k) :
    Nontrivial (constantPrimeCohomology p J n) := by
  cases n with
  | zero => exact constantPrimeH0_nontrivial p
  | succ n =>
    apply not_subsingleton_iff_nontrivial.mp
    intro hz
    have hn := (hasPCohomologicalDimensionLE_iff_proP_constant p n hP).mpr hz
    exact (by omega : ¬ n+1 ≤ n) ((h n).mp hn)

variable [ZeroDimensionalSpace J]

theorem dimensionExact_open (p n : ℕ) [Fact p.Prime]
    (h : ∀ k, HasPCohomologicalDimensionLE p J k ↔ n ≤ k) (U : OpenSubgroup J) :
    ∀ k, HasPCohomologicalDimensionLE p U k ↔ n ≤ k :=
  fun k => (hasPCohomologicalDimensionLE_iff_open_of_finite p k U
    ⟨n,(h n).mpr le_rfl⟩).symm.trans (h k)

/-- Intrinsic pro-p topology is preserved by actual topological group
equivalence, using the native open-normal quotient test. -/
theorem isProPGroup_of_equiv [CompactSpace K] [T2Space K] [ZeroDimensionalSpace K]
    (p : ℕ) (hJ : IsProPGroup p J) (e : J ≃ₜ* K) : IsProPGroup p K := by
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,fun U => ?_⟩
  let f : J →* K ⧸ U.toSubgroup :=
    (QuotientGroup.mk' U.toSubgroup).comp e.toMulEquiv.toMonoidHom
  letI : DiscreteTopology (K ⧸ U.toSubgroup) := openNormalQuotientDiscrete U
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_continuous _).mpr
    (QuotientGroup.continuous_mk.comp e.continuous_toFun)
  have hs : Function.Surjective f :=
    (QuotientGroup.mk'_surjective U.toSubgroup).comp e.surjective
  exact (locallyConstantImage_isPGroup p hJ f hf).of_surjective f.range.subtype
    (fun y => by obtain ⟨x,rfl⟩ := hs y; exact ⟨⟨f x,⟨x,rfl⟩⟩,rfl⟩)

private def subgroupEqEquiv {S T : Subgroup J} (h : S = T) : S ≃ₜ* T := by
  subst T
  exact ContinuousMulEquiv.refl _

end Helpers

section TopSurjection
variable {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [CompactSpace J] [T2Space J]

/-- The genuine top cohomology functor at an ordinary dimension bound
takes actual coefficient surjections of primary torsion to surjections. -/
theorem topNativeCohomology_surjective (p n : ℕ)
    (hJ : HasPCohomologicalDimensionLE p J n)
    {A B : Rep.{0,0,0} ℤ J} (f : B ⟶ A) (hf : Function.Surjective f.hom)
    (hB : ∀ b : B, IsLocallyConstant (fun g : J => B.ρ g b))
    (ht : ∀ b : B, ∃ r : ℕ, (p^r) • b = 0) :
    Function.Surjective (nativeDiscreteCohomologyMap f n) := by
  letI : Module ℤ (B : Type) := B.hV2
  let W := f.hom.ker.toSubmodule
  let hW : ∀ g : J, W ≤ W.comap (B.ρ g) :=
    fun g b hb => f.hom.ker.apply_mem_toSubmodule g hb
  let K := B.subrepresentation W hW
  letI : Module ℤ (K : Type) := K.hV2
  let ι : K ⟶ B := Rep.ofHom ⟨W.subtype,fun g => by ext x; rfl⟩
  let X : ShortComplex (Rep.{0,0,0} ℤ J) := ShortComplex.mk ι f (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    exact a.prop)
  have hX : X.ShortExact := by
    refine ShortComplex.ShortExact.mk'
      ((forget₂ (Rep ℤ J) (ModuleCat ℤ)).reflects_exact_of_faithful X ?_) ?_ ?_
    · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      intro b
      change f.hom b = 0 ↔ ∃ x : K, x.val = b
      constructor
      · intro h; exact ⟨⟨b,h⟩,rfl⟩
      · rintro ⟨x,rfl⟩; exact x.prop
    · exact (Rep.mono_iff_injective _).2 Subtype.val_injective
    · exact (Rep.epi_iff_surjective _).2 hf
  have hK (x : K) : IsLocallyConstant (fun g : J => K.ρ g x) :=
    IsLocallyConstant.desc _ Subtype.val (hB x.val) Subtype.val_injective
  have htK (x : K) : ∃ r : ℕ, (p^r) • x = 0 := by
    obtain ⟨r,hr⟩ := ht x.val
    exact ⟨r,Subtype.ext hr⟩
  have hz := hJ K hK htK (n+1) (Nat.lt_succ_self n)
  intro y
  exact ((nativeContinuousLongExact hX hB n).2.1 y).1 (hz.elim _ _)

end TopSurjection

section ExtensionEquality
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
  (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]
local instance compactKernel : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
set_option maxHeartbeats 1600000

/-- NSW III.3.3.8, full finite-dimension equality under the classical
top-cohomology finiteness hypothesis on every open subgroup of the
kernel. The statement expresses exact dimension by every bound. -/
theorem extensionDimensionExact (p m n : ℕ) [Fact p.Prime]
    (hNexact : ∀ k, HasPCohomologicalDimensionLE p N k ↔ n ≤ k)
    (hQexact : ∀ k, HasPCohomologicalDimensionLE p (G ⧸ N) k ↔ m ≤ k)
    (hfin : ∀ U : OpenSubgroup N, Finite (constantPrimeCohomology p U n)) :
    ∀ k, HasPCohomologicalDimensionLE p G k ↔ m+n ≤ k := by
  letI : ZeroDimensionalSpace N := subgroup_zeroDimensional N
  letI : ZeroDimensionalSpace (G ⧸ N) := quotient_zeroDimensional N
  have hNdim := (hNexact n).mpr le_rfl
  have hQdim := (hQexact m).mpr le_rfl
  have hdim := extensionDimensionLE N p m n hNdim hQdim
  obtain ⟨U,hU⟩ := exists_open_top_nontrivial p n hNexact
  letI : Finite (constantPrimeCohomology p U n) := hfin U
  obtain ⟨S,hS⟩ := exists_open_intersection N U
  letI : CompactSpace (S : Type) := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  let K := N.subgroupOf S.toSubgroup
  letI : K.Normal := inferInstanceAs ((N.subgroupOf S.toSubgroup).Normal)
  letI : IsClosed (K : Set S) := hN.preimage continuous_subtype_val
  letI : ZeroDimensionalSpace S := subgroup_zeroDimensional S.toSubgroup
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (show IsClosed (K:Set S) from inferInstance).isCompact
  letI : ZeroDimensionalSpace K := subgroup_zeroDimensional K
  let eK : K ≃ₜ* U := (intersectionSwap N S.toSubgroup).trans (subgroupEqEquiv hS)
  have hKexact := dimensionExact_of_equiv p n eK.symm (dimensionExact_open p n hNexact U)
  let T : OpenSubgroup (G ⧸ N) :=
    ⟨(restrictedProjection N S.toSubgroup).range, restrictedProjection_open N S⟩
  letI : ZeroDimensionalSpace (S ⧸ K) := quotient_zeroDimensional K
  let eR : (S ⧸ K) ≃ₜ* T := restrictedProjectionQuotientEquiv N S.toSubgroup S.isClosed
  have hRexact := dimensionExact_of_equiv p m eR.symm (dimensionExact_open p m hQexact T)
  obtain ⟨P,hP⟩ := exists_profiniteSylow (G := (S ⧸ K)) p
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP.1.isCompact
  letI : ZeroDimensionalSpace P := subgroup_zeroDimensional P
  have hPpro : IsProPGroup p P := ((isProPSubgroup_iff_intrinsic p P).mp (hP.isProPSubgroup p)).2
  have hPexact (k : ℕ) : HasPCohomologicalDimensionLE p P k ↔ m ≤ k :=
    (hasPCohomologicalDimensionLE_iff_profiniteSylow p k P hP).symm.trans (hRexact k)
  let L : Subgroup S := P.comap (QuotientGroup.mk' K)
  have hL : IsClosed (L : Set S) := hP.1.preimage QuotientGroup.continuous_mk
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  letI : ZeroDimensionalSpace L := subgroup_zeroDimensional L
  let D := K.subgroupOf L
  letI : D.Normal := inferInstanceAs ((K.subgroupOf L).Normal)
  letI hD : IsClosed (D : Set L) := (show IsClosed (K : Set S) from inferInstance).preimage continuous_subtype_val
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have hKL : K ≤ L := by
    intro x hx
    change (QuotientGroup.mk x : (S ⧸ K)) ∈ P
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem P
  let eD : D ≃ₜ* U := (Subgroup.subgroupOfContinuousMulEquivOfLe hKL).trans eK
  have hDdim : HasPCohomologicalDimensionLE p D n :=
    hasPCohomologicalDimensionLE_of_equiv p n (Subgroup.subgroupOfContinuousMulEquivOfLe hKL).symm
      ((hKexact n).mpr le_rfl)
  letI : ZeroDimensionalSpace (L ⧸ D) := quotient_zeroDimensional D
  let eQ : (L ⧸ D) ≃ₜ* P := (restrictedProjectionQuotientEquiv K L hL).trans
    (subgroupEqEquiv (restrictedProjection_preimage_range K P))
  have hQpro : IsProPGroup p (L ⧸ D) := isProPGroup_of_equiv p hPpro eQ.symm
  have hQ'exact := dimensionExact_of_equiv p m eQ.symm hPexact
  have hQ'dim := (hQ'exact m).mpr le_rfl
  have hQtop := proP_top_nontrivial p m hQpro hQ'exact
  let eU := constantPrimeCohomologyEquiv p n eD
  letI : Finite (constantPrimeCohomology p D n) := Finite.of_injective eU eU.injective
  letI : Nontrivial (constantPrimeCohomology p D n) := by
    obtain ⟨a,b,hab⟩ := hU.exists_pair_ne
    exact ⟨⟨eU.symm a,eU.symm b,fun h => hab (eU.symm.injective h)⟩⟩
  let A : DiscreteContinuousRep L := ⟨constantPrimeRep p L,fun a => IsLocallyConstant.const a⟩
  let B := continuousNormalSubgroupCohomologyRep D A n
  letI : Finite B.obj := inferInstanceAs (Finite (constantPrimeCohomology p D n))
  letI : Nontrivial B.obj := inferInstanceAs (Nontrivial (constantPrimeCohomology p D n))
  have htB (x : B.obj) : p • x = 0 := continuousCohomology_nsmul_eq_zero_of_coeff
    (constantPrimeRep p D) p n (fun a => ZModModule.char_nsmul_eq_zero p a) x
  obtain ⟨f,hf⟩ := finiteProP_trivialQuotient p hQpro B.obj B.property htB
  have hsurj := topNativeCohomology_surjective p m hQ'dim f hf B.property
    (fun b => ⟨1,by simpa using htB b⟩)
  have hTop : ¬ Subsingleton (continuousCohomology m (discreteTopRep B.obj)) := by
    intro hz
    apply (not_subsingleton_iff_nontrivial.mpr hQtop)
    exact ⟨fun x y => by
      obtain ⟨a,rfl⟩ := hsurj x
      obtain ⟨b,rfl⟩ := hsurj y
      exact congrArg _ (hz.elim a b)⟩
  have eTop := (topExtensionCohomologyIso D p m n hDdim hQ'dim A
    (fun a => ⟨1,by simpa using ZModModule.char_nsmul_eq_zero p a⟩)).toLinearEquiv
  intro k
  constructor
  · intro hk
    by_contra! hlt
    have hSdim := hasPCohomologicalDimensionLE_openSubgroup p k hk S
    have hLdim := hasPCohomologicalDimensionLE_closedSubgroup L hL p k hSdim
    have hz := hLdim A.obj A.property
      (fun a => ⟨1,by simpa using ZModModule.char_nsmul_eq_zero p a⟩) (m+n) hlt
    exact hTop ⟨fun a b => eTop.injective (hz.elim _ _)⟩
  · intro hk B hB ht q hq
    exact hdim B hB ht q (lt_of_le_of_lt hk hq)

end ExtensionEquality
end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

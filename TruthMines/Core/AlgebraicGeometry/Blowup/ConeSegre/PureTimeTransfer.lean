/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ProperBlowupDegree
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCycleParts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierZeroFundamental
/-! # Every component meets the complement of the effective exceptional divisor -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open ChowPush
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
open scoped Classical
variable {X : Scheme.{u}}
/-- A point on an arbitrary affine test lies over the center precisely when
its prime contains the actual affine inverse-image ideal. -/
theorem in_support_onSpec {R : CommRingCat.{u}} (I : X.IdealSheafData) (f : Spec R ⟶ X) (p : PrimeSpectrum R) :
    f p ∈ I.support ↔ centerOnSpec I f ≤ p.asIdeal := by
  let J := I.comap f
  have eq : J = Scheme.IdealSheafData.ofIdealTop (Scheme.IdealSheafData.equivOfIsAffine J) :=
    (Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply _).symm
  change p ∈ I.support.preimage f.continuous ↔ _
  rw [←Scheme.IdealSheafData.support_comap]
  change p ∈ (J.support : Set (Spec R)) ↔ _
  rw [eq,Scheme.IdealSheafData.coe_support_ofIdealTop,Spec_zeroLocus]
  change ((Scheme.IdealSheafData.equivOfIsAffine J).comap (Scheme.ΓSpecIso R).inv.hom ≤ p.asIdeal) ↔ _
  have h : (Scheme.IdealSheafData.equivOfIsAffine J).comap (Scheme.ΓSpecIso R).inv.hom = centerOnSpec I f :=
    Ideal.comap_symm (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  rw [h]

/-- An effective Cartier divisor never contains a component of its ambient
scheme; the ambient may contain nilpotents and need not be equidimensional. -/
theorem effective_not_generic (I : X.IdealSheafData) (hI : IsEffectiveCartierIdeal I)
    (z : genericPoints X) : z.val ∉ I.support := by
  obtain ⟨A,hA⟩ := hI
  let i := A.idx z.val
  let j := A.f i
  obtain ⟨p,he⟩ := A.covers z.val
  have hp : coheight (p : Spec (A.X i)) = 0 := (coheight_zero_image_iff j p).mp
    (by rw [he]; exact coheight_eq_zero_of_component_generic z.prop)
  have hmin : p.asIdeal ∈ minimalPrimes (A.X i) := by
    rw [←Ideal.height_eq_zero_iff,idealHeight_eq_coheight]; exact hp
  obtain ⟨a,ha,ea⟩ := hA i
  intro h
  rw [←he] at h
  have hs := (in_support_onSpec I j p).mp h
  rw [ea,Ideal.span_le] at hs
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (hs (Set.mem_singleton a)) hmin ha

/-- Pure dimension is preserved by a flat morphism with pure-dimensional
fibers over an arbitrary pure-dimensional base, without assuming the base
irreducible or reduced. -/
theorem pureFieldDimension_flat {Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [LocallyOfFiniteType g]
    {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    {m r : ℕ} (hm : PureFieldDimension s m) (hr : FibersOfPureDimension g r) :
    PureFieldDimension (g ≫ s) (m+r) := by
  intro z
  have hz := coheight_eq_zero_of_component_generic z.prop
  have hg : g z.val ∈ genericPoints X := (mem_genericPoints_iff_coheight_zero _).mpr
    (le_antisymm ((image_coheight_le_of_flat g z.val).trans hz.le) bot_le)
  let w := g.asFiber z.val
  have hw : w ∈ genericPoints (g.fiber (g z.val)) := (mem_genericPoints_iff_coheight_zero w).mpr
    (coheight_zero_of_image (g.fiberι (g z.val)) w (by simpa only [w,Scheme.Hom.fiberι_asFiber] using hz))
  have hd := fieldDimension_at_fiber_component g s hr (g z.val) ⟨w,hw⟩
  simpa only [w,Scheme.Hom.fiberι_asFiber,hm ⟨_,hg⟩,Nat.cast_add] using hd
namespace AtInfinity
open ChowPush.ProjectiveLine
/-- On every irreducible component of affine time, polynomial time is regular,
irrespective of nilpotents or embedded components in the base. -/
theorem component_outside_axis_center (I : X.IdealSheafData)
    (z : genericPoints 𝔸(PUnit.{u+1}; X)) : z.val ∉ (I.map (axisZero X)).support := by
  let p := 𝔸(PUnit.{u+1}; X) ↘ X
  obtain ⟨A,hA,hx,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show p z.val ∈ (⊤ : X.Opens) from trivial)
  let U : X.affineOpens := ⟨A,hA⟩
  let v := AffineSpace.map PUnit.{u+1} hA.fromSpec
  let e := nativeAffineIso Γ(X,A) PUnit.{u+1}
  obtain ⟨y,hy⟩ : z.val ∈ Set.range v := by
    rw [range_of_pullback_square (AffineSpace.isPullback_map (n := PUnit.{u+1}) hA.fromSpec),hA.range_fromSpec]
    exact hx
  let q := e.hom y
  have hq : ambientTimeChart U q = z.val := by
    change v (e.inv (e.hom y)) = z.val
    simpa only [Scheme.hom_inv_apply] using hy
  let : IsOpenImmersion (ambientTimeChart U) := ambientTimeChart_open U
  have hc : coheight q = 0 := (coheight_zero_image_iff (ambientTimeChart U) q).mp
    (hq.symm ▸ coheight_eq_zero_of_component_generic z.prop)
  have hm : q.asIdeal ∈ minimalPrimes (Polynomial Γ(X,A)) := by
    rw [←Ideal.height_eq_zero_iff,idealHeight_eq_coheight]; exact hc
  intro bad
  have incl := (in_support_onSpec _ (ambientTimeChart U) q).mp (hq.symm ▸ bad)
  rw [ambientTimeChart_center,center,sup_le_iff] at incl
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
    (incl.2 (Ideal.subset_span (Set.mem_singleton Polynomial.X))) hm Polynomial.X_mem_nonZeroDivisors
end AtInfinity

/-- Every generic point of the blowup itself maps to the complement of the
center, even when that center contains whole components of the base. -/
theorem generic_projection_outside (I : X.IdealSheafData) (z : genericPoints (scheme I)) :
    projection I z.val ∉ I.support := by
  have h := effective_not_generic _ (exceptional_ideal_effective I) z
  rwa [Scheme.IdealSheafData.support_comap] at h

/-- Where the blowup is an isomorphism, genericity and residue transcendence
degree agree with those of the base. Thus a pure base has a pure blowup. -/
theorem pureFieldDimension_blowup (I : X.IdealSheafData) {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [LocallyOfFiniteType (projection I)]
    {d : ℕ} (hd : PureFieldDimension s d) : PureFieldDimension (projection I ≫ s) d := by
  intro z
  let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
  let p := projection I
  let a := pullback.fst p U.ι
  let b := pullback.snd p U.ι
  let : IsIso b := isIso_off_center I U (fun y ↦ y.prop)
  have hr : Set.range a = p ⁻¹' Set.range U.ι := range_of_pullback_square (IsPullback.of_hasPullback p U.ι)
  obtain ⟨w,hw⟩ := hr.ge (show z.val ∈ p ⁻¹' Set.range U.ι from ⟨⟨p z.val,generic_projection_outside I z⟩,rfl⟩)
  have hg : coheight w = 0 := (coheight_zero_image_iff a w).mp
    (hw.symm ▸ coheight_eq_zero_of_component_generic z.prop)
  have hbg : U.ι (b w) ∈ genericPoints X := (mem_genericPoints_iff_coheight_zero _).mpr
    ((coheight_zero_image_iff U.ι (b w)).mpr ((coheight_zero_image_iff b w).mpr hg))
  change (CycleDimensionFunction.ofField (p ≫ s)).dim z.val = _
  rw [←hw]
  have hcomp : a ≫ p ≫ s = b ≫ U.ι ≫ s := (IsPullback.of_hasPullback p U.ι).w_assoc s
  have ha := congrArg (fun D : CycleDimensionFunction (pullback p U.ι) ↦ D.dim w) (ofField_onOpen a (p ≫ s))
  have hb := congrArg (fun D : CycleDimensionFunction (pullback p U.ι) ↦ D.dim w) (ofField_onOpen b (U.ι ≫ s))
  have hc := congrArg (fun D : CycleDimensionFunction U ↦ D.dim (b w)) (ofField_onOpen U.ι s)
  change (CycleDimensionFunction.ofField (p ≫ s)).dim (a w) = (CycleDimensionFunction.ofField (a ≫ p ≫ s)).dim w at ha
  have hwf := congrArg (fun D : CycleDimensionFunction (pullback p U.ι) ↦ D.dim w) (ofField_congr hcomp)
  exact ha.trans (hwf.trans (hb.symm.trans (hc.symm.trans (hd ⟨_,hbg⟩))))

open Classical in
private theorem overPush_fundamental_zero_if {T Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Y]
    (f : T ⟶ Y) [IsProper f] {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (y : Y) (h : ∀ z : genericPoints T,f z.val ≠ y) :
    overPush f s (fundamentalCycle T) y = 0 := by
  change (∑ᶠ z ∈ f ⁻¹' {y}, fundamentalCycle T z * _) = 0
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro z hz
  rw [fundamentalCycle_apply,ite_eq_right (fun hg ↦ h ⟨z,hg⟩ hz),zero_mul]

private theorem push_fundamental_iso_cycle {T Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Y]
    (f : T ⟶ Y) [IsIso f] {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    overPush f s (fundamentalCycle T) = fundamentalCycle Y := by
  change AlgebraicCycle.map f (CycleDimensionFunction.ofField (f ≫ s)).dim
    (CycleDimensionFunction.ofField s).dim (fundamentalCycle T) = fundamentalCycle Y
  rw [←ofField_onClosed f s]
  change AlgebraicCycle.map f ((CycleDimensionFunction.ofField s).dim ∘ f)
    (CycleDimensionFunction.ofField s).dim (fundamentalCycle T) = _
  rw [closedCyclePush_eq_extend]
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  exact (cycleExtend_apply_image ⟨f,f.isClosedEmbedding.injective⟩ _ x).trans
    (fundamentalCycle_iso_apply (asIso f) x).symm

/-- The fundamental cycle of the blowup pushes back to that of the base
provided the centre misses the generic point of every component. Both
schemes may have nilpotents and several components. -/
theorem projection_push_all_components (I : X.IdealSheafData) [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian (scheme I)] [IsProper (projection I)]
    {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hI : ∀ z : genericPoints X,z.val ∉ I.support) :
    overPush (projection I) s (fundamentalCycle _) = fundamentalCycle X := by
  classical
  let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
  let p := projection I
  let a := pullback.fst p U.ι
  let b := pullback.snd p U.ι
  let : IsIso b := isIso_off_center I U (fun z ↦ z.prop)
  let := noetherian_of_immersion U.ι
  let := noetherian_of_immersion a
  have H := properFlat_cycle_square (IsPullback.of_hasPullback p U.ι).flip s (fundamentalCycle (scheme I))
  change overPush b (U.ι ≫ s) (fiberPullCycle a (fundamentalCycle _)) =
    fiberPullCycle U.ι (overPush p s (fundamentalCycle _)) at H
  rw [fiberPullCycle_fundamental,push_fundamental_iso_cycle] at H
  ext x
  by_cases h : x ∈ I.support
  · rw [overPush_fundamental_zero_if p s x (fun z ez ↦ generic_projection_outside I z (ez ▸ h)),
      fundamentalCycle_apply,ite_eq_right (fun hz ↦ hI ⟨x,hz⟩ h)]
  · let z : U := ⟨x,h⟩
    have h1 := congrArg (fun c : AlgebraicCycle U ℤ ↦ c z) H
    have h2 := congrArg (fun c : AlgebraicCycle U ℤ ↦ c z) (fiberPullCycle_fundamental U.ι)
    rw [fiberPullCycle_apply_open] at h1 h2
    exact h1.symm.trans h2.symm

private theorem overPush_iso_injective {T Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Y]
    (f : T ⟶ Y) [IsIso f] {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    Function.Injective (overPush f s) := by
  intro u v e
  change AlgebraicCycle.map f (CycleDimensionFunction.ofField (f ≫ s)).dim
    (CycleDimensionFunction.ofField s).dim u = AlgebraicCycle.map f _ _ v at e
  rw [←ofField_onClosed f s] at e
  change AlgebraicCycle.map f ((CycleDimensionFunction.ofField s).dim ∘ f) _ u =
    AlgebraicCycle.map f ((CycleDimensionFunction.ofField s).dim ∘ f) _ v at e
  rw [closedCyclePush_eq_extend,closedCyclePush_eq_extend] at e
  ext x
  have h := congrArg (fun c : AlgebraicCycle Y ℤ ↦ c (f x)) e
  let i : T ↪ Y := ⟨f,f.isClosedEmbedding.injective⟩
  exact (cycleExtend_apply_image i u x).symm.trans (h.trans (cycleExtend_apply_image i v x))

/-- On cycles whose coefficients agree on the exceptional boundary, the
proper direct image along the blowup detects equality, because the remaining
open square is an isomorphism before passage to rational equivalence. -/
theorem eq_of_projection_push (I : X.IdealSheafData) [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian (scheme I)] [IsProper (projection I)]
    {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    {c e : AlgebraicCycle (scheme I) ℤ} (h : overPush (projection I) s c = overPush (projection I) s e)
    (hb : ∀ z : scheme I, projection I z ∈ I.support → c z = e z) : c = e := by
  let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
  let p := projection I
  let a := pullback.fst p U.ι
  let b := pullback.snd p U.ι
  let : IsIso b := isIso_off_center I U (fun z ↦ z.prop)
  let := noetherian_of_immersion U.ι
  let := noetherian_of_immersion a
  have eqn (x : AlgebraicCycle (scheme I) ℤ) :
      overPush b (U.ι ≫ s) (fiberPullCycle a x) = fiberPullCycle U.ι (overPush p s x) :=
    properFlat_cycle_square (IsPullback.of_hasPullback p U.ι).flip s x
  have he := overPush_iso_injective b (U.ι ≫ s) ((eqn c).trans ((congrArg (fiberPullCycle U.ι) h).trans (eqn e).symm))
  ext z
  by_cases hz : p z ∈ I.support
  · exact hb z hz
  · have hr : Set.range a = p ⁻¹' Set.range U.ι := range_of_pullback_square (IsPullback.of_hasPullback p U.ι)
    obtain ⟨w,hw⟩ := hr.ge (show z ∈ p ⁻¹' Set.range U.ι from ⟨⟨p z,hz⟩,rfl⟩)
    have hw' := congrArg (fun y : AlgebraicCycle (pullback p U.ι) ℤ ↦ y w) he
    simpa only [fiberPullCycle_apply_open,hw] using hw'

private theorem overPush_comp_actual {A B D : Scheme.{u}} [AlgebraicGeometry.IsNoetherian A]
    [AlgebraicGeometry.IsNoetherian B] [AlgebraicGeometry.IsNoetherian D] (g : A ⟶ B) (h : B ⟶ D) [IsProper g] [IsProper h]
    {k : Type u} [Field k] (s : D ⟶ Spec (.of k)) [LocallyOfFiniteType s] (c : AlgebraicCycle A ℤ) :
    overPush h s (overPush g (h ≫ s) c) = overPush (g ≫ h) s c := by
  have H := nativePushHom_comp_ofField g h s c
  dsimp only [overPush]
  rw [ofField_congr (Category.assoc g h s)]
  exact H

namespace AtInfinity
variable {Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) [IsProper f]
local notation "L" => I.map (axisZero X)
local notation "L'" => (I.comap f).map (axisZero Y)
local notation "v" => affineTimeMap f
local notation "F" => affineTimeBlowupMap I f
abbrev affineTimeBase (T : Scheme.{u}) := 𝔸(PUnit.{u+1}; T) ↘ T
local notation "a" => affineTimeBase X
local notation "b" => affineTimeBase Y
set_option maxHeartbeats 300000 in
/-- A proper map which carries the fundamental cycle with multiplicity d
induces the same equality on the genuinely blown-up time families. No
separability, reducedness or flatness is assumed. -/
theorem affineTimeBlowupMap_push
    {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (c d : ℕ) (hd : letI := noetherianOverField s
              letI := noetherianOverField (f ≫ s)
              c • overPush f s (fundamentalCycle Y) = d • fundamentalCycle X) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField (a ≫ s)
    letI := noetherianOverField (b ≫ f ≫ s)
    letI := noetherianProjectionProper L
    letI := noetherianProjectionProper L'
    letI := noetherianOverField (projection L ≫ a ≫ s)
    letI := noetherianOverField (projection L' ≫ b ≫ f ≫ s)
    letI := affineTimeBlowupMap_proper I f
    c • overPush F (projection L ≫ a ≫ s) (fundamentalCycle _) = d • fundamentalCycle _ := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField (a ≫ s)
  let := noetherianOverField (b ≫ f ≫ s)
  let := noetherianProjectionProper L
  let := noetherianProjectionProper L'
  let := noetherianOverField (projection L ≫ a ≫ s)
  let := noetherianOverField (projection L' ≫ b ≫ f ≫ s)
  let := affineTimeBlowupMap_proper I f
  apply eq_of_projection_push L (a ≫ s)
  · let P := projection L'
    let Q := projection L
    let t := a ≫ s
    have eq : F ≫ Q = P ≫ v := affineTimeBlowupMap_projection I f
    have pushCongr {g h : scheme L' ⟶ 𝔸(PUnit.{u+1}; X)} [IsProper g] [IsProper h] (e : g = h) :
        overPush g t (fundamentalCycle _) = overPush h t (fundamentalCycle _) := by subst h; rfl
    have transport : overPush Q t (overPush F (Q ≫ t) (fundamentalCycle _)) =
        overPush v t (fundamentalCycle _) := calc
      _ = overPush (F ≫ Q) t (fundamentalCycle _) := overPush_comp_actual F Q t _
      _ = overPush (P ≫ v) t (fundamentalCycle _) := pushCongr (g := F ≫ Q) (h := P ≫ v) eq
      _ = overPush v t (overPush P (v ≫ t) (fundamentalCycle _)) := (overPush_comp_actual P v t _).symm
      _ = overPush v t (fundamentalCycle _) := congrArg (overPush v t) (projection_push_all_components L' (v ≫ t) (component_outside_axis_center (I.comap f)))
    rw [map_nsmul,transport,axis_push_fundamental f s c d hd,map_nsmul,
      projection_push_all_components L t (component_outside_axis_center I)]
  · intro x hx
    have h₁ : ∀ y : genericPoints (scheme L'),F y.val ≠ x := by
      intro y he
      have hp := congrArg (fun m : scheme L' ⟶ 𝔸(PUnit.{u+1}; X) ↦ m y.val) (affineTimeBlowupMap_projection I f)
      change projection L (F y.val) = v (projection L' y.val) at hp
      have hy := generic_projection_outside L' y
      apply hy
      have hsupport := congrArg (fun J : (𝔸(PUnit.{u+1}; Y)).IdealSheafData ↦ J.support) (axisCenter_baseChange I f)
      rw [Scheme.IdealSheafData.support_comap] at hsupport
      exact (show projection L' y.val ∈ (L).support.preimage (v).continuous from
        (show v (projection L' y.val) ∈ (L).support from hp ▸ he.symm ▸ hx)) |> fun h ↦ hsupport ▸ h
    have h₂ : x ∉ genericPoints (scheme L) := fun hh ↦ generic_projection_outside L ⟨x,hh⟩ hx
    change c • (overPush F (projection L ≫ a ≫ s) (fundamentalCycle _) x) =
      d • (fundamentalCycle (scheme L) x)
    rw [overPush_fundamental_zero_if F _ x h₁,fundamentalCycle_apply,ite_eq_right h₂,smul_zero,smul_zero]
end AtInfinity

end TruthMines.Core.AlgebraicGeometry.Blowup
end

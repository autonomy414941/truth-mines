module
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Unramified.LocalRing
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrimeDivisorChowClass
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselizationColimit
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.Submodule
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit

/-! # RegularCurveGerms

Local rings and strict henselizations of regular integral curves. The DVR assertion is deduced from affine étale neighborhoods and uniformizer factorization, not postulated.
-/

@[expose] public section
noncomputable section

section
open IsLocalRing
open scoped nonZeroDivisors
set_option maxHeartbeats 50000
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalEtaleDvr
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  (t : R) (ht : maximalIdeal R = Ideal.span {t})

include ht in
theorem exists_unit_mul_pow {x : R} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ u : Rˣ, x = t^n * u.val := by
  classical
  have hex : ∃ n : ℕ, x ∉ maximalIdeal R ^ (n+1) := by
    by_contra! h
    have hmem : x ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
      rw [Submodule.mem_iInf]
      intro n
      cases n with
      | zero => simp
      | succ n => exact h n
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hmem
    exact hx (Ideal.mem_bot.mp hmem)
  let n := Nat.find hex
  have hn : x ∉ maximalIdeal R ^ (n+1) := Nat.find_spec hex
  have hprev : x ∈ maximalIdeal R ^ n := by
    cases he : n with
    | zero => simp
    | succ j =>
      by_contra h
      have hmin := Nat.find_min' hex h
      change n ≤ j at hmin
      omega
  have hspan : maximalIdeal R ^ n = Ideal.span {t^n} := by
    rw [ht, Ideal.span_singleton_pow]
  have hdvd : t^n ∣ x := Ideal.mem_span_singleton.mp (hspan ▸ hprev)
  obtain ⟨b,hb⟩ := hdvd
  have hbu : IsUnit b := by
    by_contra h
    have hmem : b ∈ maximalIdeal R := by simpa [mem_maximalIdeal,mem_nonunits_iff] using h
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (ht ▸ hmem)
    apply hn
    rw [ht,Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨c,?_⟩
    rw [hb,hc,pow_succ,mul_assoc]
  obtain ⟨u,rfl⟩ := hbu
  exact ⟨n,u,hb⟩

include ht in
theorem isDomain_of_regular_uniformizer (hreg : t ∈ R⁰) : IsDomain R := by
  haveI : NoZeroDivisors R := ⟨by
    intro a b h
    by_contra! hn
    obtain ⟨n,u,hu⟩ := exists_unit_mul_pow t ht hn.1
    obtain ⟨m,v,hv⟩ := exists_unit_mul_pow t ht hn.2
    have hp : t^(n+m) ∈ R⁰ := pow_mem hreg _
    have huv : (u*v : Rˣ).val = 0 := (mem_nonZeroDivisors_iff_left.mp hp) _ (by
      rw [pow_add,Units.val_mul]
      rw [hu,hv] at h
      convert h using 1 <;> ring)
    exact (Units.ne_zero (u*v)) huv⟩
  exact NoZeroDivisors.to_isDomain R

section LocalExtension
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]

theorem localField_of_unramified (hA : IsField A) : IsField B := by
  apply (isField_iff_maximalIdeal_eq (R:=B)).2
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R:=A) (S:=B),
    (isField_iff_maximalIdeal_eq (R:=A)).1 hA, Ideal.map_bot]

theorem localDvr_of_flat_unramified [IsDomain A] [IsDiscreteValuationRing A]
    [Module.Flat A B] :
    ∃ h : IsDomain B, @IsDiscreteValuationRing B _ h := by
  obtain ⟨t,ht⟩ := (inferInstance : (maximalIdeal A).IsPrincipal)
  have ht0 : t ≠ 0 := by
    intro hz
    apply IsDiscreteValuationRing.not_isField A
    apply (isField_iff_maximalIdeal_eq (R:=A)).2
    simp [ht,hz]
  have hBspan : maximalIdeal B = Ideal.span {algebraMap A B t} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R:=A) (S:=B),
      ht,Ideal.map_span,Set.image_singleton]
  have hflat : IsSMulRegular B t :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=B)
      (mem_nonZeroDivisors_iff_ne_zero.mpr ht0)
  have hreg : algebraMap A B t ∈ B⁰ := (mem_nonZeroDivisors_iff_left).mpr (by
    intro x hx
    apply hflat
    simpa [Algebra.smul_def] using hx)
  letI hB : IsDomain B := isDomain_of_regular_uniformizer (algebraMap A B t) hBspan hreg
  have hne : algebraMap A B t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hreg
  have hf : ¬IsField B := by
    intro hb
    have hm := (isField_iff_maximalIdeal_eq (R:=B)).1 hb
    have hm' : algebraMap A B t ∈ maximalIdeal B := hBspan.symm ▸ Ideal.subset_span (by simp)
    rw [hm,Ideal.mem_bot] at hm'
    exact hne hm'
  refine ⟨hB,((IsDiscreteValuationRing.TFAE B hf).out 5 1).mp ?_⟩
  exact ⟨⟨algebraMap A B t,hBspan⟩⟩
end LocalExtension

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalEtaleDvr
end

section
open _root_.AlgebraicGeometry CategoryTheory Order TopologicalSpace IsLocalRing
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
  (hd : krullDim X = 1)
include hd in
theorem coheight_one {x : X} (hx : x ≠ genericPoint X) : coheight x = 1 := by
  have hlt : x < genericPoint X := lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ x)))
    (fun h => hx ((Scheme.le_iff_specializes.mp h).antisymm
      ((genericPoint_spec X).specializes (Set.mem_univ x))).eq)
  have h₁ := Order.coheight_add_one_le hlt
  rw [generic_coheight_zero] at h₁
  have h₂ := Order.coheight_le_krullDim x
  rw [hd] at h₂
  exact le_antisymm (WithBot.coe_le_coe.mp h₂) (by simpa using h₁)

include hd in
theorem closed_of_ne_generic {x : X} (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  apply isClosed_of_closure_subset
  intro z hz
  have h := specializes_iff_mem_closure.mpr hz
  have hzg : z ≠ genericPoint X := by
    intro he
    subst z
    exact hx (h.antisymm ((genericPoint_spec X).specializes (Set.mem_univ x))).eq
  exact Set.mem_singleton_iff.mpr (heightOne_specializes_heightOne
    (coheight_one hd hx) (coheight_one hd hzg) h)

include hd in
theorem generic_not_closed : ¬IsClosed ({genericPoint X} : Set X) := by
  intro h
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  rw [h.closure_eq] at hcl
  haveI : Subsingleton X := ⟨fun x y => by
    have hx : x ∈ ({genericPoint X} : Set X) := hcl.symm ▸ Set.mem_univ x
    have hy : y ∈ ({genericPoint X} : Set X) := hcl.symm ▸ Set.mem_univ y
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm⟩
  rw [Order.krullDim_eq_zero] at hd
  norm_num at hd

include hd in
theorem closed_iff {x : X} : IsClosed ({x} : Set X) ↔ x ≠ genericPoint X :=
  ⟨fun h he => generic_not_closed hd (he ▸ h), closed_of_ne_generic hd⟩

include hd in
theorem stalk_dvr (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) {x : X}
    (hx : x ≠ genericPoint X) : IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have hm : ringKrullDim (X.presheaf.stalk x) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight,coheight_one hd hx]
    rfl
  have hf : ¬IsField (X.presheaf.stalk x) := by
    intro h
    rw [ringKrullDim_eq_zero_of_isField h] at hm
    norm_num at hm
  exact ((IsDiscreteValuationRing.TFAE _ hf).out 6 1).mp
    (by
      have h := (IsRegularLocalRing.iff_finrank_cotangentSpace _).1 (hreg x)
      rw [hm] at h
      exact_mod_cast h)

theorem stalk_generic_field : IsField (X.presheaf.stalk (genericPoint X)) := by
  change IsField X.functionField
  exact Field.toIsField _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing
open scoped nonZeroDivisors
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselDvr

private theorem domain_of_factorization {R : Type*} [CommRing R] [IsLocalRing R]
    (t : R) (hreg : t ∈ R⁰)
    (hfac : ∀ x : R, x ≠ 0 → ∃ (n : ℕ) (u : Rˣ), x = t^n * u.val) : IsDomain R := by
  haveI : NoZeroDivisors R := ⟨by
    intro a b h
    by_contra! hn
    obtain ⟨n,u,hu⟩ := hfac a hn.1
    obtain ⟨m,v,hv⟩ := hfac b hn.2
    have hp : t^(n+m) ∈ R⁰ := pow_mem hreg _
    have huv : (u*v : Rˣ).val = 0 := (mem_nonZeroDivisors_iff_left.mp hp) _ (by
      rw [pow_add,Units.val_mul]
      rw [hu,hv] at h
      convert h using 1 <;> ring)
    exact (Units.ne_zero (u*v)) huv⟩
  exact NoZeroDivisors.to_isDomain R

private theorem principal_of_factorization {R : Type*} [CommRing R] (t : R)
    (hfac : ∀ x : R, x ≠ 0 → ∃ (n : ℕ) (u : Rˣ), x = t^n * u.val) : IsPrincipalIdealRing R := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · subst I
    infer_instance
  have he : ∃ n : ℕ, t^n ∈ I := by
    have hx : ∃ x : R, x ∈ I ∧ x ≠ 0 := by
      by_contra! h
      apply hI
      exact le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le
    obtain ⟨x,hx,hx₀⟩ := hx
    obtain ⟨n,u,hu⟩ := hfac x hx₀
    exact ⟨n,(I.mul_unit_mem_iff_mem u.isUnit).mp (hu ▸ hx)⟩
  let n := Nat.find he
  refine ⟨t^n,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Nat.find_spec he)))⟩
  intro x hx
  by_cases hx₀ : x = 0
  · simp [hx₀]
  obtain ⟨m,u,hu⟩ := hfac x hx₀
  have hm : t^m ∈ I := (I.mul_unit_mem_iff_mem u.isUnit).mp (hu ▸ hx)
  have hnm : n ≤ m := Nat.find_min' he hm
  apply Ideal.mem_span_singleton.mpr
  refine ⟨t^(m-n)*u.val,?_⟩
  rw [hu,← mul_assoc,← pow_add,Nat.add_sub_of_le hnm]

private theorem factor_etale_local_image
    {R A S k : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [CommRing S] [Field k]
    (f : R →+* A) (j : A →+* S) (e : A →+* k)
    (hf : f.Etale) (hflat : f.Flat)
    (hj : ∀ a : A, e a ≠ 0 → IsUnit (j a))
    (hlocal : IsLocalHom (j.comp f))
    (t : R) (ht : maximalIdeal R = Ideal.span {t})
    (b : A) (hb : j b ≠ 0) :
    ∃ (n : ℕ) (u : Sˣ), j b = (j (f t))^n * u.val := by
  let p : Ideal A := RingHom.ker e
  letI : p.IsPrime := RingHom.ker_isPrime e
  let B := Localization.AtPrime p
  letI : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B p
  letI : Algebra R A := f.toAlgebra
  haveI : Algebra.Etale R A := hf
  haveI : Module.Flat R A := hflat
  haveI : Module.Flat A B := IsLocalization.flat B p.primeCompl
  haveI : Module.Flat R B := Module.Flat.trans R A B
  haveI : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization B p.primeCompl
  haveI : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R A B
  haveI : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.of_isLocalization p.primeCompl
  haveI : Algebra.FormallyUnramified R B := Algebra.FormallyUnramified.comp R A B
  haveI : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing R B
  have hunit (a : p.primeCompl) : IsUnit (j a.val) := hj a.val a.property
  let l : B →+* S := IsLocalization.lift (S:=B) (M:=p.primeCompl) (g:=j) hunit
  have hl (a : A) : l (algebraMap A B a) = j a := IsLocalization.lift_eq hunit a
  have hcomp : l.comp (algebraMap R B) = j.comp f := by
    ext a
    rw [RingHom.comp_apply,IsScalarTower.algebraMap_apply R A B,hl]
    rfl
  letI : IsLocalHom (l.comp (algebraMap R B)) := hcomp.symm ▸ hlocal
  letI : IsLocalHom (algebraMap R B) := isLocalHom_of_comp (algebraMap R B) l
  obtain ⟨hB,hD⟩ := TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalEtaleDvr.localDvr_of_flat_unramified R B
  letI : IsDomain B := hB
  letI : IsDiscreteValuationRing B := hD
  have hBspan : maximalIdeal B = Ideal.span {algebraMap R B t} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R:=R) (S:=B),
      ht,Ideal.map_span,Set.image_singleton]
  have hnz : algebraMap A B b ≠ 0 := by
    intro h
    apply hb
    rw [← hl,h,map_zero]
  obtain ⟨n,u,hu⟩ := TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalEtaleDvr.exists_unit_mul_pow (algebraMap R B t) hBspan hnz
  refine ⟨n,Units.map l.toMonoidHom u,?_⟩
  have HH := congrArg l hu
  rw [hl,map_mul,map_pow] at HH
  have htl : l (algebraMap R B t) = j (f t) :=
    congrArg (fun q : R →+* S => q t) hcomp
  rw [htl] at HH
  exact HH

section Strict
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (t : R) (ht : maximalIdeal R = Ideal.span {t})

include ht in
theorem strictFactorization {x : strictHenselization R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : (strictHenselization R)ˣ), x = (baseMap R t)^n * u.val := by
  obtain ⟨V,v,b,hb⟩ := (Φ (geometricClosedPoint R)).toPresheafFiber_jointly_surjective
    (P:=structurePresheaf (Spec (.of R))) x
  obtain ⟨W,g,w,hW,hgw⟩ := affineRefine R v
  letI : IsAffine W.left := hW
  let b' : Γ(W.left,⊤) := (structurePresheaf (Spec (.of R))).map g.op b
  have hb' : stageGerm R w b' = x := by
    change ((structurePresheaf (Spec (.of R))).map g.op ≫ stageGerm R w) b = x
    rw [Point.toPresheafFiber_w,hgw,hb]
  have hcomp := stageGerm_comp R w
  let hlocal : IsLocalHom ((stageGerm R w).hom.comp (stageBase R W).hom) :=
    hcomp.symm ▸ baseMapLocal R
  obtain ⟨n,u,hu⟩ := factor_etale_local_image (stageBase R W).hom (stageGerm R w).hom
    (evalNeighborhood (geometricClosedPoint R) w).hom
    (stageBase_etale R W) (stageBase_flat R W)
    (fun a ha => evalNeighborhood_nonzero_unit (geometricClosedPoint R) w a ha)
    hlocal t ht b' (hb'.symm ▸ hx)
  refine ⟨n,u,?_⟩
  rw [← hb',hu]
  change ((stageGerm R w).hom.comp (stageBase R W).hom t)^n * u.val = _
  rw [hcomp]

theorem strictDvr : ∃ h : IsDomain (strictHenselization R),
    @IsDiscreteValuationRing (strictHenselization R) _ h := by
  obtain ⟨t,ht⟩ := (inferInstance : (maximalIdeal R).IsPrincipal)
  have ht₀ : t ≠ 0 := by
    intro h
    apply IsDiscreteValuationRing.not_a_field R
    simp [ht,h]
  letI : Algebra R (strictHenselization R) := (baseMap R).hom.toAlgebra
  letI : Module.Flat R (strictHenselization R) := baseMap_flat R
  have hflat : IsSMulRegular (strictHenselization R) t :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=strictHenselization R)
      (mem_nonZeroDivisors_iff_ne_zero.mpr ht₀)
  have hreg : baseMap R t ∈ (strictHenselization R)⁰ := mem_nonZeroDivisors_iff_left.mpr (by
    intro x h
    apply hflat
    change t • x = t • (0 : strictHenselization R)
    rw [smul_zero,Algebra.smul_def]
    change baseMap R t * x = 0
    exact h)
  have hfac := fun x hx => strictFactorization R t ht (x:=x) hx
  letI hD : IsDomain (strictHenselization R) := domain_of_factorization (baseMap R t) hreg hfac
  letI hP : IsPrincipalIdealRing (strictHenselization R) := principal_of_factorization (baseMap R t) hfac
  refine ⟨hD, { hP, (inferInstance : IsLocalRing (strictHenselization R)) with not_a_field' := ?_ }⟩
  intro h
  have hspan : maximalIdeal (strictHenselization R) = Ideal.span {baseMap R t} := by
    rw [← baseMap_maximalIdeal R,ht,Ideal.map_span,Set.image_singleton]
  have hm : baseMap R t ∈ maximalIdeal (strictHenselization R) := hspan.symm ▸ Ideal.subset_span (by simp)
  rw [h,Ideal.mem_bot] at hm
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hreg) hm
end Strict
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselDvr
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing
open scoped nonZeroDivisors
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
abbrev x := underlyingPoint s
abbrev pointEq : s (default : Spec (.of Ω)) = x s :=
  congrArg s (Subsingleton.elim (default : Spec (.of Ω)) (closedPoint Ω))
abbrev ordinaryMap := ordinaryGermMap s (x s) (pointEq s)
def e := (geometricStrictHenselizationIso s).commRingCatIsoToRingEquiv

private theorem injective_of_comp_eq {A B C : CommRingCat.{u}} {f : A ⟶ B}
    {g : B ⟶ C} {k : A ⟶ C} (h : f ≫ g = k) (hk : Function.Injective k) :
    Function.Injective f := by
  intro a b hab
  apply hk
  rw [← h]
  exact congrArg g hab

theorem ordinaryMap_injective : Function.Injective (ordinaryMap s) :=
  injective_of_comp_eq (geometricStrictHenselizationIso_base s)
    (baseMap_faithfullyFlat (X.presheaf.stalk (underlyingPoint s))).injective

theorem geometricGermField (h : IsField (X.presheaf.stalk (x s))) : IsField (germRing s) := by
  apply (e s).toMulEquiv.isField
  apply (isField_iff_maximalIdeal_eq (R:=strictHenselization (X.presheaf.stalk (x s)))).2
  rw [← baseMap_maximalIdeal,
    (isField_iff_maximalIdeal_eq (R:=X.presheaf.stalk (x s))).1 h,Ideal.map_bot]

variable [IsIntegral X]
theorem geometricGermDvr (h : IsDiscreteValuationRing (X.presheaf.stalk (x s))) :
    ∃ hD : IsDomain (germRing s), @IsDiscreteValuationRing (germRing s) _ hD := by
  letI : IsDiscreteValuationRing (X.presheaf.stalk (x s)) := h
  obtain ⟨hD,hv⟩ := TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselDvr.strictDvr (X.presheaf.stalk (x s))
  letI : IsDomain (strictHenselization (X.presheaf.stalk (x s))) := hD
  letI : IsDiscreteValuationRing (strictHenselization (X.presheaf.stalk (x s))) := hv
  letI hS : IsDomain (germRing s) := (e s).injective.isDomain (e s).toRingHom
  exact ⟨hS,IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (e s).symm⟩

theorem affineGlobalBase_eq :
    X.presheaf.germ ⊤ (x s) (by trivial) ≫ ordinaryMap s = globalBase s := by
  rw [ordinaryGermMap_germ]
  let U : X.Opens := ⊤
  let g : openEtale U ⟶ terminalEtale X := MorphismProperty.Over.homMk U.ι (by simp)
  have hg : (Φ s).fiber.map g (openPoint s (x s) (pointEq s) U (by trivial)) = terminalPoint s := by
    apply Over.OverMorphism.ext
    exact openPoint_fac s (x s) (pointEq s) U (by trivial)
  have h := Point.toPresheafFiber_w (Φ s) (P:=structurePresheaf X) g
    (openPoint s (x s) (pointEq s) U (by trivial))
  rw [hg] at h
  unfold openGerm
  change U.topIso.inv ≫ (Φ s).toPresheafFiber (openEtale U)
    (openPoint s (x s) (pointEq s) U (by trivial)) (structurePresheaf X) =
      (Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (structurePresheaf X)
  rw [← h]
  congr 1

theorem affineGlobalBase_injective : Function.Injective (globalBase s) := by
  rw [← affineGlobalBase_eq]
  exact (ordinaryMap_injective s).comp (germ_injective_of_isIntegral (X:=X) (U:=⊤) (x s) (by trivial))

private theorem iso_comp_apply {A B C : CommRingCat.{u}}
    {f : A ⟶ B} {E : B ≅ C} {k : A ⟶ C} (h : f ≫ E.hom = k) (a : A) :
    E.commRingCatIsoToRingEquiv (f a) = k a :=
  ConcreteCategory.congr_hom h a

theorem globalBase_toStrict (a : Γ(X,⊤)) :
    e s (globalBase s a) = baseMap (X.presheaf.stalk (x s)) (X.presheaf.germ ⊤ (x s) (by trivial) a) :=
  iso_comp_apply (show globalBase s ≫ (geometricStrictHenselizationIso s).hom =
      X.presheaf.germ ⊤ (x s) (by trivial) ≫ baseMap (X.presheaf.stalk (x s)) from by
        rw [← affineGlobalBase_eq,Category.assoc,geometricStrictHenselizationIso_base]) a

private theorem divides_image_of_localization {A R S : Type*} [CommRing A] [IsDomain A] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [CommRing S] [Algebra A R]
    (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime R p]
    (g : R →+* S)
    (hfac : ∀ t : R, maximalIdeal R = Ideal.span {t} →
      ∀ y : S, y ≠ 0 → ∃ (n : ℕ) (v : Sˣ), y = (g t)^n * v.val)
    (y : S) (hy : y ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ y ∣ g (algebraMap A R a) := by
  obtain ⟨t,ht⟩ := (inferInstance : (maximalIdeal R).IsPrincipal)
  have ht₀ : t ≠ 0 := by
    intro hz
    apply IsDiscreteValuationRing.not_a_field R
    simp [ht,hz]
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj p.primeCompl t
  have hb : IsUnit (algebraMap A R b.val) := IsLocalization.map_units R b
  have ha : a ≠ 0 := by
    intro h
    rw [h,map_zero] at hab
    exact ht₀ ((mul_eq_zero.mp hab).resolve_right hb.ne_zero)
  have hT := congrArg g hab
  rw [map_mul] at hT
  obtain ⟨n,v,hv⟩ := hfac t ht y hy
  refine ⟨a^n,pow_ne_zero _ ha,?_⟩
  refine ⟨(g (algebraMap A R b.val)) ^ n * (v⁻¹).val,?_⟩
  rw [map_pow,map_pow,← hT,mul_pow,hv]
  simp [mul_assoc,mul_left_comm,mul_comm]

theorem affineGlobalBase_divisible [IsAffine X]
    (h : IsField (X.presheaf.stalk (x s)) ∨ IsDiscreteValuationRing (X.presheaf.stalk (x s)))
    (r : germRing s) (hr : r ≠ 0) :
    ∃ a : Γ(X,⊤), a ≠ 0 ∧ r ∣ globalBase s a := by
  rcases h with hf | hD
  · letI : Field (germRing s) := (geometricGermField s hf).toField
    exact ⟨1,one_ne_zero,by rw [map_one]; exact (isUnit_iff_ne_zero.mpr hr).dvd⟩
  let R := X.presheaf.stalk (x s)
  letI : IsDiscreteValuationRing R := hD
  letI : Algebra Γ(X,⊤) R := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x s,(by trivial)⟩
  let p := ((isAffineOpen_top X).primeIdealOf ⟨x s,(by trivial)⟩).asIdeal
  letI : p.IsPrime := inferInstance
  letI : IsLocalization.AtPrime R p := (isAffineOpen_top X).isLocalization_stalk ⟨x s,(by trivial)⟩
  obtain ⟨a,ha,b,hb⟩ := divides_image_of_localization p (baseMap R).hom
    (fun t ht y hy => TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselDvr.strictFactorization R t ht hy) (e s r)
      ((map_ne_zero_iff _ (e s).injective).2 hr)
  refine ⟨a,ha,(e s).symm b,?_⟩
  apply (e s).injective
  rw [map_mul,(e s).apply_symm_apply,globalBase_toStrict]
  exact hb
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeCoinducedAcyclic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteIntegerDifference
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.ContinuousExact
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Continuous cohomology of the profinite integers

The genuine coinduced module of a discrete torsion representation has a
surjective translation difference whose kernel is the original
representation. This two-term acyclic resolution gives cohomological
dimension one and the degree-one coinvariant formula.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

local notation "G" => Multiplicative ZHat

variable {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- The distinguished dense generator of the actual profinite integer group. -/
abbrev zhatGenerator : G := Multiplicative.ofAdd 1

variable (A : Rep.{0,0,0} k G)

set_option backward.isDefEq.respectTransparency false in
/-- The negative forward translation difference on the genuine coinduced term.
Commutativity of the profinite integer group makes it equivariant for the
diagonal coinduced action. -/
def zhatCoinducedDifference : nativeCoinducedRep A ⟶ nativeCoinducedRep A :=
  Rep.ofHom {
    toLinearMap := {
      toFun := fun f => f - f.comp (ContinuousMap.mulLeft zhatGenerator)
      map_add' := fun a b => by
        ext x
        change (a x+b x)-(a (zhatGenerator*x)+b (zhatGenerator*x)) =
          (a x-a (zhatGenerator*x))+(b x-b (zhatGenerator*x))
        abel
      map_smul' := fun r a => by
        ext x
        change r • a x - r • a (zhatGenerator*x) = r • (a x-a (zhatGenerator*x))
        rw [smul_sub] }
    isIntertwining' := fun g => by
      ext f x
      change A.ρ g (f (g⁻¹*x)) - A.ρ g (f (g⁻¹*(zhatGenerator*x))) =
        A.ρ g (f (g⁻¹*x) - f (zhatGenerator*(g⁻¹*x)))
      rw [map_sub]
      congr 2
      ac_rfl }

@[simp] theorem zhatCoinducedDifference_apply (f : nativeCoinducedRep A) (x : G) :
    (zhatCoinducedDifference A).hom f x = f x - f (zhatGenerator*x) := rfl

/-- A continuous function invariant under translation by the generator is
constant, because the natural numbers are dense in the profinite integers. -/
theorem zhatCoinducedDifference_exact :
    Function.Exact (nativeCoinducedUnit A).hom (zhatCoinducedDifference A).hom := by
  intro f
  constructor
  · intro hf
    let T := discreteTopRep A
    let F : ZHat → T := fun x => f (Multiplicative.ofAdd x)
    have hF : Continuous F := f.continuous
    have hstep (x : ZHat) : F (x+1) = F x := by
      have h := congrArg (fun g : C(G,T) => g (Multiplicative.ofAdd x)) hf
      change f (Multiplicative.ofAdd x) - f (zhatGenerator * Multiplicative.ofAdd x) = 0 at h
      change F x - F (1+x) = 0 at h
      rw [add_comm] at h
      exact (sub_eq_zero.mp h).symm
    have hn (n : ℕ) : F (n : ZHat) = F 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.cast_succ,hstep,ih]
    have hconst : F = fun _ => F 0 :=
      ZHat.denseRange_natCast.equalizer hF continuous_const (funext hn)
    refine ⟨f 1,ContinuousMap.ext fun x => ?_⟩
    exact (congrFun hconst x.toAdd).symm
  · rintro ⟨a,rfl⟩
    apply ContinuousMap.ext
    intro x
    change a-a = 0
    exact sub_self _

/-- The actual translation difference is surjective under elementwise torsion,
using the finite residue-period primitive. -/
theorem zhatCoinducedDifference_surjective
    (ht : ∀ a : A, ∃ e : ℕ, 0 < e ∧ e • a = 0) :
    Function.Surjective (zhatCoinducedDifference A).hom := by
  intro f
  let T := discreteTopRep A
  let F : ZHat → T := fun x => f (Multiplicative.ofAdd x)
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_continuous _).mpr f.continuous
  obtain ⟨g,hg,he⟩ := zhatDifference_surjective F hF ht
  let b : nativeCoinducedRep A := (⟨fun x : G => g x.toAdd,hg.continuous⟩ : C(G,T))
  refine ⟨b,ContinuousMap.ext fun x => ?_⟩
  change g x.toAdd - g (1+x.toAdd) = F x.toAdd
  rw [add_comm 1]
  exact he _

/-- The original representation and two genuine coinduced terms form the
classical procyclic resolution. -/
def zhatCoinducedShortComplex : ShortComplex (Rep.{0,0,0} k G) :=
  ShortComplex.mk (nativeCoinducedUnit A) (zhatCoinducedDifference A) (by
    ext a x
    change a-a = 0
    exact sub_self _)

set_option backward.isDefEq.respectTransparency false in
theorem zhatCoinducedShortExact
    (ht : ∀ a : A, ∃ e : ℕ, 0 < e ∧ e • a = 0) :
    (zhatCoinducedShortComplex A).ShortExact where
  exact := by
    apply (ShortComplex.exact_map_iff_of_faithful (zhatCoinducedShortComplex A) (forget₂ (Rep.{0,0,0} k G) (ModuleCat k))).1
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    exact zhatCoinducedDifference_exact A
  mono_f := (Rep.mono_iff_injective _).2 fun a b h =>
    congrArg (fun f : nativeCoinducedRep A => f 1) h
  epi_g := (Rep.epi_iff_surjective _).2 (zhatCoinducedDifference_surjective A ht)

variable (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, ∃ e : ℕ, 0 < e ∧ e • a = 0)

include hA ht in
/-- Every discrete torsion representation of the profinite integers has
zero native continuous cohomology in every degree above one. -/
theorem zhatContinuousH_succ_succ_subsingleton (n : ℕ) :
    Subsingleton (continuousCohomology (n+2) (discreteTopRep A)) := by
  let S := zhatCoinducedShortComplex A
  let hS := zhatCoinducedShortExact A ht
  let hI := nativeCoinducedOrbit_locallyConstant A hA
  have he := (nativeContinuousLongExact hS hI (n+1)).2.2
  have h₁ := nativeCoinducedH_succ_subsingleton A n
  have h₂ := nativeCoinducedH_succ_subsingleton A (n+1)
  have hz (x : continuousCohomology (n+2) (discreteTopRep A)) : x = 0 := by
    have hx : nativeDiscreteCohomologyMap S.f (n+2) x = 0 := h₂.elim _ _
    obtain ⟨y,hy⟩ := (he x).1 hx
    have hy0 : y = 0 := h₁.elim _ _
    rw [hy0,map_zero] at hy
    exact hy.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩


/-- The generator minus identity on the original coefficient module. -/
abbrev zhatGeneratorDifference : A →ₗ[k] A := A.ρ zhatGenerator - LinearMap.id

set_option backward.isDefEq.respectTransparency false in
/-- The invariants of the actual coinduced term are identified with the
coefficient module by evaluation at the identity. -/
def zhatCoinducedInvariantsEquiv : (nativeCoinducedRep A).ρ.invariants ≃ₗ[k] A where
  toFun f := f.val 1
  invFun a := by
    let T := discreteTopRep A
    let f : G → T := fun x => A.ρ x a
    have hf : IsLocallyConstant f := hA a
    refine ⟨(⟨f,hf.continuous⟩ : C(G,T)),?_⟩
    intro g
    apply ContinuousMap.ext
    intro x
    change A.ρ g (A.ρ (g⁻¹*x) a) = A.ρ x a
    change (A.ρ g * A.ρ (g⁻¹*x)) a = _
    rw [← map_mul,mul_inv_cancel_left]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    have h := congrArg (fun z : nativeCoinducedRep A => z x) (f.prop x)
    change A.ρ x (f.val (x⁻¹*x)) = f.val x at h
    change A.ρ x (f.val 1) = (f.val x : A)
    rw [inv_mul_cancel] at h
    exact h
  right_inv a := by
    change A.ρ 1 a = a
    rw [map_one]
    rfl

@[simp] theorem zhatCoinducedInvariantsEquiv_apply
    (f : (nativeCoinducedRep A).ρ.invariants) :
    zhatCoinducedInvariantsEquiv A hA f = f.val 1 := rfl

theorem zhatCoinducedInvariantsEquiv_symm_apply (a : A) (x : G) :
    ((zhatCoinducedInvariantsEquiv A hA).symm a).val x = A.ρ x a := rfl

set_option backward.isDefEq.respectTransparency false in
theorem zhatCoinducedInvariantDifference
    (f : (nativeCoinducedRep A).ρ.invariants) :
    zhatCoinducedInvariantsEquiv A hA
      ((Rep.invariantsFunctor k G).map (zhatCoinducedDifference A) f) =
      zhatCoinducedInvariantsEquiv A hA f -
        A.ρ zhatGenerator (zhatCoinducedInvariantsEquiv A hA f) := by
  have h := congrArg (fun z : nativeCoinducedRep A => z zhatGenerator) (f.prop zhatGenerator)
  change A.ρ zhatGenerator (f.val (zhatGenerator⁻¹*zhatGenerator)) =
    f.val zhatGenerator at h
  rw [inv_mul_cancel] at h
  let u : A := f.val 1
  let v : A := f.val zhatGenerator
  have hv : A.ρ zhatGenerator u = v := h
  calc
    _ = u - v := by
      change ((zhatCoinducedDifference A).hom f.val) 1 = u-v
      rw [zhatCoinducedDifference_apply,mul_one]
    _ = u - A.ρ zhatGenerator u := by rw [hv]
    _ = _ := rfl


/-- The existing native degree-one connecting map, applied to the
invariant orbit function associated to a coefficient. -/
def zhatH1Connecting : A →ₗ[k] nativeH1 A :=
  (nativeConnecting (zhatCoinducedShortExact A ht) hA
    (nativeCoinducedOrbit_locallyConstant A hA)).comp
      (zhatCoinducedInvariantsEquiv A hA).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem zhatH1Connecting_surjective : Function.Surjective (zhatH1Connecting A hA ht) := by
  let S := zhatCoinducedShortComplex A
  let hS := zhatCoinducedShortExact A ht
  let hI := nativeCoinducedOrbit_locallyConstant A hA
  let E := zhatCoinducedInvariantsEquiv A hA
  have hex := nativeConnecting_exact hS hA hI hI
  have hzero := nativeCoinducedH_succ_subsingleton A 0
  intro x
  have hz : nativeCoeffMap S.f x = 0 := hzero.elim _ _
  obtain ⟨z,hz'⟩ := (hex.2.1 x).1 hz
  refine ⟨E z,?_⟩
  change nativeConnecting hS hA hI (E.symm (E z)) = x
  rwa [LinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
theorem zhatH1Connecting_ker :
    LinearMap.ker (zhatH1Connecting A hA ht) = LinearMap.range (zhatGeneratorDifference A) := by
  let S := zhatCoinducedShortComplex A
  let hS := zhatCoinducedShortExact A ht
  let hI := nativeCoinducedOrbit_locallyConstant A hA
  let E := zhatCoinducedInvariantsEquiv A hA
  have hex := (nativeConnecting_exact hS hA hI hI).1
  ext a
  constructor
  · intro ha
    change nativeConnecting hS hA hI (E.symm a) = 0 at ha
    obtain ⟨b,hb⟩ := (hex (E.symm a)).1 ha
    have e : E ((Rep.invariantsFunctor k G).map S.g b) = a := by
      rw [hb,LinearEquiv.apply_symm_apply]
    change zhatCoinducedInvariantsEquiv A hA
      ((Rep.invariantsFunctor k G).map (zhatCoinducedDifference A) b) = a at e
    rw [zhatCoinducedInvariantDifference] at e
    refine ⟨-E b,?_⟩
    change A.ρ zhatGenerator (-E b) - -E b = a
    rw [map_neg]
    calc
      _ = E b - A.ρ zhatGenerator (E b) := by abel
      _ = a := e
  · rintro ⟨b,rfl⟩
    change nativeConnecting hS hA hI (E.symm (zhatGeneratorDifference A b)) = 0
    apply (hex _).2
    refine ⟨E.symm (-b),E.injective ?_⟩
    change zhatCoinducedInvariantsEquiv A hA
      ((Rep.invariantsFunctor k G).map (zhatCoinducedDifference A) (E.symm (-b))) =
      E (E.symm (zhatGeneratorDifference A b))
    rw [zhatCoinducedInvariantDifference]
    change E (E.symm (-b)) - A.ρ zhatGenerator (E (E.symm (-b))) =
      E (E.symm (zhatGeneratorDifference A b))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,map_neg]
    change -b - -A.ρ zhatGenerator b = A.ρ zhatGenerator b - b
    abel

/-- The degree-one continuous cohomology of the profinite integers is
the quotient of the coefficient module by generator minus identity. -/
def zhatContinuousH1Equiv : nativeH1 A ≃ₗ[k]
    (A ⧸ LinearMap.range (zhatGeneratorDifference A)) :=
  ((Submodule.quotEquivOfEq _ _ (zhatH1Connecting_ker A hA ht).symm).trans
    ((zhatH1Connecting A hA ht).quotKerEquivOfSurjective
      (zhatH1Connecting_surjective A hA ht))).symm

theorem zhatContinuousH1Equiv_connecting (a : A) :
    zhatContinuousH1Equiv A hA ht (zhatH1Connecting A hA ht a) = Submodule.Quotient.mk a := by
  apply (zhatContinuousH1Equiv A hA ht).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change zhatH1Connecting A hA ht a =
    (zhatH1Connecting A hA ht).quotKerEquivOfSurjective (zhatH1Connecting_surjective A hA ht)
      ((Submodule.quotEquivOfEq _ _ (zhatH1Connecting_ker A hA ht).symm)
        (Submodule.Quotient.mk a))
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

include hA in
/-- Fixed points of the dense generator are exactly the invariant module. -/
theorem zhatInvariants_eq_ker : A.ρ.invariants = LinearMap.ker (zhatGeneratorDifference A) := by
  ext a
  change (∀ g : G, A.ρ g a = a) ↔ A.ρ zhatGenerator a - a = 0
  constructor
  · intro h
    exact sub_eq_zero.mpr (h _)
  · intro h g
    have hf := sub_eq_zero.mp h
    let T := discreteTopRep A
    let F : ZHat → T := fun x => A.ρ (Multiplicative.ofAdd x) a
    have hF : Continuous F := (show IsLocallyConstant F from hA a).continuous
    have hn (n : ℕ) : F (n : ZHat) = a := by
      induction n with
      | zero =>
        change A.ρ 1 a = a
        rw [map_one]
        rfl
      | succ n ih =>
        change A.ρ (Multiplicative.ofAdd ((n+1 : ℕ) : ZHat)) a = a
        rw [Nat.cast_succ]
        change (A.ρ (Multiplicative.ofAdd (n : ZHat)*zhatGenerator)) a = a
        rw [map_mul]
        change A.ρ (Multiplicative.ofAdd (n : ZHat)) (A.ρ zhatGenerator a) = a
        rw [hf]
        exact ih
    have he : F = fun _ => a :=
      ZHat.denseRange_natCast.equalizer hF continuous_const (funext hn)
    exact congrFun he g.toAdd

/-- Degree zero is the kernel of generator minus identity. -/
def zhatContinuousH0Equiv :
    (continuousCohomology 0 (discreteTopRep A) : Type) ≃ₗ[k]
      LinearMap.ker (zhatGeneratorDifference A) :=
  (((forget₂ (TopModuleCat k) (ModuleCat k)).mapIso
    (_root_.ContinuousCohomology.zeroIso (discreteTopRep A))).toLinearEquiv).trans
      (LinearEquiv.ofEq _ _ (zhatInvariants_eq_ker A hA))


set_option backward.isDefEq.respectTransparency false in
/-- The degree-one isomorphism is the canonical evaluation of a representing
crossed homomorphism at the generator, modulo generator minus identity. -/
theorem zhatContinuousH1Equiv_cocycle (x : nativeH1 A)
    (z : groupCohomology.cocycles₁ A)
    (hz : groupCohomology.H1π A z = (discreteH1Comparison A hA x).val) :
    zhatContinuousH1Equiv A hA ht x = Submodule.Quotient.mk (z zhatGenerator) := by
  obtain ⟨a,rfl⟩ := zhatH1Connecting_surjective A hA ht x
  rw [zhatContinuousH1Equiv_connecting]
  let S := zhatCoinducedShortComplex A
  let hS := zhatCoinducedShortExact A ht
  let hI := nativeCoinducedOrbit_locallyConstant A hA
  let E := zhatCoinducedInvariantsEquiv A hA
  let f := E.symm a
  obtain ⟨b,hb⟩ := zhatCoinducedDifference_surjective A ht f.val
  have hgb (g : G) : (zhatCoinducedDifference A).hom ((nativeCoinducedRep A).ρ g b-b) = 0 := by
    rw [map_sub,Rep.hom_comm_apply,hb,f.prop,sub_self]
  choose t ht' using fun g => (zhatCoinducedDifference_exact A _).1 (hgb g)
  have hd : S.f.hom ∘ t = groupCohomology.d₀₁ S.X₂ b := funext ht'
  let z' : groupCohomology.cocycles₁ A :=
    ⟨t,groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ hS hd⟩
  have hδ := groupCohomology.δ₀_apply hS f b hb t hd
  have hz' : groupCohomology.H1π A z' =
      (discreteH1Comparison A hA (zhatH1Connecting A hA ht a)).val := by
    have hcomp : (discreteH1Comparison A hA (nativeConnecting hS hA hI f)).val =
        groupCohomology.δ hS 0 1 rfl ((groupCohomology.H0Iso S.X₃).inv f) := by
      unfold nativeConnecting
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
      change ((discreteH1Comparison S.X₁ hA) ((discreteH1Comparison S.X₁ hA).symm _)).val = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    exact hδ.symm.trans hcomp.symm
  obtain ⟨c,hc⟩ := (groupCohomology.H1π_eq_iff z z').1 (hz.trans hz'.symm)
  have hcz : A.ρ zhatGenerator c - c = z zhatGenerator - t zhatGenerator :=
    congrFun hc zhatGenerator
  have hLift := congrArg (fun b : nativeCoinducedRep A => b 1) hb
  change (b 1 : A) - (b (zhatGenerator*1) : A) = (f.val 1 : A) at hLift
  rw [mul_one] at hLift
  have hfa : (f.val 1 : A) = a := by
    change E (E.symm a) = a
    exact E.apply_symm_apply a
  rw [hfa] at hLift
  let u : A := b 1
  let v : A := b zhatGenerator
  have hLift' : u-v = a := hLift
  have hEval := congrArg (fun b : nativeCoinducedRep A => b zhatGenerator) (ht' zhatGenerator)
  change t zhatGenerator = A.ρ zhatGenerator (b (zhatGenerator⁻¹*zhatGenerator)) - v at hEval
  rw [inv_mul_cancel] at hEval
  have he : A.ρ zhatGenerator u - u = t zhatGenerator-a := by
    calc
      _ = (A.ρ zhatGenerator u-v)-(u-v) := by abel
      _ = _ := by rw [← hEval,hLift']
  symm
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨c+u,?_⟩
  change A.ρ zhatGenerator (c+u) - (c+u) = z zhatGenerator-a
  rw [map_add]
  calc
    _ = (A.ρ zhatGenerator c-c)+(A.ρ zhatGenerator u-u) := by abel
    _ = (z zhatGenerator-t zhatGenerator)+(t zhatGenerator-a) := by rw [hcz,he]
    _ = _ := by abel

/-- Degree one does not vanish for the trivial two-element coefficient
module. Together with the higher-degree vanishing theorem (in particular
over the integers), this exhibits the sharp bound on torsion
cohomological dimension. -/
theorem zhatContinuousH1_trivialZModTwo_nontrivial :
    Nontrivial (nativeH1 (Rep.trivial ℤ G (ZMod 2))) := by
  let B := Rep.trivial ℤ G (ZMod 2)
  have hB (a : B) : IsLocallyConstant (fun g : G => B.ρ g a) := by
    change IsLocallyConstant (fun _ : G => a)
    exact IsLocallyConstant.const a
  have ht (a : B) : ∃ e : ℕ, 0 < e ∧ e • a = 0 := by
    refine ⟨2, by decide, ?_⟩
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hD : zhatGeneratorDifference B = 0 := by
    apply LinearMap.ext
    intro a
    change a-a = 0
    exact sub_self a
  have hR : LinearMap.range (zhatGeneratorDifference B) = ⊥ := by
    rw [hD,LinearMap.range_zero]
  let E := (zhatContinuousH1Equiv B hB ht).trans
    ((LinearMap.range (zhatGeneratorDifference B)).quotEquivOfEqBot hR)
  refine ⟨⟨E.symm (0 : B), E.symm (1 : ZMod 2), ?_⟩⟩
  intro h
  exact zero_ne_one (E.symm.injective h : (0 : ZMod 2) = 1)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

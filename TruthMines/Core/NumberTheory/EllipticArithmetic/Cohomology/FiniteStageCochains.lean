/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import TruthMines.Core.NumberTheory.Arith.Galois
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTwo
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FieldUnitInflation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

/-!
# Finite Galois descent of continuous cochains

A locally constant equivariant tuple factors through an actual open
normal quotient with values fixed by that subgroup. Applied to the
Krull group of an algebraic closure, this yields the native finite-stage
cochains and cohomology classes. A primitive can be descended to a
finite stage containing any specified earlier stage.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section

open Set Filter
open scoped Topology
namespace FiniteTuples

universe u₁ u₂ u₃

variable {G : Type u₁} {ι : Type u₂} {Y : Type u₃} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ZeroDimensionalSpace G]

/-- A single open normal subgroup gives right invariance in every coordinate at once. -/
theorem locallyConstant_tuple_uniform (f : (ι → G) → Y) (hf : IsLocallyConstant f) :
    ∃ N : OpenNormalSubgroup G, ∀ x t : ι → G, (∀ i, t i ∈ N) → f (x*t) = f x := by
  let P := ι → G
  let S : Set (P × P) := {z | f (z.1 * z.2) = f z.1}
  have hS : IsOpen S := by
    rw [show S = ⋃ y : Y, {z : P × P | f (z.1*z.2) = y} ∩ {z : P × P | f z.1 = y} from by
      ext z
      constructor
      · intro hz
        exact Set.mem_iUnion.mpr ⟨f z.1, ⟨hz,rfl⟩⟩
      · intro hz
        obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hz
        exact hy.1.trans hy.2.symm]
    exact isOpen_iUnion fun y =>
      ((hf.isOpen_fiber y).preimage (show Continuous fun z : P × P => z.1*z.2 from continuous_mul)).inter
        ((hf.isOpen_fiber y).preimage continuous_fst)
  have hTube : S ∈ (𝓝ˢ (univ : Set P)) ×ˢ 𝓝 (1 : P) :=
    isCompact_univ.mem_nhdsSet_prod_of_forall fun x _ => by
      rw [← nhds_prod_eq]
      apply hS.mem_nhds
      change f (x*1) = f x
      rw [mul_one]
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hTube
  rw [nhds_pi] at hV
  change V ∈ Filter.pi (fun _ : ι => 𝓝 (1 : G)) at hV
  have hB := (nhds_basis_opens (1 : G)).pi_self (ι := ι)
  obtain ⟨⟨I,W⟩,⟨hI,hW⟩,hWV⟩ := hB.mem_iff.mp hV
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW.2 hW.1
  refine ⟨N,fun x z hz => ?_⟩
  have hx : x ∈ U := subset_of_mem_nhdsSet hU (Set.mem_univ x)
  have hz' : z ∈ V := hWV (show z ∈ I.pi (fun _ => W) from fun i _ => hN (hz i))
  exact hUV (show (x,z) ∈ U ×ˢ V from ⟨hx,hz'⟩)

/-- The locally constant tuple function is constant on each fiber of one product quotient. -/
theorem locallyConstant_tuple_factors (f : (ι → G) → Y) (hf : IsLocallyConstant f) :
    ∃ N : OpenNormalSubgroup G, ∃ g : (ι → G ⧸ N.toSubgroup) → Y,
      ∀ x, g (fun i => QuotientGroup.mk' N.toSubgroup (x i)) = f x := by
  obtain ⟨N, hN⟩ := locallyConstant_tuple_uniform f hf
  let Q : (ι → G) → (ι → G ⧸ N.toSubgroup) := fun x i => QuotientGroup.mk' N.toSubgroup (x i)
  have hQ : Function.Surjective Q := fun u =>
    ⟨fun i => (QuotientGroup.mk'_surjective N.toSubgroup (u i)).choose,
      funext fun i => (QuotientGroup.mk'_surjective N.toSubgroup (u i)).choose_spec⟩
  refine ⟨N, fun z => f (hQ z).choose, fun x => ?_⟩
  let w := (hQ (Q x)).choose
  have hQw : Q w = Q x := (hQ (Q x)).choose_spec
  have h := hN x (x⁻¹*w) (fun i => ?_)
  · change f w = f x
    simpa only [mul_inv_cancel_left] using h
  · have hi := congrFun hQw i
    have hm : QuotientGroup.mk' N.toSubgroup (x i) =
      QuotientGroup.mk' N.toSubgroup (w i) := hi.symm
    change (x i)⁻¹ * w i ∈ N.toSubgroup
    exact (QuotientGroup.eq.mp hm)

/-- Equivariance forces the descended values to lie in the fixed coefficient module. -/
theorem locallyConstant_equivariant_tuple_factors [MulAction G Y]
    (f : (ι → G) → Y) (hf : IsLocallyConstant f)
    (he : ∀ (a : G) x, f (fun i => a * x i) = a • f x) :
    ∃ N : OpenNormalSubgroup G,
      ∃ g : (ι → G ⧸ N.toSubgroup) → {y : Y // ∀ u : N, (u : G) • y = y},
      ∀ x, (g (fun i => QuotientGroup.mk' N.toSubgroup (x i))).val = f x := by
  obtain ⟨N,g,hg⟩ := locallyConstant_tuple_factors f hf
  let Q : (ι → G) → (ι → G ⧸ N.toSubgroup) := fun x i => QuotientGroup.mk' N.toSubgroup (x i)
  have hQ : Function.Surjective Q := fun a =>
    ⟨fun i => (QuotientGroup.mk'_surjective N.toSubgroup (a i)).choose,
      funext fun i => (QuotientGroup.mk'_surjective N.toSubgroup (a i)).choose_spec⟩
  have hfix (q : ι → G ⧸ N.toSubgroup) (u : N) : (u : G) • g q = g q := by
    obtain ⟨x,rfl⟩ := hQ q
    have hu : QuotientGroup.mk' N.toSubgroup (u : G) = 1 := by
      change (u : G) ∈ (QuotientGroup.mk' N.toSubgroup).ker
      rw [QuotientGroup.ker_mk']
      exact u.prop
    have hxu : Q (fun i => (u : G) * x i) = Q x := by
      funext i
      change QuotientGroup.mk' N.toSubgroup ((u : G)*x i) = QuotientGroup.mk' N.toSubgroup (x i)
      rw [map_mul,hu,one_mul]
    calc
      (u : G) • g (Q x) = (u : G) • f x := congrArg (fun z : Y => (u : G) • z) (hg x)
      _ = f (fun i => (u : G) * x i) := (he (u : G) x).symm
      _ = g (Q (fun i => (u : G)*x i)) := (hg _).symm
      _ = g (Q x) := congrArg g hxu
  exact ⟨N,fun q => ⟨g q,hfix q⟩,hg⟩


end FiniteTuples

end

section

open CategoryTheory TopRep Filter
open TruthMines.Core.NumberTheory.Transcendence
open scoped Topology
namespace AbsoluteUnits
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open ContinuousCocycles
abbrev AbsoluteUnitRep (B : Type) [Field B] :
    Rep ℤ (Field.absoluteGaloisGroup B) :=
  Rep.ofAlgebraAutOnUnits B (AlgebraicClosure B)

abbrev AbsoluteUnitTop (B : Type) [Field B] :=
  discreteTopRep (AbsoluteUnitRep B)

theorem absoluteUnitOrbit (B : Type) [Field B] (a : AbsoluteUnitTop B) :
    IsLocallyConstant (fun s : Field.absoluteGaloisGroup B => (AbsoluteUnitTop B).ρ s a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  let u : (AlgebraicClosure B)ˣ := (show Additive (AlgebraicClosure B)ˣ from a).toMul
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic u.val)
    (s : AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B)] with t ht
  apply congrArg Additive.ofMul
  apply Units.ext
  exact ht

def nativeAbsoluteUnitClass {B : Type} [Field B] [CharZero B] (r : Field.absoluteGaloisGroup B →
    Field.absoluteGaloisGroup B → AbsoluteUnitTop B)
    (hr : IsLocallyConstant (fun p : Field.absoluteGaloisGroup B × Field.absoluteGaloisGroup B =>
      r p.1 p.2))
    (hd : ∀ s t u : Field.absoluteGaloisGroup B, (AbsoluteUnitTop B).ρ s (r t u) -
      r (s*t) u + r s (t*u) - r s t = 0) :
    continuousCohomology 2 (AbsoluteUnitTop B) := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  exact nativeTwoClass (AbsoluteUnitTop B) r hr (absoluteUnitOrbit B) hd


theorem nativeAbsoluteUnitClass_congr {B : Type} [Field B] [CharZero B]
    (a b : Field.absoluteGaloisGroup B → Field.absoluteGaloisGroup B → AbsoluteUnitTop B)
    (ha : IsLocallyConstant (fun p : Field.absoluteGaloisGroup B × Field.absoluteGaloisGroup B => a p.1 p.2))
    (hb : IsLocallyConstant (fun p : Field.absoluteGaloisGroup B × Field.absoluteGaloisGroup B => b p.1 p.2))
    (hA : ∀ s t u : Field.absoluteGaloisGroup B, (AbsoluteUnitTop B).ρ s (a t u) -
      a (s*t) u + a s (t*u) - a s t = 0)
    (hB : ∀ s t u : Field.absoluteGaloisGroup B, (AbsoluteUnitTop B).ρ s (b t u) -
      b (s*t) u + b s (t*u) - b s t = 0)
    (hab : a = b) : nativeAbsoluteUnitClass a ha hA = nativeAbsoluteUnitClass b hb hB := by
  cases hab
  rfl

end AbsoluteUnits

end

section

open CategoryTheory Rep TopRep groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open FiniteTuples ContinuousCocycles AbsoluteUnits
open FixedUnits
open IntermediateField AlgEquiv
open scoped Topology


namespace FiniteTwoCocycles

attribute [local instance] FieldTowers.finiteUnitAction

variable {B : Type} [Field B] [CharZero B]

abbrev GA (B : Type) [Field B] := Gal(AlgebraicClosure B/B)

abbrev closedOfOpen (N : OpenNormalSubgroup (GA B)) : ClosedSubgroup (GA B) :=
  ⟨N.toSubgroup,N.toOpenSubgroup.isClosed⟩

/-- The actual finite normal fixed field of an open normal subgroup. -/
def finiteStageOfOpen (N : OpenNormalSubgroup (GA B)) :
    FiniteGaloisIntermediateField B (AlgebraicClosure B) := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let F := IntermediateField.fixedField N.toSubgroup
  have hep : F.fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField (closedOfOpen N)
  have hF := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F).1 (by
    rw [hep]
    exact ⟨N.toOpenSubgroup.isOpen',N.isNormal'⟩)
  exact { toIntermediateField := F, finiteDimensional := hF.1, isGalois := hF.2 }

abbrev finiteStageQuotientEquiv (N : OpenNormalSubgroup (GA B)) :
    GA B ⧸ N.toSubgroup ≃* Gal(finiteStageOfOpen N/B) := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : (closedOfOpen N).Normal := N.isNormal'
  exact InfiniteGalois.normalAutEquivQuotient (closedOfOpen N)

theorem quotient_equiv_is_restriction (N : OpenNormalSubgroup (GA B)) (s : GA B) :
    finiteStageQuotientEquiv N (QuotientGroup.mk' N.toSubgroup s) =
      AlgEquiv.restrictNormalHom (finiteStageOfOpen N).toIntermediateField s := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : (closedOfOpen N).Normal := N.isNormal'
  exact InfiniteGalois.normalAutEquivQuotient_apply (closedOfOpen N) s

abbrev finiteStageUnitIncl (E : FiniteGaloisIntermediateField B (AlgebraicClosure B)) :
    Additive Eˣ →ₗ[ℤ] Additive (AlgebraicClosure B)ˣ :=
  (Units.map E.toIntermediateField.val.toRingHom.toMonoidHom).toAdditive.toIntLinearMap

omit [CharZero B] in
theorem finiteStageUnitIncl_injective (E : FiniteGaloisIntermediateField B (AlgebraicClosure B)) :
    Function.Injective (finiteStageUnitIncl E) := by
  intro x y h
  apply Additive.toMul.injective
  exact Units.map_injective E.toIntermediateField.val.injective (congrArg Additive.toMul h)

omit [CharZero B] in
theorem inclUnit_restrict_equivariant
    (E : FiniteGaloisIntermediateField B (AlgebraicClosure B))
    (s : GA B) (a : Additive Eˣ) :
    finiteStageUnitIncl E
      ((Rep.ofAlgebraAutOnUnits B E).ρ (AlgEquiv.restrictNormalHom E.toIntermediateField s) a) =
      (AbsoluteUnitTop B).ρ s (finiteStageUnitIncl E a) := by
  apply congrArg Additive.ofMul
  apply Units.ext
  change ((AlgEquiv.restrictNormalHom E.toIntermediateField s) a.toMul.val).val = s a.toMul.val.val
  exact AlgEquiv.restrictNormalHom_apply E.toIntermediateField s a.toMul.val

private def inhomToTuple {G : Type} [Group G] (s t : G) : Fin 3 → G :=
  ![1,s,s*t]

private theorem quotientTuple_eq {G H : Type} [Group G] [Group H] (q : G →* H) (s t : G) :
    (fun i => q (inhomToTuple s t i)) = inhomToTuple (q s) (q t) := by
  funext i
  fin_cases i <;> simp [inhomToTuple]

private theorem cocycle_on_surjective_quotient {G H : Type} [Group G] [Group H]
    (A : Rep ℤ H) (U : Rep ℤ G) (q : G →* H) (hq : Function.Surjective q)
    (φ : A →ₗ[ℤ] U) (hi : Function.Injective φ)
    (he : ∀ s x, φ (A.ρ (q s) x) = U.ρ s (φ x))
    (z : H × H → A) (r : G → G → U)
    (hr : ∀ s t, φ (z (q s,q t)) = r s t)
    (hd : ∀ s t u, U.ρ s (r t u) - r (s*t) u + r s (t*u) - r s t = 0) :
    z ∈ cocycles₂ A := by
  apply (mem_cocycles₂_def z).2
  intro a b c
  obtain ⟨s,rfl⟩ := hq a
  obtain ⟨t,rfl⟩ := hq b
  obtain ⟨u,rfl⟩ := hq c
  apply hi
  rw [map_zero,map_sub,map_add,map_sub,he,hr,← map_mul,← map_mul,hr,hr,hr]
  exact hd s t u

/-- Every actual locally constant absolute unit 2-cocycle is precisely
the inflation of a cocycle on an actual finite Galois stage. Finite
argument descent and fixed-field descent of values use the same stage. -/
theorem absolute_two_cocycle_finite_stage (r : GA B → GA B → AbsoluteUnitTop B)
    (hr : IsLocallyConstant (fun p : GA B × GA B => r p.1 p.2))
    (hd : ∀ s t u : GA B, (AbsoluteUnitTop B).ρ s (r t u) - r (s*t) u +
      r s (t*u) - r s t = 0) :
    ∃ E : FiniteGaloisIntermediateField B (AlgebraicClosure B),
      ∃ z : cocycles₂ (Rep.ofAlgebraAutOnUnits B E), ∀ s t : GA B,
        finiteStageUnitIncl E
          (z (AlgEquiv.restrictNormalHom E.toIntermediateField s,
              AlgEquiv.restrictNormalHom E.toIntermediateField t)) = r s t := by
  let X := AbsoluteUnitTop B
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (GA B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  let f (q : Fin 3 → GA B) : Additive (AlgebraicClosure B)ˣ := barTwo X r q
  have hf : IsLocallyConstant f := barTwo_locallyConstant X r hr (absoluteUnitOrbit B)
  have hEqv (g : GA B) (x : Fin 3 → GA B) :
      f (fun i => g * x i) = (g • f x : Additive (AlgebraicClosure B)ˣ) := by
    have h := barTwo_equivariant X r g (fun i => g * x i)
    have hInv : (fun i => g⁻¹ * (g * x i)) = x := by
      funext i
      simp only [inv_mul_cancel_left]
    change X.ρ g (f (fun i => g⁻¹ * (g * x i))) = f (fun i => g * x i) at h
    change f (fun i => g * x i) = X.ρ g (f x)
    rw [hInv] at h
    exact h.symm
  obtain ⟨N,fN,hN⟩ := locallyConstant_equivariant_tuple_factors f hf hEqv
  let E := finiteStageOfOpen N
  let e := finiteStageQuotientEquiv N
  let q : GA B →* Gal(E/B) := AlgEquiv.restrictNormalHom E.toIntermediateField
  let q₀ := QuotientGroup.mk' N.toSubgroup
  have hq (s : GA B) : e (q₀ s) = q s := quotient_equiv_is_restriction N s
  have hqSurj : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (F := B) (K₁ := E) (E := AlgebraicClosure B)
  let Φ : Additive Eˣ ≃+ ↥(Representation.invariants ((Rep.ofAlgebraAutOnUnits B (AlgebraicClosure B)).ρ.comp N.toSubgroup.subtype)) :=
    fixedFieldUnitsEquiv N.toSubgroup
  let z (t : Gal(E/B) × Gal(E/B)) : Additive Eˣ :=
    Φ.symm ⟨(fN (inhomToTuple (e.symm t.1) (e.symm t.2))).val,
      (fN (inhomToTuple (e.symm t.1) (e.symm t.2))).prop⟩
  have hz (s t : GA B) : finiteStageUnitIncl E (z (q s,q t)) = r s t := by
    have he (s : GA B) : e.symm (q s) = q₀ s := by rw [← hq,e.symm_apply_apply]
    have hEval : f (inhomToTuple s t) = r s t := by
      change X.ρ 1 (r (1⁻¹*s) (s⁻¹*(s*t))) = r s t
      rw [inv_one,one_mul,inv_mul_cancel_left,map_one]
      rfl
    have hAux : finiteStageUnitIncl E (z (q s,q t)) =
        (fN (inhomToTuple (q₀ s) (q₀ t))).val := by
      change (Φ (Φ.symm ⟨(fN (inhomToTuple (e.symm (q s)) (e.symm (q t)))).val,_⟩)).val = _
      rw [Φ.apply_symm_apply,he,he]
    have hTuple : (fN (inhomToTuple (q₀ s) (q₀ t))).val = f (inhomToTuple s t) :=
      (congrArg (fun a => (fN a).val) (quotientTuple_eq q₀ s t).symm).trans (hN _)
    exact hAux.trans (hTuple.trans hEval)
  let A := Rep.ofAlgebraAutOnUnits B E
  let U := AbsoluteUnitRep B
  have hC : (z : Gal(E/B) × Gal(E/B) → A) ∈ cocycles₂ A :=
    cocycle_on_surjective_quotient A U q hqSurj (finiteStageUnitIncl E)
      (finiteStageUnitIncl_injective E) (inclUnit_restrict_equivariant E) z r hz hd
  exact ⟨E,⟨z,hC⟩,hz⟩


end FiniteTwoCocycles

end

section

open CategoryTheory Rep groupCohomology Filter AlgEquiv
open ContinuousCocycles AbsoluteUnits
open FiniteTwoCocycles ContinuousRepresentability
open scoped Topology


namespace FiniteRepresentation

variable {B : Type} [Field B] [CharZero B]

abbrev Stage (B : Type) [Field B] := FiniteGaloisIntermediateField B (AlgebraicClosure B)
abbrev stageRestriction (E : Stage B) : GA B →* Gal(E/B) :=
  AlgEquiv.restrictNormalHom E.toIntermediateField

omit [CharZero B] in
theorem stageRestriction_locallyConstant (E : Stage B) : IsLocallyConstant (stageRestriction E) := by
  let q := stageRestriction E
  have hk : IsOpen (q.ker : Set (GA B)) := by
    change IsOpen ((AlgEquiv.restrictNormalHom E.toIntermediateField : GA B →* Gal(E/B)).ker :
      Set (GA B))
    rw [E.toIntermediateField.restrictNormalHom_ker]
    exact IntermediateField.fixingSubgroup_isOpen E.toIntermediateField
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  have hok : Continuous fun t : GA B => s⁻¹ * t := continuous_const.mul continuous_id
  have hv : (1 : GA B) ∈ (q.ker : Set (GA B)) := q.ker.one_mem
  have ht : ∀ᶠ t in 𝓝 s, s⁻¹*t ∈ (q.ker : Set (GA B)) :=
    have hem : ∀ᶠ a in 𝓝 (s⁻¹ * s), a ∈ (q.ker : Set (GA B)) := by
      rw [inv_mul_cancel]
      exact hk.mem_nhds hv
    hok.continuousAt.eventually hem
  filter_upwards [ht] with t ht'
  have he : q (s⁻¹*t) = 1 := ht'
  have htt := congrArg q (mul_inv_cancel_left s t)
  rw [map_mul,he,mul_one] at htt
  exact htt.symm

abbrev finiteStageUnitRep (E : Stage B) : Rep ℤ Gal(E/B) := Rep.ofAlgebraAutOnUnits B E

def inflateStageTwo (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E))
    (s t : GA B) : AbsoluteUnitTop B :=
  finiteStageUnitIncl E (z (stageRestriction E s,stageRestriction E t))

omit [CharZero B] in
theorem inflateStageTwo_locallyConstant (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E)) :
    IsLocallyConstant (fun p : GA B × GA B => inflateStageTwo E z p.1 p.2) := by
  have hq := stageRestriction_locallyConstant E
  rw [IsLocallyConstant.iff_eventually_eq] at hq ⊢
  intro p
  filter_upwards [continuous_fst.continuousAt.eventually (hq p.1),
      continuous_snd.continuousAt.eventually (hq p.2)] with t h₁ h₂
  exact congrArg (fun x : Gal(E/B) × Gal(E/B) => finiteStageUnitIncl E (z x))
    (Prod.ext h₁ h₂)

omit [CharZero B] in
theorem inflateStageTwo_cocycle (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E))
    (s t u : GA B) :
    (AbsoluteUnitTop B).ρ s (inflateStageTwo E z t u) - inflateStageTwo E z (s*t) u +
      inflateStageTwo E z s (t*u) - inflateStageTwo E z s t = 0 := by
  let q := stageRestriction E
  let φ := finiteStageUnitIncl E
  let Z (a : Gal(E/B) × Gal(E/B)) : Additive Eˣ := z a
  let a : Additive Eˣ := (finiteStageUnitRep E).ρ (q s) (Z (q t,q u))
  let b := Z (q s*q t,q u)
  let c := Z (q s,q t*q u)
  let d := Z (q s,q t)
  have h : a-b+c-d = 0 := (mem_cocycles₂_def (⇑z)).1 z.prop (q s) (q t) (q u)
  have hc : φ a - φ b + φ c - φ d = 0 := by
    simpa only [map_sub,map_add,map_zero] using congrArg φ h
  let aa : Additive (AlgebraicClosure B)ˣ := (AbsoluteUnitTop B).ρ s (φ (Z (q t,q u)))
  have ha : aa = φ a := (inclUnit_restrict_equivariant E s (Z (q t,q u))).symm
  have ht : aa - φ (Z (q (s*t),q u)) + φ (Z (q s,q (t*u))) - φ d = 0 := by
    rw [ha,q.map_mul,q.map_mul]
    exact hc
  exact ht

/-- The native absolute continuous H² class of an inflated finite-stage
cocycle, using the actual algebraic closure's units. -/
def finiteStageH2Class (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E)) :
    continuousCohomology 2 (AbsoluteUnitTop B) :=
  nativeAbsoluteUnitClass (inflateStageTwo E z)
    (inflateStageTwo_locallyConstant E z) (inflateStageTwo_cocycle E z)

/-- Every native absolute H² class comes from an actual cocycle on a
finite Galois stage. This theorem concerns the standard continuous
cochain complex, not an assumed direct-limit model of Brauer groups. -/
theorem absoluteH2_has_finite_stage (x : continuousCohomology 2 (AbsoluteUnitTop B)) :
    ∃ (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E)), finiteStageH2Class E z = x := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  obtain ⟨r,hr,hd,hx⟩ := nativeTwoClass_surjective (AbsoluteUnitTop B) (absoluteUnitOrbit B) x
  obtain ⟨E,z,hz⟩ := absolute_two_cocycle_finite_stage r hr hd
  have he : inflateStageTwo E z = r := funext fun s => funext fun t => hz s t
  exact ⟨E,z,(nativeAbsoluteUnitClass_congr (inflateStageTwo E z) r (inflateStageTwo_locallyConstant E z) hr
    (inflateStageTwo_cocycle E z) hd he).trans hx⟩


end FiniteRepresentation

end

section

open CategoryTheory Rep TopRep groupCohomology AlgEquiv
open FiniteTuples ContinuousCocycles ContinuousBoundaries
open AbsoluteUnits FixedUnits
open FiniteTwoCocycles FiniteRepresentation


namespace FiniteOneCochains

attribute [local instance] FieldTowers.finiteUnitAction

variable {B : Type} [Field B] [CharZero B]

abbrev stageKernel (E : Stage B) : OpenNormalSubgroup (GA B) where
  toSubgroup := (stageRestriction E).ker
  isOpen' := by
    change IsOpen ((AlgEquiv.restrictNormalHom E.toIntermediateField : GA B →* Gal(E/B)).ker :
      Set (GA B))
    rw [E.toIntermediateField.restrictNormalHom_ker]
    exact IntermediateField.fixingSubgroup_isOpen E.toIntermediateField

private def pair {G : Type} [One G] (s : G) : Fin 2 → G := ![1,s]

private theorem quotient_pair {G H : Type} [Group G] [Group H] (q : G →* H) (s : G) :
    (fun i => q (pair s i)) = pair (q s) := by
  funext i
  fin_cases i
  · exact map_one _
  · rfl

/-- A continuous one-cochain of absolute units descends to actual finite-stage
units, with the stage chosen to contain any previously specified stage. -/
theorem absolute_one_cochain_finite_stage_containing (E : Stage B)
    (u : GA B → AbsoluteUnitTop B) (hu : IsLocallyConstant u) :
    ∃ (F : Stage B), E.toIntermediateField ≤ F.toIntermediateField ∧
      ∃ (a : Gal(F/B) → Additive Fˣ), ∀ s, finiteStageUnitIncl F (a (stageRestriction F s)) = u s := by
  let X := AbsoluteUnitTop B
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (GA B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  let f (q : Fin 2 → GA B) : Additive (AlgebraicClosure B)ˣ := barOne X u q
  have hf : IsLocallyConstant f := barOne_locallyConstant X u hu (absoluteUnitOrbit B)
  have hEqv (g : GA B) (x : Fin 2 → GA B) :
      f (fun i => g * x i) = (g • f x : Additive (AlgebraicClosure B)ˣ) := by
    have h := barOne_equivariant X u g (fun i => g*x i)
    have hInv : (fun i => g⁻¹*(g*x i)) = x := by funext i; simp only [inv_mul_cancel_left]
    change X.ρ g (f (fun i => g⁻¹ * (g * x i))) = f (fun i => g * x i) at h
    change f (fun i => g * x i) = X.ρ g (f x)
    rw [hInv] at h
    exact h.symm
  obtain ⟨N,g,hg⟩ := locallyConstant_equivariant_tuple_factors f hf hEqv
  let M := N ⊓ stageKernel E
  have hMN : M.toSubgroup ≤ N.toSubgroup := inf_le_left (a := N) (b := stageKernel E)
  have hME : M.toSubgroup ≤ (stageRestriction E).ker := inf_le_right (a := N) (b := stageKernel E)
  let F := finiteStageOfOpen M
  have hE : E.toIntermediateField ≤ F.toIntermediateField := by
    change E.toIntermediateField ≤ IntermediateField.fixedField M.toSubgroup
    have h' : M.toSubgroup ≤ E.toIntermediateField.fixingSubgroup := by
      rw [← E.toIntermediateField.restrictNormalHom_ker]
      exact hME
    have h'' := IntermediateField.fixedField_le h'
    rwa [InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField] at h''
  let e := finiteStageQuotientEquiv M
  let q := QuotientGroup.mk' M.toSubgroup
  let p := QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id _) hMN
  have hp (s : GA B) : p (q s) = QuotientGroup.mk' N.toSubgroup s := rfl
  let Ψ : Additive Fˣ ≃+ ↥(Representation.invariants ((Rep.ofAlgebraAutOnUnits B (AlgebraicClosure B)).ρ.comp M.toSubgroup.subtype)) :=
    fixedFieldUnitsEquiv M.toSubgroup
  let gM (x : Fin 2 → GA B ⧸ M.toSubgroup) :
      ↥(Representation.invariants ((Rep.ofAlgebraAutOnUnits B (AlgebraicClosure B)).ρ.comp M.toSubgroup.subtype)) :=
    ⟨(g (fun i => p (x i))).val,fun a => (g (fun i => p (x i))).prop ⟨a.val,hMN a.prop⟩⟩
  let a (s : Gal(F/B)) : Additive Fˣ := Ψ.symm (gM (pair (e.symm s)))
  refine ⟨F,hE,a,fun s => ?_⟩
  have he : e.symm (stageRestriction F s) = q s := by
    rw [← quotient_equiv_is_restriction M s,e.symm_apply_apply]
  have hEval : f (pair s) = u s := by
    change X.ρ 1 (u (1⁻¹ * s)) = u s
    rw [inv_one,one_mul,map_one]
    rfl
  calc
    finiteStageUnitIncl F (a (stageRestriction F s)) =
        (show Additive (AlgebraicClosure B)ˣ from
          (gM (pair (e.symm (stageRestriction F s)))).val) := by
      change (Ψ (Ψ.symm _)).val = _
      rw [Ψ.apply_symm_apply]
    _ = (show Additive (AlgebraicClosure B)ˣ from
        (gM (fun i => q (pair s i))).val) := by rw [he,quotient_pair]
    _ = (show Additive (AlgebraicClosure B)ˣ from f (pair s)) := by
      change (g (fun i => p (q (pair s i)))).val = _
      simp only [hp]
      exact hg _
    _ = (show Additive (AlgebraicClosure B)ˣ from u s) := hEval


end FiniteOneCochains

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalCutTameIdentity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportRelation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarCutClosed
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSectionSupport

/-! # Two principal cuts are rationally equivalent on their scheme-theoretic intersection -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
attribute [local instance] topOpenNonempty
variable (a b : Γ(X,⊤)) (ha : a ≠ 0) (hb : b ≠ 0)
local notation "A" => verticalPoints a ha
local notation "B" => verticalPoints b hb
local notation "ua" => regularFunctionUnit a ha
local notation "v" => regularFunctionUnit b hb

include s in
/-- In fact the rational equivalence is supported on the common prime
divisors, which can be strictly smaller than the full intersection. -/
theorem principalCut_commutator_supported {D : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i]
    [_root_.AlgebraicGeometry.IsNoetherian D] (hi : ∀ x ∈ (A) ∩ (B), x ∈ Set.range i) (δ : CycleDimensionFunction X) :
    ∃ c ∈ rationalEquivalences (δ.onClosed i) (δ.dim (genericPoint X)-2), c.val =
      cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (horizontalCycle a (v) - horizontalCycle b (ua)) := by
  classical
  let T := (A) ∩ (B)
  have hterm (x : T) :
      ∃ c ∈ rationalEquivalences (δ.onClosed i) (δ.dim (genericPoint X)-2), c.val =
        cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (verticalCurveCycle s 0 (ua) (v) x.val) := by
    have hc := ((mem_verticalPoints a ha x.val).mp (Finset.mem_inter.mp x.prop).1).2
    let w := primeCurveTameFunction s (pointClosure X x.val) (by rw [pointClosure_generic]; exact hc) (ua) (v)
    have hx₀ : x.val ∉ X.basicOpen (0 : Γ(X,⊤)) := by rw [Scheme.basicOpen_zero]; exact Set.notMem_empty _
    simpa only [verticalCurveCycle,dif_pos (show coheight x.val = 1 ∧ _ from ⟨hc,hx₀⟩)]
      using primeFunction_restriction_isRelation i δ x.val hc (hi _ x.prop) w
  choose c hm he using hterm
  refine ⟨-(∑ x : T, c x),AddSubgroup.neg_mem _ (AddSubgroup.sum_mem _ (fun x _ ↦ hm x)),?_⟩
  rw [principalCut_tame_commutator s a b ha hb,map_neg]
  change -(((∑ x : T, c x) : degreeCycles _ _).val) = -_
  apply congrArg Neg.neg
  change (degreeCycles _ _).subtype (∑ x : T, c x) = _
  rw [map_sum,commonTameDivisor,map_sum]
  change (∑ x : T, (c x).val) = _
  simp_rw [he]
  exact Finset.sum_attach T (fun x : X ↦ cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (verticalCurveCycle s 0 (ua) (v) x))

/-- The ideal of the simultaneous scheme-theoretic zeros of the two functions. -/
abbrev jointZeroIdeal : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {a}) ⊔ Scheme.IdealSheafData.ofIdealTop (Ideal.span {b})

private theorem mem_jointZero (x : X) (hx : x ∈ (A) ∩ (B)) :
    x ∈ Set.range (jointZeroIdeal a b).subschemeι := by
  obtain ⟨ha',hb'⟩ := Finset.mem_inter.mp hx
  have hxa := ((mem_verticalPoints a ha x).mp ha').1
  have hxb := ((mem_verticalPoints b hb x).mp hb').1
  rw [Scheme.IdealSheafData.range_subschemeι,jointZeroIdeal,Scheme.IdealSheafData.support_sup]
  change x ∈ X.zeroLocus (U:=⊤) (Ideal.span {a} : Ideal Γ(X,⊤)) ∩ X.zeroLocus (U:=⊤) (Ideal.span {b} : Ideal Γ(X,⊤))
  rw [X.zeroLocus_span,X.zeroLocus_span,X.zeroLocus_singleton,X.zeroLocus_singleton]
  exact ⟨hxa,hxb⟩

include s in
theorem principalCut_commutator_on_jointZero (δ : CycleDimensionFunction X) :
    let i := (jointZeroIdeal a b).subschemeι
    letI := noetherian_of_immersion i
    ∃ c ∈ rationalEquivalences (δ.onClosed i) (δ.dim (genericPoint X)-2), c.val =
      cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩
        (scalarCut a (principalCycle (v).val) - scalarCut b (principalCycle (ua).val)) := by
  let i := (jointZeroIdeal a b).subschemeι
  letI := noetherian_of_immersion i
  simpa only [scalarCut_principal] using
    principalCut_commutator_supported s a b ha hb i (mem_jointZero a b ha hb) δ
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

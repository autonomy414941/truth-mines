/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.RationalFunction
public import TruthMines.Core.FieldTheory.C1.FiniteExtension
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Tsen's theorem

Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
first edition, Theorem 6.2.8 and Lemma 6.2.4. Every function field
in one variable over an algebraically closed field is C1. Both
the actual Mathlib function-field predicate and the intrinsic
finitely generated transcendence-degree-one formulation are included.
-/

@[expose] public noncomputable section
open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F]

/-- The C1 property is invariant under an actual field isomorphism. -/
theorem IsC1Field.of_ringEquiv (h : IsC1Field K) (e : K ≃+* F) : IsC1Field F := by
  intro n d hd hlt f hf
  obtain ⟨x,hx,hf'⟩ := h n d hd hlt (MvPolynomial.map e.symm.toRingHom f)
    (hf.map e.symm.toRingHom)
  refine ⟨e ∘ x,?_ ,?_⟩
  · intro he
    apply hx
    funext i
    apply e.injective
    simpa [Function.comp_apply] using congrFun he i
  · have hh := congrArg e hf'
    change e.toRingHom (MvPolynomial.eval x (MvPolynomial.map e.symm.toRingHom f)) = e 0 at hh
    rw [MvPolynomial.map_eval,MvPolynomial.map_map,map_zero] at hh
    have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id F := by ext; simp
    rwa [he,MvPolynomial.map_id] at hh

/-- Tsen's theorem for the native Mathlib function field: every
finite extension of k(t) over algebraically closed k is C1,
with no separability assumption on the function field. -/
theorem isC1Field_functionField [IsAlgClosed K] [Algebra (RatFunc K) F]
    [FunctionField K F] : IsC1Field F :=
  (isC1Field_ratFunc (K:=K)).finiteExtension

/-- Tsen's theorem in the intrinsic form: a field of finite type
as a field extension and of transcendence degree one over an
algebraically closed field is C1. The rational parameter is
obtained from an actual transcendence basis. -/
theorem isC1Field_of_trdeg_one (K F : Type u) [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] [Algebra.EssFiniteType K F] (htr : Algebra.trdeg K F = 1) :
    IsC1Field F := by
  let : Algebra.Transcendental K F := (trdeg_ne_zero_iff).1 (by rw [htr]; exact one_ne_zero)
  obtain ⟨t,ht⟩ := Algebra.Transcendental.transcendental (R:=K) (A:=F)
  let x : Unit → F := fun _ => t
  have hi : AlgebraicIndependent K x :=
    (algebraicIndependent_singleton_iff (R:=K) (x:=x) ()).2 ht
  have htb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [htr])
  let S := IntermediateField.adjoin K ({t} : Set F)
  have hrange : Set.range x = ({t} : Set F) := by
    ext z
    constructor
    · rintro ⟨_,rfl⟩
      simp [x]
    · intro hz
      exact ⟨(),(Set.mem_singleton_iff.mp hz).symm⟩
  let : Algebra.IsAlgebraic S F := by
    have ha := htb.isAlgebraic_field
    rw [hrange] at ha
    exact ha
  let : Algebra.EssFiniteType S F := Algebra.EssFiniteType.of_comp K S F
  let : FiniteDimensional S F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hs : IsC1Field S :=
    (isC1Field_ratFunc (K:=K)).of_ringEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv
  exact hs.finiteExtension

end TruthMines.Core.FieldTheory.C1

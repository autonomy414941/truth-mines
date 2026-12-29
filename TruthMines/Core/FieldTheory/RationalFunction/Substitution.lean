module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Relrank

/-! # Degree under substitution in a rational function field -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.FieldTheory.RationalFunction

open IntermediateField

variable {k : Type*} [Field k]

/-- Substitution of a nonconstant rational function for the variable,
as the actual field homomorphism through the simple intermediate field. -/
def rationalSubstitution (x : RatFunc k) (hx : ¬ ∃ c, x = RatFunc.C c) :
    RatFunc k →ₐ[k] RatFunc k :=
  (IntermediateField.adjoin k {x}).val.comp
    (RatFunc.algEquivOfTranscendental x (x.transcendental_of_ne_C hx)).toAlgHom

@[simp] theorem rationalSubstitution_X (x : RatFunc k) (hx : ¬ ∃ c, x = RatFunc.C c) :
    rationalSubstitution x hx RatFunc.X = x :=
  RatFunc.algEquivOfTranscendental_X x _

theorem rationalSubstitution_fieldRange (x : RatFunc k) (hx : ¬ ∃ c, x = RatFunc.C c) :
    (rationalSubstitution x hx).fieldRange = IntermediateField.adjoin k {x} := by
  let e := RatFunc.algEquivOfTranscendental x (x.transcendental_of_ne_C hx)
  ext z
  change (∃ y, rationalSubstitution x hx y = z) ↔ z ∈ IntermediateField.adjoin k {x}
  constructor
  · rintro ⟨y, rfl⟩
    exact (e y).property
  · intro hz
    obtain ⟨y,hy⟩ := e.surjective ⟨z,hz⟩
    exact ⟨y,congrArg Subtype.val hy⟩

/-- Degree of composition is multiplicative. The proof is the actual
intermediate-field tower formula, with no homogeneous polynomial or
cancellation estimate substituted for it. -/
theorem rationalSubstitution_degree (x y : RatFunc k)
    (hx : ¬ ∃ c, x = RatFunc.C c) :
    max (rationalSubstitution x hx y).num.natDegree
      (rationalSubstitution x hx y).denom.natDegree =
      max y.num.natDegree y.denom.natDegree * max x.num.natDegree x.denom.natDegree := by
  let f := rationalSubstitution x hx
  let A := IntermediateField.adjoin k {y}
  let B := IntermediateField.adjoin k {x}
  let C := IntermediateField.adjoin k {f y}
  have hA : A.map f = C := by
    dsimp [A,C]
    rw [IntermediateField.adjoin_map,Set.image_singleton]
  have htop : (⊤ : IntermediateField k (RatFunc k)).map f = B := by
    rw [← AlgHom.fieldRange_eq_map]
    exact rationalSubstitution_fieldRange x hx
  have hCB : C ≤ B := by
    rw [← hA,← htop]
    exact IntermediateField.map_mono f le_top
  have hd := IntermediateField.relfinrank_map_map A ⊤ f
  rw [hA,htop,IntermediateField.relfinrank_top_right] at hd
  have ht := IntermediateField.relfinrank_mul_finrank_top hCB
  rw [hd] at ht
  change Module.finrank A (RatFunc k) * Module.finrank B (RatFunc k) =
    Module.finrank C (RatFunc k) at ht
  rw [RatFunc.finrank_eq_max_natDegree,RatFunc.finrank_eq_max_natDegree,
    RatFunc.finrank_eq_max_natDegree] at ht
  exact ht.symm

end TruthMines.Core.FieldTheory.RationalFunction

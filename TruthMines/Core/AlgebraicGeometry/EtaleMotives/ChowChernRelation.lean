/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleChowFormula

/-! # The higher Chow Chern operators from the projective relation

For a rank `n+1` bundle the top power of the positive hyperplane line
has a unique expansion in the lower powers. The coefficient at
`ξ^(n-j)` is `(-1)^j c_(j+1)`. We keep this quotient-line
convention throughout. Stacks 42.37.1, 42.38.2–3. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace ChowChern
universe u
variable {K : Type u} [Field K] {P X : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian X]
  (π : P ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
  {M : P.Modules} {n : ℕ} (h : IsPolarizedBundle n K π s M)
local notation "F" => Graded.pull π s (π ≫ s) rfl (polarized_pureDimension n K π s M h)
local notation "C" => Graded.cap (π ≫ s) (h.rankOne n K π s M)

abbrev expansionIso : (Fin (n+1) → Graded.Family s) ≃+ Graded.Family (π ≫ s) :=
  AddEquiv.ofBijective _ (familyProjectiveBundle_bijective n K π s (h.rankOne n K π s M)
    (polarized_pureDimension n K π s M h) h)

/-- The coefficients of the highest power of the geometric hyperplane operator. -/
def coefficients : Graded.Family s →+ (Fin (n+1) → Graded.Family s) :=
  (expansionIso π s h).symm.toAddMonoidHom.comp
    ((Columns.rep C (n+1)).comp F)

/-- The signed coefficients are the positive-degree Chow Chern operators;
`j = 0` gives the first Chern operator. -/
def positive (j : Fin (n+1)) : Graded.Family s →+ Graded.Family s :=
  ((-1 : ℤ)^j.val) • ((Pi.evalAddMonoidHom _ j).comp (coefficients π s h))

theorem coefficients_spec (a : Graded.Family s) :
    Graded.expansion π s (π ≫ s) rfl (polarized_pureDimension n K π s M h)
      (h.rankOne n K π s M) (coefficients π s h a) = (C)^[n+1] (F a) :=
  (AddEquiv.apply_symm_apply (expansionIso π s h) _).trans (Columns.rep_apply C (n+1) (F a))

theorem coefficients_unique (a : Graded.Family s) (b : Fin (n+1) → Graded.Family s)
    (H : Graded.expansion π s (π ≫ s) rfl (polarized_pureDimension n K π s M h)
      (h.rankOne n K π s M) b = (C)^[n+1] (F a)) : b = coefficients π s h a :=
  (expansionIso π s h).injective (H.trans (coefficients_spec π s h a).symm)

theorem signed_positive (a : Graded.Family s) (j : Fin (n+1)) :
    ((-1 : ℤ)^j.val) • positive π s h j a = coefficients π s h a j := by
  change ((-1 : ℤ)^j.val) • (((-1 : ℤ)^j.val) • (coefficients π s h a j)) = _
  rw [← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

/-- The projective relation in its integral signed form on honest Chow
groups; no operation is assumed or chosen prior to this equation. -/
theorem grothendieck_relation (a : Graded.Family s) :
    (∑ j : Fin (n+1), (C)^[n-j.val] (F (((-1 : ℤ)^j.val) • positive π s h j a))) =
      (C)^[n+1] (F a) := by
  simp only [signed_positive]
  exact coefficients_spec π s h a

/-- The signed projective relation characterizes its entire tuple of
higher Chern values uniquely on any Chow class. -/
theorem grothendieck_unique (a : Graded.Family s) (b : Fin (n+1) → Graded.Family s)
    (hb : (∑ j : Fin (n+1), (C)^[n-j.val] (F (((-1 : ℤ)^j.val) • b j))) =
      (C)^[n+1] (F a)) : b = fun j ↦ positive π s h j a := by
  have hh := coefficients_unique π s h a (fun j ↦ ((-1 : ℤ)^j.val) • b j) hb
  funext j
  have h' := (congrFun hh j).trans (signed_positive π s h a j).symm
  have hz := congrArg (fun v : Graded.Family s ↦ ((-1 : ℤ)^j.val) • v) h'
  simpa only [← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] using hz

end ChowChern
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

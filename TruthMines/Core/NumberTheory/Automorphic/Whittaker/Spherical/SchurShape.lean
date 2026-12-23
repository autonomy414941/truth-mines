module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Alternant
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurCharacter

/-!
# Schur shape of the actual spherical Whittaker function
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity
open scoped BigOperators

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {n : ℕ} (α : Fin n → ℂˣ)
local notation "ev" => MvPolynomial.eval (fun i => (α i : ℂ))

def castShape (p : Fin n → ℕ) (i : Fin n) : ℤ := p i

private theorem castShape_zero : castShape (n := n) 0 = 0 := by
  funext i
  rfl

private theorem castShape_addStrip (s : Fin n → ℕ) (I : Finset (Fin n)) :
    castShape (addStrip s I) = castShape s + stepTuple I := by
  funext i
  by_cases hi : i ∈ I <;> simp [castShape,addStrip,stepTuple,hi]

private theorem castShape_antitone (s : Fin n → ℕ) : Antitone (castShape s) ↔ Antitone s := by
  constructor
  · intro h i j hij
    exact Int.ofNat_le.mp (h hij)
  · intro h i j hij
    exact Int.ofNat_le.mpr (h hij)

private theorem eval_elem_eq_Euler (r : ℕ) :
    ev (elemPoly r) = minusculeEulerCoefficient α r := by
  rw [eval_elemPoly, minusculeEulerCoefficient_eq_sum]
  exact (Finset.sum_subtype _ (by intro J; simp [Finset.mem_powersetCard])
      (fun J => ∏ i ∈ J, (α i : ℂ))).symm

/-- The recurrence polynomial is the actual Schur character, by the
standard bialternant identity without specializing a denominator. -/
theorem schurTriangular_bialternant (s : Partition n) :
    centeredAlternant α (castShape s.val) = centeredAlternant α 0 * ev (schurTriangular s) := by
  classical
  let F (p : Fin n → ℕ) := if Antitone p then centeredAlternant α (castShape p) else 0
  have hzero (p : Fin n → ℕ) (hp : ¬ Antitone p) : F p = 0 := ite_eq_right hp
  have hP (p : Fin n → ℕ) (hp : Antitone p) (J : Finset (Fin n)) :
      ev (elemPoly J.card) * F p =
        ∑ I : StripSet (n := n) J.card, F (addStrip p I.val) := by
    rw [eval_elem_eq_Euler,show F p = centeredAlternant α (castShape p) from ite_eq_left hp,
      centeredAlternant_pieri]
    apply Finset.sum_congr rfl
    intro I _
    rw [← castShape_addStrip]
    by_cases hI : Antitone (addStrip p I.val)
    · exact (ite_eq_left hI).symm
    · rw [hzero _ hI,castShape_addStrip]
      have hn : ¬ Antitone (castShape p + stepTuple I.val) := by
        rw [← castShape_addStrip,castShape_antitone]
        exact hI
      by_contra hval
      apply hn (antitone_if_no_adjacent_ascent _ ?_)
      intro i j hij
      by_contra hh
      have ha : (castShape p + stepTuple I.val) i < (castShape p + stepTuple I.val) j :=
        lt_of_not_ge hh
      exact hval (centeredAlternant_add_eq_zero_of_ascent α (castShape p)
        ((castShape_antitone _).mpr hp) I.val hij ha)
  have hh := eq_eval_schurTriangular_of_pieri (fun i => (α i : ℂ)) F hzero hP s
  have hs : F s.val = centeredAlternant α (castShape s.val) := ite_eq_left s.property
  have h0 : F 0 = centeredAlternant α 0 := by
    change (if Antitone (0 : Fin n → ℕ) then centeredAlternant α (castShape 0) else 0) = _
    rw [ite_eq_left (by intro i j hij; exact le_rfl),castShape_zero]
  rw [hs,h0] at hh
  exact hh

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

/-- The normalized value of the actual spherical Whittaker function on
every nonnegative dominant tuple has the Schur shape, including repeated
complex inducing values. Its independent Haar value at the identity is
the remaining absolute scalar. -/
theorem normalizedTorusValue_schur_shape (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (s : Partition n) :
    normalizedTorusValue v α ψ hψ.smoothGeneric (castShape s.val) =
      normalizedTorusValue v α ψ hψ.smoothGeneric 0 * ev (schurTriangular s) := by
  classical
  let F (p : Fin n → ℕ) := normalizedTorusValue v α ψ hψ.smoothGeneric (castShape p)
  have hzero (p : Fin n → ℕ) (hp : ¬ Antitone p) : F p = 0 :=
    normalizedTorusValue_non_dominant v α ψ hψ _ (hp ∘ (castShape_antitone p).mp)
  have hP (p : Fin n → ℕ) (hp : Antitone p) (J : Finset (Fin n)) :
      ev (elemPoly J.card) * F p =
        ∑ I : StripSet (n := n) J.card, F (addStrip p I.val) := by
    rw [eval_elem_eq_Euler]
    change _ * normalizedTorusValue v α ψ hψ.smoothGeneric (castShape p) = _
    rw [minusculeWhittaker_pieri v α ψ hψ _ ((castShape_antitone p).mpr hp) J]
    apply Finset.sum_congr rfl
    intro I _
    change _ = normalizedTorusValue v α ψ hψ.smoothGeneric (castShape (addStrip p I.val))
    rw [castShape_addStrip]
  have hh := eq_eval_schurTriangular_of_pieri (fun i => (α i : ℂ)) F hzero hP s
  change F s.val = _
  rw [show F 0 = normalizedTorusValue v α ψ hψ.smoothGeneric 0 from
    congrArg (normalizedTorusValue v α ψ hψ.smoothGeneric) castShape_zero] at hh
  exact hh

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

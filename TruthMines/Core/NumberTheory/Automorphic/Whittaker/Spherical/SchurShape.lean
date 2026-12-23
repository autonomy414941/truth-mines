module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Vandermonde
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Alternant
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.LaurentLines
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurCharacter
import Mathlib.Order.Fin.Basic

/-! # Schur Shape -/

@[expose] public section

open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped BigOperators

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Intertwining Whittaker.Genericity Matrix CasselmanAlgebra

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
    ev (MvPolynomial.esymm (Fin n) ℂ r) = minusculeEulerCoefficient α r := by
  rw [minusculeEulerCoefficient_eq_sum]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]

/-- The numerical bialternant identity before division. -/
theorem schurTriangular_bialternant (s : SchurPartition n) :
    centeredAlternant α (castShape s.val) = centeredAlternant α 0 * ev (schurTriangular s) := by
  classical
  let F (p : Fin n → ℕ) := if Antitone p then centeredAlternant α (castShape p) else 0
  have hzero (p : Fin n → ℕ) (hp : ¬ Antitone p) : F p = 0 := ite_eq_right hp
  have hP (p : Fin n → ℕ) (hp : Antitone p) (J : Finset (Fin n)) :
      ev (MvPolynomial.esymm (Fin n) ℂ J.card) * F p =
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
      have hstep (i j : Fin n) (hij : IsSimpleRoot i j) :
          (castShape p + stepTuple I.val) j ≤ (castShape p + stepTuple I.val) i := by
        by_contra hh
        exact hval (centeredAlternant_add_eq_zero_of_ascent α (castShape p)
          ((castShape_antitone _).mpr hp) I.val hij (lt_of_not_ge hh))
      apply hn
      cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n =>
        exact Fin.antitone_iff_succ_le.mpr (fun i => hstep i.castSucc i.succ rfl)
  have hh := eq_eval_schurTriangular_of_pieri (fun i => (α i : ℂ)) F hzero hP s
  have hs : F s.val = centeredAlternant α (castShape s.val) := ite_eq_left s.property
  have h0 : F 0 = centeredAlternant α 0 := by
    change (if Antitone (0 : Fin n → ℕ) then centeredAlternant α (castShape 0) else 0) = _
    rw [ite_eq_left (by intro i j hij; exact le_rfl),castShape_zero]
  rw [hs,h0] at hh
  exact hh

/-- The usual alternant determinant before evaluation at a tuple. -/
def polynomialAlternant (m : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  (Matrix.of fun i j : Fin n => MvPolynomial.X i ^ (m j + descentExponents j)).det

private theorem eval_polynomialAlternant (m : Fin n → ℕ) :
    ev (polynomialAlternant m) = centeredAlternant α (castShape m) := by
  unfold polynomialAlternant centeredAlternant alternant
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ev (MvPolynomial.X i ^ (m j + descentExponents j)) =
    (α i : ℂ)^(castShape m j + staircase j)
  rw [map_pow,MvPolynomial.eval_X,← zpow_natCast]
  simp [castShape,staircase,Nat.cast_add]

theorem schurTriangular_polynomial_bialternant (s : SchurPartition n) :
    polynomialAlternant s.val = polynomialAlternant 0 * schurTriangular s := by
  apply MvPolynomial.funext_set (fun _ : Fin n => {x : ℂ | ‖x‖=1})
    (fun _ => infinite_unit_circle)
  intro x hx
  let a (i : Fin n) : ℂˣ := Units.mk0 (x i) (by
    have hi : ‖x i‖ = 1 := hx i (Set.mem_univ _)
    intro h
    simp [h] at hi)
  change MvPolynomial.eval (fun i => (a i : ℂ)) (polynomialAlternant s.val) =
    MvPolynomial.eval (fun i => (a i : ℂ)) (polynomialAlternant 0*schurTriangular s)
  rw [map_mul,eval_polynomialAlternant,eval_polynomialAlternant,castShape_zero]
  exact schurTriangular_bialternant a s

private theorem polynomialAlternant_zero_ne_zero :
    polynomialAlternant (0 : Fin n → ℕ) ≠ 0 := by
  let V := Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)
  have hM : Matrix.of (fun i j : Fin n => MvPolynomial.X i ^ ((0 : Fin n → ℕ) j + descentExponents j)) =
      V.submatrix id Fin.revPerm := by
    ext i j : 1
    simp [V,Matrix.vandermonde,descentExponents,Fin.val_rev,Nat.sub_sub,Nat.add_comm]
  rw [polynomialAlternant,hM,Matrix.det_permute']
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective
  exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (Fin.revPerm (n := n))).ne_zero) hV

/-- The standard Schur polynomial: the unique polynomial quotient of
the alternant of the partition by the staircase alternant. -/
def schurPolynomial (s : SchurPartition n) : MvPolynomial (Fin n) ℂ :=
  Classical.choose (show ∃ p, polynomialAlternant s.val = polynomialAlternant 0 * p from
    ⟨schurTriangular s,schurTriangular_polynomial_bialternant s⟩)

theorem schurPolynomial_bialternant (s : SchurPartition n) :
    polynomialAlternant s.val = polynomialAlternant 0 * schurPolynomial s :=
  Classical.choose_spec (show ∃ p, polynomialAlternant s.val = polynomialAlternant 0 * p from
    ⟨schurTriangular s,schurTriangular_polynomial_bialternant s⟩)

theorem schurPolynomial_eq_triangular (s : SchurPartition n) :
    schurPolynomial s = schurTriangular s :=
  mul_left_cancel₀ polynomialAlternant_zero_ne_zero
    ((schurPolynomial_bialternant s).symm.trans (schurTriangular_polynomial_bialternant s))

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

/-- The actual normalized dominant value satisfies the Schur formula. -/
theorem normalizedTorusValue_schur_shape (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (s : SchurPartition n) :
    normalizedTorusValue v α ψ hψ.smoothGeneric (castShape s.val) =
      normalizedTorusValue v α ψ hψ.smoothGeneric 0 * ev (schurTriangular s) := by
  classical
  let F (p : Fin n → ℕ) := normalizedTorusValue v α ψ hψ.smoothGeneric (castShape p)
  have hzero (p : Fin n → ℕ) (hp : ¬ Antitone p) : F p = 0 :=
    normalizedTorusValue_non_dominant v α ψ hψ _ (hp ∘ (castShape_antitone p).mp)
  have hP (p : Fin n → ℕ) (hp : Antitone p) (J : Finset (Fin n)) :
      ev (MvPolynomial.esymm (Fin n) ℂ J.card) * F p =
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

end Spherical

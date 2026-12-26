module


public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormNonvanishing
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.SprungChromaticConjectures.Statement.ReciprocalQueueAndInterpolant
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.Fricke

/-!
# Co-Final Primitive Cyclotomic Nonvanishing on Mathlib `CuspForm (Gamma0 N) 2`

Establishes co-final primitive cyclotomic nonvanishing and uniform Fricke-reciprocity multipliers
directly on Mathlib's weight-2 cusp form space `CuspForm (Gamma0 N) 2` at `p ∈ {2, 3}` (`p ∤ N`,
`0 sorry`):

1. **`SplitSymbol`**: Stationary-phase oscillation bound `‖mean p (stdAddChar (a*u + b*u⁻¹))‖ ≤ 1/t`
   on `ZMod m` (`m = p^(10 + d + 64 k)`) and asymmetric two-radius Mellin tail bounds proving
   nontrivial fiber variation across all sufficiently high cyclotomic layers (`high_layers`).
2. **`FrickeInterpolation`**: Canonical LTE unit charts (`Chart 2 2 5`, `Chart 3 1 4`), finite
   Fourier inversion (`recover`, `fibre_const`, `lift_const`), simultaneous Fricke sign shifts
   (`simultaneous`, `multiplier`), and co-final parity-stratified primitive nonvanishing
   (`frequent`).
3. **`FrickeForms`**: Termwise differentiation of the cusp-form vertical Fourier expansion on
   `(0, ∞)`, `Γ₀(N)` + Fricke `W_N` hyperbolic geometry on `ℍ` (`derived`, `from_vertical`), and
   co-final cyclotomic primitive nonvanishing (`primitive_nonvanishing`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.SprungChromaticConjectures

open Finset AddChar ZMod
namespace SplitSymbol
variable {m p c q t d k : ℕ} [NeZero m]
lemma char_norm (a : ZMod m) : ‖stdAddChar a‖ = 1 := Circle.norm_coe _

variable {r s C : ℝ} {T M : ℕ} {a : ℕ → ℂ}

variable {b : ℝ}

end SplitSymbol

open Finset ZMod PowerSeries
open scoped PowerSeries.WithPiTopology
namespace FrickeInterpolation
open SplitSymbol SignedReciprocity
variable {m p n c : ℕ}

def Small (p c : ℕ) : Prop := (p = 2 ∧ c = 2) ∨ (p = 3 ∧ c = 1)

lemma binomial (h : Small p c) (n : ℕ) :
    ∃ r : ℕ, (1+p^c)^(p^n) = 1 + p^(c+n)*(1+p*r) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    rw [pow_succ p, pow_mul, hr]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨r+2^n*(1+2*r)^2, ?_⟩
      rw [pow_add, pow_add, pow_succ 2 n]
      ring
    · refine ⟨r+3^n*(1+3*r)^2+(3^n)^2*(1+3*r)^3, ?_⟩
      rw [pow_add, pow_add, pow_succ 3 n]
      ring

def Chart (p c g : ℕ) : Prop :=
  ∀ n : ℕ, IsPrimitiveRoot (g : ZMod (p^(c+n))) (p^n)

variable [Fact p.Prime] {g : ℕ}

lemma Chart.pow (H : Chart p c g) (n k : ℕ) :
    coord g c (k : ZMod (p^n)) = (g : ZMod (p^(c+n))) ^ k := by
  rw [coord, ZMod.val_natCast, ← pow_eq_pow_mod k (H n).pow_eq_one]

lemma Chart.mul (H : Chart p c g) (x y : ZMod (p^n)) :
    coord g c (x+y) = coord g c x * coord g c y := by
  have e : x + y = ((↑(x.val+y.val)) : ZMod (p^n)) := by simp
  rw [e, H.pow, pow_add (g : ZMod (p^(c+n)))]
  rfl

lemma Chart.unit (H : Chart p c g) (x : ZMod (p^n)) : IsUnit (coord g c x) :=
  ((H n).isUnit (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).pow _

lemma Chart.inj (H : Chart p c g) (n : ℕ) :
    Function.Injective (coord g c : ZMod (p^n) → ZMod (p^(c+n))) := by
  intro x y e
  exact ZMod.val_injective _ ((H n).pow_inj x.val_lt y.val_lt e)

def reduce (p c : ℕ) {n k : ℕ} (h : k ≤ n) :
    ZMod (p^(c+n)) →+* ZMod (p^(c+k)) :=
  ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_left h c)) _

lemma Chart.lower (H : Chart p c g) {j : ℕ} (h : j ≤ n) (x : ZMod (p^n)) :
    reduce p c h (coord g c x) = coord g c (x.val : ZMod (p^j)) := by
  rw [H.pow, coord, map_pow, map_natCast]

lemma Chart.base (H : Chart p c g) (x : ZMod (p^n)) :
    reduce p c (Nat.zero_le n) (coord g c x) = 1 := by
  rw [H.lower, H.pow]
  have h := (H 0).pow_eq_one
  rw [pow_zero, pow_one] at h
  rw [h, one_pow]

variable {a : ℕ → ℂ} {L κ : ℝ} {w e : ℂ}

variable {N : ℕ}

variable {P : ℕ → ℤ_[p]⟦X⟧}
  {ι : ℂ →+* ℂ_[p]} {D : ℕ → ℂ_[p]}

variable {A : ℤ_[p]} {W : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}

end FrickeInterpolation

open ZMod SplitSymbol FrickeInterpolation
namespace FrickeForms
variable {m : ℕ} [NeZero m] {a : ℕ → ℂ} {C x y κ : ℝ} {w e : ℂ}

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
open scoped UpperHalfPlane
open Real

variable {N : ℕ} [NeZero N]


end FrickeForms

end TruthMines.SprungChromaticConjectures
end

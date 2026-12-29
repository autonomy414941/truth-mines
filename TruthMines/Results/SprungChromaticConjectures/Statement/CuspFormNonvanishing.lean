module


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
variable {r s C : ℝ} {T M : ℕ} {a : ℕ → ℂ}

def expansion (a : ℕ → ℂ) (r : ℝ) (u : ZMod m) : ℂ :=
  ∑' n : ℕ, a n * (r : ℂ)^(n+1) * stdAddChar (((n : ZMod m)+1)*u)

def symbol (a : ℕ → ℂ) (r s : ℝ) (w : ℂ) (B u : ZMod m) :=
  expansion a r u + w * expansion a s (B*u⁻¹)

variable {b : ℝ}

end SplitSymbol

open Finset ZMod PowerSeries
open scoped PowerSeries.WithPiTopology
namespace FrickeInterpolation
open SplitSymbol SignedReciprocity
variable {m p n c : ℕ}

variable [Fact p.Prime] {g : ℕ}

def coord (g c : ℕ) {p n : ℕ} [Fact p.Prime] (x : ZMod (p^n)) :
    ZMod (p^(c+n)) := (g : ZMod (p^(c+n))) ^ x.val

def dft {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (v : ZMod m) :=
  ∑ x, f x * stdAddChar (x*v)

lemma root_char {m : ℕ} [NeZero m] (v : ZMod m) (hv : IsUnit v) :
    IsPrimitiveRoot (stdAddChar v) m := by
  have e (l : ℕ) : stdAddChar v ^ l = 1 ↔ m ∣ l := by
    rw [← AddChar.map_nsmul_eq_pow, ← (stdAddChar (N := m)).map_zero_eq_one,
      injective_stdAddChar.eq_iff, nsmul_eq_mul, ← mul_zero v, mul_comm v,
      hv.mul_left_inj, ZMod.natCast_eq_zero_iff]
  exact (IsPrimitiveRoot.iff_def _ _).mpr ⟨(e _).mpr (dvd_refl _), fun l => (e l).mp⟩

variable {a : ℕ → ℂ} {L κ : ℝ} {w e : ℂ}

def middle (κ : ℝ) (m : ℕ) := Real.exp (-(κ/m))

def raw (a : ℕ → ℂ) (κ : ℝ) (w : ℂ) [NeZero m] (B u : ZMod m) :=
  symbol a (middle κ m) (middle κ m) w B u

def parity (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) [NeZero m] (B u : ZMod m) :=
  raw a κ w B u + e * raw a κ w B (-u)

def Sign (w : ℂ) : Prop := w = 1 ∨ w = -1

def values (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) (g : ℕ)
    (B : ZMod (p^(c+n))) (x : ZMod (p^n)) :=
  parity a κ w e B (coord g c x)

variable {N : ℕ}

def fricke (N m : ℕ) : ZMod m := (-(N : ZMod m))⁻¹

def baseValues (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) (N g c : ℕ) (x : ZMod (p^n)) :=
  values a κ w e g (fricke N (p^(c+n))) x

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

abbrev S2 (N : ℕ) := CuspForm (Gamma0 N) 2

def W (N : ℕ) [NeZero N] (z : ℍ) : ℍ :=
  ⟨-1 / ((N : ℂ) * z), by
    have hn := NeZero.pos N
    have h1 := z.im_pos
    have h2 := z.ne_zero
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    have h3 : (N : ℂ)*z ≠ 0 := mul_ne_zero (by exact_mod_cast (NeZero.ne N)) h2
    have h4 := Complex.normSq_pos.mpr h3
    rw [neg_div, neg_neg]
    exact div_pos (mul_pos (by exact_mod_cast hn) h1) h4⟩

def Fricke (f : S2 N) (w : ℂ) : Prop :=
  ∀ z : ℍ, f (W N z) = -w * (N : ℂ) * (z : ℂ)^2 * f z

open TruthMines.Core.NumberTheory.EllipticArithmetic.IntegralFricke

def kappa (N : ℕ) : ℝ := 2*π / Real.sqrt N

variable {p c g : ℕ} [Fact p.Prime]

open SignedReciprocity
open scoped PowerSeries.WithPiTopology

def coeffs (f : S2 N) (n : ℕ) :=
  PowerSeries.coeff (n+1) (qExpansion 1 f) / ((n : ℂ)+1)

open TruthMines.Core.NumberTheory.EllipticArithmetic.IntegralFricke

variable {p c g : ℕ} [Fact p.Prime]

open SignedReciprocity
open scoped PowerSeries.WithPiTopology

end FrickeForms

end TruthMines.SprungChromaticConjectures
end

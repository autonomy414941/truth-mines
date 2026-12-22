module

public import Mathlib.Analysis.Fourier.ZMod
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Fourier

/-! # Primitive multiplicative twists as finite sums of rational translations -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Finset
open scoped Topology Real
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

open HeckeConverse

/-- Translate by the specified residue divided by the conductor. The cusp parameter
is multiplied by the positive-sign standard additive character, not its conjugate. -/
theorem qParam_rational_translate {q : ℕ} [NeZero q] (u : ZMod q) (τ : ℍ) :
    Function.Periodic.qParam 1 (((u.val : ℝ) / q +ᵥ τ : ℍ) : ℂ) =
      ZMod.stdAddChar u * Function.Periodic.qParam 1 (τ : ℂ) := by
  have hchar : ZMod.stdAddChar u = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * u.val / q) := by
    simpa using ZMod.stdAddChar_coe (N := q) (u.val : ℤ)
  rw [UpperHalfPlane.coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, hchar,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem term_translate (a : ℕ → ℂ) {q : ℕ} [NeZero q] (u : ZMod q) (τ : ℍ) (n : ℕ) :
    fourierTerm a ((u.val : ℝ) / q +ᵥ τ) n =
      ZMod.stdAddChar ((n : ZMod q) * u) * fourierTerm a τ n := by
  unfold fourierTerm
  rw [qParam_rational_translate, mul_pow, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  ring

/-- Clearing a Gauss-sum denominator turns a primitive twist into a weighted sum of
untwisted translates. This is valid for arbitrary polynomial-growth coefficients. -/
theorem primitive_twist_expansion {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) {a : ℕ → ℂ} (ha : PolynomialGrowth a) (τ : ℍ) :
    ∑ u : ZMod q, ψ u * fourier a ((u.val : ℝ) / q +ᵥ τ) =
      gaussSum ψ ZMod.stdAddChar * fourier (fun n => ψ⁻¹ (n : ZMod q) * a n) τ := by
  have ht (n : ℕ) :
      (∑ u : ZMod q, ψ u * fourierTerm a ((u.val : ℝ) / q +ᵥ τ) n) =
      gaussSum ψ ZMod.stdAddChar * fourierTerm (fun r => ψ⁻¹ (r : ZMod q) * a r) τ n := by
    simp only [term_translate, ← mul_assoc, ← Finset.sum_mul]
    have hG := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hψ (n : ZMod q)
    change (gaussSum ψ (ZMod.stdAddChar.mulShift (n : ZMod q))) * fourierTerm a τ n = _
    rw [hG]
    unfold fourierTerm
    ring
  have hsum := hasSum_sum (s := (univ : Finset (ZMod q)))
    (fun u _ => (hasSum_fourier ha ((u.val : ℝ) / q +ᵥ τ)).mul_left (ψ u))
  calc
    _ = ∑' n, ∑ u : ZMod q, ψ u * fourierTerm a ((u.val : ℝ) / q +ᵥ τ) n := hsum.tsum_eq.symm
    _ = ∑' n, gaussSum ψ ZMod.stdAddChar * fourierTerm (fun r => ψ⁻¹ (r : ZMod q) * a r) τ n :=
      tsum_congr ht
    _ = _ := by rw [tsum_mul_left]; rfl

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse

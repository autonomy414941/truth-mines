/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.SimpleRootCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.CompactInvariants.Exactness
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The genuine equal-rank JPSS quotient kernel and local parameter -/

@[expose] public section

set_option autoImplicit false

open Matrix NumberField Topology MeasureTheory MeasureTheory.Measure
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Whittaker TruthMines.Core.MeasureTheory.InverseCoset

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G[" v "," n "]" => (FinitePlaceGL (n + 1) v)
local notation "Q[" v "," n "]" => (LeftUnipotentQuotient (n+1) v)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The actual JPSS kernel on the left-unipotent quotient. The right
representative is inverted to use Mathlib's native quotient model. -/
noncomputable def equalRankZetaKernel
    (ρ : Representation ℂ G[v,n] V) (l : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G[v,n] W) (m : W →ₗ[ℂ] ℂ)
    (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (s : ℂ) (q : Q[v,n]) : ℂ :=
  let g := q.out⁻¹
  l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s

/-- The kernel evaluates at each actual matrix using that matrix, not
a choice-dependent representative. -/
theorem equalRankZetaKernel_projection
    (ρ : Representation ℂ G[v,n] V) (l : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G[v,n] W) (m : W →ₗ[ℂ] ℂ)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z)
    (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (s : ℂ) (g : G[v,n]) :
    equalRankZetaKernel v ρ l τ m w z Φ s (leftUnipotentProjection v g) =
      l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s := by
  let q := leftUnipotentProjection v g
  have hq : leftUnipotentProjection v q.out⁻¹ = q :=
    inverseCoset_out_inv (Gn.N (n+1) Fv) q
  obtain ⟨u, he⟩ := (inverseCoset_eq_iff (Gn.N (n+1) Fv) g q.out⁻¹).1 hq.symm
  have hTw : l (ρ (u.val * g) w) * m (τ (u.val * g) z) = l (ρ g w) * m (τ g z) := by
    rw [map_mul ρ, map_mul τ, Module.End.mul_apply, Module.End.mul_apply, hcovl, hcovm,
      mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hR := lastMatrixRow_mirabolic_mul (N_le_mirabolicSubgroup _ Fv u.prop) g
  have hdu : u.val.val.det = 1 :=
    (show (Pattern.full (n + 1)).Fits u.val.val from u.prop).det
  have hdet : (u.val * g).val.det = g.val.det := by
    rw [Units.val_mul, Matrix.det_mul, hdu, one_mul]
  change l (ρ q.out⁻¹ w) * m (τ q.out⁻¹ z) * Φ (lastMatrixRow q.out⁻¹) *
    (finitePlaceDetModule v (q.out⁻¹) : ℂ) ^ s = _
  rw [he, hTw, hR]
  simp only [finitePlaceDetModule, hdet]


private theorem isLocallyConstant_whittakerCoefficient
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (ell : V →ₗ[ℂ] ℂ) (w : V) :
    IsLocallyConstant (fun g : G[v,n] => ell (ρ g w)) := by
  let e : G[v,n] → (⊤ : Subgroup G[v,n]) := fun g => ⟨g, trivial⟩
  have he : Continuous e := continuous_id.subtype_mk _
  exact (((orbit_isLocallyConstant (⊤ : Subgroup G[v,n]) hρ w).comp_continuous he).comp ell)

/-- The descended integrand is continuous on the actual quotient. The
arbitrary choice of matrix representative does not enter this result. -/
theorem continuous_equalRankZetaKernel
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z)
    (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (hΦ : IsLocallyConstant Φ) (s : ℂ) :
    Continuous (equalRankZetaKernel v ρ l τ m w z Φ s) := by
  let π := leftUnipotentProjection (n := n+1) v
  have ho : IsOpenMap π := isOpenMap_inverseCoset (Gn.N (n+1) Fv)
  have hc : Continuous π := continuous_inverseCoset (Gn.N (n+1) Fv)
  have hsurj : Function.Surjective π := inverseCoset_surj (Gn.N (n+1) Fv)
  apply (ho.isQuotientMap hc hsurj).continuous_iff.2
  have hπ : (equalRankZetaKernel v ρ l τ m w z Φ s) ∘ π =
      fun g => l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s :=
    funext fun g => equalRankZetaKernel_projection v ρ l τ m hcovl hcovm w z Φ s g
  rw [hπ]
  have hD : Continuous (fun g : G[v,n] => (finitePlaceDetModule v g : ℂ)) :=
    Complex.continuous_ofReal.comp ((Place.fin v).continuous_moduleCharacter.comp
      (Units.continuous_val.comp GeneralLinearGroup.continuous_det))
  have hp : Continuous (fun g : G[v,n] => (finitePlaceDetModule v g : ℂ) ^ s) := by
    apply continuous_iff_continuousAt.2
    intro g
    let f : G[v,n] → ℂ := fun h => (finitePlaceDetModule v h : ℂ)
    have h1 : ContinuousAt f g := hD.continuousAt
    have h2 : ContinuousAt (fun x : ℂ => x ^ s) (f g) :=
      continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (finitePlaceDetModule_pos v g))
    exact h2.comp h1
  exact (((isLocallyConstant_whittakerCoefficient v ρ hρ l w).continuous.mul
    (isLocallyConstant_whittakerCoefficient v τ hτ m z).continuous).mul
      (hΦ.continuous.comp continuous_lastMatrixRow)).mul hp

/-- A local zeta integral on the genuine quotient. Absolute convergence
is stated separately for the tests to which the theorem is applied. -/
noncomputable def equalRankZeta
    (ρ : Representation ℂ G[v,n] V) (l : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G[v,n] W) (m : W →ₗ[ℂ] ℂ)
    (μ : Measure Q[v,n]) (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (s : ℂ) : ℂ :=
  ∫ q, equalRankZetaKernel v ρ l τ m w z Φ s q ∂μ

/-- The arithmetic residue cardinality is positive. -/
theorem finitePlaceResidueCard_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)

/-- The usual local parameter q raised to the negative complex exponent, as a unit. -/
noncomputable def finitePlaceLaurentParameter (s : ℂ) : ℂˣ :=
  Units.mk0 ((v.asIdeal.absNorm : ℂ) ^ (-s)) <|
    fun hzero => (by exact_mod_cast (finitePlaceResidueCard_pos v).ne' : (v.asIdeal.absNorm : ℂ) ≠ 0)
      ((Complex.cpow_eq_zero_iff _ _).1 hzero).1

/-- The usual evaluated Laurent polynomial at \(q^{-s}\). -/
noncomputable def finitePlaceLaurentEvaluate (p : LaurentPolynomial ℂ) (s : ℂ) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (finitePlaceLaurentParameter v s) p

local notation "q" => (v.asIdeal.absNorm : ℝ)

theorem finitePlaceLaurentParameter_norm (s : ℂ) :
    ‖(finitePlaceLaurentParameter v s : ℂ)‖ = q ^ (-s.re) := by
  have hq : 0 < q := by
    exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  change ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ = _
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]

/-- Every positive convergence radius corresponds to an actual right
half-plane in the complex local exponent. -/
theorem exists_right_halfPlane_parameter_norm_lt (r : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, ∀ s : ℂ, R < s.re → ‖(finitePlaceLaurentParameter v s : ℂ)‖ < r := by
  have hq : 1 < q := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  let R := -Real.log r / Real.log q
  refine ⟨R, fun s hs => ?_⟩
  rw [finitePlaceLaurentParameter_norm, Real.rpow_def_of_pos (zero_lt_one.trans hq),
    ← Real.exp_log hr, Real.exp_lt_exp]
  have h := (div_lt_iff₀ (Real.log_pos hq)).mp hs
  linarith [mul_comm s.re (Real.log q)]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

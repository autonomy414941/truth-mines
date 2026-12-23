/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.EqualRankUnit
public import Mathlib.MeasureTheory.Group.Action
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.LocalZetaKernel
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaOrbitGeometry
public import Mathlib.Algebra.Polynomial.Laurent
public import TruthMines.Core.NumberTheory.Arith.Place.Relative
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Laurent-polynomial subspace of the equal-rank local zeta integrals

Ordinary simultaneous right translation multiplies a genuine local
integral by each integer Laurent monomial on the actual unipotent
quotient, using the adopted Iwasawa diagonal. Together with the
unit test this proves Laurent stability in the
principal fractional ideal theorem of Jacquet–Piatetski-Shapiro–Shalika §2.7(ii).
-/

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

private theorem continuous_vecMul_fixed
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv) :
    Continuous (fun x : Fin (n + 1) → Fv => x ᵥ* A) := by
  apply continuous_pi
  intro j
  change Continuous (fun x : Fin (n + 1) → Fv => ∑ i, x i * A i j)
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private noncomputable def lastRowRightHomeomorph (a : G[v,n]) :
    (Fin (n + 1) → Fv) ≃ₜ (Fin (n + 1) → Fv) where
  toFun x := x ᵥ* a.val
  invFun x := x ᵥ* a⁻¹.val
  left_inv x := by
    change (x ᵥ* a.val) ᵥ* a⁻¹.val = x
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  right_inv x := by
    change (x ᵥ* a⁻¹.val) ᵥ* a.val = x
    rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
  continuous_toFun := continuous_vecMul_fixed v a.val
  continuous_invFun := continuous_vecMul_fixed v a⁻¹.val

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Simultaneous right translation multiplies an arbitrary convergent
equal-rank zeta integral by the inverse determinant monomial. -/
theorem exists_equalRank_JPSS_translate
    (ρ : Representation ℂ G[v,n] V) (l : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G[v,n] W) (m : W →ₗ[ℂ] ℂ)
    (μ : Measure Q[v,n]) [SMulInvariantMeasure G[v,n] Q[v,n] μ]
    (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : ℂ → Q[v,n] → ℂ)
    (hΦ : IsLocallyConstant Φ) (hΦc : HasCompactSupport Φ)
    (h : ∀ (g : G[v,n]) (s : ℂ), f s (leftUnipotentProjection v g) =
      l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s)
    (a : G[v,n]) :
    ∃ (w' : V) (z' : W) (Φ' : (Fin (n + 1) → Fv) → ℂ) (f' : ℂ → Q[v,n] → ℂ),
      IsLocallyConstant Φ' ∧ HasCompactSupport Φ' ∧
      (∀ (g : G[v,n]) (s : ℂ),
        f' s (leftUnipotentProjection v g) =
          l (ρ g w') * m (τ g z') * Φ' (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s) ∧
      ∀ s, Integrable (f s) μ → Integrable (f' s) μ ∧
        (∫ q, f' s q ∂μ) = ((finitePlaceDetModule v a : ℂ) ^ s)⁻¹ * (∫ q, f s q ∂μ) := by
  let e : Q[v,n] ≃ᵐ Q[v,n] :=
    { toFun := (a⁻¹ • ·)
      invFun := (a • ·)
      left_inv := smul_inv_smul a
      right_inv := inv_smul_smul a
      measurable_toFun := (continuous_const_smul a⁻¹).measurable
      measurable_invFun := (continuous_const_smul a).measurable }
  have he : MeasurePreserving e μ μ := by
    refine ⟨e.measurable, ?_⟩
    ext E hE
    rw [Measure.map_apply e.measurable hE]
    exact SMulInvariantMeasure.measure_preimage_smul a⁻¹ hE
  let aRow := lastRowRightHomeomorph v a
  let c : ℂ → ℂ := fun s => ((finitePlaceDetModule v a : ℂ) ^ s)⁻¹
  let f' : ℂ → Q[v,n] → ℂ := fun s q => c s * f s (e q)
  refine ⟨ρ a w, τ a z, Φ ∘ aRow, f', hΦ.comp_continuous aRow.continuous,
    hΦc.comp_homeomorph aRow, ?_, ?_⟩
  · intro g s
    have hp : e (leftUnipotentProjection v g) =
        leftUnipotentProjection v (g * a) := (inverseCoset_mul (Gn.N (n+1) Fv) g a).symm
    have hrow : lastMatrixRow (g * a) = aRow (lastMatrixRow g) := rfl
    have hd : (finitePlaceDetModule v (g * a) : ℂ) ^ s =
        (finitePlaceDetModule v g : ℂ) ^ s * (finitePlaceDetModule v a : ℂ) ^ s := by
      rw [finitePlaceDetModule_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (finitePlaceDetModule_pos v g).le
          (finitePlaceDetModule_pos v a).le s]
    have hane : (finitePlaceDetModule v a : ℂ) ≠ 0 := by
      exact_mod_cast (finitePlaceDetModule_pos v a).ne'
    have hpa : (finitePlaceDetModule v a : ℂ) ^ s ≠ 0 :=
      fun hzero => hane ((Complex.cpow_eq_zero_iff _ _).1 hzero).1
    have hc : c s * (finitePlaceDetModule v a : ℂ) ^ s = 1 := inv_mul_cancel₀ hpa
    have hmult : c s * ((finitePlaceDetModule v g : ℂ) ^ s * (finitePlaceDetModule v a : ℂ) ^ s) =
        (finitePlaceDetModule v g : ℂ) ^ s := by
      rw [mul_left_comm, hc, mul_one]
    change c s * f s (e (leftUnipotentProjection v g)) = _
    rw [hp, h (g * a) s, hd, hrow, map_mul ρ, map_mul τ,
      Module.End.mul_apply, Module.End.mul_apply]
    let R := l (ρ g (ρ a w)) * m (τ g (τ a z)) * Φ (aRow (lastMatrixRow g))
    change c s * (R * ((finitePlaceDetModule v g : ℂ) ^ s * (finitePlaceDetModule v a : ℂ) ^ s)) =
      R * (finitePlaceDetModule v g : ℂ) ^ s
    calc
      _ = R * (c s * ((finitePlaceDetModule v g : ℂ) ^ s * (finitePlaceDetModule v a : ℂ) ^ s)) := by ring
      _ = _ := congrArg (R * ·) hmult
  · intro s hf
    refine ⟨(he.integrable_comp_of_integrable hf).const_mul _, ?_⟩
    change (∫ q, c s * f s (e q) ∂μ) = c s * (∫ q, f s q ∂μ)
    rw [integral_const_mul, he.integral_comp e.measurableEmbedding]

/-- One actual finite-place GL matrix with determinant uniformizer to
the negative integer power. Higher entries are units equal to one. -/
noncomputable def monomialShift (k : ℤ) : G[v,n] :=
  iwasawaDiagonal v (fun i : Fin (n + 1) => if i = 0 then -k else 0)

theorem monomialShift_det_module (k : ℤ) :
    finitePlaceDetModule v (monomialShift (n := n) v k) = (v.asIdeal.absNorm : ℝ) ^ k := by
  have hdet : Matrix.GeneralLinearGroup.det (monomialShift (n := n) v k) =
      v.uniformizer ^ (-k) := by
    rw [monomialShift, iwasawaDiagonal, Gn.det_diag]
    simp [apply_ite (fun e : ℤ => v.uniformizer ^ e), Finset.prod_ite_eq']
  change (Place.fin v).moduleCharacter
    (Matrix.GeneralLinearGroup.det (monomialShift (n := n) v k) : Fv) = _
  rw [hdet, moduleCharacter_uniformizer_zpow, neg_neg]

/-- Exact residue-cardinality Laurent monomial, including negative
and zero powers, with the sign from simultaneous right translation. -/
theorem monomialShift_exponent (k : ℤ) (s : ℂ) :
    ((finitePlaceDetModule v (monomialShift (n := n) v k) : ℂ) ^ s)⁻¹ =
      ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ k := by
  have harg : (v.asIdeal.absNorm : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast]
    exact Complex.arg_ofReal_of_nonneg (finitePlaceResidueCard_pos v).le
  have hlo : -Real.pi < (k : ℝ) * (v.asIdeal.absNorm : ℂ).arg := by simpa [harg] using Real.pi_pos
  have hhi : (k : ℝ) * (v.asIdeal.absNorm : ℂ).arg ≤ Real.pi := by simpa [harg] using Real.pi_pos.le
  rw [monomialShift_det_module, Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_neg,
    ← Complex.cpow_int_mul' hlo hhi, Complex.cpow_int_mul]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

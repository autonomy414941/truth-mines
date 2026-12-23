/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.EqualRankUnit
public import Mathlib.MeasureTheory.Group.Action
public import TruthMines.Core.NumberTheory.Automorphic.CompactInvariants.Exactness
public import Mathlib.Algebra.Polynomial.Laurent
public import TruthMines.Core.NumberTheory.Arith.Place.Relative
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Laurent-polynomial subspace of the equal-rank local zeta integrals

The unit test and ordinary simultaneous right translation realize each
integer Laurent monomial on the actual unipotent quotient. In particular
the complex span of everywhere absolutely convergent tests contains the
usual evaluated Laurent-polynomial ring. This is the Laurent-ring
inclusion in Jacquet–Piatetski-Shapiro–Shalika §2.7(ii), not the
rationality or full fractional-ideal theorem.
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

private theorem measurable_left_smul_coset (a : G[v,n]) :
    Measurable (fun x : Q[v,n] => a • x) := by
  let _ : SecondCountableTopology G[v,n] := generalLinearGroup_secondCountable (F := Fv) (n + 1)
  exact QuotientGroup.measurable_from_quotient.2
    (QuotientGroup.measurable_coe.comp (measurable_const_mul a))

/-- The adopted quotient measure's right invariance as the native
measure-preserving action on inverse cosets. -/
instance leftUnipotentQuotientMeasure_smulInvariant :
    SMulInvariantMeasure G[v,n] Q[v,n] (leftUnipotentQuotientMeasure (n+1) v) := by
  constructor
  intro g S hS
  rw [← Measure.map_apply (measurable_left_smul_coset v g) hS]
  simpa only [inv_inv] using congrArg (fun μ : Measure Q[v,n] => μ S)
    (leftUnipotentQuotient_rightTranslation v g⁻¹)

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
      measurable_toFun := measurable_left_smul_coset v a⁻¹
      measurable_invFun := measurable_left_smul_coset v a }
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

/-- A genuine equal-rank unit test transported by simultaneous right
translation realizes the inverse determinant monomial on the actual
homogeneous quotient. -/
theorem exists_equalRank_JPSS_translate_of_unit
    (ρ : Representation ℂ G[v,n] V) (l : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G[v,n] W) (m : W →ₗ[ℂ] ℂ)
    (μ : Measure Q[v,n]) [SMulInvariantMeasure G[v,n] Q[v,n] μ]
    (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : Q[v,n] → ℂ)
    (hΦ : IsLocallyConstant Φ) (hΦc : HasCompactSupport Φ) (hf : Integrable f μ)
    (h1 : (∫ q, f q ∂μ) = 1)
    (h : ∀ (g : G[v,n]) (s : ℂ), f (leftUnipotentProjection v g) =
      l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s)
    (a : G[v,n]) :
    ∃ (w' : V) (z' : W) (Φ' : (Fin (n + 1) → Fv) → ℂ) (f' : ℂ → Q[v,n] → ℂ),
      IsLocallyConstant Φ' ∧ HasCompactSupport Φ' ∧
      (∀ (g : G[v,n]) (s : ℂ),
        f' s (leftUnipotentProjection v g) =
          l (ρ g w') * m (τ g z') * Φ' (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s) ∧
      ∀ s, Integrable (f' s) μ ∧ (∫ q, f' s q ∂μ) = ((finitePlaceDetModule v a : ℂ) ^ s)⁻¹ := by
  obtain ⟨w', z', Φ', f', hΦ', hΦc', hproj, hf'⟩ :=
    exists_equalRank_JPSS_translate v ρ l τ m μ w z Φ (fun _ => f) hΦ hΦc h a
  exact ⟨w', z', Φ', f', hΦ', hΦc', hproj, fun s => by
    simpa only [h1, mul_one] using hf' s hf⟩

/-- One actual finite-place GL matrix with determinant uniformizer to
the negative integer power. Higher entries are units equal to one. -/
noncomputable def monomialShift (k : ℤ) : G[v,n] :=
  Gn.diag fun i : Fin (n + 1) => if i = 0 then v.uniformizer ^ (-k) else 1

private theorem residue_card_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem monomialShift_det_module (k : ℤ) :
    finitePlaceDetModule v (monomialShift (n := n) v k) = (v.asIdeal.absNorm : ℝ) ^ k := by
  have hdet : Matrix.GeneralLinearGroup.det (monomialShift (n := n) v k) =
      v.uniformizer ^ (-k) := by
    apply Units.ext
    change (monomialShift (n := n) v k).val.det = ((v.uniformizer ^ (-k) : Fvˣ) : Fv)
    rw [monomialShift, Gn.val_diag, Matrix.det_diagonal]
    simp [apply_ite Units.val, Finset.prod_ite_eq', Units.val_zpow_eq_zpow_val]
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
    exact Complex.arg_ofReal_of_nonneg (residue_card_pos v).le
  have hlo : -Real.pi < (k : ℝ) * (v.asIdeal.absNorm : ℂ).arg := by simpa [harg] using Real.pi_pos
  have hhi : (k : ℝ) * (v.asIdeal.absNorm : ℂ).arg ≤ Real.pi := by simpa [harg] using Real.pi_pos.le
  rw [monomialShift_det_module, Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_neg,
    ← Complex.cpow_int_mul' hlo hhi, Complex.cpow_int_mul]

open scoped ENNReal

/-- The unit construction plus simultaneous right translation realizes
every Laurent monomial by a single actual test triple. This is the
Laurent-ring inclusion step, not a rationality theorem. -/
theorem exists_equalRank_JPSS_monomial
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z)
    (k : ℤ) :
    ∃ (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : ℂ → Q[v,n] → ℂ),
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      (∀ (g : G[v,n]) (s : ℂ),
        f s (leftUnipotentProjection v g) =
          l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s) ∧
      ∀ s, Integrable (f s) (leftUnipotentQuotientMeasure (n+1) v) ∧
        (∫ q, f s q ∂leftUnipotentQuotientMeasure (n+1) v) = ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ k := by
  obtain ⟨w, z, Φ, f, hΦ, hΦc, _, hF, hI, h1⟩ :=
    exists_equalRank_JPSS_unit v ρ hρ l hl τ hτ m hm hcovl hcovm
  obtain ⟨w', z', Φ', f', hΦ', hΦc', hF', h'⟩ :=
    exists_equalRank_JPSS_translate_of_unit v ρ l τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ f hΦ hΦc hI h1 hF
      (monomialShift v k)
  refine ⟨w', z', Φ', f', hΦ', hΦc', hF', fun s => ?_⟩
  exact ⟨(h' s).1, (h' s).2.trans (monomialShift_exponent v k s)⟩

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

/-- The ordinary complex linear span of actual local zeta integrals
from test triples absolutely convergent on the whole complex plane. -/
noncomputable def entireEqualRankZetaSpan
    (ρ : Representation ℂ G[v,n] V) (l : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G[v,n] W) (m : W →ₗ[ℂ] ℂ)
    (μ : Measure Q[v,n]) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ { F | ∃ (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ),
    IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
    (∀ s, Integrable (equalRankZetaKernel v ρ l τ m w z Φ s) μ) ∧
      F = equalRankZeta v ρ l τ m μ w z Φ }

/-- The usual local parameter q raised to the negative complex exponent, as a unit. -/
noncomputable def finitePlaceLaurentParameter (s : ℂ) : ℂˣ :=
  Units.mk0 ((v.asIdeal.absNorm : ℂ) ^ (-s)) <|
    fun hzero => (by exact_mod_cast (residue_card_pos v).ne' : (v.asIdeal.absNorm : ℂ) ≠ 0)
      ((Complex.cpow_eq_zero_iff _ _).1 hzero).1

/-- The usual evaluated Laurent polynomial at \(q^{-s}\). -/
noncomputable def finitePlaceLaurentEvaluate (p : LaurentPolynomial ℂ) (s : ℂ) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (finitePlaceLaurentParameter v s) p

/-- Evaluated Laurent polynomials belong to the span of genuine
equal-rank JPSS integrals. The test triples for monomials have
absolute convergence for every complex parameter. -/
theorem finitePlaceLaurentEvaluate_mem_entireEqualRankZetaSpan
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z)
    (p : LaurentPolynomial ℂ) :
    finitePlaceLaurentEvaluate v p ∈ entireEqualRankZetaSpan v ρ l τ m (leftUnipotentQuotientMeasure (n+1) v) := by
  refine p.induction_on' ?_ ?_
  · intro p p' hp hp'
    have e : finitePlaceLaurentEvaluate v (p + p') =
        finitePlaceLaurentEvaluate v p + finitePlaceLaurentEvaluate v p' := by
      ext s
      exact map_add _ _ _
    rw [e]
    exact Submodule.add_mem _ hp hp'
  · intro k c
    obtain ⟨w, z, Φ, f, hΦ, hΦc, hF, hfi⟩ :=
      exists_equalRank_JPSS_monomial v ρ hρ l hl τ hτ m hm hcovl hcovm k
    have he (s : ℂ) : equalRankZetaKernel v ρ l τ m w z Φ s = f s := by
      funext q
      have hq : leftUnipotentProjection v q.out⁻¹ = q :=
        inverseCoset_out_inv (Gn.N (n+1) Fv) q
      simpa only [equalRankZetaKernel, hq] using (hF q.out⁻¹ s).symm
    have hz : equalRankZeta v ρ l τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ ∈ entireEqualRankZetaSpan v ρ l τ m (leftUnipotentQuotientMeasure (n+1) v) :=
      Submodule.subset_span ⟨w, z, Φ, hΦ, hΦc, fun s => (he s).symm ▸ (hfi s).1, rfl⟩
    have hcalc (s : ℂ) : equalRankZeta v ρ l τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ s =
        ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ k := by
      rw [equalRankZeta, he]
      exact (hfi s).2
    have hval : finitePlaceLaurentEvaluate v (LaurentPolynomial.C c * LaurentPolynomial.T k) =
        c • equalRankZeta v ρ l τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ := by
      funext s
      rw [Pi.smul_apply, smul_eq_mul, hcalc, finitePlaceLaurentEvaluate,
        LaurentPolynomial.eval₂_C_mul_T]
      simp [finitePlaceLaurentParameter]
    rw [hval]
    exact Submodule.smul_mem _ _ hz

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

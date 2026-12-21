module

public import TruthMines.BHPSMumfordGaussManin.GaugeAndSaller
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BHPS Conjecture 5.1 & Saller Section 6: Filtered Algebraic de Rham / Katz–Oda Gauss–Manin Package

This module assembles the five main theorems of `TruthMines.BHPSMumfordGaussManin` on top of
Mathlib's `KaehlerDifferential` (`Ω[S⁄K]`) and the intrinsic Katz–Oda Gauss–Manin connection:

1. `bhps_curve_filtered_deRham_gaussManin_iso`: Exact filtered algebraic de Rham / Katz–Oda
   Gauss–Manin isomorphism for the unscaled BHPS genus-4 hyperelliptic curve
   `C_{7,τ} : Y² = h₇(u, τ)` (`arXiv:2510.00093`, Eq. `(1.1)`), plus universal base-change
   (`bhpsPullbackFilteredGMIso` and `bhpsTwistedPullbackFilteredGMIso`) along any characteristic-0
   differential field extension.
2. `x7_curve_deRham_eigenspace_gaussManin`: For every primitive character `i` (`i < 84`,
   `Nat.Coprime i 84`) of the BHPS cyclic cover `X_{7,τ} : y⁸⁴ = x¹³(x - 1)⁴³(x - τ)²⁹`, the
   `i`-th eigenspace is a genuine rank-2 horizontal direct summand of
   `AlgebraicDeRhamH1 BaseField X7CurveRing` carrying `matrixConnection ratFuncDeriv (x7CharGM2x2 i)`.
3. `bhps_conjecture_5_1_untwisted_relative_obstruction`: Over `BaseField = ℚ(τ)` itself (without
   root extraction or quadratic twist), for **all** character triples `(i₁, i₂, i₃ : ℕ)`, every
   horizontal morphism in either direction between `matrixConnection ratFuncDeriv (x7TripleGMMatrix i₁ i₂ i₃)`
   and `bhpsCurveFilteredGMModule.conn` is identically zero.
4. `bhps_conjecture_5_1_filtered_gaussManin_iso_over_quartic_kummer`: Over the degree-4 Kummer
   extension `s⁴ = τ` (`BHPSKummer4Ring := KummerRing BaseField 4 tauParam`, and universally on
   genuine `AlgebraicDeRhamH1` over any characteristic-0 differential field extension `(L, dL)`
   containing `s` with `s⁴ = φ(τ)`), the `(1, 25, 37)` tensor-triple connection is untwistedly
   filtered-isomorphic (`FilteredConnectionIso`, preserving the rank-4 `H^{1,0}` Hodge subspace)
   to the genuine Katz–Oda Gauss–Manin module of `C_{7,τ}`.
5. `saller_test_B_and_half_twist_claim_6_1_derivation`: Under Saller's quadratic substitution
   `τ(t) = (1 + t)² / (1 - t)²` (`doi:10.5281/zenodo.24214893`, Section 6.2), the untwisted
   pullback retains a half-integer residue obstruction at `t = -1` (`Test (B)`), whereas the
   quadratic-twisted BHPS curve `Ỹ² = (1 + t) h₇(u, τ(t))` is untwistedly filtered-isomorphic
   over `ℚ(t)` (`FilteredConnectionIso`) to the `(1, 25, 37)` tensor-triple Gauss–Manin module of
   Saller's cyclic sextic model `SallerCyclicRing` (`Claim 6.1` & `Test (A)`), deriving from first
   principles the twist factor `(1 + t)` noted as *"fitted, not derived"* in Saller Section 6.2.
-/

@[expose] public noncomputable section

namespace TruthMines.BHPSMumfordGaussManin

open Polynomial

/-! ## 1. Theorem 1: Genuine Filtered Gauss–Manin Realization of `C_{7,τ}` & Differential Base-Change -/

/-- **Theorem 1**: The intrinsic filtered algebraic de Rham / Katz–Oda Gauss–Manin module
`bhpsCurveFilteredGMModule` on `AlgebraicDeRhamH1 BaseField BHPSCurveRing`
(`Ω[BHPSCurveRing ⁄ BaseField] ⧸ d(BHPSCurveRing)`) of the BHPS genus-4 hyperelliptic curve
`C_{7,τ} : Y² = h₇(u, τ)` is filtered-isomorphic over `(BaseField, ratFuncDeriv)` to the explicit
`8 × 8` connection `bhpsGMMatrix` with rank-4 `H^{1,0}` Hodge subspace `firstHalfSubmodule8 BaseField`. -/
theorem bhps_curve_filtered_deRham_gaussManin_iso :
    Nonempty
      (FilteredConnectionIso
        bhpsCurveFilteredGMModule
        ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv bhpsGMMatrix,
          firstHalfSubmodule8 BaseField⟩) :=
  ⟨bhpsCurveFilteredGMIso⟩

theorem h7Poly_gm_reductions (k : Fin 8) :
    ∃ q_k : BaseField[X],
      (if k.val = 0 then 0 else C (k.val : BaseField) * X ^ (k.val - 1) * h7ScaledLiftP) +
        X ^ k.val * Polynomial.derivative h7ScaledLiftP -
        C (2⁻¹ : BaseField) * (X ^ k.val * h7ScaledLiftQ) =
      (∑ r : Fin 8, C (bhpsGMMatrix r k) * X ^ r.val) +
        hyperellipticExactOp h7Poly q_k := by
  rcases h7Scaled_gm_reductions k with ⟨q_k, hq_k⟩
  refine ⟨C (64 : BaseField) * q_k, ?_⟩
  have heq_op : hyperellipticExactOp h7Poly (C (64 : BaseField) * q_k) =
      hyperellipticExactOp h7ScaledPoly q_k := by
    have hinv_inv : ((64 : BaseField)⁻¹)⁻¹ = (64 : BaseField) := inv_inv (64 : BaseField)
    simpa [h7Poly, hinv_inv] using
      hyperellipticExactOp_C_mul ((64 : BaseField)⁻¹) (by norm_num) h7ScaledPoly q_k
  rw [heq_op]
  exact hq_k

theorem h7Poly_map_natDegree {L : Type*} [Field L] (φ : BaseField →+* L) :
    (h7Poly.map φ).natDegree = 2 * 4 + 1 := by
  rw [Polynomial.natDegree_map_eq_of_injective φ.injective, h7Poly_natDegree]

theorem h7Poly_map_bezout {L : Type*} [Field L] (φ : BaseField →+* L) :
    (h7BezoutA.map φ) * (h7Poly.map φ) +
      (h7BezoutB.map φ) * Polynomial.derivative (h7Poly.map φ) = 1 := by
  have h := congrArg (Polynomial.map φ) h7Poly_bezout
  simpa only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
    Polynomial.map_one] using h

theorem h7Poly_map_lift {L : Type*} [Field L] (dL : RingDeriv L)
    (φ : BaseField →+* L) (s : L)
    (hchain : ∀ f : BaseField, dL (φ f) = φ (ratFuncDeriv f) * s) :
    (C s * h7ScaledLiftQ.map φ) * (h7Poly.map φ) -
      (C s * h7ScaledLiftP.map φ) * Polynomial.derivative (h7Poly.map φ) =
      polyCoeffDeriv dL (h7Poly.map φ) := by
  rw [polyCoeffDeriv_map_chain ratFuncDeriv dL φ s hchain h7Poly]
  have h := congrArg (fun p => C s * p.map φ) h7Poly_lift
  simp only [Polynomial.map_sub, Polynomial.map_mul, ← Polynomial.derivative_map] at h
  linear_combination h

theorem hyperellipticExactOp_map {L : Type*} [Field L] [CharZero L]
    (φ : BaseField →+* L) (h q : BaseField[X]) :
    (hyperellipticExactOp h q).map φ = hyperellipticExactOp (h.map φ) (q.map φ) := by
  unfold hyperellipticExactOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_add, Polynomial.map_mul,
    ← Polynomial.derivative_map, Polynomial.map_C]
  have h2 : φ (2⁻¹ : BaseField) = (2⁻¹ : L) := by
    rw [map_inv₀, map_ofNat]
  rw [h2]

theorem hyperellipticExactOp_C_left {L : Type*} [Field L] (s : L) (h q : L[X]) :
    C s * hyperellipticExactOp h q = hyperellipticExactOp h (C s * q) := by
  unfold hyperellipticExactOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add]
  ring

theorem h7Poly_map_gm_reductions {L : Type*} [Field L] [CharZero L]
    (φ : BaseField →+* L) (s : L) (k : Fin 8) :
    ∃ q_k : L[X],
      (if k.val = 0 then 0 else C (k.val : L) * X ^ (k.val - 1) * (C s * h7ScaledLiftP.map φ)) +
        X ^ k.val * Polynomial.derivative (C s * h7ScaledLiftP.map φ) -
        C (2⁻¹ : L) * (X ^ k.val * (C s * h7ScaledLiftQ.map φ)) =
      (∑ r : Fin 8, C ((s • bhpsGMMatrix.map φ) r k) * X ^ r.val) +
        hyperellipticExactOp (h7Poly.map φ) q_k := by
  rcases h7Poly_gm_reductions k with ⟨q_k, hq_k⟩
  refine ⟨C s * q_k.map φ, ?_⟩
  have hmap := congrArg (fun p => C s * p.map φ) hq_k
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_add,
    hyperellipticExactOp_map, mul_add, hyperellipticExactOp_C_left] at hmap
  have hsum : C s * (∑ r : Fin 8, C (bhpsGMMatrix r k) * (X : BaseField[X]) ^ r.val).map φ =
      ∑ r : Fin 8, C ((s • bhpsGMMatrix.map φ) r k) * (X : L[X]) ^ r.val := by
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, C_mul]
    ring
  rw [hsum] at hmap
  have hlhs : C s * ((if k.val = 0 then 0 else C (k.val : BaseField) * X ^ (k.val - 1) * h7ScaledLiftP).map φ +
        (X ^ k.val * Polynomial.derivative h7ScaledLiftP).map φ -
        (C (2⁻¹ : BaseField) * (X ^ k.val * h7ScaledLiftQ)).map φ) =
      (if k.val = 0 then 0 else C (k.val : L) * X ^ (k.val - 1) * (C s * h7ScaledLiftP.map φ)) +
        X ^ k.val * Polynomial.derivative (C s * h7ScaledLiftP.map φ) -
        C (2⁻¹ : L) * (X ^ k.val * (C s * h7ScaledLiftQ.map φ)) := by
    have h2 : φ (2⁻¹ : BaseField) = (2⁻¹ : L) := by rw [map_inv₀, map_ofNat]
    have hk_map : (C (k.val : BaseField)).map φ = C (k.val : L) := by
      rw [Polynomial.map_C, map_natCast]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, Polynomial.map_zero, zero_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← Polynomial.derivative_map, h2]
      ring
    · simp only [hk0, ↓reduceIte, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      rw [hk_map, Polynomial.map_C, ← Polynomial.derivative_map, h2]
      ring
  rw [← hlhs]
  exact hmap

/-- Genuine filtered `KaehlerDifferential` algebraic de Rham / Katz–Oda Gauss–Manin module of the
pulled-back BHPS curve `Y² = (h7Poly.map φ)(u)` over any characteristic-0 differential field `(L, dL)`. -/
def bhpsPullbackFilteredGMModule {L : Type*} [Field L] [CharZero L]
    (dL : RingDeriv L) (φ : BaseField →+* L) (s : L)
    (hchain : ∀ f : BaseField, dL (φ f) = φ (ratFuncDeriv f) * s) :
    FilteredConnectionModule L dL :=
  hyperellipticFilteredGMModule dL (h7Poly_map_natDegree φ)
    (h7Poly_map_bezout φ) (h7Poly_map_lift dL φ s hchain)

/-- Filtered Gauss–Manin isomorphism for the pulled-back BHPS curve over `(L, dL)`. -/
def bhpsPullbackFilteredGMIso {L : Type*} [Field L] [CharZero L]
    (dL : RingDeriv L) (φ : BaseField →+* L) (s : L)
    (hchain : ∀ f : BaseField, dL (φ f) = φ (ratFuncDeriv f) * s) :
    FilteredConnectionIso
      (bhpsPullbackFilteredGMModule dL φ s hchain)
      ⟨Fin 8 → L, matrixConnection dL (s • bhpsGMMatrix.map φ), firstHalfSubmodule8 L⟩ :=
  hyperellipticFilteredGMIso8 dL (h7Poly_map_natDegree φ) (h7Poly_map_bezout φ)
    (h7Poly_map_lift dL φ s hchain) (s • bhpsGMMatrix.map φ)
    (h7Poly_map_gm_reductions φ s)

/-- Genuine filtered `KaehlerDifferential` algebraic de Rham / Katz–Oda Gauss–Manin module of a
quadratic-twisted pulled-back BHPS curve `Ỹ² = c · (h7Poly.map φ)(u)` (`c ≠ 0`). -/
def bhpsTwistedPullbackFilteredGMModule {L : Type*} [Field L] [CharZero L]
    (dL : RingDeriv L) (φ : BaseField →+* L) (s : L)
    (hchain : ∀ f : BaseField, dL (φ f) = φ (ratFuncDeriv f) * s)
    {c : L} (hc : c ≠ 0) :
    FilteredConnectionModule L dL :=
  have hdeg_c : (C c * h7Poly.map φ).natDegree = 2 * 4 + 1 := by
    rw [Polynomial.natDegree_C_mul hc, h7Poly_map_natDegree φ]
  have hbez_c : (C c⁻¹ * h7BezoutA.map φ) * (C c * h7Poly.map φ) +
      (C c⁻¹ * h7BezoutB.map φ) * Polynomial.derivative (C c * h7Poly.map φ) = 1 := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    calc (C c⁻¹ * h7BezoutA.map φ) * (C c * h7Poly.map φ) +
          (C c⁻¹ * h7BezoutB.map φ) * (C c * Polynomial.derivative (h7Poly.map φ))
        = (C c⁻¹ * C c) * ((h7BezoutA.map φ) * (h7Poly.map φ) +
            (h7BezoutB.map φ) * Polynomial.derivative (h7Poly.map φ)) := by ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, h7Poly_map_bezout φ, mul_one]
  have hlift_c : (C s * h7ScaledLiftQ.map φ + C (dL c / c)) * (C c * h7Poly.map φ) -
      (C s * h7ScaledLiftP.map φ) * Polynomial.derivative (C c * h7Poly.map φ) =
      polyCoeffDeriv dL (C c * h7Poly.map φ) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      polyCoeffDeriv_C_mul]
    have hcc : C (dL c / c) * C c = C (dL c) := by rw [← map_mul, div_mul_cancel₀ _ hc]
    calc (C s * h7ScaledLiftQ.map φ + C (dL c / c)) * (C c * h7Poly.map φ) -
          (C s * h7ScaledLiftP.map φ) * (C c * Polynomial.derivative (h7Poly.map φ))
        = C c * ((C s * h7ScaledLiftQ.map φ) * (h7Poly.map φ) -
            (C s * h7ScaledLiftP.map φ) * Polynomial.derivative (h7Poly.map φ)) +
          (C (dL c / c) * C c) * (h7Poly.map φ) := by ring
      _ = C c * polyCoeffDeriv dL (h7Poly.map φ) + C (dL c) * (h7Poly.map φ) := by
          rw [h7Poly_map_lift dL φ s hchain, hcc]
  hyperellipticFilteredGMModule dL hdeg_c hbez_c hlift_c

/-- Filtered Gauss–Manin isomorphism for a quadratic-twisted pulled-back BHPS curve. -/
def bhpsTwistedPullbackFilteredGMIso {L : Type*} [Field L] [CharZero L]
    (dL : RingDeriv L) (φ : BaseField →+* L) (s : L)
    (hchain : ∀ f : BaseField, dL (φ f) = φ (ratFuncDeriv f) * s)
    {c : L} (hc : c ≠ 0) :
    FilteredConnectionIso
      (bhpsTwistedPullbackFilteredGMModule dL φ s hchain hc)
      ⟨Fin 8 → L,
        matrixConnection dL (s • bhpsGMMatrix.map φ - (dL c / (2 * c)) • 1),
        firstHalfSubmodule8 L⟩ :=
  hyperellipticTwistFilteredGMIso8 dL (h7Poly_map_natDegree φ) (h7Poly_map_bezout φ)
    (h7Poly_map_lift dL φ s hchain) (s • bhpsGMMatrix.map φ)
    (h7Poly_map_gm_reductions φ s) hc

/-! ## 2. Theorem 2: Intrinsic `KaehlerDifferential` Eigenspaces of Cyclic Covers & BHPS `X_{7,τ}` -/

theorem tauParam_ne_one : tauParam ≠ 1 :=
  sub_ne_zero.mp tauParam_sub_one_ne_zero

theorem ratFuncDeriv_tauParam : ratFuncDeriv tauParam = 1 := by
  simp [tauParam]

theorem cyclicWeight_add_nat_ne_zero {K : Type*} [Field K] [CharZero K]
    {N : ℕ} (hN : 0 < N) {e i : ℕ} (hpos : 0 < (e * i) % N) (n : ℕ) :
    cyclicWeight K N e i + (n : K) ≠ 0 := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h0
  have hmul : (cyclicWeight K N e i + (n : K)) * (N : K) = 0 := by rw [h0, zero_mul]
  unfold cyclicWeight at hmul
  rw [add_mul, div_mul_cancel₀ _ hN_ne] at hmul
  have hcast : ((((e * i) % N + n * N : ℕ) : K)) = 0 := by
    push_cast
    exact hmul
  have hnat : (e * i) % N + n * N = 0 := Nat.cast_eq_zero.mp hcast
  omega

theorem cyclicWeight_sum_nondeg {K : Type*} [Field K] [CharZero K]
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ i n : ℕ) :
    (n : K) + 3 - cyclicWeight K N e₀ i - cyclicWeight K N e₁ i -
      cyclicWeight K N eτ i ≠ 0 := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h0
  have hmul : ((n : K) + 3 - cyclicWeight K N e₀ i - cyclicWeight K N e₁ i -
      cyclicWeight K N eτ i) * (N : K) = 0 := by rw [h0, zero_mul]
  unfold cyclicWeight at hmul
  have hexp : (((n + 3) * N : ℕ) : K) =
      (((e₀ * i) % N + (e₁ * i) % N + (eτ * i) % N : ℕ) : K) := by
    push_cast
    have hm : ((n : K) + 3) * (N : K) - (((e₀ * i) % N : ℕ) : K) -
        (((e₁ * i) % N : ℕ) : K) - (((eτ * i) % N : ℕ) : K) = 0 := by
      simpa only [sub_mul, div_mul_cancel₀ _ hN_ne] using hmul
    linear_combination hm
  have hnat : (n + 3) * N = (e₀ * i) % N + (e₁ * i) % N + (eτ * i) % N :=
    Nat.cast_inj.mp hexp
  have h0_lt : (e₀ * i) % N < N := Nat.mod_lt _ hN
  have h1_lt : (e₁ * i) % N < N := Nat.mod_lt _ hN
  have ht_lt : (eτ * i) % N < N := Nat.mod_lt _ hN
  have hn3 : 3 * N ≤ (n + 3) * N := Nat.mul_le_mul_right N (by omega)
  omega

/-- General horizontal direct-summand realization for any non-integral character `i` of a
punctured cyclic cover `CyclicCurveRing K τ N e₀ e₁ eτ`. -/
theorem cyclicCharDirectSummand_gaussManin {K : Type*} [Field K] [CharZero K]
    (dK : RingDeriv K) {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (he₀ : 0 < (e₀ * i) % N) (he₁ : 0 < (e₁ * i) % N) (heτ : 0 < (eτ * i) % N) :
    ∃ (incl : HorizontalMap
        (matrixConnection dK (hypergeomGM2x2 (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i)
          (cyclicWeight K N eτ i) τ (dK τ)))
        (cyclicGMConnection dK τ hN e₀ e₁ eτ))
      (proj : HorizontalMap
        (cyclicGMConnection dK τ hN e₀ e₁ eτ)
        (matrixConnection dK (hypergeomGM2x2 (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i)
          (cyclicWeight K N eτ i) τ (dK τ)))),
      proj.toLinearMap.comp incl.toLinearMap = LinearMap.id := by
  let α := cyclicWeight K N e₀ i
  let β := cyclicWeight K N e₁ i
  let γ := cyclicWeight K N eτ i
  let eBasis := twistedDeRhamBasisEquiv hτ0 hτ1 α β γ
    (cyclicWeight_add_nat_ne_zero hN he₀)
    (cyclicWeight_add_nat_ne_zero hN he₁)
    (cyclicWeight_add_nat_ne_zero hN heτ)
    (cyclicWeight_sum_nondeg hN e₀ e₁ eτ i)
  have hhor := twistedDeRhamBasisEquiv_horizontal dK hτ0 hτ1 α β γ
    (ringDeriv_cyclicWeight dK N e₀ i)
    (ringDeriv_cyclicWeight dK N e₁ i)
    (ringDeriv_cyclicWeight dK N eτ i)
    (cyclicWeight_add_nat_ne_zero hN he₀)
    (cyclicWeight_add_nat_ne_zero hN he₁)
    (cyclicWeight_add_nat_ne_zero hN heτ)
    (cyclicWeight_sum_nondeg hN e₀ e₁ eτ i)
  let inclLin := (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN).comp eBasis.symm.toLinearMap
  let projLin := eBasis.toLinearMap.comp (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN)
  refine ⟨⟨inclLin, fun v => ?_⟩, ⟨projLin, fun ξ => ?_⟩, ?_⟩
  · change (cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla
        (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN (eBasis.symm v)) =
      cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN
        (eBasis.symm ((matrixConnection dK (hypergeomGM2x2 α β γ τ (dK τ))).nabla v))
    rw [cyclicCharIncl_horizontal]
    congr 1
    apply eBasis.injective
    rw [eBasis.apply_symm_apply]
    exact (hhor (eBasis.symm v)).trans (by rw [eBasis.apply_symm_apply])
  · symm
    change eBasis (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN
        ((cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla ξ)) =
      (matrixConnection dK (hypergeomGM2x2 α β γ τ (dK τ))).nabla
        (eBasis (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN ξ))
    rw [cyclicCharProj_horizontal]
    exact hhor (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN ξ)
  · apply LinearMap.ext
    intro v
    change eBasis (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN
      (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN (eBasis.symm v))) = v
    rw [cyclicCharProj_comp_incl, eBasis.apply_symm_apply]

/-- Genuine affine coordinate ring of the punctured BHPS degree-84 cyclic cover
`X_{7,τ} : y⁸⁴ = x¹³ (x - 1)⁴³ (x - τ)²⁹` over `BaseField = ℚ(τ)`. -/
abbrev X7CurveRing : Type := CyclicCurveRing BaseField tauParam 84 13 43 29

private theorem x7_coprime_weights_check :
    (List.range 84).all (fun i =>
      !(Nat.gcd i 84 == 1) ||
        (decide (0 < i) && decide (0 < (13 * i) % 84) &&
         decide (0 < (43 * i) % 84) && decide (0 < (29 * i) % 84))) = true := by
  decide

private theorem x7_coprime_weights_pos {i : ℕ} (hi : i < 84) (hcop : Nat.Coprime i 84) :
    0 < i ∧ 0 < (13 * i) % 84 ∧ 0 < (43 * i) % 84 ∧ 0 < (29 * i) % 84 := by
  have hall := x7_coprime_weights_check
  rw [List.all_eq_true] at hall
  have hrow := hall i (List.mem_range.mpr hi)
  have hgcd : (Nat.gcd i 84 == 1) = true := beq_iff_eq.mpr hcop
  simp only [hgcd, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hrow
  exact ⟨hrow.1.1.1, hrow.1.1.2, hrow.1.2, hrow.2⟩

private theorem x7CharGM2x2_eq_cyclic (i : ℕ) :
    hypergeomGM2x2 (cyclicWeight BaseField 84 13 i) (cyclicWeight BaseField 84 43 i)
        (cyclicWeight BaseField 84 29 i) tauParam (ratFuncDeriv tauParam) =
      x7CharGM2x2 i := by
  rw [ratFuncDeriv_tauParam]
  unfold x7CharGM2x2 cyclicWeight x7Alpha x7Beta x7Gamma
  simp only [map_div₀, map_natCast, map_ofNat, Nat.cast_ofNat]

/-- **Theorem 2**: For every primitive character `i < 84` (`Nat.Coprime i 84`) of the BHPS cyclic
cover `X_{7,τ} : y⁸⁴ = x¹³(x - 1)⁴³(x - τ)²⁹` (including all 24 primitive characters and the two
Frobenius orbits `{1, 25, 37}` and `{1, 5, 25}`), the `i`-th eigenspace is a genuine rank-2
horizontal direct summand of `AlgebraicDeRhamH1 BaseField X7CurveRing` (`Ω[X7CurveRing ⁄ BaseField] ⧸ d(...)`)
carrying the Katz–Oda Gauss–Manin connection `matrixConnection ratFuncDeriv (x7CharGM2x2 i)`. -/
theorem x7_curve_deRham_eigenspace_gaussManin {i : ℕ} (hi : i < 84) (hcop : Nat.Coprime i 84) :
    ∃ (incl : HorizontalMap
        (matrixConnection ratFuncDeriv (x7CharGM2x2 i))
        (cyclicGMConnection ratFuncDeriv tauParam (by decide : 0 < 84) 13 43 29))
      (proj : HorizontalMap
        (cyclicGMConnection ratFuncDeriv tauParam (by decide : 0 < 84) 13 43 29)
        (matrixConnection ratFuncDeriv (x7CharGM2x2 i))),
      proj.toLinearMap.comp incl.toLinearMap = LinearMap.id := by
  rcases x7_coprime_weights_pos hi hcop with ⟨hi0, he0, he1, het⟩
  have hpkg := cyclicCharDirectSummand_gaussManin ratFuncDeriv tauParam_ne_zero tauParam_ne_one
    (by decide : 0 < 84) 13 43 29 hi0 hi he0 he1 het
  rwa [x7CharGM2x2_eq_cyclic i] at hpkg


/-! ## 3. Theorem 3: Relative Untwisted Gauss–Manin Obstruction Over `ℚ(τ)` for All `(i₁, i₂, i₃)` -/

/-- Order-reversing involution `k ↦ 7 - k` on `Fin 8`, turning lower-triangular `τ = 0` residues
into upper-triangular `τ = 0` residues. -/
def rev8 (k : Fin 8) : Fin 8 := ⟨7 - k.val, by omega⟩

@[simp]
theorem rev8_rev8 (k : Fin 8) : rev8 (rev8 k) = k := by
  ext; change 7 - (7 - k.val) = k.val; have := k.isLt; omega

/-- Conjugation of an `8 × 8` matrix by `rev8`. -/
def revMat8 {R : Type*} (A : Matrix (Fin 8) (Fin 8) R) : Matrix (Fin 8) (Fin 8) R :=
  fun i j => A (rev8 i) (rev8 j)

/-- Linear involution `v ↦ v ∘ rev8` on `Fin 8 → K`. -/
def rev8Equiv (K : Type*) [CommRing K] : (Fin 8 → K) ≃ₗ[K] (Fin 8 → K) where
  toFun v i := v (rev8 i)
  invFun v i := v (rev8 i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rev8Equiv_comm_nabla {K : Type*} [CommRing K] (dK : RingDeriv K)
    (A : Matrix (Fin 8) (Fin 8) K) (v : Fin 8 → K) :
    (matrixConnection dK (revMat8 A)).nabla (rev8Equiv K v) =
      rev8Equiv K ((matrixConnection dK A).nabla v) := by
  ext i
  change dK (v (rev8 i)) + ∑ j : Fin 8, A (rev8 i) (rev8 j) * v (rev8 j) =
    dK (v (rev8 i)) + ∑ k : Fin 8, A (rev8 i) k * v k
  congr 1
  let ePerm : Fin 8 ≃ Fin 8 :=
    { toFun := rev8, invFun := rev8, left_inv := rev8_rev8, right_inv := rev8_rev8 }
  exact Equiv.sum_comp ePerm (fun k => A (rev8 i) k * v k)

def x7TripleClearedPoly (i₁ i₂ i₃ : ℕ) : Matrix (Fin 8) (Fin 8) ℚ[X] :=
  fun i j => polyOfInts (mGet (x7ShiftedTripleClearedData i₁ i₂ i₃ []) i.val j.val)

theorem x7Triple_pole_eq (i₁ i₂ i₃ : ℕ) (r s : Fin 8) :
    algebraMap ℚ[X] BaseField (X * ((84 : ℚ[X]) * (X - 1))) *
        revMat8 (x7TripleGMMatrix i₁ i₂ i₃) r s =
      algebraMap ℚ[X] BaseField (revMat8 (x7TripleClearedPoly i₁ i₂ i₃) r s) := by
  let i := rev8 r
  let j := rev8 s
  have hmulX : (X * ((84 : ℚ[X]) * (X - 1))) = ((84 : ℚ[X]) * X * (X - 1)) := by ring
  rw [hmulX]
  change algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) * x7TripleGMMatrix i₁ i₂ i₃ i j =
    algebraMap ℚ[X] BaseField (polyOfInts (mGet (x7ShiftedTripleClearedData i₁ i₂ i₃ []) i.val j.val))
  rw [mGet_x7ShiftedTripleClearedData]
  have h0 : polyOfInts [] = 0 := rfl
  simp only [h0, ite_self, sub_zero, map_add, x7TripleGMMatrix, kroneckerSum3]
  rw [mul_add, mul_add]
  have hc1 := x7Cleared2x2_eq i₁ ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩
  have hc2 := x7Cleared2x2_eq i₂ ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩
  have hc3 := x7Cleared2x2_eq i₃ ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
  congr 1
  · congr 1
    · simp only [Fin.ext_iff]; split_ifs <;> [exact hc1; simp]
    · simp only [Fin.ext_iff]; split_ifs <;> [exact hc2; simp]
  · simp only [Fin.ext_iff]; split_ifs <;> [exact hc3; simp]

theorem bhpsShifted12537_pole_eq (i k : Fin 8) :
    algebraMap ℚ[X] BaseField (X * ((84 : ℚ[X]) * (X - 1))) *
        revMat8 bhpsShiftedTarget12537 i k =
      algebraMap ℚ[X] BaseField (revMat8 atw12537ClearedPoly i k) := by
  have hmulX : (X * ((84 : ℚ[X]) * (X - 1))) = ((84 : ℚ[X]) * X * (X - 1)) := by ring
  rw [hmulX]
  have hden_ne : algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero fun h0 => ?_
    have hev := congrArg (Polynomial.eval 2) h0; norm_num at hev
  have h := atw12537_base_eq (rev8 i) (rev8 k)
  change algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) *
      bhpsShiftedTarget12537 (rev8 i) (rev8 k) =
    algebraMap ℚ[X] BaseField (atw12537ClearedPoly (rev8 i) (rev8 k))
  unfold bhpsShiftedTarget12537
  rw [← h, mul_div_cancel₀ _ hden_ne]

private theorem x7Cleared2x2_eval0_zero_One (m : ℕ) :
    (polyOfInts (x7Cleared2x2Data m 0 1)).eval 0 = 0 := by
  simp [x7Cleared2x2Data, polyOfInts]

private theorem x7ShiftedTriple_eval0_of_lt (i₁ i₂ i₃ : ℕ) (diagShift : List ℤ)
    {i j : Fin 8} (hij : i.val < j.val) :
    (polyOfInts (mGet (x7ShiftedTripleClearedData i₁ i₂ i₃ diagShift) i.val j.val)).eval 0 = 0 := by
  rw [mGet_x7ShiftedTripleClearedData]
  have hne : i ≠ j := fun h => by subst h; omega
  simp only [hne, ↓reduceIte, sub_zero, Polynomial.eval_add]
  have ht1 : (if (i.val / 2) % 2 = (j.val / 2) % 2 ∧ i.val % 2 = j.val % 2
      then polyOfInts (x7Cleared2x2Data i₁ (i.val / 4) (j.val / 4)) else 0).eval 0 = 0 := by
    split_ifs with h1
    · have h01 : i.val / 4 = 0 ∧ j.val / 4 = 1 := by
        have := i.isLt; have := j.isLt; omega
      rw [h01.1, h01.2, x7Cleared2x2_eval0_zero_One]
    · simp
  have ht2 : (if i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2
      then polyOfInts (x7Cleared2x2Data i₂ ((i.val / 2) % 2) ((j.val / 2) % 2)) else 0).eval 0 = 0 := by
    split_ifs with h2
    · have h01 : (i.val / 2) % 2 = 0 ∧ (j.val / 2) % 2 = 1 := by
        have := i.isLt; have := j.isLt; omega
      rw [h01.1, h01.2, x7Cleared2x2_eval0_zero_One]
    · simp
  have ht3 : (if i.val / 4 = j.val / 4 ∧ (i.val / 2) % 2 = (j.val / 2) % 2
      then polyOfInts (x7Cleared2x2Data i₃ (i.val % 2) (j.val % 2)) else 0).eval 0 = 0 := by
    split_ifs with h3
    · have h01 : i.val % 2 = 0 ∧ j.val % 2 = 1 := by
        have := i.isLt; have := j.isLt; omega
      rw [h01.1, h01.2, x7Cleared2x2_eval0_zero_One]
    · simp
  rw [ht1, ht2, ht3, add_zero, add_zero]

private theorem revMat_x7Triple_upperTriangular (i₁ i₂ i₃ : ℕ) (r s : Fin 8) (hsr : s < r) :
    (revMat8 (x7TripleClearedPoly i₁ i₂ i₃) r s).eval 0 = 0 := by
  have hlt : (rev8 r).val < (rev8 s).val := by
    change 7 - r.val < 7 - s.val
    have := r.isLt; have := s.isLt; have : s.val < r.val := hsr; omega
  exact x7ShiftedTriple_eval0_of_lt i₁ i₂ i₃ [] hlt

private theorem revMat_atw12537_upperTriangular (i k : Fin 8) (hki : k < i) :
    (revMat8 atw12537ClearedPoly i k).eval 0 = 0 := by
  have hall := check_atw12537_eq
  unfold checkMatrix8Eq at hall
  rw [List.all_eq_true] at hall
  have hrow := hall (rev8 i).val (List.mem_range.mpr (rev8 i).isLt)
  rw [List.all_eq_true] at hrow
  have heq := polyOfInts_eq_of_pEq (hrow (rev8 k).val (List.mem_range.mpr (rev8 k).isLt))
  change (polyOfInts (mGet atw12537ClearedData (rev8 i).val (rev8 k).val)).eval 0 = 0
  rw [← heq]
  have hlt : (rev8 i).val < (rev8 k).val := by
    change 7 - i.val < 7 - k.val
    have := i.isLt; have := k.isLt; have : k.val < i.val := hki; omega
  exact x7ShiftedTriple_eval0_of_lt 1 25 37 [-357, 357] hlt

private theorem mod84_sum_mod42_check :
    (List.range 84).all (fun r => ((13 * r) % 84 + (29 * r) % 84) % 42 == 0) = true := by
  decide

private theorem x7Cleared2x2_diag_eval0_mul42 (m b : ℕ) (hb : b < 2) :
    ∃ k : ℤ, (polyOfInts (x7Cleared2x2Data m b b)).eval 0 = ((42 * k : ℤ) : ℚ) := by
  rcases b with _ | _ | b'
  · have hmod_eq : (13 * m) % 84 + (29 * m) % 84 =
        (13 * (m % 84)) % 84 + (29 * (m % 84)) % 84 := by
      rw [Nat.mul_mod 13 m 84, Nat.mul_mod 29 m 84]
    have hall := mod84_sum_mod42_check
    rw [List.all_eq_true] at hall
    have hr := beq_iff_eq.mp (hall (m % 84) (List.mem_range.mpr (Nat.mod_lt m (by decide))))
    rw [← hmod_eq] at hr
    let q : ℕ := ((13 * m) % 84 + (29 * m) % 84) / 42
    have hsum : (13 * m) % 84 + (29 * m) % 84 = 42 * q := by
      have hdiv := Nat.div_add_mod ((13 * m) % 84 + (29 * m) % 84) 42
      dsimp [q]; omega
    refine ⟨(q : ℤ) - 2, ?_⟩
    simp only [x7Cleared2x2Data, polyOfInts, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, Int.ofNat_eq_natCast]
    have hsumZ : (((13 * m) % 84 : ℕ) : ℤ) + (((29 * m) % 84 : ℕ) : ℤ) = 42 * (q : ℤ) := by
      exact_mod_cast hsum
    have hZ : (((13 * m) % 84 : ℕ) : ℤ) + (((29 * m) % 84 : ℕ) : ℤ) - 84 =
        42 * ((q : ℤ) - 2) := by linarith
    exact_mod_cast hZ
  · refine ⟨0, ?_⟩
    simp [x7Cleared2x2Data, polyOfInts]
  · omega

private theorem revMat_x7Triple_diag_mul42 (i₁ i₂ i₃ : ℕ) (j : Fin 8) :
    ∃ k : ℤ, (revMat8 (x7TripleClearedPoly i₁ i₂ i₃) j j).eval 0 = ((42 * k : ℤ) : ℚ) := by
  let r := rev8 j
  change ∃ k : ℤ,
    (polyOfInts (mGet (x7ShiftedTripleClearedData i₁ i₂ i₃ []) r.val r.val)).eval 0 =
      ((42 * k : ℤ) : ℚ)
  rw [mGet_x7ShiftedTripleClearedData]
  have h0 : polyOfInts [] = 0 := rfl
  simp only [↓reduceIte, and_self, h0, sub_zero, Polynomial.eval_add]
  rcases x7Cleared2x2_diag_eval0_mul42 i₁ (r.val / 4) (by omega) with ⟨k₁, hk₁⟩
  rcases x7Cleared2x2_diag_eval0_mul42 i₂ ((r.val / 2) % 2) (by omega) with ⟨k₂, hk₂⟩
  rcases x7Cleared2x2_diag_eval0_mul42 i₃ (r.val % 2) (by omega) with ⟨k₃, hk₃⟩
  refine ⟨k₁ + k₂ + k₃, ?_⟩
  rw [hk₁, hk₂, hk₃]
  push_cast
  ring

private theorem revMat_atw12537_diag_mod42 (i : Fin 8) :
    ∃ k : ℤ, (revMat8 atw12537ClearedPoly i i).eval 0 = ((42 * k + 21 : ℤ) : ℚ) := by
  let r := rev8 i
  have hall := check_atw12537_eq
  unfold checkMatrix8Eq at hall
  rw [List.all_eq_true] at hall
  have hrow := hall r.val (List.mem_range.mpr r.isLt)
  rw [List.all_eq_true] at hrow
  have heq := polyOfInts_eq_of_pEq (hrow r.val (List.mem_range.mpr r.isLt))
  change ∃ k : ℤ, (polyOfInts (mGet atw12537ClearedData r.val r.val)).eval 0 = ((42 * k + 21 : ℤ) : ℚ)
  rw [← heq]
  have hdiff : polyOfInts (mGet (x7ShiftedTripleClearedData 1 25 37 [-357, 357]) r.val r.val) =
      revMat8 (x7TripleClearedPoly 1 25 37) i i - polyOfInts [-357, 357] := by
    change polyOfInts (mGet (x7ShiftedTripleClearedData 1 25 37 [-357, 357]) r.val r.val) =
      polyOfInts (mGet (x7ShiftedTripleClearedData 1 25 37 []) r.val r.val) - polyOfInts [-357, 357]
    rw [mGet_x7ShiftedTripleClearedData, mGet_x7ShiftedTripleClearedData]
    have h0 : polyOfInts [] = 0 := rfl
    simp [h0]
  rw [hdiff, Polynomial.eval_sub]
  rcases revMat_x7Triple_diag_mul42 1 25 37 i with ⟨k₀, hk₀⟩
  have h357 : (polyOfInts [-357, 357]).eval 0 = (-357 : ℚ) := by
    simp [polyOfInts]
  refine ⟨k₀ + 8, ?_⟩
  rw [hk₀, h357]
  push_cast
  ring

private theorem rev8Equiv_symm_comm_nabla {K : Type*} [CommRing K] (dK : RingDeriv K)
    (A : Matrix (Fin 8) (Fin 8) K) (v : Fin 8 → K) :
    (matrixConnection dK A).nabla ((rev8Equiv K).symm v) =
      (rev8Equiv K).symm ((matrixConnection dK (revMat8 A)).nabla v) := by
  have h := rev8Equiv_comm_nabla dK A ((rev8Equiv K).symm v)
  have hvv : rev8Equiv K ((rev8Equiv K).symm v) = v := (rev8Equiv K).apply_symm_apply v
  rw [hvv] at h
  have h2 := congrArg (rev8Equiv K).symm h
  rw [(rev8Equiv K).symm_apply_apply] at h2
  exact h2.symm

/-- **Theorem 3 (Relative Untwisted Gauss–Manin Obstruction over `ℚ(τ)`)**:
Over `BaseField = ℚ(τ)` (without root extraction or quadratic hyperelliptic twist), for **all**
character triples `(i₁, i₂, i₃ : ℕ)`, every horizontal morphism in either direction between the
tensor-triple connection `matrixConnection ratFuncDeriv (x7TripleGMMatrix i₁ i₂ i₃)` and the
genuine Katz–Oda Gauss–Manin connection `bhpsCurveFilteredGMModule.conn` of `C_{7,τ}` is `0`. -/
theorem bhps_conjecture_5_1_untwisted_relative_obstruction (i₁ i₂ i₃ : ℕ) :
    (∀ Φ : HorizontalMap
        (matrixConnection ratFuncDeriv (x7TripleGMMatrix i₁ i₂ i₃))
        bhpsCurveFilteredGMModule.conn,
      Φ.toLinearMap = 0) ∧
    (∀ Ψ : HorizontalMap
        bhpsCurveFilteredGMModule.conn
        (matrixConnection ratFuncDeriv (x7TripleGMMatrix i₁ i₂ i₃)),
      Ψ.toLinearMap = 0) := by
  let E := bhpsCurveFilteredGMIso.trans bhpsShiftedGaugeIso12537
  let qPoly : ℚ[X] := (84 : ℚ[X]) * (X - 1)
  have hq0 : qPoly.eval 0 = (-84 : ℚ) := by simp [qPoly]
  have hq_ne : qPoly.eval 0 ≠ 0 := by rw [hq0]; norm_num
  constructor
  · intro Φ
    let eRev := rev8Equiv BaseField
    let Φ_rev : HorizontalMap
        (matrixConnection ratFuncDeriv (revMat8 (x7TripleGMMatrix i₁ i₂ i₃)))
        (matrixConnection ratFuncDeriv (revMat8 bhpsShiftedTarget12537)) :=
      { toLinearMap := eRev.toLinearMap.comp (E.equiv.toLinearMap.comp (Φ.toLinearMap.comp eRev.symm.toLinearMap))
        comm_nabla := fun v => by
          change (matrixConnection ratFuncDeriv (revMat8 bhpsShiftedTarget12537)).nabla
              (eRev (E.equiv (Φ.toLinearMap (eRev.symm v)))) =
            eRev (E.equiv (Φ.toLinearMap (eRev.symm
              ((matrixConnection ratFuncDeriv (revMat8 (x7TripleGMMatrix i₁ i₂ i₃))).nabla v))))
          rw [rev8Equiv_comm_nabla, E.comm_nabla, Φ.comm_nabla,
            rev8Equiv_symm_comm_nabla ratFuncDeriv (x7TripleGMMatrix i₁ i₂ i₃) v] }
    have hzero := horizontalMap_eq_zero_of_fuchsian_residue_obstruction
      (revMat8 (x7TripleGMMatrix i₁ i₂ i₃)) (revMat8 bhpsShiftedTarget12537)
      qPoly qPoly hq_ne hq_ne
      (revMat8 (x7TripleClearedPoly i₁ i₂ i₃)) (revMat8 atw12537ClearedPoly)
      (x7Triple_pole_eq i₁ i₂ i₃) bhpsShifted12537_pole_eq
      (revMat_x7Triple_upperTriangular i₁ i₂ i₃) revMat_atw12537_upperTriangular
      (fun z i j => by
        rcases revMat_atw12537_diag_mod42 i with ⟨kB, hkB⟩
        rcases revMat_x7Triple_diag_mul42 i₁ i₂ i₃ j with ⟨kG, hkG⟩
        rw [hq0, hkB, hkG]
        intro heq
        have hmul : (((42 * kB + 21 : ℤ) : ℚ) / (-84 : ℚ) + (z : ℚ)) * (-84 : ℚ) =
            (((42 * kG : ℤ) : ℚ) / (-84 : ℚ)) * (-84 : ℚ) := congrArg (· * (-84 : ℚ)) heq
        rw [add_mul, div_mul_cancel₀ _ (by norm_num), div_mul_cancel₀ _ (by norm_num)] at hmul
        have hint : 42 * kB + 21 - 84 * z = 42 * kG := by
          have hq : ((42 * kB + 21 - 84 * z : ℤ) : ℚ) = ((42 * kG : ℤ) : ℚ) := by
            push_cast at hmul ⊢; linear_combination hmul
          exact_mod_cast hq
        omega)
      Φ_rev
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun f => E.equiv.symm (eRev.symm (f (eRev v)))) hzero
    simpa [Φ_rev] using hv
  · intro Ψ
    let eRev := rev8Equiv BaseField
    let Ψ_rev : HorizontalMap
        (matrixConnection ratFuncDeriv (revMat8 bhpsShiftedTarget12537))
        (matrixConnection ratFuncDeriv (revMat8 (x7TripleGMMatrix i₁ i₂ i₃))) :=
      { toLinearMap := eRev.toLinearMap.comp (Ψ.toLinearMap.comp (E.equiv.symm.toLinearMap.comp eRev.symm.toLinearMap))
        comm_nabla := fun v => by
          change (matrixConnection ratFuncDeriv (revMat8 (x7TripleGMMatrix i₁ i₂ i₃))).nabla
              (eRev (Ψ.toLinearMap (E.equiv.symm (eRev.symm v)))) =
            eRev (Ψ.toLinearMap (E.equiv.symm (eRev.symm
              ((matrixConnection ratFuncDeriv (revMat8 bhpsShiftedTarget12537)).nabla v))))
          have hEsym : bhpsCurveFilteredGMModule.conn.nabla (E.equiv.symm (eRev.symm v)) =
              E.equiv.symm ((matrixConnection ratFuncDeriv bhpsShiftedTarget12537).nabla (eRev.symm v)) :=
            E.symm.comm_nabla (eRev.symm v)
          rw [rev8Equiv_comm_nabla, Ψ.comm_nabla, hEsym,
            rev8Equiv_symm_comm_nabla ratFuncDeriv bhpsShiftedTarget12537 v] }
    have hzero := horizontalMap_eq_zero_of_fuchsian_residue_obstruction
      (revMat8 bhpsShiftedTarget12537) (revMat8 (x7TripleGMMatrix i₁ i₂ i₃))
      qPoly qPoly hq_ne hq_ne
      (revMat8 atw12537ClearedPoly) (revMat8 (x7TripleClearedPoly i₁ i₂ i₃))
      bhpsShifted12537_pole_eq (x7Triple_pole_eq i₁ i₂ i₃)
      revMat_atw12537_upperTriangular (revMat_x7Triple_upperTriangular i₁ i₂ i₃)
      (fun z j i => by
        rcases revMat_atw12537_diag_mod42 i with ⟨kB, hkB⟩
        rcases revMat_x7Triple_diag_mul42 i₁ i₂ i₃ j with ⟨kG, hkG⟩
        rw [hq0, hkB, hkG]
        intro heq
        have hmul : (((42 * kG : ℤ) : ℚ) / (-84 : ℚ) + (z : ℚ)) * (-84 : ℚ) =
            (((42 * kB + 21 : ℤ) : ℚ) / (-84 : ℚ)) * (-84 : ℚ) := congrArg (· * (-84 : ℚ)) heq
        rw [add_mul, div_mul_cancel₀ _ (by norm_num), div_mul_cancel₀ _ (by norm_num)] at hmul
        have hint : 42 * kG - 84 * z = 42 * kB + 21 := by
          have hq : ((42 * kG - 84 * z : ℤ) : ℚ) = ((42 * kB + 21 : ℤ) : ℚ) := by
            push_cast at hmul ⊢; linear_combination hmul
          exact_mod_cast hq
        omega)
      Ψ_rev
    apply LinearMap.ext
    intro ξ
    have hξ := congrArg (fun f => eRev.symm (f (eRev (E.equiv ξ)))) hzero
    simpa [Ψ_rev] using hξ

/-! ## 4. Theorem 4: Untwisted Filtered Gauss–Manin Isomorphism Over the Quartic Kummer Extension -/

/-- Universal degree-4 Kummer coordinate ring `ℚ(τ)[s] ⧸ (s⁴ - τ)` adjoining `s = τ^{1/4}`. -/
abbrev BHPSKummer4Ring : Type := KummerRing BaseField 4 tauParam

/-- Derivation on `BHPSKummer4Ring` extending `ratFuncDeriv` with `s' = s / (4 τ)`. -/
def bhpsKummer4Deriv : RingDeriv BHPSKummer4Ring :=
  kummerDeriv ratFuncDeriv 4 tauParam (by norm_num) tauParam_ne_zero

def filteredConnectionIso_sub_scalar {R : Type*} [CommRing R] (dR : RingDeriv R)
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (F : Submodule R (Fin n → R)) (c : R)
    (e : FilteredConnectionIso
      ⟨Fin n → R, matrixConnection dR A, F⟩
      ⟨Fin n → R, matrixConnection dR B, F⟩) :
    FilteredConnectionIso
      ⟨Fin n → R, matrixConnection dR (A - c • 1), F⟩
      ⟨Fin n → R, matrixConnection dR (B - c • 1), F⟩ where
  equiv := e.equiv
  comm_nabla v := by
    have hcomm := e.comm_nabla v
    have hB : (matrixConnection dR (B - c • 1)).nabla (e.equiv v) =
        (matrixConnection dR B).nabla (e.equiv v) - c • (e.equiv v) := by
      ext i
      dsimp only [matrixConnection]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, sub_mul, Finset.sum_sub_distrib]
      have hci : (∑ k : Fin n, (c * if i = k then (1 : R) else 0) * e.equiv v k) = c * e.equiv v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hci]
      ring
    have hA : (matrixConnection dR (A - c • 1)).nabla v =
        (matrixConnection dR A).nabla v - c • v := by
      ext r
      dsimp only [matrixConnection]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, sub_mul, Finset.sum_sub_distrib]
      have hcr : (∑ k : Fin n, (c * if r = k then (1 : R) else 0) * v k) = c * v r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      rw [hcr]
      ring
    change (matrixConnection dR (B - c • 1)).nabla (e.equiv v) =
      e.equiv ((matrixConnection dR (A - c • 1)).nabla v)
    rw [hB, hA, map_sub, LinearEquiv.map_smul]
    change (matrixConnection dR B).nabla (e.equiv v) =
      e.equiv ((matrixConnection dR A).nabla v) at hcomm
    rw [hcomm]
  map_hodgeFil := e.map_hodgeFil

/-- Untwisted filtered Gauss–Manin isomorphism over the universal degree-4 Kummer ring
`BHPSKummer4Ring = ℚ(τ)[s] ⧸ (s⁴ - τ)` for BHPS Frobenius orbit `(1, 25, 37)`. -/
def bhpsKummer4FilteredGMIso :
    FilteredConnectionIso
      ⟨Fin 8 → BHPSKummer4Ring,
        matrixConnection bhpsKummer4Deriv (bhpsGMMatrix.map (algebraMap BaseField BHPSKummer4Ring)),
        firstHalfSubmodule8 BHPSKummer4Ring⟩
      ⟨Fin 8 → BHPSKummer4Ring,
        matrixConnection bhpsKummer4Deriv
          ((x7TripleGMMatrix 1 25 37).map (algebraMap BaseField BHPSKummer4Ring)),
        firstHalfSubmodule8 BHPSKummer4Ring⟩ := by
  let φ := algebraMap BaseField BHPSKummer4Ring
  have hchain : ∀ f : BaseField, bhpsKummer4Deriv (φ f) = φ (ratFuncDeriv f) * 1 := by
    intro f
    rw [mul_one]
    exact (kummerDeriv_isLift ratFuncDeriv 4 tauParam (by norm_num) tauParam_ne_zero).map_algebraMap f
  have hpkg := bhps12537GaugePkg
  have ePush := pushforwardBlockUpperGaugeIso bhpsKummer4Deriv φ 1 hchain
    bhpsGMMatrix bhpsShiftedTarget12537 bhpsGauge12537Base bhpsGauge12537Inv
    hpkg.1 hpkg.2.1 hpkg.2.2.1 hpkg.2.2.2.1 hpkg.2.2.2.2
  have h1A : (1 : BHPSKummer4Ring) • bhpsGMMatrix.map φ = bhpsGMMatrix.map φ := one_smul _ _
  have h1B : (1 : BHPSKummer4Ring) • bhpsShiftedTarget12537.map φ =
      (x7TripleGMMatrix 1 25 37).map φ -
        φ ((17 : BaseField) / (4 * tauParam)) • (1 : Matrix (Fin 8) (Fin 8) BHPSKummer4Ring) := by
    rw [one_smul]
    ext i j
    simp only [bhpsShiftedTarget12537, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_sub]
    split_ifs <;> simp
  rw [h1A, h1B] at ePush
  let uRoot := kummerRootUnit 4 tauParam (by decide) tauParam_ne_zero
  let u17 : BHPSKummer4Ringˣ := uRoot ^ (17 : ℤ)
  have hu_deriv : bhpsKummer4Deriv (uRoot : BHPSKummer4Ring) =
      φ (1 / (4 * tauParam)) * (uRoot : BHPSKummer4Ring) := by
    have hr := kummerDeriv_root ratFuncDeriv 4 tauParam (by norm_num) tauParam_ne_zero
    rw [ratFuncDeriv_tauParam] at hr
    simpa [bhpsKummer4Deriv, uRoot, kummerRootUnit] using hr
  have hu17_deriv : bhpsKummer4Deriv (u17 : BHPSKummer4Ring) =
      φ ((17 : BaseField) / (4 * tauParam)) * (u17 : BHPSKummer4Ring) := by
    have hz := ringDeriv_unit_zpow bhpsKummer4Deriv uRoot (φ (1 / (4 * tauParam))) hu_deriv 17
    dsimp [u17]
    rw [hz]
    congr 1
    have h17 : ((17 : ℤ) : BHPSKummer4Ring) = φ (17 : BaseField) := by
      simp only [Int.cast_ofNat, map_ofNat]
    rw [h17, ← map_mul]
    congr 1
    ring
  have eScalar := scalarUnitGaugeIso bhpsKummer4Deriv ((x7TripleGMMatrix 1 25 37).map φ)
    (firstHalfSubmodule8 BHPSKummer4Ring) u17 (φ ((17 : BaseField) / (4 * tauParam))) hu17_deriv
  exact ePush.trans eScalar.symm

private theorem nth_root_deriv_eq {L : Type*} [Field L]
    (dL : RingDeriv L) {n : ℕ} (hn : (n : L) ≠ 0) {t s : L} (ht : t ≠ 0) (hsn : s ^ n = t) :
    s ≠ 0 ∧ dL s = (dL t / ((n : L) * t)) * s := by
  have hs_ne : s ≠ 0 := by
    cases n with
    | zero => exact absurd (by simp : ((0 : ℕ) : L) = 0) hn
    | succ k =>
      intro h0; apply ht; rw [← hsn, h0, zero_pow (Nat.succ_ne_zero k)]
  refine ⟨hs_ne, ?_⟩
  have hdn : dL (s ^ n) = (n : L) * s ^ (n - 1) * dL s := RingDeriv.map_pow dL s n
  rw [hsn] at hdn
  have hpow : s ^ (n - 1) * s = t := by
    rw [← hsn]
    cases n with
    | zero => exact absurd (by simp : ((0 : ℕ) : L) = 0) hn
    | succ k => simp [pow_succ]
  have hnt : (n : L) * t ≠ 0 := mul_ne_zero hn ht
  rw [div_mul_eq_mul_div, eq_div_iff hnt]
  calc dL s * ((n : L) * t)
      = (n : L) * (s ^ (n - 1) * s) * dL s := by rw [hpow]; ring
    _ = ((n : L) * s ^ (n - 1) * dL s) * s := by ring
    _ = dL t * s := by rw [← hdn]

/-- **Theorem 4 (BHPS Conjecture 5.1 Filtered Gauss–Manin Isomorphism over Quartic Kummer Extensions)**:
1. Over the universal degree-4 Kummer algebra `BHPSKummer4Ring = ℚ(τ)[s] ⧸ (s⁴ - τ)`, `bhpsGMMatrix`
   and the `(1, 25, 37)` tensor-triple connection `x7TripleGMMatrix 1 25 37` are untwistedly
   filtered-isomorphic (`FilteredConnectionIso`, preserving `firstHalfSubmodule8`).
2. Directly on **genuine `KaehlerDifferential` cohomology**: over any characteristic-0 differential
   field extension `(L, dL, φ : BaseField →+* L)` satisfying `dL (φ f) = φ (ratFuncDeriv f) * dL (φ tauParam)`
   and containing a fourth root `s ∈ L` with `s⁴ = φ tauParam`, the intrinsic filtered algebraic
   de Rham / Katz–Oda Gauss–Manin module `bhpsPullbackFilteredGMModule dL φ (dL (φ tauParam)) hchain`
   on `AlgebraicDeRhamH1 L (HyperellipticRing L (h7Poly.map φ))` is untwistedly `FilteredConnectionIso`
   to `⟨Fin 8 → L, matrixConnection dL (dL (φ tauParam) • (x7TripleGMMatrix 1 25 37).map φ), firstHalfSubmodule8 L⟩`. -/
theorem bhps_conjecture_5_1_filtered_gaussManin_iso_over_quartic_kummer :
    Nonempty
      (FilteredConnectionIso
        ⟨Fin 8 → BHPSKummer4Ring,
          matrixConnection bhpsKummer4Deriv (bhpsGMMatrix.map (algebraMap BaseField BHPSKummer4Ring)),
          firstHalfSubmodule8 BHPSKummer4Ring⟩
        ⟨Fin 8 → BHPSKummer4Ring,
          matrixConnection bhpsKummer4Deriv
            ((x7TripleGMMatrix 1 25 37).map (algebraMap BaseField BHPSKummer4Ring)),
          firstHalfSubmodule8 BHPSKummer4Ring⟩) ∧
    (∀ (L : Type) [Field L] [CharZero L] (dL : RingDeriv L) (φ : BaseField →+* L)
        (hchain : ∀ f : BaseField, dL (φ f) = φ (ratFuncDeriv f) * dL (φ tauParam))
        (s : L),
      s ^ 4 = φ tauParam →
      Nonempty
        (FilteredConnectionIso
          (bhpsPullbackFilteredGMModule dL φ (dL (φ tauParam)) hchain)
          ⟨Fin 8 → L,
            matrixConnection dL (dL (φ tauParam) • (x7TripleGMMatrix 1 25 37).map φ),
            firstHalfSubmodule8 L⟩)) := by
  refine ⟨⟨bhpsKummer4FilteredGMIso⟩, ?_⟩
  intro L _ _ dL φ hchain s hs4
  let dτ := dL (φ tauParam)
  have hτ_ne : φ tauParam ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr tauParam_ne_zero
  rcases nth_root_deriv_eq dL (by norm_num : ((4 : ℕ) : L) ≠ 0) hτ_ne hs4 with ⟨hs_ne, hds⟩
  have eCurve := bhpsPullbackFilteredGMIso dL φ dτ hchain
  have hpkg := bhps12537GaugePkg
  have ePush := pushforwardBlockUpperGaugeIso dL φ dτ hchain
    bhpsGMMatrix bhpsShiftedTarget12537 bhpsGauge12537Base bhpsGauge12537Inv
    hpkg.1 hpkg.2.1 hpkg.2.2.1 hpkg.2.2.2.1 hpkg.2.2.2.2
  have htarget : dτ • bhpsShiftedTarget12537.map φ =
      dτ • (x7TripleGMMatrix 1 25 37).map φ -
        (dτ * φ ((17 : BaseField) / (4 * tauParam))) • (1 : Matrix (Fin 8) (Fin 8) L) := by
    ext i j
    simp only [bhpsShiftedTarget12537, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, map_sub]
    split_ifs <;> simp [mul_sub]
  rw [htarget] at ePush
  let uRoot : Lˣ := Units.mk0 s hs_ne
  let u17 : Lˣ := uRoot ^ (17 : ℤ)
  have hu17_deriv : dL (u17 : L) =
      (dτ * φ ((17 : BaseField) / (4 * tauParam))) * (u17 : L) := by
    have hz := ringDeriv_unit_zpow dL uRoot (dτ / ((4 : L) * φ tauParam))
      (by simpa [uRoot, dτ] using hds) 17
    dsimp [u17]
    rw [hz]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp [hτ_ne]
    ring
  have eScalar := scalarUnitGaugeIso dL (dτ • (x7TripleGMMatrix 1 25 37).map φ)
    (firstHalfSubmodule8 L) u17 (dτ * φ ((17 : BaseField) / (4 * tauParam))) hu17_deriv
  exact ⟨(eCurve.trans ePush).trans eScalar.symm⟩

/-- Companion Theorem 4' for the second BHPS Frobenius orbit `(1, 5, 25)`: over any characteristic-0
differential field extension `(L, dL, φ)` containing `s⁴ = φ(τ)` and `w⁷ = φ(τ - 1)`, the genuine
filtered Gauss–Manin module of `C_{7, φ(τ)}` is untwistedly `FilteredConnectionIso` to
`x7TripleGMMatrix 1 5 25`. -/
theorem bhps_conjecture_5_1_orbit_1525_filtered_gaussManin_iso
    (L : Type) [Field L] [CharZero L] (dL : RingDeriv L) (φ : BaseField →+* L)
    (hchain : ∀ f : BaseField, dL (φ f) = φ (ratFuncDeriv f) * dL (φ tauParam))
    (s w : L) (hs4 : s ^ 4 = φ tauParam) (hw7 : w ^ 7 = φ (tauParam - 1)) :
    Nonempty
      (FilteredConnectionIso
        (bhpsPullbackFilteredGMModule dL φ (dL (φ tauParam)) hchain)
        ⟨Fin 8 → L,
          matrixConnection dL (dL (φ tauParam) • (x7TripleGMMatrix 1 5 25).map φ),
          firstHalfSubmodule8 L⟩) := by
  let dτ := dL (φ tauParam)
  have hτ_ne : φ tauParam ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr tauParam_ne_zero
  have hτ1_ne : φ (tauParam - 1) ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr tauParam_sub_one_ne_zero
  have hdτ1 : dL (φ (tauParam - 1)) = dτ := by
    rw [hchain (tauParam - 1), RingDeriv.map_sub, ratFuncDeriv_tauParam, RingDeriv.map_one,
      sub_zero, map_one, one_mul]
  rcases nth_root_deriv_eq dL (by norm_num : ((4 : ℕ) : L) ≠ 0) hτ_ne hs4 with ⟨hs_ne, hds⟩
  rcases nth_root_deriv_eq dL (by norm_num : ((7 : ℕ) : L) ≠ 0) hτ1_ne hw7 with ⟨hw_ne, hdw⟩
  rw [hdτ1] at hdw
  have eCurve := bhpsPullbackFilteredGMIso dL φ dτ hchain
  have hpkg := bhps1525GaugePkg
  have ePush := pushforwardBlockUpperGaugeIso dL φ dτ hchain
    bhpsGMMatrix bhpsShiftedTarget1525 bhpsGauge1525Base bhpsGauge1525Inv
    hpkg.1 hpkg.2.1 hpkg.2.2.1 hpkg.2.2.2.1 hpkg.2.2.2.2
  let shiftCoeff : L :=
    dτ * φ ((17 : BaseField) / (4 * tauParam) + (5 : BaseField) / (7 * (tauParam - 1)))
  have htarget : dτ • bhpsShiftedTarget1525.map φ =
      dτ • (x7TripleGMMatrix 1 5 25).map φ - shiftCoeff • (1 : Matrix (Fin 8) (Fin 8) L) := by
    ext i j
    simp only [bhpsShiftedTarget1525, shiftCoeff, Matrix.smul_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, map_sub]
    split_ifs <;> simp [mul_sub]
  rw [htarget] at ePush
  let uS : Lˣ := (Units.mk0 s hs_ne) ^ (17 : ℤ)
  let uW : Lˣ := (Units.mk0 w hw_ne) ^ (5 : ℤ)
  let uTot : Lˣ := uS * uW
  have huS : dL (uS : L) = (17 : L) * (dτ / ((4 : L) * φ tauParam)) * (uS : L) := by
    simpa only [Int.cast_ofNat, dτ] using
      ringDeriv_unit_zpow dL (Units.mk0 s hs_ne) _ (by simpa [dτ] using hds) 17
  have huW : dL (uW : L) = (5 : L) * (dτ / ((7 : L) * φ (tauParam - 1))) * (uW : L) := by
    simpa only [Int.cast_ofNat, dτ] using
      ringDeriv_unit_zpow dL (Units.mk0 w hw_ne) _ (by simpa [dτ] using hdw) 5
  have huTot : dL (uTot : L) = shiftCoeff * (uTot : L) := by
    change dL ((uS : L) * (uW : L)) = shiftCoeff * ((uS : L) * (uW : L))
    rw [RingDeriv.map_mul, huS, huW]
    dsimp [shiftCoeff]
    rw [map_add, map_div₀, map_div₀, map_mul, map_mul, map_ofNat, map_ofNat, map_ofNat, map_ofNat]
    ring
  have eScalar := scalarUnitGaugeIso dL (dτ • (x7TripleGMMatrix 1 5 25).map φ)
    (firstHalfSubmodule8 L) uTot shiftCoeff huTot
  exact ⟨(eCurve.trans ePush).trans eScalar.symm⟩


/-! ## 5. Theorem 5: Saller Section 6 `Test (B)` Obstruction & Derivation of `Claim 6.1` / `Test (A)` -/

theorem saller_quarter_twist_pullback_eq :
    ((17 : BaseField) / (4 * tauSaller)) * ratFuncDeriv tauSaller =
      (17 : BaseField) / ((1 + tauParam) * (1 - tauParam)) := by
  rw [ratFuncDeriv_tauSaller]
  unfold tauSaller
  field_simp [one_add_tauParam_ne_zero, one_sub_tauParam_ne_zero]

private theorem poly_factor_X_add_one_pow :
    ∀ {p : ℚ[X]}, p ≠ 0 → ∃ (a : ℕ) (p₀ : ℚ[X]), p = (X + 1) ^ a * p₀ ∧ p₀.eval (-1) ≠ 0 := by
  suffices h : ∀ d : ℕ, ∀ {p : ℚ[X]}, p.natDegree = d → p ≠ 0 →
      ∃ (a : ℕ) (p₀ : ℚ[X]), p = (X + 1) ^ a * p₀ ∧ p₀.eval (-1) ≠ 0 by
    intro p hp; exact h p.natDegree rfl hp
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hd hp
    by_cases h0 : p.eval (-1) = 0
    · have hdvd : (X + 1 : ℚ[X]) ∣ p := by
        have hr : (X - C (-1 : ℚ)) ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
        have heq : (X - C (-1 : ℚ)) = X + 1 := by simp [sub_neg_eq_add]
        rwa [heq] at hr
      rcases hdvd with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hp
      have hmon : (X + 1 : ℚ[X]).Monic := by
        simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-1 : ℚ)
      have hdeg1 : (X + 1 : ℚ[X]).natDegree = 1 := by
        simp
      have hdeg : q.natDegree < d := by
        rw [← hd, hmon.natDegree_mul' hq0, hdeg1]; omega
      rcases ih q.natDegree hdeg rfl hq0 with ⟨a, p₀, rfl, hp₀⟩
      refine ⟨a + 1, p₀, ?_, hp₀⟩
      rw [pow_succ']; ring
    · exact ⟨0, p, by simp, h0⟩

private theorem X_add_one_mul_deriv_pow (k : ℕ) :
    (X + 1 : ℚ[X]) * Polynomial.derivative ((X + 1 : ℚ[X]) ^ k) =
      C (k : ℚ) * (X + 1 : ℚ[X]) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero, mul_one]
    calc (X + 1 : ℚ[X]) * (Polynomial.derivative ((X + 1) ^ m) * (X + 1) + (X + 1) ^ m)
        = ((X + 1) * Polynomial.derivative ((X + 1) ^ m)) * (X + 1) + (X + 1) ^ (m + 1) := by
          rw [pow_succ]; ring
      _ = C (m : ℚ) * (X + 1) ^ (m + 1) + (X + 1) ^ (m + 1) := by
          rw [ih, pow_succ]; ring
      _ = C ((m + 1 : ℕ) : ℚ) * (X + 1) ^ (m + 1) := by push_cast; simp [add_mul]

/-- **Saller Section 6.2 `Test (B)` Half-Integer Residue Obstruction**:
Under the quadratic pullback `τ(t) = (1 + t)² / (1 - t)²`, the BHPS scalar shift
`17 / (4 τ(t)) · τ'(t) = 17 / (1 - t²)` has half-integer residue `17/2 ∉ ℤ` at `t = -1` and
therefore is NOT the logarithmic derivative `u' / u` of any rational function `u ∈ ℚ(t)ˣ`. -/
theorem saller_test_B_quarter_twist_obstruction :
    ¬ ∃ u : BaseField, u ≠ 0 ∧
      ratFuncDeriv u / u = ((17 : BaseField) / (4 * tauSaller)) * ratFuncDeriv tauSaller := by
  rintro ⟨u, hu_ne, heq⟩
  rw [saller_quarter_twist_pullback_eq] at heq
  let p := u.num
  let q := u.denom
  have hq_ne : q ≠ 0 := RatFunc.denom_ne_zero u
  have hu_eq : u = algebraMap ℚ[X] BaseField p / algebraMap ℚ[X] BaseField q :=
    (RatFunc.num_div_denom u).symm
  have hp_ne : p ≠ 0 := by
    intro h0; apply hu_ne; rw [hu_eq, h0, map_zero, zero_div]
  have hq_rf : algebraMap ℚ[X] BaseField q ≠ 0 := RatFunc.algebraMap_ne_zero hq_ne
  have hdu : ratFuncDeriv u = ratFuncQuotDeriv p q := by
    rw [hu_eq, ratFuncDeriv_div p q hq_ne]
  have hpoly_rf : algebraMap ℚ[X] BaseField
      ((1 - X) * ((X + 1) * (Polynomial.derivative p * q - p * Polynomial.derivative q))) =
      algebraMap ℚ[X] BaseField ((17 : ℚ[X]) * p * q) := by
    have h1add : 1 + tauParam = algebraMap ℚ[X] BaseField (X + 1) := by
      simp [tauParam, RatFunc.algebraMap_X, add_comm]
    have h1sub : 1 - tauParam = algebraMap ℚ[X] BaseField (1 - X) := by
      simp [tauParam, RatFunc.algebraMap_X]
    have h1add_rf : algebraMap ℚ[X] BaseField (X + 1) ≠ 0 := by rw [← h1add]; exact one_add_tauParam_ne_zero
    have h1sub_rf : algebraMap ℚ[X] BaseField (1 - X) ≠ 0 := by rw [← h1sub]; exact one_sub_tauParam_ne_zero
    rw [h1add, h1sub, div_eq_div_iff hu_ne (mul_ne_zero h1add_rf h1sub_rf)] at heq
    rw [hdu, hu_eq] at heq
    unfold ratFuncQuotDeriv at heq
    have hclear : (algebraMap ℚ[X] BaseField (Polynomial.derivative p) * algebraMap ℚ[X] BaseField q -
          algebraMap ℚ[X] BaseField p * algebraMap ℚ[X] BaseField (Polynomial.derivative q)) /
        (algebraMap ℚ[X] BaseField q) ^ 2 *
        (algebraMap ℚ[X] BaseField (X + 1) * algebraMap ℚ[X] BaseField (1 - X)) *
        (algebraMap ℚ[X] BaseField q) ^ 2 =
        17 * (algebraMap ℚ[X] BaseField p / algebraMap ℚ[X] BaseField q) *
        (algebraMap ℚ[X] BaseField q) ^ 2 :=
      congrArg (· * (algebraMap ℚ[X] BaseField q) ^ 2) heq
    field_simp [hq_rf] at hclear
    simp only [map_mul, map_sub, map_ofNat] at hclear ⊢
    linear_combination hclear
  have hpoly : (1 - X) * ((X + 1) * (Polynomial.derivative p * q - p * Polynomial.derivative q)) =
      (17 : ℚ[X]) * p * q := RatFunc.algebraMap_injective ℚ hpoly_rf
  rcases poly_factor_X_add_one_pow hp_ne with ⟨a, p₀, hp_fac, hp₀⟩
  rcases poly_factor_X_add_one_pow hq_ne with ⟨b, q₀, hq_fac, hq₀⟩
  let core : ℚ[X] :=
    (C (a : ℚ) - C (b : ℚ)) * (p₀ * q₀) +
      (X + 1) * (Polynomial.derivative p₀ * q₀ - p₀ * Polynomial.derivative q₀)
  have hwronsk : (X + 1) * (Polynomial.derivative p * q - p * Polynomial.derivative q) =
      (X + 1) ^ (a + b) * core := by
    dsimp [core]
    rw [hp_fac, hq_fac, Polynomial.derivative_mul, Polynomial.derivative_mul]
    calc (X + 1) * ((Polynomial.derivative ((X + 1) ^ a) * p₀ + (X + 1) ^ a * Polynomial.derivative p₀) *
            ((X + 1) ^ b * q₀) -
            ((X + 1) ^ a * p₀) * (Polynomial.derivative ((X + 1) ^ b) * q₀ + (X + 1) ^ b * Polynomial.derivative q₀))
        = (X + 1) ^ b * (((X + 1) * Polynomial.derivative ((X + 1) ^ a)) * p₀ * q₀) -
          (X + 1) ^ a * (((X + 1) * Polynomial.derivative ((X + 1) ^ b)) * p₀ * q₀) +
          ((X + 1) ^ a * (X + 1) ^ b) *
            ((X + 1) * (Polynomial.derivative p₀ * q₀ - p₀ * Polynomial.derivative q₀)) := by ring
      _ = (X + 1) ^ b * ((C (a : ℚ) * (X + 1) ^ a) * p₀ * q₀) -
          (X + 1) ^ a * ((C (b : ℚ) * (X + 1) ^ b) * p₀ * q₀) +
          ((X + 1) ^ a * (X + 1) ^ b) *
            ((X + 1) * (Polynomial.derivative p₀ * q₀ - p₀ * Polynomial.derivative q₀)) := by
          rw [X_add_one_mul_deriv_pow a, X_add_one_mul_deriv_pow b]
      _ = (X + 1) ^ (a + b) * ((C (a : ℚ) - C (b : ℚ)) * (p₀ * q₀) +
            (X + 1) * (Polynomial.derivative p₀ * q₀ - p₀ * Polynomial.derivative q₀)) := by
          rw [pow_add]; ring
  have hlhs_fac : (1 - X) * ((X + 1) * (Polynomial.derivative p * q - p * Polynomial.derivative q)) =
      (X + 1) ^ (a + b) * ((1 - X) * core) := by
    rw [hwronsk]; ring
  have hrhs_fac : (17 : ℚ[X]) * p * q = (X + 1) ^ (a + b) * ((17 : ℚ[X]) * p₀ * q₀) := by
    rw [hp_fac, hq_fac, pow_add]; ring
  rw [hlhs_fac, hrhs_fac] at hpoly
  have hpow_ne : ((X + 1 : ℚ[X]) ^ (a + b)) ≠ 0 := by
    refine pow_ne_zero (a + b) fun h0 => ?_
    have hev := congrArg (Polynomial.eval 0) h0; norm_num at hev
  have hred : (1 - X) * core = (17 : ℚ[X]) * p₀ * q₀ := mul_left_cancel₀ hpow_ne hpoly
  have hev := congrArg (Polynomial.eval (-1)) hred
  simp only [core, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] at hev
  have hcancel : (2 * ((a : ℚ) - (b : ℚ)) - 17) * (p₀.eval (-1) * q₀.eval (-1)) = 0 := by
    linear_combination hev
  have hcoeff0 : 2 * ((a : ℚ) - (b : ℚ)) - 17 = 0 :=
    (mul_eq_zero.mp hcancel).resolve_right (mul_ne_zero hp₀ hq₀)
  have hint : 2 * ((a : ℤ) - (b : ℤ)) = 17 := by
    have hq_cast : ((2 * ((a : ℤ) - (b : ℤ)) : ℤ) : ℚ) = ((17 : ℤ) : ℚ) := by
      push_cast; linear_combination hcoeff0
    exact_mod_cast hq_cast
  omega

/-- Genuine coordinate ring `CyclicCurveRing BaseField tauParam 42 1 35 35`
(`w⁴² = u (u - 1)³⁵ (u - t)³⁵` over `ℚ(t)`), birational over `ℚ(t)` to Saller's cyclic sextic
`C_t : v⁶ = x⁷ + t x⁻⁷ - (1 + t)` via `u = x⁷, w = x⁶ v⁵`. -/
abbrev SallerCyclicRing : Type := CyclicCurveRing BaseField tauParam 42 1 35 35

/-- The `2 × 2` Gauss–Manin connection matrix of the `m`-th character of `SallerCyclicRing`. -/
def sallerCharGM2x2 (m : ℕ) : Matrix (Fin 2) (Fin 2) BaseField :=
  hypergeomGM2x2 (cyclicWeight BaseField 42 1 m)
    (cyclicWeight BaseField 42 35 m)
    (cyclicWeight BaseField 42 35 m)
    tauParam 1

/-- The `(1, 25, 37)` tensor-triple `8 × 8` Gauss–Manin matrix of `SallerCyclicRing` over `ℚ(t)`. -/
def sallerTripleGMMatrix : Matrix (Fin 8) (Fin 8) BaseField :=
  kroneckerSum3 (sallerCharGM2x2 1) (sallerCharGM2x2 25) (sallerCharGM2x2 37)

/-- Genuine rank-2 `KaehlerDifferential` horizontal direct-summand realization for characters
`m ∈ {1, 25, 37}` of `SallerCyclicRing`. -/
theorem saller_sextic_deRham_eigenspaces {m : ℕ} (hm : m = 1 ∨ m = 25 ∨ m = 37) :
    ∃ (incl : HorizontalMap
        (matrixConnection ratFuncDeriv (sallerCharGM2x2 m))
        (cyclicGMConnection ratFuncDeriv tauParam (by decide : 0 < 42) 1 35 35))
      (proj : HorizontalMap
        (cyclicGMConnection ratFuncDeriv tauParam (by decide : 0 < 42) 1 35 35)
        (matrixConnection ratFuncDeriv (sallerCharGM2x2 m))),
      proj.toLinearMap.comp incl.toLinearMap = LinearMap.id := by
  have hpos : 0 < m ∧ m < 42 ∧ 0 < (1 * m) % 42 ∧ 0 < (35 * m) % 42 := by
    rcases hm with rfl | rfl | rfl <;> decide
  have hpkg := cyclicCharDirectSummand_gaussManin ratFuncDeriv tauParam_ne_zero tauParam_ne_one
    (by decide : 0 < 42) 1 35 35 hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2 hpos.2.2.2
  have heq : hypergeomGM2x2 (cyclicWeight BaseField 42 1 m) (cyclicWeight BaseField 42 35 m)
      (cyclicWeight BaseField 42 35 m) tauParam (ratFuncDeriv tauParam) = sallerCharGM2x2 m := by
    rw [ratFuncDeriv_tauParam]; rfl
  rwa [heq] at hpkg

/-- Explicit `2 × 2` adjugate inverse over a field. -/
def adjInv2 {K : Type*} [Field K] (P : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  let detInv := (P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹
  fun i j =>
    match i.val, j.val with
    | 0, 0 => detInv * P 1 1
    | 0, _ => -(detInv * P 0 1)
    | _, 0 => -(detInv * P 1 0)
    | _, _ => detInv * P 0 0

theorem mul_adjInv2 {K : Type*} [Field K] (P : Matrix (Fin 2) (Fin 2) K)
    (hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0) :
    P * adjInv2 P = 1 ∧ adjInv2 P * P = 1 := by
  have h00 : adjInv2 P 0 0 = (P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 1 1 := rfl
  have h01 : adjInv2 P 0 1 = -((P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 0 1) := rfl
  have h10 : adjInv2 P 1 0 = -((P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 1 0) := rfl
  have h11 : adjInv2 P 1 1 = (P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 0 0 := rfl
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, h00, h10]
      field_simp [hdet]; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, h01, h11]
      field_simp [hdet]; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, h00, h10]
      field_simp [hdet]; ring
    · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte, h01, h11]
      calc P 1 0 * -((P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 0 1) +
            P 1 1 * ((P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 0 0)
          = (P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * (P 0 0 * P 1 1 - P 0 1 * P 1 0) := by ring
        _ = 1 := inv_mul_cancel₀ hdet
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, h00, h01]
      field_simp [hdet]; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, h00, h01]
      field_simp [hdet]; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, h10, h11]
      field_simp [hdet]; ring
    · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte, h10, h11]
      calc -((P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 1 0) * P 0 1 +
            (P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * P 0 0 * P 1 1
          = (P 0 0 * P 1 1 - P 0 1 * P 1 0)⁻¹ * (P 0 0 * P 1 1 - P 0 1 * P 1 0) := by ring
        _ = 1 := inv_mul_cancel₀ hdet

def sallerP1 : Matrix (Fin 2) (Fin 2) BaseField :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => -83 + 166 * tauParam - 83 * tauParam ^ 2
    | 0, _ => -83 + 2 * tauParam - 83 * tauParam ^ 2
    | _, 0 => 0
    | _, _ => 26 + 26 * tauParam

def sallerP25 : Matrix (Fin 2) (Fin 2) BaseField :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => -1 - tauParam
    | 0, _ => -1 - tauParam
    | _, 0 => 2
    | _, _ => 0

def sallerP37 : Matrix (Fin 2) (Fin 2) BaseField := sallerP25

theorem sallerP1_det_ne_zero :
    sallerP1 0 0 * sallerP1 1 1 - sallerP1 0 1 * sallerP1 1 0 ≠ 0 := by
  have heq : sallerP1 0 0 * sallerP1 1 1 - sallerP1 0 1 * sallerP1 1 0 =
      (-2158 : BaseField) * (1 - tauParam) ^ 2 * (1 + tauParam) := by
    change (-83 + 166 * tauParam - 83 * tauParam ^ 2) * (26 + 26 * tauParam) -
      (-83 + 2 * tauParam - 83 * tauParam ^ 2) * 0 = _
    ring
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 one_sub_tauParam_ne_zero))
    one_add_tauParam_ne_zero

theorem sallerP25_det_ne_zero :
    sallerP25 0 0 * sallerP25 1 1 - sallerP25 0 1 * sallerP25 1 0 ≠ 0 := by
  have heq : sallerP25 0 0 * sallerP25 1 1 - sallerP25 0 1 * sallerP25 1 0 =
      (2 : BaseField) * (1 + tauParam) := by
    change (-1 - tauParam) * 0 - (-1 - tauParam) * 2 = _
    ring
  rw [heq]
  exact mul_ne_zero (by norm_num) one_add_tauParam_ne_zero

theorem sallerP37_det_ne_zero :
    sallerP37 0 0 * sallerP37 1 1 - sallerP37 0 1 * sallerP37 1 0 ≠ 0 :=
  sallerP25_det_ne_zero

theorem sallerP1_10_zero : sallerP1 1 0 = 0 := rfl

theorem sallerP1_inv_10_zero : (adjInv2 sallerP1) 1 0 = 0 := by
  change -((sallerP1 0 0 * sallerP1 1 1 - sallerP1 0 1 * sallerP1 1 0)⁻¹ * sallerP1 1 0) = 0
  rw [sallerP1_10_zero, mul_zero, neg_zero]

def sallerScalar1 : BaseField := (-55 : BaseField) / (42 * (tauParam - 1))
def sallerScalar25 : BaseField := (11 * tauParam + 95) / (42 * (tauParam ^ 2 - 1))
def sallerScalar37 : BaseField := (23 * tauParam + 107) / (42 * (tauParam ^ 2 - 1))

theorem tauParam_sq_sub_one_ne_zero : tauParam ^ 2 - 1 ≠ 0 := by
  have h : tauParam ^ 2 - 1 = (tauParam - 1) * (1 + tauParam) := by ring
  rw [h]
  exact mul_ne_zero tauParam_sub_one_ne_zero one_add_tauParam_ne_zero

private theorem ratFuncDeriv_sallerP1_00 :
    ratFuncDeriv (-83 + 166 * tauParam - 83 * tauParam ^ 2) = 166 - 166 * tauParam := by
  have h83 : ratFuncDeriv (83 : BaseField) = 0 := by
    simpa using ratFuncDeriv_C 83
  have h166 : ratFuncDeriv (166 : BaseField) = 0 := by
    simpa using ratFuncDeriv_C 166
  rw [RingDeriv.map_sub, RingDeriv.map_add, RingDeriv.map_neg, h83, neg_zero, zero_add,
    RingDeriv.map_mul, h166, ratFuncDeriv_tauParam, mul_one, mul_zero, add_zero,
    RingDeriv.map_mul, h83, mul_zero, add_zero, RingDeriv.map_pow, ratFuncDeriv_tauParam]
  ring

private theorem ratFuncDeriv_sallerP1_01 :
    ratFuncDeriv (-83 + 2 * tauParam - 83 * tauParam ^ 2) = 2 - 166 * tauParam := by
  have h83 : ratFuncDeriv (83 : BaseField) = 0 := by
    simpa using ratFuncDeriv_C 83
  have h2 : ratFuncDeriv (2 : BaseField) = 0 := by
    simpa using ratFuncDeriv_C 2
  rw [RingDeriv.map_sub, RingDeriv.map_add, RingDeriv.map_neg, h83, neg_zero, zero_add,
    RingDeriv.map_mul, h2, ratFuncDeriv_tauParam, mul_one, mul_zero, add_zero,
    RingDeriv.map_mul, h83, mul_zero, add_zero, RingDeriv.map_pow, ratFuncDeriv_tauParam]
  ring

private theorem ratFuncDeriv_sallerP1_11 :
    ratFuncDeriv (26 + 26 * tauParam) = 26 := by
  have h26 : ratFuncDeriv (26 : BaseField) = 0 := by
    simpa using ratFuncDeriv_C 26
  rw [RingDeriv.map_add, h26, zero_add, RingDeriv.map_mul, h26, ratFuncDeriv_tauParam]
  ring

private theorem ratFuncDeriv_neg_one_sub_tau :
    ratFuncDeriv (-1 - tauParam) = -1 := by
  rw [RingDeriv.map_sub, RingDeriv.map_neg, RingDeriv.map_one, ratFuncDeriv_tauParam]
  ring

private theorem sallerPullback_x7Char_entry (m : ℕ) (r s : Fin 2) :
    ((x7CharGM2x2 m).map sallerPullbackHom) r s =
      hypergeomGM2x2 (algebraMap ℚ BaseField (x7Alpha m))
        (algebraMap ℚ BaseField (x7Beta m))
        (algebraMap ℚ BaseField (x7Gamma m))
        tauSaller 1 r s := by
  rcases r with ⟨_ | _ | r', hr⟩ <;> rcases s with ⟨_ | _ | s', hs⟩
  · change sallerPullbackHom (x7CharGM2x2 m 0 0) = _
    dsimp [x7CharGM2x2, hypergeomGM2x2]
    simp only [one_mul, map_div₀, map_sub, map_mul, map_one,
      sallerPullbackHom_C, sallerPullbackHom_tauParam]
  · change sallerPullbackHom (x7CharGM2x2 m 0 1) = _
    dsimp [x7CharGM2x2, hypergeomGM2x2]
    simp only [one_mul, map_add, map_div₀, map_sub, map_mul, map_one,
      sallerPullbackHom_C, sallerPullbackHom_tauParam]
  · omega
  · change sallerPullbackHom (x7CharGM2x2 m 1 0) = _
    dsimp [x7CharGM2x2, hypergeomGM2x2]
    simp only [one_mul, map_div₀, map_sub, map_mul, map_one, map_ofNat,
      sallerPullbackHom_C, sallerPullbackHom_tauParam]
  · change sallerPullbackHom (x7CharGM2x2 m 1 1) = _
    dsimp [x7CharGM2x2, hypergeomGM2x2]
    simp only [one_mul, map_div₀, map_sub, map_mul, map_one, map_ofNat,
      sallerPullbackHom_C, sallerPullbackHom_tauParam]
  · omega
  · omega
  · omega
  · omega

theorem sallerP1_gauge (r s : Fin 2) :
    ratFuncDeriv (sallerP1 r s) +
      ∑ k : Fin 2, (sallerCharGM2x2 1 + sallerScalar1 • 1) r k * sallerP1 k s =
      ∑ k : Fin 2, sallerP1 r k *
        (ratFuncDeriv tauSaller • (x7CharGM2x2 1).map sallerPullbackHom) k s := by
  have h1sub : 1 - tauParam = -(tauParam - 1) := by ring
  have htau1 : tauSaller - 1 = (4 * tauParam) / (1 - tauParam) ^ 2 := by
    unfold tauSaller
    rw [div_sub_one (pow_ne_zero 2 one_sub_tauParam_ne_zero)]
    congr 1; ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, sallerPullback_x7Char_entry]
  fin_cases r <;> fin_cases s
  · simp only [Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte,
      sallerP1, sallerCharGM2x2, sallerScalar1, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [ratFuncDeriv_sallerP1_00, ratFuncDeriv_tauSaller, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP1, sallerCharGM2x2, sallerScalar1, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [ratFuncDeriv_sallerP1_01, ratFuncDeriv_tauSaller, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP1, sallerCharGM2x2, sallerScalar1, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [RingDeriv.map_zero, ratFuncDeriv_tauSaller, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP1, sallerCharGM2x2, sallerScalar1, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [ratFuncDeriv_sallerP1_11, ratFuncDeriv_tauSaller, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring

theorem sallerP25_gauge (r s : Fin 2) :
    ratFuncDeriv (sallerP25 r s) +
      ∑ k : Fin 2, (sallerCharGM2x2 25 + sallerScalar25 • 1) r k * sallerP25 k s =
      ∑ k : Fin 2, sallerP25 r k *
        (ratFuncDeriv tauSaller • (x7CharGM2x2 25).map sallerPullbackHom) k s := by
  have h1sub : 1 - tauParam = -(tauParam - 1) := by ring
  have hsq : tauParam ^ 2 - 1 = (tauParam - 1) * (1 + tauParam) := by ring
  have htau1 : tauSaller - 1 = (4 * tauParam) / (1 - tauParam) ^ 2 := by
    unfold tauSaller
    rw [div_sub_one (pow_ne_zero 2 one_sub_tauParam_ne_zero)]
    congr 1; ring
  have hd2 : ratFuncDeriv (2 : BaseField) = 0 := by simpa using ratFuncDeriv_C 2
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, sallerPullback_x7Char_entry]
  fin_cases r <;> fin_cases s
  · simp only [Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte,
      sallerP25, sallerCharGM2x2, sallerScalar25, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [ratFuncDeriv_neg_one_sub_tau, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP25, sallerCharGM2x2, sallerScalar25, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [ratFuncDeriv_neg_one_sub_tau, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP25, sallerCharGM2x2, sallerScalar25, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [hd2, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP25, sallerCharGM2x2, sallerScalar25, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [RingDeriv.map_zero, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring

theorem sallerP37_gauge (r s : Fin 2) :
    ratFuncDeriv (sallerP37 r s) +
      ∑ k : Fin 2, (sallerCharGM2x2 37 + sallerScalar37 • 1) r k * sallerP37 k s =
      ∑ k : Fin 2, sallerP37 r k *
        (ratFuncDeriv tauSaller • (x7CharGM2x2 37).map sallerPullbackHom) k s := by
  have h1sub : 1 - tauParam = -(tauParam - 1) := by ring
  have hsq : tauParam ^ 2 - 1 = (tauParam - 1) * (1 + tauParam) := by ring
  have htau1 : tauSaller - 1 = (4 * tauParam) / (1 - tauParam) ^ 2 := by
    unfold tauSaller
    rw [div_sub_one (pow_ne_zero 2 one_sub_tauParam_ne_zero)]
    congr 1; ring
  have hd2 : ratFuncDeriv (2 : BaseField) = 0 := by simpa using ratFuncDeriv_C 2
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, sallerPullback_x7Char_entry]
  fin_cases r <;> fin_cases s
  · simp only [Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte,
      sallerP37, sallerP25, sallerCharGM2x2, sallerScalar37, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [ratFuncDeriv_neg_one_sub_tau, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP37, sallerP25, sallerCharGM2x2, sallerScalar37, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [ratFuncDeriv_neg_one_sub_tau, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP37, sallerP25, sallerCharGM2x2, sallerScalar37, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [hd2, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring
  · simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      sallerP37, sallerP25, sallerCharGM2x2, sallerScalar37, hypergeomGM2x2, cyclicWeight,
      x7Alpha, x7Beta, x7Gamma, Fin.val_zero, Fin.val_one, map_div₀, map_natCast, map_ofNat]
    rw [RingDeriv.map_zero, ratFuncDeriv_tauSaller, hsq, htau1]
    unfold tauSaller; rw [h1sub]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero, one_add_tauParam_ne_zero]; ring

/-- Genuine filtered `KaehlerDifferential` algebraic de Rham / Katz–Oda Gauss–Manin module of
Saller's quadratic-twisted BHPS genus-4 hyperelliptic curve
`Ỹ² = (1 + t) · h₇(u, (1 + t)² / (1 - t)²)` over `BaseField = ℚ(t)`. -/
def sallerTwistedBHPSFilteredGMModule : FilteredConnectionModule BaseField ratFuncDeriv :=
  bhpsTwistedPullbackFilteredGMModule ratFuncDeriv sallerPullbackHom
    (ratFuncDeriv tauSaller) sallerPullbackHom_chain one_add_tauParam_ne_zero

/-- Explicit untwisted filtered Gauss–Manin isomorphism over `BaseField = ℚ(t)` identifying the
intrinsic filtered algebraic de Rham / Katz–Oda Gauss–Manin module `sallerTwistedBHPSFilteredGMModule`
of `Ỹ² = (1 + t) h₇(u, τ(t))` with the `(1, 25, 37)` tensor-triple connection
`sallerTripleGMMatrix` of `SallerCyclicRing` (Saller `Claim 6.1` & `Test (A)`). -/
def sallerClaim6_1FilteredGMIso :
    FilteredConnectionIso
      sallerTwistedBHPSFilteredGMModule
      ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv sallerTripleGMMatrix,
        firstHalfSubmodule8 BaseField⟩ := by
  let dτ := ratFuncDeriv tauSaller
  let φ := sallerPullbackHom
  let cTwist : BaseField := 1 / (2 * (1 + tauParam))
  have hc_deriv : ratFuncDeriv (1 + tauParam) / (2 * (1 + tauParam)) = cTwist := by
    rw [RingDeriv.map_add, RingDeriv.map_one, ratFuncDeriv_tauParam, zero_add]
  have eCurve := bhpsTwistedPullbackFilteredGMIso ratFuncDeriv φ dτ
    sallerPullbackHom_chain one_add_tauParam_ne_zero
  rw [hc_deriv] at eCurve
  have hpkg := bhps12537GaugePkg
  have ePush0 := pushforwardBlockUpperGaugeIso ratFuncDeriv φ dτ sallerPullbackHom_chain
    bhpsGMMatrix bhpsShiftedTarget12537 bhpsGauge12537Base bhpsGauge12537Inv
    hpkg.1 hpkg.2.1 hpkg.2.2.1 hpkg.2.2.2.1 hpkg.2.2.2.2
  have ePush := filteredConnectionIso_sub_scalar ratFuncDeriv
    (dτ • bhpsGMMatrix.map φ) (dτ • bhpsShiftedTarget12537.map φ)
    (firstHalfSubmodule8 BaseField) cTwist ePush0
  let shiftBHPS : BaseField := ((17 : BaseField) / (4 * tauSaller)) * dτ
  have hpush_target : dτ • bhpsShiftedTarget12537.map φ - cTwist • 1 =
      dτ • (x7TripleGMMatrix 1 25 37).map φ - (shiftBHPS + cTwist) • 1 := by
    ext i j
    dsimp only [φ]
    simp only [bhpsShiftedTarget12537, shiftBHPS, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul, map_sub, map_div₀,
      map_mul, map_ofNat, sallerPullbackHom_tauParam]
    split_ifs <;> simp only [map_one, map_zero] <;> ring
  rw [hpush_target] at ePush
  let P8 := kroneckerProd3 sallerP1 sallerP25 sallerP37
  let P8_inv := kroneckerProd3 (adjInv2 sallerP1) (adjInv2 sallerP25) (adjInv2 sallerP37)
  have hP8_mul : P8 * P8_inv = 1 := by
    dsimp [P8, P8_inv]
    rw [kroneckerProd3_mul, (mul_adjInv2 sallerP1 sallerP1_det_ne_zero).1,
      (mul_adjInv2 sallerP25 sallerP25_det_ne_zero).1,
      (mul_adjInv2 sallerP37 sallerP37_det_ne_zero).1, kroneckerProd3_one]
  have hP8_inv_mul : P8_inv * P8 = 1 := by
    dsimp [P8, P8_inv]
    rw [kroneckerProd3_mul, (mul_adjInv2 sallerP1 sallerP1_det_ne_zero).2,
      (mul_adjInv2 sallerP25 sallerP25_det_ne_zero).2,
      (mul_adjInv2 sallerP37 sallerP37_det_ne_zero).2, kroneckerProd3_one]
  let sSum : BaseField := sallerScalar1 + sallerScalar25 + sallerScalar37
  have hksum_B : kroneckerSum3 (sallerCharGM2x2 1 + sallerScalar1 • 1)
      (sallerCharGM2x2 25 + sallerScalar25 • 1)
      (sallerCharGM2x2 37 + sallerScalar37 • 1) =
      sallerTripleGMMatrix + sSum • 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    unfold sallerTripleGMMatrix kroneckerSum3 sSum
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
    have hi := i.isLt; have hj := j.isLt
    split_ifs <;> try { omega } <;> ring
  have hksum_A : kroneckerSum3 (dτ • (x7CharGM2x2 1).map φ)
      (dτ • (x7CharGM2x2 25).map φ) (dτ • (x7CharGM2x2 37).map φ) =
      dτ • (x7TripleGMMatrix 1 25 37).map φ := by
    ext i j
    change kroneckerSum3 (dτ • (x7CharGM2x2 1).map φ)
        (dτ • (x7CharGM2x2 25).map φ) (dτ • (x7CharGM2x2 37).map φ) i j =
      dτ * φ (kroneckerSum3 (x7CharGM2x2 1) (x7CharGM2x2 25) (x7CharGM2x2 37) i j)
    unfold kroneckerSum3
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add]
    split_ifs <;> simp [mul_add]
  have eProd0 : FilteredConnectionIso
      ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv (dτ • (x7TripleGMMatrix 1 25 37).map φ),
        firstHalfSubmodule8 BaseField⟩
      ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv (sallerTripleGMMatrix + sSum • 1),
        firstHalfSubmodule8 BaseField⟩ :=
    filteredConnectionIsoOfMatrixGauge ratFuncDeriv
      (dτ • (x7TripleGMMatrix 1 25 37).map φ)
      (sallerTripleGMMatrix + sSum • 1)
      P8 P8_inv (firstHalfSubmodule8 BaseField)
      hP8_mul hP8_inv_mul
      (fun i j => by
        have hg := kroneckerProd3_gauge ratFuncDeriv
          (dτ • (x7CharGM2x2 1).map φ) (dτ • (x7CharGM2x2 25).map φ) (dτ • (x7CharGM2x2 37).map φ)
          (sallerCharGM2x2 1 + sallerScalar1 • 1)
          (sallerCharGM2x2 25 + sallerScalar25 • 1)
          (sallerCharGM2x2 37 + sallerScalar37 • 1)
          sallerP1 sallerP25 sallerP37
          sallerP1_gauge sallerP25_gauge sallerP37_gauge i j
        rw [hksum_B, hksum_A] at hg
        exact hg)
      (fun v hv => mulVec_mem_firstHalfSubmodule8 P8
        (kroneckerProd3_lowerLeft_zero sallerP1 sallerP25 sallerP37 sallerP1_10_zero) hv)
      (fun v hv => mulVec_mem_firstHalfSubmodule8 P8_inv
        (kroneckerProd3_lowerLeft_zero _ _ _ sallerP1_inv_10_zero) hv)
  have eProd := filteredConnectionIso_sub_scalar ratFuncDeriv
    (dτ • (x7TripleGMMatrix 1 25 37).map φ)
    (sallerTripleGMMatrix + sSum • 1)
    (firstHalfSubmodule8 BaseField) (shiftBHPS + cTwist) eProd0
  let remScalar : BaseField := sSum - (shiftBHPS + cTwist)
  have hprod_target : sallerTripleGMMatrix + sSum • 1 - (shiftBHPS + cTwist) • 1 =
      sallerTripleGMMatrix + remScalar • 1 := by
    ext i j; simp [remScalar, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  rw [hprod_target] at eProd
  let u1 : BaseFieldˣ := Units.mk0 (1 + tauParam) one_add_tauParam_ne_zero
  let u2 : BaseFieldˣ := Units.mk0 (tauParam - 1) tauParam_sub_one_ne_zero
  let uFinal : BaseFieldˣ := u1 ^ (-11 : ℤ) * u2 ^ (10 : ℤ)
  have hu1_d : ratFuncDeriv (u1 : BaseField) = (1 / (1 + tauParam)) * (u1 : BaseField) := by
    change ratFuncDeriv (1 + tauParam) = (1 / (1 + tauParam)) * (1 + tauParam)
    rw [RingDeriv.map_add, RingDeriv.map_one, ratFuncDeriv_tauParam, zero_add,
      one_div_mul_cancel one_add_tauParam_ne_zero]
  have hu2_d : ratFuncDeriv (u2 : BaseField) = (1 / (tauParam - 1)) * (u2 : BaseField) := by
    change ratFuncDeriv (tauParam - 1) = (1 / (tauParam - 1)) * (tauParam - 1)
    rw [RingDeriv.map_sub, ratFuncDeriv_tauParam, RingDeriv.map_one, sub_zero,
      one_div_mul_cancel tauParam_sub_one_ne_zero]
  have huFinal_d : ratFuncDeriv (uFinal : BaseField) = remScalar * (uFinal : BaseField) := by
    change ratFuncDeriv ((↑(u1 ^ (-11 : ℤ)) : BaseField) * (↑(u2 ^ (10 : ℤ)) : BaseField)) =
      remScalar * ((↑(u1 ^ (-11 : ℤ)) : BaseField) * (↑(u2 ^ (10 : ℤ)) : BaseField))
    rw [RingDeriv.map_mul,
      ringDeriv_unit_zpow ratFuncDeriv u1 _ hu1_d (-11),
      ringDeriv_unit_zpow ratFuncDeriv u2 _ hu2_d 10]
    have hrem : remScalar = (-11 : BaseField) / (1 + tauParam) + (10 : BaseField) / (tauParam - 1) := by
      have h1sub : 1 - tauParam = -(tauParam - 1) := by ring
      have hsq : tauParam ^ 2 - 1 = (tauParam - 1) * (1 + tauParam) := by ring
      dsimp [remScalar, sSum, shiftBHPS, cTwist, sallerScalar1, sallerScalar25, sallerScalar37, dτ]
      rw [saller_quarter_twist_pullback_eq, h1sub, hsq]
      field_simp [one_add_tauParam_ne_zero, tauParam_sub_one_ne_zero]
      ring
    rw [hrem]
    push_cast
    ring
  have eScalar := scalarUnitGaugeIso ratFuncDeriv (sallerTripleGMMatrix + remScalar • 1)
    (firstHalfSubmodule8 BaseField) uFinal remScalar huFinal_d
  have hcancel_rem : sallerTripleGMMatrix + remScalar • 1 - remScalar • 1 = sallerTripleGMMatrix :=
    add_sub_cancel_right _ _
  rw [hcancel_rem] at eScalar
  exact ((eCurve.trans ePush).trans eProd).trans eScalar

/-- **Theorem 5 (Saller Section 6 `Test (B)` Obstruction & Derivation of `Claim 6.1` / `Test (A)`)**:
1. (`Test (B)`) Under `τ(t) = (1 + t)² / (1 - t)²`, the BHPS quarter-twist scalar shift
   `17 / (4 τ(t)) · τ'(t)` has a half-integer residue obstruction at `t = -1` and cannot be
   eliminated by any scalar gauge `u ∈ ℚ(t)ˣ` without a quadratic curve twist.
2. (`SallerCyclicRing` Eigenspaces) Each character `m ∈ {1, 25, 37}` is a genuine rank-2 horizontal
   direct summand of `AlgebraicDeRhamH1 BaseField SallerCyclicRing`.
3. (`Claim 6.1` & `Test (A)`) Twisting the pulled-back BHPS curve by `(1 + t)` (`Ỹ² = (1 + t) h₇(u, τ(t))`)
   kills the half-integer residue and yields an **untwisted** `FilteredConnectionIso` over `ℚ(t)`
   between `sallerTwistedBHPSFilteredGMModule` and `(Fin 8 → BaseField, matrixConnection ratFuncDeriv sallerTripleGMMatrix, firstHalfSubmodule8 BaseField)`. -/
theorem saller_test_B_and_half_twist_claim_6_1_derivation :
    (¬ ∃ u : BaseField, u ≠ 0 ∧
      ratFuncDeriv u / u = ((17 : BaseField) / (4 * tauSaller)) * ratFuncDeriv tauSaller) ∧
    (∀ m : ℕ, m = 1 ∨ m = 25 ∨ m = 37 →
      ∃ (incl : HorizontalMap
          (matrixConnection ratFuncDeriv (sallerCharGM2x2 m))
          (cyclicGMConnection ratFuncDeriv tauParam (by decide : 0 < 42) 1 35 35))
        (proj : HorizontalMap
          (cyclicGMConnection ratFuncDeriv tauParam (by decide : 0 < 42) 1 35 35)
          (matrixConnection ratFuncDeriv (sallerCharGM2x2 m))),
        proj.toLinearMap.comp incl.toLinearMap = LinearMap.id) ∧
    Nonempty
      (FilteredConnectionIso
        sallerTwistedBHPSFilteredGMModule
        ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv sallerTripleGMMatrix,
          firstHalfSubmodule8 BaseField⟩) :=
  ⟨saller_test_B_quarter_twist_obstruction,
   fun _ hm => saller_sextic_deRham_eigenspaces hm,
   ⟨sallerClaim6_1FilteredGMIso⟩⟩

end TruthMines.BHPSMumfordGaussManin
end

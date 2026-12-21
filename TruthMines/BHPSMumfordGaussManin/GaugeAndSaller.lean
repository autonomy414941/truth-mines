module

public import TruthMines.BHPSMumfordGaussManin.CyclicDeRham
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BHPS Genus-4 Curve Realization, Polynomial Gauges, Kronecker Products & Saller Quadratic Pullback

This module connects the kernel-checked polynomial data in `BHPSData.lean` to the intrinsic
`KaehlerDifferential` algebraic de Rham / Katz–Oda Gauss–Manin modules built in
`HyperellipticDeRham.lean` and `CyclicDeRham.lean`:

1. Quadratic-twist and base-pullback theorems for odd-degree hyperelliptic curves `Y² = h(u)`,
   yielding the exact unscaled BHPS genus-4 hyperelliptic curve `C_{7,τ} : Y² = h₇(u, τ)`.
2. Invertibility, Hodge-filtration preservation, and base-change of the `8 × 8` block-upper-triangular
   polynomial intertwiners `bhpsGaugeQ12537Poly` and `bhpsGaugeQ1525Poly`.
3. Triple Kronecker products of `2 × 2` matrix gauges and the quadratic pullback
   `τ(t) = (1 + t)² / (1 - t)²` over `ℚ(t)` realizing Saller's `Claim 6.1` and `Test (A)`.
-/

@[expose] public noncomputable section

namespace TruthMines.BHPSMumfordGaussManin

open Polynomial

/-! ## 1. Quadratic Twists & Endomorphism Pullbacks of Hyperelliptic Filtered Gauss–Manin Modules -/

theorem polyCoeffDeriv_C_mul {K : Type*} [CommRing K] (dK : RingDeriv K) (c : K) (p : K[X]) :
    polyCoeffDeriv dK (C c * p) = C c * polyCoeffDeriv dK p + C (dK c) * p := by
  rw [polyCoeffDeriv_mul, polyCoeffDeriv_C]
  ring

theorem hyperellipticExactOp_C_mul {K : Type*} [Field K] (c : K) (hc : c ≠ 0) (h q : K[X]) :
    hyperellipticExactOp (C c * h) (C c⁻¹ * q) = hyperellipticExactOp h q := by
  unfold hyperellipticExactOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add]
  have hcc : C c⁻¹ * C c = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  calc (C c⁻¹ * Polynomial.derivative q) * (C c * h) +
        C (2⁻¹ : K) * ((C c⁻¹ * q) * (C c * Polynomial.derivative h))
      = (C c⁻¹ * C c) * (Polynomial.derivative q * h) +
        C (2⁻¹ : K) * ((C c⁻¹ * C c) * (q * Polynomial.derivative h)) := by ring
    _ = Polynomial.derivative q * h + C (2⁻¹ : K) * (q * Polynomial.derivative h) := by
        rw [hcc, one_mul, one_mul]

/-- Quadratic twist theorem for odd-degree genus-4 hyperelliptic curves: for any nonzero `c ∈ K`,
twisting `Y² = h(u)` to `Ỹ² = c · h(u)` shifts its genuine Katz–Oda Gauss–Manin connection matrix
by `-(dK(c) / (2 c)) • 1` while preserving `firstHalfSubmodule8 K`. -/
def hyperellipticTwistFilteredGMIso8 {K : Type*} [Field K] [CharZero K]
    (dK : RingDeriv K) {h a b P Q : K[X]}
    (hdeg : h.natDegree = 2 * 4 + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1)
    (hlift_eq : Q * h - P * Polynomial.derivative h = polyCoeffDeriv dK h)
    (M : Matrix (Fin 8) (Fin 8) K)
    (hred : ∀ k : Fin 8, ∃ q_k : K[X],
      (if k.val = 0 then 0 else C (k.val : K) * X ^ (k.val - 1) * P) +
        X ^ k.val * Polynomial.derivative P - C (2⁻¹ : K) * (X ^ k.val * Q) =
      (∑ r : Fin 8, C (M r k) * X ^ r.val) + hyperellipticExactOp h q_k)
    {c : K} (hc : c ≠ 0) :
    have hdeg_c : (C c * h).natDegree = 2 * 4 + 1 := by
      rw [Polynomial.natDegree_C_mul hc, hdeg]
    have hbez_c : (C c⁻¹ * a) * (C c * h) +
        (C c⁻¹ * b) * Polynomial.derivative (C c * h) = 1 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      calc (C c⁻¹ * a) * (C c * h) + (C c⁻¹ * b) * (C c * Polynomial.derivative h)
          = (C c⁻¹ * C c) * (a * h + b * Polynomial.derivative h) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, hbez, mul_one]
    have hlift_c : (Q + C (dK c / c)) * (C c * h) -
        P * Polynomial.derivative (C c * h) = polyCoeffDeriv dK (C c * h) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        polyCoeffDeriv_C_mul]
      have hcc : C (dK c / c) * C c = C (dK c) := by
        rw [← map_mul, div_mul_cancel₀ _ hc]
      calc (Q + C (dK c / c)) * (C c * h) - P * (C c * Polynomial.derivative h)
          = C c * (Q * h - P * Polynomial.derivative h) + (C (dK c / c) * C c) * h := by ring
        _ = C c * polyCoeffDeriv dK h + C (dK c) * h := by rw [hlift_eq, hcc]
    FilteredConnectionIso
      (hyperellipticFilteredGMModule dK hdeg_c hbez_c hlift_c)
      ⟨Fin 8 → K,
        matrixConnection dK (M - (dK c / (2 * c)) • (1 : Matrix (Fin 8) (Fin 8) K)),
        firstHalfSubmodule8 K⟩ := by
  intro hdeg_c hbez_c hlift_c
  refine hyperellipticFilteredGMIso8 dK hdeg_c hbez_c hlift_c
    (M - (dK c / (2 * c)) • (1 : Matrix (Fin 8) (Fin 8) K)) ?_
  intro k
  rcases hred k with ⟨q_k, hq_k⟩
  refine ⟨C c⁻¹ * q_k, ?_⟩
  rw [hyperellipticExactOp_C_mul c hc h q_k]
  have hsum : (∑ r : Fin 8,
      C ((M - (dK c / (2 * c)) • (1 : Matrix (Fin 8) (Fin 8) K)) r k) * (X : K[X]) ^ r.val) =
      (∑ r : Fin 8, C (M r k) * (X : K[X]) ^ r.val) -
        C (2⁻¹ : K) * (X ^ k.val * C (dK c / c)) := by
    have hsplit : ∀ r : Fin 8,
        C ((M - (dK c / (2 * c)) • (1 : Matrix (Fin 8) (Fin 8) K)) r k) * (X : K[X]) ^ r.val =
        C (M r k) * X ^ r.val -
          (if r = k then C (dK c / (2 * c)) * X ^ r.val else 0) := by
      intro r
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hrk : r = k
      · subst hrk; simp [map_sub, sub_mul]
      · simp [hrk]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hhalf : C (dK c / (2 * c)) = C (2⁻¹ : K) * C (dK c / c) := by
        rw [← map_mul]; congr 1; ring
      rw [hhalf]; ring
    · intro r _ hrk; simp [hrk]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [hsum]
  linear_combination hq_k

theorem polyCoeffDeriv_map_chain {R K : Type*} [CommRing R] [CommRing K]
    (dR : RingDeriv R) (dK : RingDeriv K) (φ : R →+* K) (s : K)
    (hchain : ∀ r : R, dK (φ r) = φ (dR r) * s) (B : R[X]) :
    polyCoeffDeriv dK (B.map φ) = C s * (polyCoeffDeriv dR B).map φ := by
  ext n
  rw [coeff_polyCoeffDeriv, Polynomial.coeff_map, hchain,
    Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_polyCoeffDeriv]
  ring

/-! ## 2. Genuine Filtered Algebraic de Rham & Katz–Oda Realization of BHPS `C_{7,τ}` -/

/-- Embedding `B(τ, u) ∈ (ℚ[τ])[u]` into `ℚ(τ)[u] = BaseField[X]`. -/
def toBasePoly (B : (ℚ[X])[X]) : BaseField[X] :=
  B.map (algebraMap ℚ[X] BaseField)

theorem toBasePoly_C (p : ℚ[X]) :
    toBasePoly (C p) = C (algebraMap ℚ[X] BaseField p) := by
  simp [toBasePoly]

theorem toBasePoly_X : toBasePoly (X : (ℚ[X])[X]) = (X : BaseField[X]) := by
  simp [toBasePoly]

theorem polyCoeffDeriv_toBasePoly (a : List (List ℤ)) :
    polyCoeffDeriv ratFuncDeriv (toBasePoly (bivarOfInts a)) =
      toBasePoly (bivarOfInts (bDerivTau a)) := by
  let dQ : RingDeriv ℚ[X] := polyTotalDeriv { toAddHom := 0, leibniz := by simp } 1
  have hchain : ∀ p : ℚ[X],
      ratFuncDeriv (algebraMap ℚ[X] BaseField p) =
        algebraMap ℚ[X] BaseField (dQ p) * 1 := by
    intro p
    rw [mul_one, ratFuncDeriv_algebraMap]
    congr 1
    symm
    change polyCoeffDeriv _ p + Polynomial.derivative p * 1 = Polynomial.derivative p
    have h0 : polyCoeffDeriv ({ toAddHom := 0, leibniz := by simp } : RingDeriv ℚ) p = 0 := by
      ext k; rw [coeff_polyCoeffDeriv]; rfl
    rw [h0, zero_add, mul_one]
  unfold toBasePoly
  rw [polyCoeffDeriv_map_chain dQ ratFuncDeriv (algebraMap ℚ[X] BaseField) 1 hchain,
    map_one, one_mul, bivarOfInts_bDerivTau]

/-- Scaled polynomial `64 · h₇(u, τ) ∈ BaseField[u]`. -/
def h7ScaledPoly : BaseField[X] := toBasePoly h7ClearedPoly

/-- Exact unscaled degree-9 odd hyperelliptic polynomial `h₇(u, τ) ∈ ℚ(τ)[u]` of BHPS `C_{7,τ}`
(obtained from Eq. `(1.1)` of `arXiv:2510.00093` via `x = 1/u, Y = y u⁵`). -/
def h7Poly : BaseField[X] := C (64 : BaseField)⁻¹ * h7ScaledPoly

/-- Genuine coordinate algebra `ℚ(τ)[u, Y] ⧸ (Y² - h₇(u, τ))` of the affine BHPS genus-4 curve. -/
abbrev BHPSCurveRing : Type := HyperellipticRing BaseField h7Poly

theorem h7ScaledPoly_natDegree : h7ScaledPoly.natDegree = 2 * 4 + 1 := by
  have hle : h7ScaledPoly.natDegree ≤ 9 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    unfold h7ScaledPoly toBasePoly h7ClearedPoly
    rw [Polynomial.coeff_map]
    have h0 : (bivarOfInts h7ClearedData).coeff n = 0 := by
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · simp [h7ClearedData, bivarOfInts]
    rw [h0, map_zero]
  have h9 : h7ScaledPoly.coeff 9 ≠ 0 := by
    unfold h7ScaledPoly toBasePoly h7ClearedPoly
    rw [Polynomial.coeff_map]
    have hc9 : (bivarOfInts h7ClearedData).coeff 9 = polyOfInts [0, 0, 0, 0, 0, -1792] := by
      simp [h7ClearedData, bivarOfInts]
    rw [hc9]
    refine RatFunc.algebraMap_ne_zero fun h0 => ?_
    have hev := congrArg (Polynomial.eval 1) h0
    simp [polyOfInts] at hev
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero h9)

def h7ScaledBezoutDenom : ℚ[X] := (1741824 : ℚ[X]) * X * (X - 1) ^ 3

theorem h7ScaledBezoutDenom_ne_zero :
    algebraMap ℚ[X] BaseField h7ScaledBezoutDenom ≠ 0 := by
  refine RatFunc.algebraMap_ne_zero fun h0 => ?_
  have hev := congrArg (Polynomial.eval 2) h0
  norm_num [h7ScaledBezoutDenom] at hev

def h7ScaledBezoutA : BaseField[X] :=
  C (algebraMap ℚ[X] BaseField h7ScaledBezoutDenom)⁻¹ * toBasePoly bezoutAClearedPoly

def h7ScaledBezoutB : BaseField[X] :=
  C (algebraMap ℚ[X] BaseField h7ScaledBezoutDenom)⁻¹ * toBasePoly bezoutBClearedPoly

theorem h7Scaled_bezout :
    h7ScaledBezoutA * h7ScaledPoly +
      h7ScaledBezoutB * Polynomial.derivative h7ScaledPoly = 1 := by
  have hid := congrArg toBasePoly h7Cleared_bezout_identity
  unfold toBasePoly at hid
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    ← Polynomial.derivative_map, Polynomial.map_C] at hid
  change toBasePoly bezoutAClearedPoly * h7ScaledPoly +
      toBasePoly bezoutBClearedPoly * Polynomial.derivative h7ScaledPoly =
    C (algebraMap ℚ[X] BaseField h7ScaledBezoutDenom) at hid
  dsimp [h7ScaledBezoutA, h7ScaledBezoutB]
  calc C (algebraMap ℚ[X] BaseField h7ScaledBezoutDenom)⁻¹ * toBasePoly bezoutAClearedPoly *
        h7ScaledPoly +
      C (algebraMap ℚ[X] BaseField h7ScaledBezoutDenom)⁻¹ * toBasePoly bezoutBClearedPoly *
        Polynomial.derivative h7ScaledPoly
      = C (algebraMap ℚ[X] BaseField h7ScaledBezoutDenom)⁻¹ *
        (toBasePoly bezoutAClearedPoly * h7ScaledPoly +
          toBasePoly bezoutBClearedPoly * Polynomial.derivative h7ScaledPoly) := by ring
    _ = 1 := by
        rw [hid, ← map_mul, inv_mul_cancel₀ h7ScaledBezoutDenom_ne_zero, map_one]

theorem liftFactor_base_ne_zero :
    algebraMap ℚ[X] BaseField (polyOfInts liftFactorData) ≠ 0 := by
  refine RatFunc.algebraMap_ne_zero fun h0 => ?_
  have hev := congrArg (Polynomial.eval 2) h0
  norm_num [liftFactorData, polyOfInts] at hev

def h7ScaledLiftP : BaseField[X] :=
  C (algebraMap ℚ[X] BaseField (polyOfInts liftFactorData))⁻¹ * toBasePoly liftPClearedPoly

def h7ScaledLiftQ : BaseField[X] :=
  C (algebraMap ℚ[X] BaseField (polyOfInts liftFactorData))⁻¹ * toBasePoly liftQClearedPoly

theorem h7Scaled_lift :
    h7ScaledLiftQ * h7ScaledPoly -
      h7ScaledLiftP * Polynomial.derivative h7ScaledPoly =
      polyCoeffDeriv ratFuncDeriv h7ScaledPoly := by
  have hid := congrArg toBasePoly h7Cleared_lift_identity
  unfold toBasePoly at hid
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    ← Polynomial.derivative_map, Polynomial.map_C] at hid
  change toBasePoly liftQClearedPoly * h7ScaledPoly -
      toBasePoly liftPClearedPoly * Polynomial.derivative h7ScaledPoly =
    C (algebraMap ℚ[X] BaseField (polyOfInts liftFactorData)) *
      toBasePoly (bivarOfInts (bDerivTau h7ClearedData)) at hid
  rw [h7ScaledPoly, h7ClearedPoly, polyCoeffDeriv_toBasePoly]
  dsimp [h7ScaledLiftP, h7ScaledLiftQ]
  calc C (algebraMap ℚ[X] BaseField (polyOfInts liftFactorData))⁻¹ * toBasePoly liftQClearedPoly *
        h7ScaledPoly -
      C (algebraMap ℚ[X] BaseField (polyOfInts liftFactorData))⁻¹ * toBasePoly liftPClearedPoly *
        Polynomial.derivative h7ScaledPoly
      = C (algebraMap ℚ[X] BaseField (polyOfInts liftFactorData))⁻¹ *
        (toBasePoly liftQClearedPoly * h7ScaledPoly -
          toBasePoly liftPClearedPoly * Polynomial.derivative h7ScaledPoly) := by ring
    _ = toBasePoly (bivarOfInts (bDerivTau h7ClearedData)) := by
        rw [hid, ← mul_assoc, ← map_mul, inv_mul_cancel₀ liftFactor_base_ne_zero, map_one, one_mul]

theorem h7Scaled_gm_reductions (k : Fin 8) :
    ∃ q_k : BaseField[X],
      (if k.val = 0 then 0 else C (k.val : BaseField) * X ^ (k.val - 1) * h7ScaledLiftP) +
        X ^ k.val * Polynomial.derivative h7ScaledLiftP -
        C (2⁻¹ : BaseField) * (X ^ k.val * h7ScaledLiftQ) =
      (∑ r : Fin 8, C (bhpsGMMatrix r k) * X ^ r.val) +
        hyperellipticExactOp h7ScaledPoly q_k := by
  have hall := checkAllGMReductions_true
  unfold checkAllGMReductions at hall
  rw [List.all_eq_true] at hall
  have hk_mem : k.val ∈ List.range 8 := List.mem_range.mpr k.isLt
  have hk_b := bivarOfInts_eq_of_bEq (hall k.val hk_mem)
  let c65536 : ℚ[X] := polyOfInts [0, 0, 0, 0, 65536]
  let c32768 : ℚ[X] := polyOfInts [0, 0, 0, 0, 32768]
  let c128 : ℚ[X] := polyOfInts [0, 128]
  let lf : ℚ[X] := polyOfInts liftFactorData
  let qRaw : (ℚ[X])[X] := bivarOfInts (gmExactWitnessData.getD k.val [])
  have hc65536_ne : algebraMap ℚ[X] BaseField c65536 ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero fun h0 => ?_
    have hev := congrArg (Polynomial.eval 1) h0
    norm_num [c65536, polyOfInts] at hev
  have hden_ne : algebraMap ℚ[X] BaseField bhpsGMDenomPoly ≠ 0 :=
    RatFunc.algebraMap_ne_zero bhpsGMDenomPoly_ne_zero
  have hscale_poly : c128 * bhpsGMDenomPoly = c65536 * lf := by
    have hdec : pEq (pMul [0, 128] bhpsGMDenomData)
        (pMul [0, 0, 0, 0, 65536] liftFactorData) = true := by decide
    have hp := polyOfInts_eq_of_pEq hdec
    rw [polyOfInts_pMul, polyOfInts_pMul] at hp
    exact hp
  have hc32768_eq : (2 : ℚ[X]) * c32768 = c65536 := by
    have hdec : pEq (pScale 2 [0, 0, 0, 0, 32768]) [0, 0, 0, 0, 65536] = true := by decide
    have hp := polyOfInts_eq_of_pEq hdec
    rw [polyOfInts_pScale] at hp
    simp only [Int.cast_ofNat, map_ofNat] at hp
    exact hp
  simp only [bivarOfInts_bSub, bivarOfInts_bAdd, bivarOfInts_bScalePoly,
    bivarOfInts_bMul, ← bivarOfInts_bDerivU] at hk_b
  let scaleInv : BaseField :=
    (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹
  refine ⟨C (2 * scaleInv) * toBasePoly qRaw, ?_⟩
  have hmap := congrArg toBasePoly hk_b
  have hsum_fold :
      bivarOfInts ((List.range 8).foldl
        (fun acc r => bAdd acc (bScalePoly (mGet bhpsGMClearedData r k.val) (bMonomU r))) []) =
      ∑ r : Fin 8, C (bhpsGMClearedMatrix r k) * (X : (ℚ[X])[X]) ^ r.val := by
    rw [Fin.sum_univ_eight]
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
      List.foldl_nil, bivarOfInts_bAdd, bivarOfInts_bScalePoly, bivarOfInts_bMonomU,
      bhpsGMClearedMatrix, Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : bivarOfInts [] = 0 := rfl
    rw [h0, zero_add]
    rfl
  have hterm1 : toBasePoly (bivarOfInts (if k.val == 0 then []
      else bScalePoly [Int.ofNat k.val] (bMul (bMonomU (k.val - 1)) liftPClearedData))) =
      if k.val = 0 then 0 else C (k.val : BaseField) * X ^ (k.val - 1) * toBasePoly liftPClearedPoly := by
    by_cases hk0 : k.val = 0
    · simp [hk0, toBasePoly, bivarOfInts]
    · have hbeq : (k.val == 0) = false := beq_false_of_ne hk0
      simp only [hbeq, Bool.false_eq_true, hk0, ↓reduceIte]
      rw [bivarOfInts_bScalePoly, bivarOfInts_bMul, bivarOfInts_bMonomU]
      unfold toBasePoly liftPClearedPoly
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      have hcast : algebraMap ℚ[X] BaseField (polyOfInts [Int.ofNat k.val]) = (k.val : BaseField) := by
        simp [polyOfInts]
      rw [hcast, mul_assoc]
  unfold toBasePoly at hmap
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C] at hmap
  change (C (algebraMap ℚ[X] BaseField c65536) *
        (toBasePoly (bivarOfInts (if k.val == 0 then []
          else bScalePoly [Int.ofNat k.val] (bMul (bMonomU (k.val - 1)) liftPClearedData))) +
          toBasePoly (bivarOfInts (bMonomU k.val)) *
            toBasePoly (Polynomial.derivative liftPClearedPoly)) -
      C (algebraMap ℚ[X] BaseField c32768) *
        (toBasePoly (bivarOfInts (bMonomU k.val)) * toBasePoly liftQClearedPoly)) =
    (C (algebraMap ℚ[X] BaseField c128) *
        toBasePoly (bivarOfInts ((List.range 8).foldl
          (fun acc r => bAdd acc (bScalePoly (mGet bhpsGMClearedData r k.val) (bMonomU r))) [])) +
      C (algebraMap ℚ[X] BaseField (polyOfInts [2])) *
        (toBasePoly (Polynomial.derivative qRaw) * h7ScaledPoly)) +
      toBasePoly qRaw * toBasePoly (Polynomial.derivative h7ClearedPoly) at hmap
  rw [hterm1, bivarOfInts_bMonomU, hsum_fold] at hmap
  have hXpow : toBasePoly ((X : (ℚ[X])[X]) ^ k.val) = (X : BaseField[X]) ^ k.val := by
    simp [toBasePoly]
  have hderiv_map : ∀ B : (ℚ[X])[X],
      toBasePoly (Polynomial.derivative B) = Polynomial.derivative (toBasePoly B) := by
    intro B; unfold toBasePoly; exact (Polynomial.derivative_map B _).symm
  rw [hXpow, hderiv_map, hderiv_map, hderiv_map] at hmap
  change _ = _ + toBasePoly qRaw * Polynomial.derivative h7ScaledPoly at hmap
  have hsum_map : toBasePoly (∑ r : Fin 8, C (bhpsGMClearedMatrix r k) * (X : (ℚ[X])[X]) ^ r.val) =
      ∑ r : Fin 8, C (algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix r k)) *
        (X : BaseField[X]) ^ r.val := by
    unfold toBasePoly
    simp [Polynomial.map_sum]
  rw [hsum_map] at hmap
  have hP_deriv : Polynomial.derivative h7ScaledLiftP =
      C (algebraMap ℚ[X] BaseField lf)⁻¹ * Polynomial.derivative (toBasePoly liftPClearedPoly) := by
    dsimp [h7ScaledLiftP, lf]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  have h32768_base : algebraMap ℚ[X] BaseField c32768 =
      (2⁻¹ : BaseField) * algebraMap ℚ[X] BaseField c65536 := by
    have hm := congrArg (algebraMap ℚ[X] BaseField) hc32768_eq
    rw [map_mul, map_ofNat] at hm
    calc algebraMap ℚ[X] BaseField c32768
        = (2⁻¹ : BaseField) * ((2 : BaseField) * algebraMap ℚ[X] BaseField c32768) := by
          field_simp
      _ = _ := by rw [hm]
  have h2_poly : algebraMap ℚ[X] BaseField (polyOfInts [2]) = (2 : BaseField) := by
    simp [polyOfInts]
  have hexact_q : hyperellipticExactOp h7ScaledPoly (C (2 * scaleInv) * toBasePoly qRaw) =
      C scaleInv * (C (2 : BaseField) *
        (Polynomial.derivative (toBasePoly qRaw) * h7ScaledPoly) +
        toBasePoly qRaw * Polynomial.derivative h7ScaledPoly) := by
    unfold hyperellipticExactOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, C_mul]
    have h2half : C (2⁻¹ : BaseField) * C (2 : BaseField) = (1 : BaseField[X]) := by
      rw [← map_mul]; norm_num
    calc (C (2 : BaseField) * C scaleInv * Polynomial.derivative (toBasePoly qRaw)) * h7ScaledPoly +
          C (2⁻¹ : BaseField) * ((C (2 : BaseField) * C scaleInv * toBasePoly qRaw) *
            Polynomial.derivative h7ScaledPoly)
        = C scaleInv * (C (2 : BaseField) * (Polynomial.derivative (toBasePoly qRaw) * h7ScaledPoly)) +
          C scaleInv * ((C (2⁻¹ : BaseField) * C (2 : BaseField)) *
            (toBasePoly qRaw * Polynomial.derivative h7ScaledPoly)) := by ring
      _ = _ := by rw [h2half]; ring
  have hgm_sum : C scaleInv * (C (algebraMap ℚ[X] BaseField c128) *
      ∑ r : Fin 8, C (algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix r k)) *
        (X : BaseField[X]) ^ r.val) =
      ∑ r : Fin 8, C (bhpsGMMatrix r k) * (X : BaseField[X]) ^ r.val := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    unfold bhpsGMMatrix
    dsimp [scaleInv]
    have hsp := congrArg (algebraMap ℚ[X] BaseField) hscale_poly
    rw [map_mul, map_mul] at hsp
    rw [eq_div_iff hden_ne]
    calc (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
          algebraMap ℚ[X] BaseField c128 *
          algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix r k) *
          algebraMap ℚ[X] BaseField bhpsGMDenomPoly
        = ((algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
            (algebraMap ℚ[X] BaseField c128 * algebraMap ℚ[X] BaseField bhpsGMDenomPoly)) *
          algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix r k) := by ring
      _ = algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix r k) := by
          rw [hsp, inv_mul_cancel₀ (mul_ne_zero hc65536_ne liftFactor_base_ne_zero), one_mul]
  have hmul_map := congrArg (fun P => C scaleInv * P) hmap
  rw [h2_poly, h32768_base] at hmul_map
  have hlhs_eq : C scaleInv *
      (C (algebraMap ℚ[X] BaseField c65536) *
        ((if k.val = 0 then 0
          else C (k.val : BaseField) * X ^ (k.val - 1) * toBasePoly liftPClearedPoly) +
          X ^ k.val * Polynomial.derivative (toBasePoly liftPClearedPoly)) -
      C ((2⁻¹ : BaseField) * algebraMap ℚ[X] BaseField c65536) *
        (X ^ k.val * toBasePoly liftQClearedPoly)) =
      (if k.val = 0 then 0 else C (k.val : BaseField) * X ^ (k.val - 1) * h7ScaledLiftP) +
        X ^ k.val * Polynomial.derivative h7ScaledLiftP -
        C (2⁻¹ : BaseField) * (X ^ k.val * h7ScaledLiftQ) := by
    rw [hP_deriv]
    dsimp [h7ScaledLiftP, h7ScaledLiftQ, scaleInv, lf]
    have hcancel_c : C (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
        C (algebraMap ℚ[X] BaseField c65536) =
        C (algebraMap ℚ[X] BaseField lf)⁻¹ := by
      rw [← C_mul]
      congr 1
      rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hc65536_ne, one_mul]
    rw [C_mul]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, zero_add]
      calc C (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
            (C (algebraMap ℚ[X] BaseField c65536) *
              (X ^ 0 * Polynomial.derivative (toBasePoly liftPClearedPoly)) -
            C (2⁻¹ : BaseField) * C (algebraMap ℚ[X] BaseField c65536) *
              (X ^ 0 * toBasePoly liftQClearedPoly))
          = (C (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
              C (algebraMap ℚ[X] BaseField c65536)) *
              (X ^ 0 * Polynomial.derivative (toBasePoly liftPClearedPoly)) -
            C (2⁻¹ : BaseField) *
              ((C (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
                C (algebraMap ℚ[X] BaseField c65536)) *
                (X ^ 0 * toBasePoly liftQClearedPoly)) := by ring
        _ = _ := by rw [hcancel_c]; ring
    · simp only [hk0, ↓reduceIte]
      calc C (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
            (C (algebraMap ℚ[X] BaseField c65536) *
              (C (k.val : BaseField) * X ^ (k.val - 1) * toBasePoly liftPClearedPoly +
                X ^ k.val * Polynomial.derivative (toBasePoly liftPClearedPoly)) -
            C (2⁻¹ : BaseField) * C (algebraMap ℚ[X] BaseField c65536) *
              (X ^ k.val * toBasePoly liftQClearedPoly))
          = (C (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
              C (algebraMap ℚ[X] BaseField c65536)) *
              (C (k.val : BaseField) * X ^ (k.val - 1) * toBasePoly liftPClearedPoly +
                X ^ k.val * Polynomial.derivative (toBasePoly liftPClearedPoly)) -
            C (2⁻¹ : BaseField) *
              ((C (algebraMap ℚ[X] BaseField c65536 * algebraMap ℚ[X] BaseField lf)⁻¹ *
                C (algebraMap ℚ[X] BaseField c65536)) *
                (X ^ k.val * toBasePoly liftQClearedPoly)) := by ring
        _ = _ := by rw [hcancel_c]; ring
  rw [← hlhs_eq, hmul_map, hexact_q, ← hgm_sum]
  ring

theorem h7Poly_natDegree : h7Poly.natDegree = 2 * 4 + 1 := by
  unfold h7Poly
  rw [Polynomial.natDegree_C_mul (by norm_num : (64 : BaseField)⁻¹ ≠ 0), h7ScaledPoly_natDegree]

def h7BezoutA : BaseField[X] := C (64 : BaseField) * h7ScaledBezoutA
def h7BezoutB : BaseField[X] := C (64 : BaseField) * h7ScaledBezoutB

theorem h7Poly_bezout :
    h7BezoutA * h7Poly + h7BezoutB * Polynomial.derivative h7Poly = 1 := by
  dsimp [h7BezoutA, h7BezoutB, h7Poly]
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  have h64 : C (64 : BaseField) * C (64 : BaseField)⁻¹ = (1 : BaseField[X]) := by
    rw [← map_mul]; norm_num
  calc C (64 : BaseField) * h7ScaledBezoutA * (C (64 : BaseField)⁻¹ * h7ScaledPoly) +
        C (64 : BaseField) * h7ScaledBezoutB *
          (C (64 : BaseField)⁻¹ * Polynomial.derivative h7ScaledPoly)
      = (C (64 : BaseField) * C (64 : BaseField)⁻¹) *
        (h7ScaledBezoutA * h7ScaledPoly +
          h7ScaledBezoutB * Polynomial.derivative h7ScaledPoly) := by ring
    _ = 1 := by rw [h64, h7Scaled_bezout, one_mul]

theorem h7Poly_lift :
    h7ScaledLiftQ * h7Poly - h7ScaledLiftP * Polynomial.derivative h7Poly =
      polyCoeffDeriv ratFuncDeriv h7Poly := by
  dsimp [h7Poly]
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    polyCoeffDeriv_C_mul]
  have hd64 : ratFuncDeriv ((64 : BaseField)⁻¹) = 0 := by
    have h64 : ((64 : BaseField)⁻¹) = RatFunc.C (64⁻¹ : ℚ) := by
      rw [map_inv₀, map_ofNat]
    rw [h64, ratFuncDeriv_C]
  rw [hd64, map_zero, zero_mul, add_zero, ← h7Scaled_lift]
  ring

/-- The intrinsic filtered algebraic de Rham / Katz–Oda Gauss–Manin module of BHPS `C_{7,τ}`,
with carrier `AlgebraicDeRhamH1 BaseField BHPSCurveRing` (`Ω[BHPSCurveRing ⁄ BaseField] ⧸ d(...)`). -/
def bhpsCurveFilteredGMModule : FilteredConnectionModule BaseField ratFuncDeriv :=
  hyperellipticFilteredGMModule ratFuncDeriv h7Poly_natDegree h7Poly_bezout h7Poly_lift

/-- Exact filtered Gauss–Manin isomorphism identifying `bhpsCurveFilteredGMModule` with
`(Fin 8 → BaseField, matrixConnection ratFuncDeriv bhpsGMMatrix, firstHalfSubmodule8 BaseField)`. -/
def bhpsCurveFilteredGMIso :
    FilteredConnectionIso
      bhpsCurveFilteredGMModule
      ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv bhpsGMMatrix,
        firstHalfSubmodule8 BaseField⟩ := by
  refine hyperellipticFilteredGMIso8 ratFuncDeriv h7Poly_natDegree h7Poly_bezout h7Poly_lift
    bhpsGMMatrix ?_
  intro k
  rcases h7Scaled_gm_reductions k with ⟨q_k, hq_k⟩
  refine ⟨C (64 : BaseField) * q_k, ?_⟩
  have heq_op : hyperellipticExactOp h7Poly (C (64 : BaseField) * q_k) =
      hyperellipticExactOp h7ScaledPoly q_k := by
    have hinv_inv : ((64 : BaseField)⁻¹)⁻¹ = (64 : BaseField) := inv_inv (64 : BaseField)
    simpa [h7Poly, hinv_inv] using
      hyperellipticExactOp_C_mul ((64 : BaseField)⁻¹) (by norm_num) h7ScaledPoly q_k
  rw [heq_op]
  exact hq_k

/-! ## 3. Cleared `2 × 2` Hypergeometric Matrices & Block-Upper-Triangular `8 × 8` Gauges -/

/-- Cleared `2 × 2` polynomial entries `84 τ (τ - 1) · x7CharGM2x2 m` in `List ℤ`. -/
public def x7Cleared2x2Data (m r s : Nat) : List ℤ :=
  let a : ℤ := Int.ofNat ((13 * m) % 84)
  let b : ℤ := Int.ofNat ((43 * m) % 84)
  let g : ℤ := Int.ofNat ((29 * m) % 84)
  match r, s with
  | 0, 0 => [a + g - 84, -g]
  | 0, _ => [0, a - 84]
  | _, 0 => [168 - a - b - g]
  | _, _ => [0, 168 - a - b - g]

theorem x7Cleared2x2_eq (m : ℕ) (r s : Fin 2) :
    algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) * x7CharGM2x2 m r s =
      algebraMap ℚ[X] BaseField (polyOfInts (x7Cleared2x2Data m r.val s.val)) := by
  have hX : algebraMap ℚ[X] BaseField X = tauParam := by
    simp [tauParam, RatFunc.algebraMap_X]
  rcases r with ⟨_ | _ | r', hr⟩ <;> rcases s with ⟨_ | _ | s', hs⟩
  · unfold x7CharGM2x2 hypergeomGM2x2 x7Alpha x7Gamma x7Cleared2x2Data
    simp only [one_mul, polyOfInts, map_add, map_mul, map_sub,
      map_one, map_ofNat, hX, map_div₀,
      Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat, map_neg, map_natCast, mul_zero, add_zero]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero]
    ring
  · unfold x7CharGM2x2 hypergeomGM2x2 x7Alpha x7Gamma x7Cleared2x2Data
    simp only [one_mul, polyOfInts, map_mul, map_sub,
      map_one, map_ofNat, hX, map_div₀,
      Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero,
      map_natCast, map_zero, mul_zero, zero_add, add_zero]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero]
    ring
  · omega
  · unfold x7CharGM2x2 hypergeomGM2x2 x7Alpha x7Beta x7Gamma x7Cleared2x2Data
    simp only [one_mul, polyOfInts, map_mul, map_sub,
      map_one, map_ofNat, hX, map_div₀,
      Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
      map_natCast, mul_zero, add_zero]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero]
    ring
  · unfold x7CharGM2x2 hypergeomGM2x2 x7Alpha x7Beta x7Gamma x7Cleared2x2Data
    simp only [one_mul, polyOfInts, map_mul, map_sub,
      map_one, map_ofNat, hX, map_div₀,
      Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero,
      map_natCast, map_zero, mul_zero, zero_add, add_zero]
    field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero]
    ring
  · omega
  · omega
  · omega
  · omega

/-- Computable `8 × 8` shifted Kronecker-sum table in `List (List (List ℤ))`. -/
public def x7ShiftedTripleClearedData (i₁ i₂ i₃ : Nat) (diagShift : List ℤ) :
    List (List (List ℤ)) :=
  (List.range 8).map fun i =>
    (List.range 8).map fun j =>
      let i₀ := i / 4; let i₁' := (i / 2) % 2; let i₂' := i % 2
      let j₀ := j / 4; let j₁' := (j / 2) % 2; let j₂' := j % 2
      let t1 := if i₁' == j₁' && i₂' == j₂' then x7Cleared2x2Data i₁ i₀ j₀ else []
      let t2 := if i₀ == j₀ && i₂' == j₂' then x7Cleared2x2Data i₂ i₁' j₁' else []
      let t3 := if i₀ == j₀ && i₁' == j₁' then x7Cleared2x2Data i₃ i₂' j₂' else []
      pSub (pAdd (pAdd t1 t2) t3) (if i == j then diagShift else [])

public def checkMatrix8Eq (A B : List (List (List ℤ))) : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      pEq (mGet A i j) (mGet B i j)

theorem check_atw12537_eq :
    checkMatrix8Eq (x7ShiftedTripleClearedData 1 25 37 [-357, 357])
      atw12537ClearedData = true := by decide

theorem check_atw1525_eq :
    checkMatrix8Eq (x7ShiftedTripleClearedData 1 5 25 [-357, 417])
      atw1525ClearedData = true := by decide

theorem mGet_x7ShiftedTripleClearedData (i₁ i₂ i₃ : ℕ) (diagShift : List ℤ) (i j : Fin 8) :
    polyOfInts (mGet (x7ShiftedTripleClearedData i₁ i₂ i₃ diagShift) i.val j.val) =
      (if (i.val / 2) % 2 = (j.val / 2) % 2 ∧ i.val % 2 = j.val % 2
        then polyOfInts (x7Cleared2x2Data i₁ (i.val / 4) (j.val / 4)) else 0) +
      (if i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2
        then polyOfInts (x7Cleared2x2Data i₂ ((i.val / 2) % 2) ((j.val / 2) % 2)) else 0) +
      (if i.val / 4 = j.val / 4 ∧ (i.val / 2) % 2 = (j.val / 2) % 2
        then polyOfInts (x7Cleared2x2Data i₃ (i.val % 2) (j.val % 2)) else 0) -
      (if i = j then polyOfInts diagShift else 0) := by
  have hi : i.val < (List.range 8).length := by simp [i.isLt]
  have hj : j.val < (List.range 8).length := by simp [j.isLt]
  have hget_row : (x7ShiftedTripleClearedData i₁ i₂ i₃ diagShift).getD i.val [] =
      (List.range 8).map fun j' =>
        let i₀ := i.val / 4; let i₁' := (i.val / 2) % 2; let i₂' := i.val % 2
        let j₀ := j' / 4; let j₁' := (j' / 2) % 2; let j₂' := j' % 2
        let t1 := if i₁' == j₁' && i₂' == j₂' then x7Cleared2x2Data i₁ i₀ j₀ else []
        let t2 := if i₀ == j₀ && i₂' == j₂' then x7Cleared2x2Data i₂ i₁' j₁' else []
        let t3 := if i₀ == j₀ && i₁' == j₁' then x7Cleared2x2Data i₃ i₂' j₂' else []
        pSub (pAdd (pAdd t1 t2) t3) (if i.val == j' then diagShift else []) := by
    unfold x7ShiftedTripleClearedData
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
  unfold mGet
  rw [hget_row, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  simp only [polyOfInts_pSub, polyOfInts_pAdd]
  have h0 : polyOfInts [] = 0 := rfl
  congr 1
  · congr 1
    · congr 1
      · by_cases h1 : (i.val / 2) % 2 = (j.val / 2) % 2 ∧ i.val % 2 = j.val % 2
        · simp [h1]
        · have hb : (((i.val / 2) % 2 == (j.val / 2) % 2) && (i.val % 2 == j.val % 2)) = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; tauto
          simp only [hb, Bool.false_eq_true, h1, ↓reduceIte]; exact h0
      · by_cases h2 : i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2
        · simp [h2]
        · have hb : ((i.val / 4 == j.val / 4) && (i.val % 2 == j.val % 2)) = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; tauto
          simp only [hb, Bool.false_eq_true, h2, ↓reduceIte]; exact h0
    · by_cases h3 : i.val / 4 = j.val / 4 ∧ (i.val / 2) % 2 = (j.val / 2) % 2
      · simp [h3]
      · have hb : ((i.val / 4 == j.val / 4) && ((i.val / 2) % 2 == (j.val / 2) % 2)) = false := by
          rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; tauto
        simp only [hb, Bool.false_eq_true, h3, ↓reduceIte]; exact h0
  · by_cases hij : i = j
    · subst hij; simp
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, beq_false_of_ne hv, h0]

theorem atw12537_base_eq (i j : Fin 8) :
    algebraMap ℚ[X] BaseField (atw12537ClearedPoly i j) /
        algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      (x7TripleGMMatrix 1 25 37 -
        ((17 : BaseField) / (4 * tauParam)) • (1 : Matrix (Fin 8) (Fin 8) BaseField)) i j := by
  have hall := check_atw12537_eq
  unfold checkMatrix8Eq at hall
  rw [List.all_eq_true] at hall
  have hall_i := hall i.val (List.mem_range.mpr i.isLt)
  rw [List.all_eq_true] at hall_i
  have heq_poly := polyOfInts_eq_of_pEq (hall_i j.val (List.mem_range.mpr j.isLt))
  have hden_poly : ((84 : ℚ[X]) * X * (X - 1)) ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval 2) h0; norm_num at hev
  have hden_ne : algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden_poly
  rw [div_eq_iff hden_ne]
  change algebraMap ℚ[X] BaseField (polyOfInts (mGet atw12537ClearedData i.val j.val)) = _
  rw [← heq_poly, mGet_x7ShiftedTripleClearedData]
  simp only [map_sub, map_add, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    sub_mul, add_mul, x7TripleGMMatrix, kroneckerSum3]
  have hc1 := x7Cleared2x2_eq 1 ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩
  have hc2 := x7Cleared2x2_eq 25 ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩
  have hc3 := x7Cleared2x2_eq 37 ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
  have hX : algebraMap ℚ[X] BaseField X = tauParam := by simp [tauParam, RatFunc.algebraMap_X]
  have hshift : (((17 : BaseField) / (4 * tauParam) * if i = j then 1 else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1))) =
      algebraMap ℚ[X] BaseField (if i = j then polyOfInts [-357, 357] else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, polyOfInts, map_mul, map_add, map_sub,
        map_one, map_ofNat, Int.cast_neg, Int.cast_ofNat, map_neg, mul_zero, add_zero, hX]
      field_simp [tauParam_ne_zero]
      ring
    · simp [hij]
  rw [hshift]
  congr 1
  have ht1 : (if (⟨(i.val / 2) % 2, by omega⟩ : Fin 2) = ⟨(j.val / 2) % 2, by omega⟩ ∧
        (⟨i.val % 2, by omega⟩ : Fin 2) = ⟨j.val % 2, by omega⟩
      then x7CharGM2x2 1 ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      algebraMap ℚ[X] BaseField
        (if (i.val / 2) % 2 = (j.val / 2) % 2 ∧ i.val % 2 = j.val % 2
          then polyOfInts (x7Cleared2x2Data 1 (i.val / 4) (j.val / 4)) else 0) := by
    simp only [Fin.ext_iff]
    split_ifs
    · rw [mul_comm, hc1]
    · simp
  have ht2 : (if (⟨i.val / 4, by omega⟩ : Fin 2) = ⟨j.val / 4, by omega⟩ ∧
        (⟨i.val % 2, by omega⟩ : Fin 2) = ⟨j.val % 2, by omega⟩
      then x7CharGM2x2 25 ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      algebraMap ℚ[X] BaseField
        (if i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2
          then polyOfInts (x7Cleared2x2Data 25 ((i.val / 2) % 2) ((j.val / 2) % 2)) else 0) := by
    simp only [Fin.ext_iff]
    split_ifs
    · rw [mul_comm, hc2]
    · simp
  have ht3 : (if (⟨i.val / 4, by omega⟩ : Fin 2) = ⟨j.val / 4, by omega⟩ ∧
        (⟨(i.val / 2) % 2, by omega⟩ : Fin 2) = ⟨(j.val / 2) % 2, by omega⟩
      then x7CharGM2x2 37 ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      algebraMap ℚ[X] BaseField
        (if i.val / 4 = j.val / 4 ∧ (i.val / 2) % 2 = (j.val / 2) % 2
          then polyOfInts (x7Cleared2x2Data 37 (i.val % 2) (j.val % 2)) else 0) := by
    simp only [Fin.ext_iff]
    split_ifs
    · rw [mul_comm, hc3]
    · simp
  rw [← ht1, ← ht2, ← ht3]

theorem atw1525_base_eq (i j : Fin 8) :
    algebraMap ℚ[X] BaseField (atw1525ClearedPoly i j) /
        algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      (x7TripleGMMatrix 1 5 25 -
        ((17 : BaseField) / (4 * tauParam) + (5 : BaseField) / (7 * (tauParam - 1))) •
          (1 : Matrix (Fin 8) (Fin 8) BaseField)) i j := by
  have hall := check_atw1525_eq
  unfold checkMatrix8Eq at hall
  rw [List.all_eq_true] at hall
  have hall_i := hall i.val (List.mem_range.mpr i.isLt)
  rw [List.all_eq_true] at hall_i
  have heq_poly := polyOfInts_eq_of_pEq (hall_i j.val (List.mem_range.mpr j.isLt))
  have hden_poly : ((84 : ℚ[X]) * X * (X - 1)) ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval 2) h0; norm_num at hev
  have hden_ne : algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden_poly
  rw [div_eq_iff hden_ne]
  change algebraMap ℚ[X] BaseField (polyOfInts (mGet atw1525ClearedData i.val j.val)) = _
  rw [← heq_poly, mGet_x7ShiftedTripleClearedData]
  simp only [map_sub, map_add, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    sub_mul, x7TripleGMMatrix, kroneckerSum3]
  rw [add_mul, add_mul]
  have hc1 := x7Cleared2x2_eq 1 ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩
  have hc2 := x7Cleared2x2_eq 5 ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩
  have hc3 := x7Cleared2x2_eq 25 ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
  have hX : algebraMap ℚ[X] BaseField X = tauParam := by simp [tauParam, RatFunc.algebraMap_X]
  have hshift : ((((17 : BaseField) / (4 * tauParam) + (5 : BaseField) / (7 * (tauParam - 1))) *
        if i = j then 1 else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1))) =
      algebraMap ℚ[X] BaseField (if i = j then polyOfInts [-357, 417] else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, polyOfInts, map_mul, map_add, map_sub,
        map_one, map_ofNat, Int.cast_neg, Int.cast_ofNat, map_neg, mul_zero, add_zero, hX]
      field_simp [tauParam_ne_zero, tauParam_sub_one_ne_zero]
      ring
    · simp [hij]
  rw [hshift]
  congr 1
  have ht1 : (if (⟨(i.val / 2) % 2, by omega⟩ : Fin 2) = ⟨(j.val / 2) % 2, by omega⟩ ∧
        (⟨i.val % 2, by omega⟩ : Fin 2) = ⟨j.val % 2, by omega⟩
      then x7CharGM2x2 1 ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      algebraMap ℚ[X] BaseField
        (if (i.val / 2) % 2 = (j.val / 2) % 2 ∧ i.val % 2 = j.val % 2
          then polyOfInts (x7Cleared2x2Data 1 (i.val / 4) (j.val / 4)) else 0) := by
    simp only [Fin.ext_iff]; split_ifs <;> [rw [mul_comm, hc1]; simp]
  have ht2 : (if (⟨i.val / 4, by omega⟩ : Fin 2) = ⟨j.val / 4, by omega⟩ ∧
        (⟨i.val % 2, by omega⟩ : Fin 2) = ⟨j.val % 2, by omega⟩
      then x7CharGM2x2 5 ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      algebraMap ℚ[X] BaseField
        (if i.val / 4 = j.val / 4 ∧ i.val % 2 = j.val % 2
          then polyOfInts (x7Cleared2x2Data 5 ((i.val / 2) % 2) ((j.val / 2) % 2)) else 0) := by
    simp only [Fin.ext_iff]; split_ifs <;> [rw [mul_comm, hc2]; simp]
  have ht3 : (if (⟨i.val / 4, by omega⟩ : Fin 2) = ⟨j.val / 4, by omega⟩ ∧
        (⟨(i.val / 2) % 2, by omega⟩ : Fin 2) = ⟨(j.val / 2) % 2, by omega⟩
      then x7CharGM2x2 25 ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ else 0) *
      algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) =
      algebraMap ℚ[X] BaseField
        (if i.val / 4 = j.val / 4 ∧ (i.val / 2) % 2 = (j.val / 2) % 2
          then polyOfInts (x7Cleared2x2Data 25 (i.val % 2) (j.val % 2)) else 0) := by
    simp only [Fin.ext_iff]; split_ifs <;> [rw [mul_comm, hc3]; simp]
  rw [← ht1, ← ht2, ← ht3]

/-- Universal pushforward of a block-upper-triangular `8 × 8` gauge package over `BaseField`
along any ring homomorphism `φ : BaseField →+* R` with `dR (φ f) = φ (ratFuncDeriv f) * s`. -/
def pushforwardBlockUpperGaugeIso {R : Type*} [CommRing R]
    (dR : RingDeriv R) (φ : BaseField →+* R) (s : R)
    (hchain : ∀ f : BaseField, dR (φ f) = φ (ratFuncDeriv f) * s)
    (A B P P_inv : Matrix (Fin 8) (Fin 8) BaseField)
    (hPP : P * P_inv = 1) (hPinvP : P_inv * P = 1)
    (hLL_P : ∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → P i j = 0)
    (hLL_Pinv : ∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → P_inv i j = 0)
    (hgauge : ∀ i j : Fin 8,
      ratFuncDeriv (P i j) + ∑ k : Fin 8, B i k * P k j = ∑ k : Fin 8, P i k * A k j) :
    FilteredConnectionIso
      ⟨Fin 8 → R, matrixConnection dR (s • A.map φ), firstHalfSubmodule8 R⟩
      ⟨Fin 8 → R, matrixConnection dR (s • B.map φ), firstHalfSubmodule8 R⟩ := by
  let PR : Matrix (Fin 8) (Fin 8) R := P.map φ
  let PinvR : Matrix (Fin 8) (Fin 8) R := P_inv.map φ
  refine filteredConnectionIsoOfMatrixGauge dR (s • A.map φ) (s • B.map φ) PR PinvR
    (firstHalfSubmodule8 R) ?_ ?_ ?_ ?_ ?_
  · ext i j
    change ∑ k : Fin 8, φ (P i k) * φ (P_inv k j) = (1 : Matrix (Fin 8) (Fin 8) R) i j
    simp_rw [← map_mul, ← map_sum]
    have hij := congrFun (congrFun hPP i) j
    change (∑ k : Fin 8, P i k * P_inv k j) = (1 : Matrix (Fin 8) (Fin 8) BaseField) i j at hij
    rw [hij, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · ext i j
    change ∑ k : Fin 8, φ (P_inv i k) * φ (P k j) = (1 : Matrix (Fin 8) (Fin 8) R) i j
    simp_rw [← map_mul, ← map_sum]
    have hij := congrFun (congrFun hPinvP i) j
    change (∑ k : Fin 8, P_inv i k * P k j) = (1 : Matrix (Fin 8) (Fin 8) BaseField) i j at hij
    rw [hij, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · intro i j
    change dR (φ (P i j)) + ∑ k : Fin 8, (s * φ (B i k)) * φ (P k j) =
      ∑ k : Fin 8, φ (P i k) * (s * φ (A k j))
    rw [hchain (P i j)]
    have hs1 : (∑ k : Fin 8, (s * φ (B i k)) * φ (P k j)) =
        φ (∑ k : Fin 8, B i k * P k j) * s := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
    have hs2 : (∑ k : Fin 8, φ (P i k) * (s * φ (A k j))) =
        φ (∑ k : Fin 8, P i k * A k j) * s := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
    rw [hs1, hs2, ← add_mul, ← map_add, hgauge i j]
  · intro v hv
    refine mulVec_mem_firstHalfSubmodule8 PR (fun i j hi hj => ?_) hv
    change φ (P i j) = 0
    rw [hLL_P i j hi hj, map_zero]
  · intro v hv
    refine mulVec_mem_firstHalfSubmodule8 PinvR (fun i j hi hj => ?_) hv
    change φ (P_inv i j) = 0
    rw [hLL_Pinv i j hi hj, map_zero]

/-- Constructing a verified block-upper-triangular `BaseField` gauge package from integer
coefficient data `QData` and cleared target matrix `AtwPoly`. -/
theorem mkClearedBlockUpperGauge
    (QData : List (List (List ℤ)))
    (hLL_bool : checkLowerLeftZero8 QData = true)
    (QPoly AtwPoly : Matrix (Fin 8) (Fin 8) ℚ[X])
    (hQPoly : QPoly = fun i j => polyOfInts (mGet QData i.val j.val))
    (detULData detLRData : List ℤ)
    (hdetUL : (upperLeft4 QPoly).det = polyOfInts detULData)
    (hdetLR : (lowerRight4 QPoly).det = polyOfInts detLRData)
    (hdetUL_ne : polyOfInts detULData ≠ 0)
    (hdetLR_ne : polyOfInts detLRData ≠ 0)
    (hcleared : ∀ i j : Fin 8,
      bhpsGMDenomPoly * Polynomial.derivative (QPoly i j) +
        polyOfInts gaugeScaleData * (∑ k : Fin 8, AtwPoly i k * QPoly k j) =
        ∑ k : Fin 8, QPoly i k * bhpsGMClearedMatrix k j)
    (B : Matrix (Fin 8) (Fin 8) BaseField)
    (hB : ∀ i j : Fin 8,
      algebraMap ℚ[X] BaseField (AtwPoly i j) /
        algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) = B i j) :
    let P := QPoly.map (algebraMap ℚ[X] BaseField)
    let R₁₁ := (upperLeft4 P)⁻¹
    let R₂₂ := (lowerRight4 P)⁻¹
    let P_inv := assembleBlockUpper8 R₁₁ (-(R₁₁ * upperRight4 P * R₂₂)) R₂₂
    P * P_inv = 1 ∧ P_inv * P = 1 ∧
      (∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → P i j = 0) ∧
      (∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → P_inv i j = 0) ∧
      (∀ i j : Fin 8,
        ratFuncDeriv (P i j) + ∑ k : Fin 8, B i k * P k j =
          ∑ k : Fin 8, P i k * bhpsGMMatrix k j) := by
  intro P R₁₁ R₂₂ P_inv
  have hLL_P : ∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → P i j = 0 := by
    intro i j hi hj
    unfold checkLowerLeftZero8 at hLL_bool
    rw [List.all_eq_true] at hLL_bool
    have hr : i.val - 4 ∈ List.range 4 := List.mem_range.mpr (by omega)
    have hrow := hLL_bool (i.val - 4) hr
    rw [List.all_eq_true] at hrow
    have hc : j.val ∈ List.range 4 := List.mem_range.mpr hj
    have hz := polyOfInts_eq_zero_of_pIsZero (hrow j.val hc)
    have hi_eq : 4 + (i.val - 4) = i.val := by omega
    rw [hi_eq] at hz
    change algebraMap ℚ[X] BaseField (QPoly i j) = 0
    rw [hQPoly]
    dsimp only []
    rw [hz, map_zero]
  have hdet_map : ∀ M : Matrix (Fin 4) (Fin 4) ℚ[X],
      (M.map (algebraMap ℚ[X] BaseField)).det = algebraMap ℚ[X] BaseField M.det :=
    fun M => (RingHom.map_det (algebraMap ℚ[X] BaseField) M).symm
  have hUL_map : upperLeft4 P = (upperLeft4 QPoly).map (algebraMap ℚ[X] BaseField) := rfl
  have hLR_map : lowerRight4 P = (lowerRight4 QPoly).map (algebraMap ℚ[X] BaseField) := rfl
  have hUL_unit : IsUnit (upperLeft4 P).det := by
    rw [isUnit_iff_ne_zero, hUL_map, hdet_map, hdetUL]
    exact RatFunc.algebraMap_ne_zero hdetUL_ne
  have hLR_unit : IsUnit (lowerRight4 P).det := by
    rw [isUnit_iff_ne_zero, hLR_map, hdet_map, hdetLR]
    exact RatFunc.algebraMap_ne_zero hdetLR_ne
  rcases blockUpper8_mul_inv P hLL_P R₁₁ R₂₂
      (Matrix.mul_nonsing_inv _ hUL_unit)
      (Matrix.nonsing_inv_mul _ hUL_unit)
      (Matrix.mul_nonsing_inv _ hLR_unit)
      (Matrix.nonsing_inv_mul _ hLR_unit) with ⟨hPP, hPinvP⟩
  refine ⟨hPP, hPinvP, hLL_P,
    fun i j hi hj => assembleBlockUpper8_lowerLeft_zero _ _ _ i j hi hj, ?_⟩
  intro i j
  have hden_ne : algebraMap ℚ[X] BaseField bhpsGMDenomPoly ≠ 0 :=
    RatFunc.algebraMap_ne_zero bhpsGMDenomPoly_ne_zero
  have hscale_eq : bhpsGMDenomPoly =
      ((84 : ℚ[X]) * X * (X - 1)) * polyOfInts gaugeScaleData := by
    have hdec : pEq bhpsGMDenomData (pMul [0, -84, 84] gaugeScaleData) = true := by decide
    have hp := polyOfInts_eq_of_pEq hdec
    rw [polyOfInts_pMul] at hp
    have h84x : polyOfInts [0, -84, 84] = (84 : ℚ[X]) * X * (X - 1) := by
      simp [polyOfInts, map_ofNat]; ring
    rw [h84x] at hp
    exact hp
  have hcl_base := congrArg (algebraMap ℚ[X] BaseField) (hcleared i j)
  simp only [map_add, map_mul, map_sum] at hcl_base
  apply mul_left_cancel₀ hden_ne
  rw [mul_add]
  have h1 : algebraMap ℚ[X] BaseField bhpsGMDenomPoly * ratFuncDeriv (P i j) =
      algebraMap ℚ[X] BaseField bhpsGMDenomPoly *
        algebraMap ℚ[X] BaseField (Polynomial.derivative (QPoly i j)) := by
    change _ * ratFuncDeriv (algebraMap ℚ[X] BaseField (QPoly i j)) = _
    rw [ratFuncDeriv_algebraMap]
  have h2 : algebraMap ℚ[X] BaseField bhpsGMDenomPoly * (∑ k : Fin 8, B i k * P k j) =
      algebraMap ℚ[X] BaseField (polyOfInts gaugeScaleData) *
        ∑ k : Fin 8, algebraMap ℚ[X] BaseField (AtwPoly i k) *
          algebraMap ℚ[X] BaseField (QPoly k j) := by
    have h84_ne : algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) ≠ 0 := by
      refine RatFunc.algebraMap_ne_zero fun h0 => ?_
      have hev := congrArg (Polynomial.eval 2) h0; norm_num at hev
    rw [hscale_eq, map_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hB i k]
    change (algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1)) *
        algebraMap ℚ[X] BaseField (polyOfInts gaugeScaleData)) *
      ((algebraMap ℚ[X] BaseField (AtwPoly i k) /
          algebraMap ℚ[X] BaseField ((84 : ℚ[X]) * X * (X - 1))) *
        algebraMap ℚ[X] BaseField (QPoly k j)) = _
    field_simp [h84_ne]
  have h3 : algebraMap ℚ[X] BaseField bhpsGMDenomPoly * (∑ k : Fin 8, P i k * bhpsGMMatrix k j) =
      ∑ k : Fin 8, algebraMap ℚ[X] BaseField (QPoly i k) *
        algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix k j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bhpsGMMatrix
    change algebraMap ℚ[X] BaseField bhpsGMDenomPoly *
      (algebraMap ℚ[X] BaseField (QPoly i k) *
        (algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix k j) /
          algebraMap ℚ[X] BaseField bhpsGMDenomPoly)) = _
    field_simp [hden_ne]
  rw [h1, h2, h3, hcl_base]

theorem detQ12537UL_ne_zero : polyOfInts detQ12537ULData ≠ 0 := by
  intro h0; have hev := congrArg (Polynomial.eval 2) h0
  norm_num [detQ12537ULData, polyOfInts] at hev

theorem detQ12537LR_ne_zero : polyOfInts detQ12537LRData ≠ 0 := by
  intro h0; have hev := congrArg (Polynomial.eval 2) h0
  norm_num [detQ12537LRData, polyOfInts] at hev

theorem detQ1525UL_ne_zero : polyOfInts detQ1525ULData ≠ 0 := by
  intro h0; have hev := congrArg (Polynomial.eval 2) h0
  norm_num [detQ1525ULData, polyOfInts] at hev

theorem detQ1525LR_ne_zero : polyOfInts detQ1525LRData ≠ 0 := by
  intro h0; have hev := congrArg (Polynomial.eval 2) h0
  norm_num [detQ1525LRData, polyOfInts] at hev

def bhpsGauge12537Base : Matrix (Fin 8) (Fin 8) BaseField :=
  bhpsGaugeQ12537Poly.map (algebraMap ℚ[X] BaseField)

def bhpsGauge12537Inv : Matrix (Fin 8) (Fin 8) BaseField :=
  let R₁₁ := (upperLeft4 bhpsGauge12537Base)⁻¹
  let R₂₂ := (lowerRight4 bhpsGauge12537Base)⁻¹
  assembleBlockUpper8 R₁₁ (-(R₁₁ * upperRight4 bhpsGauge12537Base * R₂₂)) R₂₂

def bhpsShiftedTarget12537 : Matrix (Fin 8) (Fin 8) BaseField :=
  x7TripleGMMatrix 1 25 37 - ((17 : BaseField) / (4 * tauParam)) • 1

theorem bhps12537GaugePkg :
    bhpsGauge12537Base * bhpsGauge12537Inv = 1 ∧
      bhpsGauge12537Inv * bhpsGauge12537Base = 1 ∧
      (∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → bhpsGauge12537Base i j = 0) ∧
      (∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → bhpsGauge12537Inv i j = 0) ∧
      (∀ i j : Fin 8,
        ratFuncDeriv (bhpsGauge12537Base i j) +
            ∑ k : Fin 8, bhpsShiftedTarget12537 i k * bhpsGauge12537Base k j =
          ∑ k : Fin 8, bhpsGauge12537Base i k * bhpsGMMatrix k j) :=
  mkClearedBlockUpperGauge bhpsGaugeQ12537Data checkLowerLeftZero_Q12537
    bhpsGaugeQ12537Poly atw12537ClearedPoly rfl
    detQ12537ULData detQ12537LRData
    bhpsGaugeQ12537_det_upperLeft4 bhpsGaugeQ12537_det_lowerRight4
    detQ12537UL_ne_zero detQ12537LR_ne_zero
    bhpsGaugeQ12537_cleared_eq bhpsShiftedTarget12537 atw12537_base_eq

def bhpsGauge1525Base : Matrix (Fin 8) (Fin 8) BaseField :=
  bhpsGaugeQ1525Poly.map (algebraMap ℚ[X] BaseField)

def bhpsGauge1525Inv : Matrix (Fin 8) (Fin 8) BaseField :=
  let R₁₁ := (upperLeft4 bhpsGauge1525Base)⁻¹
  let R₂₂ := (lowerRight4 bhpsGauge1525Base)⁻¹
  assembleBlockUpper8 R₁₁ (-(R₁₁ * upperRight4 bhpsGauge1525Base * R₂₂)) R₂₂

def bhpsShiftedTarget1525 : Matrix (Fin 8) (Fin 8) BaseField :=
  x7TripleGMMatrix 1 5 25 -
    ((17 : BaseField) / (4 * tauParam) + (5 : BaseField) / (7 * (tauParam - 1))) • 1

theorem bhps1525GaugePkg :
    bhpsGauge1525Base * bhpsGauge1525Inv = 1 ∧
      bhpsGauge1525Inv * bhpsGauge1525Base = 1 ∧
      (∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → bhpsGauge1525Base i j = 0) ∧
      (∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → bhpsGauge1525Inv i j = 0) ∧
      (∀ i j : Fin 8,
        ratFuncDeriv (bhpsGauge1525Base i j) +
            ∑ k : Fin 8, bhpsShiftedTarget1525 i k * bhpsGauge1525Base k j =
          ∑ k : Fin 8, bhpsGauge1525Base i k * bhpsGMMatrix k j) :=
  mkClearedBlockUpperGauge bhpsGaugeQ1525Data checkLowerLeftZero_Q1525
    bhpsGaugeQ1525Poly atw1525ClearedPoly rfl
    detQ1525ULData detQ1525LRData
    bhpsGaugeQ1525_det_upperLeft4 bhpsGaugeQ1525_det_lowerRight4
    detQ1525UL_ne_zero detQ1525LR_ne_zero
    bhpsGaugeQ1525_cleared_eq bhpsShiftedTarget1525 atw1525_base_eq

/-- Shifted filtered Gauss–Manin isomorphism over `BaseField = ℚ(τ)` for BHPS orbit `(1, 25, 37)`. -/
def bhpsShiftedGaugeIso12537 :
    FilteredConnectionIso
      ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv bhpsGMMatrix, firstHalfSubmodule8 BaseField⟩
      ⟨Fin 8 → BaseField, matrixConnection ratFuncDeriv bhpsShiftedTarget12537,
        firstHalfSubmodule8 BaseField⟩ := by
  have hpkg := bhps12537GaugePkg
  have hiso := pushforwardBlockUpperGaugeIso ratFuncDeriv (RingHom.id BaseField) 1
    (fun f => by simp) bhpsGMMatrix bhpsShiftedTarget12537
    bhpsGauge12537Base bhpsGauge12537Inv hpkg.1 hpkg.2.1 hpkg.2.2.1 hpkg.2.2.2.1 hpkg.2.2.2.2
  have hmapA : (1 : BaseField) • bhpsGMMatrix.map (RingHom.id BaseField) = bhpsGMMatrix := by
    ext i j; simp
  have hmapB : (1 : BaseField) • bhpsShiftedTarget12537.map (RingHom.id BaseField) =
      bhpsShiftedTarget12537 := by
    ext i j; simp
  rw [hmapA, hmapB] at hiso
  exact hiso

/-! ## 4. Triple Kronecker Products of `2 × 2` Gauges & Saller's Quadratic Pullback `τ(t)` -/

/-- Triple Kronecker product `P₁ ⊗ P₂ ⊗ P₃` of `2 × 2` matrices in lexicographic basis `Fin 8`. -/
def kroneckerProd3 {R : Type*} [CommRing R]
    (P₁ P₂ P₃ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 8) (Fin 8) R :=
  fun i j =>
    P₁ ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ *
      P₂ ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ *
      P₃ ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

private theorem fin8_sum_lex {M : Type*} [AddCommMonoid M] (f : Fin 2 → Fin 2 → Fin 2 → M) :
    (∑ k : Fin 8, f ⟨k.val / 4, by omega⟩ ⟨(k.val / 2) % 2, by omega⟩ ⟨k.val % 2, by omega⟩) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f a b c := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  have h0 : (0 : Fin 8).val = 0 := rfl
  have h1 : (1 : Fin 8).val = 1 := rfl
  have h2 : (2 : Fin 8).val = 2 := rfl
  have h3 : (3 : Fin 8).val = 3 := rfl
  have h4 : (4 : Fin 8).val = 4 := rfl
  have h5 : (5 : Fin 8).val = 5 := rfl
  have h6 : (6 : Fin 8).val = 6 := rfl
  have h7 : (7 : Fin 8).val = 7 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  abel

theorem kroneckerProd3_one {R : Type*} [CommRing R] :
    kroneckerProd3 (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
  ext i j
  unfold kroneckerProd3
  simp only [Matrix.one_apply, Fin.ext_iff]
  by_cases hij : i.val = j.val
  · have hi : i = j := Fin.ext hij
    subst hi; simp
  · have hne : i ≠ j := fun h => hij (congrArg Fin.val h)
    have hnot : ¬ (i.val / 4 = j.val / 4 ∧ (i.val / 2) % 2 = (j.val / 2) % 2 ∧
        i.val % 2 = j.val % 2) := by
      have := i.isLt; have := j.isLt; omega
    split_ifs <;> [tauto; simp; simp; simp; simp; simp; simp; simp]

theorem kroneckerProd3_mul {R : Type*} [CommRing R]
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : Matrix (Fin 2) (Fin 2) R) :
    kroneckerProd3 P₁ P₂ P₃ * kroneckerProd3 Q₁ Q₂ Q₃ =
      kroneckerProd3 (P₁ * Q₁) (P₂ * Q₂) (P₃ * Q₃) := by
  ext i j
  change (∑ k : Fin 8,
      (P₁ ⟨i.val / 4, by omega⟩ ⟨k.val / 4, by omega⟩ *
        P₂ ⟨(i.val / 2) % 2, by omega⟩ ⟨(k.val / 2) % 2, by omega⟩ *
        P₃ ⟨i.val % 2, by omega⟩ ⟨k.val % 2, by omega⟩) *
      (Q₁ ⟨k.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ *
        Q₂ ⟨(k.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ *
        Q₃ ⟨k.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩)) = _
  rw [fin8_sum_lex (fun a b c =>
    (P₁ ⟨i.val / 4, by omega⟩ a * P₂ ⟨(i.val / 2) % 2, by omega⟩ b *
      P₃ ⟨i.val % 2, by omega⟩ c) *
    (Q₁ a ⟨j.val / 4, by omega⟩ * Q₂ b ⟨(j.val / 2) % 2, by omega⟩ *
      Q₃ c ⟨j.val % 2, by omega⟩))]
  unfold kroneckerProd3
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem kroneckerProd3_lowerLeft_zero {R : Type*} [CommRing R]
    (P₁ P₂ P₃ : Matrix (Fin 2) (Fin 2) R) (h10 : P₁ 1 0 = 0)
    (i j : Fin 8) (hi : 4 ≤ i.val) (hj : j.val < 4) :
    kroneckerProd3 P₁ P₂ P₃ i j = 0 := by
  unfold kroneckerProd3
  have hi0 : (⟨i.val / 4, by omega⟩ : Fin 2) = 1 := by
    ext; have := i.isLt; change i.val / 4 = 1; omega
  have hj0 : (⟨j.val / 4, by omega⟩ : Fin 2) = 0 := by
    ext; change j.val / 4 = 0; omega
  rw [hi0, hj0, h10, zero_mul, zero_mul]

theorem kroneckerProd3_gauge {R : Type*} [CommRing R] (dR : RingDeriv R)
    (A₁ A₂ A₃ B₁ B₂ B₃ P₁ P₂ P₃ : Matrix (Fin 2) (Fin 2) R)
    (hg₁ : ∀ r s : Fin 2, dR (P₁ r s) + ∑ k : Fin 2, B₁ r k * P₁ k s = ∑ k : Fin 2, P₁ r k * A₁ k s)
    (hg₂ : ∀ r s : Fin 2, dR (P₂ r s) + ∑ k : Fin 2, B₂ r k * P₂ k s = ∑ k : Fin 2, P₂ r k * A₂ k s)
    (hg₃ : ∀ r s : Fin 2, dR (P₃ r s) + ∑ k : Fin 2, B₃ r k * P₃ k s = ∑ k : Fin 2, P₃ r k * A₃ k s)
    (i j : Fin 8) :
    let P := kroneckerProd3 P₁ P₂ P₃
    dR (P i j) + ∑ k : Fin 8, kroneckerSum3 B₁ B₂ B₃ i k * P k j =
      ∑ k : Fin 8, P i k * kroneckerSum3 A₁ A₂ A₃ k j := by
  intro P
  let i₀ : Fin 2 := ⟨i.val / 4, by omega⟩
  let i₁ : Fin 2 := ⟨(i.val / 2) % 2, by omega⟩
  let i₂ : Fin 2 := ⟨i.val % 2, by omega⟩
  let j₀ : Fin 2 := ⟨j.val / 4, by omega⟩
  let j₁ : Fin 2 := ⟨(j.val / 2) % 2, by omega⟩
  let j₂ : Fin 2 := ⟨j.val % 2, by omega⟩
  have hdP : dR (P i j) =
      dR (P₁ i₀ j₀) * P₂ i₁ j₁ * P₃ i₂ j₂ +
        P₁ i₀ j₀ * dR (P₂ i₁ j₁) * P₃ i₂ j₂ +
        P₁ i₀ j₀ * P₂ i₁ j₁ * dR (P₃ i₂ j₂) := by
    change dR (P₁ i₀ j₀ * P₂ i₁ j₁ * P₃ i₂ j₂) = _
    rw [RingDeriv.map_mul, RingDeriv.map_mul]
    ring
  have hlhs_sum : (∑ k : Fin 8, kroneckerSum3 B₁ B₂ B₃ i k * P k j) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        ((if i₁ = b ∧ i₂ = c then B₁ i₀ a else 0) +
         (if i₀ = a ∧ i₂ = c then B₂ i₁ b else 0) +
         (if i₀ = a ∧ i₁ = b then B₃ i₂ c else 0)) *
        (P₁ a j₀ * P₂ b j₁ * P₃ c j₂) := by
    unfold kroneckerSum3 P kroneckerProd3
    exact fin8_sum_lex (fun a b c =>
      ((if i₁ = b ∧ i₂ = c then B₁ i₀ a else 0) +
       (if i₀ = a ∧ i₂ = c then B₂ i₁ b else 0) +
       (if i₀ = a ∧ i₁ = b then B₃ i₂ c else 0)) *
      (P₁ a j₀ * P₂ b j₁ * P₃ c j₂))
  have hrhs_sum : (∑ k : Fin 8, P i k * kroneckerSum3 A₁ A₂ A₃ k j) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        (P₁ i₀ a * P₂ i₁ b * P₃ i₂ c) *
        ((if b = j₁ ∧ c = j₂ then A₁ a j₀ else 0) +
         (if a = j₀ ∧ c = j₂ then A₂ b j₁ else 0) +
         (if a = j₀ ∧ b = j₁ then A₃ c j₂ else 0)) := by
    unfold kroneckerSum3 P kroneckerProd3
    exact fin8_sum_lex (fun a b c =>
      (P₁ i₀ a * P₂ i₁ b * P₃ i₂ c) *
      ((if b = j₁ ∧ c = j₂ then A₁ a j₀ else 0) +
       (if a = j₀ ∧ c = j₂ then A₂ b j₁ else 0) +
       (if a = j₀ ∧ b = j₁ then A₃ c j₂ else 0)))
  rw [hdP, hlhs_sum, hrhs_sum]
  have hcollapseL :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        ((if i₁ = b ∧ i₂ = c then B₁ i₀ a else 0) +
         (if i₀ = a ∧ i₂ = c then B₂ i₁ b else 0) +
         (if i₀ = a ∧ i₁ = b then B₃ i₂ c else 0)) *
        (P₁ a j₀ * P₂ b j₁ * P₃ c j₂)) =
      (∑ a : Fin 2, B₁ i₀ a * P₁ a j₀) * P₂ i₁ j₁ * P₃ i₂ j₂ +
        P₁ i₀ j₀ * (∑ b : Fin 2, B₂ i₁ b * P₂ b j₁) * P₃ i₂ j₂ +
        P₁ i₀ j₀ * P₂ i₁ j₁ * (∑ c : Fin 2, B₃ i₂ c * P₃ c j₂) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single i₂]
          · simp; ring
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ i₂) hm
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ i₁) hm
      · rw [Finset.sum_eq_single i₀]
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single i₂]
          · simp; ring
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ i₂) hm
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
          simp [Ne.symm ha]
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
    · rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by simp; ring
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ i₁) hm
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        simp [Ne.symm ha]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
  have hcollapseR :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        (P₁ i₀ a * P₂ i₁ b * P₃ i₂ c) *
        ((if b = j₁ ∧ c = j₂ then A₁ a j₀ else 0) +
         (if a = j₀ ∧ c = j₂ then A₂ b j₁ else 0) +
         (if a = j₀ ∧ b = j₁ then A₃ c j₂ else 0))) =
      (∑ a : Fin 2, P₁ i₀ a * A₁ a j₀) * P₂ i₁ j₁ * P₃ i₂ j₂ +
        P₁ i₀ j₀ * (∑ b : Fin 2, P₂ i₁ b * A₂ b j₁) * P₃ i₂ j₂ +
        P₁ i₀ j₀ * P₂ i₁ j₁ * (∑ c : Fin 2, P₃ i₂ c * A₃ c j₂) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single j₂]
          · simp; ring
          · intro c _ hc; simp [hc]
          · intro hm; exact absurd (Finset.mem_univ j₂) hm
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [hb]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
      · rw [Finset.sum_eq_single j₀]
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single j₂]
          · simp; ring
          · intro c _ hc; simp [hc]
          · intro hm; exact absurd (Finset.mem_univ j₂) hm
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
          simp [ha]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
    · rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single j₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by simp; ring
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [hb]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        simp [ha]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
  rw [hcollapseL, hcollapseR]
  linear_combination
    (hg₁ i₀ j₀) * P₂ i₁ j₁ * P₃ i₂ j₂ +
    P₁ i₀ j₀ * (hg₂ i₁ j₁) * P₃ i₂ j₂ +
    P₁ i₀ j₀ * P₂ i₁ j₁ * (hg₃ i₂ j₂)

/-- Saller's quadratic pullback parameter `τ(t) = (1 + t)² / (1 - t)² ∈ ℚ(t)` (`t = tauParam`). -/
def tauSaller : BaseField :=
  (1 + tauParam) ^ 2 / (1 - tauParam) ^ 2

theorem one_sub_tauParam_ne_zero : 1 - tauParam ≠ 0 := by
  intro h0; apply tauParam_sub_one_ne_zero; linear_combination -h0

theorem one_add_tauParam_ne_zero : 1 + tauParam ≠ 0 := by
  have h : 1 + tauParam = algebraMap ℚ[X] BaseField (1 + X) := by
    simp [tauParam, RatFunc.algebraMap_X]
  rw [h]
  refine RatFunc.algebraMap_ne_zero fun h0 => ?_
  have hev := congrArg (Polynomial.eval 0) h0
  norm_num at hev

theorem tauSaller_ne_zero : tauSaller ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 one_add_tauParam_ne_zero) (pow_ne_zero 2 one_sub_tauParam_ne_zero)

theorem tauSaller_sub_one_ne_zero : tauSaller - 1 ≠ 0 := by
  unfold tauSaller
  have hden : (1 - tauParam) ^ 2 ≠ 0 := pow_ne_zero 2 one_sub_tauParam_ne_zero
  have heq : (1 + tauParam) ^ 2 / (1 - tauParam) ^ 2 - 1 =
      (4 * tauParam) / (1 - tauParam) ^ 2 := by
    rw [div_sub_one hden]; congr 1; ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero (by norm_num) tauParam_ne_zero) hden

theorem ratFuncDeriv_tauSaller :
    ratFuncDeriv tauSaller = 4 * (1 + tauParam) / (1 - tauParam) ^ 3 := by
  have hp : (1 + tauParam) ^ 2 = algebraMap ℚ[X] BaseField ((1 + X) ^ 2) := by
    simp [tauParam, RatFunc.algebraMap_X]
  have hq : (1 - tauParam) ^ 2 = algebraMap ℚ[X] BaseField ((1 - X) ^ 2) := by
    simp [tauParam, RatFunc.algebraMap_X]
  have hq_ne : ((1 - X : ℚ[X]) ^ 2) ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval 0) h0; norm_num at hev
  unfold tauSaller
  rw [hp, hq, ratFuncDeriv_div _ _ hq_ne]
  unfold ratFuncQuotDeriv
  have hd1 : Polynomial.derivative ((1 + X : ℚ[X]) ^ 2) = 2 * (1 + X) := by
    rw [sq, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_one, Polynomial.derivative_X]
    ring
  have hd2 : Polynomial.derivative ((1 - X : ℚ[X]) ^ 2) = -2 * (1 - X) := by
    rw [sq, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X]
    ring
  rw [hd1, hd2, ← hp, ← hq]
  have hmap1 : algebraMap ℚ[X] BaseField (2 * (1 + X)) = 2 * (1 + tauParam) := by
    rw [map_mul, map_ofNat, map_add, map_one, RatFunc.algebraMap_X]; rfl
  have hmap2 : algebraMap ℚ[X] BaseField (-2 * (1 - X)) = -2 * (1 - tauParam) := by
    rw [map_mul, map_neg, map_ofNat, map_sub, map_one, RatFunc.algebraMap_X]; rfl
  rw [hmap1, hmap2]
  field_simp [one_sub_tauParam_ne_zero]
  ring

def evalSallerHom : ℚ[X] →+* BaseField :=
  Polynomial.eval₂RingHom (algebraMap ℚ BaseField) tauSaller

theorem evalSallerHom_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : evalSallerHom p ≠ 0 := by
  let d := p.natDegree
  let cleared : ℚ[X] := ∑ k ∈ Finset.range (d + 1),
    C (p.coeff k) * (1 + X) ^ (2 * k) * (1 - X) ^ (2 * (d - k))
  have hcl_eval1 : cleared.eval 1 ≠ 0 := by
    dsimp [cleared]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single d]
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
        Nat.sub_self, Nat.mul_zero, pow_zero, mul_one]
      have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      exact mul_ne_zero hlc (pow_ne_zero (2 * d) (by norm_num))
    · intro k hk hkd
      have hlt : k < d := by rw [Finset.mem_range] at hk; omega
      have hpos : 2 * (d - k) ≠ 0 := by omega
      simp [Polynomial.eval_mul, Polynomial.eval_pow, sub_self, zero_pow hpos]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hmem
  have hcl_ne : cleared ≠ 0 := fun h0 => hcl_eval1 (by simp [h0])
  have hcl_base_ne : algebraMap ℚ[X] BaseField cleared ≠ 0 := RatFunc.algebraMap_ne_zero hcl_ne
  have hrel : evalSallerHom p * (1 - tauParam) ^ (2 * d) =
      algebraMap ℚ[X] BaseField cleared := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [map_sum, Finset.sum_mul]
    dsimp [cleared]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := by rw [Finset.mem_range] at hk; omega
    have hsplit_pow : (1 - tauParam) ^ (2 * d) =
        ((1 - tauParam) ^ 2) ^ k * (1 - tauParam) ^ (2 * (d - k)) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    have hev_k : evalSallerHom (C (p.coeff k) * X ^ k) =
        algebraMap ℚ BaseField (p.coeff k) * tauSaller ^ k := by
      simp [evalSallerHom]
    have hmap_k : algebraMap ℚ[X] BaseField
        (C (p.coeff k) * (1 + X) ^ (2 * k) * (1 - X) ^ (2 * (d - k))) =
        algebraMap ℚ BaseField (p.coeff k) * (1 + tauParam) ^ (2 * k) *
          (1 - tauParam) ^ (2 * (d - k)) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_add, map_sub, map_one,
        RatFunc.algebraMap_X]
      have hC_eq : algebraMap ℚ[X] BaseField (C (p.coeff k)) =
          algebraMap ℚ BaseField (p.coeff k) :=
        (IsScalarTower.algebraMap_apply ℚ ℚ[X] BaseField (p.coeff k)).symm
      rw [hC_eq]; rfl
    rw [hev_k, hmap_k, hsplit_pow]
    unfold tauSaller
    rw [div_pow]
    have hden_k : ((1 - tauParam) ^ 2) ^ k ≠ 0 :=
      pow_ne_zero k (pow_ne_zero 2 one_sub_tauParam_ne_zero)
    have hnum_k : ((1 + tauParam) ^ 2) ^ k = (1 + tauParam) ^ (2 * k) :=
      (pow_mul _ 2 k).symm
    calc algebraMap ℚ BaseField (p.coeff k) *
          (((1 + tauParam) ^ 2) ^ k / ((1 - tauParam) ^ 2) ^ k) *
          (((1 - tauParam) ^ 2) ^ k * (1 - tauParam) ^ (2 * (d - k)))
        = algebraMap ℚ BaseField (p.coeff k) *
          ((((1 + tauParam) ^ 2) ^ k / ((1 - tauParam) ^ 2) ^ k) *
            ((1 - tauParam) ^ 2) ^ k) *
          (1 - tauParam) ^ (2 * (d - k)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hden_k, hnum_k]
  intro h0
  apply hcl_base_ne
  rw [← hrel, h0, zero_mul]

/-- The quadratic pullback field endomorphism `ℚ(τ) →+* ℚ(t)` sending `τ ↦ (1 + t)² / (1 - t)²`. -/
def sallerPullbackHom : BaseField →+* BaseField :=
  IsLocalization.lift (M := nonZeroDivisors ℚ[X]) (g := evalSallerHom) (by
    rintro ⟨q, hq⟩
    rw [mem_nonZeroDivisors_iff_ne_zero] at hq
    exact (isUnit_iff_ne_zero).mpr (evalSallerHom_ne_zero hq))

theorem sallerPullbackHom_algebraMap (p : ℚ[X]) :
    sallerPullbackHom (algebraMap ℚ[X] BaseField p) = evalSallerHom p :=
  IsLocalization.lift_eq _ p

@[simp]
theorem sallerPullbackHom_C (c : ℚ) :
    sallerPullbackHom (algebraMap ℚ BaseField c) = algebraMap ℚ BaseField c := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] BaseField c, sallerPullbackHom_algebraMap]
  simp [evalSallerHom]

@[simp]
theorem sallerPullbackHom_tauParam :
    sallerPullbackHom tauParam = tauSaller := by
  rw [tauParam, ← RatFunc.algebraMap_X, sallerPullbackHom_algebraMap]
  simp [evalSallerHom]

theorem sallerPullbackHom_chain (f : BaseField) :
    ratFuncDeriv (sallerPullbackHom f) =
      sallerPullbackHom (ratFuncDeriv f) * ratFuncDeriv tauSaller := by
  have hpoly : ∀ p : ℚ[X],
      ratFuncDeriv (evalSallerHom p) =
        evalSallerHom (Polynomial.derivative p) * ratFuncDeriv tauSaller := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, RingDeriv.map_add, hp₁, hp₂, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : evalSallerHom (C c) = algebraMap ℚ BaseField c := by simp [evalSallerHom]
      have hX : evalSallerHom X = tauSaller := by simp [evalSallerHom]
      have hdC : ratFuncDeriv (algebraMap ℚ BaseField c) = 0 := by
        rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] BaseField c, ratFuncDeriv_algebraMap]
        change algebraMap ℚ[X] BaseField (Polynomial.derivative (C c)) = 0
        rw [Polynomial.derivative_C, map_zero]
      rw [hC, hX, RingDeriv.map_mul, hdC, mul_zero, add_zero,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      cases n with
      | zero => simp
      | succ k =>
        rw [RingDeriv.map_pow, Polynomial.derivative_X_pow]
        simp only [Nat.add_sub_cancel, map_mul, map_pow, map_natCast, hC, hX]
        ring
  have hf_eq : f = algebraMap ℚ[X] BaseField f.num / algebraMap ℚ[X] BaseField f.denom :=
    (RatFunc.num_div_denom f).symm
  have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hden_ev : evalSallerHom f.denom ≠ 0 := evalSallerHom_ne_zero hden_ne
  conv_lhs => rw [hf_eq]
  conv_rhs => rw [hf_eq]
  rw [map_div₀, sallerPullbackHom_algebraMap, sallerPullbackHom_algebraMap,
    ratFuncDeriv_div _ _ hden_ne]
  unfold ratFuncQuotDeriv
  simp only [map_div₀, map_sub, map_mul, map_pow, sallerPullbackHom_algebraMap]
  have hinv_deriv : ratFuncDeriv ((evalSallerHom f.denom)⁻¹) =
      -(evalSallerHom (Polynomial.derivative f.denom) * ratFuncDeriv tauSaller) /
        (evalSallerHom f.denom) ^ 2 := by
    have h1 : ratFuncDeriv (evalSallerHom f.denom * (evalSallerHom f.denom)⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hden_ev, RingDeriv.map_one]
    rw [RingDeriv.map_mul, hpoly f.denom] at h1
    rw [eq_div_iff (pow_ne_zero 2 hden_ev)]
    have hmul : (evalSallerHom f.denom * ratFuncDeriv (evalSallerHom f.denom)⁻¹ +
        (evalSallerHom f.denom)⁻¹ *
          (evalSallerHom (Polynomial.derivative f.denom) * ratFuncDeriv tauSaller)) *
        evalSallerHom f.denom = 0 * evalSallerHom f.denom :=
      congrArg (· * evalSallerHom f.denom) h1
    have hcancel : (evalSallerHom f.denom * ratFuncDeriv (evalSallerHom f.denom)⁻¹ +
        (evalSallerHom f.denom)⁻¹ *
          (evalSallerHom (Polynomial.derivative f.denom) * ratFuncDeriv tauSaller)) *
        evalSallerHom f.denom =
        ratFuncDeriv (evalSallerHom f.denom)⁻¹ * (evalSallerHom f.denom) ^ 2 +
          ((evalSallerHom f.denom)⁻¹ * evalSallerHom f.denom) *
            (evalSallerHom (Polynomial.derivative f.denom) * ratFuncDeriv tauSaller) := by ring
    rw [hcancel, inv_mul_cancel₀ hden_ev, one_mul, zero_mul] at hmul
    linear_combination hmul
  rw [div_eq_mul_inv (evalSallerHom f.num), RingDeriv.map_mul, hpoly f.num, hinv_deriv]
  field_simp [hden_ev]
  ring

end TruthMines.BHPSMumfordGaussManin
end

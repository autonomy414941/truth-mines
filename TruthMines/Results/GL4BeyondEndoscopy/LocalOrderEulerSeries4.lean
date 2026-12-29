-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderEulerNumerator4
public import TruthMines.Core.Analysis.FiniteProductSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Euler-series identity for the conductor polynomial

The actual tuple series is absolutely convergent on the unit disk.
Multiplying by the maximal-order Euler denominator gives precisely
the polynomial constructed using the finite conductor truncation. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "T" => LocalTruncatedTuple4 P v
local notation "f" => localProductInertiaDegree4 P v
local notation "c" => localOrderTailCutoff4 P v
local notation "l" => normalizedLocalOrderColength4 P v

local instance localSeriesNormalizedLatticeFintype4 (hP : P.Monic) :
    Fintype (NormalizedLocalOrderLattice4 P v hP) := by
  let : Finite (NormalizedLocalOrderLattice4 P v hP) := normalizedLocalOrderLattice4_finite P v hP
  exact Fintype.ofFinite _

/-- The actual maximal-order Euler denominator, evaluated at the local
variable. -/
def localOrderEulerDenominator4 (z : ℂ) : ℂ := ∏ w : W, (1-z^(f w))

def localOrderShiftedSeriesTerm4 (hP : P.Monic) (M : NormalizedLocalOrderLattice4 P v hP)
    (z : ℂ) (k : W → ℕ) : ℂ :=
  if localValuationValid4 P v hP M k then z^(l hP M + ∑ w : W, f w*k w) else 0

def localTruncatedFiberSeries4 (hP : P.Monic) (t : T hP) (z : ℂ) (k : W → ℕ) : ℂ :=
  ∏ w : W, localTailCoordinateSeries4 (c hP w) (t w).val (f w) z (k w)

theorem localTruncatedFiberSeries4_summable (hP : P.Monic) (t : T hP)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (localTruncatedFiberSeries4 P v hP t z) := by
  exact (TruthMines.Core.Analysis.hasSum_finitePi W
    (fun w k => localTailCoordinateSeries4 (c hP w) (t w).val (f w) z k)
    (fun w => localTailCoordinateSeries4_summable _ _ _ (localProductInertiaDegree4_pos P v w) z hz)).1.summable

theorem localTruncatedFiberSeries4_tsum_mul (hP : P.Monic) (t : T hP)
    (z : ℂ) (hz : ‖z‖ < 1) :
    localOrderEulerDenominator4 P v z * (∑' k, localTruncatedFiberSeries4 P v hP t z k) =
      z^(∑ w : W, f w*(t w).val) *
        ∏ w : W, (localTruncatedTailFactor4 P v hP w (t w)).eval z := by
  have hs := (TruthMines.Core.Analysis.hasSum_finitePi W
    (fun w k => localTailCoordinateSeries4 (c hP w) (t w).val (f w) z k)
    (fun w => localTailCoordinateSeries4_summable _ _ _ (localProductInertiaDegree4_pos P v w) z hz)).1
  unfold localOrderEulerDenominator4 localTruncatedFiberSeries4
  rw [hs.tsum_eq,←Finset.prod_mul_distrib,←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  rw [localTailCoordinateSeries4_tsum_mul _ _ _ (Nat.le_of_lt_succ (t w).isLt)
    (localProductInertiaDegree4_pos P v w) z hz]
  congr 1
  unfold localTruncatedTailFactor4
  split_ifs <;> simp

theorem localTruncatedFiberSeries4_zero_of_ne (hP : P.Monic)
    (t : T hP) (z : ℂ) (k : W → ℕ)
    (ht : t ≠ truncateLocalTuple4 P v hP k) :
    localTruncatedFiberSeries4 P v hP t z k = 0 := by
  have hex : ∃ w : W, min (k w) (c hP w) ≠ (t w).val := by
    by_contra! h
    apply ht
    funext w
    apply Fin.ext
    exact (h w).symm
  obtain ⟨w,hw⟩ := hex
  unfold localTruncatedFiberSeries4
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  simp [localTailCoordinateSeries4,hw]

theorem localTruncatedFiberSeries4_self (hP : P.Monic) (z : ℂ) (k : W → ℕ) :
    localTruncatedFiberSeries4 P v hP (truncateLocalTuple4 P v hP k) z k =
      z^(∑ w : W, f w*k w) := by
  unfold localTruncatedFiberSeries4 localTailCoordinateSeries4 truncateLocalTuple4
  simp only [ite_true]
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- Decompose the genuine stable-ideal valuation series into the
finitely many rectangular conductor fibers. -/
theorem localOrderShiftedSeriesTerm4_eq_sum (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (z : ℂ) (k : W → ℕ) :
    localOrderShiftedSeriesTerm4 P v hP M z k =
      ∑ t : T hP,
        if localValuationValid4 P v hP M (fun w => (t w).val) then
          z^(l hP M)*localTruncatedFiberSeries4 P v hP t z k else 0 := by
  rw [Finset.sum_eq_single (truncateLocalTuple4 P v hP k)]
  · unfold localOrderShiftedSeriesTerm4
    rw [localTruncatedFiberSeries4_self]
    have hvalid := localOrderTailCutoff4_valid P v hP M k
    change localValuationValid4 P v hP M k ↔
      localValuationValid4 P v hP M (fun w => (truncateLocalTuple4 P v hP k w).val) at hvalid
    rw [←hvalid]
    split_ifs
    · rw [pow_add]
    · rfl
  · intro t _ ht
    rw [localTruncatedFiberSeries4_zero_of_ne P v hP t z k ht]
    simp
  · exact fun h => False.elim (h (Finset.mem_univ _))

/-- For each normalized lattice class the entire genuine valuation
series is summable, and its numerator after multiplication by the
maximal-order denominator is the finite conductor polynomial row. -/
theorem localOrderShiftedSeries4_row (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (localOrderShiftedSeriesTerm4 P v hP M z) ∧
      localOrderEulerDenominator4 P v z *
          (∑' k, localOrderShiftedSeriesTerm4 P v hP M z k) =
        ∑ t : T hP,
          Polynomial.eval z
            (if localValuationValid4 P v hP M (fun w => (t w).val) then
              X^(localTruncatedTupleWeight4 P v hP M t) *
                ∏ w : W, localTruncatedTailFactor4 P v hP w (t w)
            else 0) := by
  let g (t : T hP) (k : W → ℕ) :=
    if localValuationValid4 P v hP M (fun w => (t w).val) then
      z^(l hP M)*localTruncatedFiberSeries4 P v hP t z k else 0
  have hg (t : T hP) : Summable (g t) := by
    unfold g
    split_ifs
    · exact (localTruncatedFiberSeries4_summable P v hP t z hz).mul_left _
    · exact summable_zero
  have hseq : localOrderShiftedSeriesTerm4 P v hP M z =
      fun k => ∑ t : T hP, g t k := funext (localOrderShiftedSeriesTerm4_eq_sum P v hP M z)
  rw [hseq]
  refine ⟨summable_sum (s := Finset.univ) (fun t _ => hg t),?_⟩
  rw [Summable.tsum_finsetSum (fun t _ => hg t),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [g]
  split_ifs
  · rw [tsum_mul_left,←mul_assoc,mul_comm (localOrderEulerDenominator4 P v z),mul_assoc,
      localTruncatedFiberSeries4_tsum_mul P v hP t z hz,←mul_assoc,←pow_add]
    simp [localTruncatedTupleWeight4,Polynomial.eval_mul,Polynomial.eval_prod]
  · simp


/-- Summation over every genuine normalized lattice and valuation tuple
gives exactly the shifted Euler polynomial after multiplication by the
normalization's denominator. -/
theorem localOrderShiftedSeries4 (hP : P.Monic) (z : ℂ) (hz : ‖z‖ < 1) :
    let g := fun m : NormalizedLocalOrderLattice4 P v hP × (W → ℕ) =>
      localOrderShiftedSeriesTerm4 P v hP m.1 z m.2
    Summable g ∧ localOrderEulerDenominator4 P v z * (∑' m, g m) =
      (localOrderShiftedEulerNumerator4 P v hP).eval z := by
  let g := fun m : NormalizedLocalOrderLattice4 P v hP × (W → ℕ) =>
    localOrderShiftedSeriesTerm4 P v hP m.1 z m.2
  have hrow (M : NormalizedLocalOrderLattice4 P v hP) := localOrderShiftedSeries4_row P v hP M z hz
  have hnorm : Summable (fun m => ‖g m‖) :=
    (summable_prod_of_nonneg (fun m => norm_nonneg (g m))).mpr
      ⟨fun M => (hrow M).1.norm,Summable.of_finite⟩
  have hs := hnorm.of_norm
  refine ⟨hs,?_⟩
  rw [hs.tsum_prod,tsum_fintype,Finset.mul_sum]
  unfold localOrderShiftedEulerNumerator4
  simp only [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro M _
  exact (hrow M).2

local notation "R" => AdjoinRoot (monogenicLocalIntegralPoly4 P v)
local notation "q" => v.asIdeal.absNorm

/-- The genuine local ideal generating function is indexed by all
finite-index ideals of the actual integral polynomial quotient. -/
def localOrderIdealSeriesTerm4 (z : ℂ) (I : {I : Ideal R // Finite (R ⧸ I)}) : ℂ :=
  z^(Nat.log q (Nat.card (R ⧸ I.val)))

/-- The actual local ideal series, with the true ideal-index exponent.
This establishes absolute convergence and its analytic expression by
the finite conductor numerator and actual maximal-order Euler factor.
The variable is nonzero on the Dirichlet-series half-plane. -/
theorem localOrderIdealSeries4 (hP : P.Monic) (z : ℂ) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    Summable (localOrderIdealSeriesTerm4 P v z) ∧
      localOrderEulerDenominator4 P v z * (∑' I, localOrderIdealSeriesTerm4 P v z I) =
        (localOrderEulerNumerator4 P v hP).eval z := by
  let δ := monogenicLocalOrderColength4 P v hP
  let V := NormalizedLocalOrderLattice4 P v hP × (W → ℕ)
  let S : Set V := {m | localValuationValid4 P v hP m.1 m.2}
  let g : V → ℂ := fun m => localOrderShiftedSeriesTerm4 P v hP m.1 z m.2
  let E := localOrderIdealValuationEquiv4 P v hP
  have hs := localOrderShiftedSeries4 P v hP z hz
  have hsub : Summable (fun m : S => g m.val) := hs.1.subtype S
  have hterm (m : S) :
      z^δ * localOrderIdealSeriesTerm4 P v z (E.symm m) = g m.val := by
    let M := m.val.1
    let k := m.val.2
    have hi := localOrderIdealValuation_card4 P v hP M k m.property
    have hq := rationalLocalAbsNorm_prime4 v
    change z^δ * z^(Nat.log q
      (Nat.card (R ⧸ localOrderIdealOfLattice4 P v hP (valuationMultiplyNormalized4 P v hP M k)))) =
      localOrderShiftedSeriesTerm4 P v hP M z k
    rw [hi.2,Nat.log_pow hq.one_lt,←pow_add]
    have hle := hi.1
    change δ ≤ l hP M + ∑ w : W, f w*k w at hle
    rw [Nat.add_sub_of_le hle]
    unfold localOrderShiftedSeriesTerm4
    have hm : localValuationValid4 P v hP M k := m.property
    rw [ite_eq_left hm]
  have hsc : Summable (fun I => z^δ * localOrderIdealSeriesTerm4 P v z I) :=
    (hsub.comp_injective E.injective).congr (fun I => by
      have hh := hterm (E I)
      rw [E.symm_apply_apply] at hh
      exact hh.symm)
  have hδ : z^δ ≠ 0 := pow_ne_zero _ hz₀
  have hu : Summable (localOrderIdealSeriesTerm4 P v z) := by
    have h := hsc.mul_left (z^δ)⁻¹
    simpa only [←mul_assoc,inv_mul_cancel₀ hδ,one_mul] using h
  refine ⟨hu,?_⟩
  have hsumSub : (∑' m : S, g m.val) = ∑' m : V, g m := by
    rw [tsum_subtype]
    apply tsum_congr
    intro m
    by_cases hm : m ∈ S
    · exact Set.indicator_of_mem hm _
    · rw [Set.indicator_of_notMem hm]
      change 0 = localOrderShiftedSeriesTerm4 P v hP m.1 z m.2
      exact (ite_eq_right hm).symm
  have hsum : (∑' I, z^δ * localOrderIdealSeriesTerm4 P v z I) = ∑' m : V, g m := by
    calc
      _ = ∑' m : S, z^δ * localOrderIdealSeriesTerm4 P v z (E.symm m) :=
        E.symm.tsum_eq (fun I => z^δ * localOrderIdealSeriesTerm4 P v z I) |>.symm
      _ = ∑' m : S, g m.val := tsum_congr hterm
      _ = _ := hsumSub
  have hres := hs.2
  change localOrderEulerDenominator4 P v z * (∑' m : V, g m) =
      (localOrderShiftedEulerNumerator4 P v hP).eval z at hres
  rw [←hsum,tsum_mul_left,localOrderShiftedEulerNumerator4_eq,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at hres
  apply mul_left_cancel₀ hδ
  rwa [←mul_assoc,mul_comm (z^δ),mul_assoc]

end Local

end TruthMines.Results.GL4BeyondEndoscopy

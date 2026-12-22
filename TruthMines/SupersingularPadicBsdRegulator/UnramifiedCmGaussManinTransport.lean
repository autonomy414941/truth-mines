module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TruthMines.Core.Algebra.PowerSeries.LinearSystem
public import TruthMines.Core.NumberTheory.Arith.Local.PadicResidue
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityChart
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
public import TruthMines.SprungChromaticConjectures.EllipticCurveAndHasse

/-!
# Unramified CM Lifts and Convergent `p`-adic Gauss–Manin Transport for All Odd Supersingular Primes

Proves the unconditional characteristic-`3` supersingular reduction and unramified CM lift theorem
together with the full-Weierstrass algebraic Gauss–Manin horizontal transport convergence theorem
across **all odd primes `p ≥ 3`** (`0 sorry`):

1. **Characteristic-`3` Hasse-Trace Identity and Explicit Algebraic Unramified CM Lift**:
   * `zmod3_trace_eq_b2`: for every Weierstrass curve `W₀ : WeierstrassCurve (ZMod 3)`,
     `((4 - (Nat.card W₀.toAffine.Point : ℤ) : ℤ) : ZMod 3) = W₀.b₂`.
   * `char3_supersingular_minimal_b2_and_b4`: for every `W : WeierstrassCurve ℚ` with
     `HasGoodSupersingularReductionAt W 3`, its `ℤ_[3]`-minimal model `W_min` satisfies
     `‖W_min.b₂‖ ≤ (3 : ℝ)⁻¹` and `‖W_min.b₄‖ = 1` (covering both `a₃(W) = 0` and `a₃(W) = ±3`).
   * `exists_char3_explicit_cm_lift_mod_three`: constructs an explicit algebraic Weierstrass curve
     `W₀ : WeierstrassCurve (cpAlg 3)` obtained from `E_std : Y² = X³ - X` (`CM` by `ℤ[i]`) via an
     explicit `3`-adically integral unit `VariableChange (cpAlg 3)` (using an `8`-th root of unity
     in `𝔽₉` and an Artin–Schreier root of `r³ - r = u⁻⁶ B₆` in `𝔽_{3⁶}`) such that
     `‖(W₀.Δ : ℂ_[3])‖ = 1` and all five Weierstrass coefficients of `W₀` match `W_min` modulo `3`.
2. **Full-Weierstrass Gauss–Manin Connection and Convergent `SL₂(ℂ_[p])` Transport (`p ≥ 3`)**:
   * `gaussManinMatrix`: explicit `2 × 2` traceless connection matrix `M(X)` in basis
     `(ω_u, η_u = x ω_u)` along the `p`-adically integral linear pencil `W₀ + X • δW` with unit
     denominator `2 Δ(X)` for every odd prime `p ≥ 3`.
   * `formalHorizontalMatrix`: unique formal power series matrix `L(X)` solving `L(0) = 1` and
     `L'(X) = M(X) L(X)` (via `TruthMines.Core.Algebra.PowerSeries.LinearSystem.solve`) with
     Liouville determinant `L(X).det = 1` and factorial bound `‖n! * coeff n (L i j)‖ ≤ 1`.
   * `summable_formalHorizontalMatrix_at_prime`, `norm_transportMatrixAtPrime_sub_one_le`, and
     `norm_transported_cm_eta_coeff_eq_one`: proves via Legendre's factorial valuation theorem
     `(p - 1) v_p(n!) ≤ n` that for **every odd prime `p ≥ 3`** (`p = 3` and `p ≥ 5`), the horizontal
     transport series `B_p = ∑_{n=0}^∞ L_n p^n` converges in `ℂ_[p]`, satisfies
     `‖(B_p - 1) i j‖ ≤ (p : ℝ)⁻¹ < 1`, has `B_p.det ≠ 0`, and transports any integral CM
     anti-holomorphic slope `c_CM` (`‖c_CM‖ ≤ 1`) to a differential `ν_CM = a_CM ω + b_CM η` whose
     `η`-component `b_CM = B_p 1 0 * c_CM + B_p 1 1` is automatically a `p`-adic unit (`‖b_CM‖ = 1`).
-/

@[expose] public section

noncomputable section

open Matrix Polynomial PowerSeries WeierstrassCurve Filter
open scoped BigOperators Topology Classical

namespace TruthMines.SupersingularPadicBsdRegulator

open TruthMines.SprungChromaticConjectures
  (apTrace HasGoodReductionAt HasGoodSupersingularReductionAt)
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction (NormIntegral)
open TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms (cpAlg)
/-! ## Section 1: Characteristic-`3` Hasse-Trace Law and Explicit Algebraic Unramified CM Lift -/

section Char3SupersingularLift

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Over `𝔽₃ = ZMod 3`, the fiber count `#{y ∈ 𝔽₃ | y² + a y - b = 0}` modulo `3` equals
`1 + b + a²`. -/
private lemma zmod3_quad_fiber_card (a b : ZMod 3) :
    (((Finset.univ.filter fun y : ZMod 3 => y ^ 2 + a * y - b = 0).card : ℕ) : ZMod 3) =
      1 + b + a ^ 2 := by
  revert a b
  decide

/-- Auxiliary ring identities in `ZMod 3`: `∑ x : ZMod 3, x ^ 3 = 0`, `∑ x : ZMod 3, x = 0`,
and `∑ x : ZMod 3, x ^ 2 = -1`. -/
private lemma zmod3_power_sums :
    (∑ _x : ZMod 3, (1 : ZMod 3)) = 0 ∧
    (∑ x : ZMod 3, x) = 0 ∧
    (∑ x : ZMod 3, x ^ 2) = -1 ∧
    (∑ x : ZMod 3, x ^ 3) = 0 := by
  decide

private lemma zmod3_ne_zero_eq_one_or_neg_one (c : ZMod 3) (hc : c ≠ 0) :
    c = 1 ∨ c = -1 := by
  revert c hc
  decide

private lemma zmod3_neg_one_ne_one : (-1 : ZMod 3) ≠ 1 := by
  decide

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by
  decide

/-- **Characteristic-`3` Hasse-Trace Identity**:
For every elliptic Weierstrass curve `W₀ : WeierstrassCurve (ZMod 3)` (`[W₀.IsElliptic]`),
`((4 - (Nat.card W₀.toAffine.Point : ℤ) : ℤ) : ZMod 3) = W₀.b₂`. -/
theorem zmod3_trace_eq_b2 (W₀ : WeierstrassCurve (ZMod 3)) [W₀.IsElliptic] :
    (((4 - (Nat.card W₀.toAffine.Point : ℤ)) : ℤ) : ZMod 3) = W₀.b₂ := by
  have hcard :
      Nat.card W₀.toAffine.Point =
        1 + ∑ x : ZMod 3, (Finset.univ.filter fun y : ZMod 3 => W₀.toAffine.Equation x y).card := by
    rw [Nat.card_congr W₀.toAffine.pointEquiv]
    change Nat.card (Option {xy : ZMod 3 × ZMod 3 // W₀.toAffine.Equation xy.1 xy.2}) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm _ 1]
    congr 1
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Fintype.sum_prod_type fun xy => if W₀.toAffine.Equation xy.1 xy.2 then 1 else 0
  have heq_iff : ∀ x y : ZMod 3,
      W₀.toAffine.Equation x y ↔
        y ^ 2 + (W₀.a₁ * x + W₀.a₃) * y - (x ^ 3 + W₀.a₂ * x ^ 2 + W₀.a₄ * x + W₀.a₆) = 0 := by
    intro x y
    rw [W₀.toAffine.equation_iff]
    constructor <;> intro h <;> linear_combination h
  have hcast :
      ((Nat.card W₀.toAffine.Point : ℕ) : ZMod 3) = 1 - W₀.b₂ := by
    rw [hcard]
    push_cast
    have hfib :
        (∑ x : ZMod 3,
          (((Finset.univ.filter fun y : ZMod 3 => W₀.toAffine.Equation x y).card : ℕ) : ZMod 3)) =
        ∑ x : ZMod 3,
          (1 + (x ^ 3 + W₀.a₂ * x ^ 2 + W₀.a₄ * x + W₀.a₆) + (W₀.a₁ * x + W₀.a₃) ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hset :
          (Finset.univ.filter fun y : ZMod 3 => W₀.toAffine.Equation x y) =
            Finset.univ.filter fun y : ZMod 3 =>
              y ^ 2 + (W₀.a₁ * x + W₀.a₃) * y -
                (x ^ 3 + W₀.a₂ * x ^ 2 + W₀.a₄ * x + W₀.a₆) = 0 := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact heq_iff x y
      rw [hset, zmod3_quad_fiber_card]
    rw [hfib]
    obtain ⟨hs0, hs1, hs2, hs3⟩ := zmod3_power_sums
    have hexp :
        (∑ x : ZMod 3,
          (1 + (x ^ 3 + W₀.a₂ * x ^ 2 + W₀.a₄ * x + W₀.a₆) + (W₀.a₁ * x + W₀.a₃) ^ 2)) =
        (1 + W₀.a₆ + W₀.a₃ ^ 2) * (∑ _x : ZMod 3, (1 : ZMod 3)) +
          (W₀.a₄ + 2 * W₀.a₁ * W₀.a₃) * (∑ x : ZMod 3, x) +
          (W₀.a₁ ^ 2 + W₀.a₂) * (∑ x : ZMod 3, x ^ 2) +
          (∑ x : ZMod 3, x ^ 3) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, hs0, hs1, hs2, hs3]
    have h4 : (4 : ZMod 3) = 1 := by decide
    rw [WeierstrassCurve.b₂, h4]
    ring
  push_cast
  rw [hcast]
  have h4 : (4 : ZMod 3) = 1 := by decide
  rw [h4]
  ring

/-- In `ZMod 3`, every Weierstrass curve with `W₀.b₂ = 0` and `W₀.Δ ≠ 0` satisfies `W₀.b₄ ≠ 0`
(in fact `W₀.b₄ = 1 ∨ W₀.b₄ = -1`). -/
theorem zmod3_b4_ne_zero_of_b2_eq_zero (W₀ : WeierstrassCurve (ZMod 3))
    (hb2 : W₀.b₂ = 0) (hΔ : W₀.Δ ≠ 0) :
    W₀.b₄ ≠ 0 ∧ (W₀.b₄ = 1 ∨ W₀.b₄ = -1) := by
  have hΔ_eq : W₀.Δ = W₀.b₄ ^ 3 := by
    have h8 : (-8 : ZMod 3) = 1 := by decide
    have h27 : (27 : ZMod 3) = 0 := by decide
    have h9 : (9 : ZMod 3) = 0 := by decide
    calc W₀.Δ = -W₀.b₂ ^ 2 * W₀.b₈ + (-8 : ZMod 3) * W₀.b₄ ^ 3 -
            (27 : ZMod 3) * W₀.b₆ ^ 2 + (9 : ZMod 3) * W₀.b₂ * W₀.b₄ * W₀.b₆ := by
            simp only [WeierstrassCurve.Δ]; ring
      _ = W₀.b₄ ^ 3 := by rw [hb2, h8, h27, h9]; ring
  have hb4_ne : W₀.b₄ ≠ 0 := by
    intro h0
    apply hΔ
    rw [hΔ_eq, h0, zero_pow (by decide)]
  have hpm : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ c = -1 := by decide
  exact ⟨hb4_ne, hpm W₀.b₄ hb4_ne⟩

/-- Helper: for any `x : ℤ_[p]`, `PadicInt.toZMod x = 0` implies `‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹`,
and `PadicInt.toZMod x ≠ 0` implies `‖(x : ℚ_[p])‖ = 1`. -/
lemma padicInt_norm_of_toZMod {p : ℕ} [hp : Fact p.Prime] (x : ℤ_[p]) :
    (PadicInt.toZMod x = 0 → ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹) ∧
    (PadicInt.toZMod x ≠ 0 → ‖(x : ℚ_[p])‖ = 1) := by
  constructor
  · intro hx0
    have hmem : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact hx0
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨y, rfl⟩
    rw [PadicInt.coe_mul, norm_mul, PadicInt.coe_natCast, Padic.norm_p]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one y)
  · intro hne
    have hnot : x ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact hne
    have hunit : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp hnot
    rcases hunit with ⟨u, rfl⟩
    have h1 : ‖((u : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ‖(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have hmul : ‖((u : ℤ_[p]) : ℚ_[p])‖ * ‖(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])‖ = 1 := by
      rw [← norm_mul, ← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one, norm_one]
    nlinarith [norm_nonneg ((u : ℤ_[p]) : ℚ_[p])]

/-- **Characteristic-`3` Good Supersingular Minimal-Model Invariant Theorem**:
If `W : WeierstrassCurve ℚ` has good supersingular reduction at `p = 3` (covering both `a₃(W) = 0`
and the exceptional traces `a₃(W) = ±3`), then its `ℤ_[3]`-minimal model
`W_p := (W.baseChange ℚ_[3]).minimal ℤ_[3]` satisfies `‖W_p.b₂‖ ≤ (3 : ℝ)⁻¹` and `‖W_p.b₄‖ = 1`. -/
theorem char3_supersingular_minimal_b2_and_b4 (W : WeierstrassCurve ℚ)
    [Fact (Nat.Prime 3)] (hss : HasGoodSupersingularReductionAt W 3) :
    let W_p := (W.baseChange ℚ_[3]).minimal ℤ_[3]
    ‖W_p.b₂‖ ≤ (3 : ℝ)⁻¹ ∧ ‖W_p.b₄‖ = 1 := by
  let W_p := (W.baseChange ℚ_[3]).minimal ℤ_[3]
  have hgood : W_p.HasGoodReduction ℤ_[3] := hss.1
  let W_int : WeierstrassCurve ℤ_[3] := W_p.integralModel ℤ_[3]
  let W_red : WeierstrassCurve (IsLocalRing.ResidueField ℤ_[3]) := W_p.reduction ℤ_[3]
  have hred_ell : W_red.IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := ℤ_[3])).mp hgood
  let φ : IsLocalRing.ResidueField ℤ_[3] ≃+* ZMod 3 := PadicInt.residueField
  let W₃ : WeierstrassCurve (ZMod 3) := W_red.map (φ : IsLocalRing.ResidueField ℤ_[3] →+* ZMod 3)
  have : W_red.IsElliptic := hred_ell
  have hW₃_Δ_ne : W₃.Δ ≠ 0 := by
    have hΔ_map : W₃.Δ = φ W_red.Δ := by simp [W₃]
    rw [hΔ_map]
    intro h0
    have hred_ne : W_red.Δ ≠ 0 := W_red.isUnit_Δ.ne_zero
    exact hred_ne (φ.injective (h0.trans (map_zero φ).symm))
  have : W₃.IsElliptic := ⟨IsUnit.mk0 W₃.Δ hW₃_Δ_ne⟩
  have hW₃_eq : W₃ = W_int.map PadicInt.toZMod := by
    dsimp [W₃, W_red, W_int, WeierstrassCurve.reduction, φ]
    rw [WeierstrassCurve.map_map]
    congr 1
  -- Point counts of `W_red` and `W₃` coincide via the ring equivalence `φ`
  have hcard_eq : Nat.card W_red.toAffine.Point = Nat.card W₃.toAffine.Point := by
    have heq_pt : W_red.toAffine.Point ≃ W₃.toAffine.Point := by
      refine (W_red.toAffine.pointEquiv).trans
        ((Equiv.optionCongr ?_).trans W₃.toAffine.pointEquiv.symm)
      exact
        { toFun := fun ⟨xy, hxy⟩ =>
            ⟨(φ xy.1, φ xy.2), by
              rw [W₃.toAffine.equation_iff]
              have h := congrArg φ ((W_red.toAffine.equation_iff xy.1 xy.2).mp hxy)
              simp only [W₃, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
                RingHom.coe_coe, map_add, map_mul, map_pow] at h ⊢
              exact h⟩
          invFun := fun ⟨xy, hxy⟩ =>
            ⟨(φ.symm xy.1, φ.symm xy.2), by
              rw [W_red.toAffine.equation_iff]
              have h := congrArg φ.symm ((W₃.toAffine.equation_iff xy.1 xy.2).mp hxy)
              simp only [W₃, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
                RingHom.coe_coe, map_add, map_mul, map_pow,
                RingEquiv.symm_apply_apply] at h ⊢
              exact h⟩
          left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
          right_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp }
    exact Nat.card_congr heq_pt
  have hap_mod3 : ((apTrace W 3 : ℤ) : ZMod 3) = 0 := by
    rcases hss.2 with ⟨k, hk⟩
    rw [hk]
    push_cast
    have h3z : (3 : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
    rw [h3z, zero_mul]
  have hb2_zero : W₃.b₂ = 0 := by
    have htr := zmod3_trace_eq_b2 W₃
    have hap_def : apTrace W 3 = 4 - (Nat.card W₃.toAffine.Point : ℤ) := by
      dsimp [apTrace]
      rw [hcard_eq]
    rw [← hap_def, hap_mod3] at htr
    exact htr.symm
  obtain ⟨hb4_ne, _⟩ := zmod3_b4_ne_zero_of_b2_eq_zero W₃ hb2_zero hW₃_Δ_ne
  -- Relate `W_p.b₂` and `W_p.b₄` to `(W_int.b₂ : ℚ_[3])` and `(W_int.b₄ : ℚ_[3])`
  have hW_base : W_int.map (algebraMap ℤ_[3] ℚ_[3]) = W_p :=
    WeierstrassCurve.baseChange_integralModel_eq ℤ_[3] W_p
  have hb2_coe : ((W_int.b₂ : ℤ_[3]) : ℚ_[3]) = W_p.b₂ := by
    rw [← hW_base]; simp
  have hb4_coe : ((W_int.b₄ : ℤ_[3]) : ℚ_[3]) = W_p.b₄ := by
    rw [← hW_base]; simp
  have htoZMod_b2 : PadicInt.toZMod W_int.b₂ = 0 := by
    have : W₃.b₂ = PadicInt.toZMod W_int.b₂ := by rw [hW₃_eq]; simp
    exact this ▸ hb2_zero
  have htoZMod_b4 : PadicInt.toZMod W_int.b₄ ≠ 0 := by
    have : W₃.b₄ = PadicInt.toZMod W_int.b₄ := by rw [hW₃_eq]; simp
    exact this ▸ hb4_ne
  exact ⟨hb2_coe ▸ (padicInt_norm_of_toZMod W_int.b₂).1 htoZMod_b2,
    hb4_coe ▸ (padicInt_norm_of_toZMod W_int.b₄).2 htoZMod_b4⟩

/-- Canonical `ℤ[i]`-CM Weierstrass curve `E_std : Y² = X³ - X` over any commutative ring `R`. -/
def stdCmCurve (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -1
  a₆ := 0

@[simp] lemma stdCmCurve_b₂ (R : Type*) [CommRing R] : (stdCmCurve R).b₂ = 0 := by
  simp [stdCmCurve, WeierstrassCurve.b₂]

@[simp] lemma stdCmCurve_b₄ (R : Type*) [CommRing R] : (stdCmCurve R).b₄ = -2 := by
  simp [stdCmCurve, WeierstrassCurve.b₄]

@[simp] lemma stdCmCurve_b₆ (R : Type*) [CommRing R] : (stdCmCurve R).b₆ = 0 := by
  simp [stdCmCurve, WeierstrassCurve.b₆]

@[simp] lemma stdCmCurve_Δ (R : Type*) [CommRing R] : (stdCmCurve R).Δ = 64 := by
  simp [stdCmCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Ultrametric root bound: in any ultrametric normed field `K`, every root `x : K` of a monic
polynomial `x ^ d = g` with `d ≥ 1` and `‖g‖ ≤ max 1 ‖x‖` (in particular `x ^ 3 = x + c` with
`‖c‖ ≤ 1` or `x ^ 4 = ±1`) satisfies `‖x‖ ≤ 1`. -/
lemma norm_le_one_of_cube_eq_add {K : Type*} [NormedField K] [IsUltrametricDist K]
    {r c : K} (hc : ‖c‖ ≤ 1) (hr : r ^ 3 = r + c) : ‖r‖ ≤ 1 := by
  by_contra! hgt
  have hr_pos : 0 < ‖r‖ := zero_lt_one.trans hgt
  have h1 : ‖r + c‖ ≤ ‖r‖ :=
    (IsUltrametricDist.norm_add_le_max r c).trans (max_le le_rfl (hc.trans hgt.le))
  have h2 : ‖r‖ ^ 3 ≤ ‖r‖ := by
    rw [← norm_pow, hr]; exact h1
  have hsq : 1 < ‖r‖ ^ 2 := by nlinarith
  nlinarith

/-- Every `4`-th root of `±1` in a normed field `K` is a unit of norm `1`. -/
lemma norm_eq_one_of_pow_four_eq_pm_one {K : Type*} [NormedField K] {u : K}
    (hu : u ^ 4 = 1 ∨ u ^ 4 = -1) : u ≠ 0 ∧ ‖u‖ = 1 := by
  have hu4 : ‖u‖ ^ 4 = 1 := by
    rw [← norm_pow]
    rcases hu with h1 | hm1
    · rw [h1, norm_one]
    · rw [hm1, norm_neg, norm_one]
  have hne : u ≠ 0 := by
    rintro rfl; simp at hu4
  refine ⟨hne, ?_⟩
  have hnn : 0 ≤ ‖u‖ := norm_nonneg u
  by_contra hne1
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have : ‖u‖ ^ 4 < 1 := pow_lt_one₀ hnn hlt (by decide)
    linarith
  · have h1 : (1 : ℝ) ^ 4 < ‖u‖ ^ 4 := pow_lt_pow_left₀ hgt zero_le_one (by decide)
    linarith

/-- **Explicit Algebraic Characteristic-`3` Unramified CM Lift Matching `W_min` Modulo `3`**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` with `HasGoodSupersingularReductionAt W 3`,
there exist an explicit algebraic Weierstrass curve `W₀ : WeierstrassCurve (cpAlg 3)` and an
explicit variable change `C : VariableChange (cpAlg 3)` with `W₀ = C • stdCmCurve (cpAlg 3)` such
that:
1. `‖(C.u.val : ℂ_[3])‖ = 1`, `‖(C.r : ℂ_[3])‖ ≤ 1`, `‖(C.s : ℂ_[3])‖ ≤ 1`, `‖(C.t : ℂ_[3])‖ ≤ 1`;
2. `W₀_c := W₀.map (algebraMap (cpAlg 3) ℂ_[3])` satisfies `NormIntegral W₀_c` and `‖W₀_c.Δ‖ = 1`;
3. every Weierstrass coefficient of `W₀_c` is congruent modulo `3` to the `ℤ_[3]`-minimal model
   `W_p := (W.baseChange ℚ_[3]).minimal ℤ_[3]`:
   `‖(W_p.aᵢ : ℂ_[3]) - W₀_c.aᵢ‖ ≤ (3 : ℝ)⁻¹` for `i ∈ {1, 2, 3, 4, 6}`. -/
theorem exists_char3_explicit_cm_lift_mod_three (W : WeierstrassCurve ℚ)
    [Fact (Nat.Prime 3)] (hss : HasGoodSupersingularReductionAt W 3) :
    let W_p := (W.baseChange ℚ_[3]).minimal ℤ_[3]
    ∃ (C : VariableChange (cpAlg 3)),
      let W₀ : WeierstrassCurve (cpAlg 3) := C • stdCmCurve (cpAlg 3)
      let W₀_c : WeierstrassCurve ℂ_[3] := W₀.map (algebraMap (cpAlg 3) ℂ_[3])
      ‖algebraMap (cpAlg 3) ℂ_[3] C.u.val‖ = 1 ∧
      ‖(C.r : ℂ_[3])‖ ≤ 1 ∧
      ‖(C.s : ℂ_[3])‖ ≤ 1 ∧
      ‖(C.t : ℂ_[3])‖ ≤ 1 ∧
      NormIntegral W₀_c ∧
      ‖W₀_c.Δ‖ = 1 ∧
      ‖(W_p.a₁ : ℂ_[3]) - W₀_c.a₁‖ ≤ (3 : ℝ)⁻¹ ∧
      ‖(W_p.a₂ : ℂ_[3]) - W₀_c.a₂‖ ≤ (3 : ℝ)⁻¹ ∧
      ‖(W_p.a₃ : ℂ_[3]) - W₀_c.a₃‖ ≤ (3 : ℝ)⁻¹ ∧
      ‖(W_p.a₄ : ℂ_[3]) - W₀_c.a₄‖ ≤ (3 : ℝ)⁻¹ ∧
      ‖(W_p.a₆ : ℂ_[3]) - W₀_c.a₆‖ ≤ (3 : ℝ)⁻¹ := by
  let W_p := (W.baseChange ℚ_[3]).minimal ℤ_[3]
  have _ : W_p.HasGoodReduction ℤ_[3] := hss.1
  obtain ⟨hb2_le, hb4_eq⟩ := char3_supersingular_minimal_b2_and_b4 W hss
  let W_int : WeierstrassCurve ℤ_[3] := W_p.integralModel ℤ_[3]
  have hW_base : W_int.map (algebraMap ℤ_[3] ℚ_[3]) = W_p :=
    WeierstrassCurve.baseChange_integralModel_eq ℤ_[3] W_p
  -- Representative integers `A₁, A₃, B₆ ∈ {0, 1, 2}` and sign `ε ∈ {1, -1}` matching `W_int` mod 3
  let A₁ : ℕ := (PadicInt.toZMod W_int.a₁).val
  let A₃ : ℕ := (PadicInt.toZMod W_int.a₃).val
  let B₆ : ℕ := (PadicInt.toZMod W_int.b₆).val
  let ε : ℤ := if PadicInt.toZMod W_int.b₄ = 1 then 1 else -1
  have htoZMod_nat : ∀ x : ℤ_[3], PadicInt.toZMod (x - ((PadicInt.toZMod x).val : ℤ_[3])) = 0 := by
    intro x
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hb4_zmod_pm : PadicInt.toZMod W_int.b₄ = 1 ∨ PadicInt.toZMod W_int.b₄ = -1 := by
    have hne : PadicInt.toZMod W_int.b₄ ≠ 0 := by
      intro h0
      have hle := (padicInt_norm_of_toZMod W_int.b₄).1 h0
      have hcoe : ((W_int.b₄ : ℤ_[3]) : ℚ_[3]) = W_p.b₄ := by
        rw [← hW_base]; simp
      rw [hcoe, hb4_eq] at hle
      norm_num at hle
    exact zmod3_ne_zero_eq_one_or_neg_one _ hne
  have htoZMod_b4_ε : PadicInt.toZMod (W_int.b₄ - (ε : ℤ_[3])) = 0 := by
    dsimp [ε]
    rcases hb4_zmod_pm with h1 | hm1
    · simp [h1]
    · simp [hm1, zmod3_neg_one_ne_one]
  -- Extract root `u : cpAlg 3` of `X^4 - ε = 0` inside algebraically closed `cpAlg 3`
  have : IsAlgClosed (cpAlg 3) := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨u_val, hu_root⟩ :=
    IsAlgClosed.exists_root (Polynomial.X ^ 4 - Polynomial.C (ε : cpAlg 3)) (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp))
  have hu4 : u_val ^ 4 = (ε : cpAlg 3) := by
    have h : (Polynomial.X ^ 4 - Polynomial.C (ε : cpAlg 3)).eval u_val = 0 := hu_root
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    exact sub_eq_zero.mp h
  have hu4_pm : (u_val : ℂ_[3]) ^ 4 = 1 ∨ (u_val : ℂ_[3]) ^ 4 = -1 := by
    have h := congrArg (algebraMap (cpAlg 3) ℂ_[3]) hu4
    rw [map_pow] at h
    dsimp [ε] at h
    split_ifs at h with hcond
    · left; simpa using h
    · right; simpa using h
  obtain ⟨hu_ne_c, hu_norm⟩ := norm_eq_one_of_pow_four_eq_pm_one hu4_pm
  have hu_ne : u_val ≠ 0 := fun h0 => hu_ne_c (by simp [h0])
  let u_unit : (cpAlg 3)ˣ := Units.mk0 u_val hu_ne
  -- Extract Artin-Schreier root `r_val : cpAlg 3` of `X^3 - X - u_val⁻¹ ^ 6 * B₆ = 0`
  obtain ⟨r_val, hr_root⟩ :=
    IsAlgClosed.exists_root
      (Polynomial.X ^ 3 - Polynomial.X - Polynomial.C ((u_val⁻¹) ^ 6 * (B₆ : cpAlg 3))) (by
        have hrew :
            (Polynomial.X ^ 3 - Polynomial.X - Polynomial.C ((u_val⁻¹) ^ 6 * (B₆ : cpAlg 3))) =
              Polynomial.X ^ 3 +
                (-Polynomial.X + -Polynomial.C ((u_val⁻¹) ^ 6 * (B₆ : cpAlg 3))) := by ring
        rw [hrew, Polynomial.degree_add_eq_left_of_degree_lt]
        · simp
        · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · simp
          · exact lt_of_le_of_lt (Polynomial.degree_neg _).le
              (lt_of_le_of_lt Polynomial.degree_C_le (by simp)))
  have hr_eq : r_val ^ 3 - r_val = (u_val⁻¹) ^ 6 * (B₆ : cpAlg 3) := by
    have h : (Polynomial.X ^ 3 - Polynomial.X -
        Polynomial.C ((u_val⁻¹) ^ 6 * (B₆ : cpAlg 3))).eval r_val = 0 := hr_root
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    exact sub_eq_zero.mp h
  have hr_norm : ‖(r_val : ℂ_[3])‖ ≤ 1 := by
    apply norm_le_one_of_cube_eq_add (c := (((u_val⁻¹) ^ 6 * (B₆ : cpAlg 3) : cpAlg 3) : ℂ_[3]))
    · push_cast
      rw [norm_mul, norm_pow, norm_inv, hu_norm, inv_one, one_pow, one_mul]
      exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] B₆
    · have h := congrArg (algebraMap (cpAlg 3) ℂ_[3]) (eq_add_of_sub_eq hr_eq)
      simpa [add_comm] using h
  -- Assemble `C : VariableChange (cpAlg 3)` with `C.u = u_unit⁻¹`
  let s_val : cpAlg 3 := -(u_val⁻¹ * (A₁ : cpAlg 3))
  let t_val : cpAlg 3 := -(u_val⁻¹ ^ 3 * (A₃ : cpAlg 3))
  let C : VariableChange (cpAlg 3) := ⟨u_unit⁻¹, r_val, s_val, t_val⟩
  refine ⟨C, ?_⟩
  dsimp only
  have hCu_norm : ‖algebraMap (cpAlg 3) ℂ_[3] C.u.val‖ = 1 := by
    have hval : C.u.val = u_val⁻¹ := by simp [C, u_unit]
    rw [hval, map_inv₀, norm_inv]
    exact inv_eq_one.mpr hu_norm
  have hCs_norm : ‖(C.s : ℂ_[3])‖ ≤ 1 := by
    change ‖(s_val : ℂ_[3])‖ ≤ 1
    dsimp [s_val]
    rw [norm_neg, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] A₁
  have hCt_norm : ‖(C.t : ℂ_[3])‖ ≤ 1 := by
    change ‖(t_val : ℂ_[3])‖ ≤ 1
    dsimp [t_val]
    rw [norm_neg, norm_mul, norm_pow, norm_inv, hu_norm, inv_one, one_pow, one_mul]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] A₃
  let W₀ : WeierstrassCurve (cpAlg 3) := C • stdCmCurve (cpAlg 3)
  let W₀_c : WeierstrassCurve ℂ_[3] := W₀.map (algebraMap (cpAlg 3) ℂ_[3])
  -- Compute `W₀.a₁, W₀.a₂, W₀.a₃, W₀.b₂, W₀.b₄, W₀.b₆, W₀.Δ` explicitly
  have hCu_inv : (C.u⁻¹ : (cpAlg 3)ˣ).val = u_val := by simp [C, u_unit]
  have hW₀_a₁ : W₀.a₁ = -2 * (A₁ : cpAlg 3) := by
    dsimp [W₀]; rw [WeierstrassCurve.variableChange_a₁, hCu_inv]
    dsimp [stdCmCurve, C, s_val]
    field_simp [hu_ne]; ring
  have hW₀_a₃ : W₀.a₃ = -2 * (A₃ : cpAlg 3) := by
    dsimp [W₀]; rw [WeierstrassCurve.variableChange_a₃, hCu_inv]
    dsimp [stdCmCurve, C, t_val]
    field_simp [hu_ne]; ring
  have hW₀_b₂ : W₀.b₂ = 12 * u_val ^ 2 * r_val := by
    dsimp [W₀]; rw [WeierstrassCurve.variableChange_b₂, hCu_inv, stdCmCurve_b₂]
    dsimp [C]; ring
  have hW₀_b₄ : W₀.b₄ = (ε : cpAlg 3) * (-2 + 6 * r_val ^ 2) := by
    dsimp [W₀]; rw [WeierstrassCurve.variableChange_b₄, hCu_inv, hu4, stdCmCurve_b₂, stdCmCurve_b₄]
    dsimp [C]; ring
  have hW₀_b₆ : W₀.b₆ = 4 * (B₆ : cpAlg 3) := by
    dsimp [W₀]; rw [WeierstrassCurve.variableChange_b₆, hCu_inv, stdCmCurve_b₂, stdCmCurve_b₄,
      stdCmCurve_b₆]
    dsimp [C]
    have hmul : u_val ^ 6 * (r_val ^ 3 - r_val) = (B₆ : cpAlg 3) := by
      rw [hr_eq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, one_mul]
    linear_combination 4 * hmul
  have h2_unit : ‖(2 : ℂ_[3])‖ = 1 := by
    have hqp : ‖(2 : ℚ_[3])‖ = 1 :=
      (padicInt_norm_of_toZMod (2 : ℤ_[3])).2 (by
        rw [map_ofNat]; exact zmod3_two_ne_zero)
    rw [← map_ofNat (algebraMap ℚ_[3] ℂ_[3]) 2]
    exact (PadicComplex.norm_extends' 3 (2 : ℚ_[3])).trans hqp
  have hW₀_Δ_norm : ‖W₀_c.Δ‖ = 1 := by
    have hΔ_eq : W₀.Δ = u_val ^ 12 * 64 := by
      dsimp [W₀]; rw [WeierstrassCurve.variableChange_Δ, hCu_inv, stdCmCurve_Δ]
    have hΔ_c : W₀_c.Δ = algebraMap (cpAlg 3) ℂ_[3] W₀.Δ :=
      WeierstrassCurve.map_Δ W₀ (algebraMap (cpAlg 3) ℂ_[3])
    rw [hΔ_c, hΔ_eq, map_mul, map_pow, map_ofNat, norm_mul, norm_pow]
    have hu_c : algebraMap (cpAlg 3) ℂ_[3] u_val = (u_val : ℂ_[3]) := rfl
    rw [hu_c, hu_norm, one_pow, one_mul]
    have h64 : (64 : ℂ_[3]) = (2 : ℂ_[3]) ^ 6 := by norm_num
    rw [h64, norm_pow, h2_unit, one_pow]
  -- Congruence bounds `‖(W_p.aᵢ : ℂ_[3]) - W₀_c.aᵢ‖ ≤ 3⁻¹`
  have h3_norm : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    rw [← map_ofNat (algebraMap ℚ_[3] ℂ_[3]) 3]
    exact (PadicComplex.norm_extends' 3 (3 : ℚ_[3])).trans Padic.norm_p
  have h4_unit : ‖(4 : ℂ_[3])‖ = 1 := by
    have h4 : (4 : ℂ_[3]) = 2 ^ 2 := by norm_num
    rw [h4, norm_pow, h2_unit, one_pow]
  have hnorm_add_le : ∀ {x y : ℂ_[3]} {R : ℝ}, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x + y‖ ≤ R :=
    fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  have hnorm_sub_le : ∀ {x y : ℂ_[3]} {R : ℝ}, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ ≤ R :=
    fun hx hy => by rw [sub_eq_add_neg]; exact hnorm_add_le hx ((norm_neg _).trans_le hy)
  have hq3 : ∀ x : ℚ_[3], (x : ℂ_[3]) = algebraMap ℚ_[3] ℂ_[3] x := fun _ => rfl
  have hc3 : ∀ x : cpAlg 3, (x : ℂ_[3]) = algebraMap (cpAlg 3) ℂ_[3] x := fun _ => rfl
  have ha₁_diff : ‖(W_p.a₁ : ℂ_[3]) - W₀_c.a₁‖ ≤ (3 : ℝ)⁻¹ := by
    have hint : (W_p.a₁ : ℂ_[3]) = (((W_int.a₁ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    have hW₀c_a₁ : W₀_c.a₁ = -2 * (A₁ : ℂ_[3]) := by
      change algebraMap (cpAlg 3) ℂ_[3] W₀.a₁ = _
      rw [hW₀_a₁]; simp only [map_mul, map_neg, map_ofNat, map_natCast]
    rw [hint, hW₀c_a₁]
    have hsplit :
        (((W_int.a₁ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) - (-2 * (A₁ : ℂ_[3])) =
          ((((W_int.a₁ - (A₁ : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) : ℂ_[3])) + 3 * (A₁ : ℂ_[3]) := by
      rw [hq3 ((W_int.a₁ : ℤ_[3]) : ℚ_[3]), hq3 ((W_int.a₁ - (A₁ : ℤ_[3]) : ℤ_[3]) : ℚ_[3])]
      simp only [PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast]; ring
    rw [hsplit]
    refine hnorm_add_le ?_ ?_
    · rw [PadicComplex.norm_extends' 3]
      exact (padicInt_norm_of_toZMod _).1 (htoZMod_nat W_int.a₁)
    · rw [norm_mul, h3_norm]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℂ_[3] A₁)
  have ha₃_diff : ‖(W_p.a₃ : ℂ_[3]) - W₀_c.a₃‖ ≤ (3 : ℝ)⁻¹ := by
    have hint : (W_p.a₃ : ℂ_[3]) = (((W_int.a₃ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    have hW₀c_a₃ : W₀_c.a₃ = -2 * (A₃ : ℂ_[3]) := by
      change algebraMap (cpAlg 3) ℂ_[3] W₀.a₃ = _
      rw [hW₀_a₃]; simp only [map_mul, map_neg, map_ofNat, map_natCast]
    rw [hint, hW₀c_a₃]
    have hsplit :
        (((W_int.a₃ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) - (-2 * (A₃ : ℂ_[3])) =
          ((((W_int.a₃ - (A₃ : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) : ℂ_[3])) + 3 * (A₃ : ℂ_[3]) := by
      rw [hq3 ((W_int.a₃ : ℤ_[3]) : ℚ_[3]), hq3 ((W_int.a₃ - (A₃ : ℤ_[3]) : ℤ_[3]) : ℚ_[3])]
      simp only [PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast]; ring
    rw [hsplit]
    refine hnorm_add_le ?_ ?_
    · rw [PadicComplex.norm_extends' 3]
      exact (padicInt_norm_of_toZMod _).1 (htoZMod_nat W_int.a₃)
    · rw [norm_mul, h3_norm]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℂ_[3] A₃)
  have hb₂_diff : ‖(W_p.b₂ : ℂ_[3]) - W₀_c.b₂‖ ≤ (3 : ℝ)⁻¹ := by
    refine hnorm_sub_le ?_ ?_
    · rwa [PadicComplex.norm_extends' 3]
    · have hc : W₀_c.b₂ = 3 * (4 * (u_val : ℂ_[3]) ^ 2 * (r_val : ℂ_[3])) := by
        have hb₂_alg : W₀.b₂ = 3 * (4 * u_val ^ 2 * r_val) := by rw [hW₀_b₂]; ring
        have hmap : W₀_c.b₂ = algebraMap (cpAlg 3) ℂ_[3] W₀.b₂ :=
          WeierstrassCurve.map_b₂ W₀ (algebraMap (cpAlg 3) ℂ_[3])
        rw [hmap, hb₂_alg]
        simp only [map_mul, map_ofNat, map_pow, hc3]
      rw [hc, norm_mul, h3_norm]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [norm_mul, norm_mul, h4_unit, norm_pow, hu_norm, one_pow, one_mul, one_mul]
      exact hr_norm
  have hb₄_diff : ‖(W_p.b₄ : ℂ_[3]) - W₀_c.b₄‖ ≤ (3 : ℝ)⁻¹ := by
    have hint : (W_p.b₄ : ℂ_[3]) = (((W_int.b₄ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    have hW₀c_b₄ : W₀_c.b₄ = (ε : ℂ_[3]) + 3 * ((ε : ℂ_[3]) * (-1 + 2 * (r_val : ℂ_[3]) ^ 2)) := by
      have hb₄_alg : W₀.b₄ = (ε : cpAlg 3) + 3 * ((ε : cpAlg 3) * (-1 + 2 * r_val ^ 2)) := by
        rw [hW₀_b₄]; ring
      have hmap : W₀_c.b₄ = algebraMap (cpAlg 3) ℂ_[3] W₀.b₄ :=
        WeierstrassCurve.map_b₄ W₀ (algebraMap (cpAlg 3) ℂ_[3])
      rw [hmap, hb₄_alg]
      simp only [map_add, map_mul, map_intCast, map_neg, map_one, map_ofNat, map_pow, hc3]
    rw [hint, hW₀c_b₄]
    have hsplit :
        (((W_int.b₄ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) -
            ((ε : ℂ_[3]) + 3 * ((ε : ℂ_[3]) * (-1 + 2 * (r_val : ℂ_[3]) ^ 2))) =
          ((((W_int.b₄ - (ε : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) : ℂ_[3])) -
            3 * ((ε : ℂ_[3]) * (-1 + 2 * (r_val : ℂ_[3]) ^ 2)) := by
      rw [hq3 ((W_int.b₄ : ℤ_[3]) : ℚ_[3]), hq3 ((W_int.b₄ - (ε : ℤ_[3]) : ℤ_[3]) : ℚ_[3])]
      simp only [PadicInt.coe_sub, PadicInt.coe_intCast, map_sub, map_intCast]; ring
    rw [hsplit]
    refine hnorm_sub_le ?_ ?_
    · rw [PadicComplex.norm_extends' 3]
      exact (padicInt_norm_of_toZMod _).1 htoZMod_b4_ε
    · rw [norm_mul, h3_norm]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [norm_mul]
      have hε_le : ‖(ε : ℂ_[3])‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one ℂ_[3] ε
      refine (mul_le_of_le_one_left (norm_nonneg _) hε_le).trans ?_
      refine hnorm_add_le (by rw [norm_neg, norm_one]) ?_
      rw [norm_mul, h2_unit, one_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hr_norm
  have hb₆_diff : ‖(W_p.b₆ : ℂ_[3]) - W₀_c.b₆‖ ≤ (3 : ℝ)⁻¹ := by
    have hint : (W_p.b₆ : ℂ_[3]) = (((W_int.b₆ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    have hW₀c_b₆ : W₀_c.b₆ = (B₆ : ℂ_[3]) + 3 * (B₆ : ℂ_[3]) := by
      have hb₆_alg : W₀.b₆ = (B₆ : cpAlg 3) + 3 * (B₆ : cpAlg 3) := by rw [hW₀_b₆]; ring
      have hmap : W₀_c.b₆ = algebraMap (cpAlg 3) ℂ_[3] W₀.b₆ :=
        WeierstrassCurve.map_b₆ W₀ (algebraMap (cpAlg 3) ℂ_[3])
      rw [hmap, hb₆_alg]
      simp only [map_add, map_mul, map_ofNat, map_natCast]
    rw [hint, hW₀c_b₆]
    have hsplit :
        (((W_int.b₆ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) - ((B₆ : ℂ_[3]) + 3 * (B₆ : ℂ_[3])) =
          ((((W_int.b₆ - (B₆ : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) : ℂ_[3])) - 3 * (B₆ : ℂ_[3]) := by
      rw [hq3 ((W_int.b₆ : ℤ_[3]) : ℚ_[3]), hq3 ((W_int.b₆ - (B₆ : ℤ_[3]) : ℤ_[3]) : ℚ_[3])]
      simp only [PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast]; ring
    rw [hsplit]
    refine hnorm_sub_le ?_ ?_
    · rw [PadicComplex.norm_extends' 3]
      exact (padicInt_norm_of_toZMod _).1 (htoZMod_nat W_int.b₆)
    · rw [norm_mul, h3_norm]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℂ_[3] B₆)
  -- Recover `a₂, a₄, a₆` congruence mod `3` from `(b₂, a₁)`, `(b₄, a₁, a₃)`, `(b₆, a₃)` since `2, 4` are 3-adic units
  have hWp_int : ∀ z : ℤ_[3], ‖(((z : ℤ_[3]) : ℚ_[3]) : ℂ_[3])‖ ≤ 1 := fun z => by
    rw [PadicComplex.norm_extends' 3]; exact PadicInt.norm_le_one z
  have hWp_a₁_le : ‖(W_p.a₁ : ℂ_[3])‖ ≤ 1 := by
    have : (W_p.a₁ : ℂ_[3]) = (((W_int.a₁ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    rw [this]; exact hWp_int _
  have hWp_a₂_le : ‖(W_p.a₂ : ℂ_[3])‖ ≤ 1 := by
    have : (W_p.a₂ : ℂ_[3]) = (((W_int.a₂ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    rw [this]; exact hWp_int _
  have hWp_a₃_le : ‖(W_p.a₃ : ℂ_[3])‖ ≤ 1 := by
    have : (W_p.a₃ : ℂ_[3]) = (((W_int.a₃ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    rw [this]; exact hWp_int _
  have hWp_a₄_le : ‖(W_p.a₄ : ℂ_[3])‖ ≤ 1 := by
    have : (W_p.a₄ : ℂ_[3]) = (((W_int.a₄ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    rw [this]; exact hWp_int _
  have hWp_a₆_le : ‖(W_p.a₆ : ℂ_[3])‖ ≤ 1 := by
    have : (W_p.a₆ : ℂ_[3]) = (((W_int.a₆ : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
      rw [← hW_base]; simp
    rw [this]; exact hWp_int _
  have hW₀c_a₁_le : ‖W₀_c.a₁‖ ≤ 1 := by
    have : W₀_c.a₁ = (W_p.a₁ : ℂ_[3]) - ((W_p.a₁ : ℂ_[3]) - W₀_c.a₁) := by ring
    rw [this]; exact hnorm_sub_le hWp_a₁_le (ha₁_diff.trans (by norm_num))
  have hW₀c_a₃_le : ‖W₀_c.a₃‖ ≤ 1 := by
    have : W₀_c.a₃ = (W_p.a₃ : ℂ_[3]) - ((W_p.a₃ : ℂ_[3]) - W₀_c.a₃) := by ring
    rw [this]; exact hnorm_sub_le hWp_a₃_le (ha₃_diff.trans (by norm_num))
  have ha₂_diff : ‖(W_p.a₂ : ℂ_[3]) - W₀_c.a₂‖ ≤ (3 : ℝ)⁻¹ := by
    have hid : 4 * ((W_p.a₂ : ℂ_[3]) - W₀_c.a₂) =
        ((W_p.b₂ : ℂ_[3]) - W₀_c.b₂) - ((W_p.a₁ : ℂ_[3]) + W₀_c.a₁) * ((W_p.a₁ : ℂ_[3]) - W₀_c.a₁) := by
      rw [hq3 W_p.b₂, hq3 W_p.a₂, hq3 W_p.a₁]
      simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]; ring
    have h4mul : ‖4 * ((W_p.a₂ : ℂ_[3]) - W₀_c.a₂)‖ ≤ (3 : ℝ)⁻¹ := by
      rw [hid]
      refine hnorm_sub_le hb₂_diff ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hnorm_add_le hWp_a₁_le hW₀c_a₁_le) |>.trans
        ha₁_diff
    rwa [norm_mul, h4_unit, one_mul] at h4mul
  have ha₄_diff : ‖(W_p.a₄ : ℂ_[3]) - W₀_c.a₄‖ ≤ (3 : ℝ)⁻¹ := by
    have hid : 2 * ((W_p.a₄ : ℂ_[3]) - W₀_c.a₄) =
        ((W_p.b₄ : ℂ_[3]) - W₀_c.b₄) - (W_p.a₁ : ℂ_[3]) * ((W_p.a₃ : ℂ_[3]) - W₀_c.a₃) -
          W₀_c.a₃ * ((W_p.a₁ : ℂ_[3]) - W₀_c.a₁) := by
      rw [hq3 W_p.b₄, hq3 W_p.a₄, hq3 W_p.a₁, hq3 W_p.a₃]
      simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]; ring
    have h2mul : ‖2 * ((W_p.a₄ : ℂ_[3]) - W₀_c.a₄)‖ ≤ (3 : ℝ)⁻¹ := by
      rw [hid]
      refine hnorm_sub_le (hnorm_sub_le hb₄_diff ?_) ?_
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hWp_a₁_le).trans ha₃_diff
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hW₀c_a₃_le).trans ha₁_diff
    rwa [norm_mul, h2_unit, one_mul] at h2mul
  have ha₆_diff : ‖(W_p.a₆ : ℂ_[3]) - W₀_c.a₆‖ ≤ (3 : ℝ)⁻¹ := by
    have hid : 4 * ((W_p.a₆ : ℂ_[3]) - W₀_c.a₆) =
        ((W_p.b₆ : ℂ_[3]) - W₀_c.b₆) - ((W_p.a₃ : ℂ_[3]) + W₀_c.a₃) * ((W_p.a₃ : ℂ_[3]) - W₀_c.a₃) := by
      rw [hq3 W_p.b₆, hq3 W_p.a₆, hq3 W_p.a₃]
      simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]; ring
    have h4mul : ‖4 * ((W_p.a₆ : ℂ_[3]) - W₀_c.a₆)‖ ≤ (3 : ℝ)⁻¹ := by
      rw [hid]
      refine hnorm_sub_le hb₆_diff ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hnorm_add_le hWp_a₃_le hW₀c_a₃_le) |>.trans
        ha₃_diff
    rwa [norm_mul, h4_unit, one_mul] at h4mul
  have hW₀c_int : NormIntegral W₀_c :=
    { norm_a₁ := hW₀c_a₁_le
      norm_a₂ := by
        have : W₀_c.a₂ = (W_p.a₂ : ℂ_[3]) - ((W_p.a₂ : ℂ_[3]) - W₀_c.a₂) := by ring
        rw [this]; exact hnorm_sub_le hWp_a₂_le (ha₂_diff.trans (by norm_num))
      norm_a₃ := hW₀c_a₃_le
      norm_a₄ := by
        have : W₀_c.a₄ = (W_p.a₄ : ℂ_[3]) - ((W_p.a₄ : ℂ_[3]) - W₀_c.a₄) := by ring
        rw [this]; exact hnorm_sub_le hWp_a₄_le (ha₄_diff.trans (by norm_num))
      norm_a₆ := by
        have : W₀_c.a₆ = (W_p.a₆ : ℂ_[3]) - ((W_p.a₆ : ℂ_[3]) - W₀_c.a₆) := by ring
        rw [this]; exact hnorm_sub_le hWp_a₆_le (ha₆_diff.trans (by norm_num)) }
  exact ⟨hCu_norm, hr_norm, hCs_norm, hCt_norm, hW₀c_int, hW₀_Δ_norm,
    ha₁_diff, ha₂_diff, ha₃_diff, ha₄_diff, ha₆_diff⟩

end Char3SupersingularLift
/-! ## Section 2: Full-Weierstrass Gauss–Manin Connection and Convergent `SL₂(ℂ_[p])` Transport -/

section GaussManinConvergence

/-- Linear Weierstrass pencil `W₀ + X • δW` over `K⟦X⟧` connecting `W₀` at `X = 0` to
`W₀ + p • δW` at `X = p`. -/
def weierstrassPencil {K : Type*} [CommRing K] (W₀ δW : WeierstrassCurve K) :
    WeierstrassCurve K⟦X⟧ where
  a₁ := PowerSeries.C W₀.a₁ + PowerSeries.C δW.a₁ * PowerSeries.X
  a₂ := PowerSeries.C W₀.a₂ + PowerSeries.C δW.a₂ * PowerSeries.X
  a₃ := PowerSeries.C W₀.a₃ + PowerSeries.C δW.a₃ * PowerSeries.X
  a₄ := PowerSeries.C W₀.a₄ + PowerSeries.C δW.a₄ * PowerSeries.X
  a₆ := PowerSeries.C W₀.a₆ + PowerSeries.C δW.a₆ * PowerSeries.X

@[simp] lemma constantCoeff_weierstrassPencil_Δ {K : Type*} [CommRing K]
    (W₀ δW : WeierstrassCurve K) :
    PowerSeries.constantCoeff (weierstrassPencil W₀ δW).Δ = W₀.Δ := by
  have hmap : (weierstrassPencil W₀ δW).map PowerSeries.constantCoeff = W₀ := by
    ext <;> simp [weierstrassPencil]
  have hΔ : PowerSeries.constantCoeff (weierstrassPencil W₀ δW).Δ =
      ((weierstrassPencil W₀ δW).map PowerSeries.constantCoeff).Δ := by
    simp
  rw [hΔ, hmap]

/-- Numerator `(2 Δ(X)) • M(X)` of the `2 × 2` Katz–Oda / Picard–Fuchs Gauss–Manin connection matrix
in the raw integral Weierstrass de Rham basis `(ω_u, η_u = x ω_u)` (`ω_u = dx / (2y + a₁ x + a₃)`),
satisfying `(2 Δ) m₀₀ + (2 Δ) m₁₁ = 0`. Note that columns act on coordinates `c₀ ω_u + c₁ η_u` via
`L'(u) = M(u) L(u)`: column `0` represents `∇_{∂/∂u}(ω_u)` and column `1` represents
`∇_{∂/∂u}(η_u)`. -/
def gaussManinNumerator {R : Type*} [CommRing R] (W_u : WeierstrassCurve R)
    (da₁ da₂ da₃ da₄ da₆ : R) : Matrix (Fin 2) (Fin 2) R :=
  let b₂ := W_u.b₂
  let b₄ := W_u.b₄
  let b₆ := W_u.b₆
  let b₈ := W_u.b₈
  let eb₂ := W_u.a₁ * da₁ + 2 * da₂
  let db₄ := 2 * da₄ + W_u.a₁ * da₃ + da₁ * W_u.a₃
  let eb₆ := W_u.a₃ * da₃ + 2 * da₆
  let n₀₀ := 2 * b₂ * b₈ * eb₂ - b₂ * b₄ * eb₆ - 3 * b₂ * b₆ * db₄ +
    4 * b₄ ^ 2 * db₄ - 3 * b₄ * b₆ * eb₂ + 18 * b₆ * eb₆
  let n₁₀ := -b₂ ^ 2 * eb₆ + b₂ * b₄ * db₄ + 3 * b₂ * b₆ * eb₂ -
    4 * b₄ ^ 2 * eb₂ + 24 * b₄ * eb₆ - 18 * b₆ * db₄
  let n₀₁ := 2 * b₂ * b₈ * db₄ - 2 * b₂ * b₄ * b₆ * eb₂ - 3 * b₂ * b₆ * eb₆ +
    2 * b₄ ^ 3 * eb₂ + 4 * b₄ ^ 2 * eb₆ - 3 * b₄ * b₆ * db₄ + 9 * b₆ ^ 2 * eb₂
  !![n₀₀, n₀₁; n₁₀, -n₀₀]

/-- Exact algebraic Picard–Fuchs reduction identity in `R` certifying column `0` and column `1`
of `gaussManinNumerator`: on `Y² = P(x) = 4 x³ + b₂ x² + 2 b₄ x + b₆`, differentiating `ω = dx / Y`
and `η = x dx / Y` yields `-(1/2) (∂P/∂u) / P(x) ω` and `-(1/2) x (∂P/∂u) / P(x) ω`, whose
cohomology classes modulo exact forms `d(L_k(x) / Y) = ((L_k'(x) P(x) - (1/2) L_k(x) P'(x)) / P(x)) ω`
equal `(n₀₀ ω + n₁₀ η) / (2 Δ)` and `(n₀₁ ω - n₀₀ η) / (2 Δ)` over every commutative ring `R`. -/
theorem gaussManinNumerator_exact_reduction {R : Type*} [CommRing R]
    (W_u : WeierstrassCurve R) (da₁ da₂ da₃ da₄ da₆ x : R) :
    let b₂ := W_u.b₂
    let b₄ := W_u.b₄
    let b₆ := W_u.b₆
    let P := 4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆
    let half_Px := 6 * x ^ 2 + b₂ * x + b₄
    let eb₂ := W_u.a₁ * da₁ + 2 * da₂
    let db₄ := 2 * da₄ + W_u.a₁ * da₃ + da₁ * W_u.a₃
    let eb₆ := W_u.a₃ * da₃ + 2 * da₆
    let half_dP := eb₂ * x ^ 2 + db₄ * x + eb₆
    let N := gaussManinNumerator W_u da₁ da₂ da₃ da₄ da₆
    let Q₀ := 4 * b₂ ^ 2 * eb₆ - 4 * b₂ * b₄ * db₄ - 12 * b₂ * b₆ * eb₂ +
      16 * b₄ ^ 2 * eb₂ - 96 * b₄ * eb₆ + 72 * b₆ * db₄
    let R₀ := b₂ ^ 3 * eb₆ - b₂ ^ 2 * b₄ * db₄ - b₂ ^ 2 * b₆ * eb₂ +
      2 * b₂ * b₄ ^ 2 * eb₂ - 28 * b₂ * b₄ * eb₆ + 6 * b₂ * b₆ * db₄ +
      16 * b₄ ^ 2 * db₄ - 12 * b₄ * b₆ * eb₂ + 72 * b₆ * eb₆
    let S₀ := b₂ ^ 2 * b₄ * eb₆ - b₂ ^ 2 * b₆ * db₄ + b₂ * b₄ * b₆ * eb₂ +
      6 * b₂ * b₆ * eb₆ - 32 * b₄ ^ 2 * eb₆ + 24 * b₄ * b₆ * db₄ - 18 * b₆ ^ 2 * eb₂
    let Q₁ := 2 * b₂ ^ 2 * b₆ * eb₂ - 2 * b₂ * b₄ ^ 2 * eb₂ - 4 * b₂ * b₄ * eb₆ -
      12 * b₂ * b₆ * db₄ + 16 * b₄ ^ 2 * db₄ - 12 * b₄ * b₆ * eb₂ + 72 * b₆ * eb₆
    let R₁ := -b₂ ^ 2 * b₄ * eb₆ - b₂ ^ 2 * b₆ * db₄ + 2 * b₂ * b₄ ^ 2 * db₄ +
      7 * b₂ * b₄ * b₆ * eb₂ + 6 * b₂ * b₆ * eb₆ - 8 * b₄ ^ 3 * eb₂ +
      16 * b₄ ^ 2 * eb₆ - 12 * b₄ * b₆ * db₄ - 18 * b₆ ^ 2 * eb₂
    let S₁ := -b₂ ^ 2 * b₆ * eb₆ + b₂ * b₄ * b₆ * db₄ + 3 * b₂ * b₆ ^ 2 * eb₂ -
      4 * b₄ ^ 2 * b₆ * eb₂ + 24 * b₄ * b₆ * eb₆ - 18 * b₆ ^ 2 * db₄
    (-4 * W_u.Δ * half_dP =
      2 * (N 0 0 + N 1 0 * x) * P +
        ((2 * Q₀ * x + R₀) * P - (Q₀ * x ^ 2 + R₀ * x + S₀) * half_Px)) ∧
    (-4 * W_u.Δ * (x * half_dP) =
      2 * (N 0 1 + N 1 1 * x) * P +
        ((2 * Q₁ * x + R₁) * P - (Q₁ * x ^ 2 + R₁ * x + S₁) * half_Px)) := by
  dsimp only [gaussManinNumerator]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  constructor <;> ring

/-- Full-Weierstrass Gauss–Manin connection matrix `M(X) = (2 Δ(X))⁻¹ • N(X)` over `K⟦X⟧` along
`weierstrassPencil W₀ δW` (`W₀.Δ ≠ 0`, `CharZero K`). -/
def gaussManinMatrix {K : Type*} [Field K] (W₀ δW : WeierstrassCurve K) :
    Matrix (Fin 2) (Fin 2) K⟦X⟧ :=
  let W_u := weierstrassPencil W₀ δW
  let N := gaussManinNumerator W_u
    (PowerSeries.C δW.a₁) (PowerSeries.C δW.a₂) (PowerSeries.C δW.a₃)
    (PowerSeries.C δW.a₄) (PowerSeries.C δW.a₆)
  (2 * W_u.Δ)⁻¹ • N

/-- The Gauss–Manin connection matrix `gaussManinMatrix W₀ δW` is traceless (`M 0 0 + M 1 1 = 0`). -/
@[simp] theorem trace_gaussManinMatrix_eq_zero {K : Type*} [Field K]
    (W₀ δW : WeierstrassCurve K) :
    gaussManinMatrix W₀ δW 0 0 + gaussManinMatrix W₀ δW 1 1 = 0 := by
  simp only [gaussManinMatrix, gaussManinNumerator, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- Finite ultrametric sum bound: if every term `f i` (`i ∈ s`) has `‖f i‖ ≤ R` (`0 ≤ R`), then
`‖∑ i ∈ s, f i‖ ≤ R`. -/
lemma ultrametric_norm_sum_le {ι G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G]
    (s : Finset ι) {f : ι → G} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖∑ i ∈ s, f i‖ ≤ R := by
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s'))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- Ultrametric norm preservation under power-series addition, multiplication, and unit inversion:
the subset `{f : K⟦X⟧ | ∀ k, ‖coeff k f‖ ≤ 1}` is a subring of `K⟦X⟧` closed under `Ring.inverse`
whenever `‖constantCoeff f‖ = 1`. -/
lemma norm_coeff_add_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f g : K⟦X⟧} (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ 1)
    (hg : ∀ k, ‖PowerSeries.coeff k g‖ ≤ 1) (k : ℕ) :
    ‖PowerSeries.coeff k (f + g)‖ ≤ 1 := by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf k) (hg k))

lemma norm_coeff_neg_le_one {K : Type*} [NormedField K]
    {f : K⟦X⟧} (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ 1) (k : ℕ) :
    ‖PowerSeries.coeff k (-f)‖ ≤ 1 := by
  rw [map_neg, norm_neg]; exact hf k

lemma norm_coeff_sub_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f g : K⟦X⟧} (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ 1)
    (hg : ∀ k, ‖PowerSeries.coeff k g‖ ≤ 1) (k : ℕ) :
    ‖PowerSeries.coeff k (f - g)‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact norm_coeff_add_le_one hf (norm_coeff_neg_le_one hg) k

lemma norm_coeff_mul_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f g : K⟦X⟧} (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ 1)
    (hg : ∀ k, ‖PowerSeries.coeff k g‖ ≤ 1) (k : ℕ) :
    ‖PowerSeries.coeff k (f * g)‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul]
  refine ultrametric_norm_sum_le (Finset.antidiagonal k) zero_le_one fun p _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf p.1)).trans (hg p.2)

lemma norm_coeff_pow_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : K⟦X⟧} (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ 1) (m k : ℕ) :
    ‖PowerSeries.coeff k (f ^ m)‖ ≤ 1 := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero]
    by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one, hk]
  | succ m ih =>
    rw [pow_succ]
    exact norm_coeff_mul_le_one ih hf k

lemma norm_coeff_natCast_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (m k : ℕ) : ‖PowerSeries.coeff k (m : K⟦X⟧)‖ ≤ 1 := by
  have hm : (m : K⟦X⟧) = PowerSeries.C (m : K) := (map_natCast (PowerSeries.C (R := K)) m).symm
  rw [hm]
  by_cases hk : k = 0
  · subst hk; simpa using IsUltrametricDist.norm_natCast_le_one K m
  · rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h => (hk h).elim, norm_zero]
    exact zero_le_one

/-- If `f : K⟦X⟧` has integral coefficients (`∀ k, ‖coeff k f‖ ≤ 1`) and unit constant term
(`‖constantCoeff f‖ = 1`), then its formal inverse `f⁻¹ : K⟦X⟧` also has integral coefficients
(`∀ k, ‖coeff k f⁻¹‖ ≤ 1`). -/
lemma norm_coeff_inv_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : K⟦X⟧} (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ 1)
    (h0 : ‖PowerSeries.constantCoeff f‖ = 1) :
    ∀ k, ‖PowerSeries.coeff k f⁻¹‖ ≤ 1 := by
  have hc0_ne : PowerSeries.constantCoeff f ≠ 0 := by
    intro hzero; rw [hzero, norm_zero] at h0; norm_num at h0
  have hmul_inv : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hc0_ne
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hc0_inv : PowerSeries.constantCoeff f * PowerSeries.constantCoeff f⁻¹ = 1 := by
        rw [← map_mul, hmul_inv, map_one]
      have hnorm1 : ‖PowerSeries.constantCoeff f * PowerSeries.constantCoeff f⁻¹‖ = 1 := by
        rw [hc0_inv, norm_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      rw [norm_mul, h0, one_mul] at hnorm1
      exact hnorm1.le
    · have hck : PowerSeries.coeff k (f * f⁻¹) = 0 := by
        rw [hmul_inv, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hk_pos.ne' h).elim]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hck
      -- Isolate the `i = 0` term `(0, k)` from `∑ i ∈ range (k + 1)`
      have hsplit :
          (∑ i ∈ Finset.range (k + 1),
              PowerSeries.coeff i f * PowerSeries.coeff (k - i) f⁻¹) =
            PowerSeries.constantCoeff f * PowerSeries.coeff k f⁻¹ +
              ∑ j ∈ Finset.range k,
                PowerSeries.coeff (j + 1) f * PowerSeries.coeff (k - (j + 1)) f⁻¹ := by
        rw [Finset.sum_range_succ', Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, add_comm]
      rw [hsplit] at hck
      have hprod_eq :
          PowerSeries.constantCoeff f * PowerSeries.coeff k f⁻¹ =
            -(∑ j ∈ Finset.range k,
                PowerSeries.coeff (j + 1) f * PowerSeries.coeff (k - (j + 1)) f⁻¹) :=
        eq_neg_of_add_eq_zero_left hck
      have hnorm_lhs :
          ‖PowerSeries.constantCoeff f * PowerSeries.coeff k f⁻¹‖ =
            ‖PowerSeries.coeff k f⁻¹‖ := by
        rw [norm_mul, h0, one_mul]
      rw [← hnorm_lhs, hprod_eq, norm_neg]
      refine ultrametric_norm_sum_le (Finset.range k) zero_le_one fun j _ => ?_
      rw [norm_mul]
      have hlt : k - (j + 1) < k := Nat.sub_lt hk_pos (Nat.succ_pos j)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf (j + 1))).trans (ih _ hlt)

/-- **Integrality of All Coefficients of `gaussManinMatrix W₀ δW` at Every Odd Good Prime**:
In any nontrivial ultrametric normed field `K` with `‖(2 : K)‖ = 1` (such as `ℂ_[p]` for any odd
prime `p ≥ 3`), if `NormIntegral W₀`, `NormIntegral δW`, and `‖W₀.Δ‖ = 1`, then every power-series
coefficient of `gaussManinMatrix W₀ δW` has norm `≤ 1`. -/
theorem norm_coeff_gaussManinMatrix_le_one {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] (h2 : ‖(2 : K)‖ = 1) {W₀ δW : WeierstrassCurve K}
    (hW₀ : NormIntegral W₀) (hδW : NormIntegral δW) (hΔ₀ : ‖W₀.Δ‖ = 1) :
    ∀ (k : ℕ) (i j : Fin 2), ‖PowerSeries.coeff k (gaussManinMatrix W₀ δW i j)‖ ≤ 1 := by
  have hC : ∀ {c : K}, ‖c‖ ≤ 1 → ∀ k, ‖PowerSeries.coeff k (PowerSeries.C c)‖ ≤ 1 := by
    intro c hc k
    by_cases hk : k = 0
    · subst hk; simpa using hc
    · simp [PowerSeries.coeff_C, hk]
  have hX : ∀ k, ‖PowerSeries.coeff k (PowerSeries.X : K⟦X⟧)‖ ≤ 1 := by
    intro k; by_cases hk : k = 1 <;> simp [PowerSeries.coeff_X, hk]
  have hlin : ∀ {a b : K}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ∀ k, ‖PowerSeries.coeff k (PowerSeries.C a + PowerSeries.C b * PowerSeries.X)‖ ≤ 1 :=
    fun ha hb k => norm_coeff_add_le_one (hC ha) (norm_coeff_mul_le_one (hC hb) hX) k
  let W_u := weierstrassPencil W₀ δW
  have ha₁ : ∀ k, ‖PowerSeries.coeff k W_u.a₁‖ ≤ 1 := hlin hW₀.norm_a₁ hδW.norm_a₁
  have ha₂ : ∀ k, ‖PowerSeries.coeff k W_u.a₂‖ ≤ 1 := hlin hW₀.norm_a₂ hδW.norm_a₂
  have ha₃ : ∀ k, ‖PowerSeries.coeff k W_u.a₃‖ ≤ 1 := hlin hW₀.norm_a₃ hδW.norm_a₃
  have ha₄ : ∀ k, ‖PowerSeries.coeff k W_u.a₄‖ ≤ 1 := hlin hW₀.norm_a₄ hδW.norm_a₄
  have ha₆ : ∀ k, ‖PowerSeries.coeff k W_u.a₆‖ ≤ 1 := hlin hW₀.norm_a₆ hδW.norm_a₆
  let IntPS : Subring K⟦X⟧ :=
    { carrier := {f : K⟦X⟧ | ∀ k, ‖PowerSeries.coeff k f‖ ≤ 1}
      mul_mem' := fun hf hg => norm_coeff_mul_le_one hf hg
      one_mem' := norm_coeff_pow_le_one hX 0
      add_mem' := fun hf hg => norm_coeff_add_le_one hf hg
      zero_mem' := fun k => by simp
      neg_mem' := fun hf => norm_coeff_neg_le_one hf }
  have hnat : ∀ m : ℕ, (m : K⟦X⟧) ∈ IntPS := fun m => norm_coeff_natCast_le_one m
  have hb₂ : W_u.b₂ ∈ IntPS := by
    dsimp [WeierstrassCurve.b₂]
    exact IntPS.add_mem (IntPS.pow_mem ha₁ 2) (IntPS.mul_mem (hnat 4) ha₂)
  have hb₄ : W_u.b₄ ∈ IntPS := by
    dsimp [WeierstrassCurve.b₄]
    exact IntPS.add_mem (IntPS.mul_mem (hnat 2) ha₄) (IntPS.mul_mem ha₁ ha₃)
  have hb₆ : W_u.b₆ ∈ IntPS := by
    dsimp [WeierstrassCurve.b₆]
    exact IntPS.add_mem (IntPS.pow_mem ha₃ 2) (IntPS.mul_mem (hnat 4) ha₆)
  have hb₈ : W_u.b₈ ∈ IntPS := by
    dsimp [WeierstrassCurve.b₈]
    exact IntPS.sub_mem
      (IntPS.add_mem
        (IntPS.sub_mem
          (IntPS.add_mem (IntPS.mul_mem (IntPS.pow_mem ha₁ 2) ha₆)
            (IntPS.mul_mem (IntPS.mul_mem (hnat 4) ha₂) ha₆))
          (IntPS.mul_mem (IntPS.mul_mem ha₁ ha₃) ha₄))
        (IntPS.mul_mem ha₂ (IntPS.pow_mem ha₃ 2)))
      (IntPS.pow_mem ha₄ 2)
  have hΔ : W_u.Δ ∈ IntPS := by
    dsimp [WeierstrassCurve.Δ]
    exact IntPS.add_mem
      (IntPS.sub_mem
        (IntPS.sub_mem
          (IntPS.mul_mem (IntPS.neg_mem (IntPS.pow_mem hb₂ 2)) hb₈)
          (IntPS.mul_mem (hnat 8) (IntPS.pow_mem hb₄ 3)))
        (IntPS.mul_mem (hnat 27) (IntPS.pow_mem hb₆ 2)))
      (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 9) hb₂) hb₄) hb₆)
  have h2Δ_mem : 2 * W_u.Δ ∈ IntPS := IntPS.mul_mem (hnat 2) hΔ
  have h2Δ_c0 : ‖PowerSeries.constantCoeff (2 * W_u.Δ)‖ = 1 := by
    rw [map_mul, map_ofNat, constantCoeff_weierstrassPencil_Δ, norm_mul, h2, hΔ₀, mul_one]
  have h2Δ_inv : (2 * W_u.Δ)⁻¹ ∈ IntPS := norm_coeff_inv_le_one h2Δ_mem h2Δ_c0
  have hda₁ : PowerSeries.C δW.a₁ ∈ IntPS := hC hδW.norm_a₁
  have hda₂ : PowerSeries.C δW.a₂ ∈ IntPS := hC hδW.norm_a₂
  have hda₃ : PowerSeries.C δW.a₃ ∈ IntPS := hC hδW.norm_a₃
  have hda₄ : PowerSeries.C δW.a₄ ∈ IntPS := hC hδW.norm_a₄
  have hda₆ : PowerSeries.C δW.a₆ ∈ IntPS := hC hδW.norm_a₆
  have heb₂ : W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂ ∈ IntPS :=
    IntPS.add_mem (IntPS.mul_mem ha₁ hda₁) (IntPS.mul_mem (hnat 2) hda₂)
  have hdb₄ :
      2 * PowerSeries.C δW.a₄ + W_u.a₁ * PowerSeries.C δW.a₃ +
        PowerSeries.C δW.a₁ * W_u.a₃ ∈ IntPS :=
    IntPS.add_mem
      (IntPS.add_mem (IntPS.mul_mem (hnat 2) hda₄) (IntPS.mul_mem ha₁ hda₃))
      (IntPS.mul_mem hda₁ ha₃)
  have heb₆ : W_u.a₃ * PowerSeries.C δW.a₃ + 2 * PowerSeries.C δW.a₆ ∈ IntPS :=
    IntPS.add_mem (IntPS.mul_mem ha₃ hda₃) (IntPS.mul_mem (hnat 2) hda₆)
  have hn₀₀ :
      2 * W_u.b₂ * W_u.b₈ * (W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂) -
        W_u.b₂ * W_u.b₄ * (W_u.a₃ * PowerSeries.C δW.a₃ + 2 * PowerSeries.C δW.a₆) -
        3 * W_u.b₂ * W_u.b₆ *
          (2 * PowerSeries.C δW.a₄ + W_u.a₁ * PowerSeries.C δW.a₃ +
            PowerSeries.C δW.a₁ * W_u.a₃) +
        4 * W_u.b₄ ^ 2 *
          (2 * PowerSeries.C δW.a₄ + W_u.a₁ * PowerSeries.C δW.a₃ +
            PowerSeries.C δW.a₁ * W_u.a₃) -
        3 * W_u.b₄ * W_u.b₆ * (W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂) +
        18 * W_u.b₆ * (W_u.a₃ * PowerSeries.C δW.a₃ + 2 * PowerSeries.C δW.a₆) ∈ IntPS :=
    IntPS.add_mem
      (IntPS.sub_mem
        (IntPS.add_mem
          (IntPS.sub_mem
            (IntPS.sub_mem
              (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 2) hb₂) hb₈) heb₂)
              (IntPS.mul_mem (IntPS.mul_mem hb₂ hb₄) heb₆))
            (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 3) hb₂) hb₆) hdb₄))
          (IntPS.mul_mem (IntPS.mul_mem (hnat 4) (IntPS.pow_mem hb₄ 2)) hdb₄))
        (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 3) hb₄) hb₆) heb₂))
      (IntPS.mul_mem (IntPS.mul_mem (hnat 18) hb₆) heb₆)
  have hn₀₁ :
      2 * W_u.b₂ * W_u.b₈ *
          (2 * PowerSeries.C δW.a₄ + W_u.a₁ * PowerSeries.C δW.a₃ +
            PowerSeries.C δW.a₁ * W_u.a₃) -
        2 * W_u.b₂ * W_u.b₄ * W_u.b₆ * (W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂) -
        3 * W_u.b₂ * W_u.b₆ * (W_u.a₃ * PowerSeries.C δW.a₃ + 2 * PowerSeries.C δW.a₆) +
        2 * W_u.b₄ ^ 3 * (W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂) +
        4 * W_u.b₄ ^ 2 * (W_u.a₃ * PowerSeries.C δW.a₃ + 2 * PowerSeries.C δW.a₆) -
        3 * W_u.b₄ * W_u.b₆ *
          (2 * PowerSeries.C δW.a₄ + W_u.a₁ * PowerSeries.C δW.a₃ +
            PowerSeries.C δW.a₁ * W_u.a₃) +
        9 * W_u.b₆ ^ 2 * (W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂) ∈ IntPS :=
    IntPS.add_mem
      (IntPS.sub_mem
        (IntPS.add_mem
          (IntPS.add_mem
            (IntPS.sub_mem
              (IntPS.sub_mem
                (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 2) hb₂) hb₈) hdb₄)
                (IntPS.mul_mem
                  (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 2) hb₂) hb₄) hb₆) heb₂))
              (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 3) hb₂) hb₆) heb₆))
            (IntPS.mul_mem (IntPS.mul_mem (hnat 2) (IntPS.pow_mem hb₄ 3)) heb₂))
          (IntPS.mul_mem (IntPS.mul_mem (hnat 4) (IntPS.pow_mem hb₄ 2)) heb₆))
        (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 3) hb₄) hb₆) hdb₄))
      (IntPS.mul_mem (IntPS.mul_mem (hnat 9) (IntPS.pow_mem hb₆ 2)) heb₂)
  have hn₁₀ :
      -W_u.b₂ ^ 2 * (W_u.a₃ * PowerSeries.C δW.a₃ + 2 * PowerSeries.C δW.a₆) +
        W_u.b₂ * W_u.b₄ *
          (2 * PowerSeries.C δW.a₄ + W_u.a₁ * PowerSeries.C δW.a₃ +
            PowerSeries.C δW.a₁ * W_u.a₃) +
        3 * W_u.b₂ * W_u.b₆ * (W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂) -
        4 * W_u.b₄ ^ 2 * (W_u.a₁ * PowerSeries.C δW.a₁ + 2 * PowerSeries.C δW.a₂) +
        24 * W_u.b₄ * (W_u.a₃ * PowerSeries.C δW.a₃ + 2 * PowerSeries.C δW.a₆) -
        18 * W_u.b₆ *
          (2 * PowerSeries.C δW.a₄ + W_u.a₁ * PowerSeries.C δW.a₃ +
            PowerSeries.C δW.a₁ * W_u.a₃) ∈ IntPS :=
    IntPS.sub_mem
      (IntPS.add_mem
        (IntPS.sub_mem
          (IntPS.add_mem
            (IntPS.add_mem
              (IntPS.mul_mem (IntPS.neg_mem (IntPS.pow_mem hb₂ 2)) heb₆)
              (IntPS.mul_mem (IntPS.mul_mem hb₂ hb₄) hdb₄))
            (IntPS.mul_mem (IntPS.mul_mem (IntPS.mul_mem (hnat 3) hb₂) hb₆) heb₂))
          (IntPS.mul_mem (IntPS.mul_mem (hnat 4) (IntPS.pow_mem hb₄ 2)) heb₂))
        (IntPS.mul_mem (IntPS.mul_mem (hnat 24) hb₄) heb₆))
      (IntPS.mul_mem (IntPS.mul_mem (hnat 18) hb₆) hdb₄)
  intro k i j
  dsimp [gaussManinMatrix, gaussManinNumerator]
  fin_cases i <;> fin_cases j <;> dsimp
  · exact IntPS.mul_mem h2Δ_inv hn₀₀ k
  · exact IntPS.mul_mem h2Δ_inv hn₀₁ k
  · exact IntPS.mul_mem h2Δ_inv hn₁₀ k
  · exact IntPS.mul_mem h2Δ_inv (IntPS.neg_mem hn₀₀) k

/-- Unique formal fundamental matrix `L : Matrix (Fin 2) (Fin 2) K⟦X⟧` solving the left differential
system `L(0) = 1` and `L'(X) = M(X) * L(X)`, constructed by applying
`TruthMines.Core.Algebra.PowerSeries.LinearSystem.solve` to `Mᵀ` and transposing. -/
def formalHorizontalMatrix {K : Type*} [CommRing K] [Algebra ℚ K]
    (M : Matrix (Fin 2) (Fin 2) K⟦X⟧) : Matrix (Fin 2) (Fin 2) K⟦X⟧ :=
  (Classical.choose
    ((TruthMines.Core.Algebra.PowerSeries.LinearSystem.solve Mᵀ
      (1 : Matrix (Fin 2) (Fin 2) K)).exists))ᵀ

theorem formalHorizontalMatrix_spec {K : Type*} [CommRing K] [Algebra ℚ K]
    (M : Matrix (Fin 2) (Fin 2) K⟦X⟧) :
    (formalHorizontalMatrix M).map PowerSeries.constantCoeff = 1 ∧
      (formalHorizontalMatrix M).map (PowerSeries.derivative (R := K)) =
        M * formalHorizontalMatrix M := by
  have hT :=
    Classical.choose_spec
      ((TruthMines.Core.Algebra.PowerSeries.LinearSystem.solve Mᵀ
        (1 : Matrix (Fin 2) (Fin 2) K)).exists)
  dsimp [formalHorizontalMatrix]
  constructor
  · refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun hT.1 j) i
    simpa [Matrix.one_apply, eq_comm] using h1
  · refine Matrix.ext fun i j => ?_
    have h2 := congrFun (congrFun hT.2 j) i
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h2

attribute [irreducible] formalHorizontalMatrix

/-- **Liouville Wronskian Identity**:
If `M 0 0 + M 1 1 = 0`, then `(formalHorizontalMatrix M).det = 1` in `K⟦X⟧`. -/
theorem formalHorizontalMatrix_det_eq_one {K : Type*} [CommRing K] [Algebra ℚ K]
    (M : Matrix (Fin 2) (Fin 2) K⟦X⟧) (htr : M 0 0 + M 1 1 = 0) :
    (formalHorizontalMatrix M).det = 1 := by
  obtain ⟨L, hL_def⟩ : ∃ L : Matrix (Fin 2) (Fin 2) K⟦X⟧, L = formalHorizontalMatrix M := ⟨_, rfl⟩
  rw [← hL_def]
  obtain ⟨hL0, hL'⟩ := formalHorizontalMatrix_spec M
  rw [← hL_def] at hL0 hL'
  have hd_entry : ∀ i j : Fin 2,
      PowerSeries.derivative (R := K) (L i j) = M i 0 * L 0 j + M i 1 * L 1 j := by
    intro i j
    have h := congrFun (congrFun hL' i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hdet_deriv : PowerSeries.derivative (R := K) L.det = 0 := by
    rw [Matrix.det_fin_two]
    rw [map_sub, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, hd_entry]
    linear_combination (L 0 0 * L 1 1 - L 0 1 * L 1 0) * htr
  have hdet_c0 : PowerSeries.constantCoeff L.det = 1 := by
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    have hc : ∀ i j : Fin 2, PowerSeries.constantCoeff (L i j) = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
      fun i j => congrFun (congrFun hL0 i) j
    simp [hc]
  ext k
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hdet_c0]
  | succ k =>
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero k h).elim]
    have hd := congrArg (PowerSeries.coeff k) hdet_deriv
    rw [PowerSeries.coeff_derivative, map_zero] at hd
    have hq_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hinv : (algebraMap ℚ K (((k : ℚ) + 1)⁻¹)) * ((k : K) + 1) = 1 := by
      have hq : (((k : ℚ) + 1)⁻¹) * ((k : ℚ) + 1) = 1 := inv_mul_cancel₀ hq_ne
      simpa using congrArg (algebraMap ℚ K) hq
    calc PowerSeries.coeff (k + 1) L.det
        = PowerSeries.coeff (k + 1) L.det *
            ((algebraMap ℚ K (((k : ℚ) + 1)⁻¹)) * ((k : K) + 1)) := by rw [hinv, mul_one]
      _ = (algebraMap ℚ K (((k : ℚ) + 1)⁻¹)) *
            (PowerSeries.coeff (k + 1) L.det * ((k : K) + 1)) := by ring
      _ = 0 := by rw [hd, mul_zero]

/-- **Factorial-Scaled Ultrametric Bound on `formalHorizontalMatrix M`**:
In any characteristic-zero ultrametric normed field `K`, if every power-series coefficient of `M`
has norm `≤ 1`, then for every `n : ℕ` and `i j : Fin 2`,
`‖(n.factorial : K) * coeff n (formalHorizontalMatrix M i j)‖ ≤ 1`. -/
theorem norm_factorial_mul_coeff_formalHorizontalMatrix_le_one
    {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (M : Matrix (Fin 2) (Fin 2) K⟦X⟧)
    (hM : ∀ (k : ℕ) (i j : Fin 2), ‖PowerSeries.coeff k (M i j)‖ ≤ 1) :
    ∀ (n : ℕ) (i j : Fin 2),
      ‖(n.factorial : K) * PowerSeries.coeff n (formalHorizontalMatrix M i j)‖ ≤ 1 := by
  obtain ⟨L, hL_def⟩ : ∃ L : Matrix (Fin 2) (Fin 2) K⟦X⟧, L = formalHorizontalMatrix M := ⟨_, rfl⟩
  rw [← hL_def]
  obtain ⟨hL0, hL'⟩ := formalHorizontalMatrix_spec M
  rw [← hL_def] at hL0 hL'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j
    cases n with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff]
      have hc : PowerSeries.constantCoeff (L i j) = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
        congrFun (congrFun hL0 i) j
      rw [hc]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | succ n =>
      have hderiv_ij : PowerSeries.derivative (R := K) (L i j) = (M * L) i j :=
        congrFun (congrFun hL' i) j
      have hcoeff := congrArg (PowerSeries.coeff n) hderiv_ij
      rw [PowerSeries.coeff_derivative] at hcoeff
      have hfac_eq :
          ((n + 1).factorial : K) * PowerSeries.coeff (n + 1) (L i j) =
            (n.factorial : K) * PowerSeries.coeff n ((M * L) i j) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        calc ((n : K) + 1) * (n.factorial : K) * PowerSeries.coeff (n + 1) (L i j)
            = (n.factorial : K) * (PowerSeries.coeff (n + 1) (L i j) * ((n : K) + 1)) := by
              ring
          _ = (n.factorial : K) * PowerSeries.coeff n ((M * L) i j) := by rw [hcoeff]
      rw [hfac_eq, Matrix.mul_apply, Fin.sum_univ_two, map_add, mul_add]
      have hterm : ∀ l : Fin 2,
          ‖(n.factorial : K) * PowerSeries.coeff n (M i l * L l j)‖ ≤ 1 := by
        intro l
        rw [PowerSeries.coeff_mul, Finset.mul_sum]
        refine ultrametric_norm_sum_le (Finset.antidiagonal n) zero_le_one fun p hp => ?_
        have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        have hp2_le : p.2 ≤ n := by omega
        obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hp2_le
        have hrew :
            (n.factorial : K) * (PowerSeries.coeff p.1 (M i l) * PowerSeries.coeff p.2 (L l j)) =
              (c : K) * PowerSeries.coeff p.1 (M i l) *
                ((p.2.factorial : K) * PowerSeries.coeff p.2 (L l j)) := by
          rw [hc, Nat.cast_mul]; ring
        rw [hrew, norm_mul, norm_mul]
        have hc_le : ‖(c : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K c
        have hm_le : ‖PowerSeries.coeff p.1 (M i l)‖ ≤ 1 := hM p.1 i l
        have hl_le : ‖(p.2.factorial : K) * PowerSeries.coeff p.2 (L l j)‖ ≤ 1 :=
          ih p.2 (Nat.lt_succ_of_le hp2_le) l j
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (mul_le_of_le_one_left (norm_nonneg _) hc_le |>.trans hm_le)).trans hl_le
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hterm 0) (hterm 1))

/-- Exact `p`-adic norm of `(n! : ℂ_[p])` via `padicValNat p n!`:
`‖(n.factorial : ℂ_[p])‖ = ((p : ℝ) ^ (padicValNat p n.factorial))⁻¹`. -/
lemma norm_natFactorial_padicComplex (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ‖(n.factorial : ℂ_[p])‖ = ((p : ℝ) ^ (padicValNat p n.factorial))⁻¹ := by
  have hqp : ‖(n.factorial : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℤ)) := by
    have hne : (n.factorial : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Padic.norm_eq_zpow_neg_valuation hne]
    simp [Padic.valuation_natCast]
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) n.factorial]
  change ‖((n.factorial : ℚ_[p]) : ℂ_[p])‖ = _
  rw [PadicComplex.norm_extends' p, hqp, zpow_neg, zpow_natCast]

/-- Exact `p`-adic norm of `(p : ℂ_[p])`: `‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹`. -/
lemma norm_prime_padicComplex (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p]
  change ‖((p : ℚ_[p]) : ℂ_[p])‖ = (p : ℝ)⁻¹
  rw [PadicComplex.norm_extends' p, Padic.norm_p]

/-- Ultrametric series convergence criterion: in a complete ultrametric normed group `G`, any
sequence `f : ℕ → G` with `Tendsto (fun n => ‖f n‖) atTop (𝓝 0)` is summable. -/
lemma ultrametric_summable_of_norm_tendsto_zero
    {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G] [CompleteSpace G]
    {f : ℕ → G} (ht : Tendsto (fun n => ‖f n‖) atTop (𝓝 0)) :
    Summable f := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨Finset.range N, fun t hdisj => ?_⟩
  have hle : ‖∑ n ∈ t, f n‖ ≤ ε / 2 := by
    refine ultrametric_norm_sum_le t (half_pos hε).le fun n hn => ?_
    have hn_ge : N ≤ n := by
      by_contra hlt
      exact Finset.disjoint_left.mp hdisj hn (Finset.mem_range.mpr (Nat.lt_of_not_le hlt))
    have hdist := hN n hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist.le
  exact lt_of_le_of_lt hle (half_lt_self hε)

/-- **Termwise Ultrametric Decay Bound via Legendre's Factorial Valuation Theorem (`p ≥ 3`)**:
For every odd prime `p ≥ 3` and `M : Matrix (Fin 2) (Fin 2) ℂ_[p]⟦X⟧` with integral coefficients
(`∀ k i j, ‖coeff k (M i j)‖ ≤ 1`), the `n`-th term `coeff n (L i j) * (p : ℂ_[p]) ^ n` of
`L := formalHorizontalMatrix M` satisfies:
1. `‖coeff n (L i j) * (p : ℂ_[p]) ^ n‖ ≤ ((p : ℝ)⁻¹) ^ (n - padicValNat p n.factorial)` for all `n`;
2. `‖coeff n (L i j) * (p : ℂ_[p]) ^ n‖ ≤ (p : ℝ)⁻¹` for all `n ≥ 1`;
3. `Summable (fun n => coeff n (L i j) * (p : ℂ_[p]) ^ n)`. -/
theorem summable_and_term_bound_formalHorizontalMatrix_at_prime
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) ℂ_[p]⟦X⟧)
    (hM : ∀ (k : ℕ) (i j : Fin 2), ‖PowerSeries.coeff k (M i j)‖ ≤ 1)
    (i j : Fin 2) :
    let L := formalHorizontalMatrix M
    (∀ n : ℕ,
      ‖PowerSeries.coeff n (L i j) * (p : ℂ_[p]) ^ n‖ ≤
        ((p : ℝ)⁻¹) ^ (n - padicValNat p n.factorial)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖PowerSeries.coeff n (L i j) * (p : ℂ_[p]) ^ n‖ ≤ (p : ℝ)⁻¹) ∧
    Summable (fun n : ℕ => PowerSeries.coeff n (L i j) * (p : ℂ_[p]) ^ n) := by
  dsimp only
  have hfac_all := norm_factorial_mul_coeff_formalHorizontalMatrix_le_one M hM
  obtain ⟨L, hL_def⟩ : ∃ L : Matrix (Fin 2) (Fin 2) ℂ_[p]⟦X⟧, L = formalHorizontalMatrix M :=
    ⟨_, rfl⟩
  rw [← hL_def] at hfac_all ⊢
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpinv_nonneg : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hpinv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt_one
  have hterm_val : ∀ n : ℕ,
      ‖PowerSeries.coeff n (L i j) * (p : ℂ_[p]) ^ n‖ ≤
        ((p : ℝ)⁻¹) ^ (n - padicValNat p n.factorial) := by
    intro n
    have hfac := hfac_all n i j
    rw [norm_mul, norm_natFactorial_padicComplex p n] at hfac
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (padicValNat p n.factorial) := pow_pos hp_pos _
    have hcoeff_le : ‖PowerSeries.coeff n (L i j)‖ ≤ (p : ℝ) ^ (padicValNat p n.factorial) := by
      have := (inv_mul_le_iff₀ hpow_pos).mp hfac
      simpa using this
    rw [norm_mul, norm_pow, norm_prime_padicComplex p]
    have hv_le : padicValNat p n.factorial ≤ n := padicValNat_factorial_le p n
    have hpow_split :
        ((p : ℝ)⁻¹) ^ n =
          ((p : ℝ)⁻¹) ^ (padicValNat p n.factorial) *
            ((p : ℝ)⁻¹) ^ (n - padicValNat p n.factorial) := by
      rw [← pow_add, Nat.add_sub_of_le hv_le]
    calc ‖PowerSeries.coeff n (L i j)‖ * ((p : ℝ)⁻¹) ^ n
        ≤ (p : ℝ) ^ (padicValNat p n.factorial) * ((p : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hpinv_nonneg n)
      _ = ((p : ℝ) ^ (padicValNat p n.factorial) *
            ((p : ℝ)⁻¹) ^ (padicValNat p n.factorial)) *
            ((p : ℝ)⁻¹) ^ (n - padicValNat p n.factorial) := by
          rw [hpow_split, ← mul_assoc]
      _ = ((p : ℝ)⁻¹) ^ (n - padicValNat p n.factorial) := by
          rw [← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow, one_mul]
  have hge_one : ∀ n : ℕ, 1 ≤ n →
      ‖PowerSeries.coeff n (L i j) * (p : ℂ_[p]) ^ n‖ ≤ (p : ℝ)⁻¹ := by
    intro n hn1
    have hv_lt : padicValNat p n.factorial < n := padicValNat_factorial_lt_of_ne_zero p (by omega)
    have hdiff_ge : 1 ≤ n - padicValNat p n.factorial := by omega
    refine (hterm_val n).trans ?_
    simpa using pow_le_pow_of_le_one hpinv_nonneg hpinv_lt_one.le hdiff_ge
  have hgap : ∀ n : ℕ, n ≤ (p - 1) * (n - padicValNat p n.factorial) := by
    intro n
    have hleg := sub_one_mul_padicValNat_factorial (p := p) n
    have hv_le : padicValNat p n.factorial ≤ n := padicValNat_factorial_le p n
    have h1 : (p - 1) * padicValNat p n.factorial ≤ n := by omega
    rw [Nat.mul_sub_left_distrib]
    have h2 : (p - 2) * n + n = (p - 1) * n := by
      have : (p - 2) + 1 = p - 1 := by omega
      calc (p - 2) * n + n = ((p - 2) + 1) * n := by ring
        _ = (p - 1) * n := by rw [this]
    have h3 : n ≤ (p - 2) * n := by
      conv_lhs => rw [← one_mul n]
      exact Nat.mul_le_mul_right n (by omega : 1 ≤ p - 2)
    omega
  have htend_norm :
      Tendsto (fun n : ℕ => ‖PowerSeries.coeff n (L i j) * (p : ℂ_[p]) ^ n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hpinv_lt_one
    refine ⟨(p - 1) * m, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hm_le : m ≤ n - padicValNat p n.factorial := by
      have hmul : (p - 1) * m ≤ (p - 1) * (n - padicValNat p n.factorial) :=
        le_trans hn (hgap n)
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < p - 1)
    exact lt_of_le_of_lt
      ((hterm_val n).trans (pow_le_pow_of_le_one hpinv_nonneg hpinv_lt_one.le hm_le)) hm
  exact ⟨hterm_val, hge_one, ultrametric_summable_of_norm_tendsto_zero htend_norm⟩

/-- **Convergent `p`-adic Gauss–Manin Horizontal Transport Matrix `B_p = ∑_{n=0}^∞ L_n p^n`**
evaluating `formalHorizontalMatrix M` at `X = (p : ℂ_[p])`. -/
def transportMatrixAtPrime (p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin 2) (Fin 2) ℂ_[p]⟦X⟧) : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  let L := formalHorizontalMatrix M
  Matrix.of fun i j => ∑' n : ℕ, PowerSeries.coeff n (L i j) * (p : ℂ_[p]) ^ n

/-- Ultrametric `tsum` bound: if `Summable f` in a complete ultrametric normed group and
`∀ n, ‖f n‖ ≤ R` (`0 ≤ R`), then `‖∑' n, f n‖ ≤ R`. -/
lemma ultrametric_norm_tsum_le {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G]
    {f : ℕ → G} {R : ℝ} (hR : 0 ≤ R) (hsum : Summable f) (hb : ∀ n, ‖f n‖ ≤ R) :
    ‖∑' n, f n‖ ≤ R := by
  have hpartial : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, f n‖ ≤ R :=
    fun N => ultrametric_norm_sum_le (Finset.range N) hR fun n _ => hb n
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.norm) (Eventually.of_forall hpartial)

lemma ultrametric_norm_tsum_sub_zero_le {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G]
    {f : ℕ → G} {R : ℝ} (hR : 0 ≤ R) (hsum : Summable f) (hb : ∀ n, 1 ≤ n → ‖f n‖ ≤ R) :
    ‖(∑' n : ℕ, f n) - f 0‖ ≤ R := by
  have hsplit : (∑' n : ℕ, f n) - f 0 = ∑' n : ℕ, f (n + 1) := by
    rw [hsum.tsum_eq_zero_add, add_sub_cancel_left]
  rw [hsplit]
  exact ultrametric_norm_tsum_le hR ((_root_.summable_nat_add_iff 1).mpr hsum)
    fun n => hb (n + 1) (Nat.succ_pos n)

/-- Abstract ultrametric `2 × 2` matrix congruence lemma: in any ultrametric normed field `K`, if
`B : Matrix (Fin 2) (Fin 2) K` satisfies `‖(B - 1) i j‖ ≤ R` with `R < 1`, then `B.det ≠ 0` and
for every `c_CM : K` with `‖c_CM‖ ≤ 1`, `b_CM := B 1 0 * c_CM + B 1 1` satisfies
`‖b_CM - 1‖ ≤ R`, `‖b_CM‖ = 1`, and `b_CM ≠ 0`. -/
lemma ultrametric_matrix_congruence_and_unit_eta {K : Type*} [NormedField K]
    [IsUltrametricDist K] {B : Matrix (Fin 2) (Fin 2) K} {R : ℝ}
    (hR1 : R < 1) (hentry : ∀ i j : Fin 2, ‖(B - 1) i j‖ ≤ R) :
    B.det ≠ 0 ∧
    (∀ c_CM : K, ‖c_CM‖ ≤ 1 →
      ‖B 1 0 * c_CM + B 1 1 - 1‖ ≤ R ∧
      ‖B 1 0 * c_CM + B 1 1‖ = 1 ∧
      B 1 0 * c_CM + B 1 1 ≠ 0) := by
  have hunit_of_close : ∀ {z : K}, ‖z - 1‖ ≤ R → ‖z‖ = 1 ∧ z ≠ 0 := by
    intro z hz
    have hlt : ‖z - 1‖ < 1 := lt_of_le_of_lt hz hR1
    have hle : ‖z‖ ≤ 1 := by
      have : z = (z - 1) + 1 := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt.le norm_one.le)
    have hge : 1 ≤ ‖z‖ := by
      by_contra! hlt_z
      have h1 : ‖(1 : K)‖ < 1 := by
        have hid : (1 : K) = z - (z - 1) := by ring
        rw [hid, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt hlt_z ((norm_neg _).trans_lt hlt))
      rw [norm_one] at h1
      exact lt_irrefl 1 h1
    have heq1 : ‖z‖ = 1 := le_antisymm hle hge
    refine ⟨heq1, ?_⟩
    intro h0; rw [h0, norm_zero] at heq1; norm_num at heq1
  have hdet_close : ‖B.det - 1‖ ≤ R := by
    let E00 := (B - 1) 0 0
    let E11 := (B - 1) 1 1
    have hB00 : B 0 0 = 1 + E00 := by
      change B 0 0 = 1 + (B 0 0 - (1 : Matrix (Fin 2) (Fin 2) K) 0 0)
      rw [Matrix.one_apply_eq]; ring
    have hB11 : B 1 1 = 1 + E11 := by
      change B 1 1 = 1 + (B 1 1 - (1 : Matrix (Fin 2) (Fin 2) K) 1 1)
      rw [Matrix.one_apply_eq]; ring
    have hB01 : B 0 1 = (B - 1) 0 1 := by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    have hB10 : B 1 0 = (B - 1) 1 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    have hdet_eq : B.det - 1 = E00 + E11 + E00 * E11 - B 0 1 * B 1 0 := by
      rw [Matrix.det_fin_two, hB00, hB11]; ring
    rw [hdet_eq, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hentry 0 0) (hentry 1 1))
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((hentry 0 0).trans hR1.le)).trans
          (hentry 1 1)
    · rw [norm_neg, norm_mul, hB01, hB10]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((hentry 0 1).trans hR1.le)).trans
        (hentry 1 0)
  refine ⟨(hunit_of_close hdet_close).2, fun c_CM hc => ?_⟩
  have hcm_close : ‖B 1 0 * c_CM + B 1 1 - 1‖ ≤ R := by
    have hB10 : B 1 0 = (B - 1) 1 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    have hB11 : B 1 1 - 1 = (B - 1) 1 1 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
    have hrew : B 1 0 * c_CM + B 1 1 - 1 = (B - 1) 1 0 * c_CM + (B - 1) 1 1 := by
      rw [← hB10, ← hB11]; ring
    rw [hrew]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hentry 1 1))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hc |>.trans (hentry 1 0)
  obtain ⟨hcm_norm, hcm_ne⟩ := hunit_of_close hcm_close
  exact ⟨hcm_close, hcm_norm, hcm_ne⟩

/-- **Congruence `B_p ≡ I₂ (mod p)` and Invertibility `B_p.det ≠ 0` for Every Odd Prime `p ≥ 3`**:
Whenever `3 ≤ p` and `∀ k i j, ‖coeff k (M i j)‖ ≤ 1`:
1. `∀ i j : Fin 2, ‖(transportMatrixAtPrime p M - 1) i j‖ ≤ (p : ℝ)⁻¹`;
2. `‖(transportMatrixAtPrime p M).det - 1‖ ≤ (p : ℝ)⁻¹ < 1`, hence `(transportMatrixAtPrime p M).det ≠ 0`;
3. For every CM slope `c_CM : ℂ_[p]` with `‖c_CM‖ ≤ 1`, the transported `η`-component
   `b_CM := transportMatrixAtPrime p M 1 0 * c_CM + transportMatrixAtPrime p M 1 1` satisfies
   `‖b_CM - 1‖ ≤ (p : ℝ)⁻¹ < 1` and **`‖b_CM‖ = 1` (`b_CM ≠ 0`)**. -/
theorem transportMatrixAtPrime_congruence_and_unit_eta
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) ℂ_[p]⟦X⟧)
    (hM : ∀ (k : ℕ) (i j : Fin 2), ‖PowerSeries.coeff k (M i j)‖ ≤ 1) :
    let B := transportMatrixAtPrime p M
    (∀ i j : Fin 2, ‖(B - 1) i j‖ ≤ (p : ℝ)⁻¹) ∧
    B.det ≠ 0 ∧
    (∀ c_CM : ℂ_[p], ‖c_CM‖ ≤ 1 →
      ‖B 1 0 * c_CM + B 1 1 - 1‖ ≤ (p : ℝ)⁻¹ ∧
      ‖B 1 0 * c_CM + B 1 1‖ = 1 ∧
      B 1 0 * c_CM + B 1 1 ≠ 0) := by
  dsimp only
  have hL0 := (formalHorizontalMatrix_spec M).1
  have hsum_all := fun i j => summable_and_term_bound_formalHorizontalMatrix_at_prime hp3 M hM i j
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpinv_nonneg : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hpinv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt_one
  have hentry : ∀ i j : Fin 2, ‖(transportMatrixAtPrime p M - 1) i j‖ ≤ (p : ℝ)⁻¹ := by
    intro i j
    obtain ⟨_, hge1, hsum⟩ := hsum_all i j
    have hc0 :
        PowerSeries.coeff 0 (formalHorizontalMatrix M i j) * (p : ℂ_[p]) ^ 0 =
          (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) i j := by
      rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]
      exact congrFun (congrFun hL0 i) j
    have hB_ij :
        transportMatrixAtPrime p M i j =
          ∑' n : ℕ, PowerSeries.coeff n (formalHorizontalMatrix M i j) * (p : ℂ_[p]) ^ n := rfl
    rw [Matrix.sub_apply, hB_ij, ← hc0]
    exact ultrametric_norm_tsum_sub_zero_le hpinv_nonneg hsum hge1
  exact ⟨hentry, ultrametric_matrix_congruence_and_unit_eta hpinv_lt_one hentry⟩

end GaussManinConvergence

end TruthMines.SupersingularPadicBsdRegulator

end

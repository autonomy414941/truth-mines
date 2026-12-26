/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.AllRationalCmBsdRegulator.HeegnerKernelCert163
public import TruthMines.MultiplicativeBsdRegulator.ArchimedeanHeightAndPeriods
public import TruthMines.MultiplicativeBsdRegulator.RealTateUniformizationAndHeight
public import TruthMines.UniversalBsdRegulatorAndPeriods.DivisionPolynomialNewton
public import TruthMines.NumberFieldBsdRegulatorAndPeriods.ComplexGreenAndThirdKind
public import TruthMines.NumberFieldBsdRegulatorAndPeriods.NumberFieldCoverAndPeriodFrame
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic-Algebraic Vélu CM Endomorphisms and Period Commensurability from `OddVeluKernelCert`

Converts each purely algebraic kernel certificate `cert : OddVeluKernelCert` (`q_norm = 2 m + 1`)
into a field-polymorphic Kohel–Vélu `AddMonoidHom` `certEndoHom` on
`shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)` for every field `F` embedding into `ℂ`
(`ℂ`, `qbar`, and every `L : IntermediateField ℚ ℂ` containing `s` with `s² = cert.d_sq`),
identifying it analytically on `ℂ` with `z ↦ ellipticParamPoint (α * z)` via second-order
Weierstrass ODE uniqueness and deducing both `φ² - t_tr • φ + q_norm • id = 0` and rational
square-commensurability `(realPeriod W)² = q_per * (realPeriod W_cert)²` across all rational
quadratic twists `W / ℚ` with `W.j = cert.j_num`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AllRationalCmBsdRegulator

open Complex Polynomial Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods
open TruthMines.NumberFieldBsdRegulatorAndPeriods
open scoped BigOperators Polynomial Topology

/-! ## Section 1: Newton Power Sums, Kohel–Vélu Rational Formula, and Complex Kernel Subgroup -/

section NewtonAndKohelIdentities

variable {Ω : Type*} [Field Ω] [CharZero Ω] [DecidableEq Ω]

private lemma veluDenPoly_insert {S : Finset Ω} {a : Ω} (ha : a ∉ S) :
    veluDenPoly (insert a S) = (X - C a) * veluDenPoly S := by
  unfold veluDenPoly
  exact Finset.prod_insert ha

private lemma veluDenPoly_coeff_top_eq_one (S : Finset Ω) :
    (veluDenPoly S).coeff S.card = 1 := by
  have hm := veluDenPoly_monic S
  rw [← veluDenPoly_natDegree S]
  exact hm.leadingCoeff

private def topElemSym (S : Finset Ω) (j : ℕ) : Ω :=
  if j ≤ S.card then (veluDenPoly S).coeff (S.card - j) else 0

private lemma topElemSym_zero (S : Finset Ω) : topElemSym S 0 = 1 := by
  unfold topElemSym
  simp [veluDenPoly_coeff_top_eq_one]

private lemma topElemSym_empty_succ (j : ℕ) : topElemSym (∅ : Finset Ω) (j + 1) = 0 := by
  unfold topElemSym
  simp

private lemma coeff_X_sub_C_mul (a : Ω) (P : Ω[X]) (k : ℕ) :
    ((X - C a) * P).coeff (k + 1) = P.coeff k - a * P.coeff (k + 1) := by
  rw [sub_mul, coeff_sub, mul_comm X P, coeff_mul_X, coeff_C_mul]

private lemma coeff_X_sub_C_mul_zero (a : Ω) (P : Ω[X]) :
    ((X - C a) * P).coeff 0 = -a * P.coeff 0 := by
  rw [sub_mul, coeff_sub, mul_comm X P, coeff_mul_X_zero, coeff_C_mul, zero_sub, neg_mul]

private lemma topElemSym_insert_succ {S : Finset Ω} {a : Ω} (ha : a ∉ S) (j : ℕ) :
    topElemSym (insert a S) (j + 1) = topElemSym S (j + 1) - a * topElemSym S j := by
  have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
  have hpoly := veluDenPoly_insert ha
  unfold topElemSym
  rw [hcard]
  by_cases hj : j ≤ S.card
  · have hj1 : j + 1 ≤ S.card + 1 := Nat.add_le_add_right hj 1
    simp only [hj1, hj, ↓reduceIte, Nat.add_sub_add_right, hpoly]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · have hj1_le : j + 1 ≤ S.card := hlt
      have hk : S.card - j = (S.card - (j + 1)) + 1 := by omega
      rw [hk, coeff_X_sub_C_mul]
      simp [hj1_le, ← hk]
    · have hnot : ¬ (j + 1 ≤ j) := by omega
      simp [hnot, coeff_X_sub_C_mul_zero]
  · have hj1 : ¬ (j + 1 ≤ S.card + 1) := by omega
    have hj1' : ¬ (j + 1 ≤ S.card) := by omega
    simp [hj1, hj1', hj]

private theorem veluDenPoly_newton_power_sums (S : Finset Ω) :
    let e₁ := topElemSym S 1
    let e₂ := topElemSym S 2
    let e₃ := topElemSym S 3
    (∑ a ∈ S, a) = -e₁ ∧
    (∑ a ∈ S, a ^ 2) = e₁ ^ 2 - 2 * e₂ ∧
    (∑ a ∈ S, a ^ 3) = -e₁ ^ 3 + 3 * e₁ * e₂ - 3 * e₃ := by
  induction S using Finset.induction_on with
  | empty =>
    simp [topElemSym_empty_succ]
  | @insert a S ha ih =>
    dsimp only at ih ⊢
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have he1 := topElemSym_insert_succ ha 0
    have he2 := topElemSym_insert_succ ha 1
    have he3 := topElemSym_insert_succ ha 2
    rw [topElemSym_zero] at he1
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      ih1, ih2, ih3, he1, he2, he3]
    exact ⟨by ring, by ring, by ring⟩

private theorem veluDenPoly_logDeriv_identities (S : Finset Ω) {x : Ω} (hx : x ∉ S) :
    let P := veluDenPoly S
    P.derivative.eval x / P.eval x = ∑ a ∈ S, 1 / (x - a) ∧
    (P.derivative.eval x ^ 2 - P.eval x * P.derivative.derivative.eval x) / P.eval x ^ 2 =
      ∑ a ∈ S, 1 / (x - a) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp [veluDenPoly]
  | @insert a S ha ih =>
    have hxa : x ≠ a := fun h ↦ hx (h ▸ Finset.mem_insert_self a S)
    have hxS : x ∉ S := fun h ↦ hx (Finset.mem_insert_of_mem h)
    have hsub_ne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have hPS_ne : (veluDenPoly S).eval x ≠ 0 := veluDenPoly_eval_ne_zero hxS
    obtain ⟨ih1, ih2⟩ := ih hxS
    dsimp only at ih1 ih2 ⊢
    have hP_ins := veluDenPoly_insert ha
    have hd1 : (veluDenPoly (insert a S)).derivative =
        veluDenPoly S + (X - C a) * (veluDenPoly S).derivative := by
      rw [hP_ins, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    have hd2 : (veluDenPoly (insert a S)).derivative.derivative =
        2 * (veluDenPoly S).derivative +
          (X - C a) * (veluDenPoly S).derivative.derivative := by
      rw [hd1, derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, one_mul]
      ring
    have hev0 : (veluDenPoly (insert a S)).eval x = (x - a) * (veluDenPoly S).eval x := by
      rw [hP_ins, eval_mul, eval_sub, eval_X, eval_C]
    have hev1 : (veluDenPoly (insert a S)).derivative.eval x =
        (veluDenPoly S).eval x + (x - a) * (veluDenPoly S).derivative.eval x := by
      rw [hd1, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    have hev2 : (veluDenPoly (insert a S)).derivative.derivative.eval x =
        2 * (veluDenPoly S).derivative.eval x +
          (x - a) * (veluDenPoly S).derivative.derivative.eval x := by
      rw [hd2, eval_add, eval_mul, eval_ofNat, eval_mul, eval_sub, eval_X, eval_C]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih1, ← ih2, hev0, hev1, hev2]
    refine ⟨?_, ?_⟩
    · field_simp [hsub_ne, hPS_ne]; ring
    · field_simp [hsub_ne, hPS_ne]; ring

/-- Quadratic CM multiplier `α = (u₀ + v₀ s) / 2` attached to `cert : OddVeluKernelCert`. -/
def certAlpha (cert : OddVeluKernelCert) {F : Type*} [Field F] (s : F) : F :=
  ((cert.u₀ : F) + (cert.v₀ : F) * s) / 2

theorem certAlpha_quad_and_ne_zero (cert : OddVeluKernelCert) {F : Type*} [Field F] [CharZero F]
    {s : F} (hs : s ^ 2 = (cert.d_sq : F)) :
    (certAlpha cert s) ^ 2 - (cert.t_tr : F) * certAlpha cert s + (cert.q_norm : F) = 0 ∧
      certAlpha cert s ≠ 0 :=
  cert.hα_quad hs

theorem map_certAlpha (cert : OddVeluKernelCert) {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) (s : F₁) :
    f (certAlpha cert s) = certAlpha cert (f s) := by
  unfold certAlpha
  simp [map_div₀]

/-- Kohel numerator polynomial `N_X(X)` such that `veluX S A₀ B₀ x = N_X(x) / H(x)²` whenever
`H = cert.hPoly s = veluDenPoly S`. -/
def kohelXNum (cert : OddVeluKernelCert) {F : Type*} [Field F] (s : F) : F[X] :=
  let H := cert.hPoly s
  let c₁ : F := (cert.c₁_u : F) + (cert.c₁_v : F) * s
  (C (cert.q_norm : F) * X + C (2 * c₁)) * H ^ 2 -
    (C 6 * X ^ 2 + C (2 * (cert.A₀ : F))) * H * H.derivative +
    C 4 * (X ^ 3 + C (cert.A₀ : F) * X + C (cert.B₀ : F)) *
      (H.derivative ^ 2 - H * H.derivative.derivative)

/-- Kohel derivative numerator polynomial `N_Y(X) = N_X'(X) H(X) - 2 N_X(X) H'(X)` such that
`d/dx (N_X(x) / H(x)²) = N_Y(x) / H(x)³`. -/
def kohelYNum (cert : OddVeluKernelCert) {F : Type*} [Field F] (s : F) : F[X] :=
  let H := cert.hPoly s
  let NX := kohelXNum cert s
  NX.derivative * H - C 2 * NX * H.derivative

theorem kohelXNum_map (cert : OddVeluKernelCert) {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) (s : F₁) :
    (kohelXNum cert s).map f = kohelXNum cert (f s) := by
  unfold kohelXNum
  dsimp only
  have hH : (cert.hPoly s).map f = cert.hPoly (f s) := cert.hPoly_map f s
  have hd1 : (cert.hPoly s).derivative.map f = (cert.hPoly (f s)).derivative := by
    rw [← Polynomial.derivative_map, hH]
  have hd2 : (cert.hPoly s).derivative.derivative.map f =
      (cert.hPoly (f s)).derivative.derivative := by
    rw [← Polynomial.derivative_map, hd1]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_natCast, Polynomial.map_intCast,
    Polynomial.map_ofNat, map_mul, map_add, map_ratCast, map_intCast, map_ofNat, hH, hd1, hd2]

theorem kohelYNum_map (cert : OddVeluKernelCert) {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) (s : F₁) :
    (kohelYNum cert s).map f = kohelYNum cert (f s) := by
  unfold kohelYNum
  dsimp only
  have hH : (cert.hPoly s).map f = cert.hPoly (f s) := cert.hPoly_map f s
  have hNX : (kohelXNum cert s).map f = kohelXNum cert (f s) := kohelXNum_map cert f s
  have hdH : (cert.hPoly s).derivative.map f = (cert.hPoly (f s)).derivative := by
    rw [← Polynomial.derivative_map, hH]
  have hdNX : (kohelXNum cert s).derivative.map f = (kohelXNum cert (f s)).derivative := by
    rw [← Polynomial.derivative_map, hNX]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_ofNat,
    map_ofNat, hH, hNX, hdH, hdNX]

/-- Whenever `S : Finset Ω` satisfies `S.card = cert.m` and `veluDenPoly S = cert.hPoly s`
(`s² = cert.d_sq`), `veluA`, `veluB`, and `veluX` match `α⁴ A₀`, `α⁶ B₀`, and
`kohelXNum.eval x / (cert.hPoly s).eval x ^ 2`. -/
theorem velu_identities_of_veluDenPoly_eq (cert : OddVeluKernelCert)
    {s : Ω} (hs : s ^ 2 = (cert.d_sq : Ω))
    {S : Finset Ω} (hcard : S.card = cert.m) (hden : veluDenPoly S = cert.hPoly s) :
    veluA S (cert.A₀ : Ω) = (certAlpha cert s) ^ 4 * (cert.A₀ : Ω) ∧
    veluB S (cert.A₀ : Ω) (cert.B₀ : Ω) = (certAlpha cert s) ^ 6 * (cert.B₀ : Ω) ∧
    ∀ {x : Ω}, x ∉ S →
      veluX S (cert.A₀ : Ω) (cert.B₀ : Ω) x =
        (kohelXNum cert s).eval x / ((cert.hPoly s).eval x) ^ 2 := by
  obtain ⟨hp1, hp2, hp3⟩ := veluDenPoly_newton_power_sums S
  obtain ⟨ht1, ht2, ht3⟩ := cert.hPoly_top_coeffs s
  have hm1 : 1 ≤ cert.m := cert.hm_pos
  have he1 : topElemSym S 1 = (cert.c₁_u : Ω) + (cert.c₁_v : Ω) * s := by
    unfold topElemSym
    rw [hcard, if_pos hm1, hden, ht1]
  have he2 : topElemSym S 2 = (cert.c₂_u : Ω) + (cert.c₂_v : Ω) * s := by
    unfold topElemSym
    rw [hcard]
    by_cases h2 : 2 ≤ cert.m
    · rw [if_pos h2, hden]; simpa [h2] using ht2
    · rw [if_neg h2]; simpa [h2] using ht2.symm
  have he3 : topElemSym S 3 = (cert.c₃_u : Ω) + (cert.c₃_v : Ω) * s := by
    unfold topElemSym
    rw [hcard]
    by_cases h3 : 3 ≤ cert.m
    · rw [if_pos h3, hden]; simpa [h3] using ht3
    · rw [if_neg h3]; simpa [h3] using ht3.symm
  obtain ⟨hvA, hvB⟩ := cert.hVeluAB hs
  dsimp only at hvA hvB
  refine ⟨?_, ?_, ?_⟩
  · unfold veluA veluSumV veluVx certAlpha
    have hsum : (∑ a ∈ S, (6 * a ^ 2 + 2 * (cert.A₀ : Ω))) =
        6 * (∑ a ∈ S, a ^ 2) + 2 * (cert.m : Ω) * (cert.A₀ : Ω) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    rw [hsum, hp2, he1, he2]
    exact hvA
  · unfold veluB veluSumW veluUx veluVx certAlpha
    have hsum : (∑ a ∈ S, (4 * (a ^ 3 + (cert.A₀ : Ω) * a + (cert.B₀ : Ω)) +
          a * (6 * a ^ 2 + 2 * (cert.A₀ : Ω)))) =
        10 * (∑ a ∈ S, a ^ 3) + 6 * (cert.A₀ : Ω) * (∑ a ∈ S, a) +
          4 * (cert.m : Ω) * (cert.B₀ : Ω) := by
      have hrew : ∀ a : Ω,
          4 * (a ^ 3 + (cert.A₀ : Ω) * a + (cert.B₀ : Ω)) +
            a * (6 * a ^ 2 + 2 * (cert.A₀ : Ω)) =
          10 * a ^ 3 + 6 * (cert.A₀ : Ω) * a + 4 * (cert.B₀ : Ω) := fun _ ↦ by ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard,
        nsmul_eq_mul]
      ring
    rw [hsum, hp3, hp1, he1, he2, he3]
    exact hvB
  · intro x hx
    have hH_ne : (cert.hPoly s).eval x ≠ 0 := by
      rw [← hden]; exact veluDenPoly_eval_ne_zero hx
    obtain ⟨hld1, hld2⟩ := veluDenPoly_logDeriv_identities S hx
    dsimp only at hld1 hld2
    rw [hden] at hld1 hld2
    unfold veluX veluVx veluUx kohelXNum
    have hterm : ∀ a ∈ S,
        (6 * a ^ 2 + 2 * (cert.A₀ : Ω)) / (x - a) +
          4 * (a ^ 3 + (cert.A₀ : Ω) * a + (cert.B₀ : Ω)) / (x - a) ^ 2 =
        2 * (x - a) - (6 * x ^ 2 + 2 * (cert.A₀ : Ω)) * (1 / (x - a)) +
          4 * (x ^ 3 + (cert.A₀ : Ω) * x + (cert.B₀ : Ω)) * (1 / (x - a) ^ 2) := by
      intro a haS
      have hsub : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ haS)
      field_simp [hsub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, hcard, nsmul_eq_mul, hp1, he1, ← hld1, ← hld2]
    have hq_cast : (cert.q_norm : Ω) = 2 * (cert.m : Ω) + 1 := by
      rw [cert.hq_eq]; push_cast; ring
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_natCast,
      eval_intCast, eval_ofNat]
    rw [hq_cast]
    field_simp [hH_ne]
    ring

end NewtonAndKohelIdentities

end TruthMines.Results.AllRationalCmBsdRegulator

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.EllipticHeightMatrixIndependence.Statement
import TruthMines.Results.EllipticHeightMatrixIndependence.PairwiseHeisenbergIsolation
import TruthMines.UniversalBsdRegulatorAndPeriods.UniversalRegulatorAndHeightTranscendence
import TruthMines.UniversalBsdRegulatorAndPeriods.RealGaugeComparison
import TruthMines.NumberFieldBsdRegulatorAndPeriods.Main
import TruthMines.NumberFieldBsdRegulatorAndPeriods.ComplexGaugeComparison
import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.PeriodScaling
import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.TwoDescent

/-!
# Solution: Full Joint Algebraic Independence of the Elliptic Néron–Tate Height Pairing Matrix and Archimedean Periods Over `ℚ`

Proves the two exported claims of `TruthMines.Results.EllipticHeightMatrixIndependence.Statement`:

1. `rationalHeightMatrixPeriodPiAlgebraicIndependence`:
   `Claim.rationalHeightMatrixPeriodPiAlgebraicIndependence`, establishing `(r (r + 1) / 2 + 2)`-tuple
   algebraic independence over `ℚ` of `(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal`,
   `Real.pi`, and all `r (r + 1) / 2` upper-triangular entries `numberFieldBsdHeightMatrix W P i j`
   (`i ≤ j`) for every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every
   `ℤ`-linearly independent `P : Fin r → W.toAffine.Point`.
2. `multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence`:
   `Claim.multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence`, establishing
   `(r (r + 1) / 2 + 3)`-tuple algebraic independence over `ℚ` adjoining the complex 2-dimensional
   covolume period `(complexGaugeMeasure (W.map (algebraMap ℚ ℂ)) Set.univ).toReal` across all
   rational elliptic curves having a prime `p` with `1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`.

Also includes two `private` machine-checked rank-`2` non-vacuity witnesses via 2-descent
(`TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.TwoDescent`) and 2-adic formal-disk
torsion-freeness:
* `nonvacuity_cm_E34_rank2_fiveTuple_independent` on the unsplit rank-`2` CM congruent-number curve
  `E₃₄ : y² = x³ - 1156 x` (`j = 1728`) at `P₁ = (-16, 120), P₂ = (-2, 48)`, establishing
  transcendence degree `5` for `(Ω_{E₃₄}, π, 2 ĥ(P₁), ⟨P₁, P₂⟩, 2 ĥ(P₂))` and transcendence (in
  particular non-vanishing) of the off-diagonal pairing `⟨P₁, P₂⟩`;
* `nonvacuity_mult_split_rank2_sixTuple_independent` on the potentially multiplicative curve
  `W_mult : y² = x³ - 73 x + 72` (`j = 672221376 / 354025`, `1 < ‖j‖₅`) at `P₁ = (-8, 12),
  P₂ = (-1, 12)`, establishing transcendence degree `6` for
  `(Ω_{W_mult}, Ω_ℂ(W_mult), π, 2 ĥ(P₁), ⟨P₁, P₂⟩, 2 ĥ(P₂))`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.EllipticHeightMatrixIndependence

open Matrix WeierstrassCurve WeierstrassCurve.Affine Complex MvPolynomial
open scoped BigOperators
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.SingleFold.Descent
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods
open TruthMines.NumberFieldBsdRegulatorAndPeriods

/-! ## Section 1: Base Period Tuples and Quadratic-Twist Period Scaling (`r = 0` and Base Step) -/

section BasePeriodTuples

private def pointEquivOfEqQ {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private theorem bsdHeightMatrix_of_eqQ {W₁ W₂ : WeierstrassCurve ℚ}
    [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic] (h : W₁ = W₂)
    {r : ℕ} (Q : Fin r → W₁.toAffine.Point) :
    bsdHeightMatrix W₁ Q = bsdHeightMatrix W₂ (fun i ↦ pointEquivOfEqQ h (Q i)) := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

private theorem linearIndependent_fin_one_of_not_isOfFinAddOrderQ
    {A : Type*} [AddCommGroup A] {P : A} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (![P] : Fin 1 → A) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hg ⊢
  by_contra hg0
  have hnsmul : (g 0).natAbs • P = 0 := by
    rcases Int.natAbs_eq (g 0) with hpos | hneg
    · have h1 : ((g 0).natAbs : ℤ) • P = 0 := hpos ▸ hg
      simpa [natCast_zsmul] using h1
    · have h1 : -(((g 0).natAbs : ℤ) • P) = 0 := by
        rw [← neg_smul, ← hneg]; exact hg
      simpa [natCast_zsmul] using neg_eq_zero.mp h1
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨(g 0).natAbs, Int.natAbs_pos.mpr hg0, hnsmul⟩)

/-- Quadratic-root scaling of the first coordinate in a 2-variable `ℚ`-algebraically independent
tuple: if `![y, z]` is algebraically independent over `ℚ` and `s ^ 2 = (q : ℝ)` (`q : ℚ`, `q ≠ 0`),
then `![s * y, z]` is algebraically independent over `ℚ`. -/
private theorem algebraicIndependent_fin2_of_sqrt_rat_mul
    {q : ℚ} (hq : q ≠ 0) {s y z : ℝ} (hs : s ^ 2 = (q : ℝ))
    (hAI : AlgebraicIndependent ℚ ![y, z]) :
    AlgebraicIndependent ℚ ![s * y, z] := by
  classical
  rw [algebraicIndependent_iff]
  intro f hf
  let R₁ := MvPolynomial (Fin 1) ℚ
  let P : Polynomial R₁ := MvPolynomial.finSuccEquiv ℚ 1 f
  let N_d : ℕ := P.natDegree + 1
  let P_ev : Polynomial R₁ :=
    ∑ k ∈ Finset.range N_d, Polynomial.C (P.coeff (2 * k)) * Polynomial.X ^ k
  let P_od : Polynomial R₁ :=
    ∑ k ∈ Finset.range N_d, Polynomial.C (P.coeff (2 * k + 1)) * Polynomial.X ^ k
  have hsum_comp : ∀ (S : Finset ℕ) (g : ℕ → Polynomial R₁) (Q : Polynomial R₁),
      (∑ k ∈ S, g k).comp Q = ∑ k ∈ S, (g k).comp Q := by
    intro S g Q
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]
  have hP_split : P = P_ev.comp (Polynomial.X ^ 2) + Polynomial.X * P_od.comp (Polynomial.X ^ 2) := by
    refine Polynomial.ext fun d ↦ ?_
    have hcoeff_ev : ∀ m : ℕ,
        (P_ev.comp (Polynomial.X ^ 2)).coeff m =
          if m % 2 = 0 then P.coeff m else 0 := by
      intro m
      dsimp [P_ev]
      rw [hsum_comp, Polynomial.finsetSum_coeff]
      by_cases hm_even : m % 2 = 0
      · simp only [hm_even, ↓reduceIte]
        let k₀ := m / 2
        have hk₀ : 2 * k₀ = m := by dsimp [k₀]; omega
        by_cases hk_lt : k₀ < N_d
        · rw [Finset.sum_eq_single k₀]
          · simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
              Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              hk₀, ↓reduceIte, mul_one]
          · intro b _ hbk
            have hne : m ≠ 2 * b := by omega
            simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
              Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr hk_lt))
        · have hm_gt : P.natDegree < m := by dsimp [N_d, k₀] at hk_lt; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb_lt : b < N_d := Finset.mem_range.mp hb
          have hne : m ≠ 2 * b := by dsimp [N_d, k₀] at hk_lt hb_lt; omega
          simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · simp only [hm_even, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : m ≠ 2 * b := by omega
        simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    have hcoeff_od : ∀ m : ℕ,
        (Polynomial.X * P_od.comp (Polynomial.X ^ 2)).coeff m =
          if m % 2 = 1 then P.coeff m else 0 := by
      intro m
      rcases m with _ | m'
      · simp
      · rw [Polynomial.coeff_X_mul]
        dsimp [P_od]
        rw [hsum_comp, Polynomial.finsetSum_coeff]
        by_cases hm_odd : (m' + 1) % 2 = 1
        · simp only [hm_odd, ↓reduceIte]
          let k₀ := m' / 2
          have hk₀ : 2 * k₀ = m' := by dsimp [k₀]; omega
          by_cases hk_lt : k₀ < N_d
          · rw [Finset.sum_eq_single k₀]
            · simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
                Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                hk₀, ↓reduceIte, mul_one]
            · intro b _ hbk
              have hne : m' ≠ 2 * b := by omega
              simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
                Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            · intro hnot
              exact False.elim (hnot (Finset.mem_range.mpr hk_lt))
          · have hm_gt : P.natDegree < m' + 1 := by dsimp [N_d, k₀] at hk_lt; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt]
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            have hb_lt : b < N_d := Finset.mem_range.mp hb
            have hne : m' ≠ 2 * b := by dsimp [N_d, k₀] at hk_lt hb_lt; omega
            simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
              Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · simp only [hm_odd, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : m' ≠ 2 * b := by omega
          simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    rw [Polynomial.coeff_add, hcoeff_ev d, hcoeff_od d]
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · simp [h0]
    · simp [h1]
  have hfinSucc_eval : ∀ (w : ℝ) (g : MvPolynomial (Fin 2) ℚ),
      Polynomial.eval w
        ((MvPolynomial.finSuccEquiv ℚ 1 g).map
          (MvPolynomial.aeval ![z] : R₁ →ₐ[ℚ] ℝ).toRingHom) =
        MvPolynomial.aeval ![w, z] g := by
    intro w g
    let evRHS : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ :=
      { toRingHom := (Polynomial.evalRingHom w).comp
          ((Polynomial.mapRingHom (MvPolynomial.aeval ![z] : R₁ →ₐ[ℚ] ℝ).toRingHom).comp
            (MvPolynomial.finSuccEquiv ℚ 1).toAlgHom.toRingHom)
        commutes' := fun c ↦ by
          change Polynomial.eval w (Polynomial.map (MvPolynomial.aeval ![z]).toRingHom
            ((MvPolynomial.finSuccEquiv ℚ 1).toAlgHom (algebraMap ℚ _ c))) = algebraMap ℚ ℝ c
          rw [AlgHom.commutes]
          change Polynomial.eval w (Polynomial.map (MvPolynomial.aeval ![z]).toRingHom
            (Polynomial.C (MvPolynomial.C c))) = algebraMap ℚ ℝ c
          rw [Polynomial.map_C, Polynomial.eval_C]
          exact (MvPolynomial.aeval ![z]).commutes c }
    have hhom_eq : evRHS = MvPolynomial.aeval ![w, z] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change Polynomial.eval w (Polynomial.map (MvPolynomial.aeval ![z]).toRingHom
          (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X 0))) = _
        rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
          MvPolynomial.aeval_X]
        rfl
      · change Polynomial.eval w (Polynomial.map (MvPolynomial.aeval ![z]).toRingHom
          (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ 0)))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
          MvPolynomial.aeval_X]
        exact MvPolynomial.aeval_X ![z] 0
    exact DFunLike.congr_fun hhom_eq g
  let φ_z : R₁ →+* ℝ := (MvPolynomial.aeval ![z] : R₁ →ₐ[ℚ] ℝ).toRingHom
  have hP_at_sy : Polynomial.eval (s * y) (P.map φ_z) = 0 := by
    change Polynomial.eval (s * y)
      ((MvPolynomial.finSuccEquiv ℚ 1 f).map (MvPolynomial.aeval ![z] : R₁ →ₐ[ℚ] ℝ).toRingHom) = 0
    rw [hfinSucc_eval (s * y) f]
    exact hf
  let G : Polynomial R₁ := P_ev ^ 2 - Polynomial.X * P_od ^ 2
  let q_R₁ : R₁ := MvPolynomial.C q
  let H : Polynomial R₁ := G.comp (Polynomial.C q_R₁ * Polynomial.X ^ 2)
  let F : MvPolynomial (Fin 2) ℚ := (MvPolynomial.finSuccEquiv ℚ 1).symm H
  have hF_eval : MvPolynomial.aeval ![y, z] F = 0 := by
    rw [← hfinSucc_eval y F, (MvPolynomial.finSuccEquiv ℚ 1).apply_symm_apply]
    change Polynomial.eval y (H.map φ_z) = 0
    dsimp [H]
    rw [Polynomial.map_comp, Polynomial.eval_comp]
    have harg : Polynomial.eval y ((Polynomial.C q_R₁ * Polynomial.X ^ 2).map φ_z) =
        (s * y) ^ 2 := by
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hφq : φ_z q_R₁ = (q : ℝ) := MvPolynomial.aeval_C ![z] q
      rw [hφq, ← hs]
      ring
    rw [harg]
    set A_val := Polynomial.eval ((s * y) ^ 2) (P_ev.map φ_z)
    set B_val := Polynomial.eval ((s * y) ^ 2) (P_od.map φ_z)
    have hsum0 : A_val + (s * y) * B_val = 0 := by
      have hp := hP_at_sy
      rw [hP_split] at hp
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp, A_val, B_val] using hp
    dsimp [G]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X]
    change A_val ^ 2 - (s * y) ^ 2 * B_val ^ 2 = 0
    linear_combination (A_val - (s * y) * B_val) * hsum0
  have hF0 : F = 0 := algebraicIndependent_iff.mp hAI F hF_eval
  have hH0 : H = 0 := by
    have h1 := congrArg (MvPolynomial.finSuccEquiv ℚ 1) hF0
    rwa [(MvPolynomial.finSuccEquiv ℚ 1).apply_symm_apply, map_zero] at h1
  have hq_R₁_ne : q_R₁ ≠ 0 := by
    intro h0
    exact hq (MvPolynomial.C_injective (Fin 1) ℚ (h0.trans (map_zero _).symm))
  have hG0 : G = 0 := by
    refine Polynomial.ext fun d ↦ ?_
    rw [Polynomial.coeff_zero]
    have hc := congrArg (fun p : Polynomial R₁ ↦ p.coeff (2 * d)) hH0
    rw [Polynomial.coeff_zero] at hc
    dsimp [H] at hc
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff] at hc
    by_cases hd_supp : d ∈ G.support
    · rw [Finset.sum_eq_single d] at hc
      · rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
        simp only [↓reduceIte, mul_one] at hc
        exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero d hq_R₁_ne)
      · intro b _ hbd
        have hne : 2 * d ≠ 2 * b := by omega
        rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot
        exact False.elim (hnot hd_supp)
    · exact Polynomial.notMem_support_iff.mp hd_supp
  have hsq_eq : P_ev ^ 2 = Polynomial.X * P_od ^ 2 := sub_eq_zero.mp hG0
  have hPod0 : P_od = 0 := by
    by_contra hPod_ne
    have hPod2_ne : P_od ^ 2 ≠ 0 := pow_ne_zero 2 hPod_ne
    have hXPod2_ne : Polynomial.X * P_od ^ 2 ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero hPod2_ne
    have hPev2_ne : P_ev ^ 2 ≠ 0 := by rwa [hsq_eq]
    have hPev_ne : P_ev ≠ 0 := fun h0 ↦ hPev2_ne (by rw [h0, zero_pow two_ne_zero])
    have hdeg_lhs : (P_ev ^ 2).natDegree = 2 * P_ev.natDegree := Polynomial.natDegree_pow P_ev 2
    have hdeg_rhs : (Polynomial.X * P_od ^ 2).natDegree = 2 * P_od.natDegree + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hPod2_ne, Polynomial.natDegree_X,
        Polynomial.natDegree_pow P_od 2]
      omega
    have hdeg_eq := congrArg Polynomial.natDegree hsq_eq
    rw [hdeg_lhs, hdeg_rhs] at hdeg_eq
    omega
  rw [hPod0, zero_pow two_ne_zero, mul_zero] at hsq_eq
  have hPev0 : P_ev = 0 := eq_zero_of_pow_eq_zero hsq_eq
  have hP0 : P = 0 := by rw [hP_split, hPev0, hPod0]; simp
  exact (MvPolynomial.finSuccEquiv ℚ 1).injective (hP0.trans (map_zero _).symm)

/-- Positive quadratic-twist scaling of `realPeriod` on integral short Weierstrass models:
for `0 < D`, `realPeriod (shortWeierstrassCurve A B) = √D * realPeriod (shortWeierstrassCurve (A D²) (B D³))`. -/
private theorem realPeriod_shortIntegral_quadraticTwist_pos (A B D : ℤ) (hD_pos : 0 < D) :
    realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) =
      Real.sqrt (D : ℝ) *
        realPeriod (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)) := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_D := shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD_pos
  let s : ℝ := Real.sqrt (D : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hDR_pos
  have hs_sq : s ^ 2 = (D : ℝ) := Real.sq_sqrt hDR_pos.le
  let C_R : VariableChange ℝ := ⟨Units.mk0 s⁻¹ (inv_ne_zero hs_pos.ne'), 0, 0, 0⟩
  have hu_inv : ((C_R.u⁻¹ : ℝˣ) : ℝ) = s := by
    rw [Units.val_inv_eq_inv_val]; dsimp [C_R]; exact inv_inv s
  have hsmul_R : C_R • (E.map (algebraMap ℚ ℝ)) = E_D.map (algebraMap ℚ ℝ) := by
    have hs4 : s ^ 4 = (D : ℝ) ^ 2 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (D : ℝ) ^ 2 := by rw [hs_sq]
    have hs6 : s ^ 6 = (D : ℝ) ^ 3 := by calc s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (D : ℝ) ^ 3 := by rw [hs_sq]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · rw [variableChange_a₁, hu_inv]; simp [C_R, E, E_D, shortWeierstrassCurve]
    · rw [variableChange_a₂, hu_inv]; simp [C_R, E, E_D, shortWeierstrassCurve]
    · rw [variableChange_a₃, hu_inv]; simp [C_R, E, E_D, shortWeierstrassCurve]
    · rw [variableChange_a₄, hu_inv]
      simp only [C_R, E, E_D, shortWeierstrassCurve, WeierstrassCurve.map, map_zero, map_intCast]
      push_cast; rw [hs4]; ring
    · rw [variableChange_a₆, hu_inv]
      simp only [C_R, E, E_D, shortWeierstrassCurve, WeierstrassCurve.map, map_zero, map_intCast]
      push_cast; rw [hs6]; ring
  have hscale := realCompletedSquareIntegral_variableChange (E.map (algebraMap ℚ ℝ)) C_R
  rw [hsmul_R] at hscale
  have hPsi_eq : ∀ V : WeierstrassCurve ℚ,
      (∫ x in {x : ℝ | 0 < (V.map (algebraMap ℚ ℝ)).Ψ₂Sq.eval x},
        2 / Real.sqrt ((V.map (algebraMap ℚ ℝ)).Ψ₂Sq.eval x)) = realPeriod V := by
    intro V
    have hC : ∀ x : ℝ, (V.map (algebraMap ℚ ℝ)).Ψ₂Sq.eval x = realCubic V x := by
      intro x; simp [WeierstrassCurve.Ψ₂Sq, realCubic]
    simp_rw [hC]; rfl
  rw [hPsi_eq E_D, hPsi_eq E] at hscale
  have habs : |(C_R.u : ℝ)| = s⁻¹ := by
    dsimp [C_R]; exact abs_of_pos (inv_pos.mpr hs_pos)
  rw [habs] at hscale
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]

/-- Unconditional 2-tuple algebraic independence `AlgebraicIndependent ℚ ![realPeriod W, Real.pi]`
for **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), including rank-`0` curves. -/
private theorem algebraicIndependent_realPeriod_pi_all
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    AlgebraicIndependent ℚ ![realPeriod W, Real.pi] := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  have hEllE : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hq0 : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 : ℚ) = 0 := by exact_mod_cast h0
    apply hEllE.1.ne_zero
    dsimp [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -16 * hq0
  obtain ⟨D, hD_pos, hEllD, P_D, hPD_inf⟩ :=
    exists_positive_quadratic_twist_nonTorsion A B hΔ_ne0
  let E_D := shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)
  let _ : E_D.IsElliptic := hEllD
  have hAI_3 := algebraicIndependent_realPeriod_pi_bsdRegulator E_D Nat.one_pos
    (linearIndependent_fin_one_of_not_isOfFinAddOrderQ hPD_inf)
  have hAI_ED : AlgebraicIndependent ℚ ![realPeriod E_D, Real.pi] := by
    have hcomp : (![realPeriod E_D, Real.pi] : Fin 2 → ℝ) =
        ![realPeriod E_D, Real.pi, bsdRegulator E_D ![P_D]] ∘ Fin.castSucc := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact hAI_3.comp Fin.castSucc (Fin.castSucc_injective 2)
  have hD_rat_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  have hs_sq : (Real.sqrt (D : ℝ)) ^ 2 = ((D : ℚ) : ℝ) := by
    rw [Rat.cast_intCast]
    exact Real.sq_sqrt (by positivity)
  have hAI_E : AlgebraicIndependent ℚ ![realPeriod E, Real.pi] := by
    rw [realPeriod_shortIntegral_quadraticTwist_pos A B D hD_pos]
    exact algebraicIndependent_fin2_of_sqrt_rat_mul hD_rat_ne hs_sq hAI_ED
  let u_abs : ℚ := |(C.u : ℚ)|
  have hu_ne : u_abs ≠ 0 := abs_ne_zero.mpr C.u.ne_zero
  have hper_E : realPeriod E = (u_abs : ℝ) * realPeriod W := by
    calc realPeriod E = realPeriod (C • W) := by rw [hEq]
      _ = |((C.u : ℚ) : ℝ)| * realPeriod W := realPeriod_variableChange C W
      _ = (u_abs : ℝ) * realPeriod W := by dsimp [u_abs]; rw [Rat.cast_abs]
  have hAI_W := algebraicIndependent_scale_rat hAI_E ![u_abs⁻¹, 1]
    (fun i ↦ by fin_cases i; exact inv_ne_zero hu_ne; exact one_ne_zero)
  have heq_W : (fun i : Fin 2 ↦ (![u_abs⁻¹, 1] i : ℝ) * ![realPeriod E, Real.pi] i) =
      ![realPeriod W, Real.pi] := by
    ext i; fin_cases i
    · dsimp
      rw [hper_E, Rat.cast_inv, inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hu_ne)]
    · simp
  rwa [heq_W] at hAI_W

/-- Unconditional 3-tuple algebraic independence
`AlgebraicIndependent ℚ ![realPeriod W, complexPeriod W, Real.pi]` for **every** rational elliptic
curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) having a prime `p` with
`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`, including rank-`0` curves. -/
private theorem algebraicIndependent_realPeriod_complexPeriod_pi_mult
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖) :
    AlgebraicIndependent ℚ ![realPeriod W, complexPeriod W, Real.pi] := by
  classical
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  have hE_mult : 1 < ‖(E.map (algebraMap ℚ ℚ_[p])).j‖ := by
    rw [WeierstrassCurve.map_j, shortIntegralModel_j W, ← WeierstrassCurve.map_j]
    exact hW_mult
  have hEllE : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hq0 : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 : ℚ) = 0 := by exact_mod_cast h0
    apply hEllE.1.ne_zero
    dsimp [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -16 * hq0
  obtain ⟨D, hD_pos, hEllD, P_D, hPD_inf⟩ :=
    exists_positive_quadratic_twist_nonTorsion A B hΔ_ne0
  let E_D := shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)
  let _ : E_D.IsElliptic := hEllD
  let s_C : ℂ := (Real.sqrt (D : ℝ) : ℂ)
  have hs_C_sq : s_C ^ 2 = (D : ℂ) := by
    dsimp [s_C]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_intCast]
  have hs_int : IsIntegral ℚ s_C := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (D : ℚ), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C (D : ℚ) two_ne_zero
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp [hs_C_sq]
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({s_C} : Set ℂ)
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hs_int
  let _ : NumberField K := ⟨⟩
  let s_K : K := ⟨s_C, IntermediateField.mem_adjoin_simple_self ℚ s_C⟩
  have hs_K_sq : s_K ^ 2 = (D : K) := Subtype.ext (by change s_C ^ 2 = (D : ℂ); exact hs_C_sq)
  have hs_K_ne : s_K ≠ 0 := by
    intro h0
    have hD0 : (D : K) = 0 := by rw [← hs_K_sq, h0, zero_pow two_ne_zero]
    exact hD_pos.ne' (Int.cast_eq_zero.mp hD0)
  let C_K : VariableChange K := ⟨Units.mk0 s_K⁻¹ (inv_ne_zero hs_K_ne), 0, 0, 0⟩
  have hu_inv : ((C_K.u⁻¹ : Kˣ) : K) = s_K := by
    rw [Units.val_inv_eq_inv_val]; dsimp [C_K]; exact inv_inv s_K
  have hsmul_K : C_K • (E.baseChange K) = E_D.baseChange K := by
    have hs4 : s_K ^ 4 = (D : K) ^ 2 := by calc s_K ^ 4 = (s_K ^ 2) ^ 2 := by ring
      _ = (D : K) ^ 2 := by rw [hs_K_sq]
    have hs6 : s_K ^ 6 = (D : K) ^ 3 := by calc s_K ^ 6 = (s_K ^ 2) ^ 3 := by ring
      _ = (D : K) ^ 3 := by rw [hs_K_sq]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · rw [variableChange_a₁, hu_inv]
      simp [C_K, E, E_D, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · rw [variableChange_a₂, hu_inv]
      simp [C_K, E, E_D, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · rw [variableChange_a₃, hu_inv]
      simp [C_K, E, E_D, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · rw [variableChange_a₄, hu_inv]
      simp only [C_K, E, E_D, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero, map_intCast]
      push_cast; rw [hs4]; ring
    · rw [variableChange_a₆, hu_inv]
      simp only [C_K, E, E_D, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero, map_intCast]
      push_cast; rw [hs6]; ring
  let P_EDK : (E_D.baseChange K).toAffine.Point := toBaseChangePoint E_D K P_D
  have hP_EDK_inf : ¬ IsOfFinAddOrder P_EDK := by
    intro hfin
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine hPD_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
    apply toBaseChangePoint_injective E_D K
    rw [map_nsmul, hn0, map_zero]
  let e_pt : (E_D.baseChange K).toAffine.Point ≃+ (C_K • (E.baseChange K)).toAffine.Point :=
    hsmul_K ▸ AddEquiv.refl _
  let P_CK : (C_K • (E.baseChange K)).toAffine.Point := e_pt P_EDK
  have hP_CK_inf : ¬ IsOfFinAddOrder P_CK := by
    intro hfin
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine hP_EDK_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
    apply e_pt.injective
    rw [map_nsmul, hn0, map_zero]
  have hAI_4 :=
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange
      E p hE_mult K C_K Nat.one_pos (linearIndependent_fin_one_of_not_isOfFinAddOrderQ hP_CK_inf)
  have hAI_E : AlgebraicIndependent ℚ ![realPeriod E, complexPeriod E, Real.pi] := by
    have hcomp : (![realPeriod E, complexPeriod E, Real.pi] : Fin 3 → ℝ) =
        ![realPeriod E, complexPeriod E, Real.pi,
          numberFieldBsdRegulator (C_K • (E.baseChange K)) ![P_CK]] ∘ Fin.castSucc := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact hAI_4.comp Fin.castSucc (Fin.castSucc_injective 3)
  let u_abs : ℚ := |(C.u : ℚ)|
  let u_sq : ℚ := (C.u : ℚ) ^ 2
  have hu_abs_ne : u_abs ≠ 0 := abs_ne_zero.mpr C.u.ne_zero
  have hu_sq_ne : u_sq ≠ 0 := pow_ne_zero 2 C.u.ne_zero
  have hper_E : realPeriod E = (u_abs : ℝ) * realPeriod W := by
    calc realPeriod E = realPeriod (C • W) := by rw [hEq]
      _ = |((C.u : ℚ) : ℝ)| * realPeriod W := realPeriod_variableChange C W
      _ = (u_abs : ℝ) * realPeriod W := by dsimp [u_abs]; rw [Rat.cast_abs]
  have hcomp_E : complexPeriod E = (u_sq : ℝ) * complexPeriod W := by
    calc complexPeriod E = complexPeriod (C • W) := by rw [hEq]
      _ = ((C.u : ℚ) : ℝ) ^ 2 * complexPeriod W := complexPeriod_variableChange C W
      _ = (u_sq : ℝ) * complexPeriod W := by dsimp [u_sq]; push_cast; rfl
  have hAI_W := algebraicIndependent_scale_rat hAI_E ![u_abs⁻¹, u_sq⁻¹, 1]
    (fun i ↦ by fin_cases i; exact inv_ne_zero hu_abs_ne; exact inv_ne_zero hu_sq_ne; exact one_ne_zero)
  have heq_W :
      (fun i : Fin 3 ↦ (![u_abs⁻¹, u_sq⁻¹, 1] i : ℝ) * ![realPeriod E, complexPeriod E, Real.pi] i) =
      ![realPeriod W, complexPeriod W, Real.pi] := by
    ext i; fin_cases i
    · dsimp
      rw [hper_E, Rat.cast_inv, inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hu_abs_ne)]
    · dsimp
      rw [hcomp_E, Rat.cast_inv, inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hu_sq_ne)]
    · simp
  rwa [heq_W] at hAI_W

end BasePeriodTuples

/-! ## Section 2: Proof of the Two Exported Headline Claims -/

section HeadlineTheorems

/-- Proves `Claim.rationalHeightMatrixPeriodPiAlgebraicIndependence`:
universal `(r (r + 1) / 2 + 2)`-tuple algebraic independence over `ℚ` of the real
invariant-differential period, `π`, and all upper-triangular entries of the Néron–Tate height
pairing matrix `numberFieldBsdHeightMatrix W P` across all rational elliptic curves `W/ℚ`. -/
theorem rationalHeightMatrixPeriodPiAlgebraicIndependence_holds :
    Claim.rationalHeightMatrixPeriodPiAlgebraicIndependence := by
  intro W hEllW r P hP
  classical
  have hreal_gauge : (realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal = realPeriod W :=
    (realPeriod_eq_realGaugeMeasure_univ_toReal W).symm
  rcases r with _ | r'
  · -- `r = 0`: `UpperTriIdx 0` is empty, reducing directly to `![realPeriod W, Real.pi]`.
    let ι₀ : Fin 2 ⊕ UpperTriIdx 0 → Fin 2
      | .inl j => j
      | .inr ij => Fin.elim0 ij.1.1
    have hι₀_inj : Function.Injective ι₀ := by
      rintro (j₁ | ij₁) (j₂ | ij₂) h
      · exact congrArg Sum.inl h
      · exact Fin.elim0 ij₂.1.1
      · exact Fin.elim0 ij₁.1.1
      · exact Fin.elim0 ij₁.1.1
    have hfam_eq : heightMatrixPeriodPiFamily W P = ![realPeriod W, Real.pi] ∘ ι₀ := by
      ext idx
      cases idx with
      | inl j =>
        fin_cases j
        · simp [heightMatrixPeriodPiFamily, ι₀, hreal_gauge]
        · simp [heightMatrixPeriodPiFamily, ι₀]
      | inr ij => exact Fin.elim0 ij.1.1
    rw [hfam_eq]
    exact (algebraicIndependent_realPeriod_pi_all W).comp ι₀ hι₀_inj
  · -- `r = r' + 1 ≥ 1`: reduce to short integral model `E` and apply `PairwiseHeisenbergIsolation`.
    have hr : 0 < r' + 1 := Nat.succ_pos r'
    let C := shortIntegralChange W
    let A := shortIntegralA W
    let B := shortIntegralB W
    let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
    have hEq : C • W = E := shortIntegralChange_smul_eq W
    have hEllE : E.IsElliptic := shortIntegralModel_isElliptic W
    have hΔ_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
      intro h0
      have hq0 : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 : ℚ) = 0 := by exact_mod_cast h0
      apply hEllE.1.ne_zero
      dsimp [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination -16 * hq0
    let P_CW : Fin (r' + 1) → (C • W).toAffine.Point :=
      fun i ↦ (variableChangePointEquiv C W).symm (P i)
    let φ : W.toAffine.Point ≃+ E.toAffine.Point :=
      (variableChangePointEquiv C W).symm.trans (pointEquivOfEqQ hEq)
    let P_E : Fin (r' + 1) → E.toAffine.Point := fun i ↦ φ (P i)
    have hP_E_indep : LinearIndependent ℤ P_E := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      refine Fintype.linearIndependent_iff.mp hP c ?_ i
      apply φ.injective
      rw [map_sum, map_zero]
      simpa only [P_E, map_zsmul] using hc
    have hmat_eq : bsdHeightMatrix W P = bsdHeightMatrix E P_E := by
      have hP_back : (fun i ↦ variableChangePointEquiv C W (P_CW i)) = P := by
        ext i; exact (variableChangePointEquiv C W).apply_symm_apply (P i)
      calc bsdHeightMatrix W P
          = bsdHeightMatrix W (fun i ↦ variableChangePointEquiv C W (P_CW i)) := by rw [hP_back]
        _ = bsdHeightMatrix (C • W) P_CW := bsdHeightMatrix_variableChange C W P_CW
        _ = bsdHeightMatrix E P_E := bsdHeightMatrix_of_eqQ hEq P_CW
    obtain ⟨τ, q_r, ω₁, hq0_ne, hq1, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
      exists_real_tate_uniformization_params_all A B hΔ_ne0
    have hq0_abs : 0 < |q_r| := hq0_ne
    have hper_short : realPeriod E = (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then (2 : ℝ) else 1) * ω₁ :=
      realPeriod_shortIntegral_eq_mul_omega1 A B hq0_ne hq1 hω₁ hq_eq hA_qr hB_qr
    have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ) := by
      unfold scaleLam; rw [hq_eq]; exact hA_qr
    have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ) := by
      unfold scaleLam; rw [hq_eq]; exact hB_qr
    let c₀ : ℚ := if 4 * A ^ 3 + 27 * B ^ 2 < 0 then 2 else 1
    have hc₀_ne : c₀ ≠ 0 := by dsimp [c₀]; split_ifs <;> norm_num
    have hbase0 : (![realPeriod E, Real.pi] : Fin 2 → ℝ) 0 = (c₀ : ℝ) * ω₁ := by
      change realPeriod E = (c₀ : ℝ) * ω₁
      rw [hper_short]; dsimp [c₀]; split_ifs <;> norm_num
    let i_K : K_gauss := ⟨Complex.I, I_mem_K_gauss⟩
    let basePoly : Fin 2 → MvPolynomial (Fin 3) K_gauss :=
      ![MvPolynomial.C (c₀ : K_gauss) * MvPolynomial.X 0,
        MvPolynomial.C (-(i_K / 2)) * MvPolynomial.X 2]
    have hbasePoly_eval : ∀ j : Fin 2,
        MvPolynomial.aeval ![(ω₁ : ℂ), (ω₁ : ℂ) * (τ : ℂ), 2 * Real.pi * I] (basePoly j) =
          (![realPeriod E, Real.pi] j : ℂ) := by
      intro j; fin_cases j
      · dsimp [basePoly]
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        have hper0 : realPeriod E = (c₀ : ℝ) * ω₁ := hbase0
        change ((c₀ : K_gauss) : ℂ) * (ω₁ : ℂ) = (realPeriod E : ℂ)
        rw [hper0]; push_cast; rfl
      · dsimp [basePoly]
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        change (-(Complex.I / 2)) * (2 * (Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ)
        calc (-(Complex.I / 2)) * (2 * (Real.pi : ℂ) * Complex.I)
            = -(Complex.I ^ 2) * (Real.pi : ℂ) := by ring
          _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring
    have hAI_E := algebraicIndependent_shortIntegral_periods_and_heightMatrix
      A B hΔ_ne0 hq0_abs hq1 hω₁ hq_eq hA_τ hB_τ hr hP_E_indep
      ![realPeriod E, Real.pi] (algebraicIndependent_realPeriod_pi_all E)
      hc₀_ne hbase0 basePoly hbasePoly_eval
    let u_abs : ℚ := |(C.u : ℚ)|
    have hu_abs_ne : u_abs ≠ 0 := abs_ne_zero.mpr C.u.ne_zero
    have hper_E : realPeriod E = (u_abs : ℝ) * realPeriod W := by
      calc realPeriod E = realPeriod (C • W) := by rw [hEq]
        _ = |((C.u : ℚ) : ℝ)| * realPeriod W := realPeriod_variableChange C W
        _ = (u_abs : ℝ) * realPeriod W := by dsimp [u_abs]; rw [Rat.cast_abs]
    let c_scale : Fin 2 ⊕ UpperTriIdx (r' + 1) → ℚ
      | .inl 0 => u_abs⁻¹
      | .inl 1 => 1
      | .inr _ => 1
    have hc_scale_ne : ∀ idx, c_scale idx ≠ 0 := by
      rintro (j | _)
      · fin_cases j
        · exact inv_ne_zero hu_abs_ne
        · exact one_ne_zero
      · exact one_ne_zero
    have hAI_W := algebraicIndependent_scale_rat hAI_E c_scale hc_scale_ne
    have hfam_eq :
        (fun idx : Fin 2 ⊕ UpperTriIdx (r' + 1) ↦
          (c_scale idx : ℝ) *
            Sum.elim ![realPeriod E, Real.pi]
              (fun ij : UpperTriIdx (r' + 1) ↦ bsdHeightMatrix E P_E ij.1.1 ij.1.2) idx) =
        heightMatrixPeriodPiFamily W P := by
      ext idx
      cases idx with
      | inl j =>
        fin_cases j
        · dsimp [c_scale, heightMatrixPeriodPiFamily]
          rw [hreal_gauge, hper_E, Rat.cast_inv,
            inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hu_abs_ne)]
        · simp [c_scale, heightMatrixPeriodPiFamily]
      | inr ij =>
        change ((1 : ℚ) : ℝ) * bsdHeightMatrix E P_E ij.1.1 ij.1.2 =
          bsdHeightMatrix W P ij.1.1 ij.1.2
        rw [Rat.cast_one, one_mul, hmat_eq]
    rwa [hfam_eq] at hAI_W

/-- Proves `Claim.multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence`:
full `(r (r + 1) / 2 + 3)`-tuple algebraic independence over `ℚ` of the real
invariant-differential period, the complex 2-dimensional covolume period, `π`, and all
upper-triangular entries of `numberFieldBsdHeightMatrix W P` across all rational elliptic curves
having at least one prime `p` of potentially multiplicative reduction (`1 < ‖j(W)‖_p`). -/
theorem multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence_holds :
    Claim.multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence := by
  intro W hEllW p hp_fact hW_mult r P hP
  classical
  have hreal_gauge : (realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal = realPeriod W :=
    (realPeriod_eq_realGaugeMeasure_univ_toReal W).symm
  have hcomp_gauge :
      (complexGaugeMeasure (W.map (algebraMap ℚ ℂ)) Set.univ).toReal = complexPeriod W :=
    (complexWeierstrassPeriod_eq_complexGaugeMeasure_univ_toReal (W.map (algebraMap ℚ ℂ))).symm
  rcases r with _ | r'
  · -- `r = 0`: `UpperTriIdx 0` is empty, reducing directly to `![realPeriod W, complexPeriod W, Real.pi]`.
    let ι₀ : Fin 3 ⊕ UpperTriIdx 0 → Fin 3
      | .inl j => j
      | .inr ij => Fin.elim0 ij.1.1
    have hι₀_inj : Function.Injective ι₀ := by
      rintro (j₁ | ij₁) (j₂ | ij₂) h
      · exact congrArg Sum.inl h
      · exact Fin.elim0 ij₂.1.1
      · exact Fin.elim0 ij₁.1.1
      · exact Fin.elim0 ij₁.1.1
    have hfam_eq :
        heightMatrixTwoPeriodPiFamily W P = ![realPeriod W, complexPeriod W, Real.pi] ∘ ι₀ := by
      ext idx
      cases idx with
      | inl j =>
        fin_cases j
        · simp [heightMatrixTwoPeriodPiFamily, ι₀, hreal_gauge]
        · simp [heightMatrixTwoPeriodPiFamily, ι₀, hcomp_gauge]
        · simp [heightMatrixTwoPeriodPiFamily, ι₀]
      | inr ij => exact Fin.elim0 ij.1.1
    rw [hfam_eq]
    exact (algebraicIndependent_realPeriod_complexPeriod_pi_mult W p hW_mult).comp ι₀ hι₀_inj
  · -- `r = r' + 1 ≥ 1`: reduce to short integral model `E` and apply `PairwiseHeisenbergIsolation`.
    have hr : 0 < r' + 1 := Nat.succ_pos r'
    let C := shortIntegralChange W
    let A := shortIntegralA W
    let B := shortIntegralB W
    let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
    have hEq : C • W = E := shortIntegralChange_smul_eq W
    let _ : E.IsElliptic := shortIntegralModel_isElliptic W
    have hE_mult : 1 < ‖(E.map (algebraMap ℚ ℚ_[p])).j‖ := by
      rw [WeierstrassCurve.map_j, shortIntegralModel_j W, ← WeierstrassCurve.map_j]
      exact hW_mult
    have hEllE : E.IsElliptic := shortIntegralModel_isElliptic W
    have hΔ_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
      intro h0
      have hq0 : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 : ℚ) = 0 := by exact_mod_cast h0
      apply hEllE.1.ne_zero
      dsimp [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination -16 * hq0
    let P_CW : Fin (r' + 1) → (C • W).toAffine.Point :=
      fun i ↦ (variableChangePointEquiv C W).symm (P i)
    let φ : W.toAffine.Point ≃+ E.toAffine.Point :=
      (variableChangePointEquiv C W).symm.trans (pointEquivOfEqQ hEq)
    let P_E : Fin (r' + 1) → E.toAffine.Point := fun i ↦ φ (P i)
    have hP_E_indep : LinearIndependent ℤ P_E := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      refine Fintype.linearIndependent_iff.mp hP c ?_ i
      apply φ.injective
      rw [map_sum, map_zero]
      simpa only [P_E, map_zsmul] using hc
    have hmat_eq : bsdHeightMatrix W P = bsdHeightMatrix E P_E := by
      have hP_back : (fun i ↦ variableChangePointEquiv C W (P_CW i)) = P := by
        ext i; exact (variableChangePointEquiv C W).apply_symm_apply (P i)
      calc bsdHeightMatrix W P
          = bsdHeightMatrix W (fun i ↦ variableChangePointEquiv C W (P_CW i)) := by rw [hP_back]
        _ = bsdHeightMatrix (C • W) P_CW := bsdHeightMatrix_variableChange C W P_CW
        _ = bsdHeightMatrix E P_E := bsdHeightMatrix_of_eqQ hEq P_CW
    obtain ⟨τ, q_r, ω₁, hq0_ne, hq1, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
      exists_real_tate_uniformization_params_all A B hΔ_ne0
    have hq0_abs : 0 < |q_r| := hq0_ne
    have hper_short : realPeriod E = (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then (2 : ℝ) else 1) * ω₁ :=
      realPeriod_shortIntegral_eq_mul_omega1 A B hq0_ne hq1 hω₁ hq_eq hA_qr hB_qr
    have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ) := by
      unfold scaleLam; rw [hq_eq]; exact hA_qr
    have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ) := by
      unfold scaleLam; rw [hq_eq]; exact hB_qr
    obtain ⟨b_τ, hb_τ, _⟩ := exists_two_mul_re_eq_int_of_cexp_eq_ofReal (abs_pos.mp hq0_ne) hq_eq
    have hcomp_short : complexPeriod E = 2 * ω₁ ^ 2 * τ.im :=
      complexPeriod_short_eq hω₁ τ hA_τ hB_τ
    let c₀ : ℚ := if 4 * A ^ 3 + 27 * B ^ 2 < 0 then 2 else 1
    have hc₀_ne : c₀ ≠ 0 := by dsimp [c₀]; split_ifs <;> norm_num
    have hbase0 : (![realPeriod E, complexPeriod E, Real.pi] : Fin 3 → ℝ) 0 = (c₀ : ℝ) * ω₁ := by
      change realPeriod E = (c₀ : ℝ) * ω₁
      rw [hper_short]; dsimp [c₀]; split_ifs <;> norm_num
    let i_K : K_gauss := ⟨Complex.I, I_mem_K_gauss⟩
    let basePoly : Fin 3 → MvPolynomial (Fin 3) K_gauss :=
      ![MvPolynomial.C (c₀ : K_gauss) * MvPolynomial.X 0,
        MvPolynomial.C (-i_K) *
          (MvPolynomial.C (2 : K_gauss) * MvPolynomial.X 1 -
            MvPolynomial.C (b_τ : K_gauss) * MvPolynomial.X 0) * MvPolynomial.X 0,
        MvPolynomial.C (-(i_K / 2)) * MvPolynomial.X 2]
    have hbasePoly_eval : ∀ j : Fin 3,
        MvPolynomial.aeval ![(ω₁ : ℂ), (ω₁ : ℂ) * (τ : ℂ), 2 * Real.pi * I] (basePoly j) =
          (![realPeriod E, complexPeriod E, Real.pi] j : ℂ) := by
      intro j; fin_cases j
      · dsimp [basePoly]
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        have hper0 : realPeriod E = (c₀ : ℝ) * ω₁ := hbase0
        change ((c₀ : K_gauss) : ℂ) * (ω₁ : ℂ) = (realPeriod E : ℂ)
        rw [hper0]; push_cast; rfl
      · dsimp [basePoly]
        simp only [map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        change (-Complex.I) * (2 * ((ω₁ : ℂ) * (τ : ℂ)) - (b_τ : ℂ) * (ω₁ : ℂ)) * (ω₁ : ℂ) =
          (complexPeriod E : ℂ)
        rw [two_mul_omega2_sub_eq_two_I_im hb_τ, hcomp_short]
        calc (-Complex.I) * (2 * Complex.I * (ω₁ : ℂ) * (τ.im : ℂ)) * (ω₁ : ℂ)
            = -(Complex.I ^ 2) * (2 * (ω₁ : ℂ) ^ 2 * (τ.im : ℂ)) := by ring
          _ = ((2 * ω₁ ^ 2 * τ.im : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
      · dsimp [basePoly]
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        change (-(Complex.I / 2)) * (2 * (Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ)
        calc (-(Complex.I / 2)) * (2 * (Real.pi : ℂ) * Complex.I)
            = -(Complex.I ^ 2) * (Real.pi : ℂ) := by ring
          _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring
    have hAI_E := algebraicIndependent_shortIntegral_periods_and_heightMatrix
      A B hΔ_ne0 hq0_abs hq1 hω₁ hq_eq hA_τ hB_τ hr hP_E_indep
      ![realPeriod E, complexPeriod E, Real.pi]
      (algebraicIndependent_realPeriod_complexPeriod_pi_mult E p hE_mult)
      hc₀_ne hbase0 basePoly hbasePoly_eval
    let u_abs : ℚ := |(C.u : ℚ)|
    let u_sq : ℚ := (C.u : ℚ) ^ 2
    have hu_abs_ne : u_abs ≠ 0 := abs_ne_zero.mpr C.u.ne_zero
    have hu_sq_ne : u_sq ≠ 0 := pow_ne_zero 2 C.u.ne_zero
    have hper_E : realPeriod E = (u_abs : ℝ) * realPeriod W := by
      calc realPeriod E = realPeriod (C • W) := by rw [hEq]
        _ = |((C.u : ℚ) : ℝ)| * realPeriod W := realPeriod_variableChange C W
        _ = (u_abs : ℝ) * realPeriod W := by dsimp [u_abs]; rw [Rat.cast_abs]
    have hcomp_E : complexPeriod E = (u_sq : ℝ) * complexPeriod W := by
      calc complexPeriod E = complexPeriod (C • W) := by rw [hEq]
        _ = ((C.u : ℚ) : ℝ) ^ 2 * complexPeriod W := complexPeriod_variableChange C W
        _ = (u_sq : ℝ) * complexPeriod W := by dsimp [u_sq]; push_cast; rfl
    let c_scale : Fin 3 ⊕ UpperTriIdx (r' + 1) → ℚ
      | .inl 0 => u_abs⁻¹
      | .inl 1 => u_sq⁻¹
      | .inl 2 => 1
      | .inr _ => 1
    have hc_scale_ne : ∀ idx, c_scale idx ≠ 0 := by
      rintro (j | _)
      · fin_cases j
        · exact inv_ne_zero hu_abs_ne
        · exact inv_ne_zero hu_sq_ne
        · exact one_ne_zero
      · exact one_ne_zero
    have hAI_W := algebraicIndependent_scale_rat hAI_E c_scale hc_scale_ne
    have hfam_eq :
        (fun idx : Fin 3 ⊕ UpperTriIdx (r' + 1) ↦
          (c_scale idx : ℝ) *
            Sum.elim ![realPeriod E, complexPeriod E, Real.pi]
              (fun ij : UpperTriIdx (r' + 1) ↦ bsdHeightMatrix E P_E ij.1.1 ij.1.2) idx) =
        heightMatrixTwoPeriodPiFamily W P := by
      ext idx
      cases idx with
      | inl j =>
        fin_cases j
        · dsimp [c_scale, heightMatrixTwoPeriodPiFamily]
          rw [hreal_gauge, hper_E, Rat.cast_inv,
            inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hu_abs_ne)]
        · dsimp [c_scale, heightMatrixTwoPeriodPiFamily]
          rw [hcomp_gauge, hcomp_E, Rat.cast_inv,
            inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hu_sq_ne)]
        · simp [c_scale, heightMatrixTwoPeriodPiFamily]
      | inr ij =>
        change ((1 : ℚ) : ℝ) * bsdHeightMatrix E P_E ij.1.1 ij.1.2 =
          bsdHeightMatrix W P ij.1.1 ij.1.2
        rw [Rat.cast_one, one_mul, hmat_eq]
    rwa [hfam_eq] at hAI_W

end HeadlineTheorems


/-! ## Section 3: Private Rank-`2` (`r = 2`) Non-Vacuity Witnesses (5-Tuple CM and 6-Tuple Multiplicative) -/

section PrivateRankTwoNonVacuityWitnesses

private theorem not_isSquare_rat_of_neg {q : ℚ} (hq : q < 0) : ¬ IsSquare q := by
  rintro ⟨r, rfl⟩
  linarith [mul_self_nonneg r]

private theorem not_isSquare_natCast_rat_of_between (m n : ℕ)
    (h₁ : m * m < n) (h₂ : n < (m + 1) * (m + 1)) :
    ¬ IsSquare (n : ℚ) := by
  rintro ⟨r, hr⟩
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hrat : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hmul_q : (((n : ℤ) * (r.den : ℤ) ^ 2 : ℤ) : ℚ) = (((r.num ^ 2 : ℤ)) : ℚ) := by
    have hnum_eq : r * (r.den : ℚ) = (r.num : ℚ) := by
      nth_rw 1 [hrat]
      exact div_mul_cancel₀ (r.num : ℚ) hden_ne
    calc (((n : ℤ) * (r.den : ℤ) ^ 2 : ℤ) : ℚ)
        = (n : ℚ) * ((r.den : ℚ) * (r.den : ℚ)) := by push_cast; ring
      _ = (r * r) * ((r.den : ℚ) * (r.den : ℚ)) := by rw [hr]
      _ = (r * (r.den : ℚ)) * (r * (r.den : ℚ)) := by ring
      _ = (r.num : ℚ) ^ 2 := by rw [hnum_eq]; ring
      _ = (((r.num ^ 2 : ℤ)) : ℚ) := by push_cast; ring
  have hmul_z : (n : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by
    exact_mod_cast hmul_q
  have hmul_nat : n * (r.den * r.den) = r.num.natAbs * r.num.natAbs := by
    have habs := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul, sq] using habs
  have hdvd : r.den ∣ r.num.natAbs * r.num.natAbs :=
    ⟨n * r.den, by linarith⟩
  have hcop : r.den.Coprime (r.num.natAbs * r.num.natAbs) :=
    (r.reduced.mul_left r.reduced).symm
  have hden1 : r.den = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  rw [hden1, mul_one, mul_one] at hmul_nat
  by_cases hle : r.num.natAbs ≤ m
  · exact absurd (hmul_nat ▸ Nat.mul_le_mul hle hle) (not_le.mpr h₁)
  · have hge : m + 1 ≤ r.num.natAbs := Nat.succ_le_of_lt (not_le.mp hle)
    exact absurd (hmul_nat ▸ Nat.mul_le_mul hge hge) (not_le.mpr h₂)

private theorem classOf_ne_classOf {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hnsq : ¬ IsSquare (a * b)) :
    classOf a ≠ classOf b := by
  intro heq
  apply hnsq
  rw [← classOf_eq_one_iff (mul_ne_zero ha hb), classOf_mul ha hb, heq]
  exact squareClass_self_mul (classOf b)

private theorem classOf_ne_one_of_not_isSquare {a : ℚ} (ha : a ≠ 0) (hnsq : ¬ IsSquare a) :
    classOf a ≠ 1 :=
  fun h1 ↦ hnsq ((classOf_eq_one_iff ha).mp h1)

private theorem descentFun_zsmul_of_even {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}
    (h : IsSplitModel W e₁ e₂ e₃) {m : ℤ} (hm : 2 ∣ m) (P : W.toAffine.Point) :
    h.descentFun (m • P) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have h20 : (2 : ℤ) • h.descent P = 0 := by
    rw [two_zsmul]
    change Additive.ofMul (h.descentFun P * h.descentFun P) = Additive.ofMul 1
    rw [squareClass_self_mul]
  have hmap : h.descent ((2 * k) • P) = 0 := by
    rw [map_zsmul, mul_comm, mul_zsmul, h20, zsmul_zero]
  exact congrArg Additive.toMul hmap

private theorem descentFun_zsmul_of_odd {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}
    (h : IsSplitModel W e₁ e₂ e₃) {m : ℤ} (hm : ¬ (2 ∣ m)) (P : W.toAffine.Point) :
    h.descentFun (m • P) = h.descentFun P := by
  have hrem : m % 2 = 1 := by omega
  have hdecomp : m = (m / 2) * 2 + 1 := by omega
  have h20 : (2 : ℤ) • h.descent P = 0 := by
    rw [two_zsmul]
    change Additive.ofMul (h.descentFun P * h.descentFun P) = Additive.ofMul 1
    rw [squareClass_self_mul]
  have hmap : h.descent (m • P) = h.descent P := by
    rw [map_zsmul]
    nth_rw 1 [hdecomp]
    rw [add_zsmul, one_zsmul, mul_zsmul, h20, zsmul_zero, zero_add]
  exact congrArg Additive.toMul hmap

private theorem two_torsion_descent_cases {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}
    (h : IsSplitModel W e₁ e₂ e₃) {T : W.toAffine.Point} (h2T : (2 : ℕ) • T = 0) :
    (h.descentFun T = 1 ∧ h.swap₁₂.descentFun T = 1) ∨
      (h.descentFun T = classOf ((e₁ - e₂) * (e₁ - e₃)) ∧
        h.swap₁₂.descentFun T = classOf (e₁ - e₂)) ∨
      (h.descentFun T = classOf (e₂ - e₁) ∧
        h.swap₁₂.descentFun T = classOf ((e₂ - e₁) * (e₂ - e₃))) ∨
      (h.descentFun T = classOf (e₃ - e₁) ∧
        h.swap₁₂.descentFun T = classOf (e₃ - e₂)) := by
  rcases T with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨h.descentFun_zero, h.swap₁₂.descentFun_zero⟩
  have hy_eq : y = W.toAffine.negY x y := by
    by_contra hy_ne
    rw [two_nsmul, Point.add_self_of_Y_ne hy_ne] at h2T
    nomatch h2T
  rw [h.negY_eq] at hy_eq
  have hy0 : y = 0 := by linarith
  have heq := (h.equation_iff x y).mp hxy.1
  rw [hy0] at heq
  have hprod0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by linarith
  rcases mul_eq_zero.mp hprod0 with h12 | hx3
  · rcases mul_eq_zero.mp h12 with hx1 | hx2
    · have hxe1 : x = e₁ := sub_eq_zero.mp hx1
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [h.some_eq_torsionPoint hxy hxe1, h.descentFun_torsionPoint]
        rfl
      · rw [h.swap₁₂.descentFun_some_of_ne hxy (hxe1 ▸ h.ne₁₂), hxe1]
    · have hxe2 : x = e₂ := sub_eq_zero.mp hx2
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rw [h.descentFun_some_of_ne hxy (hxe2 ▸ h.ne₁₂.symm), hxe2]
      · rw [h.swap₁₂.some_eq_torsionPoint hxy hxe2, h.swap₁₂.descentFun_torsionPoint]
        rfl
  · have hxe3 : x = e₃ := sub_eq_zero.mp hx3
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
    · rw [h.descentFun_some_of_ne hxy (hxe3 ▸ h.ne₁₃.symm), hxe3]
    · rw [h.swap₁₂.descentFun_some_of_ne hxy (hxe3 ▸ h.ne₂₃.symm), hxe3]

private theorem linearIndependent_fin2_of_splitModel_twoDescent (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {e₁ e₂ e₃ : ℚ} (h : IsSplitModel (shortWeierstrassCurve (A : ℚ) (B : ℚ)) e₁ e₂ e₃)
    (P₁ P₂ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point)
    (h2Q₁ : 2 ∣ shortDen A B ((2 : ℕ) • P₁))
    (h2Q₂ : 2 ∣ shortDen A B ((2 : ℕ) • P₂))
    (hno_P₁ : ∀ T : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point,
      (2 : ℕ) • T = 0 →
      ¬ (h.descentFun P₁ = h.descentFun T ∧ h.swap₁₂.descentFun P₁ = h.swap₁₂.descentFun T))
    (hno_P₂ : ∀ T : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point,
      (2 : ℕ) • T = 0 →
      ¬ (h.descentFun P₂ = h.descentFun T ∧ h.swap₁₂.descentFun P₂ = h.swap₁₂.descentFun T))
    (hno_P₁₂ : ∀ T : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point,
      (2 : ℕ) • T = 0 →
      ¬ (h.descentFun P₁ * h.descentFun P₂ = h.descentFun T ∧
          h.swap₁₂.descentFun P₁ * h.swap₁₂.descentFun P₂ = h.swap₁₂.descentFun T)) :
    LinearIndependent ℤ ![P₁, P₂] := by
  set Q₁ := (2 : ℕ) • P₁
  set Q₂ := (2 : ℕ) • P₂
  have hQ₁_mem : Q₁ ∈ shortDenPrimeSubgroup A B 2 := Or.inr h2Q₁
  have hQ₂_mem : Q₂ ∈ shortDenPrimeSubgroup A B 2 := Or.inr h2Q₂
  have hQ_indep : ∀ N : ℕ, ∀ c₀ c₁ : ℤ, c₀.natAbs + c₁.natAbs = N →
      c₀ • Q₁ + c₁ • Q₂ = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro c₀ c₁ hN hsum
      by_cases hzero : c₀ = 0 ∧ c₁ = 0
      · exact hzero
      by_cases heven : 2 ∣ c₀ ∧ 2 ∣ c₁
      · obtain ⟨⟨k₀, rfl⟩, ⟨k₁, rfl⟩⟩ := heven
        set R := k₀ • Q₁ + k₁ • Q₂
        have h2R : (2 : ℕ) • R = 0 := by
          have h2z : ((2 : ℕ) : ℤ) • R = (2 * k₀) • Q₁ + (2 * k₁) • Q₂ := by
            dsimp [R]
            rw [zsmul_add, mul_zsmul, mul_zsmul]
          rw [← natCast_zsmul, h2z]
          exact hsum
        have hR_mem : R ∈ shortDenPrimeSubgroup A B 2 :=
          (shortDenPrimeSubgroup A B 2).add_mem
            ((shortDenPrimeSubgroup A B 2).zsmul_mem hQ₁_mem k₀)
            ((shortDenPrimeSubgroup A B 2).zsmul_mem hQ₂_mem k₁)
        have hR_fin : IsOfFinAddOrder R :=
          isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, Nat.zero_lt_two, h2R⟩
        have hR0 : R = 0 := by
          rcases hR_mem with h0 | hdvd2
          · exact h0
          · exact False.elim (not_isOfFinAddOrder_of_two_dvd_shortDen A B R hdvd2 hR_fin)
        have hlt : k₀.natAbs + k₁.natAbs < N := by
          rw [← hN]
          omega
        obtain ⟨hk₀, hk₁⟩ := ih (k₀.natAbs + k₁.natAbs) hlt k₀ k₁ rfl hR0
        exact ⟨by simp [hk₀], by simp [hk₁]⟩
      · set T := c₀ • P₁ + c₁ • P₂
        have h2T : (2 : ℕ) • T = 0 := by
          have h2z : ((2 : ℕ) : ℤ) • T = c₀ • Q₁ + c₁ • Q₂ := by
            dsimp [T, Q₁, Q₂]
            simp only [two_zsmul, two_nsmul, zsmul_add]
          rw [← natCast_zsmul, h2z]
          exact hsum
        by_cases hc₀ : 2 ∣ c₀
        · have hc₁ : ¬ (2 ∣ c₁) := fun h₁ ↦ heven ⟨hc₀, h₁⟩
          refine False.elim (hno_P₂ T h2T ⟨?_, ?_⟩)
          · rw [h.descentFun_add, descentFun_zsmul_of_even h hc₀,
              descentFun_zsmul_of_odd h hc₁, one_mul]
          · rw [h.swap₁₂.descentFun_add, descentFun_zsmul_of_even h.swap₁₂ hc₀,
              descentFun_zsmul_of_odd h.swap₁₂ hc₁, one_mul]
        · by_cases hc₁ : 2 ∣ c₁
          · refine False.elim (hno_P₁ T h2T ⟨?_, ?_⟩)
            · rw [h.descentFun_add, descentFun_zsmul_of_odd h hc₀,
                descentFun_zsmul_of_even h hc₁, mul_one]
            · rw [h.swap₁₂.descentFun_add, descentFun_zsmul_of_odd h.swap₁₂ hc₀,
                descentFun_zsmul_of_even h.swap₁₂ hc₁, mul_one]
          · refine False.elim (hno_P₁₂ T h2T ⟨?_, ?_⟩)
            · rw [h.descentFun_add, descentFun_zsmul_of_odd h hc₀,
                descentFun_zsmul_of_odd h hc₁]
            · rw [h.swap₁₂.descentFun_add, descentFun_zsmul_of_odd h.swap₁₂ hc₀,
                descentFun_zsmul_of_odd h.swap₁₂ hc₁]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hgQ : g 0 • Q₁ + g 1 • Q₂ = 0 := by
    have h2 : (2 : ℕ) • (g 0 • P₁ + g 1 • P₂) = 0 := by rw [hg, nsmul_zero]
    have h2' : (2 : ℕ) • (g 0 • P₁ + g 1 • P₂) = g 0 • Q₁ + g 1 • Q₂ := by
      dsimp [Q₁, Q₂]
      simp only [two_nsmul, zsmul_add]
      abel
    rwa [h2'] at h2
  obtain ⟨hg0, hg1⟩ := hQ_indep ((g 0).natAbs + (g 1).natAbs) (g 0) (g 1) rfl hgQ
  fin_cases i
  · exact hg0
  · exact hg1

private abbrev curveE34 : WeierstrassCurve ℚ :=
  shortWeierstrassCurve ((-1156 : ℤ) : ℚ) ((0 : ℤ) : ℚ)

private instance curveE34_isElliptic : curveE34.IsElliptic := by
  constructor
  norm_num [curveE34, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem curveE34_split : IsSplitModel curveE34 0 34 (-34) where
  a₁ := rfl
  a₃ := rfl
  a₂ := by norm_num [curveE34, shortWeierstrassCurve]
  a₄ := by norm_num [curveE34, shortWeierstrassCurve]
  a₆ := by norm_num [curveE34, shortWeierstrassCurve]
  ne₁₂ := by norm_num
  ne₁₃ := by norm_num
  ne₂₃ := by norm_num

private def ptE34_1 : curveE34.toAffine.Point :=
  Point.some (-16) 120 ((curveE34.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveE34, shortWeierstrassCurve]))

private def ptE34_2 : curveE34.toAffine.Point :=
  Point.some (-2) 48 ((curveE34.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveE34, shortWeierstrassCurve]))

private def ptE34_1_two : curveE34.toAffine.Point :=
  Point.some (124609 / 3600) (-8245727 / 216000) ((curveE34.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveE34, shortWeierstrassCurve]))

private def ptE34_2_two : curveE34.toAffine.Point :=
  Point.some (21025 / 144) (2964815 / 1728) ((curveE34.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveE34, shortWeierstrassCurve]))

private theorem two_nsmul_ptE34_1 : (2 : ℕ) • ptE34_1 = ptE34_1_two := by
  rw [two_nsmul]
  dsimp [ptE34_1, ptE34_1_two]
  rw [Point.add_self_of_Y_ne
    (by norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve])]
  congr 1
  · rw [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve]
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve]

private theorem two_nsmul_ptE34_2 : (2 : ℕ) • ptE34_2 = ptE34_2_two := by
  rw [two_nsmul]
  dsimp [ptE34_2, ptE34_2_two]
  rw [Point.add_self_of_Y_ne
    (by norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve])]
  congr 1
  · rw [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve]
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveE34, shortWeierstrassCurve]

private theorem ptE34_pair_linearIndependent : LinearIndependent ℤ ![ptE34_1, ptE34_2] := by
  let _ : (shortWeierstrassCurve ((-1156 : ℤ) : ℚ) ((0 : ℤ) : ℚ)).IsElliptic :=
    curveE34_isElliptic
  have hd11 : curveE34_split.descentFun ptE34_1 = classOf (-16 : ℚ) := by
    dsimp [ptE34_1]
    rw [curveE34_split.descentFun_some_of_ne _ (by norm_num)]
    norm_num
  have hd12 : curveE34_split.swap₁₂.descentFun ptE34_1 = classOf (-50 : ℚ) := by
    dsimp [ptE34_1]
    rw [curveE34_split.swap₁₂.descentFun_some_of_ne _ (by norm_num)]
    norm_num
  have hd21 : curveE34_split.descentFun ptE34_2 = classOf (-2 : ℚ) := by
    dsimp [ptE34_2]
    rw [curveE34_split.descentFun_some_of_ne _ (by norm_num)]
    norm_num
  have hd22 : curveE34_split.swap₁₂.descentFun ptE34_2 = classOf (-36 : ℚ) := by
    dsimp [ptE34_2]
    rw [curveE34_split.swap₁₂.descentFun_some_of_ne _ (by norm_num)]
    norm_num
  refine linearIndependent_fin2_of_splitModel_twoDescent (-1156) 0 curveE34_split
    ptE34_1 ptE34_2 ?_ ?_ ?_ ?_ ?_
  · rw [two_nsmul_ptE34_1]
    have hd : shortDen (-1156) 0 ptE34_1_two = 60 := by dsimp [shortDen, ptE34_1_two]; norm_num
    rw [hd]; norm_num
  · rw [two_nsmul_ptE34_2]
    have hd : shortDen (-1156) 0 ptE34_2_two = 12 := by dsimp [shortDen, ptE34_2_two]; norm_num
    rw [hd]; norm_num
  · intro T h2T ⟨hA, hB⟩
    rw [hd11] at hA; rw [hd12] at hB
    rcases two_torsion_descent_cases curveE34_split h2T with
      ⟨hT1, _⟩ | ⟨_, hT2⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩
    · exact classOf_ne_one_of_not_isSquare (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1)
    · have hT2' : curveE34_split.swap₁₂.descentFun T = classOf (-34 : ℚ) := by
        rw [hT2]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hB.trans hT2')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 41 1700 (by norm_num) (by norm_num)
    · have hT1' : curveE34_split.descentFun T = classOf (34 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')
    · have hT1' : curveE34_split.descentFun T = classOf (-34 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 23 544 (by norm_num) (by norm_num)
  · intro T h2T ⟨hA, _⟩
    rw [hd21] at hA
    rcases two_torsion_descent_cases curveE34_split h2T with
      ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩
    · exact classOf_ne_one_of_not_isSquare (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1)
    · have hT1' : curveE34_split.descentFun T = classOf (-1156 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 48 2312 (by norm_num) (by norm_num)
    · have hT1' : curveE34_split.descentFun T = classOf (34 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')
    · have hT1' : curveE34_split.descentFun T = classOf (-34 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 8 68 (by norm_num) (by norm_num)
  · intro T h2T ⟨hA, _⟩
    have hprod1 : curveE34_split.descentFun ptE34_1 * curveE34_split.descentFun ptE34_2 =
        classOf (32 : ℚ) := by
      rw [hd11, hd21, ← classOf_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hprod1] at hA
    rcases two_torsion_descent_cases curveE34_split h2T with
      ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩
    · refine classOf_ne_one_of_not_isSquare (by norm_num) ?_ (hA.trans hT1)
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 5 32 (by norm_num) (by norm_num)
    · have hT1' : curveE34_split.descentFun T = classOf (-1156 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')
    · have hT1' : curveE34_split.descentFun T = classOf (34 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 32 1088 (by norm_num) (by norm_num)
    · have hT1' : curveE34_split.descentFun T = classOf (-34 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')

private theorem nonvacuity_cm_E34_rank2_fiveTuple_independent :
    Fintype.card (Fin 2 ⊕ UpperTriIdx 2) = 5 ∧
      AlgebraicIndependent ℚ (heightMatrixPeriodPiFamily curveE34 ![ptE34_1, ptE34_2]) ∧
      Transcendental ℚ (numberFieldBsdHeightMatrix curveE34 ![ptE34_1, ptE34_2] 0 1) := by
  have hcard : Fintype.card (Fin 2 ⊕ UpperTriIdx 2) = 5 := by decide
  have hAI := rationalHeightMatrixPeriodPiAlgebraicIndependence_holds curveE34 ptE34_pair_linearIndependent
  let idx01 : Fin 2 ⊕ UpperTriIdx 2 := .inr ⟨(0, 1), by decide⟩
  have htr : Transcendental ℚ (heightMatrixPeriodPiFamily curveE34 ![ptE34_1, ptE34_2] idx01) :=
    hAI.transcendental idx01
  exact ⟨hcard, hAI, htr⟩

private abbrev curveMult73 : WeierstrassCurve ℚ :=
  shortWeierstrassCurve ((-73 : ℤ) : ℚ) ((72 : ℤ) : ℚ)

private instance curveMult73_isElliptic : curveMult73.IsElliptic := by
  constructor
  norm_num [curveMult73, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem curveMult73_prime5 : Nat.Prime 5 := by decide

private theorem curveMult73_multiplicative_at_5 :
    letI : Fact (Nat.Prime 5) := ⟨curveMult73_prime5⟩
    1 < ‖(curveMult73.map (algebraMap ℚ ℚ_[5])).j‖ := by
  let _ : Fact (Nat.Prime 5) := ⟨curveMult73_prime5⟩
  have hj : curveMult73.j = (672221376 : ℚ) / 354025 := by
    norm_num [curveMult73, shortWeierstrassCurve, WeierstrassCurve.j, WeierstrassCurve.c₄,
      WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
  rw [WeierstrassCurve.map_j, hj]
  change 1 < ‖((672221376 / 354025 : ℚ) : ℚ_[5])‖
  have hcast : ((672221376 / 354025 : ℚ) : ℚ_[5]) =
      (672221376 : ℚ_[5]) / ((5 : ℚ_[5]) ^ 2 * (14161 : ℚ_[5])) := by
    push_cast
    norm_num
  rw [hcast, norm_div, norm_mul, norm_pow]
  have h5 : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := Padic.norm_p (p := 5)
  have hnum_norm : ‖(672221376 : ℚ_[5])‖ = 1 := by
    have hcastZ : (672221376 : ℚ_[5]) = ((672221376 : ℚ) : ℚ_[5]) := by norm_num
    rw [hcastZ, Padic.norm_eq_zpow_neg_valuation (by norm_num : ((672221376 : ℚ) : ℚ_[5]) ≠ 0),
      Padic.valuation_ratCast]
    have hvp0 : padicValRat 5 (672221376 : ℚ) = 0 := by
      have h1 : (672221376 : ℚ) = ((672221376 : ℤ) : ℚ) := by norm_num
      rw [h1, padicValRat.of_int]
      have h2 : padicValInt 5 672221376 = 0 :=
        padicValInt.eq_zero_of_not_dvd (by decide : ¬ (5 : ℤ) ∣ (672221376 : ℤ))
      simp [h2]
    rw [hvp0]; simp
  have hden_norm : ‖(14161 : ℚ_[5])‖ = 1 := by
    have hcastZ : (14161 : ℚ_[5]) = ((14161 : ℚ) : ℚ_[5]) := by norm_num
    rw [hcastZ, Padic.norm_eq_zpow_neg_valuation (by norm_num : ((14161 : ℚ) : ℚ_[5]) ≠ 0),
      Padic.valuation_ratCast]
    have hvp0 : padicValRat 5 (14161 : ℚ) = 0 := by
      have h1 : (14161 : ℚ) = ((14161 : ℤ) : ℚ) := by norm_num
      rw [h1, padicValRat.of_int]
      have h2 : padicValInt 5 14161 = 0 :=
        padicValInt.eq_zero_of_not_dvd (by decide : ¬ (5 : ℤ) ∣ (14161 : ℤ))
      simp [h2]
    rw [hvp0]; simp
  rw [hnum_norm, hden_norm, h5]
  norm_num

private theorem curveMult73_split : IsSplitModel curveMult73 1 8 (-9) where
  a₁ := rfl
  a₃ := rfl
  a₂ := by norm_num [curveMult73, shortWeierstrassCurve]
  a₄ := by norm_num [curveMult73, shortWeierstrassCurve]
  a₆ := by norm_num [curveMult73, shortWeierstrassCurve]
  ne₁₂ := by norm_num
  ne₁₃ := by norm_num
  ne₂₃ := by norm_num

private def ptMult_1 : curveMult73.toAffine.Point :=
  Point.some (-8) 12 ((curveMult73.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveMult73, shortWeierstrassCurve]))

private def ptMult_2 : curveMult73.toAffine.Point :=
  Point.some (-1) 12 ((curveMult73.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveMult73, shortWeierstrassCurve]))

private def ptMult_1_two : curveMult73.toAffine.Point :=
  Point.some (23377 / 576) (-3496103 / 13824) ((curveMult73.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveMult73, shortWeierstrassCurve]))

private def ptMult_2_two : curveMult73.toAffine.Point :=
  Point.some (1513 / 144) (37259 / 1728) ((curveMult73.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curveMult73, shortWeierstrassCurve]))

private theorem two_nsmul_ptMult_1 : (2 : ℕ) • ptMult_1 = ptMult_1_two := by
  rw [two_nsmul]
  dsimp [ptMult_1, ptMult_1_two]
  rw [Point.add_self_of_Y_ne
    (by norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve])]
  congr 1
  · rw [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve]
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve]

private theorem two_nsmul_ptMult_2 : (2 : ℕ) • ptMult_2 = ptMult_2_two := by
  rw [two_nsmul]
  dsimp [ptMult_2, ptMult_2_two]
  rw [Point.add_self_of_Y_ne
    (by norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve])]
  congr 1
  · rw [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve]
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve])]
    norm_num [WeierstrassCurve.Affine.negY, curveMult73, shortWeierstrassCurve]

private theorem ptMult_pair_linearIndependent : LinearIndependent ℤ ![ptMult_1, ptMult_2] := by
  let _ : (shortWeierstrassCurve ((-73 : ℤ) : ℚ) ((72 : ℤ) : ℚ)).IsElliptic :=
    curveMult73_isElliptic
  have hd11 : curveMult73_split.descentFun ptMult_1 = classOf (-9 : ℚ) := by
    dsimp [ptMult_1]
    rw [curveMult73_split.descentFun_some_of_ne _ (by norm_num)]
    norm_num
  have hd21 : curveMult73_split.descentFun ptMult_2 = classOf (-2 : ℚ) := by
    dsimp [ptMult_2]
    rw [curveMult73_split.descentFun_some_of_ne _ (by norm_num)]
    norm_num
  refine linearIndependent_fin2_of_splitModel_twoDescent (-73) 72 curveMult73_split
    ptMult_1 ptMult_2 ?_ ?_ ?_ ?_ ?_
  · rw [two_nsmul_ptMult_1]
    have hd : shortDen (-73) 72 ptMult_1_two = 24 := by dsimp [shortDen, ptMult_1_two]; norm_num
    rw [hd]; norm_num
  · rw [two_nsmul_ptMult_2]
    have hd : shortDen (-73) 72 ptMult_2_two = 12 := by dsimp [shortDen, ptMult_2_two]; norm_num
    rw [hd]; norm_num
  · intro T h2T ⟨hA, _⟩
    rw [hd11] at hA
    rcases two_torsion_descent_cases curveMult73_split h2T with
      ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩
    · exact classOf_ne_one_of_not_isSquare (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1)
    · have hT1' : curveMult73_split.descentFun T = classOf (-70 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 25 630 (by norm_num) (by norm_num)
    · have hT1' : curveMult73_split.descentFun T = classOf (7 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')
    · have hT1' : curveMult73_split.descentFun T = classOf (-10 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 9 90 (by norm_num) (by norm_num)
  · intro T h2T ⟨hA, _⟩
    rw [hd21] at hA
    rcases two_torsion_descent_cases curveMult73_split h2T with
      ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩
    · exact classOf_ne_one_of_not_isSquare (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1)
    · have hT1' : curveMult73_split.descentFun T = classOf (-70 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 11 140 (by norm_num) (by norm_num)
    · have hT1' : curveMult73_split.descentFun T = classOf (7 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')
    · have hT1' : curveMult73_split.descentFun T = classOf (-10 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 4 20 (by norm_num) (by norm_num)
  · intro T h2T ⟨hA, _⟩
    have hprod1 : curveMult73_split.descentFun ptMult_1 * curveMult73_split.descentFun ptMult_2 =
        classOf (18 : ℚ) := by
      rw [hd11, hd21, ← classOf_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hprod1] at hA
    rcases two_torsion_descent_cases curveMult73_split h2T with
      ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩ | ⟨hT1, _⟩
    · refine classOf_ne_one_of_not_isSquare (by norm_num) ?_ (hA.trans hT1)
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 4 18 (by norm_num) (by norm_num)
    · have hT1' : curveMult73_split.descentFun T = classOf (-70 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')
    · have hT1' : curveMult73_split.descentFun T = classOf (7 : ℚ) := by rw [hT1]; norm_num
      refine classOf_ne_classOf (by norm_num) (by norm_num) ?_ (hA.trans hT1')
      norm_num; exact_mod_cast not_isSquare_natCast_rat_of_between 11 126 (by norm_num) (by norm_num)
    · have hT1' : curveMult73_split.descentFun T = classOf (-10 : ℚ) := by rw [hT1]; norm_num
      exact classOf_ne_classOf (by norm_num) (by norm_num)
        (not_isSquare_rat_of_neg (by norm_num)) (hA.trans hT1')

private theorem nonvacuity_mult_split_rank2_sixTuple_independent :
    Fintype.card (Fin 3 ⊕ UpperTriIdx 2) = 6 ∧
      AlgebraicIndependent ℚ (heightMatrixTwoPeriodPiFamily curveMult73 ![ptMult_1, ptMult_2]) ∧
      Transcendental ℚ (numberFieldBsdHeightMatrix curveMult73 ![ptMult_1, ptMult_2] 0 1) := by
  have hcard : Fintype.card (Fin 3 ⊕ UpperTriIdx 2) = 6 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨curveMult73_prime5⟩
  have hAI := multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence_holds curveMult73
    5 curveMult73_multiplicative_at_5 ptMult_pair_linearIndependent
  let idx01 : Fin 3 ⊕ UpperTriIdx 2 := .inr ⟨(0, 1), by decide⟩
  have htr : Transcendental ℚ
      (heightMatrixTwoPeriodPiFamily curveMult73 ![ptMult_1, ptMult_2] idx01) :=
    hAI.transcendental idx01
  exact ⟨hcard, hAI, htr⟩

end PrivateRankTwoNonVacuityWitnesses

end TruthMines.Results.EllipticHeightMatrixIndependence

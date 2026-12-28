module

public import TruthMines.Results.TuranPowerSum.MomentsAndGronwall

/-!
# Apollonius Escape Parameterization and Exact Finite-`k` Three-Disk Separation

At the first-escape index `k ≥ 2` (`EscapeData`), this module establishes:
1. Conjugation invariance (`z ↦ star ∘ z`), reducing `Nonempty (EscapeData hn z)` without loss
   of generality to `0 ≤ E.escDelta.im`.
2. The exact Apollonius circle parameterization of the escape residual
   `δ = ((C_{k-1} - k b_k) * star x_0) / A` (`‖δ‖ ≤ q`, `0 < Re(s - δ) < r ‖s - δ‖`),
   together with the escape-step modulus bound `k a_k ≤ A (r s + √P)`.
3. The exact finite-`k` outer-arc lower bound on `Re y` (`y = x_0 * star p`, `‖y‖ = 1`) from
   Biró's second summed Newton identity at degree `k - 1`.
4. Exact finite-`k` containment of the `X`-weighted power-sum mean
   `m = (1 / V) ∑_{j < k} X_j S_{k - j}` (`‖m‖ ≤ q`) in three disks in `ℂ`:
   * **Disk `1s`** (mean-shifted `L^2` first-identity projection around `γ = m_1 / v`),
   * **Disk `2`** (`L^2` second-identity projection at degree `k`), and
   * **Disk `1u`** (unshifted `L^1` first-identity projection).
5. The three-disk Cauchy–Schwarz linear separation lemma ruling out any common point `m`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

open scoped BigOperators
open Polynomial

/-! ### Complex Weighted Variance and Cauchy–Schwarz Helpers -/

private theorem real_cs_finset {ι : Type*} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, a i ^ 2) * (∑ i ∈ S, b i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
      2 * (∑ i ∈ S, a i ^ 2) * (∑ j ∈ S, b j ^ 2) - 2 * (∑ i ∈ S, a i * b i) ^ 2 := by
    have hinner : ∀ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * (∑ j ∈ S, b j ^ 2) - (2 * a i * b i) * (∑ j ∈ S, a j * b j) +
          b i ^ 2 * (∑ j ∈ S, a j ^ 2) := by
      intro i _
      have hr : ∀ j ∈ S, (a i * b j - a j * b i) ^ 2 =
          a i ^ 2 * b j ^ 2 - (2 * a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∑ i ∈ S, 2 * a i * b i = 2 * ∑ i ∈ S, a i * b i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; ring
  linarith

/-- Complex reciprocal-weight Cauchy–Schwarz inequality on a finite index set. -/
theorem complex_weighted_cs_norm_sq {ι : Type*} (S : Finset ι) (w : ι → ℝ) (u v : ι → ℂ)
    (hw : ∀ i ∈ S, 0 < w i) :
    ‖∑ i ∈ S, u i * v i‖ ^ 2 ≤
      (∑ i ∈ S, ‖u i‖ ^ 2 / w i) * (∑ i ∈ S, w i * ‖v i‖ ^ 2) := by
  have htri : ‖∑ i ∈ S, u i * v i‖ ≤ ∑ i ∈ S, ‖u i‖ * ‖v i‖ :=
    (norm_sum_le S _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
  have hsq1 : ‖∑ i ∈ S, u i * v i‖ ^ 2 ≤ (∑ i ∈ S, ‖u i‖ * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := real_cs_finset S
    (fun i => ‖u i‖ / Real.sqrt (w i)) (fun i => Real.sqrt (w i) * ‖v i‖)
  have hlhs : ∑ i ∈ S, (‖u i‖ / Real.sqrt (w i)) * (Real.sqrt (w i) * ‖v i‖) =
      ∑ i ∈ S, ‖u i‖ * ‖v i‖ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsq_ne : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.2 (hw i hi)).ne'
    field_simp [hsq_ne]
  have hr1 : ∑ i ∈ S, (‖u i‖ / Real.sqrt (w i)) ^ 2 = ∑ i ∈ S, ‖u i‖ ^ 2 / w i :=
    Finset.sum_congr rfl fun i hi => by rw [div_pow, Real.sq_sqrt (hw i hi).le]
  have hr2 : ∑ i ∈ S, (Real.sqrt (w i) * ‖v i‖) ^ 2 = ∑ i ∈ S, w i * ‖v i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  rw [hlhs, hr1, hr2] at hcs
  exact hsq1.trans hcs

/-- Nonnegative-weight complex Cauchy–Schwarz inequality (allowing zero weights `w_i ≥ 0`). -/
theorem complex_nonneg_weighted_cs_norm_sq {ι : Type*} (S : Finset ι) (w : ι → ℝ) (u v : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ‖∑ i ∈ S, (w i : ℂ) * (u i * v i)‖ ^ 2 ≤
      (∑ i ∈ S, w i * ‖u i‖ ^ 2) * (∑ i ∈ S, w i * ‖v i‖ ^ 2) := by
  have htri : ‖∑ i ∈ S, (w i : ℂ) * (u i * v i)‖ ≤ ∑ i ∈ S, w i * (‖u i‖ * ‖v i‖) := by
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := real_cs_finset S
    (fun i => Real.sqrt (w i) * ‖u i‖) (fun i => Real.sqrt (w i) * ‖v i‖)
  have hlhs : ∑ i ∈ S, (Real.sqrt (w i) * ‖u i‖) * (Real.sqrt (w i) * ‖v i‖) =
      ∑ i ∈ S, w i * (‖u i‖ * ‖v i‖) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    calc (Real.sqrt (w i) * ‖u i‖) * (Real.sqrt (w i) * ‖v i‖)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (‖u i‖ * ‖v i‖) := by ring
      _ = w i * (‖u i‖ * ‖v i‖) := by rw [hsq]
  have hr1 : ∑ i ∈ S, (Real.sqrt (w i) * ‖u i‖) ^ 2 = ∑ i ∈ S, w i * ‖u i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hr2 : ∑ i ∈ S, (Real.sqrt (w i) * ‖v i‖) ^ 2 = ∑ i ∈ S, w i * ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hlhs, hr1, hr2] at hcs
  exact hsq1.trans hcs

/-- Exact complex weighted variance identity around the `w`-weighted mean `μ`. -/
theorem complex_weighted_variance_eq {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ)
    {W : ℝ} {μ : ℂ} (hW : ∑ i ∈ S, w i = W) (hμ : ∑ i ∈ S, (w i : ℂ) * f i = (W : ℂ) * μ) :
    ∑ i ∈ S, w i * ‖f i - μ‖ ^ 2 = (∑ i ∈ S, w i * ‖f i‖ ^ 2) - W * ‖μ‖ ^ 2 := by
  have hpt : ∀ i ∈ S, w i * ‖f i - μ‖ ^ 2 =
      w i * ‖f i‖ ^ 2 - 2 * ((w i : ℂ) * f i * star μ).re + w i * ‖μ‖ ^ 2 := by
    intro i _
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hW]
  have hmid : ∑ i ∈ S, 2 * ((w i : ℂ) * f i * star μ).re = 2 * W * ‖μ‖ ^ 2 := by
    rw [← Finset.mul_sum]
    have hre : ∑ i ∈ S, ((w i : ℂ) * f i * star μ).re = ((∑ i ∈ S, (w i : ℂ) * f i) * star μ).re := by
      rw [Finset.sum_mul]
      exact (Complex.re_sum S fun i => (w i : ℂ) * f i * star μ).symm
    rw [hre, hμ, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hmid]
  ring

/-! ### Complex Conjugation Invariance (`z ↦ star ∘ z`) -/

/-- Elementwise complex-conjugate `n`-tuple `z' i = star (z i)`. -/
def conjTuple {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => star (z i)

theorem powerSum_conjTuple {n : ℕ} (z : Fin n → ℂ) (l : ℕ) :
    powerSum (conjTuple z) l = star (powerSum z l) := by
  unfold powerSum conjTuple
  change (∑ i : Fin n, (starRingEnd ℂ) (z i) ^ l) = (starRingEnd ℂ) (∑ i : Fin n, z i ^ l)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_pow (starRingEnd ℂ) (z i) l).symm

theorem rootProdPoly_conjTuple {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    rootProdPoly (conjTuple z) S = (rootProdPoly z S).map (starRingEnd ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rootProdPoly]
  | @insert a S ha ih =>
    unfold rootProdPoly at ih ⊢
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Polynomial.map_mul]
    congr 1
    simp [conjTuple, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]

theorem bSeq_conjTuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    bSeq hn (conjTuple z) j = star (bSeq hn z j) := by
  unfold bSeq BPoly
  rw [rootProdPoly_conjTuple, Polynomial.coeff_map]
  rfl

theorem aSeq_conjTuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    aSeq hn (conjTuple z) j = aSeq hn z j := by
  unfold aSeq
  rw [bSeq_conjTuple, norm_star]

theorem ASeq_conjTuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    ASeq hn (conjTuple z) j = ASeq hn z j := by
  unfold ASeq
  exact Finset.sum_congr rfl fun i _ => aSeq_conjTuple hn z i

theorem CSeq_conjTuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    CSeq hn (conjTuple z) j = star (CSeq hn z j) := by
  unfold CSeq
  change ∑ i ∈ Finset.range (j + 1), bSeq hn (conjTuple z) i =
    (starRingEnd ℂ) (∑ i ∈ Finset.range (j + 1), bSeq hn z i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => bSeq_conjTuple hn z i

theorem XSeq_conjTuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    XSeq hn (conjTuple z) j = XSeq hn z j := by
  unfold XSeq
  rw [CSeq_conjTuple, norm_star]

theorem deltaSeq_conjTuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    deltaSeq hn (conjTuple z) j = deltaSeq hn z j := by
  unfold deltaSeq
  rw [XSeq_conjTuple, ASeq_conjTuple]

theorem etaSeq_conjTuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    etaSeq hn (conjTuple z) j = etaSeq hn z j := by
  unfold etaSeq
  rw [XSeq_conjTuple, aSeq_conjTuple, bSeq_conjTuple, CSeq_conjTuple]
  have hre : (star (bSeq hn z j) * star (star (CSeq hn z (j - 1)))).re =
      (bSeq hn z j * star (CSeq hn z (j - 1))).re := by
    have h1 : star (bSeq hn z j) * star (star (CSeq hn z (j - 1))) =
        star (bSeq hn z j * star (CSeq hn z (j - 1))) := by simp
    rw [h1, Complex.star_def, Complex.conj_re]
  rw [hre]

/-- Complex conjugation preserves `EscapeData` with the same first-escape index `k`. -/
def escapeDataConj {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z) :
    EscapeData hn (conjTuple z) where
  hz0 := by simp [conjTuple, E.hz0]
  hS := fun l hl => by rw [powerSum_conjTuple, norm_star]; exact E.hS l hl
  k := E.k
  hk2 := E.hk2
  hk_le := E.hk_le
  hmin := fun i hi1 hik => by
    rw [aSeq_conjTuple, XSeq_conjTuple, bSeq_conjTuple, CSeq_conjTuple]
    have : (star (bSeq hn z i) * star (star (CSeq hn z (i - 1)))).re =
        (bSeq hn z i * star (CSeq hn z (i - 1))).re := by
      rw [show star (bSeq hn z i) * star (star (CSeq hn z (i - 1))) =
        star (bSeq hn z i * star (CSeq hn z (i - 1))) by simp, Complex.star_def, Complex.conj_re]
    rw [this]; exact E.hmin i hi1 hik
  hre_pos := by
    rw [bSeq_conjTuple, CSeq_conjTuple]
    have : (star (bSeq hn z E.k) * star (star (CSeq hn z (E.k - 1)))).re =
        (bSeq hn z E.k * star (CSeq hn z (E.k - 1))).re := by
      rw [show star (bSeq hn z E.k) * star (star (CSeq hn z (E.k - 1))) =
        star (bSeq hn z E.k * star (CSeq hn z (E.k - 1))) by simp, Complex.star_def, Complex.conj_re]
    rw [this]; exact E.hre_pos
  hkesc := by
    rw [aSeq_conjTuple, XSeq_conjTuple, bSeq_conjTuple, CSeq_conjTuple]
    have : (star (bSeq hn z E.k) * star (star (CSeq hn z (E.k - 1)))).re =
        (bSeq hn z E.k * star (CSeq hn z (E.k - 1))).re := by
      rw [show star (bSeq hn z E.k) * star (star (CSeq hn z (E.k - 1))) =
        star (bSeq hn z E.k * star (CSeq hn z (E.k - 1))) by simp, Complex.star_def, Complex.conj_re]
    rw [this]; exact E.hkesc
  hak_pos := by rw [aSeq_conjTuple]; exact E.hak_pos
  hXpos := fun j hjk => by rw [XSeq_conjTuple]; exact E.hXpos j hjk
  hXmono := fun j hj1 hjk => by rw [XSeq_conjTuple, XSeq_conjTuple]; exact E.hXmono j hj1 hjk
  hdel := fun j hjk => by rw [deltaSeq_conjTuple, deltaSeq_conjTuple]; exact E.hdel j hjk
  heta_nn := fun j hj1 hjk => by rw [etaSeq_conjTuple]; exact E.heta_nn j hj1 hjk
  heta_le_diff := fun j hj1 hjk => by
    rw [etaSeq_conjTuple, deltaSeq_conjTuple, deltaSeq_conjTuple]; exact E.heta_le_diff j hj1 hjk
  ht_pos := by rw [XSeq_conjTuple, ASeq_conjTuple]; exact E.ht_pos
  hs_cap := by rw [XSeq_conjTuple, ASeq_conjTuple]; exact E.hs_cap
  ht_lt_max := by rw [XSeq_conjTuple, ASeq_conjTuple]; exact E.ht_lt_max
  hR1 := fun j hj1 hjk => by
    rw [aSeq_conjTuple, XSeq_conjTuple, deltaSeq_conjTuple, etaSeq_conjTuple]
    exact E.hR1 j hj1 hjk
  hRad := fun j hj1 hjk => by
    rw [aSeq_conjTuple, XSeq_conjTuple, ASeq_conjTuple, etaSeq_conjTuple]
    exact E.hRad j hj1 hjk

/-! ### Escape Phase Unit Vectors, Residual `δ`, and Apollonius Circle Parameterization -/

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

noncomputable def C : ℂ := CSeq hn z (E.k - 1)
noncomputable def R : ℝ := E.s / E.v
noncomputable def P : ℝ := qVal ^ 2 - (1 - rVal ^ 2) * E.s ^ 2
noncomputable def x0 : ℂ := E.C / (E.X : ℂ)
noncomputable def pUnit : ℂ := E.U / (‖E.U‖ : ℂ)
noncomputable def yUnit : ℂ := E.x0 * star E.pUnit
noncomputable def escDelta : ℂ := ((E.C - (E.k : ℂ) * bSeq hn z E.k) * star E.x0) / (E.A : ℂ)
noncomputable def escMu : ℂ := E.escDelta / (rVal : ℂ)

theorem R_pos : 0 < E.R := div_pos E.s_pos E.v_pos

theorem R_eq_kX_div_V : E.R = ((E.k : ℝ) * E.X) / E.V := by
  unfold R s v
  have hk := E.kR_pos.ne'; have hA := E.A_pos.ne'; have hV := E.V_pos.ne'
  field_simp [hk, hA, hV]

theorem P_pos : 0 < E.P := by
  unfold P s X A
  linarith [E.hs_cap]

theorem norm_x0 : ‖E.x0‖ = 1 := by
  unfold x0 C
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg E.X_pos.le]
  exact div_self E.X_pos.ne'

theorem C_eq_X_mul_x0 : E.C = (E.X : ℂ) * E.x0 := by
  unfold x0
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 E.X_pos.ne')).symm

theorem x0_mul_star : E.x0 * star E.x0 = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, E.norm_x0, one_pow,
    Complex.ofReal_one]

theorem star_x0_mul : star E.x0 * E.x0 = 1 := by
  rw [mul_comm, E.x0_mul_star]

theorem norm_pUnit : ‖E.pUnit‖ = 1 := by
  unfold pUnit
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self E.h_bounds.2.2.ne']

theorem U_eq_hV_pUnit : E.U = ((E.h * E.V : ℝ) : ℂ) * E.pUnit := by
  have hU_eq : E.h * E.V = ‖E.U‖ := by unfold h; exact div_mul_cancel₀ _ E.V_pos.ne'
  rw [hU_eq]; unfold pUnit
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 E.h_bounds.2.2.ne')).symm

theorem pUnit_mul_star : E.pUnit * star E.pUnit = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, E.norm_pUnit, one_pow,
    Complex.ofReal_one]

theorem star_pUnit_mul : star E.pUnit * E.pUnit = 1 := by
  rw [mul_comm, E.pUnit_mul_star]

theorem norm_yUnit : ‖E.yUnit‖ = 1 := by
  unfold yUnit
  rw [norm_mul, norm_star, E.norm_x0, E.norm_pUnit, mul_one]

theorem yUnit_re_sq_add_im_sq : E.yUnit.re ^ 2 + E.yUnit.im ^ 2 = 1 := by
  have h := E.norm_yUnit
  have hsq : ‖E.yUnit‖ ^ 2 = 1 := by rw [h, one_pow]
  rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq

theorem escDelta_conj : (escapeDataConj E).escDelta = star E.escDelta := by
  have hC : (escapeDataConj E).C = star E.C := CSeq_conjTuple hn z (E.k - 1)
  have hX : (escapeDataConj E).X = E.X := XSeq_conjTuple hn z (E.k - 1)
  have hA : (escapeDataConj E).A = E.A := ASeq_conjTuple hn z (E.k - 1)
  have hk : (escapeDataConj E).k = E.k := rfl
  have hx0 : (escapeDataConj E).x0 = star E.x0 := by
    unfold x0; rw [hC, hX]
    change star E.C / ((E.X : ℝ) : ℂ) = (starRingEnd ℂ) (E.C / ((E.X : ℝ) : ℂ))
    rw [map_div₀, Complex.conj_ofReal]
    rfl
  unfold escDelta
  rw [hC, hA, hk, hx0, bSeq_conjTuple, star_star]
  change ((star E.C - (E.k : ℂ) * star (bSeq hn z E.k)) * E.x0) / (E.A : ℂ) =
    (starRingEnd ℂ) (((E.C - (E.k : ℂ) * bSeq hn z E.k) * star E.x0) / (E.A : ℂ))
  rw [map_div₀, map_mul, map_sub, map_mul, map_natCast, Complex.conj_ofReal]
  simp

theorem norm_escDelta_le : ‖E.escDelta‖ ≤ qVal := by
  unfold escDelta
  rw [norm_div, norm_mul, norm_star, E.norm_x0, mul_one,
      Complex.norm_real, Real.norm_of_nonneg E.A_pos.le, div_le_iff₀ E.A_pos]
  exact norm_N1_le hn z E.hz0 E.hS (l := E.k) (by have := E.hk2; omega)
    (by have := E.hk_le; omega)

/-- Escape-step modulus bound `k a_k ≤ A (r s + √P)` from `0 < Re(s - δ) < r ‖s - δ‖` and `‖δ‖ ≤ q`. -/
theorem escStep_bound :
    (E.k : ℝ) * aSeq hn z E.k ≤ E.A * (rVal * E.s + Real.sqrt E.P) := by
  set w : ℂ := ((E.k : ℂ) * bSeq hn z E.k * star E.x0) / (E.A : ℂ)
  have hw_eq : (E.s : ℂ) - E.escDelta = w := by
    dsimp [w]; unfold escDelta s
    have hCx : E.C * star E.x0 = (E.X : ℂ) := by
      rw [E.C_eq_X_mul_x0, mul_assoc, E.x0_mul_star, mul_one]
    have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
    rw [Complex.ofReal_div]
    calc (E.X : ℂ) / (E.A : ℂ) - ((E.C - (E.k : ℂ) * bSeq hn z E.k) * star E.x0) / (E.A : ℂ)
        = ((E.X : ℂ) - (E.C * star E.x0 - (E.k : ℂ) * bSeq hn z E.k * star E.x0)) / (E.A : ℂ) := by
          rw [← sub_div]; congr 1; ring
      _ = ((E.k : ℂ) * bSeq hn z E.k * star E.x0) / (E.A : ℂ) := by rw [hCx]; ring
  have hw_norm : ‖w‖ = ((E.k : ℝ) * aSeq hn z E.k) / E.A := by
    have hnx : ‖star E.x0‖ = 1 := by rw [norm_star, E.norm_x0]
    change ‖((E.k : ℂ) * bSeq hn z E.k * star E.x0) / (E.A : ℂ)‖ = _
    rw [norm_div, norm_mul, norm_mul, hnx, mul_one, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg E.A_pos.le]
    rfl
  have hw_re_eq : (bSeq hn z E.k * star E.C).re =
      ((E.A * E.X) / (E.k : ℝ)) * w.re := by
    have hstC : star E.C = (E.X : ℂ) * star E.x0 := by
      rw [E.C_eq_X_mul_x0, star_mul, mul_comm]
      have hstX : star (E.X : ℂ) = (E.X : ℂ) := by simp
      rw [hstX]
    have h1 : bSeq hn z E.k * star E.C =
        (((E.A * E.X) / (E.k : ℝ) : ℝ) : ℂ) * w := by
      rw [hstC]
      change bSeq hn z E.k * ((E.X : ℂ) * star E.x0) =
        (((E.A * E.X) / (E.k : ℝ) : ℝ) : ℂ) * (((E.k : ℂ) * bSeq hn z E.k * star E.x0) / (E.A : ℂ))
      have hk_ne : (E.k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := E.hk2; omega)
      have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
      push_cast; field_simp [hk_ne, hA_ne]
    rw [h1, Complex.re_ofReal_mul]
  have hfac_pos : 0 < (E.A * E.X) / (E.k : ℝ) := div_pos (mul_pos E.A_pos E.X_pos) E.kR_pos
  have hw_re_lt : w.re < rVal * ‖w‖ := by
    have hk_esc := E.hkesc
    change (bSeq hn z E.k * star E.C).re < rVal * aSeq hn z E.k * E.X at hk_esc
    rw [hw_re_eq] at hk_esc
    have hrhs : rVal * aSeq hn z E.k * E.X = ((E.A * E.X) / (E.k : ℝ)) * (rVal * ‖w‖) := by
      rw [hw_norm]; field_simp [E.A_pos.ne', E.kR_pos.ne']
    rw [hrhs] at hk_esc
    exact lt_of_mul_lt_mul_left hk_esc hfac_pos.le
  have hdel_sq : ‖(E.s : ℂ) - w‖ ^ 2 ≤ qVal ^ 2 := by
    have hsub : (E.s : ℂ) - w = E.escDelta := by linear_combination hw_eq
    rw [hsub]
    exact pow_le_pow_left₀ (norm_nonneg _) E.norm_escDelta_le 2
  have hexp_norm : ‖(E.s : ℂ) - w‖ ^ 2 = E.s ^ 2 - 2 * E.s * w.re + ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hcomp_sq : (‖w‖ - rVal * E.s) ^ 2 < E.P := by
    have hmul : -2 * E.s * (rVal * ‖w‖) < -2 * E.s * w.re := by nlinarith [E.s_pos]
    unfold P
    nlinarith [hdel_sq, hexp_norm]
  have hsub_le : ‖w‖ - rVal * E.s ≤ Real.sqrt E.P := by
    by_cases hnn : ‖w‖ - rVal * E.s ≤ 0
    · exact hnn.trans (Real.sqrt_nonneg _)
    · exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg _)
        (hcomp_sq.le.trans_eq (Real.sq_sqrt E.P_pos.le).symm)
  rw [hw_norm] at hsub_le
  have hdiv : ((E.k : ℝ) * aSeq hn z E.k) / E.A ≤ rVal * E.s + Real.sqrt E.P := by linarith
  rw [div_le_iff₀ E.A_pos] at hdiv
  linarith

/-- Exact Apollonius circle parameterization of `E.escDelta` when `0 ≤ E.escDelta.im`. -/
theorem apollonius_param (him : 0 ≤ E.escDelta.im) :
    ∃ zeta : ℝ, 0 ≤ zeta ∧ zeta ≤ 1 ∧
      ∃ uRe : ℝ, -1 ≤ uRe ∧ uRe ≤ 1 ∧
        qVal ^ 2 - ‖E.escDelta‖ ^ 2 = (1 - zeta ^ 2) * E.P ∧
        E.escDelta.re = (1 - rVal ^ 2) * E.s + uRe * rVal * zeta * Real.sqrt E.P ∧
        E.escDelta.im = Real.sqrt
          ((1 - rVal ^ 2) * (rVal * E.s - uRe * zeta * Real.sqrt E.P) ^ 2 +
            (1 - uRe ^ 2) * zeta ^ 2 * E.P) := by
  set w : ℂ := (E.s : ℂ) - E.escDelta
  have hw_eq : w = ((E.k : ℂ) * bSeq hn z E.k * star E.x0) / (E.A : ℂ) := by
    change (E.s : ℂ) - E.escDelta = _
    unfold escDelta s
    have hCx : E.C * star E.x0 = (E.X : ℂ) := by
      rw [E.C_eq_X_mul_x0, mul_assoc, E.x0_mul_star, mul_one]
    rw [Complex.ofReal_div]
    calc (E.X : ℂ) / (E.A : ℂ) - ((E.C - (E.k : ℂ) * bSeq hn z E.k) * star E.x0) / (E.A : ℂ)
        = ((E.X : ℂ) - (E.C * star E.x0 - (E.k : ℂ) * bSeq hn z E.k * star E.x0)) / (E.A : ℂ) := by
          rw [← sub_div]; congr 1; ring
      _ = ((E.k : ℂ) * bSeq hn z E.k * star E.x0) / (E.A : ℂ) := by rw [hCx]; ring
  have hw_norm : ‖w‖ = ((E.k : ℝ) * aSeq hn z E.k) / E.A := by
    have hnx : ‖star E.x0‖ = 1 := by rw [norm_star, E.norm_x0]
    rw [hw_eq, norm_div, norm_mul, norm_mul, hnx, mul_one, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg E.A_pos.le]
    rfl
  have hw_re_rel : (bSeq hn z E.k * star E.C).re = ((E.A * E.X) / (E.k : ℝ)) * w.re := by
    have hstC : star E.C = (E.X : ℂ) * star E.x0 := by
      rw [E.C_eq_X_mul_x0, star_mul, mul_comm]
      have hstX : star (E.X : ℂ) = (E.X : ℂ) := by simp
      rw [hstX]
    have h1 : bSeq hn z E.k * star E.C = (((E.A * E.X) / (E.k : ℝ) : ℝ) : ℂ) * w := by
      rw [hw_eq, hstC]
      have hk_ne : (E.k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := E.hk2; omega)
      have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
      push_cast; field_simp [hk_ne, hA_ne]
    rw [h1, Complex.re_ofReal_mul]
  have hfac_pos : 0 < (E.A * E.X) / (E.k : ℝ) := div_pos (mul_pos E.A_pos E.X_pos) E.kR_pos
  have hw_re_pos : 0 < w.re := by
    have hpos := E.hre_pos
    change 0 < (bSeq hn z E.k * star E.C).re at hpos
    rw [hw_re_rel] at hpos
    exact pos_of_mul_pos_right hpos hfac_pos.le
  have hw_re_lt : w.re < rVal * ‖w‖ := by
    have hk_esc := E.hkesc
    change (bSeq hn z E.k * star E.C).re < rVal * aSeq hn z E.k * E.X at hk_esc
    rw [hw_re_rel] at hk_esc
    have hrhs : rVal * aSeq hn z E.k * E.X = ((E.A * E.X) / (E.k : ℝ)) * (rVal * ‖w‖) := by
      rw [hw_norm]; field_simp [E.A_pos.ne', E.kR_pos.ne']
    rw [hrhs] at hk_esc
    exact lt_of_mul_lt_mul_left hk_esc hfac_pos.le
  have hw_sq_lt : (E.s - E.escDelta.re) ^ 2 <
      rVal ^ 2 * ((E.s - E.escDelta.re) ^ 2 + E.escDelta.im ^ 2) := by
    have h1 : w.re ^ 2 < (rVal * ‖w‖) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, rVal_pos]) hw_re_lt
    have hw_re_val : w.re = E.s - E.escDelta.re := by
      dsimp [w]
    have hw_norm_sq : ‖w‖ ^ 2 = (E.s - E.escDelta.re) ^ 2 + E.escDelta.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; dsimp [w]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [mul_pow, hw_re_val, hw_norm_sq] at h1
    exact h1
  have hdel_norm_sq : ‖E.escDelta‖ ^ 2 = E.escDelta.re ^ 2 + E.escDelta.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hapoll : (E.escDelta.re - (1 - rVal ^ 2) * E.s) ^ 2 <
      rVal ^ 2 * (‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2) := by
    have hid : rVal ^ 2 * (E.escDelta.re ^ 2 + E.escDelta.im ^ 2 - (1 - rVal ^ 2) * E.s ^ 2) -
        (E.escDelta.re - (1 - rVal ^ 2) * E.s) ^ 2 =
        rVal ^ 2 * ((E.s - E.escDelta.re) ^ 2 + E.escDelta.im ^ 2) - (E.s - E.escDelta.re) ^ 2 := by
      ring
    rw [hdel_norm_sq]; linarith
  have hrad_pos : 0 < ‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2 := by
    by_contra hle; push Not at hle
    have : rVal ^ 2 * (‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
    linarith [sq_nonneg (E.escDelta.re - (1 - rVal ^ 2) * E.s)]
  have hrad_le_P : ‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2 ≤ E.P := by
    unfold P
    have hq2 := pow_le_pow_left₀ (norm_nonneg _) E.norm_escDelta_le 2
    linarith
  let zeta := Real.sqrt ((‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2) / E.P)
  have hzeta_pos : 0 < zeta := Real.sqrt_pos.2 (div_pos hrad_pos E.P_pos)
  have hzeta_le1 : zeta ≤ 1 := by
    have hdiv1 : (‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2) / E.P ≤ 1 :=
      (div_le_one E.P_pos).2 hrad_le_P
    calc zeta ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv1
      _ = 1 := Real.sqrt_one
  have hzeta_sq : zeta ^ 2 * E.P = ‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2 := by
    dsimp [zeta]
    rw [Real.sq_sqrt (div_pos hrad_pos E.P_pos).le, div_mul_cancel₀ _ E.P_pos.ne']
  have hden_u_pos : 0 < rVal * zeta * Real.sqrt E.P :=
    mul_pos (mul_pos rVal_pos hzeta_pos) (Real.sqrt_pos.2 E.P_pos)
  let uRe := (E.escDelta.re - (1 - rVal ^ 2) * E.s) / (rVal * zeta * Real.sqrt E.P)
  have huRe_sq_lt1 : uRe ^ 2 < 1 := by
    dsimp [uRe]
    rw [div_pow, div_lt_one (sq_pos_of_pos hden_u_pos)]
    have hrhs : (rVal * zeta * Real.sqrt E.P) ^ 2 =
        rVal ^ 2 * (‖E.escDelta‖ ^ 2 - (1 - rVal ^ 2) * E.s ^ 2) := by
      calc (rVal * zeta * Real.sqrt E.P) ^ 2
          = rVal ^ 2 * (zeta ^ 2 * (Real.sqrt E.P) ^ 2) := by ring
        _ = rVal ^ 2 * (zeta ^ 2 * E.P) := by rw [Real.sq_sqrt E.P_pos.le]
        _ = _ := by rw [hzeta_sq]
    rwa [hrhs]
  have huRe_abs : |uRe| ≤ 1 := by
    by_contra hgt; push Not at hgt
    have : 1 < uRe ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.1 huRe_abs
  have hre_eq : E.escDelta.re = (1 - rVal ^ 2) * E.s + uRe * rVal * zeta * Real.sqrt E.P := by
    have hm : uRe * (rVal * zeta * Real.sqrt E.P) = E.escDelta.re - (1 - rVal ^ 2) * E.s :=
      div_mul_cancel₀ _ hden_u_pos.ne'
    linarith
  have him_sq_eq : E.escDelta.im ^ 2 =
      (1 - rVal ^ 2) * (rVal * E.s - uRe * zeta * Real.sqrt E.P) ^ 2 +
        (1 - uRe ^ 2) * zeta ^ 2 * E.P := by
    set sP := Real.sqrt E.P
    have hsP : E.P = sP ^ 2 := (Real.sq_sqrt E.P_pos.le).symm
    have hre_sP : E.escDelta.re = (1 - rVal ^ 2) * E.s + uRe * rVal * zeta * sP := hre_eq
    have h1 : E.escDelta.im ^ 2 = ‖E.escDelta‖ ^ 2 - E.escDelta.re ^ 2 := by linarith [hdel_norm_sq]
    have h2 : ‖E.escDelta‖ ^ 2 = (1 - rVal ^ 2) * E.s ^ 2 + zeta ^ 2 * E.P := by linarith [hzeta_sq]
    change E.escDelta.im ^ 2 =
      (1 - rVal ^ 2) * (rVal * E.s - uRe * zeta * sP) ^ 2 + (1 - uRe ^ 2) * zeta ^ 2 * E.P
    rw [h1, h2, hre_sP, hsP]
    ring
  refine ⟨zeta, hzeta_pos.le, hzeta_le1, uRe, hu_lo, hu_hi, ?_, hre_eq, ?_⟩
  · have hsub : (1 - zeta ^ 2) * E.P = E.P - zeta ^ 2 * E.P := by ring
    rw [hsub, hzeta_sq]; unfold P; ring
  · rw [← him_sq_eq, Real.sqrt_sq him]

end EscapeData

/-- Without loss of generality (by `z ↦ star ∘ z`), any `EscapeData` admits an `EscapeData`
with `0 ≤ E'.escDelta.im`. -/
theorem exists_escapeData_im_nonneg {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (E : EscapeData hn z) :
    ∃ z' : Fin n → ℂ, ∃ E' : EscapeData hn z', 0 ≤ E'.escDelta.im := by
  by_cases him : 0 ≤ E.escDelta.im
  · exact ⟨z, E, him⟩
  · refine ⟨conjTuple z, escapeDataConj E, ?_⟩
    rw [E.escDelta_conj, Complex.star_def, Complex.conj_im]
    linarith

/-! ### Outer-Arc Phase Bound on `Re y` (`y = x_0 * star p`) -/

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

theorem norm_two_h_sub_R_yUnit_le :
    ‖(2 * E.h : ℂ) - (E.R : ℂ) * E.yUnit‖ ≤ qVal + (1 - qVal) * E.R / (E.k : ℝ) := by
  have hk1 : 1 ≤ E.k - 1 := by have := E.hk2; omega
  have hN2 := biro_newton_second hn z E.hz0 (E.k - 1) hk1
  have hU_split : E.U = USeq hn z (E.k - 1) + E.C := by
    unfold U C
    conv_lhs => rw [show E.k = (E.k - 1) + 1 by have := E.hk2; omega, USeq_succ]
  have hk_eq : E.k = (E.k - 1) + 1 := by have := E.hk2; omega
  have hk_cast : (E.k : ℂ) = ((E.k - 1 : ℕ) : ℂ) + 1 := by
    conv_lhs => rw [hk_eq]
    push_cast; rfl
  have hid : 2 * E.U - (E.k : ℂ) * E.C =
      (∑ j ∈ Finset.range (E.k - 1), CSeq hn z j * powerSum z (E.k - 1 - j)) + E.C := by
    rw [hU_split, hk_cast]
    unfold C
    linear_combination hN2
  have hnorm_sum : ‖∑ j ∈ Finset.range (E.k - 1), CSeq hn z j * powerSum z (E.k - 1 - j)‖ ≤
      qVal * E.Vm := by
    rw [E.Vm_eq_sum_range]
    calc ‖∑ j ∈ Finset.range (E.k - 1), CSeq hn z j * powerSum z (E.k - 1 - j)‖
        ≤ ∑ j ∈ Finset.range (E.k - 1), ‖CSeq hn z j * powerSum z (E.k - 1 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (E.k - 1), XSeq hn z j * qVal := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul]
          have hjm := Finset.mem_range.1 hj
          exact mul_le_mul_of_nonneg_left
            (E.hS (E.k - 1 - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩))
            (norm_nonneg _)
      _ = qVal * ∑ j ∈ Finset.range (E.k - 1), XSeq hn z j := by
          rw [← Finset.sum_mul, mul_comm]
  have hnorm_UC : ‖2 * E.U - (E.k : ℂ) * E.C‖ ≤ qVal * E.V + (1 - qVal) * E.X := by
    rw [hid]
    calc ‖(∑ j ∈ Finset.range (E.k - 1), CSeq hn z j * powerSum z (E.k - 1 - j)) + E.C‖
        ≤ ‖∑ j ∈ Finset.range (E.k - 1), CSeq hn z j * powerSum z (E.k - 1 - j)‖ + ‖E.C‖ :=
          norm_add_le _ _
      _ ≤ qVal * E.Vm + E.X := add_le_add hnorm_sum le_rfl
      _ = qVal * E.V + (1 - qVal) * E.X := by rw [E.Vm_eq]; ring
  have hlhs_eq : ((2 * E.U - (E.k : ℂ) * E.C) * star E.pUnit) / (E.V : ℂ) =
      (2 * E.h : ℂ) - (E.R : ℂ) * E.yUnit := by
    rw [E.U_eq_hV_pUnit, E.C_eq_X_mul_x0, E.R_eq_kX_div_V]
    have h1 : (2 * (((E.h * E.V : ℝ) : ℂ) * E.pUnit) - (E.k : ℂ) * ((E.X : ℂ) * E.x0)) * star E.pUnit =
        2 * ((E.h * E.V : ℝ) : ℂ) * (E.pUnit * star E.pUnit) -
          (E.k : ℂ) * (E.X : ℂ) * (E.x0 * star E.pUnit) := by ring
    rw [h1, E.pUnit_mul_star, mul_one]; unfold yUnit
    have hV_ne : (E.V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.V_pos.ne'
    push_cast; field_simp [hV_ne]
  rw [← hlhs_eq, norm_div, norm_mul, norm_star, E.norm_pUnit, mul_one,
      Complex.norm_real, Real.norm_of_nonneg E.V_pos.le, div_le_iff₀ E.V_pos]
  have hrhs_eq : (qVal + (1 - qVal) * E.R / (E.k : ℝ)) * E.V = qVal * E.V + (1 - qVal) * E.X := by
    rw [E.R_eq_kX_div_V]
    field_simp [E.kR_pos.ne', E.V_pos.ne']
  rwa [hrhs_eq]

theorem four_h_R_re_yUnit_ge :
    4 * E.h ^ 2 + E.R ^ 2 - (qVal + (1 - qVal) * E.R / (E.k : ℝ)) ^ 2 ≤
      4 * E.h * E.R * E.yUnit.re := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) E.norm_two_h_sub_R_yUnit_le 2
  have hexp : ‖(2 * E.h : ℂ) - (E.R : ℂ) * E.yUnit‖ ^ 2 =
      4 * E.h ^ 2 + E.R ^ 2 - 4 * E.h * E.R * E.yUnit.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination E.R ^ 2 * E.yUnit_re_sq_add_im_sq
  linarith

/-! ### `X`-Weighted Power-Sum Mean `m` and Exact Finite-`k` Disk `2` -/

noncomputable def mMean : ℂ :=
  (∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j)) / (E.V : ℂ)

theorem sum_X_powerSum_eq :
    ∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j) = (E.V : ℂ) * E.mMean := by
  unfold mMean
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 E.V_pos.ne')).symm

theorem norm_mMean_le : ‖E.mMean‖ ≤ qVal := by
  unfold mMean
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg E.V_pos.le, div_le_iff₀ E.V_pos]
  calc ‖∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j)‖
      ≤ ∑ j ∈ Finset.range E.k, ‖(XSeq hn z j : ℂ) * powerSum z (E.k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range E.k, XSeq hn z j * qVal := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (XSeq_nonneg hn z j)]
        have hjm := Finset.mem_range.1 hj
        exact mul_le_mul_of_nonneg_left
          (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩))
          (XSeq_nonneg hn z j)
    _ = qVal * E.V := by rw [← Finset.sum_mul, mul_comm]; rfl

theorem weighted_var_mMean :
    ∑ j ∈ Finset.range E.k, XSeq hn z j * ‖powerSum z (E.k - j) - E.mMean‖ ^ 2 ≤
      E.V * (qVal ^ 2 - ‖E.mMean‖ ^ 2) := by
  have hsumX : ∑ j ∈ Finset.range E.k, XSeq hn z j = E.V := rfl
  have hvar := complex_weighted_variance_eq (Finset.range E.k)
    (fun j => XSeq hn z j) (fun j => powerSum z (E.k - j)) hsumX E.sum_X_powerSum_eq
  rw [hvar]
  have hsum_le : ∑ j ∈ Finset.range E.k, XSeq hn z j * ‖powerSum z (E.k - j)‖ ^ 2 ≤
      E.V * qVal ^ 2 := by
    calc ∑ j ∈ Finset.range E.k, XSeq hn z j * ‖powerSum z (E.k - j)‖ ^ 2
        ≤ ∑ j ∈ Finset.range E.k, XSeq hn z j * qVal ^ 2 := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (XSeq_nonneg hn z j)
          have hjm := Finset.mem_range.1 hj
          exact pow_le_pow_left₀ (norm_nonneg _)
            (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩)) 2
      _ = E.V * qVal ^ 2 := by rw [← Finset.sum_mul]; rfl
  linarith

/-- **Exact Finite-`k` Disk `2`**: containment of `E.mMean` from Biró's second identity at `l = k`. -/
theorem disk2_bound :
    ‖E.mMean - ((2 : ℂ) - ((E.R / E.h : ℝ) : ℂ) * E.yUnit)‖ ≤
      (((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / (E.v * E.h)) +
        (Real.sqrt (1 - E.h ^ 2) / E.h) * Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2) := by
  have hh_pos : 0 < E.h := lt_of_lt_of_le cVal_pos E.h_bounds.1
  have hhV_pos : 0 < E.h * E.V := mul_pos hh_pos E.V_pos
  have hN2 := biro_newton_second hn z E.hz0 E.k (by have := E.hk2; omega)
  have hCk : CSeq hn z E.k = E.C + bSeq hn z E.k := by
    unfold C
    conv_lhs => rw [show E.k = (E.k - 1) + 1 by have := E.hk2; omega, CSeq_succ]
    rw [show E.k - 1 + 1 = E.k by have := E.hk2; omega]
  have hdecomp : ∑ j ∈ Finset.range E.k, CSeq hn z j * powerSum z (E.k - j) =
      ((E.h * E.V : ℝ) : ℂ) * E.pUnit * E.mMean +
        ∑ j ∈ Finset.range E.k,
          (CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit) *
            (powerSum z (E.k - j) - E.mMean) := by
    have hexp : ∀ j ∈ Finset.range E.k,
        (CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit) *
          (powerSum z (E.k - j) - E.mMean) =
        CSeq hn z j * powerSum z (E.k - j) - CSeq hn z j * E.mMean -
          ((E.h : ℝ) : ℂ) * E.pUnit * ((XSeq hn z j : ℂ) * powerSum z (E.k - j)) +
          ((E.h : ℝ) : ℂ) * E.pUnit * E.mMean * (XSeq hn z j : ℂ) := fun _ _ => by push_cast; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsumC : ∑ j ∈ Finset.range E.k, CSeq hn z j = E.U := rfl
    have hsumX : ∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) = (E.V : ℂ) := by
      unfold V VSeq; push_cast; rfl
    rw [hsumC, E.sum_X_powerSum_eq, hsumX, E.U_eq_hV_pUnit]
    push_cast; ring
  have hcs := complex_weighted_cs_norm_sq (Finset.range E.k)
    (fun j => XSeq hn z j)
    (fun j => CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit)
    (fun j => powerSum z (E.k - j) - E.mMean)
    (fun j hj => E.hXpos j (Finset.mem_range.1 hj))
  have hfac1 : ∑ j ∈ Finset.range E.k,
      ‖CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit‖ ^ 2 / XSeq hn z j =
      (1 - E.h ^ 2) * E.V := by
    have hpt : ∀ j ∈ Finset.range E.k,
        ‖CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit‖ ^ 2 / XSeq hn z j =
          (1 + E.h ^ 2) * XSeq hn z j - 2 * E.h * (CSeq hn z j * star E.pUnit).re := by
      intro j hj
      have hXp : XSeq hn z j ≠ 0 := (E.hXpos j (Finset.mem_range.1 hj)).ne'
      have hnorm_sub : ∀ (u p : ℂ) (c : ℝ),
          ‖u - (c : ℂ) * p‖ ^ 2 = ‖u‖ ^ 2 + c ^ 2 * ‖p‖ ^ 2 - 2 * c * (u * star p).re := by
        intro u p c
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      have hsq : ‖CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit‖ ^ 2 =
          XSeq hn z j ^ 2 + (E.h * XSeq hn z j) ^ 2 * ‖E.pUnit‖ ^ 2 -
            2 * (E.h * XSeq hn z j) * (CSeq hn z j * star E.pUnit).re :=
        hnorm_sub (CSeq hn z j) E.pUnit (E.h * XSeq hn z j)
      rw [hsq, E.norm_pUnit, one_pow, mul_one]
      field_simp [hXp]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hre_U : ∑ j ∈ Finset.range E.k, (CSeq hn z j * star E.pUnit).re = E.h * E.V := by
      have h1 : ∑ j ∈ Finset.range E.k, (CSeq hn z j * star E.pUnit).re =
          ((∑ j ∈ Finset.range E.k, CSeq hn z j) * star E.pUnit).re := by
        rw [Finset.sum_mul]; exact (Complex.re_sum _ _).symm
      rw [h1]
      change (E.U * star E.pUnit).re = E.h * E.V
      rw [E.U_eq_hV_pUnit, mul_assoc, E.pUnit_mul_star, mul_one, Complex.ofReal_re]
    rw [hre_U]; change (1 + E.h ^ 2) * E.V - 2 * E.h * (E.h * E.V) = _; ring
  have h1mh2_nn : 0 ≤ 1 - E.h ^ 2 := by nlinarith [E.h_bounds.1, E.h_bounds.2.1, cVal_pos]
  have hq2m_nn : 0 ≤ qVal ^ 2 - ‖E.mMean‖ ^ 2 :=
    sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) E.norm_mMean_le 2)
  have herr_norm : ‖∑ j ∈ Finset.range E.k,
      (CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit) *
        (powerSum z (E.k - j) - E.mMean)‖ ≤
      E.V * (Real.sqrt (1 - E.h ^ 2) * Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2)) := by
    have hsq : ‖∑ j ∈ Finset.range E.k,
        (CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit) *
          (powerSum z (E.k - j) - E.mMean)‖ ^ 2 ≤
        (E.V * (Real.sqrt (1 - E.h ^ 2) * Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1mh2_nn, Real.sq_sqrt hq2m_nn]
      rw [hfac1] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left E.weighted_var_mMean
        (mul_nonneg h1mh2_nn E.V_pos.le)).trans_eq (by ring))
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
      (mul_nonneg E.V_pos.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hsq
  have hdiff_eq : E.mMean - ((2 : ℂ) - ((E.R / E.h : ℝ) : ℂ) * E.yUnit) =
      (-((E.k : ℂ) * bSeq hn z E.k) -
        ∑ j ∈ Finset.range E.k,
          (CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit) *
            (powerSum z (E.k - j) - E.mMean)) *
        star E.pUnit / ((E.h * E.V : ℝ) : ℂ) := by
    have hrel : -((E.k : ℂ) * bSeq hn z E.k) -
        ∑ j ∈ Finset.range E.k,
          (CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit) *
            (powerSum z (E.k - j) - E.mMean) =
        ((E.h * E.V : ℝ) : ℂ) * E.pUnit * E.mMean - 2 * E.U + (E.k : ℂ) * E.C := by
      change 2 * E.U - (E.k : ℂ) * CSeq hn z E.k = _ at hN2
      rw [hCk] at hN2
      linear_combination hN2 + hdecomp
    rw [hrel, E.U_eq_hV_pUnit, E.C_eq_X_mul_x0, E.R_eq_kX_div_V]
    have h1 : (((E.h * E.V : ℝ) : ℂ) * E.pUnit * E.mMean -
        2 * (((E.h * E.V : ℝ) : ℂ) * E.pUnit) + (E.k : ℂ) * ((E.X : ℂ) * E.x0)) * star E.pUnit =
        ((E.h * E.V : ℝ) : ℂ) * E.mMean * (E.pUnit * star E.pUnit) -
          2 * ((E.h * E.V : ℝ) : ℂ) * (E.pUnit * star E.pUnit) +
          (E.k : ℂ) * (E.X : ℂ) * (E.x0 * star E.pUnit) := by ring
    rw [h1, E.pUnit_mul_star, mul_one, mul_one]; unfold yUnit
    have hh_ne : (E.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh_pos.ne'
    have hV_ne : (E.V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.V_pos.ne'
    push_cast; field_simp [hh_ne, hV_ne]; ring
  rw [hdiff_eq, norm_div, norm_mul, norm_star, E.norm_pUnit, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hhV_pos.le, div_le_iff₀ hhV_pos]
  have htri : ‖-((E.k : ℂ) * bSeq hn z E.k) -
      ∑ j ∈ Finset.range E.k,
        (CSeq hn z j - ((E.h * XSeq hn z j : ℝ) : ℂ) * E.pUnit) *
          (powerSum z (E.k - j) - E.mMean)‖ ≤
      (E.k : ℝ) * aSeq hn z E.k +
        E.V * (Real.sqrt (1 - E.h ^ 2) * Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2)) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ herr_norm)
    rw [norm_neg, norm_mul, Complex.norm_natCast]; rfl
  refine htri.trans (le_of_le_of_eq (add_le_add E.escStep_bound le_rfl) ?_)
  have hV_eq : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  rw [hV_eq]
  field_simp [E.kR_pos.ne', E.A_pos.ne', E.v_pos.ne', hh_pos.ne']

end EscapeData

/-! ### First-Identity `L^2(a_j / A)` Projection, Exact Finite-`k` Disks `1u` & `1s`, and 3-Disk Separation -/

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

theorem gamM_eq_zero_dep :
    E.gamM = (1 + (E.dV - E.s / (E.k : ℝ)) / rVal) / E.vm - 1 / rVal := by
  unfold gamM
  rw [E.m1_eq]
  have hvm := E.vm_eq
  have hr_ne : rVal ≠ 0 := rVal_pos.ne'
  have hvm_ne : E.vm ≠ 0 := E.vm_pos.ne'
  have hv_eq : E.v = E.vm + E.s / (E.k : ℝ) := by linarith [hvm]
  rw [hv_eq]
  field_simp [hr_ne, hvm_ne]
  ring

/-- Core `L^2(a_j / A)` projection of Biró's first summed Newton identity at `l = k`. -/
theorem weighted_b_powerSum_bound :
    ‖(∑ j ∈ Finset.range E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j)) -
        ((rVal * E.V : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))‖ ≤
      (E.k : ℝ) * E.A *
        Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) := by
  classical
  let uPhase : ℕ → ℂ := fun j =>
    if bSeq hn z j = 0 then 1 else bSeq hn z j / (aSeq hn z j : ℂ)
  have hu_norm : ∀ j, ‖uPhase j‖ = 1 := by
    intro j; dsimp [uPhase]
    split_ifs with h0
    · exact norm_one
    · have ha_pos : 0 < aSeq hn z j := norm_pos_iff.2 h0
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      exact div_self ha_pos.ne'
  have hu_mul : ∀ j, (aSeq hn z j : ℂ) * uPhase j = bSeq hn z j := by
    intro j; dsimp [uPhase]
    split_ifs with h0
    · have ha0 : aSeq hn z j = 0 := by unfold aSeq; rw [h0, norm_zero]
      rw [ha0, h0]; simp
    · have ha_ne : (aSeq hn z j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_pos_iff.2 h0).ne'
      exact mul_div_cancel₀ _ ha_ne
  have hu_star_mul : ∀ j, (aSeq hn z j : ℂ) * star (uPhase j) = star (bSeq hn z j) := by
    intro j
    have h1 := congrArg star (hu_mul j)
    rw [star_mul, mul_comm] at h1
    have hst_a : star (aSeq hn z j : ℂ) = (aSeq hn z j : ℂ) := by simp
    rwa [hst_a] at h1
  have hu_unit : ∀ j, star (uPhase j) * uPhase j = 1 := by
    intro j
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hu_norm j, one_pow, Complex.ofReal_one]
  have hsum_a : ∑ j ∈ Finset.range E.k, aSeq hn z j = E.A := by
    unfold A ASeq
    rw [show E.k - 1 + 1 = E.k by have := E.hk2; omega]
  have hmean_Z : ∑ j ∈ Finset.range E.k,
      (aSeq hn z j : ℂ) * (uPhase j * powerSum z (E.k - j)) =
      (E.A : ℂ) * (E.x0 * E.escDelta) := by
    have h1 : ∀ j ∈ Finset.range E.k,
        (aSeq hn z j : ℂ) * (uPhase j * powerSum z (E.k - j)) =
        bSeq hn z j * powerSum z (E.k - j) := fun j _ => by
      rw [← mul_assoc, hu_mul j]
    rw [Finset.sum_congr rfl h1]
    have hN1 := biro_newton_first hn z E.hz0 (l := E.k) (by have := E.hk2; omega)
    rw [← hN1]
    unfold escDelta C
    have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
    have h2 : (E.A : ℂ) * (E.x0 * (((CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k) * star E.x0) / (E.A : ℂ))) =
        (CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k) * (star E.x0 * E.x0) := by
      field_simp [hA_ne]
    rw [h2, E.star_x0_mul, mul_one]
  have hvar_Z : ∑ j ∈ Finset.range E.k,
      aSeq hn z j * ‖uPhase j * powerSum z (E.k - j) - E.x0 * E.escDelta‖ ^ 2 ≤
      E.A * (qVal ^ 2 - ‖E.escDelta‖ ^ 2) := by
    have hv := complex_weighted_variance_eq (Finset.range E.k)
      (fun j => aSeq hn z j) (fun j => uPhase j * powerSum z (E.k - j)) hsum_a hmean_Z
    rw [hv, norm_mul, E.norm_x0, one_mul]
    have hsum_le : ∑ j ∈ Finset.range E.k,
        aSeq hn z j * ‖uPhase j * powerSum z (E.k - j)‖ ^ 2 ≤ E.A * qVal ^ 2 := by
      calc ∑ j ∈ Finset.range E.k, aSeq hn z j * ‖uPhase j * powerSum z (E.k - j)‖ ^ 2
          ≤ ∑ j ∈ Finset.range E.k, aSeq hn z j * qVal ^ 2 := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (aSeq_nonneg hn z j)
            rw [norm_mul, hu_norm j, one_mul]
            have hjm := Finset.mem_range.1 hj
            exact pow_le_pow_left₀ (norm_nonneg _)
              (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩)) 2
        _ = E.A * qVal ^ 2 := by rw [← Finset.sum_mul, hsum_a]
    linarith
  let alpha : ℂ := (((E.k : ℝ) * E.v : ℝ) : ℂ) * (star E.x0 * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))
  have hmean_J : ∑ j ∈ Finset.range E.k,
      (aSeq hn z j : ℂ) * ((j : ℂ) * star (uPhase j)) = (E.A : ℂ) * alpha := by
    have h1 : ∀ j ∈ Finset.range E.k,
        (aSeq hn z j : ℂ) * ((j : ℂ) * star (uPhase j)) =
        star ((j : ℂ) * bSeq hn z j) := fun j _ => by
      calc (aSeq hn z j : ℂ) * ((j : ℂ) * star (uPhase j))
          = (j : ℂ) * ((aSeq hn z j : ℂ) * star (uPhase j)) := by ring
        _ = (j : ℂ) * star (bSeq hn z j) := by rw [hu_star_mul j]
        _ = star ((j : ℂ) * bSeq hn z j) := by simp
    rw [Finset.sum_congr rfl h1]
    change (∑ j ∈ Finset.range E.k, (starRingEnd ℂ) ((j : ℂ) * bSeq hn z j)) = _
    rw [← map_sum, sum_mul_bSeq_eq hn z E.k (by have := E.hk2; omega)]
    change star ((E.k : ℂ) * E.C - E.U) = (E.A : ℂ) * alpha
    rw [E.C_eq_X_mul_x0, E.U_eq_hV_pUnit]
    have hstar_p : star E.pUnit = star E.x0 * E.yUnit := by
      unfold yUnit; rw [← mul_assoc, E.star_x0_mul, one_mul]
    have hV_eq : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    have hkX_eq : (E.k : ℝ) * E.X = E.R * ((E.k : ℝ) * E.A * E.v) := by
      rw [← hV_eq, E.R_eq_kX_div_V, div_mul_cancel₀ _ E.V_pos.ne']
    have hstX : star (E.X : ℂ) = (E.X : ℂ) := by simp
    have hstHV : star ((E.h * E.V : ℝ) : ℂ) = ((E.h * E.V : ℝ) : ℂ) := by simp
    simp only [star_sub, star_mul, star_natCast]
    rw [hstX, hstHV, hstar_p]
    change star E.x0 * (E.X : ℂ) * (E.k : ℂ) -
        star E.x0 * E.yUnit * ((E.h * E.V : ℝ) : ℂ) =
      (E.A : ℂ) * ((((E.k : ℝ) * E.v : ℝ) : ℂ) * (star E.x0 * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)))
    rw [hV_eq]
    have hcast_kX : star E.x0 * (E.X : ℂ) * (E.k : ℂ) =
        (((E.k : ℝ) * E.X : ℝ) : ℂ) * star E.x0 := by push_cast; ring
    rw [hcast_kX, hkX_eq]
    push_cast; ring
  have hvar_J : ∑ j ∈ Finset.range E.k,
      aSeq hn z j * ‖(j : ℂ) * star (uPhase j) - alpha‖ ^ 2 ≤
      (E.k : ℝ) ^ 2 * E.A * max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2) := by
    have hv := complex_weighted_variance_eq (Finset.range E.k)
      (fun j => aSeq hn z j) (fun j => (j : ℂ) * star (uPhase j)) hsum_a hmean_J
    rw [hv]
    have hsum_j2 : ∑ j ∈ Finset.range E.k, aSeq hn z j * ‖(j : ℂ) * star (uPhase j)‖ ^ 2 =
        (E.k : ℝ) ^ 2 * E.A * E.m2 := by
      have hpt : ∀ j ∈ Finset.range E.k,
          aSeq hn z j * ‖(j : ℂ) * star (uPhase j)‖ ^ 2 = (j : ℝ) ^ 2 * aSeq hn z j := by
        intro j _
        have hnu : ‖star (uPhase j)‖ = 1 := by rw [norm_star, hu_norm j]
        rw [norm_mul, hnu, mul_one, Complex.norm_natCast, mul_comm]
      rw [Finset.sum_congr rfl hpt]
      change E.M2 = _
      unfold m2
      have hk2A_ne : ((E.k : ℝ) ^ 2 * E.A) ≠ 0 := (mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos).ne'
      exact (mul_div_cancel₀ _ hk2A_ne).symm
    have hnorm_alpha : ‖alpha‖ ^ 2 =
        ((E.k : ℝ) * E.v) ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2 := by
      have hnx : ‖star E.x0‖ = 1 := by rw [norm_star, E.norm_x0]
      change ‖(((E.k : ℝ) * E.v : ℝ) : ℂ) * (star E.x0 * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))‖ ^ 2 = _
      rw [norm_mul, norm_mul, hnx, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg E.kR_pos.le E.v_pos.le), mul_pow]
    rw [hsum_j2, hnorm_alpha]
    have hex : (E.k : ℝ) ^ 2 * E.A * E.m2 -
        E.A * (((E.k : ℝ) * E.v) ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2) =
        (E.k : ℝ) ^ 2 * E.A * (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2) := by ring
    rw [hex]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _)
      (mul_nonneg (sq_nonneg _) E.A_pos.le)
  have hident : ∑ j ∈ Finset.range E.k,
      (aSeq hn z j : ℂ) * (((j : ℂ) * star (uPhase j) - alpha) *
        (uPhase j * powerSum z (E.k - j) - E.x0 * E.escDelta)) =
      (∑ j ∈ Finset.range E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j)) -
        ((rVal * E.V : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) := by
    have hpt : ∀ j ∈ Finset.range E.k,
        (aSeq hn z j : ℂ) * (((j : ℂ) * star (uPhase j) - alpha) *
          (uPhase j * powerSum z (E.k - j) - E.x0 * E.escDelta)) =
        (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j) -
          ((aSeq hn z j : ℂ) * ((j : ℂ) * star (uPhase j))) * (E.x0 * E.escDelta) -
          alpha * ((aSeq hn z j : ℂ) * (uPhase j * powerSum z (E.k - j))) +
          (aSeq hn z j : ℂ) * (alpha * (E.x0 * E.escDelta)) := by
      intro j _
      have h1 : (aSeq hn z j : ℂ) * ((j : ℂ) * star (uPhase j)) * (uPhase j * powerSum z (E.k - j)) =
          (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * (star (uPhase j) * uPhase j) * powerSum z (E.k - j) := by
        push_cast; ring
      rw [hu_unit j, mul_one] at h1
      linear_combination h1
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_aC : ∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) = (E.A : ℂ) := by
      rw [← hsum_a]; push_cast; rfl
    rw [hmean_J, hmean_Z, hsum_aC]
    have hcenter : (E.A : ℂ) * alpha * (E.x0 * E.escDelta) =
        ((rVal * E.V : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) := by
      have hV_eq : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
      have hr_ne : (rVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 rVal_pos.ne'
      calc (E.A : ℂ) * alpha * (E.x0 * E.escDelta)
          = (E.A : ℂ) * ((((E.k : ℝ) * E.v : ℝ) : ℂ) *
              (star E.x0 * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))) * (E.x0 * E.escDelta) := rfl
        _ = (((E.k : ℝ) * E.A * E.v : ℝ) : ℂ) * (star E.x0 * E.x0) *
              (E.escDelta * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) := by push_cast; ring
        _ = (E.V : ℂ) * (E.escDelta * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) := by
              rw [E.star_x0_mul, mul_one, ← hV_eq]
        _ = ((rVal * E.V : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) := by
              unfold escMu; push_cast; field_simp [hr_ne]
    rw [hcenter]; ring
  rw [← hident]
  have hcs := complex_nonneg_weighted_cs_norm_sq (Finset.range E.k)
    (fun j => aSeq hn z j)
    (fun j => (j : ℂ) * star (uPhase j) - alpha)
    (fun j => uPhase j * powerSum z (E.k - j) - E.x0 * E.escDelta)
    (fun j _ => aSeq_nonneg hn z j)
  have hsig_nn : 0 ≤ qVal ^ 2 - ‖E.escDelta‖ ^ 2 :=
    sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) E.norm_escDelta_le 2)
  have hsq : ‖∑ j ∈ Finset.range E.k,
      (aSeq hn z j : ℂ) * (((j : ℂ) * star (uPhase j) - alpha) *
        (uPhase j * powerSum z (E.k - j) - E.x0 * E.escDelta))‖ ^ 2 ≤
      ((E.k : ℝ) * E.A *
        Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hsig_nn (le_max_left _ _))]
    have hprod := mul_le_mul hvar_J hvar_Z
      (Finset.sum_nonneg fun j _ => mul_nonneg (aSeq_nonneg hn z j) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) E.A_pos.le) (le_max_left _ _))
    exact hcs.trans (hprod.trans_eq (by ring))
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
    (mul_nonneg E.kA_pos.le (Real.sqrt_nonneg _)) hsq

theorem sum_ja_range_eq_Ico :
    ∑ j ∈ Finset.range E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j) =
      ∑ j ∈ Finset.Ico 1 E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j) := by
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]
    have := E.hk2; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  simp

theorem sum_X_shift_diff_le :
    ‖(E.V : ℂ) * E.mMean -
        ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)‖ ≤
      qVal * (E.s * E.A) := by
  rw [← E.sum_X_powerSum_eq, ← E.X_eq_sA]
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]
    have := E.hk2; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton, Nat.sub_zero]
  have hcomb : (XSeq hn z 0 : ℂ) * powerSum z E.k +
      (∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j)) -
      (∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)) =
      (XSeq hn z 0 : ℂ) * powerSum z E.k +
        ∑ j ∈ Finset.Ico 1 E.k, ((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) *
          powerSum z (E.k - j) := by
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [hcomb]
  have htel : ∀ m, 1 ≤ m →
      XSeq hn z 0 + ∑ j ∈ Finset.Ico 1 m, (XSeq hn z j - XSeq hn z (j - 1)) =
        XSeq hn z (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp
      | succ q =>
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have h1 := ih (by omega)
        simp only [Nat.add_sub_cancel] at h1 ⊢
        linarith
  calc ‖(XSeq hn z 0 : ℂ) * powerSum z E.k +
          ∑ j ∈ Finset.Ico 1 E.k, ((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) *
            powerSum z (E.k - j)‖
      ≤ ‖(XSeq hn z 0 : ℂ) * powerSum z E.k‖ +
          ∑ j ∈ Finset.Ico 1 E.k,
            ‖((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ XSeq hn z 0 * qVal +
          ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z j - XSeq hn z (j - 1)) * qVal := by
        refine add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (XSeq_nonneg hn z 0)]
          exact mul_le_mul_of_nonneg_left
            (E.hS E.k (Finset.mem_Icc.2 ⟨by have := E.hk2; omega, by have := E.hk_le; omega⟩))
            (XSeq_nonneg hn z 0)
        · obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
          have hnn : 0 ≤ XSeq hn z j - XSeq hn z (j - 1) := sub_nonneg.2 (E.hXmono j hj1 hjk)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left
            (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩)) hnn
    _ = qVal * E.X := by
        rw [← Finset.sum_mul, ← add_mul, htel E.k (by have := E.hk2; omega), mul_comm]; rfl

/-- **Exact Finite-`k` Disk `1u`** (unshifted `L^1` first-identity disk). -/
theorem disk1u_bound :
    ‖E.mMean - E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)‖ ≤
      Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v) +
        qVal * (rVal / (E.k : ℝ) + E.L1) / (rVal * E.v) := by
  have hrV_pos : 0 < rVal * E.V := mul_pos rVal_pos E.V_pos
  have hrv_pos : 0 < rVal * E.v := mul_pos rVal_pos E.v_pos
  have hdecomp : ((rVal * E.V : ℝ) : ℂ) *
      (E.mMean - E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) =
      (rVal : ℂ) * ((E.V : ℂ) * E.mMean -
        ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)) -
      (∑ j ∈ Finset.Ico 1 E.k,
        (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)) +
      ((∑ j ∈ Finset.range E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j)) -
        ((rVal * E.V : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))) := by
    rw [E.sum_ja_range_eq_Ico]
    have hsplit : ∑ j ∈ Finset.Ico 1 E.k,
        (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j) =
        (∑ j ∈ Finset.Ico 1 E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j)) -
          (rVal : ℂ) * ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
    rw [hsplit]; push_cast; ring
  have hterm1 : ‖(rVal : ℂ) * ((E.V : ℂ) * E.mMean -
      ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j))‖ ≤
      qVal * rVal * E.A := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg rVal_pos.le]
    calc rVal * ‖(E.V : ℂ) * E.mMean -
            ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)‖
        ≤ rVal * (qVal * (E.s * E.A)) := mul_le_mul_of_nonneg_left E.sum_X_shift_diff_le rVal_pos.le
      _ ≤ rVal * (qVal * (1 * E.A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right E.s_le_one E.A_pos.le) qVal_pos.le)
            rVal_pos.le
      _ = qVal * rVal * E.A := by ring
  have hterm2 : ‖∑ j ∈ Finset.Ico 1 E.k,
      (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)‖ ≤
      qVal * ((E.k : ℝ) * E.A * E.L1) := by
    have hL1_eq : ∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| =
        (E.k : ℝ) * E.A * E.L1 := by
      unfold L1
      set S1 := ∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|
      field_simp [E.kR_pos.ne', E.A_pos.ne']
    calc ‖∑ j ∈ Finset.Ico 1 E.k,
            (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)‖
        ≤ ∑ j ∈ Finset.Ico 1 E.k,
            ‖(((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 1 E.k,
            |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| * qVal := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hjk := (Finset.mem_Ico.1 hj).2
          exact mul_le_mul_of_nonneg_left
            (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩))
            (abs_nonneg _)
      _ = qVal * ((E.k : ℝ) * E.A * E.L1) := by rw [← Finset.sum_mul, hL1_eq, mul_comm]
  have htot := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hterm1 hterm2))
    E.weighted_b_powerSum_bound)
  rw [← hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrV_pos.le] at htot
  have hV_eq : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  rw [← le_div_iff₀' hrV_pos] at htot
  refine htot.trans_eq ?_
  rw [hV_eq]
  field_simp [E.kR_pos.ne', E.A_pos.ne', rVal_pos.ne', E.v_pos.ne']
  ring

/-- **Exact Finite-`k` Disk `1s`** (mean-shifted `L^2` first-identity disk around `γ_M = m_1 / v_m`). -/
theorem disk1s_bound :
    ‖E.mMean - (((rVal / E.gamM : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)))‖ ≤
      (rVal / E.gamM) *
        (Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v)) +
      (E.s / ((E.k : ℝ) * E.v)) * qVal +
      (Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM) *
        Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2) := by
  have hgV_pos : 0 < E.gamM * E.V := mul_pos E.gamM_pos E.V_pos
  have hsum_zero : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← E.M_eq_Ico]
    change E.M - E.gamM * E.Vm = 0
    have hVm : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    have hM : E.M = (E.k : ℝ) * E.A * E.m1 := by unfold m1; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    rw [hVm, hM]
    calc (E.k : ℝ) * E.A * E.m1 - E.gamM * ((E.k : ℝ) * E.A * E.vm)
        = (E.k : ℝ) * E.A * (E.m1 - E.gamM * E.vm) := by ring
      _ = 0 := by rw [E.gamM_mul_vm, sub_self, mul_zero]
  have hdecomp : ((E.gamM * E.V : ℝ) : ℂ) *
      (E.mMean - (((rVal / E.gamM : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)))) =
      (E.gamM : ℂ) * ((E.V : ℂ) * E.mMean -
        ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)) -
      (∑ j ∈ Finset.Ico 1 E.k,
        (((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ) *
          (powerSum z (E.k - j) - E.mMean)) +
      ((∑ j ∈ Finset.range E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j)) -
        ((rVal * E.V : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))) := by
    rw [E.sum_ja_range_eq_Ico]
    have hsplit : ∑ j ∈ Finset.Ico 1 E.k,
        (((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ) *
          (powerSum z (E.k - j) - E.mMean) =
        (∑ j ∈ Finset.Ico 1 E.k, (((j : ℝ) * aSeq hn z j : ℝ) : ℂ) * powerSum z (E.k - j)) -
          (E.gamM : ℂ) * (∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)) -
          ((∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) : ℝ) : ℂ) *
            E.mMean := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, hsum_zero, Complex.ofReal_zero, zero_mul, sub_zero]
    have hg_ne : (E.gamM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.gamM_pos.ne'
    push_cast; field_simp [hg_ne]; ring
  have hterm1 : ‖(E.gamM : ℂ) * ((E.V : ℂ) * E.mMean -
      ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j))‖ ≤
      E.gamM * (qVal * (E.s * E.A)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg E.gamM_pos.le]
    exact mul_le_mul_of_nonneg_left E.sum_X_shift_diff_le E.gamM_pos.le
  have hterm2 : ‖∑ j ∈ Finset.Ico 1 E.k,
      (((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ) *
        (powerSum z (E.k - j) - E.mMean)‖ ≤
      (E.k : ℝ) * E.A *
        (Real.sqrt (E.v * max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm)) *
          Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2)) := by
    have hcs := complex_weighted_cs_norm_sq (Finset.Ico 1 E.k)
      (fun j => XSeq hn z (j - 1))
      (fun j => (((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ))
      (fun j => powerSum z (E.k - j) - E.mMean)
      (fun j hj => E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega))
    have hfac1 : ∑ j ∈ Finset.Ico 1 E.k,
        ‖(((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ)‖ ^ 2 / XSeq hn z (j - 1) ≤
        (E.k : ℝ) * E.A * max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) := by
      have hrew : ∑ j ∈ Finset.Ico 1 E.k,
          ‖(((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ)‖ ^ 2 / XSeq hn z (j - 1) =
          (E.k : ℝ) * E.A * (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) := by
        have hpt : ∀ j ∈ Finset.Ico 1 E.k,
            ‖(((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ)‖ ^ 2 / XSeq hn z (j - 1) =
            ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) := by
          intro j _
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_congr rfl hpt]
        have hp := E.pythagorean_centered_R1
        have hkA_ne := E.kA_pos.ne'
        have h1 : ∑ j ∈ Finset.Ico 1 E.k,
            ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) =
            ((E.k : ℝ) * E.A) *
              ((1 / ((E.k : ℝ) * E.A)) *
                ∑ j ∈ Finset.Ico 1 E.k,
                  ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) := by
          set S2 := ∑ j ∈ Finset.Ico 1 E.k,
            ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)
          field_simp [E.kR_pos.ne', E.A_pos.ne']
        rw [h1, hp]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) E.kA_pos.le
    have hfac2 : ∑ j ∈ Finset.Ico 1 E.k,
        XSeq hn z (j - 1) * ‖powerSum z (E.k - j) - E.mMean‖ ^ 2 ≤
        (E.k : ℝ) * E.A * E.v * (qVal ^ 2 - ‖E.mMean‖ ^ 2) := by
      have hsub : Finset.Ico 1 E.k ⊆ Finset.range E.k := fun j hj =>
        Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
      have hmono_sum : ∑ j ∈ Finset.Ico 1 E.k,
          XSeq hn z (j - 1) * ‖powerSum z (E.k - j) - E.mMean‖ ^ 2 ≤
          ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z j * ‖powerSum z (E.k - j) - E.mMean‖ ^ 2 :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
          (E.hXmono j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2) (sq_nonneg _)
      have hsub_sum : ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z j * ‖powerSum z (E.k - j) - E.mMean‖ ^ 2 ≤
          ∑ j ∈ Finset.range E.k, XSeq hn z j * ‖powerSum z (E.k - j) - E.mMean‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          mul_nonneg (XSeq_nonneg hn z j) (sq_nonneg _)
      have hV_eq : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
      exact (hmono_sum.trans hsub_sum).trans (E.weighted_var_mMean.trans_eq (by rw [hV_eq]))
    have hq2m_nn : 0 ≤ qVal ^ 2 - ‖E.mMean‖ ^ 2 :=
      sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) E.norm_mMean_le 2)
    have hsq : ‖∑ j ∈ Finset.Ico 1 E.k,
        (((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1) : ℝ) : ℂ) *
          (powerSum z (E.k - j) - E.mMean)‖ ^ 2 ≤
        ((E.k : ℝ) * E.A *
          (Real.sqrt (E.v * max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm)) *
            Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg E.v_pos.le (le_max_left _ _)),
        Real.sq_sqrt hq2m_nn]
      have hprod := mul_le_mul hfac1 hfac2
        (Finset.sum_nonneg fun j _ => mul_nonneg (XSeq_nonneg hn z _) (sq_nonneg _))
        (mul_nonneg E.kA_pos.le (le_max_left _ _))
      exact hcs.trans (hprod.trans_eq (by ring))
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
      (mul_nonneg E.kA_pos.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hsq
  have htot := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hterm1 hterm2))
    E.weighted_b_powerSum_bound)
  rw [← hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hgV_pos.le] at htot
  rw [← le_div_iff₀' hgV_pos] at htot
  refine htot.trans_eq ?_
  have hV_eq : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  have hsqrt_div : Real.sqrt (E.v * max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm)) / E.v =
      Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) := by
    set M := max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm)
    have hM_nn : 0 ≤ M := le_max_left _ _
    have hden : Real.sqrt (E.v * M) / E.v = Real.sqrt (E.v * M) / Real.sqrt (E.v ^ 2) := by
      rw [Real.sqrt_sq E.v_pos.le]
    rw [hden, ← Real.sqrt_div (mul_nonneg E.v_pos.le hM_nn)]
    congr 1
    field_simp [E.v_pos.ne']
  rw [hV_eq]
  have h1 : (E.gamM * (qVal * (E.s * E.A)) +
      (E.k : ℝ) * E.A *
        (Real.sqrt (E.v * max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm)) *
          Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2)) +
      (E.k : ℝ) * E.A *
        Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2))) /
      (E.gamM * ((E.k : ℝ) * E.A * E.v)) =
      (rVal / E.gamM) *
        (Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v)) +
      (E.s / ((E.k : ℝ) * E.v)) * qVal +
      ((Real.sqrt (E.v * max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm)) / E.v) / E.gamM) *
        Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2) := by
    field_simp [E.kR_pos.ne', E.A_pos.ne', E.v_pos.ne', E.gamM_pos.ne', rVal_pos.ne']
    ring
  rw [h1, hsqrt_div]

/-- Unblurred-center **Exact Finite-`k` Disk `1s`** around `(r / γ) μ (R - h y)`, moving the
`O(1 / k)` shift `(1 - v_m / v) (r / γ) μ (R - h y)` into the scalar radius to avoid interval
cancellation loss. -/
theorem disk1s_sharp_bound :
    ‖E.mMean - (((rVal / E.gam : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)))‖ ≤
      (rVal / E.gamM) *
        (Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v)) +
      (E.s / ((E.k : ℝ) * E.v)) * qVal +
      ((E.s / ((E.k : ℝ) * E.v)) * qVal) * (‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ / E.gam) +
      (Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM) *
        Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2) := by
  set cM : ℂ := ((rVal / E.gamM : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))
  set cG : ℂ := ((rVal / E.gam : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))
  have hshift_coef : rVal / E.gam - rVal / E.gamM =
      (E.s / ((E.k : ℝ) * E.v)) * (rVal / E.gam) := by
    unfold gam gamM
    have hvm := E.vm_eq
    have hm1_ne := E.m1_pos.ne'
    have hv_ne := E.v_pos.ne'
    have hvm_ne := E.vm_pos.ne'
    have hk_ne := E.kR_pos.ne'
    rw [hvm] at hvm_ne ⊢
    field_simp [hm1_ne, hv_ne, hvm_ne, hk_ne]
    ring
  have hdiff_c : cM - cG =
      ((-((E.s / ((E.k : ℝ) * E.v)) * (rVal / E.gam)) : ℝ) : ℂ) *
        (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) := by
    dsimp [cM, cG]
    have : (rVal / E.gamM - rVal / E.gam) = -((E.s / ((E.k : ℝ) * E.v)) * (rVal / E.gam)) := by
      linarith [hshift_coef]
    rw [← this]; push_cast; ring
  have hmu_norm : ‖E.escMu‖ ≤ qVal / rVal := by
    unfold escMu
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg rVal_pos.le]
    exact div_le_div_of_nonneg_right E.norm_escDelta_le rVal_pos.le
  have hcoef_nn : 0 ≤ (E.s / ((E.k : ℝ) * E.v)) * (rVal / E.gam) :=
    mul_nonneg (div_nonneg E.s_pos.le (mul_pos E.kR_pos E.v_pos).le)
      (div_nonneg rVal_pos.le E.gam_pos.le)
  have hnorm_shift : ‖cM - cG‖ ≤
      ((E.s / ((E.k : ℝ) * E.v)) * qVal) * (‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ / E.gam) := by
    rw [hdiff_c, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hcoef_nn]
    calc ((E.s / ((E.k : ℝ) * E.v)) * (rVal / E.gam)) *
            (‖E.escMu‖ * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖)
        ≤ ((E.s / ((E.k : ℝ) * E.v)) * (rVal / E.gam)) *
            ((qVal / rVal) * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmu_norm (norm_nonneg _)) hcoef_nn
      _ = ((E.s / ((E.k : ℝ) * E.v)) * qVal) * (‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ / E.gam) := by
          field_simp [rVal_pos.ne', E.gam_pos.ne']
  have htri : ‖E.mMean - cG‖ ≤ ‖E.mMean - cM‖ + ‖cM - cG‖ := by
    have : E.mMean - cG = (E.mMean - cM) + (cM - cG) := by ring
    rw [this]; exact norm_add_le _ _
  linarith [htri, E.disk1s_bound, hnorm_shift]

theorem gam_eq_zero_dep : E.gam = (1 + E.dV / rVal) / E.v - 1 / rVal := by
  unfold gam
  rw [E.m1_eq]
  field_simp [rVal_pos.ne', E.v_pos.ne']

theorem gam_le_gamM : E.gam ≤ E.gamM := by
  unfold gam gamM
  rw [div_le_div_iff₀ E.v_pos E.vm_pos]
  nlinarith [E.m1_pos, E.vm_le_v]

theorem pyth_tau_div_v_le :
    (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.v ≤ (E.gamM - rVal) ^ 2 * E.vm := by
  have hprod : (E.gamM - rVal) * E.vm = E.tau + rVal * E.s / (E.k : ℝ) := by
    rw [sub_mul, E.gamM_mul_vm, E.vm_eq, E.tau_eq_m1_sub_rv]
    ring
  have h1 : (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.vm = (E.gamM - rVal) ^ 2 * E.vm := by
    rw [← hprod]; field_simp [E.vm_pos.ne']
  rw [← h1, div_le_div_iff₀ E.v_pos E.vm_pos]
  exact mul_le_mul_of_nonneg_left E.vm_le_v (sq_nonneg _)

/-- Zero-`γ_M`-dependency **Exact Finite-`k` Disk `1s`** bound expressed purely in terms of `γ = m_1 / v`
and `τ = m_1 - r v`. -/
theorem disk1s_gam_bound :
    ‖E.mMean - (((rVal / E.gam : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)))‖ ≤
      (rVal / E.gam) *
        (Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v)) +
      (E.s / ((E.k : ℝ) * E.v)) * qVal +
      ((E.s / ((E.k : ℝ) * E.v)) * qVal) * (‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ / E.gam) +
      (Real.sqrt (max 0 (E.R1Sum - (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.v) / E.v) / E.gam) *
        Real.sqrt (qVal ^ 2 - ‖E.mMean‖ ^ 2) := by
  have hrg : rVal / E.gamM ≤ rVal / E.gam := by
    rw [div_le_div_iff₀ E.gamM_pos E.gam_pos]
    nlinarith [rVal_pos, E.gam_le_gamM]
  have hT2_nn : 0 ≤ Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
      max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_pos rVal_pos E.v_pos).le
  have hmax_le : max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) ≤
      max 0 (E.R1Sum - (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.v) :=
    max_le_max le_rfl (sub_le_sub_left E.pyth_tau_div_v_le _)
  have hK_le : Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM ≤
      Real.sqrt (max 0 (E.R1Sum - (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.v) / E.v) / E.gam := by
    have hs_le : Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) ≤
        Real.sqrt (max 0 (E.R1Sum - (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.v) / E.v) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmax_le E.v_pos.le)
    calc Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM
        ≤ Real.sqrt (max 0 (E.R1Sum - (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.v) / E.v) / E.gamM :=
          div_le_div_of_nonneg_right hs_le E.gamM_pos.le
      _ ≤ Real.sqrt (max 0 (E.R1Sum - (E.tau + rVal * E.s / (E.k : ℝ)) ^ 2 / E.v) / E.v) / E.gam := by
          rw [div_le_div_iff₀ E.gamM_pos E.gam_pos]
          exact mul_le_mul_of_nonneg_left E.gam_le_gamM (Real.sqrt_nonneg _)
  have hm1 := mul_le_mul_of_nonneg_right hrg hT2_nn
  have hm2 := mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg (qVal ^ 2 - ‖E.mMean‖ ^ 2))
  linarith [E.disk1s_sharp_bound, hm1, hm2]

end EscapeData

/-! ### Exact Algebraic Circle-Arc Upper Bounds (`arc_dot_hi` Soundness) -/

private theorem unit_dot_le_one {x t x' t' : ℝ}
    (h1 : x ^ 2 + t ^ 2 = 1) (h2 : x' ^ 2 + t' ^ 2 = 1) :
    t' * t + x' * x ≤ 1 := by
  have hid : (t' * t + x' * x) ^ 2 + (t' * x - x' * t) ^ 2 = 1 := by
    calc (t' * t + x' * x) ^ 2 + (t' * x - x' * t) ^ 2
        = (x' ^ 2 + t' ^ 2) * (x ^ 2 + t ^ 2) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  by_contra hgt; push Not at hgt
  have : 1 < (t' * t + x' * x) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (t' * x - x' * t)]

/-- Endpoint maximum of `br * x - bi * t` on a right-half unit arc when `br ≤ 0`. -/
theorem unit_arc_dot_le_convex {br bi x t x0 t0 x1 t1 : ℝ}
    (hbr : br ≤ 0) (hx : 0 ≤ x) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (hu : x ^ 2 + t ^ 2 = 1) (hu0 : x0 ^ 2 + t0 ^ 2 = 1) (hu1 : x1 ^ 2 + t1 ^ 2 = 1)
    (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    br * x - bi * t ≤ max (br * x0 - bi * t0) (br * x1 - bi * t1) := by
  by_cases heq : t0 = t1
  · have ht_eq : t = t0 := by linarith
    have hx_sq : x ^ 2 = x0 ^ 2 := by linarith [hu, hu0, show t ^ 2 = t0 ^ 2 by rw [ht_eq]]
    have hx_eq : x = x0 := by nlinarith [sq_abs x, sq_abs x0]
    rw [ht_eq, hx_eq]; exact le_max_left _ _
  · have hdt : 0 < t1 - t0 := lt_of_le_of_ne (sub_nonneg.2 (ht0.trans ht1)) (Ne.symm (sub_ne_zero.2 (Ne.symm heq)))
    let lam := (t - t0) / (t1 - t0)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.2 ht0) hdt.le
    have hlam1 : 0 ≤ 1 - lam := by
      have : 1 - lam = (t1 - t) / (t1 - t0) := by dsimp [lam]; field_simp [hdt.ne']; ring
      rw [this]; exact div_nonneg (sub_nonneg.2 ht1) hdt.le
    have ht_conv : t = (1 - lam) * t0 + lam * t1 := by
      dsimp [lam]; field_simp [hdt.ne']; ring
    have hchord_nn : 0 ≤ (1 - lam) * x0 + lam * x1 := by positivity
    have hchord_sq : ((1 - lam) * x0 + lam * x1) ^ 2 ≤ x ^ 2 := by
      have hdot := unit_dot_le_one hu1 hu0
      have hid : x ^ 2 - ((1 - lam) * x0 + lam * x1) ^ 2 =
          (1 - t ^ 2) - ((1 - lam) * x0 + lam * x1) ^ 2 := by linarith [hu]
      have hid2 : (1 - t ^ 2) - ((1 - lam) * x0 + lam * x1) ^ 2 =
          (1 - lam) ^ 2 * (1 - t0 ^ 2 - x0 ^ 2) + lam ^ 2 * (1 - t1 ^ 2 - x1 ^ 2) +
            2 * lam * (1 - lam) * (1 - (t0 * t1 + x0 * x1)) := by
        rw [ht_conv]; ring
      have h1 : 1 - t0 ^ 2 - x0 ^ 2 = 0 := by linarith [hu0]
      have h2 : 1 - t1 ^ 2 - x1 ^ 2 = 0 := by linarith [hu1]
      have h3 : 0 ≤ 2 * lam * (1 - lam) * (1 - (t0 * t1 + x0 * x1)) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hdot)
      rw [h1, h2, mul_zero, mul_zero, zero_add, zero_add] at hid2
      linarith
    have hchord_le : (1 - lam) * x0 + lam * x1 ≤ x :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hx hchord_sq
    have hbr_x : br * x ≤ br * ((1 - lam) * x0 + lam * x1) :=
      mul_le_mul_of_nonpos_left hchord_le hbr
    have hlin : br * ((1 - lam) * x0 + lam * x1) - bi * t =
        (1 - lam) * (br * x0 - bi * t0) + lam * (br * x1 - bi * t1) := by
      rw [ht_conv]; ring
    set M := max (br * x0 - bi * t0) (br * x1 - bi * t1)
    have hm0 : (1 - lam) * (br * x0 - bi * t0) ≤ (1 - lam) * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hlam1
    have hm1 : lam * (br * x1 - bi * t1) ≤ lam * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hlam0
    linarith [show (1 - lam) * M + lam * M = M by ring]

/-- Left-endpoint maximum of `br * x - bi * t` when `0 < br`, `0 < x0`, and `0 ≤ br * t0 + bi * x0`. -/
theorem unit_arc_dot_le_left {br bi x t x0 t0 : ℝ}
    (hbr : 0 < br) (hx0 : 0 < x0)
    (hu : x ^ 2 + t ^ 2 = 1) (hu0 : x0 ^ 2 + t0 ^ 2 = 1)
    (ht0 : t0 ≤ t) (hg0 : 0 ≤ br * t0 + bi * x0) :
    br * x - bi * t ≤ br * x0 - bi * t0 := by
  have hdot := unit_dot_le_one hu hu0
  have h1 : x0 * (x - x0) ≤ -t0 * (t - t0) := by linarith [hu0]
  have h2 : br * (x0 * (x - x0)) ≤ br * (-t0 * (t - t0)) :=
    mul_le_mul_of_nonneg_left h1 hbr.le
  have h3 : (-br * t0) * (t - t0) ≤ (bi * x0) * (t - t0) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 ht0)
  have h4 : x0 * (br * (x - x0)) ≤ x0 * (bi * (t - t0)) := by linarith
  have h5 : br * (x - x0) ≤ bi * (t - t0) := le_of_mul_le_mul_left h4 hx0
  linarith

/-- Right-endpoint maximum of `br * x - bi * t` when `0 < br`, `0 < x1`, and `br * t1 + bi * x1 ≤ 0`. -/
theorem unit_arc_dot_le_right {br bi x t x1 t1 : ℝ}
    (hbr : 0 < br) (hx1 : 0 < x1)
    (hu : x ^ 2 + t ^ 2 = 1) (hu1 : x1 ^ 2 + t1 ^ 2 = 1)
    (ht1 : t ≤ t1) (hg1 : br * t1 + bi * x1 ≤ 0) :
    br * x - bi * t ≤ br * x1 - bi * t1 := by
  have hdot := unit_dot_le_one hu hu1
  have h1 : x1 * (x - x1) ≤ t1 * (t1 - t) := by linarith [hu1]
  have h2 : br * (x1 * (x - x1)) ≤ br * (t1 * (t1 - t)) :=
    mul_le_mul_of_nonneg_left h1 hbr.le
  have h3 : (br * t1) * (t1 - t) ≤ (-bi * x1) * (t1 - t) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 ht1)
  have h4 : x1 * (br * (x - x1)) ≤ x1 * (bi * (t - t1)) := by linarith
  have h5 : br * (x - x1) ≤ bi * (t - t1) := le_of_mul_le_mul_left h4 hx1
  linarith

/-- Global unit-circle upper bound `br * x - bi * t ≤ √(br^2 + bi^2)`. -/
theorem unit_arc_dot_le_hypot {br bi x t : ℝ} (hu : x ^ 2 + t ^ 2 = 1) :
    br * x - bi * t ≤ Real.sqrt (br ^ 2 + bi ^ 2) := by
  by_cases hneg : br * x - bi * t ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  · have hsq : (br * x - bi * t) ^ 2 ≤ (Real.sqrt (br ^ 2 + bi ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg br) (sq_nonneg bi))]
      have hid : (br ^ 2 + bi ^ 2) - (br * x - bi * t) ^ 2 = (br * t + bi * x) ^ 2 := by
        calc (br ^ 2 + bi ^ 2) - (br * x - bi * t) ^ 2
            = (br ^ 2 + bi ^ 2) * (x ^ 2 + t ^ 2) - (br * x - bi * t) ^ 2 := by rw [hu, mul_one]
          _ = (br * t + bi * x) ^ 2 := by ring
      linarith [sq_nonneg (br * t + bi * x)]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg _) hsq

/-- **Three-Disk Cauchy–Schwarz Separation Lemma**: any point `m ∈ ℂ` (`‖m‖ ≤ q`) lying
simultaneously in Disk `1s`, Disk `2`, and Disk `1u` satisfies the linear-projection upper bound
for every complex witness triple `(w_1, w_2, w_3)`. -/
theorem cs3_projection_le {m c1s c2 c1u w1 w2 w3 : ℂ}
    {q B1s K1s B2 K2 B1u : ℝ}
    (hq : 0 ≤ q) (hm : ‖m‖ ≤ q)
    (hd1s : ‖m - c1s‖ ≤ B1s + K1s * Real.sqrt (q ^ 2 - ‖m‖ ^ 2))
    (hd2 : ‖m - c2‖ ≤ B2 + K2 * Real.sqrt (q ^ 2 - ‖m‖ ^ 2))
    (hd1u : ‖m - c1u‖ ≤ B1u) :
    (c1s * star w1 + c2 * star w2 + c1u * star w3).re ≤
      ‖w1‖ * B1s + ‖w2‖ * B2 + ‖w3‖ * B1u +
        q * Real.sqrt (‖w1 + w2 + w3‖ ^ 2 + (‖w1‖ * K1s + ‖w2‖ * K2) ^ 2) := by
  have hid : c1s * star w1 + c2 * star w2 + c1u * star w3 =
      m * star (w1 + w2 + w3) -
        ((m - c1s) * star w1 + (m - c2) * star w2 + (m - c1u) * star w3) := by
    simp only [star_add]; ring
  have hre_le : (c1s * star w1 + c2 * star w2 + c1u * star w3).re ≤
      ‖m‖ * ‖w1 + w2 + w3‖ + ‖w1‖ * ‖m - c1s‖ + ‖w2‖ * ‖m - c2‖ + ‖w3‖ * ‖m - c1u‖ := by
    rw [hid]
    have h1 := Complex.re_le_norm (m * star (w1 + w2 + w3) -
      ((m - c1s) * star w1 + (m - c2) * star w2 + (m - c1u) * star w3))
    have h2 := (norm_sub_le (m * star (w1 + w2 + w3))
      ((m - c1s) * star w1 + (m - c2) * star w2 + (m - c1u) * star w3)).trans
      (add_le_add le_rfl ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)))
    simp only [norm_mul, norm_star] at h2
    linarith [h1.trans h2]
  have hm1 := mul_le_mul_of_nonneg_left hd1s (norm_nonneg w1)
  have hm2 := mul_le_mul_of_nonneg_left hd2 (norm_nonneg w2)
  have hm3 := mul_le_mul_of_nonneg_left hd1u (norm_nonneg w3)
  set A := ‖w1 + w2 + w3‖
  set B := ‖w1‖ * K1s + ‖w2‖ * K2
  set S := Real.sqrt (q ^ 2 - ‖m‖ ^ 2)
  have hq2m : 0 ≤ q ^ 2 - ‖m‖ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hm 2)
  have hcs2 : A * ‖m‖ + B * S ≤ q * Real.sqrt (A ^ 2 + B ^ 2) := by
    by_cases hneg : A * ‖m‖ + B * S ≤ 0
    · exact hneg.trans (mul_nonneg hq (Real.sqrt_nonneg _))
    · have hsq : (A * ‖m‖ + B * S) ^ 2 ≤ (q * Real.sqrt (A ^ 2 + B ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg A) (sq_nonneg B))]
        have hS2 : S ^ 2 = q ^ 2 - ‖m‖ ^ 2 := Real.sq_sqrt hq2m
        have hdiff : q ^ 2 * (A ^ 2 + B ^ 2) - (A * ‖m‖ + B * S) ^ 2 =
            (A * S - B * ‖m‖) ^ 2 := by
          have : q ^ 2 = ‖m‖ ^ 2 + S ^ 2 := by linarith
          rw [this]; ring
        linarith [sq_nonneg (A * S - B * ‖m‖)]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
        (mul_nonneg hq (Real.sqrt_nonneg _)) hsq
  linarith

end TruthMines.TuranPowerSum

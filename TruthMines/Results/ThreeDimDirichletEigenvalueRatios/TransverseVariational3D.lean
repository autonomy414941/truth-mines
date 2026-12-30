module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.YangInequalities3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseBatching3D

/-!
# Three-Dimensional Transverse-Averaged Moments, Frame Selection, and Relaxation Validity

For any weak first-three Dirichlet spectral triple `DirichletFirst3Spectrum3D Ω` on a bounded open
domain `Ω ⊂ ℝ³`:
1. Given a single target vector `ϑ₂(α) ∈ ℝ³`, `exists_transverse_orthonormal_triple3` constructs an
   orthonormal triple `(e_X, e_{Y_1}, e_{Y_2})` on `ℝ³` with **both** transverse axes `e_{Y_1}, e_{Y_2}`
   orthogonal to `ϑ₂(α)`.
2. Viewing `(e_X, e_{Y_1})` and `(e_X, e_{Y_2})` as two orthonormal pairs sharing `e_X` and embedding
   their 11 slot vectors into $\mathcal{H} = L^2(\Omega; \mathbb{R}^2)$ with normalized inner product
   $\langle\!\langle A, B \rangle\!\rangle := \frac{1}{2}(\langle A_1, B_1 \rangle_{L^2} +
   \langle A_2, B_2 \rangle_{L^2})$, the averaged 29-moment vector
   `trueMoments3D = (1/2) * (pairMoments pair1 + pairMoments pair2)` satisfies all constraints of
   `SatisfiesTransverseSystem3D` whenever `lam2 / lam1 < t ≤ lam3 / lam1`, with the transverse
   gradient block using 3D Parseval:
   $$G_{ij}^{YY} = \frac{1}{2}\int_\Omega (\tilde\partial_{Y_1} f_i\,\tilde\partial_{Y_1} f_j +
     \tilde\partial_{Y_2} f_i\,\tilde\partial_{Y_2} f_j)
     = \frac{1}{2}\left(\frac{\beta_i \beta_j}{\beta_i + \beta_j - 1} M_{ij} - G_{ij}^{XX}\right).$$
3. Consequently, any `TransverseIntervalCertified I cps (S.lam2 / S.lam1)` immediately implies the
   strict upper bound `S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1)`.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set
open TruthMines.DirichletEigenvalueRatioBounds

open TruthMines.Core.Verification

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

/-! ### Mode-index helper, affine averaging of `SparseAffineForm 29`, and $\mathcal{H} = L^2(\Omega; \mathbb{R}^2)$ PSD Gram matrices -/

private lemma modeIdx_cases {P : ModeIdx → Prop} (h0 : P 0) (h1 : P 1) (i : ModeIdx) : P i := by
  fin_cases i
  · exact h0
  · exact h1

@[simp] private lemma modeExp_zero3 (beta : ℚ) : modeExp beta 0 = 1 := rfl
@[simp] private lemma modeExp_one3 (beta : ℚ) : modeExp beta 1 = beta := rfl

lemma chord_ge_sq3 {lo hi : ℚ} {z : ℝ} (hlo : (lo : ℝ) ≤ z) (hhi : z ≤ (hi : ℝ)) :
    z ^ 2 ≤ ((lo + hi : ℚ) : ℝ) * z - ((lo * hi : ℚ) : ℝ) := by
  push_cast
  have hprod : 0 ≤ (z - (lo : ℝ)) * ((hi : ℝ) - z) :=
    mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  linarith [show ((lo : ℝ) + (hi : ℝ)) * z - (lo : ℝ) * (hi : ℝ) - z ^ 2 =
    (z - (lo : ℝ)) * ((hi : ℝ) - z) by ring]

private lemma foldr_avg_terms (l : List (Fin 29 × ℝ)) (v1 v2 : Fin 29 → ℝ) :
    l.foldr (fun p acc => p.2 * ((1 / 2) * (v1 p.1 + v2 p.1)) + acc) 0 =
      (1 / 2) * (l.foldr (fun p acc => p.2 * v1 p.1 + acc) 0 +
        l.foldr (fun p acc => p.2 * v2 p.1 + acc) 0) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, ih]
    ring

lemma sparseForm_eval_avg (f : SparseAffineForm 29 ℝ) (v1 v2 : Fin 29 → ℝ) :
    f.eval (fun k => (1 / 2) * (v1 k + v2 k)) = (1 / 2) * (f.eval v1 + f.eval v2) := by
  unfold SparseAffineForm.eval
  rw [foldr_avg_terms]
  ring

private lemma integral3_fin_sum {n : ℕ} (f : Fin n → Space3 → ℝ)
    (hf : ∀ i : Fin n, Integrable (f i)) :
    (∫ p : Space3, ∑ i : Fin n, f i p) = ∑ i : Fin n, ∫ p : Space3, f i p := by
  simpa using integral_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => hf i)

lemma isPSDMatrix_of_gram3 {n : ℕ} (V : Fin n → Space3 → ℝ)
    (hVm : ∀ r, AEStronglyMeasurable (V r) volume)
    (hVi : ∀ r, Integrable (fun p => (V r p) ^ 2))
    {G : Fin n → Fin n → ℝ}
    (hG : ∀ r s : Fin n, G r s = ∫ p : Space3, V r p * V s p) :
    IsPSDMatrix n G := by
  refine ⟨fun r s => ?_, fun ξ => ?_⟩
  · rw [hG r s, hG s r]
    congr 1; ext p; ring
  · have hpair_int (r s : Fin n) : Integrable (fun p => ξ r * ξ s * (V r p * V s p)) :=
      (integrable3_mul_of_integrable_sq (hVm r) (hVm s) (hVi r) (hVi s)).const_mul (ξ r * ξ s)
    have hrow_int (r : Fin n) : Integrable (fun p => ∑ s : Fin n, ξ r * ξ s * (V r p * V s p)) :=
      integrable_finsetSum _ (fun s _ => hpair_int r s)
    have hpt (p : Space3) :
        (∑ r : Fin n, ξ r * V r p) ^ 2 =
          ∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * (V r p * V s p) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      ring
    have hnn : 0 ≤ ∫ p : Space3, (∑ r : Fin n, ξ r * V r p) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    simp_rw [hpt] at hnn
    rw [integral3_fin_sum _ hrow_int] at hnn
    have hrw (r : Fin n) :
        (∫ p : Space3, ∑ s : Fin n, ξ r * ξ s * (V r p * V s p)) =
          ∑ s : Fin n, ξ r * ξ s * G r s := by
      rw [integral3_fin_sum _ (fun s => hpair_int r s)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [integral_const_mul, ← hG r s]
    simp_rw [hrw] at hnn
    exact hnn

lemma isPSDMatrix_of_pairGram3 {n : ℕ} (V1 V2 : Fin n → Space3 → ℝ)
    (hV1m : ∀ r, AEStronglyMeasurable (V1 r) volume)
    (hV2m : ∀ r, AEStronglyMeasurable (V2 r) volume)
    (hV1i : ∀ r, Integrable (fun p => (V1 r p) ^ 2))
    (hV2i : ∀ r, Integrable (fun p => (V2 r p) ^ 2))
    {G : Fin n → Fin n → ℝ}
    (hG : ∀ r s : Fin n,
      G r s = (1 / 2) * ((∫ p : Space3, V1 r p * V1 s p) + (∫ p : Space3, V2 r p * V2 s p))) :
    IsPSDMatrix n G := by
  have h1 : IsPSDMatrix n (fun r s => ∫ p : Space3, V1 r p * V1 s p) :=
    isPSDMatrix_of_gram3 V1 hV1m hV1i (fun _ _ => rfl)
  have h2 : IsPSDMatrix n (fun r s => ∫ p : Space3, V2 r p * V2 s p) :=
    isPSDMatrix_of_gram3 V2 hV2m hV2i (fun _ _ => rfl)
  refine ⟨fun r s => ?_, fun ξ => ?_⟩
  · rw [hG r s, hG s r]
    congr 1
    congr 1 <;> (congr 1; ext p; ring)
  · have hsum :
        (∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * G r s) =
          (1 / 2) * (∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * (∫ p : Space3, V1 r p * V1 s p)) +
            (1 / 2) * (∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * (∫ p : Space3, V2 r p * V2 s p)) := by
      simp_rw [hG]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      ring
    rw [hsum]
    linarith [h1.2 ξ, h2.2 ξ]

lemma isPSDMatrix_avg {n : ℕ} {A B : Fin n → Fin n → ℝ}
    (hA : IsPSDMatrix n A) (hB : IsPSDMatrix n B) :
    IsPSDMatrix n (fun r s => (1 / 2) * (A r s + B r s)) := by
  refine ⟨fun r s => by dsimp only; rw [hA.1 r s, hB.1 r s], fun ξ => ?_⟩
  have hsum :
      (∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * ((1 / 2) * (A r s + B r s))) =
        (1 / 2) * (∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * A r s) +
          (1 / 2) * (∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * B r s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    ring
  rw [hsum]
  linarith [hA.2 ξ, hB.2 ξ]

private lemma mul_rpow_sub_one3 {u a : ℝ} (hu : 0 < u) : u * u ^ (a - 1) = u ^ a := by
  have h1 : u ^ (1 : ℝ) * u ^ (a - 1) = u ^ ((1 : ℝ) + (a - 1)) :=
    (Real.rpow_add hu 1 (a - 1)).symm
  rw [Real.rpow_one] at h1
  have ha : (1 : ℝ) + (a - 1) = a := by ring
  rwa [ha] at h1

/-! ### Orthonormal pair & transverse triple frames on `Space3` -/

/-- An orthonormal affine pair `(eX, eY, x₀, y₀)` inside `ℝ³`. -/
structure SinglePairFrame3D where
  eX : Space3
  eY : Space3
  hXX : euclidDot3 eX eX = 1
  hYY : euclidDot3 eY eY = 1
  hXY : euclidDot3 eX eY = 0
  x0 : ℝ
  y0 : ℝ

def SinglePairFrame3D.vec (P : SinglePairFrame3D) : FrameAxis → Space3
  | .xAxis => P.eX
  | .yAxis => P.eY

def SinglePairFrame3D.shift (P : SinglePairFrame3D) : FrameAxis → ℝ
  | .xAxis => P.x0
  | .yAxis => P.y0

lemma SinglePairFrame3D.vec_dot (P : SinglePairFrame3D) (a b : FrameAxis) :
    euclidDot3 (P.vec a) (P.vec b) = if a = b then 1 else 0 := by
  cases a <;> cases b
  · simpa [SinglePairFrame3D.vec] using P.hXX
  · simpa [SinglePairFrame3D.vec] using P.hXY
  · simpa [SinglePairFrame3D.vec, euclidDot3_comm] using P.hXY
  · simpa [SinglePairFrame3D.vec] using P.hYY

/-- An orthonormal transverse affine frame `(eX, eY1, eY2, x₀, y₀₁, y₀₂)` on `ℝ³`. -/
structure TransverseFrame3D where
  eX : Space3
  eY1 : Space3
  eY2 : Space3
  horth : IsOrthonormalTriple eX eY1 eY2
  x0 : ℝ
  y01 : ℝ
  y02 : ℝ

def TransverseFrame3D.pair1 (F : TransverseFrame3D) : SinglePairFrame3D where
  eX := F.eX
  eY := F.eY1
  hXX := F.horth.1
  hYY := F.horth.2.1
  hXY := F.horth.2.2.2.1
  x0 := F.x0
  y0 := F.y01

def TransverseFrame3D.pair2 (F : TransverseFrame3D) : SinglePairFrame3D where
  eX := F.eX
  eY := F.eY2
  hXX := F.horth.1
  hYY := F.horth.2.2.1
  hXY := F.horth.2.2.2.2.1
  x0 := F.x0
  y0 := F.y02

/-! ### Mode powers, single-pair calculus, and transverse-averaged moment validity on `DirichletFirst3Spectrum3D` -/

namespace DirichletFirst3Spectrum3D

variable {Ω : Set Space3} (S : DirichletFirst3Spectrum3D Ω)

/-- Because `∫ u₁² = 1`, `0 ≤ u₁`, and `Ω ⊂ ℝ³` is bounded, `∫ (u₁^β)² > 0` for every `β > 1`. -/
theorem u1_rpow_sq_pos {β : ℝ} (hβ : 1 < β) :
    0 < ∫ p : Space3, ((S.u1 p) ^ β) ^ 2 := by
  have hrpow := S.memH1_u1.rpow_of_nonneg_bdd S.u1_upper_nonneg hβ S.u1_nonneg S.u1_le_upper
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (zero3 : Space3) |>.mp S.isBounded_domain
  let B : Set Space3 := Metric.closedBall (zero3 : Space3) R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B < ⊤ := (ProperSpace.isCompact_closedBall (zero3 : Space3) R).measure_lt_top
  let indB : Space3 → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hindB_int : Integrable indB :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin.ne)).integrable_indicator hB_meas
  set V : ℝ := ∫ p : Space3, indB p
  have hV_nn : 0 ≤ V := integral_nonneg (fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p)
  set ε : ℝ := Real.sqrt (1 / (2 * (V + 1)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε_sq : ε ^ 2 = 1 / (2 * (V + 1)) := Real.sq_sqrt (by positivity)
  have hεV_lt : ε ^ 2 * V < 1 / 2 := by
    rw [hε_sq]
    have hV1 : 0 < 2 * (V + 1) := by linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hV1 (by norm_num)]
    linarith
  set K : ℝ := ε ^ (2 - 2 * β)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hε_pos _
  have hpt (p : Space3) :
      (S.u1 p) ^ 2 ≤ ε ^ 2 * indB p + K * ((S.u1 p) ^ β) ^ 2 := by
    have hnn1 : 0 ≤ ε ^ 2 * indB p :=
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) p)
    by_cases hp : p ∈ Ω
    · have hpB : p ∈ B := hR hp
      have hind1 : indB p = 1 := Set.indicator_of_mem hpB _
      by_cases hu_le : S.u1 p ≤ ε
      · have hsq : (S.u1 p) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (S.u1_nonneg p) hu_le 2
        rw [hind1, mul_one]
        have hnn2 : 0 ≤ K * ((S.u1 p) ^ β) ^ 2 := mul_nonneg hK_pos.le (sq_nonneg _)
        linarith
      · push Not at hu_le
        have hu_pos : 0 < S.u1 p := hε_pos.trans hu_le
        have hpow_le : ε ^ (2 * β - 2) ≤ (S.u1 p) ^ (2 * β - 2) :=
          Real.rpow_le_rpow hε_pos.le hu_le.le (by linarith)
        have hK_inv : K * ε ^ (2 * β - 2) = 1 := by
          dsimp only [K]; rw [← Real.rpow_add hε_pos]; norm_num
        have hmul_le : 1 ≤ K * (S.u1 p) ^ (2 * β - 2) := by
          calc
            (1 : ℝ) = K * ε ^ (2 * β - 2) := hK_inv.symm
            _ ≤ K * (S.u1 p) ^ (2 * β - 2) := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
        have hprod : (S.u1 p) ^ 2 * (S.u1 p) ^ (2 * β - 2) = ((S.u1 p) ^ β) ^ 2 := by
          rw [← Real.rpow_natCast (S.u1 p) 2, ← Real.rpow_add hu_pos,
            ← Real.rpow_natCast ((S.u1 p) ^ β) 2, ← Real.rpow_mul hu_pos.le]
          congr 1; push_cast; ring
        have h2 : (S.u1 p) ^ 2 ≤ K * ((S.u1 p) ^ β) ^ 2 := by
          calc
            (S.u1 p) ^ 2 = (S.u1 p) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (S.u1 p) ^ 2 * (K * (S.u1 p) ^ (2 * β - 2)) :=
                mul_le_mul_of_nonneg_left hmul_le (sq_nonneg _)
            _ = K * ((S.u1 p) ^ 2 * (S.u1 p) ^ (2 * β - 2)) := by ring
            _ = K * ((S.u1 p) ^ β) ^ 2 := by rw [hprod]
        linarith
    · rw [(S.memH1_u1.zero_outside p hp).1, Real.zero_rpow (by linarith : β ≠ 0)]
      norm_num; exact hnn1
  have hint_rhs := integrable3_add_fn (hindB_int.const_mul (ε ^ 2)) (hrpow.integrable_sq.const_mul K)
  have hmono := integral_mono S.memH1_u1.integrable_sq hint_rhs hpt
  rw [S.norm_sq_u1, integral3_add_fn (hindB_int.const_mul (ε ^ 2)) (hrpow.integrable_sq.const_mul K),
    integral_const_mul, integral_const_mul] at hmono
  have hK_int : 1 / 2 < K * ∫ p : Space3, ((S.u1 p) ^ β) ^ 2 := by linarith
  by_contra hnot
  push Not at hnot
  have : K * ∫ p : Space3, ((S.u1 p) ^ β) ^ 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_pos.le hnot
  linarith

def c1Scale (beta : ℚ) : ℝ :=
  1 / Real.sqrt (∫ p : Space3, ((S.u1 p) ^ (beta : ℝ)) ^ 2)

def modeScale (beta : ℚ) (i : ModeIdx) : ℝ :=
  if i.val = 0 then 1 else S.c1Scale beta

def modeFun (beta : ℚ) (i : ModeIdx) (p : Space3) : ℝ :=
  if i.val = 0 then S.u1 p else S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)

def modeGrad (beta : ℚ) (i : ModeIdx) (p : Space3) : Space3 :=
  if i.val = 0 then S.du1 p
  else smul3 (S.c1Scale beta) (smul3 ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1)) (S.du1 p))

@[simp] lemma modeScale_zero (beta : ℚ) : S.modeScale beta 0 = 1 := rfl
@[simp] lemma modeScale_one (beta : ℚ) : S.modeScale beta 1 = S.c1Scale beta := rfl
@[simp] lemma modeFun_zero (beta : ℚ) : S.modeFun beta 0 = S.u1 := rfl
@[simp] lemma modeFun_one (beta : ℚ) :
    S.modeFun beta 1 = fun p => S.c1Scale beta * (S.u1 p) ^ (beta : ℝ) := rfl
@[simp] lemma modeGrad_zero (beta : ℚ) : S.modeGrad beta 0 = S.du1 := rfl
@[simp] lemma modeGrad_one (beta : ℚ) :
    S.modeGrad beta 1 = fun p =>
      smul3 (S.c1Scale beta) (smul3 ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1)) (S.du1 p)) := rfl

lemma c1Scale_pos {beta : ℚ} (hbeta : 1 < beta) : 0 < S.c1Scale beta := by
  unfold c1Scale
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (S.u1_rpow_sq_pos hβ))

lemma c1Scale_sq_mul_integral {beta : ℚ} (hbeta : 1 < beta) :
    (S.c1Scale beta) ^ 2 * (∫ p : Space3, ((S.u1 p) ^ (beta : ℝ)) ^ 2) = 1 := by
  unfold c1Scale
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  have hpos := S.u1_rpow_sq_pos hβ
  rw [one_div, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

lemma memH1_mode {beta : ℚ} (hbeta : 1 < beta) (i : ModeIdx) :
    MemH1Zero3 Ω (S.modeFun beta i) (S.modeGrad beta i) := by
  induction i using modeIdx_cases
  · exact S.memH1_u1
  · have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
    exact (S.memH1_u1.rpow_of_nonneg_bdd S.u1_upper_nonneg hβ S.u1_nonneg S.u1_le_upper).smul
      (S.c1Scale beta)

lemma modeFun_nonneg {beta : ℚ} (hbeta : 1 < beta) (i : ModeIdx) (p : Space3) :
    0 ≤ S.modeFun beta i p := by
  induction i using modeIdx_cases
  · exact S.u1_nonneg p
  · exact mul_nonneg (S.c1Scale_pos hbeta).le (Real.rpow_nonneg (S.u1_nonneg p) _)

lemma modeFun_norm_sq {beta : ℚ} (hbeta : 1 < beta) (i : ModeIdx) :
    ∫ p : Space3, (S.modeFun beta i p) ^ 2 = 1 := by
  induction i using modeIdx_cases
  · exact S.norm_sq_u1
  · change ∫ p : Space3, (S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)) ^ 2 = 1
    have heq :
        (fun p : Space3 => (S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)) ^ 2) =
          fun p => (S.c1Scale beta) ^ 2 * ((S.u1 p) ^ (beta : ℝ)) ^ 2 := by
      ext p; ring
    rw [heq, integral_const_mul, S.c1Scale_sq_mul_integral hbeta]

lemma modeFun_mul_eq_rpow {beta : ℚ} (hbeta : 1 < beta) (i j : ModeIdx) (p : Space3) :
    S.modeFun beta i p * S.modeFun beta j p =
      S.modeScale beta i * S.modeScale beta j *
        (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ)) := by
  have hu0 : 0 ≤ S.u1 p := S.u1_nonneg p
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
      simp [← hu_eq,
        Real.zero_rpow (by linarith : (beta : ℝ) ≠ 0),
        Real.zero_rpow (by linarith : (1 : ℝ) + 1 ≠ 0),
        Real.zero_rpow (by linarith : (1 : ℝ) + (beta : ℝ) ≠ 0),
        Real.zero_rpow (by linarith : (beta : ℝ) + 1 ≠ 0),
        Real.zero_rpow (by linarith : (beta : ℝ) + (beta : ℝ) ≠ 0)]
  · induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
      simp only [modeFun_zero, modeFun_one, modeScale_zero, modeScale_one,
        modeExp_zero3, modeExp_one3, Rat.cast_one]
    · rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
    · rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
    · rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
    · rw [Real.rpow_add hu_pos]; ring

lemma modeGrad_dot_eq_rpow {beta : ℚ} (hbeta : 1 < beta) (i j : ModeIdx) (p : Space3) :
    euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p) =
      (modeExp beta i : ℝ) * (modeExp beta j : ℝ) * S.modeScale beta i * S.modeScale beta j *
        (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 2) *
          euclidDot3 (S.du1 p) (S.du1 p) := by
  have hu0 : 0 ≤ S.u1 p := S.u1_nonneg p
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · induction i using modeIdx_cases <;> induction j using modeIdx_cases
    · have h0 : (1 : ℝ) + 1 - 2 = 0 := by ring
      simp [h0]
    · have h1 : (1 : ℝ) + (beta : ℝ) - 2 = (beta : ℝ) - 1 := by ring
      simp [← hu_eq, h1, Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0), euclidDot3, smul3]
    · have h1 : (beta : ℝ) + 1 - 2 = (beta : ℝ) - 1 := by ring
      simp [← hu_eq, h1, Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0), euclidDot3, smul3]
    · simp [← hu_eq,
        Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0),
        Real.zero_rpow (by linarith : (beta : ℝ) + (beta : ℝ) - 2 ≠ 0), euclidDot3, smul3]
  · induction i using modeIdx_cases <;> induction j using modeIdx_cases
    · have h0 : (1 : ℝ) + 1 - 2 = 0 := by ring
      simp [h0]
    · have h1 : (1 : ℝ) + (beta : ℝ) - 2 = (beta : ℝ) - 1 := by ring
      simp only [modeGrad_zero, modeGrad_one, modeScale_zero, modeScale_one, modeExp_zero3,
        modeExp_one3, Rat.cast_one, h1, euclidDot3, smul3]
      ring
    · have h1 : (beta : ℝ) + 1 - 2 = (beta : ℝ) - 1 := by ring
      simp only [modeGrad_zero, modeGrad_one, modeScale_zero, modeScale_one, modeExp_zero3,
        modeExp_one3, Rat.cast_one, h1, euclidDot3, smul3]
      ring
    · have h1 : (beta : ℝ) + (beta : ℝ) - 2 = ((beta : ℝ) - 1) + ((beta : ℝ) - 1) := by ring
      simp only [modeGrad_one, modeScale_one, modeExp_one3, h1, Real.rpow_add hu_pos,
        euclidDot3, smul3]
      ring

private lemma exists_u1_rpow_sub_one_memH1 {beta : ℚ} (hbeta : 1 < beta) (i j : ModeIdx) :
    ∃ (ws : Space3 → ℝ) (dws : Space3 → Space3),
      MemH1Zero3 Ω ws dws ∧
      (∀ p, ws p = (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 1)) ∧
      (∀ p, dws p = smul3
        (((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 1) *
          (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 2)) (S.du1 p)) ∧
      (∀ p, S.u1 p * ws p = (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) := by
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  by_cases h00 : i = 0 ∧ j = 0
  · rcases h00 with ⟨rfl, rfl⟩
    refine ⟨S.u1, S.du1, S.memH1_u1, fun p => ?_, fun p => ?_, fun p => ?_⟩
    · have hs : ((modeExp beta 0 : ℝ) + (modeExp beta 0 : ℝ)) - 1 = 1 := by simp
      rw [hs, Real.rpow_one]
    · have hs1 : ((modeExp beta 0 : ℝ) + (modeExp beta 0 : ℝ)) - 1 = 1 := by simp
      have hs2 : ((modeExp beta 0 : ℝ) + (modeExp beta 0 : ℝ)) - 2 = 0 := by simp; ring
      rw [hs1, hs2, Real.rpow_zero]
      ext <;> simp [smul3]
    · have hs : (modeExp beta 0 : ℝ) + (modeExp beta 0 : ℝ) = ((2 : ℕ) : ℝ) := by simp; norm_num
      rw [hs, Real.rpow_natCast]; ring
  · let s : ℝ := (modeExp beta i : ℝ) + (modeExp beta j : ℝ)
    have hs_gt : 2 < s := by
      induction i using modeIdx_cases <;> induction j using modeIdx_cases
      · exact False.elim (h00 ⟨rfl, rfl⟩)
      · dsimp only [s]; simp; linarith
      · dsimp only [s]; simp; linarith
      · dsimp only [s]; simp; linarith
    have hs1 : 1 < s - 1 := by linarith
    have hr := S.memH1_u1.rpow_of_nonneg_bdd S.u1_upper_nonneg hs1 S.u1_nonneg S.u1_le_upper
    refine ⟨fun p => (S.u1 p) ^ (s - 1),
      fun p => smul3 ((s - 1) * (S.u1 p) ^ (s - 1 - 1)) (S.du1 p),
      hr, fun _ => rfl, fun p => ?_, fun p => ?_⟩
    · have hsub : s - 1 - 1 = s - 2 := by ring
      rw [hsub]
    · rcases eq_or_lt_of_le (S.u1_nonneg p) with hu0 | hup
      · rw [← hu0, zero_mul, Real.zero_rpow (by linarith : s ≠ 0)]
      · exact mul_rpow_sub_one3 hup

/-! ### Single-pair coordinate calculus on `Space3` -/

def scaledAxisVec (P : SinglePairFrame3D) (a : FrameAxis) : Space3 :=
  smul3 (Real.sqrt S.lam1) (P.vec a)

def frameCoord (P : SinglePairFrame3D) (a : FrameAxis) (p : Space3) : ℝ :=
  euclidDot3 (S.scaledAxisVec P a) p - P.shift a

def frameDirDeriv (P : SinglePairFrame3D) (a : FrameAxis) (dg : Space3 → Space3) (p : Space3) : ℝ :=
  (1 / Real.sqrt S.lam1) * euclidDot3 (P.vec a) (dg p)

lemma continuous_frameCoord (P : SinglePairFrame3D) (a : FrameAxis) :
    Continuous (S.frameCoord P a) := by
  unfold frameCoord scaledAxisVec euclidDot3 smul3
  exact (((continuous_const.mul continuous_fst).add
    (continuous_const.mul (continuous_fst.comp continuous_snd))).add
    (continuous_const.mul (continuous_snd.comp continuous_snd))).sub continuous_const

lemma memH1_frameCoord_mul (P : SinglePairFrame3D) (a : FrameAxis)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) :
    MemH1Zero3 Ω (fun p => S.frameCoord P a p * u p)
      (fun p => add3 (smul3 (u p) (S.scaledAxisVec P a)) (smul3 (S.frameCoord P a p) (du p))) :=
  hu.affine_mul S.isBounded_domain (S.scaledAxisVec P a) (P.shift a)

lemma aestronglyMeasurable_frameDirDeriv (P : SinglePairFrame3D) (a : FrameAxis)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) :
    AEStronglyMeasurable (S.frameDirDeriv P a du) volume := by
  unfold frameDirDeriv
  exact (hu.aestronglyMeasurable_dirDeriv (P.vec a)).const_mul (1 / Real.sqrt S.lam1)

lemma integrable_frameDirDeriv_sq (P : SinglePairFrame3D) (a : FrameAxis)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) :
    Integrable (fun p => (S.frameDirDeriv P a du p) ^ 2) := by
  have h1 := (hu.integrable_dirDeriv_sq (P.vec a)).const_mul ((1 / Real.sqrt S.lam1) ^ 2)
  refine h1.congr (ae_of_all _ (fun p => ?_))
  dsimp only; unfold frameDirDeriv; ring

lemma integrable_frameDirDeriv_mul (P : SinglePairFrame3D) (a b : FrameAxis)
    {u1 u2 : Space3 → ℝ} {du1 du2 : Space3 → Space3}
    (hu1 : MemH1Zero3 Ω u1 du1) (hu2 : MemH1Zero3 Ω u2 du2) :
    Integrable (fun p => S.frameDirDeriv P a du1 p * S.frameDirDeriv P b du2 p) :=
  integrable3_mul_of_integrable_sq
    (S.aestronglyMeasurable_frameDirDeriv P a hu1)
    (S.aestronglyMeasurable_frameDirDeriv P b hu2)
    (S.integrable_frameDirDeriv_sq P a hu1)
    (S.integrable_frameDirDeriv_sq P b hu2)

lemma frame_ibp_zero (P : SinglePairFrame3D) {G : Space3 → ℝ} {dG : Space3 → Space3}
    (hG : MemW11Zero3 Ω G dG) (a : FrameAxis) :
    ∫ p : Space3, S.frameDirDeriv P a dG p = 0 := by
  unfold frameDirDeriv
  rw [integral_const_mul, hG.integral_dirDeriv_eq_zero (P.vec a), mul_zero]

lemma frame_ibp_coord (P : SinglePairFrame3D) {G : Space3 → ℝ} {dG : Space3 → Space3}
    (hG : MemW11Zero3 Ω G dG) (a b : FrameAxis) :
    Integrable (fun p => S.frameCoord P a p * S.frameDirDeriv P b dG p) ∧
      ∫ p : Space3, S.frameCoord P a p * S.frameDirDeriv P b dG p =
        -(if a = b then (1 : ℝ) else 0) * ∫ p : Space3, G p := by
  set σ : ℝ := Real.sqrt S.lam1
  have hσ : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  obtain ⟨hint, hibp⟩ :=
    hG.integral_affine_mul_dirDeriv S.isBounded_domain
      (S.scaledAxisVec P a) (P.shift a) (P.vec b)
  have heq :
      (fun p : Space3 => S.frameCoord P a p * S.frameDirDeriv P b dG p) =
        fun p => (1 / σ) * ((euclidDot3 (S.scaledAxisVec P a) p - P.shift a) *
          euclidDot3 (P.vec b) (dG p)) := by
    ext p; unfold frameCoord frameDirDeriv; dsimp only [σ]; ring
  refine ⟨by rw [heq]; exact hint.const_mul (1 / σ), ?_⟩
  rw [heq, integral_const_mul, hibp]
  have hdot :
      euclidDot3 (S.scaledAxisVec P a) (P.vec b) =
        σ * (if a = b then (1 : ℝ) else 0) := by
    rw [← P.vec_dot a b]
    unfold scaledAxisVec euclidDot3 smul3
    dsimp only [σ]; ring
  rw [hdot]
  field_simp [hσ.ne']

/-- Single-pair 29-moment vector `pairMoments beta P : Fin 29 → ℝ`. -/
def pairMoments (beta : ℚ) (P : SinglePairFrame3D) : Fin 29 → ℝ := fun k =>
  let f0 := S.modeFun beta 0
  let f1 := S.modeFun beta 1
  let df0 := S.modeGrad beta 0
  let df1 := S.modeGrad beta 1
  let X := S.frameCoord P .xAxis
  let Y := S.frameCoord P .yAxis
  let dX := S.frameDirDeriv P .xAxis
  let dY := S.frameDirDeriv P .yAxis
  match k.val with
  | 0 => ∫ p, f0 p * f1 p
  | 1 => ∫ p, f1 p * S.u2 p
  | 2 => ∫ p, f1 p * dX S.du2 p
  | 3 => ∫ p, f1 p * dY S.du2 p
  | 4 => ∫ p, (X p * f0 p) * S.u2 p
  | 5 => ∫ p, (Y p * f0 p) * S.u2 p
  | 6 => ∫ p, (X p * f1 p) * S.u2 p
  | 7 => ∫ p, (Y p * f1 p) * S.u2 p
  | 8 => ∫ p, X p * (f0 p * f0 p)
  | 9 => ∫ p, Y p * (f0 p * f0 p)
  | 10 => ∫ p, (X p * f0 p) * (X p * f0 p)
  | 11 => ∫ p, (X p * f0 p) * (Y p * f0 p)
  | 12 => ∫ p, (Y p * f0 p) * (Y p * f0 p)
  | 13 => ∫ p, dX df0 p * dX df0 p
  | 14 => ∫ p, dX df0 p * dY df0 p
  | 15 => ∫ p, X p * (f0 p * f1 p)
  | 16 => ∫ p, Y p * (f0 p * f1 p)
  | 17 => ∫ p, (X p * f0 p) * (X p * f1 p)
  | 18 => ∫ p, (X p * f0 p) * (Y p * f1 p)
  | 19 => ∫ p, (Y p * f0 p) * (Y p * f1 p)
  | 20 => ∫ p, dX df0 p * dX df1 p
  | 21 => ∫ p, dX df0 p * dY df1 p
  | 22 => ∫ p, X p * (f1 p * f1 p)
  | 23 => ∫ p, Y p * (f1 p * f1 p)
  | 24 => ∫ p, (X p * f1 p) * (X p * f1 p)
  | 25 => ∫ p, (X p * f1 p) * (Y p * f1 p)
  | 26 => ∫ p, (Y p * f1 p) * (Y p * f1 p)
  | 27 => ∫ p, dX df1 p * dX df1 p
  | _ => ∫ p, dX df1 p * dY df1 p

/-- Transverse-averaged 3D 29-moment vector
`trueMoments3D beta F = (1 / 2) * (pairMoments beta F.pair1 + pairMoments beta F.pair2)`. -/
def trueMoments3D (beta : ℚ) (F : TransverseFrame3D) : Fin 29 → ℝ := fun k =>
  (1 / 2) * (S.pairMoments beta F.pair1 k + S.pairMoments beta F.pair2 k)

lemma pairMoments_idxM (beta : ℚ) (P : SinglePairFrame3D) :
    S.pairMoments beta P idxM = ∫ p, S.modeFun beta 0 p * S.modeFun beta 1 p := rfl

lemma pairMoments_idxC (beta : ℚ) (P : SinglePairFrame3D) :
    S.pairMoments beta P idxC = ∫ p, S.modeFun beta 1 p * S.u2 p := rfl

lemma pairMoments_idxH (beta : ℚ) (P : SinglePairFrame3D) (a : FrameAxis) :
    S.pairMoments beta P (idxH a) =
      ∫ p, S.modeFun beta 1 p * S.frameDirDeriv P a S.du2 p := by
  cases a <;> rfl

lemma pairMoments_idxR (beta : ℚ) (P : SinglePairFrame3D) (i : ModeIdx) (a : FrameAxis) :
    S.pairMoments beta P (idxR i a) =
      ∫ p, (S.frameCoord P a p * S.modeFun beta i p) * S.u2 p := by
  induction i using modeIdx_cases <;> cases a <;> rfl

lemma pairMoments_idxX1 (beta : ℚ) (P : SinglePairFrame3D) (i j : ModeIdx) (a : FrameAxis) :
    S.pairMoments beta P (idxX1 i j a) =
      ∫ p, S.frameCoord P a p * (S.modeFun beta i p * S.modeFun beta j p) := by
  induction i using modeIdx_cases <;> induction j using modeIdx_cases <;> cases a <;>
    dsimp [pairMoments, idxX1, pairBlockOffset] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma pairMoments_idxX2 (beta : ℚ) (P : SinglePairFrame3D) (i j : ModeIdx) (a b : FrameAxis) :
    S.pairMoments beta P (idxX2 i j a b) =
      ∫ p, (S.frameCoord P a p * S.modeFun beta i p) *
        (S.frameCoord P b p * S.modeFun beta j p) := by
  induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
    cases a <;> cases b <;>
    dsimp [pairMoments, idxX2, pairBlockOffset] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma pairMoments_idxGxx (beta : ℚ) (P : SinglePairFrame3D) (i j : ModeIdx) :
    S.pairMoments beta P (idxGxx i j) =
      ∫ p, S.frameDirDeriv P .xAxis (S.modeGrad beta i) p *
        S.frameDirDeriv P .xAxis (S.modeGrad beta j) p := by
  induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
    dsimp [pairMoments, idxGxx, pairBlockOffset] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma pairMoments_idxGxy (beta : ℚ) (P : SinglePairFrame3D) (i j : ModeIdx)
    {a b : FrameAxis} (hab : a ≠ b) :
    S.pairMoments beta P (idxGxy i j) =
      ∫ p, S.frameDirDeriv P a (S.modeGrad beta i) p *
        S.frameDirDeriv P b (S.modeGrad beta j) p := by
  cases a <;> cases b
  · exact False.elim (hab rfl)
  · induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
      dsimp [pairMoments, idxGxy, pairBlockOffset]
    all_goals refine congrArg (integral volume) (funext fun p => by dsimp only [frameDirDeriv, euclidDot3, smul3]; try ring)
  · induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
      dsimp [pairMoments, idxGxy, pairBlockOffset]
    all_goals refine congrArg (integral volume) (funext fun p => by dsimp only [frameDirDeriv, euclidDot3, smul3]; try ring)
  · exact False.elim (hab rfl)

lemma trueMoments3D_idxM (beta : ℚ) (F : TransverseFrame3D) :
    S.trueMoments3D beta F idxM = ∫ p, S.modeFun beta 0 p * S.modeFun beta 1 p := by
  unfold trueMoments3D; rw [S.pairMoments_idxM, S.pairMoments_idxM]; ring

lemma trueMoments3D_idxC (beta : ℚ) (F : TransverseFrame3D) :
    S.trueMoments3D beta F idxC = ∫ p, S.modeFun beta 1 p * S.u2 p := by
  unfold trueMoments3D; rw [S.pairMoments_idxC, S.pairMoments_idxC]; ring

lemma trueMoments3D_idxR_xAxis (beta : ℚ) (F : TransverseFrame3D) (i : ModeIdx) :
    S.trueMoments3D beta F (idxR i .xAxis) =
      ∫ p, (S.frameCoord F.pair1 .xAxis p * S.modeFun beta i p) * S.u2 p := by
  unfold trueMoments3D
  rw [S.pairMoments_idxR, S.pairMoments_idxR]
  have hcoord : S.frameCoord F.pair2 .xAxis = S.frameCoord F.pair1 .xAxis := rfl
  rw [hcoord]; ring

lemma trueMoments3D_idxGxx (beta : ℚ) (F : TransverseFrame3D) (i j : ModeIdx) :
    S.trueMoments3D beta F (idxGxx i j) =
      ∫ p, S.frameDirDeriv F.pair1 .xAxis (S.modeGrad beta i) p *
        S.frameDirDeriv F.pair1 .xAxis (S.modeGrad beta j) p := by
  unfold trueMoments3D
  rw [S.pairMoments_idxGxx, S.pairMoments_idxGxx]
  have hd : S.frameDirDeriv F.pair2 .xAxis = S.frameDirDeriv F.pair1 .xAxis := rfl
  rw [hd]; ring

lemma massForm_eval_pairMoments {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D)
    (i j : ModeIdx) :
    (massForm (F := ℝ) i j).eval (S.pairMoments beta P) =
      ∫ p, S.modeFun beta i p * S.modeFun beta j p := by
  unfold massForm
  induction i using modeIdx_cases <;> induction j using modeIdx_cases
  · simp only [↓reduceIte, SparseAffineForm.eval_ofConst]
    rw [← S.modeFun_norm_sq hbeta 0]; congr 1; ext p; ring
  · have h01 : (0 : ModeIdx) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, SparseAffineForm.eval_ofVar, pairMoments_idxM]
  · have h10 : (1 : ModeIdx) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, SparseAffineForm.eval_ofVar, pairMoments_idxM]
    congr 1; ext p; ring
  · simp only [↓reduceIte, SparseAffineForm.eval_ofConst]
    rw [← S.modeFun_norm_sq hbeta 1]; congr 1; ext p; ring

lemma massForm_eval_trueMoments3D {beta : ℚ} (hbeta : 1 < beta) (F : TransverseFrame3D)
    (i j : ModeIdx) :
    (massForm (F := ℝ) i j).eval (S.trueMoments3D beta F) =
      ∫ p, S.modeFun beta i p * S.modeFun beta j p := by
  unfold trueMoments3D
  rw [sparseForm_eval_avg, S.massForm_eval_pairMoments hbeta F.pair1,
    S.massForm_eval_pairMoments hbeta F.pair2]
  ring

/-- 3D mode-product integration-by-parts identities on any single pair `P`. -/
theorem mode_product_ibp {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D)
    (i j : ModeIdx) (a b : FrameAxis) :
    (∫ p : Space3, S.modeFun beta i p * S.frameDirDeriv P b (S.modeGrad beta j) p = 0) ∧
    (∫ p : Space3, (S.frameCoord P a p * S.modeFun beta i p) *
        S.frameDirDeriv P b (S.modeGrad beta j) p =
      -((modeExp beta j : ℝ) / ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) *
        (if a = b then (1 : ℝ) else 0) *
        (∫ p : Space3, S.modeFun beta i p * S.modeFun beta j p)) := by
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  have hfi := S.memH1_mode hbeta i
  have hfj := S.memH1_mode hbeta j
  have hw := hfi.mul_memW11Zero hfj
  let βi : ℝ := (modeExp beta i : ℝ)
  let βj : ℝ := (modeExp beta j : ℝ)
  have hβi_pos : 0 < βi := by induction i using modeIdx_cases <;> (dsimp only [βi]; simp; try linarith)
  have hβj_pos : 0 < βj := by induction j using modeIdx_cases <;> (dsimp only [βj]; simp; try linarith)
  have hs_pos : 0 < βi + βj := by linarith
  have hprop (p : Space3) :
      S.modeFun beta i p * S.frameDirDeriv P b (S.modeGrad beta j) p =
        (βj / (βi + βj)) *
          S.frameDirDeriv P b
            (fun q => add3 (smul3 (S.modeFun beta i q) (S.modeGrad beta j q))
              (smul3 (S.modeFun beta j q) (S.modeGrad beta i q))) p := by
    have hcross :
        βi * S.modeFun beta i p * S.frameDirDeriv P b (S.modeGrad beta j) p =
          βj * S.modeFun beta j p * S.frameDirDeriv P b (S.modeGrad beta i) p := by
      rcases eq_or_lt_of_le (S.u1_nonneg p) with hu0 | hup
      · induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
          dsimp only [βi, βj] <;>
          simp [frameDirDeriv, smul3, euclidDot3, ← hu0,
            Real.zero_rpow (by linarith : (beta : ℝ) ≠ 0),
            Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0)]
      · have hrp : S.u1 p * (S.u1 p) ^ ((beta : ℝ) - 1) = (S.u1 p) ^ (beta : ℝ) :=
          mul_rpow_sub_one3 hup
        induction i using modeIdx_cases <;> induction j using modeIdx_cases
        · rfl
        · dsimp only [βi, βj]
          simp only [modeExp_zero3, modeExp_one3, modeFun_zero, modeFun_one, modeGrad_zero,
            modeGrad_one, frameDirDeriv, Rat.cast_one, euclidDot3, smul3]
          have h1 :
              1 * S.u1 p * (1 / Real.sqrt S.lam1 *
                  ((P.vec b).1 * (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).1)) +
                   (P.vec b).2.1 * (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).2.1)) +
                   (P.vec b).2.2 * (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).2.2))))
              = (beta : ℝ) * S.c1Scale beta * (S.u1 p * (S.u1 p) ^ ((beta : ℝ) - 1)) *
                  (1 / Real.sqrt S.lam1 *
                    ((P.vec b).1 * (S.du1 p).1 + (P.vec b).2.1 * (S.du1 p).2.1 +
                     (P.vec b).2.2 * (S.du1 p).2.2)) := by ring
          rw [h1, hrp]; ring
        · dsimp only [βi, βj]
          simp only [modeExp_zero3, modeExp_one3, modeFun_zero, modeFun_one, modeGrad_zero,
            modeGrad_one, frameDirDeriv, Rat.cast_one, euclidDot3, smul3]
          have h1 :
              (beta : ℝ) * (S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)) *
                  (1 / Real.sqrt S.lam1 *
                    ((P.vec b).1 * (S.du1 p).1 + (P.vec b).2.1 * (S.du1 p).2.1 +
                     (P.vec b).2.2 * (S.du1 p).2.2))
              = (beta : ℝ) * S.c1Scale beta * (S.u1 p * (S.u1 p) ^ ((beta : ℝ) - 1)) *
                  (1 / Real.sqrt S.lam1 *
                    ((P.vec b).1 * (S.du1 p).1 + (P.vec b).2.1 * (S.du1 p).2.1 +
                     (P.vec b).2.2 * (S.du1 p).2.2)) := by rw [hrp]; ring
          rw [h1]; ring
        · rfl
    have hexpand :
        S.frameDirDeriv P b
          (fun q => add3 (smul3 (S.modeFun beta i q) (S.modeGrad beta j q))
            (smul3 (S.modeFun beta j q) (S.modeGrad beta i q))) p =
          S.modeFun beta i p * S.frameDirDeriv P b (S.modeGrad beta j) p +
            S.modeFun beta j p * S.frameDirDeriv P b (S.modeGrad beta i) p := by
      unfold frameDirDeriv euclidDot3 add3 smul3; ring
    rw [hexpand]
    field_simp [hs_pos.ne']
    linarith [hcross]
  constructor
  · simp_rw [hprop]
    rw [integral_const_mul, S.frame_ibp_zero P hw b, mul_zero]
  · have heq :
        (fun p : Space3 => (S.frameCoord P a p * S.modeFun beta i p) *
          S.frameDirDeriv P b (S.modeGrad beta j) p) =
          fun p => (βj / (βi + βj)) *
            (S.frameCoord P a p *
              S.frameDirDeriv P b
                (fun q => add3 (smul3 (S.modeFun beta i q) (S.modeGrad beta j q))
                  (smul3 (S.modeFun beta j q) (S.modeGrad beta i q))) p) := by
      ext p
      have hp := hprop p
      calc
        (S.frameCoord P a p * S.modeFun beta i p) * S.frameDirDeriv P b (S.modeGrad beta j) p
            = S.frameCoord P a p * (S.modeFun beta i p * S.frameDirDeriv P b (S.modeGrad beta j) p) := by ring
        _ = _ := by rw [hp]; ring
    rw [heq, integral_const_mul, (S.frame_ibp_coord P hw a b).2]
    dsimp only [βi, βj]
    ring

/-- Unweighted and quadratic-coordinate weighted 3D gradient integrals on any single pair `P`. -/
theorem mode_grad_integrals {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D)
    (i j : ModeIdx) (a b : FrameAxis) :
    ((1 / S.lam1) * ∫ p : Space3, euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p) =
      (traceFactor beta i j : ℝ) * ∫ p : Space3, S.modeFun beta i p * S.modeFun beta j p) ∧
    ((1 / S.lam1) * ∫ p : Space3,
        (S.frameCoord P a p * S.frameCoord P b p) *
          euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p) =
      (traceFactor beta i j : ℝ) *
        ((∫ p : Space3, (S.frameCoord P a p * S.frameCoord P b p) *
          (S.modeFun beta i p * S.modeFun beta j p)) +
          (if a = b then
            (2 / ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) *
              (∫ p : Space3, S.modeFun beta i p * S.modeFun beta j p)
           else 0))) := by
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  let βi : ℝ := (modeExp beta i : ℝ)
  let βj : ℝ := (modeExp beta j : ℝ)
  let s : ℝ := βi + βj
  have hs_ge2 : 2 ≤ s := by
    induction i using modeIdx_cases <;> induction j using modeIdx_cases <;>
      dsimp only [s, βi, βj] <;> simp <;> linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hs_pos : 0 < s := by linarith
  have hs1_ne : (modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 1 ≠ 0 := hs1_pos.ne'
  have hs_ne : (modeExp beta i : ℝ) + (modeExp beta j : ℝ) ≠ 0 := hs_pos.ne'
  obtain ⟨ws, dws, hws, hws_val, hdws_val, hu_ws⟩ := S.exists_u1_rpow_sub_one_memH1 hbeta i j
  have hkappa : (traceFactor beta i j : ℝ) = βi * βj / (s - 1) := by
    unfold traceFactor; push_cast; rfl
  have hpart1 :
      (1 / S.lam1) * ∫ p : Space3, euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p) =
        (traceFactor beta i j : ℝ) * ∫ p : Space3, S.modeFun beta i p * S.modeFun beta j p := by
    have hw1 := S.weak_eigen_u1 ws dws hws
    have hlhs :
        (fun p : Space3 => euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p)) =
          fun p => (βi * βj * S.modeScale beta i * S.modeScale beta j / (s - 1)) *
            euclidDot3 (S.du1 p) (dws p) := by
      ext p
      rw [S.modeGrad_dot_eq_rpow hbeta i j p, hdws_val p]
      dsimp only [s, βi, βj, euclidDot3, smul3]
      field_simp [hs1_ne]
    have hrhs :
        (fun p : Space3 => S.modeFun beta i p * S.modeFun beta j p) =
          fun p => (S.modeScale beta i * S.modeScale beta j) * (S.u1 p * ws p) := by
      ext p; rw [S.modeFun_mul_eq_rpow hbeta i j p, ← hu_ws p]
    rw [hlhs, integral_const_mul, hw1, hrhs, integral_const_mul, hkappa]
    have h1_pos := S.lam1_pos
    field_simp [h1_pos.ne', hs1_pos.ne']
  refine ⟨hpart1, ?_⟩
  let σ : ℝ := Real.sqrt S.lam1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  have hσ2 : σ ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  let wb : Space3 := S.scaledAxisVec P b
  let wa : Space3 := S.scaledAxisVec P a
  have hb_ws := hws.affine_mul S.isBounded_domain wb (P.shift b)
  have hab_ws := hb_ws.affine_mul S.isBounded_domain wa (P.shift a)
  have hw_ab := S.weak_eigen_u1 _ _ hab_ws
  have hFs : MemW11Zero3 Ω (fun p => S.u1 p * ws p)
      (fun p => add3 (smul3 (S.u1 p) (dws p)) (smul3 (ws p) (S.du1 p))) :=
    S.memH1_u1.mul_memW11Zero hws
  have hdFs_eq (p : Space3) :
      add3 (smul3 (S.u1 p) (dws p)) (smul3 (ws p) (S.du1 p)) =
        smul3 (s * ws p) (S.du1 p) := by
    rw [hdws_val p, hws_val p]
    rcases eq_or_lt_of_le (S.u1_nonneg p) with hu0 | hup
    · rw [← hu0, Real.zero_rpow hs1_pos.ne']
      ext <;> simp [add3, smul3]
    · have h1 : S.u1 p * (S.u1 p) ^ (s - 2) = (S.u1 p) ^ (s - 1) := by
        have hsub : (s - 1) - 1 = s - 2 := by ring
        rw [← hsub]; exact mul_rpow_sub_one3 hup
      have hrp : S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2)) = (s - 1) * (S.u1 p) ^ (s - 1) := by
        calc
          S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2)) = (s - 1) * (S.u1 p * (S.u1 p) ^ (s - 2)) := by ring
          _ = (s - 1) * (S.u1 p) ^ (s - 1) := by rw [h1]
      dsimp only [s, βi, βj] at hrp ⊢
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [add3, smul3]
      · linear_combination (S.du1 p).1 * hrp
      · linear_combination (S.du1 p).2.1 * hrp
      · linear_combination (S.du1 p).2.2 * hrp
  obtain ⟨hint_ba, hibp_ba⟩ := S.frame_ibp_coord P hFs b a
  obtain ⟨hint_ab, hibp_ab⟩ := S.frame_ibp_coord P hFs a b
  have hpt_ba (p : Space3) :
      S.frameCoord P b p * S.frameDirDeriv P a
        (fun q => add3 (smul3 (S.u1 q) (dws q)) (smul3 (ws q) (S.du1 q))) p =
        (s / S.lam1) * (S.frameCoord P b p * (ws p * euclidDot3 wa (S.du1 p))) := by
    unfold frameDirDeriv; dsimp only; rw [hdFs_eq p]
    dsimp only [wa, scaledAxisVec]
    have hσ_eq : Real.sqrt S.lam1 = σ := rfl
    rw [hσ_eq, ← hσ2]
    dsimp only [euclidDot3, smul3]
    field_simp [hσ_pos.ne']
  have hpt_ab (p : Space3) :
      S.frameCoord P a p * S.frameDirDeriv P b
        (fun q => add3 (smul3 (S.u1 q) (dws q)) (smul3 (ws q) (S.du1 q))) p =
        (s / S.lam1) * (S.frameCoord P a p * (ws p * euclidDot3 wb (S.du1 p))) := by
    unfold frameDirDeriv; dsimp only; rw [hdFs_eq p]
    dsimp only [wb, scaledAxisVec]
    have hσ_eq : Real.sqrt S.lam1 = σ := rfl
    rw [hσ_eq, ← hσ2]
    dsimp only [euclidDot3, smul3]
    field_simp [hσ_pos.ne']
  have hibp_ba' :
      ∫ p : Space3, S.frameCoord P b p * (ws p * euclidDot3 wa (S.du1 p)) =
        -(S.lam1 / s) * (if a = b then (1 : ℝ) else 0) * ∫ p : Space3, (S.u1 p * ws p) := by
    have hsym_ab : (if b = a then (1 : ℝ) else 0) = (if a = b then (1 : ℝ) else 0) := by
      by_cases h : a = b <;> simp [h, eq_comm]
    simp_rw [hpt_ba] at hibp_ba
    rw [integral_const_mul, hsym_ab] at hibp_ba
    field_simp [S.lam1_pos.ne', hs_pos.ne'] at hibp_ba ⊢
    linarith
  have hibp_ab' :
      ∫ p : Space3, S.frameCoord P a p * (ws p * euclidDot3 wb (S.du1 p)) =
        -(S.lam1 / s) * (if a = b then (1 : ℝ) else 0) * ∫ p : Space3, (S.u1 p * ws p) := by
    simp_rw [hpt_ab] at hibp_ab
    rw [integral_const_mul] at hibp_ab
    field_simp [S.lam1_pos.ne', hs_pos.ne'] at hibp_ab ⊢
    linarith
  have hi_ba : Integrable (fun p => S.frameCoord P b p * (ws p * euclidDot3 wa (S.du1 p))) := by
    have h1 := hint_ba.const_mul (S.lam1 / s)
    refine h1.congr (ae_of_all _ (fun p => ?_))
    dsimp only; rw [hpt_ba p]; field_simp [S.lam1_pos.ne', hs_pos.ne']
  have hi_ab : Integrable (fun p => S.frameCoord P a p * (ws p * euclidDot3 wb (S.du1 p))) := by
    have h1 := hint_ab.const_mul (S.lam1 / s)
    refine h1.congr (ae_of_all _ (fun p => ?_))
    dsimp only; rw [hpt_ab p]; field_simp [S.lam1_pos.ne', hs_pos.ne']
  have hi_tot := S.memH1_u1.integrable_grad_dot hab_ws
  have htot_decomp (p : Space3) :
      euclidDot3 (S.du1 p)
        (add3 (smul3 ((euclidDot3 wb p - P.shift b) * ws p) wa)
          (smul3 (euclidDot3 wa p - P.shift a)
            (add3 (smul3 (ws p) wb) (smul3 (euclidDot3 wb p - P.shift b) (dws p))))) =
        (S.frameCoord P b p * (ws p * euclidDot3 wa (S.du1 p)) +
          S.frameCoord P a p * (ws p * euclidDot3 wb (S.du1 p))) +
          (S.frameCoord P a p * S.frameCoord P b p) * euclidDot3 (S.du1 p) (dws p) := by
    unfold frameCoord; dsimp only [wa, wb, euclidDot3, add3, smul3]; ring
  have hi_rem :
      Integrable (fun p => (S.frameCoord P a p * S.frameCoord P b p) * euclidDot3 (S.du1 p) (dws p)) := by
    have hsub := integrable3_sub_fn hi_tot (integrable3_add_fn hi_ba hi_ab)
    refine hsub.congr (ae_of_all _ (fun p => ?_))
    dsimp only; linarith [htot_decomp p]
  simp_rw [htot_decomp] at hw_ab
  rw [integral3_add_fn (integrable3_add_fn hi_ba hi_ab) hi_rem, integral3_add_fn hi_ba hi_ab,
    hibp_ba', hibp_ab'] at hw_ab
  have hrem_eq :
      ∫ p : Space3, (S.frameCoord P a p * S.frameCoord P b p) * euclidDot3 (S.du1 p) (dws p) =
        S.lam1 * ((∫ p : Space3, S.u1 p * ((euclidDot3 wa p - P.shift a) * ((euclidDot3 wb p - P.shift b) * ws p))) +
          (if a = b then (2 / s) * (∫ p : Space3, S.u1 p * ws p) else 0)) := by
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte] at hw_ab ⊢
      have halg :
          (-(S.lam1 / s) * 1 * ∫ p : Space3, S.u1 p * ws p) +
            (-(S.lam1 / s) * 1 * ∫ p : Space3, S.u1 p * ws p) =
            -(S.lam1 * ((2 / s) * ∫ p : Space3, S.u1 p * ws p)) := by ring
      linarith [hw_ab, halg]
    · simp only [hab, ↓reduceIte] at hw_ab ⊢
      have halg :
          (-(S.lam1 / s) * 0 * ∫ p : Space3, S.u1 p * ws p) +
            (-(S.lam1 / s) * 0 * ∫ p : Space3, S.u1 p * ws p) = 0 := by ring
      linarith [hw_ab, halg]
  have hlhs :
      (fun p : Space3 =>
        (S.frameCoord P a p * S.frameCoord P b p) *
          euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p)) =
        fun p => (βi * βj * S.modeScale beta i * S.modeScale beta j / (s - 1)) *
          ((S.frameCoord P a p * S.frameCoord P b p) * euclidDot3 (S.du1 p) (dws p)) := by
    ext p
    rw [S.modeGrad_dot_eq_rpow hbeta i j p, hdws_val p]
    dsimp only [s, βi, βj, euclidDot3, smul3]
    field_simp [hs1_ne]
  have hrhs1 :
      (fun p : Space3 =>
        (S.frameCoord P a p * S.frameCoord P b p) * (S.modeFun beta i p * S.modeFun beta j p)) =
        fun p => (S.modeScale beta i * S.modeScale beta j) *
          (S.u1 p * ((euclidDot3 wa p - P.shift a) * ((euclidDot3 wb p - P.shift b) * ws p))) := by
    ext p
    rw [S.modeFun_mul_eq_rpow hbeta i j p, ← hu_ws p]
    unfold frameCoord; dsimp only [wa, wb]; ring
  have hrhs2 :
      (fun p : Space3 => S.modeFun beta i p * S.modeFun beta j p) =
        fun p => (S.modeScale beta i * S.modeScale beta j) * (S.u1 p * ws p) := by
    ext p; rw [S.modeFun_mul_eq_rpow hbeta i j p, ← hu_ws p]
  rw [hlhs, integral_const_mul, hrem_eq, hrhs1, integral_const_mul, hrhs2, integral_const_mul, hkappa]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]; dsimp only [s, βi, βj]
    field_simp [S.lam1_pos.ne', hs1_ne, hs_ne]
  · simp only [hab, ↓reduceIte, add_zero]; dsimp only [s, βi, βj]
    field_simp [S.lam1_pos.ne', hs1_ne]

/-! ### 11-slot $\mathcal{H} = L^2(\Omega; \mathbb{R}^2)$ Gram relations and PSD blocks -/

def gramVecPair (beta : ℚ) (P : SinglePairFrame3D) : GramSlot → Space3 → ℝ
  | .F i => S.modeFun beta i
  | .P i a => fun p => S.frameCoord P a p * S.modeFun beta i p
  | .Q i a => S.frameDirDeriv P a (S.modeGrad beta i)
  | .U => S.u2

lemma aestronglyMeasurable_gramVecPair {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D)
    (slot : GramSlot) :
    AEStronglyMeasurable (S.gramVecPair beta P slot) volume := by
  cases slot with
  | F i => exact (S.memH1_mode hbeta i).aestronglyMeasurable_val
  | P i a => exact (S.memH1_frameCoord_mul P a (S.memH1_mode hbeta i)).aestronglyMeasurable_val
  | Q i a => exact S.aestronglyMeasurable_frameDirDeriv P a (S.memH1_mode hbeta i)
  | U => exact S.memH1_u2.aestronglyMeasurable_val

lemma integrable_gramVecPair_sq {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D)
    (slot : GramSlot) :
    Integrable (fun p => (S.gramVecPair beta P slot p) ^ 2) := by
  cases slot with
  | F i => exact (S.memH1_mode hbeta i).integrable_sq
  | P i a => exact (S.memH1_frameCoord_mul P a (S.memH1_mode hbeta i)).integrable_sq
  | Q i a => exact S.integrable_frameDirDeriv_sq P a (S.memH1_mode hbeta i)
  | U => exact S.memH1_u2.integrable_sq

private lemma gram_Q0_U_eq (beta : ℚ) (P : SinglePairFrame3D) (a : FrameAxis) :
    ((1 - S.lam2 / S.lam1) / 2) * S.pairMoments beta P (idxR 0 a) =
      ∫ p, S.frameDirDeriv P a (S.modeGrad beta 0) p * S.u2 p := by
  rw [S.pairMoments_idxR beta P 0 a]
  simp only [modeFun_zero, modeGrad_zero]
  set σ : ℝ := Real.sqrt S.lam1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  have hσ2 : σ ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  have hi_raw : Integrable (fun p => euclidDot3 (P.vec a) p * (S.u1 p * S.u2 p)) := by
    have h1 := (S.memH1_u1.affine_mul S.isBounded_domain (P.vec a) 0).integrable_mul S.memH1_u2
    refine h1.congr (ae_of_all _ (fun p => ?_))
    dsimp only; ring
  have hi_12 : Integrable (fun p => S.u1 p * S.u2 p) := S.memH1_u1.integrable_mul S.memH1_u2
  have hr0_eq :
      ∫ p, (S.frameCoord P a p * S.u1 p) * S.u2 p =
        σ * ∫ p, euclidDot3 (P.vec a) p * (S.u1 p * S.u2 p) := by
    have heq :
        (fun p : Space3 => (S.frameCoord P a p * S.u1 p) * S.u2 p) =
          fun p => σ * (euclidDot3 (P.vec a) p * (S.u1 p * S.u2 p)) -
            P.shift a * (S.u1 p * S.u2 p) := by
      ext p; unfold frameCoord scaledAxisVec euclidDot3 smul3; dsimp only [σ]; ring
    rw [heq, integral3_sub_fn (hi_raw.const_mul σ) (hi_12.const_mul (P.shift a)),
      integral_const_mul, integral_const_mul, S.orth_u1_u2, mul_zero, sub_zero]
  have hdu1_u2 :
      ∫ p, S.frameDirDeriv P a S.du1 p * S.u2 p =
        (1 / σ) * ∫ p, S.u2 p * euclidDot3 (P.vec a) (S.du1 p) := by
    have heq :
        (fun p : Space3 => S.frameDirDeriv P a S.du1 p * S.u2 p) =
          fun p => (1 / σ) * (S.u2 p * euclidDot3 (P.vec a) (S.du1 p)) := by
      ext p; unfold frameDirDeriv; dsimp only [σ]; ring
    rw [heq, integral_const_mul]
  rw [hr0_eq, hdu1_u2, (S.mixed_eigen_dirDeriv_eq (P.vec a)).2, ← hσ2]
  field_simp [hσ_pos.ne']
  ring

private lemma gram_Q1_U_eq {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D) (a : FrameAxis) :
    (-1 : ℝ) * S.pairMoments beta P (idxH a) =
      ∫ p, S.frameDirDeriv P a (S.modeGrad beta 1) p * S.u2 p := by
  rw [S.pairMoments_idxH beta P a]
  have hf1 := S.memH1_mode hbeta 1
  have hw := hf1.mul_memW11Zero S.memH1_u2
  have h0 := S.frame_ibp_zero P hw a
  have hi1 : Integrable (fun p => S.modeFun beta 1 p * S.frameDirDeriv P a S.du2 p) := by
    have h := (hf1.integrable_mul_dirDeriv S.memH1_u2 (P.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have hi2 : Integrable (fun p => S.frameDirDeriv P a (S.modeGrad beta 1) p * S.u2 p) := by
    have h := (S.memH1_u2.integrable_mul_dirDeriv hf1 (P.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have heq :
      (fun p : Space3 =>
        S.frameDirDeriv P a
          (fun q => add3 (smul3 (S.modeFun beta 1 q) (S.du2 q))
            (smul3 (S.u2 q) (S.modeGrad beta 1 q))) p) =
        fun p => S.modeFun beta 1 p * S.frameDirDeriv P a S.du2 p +
          S.frameDirDeriv P a (S.modeGrad beta 1) p * S.u2 p := by
    ext p; unfold frameDirDeriv euclidDot3 add3 smul3; ring
  rw [heq, integral3_add_fn hi1 hi2] at h0
  linarith

lemma derivForm3D_eval_trueMoments3D {beta : ℚ} (hbeta : 1 < beta) (F : TransverseFrame3D)
    (i j : ModeIdx) (a b : FrameAxis) :
    (derivForm3D (F := ℝ) beta i j a b).eval (S.trueMoments3D beta F) =
      (1 / 2) *
        ((∫ p, S.frameDirDeriv F.pair1 a (S.modeGrad beta i) p *
            S.frameDirDeriv F.pair1 b (S.modeGrad beta j) p) +
         (∫ p, S.frameDirDeriv F.pair2 a (S.modeGrad beta i) p *
            S.frameDirDeriv F.pair2 b (S.modeGrad beta j) p)) := by
  unfold derivForm3D
  dsimp only
  split_ifs with hab
  · unfold trueMoments3D
    rw [SparseAffineForm.eval_ofVar, S.pairMoments_idxGxy beta F.pair1 i j hab,
      S.pairMoments_idxGxy beta F.pair2 i j hab]
  · push Not at hab
    subst hab
    cases a
    · rw [SparseAffineForm.eval_ofVar, S.trueMoments3D_idxGxx]
      have hd : S.frameDirDeriv F.pair2 .xAxis = S.frameDirDeriv F.pair1 .xAxis := rfl
      rw [hd]; ring
    · simp only [SparseAffineForm.eval_smul, SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar,
        S.massForm_eval_trueMoments3D hbeta F i j, S.trueMoments3D_idxGxx]
      have htot := (S.mode_grad_integrals hbeta F.pair1 i j .xAxis .xAxis).1
      push_cast
      rw [← htot]
      have hfi := S.memH1_mode hbeta i
      have hfj := S.memH1_mode hbeta j
      have hiX := S.integrable_frameDirDeriv_mul F.pair1 .xAxis .xAxis hfi hfj
      have hiY1 := S.integrable_frameDirDeriv_mul F.pair1 .yAxis .yAxis hfi hfj
      have hiY2 := S.integrable_frameDirDeriv_mul F.pair2 .yAxis .yAxis hfi hfj
      have hσ2 : (Real.sqrt S.lam1) ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
      have hpar :
          (1 / S.lam1) * ∫ p, euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p) =
            ((∫ p, S.frameDirDeriv F.pair1 .xAxis (S.modeGrad beta i) p *
                S.frameDirDeriv F.pair1 .xAxis (S.modeGrad beta j) p) +
              (∫ p, S.frameDirDeriv F.pair1 .yAxis (S.modeGrad beta i) p *
                S.frameDirDeriv F.pair1 .yAxis (S.modeGrad beta j) p)) +
              (∫ p, S.frameDirDeriv F.pair2 .yAxis (S.modeGrad beta i) p *
                S.frameDirDeriv F.pair2 .yAxis (S.modeGrad beta j) p) := by
        rw [← integral_const_mul, ← integral3_add_fn hiX hiY1,
          ← integral3_add_fn (integrable3_add_fn hiX hiY1) hiY2]
        congr 1; ext p
        have hp := F.horth.parseval (S.modeGrad beta i p) (S.modeGrad beta j p)
        unfold frameDirDeriv
        dsimp only [TransverseFrame3D.pair1, TransverseFrame3D.pair2, SinglePairFrame3D.vec]
        calc
          1 / S.lam1 * euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p)
              = (1 / (Real.sqrt S.lam1) ^ 2) *
                  (euclidDot3 F.eX (S.modeGrad beta i p) * euclidDot3 F.eX (S.modeGrad beta j p) +
                   euclidDot3 F.eY1 (S.modeGrad beta i p) * euclidDot3 F.eY1 (S.modeGrad beta j p) +
                   euclidDot3 F.eY2 (S.modeGrad beta i p) * euclidDot3 F.eY2 (S.modeGrad beta j p)) := by
                rw [hσ2, hp]
          _ = _ := by ring
      linarith

/-- Every entry of `gramSlotForm3D` evaluates at `S.trueMoments3D beta F` and `x = S.lam2 / S.lam1`
to the $\mathcal{H} = L^2(\Omega; \mathbb{R}^2)$ inner product of `(gramVecPair F.pair1, gramVecPair F.pair2)`. -/
theorem gramSlotForm3D_eval_trueMoments3D {beta : ℚ} (hbeta : 1 < beta) (F : TransverseFrame3D)
    (s1 s2 : GramSlot) :
    (gramSlotForm3D (F := ℝ) beta (S.lam2 / S.lam1) s1 s2).eval (S.trueMoments3D beta F) =
      (1 / 2) *
        ((∫ p : Space3, S.gramVecPair beta F.pair1 s1 p * S.gramVecPair beta F.pair1 s2 p) +
         (∫ p : Space3, S.gramVecPair beta F.pair2 s1 p * S.gramVecPair beta F.pair2 s2 p)) := by
  have hpair_nonQQ (P : SinglePairFrame3D)
      (hnot : ¬ ∃ i j a b, s1 = .Q i a ∧ s2 = .Q j b) :
      (gramSlotForm3D (F := ℝ) beta (S.lam2 / S.lam1) s1 s2).eval (S.pairMoments beta P) =
        ∫ p : Space3, S.gramVecPair beta P s1 p * S.gramVecPair beta P s2 p := by
    cases s1 with
    | F i =>
      cases s2 with
      | F j => simpa [gramSlotForm3D, gramVecPair] using S.massForm_eval_pairMoments hbeta P i j
      | P j a =>
        simp only [gramSlotForm3D, SparseAffineForm.eval_ofVar, S.pairMoments_idxX1 beta P i j a, gramVecPair]
        congr 1; ext p; ring
      | Q j a =>
        simp only [gramSlotForm3D, SparseAffineForm.eval_zero, gramVecPair]
        exact (S.mode_product_ibp hbeta P i j a a).1.symm
      | U =>
        induction i using modeIdx_cases
        · simp [gramSlotForm3D, gramVecPair, S.orth_u1_u2]
        · simp [gramSlotForm3D, gramVecPair, S.pairMoments_idxC]
    | P i a =>
      cases s2 with
      | F j =>
        simp only [gramSlotForm3D, SparseAffineForm.eval_ofVar, S.pairMoments_idxX1 beta P j i a, gramVecPair]
        congr 1; ext p; ring
      | P j b => simpa [gramSlotForm3D, gramVecPair] using S.pairMoments_idxX2 beta P i j a b
      | Q j b =>
        simp only [gramSlotForm3D, gramVecPair]
        rw [(S.mode_product_ibp hbeta P i j a b).2]
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte, SparseAffineForm.eval_smul, S.massForm_eval_pairMoments hbeta P i j]
          push_cast; ring
        · simp [hab]
      | U => simpa [gramSlotForm3D, gramVecPair] using S.pairMoments_idxR beta P i a
    | Q i a =>
      cases s2 with
      | F j =>
        simp only [gramSlotForm3D, SparseAffineForm.eval_zero, gramVecPair]
        have h0 := (S.mode_product_ibp hbeta P j i a a).1
        rw [← h0]; congr 1; ext p; ring
      | P j b =>
        simp only [gramSlotForm3D, gramVecPair]
        have hibp := (S.mode_product_ibp hbeta P j i b a).2
        have hcomm :
            (∫ p : Space3, S.frameDirDeriv P a (S.modeGrad beta i) p *
              (S.frameCoord P b p * S.modeFun beta j p)) =
            ∫ p : Space3, (S.frameCoord P b p * S.modeFun beta j p) *
              S.frameDirDeriv P a (S.modeGrad beta i) p := by
          congr 1; ext p; ring
        rw [hcomm, hibp]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte, SparseAffineForm.eval_smul, S.massForm_eval_pairMoments hbeta P j i]
          push_cast; ring
        · simp [hba]
      | Q j b => exact False.elim (hnot ⟨i, j, a, b, rfl, rfl⟩)
      | U =>
        induction i using modeIdx_cases
        · simpa [gramSlotForm3D, gramVecPair] using S.gram_Q0_U_eq beta P a
        · simpa [gramSlotForm3D, gramVecPair] using S.gram_Q1_U_eq hbeta P a
    | U =>
      cases s2 with
      | F j =>
        induction j using modeIdx_cases
        · simp only [gramSlotForm3D, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_zero, gramVecPair, modeFun_zero]
          have heq : (fun p : Space3 => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
          rw [heq, S.orth_u1_u2]
        · simp only [gramSlotForm3D, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_ofVar,
            S.pairMoments_idxC, gramVecPair]
          congr 1; ext p; ring
      | P j a =>
        simp only [gramSlotForm3D, SparseAffineForm.eval_ofVar, S.pairMoments_idxR beta P j a, gramVecPair]
        congr 1; ext p; ring
      | Q j a =>
        induction j using modeIdx_cases
        · simp only [gramSlotForm3D, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_smul,
            SparseAffineForm.eval_ofVar, gramVecPair]
          rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl, S.gram_Q0_U_eq beta P a]
          congr 1; ext p; ring
        · simp only [gramSlotForm3D, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_smul,
            SparseAffineForm.eval_ofVar, gramVecPair, S.gram_Q1_U_eq hbeta P a]
          congr 1; ext p; ring
      | U =>
        simp only [gramSlotForm3D, SparseAffineForm.eval_ofConst, gramVecPair]
        rw [← S.norm_sq_u2]; congr 1; ext p; ring
  by_cases hQQ : ∃ i j a b, s1 = .Q i a ∧ s2 = .Q j b
  · rcases hQQ with ⟨i, j, a, b, rfl, rfl⟩
    simpa [gramSlotForm3D, gramVecPair] using S.derivForm3D_eval_trueMoments3D hbeta F i j a b
  · unfold trueMoments3D
    rw [sparseForm_eval_avg, hpair_nonQQ F.pair1 hQQ, hpair_nonQQ F.pair2 hQQ]

private lemma pair_mixed3_psd {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D) :
    IsPSDMatrix 3 (fun r s => (mixed3Entry (F := ℝ) r s).eval (S.pairMoments beta P)) := by
  let g : Space3 → ℝ := fun p => Real.sqrt (S.modeFun beta 0 p * S.modeFun beta 1 p)
  have hg_sq (p : Space3) : (g p) ^ 2 = S.modeFun beta 0 p * S.modeFun beta 1 p :=
    Real.sq_sqrt (mul_nonneg (S.modeFun_nonneg hbeta 0 p) (S.modeFun_nonneg hbeta 1 p))
  have hg_mul (p : Space3) : g p * g p = S.modeFun beta 0 p * S.modeFun beta 1 p := by
    rw [← sq, hg_sq p]
  have hf0 := S.memH1_mode hbeta 0
  have hf1 := S.memH1_mode hbeta 1
  have hg_asm : AEStronglyMeasurable g volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (hf0.aestronglyMeasurable_val.mul hf1.aestronglyMeasurable_val)
  let cFac : Fin 3 → Space3 → ℝ := fun r p =>
    match r.val with
    | 0 => 1
    | 1 => S.frameCoord P .xAxis p
    | _ => S.frameCoord P .yAxis p
  let W : Fin 3 → Space3 → ℝ := fun r p => cFac r p * g p
  have hWm (r : Fin 3) : AEStronglyMeasurable (W r) volume := by
    fin_cases r
    · simpa [W, cFac] using hg_asm
    · exact (S.continuous_frameCoord P .xAxis).aestronglyMeasurable.mul hg_asm
    · exact (S.continuous_frameCoord P .yAxis).aestronglyMeasurable.mul hg_asm
  have hWi (r : Fin 3) : Integrable (fun p => (W r p) ^ 2) := by
    fin_cases r
    · refine (hf0.integrable_mul hf1).congr (ae_of_all _ (fun p => ?_))
      change S.modeFun beta 0 p * S.modeFun beta 1 p = (1 * g p) ^ 2
      rw [one_mul, hg_sq p]
    · have h := (S.memH1_frameCoord_mul P .xAxis hf0).integrable_mul
        (S.memH1_frameCoord_mul P .xAxis hf1)
      refine h.congr (ae_of_all _ (fun p => ?_))
      dsimp only [W, cFac]
      calc
        (S.frameCoord P .xAxis p * S.modeFun beta 0 p) *
            (S.frameCoord P .xAxis p * S.modeFun beta 1 p)
            = (S.frameCoord P .xAxis p) ^ 2 * (g p) ^ 2 := by rw [hg_sq p]; ring
        _ = (S.frameCoord P .xAxis p * g p) ^ 2 := by ring
    · have h := (S.memH1_frameCoord_mul P .yAxis hf0).integrable_mul
        (S.memH1_frameCoord_mul P .yAxis hf1)
      refine h.congr (ae_of_all _ (fun p => ?_))
      dsimp only [W, cFac]
      calc
        (S.frameCoord P .yAxis p * S.modeFun beta 0 p) *
            (S.frameCoord P .yAxis p * S.modeFun beta 1 p)
            = (S.frameCoord P .yAxis p) ^ 2 * (g p) ^ 2 := by rw [hg_sq p]; ring
        _ = (S.frameCoord P .yAxis p * g p) ^ 2 := by ring
  have hW_mul (r s : Fin 3) (p : Space3) :
      W r p * W s p = (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) := by
    calc
      (cFac r p * g p) * (cFac s p * g p) = (cFac r p * cFac s p) * (g p * g p) := by ring
      _ = (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) := by rw [hg_mul p]
  refine isPSDMatrix_of_gram3 W hWm hWi (fun r s => ?_)
  have hrw_int : (∫ p : Space3, W r p * W s p) =
      ∫ p : Space3, (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) :=
    congrArg (integral volume) (funext (hW_mul r s))
  rw [hrw_int]
  fin_cases r <;> fin_cases s <;>
    dsimp [mixed3Entry, cFac] <;>
    simp only [SparseAffineForm.eval_ofVar, S.pairMoments_idxM, S.pairMoments_idxX1,
      S.pairMoments_idxX2, modeFun_zero, modeFun_one] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

/-- Positive semidefiniteness of all three 3D transverse-averaged matrix blocks at `trueMoments3D`. -/
theorem trueMoments3D_psd_blocks {beta : ℚ} (hbeta : 1 < beta) (F : TransverseFrame3D) :
    let v := S.trueMoments3D beta F
    IsPSDMatrix 11 (fun r s => (gram11Entry3D (F := ℝ) beta (S.lam2 / S.lam1) r s).eval v) ∧
    IsPSDMatrix 3 (fun r s => (mixed3Entry (F := ℝ) r s).eval v) ∧
    IsPSDMatrix 2 (fun r s => (grad2Entry3D (F := ℝ) beta r s).eval v) := by
  set v := S.trueMoments3D beta F
  refine ⟨?_, ?_, ?_⟩
  · refine isPSDMatrix_of_pairGram3
      (fun r => S.gramVecPair beta F.pair1 (decodeGramSlot r))
      (fun r => S.gramVecPair beta F.pair2 (decodeGramSlot r))
      (fun r => S.aestronglyMeasurable_gramVecPair hbeta F.pair1 (decodeGramSlot r))
      (fun r => S.aestronglyMeasurable_gramVecPair hbeta F.pair2 (decodeGramSlot r))
      (fun r => S.integrable_gramVecPair_sq hbeta F.pair1 (decodeGramSlot r))
      (fun r => S.integrable_gramVecPair_sq hbeta F.pair2 (decodeGramSlot r))
      (fun r s => ?_)
    unfold gram11Entry3D
    exact S.gramSlotForm3D_eval_trueMoments3D hbeta F (decodeGramSlot r) (decodeGramSlot s)
  · have havg :
        (fun r s : Fin 3 => (mixed3Entry (F := ℝ) r s).eval v) =
          fun r s => (1 / 2) *
            ((mixed3Entry (F := ℝ) r s).eval (S.pairMoments beta F.pair1) +
             (mixed3Entry (F := ℝ) r s).eval (S.pairMoments beta F.pair2)) := by
      ext r s; exact sparseForm_eval_avg _ _ _
    rw [havg]
    exact isPSDMatrix_avg (S.pair_mixed3_psd hbeta F.pair1) (S.pair_mixed3_psd hbeta F.pair2)
  · have hf0 := S.memH1_mode hbeta 0
    have hf1 := S.memH1_mode hbeta 1
    refine ⟨fun r s => ?_, fun ξ => ?_⟩
    · fin_cases r <;> fin_cases s <;> rfl
    · simp only [Fin.sum_univ_two, grad2Entry3D, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
      simp only [v, S.derivForm3D_eval_trueMoments3D hbeta F]
      have hquad (P : SinglePairFrame3D) :
          0 ≤
            (ξ 0 * ξ 0 * (∫ p, S.frameDirDeriv P .xAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .xAxis (S.modeGrad beta 1) p) +
             ξ 0 * ξ 1 * (∫ p, S.frameDirDeriv P .xAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .yAxis (S.modeGrad beta 1) p)) +
            (ξ 1 * ξ 0 * (∫ p, S.frameDirDeriv P .yAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .xAxis (S.modeGrad beta 1) p) +
             ξ 1 * ξ 1 * (∫ p, S.frameDirDeriv P .yAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .yAxis (S.modeGrad beta 1) p)) := by
        have hiXX := (S.integrable_frameDirDeriv_mul P .xAxis .xAxis hf0 hf1).const_mul (ξ 0 * ξ 0)
        have hiXY := (S.integrable_frameDirDeriv_mul P .xAxis .yAxis hf0 hf1).const_mul (ξ 0 * ξ 1)
        have hiYX := (S.integrable_frameDirDeriv_mul P .yAxis .xAxis hf0 hf1).const_mul (ξ 1 * ξ 0)
        have hiYY := (S.integrable_frameDirDeriv_mul P .yAxis .yAxis hf0 hf1).const_mul (ξ 1 * ξ 1)
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral3_add_fn hiXX hiXY, ← integral3_add_fn hiYX hiYY,
          ← integral3_add_fn (integrable3_add_fn hiXX hiXY) (integrable3_add_fn hiYX hiYY)]
        refine integral_nonneg (fun p => ?_)
        dsimp only
        have hβ : (0 : ℝ) ≤ (beta : ℝ) := by
          have : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
          linarith
        have hw_nn : 0 ≤ S.c1Scale beta * (beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (S.c1Scale_pos hbeta).le hβ) (Real.rpow_nonneg (S.u1_nonneg p) _)
        have hfac :
            (ξ 0 * ξ 0 * (S.frameDirDeriv P .xAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .xAxis (S.modeGrad beta 1) p) +
              ξ 0 * ξ 1 * (S.frameDirDeriv P .xAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .yAxis (S.modeGrad beta 1) p)) +
            (ξ 1 * ξ 0 * (S.frameDirDeriv P .yAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .xAxis (S.modeGrad beta 1) p) +
              ξ 1 * ξ 1 * (S.frameDirDeriv P .yAxis (S.modeGrad beta 0) p *
                S.frameDirDeriv P .yAxis (S.modeGrad beta 1) p)) =
            (S.c1Scale beta * (beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1)) *
              (ξ 0 * S.frameDirDeriv P .xAxis S.du1 p +
                ξ 1 * S.frameDirDeriv P .yAxis S.du1 p) ^ 2 := by
          simp only [modeGrad_zero, modeGrad_one, frameDirDeriv, euclidDot3, smul3]
          ring
        rw [hfac]
        exact mul_nonneg hw_nn (sq_nonneg _)
      linarith [hquad F.pair1, hquad F.pair2]

/-! ### Single-pair coordinate-trial energy formula on `Space3` -/

theorem coord_mode_energy_eq {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D)
    (i j : ModeIdx) (a : FrameAxis) :
    let dφ := fun (k : ModeIdx) (p : Space3) =>
      add3 (smul3 (S.modeFun beta k p) (S.scaledAxisVec P a))
        (smul3 (S.frameCoord P a p) (S.modeGrad beta k p))
    (1 / S.lam1) * ∫ p : Space3, euclidDot3 (dφ i p) (dφ j p) =
      (traceFactor beta i j : ℝ) *
        (S.pairMoments beta P (idxX2 i j a a) +
          (2 / ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) *
            (massForm (F := ℝ) i j).eval (S.pairMoments beta P)) := by
  intro dφ
  have hfi := S.memH1_mode hbeta i
  have hfj := S.memH1_mode hbeta j
  have hφi := S.memH1_frameCoord_mul P a hfi
  have hφj := S.memH1_frameCoord_mul P a hfj
  let σ : ℝ := Real.sqrt S.lam1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  have hσ2 : σ ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  have hvec_unit : euclidDot3 (P.vec a) (P.vec a) = 1 := by simpa using P.vec_dot a a
  have hunit' : (P.vec a).1 ^ 2 + (P.vec a).2.1 ^ 2 + (P.vec a).2.2 ^ 2 = 1 := by
    unfold euclidDot3 at hvec_unit
    linarith [show (P.vec a).1 ^ 2 + (P.vec a).2.1 ^ 2 + (P.vec a).2.2 ^ 2 =
      (P.vec a).1 * (P.vec a).1 + (P.vec a).2.1 * (P.vec a).2.1 + (P.vec a).2.2 * (P.vec a).2.2 by ring]
  have hpt (p : Space3) :
      (1 / S.lam1) * euclidDot3 (dφ i p) (dφ j p) =
        ((S.modeFun beta i p * S.modeFun beta j p +
            (S.frameCoord P a p * S.modeFun beta i p) * S.frameDirDeriv P a (S.modeGrad beta j) p) +
          (S.frameCoord P a p * S.modeFun beta j p) * S.frameDirDeriv P a (S.modeGrad beta i) p) +
        (1 / S.lam1) * ((S.frameCoord P a p * S.frameCoord P a p) *
          euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p)) := by
    dsimp only [dφ]
    unfold frameDirDeriv scaledAxisVec
    have hσ_eq : Real.sqrt S.lam1 = σ := rfl
    rw [hσ_eq, ← hσ2]
    dsimp only [euclidDot3, add3, smul3]
    have hnum :
        ((S.modeFun beta i p * (σ * (P.vec a).1) + S.frameCoord P a p * (S.modeGrad beta i p).1) *
            (S.modeFun beta j p * (σ * (P.vec a).1) + S.frameCoord P a p * (S.modeGrad beta j p).1) +
         (S.modeFun beta i p * (σ * (P.vec a).2.1) + S.frameCoord P a p * (S.modeGrad beta i p).2.1) *
            (S.modeFun beta j p * (σ * (P.vec a).2.1) + S.frameCoord P a p * (S.modeGrad beta j p).2.1) +
         (S.modeFun beta i p * (σ * (P.vec a).2.2) + S.frameCoord P a p * (S.modeGrad beta i p).2.2) *
            (S.modeFun beta j p * (σ * (P.vec a).2.2) + S.frameCoord P a p * (S.modeGrad beta j p).2.2)) =
        σ ^ 2 * S.modeFun beta i p * S.modeFun beta j p +
          σ * (S.frameCoord P a p * S.modeFun beta i p *
              ((P.vec a).1 * (S.modeGrad beta j p).1 + (P.vec a).2.1 * (S.modeGrad beta j p).2.1 +
               (P.vec a).2.2 * (S.modeGrad beta j p).2.2) +
            S.frameCoord P a p * S.modeFun beta j p *
              ((P.vec a).1 * (S.modeGrad beta i p).1 + (P.vec a).2.1 * (S.modeGrad beta i p).2.1 +
               (P.vec a).2.2 * (S.modeGrad beta i p).2.2)) +
          S.frameCoord P a p * S.frameCoord P a p *
            ((S.modeGrad beta i p).1 * (S.modeGrad beta j p).1 +
             (S.modeGrad beta i p).2.1 * (S.modeGrad beta j p).2.1 +
             (S.modeGrad beta i p).2.2 * (S.modeGrad beta j p).2.2) := by
      calc
        _ = σ ^ 2 * ((P.vec a).1 ^ 2 + (P.vec a).2.1 ^ 2 + (P.vec a).2.2 ^ 2) *
              S.modeFun beta i p * S.modeFun beta j p +
            σ * (S.frameCoord P a p * S.modeFun beta i p *
                ((P.vec a).1 * (S.modeGrad beta j p).1 + (P.vec a).2.1 * (S.modeGrad beta j p).2.1 +
                 (P.vec a).2.2 * (S.modeGrad beta j p).2.2) +
              S.frameCoord P a p * S.modeFun beta j p *
                ((P.vec a).1 * (S.modeGrad beta i p).1 + (P.vec a).2.1 * (S.modeGrad beta i p).2.1 +
                 (P.vec a).2.2 * (S.modeGrad beta i p).2.2)) +
            S.frameCoord P a p * S.frameCoord P a p *
              ((S.modeGrad beta i p).1 * (S.modeGrad beta j p).1 +
               (S.modeGrad beta i p).2.1 * (S.modeGrad beta j p).2.1 +
               (S.modeGrad beta i p).2.2 * (S.modeGrad beta j p).2.2) := by ring
        _ = _ := by rw [hunit']; ring
    rw [hnum]
    field_simp [hσ_pos.ne']
    ring
  have hi_tot := (hφi.integrable_grad_dot hφj).const_mul (1 / S.lam1)
  have hi1 : Integrable (fun p => S.modeFun beta i p * S.modeFun beta j p) := hfi.integrable_mul hfj
  have hi2 : Integrable (fun p => (S.frameCoord P a p * S.modeFun beta i p) *
      S.frameDirDeriv P a (S.modeGrad beta j) p) := by
    have h := (hφi.integrable_mul_dirDeriv hfj (P.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have hi3 : Integrable (fun p => (S.frameCoord P a p * S.modeFun beta j p) *
      S.frameDirDeriv P a (S.modeGrad beta i) p) := by
    have h := (hφj.integrable_mul_dirDeriv hfi (P.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have hi123 := integrable3_add_fn (integrable3_add_fn hi1 hi2) hi3
  have hi4 : Integrable (fun p => (1 / S.lam1) * ((S.frameCoord P a p * S.frameCoord P a p) *
      euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p))) := by
    have hsub := integrable3_sub_fn hi_tot hi123
    refine hsub.congr (ae_of_all _ (fun p => ?_))
    dsimp only; linarith [hpt p]
  rw [← integral_const_mul]
  simp_rw [hpt]
  rw [integral3_add_fn hi123 hi4, integral3_add_fn (integrable3_add_fn hi1 hi2) hi3,
    integral3_add_fn hi1 hi2, integral_const_mul,
    (S.mode_product_ibp hbeta P i j a a).2,
    (S.mode_product_ibp hbeta P j i a a).2,
    (S.mode_grad_integrals hbeta P i j a a).2,
    S.pairMoments_idxX2 beta P i j a a,
    S.massForm_eval_pairMoments hbeta P i j]
  simp only [↓reduceIte]
  have hcomm_ji :
      (∫ p : Space3, S.modeFun beta j p * S.modeFun beta i p) =
        ∫ p : Space3, S.modeFun beta i p * S.modeFun beta j p := by
    congr 1; ext p; ring
  rw [hcomm_ji]
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  have hs_pos : 0 < (modeExp beta i : ℝ) + (modeExp beta j : ℝ) := by
    induction i using modeIdx_cases <;> induction j using modeIdx_cases <;> simp <;> linarith
  have hs_pos' : 0 < (modeExp beta j : ℝ) + (modeExp beta i : ℝ) := by linarith
  field_simp [hs_pos.ne', hs_pos'.ne']
  ring

theorem shiftedEnergyForm_eval_pairMoments {beta : ℚ} (hbeta : 1 < beta) (P : SinglePairFrame3D)
    (w : ℚ × ℚ) (a : FrameAxis) (τ : ℝ) :
    let φ0 := fun p : Space3 => S.frameCoord P a p * S.modeFun beta 0 p
    let φ1 := fun p : Space3 => S.frameCoord P a p * S.modeFun beta 1 p
    let dφ0 := fun p : Space3 =>
      add3 (smul3 (S.modeFun beta 0 p) (S.scaledAxisVec P a))
        (smul3 (S.frameCoord P a p) (S.modeGrad beta 0 p))
    let dφ1 := fun p : Space3 =>
      add3 (smul3 (S.modeFun beta 1 p) (S.scaledAxisVec P a))
        (smul3 (S.frameCoord P a p) (S.modeGrad beta 1 p))
    let Φ := fun p : Space3 => (w.1 : ℝ) * φ0 p + (w.2 : ℝ) * φ1 p
    let dΦ := fun p : Space3 => add3 (smul3 (w.1 : ℝ) (dφ0 p)) (smul3 (w.2 : ℝ) (dφ1 p))
    (1 / S.lam1) * (∫ p : Space3, euclidDot3 (dΦ p) (dΦ p)) - τ * (∫ p : Space3, (Φ p) ^ 2) =
      (shiftedEnergyForm (F := ℝ) beta w a τ).eval (S.pairMoments beta P) := by
  intro φ0 φ1 dφ0 dφ1 Φ dΦ
  have hφ0 : MemH1Zero3 Ω φ0 dφ0 := S.memH1_frameCoord_mul P a (S.memH1_mode hbeta 0)
  have hφ1 : MemH1Zero3 Ω φ1 dφ1 := S.memH1_frameCoord_mul P a (S.memH1_mode hbeta 1)
  have hg00 := hφ0.integrable_grad_dot hφ0
  have hg01 := hφ0.integrable_grad_dot hφ1
  have hg11 := hφ1.integrable_grad_dot hφ1
  have hm00 := hφ0.integrable_mul hφ0
  have hm01 := hφ0.integrable_mul hφ1
  have hm11 := hφ1.integrable_mul hφ1
  have hgrad_exp :
      (fun p : Space3 => euclidDot3 (dΦ p) (dΦ p)) =
        fun p =>
          (((w.1 : ℝ) ^ 2) * euclidDot3 (dφ0 p) (dφ0 p) +
            (2 * (w.1 : ℝ) * (w.2 : ℝ)) * euclidDot3 (dφ0 p) (dφ1 p)) +
          ((w.2 : ℝ) ^ 2) * euclidDot3 (dφ1 p) (dφ1 p) := by
    ext p; dsimp only [dΦ, euclidDot3, add3, smul3]; ring
  have hmass_exp :
      (fun p : Space3 => (Φ p) ^ 2) =
        fun p =>
          (((w.1 : ℝ) ^ 2) * (φ0 p * φ0 p) +
            (2 * (w.1 : ℝ) * (w.2 : ℝ)) * (φ0 p * φ1 p)) +
          ((w.2 : ℝ) ^ 2) * (φ1 p * φ1 p) := by
    ext p; dsimp only [Φ]; ring
  rw [hgrad_exp,
    integral3_add_fn (integrable3_add_fn (hg00.const_mul _) (hg01.const_mul _)) (hg11.const_mul _),
    integral3_add_fn (hg00.const_mul _) (hg01.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hmass_exp,
    integral3_add_fn (integrable3_add_fn (hm00.const_mul _) (hm01.const_mul _)) (hm11.const_mul _),
    integral3_add_fn (hm00.const_mul _) (hm01.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have he00 := S.coord_mode_energy_eq hbeta P 0 0 a
  have he01 := S.coord_mode_energy_eq hbeta P 0 1 a
  have he11 := S.coord_mode_energy_eq hbeta P 1 1 a
  dsimp only [φ0, φ1] at hm00 hm01 hm11 ⊢
  have hx00 := (S.pairMoments_idxX2 beta P 0 0 a a).symm
  have hx01 := (S.pairMoments_idxX2 beta P 0 1 a a).symm
  have hx11 := (S.pairMoments_idxX2 beta P 1 1 a a).symm
  have hmul_dist :
      (1 / S.lam1) *
        ((w.1 : ℝ) ^ 2 * (∫ p, euclidDot3 (dφ0 p) (dφ0 p)) +
          (2 * (w.1 : ℝ) * (w.2 : ℝ)) * (∫ p, euclidDot3 (dφ0 p) (dφ1 p)) +
          (w.2 : ℝ) ^ 2 * (∫ p, euclidDot3 (dφ1 p) (dφ1 p))) =
      (w.1 : ℝ) ^ 2 * ((1 / S.lam1) * ∫ p, euclidDot3 (dφ0 p) (dφ0 p)) +
        (2 * (w.1 : ℝ) * (w.2 : ℝ)) * ((1 / S.lam1) * ∫ p, euclidDot3 (dφ0 p) (dφ1 p)) +
        (w.2 : ℝ) ^ 2 * ((1 / S.lam1) * ∫ p, euclidDot3 (dφ1 p) (dφ1 p)) := by ring
  rw [hmul_dist, he00, he01, he11, hx00, hx01, hx11]
  unfold shiftedEnergyForm
  rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
      show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar]
  push_cast
  ring

/-! ### Transverse 3D frame & sign selection and validity of `SatisfiesTransverseSystem3D` -/

private def rawCoordMomentVec3 (S : DirichletFirst3Spectrum3D Ω) (g u : Space3 → ℝ) : Space3 :=
  (∫ p : Space3, (Real.sqrt S.lam1 * p.1) * (g p * u p),
   ∫ p : Space3, (Real.sqrt S.lam1 * p.2.1) * (g p * u p),
   ∫ p : Space3, (Real.sqrt S.lam1 * p.2.2) * (g p * u p))

private lemma integral_frameCoord_combo3 (P : SinglePairFrame3D) (a : FrameAxis)
    {g u : Space3 → ℝ} {dg du : Space3 → Space3}
    (hg : MemH1Zero3 Ω g dg) (hu : MemH1Zero3 Ω u du) :
    ∫ p : Space3, (S.frameCoord P a p * g p) * u p =
      euclidDot3 (P.vec a) (S.rawCoordMomentVec3 g u) -
        P.shift a * (∫ p : Space3, g p * u p) := by
  let σ : ℝ := Real.sqrt S.lam1
  have hi1 : Integrable (fun p : Space3 => (σ * p.1) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (σ, 0, 0) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot3]; ring
  have hi2 : Integrable (fun p : Space3 => (σ * p.2.1) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (0, σ, 0) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot3]; ring
  have hi3 : Integrable (fun p : Space3 => (σ * p.2.2) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (0, 0, σ) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot3]; ring
  have hi0 : Integrable (fun p : Space3 => g p * u p) := hg.integrable_mul hu
  have heq :
      (fun p : Space3 => (S.frameCoord P a p * g p) * u p) =
        fun p =>
          (((P.vec a).1 * ((σ * p.1) * (g p * u p)) +
            (P.vec a).2.1 * ((σ * p.2.1) * (g p * u p))) +
            (P.vec a).2.2 * ((σ * p.2.2) * (g p * u p))) -
          P.shift a * (g p * u p) := by
    ext p; unfold frameCoord scaledAxisVec euclidDot3 smul3; dsimp only [σ]; ring
  rw [heq,
    integral3_sub_fn
      (integrable3_add_fn (integrable3_add_fn (hi1.const_mul _) (hi2.const_mul _)) (hi3.const_mul _))
      (hi0.const_mul _),
    integral3_add_fn (integrable3_add_fn (hi1.const_mul _) (hi2.const_mul _)) (hi3.const_mul _),
    integral3_add_fn (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- Adapted transverse 3D frame selection: after possibly negating `u2`, there exists an
orthonormal transverse frame `F : TransverseFrame3D` such that **both** `(eX, eY1)` and `(eX, eY2)`
annihilate the `u1`- and `u2`-overlaps of `Y_k f_α`, `(eX, x0)` annihilates `⟨X f_γ, u1⟩`, and
`(p, m, c) ∈ [0, ∞) × [0, 1]²`. -/
theorem exists_adapted_transverse_frame_and_sign
    {beta : ℚ} (hbeta : 1 < beta)
    {alpha gamma : ℚ × ℚ}
    (ha0 : 0 < alpha.1) (ha1 : 0 ≤ alpha.2)
    (hb0 : 0 < gamma.1) (hb1 : 0 ≤ gamma.2) :
    ∃ (S' : DirichletFirst3Spectrum3D Ω) (F : TransverseFrame3D),
      S'.lam1 = S.lam1 ∧ S'.lam2 = S.lam2 ∧ S'.lam3 = S.lam3 ∧
      (let v1 := S'.pairMoments beta F.pair1
       let v2 := S'.pairMoments beta F.pair2
       let v := S'.trueMoments3D beta F
       let p := (gamma.1 : ℝ) * v (idxR 0 .xAxis) + (gamma.2 : ℝ) * v (idxR 1 .xAxis)
       let m := v idxM
       let c := v idxC
       0 ≤ p ∧ 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
       (alpha.1 : ℝ) * v1 (idxX1 0 0 .yAxis) + (alpha.2 : ℝ) * v1 (idxX1 0 1 .yAxis) = 0 ∧
       (alpha.1 : ℝ) * v2 (idxX1 0 0 .yAxis) + (alpha.2 : ℝ) * v2 (idxX1 0 1 .yAxis) = 0 ∧
       (alpha.1 : ℝ) * v1 (idxR 0 .yAxis) + (alpha.2 : ℝ) * v1 (idxR 1 .yAxis) = 0 ∧
       (alpha.1 : ℝ) * v2 (idxR 0 .yAxis) + (alpha.2 : ℝ) * v2 (idxR 1 .yAxis) = 0 ∧
       (gamma.1 : ℝ) * v1 (idxX1 0 0 .xAxis) + (gamma.2 : ℝ) * v1 (idxX1 0 1 .xAxis) = 0) := by
  let S' : DirichletFirst3Spectrum3D Ω :=
    if 0 ≤ ∫ p, S.modeFun beta 1 p * S.u2 p then S else S.negSecond
  have hlam : S'.lam1 = S.lam1 ∧ S'.lam2 = S.lam2 ∧ S'.lam3 = S.lam3 := by
    dsimp only [S']; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have hc_nn_raw : 0 ≤ ∫ p, S'.modeFun beta 1 p * S'.u2 p := by
    dsimp only [S']
    split_ifs with h
    · exact h
    · push Not at h
      have hf1_eq : S.negSecond.modeFun beta 1 = S.modeFun beta 1 := rfl
      have hu2_eq : S.negSecond.u2 = fun p => -S.u2 p := rfl
      rw [hf1_eq, hu2_eq]
      have heq : (fun p : Space3 => S.modeFun beta 1 p * (-S.u2 p)) =
          fun p => -(S.modeFun beta 1 p * S.u2 p) := by ext p; ring
      rw [heq, integral_neg]; linarith
  have hf0 := S'.memH1_mode hbeta 0
  have hf1 := S'.memH1_mode hbeta 1
  let m_val : ℝ := ∫ p, S'.modeFun beta 0 p * S'.modeFun beta 1 p
  let c_val : ℝ := ∫ p, S'.modeFun beta 1 p * S'.u2 p
  have hm_nn : 0 ≤ m_val :=
    integral_nonneg (fun p => mul_nonneg (S'.modeFun_nonneg hbeta 0 p) (S'.modeFun_nonneg hbeta 1 p))
  have hm_le : m_val ≤ 1 := by
    have hcs := sq_integral3_mul_le hf0.aestronglyMeasurable_val hf1.aestronglyMeasurable_val
      hf0.integrable_sq hf1.integrable_sq
    rw [S'.modeFun_norm_sq hbeta 0, S'.modeFun_norm_sq hbeta 1, mul_one] at hcs
    nlinarith [hm_nn, hcs]
  have hc_le : c_val ≤ 1 := by
    have hcs := sq_integral3_mul_le hf1.aestronglyMeasurable_val S'.memH1_u2.aestronglyMeasurable_val
      hf1.integrable_sq S'.memH1_u2.integrable_sq
    rw [S'.modeFun_norm_sq hbeta 1, S'.norm_sq_u2, mul_one] at hcs
    nlinarith [hc_nn_raw, hcs]
  let fα : Space3 → ℝ := fun p => (alpha.1 : ℝ) * S'.modeFun beta 0 p + (alpha.2 : ℝ) * S'.modeFun beta 1 p
  let dfα : Space3 → Space3 := fun p =>
    add3 (smul3 (alpha.1 : ℝ) (S'.modeGrad beta 0 p)) (smul3 (alpha.2 : ℝ) (S'.modeGrad beta 1 p))
  have hfα : MemH1Zero3 Ω fα dfα := (hf0.smul (alpha.1 : ℝ)).add (hf1.smul (alpha.2 : ℝ))
  let fb : Space3 → ℝ := fun p => (gamma.1 : ℝ) * S'.modeFun beta 0 p + (gamma.2 : ℝ) * S'.modeFun beta 1 p
  let dfb : Space3 → Space3 := fun p =>
    add3 (smul3 (gamma.1 : ℝ) (S'.modeGrad beta 0 p)) (smul3 (gamma.2 : ℝ) (S'.modeGrad beta 1 p))
  have hfb : MemH1Zero3 Ω fb dfb := (hf0.smul (gamma.1 : ℝ)).add (hf1.smul (gamma.2 : ℝ))
  have ha0' : (0 : ℝ) < (alpha.1 : ℝ) := by exact_mod_cast ha0
  have ha1' : (0 : ℝ) ≤ (alpha.2 : ℝ) := by exact_mod_cast ha1
  have hb0' : (0 : ℝ) < (gamma.1 : ℝ) := by exact_mod_cast hb0
  have hb1' : (0 : ℝ) ≤ (gamma.2 : ℝ) := by exact_mod_cast hb1
  have hIα1 : ∫ p, fα p * S'.u1 p = (alpha.1 : ℝ) + (alpha.2 : ℝ) * m_val := by
    have heq : (fun p : Space3 => fα p * S'.u1 p) =
        fun p => (alpha.1 : ℝ) * (S'.u1 p) ^ 2 +
          (alpha.2 : ℝ) * (S'.modeFun beta 0 p * S'.modeFun beta 1 p) := by
      ext p; dsimp only [fα]; simp only [modeFun_zero]; ring
    rw [heq, integral3_add_fn (S'.memH1_u1.integrable_sq.const_mul _)
      ((hf0.integrable_mul hf1).const_mul _),
      integral_const_mul, integral_const_mul, S'.norm_sq_u1, mul_one]
  have hIα1_pos : 0 < ∫ p, fα p * S'.u1 p := by rw [hIα1]; nlinarith [ha0', ha1', hm_nn]
  have hIb1 : ∫ p, fb p * S'.u1 p = (gamma.1 : ℝ) + (gamma.2 : ℝ) * m_val := by
    have heq : (fun p : Space3 => fb p * S'.u1 p) =
        fun p => (gamma.1 : ℝ) * (S'.u1 p) ^ 2 +
          (gamma.2 : ℝ) * (S'.modeFun beta 0 p * S'.modeFun beta 1 p) := by
      ext p; dsimp only [fb]; simp only [modeFun_zero]; ring
    rw [heq, integral3_add_fn (S'.memH1_u1.integrable_sq.const_mul _)
      ((hf0.integrable_mul hf1).const_mul _),
      integral_const_mul, integral_const_mul, S'.norm_sq_u1, mul_one]
  have hIb1_pos : 0 < ∫ p, fb p * S'.u1 p := by rw [hIb1]; nlinarith [hb0', hb1', hm_nn]
  let Iα1 : ℝ := ∫ p, fα p * S'.u1 p
  let Iα2 : ℝ := ∫ p, fα p * S'.u2 p
  let Ib1 : ℝ := ∫ p, fb p * S'.u1 p
  let Ib2 : ℝ := ∫ p, fb p * S'.u2 p
  let Mα1 : Space3 := S'.rawCoordMomentVec3 fα S'.u1
  let Mα2 : Space3 := S'.rawCoordMomentVec3 fα S'.u2
  let Mb1 : Space3 := S'.rawCoordMomentVec3 fb S'.u1
  let Mb2 : Space3 := S'.rawCoordMomentVec3 fb S'.u2
  let ϑ : Space3 := sub3 Mα2 (smul3 (Iα2 / Iα1) Mα1)
  obtain ⟨eX0, eY1, eY2, horth0, heY1_perp, heY2_perp⟩ := exists_transverse_orthonormal_triple3 ϑ
  let y01 : ℝ := euclidDot3 eY1 Mα1 / Iα1
  let y02 : ℝ := euclidDot3 eY2 Mα1 / Iα1
  let pCand (e : Space3) : ℝ := euclidDot3 e Mb2 - (euclidDot3 e Mb1 / Ib1) * Ib2
  let eX : Space3 := if 0 ≤ pCand eX0 then eX0 else neg3 eX0
  have horth : IsOrthonormalTriple eX eY1 eY2 := by
    dsimp only [eX]; split_ifs
    · exact horth0
    · exact horth0.neg_first
  have hpCand_nn : 0 ≤ pCand eX := by
    dsimp only [eX]
    split_ifs with hp0
    · exact hp0
    · push Not at hp0
      have hneg : pCand (neg3 eX0) = -pCand eX0 := by
        dsimp only [pCand, euclidDot3, neg3]
        field_simp [hIb1_pos.ne']; ring
      linarith
  let x0 : ℝ := euclidDot3 eX Mb1 / Ib1
  let F : TransverseFrame3D := ⟨eX, eY1, eY2, horth, x0, y01, y02⟩
  refine ⟨S', F, hlam.1, hlam.2.1, hlam.2.2, ?_⟩
  have hY_eqs (P : SinglePairFrame3D)
      (hsh : P.shift .yAxis = euclidDot3 (P.vec .yAxis) Mα1 / Iα1)
      (hperp : euclidDot3 (P.vec .yAxis) ϑ = 0) :
      ((alpha.1 : ℝ) * S'.pairMoments beta P (idxX1 0 0 .yAxis) +
        (alpha.2 : ℝ) * S'.pairMoments beta P (idxX1 0 1 .yAxis) = 0) ∧
      ((alpha.1 : ℝ) * S'.pairMoments beta P (idxR 0 .yAxis) +
        (alpha.2 : ℝ) * S'.pairMoments beta P (idxR 1 .yAxis) = 0) := by
    have he1 :
        (alpha.1 : ℝ) * S'.pairMoments beta P (idxX1 0 0 .yAxis) +
          (alpha.2 : ℝ) * S'.pairMoments beta P (idxX1 0 1 .yAxis) =
          ∫ p, (S'.frameCoord P .yAxis p * fα p) * S'.u1 p := by
      rw [S'.pairMoments_idxX1 beta P 0 0 .yAxis, S'.pairMoments_idxX1 beta P 0 1 .yAxis]
      have hi00 := (S'.memH1_frameCoord_mul P .yAxis hf0).integrable_mul hf0
      have hi01 := (S'.memH1_frameCoord_mul P .yAxis hf1).integrable_mul hf0
      rw [← integral_const_mul, ← integral_const_mul]
      have h1 : (fun p : Space3 => (alpha.1 : ℝ) *
          (S'.frameCoord P .yAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 0 p))) =
          fun p => (alpha.1 : ℝ) * ((S'.frameCoord P .yAxis p * S'.modeFun beta 0 p) * S'.modeFun beta 0 p) := by
        ext p; ring
      have h2 : (fun p : Space3 => (alpha.2 : ℝ) *
          (S'.frameCoord P .yAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 1 p))) =
          fun p => (alpha.2 : ℝ) * ((S'.frameCoord P .yAxis p * S'.modeFun beta 1 p) * S'.modeFun beta 0 p) := by
        ext p; ring
      rw [h1, h2, ← integral3_add_fn (hi00.const_mul _) (hi01.const_mul _)]
      congr 1; ext p; dsimp only [fα]; simp only [modeFun_zero]; ring
    have he2 :
        (alpha.1 : ℝ) * S'.pairMoments beta P (idxR 0 .yAxis) +
          (alpha.2 : ℝ) * S'.pairMoments beta P (idxR 1 .yAxis) =
          ∫ p, (S'.frameCoord P .yAxis p * fα p) * S'.u2 p := by
      rw [S'.pairMoments_idxR beta P 0 .yAxis, S'.pairMoments_idxR beta P 1 .yAxis]
      have hi0 := (S'.memH1_frameCoord_mul P .yAxis hf0).integrable_mul S'.memH1_u2
      have hi1 := (S'.memH1_frameCoord_mul P .yAxis hf1).integrable_mul S'.memH1_u2
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral3_add_fn (hi0.const_mul _) (hi1.const_mul _)]
      congr 1; ext p; dsimp only [fα]; ring
    rw [he1, he2, S'.integral_frameCoord_combo3 P .yAxis hfα S'.memH1_u1,
      S'.integral_frameCoord_combo3 P .yAxis hfα S'.memH1_u2, hsh]
    constructor
    · change euclidDot3 (P.vec .yAxis) Mα1 - (euclidDot3 (P.vec .yAxis) Mα1 / Iα1) * Iα1 = 0
      rw [div_mul_cancel₀ _ hIα1_pos.ne', sub_self]
    · change euclidDot3 (P.vec .yAxis) Mα2 - (euclidDot3 (P.vec .yAxis) Mα1 / Iα1) * Iα2 = 0
      have hI_ne : Iα1 ≠ 0 := hIα1_pos.ne'
      have hdot :
          euclidDot3 (P.vec .yAxis) ϑ =
            euclidDot3 (P.vec .yAxis) Mα2 - (Iα2 / Iα1) * euclidDot3 (P.vec .yAxis) Mα1 := by
        dsimp only [ϑ]; unfold euclidDot3 sub3 smul3; ring
      rw [hdot] at hperp
      field_simp [hI_ne] at hperp ⊢
      linarith
  obtain ⟨he1_1, he2_1⟩ := hY_eqs F.pair1 rfl heY1_perp
  obtain ⟨he1_2, he2_2⟩ := hY_eqs F.pair2 rfl heY2_perp
  have he3_1 :
      (gamma.1 : ℝ) * S'.pairMoments beta F.pair1 (idxX1 0 0 .xAxis) +
        (gamma.2 : ℝ) * S'.pairMoments beta F.pair1 (idxX1 0 1 .xAxis) = 0 := by
    have he3 :
        (gamma.1 : ℝ) * S'.pairMoments beta F.pair1 (idxX1 0 0 .xAxis) +
          (gamma.2 : ℝ) * S'.pairMoments beta F.pair1 (idxX1 0 1 .xAxis) =
          ∫ p, (S'.frameCoord F.pair1 .xAxis p * fb p) * S'.u1 p := by
      rw [S'.pairMoments_idxX1 beta F.pair1 0 0 .xAxis, S'.pairMoments_idxX1 beta F.pair1 0 1 .xAxis]
      have hi00 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf0).integrable_mul hf0
      have hi01 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf1).integrable_mul hf0
      rw [← integral_const_mul, ← integral_const_mul]
      have h1 : (fun p : Space3 => (gamma.1 : ℝ) *
          (S'.frameCoord F.pair1 .xAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 0 p))) =
          fun p => (gamma.1 : ℝ) * ((S'.frameCoord F.pair1 .xAxis p * S'.modeFun beta 0 p) * S'.modeFun beta 0 p) := by
        ext p; ring
      have h2 : (fun p : Space3 => (gamma.2 : ℝ) *
          (S'.frameCoord F.pair1 .xAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 1 p))) =
          fun p => (gamma.2 : ℝ) * ((S'.frameCoord F.pair1 .xAxis p * S'.modeFun beta 1 p) * S'.modeFun beta 0 p) := by
        ext p; ring
      rw [h1, h2, ← integral3_add_fn (hi00.const_mul _) (hi01.const_mul _)]
      congr 1; ext p; dsimp only [fb]; simp only [modeFun_zero]; ring
    rw [he3, S'.integral_frameCoord_combo3 F.pair1 .xAxis hfb S'.memH1_u1]
    change euclidDot3 eX Mb1 - (euclidDot3 eX Mb1 / Ib1) * Ib1 = 0
    rw [div_mul_cancel₀ _ hIb1_pos.ne', sub_self]
  have hp_eq :
      (gamma.1 : ℝ) * S'.trueMoments3D beta F (idxR 0 .xAxis) +
        (gamma.2 : ℝ) * S'.trueMoments3D beta F (idxR 1 .xAxis) = pCand eX := by
    rw [S'.trueMoments3D_idxR_xAxis, S'.trueMoments3D_idxR_xAxis]
    have hi0 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf0).integrable_mul S'.memH1_u2
    have hi1 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf1).integrable_mul S'.memH1_u2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral3_add_fn (hi0.const_mul _) (hi1.const_mul _)]
    have hfb_eq :
        (∫ p : Space3,
          ((gamma.1 : ℝ) * ((S'.frameCoord F.pair1 .xAxis p * S'.modeFun beta 0 p) * S'.u2 p) +
           (gamma.2 : ℝ) * ((S'.frameCoord F.pair1 .xAxis p * S'.modeFun beta 1 p) * S'.u2 p))) =
        ∫ p : Space3, (S'.frameCoord F.pair1 .xAxis p * fb p) * S'.u2 p := by
      congr 1; ext p; dsimp only [fb]; ring
    rw [hfb_eq, S'.integral_frameCoord_combo3 F.pair1 .xAxis hfb S'.memH1_u2]
    rfl
  dsimp only
  rw [S'.trueMoments3D_idxM, S'.trueMoments3D_idxC, hp_eq]
  exact ⟨hpCand_nn, hm_nn, hm_le, hc_nn_raw, hc_le, he1_1, he1_2, he2_1, he2_2, he3_1⟩

private lemma rayleigh_lam3_normalized {φ : Space3 → ℝ} {dφ : Space3 → Space3}
    (hφ : MemH1Zero3 Ω φ dφ) {t : ℝ} (ht : t ≤ S.lam3 / S.lam1) :
    0 ≤ (1 / S.lam1) * (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) -
      t * (∫ p : Space3, (φ p) ^ 2) +
      (t - 1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
      (t - S.lam2 / S.lam1) * (∫ p : Space3, φ p * S.u2 p) ^ 2 := by
  have hτ : t * S.lam1 ≤ S.lam3 := (le_div_iff₀ S.lam1_pos).mp ht
  have hrr := S.rayleigh_lam3_general hφ hτ
  have hdiv := mul_nonneg (one_div_pos.mpr S.lam1_pos).le hrr
  have hpos := S.lam1_pos
  have heq :
      (1 / S.lam1) * ((∫ p : Space3, euclidDot3 (dφ p) (dφ p)) -
        (t * S.lam1) * (∫ p : Space3, (φ p) ^ 2) +
        (t * S.lam1 - S.lam1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
        (t * S.lam1 - S.lam2) * (∫ p : Space3, φ p * S.u2 p) ^ 2) =
      (1 / S.lam1) * (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) -
        t * (∫ p : Space3, (φ p) ^ 2) +
        (t - 1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
        (t - S.lam2 / S.lam1) * (∫ p : Space3, φ p * S.u2 p) ^ 2 := by
    field_simp [hpos.ne']
  linarith

/-- **Relaxation Validity in 3D**: whenever `S.lam2 / S.lam1 < t ≤ S.lam3 / S.lam1`, there exist
a true 29-moment vector `v : Fin 29 → ℝ` and `(p, m, c) ∈ [0, ∞) × [0, 1]²` satisfying
`SatisfiesTransverseSystem3D beta alpha gamma (S.lam2 / S.lam1) t C v` on every cell `C`
containing `(p, m, c)`. -/
theorem exists_true_moments_satisfying_transverse_system3D
    {beta : ℚ} (hbeta : 1 < beta)
    {alpha gamma : ℚ × ℚ}
    (ha0 : 0 < alpha.1) (ha1 : 0 ≤ alpha.2)
    (hb0 : 0 < gamma.1) (hb1 : 0 ≤ gamma.2)
    {t : ℝ} (hxt : S.lam2 / S.lam1 < t) (ht3 : t ≤ S.lam3 / S.lam1) :
    ∃ (v : Fin 29 → ℝ) (p m c : ℝ),
      0 ≤ p ∧ 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      ∀ C : RelaxedCell, C.Contains p m c →
        SatisfiesTransverseSystem3D beta alpha gamma (S.lam2 / S.lam1) t C v := by
  obtain ⟨S', F, hlam1, hlam2, hlam3, hframe⟩ :=
    S.exists_adapted_transverse_frame_and_sign hbeta ha0 ha1 hb0 hb1
  dsimp only at hframe
  rcases hframe with ⟨hp_nn, hm_nn, hm_le, hc_nn, hc_le, he1_1, he1_2, he2_1, he2_2, he3_1⟩
  set v1 := S'.pairMoments beta F.pair1
  set v2 := S'.pairMoments beta F.pair2
  set v := S'.trueMoments3D beta F
  set p := (gamma.1 : ℝ) * v (idxR 0 .xAxis) + (gamma.2 : ℝ) * v (idxR 1 .xAxis)
  set m := v idxM
  set c := v idxC
  set x : ℝ := S'.lam2 / S'.lam1
  have hx_eq : x = S.lam2 / S.lam1 := by dsimp only [x]; rw [hlam1, hlam2]
  have hy_eq : S'.lam3 / S'.lam1 = S.lam3 / S.lam1 := by rw [hlam1, hlam3]
  have hx_ge1 : 1 ≤ x := (one_le_div S'.lam1_pos).mpr S'.lam1_le_lam2
  have hxt' : x < t := by rwa [hx_eq]
  have ht3' : t ≤ S'.lam3 / S'.lam1 := by rwa [hy_eq]
  have ht1_pos : 0 < t - 1 := by linarith
  have htx_pos : 0 < t - x := by linarith
  refine ⟨v, p, m, c, hp_nn, hm_nn, hm_le, hc_nn, hc_le, fun C hC => ?_⟩
  rw [← hx_eq]
  rcases hC with ⟨hpLo, hpHi, hmLo, hmHi, hcLo, hcHi⟩
  have hpsd := S'.trueMoments3D_psd_blocks hbeta F
  have hf0 := S'.memH1_mode hbeta 0
  have hf1 := S'.memH1_mode hbeta 1
  -- (1) Transverse trial functions on `F.pair1` (`eY1`) and `F.pair2` (`eY2`) averaged via `sparseForm_eval_avg`
  have hineqY_pair (P : SinglePairFrame3D)
      (he1 : (alpha.1 : ℝ) * S'.pairMoments beta P (idxX1 0 0 .yAxis) +
        (alpha.2 : ℝ) * S'.pairMoments beta P (idxX1 0 1 .yAxis) = 0)
      (he2 : (alpha.1 : ℝ) * S'.pairMoments beta P (idxR 0 .yAxis) +
        (alpha.2 : ℝ) * S'.pairMoments beta P (idxR 1 .yAxis) = 0) :
      0 ≤ (shiftedEnergyForm (F := ℝ) beta alpha .yAxis t).eval (S'.pairMoments beta P) := by
    let φY0 := fun q : Space3 => S'.frameCoord P .yAxis q * S'.modeFun beta 0 q
    let φY1 := fun q : Space3 => S'.frameCoord P .yAxis q * S'.modeFun beta 1 q
    let dφY0 := fun q : Space3 =>
      add3 (smul3 (S'.modeFun beta 0 q) (S'.scaledAxisVec P .yAxis))
        (smul3 (S'.frameCoord P .yAxis q) (S'.modeGrad beta 0 q))
    let dφY1 := fun q : Space3 =>
      add3 (smul3 (S'.modeFun beta 1 q) (S'.scaledAxisVec P .yAxis))
        (smul3 (S'.frameCoord P .yAxis q) (S'.modeGrad beta 1 q))
    let ΦY := fun q : Space3 => (alpha.1 : ℝ) * φY0 q + (alpha.2 : ℝ) * φY1 q
    let dΦY := fun q : Space3 => add3 (smul3 (alpha.1 : ℝ) (dφY0 q)) (smul3 (alpha.2 : ℝ) (dφY1 q))
    have hΦY : MemH1Zero3 Ω ΦY dΦY :=
      ((S'.memH1_frameCoord_mul P .yAxis hf0).smul (alpha.1 : ℝ)).add
        ((S'.memH1_frameCoord_mul P .yAxis hf1).smul (alpha.2 : ℝ))
    have hΦY_u1 : ∫ q, ΦY q * S'.u1 q = 0 := by
      have hi0 := (S'.memH1_frameCoord_mul P .yAxis hf0).integrable_mul hf0
      have hi1 := (S'.memH1_frameCoord_mul P .yAxis hf1).integrable_mul hf0
      have heq : (fun q : Space3 => ΦY q * S'.u1 q) =
          fun q => (alpha.1 : ℝ) * (S'.frameCoord P .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) +
            (alpha.2 : ℝ) * (S'.frameCoord P .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) := by
        ext q; dsimp only [ΦY, φY0, φY1]; simp only [modeFun_zero]; ring
      have hi0' : Integrable (fun q => S'.frameCoord P .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) :=
        hi0.congr (ae_of_all _ (fun q => by dsimp only; ring))
      have hi1' : Integrable (fun q => S'.frameCoord P .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) :=
        hi1.congr (ae_of_all _ (fun q => by dsimp only; ring))
      rw [heq, integral3_add_fn (hi0'.const_mul _) (hi1'.const_mul _),
        integral_const_mul, integral_const_mul,
        ← S'.pairMoments_idxX1 beta P 0 0 .yAxis, ← S'.pairMoments_idxX1 beta P 0 1 .yAxis]
      exact he1
    have hΦY_u2 : ∫ q, ΦY q * S'.u2 q = 0 := by
      have hi0 := (S'.memH1_frameCoord_mul P .yAxis hf0).integrable_mul S'.memH1_u2
      have hi1 := (S'.memH1_frameCoord_mul P .yAxis hf1).integrable_mul S'.memH1_u2
      have heq : (fun q : Space3 => ΦY q * S'.u2 q) =
          fun q => (alpha.1 : ℝ) * (φY0 q * S'.u2 q) + (alpha.2 : ℝ) * (φY1 q * S'.u2 q) := by
        ext q; dsimp only [ΦY]; ring
      rw [heq, integral3_add_fn (hi0.const_mul _) (hi1.const_mul _),
        integral_const_mul, integral_const_mul,
        ← S'.pairMoments_idxR beta P 0 .yAxis, ← S'.pairMoments_idxR beta P 1 .yAxis]
      exact he2
    have hrr := S'.rayleigh_lam3_normalized hΦY ht3'
    rw [hΦY_u1, hΦY_u2] at hrr
    have he := S'.shiftedEnergyForm_eval_pairMoments hbeta P alpha .yAxis t
    dsimp only [ΦY, dΦY, φY0, φY1, dφY0, dφY1] at hrr he
    linarith
  have hineqY : 0 ≤ (shiftedEnergyForm (F := ℝ) beta alpha .yAxis t).eval v := by
    have havg : (shiftedEnergyForm (F := ℝ) beta alpha .yAxis t).eval v =
        (1 / 2) * ((shiftedEnergyForm (F := ℝ) beta alpha .yAxis t).eval v1 +
          (shiftedEnergyForm (F := ℝ) beta alpha .yAxis t).eval v2) :=
      sparseForm_eval_avg _ _ _
    rw [havg]
    linarith [hineqY_pair F.pair1 he1_1 he2_1, hineqY_pair F.pair2 he1_2 he2_2]
  -- (2) Longitudinal trial function `Φ_X` on `F.pair1` (note `.xAxis` moments coincide on `pair1` and `pair2`)
  let φX0 := fun q : Space3 => S'.frameCoord F.pair1 .xAxis q * S'.modeFun beta 0 q
  let φX1 := fun q : Space3 => S'.frameCoord F.pair1 .xAxis q * S'.modeFun beta 1 q
  let dφX0 := fun q : Space3 =>
    add3 (smul3 (S'.modeFun beta 0 q) (S'.scaledAxisVec F.pair1 .xAxis))
      (smul3 (S'.frameCoord F.pair1 .xAxis q) (S'.modeGrad beta 0 q))
  let dφX1 := fun q : Space3 =>
    add3 (smul3 (S'.modeFun beta 1 q) (S'.scaledAxisVec F.pair1 .xAxis))
      (smul3 (S'.frameCoord F.pair1 .xAxis q) (S'.modeGrad beta 1 q))
  let ΦX := fun q : Space3 => (gamma.1 : ℝ) * φX0 q + (gamma.2 : ℝ) * φX1 q
  let dΦX := fun q : Space3 => add3 (smul3 (gamma.1 : ℝ) (dφX0 q)) (smul3 (gamma.2 : ℝ) (dφX1 q))
  have hΦX : MemH1Zero3 Ω ΦX dΦX :=
    ((S'.memH1_frameCoord_mul F.pair1 .xAxis hf0).smul (gamma.1 : ℝ)).add
      ((S'.memH1_frameCoord_mul F.pair1 .xAxis hf1).smul (gamma.2 : ℝ))
  have hΦX_u1 : ∫ q, ΦX q * S'.u1 q = 0 := by
    have hi0 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf0).integrable_mul hf0
    have hi1 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf1).integrable_mul hf0
    have heq : (fun q : Space3 => ΦX q * S'.u1 q) =
        fun q => (gamma.1 : ℝ) * (S'.frameCoord F.pair1 .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) +
          (gamma.2 : ℝ) * (S'.frameCoord F.pair1 .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) := by
      ext q; dsimp only [ΦX, φX0, φX1]; simp only [modeFun_zero]; ring
    have hi0' : Integrable (fun q => S'.frameCoord F.pair1 .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) :=
      hi0.congr (ae_of_all _ (fun q => by dsimp only; ring))
    have hi1' : Integrable (fun q => S'.frameCoord F.pair1 .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) :=
      hi1.congr (ae_of_all _ (fun q => by dsimp only; ring))
    rw [heq, integral3_add_fn (hi0'.const_mul _) (hi1'.const_mul _),
      integral_const_mul, integral_const_mul,
      ← S'.pairMoments_idxX1 beta F.pair1 0 0 .xAxis, ← S'.pairMoments_idxX1 beta F.pair1 0 1 .xAxis]
    exact he3_1
  have hΦX_u2 : ∫ q, ΦX q * S'.u2 q = p := by
    have hi0 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf0).integrable_mul S'.memH1_u2
    have hi1 := (S'.memH1_frameCoord_mul F.pair1 .xAxis hf1).integrable_mul S'.memH1_u2
    have heq : (fun q : Space3 => ΦX q * S'.u2 q) =
        fun q => (gamma.1 : ℝ) * (φX0 q * S'.u2 q) + (gamma.2 : ℝ) * (φX1 q * S'.u2 q) := by
      ext q; dsimp only [ΦX]; ring
    rw [heq, integral3_add_fn (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul]
    dsimp only [φX0, φX1, p, v]
    rw [S'.trueMoments3D_idxR_xAxis, S'.trueMoments3D_idxR_xAxis]
  have hrrX := S'.rayleigh_lam3_normalized hΦX ht3'
  rw [hΦX_u1, hΦX_u2] at hrrX
  have hshiftX_eq (τ : ℝ) :
      (shiftedEnergyForm (F := ℝ) beta gamma .xAxis τ).eval v =
        (shiftedEnergyForm (F := ℝ) beta gamma .xAxis τ).eval v1 := by
    have havg : (shiftedEnergyForm (F := ℝ) beta gamma .xAxis τ).eval v =
        (1 / 2) * ((shiftedEnergyForm (F := ℝ) beta gamma .xAxis τ).eval v1 +
          (shiftedEnergyForm (F := ℝ) beta gamma .xAxis τ).eval v2) :=
      sparseForm_eval_avg _ _ _
    have h12 : (shiftedEnergyForm (F := ℝ) beta gamma .xAxis τ).eval v2 =
        (shiftedEnergyForm (F := ℝ) beta gamma .xAxis τ).eval v1 := by
      unfold shiftedEnergyForm
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar]
      dsimp only [v1, v2]
      rw [S'.pairMoments_idxX2 beta F.pair1 0 0 .xAxis .xAxis,
          S'.pairMoments_idxX2 beta F.pair2 0 0 .xAxis .xAxis,
          S'.pairMoments_idxX2 beta F.pair1 0 1 .xAxis .xAxis,
          S'.pairMoments_idxX2 beta F.pair2 0 1 .xAxis .xAxis,
          S'.pairMoments_idxX2 beta F.pair1 1 1 .xAxis .xAxis,
          S'.pairMoments_idxX2 beta F.pair2 1 1 .xAxis .xAxis,
          S'.massForm_eval_pairMoments hbeta F.pair1 0 0,
          S'.massForm_eval_pairMoments hbeta F.pair2 0 0,
          S'.massForm_eval_pairMoments hbeta F.pair1 0 1,
          S'.massForm_eval_pairMoments hbeta F.pair2 0 1,
          S'.massForm_eval_pairMoments hbeta F.pair1 1 1,
          S'.massForm_eval_pairMoments hbeta F.pair2 1 1]
      rfl
    rw [havg, h12]; ring
  have hineqX_bdd : ∀ ph : ℚ, p ≤ (ph : ℝ) →
      0 ≤ (SparseAffineForm.add (shiftedEnergyForm (F := ℝ) beta gamma .xAxis t)
        (SparseAffineForm.smul (t - x)
          (chordForm C.pLo ph
            (SparseAffineForm.add
              (SparseAffineForm.smul (gamma.1 : ℝ) (SparseAffineForm.ofVar (idxR ⟨0, by decide⟩ .xAxis)))
              (SparseAffineForm.smul (gamma.2 : ℝ) (SparseAffineForm.ofVar (idxR ⟨1, by decide⟩ .xAxis))))))).eval v := by
    intro ph hph
    have he := S'.shiftedEnergyForm_eval_pairMoments hbeta F.pair1 gamma .xAxis t
    have hch := chord_ge_sq3 hpLo hph
    have hmul := mul_le_mul_of_nonneg_left hch htx_pos.le
    rw [SparseAffineForm.eval_add, hshiftX_eq t]
    rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
        show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
    simp only [chordForm, SparseAffineForm.eval_add, SparseAffineForm.eval_sub, SparseAffineForm.eval_smul,
      SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
    dsimp only [ΦX, dΦX, φX0, φX1, dφX0, dφX1, x, p, v, v1] at hrrX he hmul ⊢
    linarith
  have hineqX_tail : 0 ≤ (shiftedEnergyForm (F := ℝ) beta gamma .xAxis x).eval v := by
    have hp_cs : p ^ 2 ≤ ∫ q, (ΦX q) ^ 2 := by
      have hcs := sq_integral3_mul_le hΦX.aestronglyMeasurable_val S'.memH1_u2.aestronglyMeasurable_val
        hΦX.integrable_sq S'.memH1_u2.integrable_sq
      rw [hΦX_u2, S'.norm_sq_u2, mul_one] at hcs; exact hcs
    have hmul := mul_le_mul_of_nonneg_left hp_cs htx_pos.le
    have he := S'.shiftedEnergyForm_eval_pairMoments hbeta F.pair1 gamma .xAxis x
    rw [hshiftX_eq x]
    dsimp only [ΦX, dΦX, φX0, φX1, dφX0, dφX1, x, v1] at hrrX he hmul ⊢
    linarith
  -- (3) Trial function `f_1` giving `(W)`
  have hineqW :
      0 ≤ (SparseAffineForm.add
        (SparseAffineForm.add
          (SparseAffineForm.smul (t - 1) (chordForm C.mLo C.mHi (SparseAffineForm.ofVar idxM)))
          (SparseAffineForm.smul (t - x) (chordForm C.cLo C.cHi (SparseAffineForm.ofVar idxC))))
        (SparseAffineForm.ofConst (((traceFactor beta ⟨1, by decide⟩ ⟨1, by decide⟩ : ℚ) : ℝ) - t))).eval v := by
    have hrrW := S'.rayleigh_lam3_normalized hf1 ht3'
    have he11 := (S'.mode_grad_integrals hbeta F.pair1 1 1 .xAxis .xAxis).1
    have hnorm1 : ∫ q, S'.modeFun beta 1 q * S'.modeFun beta 1 q = 1 := by
      rw [← S'.modeFun_norm_sq hbeta 1]; congr 1; ext q; ring
    rw [hnorm1, mul_one] at he11
    have hf1_u1 : ∫ q, S'.modeFun beta 1 q * S'.u1 q = m := by
      dsimp only [m, v]; rw [S'.trueMoments3D_idxM]; simp only [modeFun_zero]; congr 1; ext q; ring
    have hf1_u2 : ∫ q, S'.modeFun beta 1 q * S'.u2 q = c := by
      dsimp only [c, v]; rw [S'.trueMoments3D_idxC]
    rw [he11, S'.modeFun_norm_sq hbeta 1, hf1_u1, hf1_u2] at hrrW
    have hm_ch := mul_le_mul_of_nonneg_left (chord_ge_sq3 hmLo hmHi) ht1_pos.le
    have hc_ch := mul_le_mul_of_nonneg_left (chord_ge_sq3 hcLo hcHi) htx_pos.le
    rw [show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
    simp only [chordForm, SparseAffineForm.eval_add, SparseAffineForm.eval_sub, SparseAffineForm.eval_smul,
      SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
    dsimp only [m, c, x] at hrrW hm_ch hc_ch ⊢
    linarith
  -- (4) Assemble `SatisfiesTransverseSystem3D`
  refine ⟨hpsd.1, hpsd.2.1, hpsd.2.2, ?_, ?_⟩
  · intro l
    have hv_def : v = fun k => (1 / 2) * (v1 k + v2 k) := rfl
    fin_cases l <;>
      dsimp only [buildTransverseSystem3D, buildRelaxedSystem] <;>
      rw [hv_def, sparseForm_eval_avg] <;>
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl] <;>
      simp only [SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar]
    · dsimp only [v1, v2] at he1_1 he1_2; linarith
    · dsimp only [v1, v2] at he2_1 he2_2; linarith
    · have h12_0 : v2 (idxX1 0 0 .xAxis) = v1 (idxX1 0 0 .xAxis) := by
        dsimp only [v1, v2]; rw [S'.pairMoments_idxX1, S'.pairMoments_idxX1]; rfl
      have h12_1 : v2 (idxX1 0 1 .xAxis) = v1 (idxX1 0 1 .xAxis) := by
        dsimp only [v1, v2]; rw [S'.pairMoments_idxX1, S'.pairMoments_idxX1]; rfl
      rw [h12_0, h12_1]; linarith [he3_1]
  · intro form hmem
    dsimp only [buildTransverseSystem3D, buildRelaxedSystem] at hmem
    cases hphi : C.pHi with
    | none =>
      rw [hphi] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hineqY
      · exact hineqX_tail
      · exact hineqW
      · rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
            show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
        simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_add, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hpLo]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hmLo]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hmHi]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hcLo]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hcHi]
    | some ph =>
      rw [hphi] at hmem hpHi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hineqY
      · exact hineqX_bdd ph hpHi
      · exact hineqW
      · rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
            show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
        simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_add, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hpLo]
      · rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
            show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
        simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_add, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hpHi]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hmLo]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hmHi]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hcLo]
      · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
        linarith [hcHi]

/-- Master bridge theorem from `TransverseIntervalCertified` to a strict 3D third-to-first
Dirichlet eigenvalue ratio bound `S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1)`. -/
theorem lam3_ratio_lt_of_transverse_certified
    {I : IntervalSpec} {cps : List CellPairCert}
    (hcert : TransverseIntervalCertified I cps (S.lam2 / S.lam1)) :
    S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) := by
  rcases hcert with ⟨⟨hbeta, ha0, ha1, hb0, hb1⟩, hxt, _, _, hexcl⟩
  by_contra hge
  push Not at hge
  obtain ⟨v, p, m, c, hp, hm0, hm1, hc0, hc1, hsat⟩ :=
    S.exists_true_moments_satisfying_transverse_system3D hbeta ha0 ha1 hb0 hb1 hxt hge
  obtain ⟨C, _, hC_mem, hnot⟩ := hexcl v hp hm0 hm1 hc0 hc1
  exact hnot (hsat C hC_mem)

end DirichletFirst3Spectrum3D

end

end TruthMines.ThreeDimDirichletEigenvalueRatios

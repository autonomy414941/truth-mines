module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TruthMines.Results.DirichletEigenvalueRatioBounds.RelaxedSystem
public import TruthMines.Results.DirichletEigenvalueRatioBounds.YangInequality

/-!
# Moments of Powers of the First Eigenfunction, Frame Selection, and Relaxation Validity

This module formalizes Sections 3 and 4 of `papers/dirichlet-eigenvalue-ratio-bounds/main.tex`
(and Steps 1–5 of `experiments/dirichlet-eigenvalue-ratio-bounds/README.md`) from the concrete
weak Dirichlet spectral triple `DirichletFirst3Spectrum Ω` on a bounded open set `Ω ⊂ ℝ²`:

* Positivity of `∫ (u₁^β)²` (`u1_rpow_sq_pos`) and normalization of `f₀ = u₁`, `f₁ = u₁^β / ‖u₁^β‖`,
* Basic power and energy identities (`lem:basic` (i)–(v)),
* All 11-vector Gram matrix relations (`prop:gram` (a)–(j)),
* Positive semidefiniteness of the `11 × 11` Gram block $\mathfrak{G}$, the `3 × 3` mixed-moment
  block $\mathfrak{N}$, and the `2 × 2` gradient block $\mathfrak{D}$ (`lem:aux`),
* Shifted coordinate-trial energy formula (`lem:energy`),
* Orthonormal affine frame and eigenfunction-sign selection (`lem:frame`),
* Rayleigh–Ritz inequalities `(Y)`, `(X)`, `(W)`, `(X')` (`lem:three`), and
* **Proposition 4.4 (`exists_true_moments_satisfying_relaxed_system`)**: whenever
  `lam3 / lam1 ≥ t > x := lam2 / lam1`, there exist a true moment vector `v : Fin 29 → ℝ` and
  `(p, m, c) ∈ [0, ∞) × [0, 1]²` satisfying `SatisfiesRelaxedSystem β α b x t C v` on every cell
  `C` containing `(p, m, c)`.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

open TruthMines.Core.Verification

namespace TruthMines.DirichletEigenvalueRatioBounds

noncomputable section

/-! ### Mode-index two-case induction, finite-sum integral linearity, and power helpers -/

lemma ModeIdx.cases {P : ModeIdx → Prop} (h0 : P 0) (h1 : P 1) (i : ModeIdx) : P i := by
  fin_cases i
  · exact h0
  · exact h1

private lemma integral_fin_sum {n : ℕ} (f : Fin n → Plane → ℝ)
    (hf : ∀ i : Fin n, Integrable (f i)) :
    (∫ p : Plane, ∑ i : Fin n, f i p) = ∑ i : Fin n, ∫ p : Plane, f i p := by
  simpa using integral_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => hf i)

lemma isPSDMatrix_of_gram {n : ℕ} (V : Fin n → Plane → ℝ)
    (hVm : ∀ r, AEStronglyMeasurable (V r) volume)
    (hVi : ∀ r, Integrable (fun p => (V r p) ^ 2))
    {G : Fin n → Fin n → ℝ}
    (hG : ∀ r s : Fin n, G r s = ∫ p : Plane, V r p * V s p) :
    IsPSDMatrix n G := by
  refine ⟨fun r s => ?_, fun ξ => ?_⟩
  · rw [hG r s, hG s r]
    congr 1; ext p; ring
  · have hpair_int (r s : Fin n) : Integrable (fun p => ξ r * ξ s * (V r p * V s p)) :=
      (integrable_mul_of_integrable_sq (hVm r) (hVm s) (hVi r) (hVi s)).const_mul (ξ r * ξ s)
    have hrow_int (r : Fin n) : Integrable (fun p => ∑ s : Fin n, ξ r * ξ s * (V r p * V s p)) :=
      integrable_finsetSum _ (fun s _ => hpair_int r s)
    have hpt (p : Plane) :
        (∑ r : Fin n, ξ r * V r p) ^ 2 =
          ∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * (V r p * V s p) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      ring
    have hnn : 0 ≤ ∫ p : Plane, (∑ r : Fin n, ξ r * V r p) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    simp_rw [hpt] at hnn
    rw [integral_fin_sum _ hrow_int] at hnn
    have hrw (r : Fin n) :
        (∫ p : Plane, ∑ s : Fin n, ξ r * ξ s * (V r p * V s p)) =
          ∑ s : Fin n, ξ r * ξ s * G r s := by
      rw [integral_fin_sum _ (fun s => hpair_int r s)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [integral_const_mul, ← hG r s]
    simp_rw [hrw] at hnn
    exact hnn

private lemma mul_rpow_sub_one {u a : ℝ} (hu : 0 < u) : u * u ^ (a - 1) = u ^ a := by
  have h1 : u ^ (1 : ℝ) * u ^ (a - 1) = u ^ ((1 : ℝ) + (a - 1)) :=
    (Real.rpow_add hu 1 (a - 1)).symm
  rw [Real.rpow_one] at h1
  have ha : (1 : ℝ) + (a - 1) = a := by ring
  rwa [ha] at h1

@[simp] lemma modeExp_zero (beta : ℚ) : modeExp beta 0 = 1 := rfl
@[simp] lemma modeExp_one (beta : ℚ) : modeExp beta 1 = beta := rfl

lemma chord_ge_sq {lo hi : ℚ} {z : ℝ} (hlo : (lo : ℝ) ≤ z) (hhi : z ≤ (hi : ℝ)) :
    z ^ 2 ≤ ((lo + hi : ℚ) : ℝ) * z - ((lo * hi : ℚ) : ℝ) := by
  push_cast
  have hprod : 0 ≤ (z - (lo : ℝ)) * ((hi : ℝ) - z) :=
    mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  linarith [show ((lo : ℝ) + (hi : ℝ)) * z - (lo : ℝ) * (hi : ℝ) - z ^ 2 =
    (z - (lo : ℝ)) * ((hi : ℝ) - z) by ring]

/-! ### Orthonormal affine frame construction in $\mathbb{R}^2$ -/

/-- Given any vector `ϑ ∈ ℝ²`, there exists an orthonormal pair `(eX, eY)` with `⟨eY, ϑ⟩ = 0`. -/
lemma exists_orthonormalPair_perp (ϑ : Plane) :
    ∃ eX eY : Plane, IsOrthonormalPair eX eY ∧ euclidDot eY ϑ = 0 := by
  set r2 : ℝ := ϑ.1 ^ 2 + ϑ.2 ^ 2
  have hr2_nn : 0 ≤ r2 := by positivity
  rcases eq_or_lt_of_le hr2_nn with hr0 | hr_pos
  · have h1 : ϑ.1 = 0 := by nlinarith [sq_nonneg ϑ.1, sq_nonneg ϑ.2, hr0]
    have h2 : ϑ.2 = 0 := by nlinarith [sq_nonneg ϑ.1, sq_nonneg ϑ.2, hr0]
    refine ⟨(1, 0), (0, 1), isOrthonormalPair_std, ?_⟩
    simp [euclidDot, h1, h2]
  · set r : ℝ := Real.sqrt r2
    have hr_p : 0 < r := Real.sqrt_pos.mpr hr_pos
    have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_nn
    refine ⟨(ϑ.1 / r, ϑ.2 / r), (-ϑ.2 / r, ϑ.1 / r), ⟨?_, ?_, ?_⟩, ?_⟩
    · unfold euclidDot
      field_simp [hr_p.ne']
      linarith [hr_sq]
    · unfold euclidDot
      field_simp [hr_p.ne']
      linarith [hr_sq]
    · unfold euclidDot
      field_simp [hr_p.ne']
      ring
    · unfold euclidDot
      field_simp [hr_p.ne']
      ring

lemma IsOrthonormalPair.neg_first {eX eY : Plane} (h : IsOrthonormalPair eX eY) :
    IsOrthonormalPair (-eX.1, -eX.2) eY := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, h2, ?_⟩
  · unfold euclidDot at h1 ⊢
    linarith [show (-eX.1) * (-eX.1) + (-eX.2) * (-eX.2) = eX.1 * eX.1 + eX.2 * eX.2 by ring]
  · unfold euclidDot at h3 ⊢
    linarith [show (-eX.1) * eY.1 + (-eX.2) * eY.2 = -(eX.1 * eY.1 + eX.2 * eY.2) by ring]

/-! ### Positivity of `∫ (u₁^β)²` and normalized mode definitions -/

namespace DirichletFirst3Spectrum

variable {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)

/-- Because `∫ u₁² = 1`, `0 ≤ u₁`, and `Ω` is bounded, `∫ (u₁^β)² > 0` for every `β > 1`. -/
theorem u1_rpow_sq_pos {β : ℝ} (hβ : 1 < β) :
    0 < ∫ p : Plane, ((S.u1 p) ^ β) ^ 2 := by
  have hrpow := S.memH1_u1.rpow_of_nonneg_bdd S.u1_upper_nonneg hβ S.u1_nonneg S.u1_le_upper
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Plane) |>.mp S.isBounded_domain
  let B : Set Plane := Metric.closedBall (0 : Plane) R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B < ⊤ := (ProperSpace.isCompact_closedBall (0 : Plane) R).measure_lt_top
  let indB : Plane → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hindB_int : Integrable indB :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin.ne)).integrable_indicator hB_meas
  set V : ℝ := ∫ p : Plane, indB p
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
  have hpt (p : Plane) :
      (S.u1 p) ^ 2 ≤ ε ^ 2 * indB p + K * ((S.u1 p) ^ β) ^ 2 := by
    have hnn1 : 0 ≤ ε ^ 2 * indB p :=
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) p)
    have hnn2 : 0 ≤ K * ((S.u1 p) ^ β) ^ 2 := mul_nonneg hK_pos.le (sq_nonneg _)
    by_cases hp : p ∈ Ω
    · have hpB : p ∈ B := hR hp
      have hind1 : indB p = 1 := Set.indicator_of_mem hpB _
      by_cases hu_le : S.u1 p ≤ ε
      · have hsq : (S.u1 p) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (S.u1_nonneg p) hu_le 2
        rw [hind1, mul_one]
        linarith
      · push Not at hu_le
        have hu_pos : 0 < S.u1 p := hε_pos.trans hu_le
        have hpow_le : ε ^ (2 * β - 2) ≤ (S.u1 p) ^ (2 * β - 2) :=
          Real.rpow_le_rpow hε_pos.le hu_le.le (by linarith)
        have hK_inv : K * ε ^ (2 * β - 2) = 1 := by
          dsimp only [K]
          rw [← Real.rpow_add hε_pos]
          norm_num
        have hmul_le : 1 ≤ K * (S.u1 p) ^ (2 * β - 2) := by
          calc
            (1 : ℝ) = K * ε ^ (2 * β - 2) := hK_inv.symm
            _ ≤ K * (S.u1 p) ^ (2 * β - 2) := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
        have hprod :
            (S.u1 p) ^ 2 * (S.u1 p) ^ (2 * β - 2) = ((S.u1 p) ^ β) ^ 2 := by
          rw [← Real.rpow_natCast (S.u1 p) 2, ← Real.rpow_add hu_pos,
            ← Real.rpow_natCast ((S.u1 p) ^ β) 2, ← Real.rpow_mul hu_pos.le]
          congr 1
          push_cast
          ring
        have h2 : (S.u1 p) ^ 2 ≤ K * ((S.u1 p) ^ β) ^ 2 := by
          calc
            (S.u1 p) ^ 2 = (S.u1 p) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (S.u1 p) ^ 2 * (K * (S.u1 p) ^ (2 * β - 2)) :=
                mul_le_mul_of_nonneg_left hmul_le (sq_nonneg _)
            _ = K * ((S.u1 p) ^ 2 * (S.u1 p) ^ (2 * β - 2)) := by ring
            _ = K * ((S.u1 p) ^ β) ^ 2 := by rw [hprod]
        linarith
    · rw [(S.memH1_u1.zero_outside p hp).1, Real.zero_rpow (by linarith : β ≠ 0)]
      norm_num
      exact hnn1
  have hint_rhs := integrable_add_fn (hindB_int.const_mul (ε ^ 2)) (hrpow.integrable_sq.const_mul K)
  have hmono := integral_mono S.memH1_u1.integrable_sq hint_rhs hpt
  rw [S.norm_sq_u1, integral_add_fn (hindB_int.const_mul (ε ^ 2)) (hrpow.integrable_sq.const_mul K),
    integral_const_mul, integral_const_mul] at hmono
  have hK_int : 1 / 2 < K * ∫ p : Plane, ((S.u1 p) ^ β) ^ 2 := by linarith
  by_contra hnot
  push Not at hnot
  have : K * ∫ p : Plane, ((S.u1 p) ^ β) ^ 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_pos.le hnot
  linarith

/-! ### Moment model in a fixed orthonormal affine frame -/

/-- Orthonormal affine frame `(eX, eY, x₀, y₀)` on `ℝ²` normalized by `√lam1`. -/
structure NormalizedFrame where
  eX : Plane
  eY : Plane
  horth : IsOrthonormalPair eX eY
  x0 : ℝ
  y0 : ℝ

def NormalizedFrame.vec (F : NormalizedFrame) : FrameAxis → Plane
  | .xAxis => F.eX
  | .yAxis => F.eY

def NormalizedFrame.shift (F : NormalizedFrame) : FrameAxis → ℝ
  | .xAxis => F.x0
  | .yAxis => F.y0

lemma NormalizedFrame.vec_dot (F : NormalizedFrame) (a b : FrameAxis) :
    euclidDot (F.vec a) (F.vec b) = if a = b then 1 else 0 := by
  rcases F.horth with ⟨hXX, hYY, hXY⟩
  cases a <;> cases b
  · simpa [NormalizedFrame.vec] using hXX
  · simpa [NormalizedFrame.vec] using hXY
  · simpa [NormalizedFrame.vec, euclidDot_comm] using hXY
  · simpa [NormalizedFrame.vec] using hYY

/-- Scaled axis vector `√lam1 • e_a`. -/
def scaledAxisVec (S : DirichletFirst3Spectrum Ω) (F : NormalizedFrame) (a : FrameAxis) :
    Plane :=
  (Real.sqrt S.lam1 * (F.vec a).1, Real.sqrt S.lam1 * (F.vec a).2)

/-- Normalized affine coordinate `a(p) = √lam1 ⟨e_a, p⟩ - shift_a`. -/
def frameCoord (S : DirichletFirst3Spectrum Ω) (F : NormalizedFrame) (a : FrameAxis)
    (p : Plane) : ℝ :=
  euclidDot (S.scaledAxisVec F a) p - F.shift a

/-- Normalized directional derivative `∂̃_a g = (1 / √lam1) ⟨e_a, dg⟩`. -/
def frameDirDeriv (S : DirichletFirst3Spectrum Ω) (F : NormalizedFrame) (a : FrameAxis)
    (dg : Plane → Plane) (p : Plane) : ℝ :=
  (1 / Real.sqrt S.lam1) * euclidDot (F.vec a) (dg p)

lemma continuous_frameCoord (F : NormalizedFrame) (a : FrameAxis) :
    Continuous (S.frameCoord F a) := by
  unfold frameCoord scaledAxisVec euclidDot
  exact ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).sub continuous_const

lemma memH1_frameCoord_mul (F : NormalizedFrame) (a : FrameAxis)
    {u : Plane → ℝ} {du : Plane → Plane} (hu : MemH1Zero Ω u du) :
    MemH1Zero Ω (fun p => S.frameCoord F a p * u p)
      (fun p => ((S.scaledAxisVec F a).1 * u p + S.frameCoord F a p * (du p).1,
        (S.scaledAxisVec F a).2 * u p + S.frameCoord F a p * (du p).2)) :=
  hu.affine_mul S.isBounded_domain (S.scaledAxisVec F a) (F.shift a)

lemma aestronglyMeasurable_frameDirDeriv (F : NormalizedFrame) (a : FrameAxis)
    {u : Plane → ℝ} {du : Plane → Plane} (hu : MemH1Zero Ω u du) :
    AEStronglyMeasurable (S.frameDirDeriv F a du) volume := by
  unfold frameDirDeriv euclidDot
  exact ((hu.aestronglyMeasurable_grad_fst.const_mul (F.vec a).1).add
    (hu.aestronglyMeasurable_grad_snd.const_mul (F.vec a).2)).const_mul (1 / Real.sqrt S.lam1)

lemma integrable_frameDirDeriv_sq (F : NormalizedFrame) (a : FrameAxis)
    {u : Plane → ℝ} {du : Plane → Plane} (hu : MemH1Zero Ω u du) :
    Integrable (fun p => (S.frameDirDeriv F a du p) ^ 2) := by
  have h1 := (hu.integrable_dirDeriv_sq (F.vec a)).const_mul ((1 / Real.sqrt S.lam1) ^ 2)
  refine h1.congr (ae_of_all _ (fun p => ?_))
  dsimp only
  unfold frameDirDeriv
  ring

lemma integrable_frameDirDeriv_mul (F : NormalizedFrame) (a b : FrameAxis)
    {u1 u2 : Plane → ℝ} {du1 du2 : Plane → Plane}
    (hu1 : MemH1Zero Ω u1 du1) (hu2 : MemH1Zero Ω u2 du2) :
    Integrable (fun p => S.frameDirDeriv F a du1 p * S.frameDirDeriv F b du2 p) :=
  integrable_mul_of_integrable_sq
    (S.aestronglyMeasurable_frameDirDeriv F a hu1)
    (S.aestronglyMeasurable_frameDirDeriv F b hu2)
    (S.integrable_frameDirDeriv_sq F a hu1)
    (S.integrable_frameDirDeriv_sq F b hu2)

lemma frameDirDeriv_parseval (F : NormalizedFrame) (dg1 dg2 : Plane → Plane) (p : Plane) :
    S.frameDirDeriv F .xAxis dg1 p * S.frameDirDeriv F .xAxis dg2 p +
      S.frameDirDeriv F .yAxis dg1 p * S.frameDirDeriv F .yAxis dg2 p =
      (1 / S.lam1) * euclidDot (dg1 p) (dg2 p) := by
  unfold frameDirDeriv
  have hσ2 : (Real.sqrt S.lam1) ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  have hp := F.horth.parseval (dg1 p) (dg2 p)
  calc
    (1 / Real.sqrt S.lam1 * euclidDot (F.vec .xAxis) (dg1 p)) *
        (1 / Real.sqrt S.lam1 * euclidDot (F.vec .xAxis) (dg2 p)) +
      (1 / Real.sqrt S.lam1 * euclidDot (F.vec .yAxis) (dg1 p)) *
        (1 / Real.sqrt S.lam1 * euclidDot (F.vec .yAxis) (dg2 p))
      = (1 / (Real.sqrt S.lam1) ^ 2) *
          (euclidDot F.eX (dg1 p) * euclidDot F.eX (dg2 p) +
            euclidDot F.eY (dg1 p) * euclidDot F.eY (dg2 p)) := by
          dsimp only [NormalizedFrame.vec]; ring
    _ = (1 / S.lam1) * euclidDot (dg1 p) (dg2 p) := by rw [hσ2, hp]

lemma frame_ibp_zero (F : NormalizedFrame) {G : Plane → ℝ} {dG : Plane → Plane}
    (hG : MemW11Zero Ω G dG) (a : FrameAxis) :
    ∫ p : Plane, S.frameDirDeriv F a dG p = 0 := by
  unfold frameDirDeriv
  rw [integral_const_mul, hG.integral_dirDeriv_eq_zero (F.vec a), mul_zero]

lemma frame_ibp_coord (F : NormalizedFrame) {G : Plane → ℝ} {dG : Plane → Plane}
    (hG : MemW11Zero Ω G dG) (a b : FrameAxis) :
    Integrable (fun p => S.frameCoord F a p * S.frameDirDeriv F b dG p) ∧
      ∫ p : Plane, S.frameCoord F a p * S.frameDirDeriv F b dG p =
        -(if a = b then (1 : ℝ) else 0) * ∫ p : Plane, G p := by
  set σ : ℝ := Real.sqrt S.lam1
  have hσ : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  obtain ⟨hint, hibp⟩ :=
    hG.integral_affine_mul_dirDeriv S.isBounded_domain
      (S.scaledAxisVec F a) (F.shift a) (F.vec b)
  have heq :
      (fun p : Plane => S.frameCoord F a p * S.frameDirDeriv F b dG p) =
        fun p => (1 / σ) * ((euclidDot (S.scaledAxisVec F a) p - F.shift a) *
          euclidDot (F.vec b) (dG p)) := by
    ext p; unfold frameCoord frameDirDeriv; dsimp only [σ]; ring
  refine ⟨by rw [heq]; exact hint.const_mul (1 / σ), ?_⟩
  rw [heq, integral_const_mul, hibp]
  have hdot :
      euclidDot (S.scaledAxisVec F a) (F.vec b) =
        σ * (if a = b then (1 : ℝ) else 0) := by
    rw [← F.vec_dot a b]
    unfold scaledAxisVec euclidDot
    dsimp only [σ]
    ring
  rw [hdot]
  field_simp [hσ.ne']

/-! ### Normalized mode functions $f_0, f_1$ and the 29 true moments -/

def c1Scale (beta : ℚ) : ℝ :=
  1 / Real.sqrt (∫ p : Plane, ((S.u1 p) ^ (beta : ℝ)) ^ 2)

def modeScale (beta : ℚ) (i : ModeIdx) : ℝ :=
  if i.val = 0 then 1 else S.c1Scale beta

def modeFun (beta : ℚ) (i : ModeIdx) (p : Plane) : ℝ :=
  if i.val = 0 then S.u1 p else S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)

def modeGrad (beta : ℚ) (i : ModeIdx) (p : Plane) : Plane :=
  if i.val = 0 then S.du1 p
  else
    let c := S.c1Scale beta
    let β : ℝ := (beta : ℝ)
    (c * (β * (S.u1 p) ^ (β - 1) * (S.du1 p).1),
      c * (β * (S.u1 p) ^ (β - 1) * (S.du1 p).2))

@[simp] lemma modeScale_zero (beta : ℚ) : S.modeScale beta 0 = 1 := rfl
@[simp] lemma modeScale_one (beta : ℚ) : S.modeScale beta 1 = S.c1Scale beta := rfl
@[simp] lemma modeFun_zero (beta : ℚ) : S.modeFun beta 0 = S.u1 := rfl
@[simp] lemma modeFun_one (beta : ℚ) :
    S.modeFun beta 1 = fun p => S.c1Scale beta * (S.u1 p) ^ (beta : ℝ) := rfl
@[simp] lemma modeGrad_zero (beta : ℚ) : S.modeGrad beta 0 = S.du1 := rfl
@[simp] lemma modeGrad_one (beta : ℚ) :
    S.modeGrad beta 1 = fun p =>
      (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).1),
        S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).2)) := rfl

lemma c1Scale_pos {beta : ℚ} (hbeta : 1 < beta) : 0 < S.c1Scale beta := by
  unfold c1Scale
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (S.u1_rpow_sq_pos hβ))

lemma c1Scale_sq_mul_integral {beta : ℚ} (hbeta : 1 < beta) :
    (S.c1Scale beta) ^ 2 * (∫ p : Plane, ((S.u1 p) ^ (beta : ℝ)) ^ 2) = 1 := by
  unfold c1Scale
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  have hpos := S.u1_rpow_sq_pos hβ
  rw [one_div, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

lemma memH1_mode {beta : ℚ} (hbeta : 1 < beta) (i : ModeIdx) :
    MemH1Zero Ω (S.modeFun beta i) (S.modeGrad beta i) := by
  induction i using ModeIdx.cases
  · exact S.memH1_u1
  · have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
    exact (S.memH1_u1.rpow_of_nonneg_bdd S.u1_upper_nonneg hβ S.u1_nonneg S.u1_le_upper).smul
      (S.c1Scale beta)

lemma modeFun_nonneg {beta : ℚ} (hbeta : 1 < beta) (i : ModeIdx) (p : Plane) :
    0 ≤ S.modeFun beta i p := by
  induction i using ModeIdx.cases
  · exact S.u1_nonneg p
  · exact mul_nonneg (S.c1Scale_pos hbeta).le (Real.rpow_nonneg (S.u1_nonneg p) _)

lemma modeFun_norm_sq {beta : ℚ} (hbeta : 1 < beta) (i : ModeIdx) :
    ∫ p : Plane, (S.modeFun beta i p) ^ 2 = 1 := by
  induction i using ModeIdx.cases
  · exact S.norm_sq_u1
  · change ∫ p : Plane, (S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)) ^ 2 = 1
    have heq :
        (fun p : Plane => (S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)) ^ 2) =
          fun p => (S.c1Scale beta) ^ 2 * ((S.u1 p) ^ (beta : ℝ)) ^ 2 := by
      ext p; ring
    rw [heq, integral_const_mul, S.c1Scale_sq_mul_integral hbeta]

/-- True 29-moment vector `v : Fin 29 → ℝ` in a normalized frame `F`. -/
def trueMoments (beta : ℚ) (F : NormalizedFrame) : Fin 29 → ℝ := fun k =>
  let f0 := S.modeFun beta 0
  let f1 := S.modeFun beta 1
  let df0 := S.modeGrad beta 0
  let df1 := S.modeGrad beta 1
  let X := S.frameCoord F .xAxis
  let Y := S.frameCoord F .yAxis
  let dX := S.frameDirDeriv F .xAxis
  let dY := S.frameDirDeriv F .yAxis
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

/-! ### Basic identities (`lem:basic` (ii)–(v)) -/

lemma modeFun_mul_eq_rpow {beta : ℚ} (hbeta : 1 < beta) (i j : ModeIdx) (p : Plane) :
    S.modeFun beta i p * S.modeFun beta j p =
      S.modeScale beta i * S.modeScale beta j *
        (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ)) := by
  have hu0 : 0 ≤ S.u1 p := S.u1_nonneg p
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
      simp [← hu_eq,
        Real.zero_rpow (by linarith : (beta : ℝ) ≠ 0),
        Real.zero_rpow (by linarith : (1 : ℝ) + 1 ≠ 0),
        Real.zero_rpow (by linarith : (1 : ℝ) + (beta : ℝ) ≠ 0),
        Real.zero_rpow (by linarith : (beta : ℝ) + 1 ≠ 0),
        Real.zero_rpow (by linarith : (beta : ℝ) + (beta : ℝ) ≠ 0)]
  · induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
      simp only [modeFun_zero, modeFun_one, modeScale_zero, modeScale_one,
        modeExp_zero, modeExp_one, Rat.cast_one]
    · rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
    · rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
    · rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
    · rw [Real.rpow_add hu_pos]; ring

lemma modeDirDeriv_mul_comm_axis (beta : ℚ) (F : NormalizedFrame)
    (i j : ModeIdx) (a b : FrameAxis) (p : Plane) :
    S.frameDirDeriv F a (S.modeGrad beta i) p * S.frameDirDeriv F b (S.modeGrad beta j) p =
      S.frameDirDeriv F b (S.modeGrad beta i) p * S.frameDirDeriv F a (S.modeGrad beta j) p := by
  induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
    simp only [frameDirDeriv, modeGrad_zero, modeGrad_one, euclidDot] <;> ring

lemma modeGrad_dot_eq_rpow {beta : ℚ} (hbeta : 1 < beta) (i j : ModeIdx) (p : Plane) :
    euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p) =
      (modeExp beta i : ℝ) * (modeExp beta j : ℝ) * S.modeScale beta i * S.modeScale beta j *
        (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 2) *
          euclidDot (S.du1 p) (S.du1 p) := by
  have hu0 : 0 ≤ S.u1 p := S.u1_nonneg p
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · induction i using ModeIdx.cases <;> induction j using ModeIdx.cases
    · have h0 : (1 : ℝ) + 1 - 2 = 0 := by ring
      simp [h0]
    · have h1 : (1 : ℝ) + (beta : ℝ) - 2 = (beta : ℝ) - 1 := by ring
      simp [← hu_eq, h1, Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0), euclidDot]
    · have h1 : (beta : ℝ) + 1 - 2 = (beta : ℝ) - 1 := by ring
      simp [← hu_eq, h1, Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0), euclidDot]
    · simp [← hu_eq,
        Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0),
        Real.zero_rpow (by linarith : (beta : ℝ) + (beta : ℝ) - 2 ≠ 0), euclidDot]
  · induction i using ModeIdx.cases <;> induction j using ModeIdx.cases
    · have h0 : (1 : ℝ) + 1 - 2 = 0 := by ring
      simp [h0]
    · have h1 : (1 : ℝ) + (beta : ℝ) - 2 = (beta : ℝ) - 1 := by ring
      simp only [modeGrad_zero, modeGrad_one, modeScale_zero, modeScale_one, modeExp_zero,
        modeExp_one, Rat.cast_one, h1, euclidDot]
      ring
    · have h1 : (beta : ℝ) + 1 - 2 = (beta : ℝ) - 1 := by ring
      simp only [modeGrad_zero, modeGrad_one, modeScale_zero, modeScale_one, modeExp_zero,
        modeExp_one, Rat.cast_one, h1, euclidDot]
      ring
    · have h1 : (beta : ℝ) + (beta : ℝ) - 2 = ((beta : ℝ) - 1) + ((beta : ℝ) - 1) := by ring
      simp only [modeGrad_one, modeScale_one, modeExp_one, h1, Real.rpow_add hu_pos, euclidDot]
      ring

/-- Unified construction of `(u₁^{s - 1}, (s - 1) u₁^{s - 2} ∇u₁) ∈ H^1_0(Ω)` for `s = β_i + β_j`. -/
private lemma exists_u1_rpow_sub_one_memH1 {beta : ℚ} (hbeta : 1 < beta) (i j : ModeIdx) :
    ∃ (ws : Plane → ℝ) (dws : Plane → Plane),
      MemH1Zero Ω ws dws ∧
      (∀ p, ws p = (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 1)) ∧
      (∀ p, dws p =
        (((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 1) *
            (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 2) * (S.du1 p).1,
          ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 1) *
            (S.u1 p) ^ ((modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 2) * (S.du1 p).2)) ∧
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
      simp
    · have hs : (modeExp beta 0 : ℝ) + (modeExp beta 0 : ℝ) = ((2 : ℕ) : ℝ) := by simp; norm_num
      rw [hs, Real.rpow_natCast]
      ring
  · let s : ℝ := (modeExp beta i : ℝ) + (modeExp beta j : ℝ)
    have hs_gt : 2 < s := by
      induction i using ModeIdx.cases <;> induction j using ModeIdx.cases
      · exact False.elim (h00 ⟨rfl, rfl⟩)
      · dsimp only [s]; simp; linarith
      · dsimp only [s]; simp; linarith
      · dsimp only [s]; simp; linarith
    have hs1 : 1 < s - 1 := by linarith
    have hr := S.memH1_u1.rpow_of_nonneg_bdd S.u1_upper_nonneg hs1 S.u1_nonneg S.u1_le_upper
    refine ⟨fun p => (S.u1 p) ^ (s - 1),
      fun p => ((s - 1) * (S.u1 p) ^ (s - 1 - 1) * (S.du1 p).1,
        (s - 1) * (S.u1 p) ^ (s - 1 - 1) * (S.du1 p).2),
      hr, fun _ => rfl, fun p => ?_, fun p => ?_⟩
    · have hsub : s - 1 - 1 = s - 2 := by ring
      rw [hsub]
    · rcases eq_or_lt_of_le (S.u1_nonneg p) with hu0 | hup
      · rw [← hu0, zero_mul, Real.zero_rpow (by linarith : s ≠ 0)]
      · exact mul_rpow_sub_one hup

/-- Lemma 3.1(ii) + `eq:ibp`: `∫ f_i ∂̃_b f_j = 0` and
`∫ (a f_i) (∂̃_b f_j) = -(β_j / (β_i + β_j)) δ_{ab} ∫ f_i f_j`. -/
theorem mode_product_ibp {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (i j : ModeIdx) (a b : FrameAxis) :
    (∫ p : Plane, S.modeFun beta i p * S.frameDirDeriv F b (S.modeGrad beta j) p = 0) ∧
    (∫ p : Plane, (S.frameCoord F a p * S.modeFun beta i p) *
        S.frameDirDeriv F b (S.modeGrad beta j) p =
      -((modeExp beta j : ℝ) / ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) *
        (if a = b then (1 : ℝ) else 0) *
        (∫ p : Plane, S.modeFun beta i p * S.modeFun beta j p)) := by
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  have hfi := S.memH1_mode hbeta i
  have hfj := S.memH1_mode hbeta j
  have hw := hfi.mul_memW11Zero hfj
  let βi : ℝ := (modeExp beta i : ℝ)
  let βj : ℝ := (modeExp beta j : ℝ)
  have hβi_pos : 0 < βi := by induction i using ModeIdx.cases <;> (dsimp only [βi]; simp; try linarith)
  have hβj_pos : 0 < βj := by induction j using ModeIdx.cases <;> (dsimp only [βj]; simp; try linarith)
  have hs_pos : 0 < βi + βj := by linarith
  have hprop (p : Plane) :
      S.modeFun beta i p * S.frameDirDeriv F b (S.modeGrad beta j) p =
        (βj / (βi + βj)) *
          S.frameDirDeriv F b
            (fun q => (S.modeFun beta i q * (S.modeGrad beta j q).1 +
              S.modeFun beta j q * (S.modeGrad beta i q).1,
              S.modeFun beta i q * (S.modeGrad beta j q).2 +
              S.modeFun beta j q * (S.modeGrad beta i q).2)) p := by
    have hcross :
        βi * S.modeFun beta i p * S.frameDirDeriv F b (S.modeGrad beta j) p =
          βj * S.modeFun beta j p * S.frameDirDeriv F b (S.modeGrad beta i) p := by
      rcases eq_or_lt_of_le (S.u1_nonneg p) with hu0 | hup
      · induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
          dsimp only [βi, βj] <;>
          simp [frameDirDeriv, ← hu0,
            Real.zero_rpow (by linarith : (beta : ℝ) ≠ 0),
            Real.zero_rpow (by linarith : (beta : ℝ) - 1 ≠ 0)]
      · have hrp : S.u1 p * (S.u1 p) ^ ((beta : ℝ) - 1) = (S.u1 p) ^ (beta : ℝ) :=
          mul_rpow_sub_one hup
        induction i using ModeIdx.cases <;> induction j using ModeIdx.cases
        · rfl
        · dsimp only [βi, βj]
          simp only [modeExp_zero, modeExp_one, modeFun_zero, modeFun_one, modeGrad_zero,
            modeGrad_one, frameDirDeriv, Rat.cast_one, euclidDot]
          calc
            1 * S.u1 p * (1 / Real.sqrt S.lam1 *
                ((F.vec b).1 * (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).1)) +
                  (F.vec b).2 * (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).2))))
              = (beta : ℝ) * S.c1Scale beta * (S.u1 p * (S.u1 p) ^ ((beta : ℝ) - 1)) *
                  (1 / Real.sqrt S.lam1 * ((F.vec b).1 * (S.du1 p).1 + (F.vec b).2 * (S.du1 p).2)) := by ring
            _ = (beta : ℝ) * (S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)) *
                  (1 / Real.sqrt S.lam1 * ((F.vec b).1 * (S.du1 p).1 + (F.vec b).2 * (S.du1 p).2)) := by
                  rw [hrp]; ring
        · dsimp only [βi, βj]
          simp only [modeExp_zero, modeExp_one, modeFun_zero, modeFun_one, modeGrad_zero,
            modeGrad_one, frameDirDeriv, Rat.cast_one, euclidDot]
          calc
            (beta : ℝ) * (S.c1Scale beta * (S.u1 p) ^ (beta : ℝ)) *
                (1 / Real.sqrt S.lam1 * ((F.vec b).1 * (S.du1 p).1 + (F.vec b).2 * (S.du1 p).2))
              = (beta : ℝ) * S.c1Scale beta * (S.u1 p * (S.u1 p) ^ ((beta : ℝ) - 1)) *
                  (1 / Real.sqrt S.lam1 * ((F.vec b).1 * (S.du1 p).1 + (F.vec b).2 * (S.du1 p).2)) := by
                  rw [hrp]; ring
            _ = 1 * S.u1 p * (1 / Real.sqrt S.lam1 *
                ((F.vec b).1 * (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).1)) +
                  (F.vec b).2 * (S.c1Scale beta * ((beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) * (S.du1 p).2)))) := by
                  ring
        · rfl
    have hexpand :
        S.frameDirDeriv F b
          (fun q => (S.modeFun beta i q * (S.modeGrad beta j q).1 +
            S.modeFun beta j q * (S.modeGrad beta i q).1,
            S.modeFun beta i q * (S.modeGrad beta j q).2 +
            S.modeFun beta j q * (S.modeGrad beta i q).2)) p =
          S.modeFun beta i p * S.frameDirDeriv F b (S.modeGrad beta j) p +
            S.modeFun beta j p * S.frameDirDeriv F b (S.modeGrad beta i) p := by
      unfold frameDirDeriv euclidDot; ring
    rw [hexpand]
    field_simp [hs_pos.ne']
    linarith [hcross]
  constructor
  · simp_rw [hprop]
    rw [integral_const_mul, S.frame_ibp_zero F hw b, mul_zero]
  · have heq :
        (fun p : Plane => (S.frameCoord F a p * S.modeFun beta i p) *
          S.frameDirDeriv F b (S.modeGrad beta j) p) =
          fun p => (βj / (βi + βj)) *
            (S.frameCoord F a p *
              S.frameDirDeriv F b
                (fun q => (S.modeFun beta i q * (S.modeGrad beta j q).1 +
                  S.modeFun beta j q * (S.modeGrad beta i q).1,
                  S.modeFun beta i q * (S.modeGrad beta j q).2 +
                  S.modeFun beta j q * (S.modeGrad beta i q).2)) p) := by
      ext p
      have hp := hprop p
      calc
        (S.frameCoord F a p * S.modeFun beta i p) * S.frameDirDeriv F b (S.modeGrad beta j) p
            = S.frameCoord F a p * (S.modeFun beta i p * S.frameDirDeriv F b (S.modeGrad beta j) p) := by ring
        _ = _ := by rw [hp]; ring
    rw [heq, integral_const_mul, (S.frame_ibp_coord F hw a b).2]
    dsimp only [βi, βj]
    ring

/-- Lemma 3.1(v) (`lem:basic`(v)): unweighted and quadratic-coordinate weighted gradient integrals. -/
theorem mode_grad_integrals {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (i j : ModeIdx) (a b : FrameAxis) :
    ((1 / S.lam1) * ∫ p : Plane, euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p) =
      (traceFactor beta i j : ℝ) * ∫ p : Plane, S.modeFun beta i p * S.modeFun beta j p) ∧
    ((1 / S.lam1) * ∫ p : Plane,
        (S.frameCoord F a p * S.frameCoord F b p) *
          euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p) =
      (traceFactor beta i j : ℝ) *
        ((∫ p : Plane, (S.frameCoord F a p * S.frameCoord F b p) *
          (S.modeFun beta i p * S.modeFun beta j p)) +
          (if a = b then
            (2 / ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) *
              (∫ p : Plane, S.modeFun beta i p * S.modeFun beta j p)
           else 0))) := by
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  let βi : ℝ := (modeExp beta i : ℝ)
  let βj : ℝ := (modeExp beta j : ℝ)
  let s : ℝ := βi + βj
  have hs_ge2 : 2 ≤ s := by
    induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
      dsimp only [s, βi, βj] <;> simp <;> linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hs_pos : 0 < s := by linarith
  have hs1_ne : (modeExp beta i : ℝ) + (modeExp beta j : ℝ) - 1 ≠ 0 := hs1_pos.ne'
  have hs_ne : (modeExp beta i : ℝ) + (modeExp beta j : ℝ) ≠ 0 := hs_pos.ne'
  obtain ⟨ws, dws, hws, hws_val, hdws_val, hu_ws⟩ := S.exists_u1_rpow_sub_one_memH1 hbeta i j
  have hkappa : (traceFactor beta i j : ℝ) = βi * βj / (s - 1) := by
    unfold traceFactor
    push_cast
    rfl
  have hpart1 :
      (1 / S.lam1) * ∫ p : Plane, euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p) =
        (traceFactor beta i j : ℝ) * ∫ p : Plane, S.modeFun beta i p * S.modeFun beta j p := by
    have hw1 := S.weak_eigen_u1 ws dws hws
    have hlhs :
        (fun p : Plane => euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p)) =
          fun p => (βi * βj * S.modeScale beta i * S.modeScale beta j / (s - 1)) *
            euclidDot (S.du1 p) (dws p) := by
      ext p
      rw [S.modeGrad_dot_eq_rpow hbeta i j p, hdws_val p]
      dsimp only [s, βi, βj, euclidDot]
      field_simp [hs1_ne]
    have hrhs :
        (fun p : Plane => S.modeFun beta i p * S.modeFun beta j p) =
          fun p => (S.modeScale beta i * S.modeScale beta j) * (S.u1 p * ws p) := by
      ext p
      rw [S.modeFun_mul_eq_rpow hbeta i j p, ← hu_ws p]
    rw [hlhs, integral_const_mul, hw1, hrhs, integral_const_mul, hkappa]
    have h1_pos := S.lam1_pos
    field_simp [h1_pos.ne', hs1_pos.ne']
  refine ⟨hpart1, ?_⟩
  let σ : ℝ := Real.sqrt S.lam1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  have hσ2 : σ ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  let wb : Plane := S.scaledAxisVec F b
  let wa : Plane := S.scaledAxisVec F a
  have hb_ws := hws.affine_mul S.isBounded_domain wb (F.shift b)
  have hab_ws := hb_ws.affine_mul S.isBounded_domain wa (F.shift a)
  have hw_ab := S.weak_eigen_u1 _ _ hab_ws
  have hFs : MemW11Zero Ω (fun p => S.u1 p * ws p)
      (fun p => (S.u1 p * (dws p).1 + ws p * (S.du1 p).1,
        S.u1 p * (dws p).2 + ws p * (S.du1 p).2)) :=
    S.memH1_u1.mul_memW11Zero hws
  have hdFs_eq (p : Plane) :
      (S.u1 p * (dws p).1 + ws p * (S.du1 p).1, S.u1 p * (dws p).2 + ws p * (S.du1 p).2) =
        (s * ws p * (S.du1 p).1, s * ws p * (S.du1 p).2) := by
    rw [hdws_val p, hws_val p]
    change (S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2) * (S.du1 p).1) + (S.u1 p) ^ (s - 1) * (S.du1 p).1,
      S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2) * (S.du1 p).2) + (S.u1 p) ^ (s - 1) * (S.du1 p).2) =
      (s * (S.u1 p) ^ (s - 1) * (S.du1 p).1, s * (S.u1 p) ^ (s - 1) * (S.du1 p).2)
    rcases eq_or_lt_of_le (S.u1_nonneg p) with hu0 | hup
    · rw [← hu0, Real.zero_rpow hs1_pos.ne']
      ext <;> dsimp only <;> ring
    · have h1 : S.u1 p * (S.u1 p) ^ (s - 2) = (S.u1 p) ^ (s - 1) := by
        have hsub : (s - 1) - 1 = s - 2 := by ring
        rw [← hsub]
        exact mul_rpow_sub_one hup
      have hrp : S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2)) = (s - 1) * (S.u1 p) ^ (s - 1) := by
        calc
          S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2)) = (s - 1) * (S.u1 p * (S.u1 p) ^ (s - 2)) := by ring
          _ = (s - 1) * (S.u1 p) ^ (s - 1) := by rw [h1]
      ext <;> dsimp only
      · calc
          S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2) * (S.du1 p).1) + (S.u1 p) ^ (s - 1) * (S.du1 p).1
              = (S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2))) * (S.du1 p).1 + (S.u1 p) ^ (s - 1) * (S.du1 p).1 := by ring
          _ = s * (S.u1 p) ^ (s - 1) * (S.du1 p).1 := by rw [hrp]; ring
      · calc
          S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2) * (S.du1 p).2) + (S.u1 p) ^ (s - 1) * (S.du1 p).2
              = (S.u1 p * ((s - 1) * (S.u1 p) ^ (s - 2))) * (S.du1 p).2 + (S.u1 p) ^ (s - 1) * (S.du1 p).2 := by ring
          _ = s * (S.u1 p) ^ (s - 1) * (S.du1 p).2 := by rw [hrp]; ring
  obtain ⟨hint_ba, hibp_ba⟩ := S.frame_ibp_coord F hFs b a
  obtain ⟨hint_ab, hibp_ab⟩ := S.frame_ibp_coord F hFs a b
  have hpt_ba (p : Plane) :
      S.frameCoord F b p * S.frameDirDeriv F a
        (fun q => (S.u1 q * (dws q).1 + ws q * (S.du1 q).1,
          S.u1 q * (dws q).2 + ws q * (S.du1 q).2)) p =
        (s / S.lam1) * (S.frameCoord F b p * (ws p * euclidDot wa (S.du1 p))) := by
    unfold frameDirDeriv
    dsimp only
    rw [hdFs_eq p]
    dsimp only [wa, scaledAxisVec]
    have hσ_eq : Real.sqrt S.lam1 = σ := rfl
    rw [hσ_eq, ← hσ2]
    dsimp only [euclidDot]
    field_simp [hσ_pos.ne']
  have hpt_ab (p : Plane) :
      S.frameCoord F a p * S.frameDirDeriv F b
        (fun q => (S.u1 q * (dws q).1 + ws q * (S.du1 q).1,
          S.u1 q * (dws q).2 + ws q * (S.du1 q).2)) p =
        (s / S.lam1) * (S.frameCoord F a p * (ws p * euclidDot wb (S.du1 p))) := by
    unfold frameDirDeriv
    dsimp only
    rw [hdFs_eq p]
    dsimp only [wb, scaledAxisVec]
    have hσ_eq : Real.sqrt S.lam1 = σ := rfl
    rw [hσ_eq, ← hσ2]
    dsimp only [euclidDot]
    field_simp [hσ_pos.ne']
  have hibp_ba' :
      ∫ p : Plane, S.frameCoord F b p * (ws p * euclidDot wa (S.du1 p)) =
        -(S.lam1 / s) * (if a = b then (1 : ℝ) else 0) * ∫ p : Plane, (S.u1 p * ws p) := by
    have hsym_ab : (if b = a then (1 : ℝ) else 0) = (if a = b then (1 : ℝ) else 0) := by
      by_cases h : a = b <;> simp [h, eq_comm]
    simp_rw [hpt_ba] at hibp_ba
    rw [integral_const_mul, hsym_ab] at hibp_ba
    field_simp [S.lam1_pos.ne', hs_pos.ne'] at hibp_ba ⊢
    linarith
  have hibp_ab' :
      ∫ p : Plane, S.frameCoord F a p * (ws p * euclidDot wb (S.du1 p)) =
        -(S.lam1 / s) * (if a = b then (1 : ℝ) else 0) * ∫ p : Plane, (S.u1 p * ws p) := by
    simp_rw [hpt_ab] at hibp_ab
    rw [integral_const_mul] at hibp_ab
    field_simp [S.lam1_pos.ne', hs_pos.ne'] at hibp_ab ⊢
    linarith
  have hi_ba : Integrable (fun p => S.frameCoord F b p * (ws p * euclidDot wa (S.du1 p))) := by
    have h1 := hint_ba.const_mul (S.lam1 / s)
    refine h1.congr (ae_of_all _ (fun p => ?_))
    dsimp only
    rw [hpt_ba p]
    field_simp [S.lam1_pos.ne', hs_pos.ne']
  have hi_ab : Integrable (fun p => S.frameCoord F a p * (ws p * euclidDot wb (S.du1 p))) := by
    have h1 := hint_ab.const_mul (S.lam1 / s)
    refine h1.congr (ae_of_all _ (fun p => ?_))
    dsimp only
    rw [hpt_ab p]
    field_simp [S.lam1_pos.ne', hs_pos.ne']
  have hi_tot := S.memH1_u1.integrable_grad_dot hab_ws
  have htot_decomp (p : Plane) :
      euclidDot (S.du1 p)
        (wa.1 * ((euclidDot wb p - F.shift b) * ws p) +
          (euclidDot wa p - F.shift a) * (wb.1 * ws p + (euclidDot wb p - F.shift b) * (dws p).1),
          wa.2 * ((euclidDot wb p - F.shift b) * ws p) +
          (euclidDot wa p - F.shift a) * (wb.2 * ws p + (euclidDot wb p - F.shift b) * (dws p).2)) =
        (S.frameCoord F b p * (ws p * euclidDot wa (S.du1 p)) +
          S.frameCoord F a p * (ws p * euclidDot wb (S.du1 p))) +
          (S.frameCoord F a p * S.frameCoord F b p) * euclidDot (S.du1 p) (dws p) := by
    unfold frameCoord
    dsimp only [wa, wb, euclidDot]
    ring
  have hi_rem :
      Integrable (fun p => (S.frameCoord F a p * S.frameCoord F b p) * euclidDot (S.du1 p) (dws p)) := by
    have hsub := integrable_sub_fn hi_tot (integrable_add_fn hi_ba hi_ab)
    refine hsub.congr (ae_of_all _ (fun p => ?_))
    dsimp only
    linarith [htot_decomp p]
  simp_rw [htot_decomp] at hw_ab
  rw [integral_add_fn (integrable_add_fn hi_ba hi_ab) hi_rem, integral_add_fn hi_ba hi_ab,
    hibp_ba', hibp_ab'] at hw_ab
  have hrem_eq :
      ∫ p : Plane, (S.frameCoord F a p * S.frameCoord F b p) * euclidDot (S.du1 p) (dws p) =
        S.lam1 * ((∫ p : Plane, S.u1 p * ((euclidDot wa p - F.shift a) * ((euclidDot wb p - F.shift b) * ws p))) +
          (if a = b then (2 / s) * (∫ p : Plane, S.u1 p * ws p) else 0)) := by
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte] at hw_ab ⊢
      have halg :
          (-(S.lam1 / s) * 1 * ∫ p : Plane, S.u1 p * ws p) +
            (-(S.lam1 / s) * 1 * ∫ p : Plane, S.u1 p * ws p) =
            -(S.lam1 * ((2 / s) * ∫ p : Plane, S.u1 p * ws p)) := by ring
      linarith [hw_ab, halg]
    · simp only [hab, ↓reduceIte] at hw_ab ⊢
      have halg :
          (-(S.lam1 / s) * 0 * ∫ p : Plane, S.u1 p * ws p) +
            (-(S.lam1 / s) * 0 * ∫ p : Plane, S.u1 p * ws p) = 0 := by ring
      linarith [hw_ab, halg]
  have hlhs :
      (fun p : Plane =>
        (S.frameCoord F a p * S.frameCoord F b p) *
          euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p)) =
        fun p => (βi * βj * S.modeScale beta i * S.modeScale beta j / (s - 1)) *
          ((S.frameCoord F a p * S.frameCoord F b p) * euclidDot (S.du1 p) (dws p)) := by
    ext p
    rw [S.modeGrad_dot_eq_rpow hbeta i j p, hdws_val p]
    dsimp only [s, βi, βj, euclidDot]
    field_simp [hs1_ne]
  have hrhs1 :
      (fun p : Plane =>
        (S.frameCoord F a p * S.frameCoord F b p) * (S.modeFun beta i p * S.modeFun beta j p)) =
        fun p => (S.modeScale beta i * S.modeScale beta j) *
          (S.u1 p * ((euclidDot wa p - F.shift a) * ((euclidDot wb p - F.shift b) * ws p))) := by
    ext p
    rw [S.modeFun_mul_eq_rpow hbeta i j p, ← hu_ws p]
    unfold frameCoord
    dsimp only [wa, wb]
    ring
  have hrhs2 :
      (fun p : Plane => S.modeFun beta i p * S.modeFun beta j p) =
        fun p => (S.modeScale beta i * S.modeScale beta j) * (S.u1 p * ws p) := by
    ext p
    rw [S.modeFun_mul_eq_rpow hbeta i j p, ← hu_ws p]
  rw [hlhs, integral_const_mul, hrem_eq, hrhs1, integral_const_mul, hrhs2, integral_const_mul, hkappa]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
    dsimp only [s, βi, βj]
    field_simp [S.lam1_pos.ne', hs1_ne, hs_ne]
  · simp only [hab, ↓reduceIte, add_zero]
    dsimp only [s, βi, βj]
    field_simp [S.lam1_pos.ne', hs1_ne]

/-! ### Moment index evaluation, 11-vector Gram relations (`prop:gram`), and PSD blocks (`lem:aux`) -/

lemma trueMoments_idxM (beta : ℚ) (F : NormalizedFrame) :
    S.trueMoments beta F idxM = ∫ p, S.modeFun beta 0 p * S.modeFun beta 1 p := rfl

lemma trueMoments_idxC (beta : ℚ) (F : NormalizedFrame) :
    S.trueMoments beta F idxC = ∫ p, S.modeFun beta 1 p * S.u2 p := rfl

lemma trueMoments_idxH (beta : ℚ) (F : NormalizedFrame) (a : FrameAxis) :
    S.trueMoments beta F (idxH a) =
      ∫ p, S.modeFun beta 1 p * S.frameDirDeriv F a S.du2 p := by
  cases a <;> rfl

lemma trueMoments_idxR (beta : ℚ) (F : NormalizedFrame) (i : ModeIdx) (a : FrameAxis) :
    S.trueMoments beta F (idxR i a) =
      ∫ p, (S.frameCoord F a p * S.modeFun beta i p) * S.u2 p := by
  induction i using ModeIdx.cases <;> cases a <;> rfl

lemma trueMoments_idxX1 (beta : ℚ) (F : NormalizedFrame) (i j : ModeIdx) (a : FrameAxis) :
    S.trueMoments beta F (idxX1 i j a) =
      ∫ p, S.frameCoord F a p * (S.modeFun beta i p * S.modeFun beta j p) := by
  induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;> cases a <;>
    dsimp [trueMoments, idxX1, pairBlockOffset] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma trueMoments_idxX2 (beta : ℚ) (F : NormalizedFrame) (i j : ModeIdx) (a b : FrameAxis) :
    S.trueMoments beta F (idxX2 i j a b) =
      ∫ p, (S.frameCoord F a p * S.modeFun beta i p) *
        (S.frameCoord F b p * S.modeFun beta j p) := by
  induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
    cases a <;> cases b <;>
    dsimp [trueMoments, idxX2, pairBlockOffset] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma trueMoments_idxGxx (beta : ℚ) (F : NormalizedFrame) (i j : ModeIdx) :
    S.trueMoments beta F (idxGxx i j) =
      ∫ p, S.frameDirDeriv F .xAxis (S.modeGrad beta i) p *
        S.frameDirDeriv F .xAxis (S.modeGrad beta j) p := by
  induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
    dsimp [trueMoments, idxGxx, pairBlockOffset] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma trueMoments_idxGxy (beta : ℚ) (F : NormalizedFrame) (i j : ModeIdx)
    {a b : FrameAxis} (hab : a ≠ b) :
    S.trueMoments beta F (idxGxy i j) =
      ∫ p, S.frameDirDeriv F a (S.modeGrad beta i) p *
        S.frameDirDeriv F b (S.modeGrad beta j) p := by
  cases a <;> cases b
  · exact False.elim (hab rfl)
  · induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
      dsimp [trueMoments, idxGxy, pairBlockOffset] <;>
      refine congrArg (integral volume) (funext fun p => by unfold frameDirDeriv euclidDot; ring)
  · induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;>
      dsimp [trueMoments, idxGxy, pairBlockOffset] <;>
      refine congrArg (integral volume) (funext fun p => by unfold frameDirDeriv euclidDot; ring)
  · exact False.elim (hab rfl)

lemma massForm_eval_trueMoments {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (i j : ModeIdx) :
    (massForm (F := ℝ) i j).eval (S.trueMoments beta F) =
      ∫ p, S.modeFun beta i p * S.modeFun beta j p := by
  unfold massForm
  induction i using ModeIdx.cases <;> induction j using ModeIdx.cases
  · simp only [↓reduceIte, SparseAffineForm.eval_ofConst]
    rw [← S.modeFun_norm_sq hbeta 0]
    congr 1; ext p; ring
  · have h01 : (0 : ModeIdx) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, SparseAffineForm.eval_ofVar, trueMoments_idxM]
  · have h10 : (1 : ModeIdx) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, SparseAffineForm.eval_ofVar, trueMoments_idxM]
    congr 1; ext p; ring
  · simp only [↓reduceIte, SparseAffineForm.eval_ofConst]
    rw [← S.modeFun_norm_sq hbeta 1]
    congr 1; ext p; ring

lemma derivForm_eval_trueMoments {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (i j : ModeIdx) (a b : FrameAxis) :
    (derivForm (F := ℝ) beta i j a b).eval (S.trueMoments beta F) =
      ∫ p, S.frameDirDeriv F a (S.modeGrad beta i) p *
        S.frameDirDeriv F b (S.modeGrad beta j) p := by
  unfold derivForm
  dsimp only
  split_ifs with hab
  · rw [SparseAffineForm.eval_ofVar]
    exact S.trueMoments_idxGxy beta F i j hab
  ·
    push Not at hab
    subst hab
    cases a
    · rw [SparseAffineForm.eval_ofVar]
      exact S.trueMoments_idxGxx beta F i j
    · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar,
        S.massForm_eval_trueMoments hbeta F i j, S.trueMoments_idxGxx beta F i j]
      have htot := (S.mode_grad_integrals hbeta F i j .xAxis .xAxis).1
      rw [← htot]
      have hiX := S.integrable_frameDirDeriv_mul F .xAxis .xAxis
        (S.memH1_mode hbeta i) (S.memH1_mode hbeta j)
      have hiY := S.integrable_frameDirDeriv_mul F .yAxis .yAxis
        (S.memH1_mode hbeta i) (S.memH1_mode hbeta j)
      have hpar :
          (1 / S.lam1) * ∫ p, euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p) =
            (∫ p, S.frameDirDeriv F .xAxis (S.modeGrad beta i) p *
                S.frameDirDeriv F .xAxis (S.modeGrad beta j) p) +
              (∫ p, S.frameDirDeriv F .yAxis (S.modeGrad beta i) p *
                S.frameDirDeriv F .yAxis (S.modeGrad beta j) p) := by
        rw [← integral_const_mul, ← integral_add_fn hiX hiY]
        congr 1; ext p
        exact (S.frameDirDeriv_parseval F (S.modeGrad beta i) (S.modeGrad beta j) p).symm
      linarith

/-- The 11 $L^2(\Omega)$ basis vectors `[F_0, F_1, P_0^X, P_0^Y, P_1^X, P_1^Y, Q_0^X, Q_0^Y, Q_1^X, Q_1^Y, U]`. -/
def gramVec (beta : ℚ) (F : NormalizedFrame) : GramSlot → Plane → ℝ
  | .F i => S.modeFun beta i
  | .P i a => fun p => S.frameCoord F a p * S.modeFun beta i p
  | .Q i a => S.frameDirDeriv F a (S.modeGrad beta i)
  | .U => S.u2

lemma aestronglyMeasurable_gramVec {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (slot : GramSlot) :
    AEStronglyMeasurable (S.gramVec beta F slot) volume := by
  cases slot with
  | F i => exact (S.memH1_mode hbeta i).aestronglyMeasurable_val
  | P i a => exact (S.memH1_frameCoord_mul F a (S.memH1_mode hbeta i)).aestronglyMeasurable_val
  | Q i a => exact S.aestronglyMeasurable_frameDirDeriv F a (S.memH1_mode hbeta i)
  | U => exact S.memH1_u2.aestronglyMeasurable_val

lemma integrable_gramVec_sq {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (slot : GramSlot) :
    Integrable (fun p => (S.gramVec beta F slot p) ^ 2) := by
  cases slot with
  | F i => exact (S.memH1_mode hbeta i).integrable_sq
  | P i a => exact (S.memH1_frameCoord_mul F a (S.memH1_mode hbeta i)).integrable_sq
  | Q i a => exact S.integrable_frameDirDeriv_sq F a (S.memH1_mode hbeta i)
  | U => exact S.memH1_u2.integrable_sq

private lemma gram_Q0_U_eq (beta : ℚ) (F : NormalizedFrame) (a : FrameAxis) :
    ((1 - S.lam2 / S.lam1) / 2) * S.trueMoments beta F (idxR 0 a) =
      ∫ p, S.frameDirDeriv F a (S.modeGrad beta 0) p * S.u2 p := by
  rw [S.trueMoments_idxR beta F 0 a]
  simp only [modeFun_zero, modeGrad_zero]
  set σ : ℝ := Real.sqrt S.lam1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  have hσ2 : σ ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  have hi_raw : Integrable (fun p => euclidDot (F.vec a) p * (S.u1 p * S.u2 p)) := by
    have h1 := (S.memH1_u1.affine_mul S.isBounded_domain (F.vec a) 0).integrable_mul S.memH1_u2
    refine h1.congr (ae_of_all _ (fun p => ?_))
    dsimp only; ring
  have hi_12 : Integrable (fun p => S.u1 p * S.u2 p) := S.memH1_u1.integrable_mul S.memH1_u2
  have hr0_eq :
      ∫ p, (S.frameCoord F a p * S.u1 p) * S.u2 p =
        σ * ∫ p, euclidDot (F.vec a) p * (S.u1 p * S.u2 p) := by
    have heq :
        (fun p : Plane => (S.frameCoord F a p * S.u1 p) * S.u2 p) =
          fun p => σ * (euclidDot (F.vec a) p * (S.u1 p * S.u2 p)) -
            F.shift a * (S.u1 p * S.u2 p) := by
      ext p; unfold frameCoord scaledAxisVec euclidDot; dsimp only [σ]; ring
    rw [heq, integral_sub_fn (hi_raw.const_mul σ) (hi_12.const_mul (F.shift a)),
      integral_const_mul, integral_const_mul, S.orth_u1_u2, mul_zero, sub_zero]
  have hdu1_u2 :
      ∫ p, S.frameDirDeriv F a S.du1 p * S.u2 p =
        (1 / σ) * ∫ p, S.u2 p * euclidDot (F.vec a) (S.du1 p) := by
    have heq :
        (fun p : Plane => S.frameDirDeriv F a S.du1 p * S.u2 p) =
          fun p => (1 / σ) * (S.u2 p * euclidDot (F.vec a) (S.du1 p)) := by
      ext p; unfold frameDirDeriv; dsimp only [σ]; ring
    rw [heq, integral_const_mul]
  rw [hr0_eq, hdu1_u2, (S.mixed_eigen_dirDeriv_eq (F.vec a)).2]
  rw [← hσ2]
  field_simp [hσ_pos.ne']
  ring

private lemma gram_Q1_U_eq {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame) (a : FrameAxis) :
    (-1 : ℝ) * S.trueMoments beta F (idxH a) =
      ∫ p, S.frameDirDeriv F a (S.modeGrad beta 1) p * S.u2 p := by
  rw [S.trueMoments_idxH beta F a]
  have hf1 := S.memH1_mode hbeta 1
  have hw := hf1.mul_memW11Zero S.memH1_u2
  have h0 := S.frame_ibp_zero F hw a
  have hi1 : Integrable (fun p => S.modeFun beta 1 p * S.frameDirDeriv F a S.du2 p) := by
    have h := (hf1.integrable_mul_dirDeriv S.memH1_u2 (F.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have hi2 : Integrable (fun p => S.frameDirDeriv F a (S.modeGrad beta 1) p * S.u2 p) := by
    have h := (S.memH1_u2.integrable_mul_dirDeriv hf1 (F.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have heq :
      (fun p : Plane =>
        S.frameDirDeriv F a
          (fun q => (S.modeFun beta 1 q * (S.du2 q).1 + S.u2 q * (S.modeGrad beta 1 q).1,
            S.modeFun beta 1 q * (S.du2 q).2 + S.u2 q * (S.modeGrad beta 1 q).2)) p) =
        fun p => S.modeFun beta 1 p * S.frameDirDeriv F a S.du2 p +
          S.frameDirDeriv F a (S.modeGrad beta 1) p * S.u2 p := by
    ext p; unfold frameDirDeriv euclidDot; ring
  rw [heq, integral_add_fn hi1 hi2] at h0
  linarith

/-- Proposition 3.2 (`prop:gram` (a)–(j)): every entry of `gramSlotForm` evaluates at
`S.trueMoments beta F` and `x = S.lam2 / S.lam1` to the $L^2(\Omega)$ inner product of the
corresponding pair of vectors in `gramVec`. -/
theorem gramSlotForm_eval_trueMoments {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (s1 s2 : GramSlot) :
    (gramSlotForm (F := ℝ) beta (S.lam2 / S.lam1) s1 s2).eval (S.trueMoments beta F) =
      ∫ p : Plane, S.gramVec beta F s1 p * S.gramVec beta F s2 p := by
  cases s1 with
  | F i =>
    cases s2 with
    | F j =>
      simpa [gramSlotForm, gramVec] using S.massForm_eval_trueMoments hbeta F i j
    | P j a =>
      simp only [gramSlotForm, SparseAffineForm.eval_ofVar, S.trueMoments_idxX1 beta F i j a, gramVec]
      congr 1; ext p; ring
    | Q j a =>
      simp only [gramSlotForm, SparseAffineForm.eval_zero, gramVec]
      exact (S.mode_product_ibp hbeta F i j a a).1.symm
    | U =>
      induction i using ModeIdx.cases
      · simp [gramSlotForm, gramVec, S.orth_u1_u2]
      · simp [gramSlotForm, gramVec, S.trueMoments_idxC]
  | P i a =>
    cases s2 with
    | F j =>
      simp only [gramSlotForm, SparseAffineForm.eval_ofVar, S.trueMoments_idxX1 beta F j i a, gramVec]
      congr 1; ext p; ring
    | P j b =>
      simpa [gramSlotForm, gramVec] using S.trueMoments_idxX2 beta F i j a b
    | Q j b =>
      simp only [gramSlotForm, gramVec]
      rw [(S.mode_product_ibp hbeta F i j a b).2]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, SparseAffineForm.eval_smul, S.massForm_eval_trueMoments hbeta F i j]
        push_cast; ring
      · simp [hab]
    | U =>
      simpa [gramSlotForm, gramVec] using S.trueMoments_idxR beta F i a
  | Q i a =>
    cases s2 with
    | F j =>
      simp only [gramSlotForm, SparseAffineForm.eval_zero, gramVec]
      have h0 := (S.mode_product_ibp hbeta F j i a a).1
      rw [← h0]
      congr 1; ext p; ring
    | P j b =>
      simp only [gramSlotForm, gramVec]
      have hibp := (S.mode_product_ibp hbeta F j i b a).2
      have hcomm :
          (∫ p : Plane, S.frameDirDeriv F a (S.modeGrad beta i) p *
            (S.frameCoord F b p * S.modeFun beta j p)) =
          ∫ p : Plane, (S.frameCoord F b p * S.modeFun beta j p) *
            S.frameDirDeriv F a (S.modeGrad beta i) p := by
        congr 1; ext p; ring
      rw [hcomm, hibp]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, SparseAffineForm.eval_smul, S.massForm_eval_trueMoments hbeta F j i]
        push_cast; ring
      · simp [hba]
    | Q j b =>
      simpa [gramSlotForm, gramVec] using S.derivForm_eval_trueMoments hbeta F i j a b
    | U =>
      induction i using ModeIdx.cases
      · simpa [gramSlotForm, gramVec] using S.gram_Q0_U_eq beta F a
      · simpa [gramSlotForm, gramVec] using S.gram_Q1_U_eq hbeta F a
  | U =>
    cases s2 with
    | F j =>
      induction j using ModeIdx.cases
      · simp only [gramSlotForm, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_zero, gramVec, modeFun_zero]
        have heq : (fun p : Plane => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
        rw [heq, S.orth_u1_u2]
      · simp only [gramSlotForm, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_ofVar,
          S.trueMoments_idxC, gramVec]
        congr 1; ext p; ring
    | P j a =>
      simp only [gramSlotForm, SparseAffineForm.eval_ofVar, S.trueMoments_idxR beta F j a, gramVec]
      congr 1; ext p; ring
    | Q j a =>
      induction j using ModeIdx.cases
      · simp only [gramSlotForm, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVec]
        rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl, S.gram_Q0_U_eq beta F a]
        congr 1; ext p; ring
      · simp only [gramSlotForm, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVec, S.gram_Q1_U_eq hbeta F a]
        congr 1; ext p; ring
    | U =>
      simp only [gramSlotForm, SparseAffineForm.eval_ofConst, gramVec]
      rw [← S.norm_sq_u2]
      congr 1; ext p; ring

/-- Lemma 3.3 (`lem:aux`): positive semidefiniteness of the `11 × 11` Gram block, the `3 × 3`
mixed-moment block, and the `2 × 2` gradient block at `S.trueMoments beta F`. -/
theorem trueMoments_psd_blocks {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame) :
    let v := S.trueMoments beta F
    IsPSDMatrix 11 (fun r s => (gram11Entry (F := ℝ) beta (S.lam2 / S.lam1) r s).eval v) ∧
    IsPSDMatrix 3 (fun r s => (mixed3Entry (F := ℝ) r s).eval v) ∧
    IsPSDMatrix 2 (fun r s => (grad2Entry (F := ℝ) beta r s).eval v) := by
  set v := S.trueMoments beta F
  refine ⟨?_, ?_, ?_⟩
  · refine isPSDMatrix_of_gram
      (fun r => S.gramVec beta F (decodeGramSlot r))
      (fun r => S.aestronglyMeasurable_gramVec hbeta F (decodeGramSlot r))
      (fun r => S.integrable_gramVec_sq hbeta F (decodeGramSlot r))
      (fun r s => ?_)
    unfold gram11Entry
    exact S.gramSlotForm_eval_trueMoments hbeta F (decodeGramSlot r) (decodeGramSlot s)
  · let g : Plane → ℝ := fun p => Real.sqrt (S.modeFun beta 0 p * S.modeFun beta 1 p)
    have hg_sq (p : Plane) : (g p) ^ 2 = S.modeFun beta 0 p * S.modeFun beta 1 p :=
      Real.sq_sqrt (mul_nonneg (S.modeFun_nonneg hbeta 0 p) (S.modeFun_nonneg hbeta 1 p))
    have hg_mul (p : Plane) : g p * g p = S.modeFun beta 0 p * S.modeFun beta 1 p := by
      rw [← sq, hg_sq p]
    have hf0 := S.memH1_mode hbeta 0
    have hf1 := S.memH1_mode hbeta 1
    have hg_asm : AEStronglyMeasurable g volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (hf0.aestronglyMeasurable_val.mul hf1.aestronglyMeasurable_val)
    let cFac : Fin 3 → Plane → ℝ := fun r p =>
      match r.val with
      | 0 => 1
      | 1 => S.frameCoord F .xAxis p
      | _ => S.frameCoord F .yAxis p
    let W : Fin 3 → Plane → ℝ := fun r p => cFac r p * g p
    have hWm (r : Fin 3) : AEStronglyMeasurable (W r) volume := by
      fin_cases r
      · simpa [W, cFac] using hg_asm
      · exact (S.continuous_frameCoord F .xAxis).aestronglyMeasurable.mul hg_asm
      · exact (S.continuous_frameCoord F .yAxis).aestronglyMeasurable.mul hg_asm
    have hWi (r : Fin 3) : Integrable (fun p => (W r p) ^ 2) := by
      fin_cases r
      · refine (hf0.integrable_mul hf1).congr (ae_of_all _ (fun p => ?_))
        change S.modeFun beta 0 p * S.modeFun beta 1 p = (1 * g p) ^ 2
        rw [one_mul, hg_sq p]
      · have h := (S.memH1_frameCoord_mul F .xAxis hf0).integrable_mul
          (S.memH1_frameCoord_mul F .xAxis hf1)
        refine h.congr (ae_of_all _ (fun p => ?_))
        dsimp only [W, cFac]
        calc
          (S.frameCoord F .xAxis p * S.modeFun beta 0 p) *
              (S.frameCoord F .xAxis p * S.modeFun beta 1 p)
              = (S.frameCoord F .xAxis p) ^ 2 * (g p) ^ 2 := by rw [hg_sq p]; ring
          _ = (S.frameCoord F .xAxis p * g p) ^ 2 := by ring
      · have h := (S.memH1_frameCoord_mul F .yAxis hf0).integrable_mul
          (S.memH1_frameCoord_mul F .yAxis hf1)
        refine h.congr (ae_of_all _ (fun p => ?_))
        dsimp only [W, cFac]
        calc
          (S.frameCoord F .yAxis p * S.modeFun beta 0 p) *
              (S.frameCoord F .yAxis p * S.modeFun beta 1 p)
              = (S.frameCoord F .yAxis p) ^ 2 * (g p) ^ 2 := by rw [hg_sq p]; ring
          _ = (S.frameCoord F .yAxis p * g p) ^ 2 := by ring
    have hW_mul (r s : Fin 3) (p : Plane) :
        W r p * W s p = (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) := by
      calc
        (cFac r p * g p) * (cFac s p * g p) = (cFac r p * cFac s p) * (g p * g p) := by ring
        _ = (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) := by rw [hg_mul p]
    refine isPSDMatrix_of_gram W hWm hWi (fun r s => ?_)
    have hrw_int : (∫ p : Plane, W r p * W s p) =
        ∫ p : Plane, (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) :=
      congrArg (integral volume) (funext (hW_mul r s))
    rw [hrw_int]
    fin_cases r <;> fin_cases s <;>
      dsimp [mixed3Entry, cFac] <;>
      simp only [SparseAffineForm.eval_ofVar] <;>
      simp only [v, S.trueMoments_idxM, S.trueMoments_idxX1, S.trueMoments_idxX2,
        modeFun_zero, modeFun_one] <;>
      refine congrArg (integral volume) (funext fun p => by ring)
  · have hf0 := S.memH1_mode hbeta 0
    have hf1 := S.memH1_mode hbeta 1
    refine ⟨fun r s => ?_, fun ξ => ?_⟩
    · fin_cases r <;> fin_cases s <;> rfl
    · simp only [Fin.sum_univ_two, grad2Entry, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
      simp only [v, S.derivForm_eval_trueMoments hbeta F]
      have hiXX := (S.integrable_frameDirDeriv_mul F .xAxis .xAxis hf0 hf1).const_mul (ξ 0 * ξ 0)
      have hiXY := (S.integrable_frameDirDeriv_mul F .xAxis .yAxis hf0 hf1).const_mul (ξ 0 * ξ 1)
      have hiYX := (S.integrable_frameDirDeriv_mul F .yAxis .xAxis hf0 hf1).const_mul (ξ 1 * ξ 0)
      have hiYY := (S.integrable_frameDirDeriv_mul F .yAxis .yAxis hf0 hf1).const_mul (ξ 1 * ξ 1)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add_fn hiXX hiXY, ← integral_add_fn hiYX hiYY,
        ← integral_add_fn (integrable_add_fn hiXX hiXY) (integrable_add_fn hiYX hiYY)]
      refine integral_nonneg (fun p => ?_)
      dsimp only
      have hβ : (0 : ℝ) ≤ (beta : ℝ) := by
        have : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
        linarith
      have hw_nn : 0 ≤ S.c1Scale beta * (beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) :=
        mul_nonneg (mul_nonneg (S.c1Scale_pos hbeta).le hβ) (Real.rpow_nonneg (S.u1_nonneg p) _)
      have hfac :
          (ξ 0 * ξ 0 * (S.frameDirDeriv F .xAxis (S.modeGrad beta 0) p *
              S.frameDirDeriv F .xAxis (S.modeGrad beta 1) p) +
            ξ 0 * ξ 1 * (S.frameDirDeriv F .xAxis (S.modeGrad beta 0) p *
              S.frameDirDeriv F .yAxis (S.modeGrad beta 1) p)) +
          (ξ 1 * ξ 0 * (S.frameDirDeriv F .yAxis (S.modeGrad beta 0) p *
              S.frameDirDeriv F .xAxis (S.modeGrad beta 1) p) +
            ξ 1 * ξ 1 * (S.frameDirDeriv F .yAxis (S.modeGrad beta 0) p *
              S.frameDirDeriv F .yAxis (S.modeGrad beta 1) p)) =
          (S.c1Scale beta * (beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1)) *
            (ξ 0 * S.frameDirDeriv F .xAxis S.du1 p +
              ξ 1 * S.frameDirDeriv F .yAxis S.du1 p) ^ 2 := by
        simp only [modeGrad_zero, modeGrad_one, frameDirDeriv, euclidDot]
        ring
      rw [hfac]
      exact mul_nonneg hw_nn (sq_nonneg _)

/-! ### Coordinate-trial energy formula (`lem:energy`) -/

/-- Lemma 3.4 (`lem:energy`) for `a = a'`: energy inner product of `a f_i` and `a f_j`. -/
theorem coord_mode_energy_eq {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (i j : ModeIdx) (a : FrameAxis) :
    let dφ := fun (k : ModeIdx) (p : Plane) =>
      ((S.scaledAxisVec F a).1 * S.modeFun beta k p + S.frameCoord F a p * (S.modeGrad beta k p).1,
        (S.scaledAxisVec F a).2 * S.modeFun beta k p + S.frameCoord F a p * (S.modeGrad beta k p).2)
    (1 / S.lam1) * ∫ p : Plane, euclidDot (dφ i p) (dφ j p) =
      (traceFactor beta i j : ℝ) *
        (S.trueMoments beta F (idxX2 i j a a) +
          (2 / ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) *
            (massForm (F := ℝ) i j).eval (S.trueMoments beta F)) := by
  intro dφ
  have hfi := S.memH1_mode hbeta i
  have hfj := S.memH1_mode hbeta j
  have hφi := S.memH1_frameCoord_mul F a hfi
  have hφj := S.memH1_frameCoord_mul F a hfj
  let σ : ℝ := Real.sqrt S.lam1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  have hσ2 : σ ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  have hvec_unit : euclidDot (F.vec a) (F.vec a) = 1 := by simpa using F.vec_dot a a
  have hunit' : (F.vec a).1 ^ 2 + (F.vec a).2 ^ 2 = 1 := by
    unfold euclidDot at hvec_unit
    linarith [show (F.vec a).1 ^ 2 + (F.vec a).2 ^ 2 =
      (F.vec a).1 * (F.vec a).1 + (F.vec a).2 * (F.vec a).2 by ring]
  have hpt (p : Plane) :
      (1 / S.lam1) * euclidDot (dφ i p) (dφ j p) =
        ((S.modeFun beta i p * S.modeFun beta j p +
            (S.frameCoord F a p * S.modeFun beta i p) * S.frameDirDeriv F a (S.modeGrad beta j) p) +
          (S.frameCoord F a p * S.modeFun beta j p) * S.frameDirDeriv F a (S.modeGrad beta i) p) +
        (1 / S.lam1) * ((S.frameCoord F a p * S.frameCoord F a p) *
          euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p)) := by
    dsimp only [dφ]
    unfold frameDirDeriv scaledAxisVec
    have hσ_eq : Real.sqrt S.lam1 = σ := rfl
    rw [hσ_eq, ← hσ2]
    dsimp only [euclidDot]
    have hnum :
        ((σ * (F.vec a).1 * S.modeFun beta i p + S.frameCoord F a p * (S.modeGrad beta i p).1) *
            (σ * (F.vec a).1 * S.modeFun beta j p + S.frameCoord F a p * (S.modeGrad beta j p).1) +
          (σ * (F.vec a).2 * S.modeFun beta i p + S.frameCoord F a p * (S.modeGrad beta i p).2) *
            (σ * (F.vec a).2 * S.modeFun beta j p + S.frameCoord F a p * (S.modeGrad beta j p).2)) =
        σ ^ 2 * S.modeFun beta i p * S.modeFun beta j p +
          σ * (S.frameCoord F a p * S.modeFun beta i p *
              ((F.vec a).1 * (S.modeGrad beta j p).1 + (F.vec a).2 * (S.modeGrad beta j p).2) +
            S.frameCoord F a p * S.modeFun beta j p *
              ((F.vec a).1 * (S.modeGrad beta i p).1 + (F.vec a).2 * (S.modeGrad beta i p).2)) +
          S.frameCoord F a p * S.frameCoord F a p *
            ((S.modeGrad beta i p).1 * (S.modeGrad beta j p).1 +
              (S.modeGrad beta i p).2 * (S.modeGrad beta j p).2) := by
      calc
        _ = σ ^ 2 * ((F.vec a).1 ^ 2 + (F.vec a).2 ^ 2) * S.modeFun beta i p * S.modeFun beta j p +
              σ * (S.frameCoord F a p * S.modeFun beta i p *
                  ((F.vec a).1 * (S.modeGrad beta j p).1 + (F.vec a).2 * (S.modeGrad beta j p).2) +
                S.frameCoord F a p * S.modeFun beta j p *
                  ((F.vec a).1 * (S.modeGrad beta i p).1 + (F.vec a).2 * (S.modeGrad beta i p).2)) +
              S.frameCoord F a p * S.frameCoord F a p *
                ((S.modeGrad beta i p).1 * (S.modeGrad beta j p).1 +
                  (S.modeGrad beta i p).2 * (S.modeGrad beta j p).2) := by ring
        _ = _ := by rw [hunit']; ring
    rw [hnum]
    field_simp [hσ_pos.ne']
    ring
  have hi_tot := (hφi.integrable_grad_dot hφj).const_mul (1 / S.lam1)
  have hi1 : Integrable (fun p => S.modeFun beta i p * S.modeFun beta j p) :=
    hfi.integrable_mul hfj
  have hi2 : Integrable (fun p => (S.frameCoord F a p * S.modeFun beta i p) *
      S.frameDirDeriv F a (S.modeGrad beta j) p) := by
    have h := (hφi.integrable_mul_dirDeriv hfj (F.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have hi3 : Integrable (fun p => (S.frameCoord F a p * S.modeFun beta j p) *
      S.frameDirDeriv F a (S.modeGrad beta i) p) := by
    have h := (hφj.integrable_mul_dirDeriv hfi (F.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold frameDirDeriv; ring
  have hi123 := integrable_add_fn (integrable_add_fn hi1 hi2) hi3
  have hi4 : Integrable (fun p => (1 / S.lam1) * ((S.frameCoord F a p * S.frameCoord F a p) *
      euclidDot (S.modeGrad beta i p) (S.modeGrad beta j p))) := by
    have hsub := integrable_sub_fn hi_tot hi123
    refine hsub.congr (ae_of_all _ (fun p => ?_))
    dsimp only
    linarith [hpt p]
  rw [← integral_const_mul]
  simp_rw [hpt]
  rw [integral_add_fn hi123 hi4, integral_add_fn (integrable_add_fn hi1 hi2) hi3,
    integral_add_fn hi1 hi2, integral_const_mul,
    (S.mode_product_ibp hbeta F i j a a).2,
    (S.mode_product_ibp hbeta F j i a a).2,
    (S.mode_grad_integrals hbeta F i j a a).2,
    S.trueMoments_idxX2 beta F i j a a,
    S.massForm_eval_trueMoments hbeta F i j]
  simp only [↓reduceIte]
  have hcomm_ji :
      (∫ p : Plane, S.modeFun beta j p * S.modeFun beta i p) =
        ∫ p : Plane, S.modeFun beta i p * S.modeFun beta j p := by
    congr 1; ext p; ring
  rw [hcomm_ji]
  have hβ : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
  have hs_pos : 0 < (modeExp beta i : ℝ) + (modeExp beta j : ℝ) := by
    induction i using ModeIdx.cases <;> induction j using ModeIdx.cases <;> simp <;> linarith
  have hs_pos' : 0 < (modeExp beta j : ℝ) + (modeExp beta i : ℝ) := by linarith
  field_simp [hs_pos.ne', hs_pos'.ne']
  ring

/-- Shifted coordinate-trial energy (`lem:energy` + `shiftedEnergyForm`): for any `w : ℚ × ℚ`,
`Φ = w.1 * (a f_0) + w.2 * (a f_1)` satisfies
`(1 / lam1) * ∫ |∇Φ|² - τ * ∫ Φ² = (shiftedEnergyForm beta w a τ).eval (S.trueMoments beta F)`. -/
theorem shiftedEnergyForm_eval_trueMoments {beta : ℚ} (hbeta : 1 < beta) (F : NormalizedFrame)
    (w : ℚ × ℚ) (a : FrameAxis) (τ : ℝ) :
    let φ0 := fun p : Plane => S.frameCoord F a p * S.modeFun beta 0 p
    let φ1 := fun p : Plane => S.frameCoord F a p * S.modeFun beta 1 p
    let dφ0 := fun p : Plane =>
      ((S.scaledAxisVec F a).1 * S.modeFun beta 0 p + S.frameCoord F a p * (S.modeGrad beta 0 p).1,
        (S.scaledAxisVec F a).2 * S.modeFun beta 0 p + S.frameCoord F a p * (S.modeGrad beta 0 p).2)
    let dφ1 := fun p : Plane =>
      ((S.scaledAxisVec F a).1 * S.modeFun beta 1 p + S.frameCoord F a p * (S.modeGrad beta 1 p).1,
        (S.scaledAxisVec F a).2 * S.modeFun beta 1 p + S.frameCoord F a p * (S.modeGrad beta 1 p).2)
    let Φ := fun p : Plane => (w.1 : ℝ) * φ0 p + (w.2 : ℝ) * φ1 p
    let dΦ := fun p : Plane =>
      ((w.1 : ℝ) * (dφ0 p).1 + (w.2 : ℝ) * (dφ1 p).1,
        (w.1 : ℝ) * (dφ0 p).2 + (w.2 : ℝ) * (dφ1 p).2)
    (1 / S.lam1) * (∫ p : Plane, euclidDot (dΦ p) (dΦ p)) - τ * (∫ p : Plane, (Φ p) ^ 2) =
      (shiftedEnergyForm (F := ℝ) beta w a τ).eval (S.trueMoments beta F) := by
  intro φ0 φ1 dφ0 dφ1 Φ dΦ
  have hφ0 : MemH1Zero Ω φ0 dφ0 := S.memH1_frameCoord_mul F a (S.memH1_mode hbeta 0)
  have hφ1 : MemH1Zero Ω φ1 dφ1 := S.memH1_frameCoord_mul F a (S.memH1_mode hbeta 1)
  have hg00 := hφ0.integrable_grad_dot hφ0
  have hg01 := hφ0.integrable_grad_dot hφ1
  have hg11 := hφ1.integrable_grad_dot hφ1
  have hm00 := hφ0.integrable_mul hφ0
  have hm01 := hφ0.integrable_mul hφ1
  have hm11 := hφ1.integrable_mul hφ1
  have hgrad_exp :
      (fun p : Plane => euclidDot (dΦ p) (dΦ p)) =
        fun p =>
          (((w.1 : ℝ) ^ 2) * euclidDot (dφ0 p) (dφ0 p) +
            (2 * (w.1 : ℝ) * (w.2 : ℝ)) * euclidDot (dφ0 p) (dφ1 p)) +
          ((w.2 : ℝ) ^ 2) * euclidDot (dφ1 p) (dφ1 p) := by
    ext p; dsimp only [dΦ, euclidDot]; ring
  have hmass_exp :
      (fun p : Plane => (Φ p) ^ 2) =
        fun p =>
          (((w.1 : ℝ) ^ 2) * (φ0 p * φ0 p) +
            (2 * (w.1 : ℝ) * (w.2 : ℝ)) * (φ0 p * φ1 p)) +
          ((w.2 : ℝ) ^ 2) * (φ1 p * φ1 p) := by
    ext p; dsimp only [Φ]; ring
  rw [hgrad_exp,
    integral_add_fn (integrable_add_fn (hg00.const_mul _) (hg01.const_mul _)) (hg11.const_mul _),
    integral_add_fn (hg00.const_mul _) (hg01.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hmass_exp,
    integral_add_fn (integrable_add_fn (hm00.const_mul _) (hm01.const_mul _)) (hm11.const_mul _),
    integral_add_fn (hm00.const_mul _) (hm01.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have he00 := S.coord_mode_energy_eq hbeta F 0 0 a
  have he01 := S.coord_mode_energy_eq hbeta F 0 1 a
  have he11 := S.coord_mode_energy_eq hbeta F 1 1 a
  dsimp only [φ0, φ1] at hm00 hm01 hm11 ⊢
  have hx00 := (S.trueMoments_idxX2 beta F 0 0 a a).symm
  have hx01 := (S.trueMoments_idxX2 beta F 0 1 a a).symm
  have hx11 := (S.trueMoments_idxX2 beta F 1 1 a a).symm
  have hmul_dist :
      (1 / S.lam1) *
        ((w.1 : ℝ) ^ 2 * (∫ p, euclidDot (dφ0 p) (dφ0 p)) +
          (2 * (w.1 : ℝ) * (w.2 : ℝ)) * (∫ p, euclidDot (dφ0 p) (dφ1 p)) +
          (w.2 : ℝ) ^ 2 * (∫ p, euclidDot (dφ1 p) (dφ1 p))) =
      (w.1 : ℝ) ^ 2 * ((1 / S.lam1) * ∫ p, euclidDot (dφ0 p) (dφ0 p)) +
        (2 * (w.1 : ℝ) * (w.2 : ℝ)) * ((1 / S.lam1) * ∫ p, euclidDot (dφ0 p) (dφ1 p)) +
        (w.2 : ℝ) ^ 2 * ((1 / S.lam1) * ∫ p, euclidDot (dφ1 p) (dφ1 p)) := by ring
  rw [hmul_dist, he00, he01, he11, hx00, hx01, hx11]
  unfold shiftedEnergyForm
  rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
      show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar]
  push_cast
  ring

/-! ### Frame & sign selection (`lem:frame`) and validity of the relaxation (`lem:three`, `prop:valid`) -/

/-- Weighted raw coordinate moment vector `(∫ (√lam1 * p.1) g u, ∫ (√lam1 * p.2) g u) ∈ ℝ²`. -/
private def rawCoordMomentVec (S : DirichletFirst3Spectrum Ω) (g u : Plane → ℝ) : Plane :=
  (∫ p : Plane, (Real.sqrt S.lam1 * p.1) * (g p * u p),
    ∫ p : Plane, (Real.sqrt S.lam1 * p.2) * (g p * u p))

private lemma integral_frameCoord_Combo (F : NormalizedFrame) (a : FrameAxis)
    {g u : Plane → ℝ} {dg du : Plane → Plane}
    (hg : MemH1Zero Ω g dg) (hu : MemH1Zero Ω u du) :
    ∫ p : Plane, (S.frameCoord F a p * g p) * u p =
      euclidDot (F.vec a) (S.rawCoordMomentVec g u) -
        F.shift a * (∫ p : Plane, g p * u p) := by
  let σ : ℝ := Real.sqrt S.lam1
  have hi1 : Integrable (fun p : Plane => (σ * p.1) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (σ, 0) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot]; ring
  have hi2 : Integrable (fun p : Plane => (σ * p.2) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (0, σ) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot]; ring
  have hi0 : Integrable (fun p : Plane => g p * u p) := hg.integrable_mul hu
  have heq :
      (fun p : Plane => (S.frameCoord F a p * g p) * u p) =
        fun p =>
          ((F.vec a).1 * ((σ * p.1) * (g p * u p)) +
            (F.vec a).2 * ((σ * p.2) * (g p * u p))) -
          F.shift a * (g p * u p) := by
    ext p; unfold frameCoord scaledAxisVec euclidDot; dsimp only [σ]; ring
  rw [heq,
    integral_sub_fn (integrable_add_fn (hi1.const_mul _) (hi2.const_mul _)) (hi0.const_mul _),
    integral_add_fn (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- Lemma 4.1 (`lem:frame`): after possibly replacing `u2` by `-u2`, there exists a normalized
orthonormal affine frame `F` in which `e_1 = e_2 = e_3 = 0` and `(p, m, c) ∈ [0, ∞) × [0, 1]²`. -/
theorem exists_adapted_frame_and_sign
    {beta : ℚ} (hbeta : 1 < beta)
    {alpha gamma : ℚ × ℚ}
    (ha0 : 0 < alpha.1) (ha1 : 0 ≤ alpha.2)
    (hb0 : 0 < gamma.1) (hb1 : 0 ≤ gamma.2) :
    ∃ (S' : DirichletFirst3Spectrum Ω) (F : NormalizedFrame),
      S'.lam1 = S.lam1 ∧ S'.lam2 = S.lam2 ∧ S'.lam3 = S.lam3 ∧
      (let v := S'.trueMoments beta F
       let p := (gamma.1 : ℝ) * v (idxR 0 .xAxis) + (gamma.2 : ℝ) * v (idxR 1 .xAxis)
       let m := v idxM
       let c := v idxC
       0 ≤ p ∧ 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
       (alpha.1 : ℝ) * v (idxX1 0 0 .yAxis) + (alpha.2 : ℝ) * v (idxX1 0 1 .yAxis) = 0 ∧
       (alpha.1 : ℝ) * v (idxR 0 .yAxis) + (alpha.2 : ℝ) * v (idxR 1 .yAxis) = 0 ∧
       (gamma.1 : ℝ) * v (idxX1 0 0 .xAxis) + (gamma.2 : ℝ) * v (idxX1 0 1 .xAxis) = 0) := by
  -- Step 1: flip u2 -> -u2 if `∫ f1 * u2 < 0`
  let S' : DirichletFirst3Spectrum Ω :=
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
      have heq : (fun p : Plane => S.modeFun beta 1 p * (-S.u2 p)) =
          fun p => -(S.modeFun beta 1 p * S.u2 p) := by ext p; ring
      rw [heq, integral_neg]
      linarith
  have hf0 := S'.memH1_mode hbeta 0
  have hf1 := S'.memH1_mode hbeta 1
  let m_val : ℝ := ∫ p, S'.modeFun beta 0 p * S'.modeFun beta 1 p
  let c_val : ℝ := ∫ p, S'.modeFun beta 1 p * S'.u2 p
  have hm_nn : 0 ≤ m_val :=
    integral_nonneg (fun p => mul_nonneg (S'.modeFun_nonneg hbeta 0 p) (S'.modeFun_nonneg hbeta 1 p))
  have hm_le : m_val ≤ 1 := by
    have hcs := sq_integral_mul_le hf0.aestronglyMeasurable_val hf1.aestronglyMeasurable_val
      hf0.integrable_sq hf1.integrable_sq
    rw [S'.modeFun_norm_sq hbeta 0, S'.modeFun_norm_sq hbeta 1, mul_one] at hcs
    nlinarith [hm_nn, hcs]
  have hc_le : c_val ≤ 1 := by
    have hcs := sq_integral_mul_le hf1.aestronglyMeasurable_val S'.memH1_u2.aestronglyMeasurable_val
      hf1.integrable_sq S'.memH1_u2.integrable_sq
    rw [S'.modeFun_norm_sq hbeta 1, S'.norm_sq_u2, mul_one] at hcs
    nlinarith [hc_nn_raw, hcs]
  -- Step 2: construct `f_α` and `f_b` in `H^1_0(Ω)` and their positive `u1`-integrals
  let fα : Plane → ℝ := fun p => (alpha.1 : ℝ) * S'.modeFun beta 0 p + (alpha.2 : ℝ) * S'.modeFun beta 1 p
  let dfα : Plane → Plane := fun p =>
    ((alpha.1 : ℝ) * (S'.modeGrad beta 0 p).1 + (alpha.2 : ℝ) * (S'.modeGrad beta 1 p).1,
      (alpha.1 : ℝ) * (S'.modeGrad beta 0 p).2 + (alpha.2 : ℝ) * (S'.modeGrad beta 1 p).2)
  have hfα : MemH1Zero Ω fα dfα := (hf0.smul (alpha.1 : ℝ)).add (hf1.smul (alpha.2 : ℝ))
  let fb : Plane → ℝ := fun p => (gamma.1 : ℝ) * S'.modeFun beta 0 p + (gamma.2 : ℝ) * S'.modeFun beta 1 p
  let dfb : Plane → Plane := fun p =>
    ((gamma.1 : ℝ) * (S'.modeGrad beta 0 p).1 + (gamma.2 : ℝ) * (S'.modeGrad beta 1 p).1,
      (gamma.1 : ℝ) * (S'.modeGrad beta 0 p).2 + (gamma.2 : ℝ) * (S'.modeGrad beta 1 p).2)
  have hfb : MemH1Zero Ω fb dfb := (hf0.smul (gamma.1 : ℝ)).add (hf1.smul (gamma.2 : ℝ))
  have ha0' : (0 : ℝ) < (alpha.1 : ℝ) := by exact_mod_cast ha0
  have ha1' : (0 : ℝ) ≤ (alpha.2 : ℝ) := by exact_mod_cast ha1
  have hb0' : (0 : ℝ) < (gamma.1 : ℝ) := by exact_mod_cast hb0
  have hb1' : (0 : ℝ) ≤ (gamma.2 : ℝ) := by exact_mod_cast hb1
  have hIα1 : ∫ p, fα p * S'.u1 p = (alpha.1 : ℝ) + (alpha.2 : ℝ) * m_val := by
    have heq : (fun p : Plane => fα p * S'.u1 p) =
        fun p => (alpha.1 : ℝ) * (S'.u1 p) ^ 2 +
          (alpha.2 : ℝ) * (S'.modeFun beta 0 p * S'.modeFun beta 1 p) := by
      ext p; dsimp only [fα]; simp only [modeFun_zero]; ring
    rw [heq, integral_add_fn (S'.memH1_u1.integrable_sq.const_mul _)
      ((hf0.integrable_mul hf1).const_mul _),
      integral_const_mul, integral_const_mul, S'.norm_sq_u1, mul_one]
  have hIα1_pos : 0 < ∫ p, fα p * S'.u1 p := by
    rw [hIα1]; nlinarith [ha0', ha1', hm_nn]
  have hIb1 : ∫ p, fb p * S'.u1 p = (gamma.1 : ℝ) + (gamma.2 : ℝ) * m_val := by
    have heq : (fun p : Plane => fb p * S'.u1 p) =
        fun p => (gamma.1 : ℝ) * (S'.u1 p) ^ 2 +
          (gamma.2 : ℝ) * (S'.modeFun beta 0 p * S'.modeFun beta 1 p) := by
      ext p; dsimp only [fb]; simp only [modeFun_zero]; ring
    rw [heq, integral_add_fn (S'.memH1_u1.integrable_sq.const_mul _)
      ((hf0.integrable_mul hf1).const_mul _),
      integral_const_mul, integral_const_mul, S'.norm_sq_u1, mul_one]
  have hIb1_pos : 0 < ∫ p, fb p * S'.u1 p := by
    rw [hIb1]; nlinarith [hb0', hb1', hm_nn]
  -- Step 3: choose `eY` orthogonal to `ϑ` and `eX` so that `p ≥ 0`
  let Iα1 : ℝ := ∫ p, fα p * S'.u1 p
  let Iα2 : ℝ := ∫ p, fα p * S'.u2 p
  let Ib1 : ℝ := ∫ p, fb p * S'.u1 p
  let Ib2 : ℝ := ∫ p, fb p * S'.u2 p
  let Mα1 : Plane := S'.rawCoordMomentVec fα S'.u1
  let Mα2 : Plane := S'.rawCoordMomentVec fα S'.u2
  let Mb1 : Plane := S'.rawCoordMomentVec fb S'.u1
  let Mb2 : Plane := S'.rawCoordMomentVec fb S'.u2
  let ϑ : Plane := (Mα2.1 - (Iα2 / Iα1) * Mα1.1, Mα2.2 - (Iα2 / Iα1) * Mα1.2)
  obtain ⟨eX0, eY, horth0, heY_perp⟩ := exists_orthonormalPair_perp ϑ
  let y0 : ℝ := euclidDot eY Mα1 / Iα1
  let pCand (e : Plane) : ℝ := euclidDot e Mb2 - (euclidDot e Mb1 / Ib1) * Ib2
  let eX : Plane := if 0 ≤ pCand eX0 then eX0 else (-eX0.1, -eX0.2)
  have horth : IsOrthonormalPair eX eY := by
    dsimp only [eX]
    split_ifs
    · exact horth0
    · exact horth0.neg_first
  have hpCand_nn : 0 ≤ pCand eX := by
    dsimp only [eX]
    split_ifs with hp0
    · exact hp0
    · push Not at hp0
      have hneg : pCand (-eX0.1, -eX0.2) = -pCand eX0 := by
        dsimp only [pCand, euclidDot]
        field_simp [hIb1_pos.ne']
        ring
      linarith
  let x0 : ℝ := euclidDot eX Mb1 / Ib1
  let F : NormalizedFrame := ⟨eX, eY, horth, x0, y0⟩
  refine ⟨S', F, hlam.1, hlam.2.1, hlam.2.2, ?_⟩
  -- Step 4: verify `e_1 = e_2 = e_3 = 0` and `p = pCand eX ≥ 0`
  have heq_e1 :
      (alpha.1 : ℝ) * S'.trueMoments beta F (idxX1 0 0 .yAxis) +
        (alpha.2 : ℝ) * S'.trueMoments beta F (idxX1 0 1 .yAxis) =
        ∫ p, (S'.frameCoord F .yAxis p * fα p) * S'.u1 p := by
    rw [S'.trueMoments_idxX1 beta F 0 0 .yAxis, S'.trueMoments_idxX1 beta F 0 1 .yAxis]
    have hi00 := (S'.memH1_frameCoord_mul F .yAxis hf0).integrable_mul hf0
    have hi01 := (S'.memH1_frameCoord_mul F .yAxis hf1).integrable_mul hf0
    rw [← integral_const_mul, ← integral_const_mul]
    have h1 : (fun p : Plane => (alpha.1 : ℝ) *
        (S'.frameCoord F .yAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 0 p))) =
        fun p => (alpha.1 : ℝ) * ((S'.frameCoord F .yAxis p * S'.modeFun beta 0 p) * S'.modeFun beta 0 p) := by
      ext p; ring
    have h2 : (fun p : Plane => (alpha.2 : ℝ) *
        (S'.frameCoord F .yAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 1 p))) =
        fun p => (alpha.2 : ℝ) * ((S'.frameCoord F .yAxis p * S'.modeFun beta 1 p) * S'.modeFun beta 0 p) := by
      ext p; ring
    rw [h1, h2, ← integral_add_fn (hi00.const_mul _) (hi01.const_mul _)]
    congr 1; ext p; dsimp only [fα]; simp only [modeFun_zero]; ring
  have heq_e2 :
      (alpha.1 : ℝ) * S'.trueMoments beta F (idxR 0 .yAxis) +
        (alpha.2 : ℝ) * S'.trueMoments beta F (idxR 1 .yAxis) =
        ∫ p, (S'.frameCoord F .yAxis p * fα p) * S'.u2 p := by
    rw [S'.trueMoments_idxR beta F 0 .yAxis, S'.trueMoments_idxR beta F 1 .yAxis]
    have hi0 := (S'.memH1_frameCoord_mul F .yAxis hf0).integrable_mul S'.memH1_u2
    have hi1 := (S'.memH1_frameCoord_mul F .yAxis hf1).integrable_mul S'.memH1_u2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add_fn (hi0.const_mul _) (hi1.const_mul _)]
    congr 1; ext p; dsimp only [fα]; ring
  have heq_e3 :
      (gamma.1 : ℝ) * S'.trueMoments beta F (idxX1 0 0 .xAxis) +
        (gamma.2 : ℝ) * S'.trueMoments beta F (idxX1 0 1 .xAxis) =
        ∫ p, (S'.frameCoord F .xAxis p * fb p) * S'.u1 p := by
    rw [S'.trueMoments_idxX1 beta F 0 0 .xAxis, S'.trueMoments_idxX1 beta F 0 1 .xAxis]
    have hi00 := (S'.memH1_frameCoord_mul F .xAxis hf0).integrable_mul hf0
    have hi01 := (S'.memH1_frameCoord_mul F .xAxis hf1).integrable_mul hf0
    rw [← integral_const_mul, ← integral_const_mul]
    have h1 : (fun p : Plane => (gamma.1 : ℝ) *
        (S'.frameCoord F .xAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 0 p))) =
        fun p => (gamma.1 : ℝ) * ((S'.frameCoord F .xAxis p * S'.modeFun beta 0 p) * S'.modeFun beta 0 p) := by
      ext p; ring
    have h2 : (fun p : Plane => (gamma.2 : ℝ) *
        (S'.frameCoord F .xAxis p * (S'.modeFun beta 0 p * S'.modeFun beta 1 p))) =
        fun p => (gamma.2 : ℝ) * ((S'.frameCoord F .xAxis p * S'.modeFun beta 1 p) * S'.modeFun beta 0 p) := by
      ext p; ring
    rw [h1, h2, ← integral_add_fn (hi00.const_mul _) (hi01.const_mul _)]
    congr 1; ext p; dsimp only [fb]; simp only [modeFun_zero]; ring
  have heq_p :
      (gamma.1 : ℝ) * S'.trueMoments beta F (idxR 0 .xAxis) +
        (gamma.2 : ℝ) * S'.trueMoments beta F (idxR 1 .xAxis) =
        ∫ p, (S'.frameCoord F .xAxis p * fb p) * S'.u2 p := by
    rw [S'.trueMoments_idxR beta F 0 .xAxis, S'.trueMoments_idxR beta F 1 .xAxis]
    have hi0 := (S'.memH1_frameCoord_mul F .xAxis hf0).integrable_mul S'.memH1_u2
    have hi1 := (S'.memH1_frameCoord_mul F .xAxis hf1).integrable_mul S'.memH1_u2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add_fn (hi0.const_mul _) (hi1.const_mul _)]
    congr 1; ext p; dsimp only [fb]; ring
  have hval_e1 : ∫ p, (S'.frameCoord F .yAxis p * fα p) * S'.u1 p = 0 := by
    rw [S'.integral_frameCoord_Combo F .yAxis hfα S'.memH1_u1]
    dsimp only [F, NormalizedFrame.vec, NormalizedFrame.shift, y0, Iα1, Mα1]
    field_simp [hIα1_pos.ne']
    ring
  have hval_e2 : ∫ p, (S'.frameCoord F .yAxis p * fα p) * S'.u2 p = 0 := by
    rw [S'.integral_frameCoord_Combo F .yAxis hfα S'.memH1_u2]
    have hperp : eY.1 * (Mα2.1 - Iα2 / Iα1 * Mα1.1) + eY.2 * (Mα2.2 - Iα2 / Iα1 * Mα1.2) = 0 :=
      heY_perp
    have hF_vec : F.vec .yAxis = eY := rfl
    have hF_sh : F.shift .yAxis = euclidDot eY Mα1 / Iα1 := rfl
    rw [hF_vec, hF_sh]
    change euclidDot eY Mα2 - (euclidDot eY Mα1 / Iα1) * Iα2 = 0
    have hI_ne : Iα1 ≠ 0 := hIα1_pos.ne'
    unfold euclidDot
    field_simp [hI_ne] at hperp ⊢
    linarith
  have hval_e3 : ∫ p, (S'.frameCoord F .xAxis p * fb p) * S'.u1 p = 0 := by
    rw [S'.integral_frameCoord_Combo F .xAxis hfb S'.memH1_u1]
    dsimp only [F, NormalizedFrame.vec, NormalizedFrame.shift, x0, Ib1, Mb1]
    field_simp [hIb1_pos.ne']
    ring
  have hval_p : ∫ p, (S'.frameCoord F .xAxis p * fb p) * S'.u2 p = pCand eX := by
    rw [S'.integral_frameCoord_Combo F .xAxis hfb S'.memH1_u2]
    rfl
  dsimp only
  refine ⟨?_, hm_nn, hm_le, hc_nn_raw, hc_le, ?_, ?_, ?_⟩
  · rw [heq_p, hval_p]; exact hpCand_nn
  · rw [heq_e1, hval_e1]
  · rw [heq_e2, hval_e2]
  · rw [heq_e3, hval_e3]

/-- Normalized version of Lemma 2.2(b) (`rayleigh_lam3_general` divided by `lam1 > 0`). -/
private lemma rayleigh_lam3_normalized {φ : Plane → ℝ} {dφ : Plane → Plane}
    (hφ : MemH1Zero Ω φ dφ) {t : ℝ} (ht : t ≤ S.lam3 / S.lam1) :
    0 ≤ (1 / S.lam1) * (∫ p : Plane, euclidDot (dφ p) (dφ p)) -
      t * (∫ p : Plane, (φ p) ^ 2) +
      (t - 1) * (∫ p : Plane, φ p * S.u1 p) ^ 2 +
      (t - S.lam2 / S.lam1) * (∫ p : Plane, φ p * S.u2 p) ^ 2 := by
  have hτ : t * S.lam1 ≤ S.lam3 := (le_div_iff₀ S.lam1_pos).mp ht
  have hrr := S.rayleigh_lam3_general hφ hτ
  have hdiv := mul_nonneg (one_div_pos.mpr S.lam1_pos).le hrr
  have hpos := S.lam1_pos
  have heq :
      (1 / S.lam1) * ((∫ p : Plane, euclidDot (dφ p) (dφ p)) -
        (t * S.lam1) * (∫ p : Plane, (φ p) ^ 2) +
        (t * S.lam1 - S.lam1) * (∫ p : Plane, φ p * S.u1 p) ^ 2 +
        (t * S.lam1 - S.lam2) * (∫ p : Plane, φ p * S.u2 p) ^ 2) =
      (1 / S.lam1) * (∫ p : Plane, euclidDot (dφ p) (dφ p)) -
        t * (∫ p : Plane, (φ p) ^ 2) +
        (t - 1) * (∫ p : Plane, φ p * S.u1 p) ^ 2 +
        (t - S.lam2 / S.lam1) * (∫ p : Plane, φ p * S.u2 p) ^ 2 := by
    field_simp [hpos.ne']
  linarith

/-- **Proposition 4.4 (`prop:valid`)**: whenever `S.lam2 / S.lam1 < t ≤ S.lam3 / S.lam1`, there
exist a true 29-moment vector `v : Fin 29 → ℝ` and parameters `(p, m, c) ∈ [0, ∞) × [0, 1]²`
satisfying `SatisfiesRelaxedSystem beta alpha gamma (S.lam2 / S.lam1) t C v` on every cell `C`
that contains `(p, m, c)`. -/
theorem exists_true_moments_satisfying_relaxed_system
    {beta : ℚ} (hbeta : 1 < beta)
    {alpha gamma : ℚ × ℚ}
    (ha0 : 0 < alpha.1) (ha1 : 0 ≤ alpha.2)
    (hb0 : 0 < gamma.1) (hb1 : 0 ≤ gamma.2)
    {t : ℝ} (hxt : S.lam2 / S.lam1 < t) (ht3 : t ≤ S.lam3 / S.lam1) :
    ∃ (v : Fin 29 → ℝ) (p m c : ℝ),
      0 ≤ p ∧ 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      ∀ C : RelaxedCell, C.Contains p m c →
        SatisfiesRelaxedSystem beta alpha gamma (S.lam2 / S.lam1) t C v := by
  obtain ⟨S', F, hlam1, hlam2, hlam3, hframe⟩ :=
    S.exists_adapted_frame_and_sign hbeta ha0 ha1 hb0 hb1
  dsimp only at hframe
  rcases hframe with ⟨hp_nn, hm_nn, hm_le, hc_nn, hc_le, he1, he2, he3⟩
  set v := S'.trueMoments beta F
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
  have hpsd := S'.trueMoments_psd_blocks hbeta F
  -- Derive inequalities (Y), (X), (X'), (W) from `rayleigh_lam3_normalized`
  have hf0 := S'.memH1_mode hbeta 0
  have hf1 := S'.memH1_mode hbeta 1
  -- (1) Trial function `Φ_Y = alpha.1 * (Y * f0) + alpha.2 * (Y * f1)`
  let φY0 := fun q : Plane => S'.frameCoord F .yAxis q * S'.modeFun beta 0 q
  let φY1 := fun q : Plane => S'.frameCoord F .yAxis q * S'.modeFun beta 1 q
  let dφY0 := fun q : Plane =>
    ((S'.scaledAxisVec F .yAxis).1 * S'.modeFun beta 0 q + S'.frameCoord F .yAxis q * (S'.modeGrad beta 0 q).1,
      (S'.scaledAxisVec F .yAxis).2 * S'.modeFun beta 0 q + S'.frameCoord F .yAxis q * (S'.modeGrad beta 0 q).2)
  let dφY1 := fun q : Plane =>
    ((S'.scaledAxisVec F .yAxis).1 * S'.modeFun beta 1 q + S'.frameCoord F .yAxis q * (S'.modeGrad beta 1 q).1,
      (S'.scaledAxisVec F .yAxis).2 * S'.modeFun beta 1 q + S'.frameCoord F .yAxis q * (S'.modeGrad beta 1 q).2)
  let ΦY := fun q : Plane => (alpha.1 : ℝ) * φY0 q + (alpha.2 : ℝ) * φY1 q
  let dΦY := fun q : Plane =>
    ((alpha.1 : ℝ) * (dφY0 q).1 + (alpha.2 : ℝ) * (dφY1 q).1,
      (alpha.1 : ℝ) * (dφY0 q).2 + (alpha.2 : ℝ) * (dφY1 q).2)
  have hΦY : MemH1Zero Ω ΦY dΦY :=
    ((S'.memH1_frameCoord_mul F .yAxis hf0).smul (alpha.1 : ℝ)).add
      ((S'.memH1_frameCoord_mul F .yAxis hf1).smul (alpha.2 : ℝ))
  have hΦY_u1 : ∫ q, ΦY q * S'.u1 q = 0 := by
    have hi0 := (S'.memH1_frameCoord_mul F .yAxis hf0).integrable_mul hf0
    have hi1 := (S'.memH1_frameCoord_mul F .yAxis hf1).integrable_mul hf0
    have heq : (fun q : Plane => ΦY q * S'.u1 q) =
        fun q => (alpha.1 : ℝ) * (S'.frameCoord F .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) +
          (alpha.2 : ℝ) * (S'.frameCoord F .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) := by
      ext q; dsimp only [ΦY, φY0, φY1]; simp only [modeFun_zero]; ring
    have hi0' : Integrable (fun q => S'.frameCoord F .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) :=
      hi0.congr (ae_of_all _ (fun q => by dsimp only; ring))
    have hi1' : Integrable (fun q => S'.frameCoord F .yAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) :=
      hi1.congr (ae_of_all _ (fun q => by dsimp only; ring))
    rw [heq, integral_add_fn (hi0'.const_mul _) (hi1'.const_mul _),
      integral_const_mul, integral_const_mul,
      ← S'.trueMoments_idxX1 beta F 0 0 .yAxis, ← S'.trueMoments_idxX1 beta F 0 1 .yAxis]
    exact he1
  have hΦY_u2 : ∫ q, ΦY q * S'.u2 q = 0 := by
    have hi0 := (S'.memH1_frameCoord_mul F .yAxis hf0).integrable_mul S'.memH1_u2
    have hi1 := (S'.memH1_frameCoord_mul F .yAxis hf1).integrable_mul S'.memH1_u2
    have heq : (fun q : Plane => ΦY q * S'.u2 q) =
        fun q => (alpha.1 : ℝ) * (φY0 q * S'.u2 q) + (alpha.2 : ℝ) * (φY1 q * S'.u2 q) := by
      ext q; dsimp only [ΦY]; ring
    rw [heq, integral_add_fn (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul,
      ← S'.trueMoments_idxR beta F 0 .yAxis, ← S'.trueMoments_idxR beta F 1 .yAxis]
    exact he2
  have hineqY : 0 ≤ (shiftedEnergyForm (F := ℝ) beta alpha .yAxis t).eval v := by
    have hrr := S'.rayleigh_lam3_normalized hΦY ht3'
    rw [hΦY_u1, hΦY_u2] at hrr
    have he := S'.shiftedEnergyForm_eval_trueMoments hbeta F alpha .yAxis t
    dsimp only [ΦY, dΦY, φY0, φY1, dφY0, dφY1, v] at hrr he ⊢
    linarith
  -- (2) Trial function `Φ_X = gamma.1 * (X * f0) + gamma.2 * (X * f1)`
  let φX0 := fun q : Plane => S'.frameCoord F .xAxis q * S'.modeFun beta 0 q
  let φX1 := fun q : Plane => S'.frameCoord F .xAxis q * S'.modeFun beta 1 q
  let dφX0 := fun q : Plane =>
    ((S'.scaledAxisVec F .xAxis).1 * S'.modeFun beta 0 q + S'.frameCoord F .xAxis q * (S'.modeGrad beta 0 q).1,
      (S'.scaledAxisVec F .xAxis).2 * S'.modeFun beta 0 q + S'.frameCoord F .xAxis q * (S'.modeGrad beta 0 q).2)
  let dφX1 := fun q : Plane =>
    ((S'.scaledAxisVec F .xAxis).1 * S'.modeFun beta 1 q + S'.frameCoord F .xAxis q * (S'.modeGrad beta 1 q).1,
      (S'.scaledAxisVec F .xAxis).2 * S'.modeFun beta 1 q + S'.frameCoord F .xAxis q * (S'.modeGrad beta 1 q).2)
  let ΦX := fun q : Plane => (gamma.1 : ℝ) * φX0 q + (gamma.2 : ℝ) * φX1 q
  let dΦX := fun q : Plane =>
    ((gamma.1 : ℝ) * (dφX0 q).1 + (gamma.2 : ℝ) * (dφX1 q).1,
      (gamma.1 : ℝ) * (dφX0 q).2 + (gamma.2 : ℝ) * (dφX1 q).2)
  have hΦX : MemH1Zero Ω ΦX dΦX :=
    ((S'.memH1_frameCoord_mul F .xAxis hf0).smul (gamma.1 : ℝ)).add
      ((S'.memH1_frameCoord_mul F .xAxis hf1).smul (gamma.2 : ℝ))
  have hΦX_u1 : ∫ q, ΦX q * S'.u1 q = 0 := by
    have hi0 := (S'.memH1_frameCoord_mul F .xAxis hf0).integrable_mul hf0
    have hi1 := (S'.memH1_frameCoord_mul F .xAxis hf1).integrable_mul hf0
    have heq : (fun q : Plane => ΦX q * S'.u1 q) =
        fun q => (gamma.1 : ℝ) * (S'.frameCoord F .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) +
          (gamma.2 : ℝ) * (S'.frameCoord F .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) := by
      ext q; dsimp only [ΦX, φX0, φX1]; simp only [modeFun_zero]; ring
    have hi0' : Integrable (fun q => S'.frameCoord F .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) :=
      hi0.congr (ae_of_all _ (fun q => by dsimp only; ring))
    have hi1' : Integrable (fun q => S'.frameCoord F .xAxis q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) :=
      hi1.congr (ae_of_all _ (fun q => by dsimp only; ring))
    rw [heq, integral_add_fn (hi0'.const_mul _) (hi1'.const_mul _),
      integral_const_mul, integral_const_mul,
      ← S'.trueMoments_idxX1 beta F 0 0 .xAxis, ← S'.trueMoments_idxX1 beta F 0 1 .xAxis]
    exact he3
  have hΦX_u2 : ∫ q, ΦX q * S'.u2 q = p := by
    have hi0 := (S'.memH1_frameCoord_mul F .xAxis hf0).integrable_mul S'.memH1_u2
    have hi1 := (S'.memH1_frameCoord_mul F .xAxis hf1).integrable_mul S'.memH1_u2
    have heq : (fun q : Plane => ΦX q * S'.u2 q) =
        fun q => (gamma.1 : ℝ) * (φX0 q * S'.u2 q) + (gamma.2 : ℝ) * (φX1 q * S'.u2 q) := by
      ext q; dsimp only [ΦX]; ring
    rw [heq, integral_add_fn (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul]
    dsimp only [φX0, φX1, p, v]
    rw [← S'.trueMoments_idxR beta F 0 .xAxis, ← S'.trueMoments_idxR beta F 1 .xAxis]
  have hrrX := S'.rayleigh_lam3_normalized hΦX ht3'
  rw [hΦX_u1, hΦX_u2] at hrrX
  have hineqX_bdd : ∀ ph : ℚ, p ≤ (ph : ℝ) →
      0 ≤ (SparseAffineForm.add (shiftedEnergyForm (F := ℝ) beta gamma .xAxis t)
        (SparseAffineForm.smul (t - x)
          (chordForm C.pLo ph
            (SparseAffineForm.add
              (SparseAffineForm.smul (gamma.1 : ℝ) (SparseAffineForm.ofVar (idxR ⟨0, by decide⟩ .xAxis)))
              (SparseAffineForm.smul (gamma.2 : ℝ) (SparseAffineForm.ofVar (idxR ⟨1, by decide⟩ .xAxis))))))).eval v := by
    intro ph hph
    have he := S'.shiftedEnergyForm_eval_trueMoments hbeta F gamma .xAxis t
    have hch := chord_ge_sq hpLo hph
    have hmul := mul_le_mul_of_nonneg_left hch htx_pos.le
    rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
        show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
    simp only [chordForm, SparseAffineForm.eval_add, SparseAffineForm.eval_sub, SparseAffineForm.eval_smul,
      SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
    dsimp only [ΦX, dΦX, φX0, φX1, dφX0, dφX1, x, p, v] at hrrX he hmul ⊢
    linarith
  have hineqX_tail : 0 ≤ (shiftedEnergyForm (F := ℝ) beta gamma .xAxis x).eval v := by
    have hp_cs : p ^ 2 ≤ ∫ q, (ΦX q) ^ 2 := by
      have hcs := sq_integral_mul_le hΦX.aestronglyMeasurable_val S'.memH1_u2.aestronglyMeasurable_val
        hΦX.integrable_sq S'.memH1_u2.integrable_sq
      rw [hΦX_u2, S'.norm_sq_u2, mul_one] at hcs
      exact hcs
    have hmul := mul_le_mul_of_nonneg_left hp_cs htx_pos.le
    have he := S'.shiftedEnergyForm_eval_trueMoments hbeta F gamma .xAxis x
    dsimp only [ΦX, dΦX, φX0, φX1, dφX0, dφX1, x, v] at hrrX he hmul ⊢
    linarith
  -- (3) Trial function `f_1` giving `(W)`
  have hineqW :
      0 ≤ (SparseAffineForm.add
        (SparseAffineForm.add
          (SparseAffineForm.smul (t - 1) (chordForm C.mLo C.mHi (SparseAffineForm.ofVar idxM)))
          (SparseAffineForm.smul (t - x) (chordForm C.cLo C.cHi (SparseAffineForm.ofVar idxC))))
        (SparseAffineForm.ofConst (((traceFactor beta ⟨1, by decide⟩ ⟨1, by decide⟩ : ℚ) : ℝ) - t))).eval v := by
    have hrrW := S'.rayleigh_lam3_normalized hf1 ht3'
    have he11 := (S'.mode_grad_integrals hbeta F 1 1 .xAxis .xAxis).1
    have hnorm1 : ∫ q, S'.modeFun beta 1 q * S'.modeFun beta 1 q = 1 := by
      rw [← S'.modeFun_norm_sq hbeta 1]; congr 1; ext q; ring
    rw [hnorm1, mul_one] at he11
    have hf1_u1 : ∫ q, S'.modeFun beta 1 q * S'.u1 q = m := by
      dsimp only [m, v]
      rw [S'.trueMoments_idxM]
      simp only [modeFun_zero]
      congr 1; ext q; ring
    have hf1_u2 : ∫ q, S'.modeFun beta 1 q * S'.u2 q = c := rfl
    rw [he11, S'.modeFun_norm_sq hbeta 1, hf1_u1, hf1_u2] at hrrW
    have hm_ch := mul_le_mul_of_nonneg_left (chord_ge_sq hmLo hmHi) ht1_pos.le
    have hc_ch := mul_le_mul_of_nonneg_left (chord_ge_sq hcLo hcHi) htx_pos.le
    rw [show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
    simp only [chordForm, SparseAffineForm.eval_add, SparseAffineForm.eval_sub, SparseAffineForm.eval_smul,
      SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
    dsimp only [m, c, x] at hrrW hm_ch hc_ch ⊢
    linarith
  -- (4) Assemble `SatisfiesRelaxedSystem`
  refine ⟨hpsd.1, hpsd.2.1, hpsd.2.2, ?_, ?_⟩
  · intro l
    fin_cases l <;>
      dsimp only [buildRelaxedSystem] <;>
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl] <;>
      simp only [SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar]
    · exact he1
    · exact he2
    · exact he3
  · intro form hmem
    dsimp only [buildRelaxedSystem] at hmem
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

end DirichletFirst3Spectrum

end

end TruthMines.DirichletEigenvalueRatioBounds

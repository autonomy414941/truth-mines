module

public import TruthMines.Results.VacuumBlackLensNonexistence.DegenerateHorizon
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
public import TruthMines.Core.Analysis.MatrixSmoothness.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 2(a): Smooth 5D vacuum Gaussian-null collar to `NHMetric.VacuumHorizonData`

This module closes Bridge 2(a) of the smooth `C^∞` degenerate-horizon reduction:

1. **`C²` convergence of `ricci5`** (`ricci5_tendsto_of_c2`): if a one-parameter family of
   circular 5D metrics `g δ` converges through second `rate5`-derivatives to `g₀` at `p` as
   `δ → 0⁺` with `(g₀ p).det ≠ 0`, then `ricci5 (g δ) p i j → ricci5 g₀ p i j`.
2. **Scaled monomial `C²` limit** (`tendsto_c2_scaled_monomial`): for any `ContDiffAt ℝ 2 H (0, σ)`
   and `n : ℕ`, `q.1 ^ n * H (δ * q.1, q.2)` converges in `C²` at `(r, σ)` to `q.1 ^ n * H (0, q.2)`
   as `δ → 0⁺`.
3. **Circular Ricci pullback** (`ricci5_pullback_circular`): specializes
   `TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci_pullback_c3` to `C³` circular
   coordinate changes `(r, σ) ↦ (λ(r, σ), s(σ))`.
4. **Smooth Gaussian-null collar → `NHMetric.VacuumHorizonData`** (`SmoothGaussianNullCollar.vacuumHorizonData`):
   starting from a smooth 5D pure-vacuum circular Gaussian-null collar in proper meridian
   coordinate `s ∈ [0, L]`, constructs `Γ(s) = exp(-∫₀ˢ h_s(0, u) du)`, reparametrizes to
   `σ(s) = ∫₀ˢ √(β(0, u) det f(0, u)) du` (achieving the `g_{σσ} = (detL σ)⁻¹` gauge), derives
   the pole boundary conditions and integrability of `(D_H Γ')'` and `(D_H (vᵀ λ v)')'`, passes
   to the `δ → 0⁺` `C²`-limit of `scaleMetric δ` to prove `ricci5 M.metric (r, σ) = 0` for all
   `r : ℝ` and `σ ∈ (0, σ₁)`, and deduces horizon constancy of `k = Γ a₀ ≠ 0` and strict
   positivity `C₀² = -A₀ = Γ D₀ > 0` (`D₀ > 0` uniformly on `[0, L]`).
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian

/-! ## Section 1: `rate5` calculus and `C²`-convergence of `ricci5` -/

lemma rate5_eq_fderiv_dir (a : Slot5) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rate5 a f p =
      if a = 1 then fderiv ℝ f p (1, 0)
      else if a = 2 then fderiv ℝ f p (0, 1)
      else 0 := by
  fin_cases a <;> simp [rate5]

lemma rate5_const (a : Slot5) (c : ℝ) (p : ℝ × ℝ) :
    rate5 a (fun _ => c) p = 0 := by
  fin_cases a <;> simp [rate5]

lemma rate5_congr_nhds (a : Slot5) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) :
    rate5 a f p = rate5 a g p := by
  fin_cases a <;> simp [rate5, h.fderiv_eq]

lemma rate5_add (a : Slot5) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    rate5 a (fun q => f q + g q) p = rate5 a f p + rate5 a g p := by
  fin_cases a
  · simp [rate5]
  · change fderiv ℝ (fun q => f q + g q) p (1, 0) = _
    rw [fderiv_fun_add hf hg]; rfl
  · change fderiv ℝ (fun q => f q + g q) p (0, 1) = _
    rw [fderiv_fun_add hf hg]; rfl
  · simp [rate5]
  · simp [rate5]

lemma rate5_sub (a : Slot5) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    rate5 a (fun q => f q - g q) p = rate5 a f p - rate5 a g p := by
  fin_cases a
  · simp [rate5]
  · change fderiv ℝ (fun q => f q - g q) p (1, 0) = _
    rw [fderiv_fun_sub hf hg]; rfl
  · change fderiv ℝ (fun q => f q - g q) p (0, 1) = _
    rw [fderiv_fun_sub hf hg]; rfl
  · simp [rate5]
  · simp [rate5]

lemma rate5_mul (a : Slot5) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    rate5 a (fun q => f q * g q) p = rate5 a f p * g p + f p * rate5 a g p := by
  fin_cases a
  · simp [rate5]
  · change fderiv ℝ (fun q => f q * g q) p (1, 0) =
        fderiv ℝ f p (1, 0) * g p + f p * fderiv ℝ g p (1, 0)
    rw [fderiv_fun_mul hf hg]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  · change fderiv ℝ (fun q => f q * g q) p (0, 1) =
        fderiv ℝ f p (0, 1) * g p + f p * fderiv ℝ g p (0, 1)
    rw [fderiv_fun_mul hf hg]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  · simp [rate5]
  · simp [rate5]

lemma rate5_const_smul (a : Slot5) (c : ℝ) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    rate5 a (fun q => c * f q) p = c * rate5 a f p := by
  rw [rate5_mul a (differentiableAt_const c) hf, rate5_const, zero_mul, zero_add]

lemma rate5_sum {α : Type*} (a : Slot5) (s : Finset α) {f : α → ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) p) :
    rate5 a (fun q => ∑ k ∈ s, f k q) p = ∑ k ∈ s, rate5 a (f k) p := by
  fin_cases a
  · simp [rate5]
  · change fderiv ℝ (fun q => ∑ k ∈ s, f k q) p (1, 0) = _
    rw [fderiv_fun_sum hf]; simp [rate5]
  · change fderiv ℝ (fun q => ∑ k ∈ s, f k q) p (0, 1) = _
    rw [fderiv_fun_sum hf]; simp [rate5]
  · simp [rate5]
  · simp [rate5]

lemma rate5_contDiffAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1) f p) (a : Slot5) :
    ContDiffAt ℝ m (rate5 a f) p := by
  fin_cases a
  · exact contDiffAt_const
  · exact (hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiffAt_const
  · exact (hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const

/-- Exact derivative formula for an inverse matrix entry under `rate5`:
`rate5 b (G⁻¹)_{ak} = - ∑ m n, (G⁻¹)_{am} (rate5 b G_{mn}) (G⁻¹)_{nk}`. -/
lemma rate5_inv_entry {G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ} {p : ℝ × ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun q => G q i j) p) (hdet : (G p).det ≠ 0)
    (b a k : Slot5) :
    rate5 b (fun q => (G q)⁻¹ a k) p =
      -∑ m : Slot5, ∑ n : Slot5,
        (G p)⁻¹ a m * rate5 b (fun q => G q m n) p * (G p)⁻¹ n k := by
  have hdet_ev : ∀ᶠ q in 𝓝 p, (G q).det ≠ 0 :=
    (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_det hG).continuousAt.eventually_ne hdet
  have hG_diff : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) p := fun i j =>
    (hG i j).differentiableAt one_ne_zero
  have hinv_diff : ∀ i j, DifferentiableAt ℝ (fun q => (G q)⁻¹ i j) p := fun i j =>
    (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry hG hdet i j).differentiableAt
      one_ne_zero
  have hrow : ∀ m : Slot5,
      ∑ n : Slot5, (rate5 b (fun q => G q m n) p * (G p)⁻¹ n k +
        G p m n * rate5 b (fun q => (G q)⁻¹ n k) p) = 0 := by
    intro m
    have hev : (fun q => ∑ n : Slot5, G q m n * (G q)⁻¹ n k) =ᶠ[𝓝 p]
        fun _ => (1 : Matrix Slot5 Slot5 ℝ) m k := by
      filter_upwards [hdet_ev] with q hq
      have hmul := Matrix.mul_nonsing_inv (G q) (isUnit_iff_ne_zero.mpr hq)
      exact congrFun (congrFun hmul m) k
    have h0 : rate5 b (fun q => ∑ n : Slot5, G q m n * (G q)⁻¹ n k) p = 0 := by
      rw [rate5_congr_nhds b hev, rate5_const]
    have hprod_d : ∀ n : Slot5, DifferentiableAt ℝ (fun q => G q m n * (G q)⁻¹ n k) p :=
      fun n => (hG_diff m n).mul (hinv_diff n k)
    rw [rate5_sum b Finset.univ (fun n _ => hprod_d n)] at h0
    simpa [rate5_mul b (hG_diff m _) (hinv_diff _ k)] using h0
  have hcomb :
      ∑ m : Slot5, (G p)⁻¹ a m *
        (∑ n : Slot5, (rate5 b (fun q => G q m n) p * (G p)⁻¹ n k +
          G p m n * rate5 b (fun q => (G q)⁻¹ n k) p)) = 0 := by
    simp [hrow]
  have hinv_mul : ∀ n : Slot5, ∑ m : Slot5, (G p)⁻¹ a m * G p m n = (1 : Matrix Slot5 Slot5 ℝ) a n := by
    intro n
    have hmul := Matrix.nonsing_inv_mul (G p) (isUnit_iff_ne_zero.mpr hdet)
    exact congrFun (congrFun hmul a) n
  have hsplit :
      (∑ m : Slot5, (G p)⁻¹ a m *
        (∑ n : Slot5, (rate5 b (fun q => G q m n) p * (G p)⁻¹ n k +
          G p m n * rate5 b (fun q => (G q)⁻¹ n k) p))) =
      (∑ m : Slot5, ∑ n : Slot5, (G p)⁻¹ a m * rate5 b (fun q => G q m n) p * (G p)⁻¹ n k) +
      rate5 b (fun q => (G q)⁻¹ a k) p := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    · rw [Finset.sum_comm]
      have hterm : ∀ n : Slot5,
          ∑ m : Slot5, (G p)⁻¹ a m * (G p m n * rate5 b (fun q => (G q)⁻¹ n k) p) =
          (1 : Matrix Slot5 Slot5 ℝ) a n * rate5 b (fun q => (G q)⁻¹ n k) p := by
        intro n
        calc ∑ m : Slot5, (G p)⁻¹ a m * (G p m n * rate5 b (fun q => (G q)⁻¹ n k) p)
            = (∑ m : Slot5, (G p)⁻¹ a m * G p m n) * rate5 b (fun q => (G q)⁻¹ n k) p := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = _ := by rw [hinv_mul n]
      simp only [hterm, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
  linarith

lemma differentiableAt_christoffel_rate5 {G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ} {p : ℝ × ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun q => G q i j) p) (hdet : (G p).det ≠ 0)
    (a i j : Slot5) :
    DifferentiableAt ℝ (fun q => Coordinate.christoffel rate5 G q a i j) p := by
  have hG1 : ∀ u v, ContDiffAt ℝ 1 (fun q => G q u v) p := fun u v => (hG u v).of_le (by norm_num)
  have hinv_d : ∀ u v, DifferentiableAt ℝ (fun q => (G q)⁻¹ u v) p := fun u v =>
    (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry hG1 hdet u v).differentiableAt
      one_ne_zero
  have hr_d : ∀ c u v, DifferentiableAt ℝ (rate5 c (fun q => G q u v)) p := fun c u v =>
    (rate5_contDiffAt (m := 1) (hG u v) c).differentiableAt one_ne_zero
  have hterm : ∀ k : Slot5, DifferentiableAt ℝ
      (fun q => (G q)⁻¹ a k * (rate5 i (fun y => G y j k) q + rate5 j (fun y => G y i k) q -
        rate5 k (fun y => G y i j) q)) p :=
    fun k => (hinv_d a k).mul (((hr_d i j k).add (hr_d j i k)).sub (hr_d k i j))
  have hsum : DifferentiableAt ℝ
      (fun q => ∑ k : Slot5, (G q)⁻¹ a k * (rate5 i (fun y => G y j k) q +
        rate5 j (fun y => G y i k) q - rate5 k (fun y => G y i j) q)) p :=
    DifferentiableAt.fun_sum fun k _ => hterm k
  unfold Coordinate.christoffel
  exact (differentiableAt_const (1 / 2 : ℝ)).mul hsum

/-- Explicit algebraic expansion of `rate5 b (christoffel rate5 G · a i j) p` in terms of
`G⁻¹`, `rate5 G`, and `rate5 (rate5 G)`. -/
lemma rate5_christoffel {G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ} {p : ℝ × ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun q => G q i j) p) (hdet : (G p).det ≠ 0)
    (b a i j : Slot5) :
    rate5 b (fun q => Coordinate.christoffel rate5 G q a i j) p =
      (1 / 2 : ℝ) * ∑ k : Slot5,
        ((-∑ m : Slot5, ∑ n : Slot5,
            (G p)⁻¹ a m * rate5 b (fun q => G q m n) p * (G p)⁻¹ n k) *
          (rate5 i (fun q => G q j k) p + rate5 j (fun q => G q i k) p -
            rate5 k (fun q => G q i j) p) +
         (G p)⁻¹ a k *
          (rate5 b (fun q => rate5 i (fun z => G z j k) q) p +
           rate5 b (fun q => rate5 j (fun z => G z i k) q) p -
           rate5 b (fun q => rate5 k (fun z => G z i j) q) p)) := by
  have hG1 : ∀ u v, ContDiffAt ℝ 1 (fun q => G q u v) p := fun u v => (hG u v).of_le (by norm_num)
  have hinv_d : ∀ u v, DifferentiableAt ℝ (fun q => (G q)⁻¹ u v) p := fun u v =>
    (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry hG1 hdet u v).differentiableAt
      one_ne_zero
  have hr_d : ∀ c u v, DifferentiableAt ℝ (rate5 c (fun q => G q u v)) p := fun c u v =>
    (rate5_contDiffAt (m := 1) (hG u v) c).differentiableAt one_ne_zero
  have hadd_d : ∀ k : Slot5, DifferentiableAt ℝ
      (fun q => rate5 i (fun y => G y j k) q + rate5 j (fun y => G y i k) q) p :=
    fun k => (hr_d i j k).add (hr_d j i k)
  have hsub_d : ∀ k : Slot5, DifferentiableAt ℝ
      (fun q => rate5 i (fun y => G y j k) q + rate5 j (fun y => G y i k) q -
        rate5 k (fun y => G y i j) q) p :=
    fun k => (hadd_d k).sub (hr_d k i j)
  have hterm_d : ∀ k : Slot5, DifferentiableAt ℝ
      (fun q => (G q)⁻¹ a k * (rate5 i (fun y => G y j k) q + rate5 j (fun y => G y i k) q -
        rate5 k (fun y => G y i j) q)) p :=
    fun k => (hinv_d a k).mul (hsub_d k)
  have hsum_d : DifferentiableAt ℝ
      (fun q => ∑ k : Slot5, (G q)⁻¹ a k * (rate5 i (fun y => G y j k) q +
        rate5 j (fun y => G y i k) q - rate5 k (fun y => G y i j) q)) p :=
    DifferentiableAt.fun_sum fun k _ => hterm_d k
  unfold Coordinate.christoffel
  rw [rate5_const_smul b (1 / 2 : ℝ) hsum_d]
  congr 1
  rw [rate5_sum b Finset.univ (fun k _ => hterm_d k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rate5_mul b (hinv_d a k) (hsub_d k),
    rate5_inv_entry hG1 hdet b a k,
    rate5_sub b (hadd_d k) (hr_d k i j),
    rate5_add b (hr_d i j k) (hr_d j i k)]

lemma tendsto_matrix_inv_entry {α : Type*} {l : Filter α}
    {M : α → Matrix Slot5 Slot5 ℝ} {M₀ : Matrix Slot5 Slot5 ℝ}
    (hM : ∀ i j, Tendsto (fun x => M x i j) l (𝓝 (M₀ i j)))
    (hdet : M₀.det ≠ 0) (a b : Slot5) :
    Tendsto (fun x => (M x)⁻¹ a b) l (𝓝 (M₀⁻¹ a b)) := by
  have hdet_lim : Tendsto (fun x => (M x).det) l (𝓝 M₀.det) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact tendsto_finsetSum _ fun σ _ =>
      tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => hM (σ i) i)
  have hadj_lim : Tendsto (fun x => (M x).adjugate a b) l (𝓝 (M₀.adjugate a b)) := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine tendsto_finsetSum _ fun σ _ =>
      tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)
    by_cases h : σ i = b
    · simp only [h, Matrix.updateRow_self]; exact tendsto_const_nhds
    · simp only [Matrix.updateRow_ne h]; exact hM (σ i) i
  have hdiv : Tendsto (fun x => (M x).adjugate a b / (M x).det) l (𝓝 (M₀.adjugate a b / M₀.det)) :=
    hadj_lim.div hdet_lim hdet
  have htarget : M₀⁻¹ a b = M₀.adjugate a b / M₀.det := by
    simp [Matrix.inv_def, Ring.inverse_eq_inv', div_eq_inv_mul]
  rw [htarget]
  refine hdiv.congr fun x => ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv', div_eq_inv_mul]

/-- **`C²`-convergence theorem for `ricci5`**: if a family of circular 5D metrics `g δ`
converges through second `rate5`-derivatives to `g₀` at `p` along a filter `l` with
`(g₀ p).det ≠ 0`, then `ricci5 (g δ) p i j → ricci5 g₀ p i j`. -/
theorem ricci5_tendsto_of_c2 {α : Type*} {l : Filter α}
    (g : α → ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (g₀ : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (p : ℝ × ℝ)
    (hdet₀ : (g₀ p).det ≠ 0)
    (hc2₀ : ∀ i j, ContDiffAt ℝ 2 (fun q => g₀ q i j) p)
    (hev : ∀ᶠ x in l, (g x p).det ≠ 0 ∧ ∀ i j, ContDiffAt ℝ 2 (fun q => g x q i j) p)
    (h0 : ∀ i j, Tendsto (fun x => g x p i j) l (𝓝 (g₀ p i j)))
    (h1 : ∀ a i j, Tendsto (fun x => rate5 a (fun q => g x q i j) p) l
      (𝓝 (rate5 a (fun q => g₀ q i j) p)))
    (h2 : ∀ b a i j, Tendsto (fun x => rate5 b (fun q => rate5 a (fun z => g x z i j) q) p) l
      (𝓝 (rate5 b (fun q => rate5 a (fun z => g₀ z i j) q) p)))
    (i j : Slot5) :
    Tendsto (fun x => ricci5 (g x) p i j) l (𝓝 (ricci5 g₀ p i j)) := by
  have hinv : ∀ a b, Tendsto (fun x => (g x p)⁻¹ a b) l (𝓝 ((g₀ p)⁻¹ a b)) :=
    fun a b => tendsto_matrix_inv_entry h0 hdet₀ a b
  have hΓ : ∀ a u v, Tendsto (fun x => Coordinate.christoffel rate5 (g x) p a u v) l
      (𝓝 (Coordinate.christoffel rate5 g₀ p a u v)) := by
    intro a u v
    unfold Coordinate.christoffel
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ =>
      (hinv a k).mul (((h1 u v k).add (h1 v u k)).sub (h1 k u v)))
  have hdΓ : ∀ b a u v,
      Tendsto (fun x => rate5 b (fun q => Coordinate.christoffel rate5 (g x) q a u v) p) l
        (𝓝 (rate5 b (fun q => Coordinate.christoffel rate5 g₀ q a u v) p)) := by
    intro b a u v
    rw [rate5_christoffel hc2₀ hdet₀ b a u v]
    have hlim :
        Tendsto (fun x =>
          (1 / 2 : ℝ) * ∑ k : Slot5,
            ((-∑ m : Slot5, ∑ n : Slot5,
                (g x p)⁻¹ a m * rate5 b (fun q => g x q m n) p * (g x p)⁻¹ n k) *
              (rate5 u (fun q => g x q v k) p + rate5 v (fun q => g x q u k) p -
                rate5 k (fun q => g x q u v) p) +
             (g x p)⁻¹ a k *
              (rate5 b (fun q => rate5 u (fun z => g x z v k) q) p +
               rate5 b (fun q => rate5 v (fun z => g x z u k) q) p -
               rate5 b (fun q => rate5 k (fun z => g x z u v) q) p))) l
          (𝓝 ((1 / 2 : ℝ) * ∑ k : Slot5,
            ((-∑ m : Slot5, ∑ n : Slot5,
                (g₀ p)⁻¹ a m * rate5 b (fun q => g₀ q m n) p * (g₀ p)⁻¹ n k) *
              (rate5 u (fun q => g₀ q v k) p + rate5 v (fun q => g₀ q u k) p -
                rate5 k (fun q => g₀ q u v) p) +
             (g₀ p)⁻¹ a k *
              (rate5 b (fun q => rate5 u (fun z => g₀ z v k) q) p +
               rate5 b (fun q => rate5 v (fun z => g₀ z u k) q) p -
               rate5 b (fun q => rate5 k (fun z => g₀ z u v) q) p)))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ =>
        (((tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n _ =>
            ((hinv a m).mul (h1 b m n)).mul (hinv n k)).neg).mul
          (((h1 u v k).add (h1 v u k)).sub (h1 k u v))).add
        ((hinv a k).mul (((h2 b u v k).add (h2 b v u k)).sub (h2 b k u v))))
    refine hlim.congr' ?_
    filter_upwards [hev] with x hx
    exact (rate5_christoffel hx.2 hx.1 b a u v).symm
  unfold ricci5 Coordinate.ricci Coordinate.riemann
  exact tendsto_finsetSum _ fun a _ =>
    ((hdΓ a a j i).sub (hdΓ j a a i)).add
      (tendsto_finsetSum _ fun k _ => ((hΓ a a k).mul (hΓ k j i)).sub ((hΓ a j k).mul (hΓ k a i)))

/-! ## Section 2: `C²`-limit of scaled monomials `r^n H(δ r, σ)` and translation invariance -/

private lemma contDiffAt_scale_comp {H : ℝ × ℝ → ℝ} {r σ : ℝ}
    (hH : ContDiffAt ℝ 2 H (0, σ)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fun q : ℝ × ℝ => H (δ * q.1, q.2)) (r, σ) := by
  have hopen : ∀ᶠ z in 𝓝 ((0 : ℝ), σ), ContDiffAt ℝ 2 H z := hH.eventually (by norm_num)
  have hmap : Tendsto (fun δ : ℝ => (δ * r, σ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), σ)) := by
    have h1 : Tendsto (fun δ : ℝ => δ * r) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const r
    exact h1.prodMk_nhds tendsto_const_nhds
  filter_upwards [hmap.eventually hopen] with δ hδ
  have hL : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (δ * q.1, q.2)) (r, σ) :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd
  exact hδ.comp (r, σ) hL

private lemma rate5_scale_comp {H : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {δ : ℝ}
    (hH : DifferentiableAt ℝ H (δ * q.1, q.2)) (a : Slot5) :
    rate5 a (fun z => H (δ * z.1, z.2)) q = scaleFactor δ a * rate5 a H (δ * q.1, q.2) :=
  rate5_comp_scale H q hH a

private lemma rate5_pow_fst (n : ℕ) (a : Slot5) (q : ℝ × ℝ) :
    rate5 a (fun z : ℝ × ℝ => z.1 ^ n) q =
      if a = 1 then (n : ℝ) * q.1 ^ (n - 1) else 0 := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ n)
      (((n : ℝ) * q.1 ^ (n - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have hp := (hasDerivAt_pow n q.1).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ))
    have hsm : ((n : ℝ) * q.1 ^ (n - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ ((n : ℝ) * q.1 ^ (n - 1)) ∘SL
          ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v => by simp [mul_comm]
    rwa [hsm]
  fin_cases a
  · simp [rate5]
  · change fderiv ℝ (fun z : ℝ × ℝ => z.1 ^ n) q (1, 0) = _
    rw [h1.fderiv]; simp
  · change fderiv ℝ (fun z : ℝ × ℝ => z.1 ^ n) q (0, 1) = _
    rw [h1.fderiv]; simp
  · simp [rate5]
  · simp [rate5]

/-- For any `C²` function `H` near `(0, σ)` and any `n : ℕ`, the rescaled monomial family
`F δ (r, σ) = r ^ n * H (δ * r, σ)` converges through second `rate5`-derivatives at `(r, σ)` to
`F₀ (r, σ) = r ^ n * H (0, σ)` as `δ → 0⁺`. -/
theorem tendsto_c2_scaled_monomial (n : ℕ) {H : ℝ × ℝ → ℝ} {r σ : ℝ}
    (hH : ContDiffAt ℝ 2 H (0, σ)) :
    let F : ℝ → ℝ × ℝ → ℝ := fun δ q => q.1 ^ n * H (δ * q.1, q.2)
    let F₀ : ℝ × ℝ → ℝ := fun q => q.1 ^ n * H (0, q.2)
    ContDiffAt ℝ 2 F₀ (r, σ) ∧
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (F δ) (r, σ)) ∧
    Tendsto (fun δ => F δ (r, σ)) (𝓝[>] 0) (𝓝 (F₀ (r, σ))) ∧
    (∀ a : Slot5, Tendsto (fun δ => rate5 a (F δ) (r, σ)) (𝓝[>] 0) (𝓝 (rate5 a F₀ (r, σ)))) ∧
    (∀ b a : Slot5, Tendsto (fun δ => rate5 b (fun q => rate5 a (F δ) q) (r, σ)) (𝓝[>] 0)
      (𝓝 (rate5 b (fun q => rate5 a F₀ q) (r, σ)))) := by
  intro F F₀
  have hH_ev : ∀ᶠ z in 𝓝 ((0 : ℝ), σ), ContDiffAt ℝ 2 H z := hH.eventually (by norm_num)
  have hδ0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun δ : ℝ => (δ * r, σ)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), σ)) := by
    have h1 : Tendsto (fun δ : ℝ => δ * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hδ0.mul_const r
    exact h1.prodMk_nhds tendsto_const_nhds
  have hδ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 H (δ * r, σ) := hmap.eventually hH_ev
  have hF₀_c2 : ContDiffAt ℝ 2 F₀ (r, σ) :=
    (contDiffAt_fst.pow n).mul (hH.comp (r, σ) (contDiffAt_const.prodMk contDiffAt_snd))
  have hF_c2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (F δ) (r, σ) := by
    filter_upwards [hδ_ev] with δ hδ
    exact (contDiffAt_fst.pow n).mul
      (hδ.comp (r, σ) ((contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd))
  have h1_eq : ∀ (δ : ℝ) (a : Slot5), ContDiffAt ℝ 2 H (δ * r, σ) →
      (fun q => rate5 a (F δ) q) =ᶠ[𝓝 (r, σ)]
      (fun q => (if a = 1 then (n : ℝ) * q.1 ^ (n - 1) else 0) * H (δ * q.1, q.2) +
        q.1 ^ n * (scaleFactor δ a * rate5 a H (δ * q.1, q.2))) := by
    intro δ a hδ
    have hL_cont : ContinuousAt (fun q : ℝ × ℝ => (δ * q.1, q.2)) (r, σ) :=
      (continuous_const.mul continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
    filter_upwards [hL_cont.eventually (hδ.eventually (by norm_num))] with q hq
    have hHq_d : DifferentiableAt ℝ H (δ * q.1, q.2) := hq.differentiableAt (by norm_num)
    have hcomp_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => H (δ * z.1, z.2)) q :=
      hHq_d.comp q ((differentiableAt_const δ |>.mul differentiableAt_fst).prodMk differentiableAt_snd)
    have hpow_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1 ^ n) q := differentiableAt_fst.pow n
    change rate5 a (fun z => z.1 ^ n * H (δ * z.1, z.2)) q = _
    rw [rate5_mul a hpow_d hcomp_d, rate5_pow_fst, rate5_scale_comp hHq_d]
  have h1_0 : ∀ a : Slot5,
      (fun q => rate5 a F₀ q) =ᶠ[𝓝 (r, σ)]
      (fun q => (if a = 1 then (n : ℝ) * q.1 ^ (n - 1) else 0) * H (0, q.2) +
        q.1 ^ n * (if a = 2 then rate5 2 H (0, q.2) else 0)) := by
    intro a
    have hL_cont : ContinuousAt (fun q : ℝ × ℝ => ((0 : ℝ), q.2)) (r, σ) :=
      continuousAt_const.prodMk continuous_snd.continuousAt
    filter_upwards [hL_cont.eventually hH_ev] with q hq
    have hHq_d : DifferentiableAt ℝ H (0, q.2) := hq.differentiableAt (by norm_num)
    have hcomp_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => H (0, z.2)) q :=
      hHq_d.comp q (differentiableAt_const (0 : ℝ) |>.prodMk differentiableAt_snd)
    have hpow_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1 ^ n) q := differentiableAt_fst.pow n
    change rate5 a (fun z => z.1 ^ n * H (0, z.2)) q = _
    rw [rate5_mul a hpow_d hcomp_d, rate5_pow_fst]
    congr 2
    have hsc := rate5_scale_comp (δ := 0) (H := H) (q := q) (by simpa using hHq_d) a
    have hfun : (fun z : ℝ × ℝ => H ((0 : ℝ) * z.1, z.2)) = fun z => H (0, z.2) := by
      ext z; simp
    rw [hfun] at hsc
    rw [hsc]
    fin_cases a <;> simp [scaleFactor, rate5]
  have hscale_lim : ∀ a : Slot5,
      Tendsto (fun δ : ℝ => scaleFactor δ a * rate5 a H (δ * r, σ)) (𝓝[>] 0)
        (𝓝 (if a = 2 then rate5 2 H (0, σ) else 0)) := by
    intro a
    have hc_a : ContinuousAt (rate5 a H) (0, σ) :=
      (rate5_contDiffAt (m := 1) hH a).continuousAt
    fin_cases a
    · simp [rate5]
    · simp only [scaleFactor, Fin.isValue]
      have hlim := hδ0.mul (hc_a.tendsto.comp hmap)
      simpa using hlim
    · simp only [scaleFactor, one_mul, Fin.isValue]
      exact hc_a.tendsto.comp hmap
    · simp [rate5]
    · simp [rate5]
  refine ⟨hF₀_c2, hF_c2, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.mul (hH.continuousAt.tendsto.comp hmap)
  · intro a
    have h0at : rate5 a F₀ (r, σ) =
        (if a = 1 then (n : ℝ) * r ^ (n - 1) else 0) * H (0, σ) +
          r ^ n * (if a = 2 then rate5 2 H (0, σ) else 0) := (h1_0 a).self_of_nhds
    rw [h0at]
    have hlim : Tendsto (fun δ : ℝ =>
        (if a = 1 then (n : ℝ) * r ^ (n - 1) else 0) * H (δ * r, σ) +
          r ^ n * (scaleFactor δ a * rate5 a H (δ * r, σ))) (𝓝[>] 0)
        (𝓝 ((if a = 1 then (n : ℝ) * r ^ (n - 1) else 0) * H (0, σ) +
          r ^ n * (if a = 2 then rate5 2 H (0, σ) else 0))) :=
      (tendsto_const_nhds.mul (hH.continuousAt.tendsto.comp hmap)).add
        (tendsto_const_nhds.mul (hscale_lim a))
    refine hlim.congr' ?_
    filter_upwards [hδ_ev] with δ hδ
    exact ((h1_eq δ a hδ).self_of_nhds).symm
  · intro b a
    -- Evaluate `rate5 b` on the local expansion of `rate5 a (F δ)` and `rate5 a F₀`.
    have hH2_cont : ∀ c d : Slot5, ContinuousAt (rate5 c (rate5 d H)) (0, σ) := fun c d =>
      (rate5_contDiffAt (m := 0) (rate5_contDiffAt (m := 1) hH d) c).continuousAt
    have h2_0 : rate5 b (fun q => rate5 a F₀ q) (r, σ) =
        (if a = 1 then
          (if b = 1 then (n : ℝ) * ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) else 0) * H (0, σ) +
          ((n : ℝ) * r ^ (n - 1)) * (if b = 2 then rate5 2 H (0, σ) else 0)
         else 0) +
        ((if b = 1 then (n : ℝ) * r ^ (n - 1) else 0) * (if a = 2 then rate5 2 H (0, σ) else 0) +
         r ^ n * (if a = 2 then (if b = 2 then rate5 2 (rate5 2 H) (0, σ) else 0) else 0)) := by
      rw [rate5_congr_nhds b (h1_0 a)]
      have h0L_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((0 : ℝ), q.2)) (r, σ) :=
        (differentiableAt_const (0 : ℝ)).prodMk differentiableAt_snd
      have hH0_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => H (0, q.2)) (r, σ) :=
        DifferentiableAt.comp (r, σ) (hH.differentiableAt (by norm_num)) h0L_d
      have hH20_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => rate5 2 H (0, q.2)) (r, σ) :=
        DifferentiableAt.comp (g := rate5 2 H) (r, σ)
          ((rate5_contDiffAt (m := 1) hH 2).differentiableAt one_ne_zero) h0L_d
      have hpow1_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 ^ (n - 1)) (r, σ) :=
        differentiableAt_fst.pow (n - 1)
      have hnpow1_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => (n : ℝ) * q.1 ^ (n - 1)) (r, σ) :=
        (differentiableAt_const (n : ℝ)).mul hpow1_d
      have hpow_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 ^ n) (r, σ) :=
        differentiableAt_fst.pow n
      have hterm1_d : DifferentiableAt ℝ
          (fun q : ℝ × ℝ => (if a = 1 then (n : ℝ) * q.1 ^ (n - 1) else 0) * H (0, q.2)) (r, σ) := by
        by_cases ha : a = 1
        · simp only [ha, ↓reduceIte]; exact hnpow1_d.mul hH0_d
        · simp only [ha, ↓reduceIte, zero_mul]; exact differentiableAt_const (0 : ℝ)
      have hterm2_d : DifferentiableAt ℝ
          (fun q : ℝ × ℝ => q.1 ^ n * (if a = 2 then rate5 2 H (0, q.2) else 0)) (r, σ) := by
        by_cases ha : a = 2
        · simp only [ha, ↓reduceIte]; exact hpow_d.mul hH20_d
        · simp only [ha, ↓reduceIte, mul_zero]; exact differentiableAt_const (0 : ℝ)
      rw [rate5_add b hterm1_d hterm2_d]
      have hr_zero_comp : ∀ (G : ℝ × ℝ → ℝ), DifferentiableAt ℝ G (0, σ) →
          rate5 b (fun q => G (0, q.2)) (r, σ) = if b = 2 then rate5 2 G (0, σ) else 0 := by
        intro G hG
        have hsc := rate5_scale_comp (δ := 0) (H := G) (q := (r, σ)) (by simpa using hG) b
        have hfun : (fun z : ℝ × ℝ => G ((0 : ℝ) * z.1, z.2)) = fun z => G (0, z.2) := by
          ext z; simp
        rw [hfun] at hsc; rw [hsc]
        fin_cases b <;> simp [scaleFactor, rate5]
      congr 1
      · by_cases ha : a = 1
        · simp only [ha, ↓reduceIte]
          rw [rate5_mul b hnpow1_d hH0_d,
            rate5_const_smul b _ hpow1_d, rate5_pow_fst,
            hr_zero_comp H (hH.differentiableAt (by norm_num))]
          by_cases hb : b = 1
          · simp only [hb, ↓reduceIte]; ring
          · simp only [hb, ↓reduceIte, mul_zero]
        · simp only [ha, ↓reduceIte, zero_mul]; exact rate5_const b 0 (r, σ)
      · by_cases ha : a = 2
        · simp only [ha, ↓reduceIte]
          rw [rate5_mul b hpow_d hH20_d, rate5_pow_fst,
            hr_zero_comp (rate5 2 H) ((rate5_contDiffAt (m := 1) hH 2).differentiableAt one_ne_zero)]
        · simp only [ha, ↓reduceIte, mul_zero, rate5_const, zero_add]
    have h2_δ : ∀ δ, ContDiffAt ℝ 2 H (δ * r, σ) →
        rate5 b (fun q => rate5 a (F δ) q) (r, σ) =
        (if a = 1 then
          (if b = 1 then (n : ℝ) * ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) else 0) * H (δ * r, σ) +
          ((n : ℝ) * r ^ (n - 1)) * (scaleFactor δ b * rate5 b H (δ * r, σ))
         else 0) +
        ((if b = 1 then (n : ℝ) * r ^ (n - 1) else 0) * (scaleFactor δ a * rate5 a H (δ * r, σ)) +
         r ^ n * (scaleFactor δ a * (scaleFactor δ b * rate5 b (rate5 a H) (δ * r, σ)))) := by
      intro δ hδ
      rw [rate5_congr_nhds b (h1_eq δ a hδ)]
      have hL_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => (δ * q.1, q.2)) (r, σ) :=
        ((differentiableAt_const δ).mul differentiableAt_fst).prodMk differentiableAt_snd
      have hH_d : DifferentiableAt ℝ H (δ * r, σ) := hδ.differentiableAt (by norm_num)
      have hHc_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => H (δ * q.1, q.2)) (r, σ) :=
        DifferentiableAt.comp (r, σ) hH_d hL_d
      have hHa_d : DifferentiableAt ℝ (rate5 a H) (δ * r, σ) :=
        (rate5_contDiffAt (m := 1) hδ a).differentiableAt one_ne_zero
      have hHac_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => rate5 a H (δ * q.1, q.2)) (r, σ) :=
        DifferentiableAt.comp (g := rate5 a H) (r, σ) hHa_d hL_d
      have hpow1_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 ^ (n - 1)) (r, σ) :=
        differentiableAt_fst.pow (n - 1)
      have hnpow1_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => (n : ℝ) * q.1 ^ (n - 1)) (r, σ) :=
        (differentiableAt_const (n : ℝ)).mul hpow1_d
      have hpow_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 ^ n) (r, σ) :=
        differentiableAt_fst.pow n
      have hscHac_d : DifferentiableAt ℝ
          (fun q : ℝ × ℝ => scaleFactor δ a * rate5 a H (δ * q.1, q.2)) (r, σ) :=
        (differentiableAt_const (scaleFactor δ a)).mul hHac_d
      have hterm1_d : DifferentiableAt ℝ
          (fun q : ℝ × ℝ => (if a = 1 then (n : ℝ) * q.1 ^ (n - 1) else 0) * H (δ * q.1, q.2)) (r, σ) := by
        by_cases ha : a = 1
        · simp only [ha, ↓reduceIte]; exact hnpow1_d.mul hHc_d
        · simp only [ha, ↓reduceIte, zero_mul]; exact differentiableAt_const (0 : ℝ)
      have hterm2_d : DifferentiableAt ℝ
          (fun q : ℝ × ℝ => q.1 ^ n * (scaleFactor δ a * rate5 a H (δ * q.1, q.2))) (r, σ) :=
        hpow_d.mul hscHac_d
      rw [rate5_add b hterm1_d hterm2_d]
      congr 1
      · by_cases ha : a = 1
        · simp only [ha, ↓reduceIte]
          rw [rate5_mul b hnpow1_d hHc_d,
            rate5_const_smul b _ hpow1_d, rate5_pow_fst,
            rate5_scale_comp hH_d b]
          by_cases hb : b = 1
          · simp only [hb, ↓reduceIte]; ring
          · simp only [hb, ↓reduceIte, mul_zero]
        · simp only [ha, ↓reduceIte, zero_mul]; exact rate5_const b 0 (r, σ)
      · rw [rate5_mul b hpow_d hscHac_d,
          rate5_pow_fst, rate5_const_smul b _ hHac_d, rate5_scale_comp hHa_d b]
    have hscale2_lim :
        Tendsto (fun δ : ℝ => scaleFactor δ a * (scaleFactor δ b * rate5 b (rate5 a H) (δ * r, σ)))
          (𝓝[>] 0) (𝓝 (if a = 2 then (if b = 2 then rate5 2 (rate5 2 H) (0, σ) else 0) else 0)) := by
      fin_cases a
      · have h0 : rate5 ⟨0, by decide⟩ H = fun _ => 0 := funext fun _ => rfl
        change Tendsto (fun δ : ℝ => scaleFactor δ ⟨0, by decide⟩ *
          (scaleFactor δ b * rate5 b (rate5 ⟨0, by decide⟩ H) (δ * r, σ))) (𝓝[>] 0) (𝓝 0)
        rw [h0]
        simp only [rate5_const, mul_zero]
        exact tendsto_const_nhds
      · fin_cases b
        · simp [rate5]
        · simp only [scaleFactor, Fin.isValue]
          have := hδ0.mul (hδ0.mul ((hH2_cont 1 1).tendsto.comp hmap))
          simpa using this
        · simp only [scaleFactor, one_mul, Fin.isValue]
          have := hδ0.mul ((hH2_cont 2 1).tendsto.comp hmap)
          simpa using this
        · simp [rate5]
        · simp [rate5]
      · fin_cases b
        · simp [rate5]
        · simp only [scaleFactor, one_mul, Fin.isValue]
          have := hδ0.mul ((hH2_cont 1 2).tendsto.comp hmap)
          simpa using this
        · simp only [scaleFactor, one_mul, Fin.isValue]
          exact (hH2_cont 2 2).tendsto.comp hmap
        · simp [rate5]
        · simp [rate5]
      · have h0 : rate5 ⟨3, by decide⟩ H = fun _ => 0 := funext fun _ => rfl
        change Tendsto (fun δ : ℝ => scaleFactor δ ⟨3, by decide⟩ *
          (scaleFactor δ b * rate5 b (rate5 ⟨3, by decide⟩ H) (δ * r, σ))) (𝓝[>] 0) (𝓝 0)
        rw [h0]
        simp only [rate5_const, mul_zero]
        exact tendsto_const_nhds
      · have h0 : rate5 ⟨4, by decide⟩ H = fun _ => 0 := funext fun _ => rfl
        change Tendsto (fun δ : ℝ => scaleFactor δ ⟨4, by decide⟩ *
          (scaleFactor δ b * rate5 b (rate5 ⟨4, by decide⟩ H) (δ * r, σ))) (𝓝[>] 0) (𝓝 0)
        rw [h0]
        simp only [rate5_const, mul_zero]
        exact tendsto_const_nhds
    rw [h2_0]
    have hlim1 :
        Tendsto (fun δ : ℝ =>
          if a = 1 then
            (if b = 1 then (n : ℝ) * ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) else 0) * H (δ * r, σ) +
            ((n : ℝ) * r ^ (n - 1)) * (scaleFactor δ b * rate5 b H (δ * r, σ))
          else 0) (𝓝[>] 0)
        (𝓝 (if a = 1 then
          (if b = 1 then (n : ℝ) * ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) else 0) * H (0, σ) +
          ((n : ℝ) * r ^ (n - 1)) * (if b = 2 then rate5 2 H (0, σ) else 0)
         else 0)) := by
      by_cases ha : a = 1
      · simp only [ha, ↓reduceIte]
        exact (tendsto_const_nhds.mul (hH.continuousAt.tendsto.comp hmap)).add
          (tendsto_const_nhds.mul (hscale_lim b))
      · simp only [ha, ↓reduceIte]; exact tendsto_const_nhds
    have hlim2 :
        Tendsto (fun δ : ℝ =>
          (if b = 1 then (n : ℝ) * r ^ (n - 1) else 0) * (scaleFactor δ a * rate5 a H (δ * r, σ)) +
          r ^ n * (scaleFactor δ a * (scaleFactor δ b * rate5 b (rate5 a H) (δ * r, σ)))) (𝓝[>] 0)
        (𝓝 ((if b = 1 then (n : ℝ) * r ^ (n - 1) else 0) * (if a = 2 then rate5 2 H (0, σ) else 0) +
          r ^ n * (if a = 2 then (if b = 2 then rate5 2 (rate5 2 H) (0, σ) else 0) else 0))) :=
      (tendsto_const_nhds.mul (hscale_lim a)).add (tendsto_const_nhds.mul hscale2_lim)
    refine (hlim1.add hlim2).congr' ?_
    filter_upwards [hδ_ev] with δ hδ
    exact (h2_δ δ hδ).symm

lemma rate5_translate_r (a : Slot5) (f : ℝ × ℝ → ℝ) (δ : ℝ) (q : ℝ × ℝ) :
    rate5 a (fun z => f (z.1 + δ, z.2)) q = rate5 a f (q.1 + δ, q.2) := by
  have hcomp : (fun z : ℝ × ℝ => f (z.1 + δ, z.2)) = fun z => f (z + (δ, 0)) :=
    funext fun z => congrArg f (Prod.ext rfl (add_zero z.2).symm)
  have hqeq : q + (δ, 0) = (q.1 + δ, q.2) := Prod.ext rfl (add_zero q.2)
  fin_cases a
  · rfl
  · change fderiv ℝ (fun z : ℝ × ℝ => f (z.1 + δ, z.2)) q (1, 0) = _
    rw [hcomp, fderiv_comp_add_right, hqeq]; rfl
  · change fderiv ℝ (fun z : ℝ × ℝ => f (z.1 + δ, z.2)) q (0, 1) = _
    rw [hcomp, fderiv_comp_add_right, hqeq]; rfl
  · rfl
  · rfl

/-- Translation invariance of `ricci5` in the radial coordinate `r`. -/
lemma ricci5_translate_r (g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (δ : ℝ) (p : ℝ × ℝ) (i j : Slot5) :
    ricci5 (fun q => g (q.1 + δ, q.2)) p i j = ricci5 g (p.1 + δ, p.2) i j := by
  have hΓ : ∀ q a u v,
      Coordinate.christoffel rate5 (fun z => g (z.1 + δ, z.2)) q a u v =
        Coordinate.christoffel rate5 g (q.1 + δ, q.2) a u v := by
    intro q a u v
    unfold Coordinate.christoffel
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rate5_translate_r u (fun w => g w v k), rate5_translate_r v (fun w => g w u k),
      rate5_translate_r k (fun w => g w u v)]
  have hΓfun : ∀ a u v,
      (fun z => Coordinate.christoffel rate5 (fun w => g (w.1 + δ, w.2)) z a u v) =
        fun z => Coordinate.christoffel rate5 g (z.1 + δ, z.2) a u v :=
    fun a u v => funext fun z => hΓ z a u v
  unfold ricci5 Coordinate.ricci Coordinate.riemann
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hΓfun a j i, hΓfun a a i,
    rate5_translate_r a (fun w => Coordinate.christoffel rate5 g w a j i),
    rate5_translate_r j (fun w => Coordinate.christoffel rate5 g w a a i)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hΓ p a a k, hΓ p k j i, hΓ p a j k, hΓ p k a i]

/-! ## Section 3: Circular specialization of `Coordinate.ricci_pullback_c3` -/

private def e5 : Slot5 → (Fin 5 → ℝ) := fun i => Pi.single i 1
private def π5 : Slot5 → ((Fin 5 → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj (R := ℝ) i

private lemma frame5 (u : Fin 5 → ℝ) : u = ∑ i : Slot5, π5 i u • e5 i := by
  ext j
  simp [e5, π5, Pi.single_apply]

private def proj2 : (Fin 5 → ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (1 : Slot5)).prod
    (ContinuousLinearMap.proj (R := ℝ) (2 : Slot5))

private lemma partialAlong_lift5 (a : Slot5) {f : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f (x 1, x 2)) :
    Coordinate.partialAlong e5 a (fun z => f (z 1, z 2)) x = rate5 a f (x 1, x 2) := by
  unfold Coordinate.partialAlong
  change fderiv ℝ (f ∘ proj2) x (e5 a) = rate5 a f (x 1, x 2)
  rw [fderiv_comp x hf proj2.differentiableAt, proj2.fderiv, ContinuousLinearMap.comp_apply]
  fin_cases a <;> simp [e5, proj2, rate5, Prod.mk_zero_zero]

private lemma christoffel_lift5 {G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ} {x : Fin 5 → ℝ}
    (hG : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) (x 1, x 2)) (a i j : Slot5) :
    Coordinate.christoffel (Coordinate.partialAlong e5) (fun z => G (z 1, z 2)) x a i j =
      Coordinate.christoffel rate5 G (x 1, x 2) a i j := by
  unfold Coordinate.christoffel
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialAlong_lift5 i (hG j k), partialAlong_lift5 j (hG i k), partialAlong_lift5 k (hG i j)]

private lemma ricci_lift5 {G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ} {U₂ : Set (ℝ × ℝ)}
    (hU : IsOpen U₂) (hG : ∀ i j, ContDiffOn ℝ 2 (fun q => G q i j) U₂)
    {x : Fin 5 → ℝ} (hx : (x 1, x 2) ∈ U₂) (hdet : (G (x 1, x 2)).det ≠ 0) (i j : Slot5) :
    Coordinate.ricci
      (Coordinate.riemann (Coordinate.partialAlong e5)
        (Coordinate.christoffel (Coordinate.partialAlong e5) (fun z => G (z 1, z 2)))) x i j =
      ricci5 G (x 1, x 2) i j := by
  have hG_at : ∀ u v, ContDiffAt ℝ 2 (fun q => G q u v) (x 1, x 2) := fun u v =>
    (hG u v).contDiffAt (hU.mem_nhds hx)
  have hΓ_ev : ∀ a u v,
      (fun z : Fin 5 → ℝ => Coordinate.christoffel (Coordinate.partialAlong e5)
        (fun w => G (w 1, w 2)) z a u v) =ᶠ[𝓝 x]
      (fun z : Fin 5 → ℝ => Coordinate.christoffel rate5 G (z 1, z 2) a u v) := by
    intro a u v
    have hmem : proj2 ⁻¹' U₂ ∈ 𝓝 x := hU.preimage proj2.continuous |>.mem_nhds hx
    filter_upwards [hmem] with z hz
    exact christoffel_lift5 (fun r s => ((hG r s).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)) a u v
  have hΓ_diff : ∀ a u v, DifferentiableAt ℝ (fun q => Coordinate.christoffel rate5 G q a u v) (x 1, x 2) :=
    fun a u v => differentiableAt_christoffel_rate5 hG_at hdet a u v
  unfold ricci5 Coordinate.ricci Coordinate.riemann
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Coordinate.partialAlong_congr_nhds e5 (hΓ_ev a j i) a,
    Coordinate.partialAlong_congr_nhds e5 (hΓ_ev a a i) j,
    partialAlong_lift5 a (hΓ_diff a j i), partialAlong_lift5 j (hΓ_diff a a i)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hΓx : ∀ c u v, Coordinate.christoffel (Coordinate.partialAlong e5) (fun w => G (w 1, w 2)) x c u v =
      Coordinate.christoffel rate5 G (x 1, x 2) c u v :=
    fun c u v => (hΓ_ev c u v).self_of_nhds
  rw [hΓx a a k, hΓx k j i, hΓx a j k, hΓx k a i]

/-- Block-diagonal `5 × 5` Jacobian of a circular 2D coordinate transformation
`(v, r, σ, φ₁, φ₂) ↦ (v, φ₁(r, σ), φ₂(r, σ), φ₁, φ₂)`. -/
def circularJac (φ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : Matrix Slot5 Slot5 ℝ :=
  !![1, 0, 0, 0, 0;
     0, rate5 1 (fun z => (φ z).1) q, rate5 2 (fun z => (φ z).1) q, 0, 0;
     0, rate5 1 (fun z => (φ z).2) q, rate5 2 (fun z => (φ z).2) q, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

/-- **Circular 5D Ricci pullback**: if `G` is a symmetric `C²` vacuum metric on an open set `V₂`
and `φ : U₂ → V₂` is a `C³` coordinate transformation, then the pulled-back circular metric
`g(q) = circularJac φ q ᵀ * G(φ q) * circularJac φ q` is also vacuum (`ricci5 g = 0`) wherever
`det g ≠ 0` and `det (G ∘ φ) ≠ 0`. -/
theorem ricci5_pullback_circular
    {U₂ V₂ : Set (ℝ × ℝ)} (hU : IsOpen U₂) (hV : IsOpen V₂)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiffOn ℝ 3 φ U₂) (hmaps : MapsTo φ U₂ V₂)
    {G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ}
    (hG : ∀ i j, ContDiffOn ℝ 2 (fun y => G y i j) V₂)
    (hsym : ∀ y ∈ V₂, (G y).IsSymm)
    (hvac : ∀ y ∈ V₂, ∀ i j, ricci5 G y i j = 0)
    {g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun q => g q i j) U₂)
    (hpb : ∀ q ∈ U₂, g q = (circularJac φ q)ᵀ * G (φ q) * circularJac φ q)
    {q : ℝ × ℝ} (hq : q ∈ U₂) (hdet_g : (g q).det ≠ 0) (hdet_G : (G (φ q)).det ≠ 0)
    (i j : Slot5) :
    ricci5 g q i j = 0 := by
  let U5 : Set (Fin 5 → ℝ) := proj2 ⁻¹' U₂
  let V5 : Set (Fin 5 → ℝ) := proj2 ⁻¹' V₂
  have hU5 : IsOpen U5 := hU.preimage proj2.continuous
  have hV5 : IsOpen V5 := hV.preimage proj2.continuous
  let F : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun z =>
    ![z 0, (φ (z 1, z 2)).1, (φ (z 1, z 2)).2, z 3, z 4]
  have hF_c3 : ContDiffOn ℝ 3 F U5 := by
    refine contDiffOn_pi.mpr fun k => ?_
    fin_cases k
    · exact (π5 0).contDiff.contDiffOn
    · exact (contDiff_fst.comp_contDiffOn (hφ.comp proj2.contDiff.contDiffOn (fun z hz => hz)))
    · exact (contDiff_snd.comp_contDiffOn (hφ.comp proj2.contDiff.contDiffOn (fun z hz => hz)))
    · exact (π5 3).contDiff.contDiffOn
    · exact (π5 4).contDiff.contDiffOn
  have hF_maps : MapsTo F U5 V5 := fun z hz => hmaps hz
  have hjac : ∀ z ∈ U5, Coordinate.jacobian e5 π5 F z = circularJac φ (z 1, z 2) := by
    intro z hz
    have hφ_d : DifferentiableAt ℝ φ (z 1, z 2) :=
      (hφ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    ext a b
    unfold Coordinate.jacobian
    fin_cases a
    · change Coordinate.partialAlong e5 b (π5 0) z = circularJac φ (z 1, z 2) 0 b
      fin_cases b <;> (unfold Coordinate.partialAlong; rw [(π5 0).fderiv]; simp [e5, π5, circularJac])
    · change Coordinate.partialAlong e5 b (fun w => (φ (w 1, w 2)).1) z = circularJac φ (z 1, z 2) 1 b
      have hf1 : DifferentiableAt ℝ (fun p => (φ p).1) (z 1, z 2) :=
        differentiableAt_fst.comp (z 1, z 2) hφ_d
      rw [partialAlong_lift5 b hf1]
      fin_cases b <;> simp [circularJac, rate5]
    · change Coordinate.partialAlong e5 b (fun w => (φ (w 1, w 2)).2) z = circularJac φ (z 1, z 2) 2 b
      have hf2 : DifferentiableAt ℝ (fun p => (φ p).2) (z 1, z 2) :=
        differentiableAt_snd.comp (z 1, z 2) hφ_d
      rw [partialAlong_lift5 b hf2]
      fin_cases b <;> simp [circularJac, rate5]
    · change Coordinate.partialAlong e5 b (π5 3) z = circularJac φ (z 1, z 2) 3 b
      fin_cases b <;> (unfold Coordinate.partialAlong; rw [(π5 3).fderiv]; simp [e5, π5, circularJac])
    · change Coordinate.partialAlong e5 b (π5 4) z = circularJac φ (z 1, z 2) 4 b
      fin_cases b <;> (unfold Coordinate.partialAlong; rw [(π5 4).fderiv]; simp [e5, π5, circularJac])
  let x : Fin 5 → ℝ := ![0, q.1, q.2, 0, 0]
  have hx : x ∈ U5 := hq
  have hx2 : (x 1, x 2) ∈ U₂ := hq
  have hx12 : (x 1, x 2) = q := rfl
  have hG5 : ∀ a b, ContDiffOn ℝ 2 (fun y : Fin 5 → ℝ => G (y 1, y 2) a b) V5 := fun a b =>
    (hG a b).comp proj2.contDiff.contDiffOn (fun z hz => hz)
  have hg5 : ∀ a b, ContDiffOn ℝ 2 (fun z : Fin 5 → ℝ => g (z 1, z 2) a b) U5 := fun a b =>
    (hg a b).comp proj2.contDiff.contDiffOn (fun z hz => hz)
  have hpb5 : ∀ z ∈ U5, g (z 1, z 2) =
      (Coordinate.jacobian e5 π5 F z).transpose * G ((F z) 1, (F z) 2) *
        Coordinate.jacobian e5 π5 F z := by
    intro z hz
    rw [hjac z hz]
    exact hpb (z 1, z 2) hz
  have hpull := Coordinate.ricci_pullback_c3 e5 π5 frame5 hU5 hV5 hF_c3 hF_maps hG5
    (fun y hy => hsym (y 1, y 2) hy) hg5 hpb5 hx hdet_g hdet_G i j
  rw [ricci_lift5 hU hg hx2 hdet_g i j, hx12] at hpull
  rw [hpull]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  have hFx2 : ((F x) 1, (F x) 2) ∈ V₂ := hF_maps hx
  rw [ricci_lift5 hV hG hFx2 hdet_G r s]
  have h0 : ricci5 G ((F x) 1, (F x) 2) r s = 0 := hvac _ hFx2 r s
  rw [h0, zero_mul, zero_mul]

/-! ## Section 4: Smooth 1D strict-monotonicity inverse for `s ↦ σ(s)` -/

/-- Given a continuous strictly increasing map `σ` on `[a, b]` (`a < b`) with `σ a = c0`,
`σ b = c1`, there exists an explicit inverse `inv : ℝ → ℝ` mapping `[c0, c1]` onto `[a, b]`
that is continuous on `[c0, c1]` and satisfies `σ (inv t) = t` and `inv (σ s) = s`. -/
lemma exists_strictMono_inv {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hcont : ContinuousOn σ (Icc a b)) (hmono : StrictMonoOn σ (Icc a b)) :
    ∃ inv : ℝ → ℝ,
      inv (σ a) = a ∧ inv (σ b) = b ∧
      MapsTo inv (Icc (σ a) (σ b)) (Icc a b) ∧
      MapsTo inv (Ioo (σ a) (σ b)) (Ioo a b) ∧
      ContinuousOn inv (Icc (σ a) (σ b)) ∧
      (∀ s ∈ Icc a b, inv (σ s) = s) ∧
      (∀ t ∈ Icc (σ a) (σ b), σ (inv t) = t) := by
  have himg : σ '' Icc a b = Icc (σ a) (σ b) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hab.le hcont)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hmono.monotoneOn ⟨le_rfl, hab.le⟩ hs hs.1, hmono.monotoneOn hs ⟨hab.le, le_rfl⟩ hs.2⟩
  have hsurj : ∀ t ∈ Icc (σ a) (σ b), ∃ s ∈ Icc a b, σ s = t := fun t ht => by
    have : t ∈ σ '' Icc a b := himg.symm ▸ ht
    exact this
  let inv : ℝ → ℝ := fun t =>
    if ht : t ∈ Icc (σ a) (σ b) then Classical.choose (hsurj t ht) else a
  have hinv_mem : ∀ t ∈ Icc (σ a) (σ b), inv t ∈ Icc a b := fun t ht => by
    simp only [inv, ht, ↓reduceDIte]
    exact (Classical.choose_spec (hsurj t ht)).1
  have hinv_right : ∀ t ∈ Icc (σ a) (σ b), σ (inv t) = t := fun t ht => by
    simp only [inv, ht, ↓reduceDIte]
    exact (Classical.choose_spec (hsurj t ht)).2
  have hinv_left : ∀ s ∈ Icc a b, inv (σ s) = s := fun s hs => by
    have hmem : σ s ∈ Icc (σ a) (σ b) := himg ▸ mem_image_of_mem σ hs
    exact hmono.injOn (hinv_mem _ hmem) hs (hinv_right _ hmem)
  have hinv_a : inv (σ a) = a := hinv_left a ⟨le_rfl, hab.le⟩
  have hinv_b : inv (σ b) = b := hinv_left b ⟨hab.le, le_rfl⟩
  have hinv_open : MapsTo inv (Ioo (σ a) (σ b)) (Ioo a b) := fun t ht => by
    have hm := hinv_mem t (Ioo_subset_Icc_self ht)
    refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
    · intro heq; have := hinv_right t (Ioo_subset_Icc_self ht); rw [← heq] at this; linarith [ht.1]
    · intro heq; have := hinv_right t (Ioo_subset_Icc_self ht); rw [heq] at this; linarith [ht.2]
  have hinv_cont : ContinuousOn inv (Icc (σ a) (σ b)) := by
    have hbij : BijOn σ (Icc a b) (Icc (σ a) (σ b)) :=
      ⟨fun s hs => himg ▸ mem_image_of_mem σ hs, hmono.injOn, himg.symm.subset⟩
    -- Compactness of `Icc a b` implies `σ` is a closed map on `Icc a b`, hence `inv` is continuous.
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let s0 := inv t
    have hs0 : s0 ∈ Icc a b := hinv_mem t ht
    let K := Icc a b \ Metric.ball s0 ε
    have hK_comp : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    have hK_img_closed : IsClosed (σ '' K) :=
      (hK_comp.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
    have ht_notin : t ∉ σ '' K := by
      rintro ⟨s, ⟨hs, hnotball⟩, hσs⟩
      have hseq : s = s0 := hmono.injOn hs hs0 (hσs.trans (hinv_right t ht).symm)
      exact hnotball (by rw [hseq]; exact Metric.mem_ball_self hε)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hK_img_closed.isOpen_compl t ht_notin
    refine ⟨δ, hδ_pos, fun t' ht' hdist => ?_⟩
    by_contra hge
    push Not at hge
    have hs'_K : inv t' ∈ K := ⟨hinv_mem t' ht', by simpa [Metric.mem_ball] using hge⟩
    have hmem_img : t' ∈ σ '' K := ⟨inv t', hs'_K, hinv_right t' ht'⟩
    exact hδ_ball (Metric.mem_ball.mpr hdist) hmem_img
  exact ⟨inv, hinv_a, hinv_b, hinv_mem, hinv_open, hinv_cont, hinv_left, hinv_right⟩

/-- Bootstrapping `C³` smoothness of the 1D inverse `inv` of a `C³` map `σ` with `σ' > 0`
on an open interval `(a, b)`. -/
lemma strictMono_inv_contDiffOn_three {a b : ℝ} {σ σ' inv : ℝ → ℝ}
    (hmaps : MapsTo inv (Ioo (σ a) (σ b)) (Ioo a b))
    (hcont : ContinuousOn inv (Ioo (σ a) (σ b)))
    (hright : ∀ t ∈ Ioo (σ a) (σ b), σ (inv t) = t)
    (hσ_deriv : ∀ s ∈ Ioo a b, HasDerivAt σ (σ' s) s)
    (hσ'_pos : ∀ s ∈ Ioo a b, 0 < σ' s)
    (hσ'_c2 : ContDiffOn ℝ 2 σ' (Ioo a b)) :
    (∀ t ∈ Ioo (σ a) (σ b), HasDerivAt inv ((σ' (inv t))⁻¹) t) ∧
    ContDiffOn ℝ 3 inv (Ioo (σ a) (σ b)) := by
  have hderiv : ∀ t ∈ Ioo (σ a) (σ b), HasDerivAt inv ((σ' (inv t))⁻¹) t := by
    intro t ht
    have hs : inv t ∈ Ioo a b := hmaps ht
    have hcontAt : ContinuousAt inv t := hcont.continuousAt (isOpen_Ioo.mem_nhds ht)
    have h_ev : ∀ᶠ u in 𝓝 t, σ (inv u) = u :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hright
    exact (hσ_deriv (inv t) hs).of_local_left_inverse hcontAt (hσ'_pos (inv t) hs).ne' h_ev
  have hderiv_eq : EqOn (deriv inv) (fun t => (σ' (inv t))⁻¹) (Ioo (σ a) (σ b)) :=
    fun t ht => (hderiv t ht).deriv
  have hc1 : ContDiffOn ℝ 1 inv (Ioo (σ a) (σ b)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by simp]
    refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (0 : WithTop ℕ∞)) isOpen_Ioo).mpr
      ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
    exact contDiffOn_zero.mpr (((hσ'_c2.continuousOn.comp hcont hmaps).inv₀
      (fun t ht => (hσ'_pos (inv t) (hmaps ht)).ne')).congr hderiv_eq)
  have hc2 : ContDiffOn ℝ 2 inv (Ioo (σ a) (σ b)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num]
    refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : WithTop ℕ∞)) isOpen_Ioo).mpr
      ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
    have hcomp : ContDiffOn ℝ 1 (fun t => (σ' (inv t))⁻¹) (Ioo (σ a) (σ b)) :=
      ((hσ'_c2.of_le (m := 1) (by norm_num)).comp hc1 hmaps).inv
        (fun t ht => (hσ'_pos (inv t) (hmaps ht)).ne')
    exact hcomp.congr hderiv_eq
  have hc3 : ContDiffOn ℝ 3 inv (Ioo (σ a) (σ b)) := by
    rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num]
    refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (2 : WithTop ℕ∞)) isOpen_Ioo).mpr
      ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
    have hcomp : ContDiffOn ℝ 2 (fun t => (σ' (inv t))⁻¹) (Ioo (σ a) (σ b)) :=
      (hσ'_c2.comp hc2 hmaps).inv (fun t ht => (hσ'_pos (inv t) (hmaps ht)).ne')
    exact hcomp.congr hderiv_eq
  exact ⟨hderiv, hc3⟩

/-! ## Section 5: Smooth 5D vacuum circular Gaussian-null collar → `NHMetric.VacuumHorizonData` -/

/-- A smooth 5D pure-vacuum circular Gaussian-null collar in proper meridian coordinate
`s ∈ [0, L]` and radial coordinate `l ∈ [0, l₀]` with horizon `{l = 0}` and polar axes `{s = 0, L}`:
`ds² = 2 dv dl + l² F dv² + 2 l h_s dv ds + 2 l (f a)_i dv dφ^i`
`    + (β + Cᵀ f C) ds² + 2 (f C)_i ds dφ^i + f_{ij} dφ^i dφ^j`. -/
structure SmoothGaussianNullCollar where
  l₀ : ℝ
  L : ℝ
  l₀_pos : 0 < l₀
  L_pos : 0 < L
  F : ℝ → ℝ → ℝ
  hs : ℝ → ℝ → ℝ
  a : ℝ → ℝ → Fin 2 → ℝ
  β : ℝ → ℝ → ℝ
  C : ℝ → ℝ → Fin 2 → ℝ
  f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  f_symm : ∀ l s, f l s 1 0 = f l s 0 1
  -- Horizon orthogonal section and positivity
  C_horizon : ∀ s ∈ Icc 0 L, C 0 s = 0
  β_pos : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Icc 0 L, 0 < β l s
  f00_pos : ∀ s ∈ Ioo 0 L, 0 < f 0 s 0 0
  detf_pos_open : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Ioo 0 L, 0 < (f l s).det
  detf_axis_left : ∀ l ∈ Icc 0 l₀, (f l 0).det = 0
  detf_axis_right : ∀ l ∈ Icc 0 l₀, (f l L).det = 0
  collapsing_pole : ∃ v₁ v₂ : ℝ, (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧
    f 0 0 0 0 * v₁ ^ 2 + 2 * f 0 0 0 1 * v₁ * v₂ + f 0 0 1 1 * v₂ ^ 2 = 0
  -- Continuity on the closed collar `[0, l₀] × [0, L]`
  F_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 l₀ ×ˢ Icc 0 L)
  hs_cont : ContinuousOn (fun p : ℝ × ℝ => hs p.1 p.2) (Icc 0 l₀ ×ˢ Icc 0 L)
  a_cont : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2 i) (Icc 0 l₀ ×ˢ Icc 0 L)
  β_cont : ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) (Icc 0 l₀ ×ˢ Icc 0 L)
  C_cont : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ => C p.1 p.2 i) (Icc 0 l₀ ×ˢ Icc 0 L)
  f_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 l₀ ×ˢ Icc 0 L)
  -- `C²` smoothness on an open neighborhood of `[0, l₀) × (0, L)` (covers both `λ > 0` and `λ = 0`)
  F_c2 : ∀ l ∈ Ico 0 l₀, ∀ s ∈ Ioo 0 L, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (l, s)
  hs_c2 : ∀ l ∈ Ico 0 l₀, ∀ s ∈ Ioo 0 L, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => hs p.1 p.2) (l, s)
  a_c2 : ∀ i : Fin 2, ∀ l ∈ Ico 0 l₀, ∀ s ∈ Ioo 0 L,
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => a p.1 p.2 i) (l, s)
  β_c2 : ∀ l ∈ Ico 0 l₀, ∀ s ∈ Ioo 0 L, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => β p.1 p.2) (l, s)
  C_c2 : ∀ i : Fin 2, ∀ l ∈ Ico 0 l₀, ∀ s ∈ Ioo 0 L,
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => C p.1 p.2 i) (l, s)
  f_c2 : ∀ i j : Fin 2, ∀ l ∈ Ico 0 l₀, ∀ s ∈ Ioo 0 L,
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2 i j) (l, s)
  -- Smooth pole regularity on the horizon `λ = 0`:
  -- `p₀(s) = hs(0, s)` is `C¹` and odd (vanishes at poles); `β(0, ·)` is `C¹`;
  -- `f(0, ·)` is `C²` and even (`f₀'(0) = f₀'(L) = 0`); `√(det f(0, s))` is `C¹` with simple pole zeros.
  hs0_left : hs 0 0 = 0
  hs0_right : hs 0 L = 0
  hs0' : ℝ → ℝ
  hs0_deriv : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun t => hs 0 t) (hs0' s) (Icc 0 L) s
  hs0'_cont : ContinuousOn hs0' (Icc 0 L)
  β0' : ℝ → ℝ
  β0_deriv : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun t => β 0 t) (β0' s) (Icc 0 L) s
  β0'_cont : ContinuousOn β0' (Icc 0 L)
  f0' : Fin 2 → Fin 2 → ℝ → ℝ
  f0'' : Fin 2 → Fin 2 → ℝ → ℝ
  f0_deriv : ∀ i j, ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun t => f 0 t i j) (f0' i j s) (Icc 0 L) s
  f0'_deriv : ∀ i j, ∀ s ∈ Icc 0 L, HasDerivWithinAt (f0' i j) (f0'' i j s) (Icc 0 L) s
  f0'_cont : ∀ i j, ContinuousOn (f0' i j) (Icc 0 L)
  f0''_cont : ∀ i j, ContinuousOn (f0'' i j) (Icc 0 L)
  f0'_left : ∀ i j, f0' i j 0 = 0
  f0'_right : ∀ i j, f0' i j L = 0
  sqrtDetf0' : ℝ → ℝ
  sqrtDetf0_deriv : ∀ s ∈ Icc 0 L,
    HasDerivWithinAt (fun t => Real.sqrt (f 0 t).det) (sqrtDetf0' s) (Icc 0 L) s
  sqrtDetf0'_cont : ContinuousOn sqrtDetf0' (Icc 0 L)
  sqrtDetf0'_left_pos : 0 < sqrtDetf0' 0
  sqrtDetf0'_right_neg : sqrtDetf0' L < 0
  -- 5D pure-vacuum Einstein equations in the exterior open collar `(0, l₀) × (0, L)`
  vacuum : ∀ l ∈ Ioo 0 l₀, ∀ s ∈ Ioo 0 L, ∀ i j : Slot5,
    let fa0 := fun (p : ℝ × ℝ) => f p.1 p.2 0 0 * a p.1 p.2 0 + f p.1 p.2 0 1 * a p.1 p.2 1
    let fa1 := fun (p : ℝ × ℝ) => f p.1 p.2 1 0 * a p.1 p.2 0 + f p.1 p.2 1 1 * a p.1 p.2 1
    let fC0 := fun (p : ℝ × ℝ) => f p.1 p.2 0 0 * C p.1 p.2 0 + f p.1 p.2 0 1 * C p.1 p.2 1
    let fC1 := fun (p : ℝ × ℝ) => f p.1 p.2 1 0 * C p.1 p.2 0 + f p.1 p.2 1 1 * C p.1 p.2 1
    let gss := fun (p : ℝ × ℝ) => β p.1 p.2 + C p.1 p.2 0 * fC0 p + C p.1 p.2 1 * fC1 p
    let G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ := fun p =>
      !![p.1 ^ 2 * F p.1 p.2, 1, p.1 * hs p.1 p.2, p.1 * fa0 p, p.1 * fa1 p;
         1, 0, 0, 0, 0;
         p.1 * hs p.1 p.2, 0, gss p, fC0 p, fC1 p;
         p.1 * fa0 p, 0, fC0 p, f p.1 p.2 0 0, f p.1 p.2 0 1;
         p.1 * fa1 p, 0, fC1 p, f p.1 p.2 1 0, f p.1 p.2 1 1]
    ricci5 G (l, s) i j = 0

namespace SmoothGaussianNullCollar

variable (gn : SmoothGaussianNullCollar)

/-- 5D Gaussian-null metric in `(v, λ, s, φ₁, φ₂)` coordinates. -/
def metricGN (p : ℝ × ℝ) : Matrix Slot5 Slot5 ℝ :=
  let fa0 := gn.f p.1 p.2 0 0 * gn.a p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.a p.1 p.2 1
  let fa1 := gn.f p.1 p.2 1 0 * gn.a p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.a p.1 p.2 1
  let fC0 := gn.f p.1 p.2 0 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.C p.1 p.2 1
  let fC1 := gn.f p.1 p.2 1 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.C p.1 p.2 1
  let gss := gn.β p.1 p.2 + gn.C p.1 p.2 0 * fC0 + gn.C p.1 p.2 1 * fC1
  !![p.1 ^ 2 * gn.F p.1 p.2, 1, p.1 * gn.hs p.1 p.2, p.1 * fa0, p.1 * fa1;
     1, 0, 0, 0, 0;
     p.1 * gn.hs p.1 p.2, 0, gss, fC0, fC1;
     p.1 * fa0, 0, fC0, gn.f p.1 p.2 0 0, gn.f p.1 p.2 0 1;
     p.1 * fa1, 0, fC1, gn.f p.1 p.2 1 0, gn.f p.1 p.2 1 1]

lemma metricGN_symm (p : ℝ × ℝ) : (gn.metricGN p).IsSymm := by
  have hf := gn.f_symm p.1 p.2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricGN, hf]

private lemma det_block212 (a b c d e : ℝ) :
    (!![a, 1, 0, 0, 0;
        1, 0, 0, 0, 0;
        0, 0, b, 0, 0;
        0, 0, 0, c, d;
        0, 0, 0, d, e] : Matrix (Fin 5) (Fin 5) ℝ).det = -b * (c * e - d * d) := by
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    !![a, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, b, 0, 0; 0, 0, 0, c, d; 0, 0, 0, d, e]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, 1; 1, 0]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![b, 0, 0; 0, c, d; 0, d, e]
  have hre : M.reindex (finSumFinEquiv (m := 2) (n := 3)).symm
      (finSumFinEquiv (m := 2) (n := 3)).symm = Matrix.fromBlocks A 0 0 B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> rfl
  have hdet : M.det = (Matrix.fromBlocks A 0 0 B).det := by
    rw [← hre, Matrix.det_reindex_self]
  rw [hdet, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_fin_three]
  simp only [A, B, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma det_metricGN_alg (l F hs fa0 fa1 β C0 C1 f00 f01 f11 : ℝ) :
    let fC0 := f00 * C0 + f01 * C1
    let fC1 := f01 * C0 + f11 * C1
    let gss := β + C0 * fC0 + C1 * fC1
    (!![l ^ 2 * F, 1, l * hs, l * fa0, l * fa1;
        1, 0, 0, 0, 0;
        l * hs, 0, gss, fC0, fC1;
        l * fa0, 0, fC0, f00, f01;
        l * fa1, 0, fC1, f01, f11] : Matrix Slot5 Slot5 ℝ).det =
      -β * (f00 * f11 - f01 * f01) := by
  intro fC0 fC1 gss
  let M : Matrix Slot5 Slot5 ℝ :=
    !![l ^ 2 * F, 1, l * hs, l * fa0, l * fa1;
       1, 0, 0, 0, 0;
       l * hs, 0, gss, fC0, fC1;
       l * fa0, 0, fC0, f00, f01;
       l * fa1, 0, fC1, f01, f11]
  let L₁ : Matrix Slot5 Slot5 ℝ :=
    !![1, 0, 0, 0, 0;
       0, 1, 0, 0, 0;
       0, -(l * hs), 1, 0, 0;
       0, -(l * fa0), 0, 1, 0;
       0, -(l * fa1), 0, 0, 1]
  let U₁ : Matrix Slot5 Slot5 ℝ :=
    !![1, 0, 0, 0, 0;
       0, 1, 0, 0, 0;
       0, 0, 1, -C0, -C1;
       0, 0, 0, 1, 0;
       0, 0, 0, 0, 1]
  have hL₁_det : L₁.det = 1 := by
    have htri : L₁.BlockTriangular OrderDual.toDual := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all [L₁]
    rw [Matrix.det_of_isLowerTriangular L₁ htri, Fin.prod_univ_five]
    simp [L₁]
  have hU₁_det : U₁.det = 1 := by
    have htri : U₁.BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [U₁]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_five]
    simp [U₁]
  let M1 : Matrix Slot5 Slot5 ℝ :=
    !![l ^ 2 * F, 1, l * hs, l * fa0, l * fa1;
       1, 0, 0, 0, 0;
       0, 0, gss, fC0, fC1;
       0, 0, fC0, f00, f01;
       0, 0, fC1, f01, f11]
  have hM1 : L₁ * M = M1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L₁, M, M1, Matrix.mul_apply, Fin.sum_univ_five]
  let M2 : Matrix Slot5 Slot5 ℝ :=
    !![l ^ 2 * F, 1, 0, 0, 0;
       1, 0, 0, 0, 0;
       0, 0, gss, fC0, fC1;
       0, 0, fC0, f00, f01;
       0, 0, fC1, f01, f11]
  have hM2 : M1 * L₁ᵀ = M2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M1, L₁, M2, Matrix.mul_apply, Fin.sum_univ_five]
  let M3 : Matrix Slot5 Slot5 ℝ :=
    !![l ^ 2 * F, 1, 0, 0, 0;
       1, 0, 0, 0, 0;
       0, 0, β, 0, 0;
       0, 0, fC0, f00, f01;
       0, 0, fC1, f01, f11]
  have hM3 : U₁ * M2 = M3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₁, M2, M3, gss, fC0, fC1, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  have hM4 : M3 * U₁ᵀ =
      !![l ^ 2 * F, 1, 0, 0, 0;
         1, 0, 0, 0, 0;
         0, 0, β, 0, 0;
         0, 0, 0, f00, f01;
         0, 0, 0, f01, f11] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M3, U₁, fC0, fC1, Matrix.mul_apply, Fin.sum_univ_five]
  have hfac : U₁ * (L₁ * M * L₁ᵀ) * U₁ᵀ =
      !![l ^ 2 * F, 1, 0, 0, 0;
         1, 0, 0, 0, 0;
         0, 0, β, 0, 0;
         0, 0, 0, f00, f01;
         0, 0, 0, f01, f11] := by
    rw [hM1, hM2, hM3, hM4]
  have hdet_eq : (U₁ * (L₁ * M * L₁ᵀ) * U₁ᵀ).det = M.det := by
    simp [Matrix.det_mul, Matrix.det_transpose, hU₁_det, hL₁_det]
  rw [← hdet_eq, hfac]
  exact det_block212 (l ^ 2 * F) β f00 f01 f11

/-- Explicit determinant of `metricGN`: `det G_gn(l, s) = -β(l, s) * det f(l, s)`. -/
lemma metricGN_det (p : ℝ × ℝ) :
    (gn.metricGN p).det = -gn.β p.1 p.2 * (gn.f p.1 p.2).det := by
  have hf := gn.f_symm p.1 p.2
  rw [Matrix.det_fin_two, hf]
  have hM : gn.metricGN p =
      !![p.1 ^ 2 * gn.F p.1 p.2, 1, p.1 * gn.hs p.1 p.2,
           p.1 * (gn.f p.1 p.2 0 0 * gn.a p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.a p.1 p.2 1),
           p.1 * (gn.f p.1 p.2 0 1 * gn.a p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.a p.1 p.2 1);
         1, 0, 0, 0, 0;
         p.1 * gn.hs p.1 p.2, 0,
           gn.β p.1 p.2 +
             gn.C p.1 p.2 0 * (gn.f p.1 p.2 0 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.C p.1 p.2 1) +
             gn.C p.1 p.2 1 * (gn.f p.1 p.2 0 1 * gn.C p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.C p.1 p.2 1),
           gn.f p.1 p.2 0 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.C p.1 p.2 1,
           gn.f p.1 p.2 0 1 * gn.C p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.C p.1 p.2 1;
         p.1 * (gn.f p.1 p.2 0 0 * gn.a p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.a p.1 p.2 1), 0,
           gn.f p.1 p.2 0 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.C p.1 p.2 1,
           gn.f p.1 p.2 0 0, gn.f p.1 p.2 0 1;
         p.1 * (gn.f p.1 p.2 0 1 * gn.a p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.a p.1 p.2 1), 0,
           gn.f p.1 p.2 0 1 * gn.C p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.C p.1 p.2 1,
           gn.f p.1 p.2 0 1, gn.f p.1 p.2 1 1] := by
    unfold metricGN; rw [hf]
  rw [hM]
  exact det_metricGN_alg p.1 (gn.F p.1 p.2) (gn.hs p.1 p.2)
    (gn.f p.1 p.2 0 0 * gn.a p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.a p.1 p.2 1)
    (gn.f p.1 p.2 0 1 * gn.a p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.a p.1 p.2 1)
    (gn.β p.1 p.2) (gn.C p.1 p.2 0) (gn.C p.1 p.2 1)
    (gn.f p.1 p.2 0 0) (gn.f p.1 p.2 0 1) (gn.f p.1 p.2 1 1)

/-- Circular lapse function `D(l, s) = aᵀ f a - F`. -/
def D (l s : ℝ) : ℝ :=
  gn.a l s 0 * (gn.f l s 0 0 * gn.a l s 0 + gn.f l s 0 1 * gn.a l s 1) +
  gn.a l s 1 * (gn.f l s 1 0 * gn.a l s 0 + gn.f l s 1 1 * gn.a l s 1) - gn.F l s

/-- Radial integrating factor `Γ(s) = exp(-∫₀ˢ h_s(0, u) du) > 0` satisfying `Γ' = -h_s(0, ·) Γ`. -/
def Γ (s : ℝ) : ℝ :=
  Real.exp (-(∫ u in (0 : ℝ)..s, gn.hs 0 u))

lemma Γ_pos (s : ℝ) : 0 < gn.Γ s := Real.exp_pos _

private lemma integral_hasDerivWithinAt_Icc {g : ℝ → ℝ} {a b s : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun t => ∫ u in a..t, g u) (g s) (Icc a b) s := by
  have hab : a ≤ b := hs.1.trans hs.2
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousWithinAt_iff.mp (hg s hs) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht_dist ⟨ht_mem, ht_ne⟩ => ?_⟩
  have hne : t - s ≠ 0 := sub_ne_zero.mpr ht_ne
  have hint_as : IntervalIntegrable g MeasureTheory.volume a s :=
    (hg.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hint_st : IntervalIntegrable g MeasureTheory.volume s t :=
    (hg.mono (uIcc_subset_Icc hs ht_mem)).intervalIntegrable
  have hdiff : (∫ u in a..t, g u) - (∫ u in a..s, g u) = ∫ u in s..t, g u := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_as hint_st
    linarith
  have hsub : (∫ u in s..t, g u) - (t - s) * g s = ∫ u in s..t, (g u - g s) := by
    rw [intervalIntegral.integral_sub hint_st intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hslope : slope (fun x => ∫ u in a..x, g u) s t - g s =
      (∫ u in s..t, (g u - g s)) / (t - s) := by
    rw [slope_def_field, hdiff]
    field_simp [hne]
    linarith [hsub]
  have hbound : ‖∫ u in s..t, (g u - g s)‖ ≤ (ε / 2) * |t - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hu_uIcc : u ∈ uIcc s t := Ioc_subset_Icc_self hu
    have hu_Icc : u ∈ Icc a b := uIcc_subset_Icc hs ht_mem hu_uIcc
    have hu_dist : dist u s < δ := by
      rw [Real.dist_eq] at ht_dist ⊢
      rcases le_total s t with hst | hts
      · rw [uIcc_of_le hst] at hu_uIcc
        have hle : |u - s| ≤ |t - s| := by
          rw [abs_of_nonneg (by linarith [hu_uIcc.1]), abs_of_nonneg (by linarith)]
          linarith [hu_uIcc.2]
        exact hle.trans_lt ht_dist
      · rw [uIcc_of_ge hts] at hu_uIcc
        have hle : |u - s| ≤ |t - s| := by
          rw [abs_of_nonpos (by linarith [hu_uIcc.2]), abs_of_nonpos (by linarith)]
          linarith [hu_uIcc.1]
        exact hle.trans_lt ht_dist
    exact (hδ_spec hu_Icc hu_dist).le
  rw [Real.dist_eq, hslope, abs_div]
  have hnorm : |∫ u in s..t, (g u - g s)| ≤ (ε / 2) * |t - s| := by
    simpa [Real.norm_eq_abs] using hbound
  have hdiv_le : |∫ u in s..t, (g u - g s)| / |t - s| ≤ ε / 2 :=
    (div_le_iff₀ (abs_pos.mpr hne)).mpr hnorm
  linarith

lemma hs0_cont : ContinuousOn (fun s => gn.hs 0 s) (Icc 0 gn.L) :=
  gn.hs_cont.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hs => ⟨⟨le_rfl, gn.l₀_pos.le⟩, hs⟩)

lemma Γ_hasDerivWithinAt {s : ℝ} (hs : s ∈ Icc 0 gn.L) :
    HasDerivWithinAt gn.Γ (-gn.hs 0 s * gn.Γ s) (Icc 0 gn.L) s := by
  have hI := integral_hasDerivWithinAt_Icc gn.hs0_cont hs
  have hneg : HasDerivWithinAt (fun t => -(∫ u in (0 : ℝ)..t, gn.hs 0 u)) (-gn.hs 0 s)
      (Icc 0 gn.L) s := hI.fun_neg
  have hexp := (Real.hasDerivAt_exp (-(∫ u in (0 : ℝ)..s, gn.hs 0 u))).comp_hasDerivWithinAt s hneg
  have heq : Real.exp ∘ (fun t => -(∫ u in (0 : ℝ)..t, gn.hs 0 u)) = gn.Γ := rfl
  rw [heq] at hexp
  convert hexp using 1
  unfold Γ; ring

lemma Γ_hasDerivAt {s : ℝ} (hs : s ∈ Ioo 0 gn.L) :
    HasDerivAt gn.Γ (-gn.hs 0 s * gn.Γ s) s :=
  (gn.Γ_hasDerivWithinAt (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

lemma Γ_cont : ContinuousOn gn.Γ (Icc 0 gn.L) :=
  fun _ hs => (gn.Γ_hasDerivWithinAt hs).continuousWithinAt

lemma Γ_c3_open : ContDiffOn ℝ 3 gn.Γ (Ioo 0 gn.L) := by
  have hhs0_c2 : ContDiffOn ℝ 2 (fun s => gn.hs 0 s) (Ioo 0 gn.L) := fun s hs =>
    ((gn.hs_c2 0 ⟨le_rfl, gn.l₀_pos⟩ s hs).comp (g := fun p : ℝ × ℝ => gn.hs p.1 p.2) s
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hderiv_eq : EqOn (deriv gn.Γ) (fun s => -gn.hs 0 s * gn.Γ s) (Ioo 0 gn.L) :=
    fun s hs => (gn.Γ_hasDerivAt hs).deriv
  have hc1 : ContDiffOn ℝ 1 gn.Γ (Ioo 0 gn.L) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by simp]
    refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (0 : WithTop ℕ∞)) isOpen_Ioo).mpr
      ⟨fun s hs => (gn.Γ_hasDerivAt hs).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
    exact contDiffOn_zero.mpr (((hhs0_c2.continuousOn.neg).mul (gn.Γ_cont.mono Ioo_subset_Icc_self)).congr hderiv_eq)
  have hc2 : ContDiffOn ℝ 2 gn.Γ (Ioo 0 gn.L) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num]
    refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : WithTop ℕ∞)) isOpen_Ioo).mpr
      ⟨fun s hs => (gn.Γ_hasDerivAt hs).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
    exact (((hhs0_c2.of_le (m := 1) (by norm_num)).neg).mul hc1).congr hderiv_eq
  rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num]
  refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (2 : WithTop ℕ∞)) isOpen_Ioo).mpr
    ⟨fun s hs => (gn.Γ_hasDerivAt hs).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
  exact ((hhs0_c2.neg).mul hc2).congr hderiv_eq

/-- Meridian density `σ'(s) = √(β(0, s) det f(0, s))` for the `g_{σσ} = (detL σ)⁻¹` gauge. -/
def σ' (s : ℝ) : ℝ :=
  Real.sqrt (gn.β 0 s) * Real.sqrt (gn.f 0 s).det

/-- Reparametrization `σ(s) = ∫₀ˢ √(β(0, u) det f(0, u)) du` from proper meridian coordinate `s`
to the `NHMetric` coordinate `σ`. -/
def σMap (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, gn.σ' u

/-- Right endpoint `σ₁ = σ(L) > 0` of the reparametrized horizon interval. -/
def σ₁ : ℝ := gn.σMap gn.L

lemma β0_cont : ContinuousOn (fun s => gn.β 0 s) (Icc 0 gn.L) :=
  gn.β_cont.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hs => ⟨⟨le_rfl, gn.l₀_pos.le⟩, hs⟩)

lemma detf0_cont : ContinuousOn (fun s => (gn.f 0 s).det) (Icc 0 gn.L) := by
  have hf0 : ContinuousOn (fun s => gn.f 0 s) (Icc 0 gn.L) :=
    gn.f_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨⟨le_rfl, gn.l₀_pos.le⟩, hs⟩)
  have hfe : ∀ a b : Fin 2, ContinuousOn (fun s => gn.f 0 s a b) (Icc 0 gn.L) := fun a b =>
    continuousOn_pi.mp (continuousOn_pi.mp hf0 a) b
  simp only [Matrix.det_fin_two]
  exact ((hfe 0 0).mul (hfe 1 1)).sub ((hfe 0 1).mul (hfe 1 0))

lemma σ'_cont : ContinuousOn gn.σ' (Icc 0 gn.L) :=
  (Real.continuous_sqrt.comp_continuousOn gn.β0_cont).mul
    (Real.continuous_sqrt.comp_continuousOn gn.detf0_cont)

lemma σ'_pos {s : ℝ} (hs : s ∈ Ioo 0 gn.L) : 0 < gn.σ' s :=
  mul_pos (Real.sqrt_pos.mpr (gn.β_pos 0 ⟨le_rfl, gn.l₀_pos.le⟩ s (Ioo_subset_Icc_self hs)))
    (Real.sqrt_pos.mpr (gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ s hs))

lemma σ'_c2_open : ContDiffOn ℝ 2 gn.σ' (Ioo 0 gn.L) := by
  have hβ : ContDiffOn ℝ 2 (fun s => gn.β 0 s) (Ioo 0 gn.L) := fun s hs =>
    ((gn.β_c2 0 ⟨le_rfl, gn.l₀_pos⟩ s hs).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hf : ∀ i j, ContDiffOn ℝ 2 (fun s => gn.f 0 s i j) (Ioo 0 gn.L) := fun i j s hs =>
    ((gn.f_c2 i j 0 ⟨le_rfl, gn.l₀_pos⟩ s hs).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hdet : ContDiffOn ℝ 2 (fun s => (gn.f 0 s).det) (Ioo 0 gn.L) := by
    simp only [Matrix.det_fin_two]
    exact ((hf 0 0).mul (hf 1 1)).sub ((hf 0 1).mul (hf 1 0))
  unfold σ'
  refine (hβ.sqrt (fun s hs => (gn.β_pos 0 ⟨le_rfl, gn.l₀_pos.le⟩ s (Ioo_subset_Icc_self hs)).ne')).mul
    (hdet.sqrt (fun s hs => (gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ s hs).ne'))

lemma σMap_zero : gn.σMap 0 = 0 := by simp [σMap]

lemma σMap_hasDerivAt {s : ℝ} (hs : s ∈ Ioo 0 gn.L) :
    HasDerivAt gn.σMap (gn.σ' s) s := by
  have hint : IntervalIntegrable gn.σ' MeasureTheory.volume 0 s :=
    (gn.σ'_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
  exact intervalIntegral.integral_hasDerivAt_right hint
    ⟨Ioo 0 gn.L, isOpen_Ioo.mem_nhds hs,
      (gn.σ'_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    (gn.σ'_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))

lemma σMap_cont : ContinuousOn gn.σMap (Icc 0 gn.L) := by
  have hint : IntervalIntegrable gn.σ' MeasureTheory.volume 0 gn.L :=
    gn.σ'_cont.intervalIntegrable_of_Icc gn.L_pos.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [uIcc_of_le gn.L_pos.le]; exact ⟨le_rfl, gn.L_pos.le⟩)
  rwa [uIcc_of_le gn.L_pos.le] at hc

lemma σMap_strictMono : StrictMonoOn gn.σMap (Icc 0 gn.L) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 gn.L) gn.σMap_cont
  intro s hs
  rw [interior_Icc] at hs
  rw [(gn.σMap_hasDerivAt hs).deriv]
  exact gn.σ'_pos hs

lemma σ₁_pos : 0 < gn.σ₁ := by
  unfold σ₁
  rw [← gn.σMap_zero]
  exact gn.σMap_strictMono ⟨le_rfl, gn.L_pos.le⟩ ⟨gn.L_pos.le, le_rfl⟩ gn.L_pos

/-- Inverse meridian map `s(σ)` from `[0, σ₁]` back to `[0, L]`. -/
def sOfσ : ℝ → ℝ :=
  Classical.choose (exists_strictMono_inv gn.L_pos gn.σMap_cont gn.σMap_strictMono)

lemma sOfσ_spec :
    gn.sOfσ 0 = 0 ∧ gn.sOfσ gn.σ₁ = gn.L ∧
    MapsTo gn.sOfσ (Icc 0 gn.σ₁) (Icc 0 gn.L) ∧
    MapsTo gn.sOfσ (Ioo 0 gn.σ₁) (Ioo 0 gn.L) ∧
    ContinuousOn gn.sOfσ (Icc 0 gn.σ₁) ∧
    (∀ s ∈ Icc 0 gn.L, gn.sOfσ (gn.σMap s) = s) ∧
    (∀ t ∈ Icc 0 gn.σ₁, gn.σMap (gn.sOfσ t) = t) := by
  have h := Classical.choose_spec (exists_strictMono_inv gn.L_pos gn.σMap_cont gn.σMap_strictMono)
  simpa only [sOfσ, gn.σMap_zero, σ₁] using h

lemma sOfσ_deriv_and_c3 :
    (∀ t ∈ Ioo 0 gn.σ₁, HasDerivAt gn.sOfσ ((gn.σ' (gn.sOfσ t))⁻¹) t) ∧
    ContDiffOn ℝ 3 gn.sOfσ (Ioo 0 gn.σ₁) := by
  have hs := gn.sOfσ_spec
  simpa only [gn.σMap_zero, σ₁] using
    strictMono_inv_contDiffOn_three (a := 0) (b := gn.L) (σ := gn.σMap) (σ' := gn.σ')
      (inv := gn.sOfσ)
      (by simpa [gn.σMap_zero, σ₁] using hs.2.2.2.1)
      (by simpa [gn.σMap_zero, σ₁] using hs.2.2.2.2.1.mono Ioo_subset_Icc_self)
      (by simpa [gn.σMap_zero, σ₁] using fun t ht => hs.2.2.2.2.2.2 t (Ioo_subset_Icc_self ht))
      (fun s hs' => gn.σMap_hasDerivAt hs')
      (fun s hs' => gn.σ'_pos hs')
      gn.σ'_c2_open

/-- The derived `NHMetric` in the `g_{σσ} = (detL σ)⁻¹` gauge on `[0, σ₁]`. -/
def toNHMetric : NHMetric where
  Γ := fun σ => gn.Γ (gn.sOfσ σ)
  A₀ := fun σ => -gn.Γ (gn.sOfσ σ) * gn.D 0 (gn.sOfσ σ)
  k₁ := fun σ => gn.Γ (gn.sOfσ σ) * gn.a 0 (gn.sOfσ σ) 0
  k₂ := fun σ => gn.Γ (gn.sOfσ σ) * gn.a 0 (gn.sOfσ σ) 1
  l₁₁ := fun σ => gn.f 0 (gn.sOfσ σ) 0 0
  l₁₂ := fun σ => gn.f 0 (gn.sOfσ σ) 0 1
  l₂₂ := fun σ => gn.f 0 (gn.sOfσ σ) 1 1

lemma toNHMetric_detL (σ : ℝ) :
    gn.toNHMetric.detL σ = (gn.f 0 (gn.sOfσ σ)).det := by
  unfold NHMetric.detL toNHMetric
  rw [Matrix.det_fin_two, gn.f_symm 0 (gn.sOfσ σ)]
  ring

/-- The smooth coordinate pullback of `metricGN` under `(v, r, σ, φ₁, φ₂) ↦ (v, Γ(s(σ)) r, s(σ), φ₁, φ₂)`. -/
def pullbackMetric (q : ℝ × ℝ) : Matrix Slot5 Slot5 ℝ :=
  let r := q.1
  let σ := q.2
  let s := gn.sOfσ σ
  let gΓ := gn.Γ s
  let l := gΓ * r
  let ds := (gn.σ' s)⁻¹
  let fa0 := gn.f l s 0 0 * gn.a l s 0 + gn.f l s 0 1 * gn.a l s 1
  let fa1 := gn.f l s 1 0 * gn.a l s 0 + gn.f l s 1 1 * gn.a l s 1
  let fC0 := gn.f l s 0 0 * gn.C l s 0 + gn.f l s 0 1 * gn.C l s 1
  let fC1 := gn.f l s 1 0 * gn.C l s 0 + gn.f l s 1 1 * gn.C l s 1
  let gss := gn.β l s + gn.C l s 0 * fC0 + gn.C l s 1 * fC1
  !![r ^ 2 * (gΓ ^ 2 * gn.F l s), gΓ, r * (gΓ * (gn.hs l s - gn.hs 0 s) * ds),
       r * (gΓ * fa0), r * (gΓ * fa1);
     gΓ, 0, 0, 0, 0;
     r * (gΓ * (gn.hs l s - gn.hs 0 s) * ds), 0, gss * ds ^ 2, fC0 * ds, fC1 * ds;
     r * (gΓ * fa0), 0, fC0 * ds, gn.f l s 0 0, gn.f l s 0 1;
     r * (gΓ * fa1), 0, fC1 * ds, gn.f l s 1 0, gn.f l s 1 1]

private lemma pullback_phi_rates {r σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁) :
    let φ : ℝ × ℝ → ℝ × ℝ := fun z => (gn.Γ (gn.sOfσ z.2) * z.1, gn.sOfσ z.2)
    rate5 1 (fun z => (φ z).1) (r, σ) = gn.Γ (gn.sOfσ σ) ∧
    rate5 2 (fun z => (φ z).1) (r, σ) =
      r * (-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹) ∧
    rate5 1 (fun z => (φ z).2) (r, σ) = 0 ∧
    rate5 2 (fun z => (φ z).2) (r, σ) = (gn.σ' (gn.sOfσ σ))⁻¹ := by
  intro φ
  have hs : gn.sOfσ σ ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hσ
  have hds := gn.sOfσ_deriv_and_c3.1 σ hσ
  have hΓd : HasDerivAt (fun t => gn.Γ (gn.sOfσ t))
      (-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹) σ :=
    (gn.Γ_hasDerivAt hs).comp σ hds
  have ha : HasFDerivAt (fun z : ℝ × ℝ => gn.Γ (gn.sOfσ z.2))
      ((-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (r, σ) := by
    have hcomp := hΓd.hasFDerivAt.comp (r, σ) (hasFDerivAt_snd (𝕜 := ℝ))
    have hlin : (-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹) •
          ContinuousLinearMap.snd ℝ ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ
          (-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹) ∘SL
          ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v => by simp [mul_comm]
    rwa [hlin]
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => gn.Γ (gn.sOfσ z.2) * z.1)
      ((gn.Γ (gn.sOfσ σ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (r * (-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (r, σ) := by
    have hm := ha.mul (hasFDerivAt_fst (𝕜 := ℝ))
    have hlin : (gn.Γ (gn.sOfσ σ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (r * (-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ =
        (gn.Γ (gn.sOfσ σ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          r • ((-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ContinuousLinearMap.ext fun v => by simp; ring
    rwa [hlin]
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => gn.sOfσ z.2)
      (((gn.σ' (gn.sOfσ σ))⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, σ) := by
    have hcomp := hds.hasFDerivAt.comp (r, σ) (hasFDerivAt_snd (𝕜 := ℝ))
    have hlin : ((gn.σ' (gn.sOfσ σ))⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ ((gn.σ' (gn.sOfσ σ))⁻¹) ∘SL
          ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v => by simp [mul_comm]
    rwa [hlin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change fderiv ℝ _ (r, σ) (1, 0) = _; rw [h1.fderiv]; simp
  · change fderiv ℝ _ (r, σ) (0, 1) = _; rw [h1.fderiv]; simp
  · change fderiv ℝ _ (r, σ) (1, 0) = _; rw [h2.fderiv]; simp
  · change fderiv ℝ _ (r, σ) (0, 1) = _; rw [h2.fderiv]; simp

private lemma circularJac_mul_metricGN_alg
    (r gΓ hs0 hs ds F fa0 fa1 gss fC0 fC1 f00 f01 f10 f11 : ℝ) :
    let J : Matrix Slot5 Slot5 ℝ :=
      !![1, 0, 0, 0, 0;
         0, gΓ, r * (-hs0 * gΓ * ds), 0, 0;
         0, 0, ds, 0, 0;
         0, 0, 0, 1, 0;
         0, 0, 0, 0, 1]
    let l := gΓ * r
    let G : Matrix Slot5 Slot5 ℝ :=
      !![l ^ 2 * F, 1, l * hs, l * fa0, l * fa1;
         1, 0, 0, 0, 0;
         l * hs, 0, gss, fC0, fC1;
         l * fa0, 0, fC0, f00, f01;
         l * fa1, 0, fC1, f10, f11]
    !![r ^ 2 * (gΓ ^ 2 * F), gΓ, r * (gΓ * (hs - hs0) * ds), r * (gΓ * fa0), r * (gΓ * fa1);
       gΓ, 0, 0, 0, 0;
       r * (gΓ * (hs - hs0) * ds), 0, gss * ds ^ 2, fC0 * ds, fC1 * ds;
       r * (gΓ * fa0), 0, fC0 * ds, f00, f01;
       r * (gΓ * fa1), 0, fC1 * ds, f10, f11] = Jᵀ * G * J := by
  intro J l G
  let M1 : Matrix Slot5 Slot5 ℝ :=
    !![l ^ 2 * F, gΓ, r * (-hs0 * gΓ * ds) + l * hs * ds, l * fa0, l * fa1;
       1, 0, 0, 0, 0;
       l * hs, 0, gss * ds, fC0, fC1;
       l * fa0, 0, fC0 * ds, f00, f01;
       l * fa1, 0, fC1 * ds, f10, f11]
  have hGJ : G * J = M1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, J, M1, l, Matrix.mul_apply, Fin.sum_univ_five]
  rw [Matrix.mul_assoc, hGJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, M1, l, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

lemma pullbackMetric_eq_jac {r σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁) :
    let φ : ℝ × ℝ → ℝ × ℝ := fun z => (gn.Γ (gn.sOfσ z.2) * z.1, gn.sOfσ z.2)
    gn.pullbackMetric (r, σ) =
      (circularJac φ (r, σ))ᵀ * gn.metricGN (φ (r, σ)) * circularJac φ (r, σ) := by
  intro φ
  obtain ⟨hφ1_r, hφ1_s, hφ2_r, hφ2_s⟩ := gn.pullback_phi_rates (r := r) hσ
  have hJ : circularJac φ (r, σ) =
      !![1, 0, 0, 0, 0;
         0, gn.Γ (gn.sOfσ σ), r * (-gn.hs 0 (gn.sOfσ σ) * gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹), 0, 0;
         0, 0, (gn.σ' (gn.sOfσ σ))⁻¹, 0, 0;
         0, 0, 0, 1, 0;
         0, 0, 0, 0, 1] := by
    unfold circularJac
    rw [hφ1_r, hφ1_s, hφ2_r, hφ2_s]
  rw [hJ]
  exact circularJac_mul_metricGN_alg r (gn.Γ (gn.sOfσ σ)) (gn.hs 0 (gn.sOfσ σ))
    (gn.hs (gn.Γ (gn.sOfσ σ) * r) (gn.sOfσ σ)) (gn.σ' (gn.sOfσ σ))⁻¹
    (gn.F (gn.Γ (gn.sOfσ σ) * r) (gn.sOfσ σ)) _ _ _ _ _ _ _ _ _

lemma pullbackMetric_det {r σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁) :
    (gn.pullbackMetric (r, σ)).det =
      -(gn.Γ (gn.sOfσ σ) ^ 2) * (gn.σ' (gn.sOfσ σ))⁻¹ ^ 2 *
        gn.β (gn.Γ (gn.sOfσ σ) * r) (gn.sOfσ σ) * (gn.f (gn.Γ (gn.sOfσ σ) * r) (gn.sOfσ σ)).det := by
  rw [gn.pullbackMetric_eq_jac hσ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    gn.metricGN_det]
  obtain ⟨hφ1_r, hφ1_s, hφ2_r, hφ2_s⟩ := gn.pullback_phi_rates (r := r) hσ
  let J := circularJac (fun z => (gn.Γ (gn.sOfσ z.2) * z.1, gn.sOfσ z.2)) (r, σ)
  have hJ_tri : J.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [J, circularJac]
  have hJdet : J.det = gn.Γ (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹ := by
    rw [Matrix.det_of_isUpperTriangular hJ_tri, Fin.prod_univ_five]
    simp [J, circularJac, hφ1_r, hφ2_s]
  change J.det * _ * J.det = _
  rw [hJdet]; ring

lemma pullbackMetric_c2_at {r σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁)
    (hr : 0 ≤ r) (hrl : gn.Γ (gn.sOfσ σ) * r < gn.l₀) (i j : Slot5) :
    ContDiffAt ℝ 2 (fun q => gn.pullbackMetric q i j) (r, σ) := by
  have hs : gn.sOfσ σ ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hσ
  have hl : gn.Γ (gn.sOfσ σ) * r ∈ Ico 0 gn.l₀ := ⟨mul_nonneg (gn.Γ_pos _).le hr, hrl⟩
  have hs_c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.sOfσ q.2) (r, σ) :=
    ((gn.sOfσ_deriv_and_c3.2.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hσ)).comp (r, σ)
      contDiffAt_snd
  have hΓ_c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.Γ (gn.sOfσ q.2)) (r, σ) :=
    ContDiffAt.comp (g := gn.Γ) (r, σ)
      ((gn.Γ_c3_open.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hs)) hs_c2
  have hds_c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (gn.σ' (gn.sOfσ q.2))⁻¹) (r, σ) :=
    (ContDiffAt.comp (g := gn.σ') (r, σ) (gn.σ'_c2_open.contDiffAt (isOpen_Ioo.mem_nhds hs)) hs_c2).inv
      (gn.σ'_pos hs).ne'
  have hφ_c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (gn.Γ (gn.sOfσ q.2) * q.1, gn.sOfσ q.2)) (r, σ) :=
    (hΓ_c2.mul contDiffAt_fst).prodMk hs_c2
  have hφ0_c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ((0 : ℝ), gn.sOfσ q.2)) (r, σ) :=
    contDiffAt_const.prodMk hs_c2
  have hF : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.F (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2)) (r, σ) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.F p.1 p.2) (r, σ) (gn.F_c2 _ hl _ hs) hφ_c2
  have hhs : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.hs (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2)) (r, σ) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.hs p.1 p.2) (r, σ) (gn.hs_c2 _ hl _ hs) hφ_c2
  have hhs0 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.hs 0 (gn.sOfσ q.2)) (r, σ) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.hs p.1 p.2) (r, σ)
      (gn.hs_c2 0 ⟨le_rfl, gn.l₀_pos⟩ (gn.sOfσ σ) hs) hφ0_c2
  have ha : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) k) (r, σ) :=
    fun k => ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.a p.1 p.2 k) (r, σ) (gn.a_c2 k _ hl _ hs) hφ_c2
  have hβ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.β (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2)) (r, σ) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.β p.1 p.2) (r, σ) (gn.β_c2 _ hl _ hs) hφ_c2
  have hC : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) k) (r, σ) :=
    fun k => ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.C p.1 p.2 k) (r, σ) (gn.C_c2 k _ hl _ hs) hφ_c2
  have hf : ∀ u v, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) u v) (r, σ) :=
    fun u v => ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.f p.1 p.2 u v) (r, σ) (gn.f_c2 u v _ hl _ hs) hφ_c2
  have hfa0 := ((hf 0 0).mul (ha 0)).add ((hf 0 1).mul (ha 1))
  have hfa1 := ((hf 1 0).mul (ha 0)).add ((hf 1 1).mul (ha 1))
  have hfC0 := ((hf 0 0).mul (hC 0)).add ((hf 0 1).mul (hC 1))
  have hfC1 := ((hf 1 0).mul (hC 0)).add ((hf 1 1).mul (hC 1))
  have hgss := (hβ.add ((hC 0).mul hfC0)).add ((hC 1).mul hfC1)
  fin_cases i <;> fin_cases j <;>
    simp only [pullbackMetric, Matrix.of_apply, Fin.isValue]
  all_goals first
    | exact contDiffAt_const
    | exact (contDiffAt_fst.pow 2).mul ((hΓ_c2.pow 2).mul hF)
    | exact hΓ_c2
    | exact contDiffAt_fst.mul ((hΓ_c2.mul (hhs.sub hhs0)).mul hds_c2)
    | exact contDiffAt_fst.mul (hΓ_c2.mul hfa0)
    | exact contDiffAt_fst.mul (hΓ_c2.mul hfa1)
    | exact hgss.mul (hds_c2.pow 2)
    | exact hfC0.mul hds_c2
    | exact hfC1.mul hds_c2
    | exact hf 0 0
    | exact hf 0 1
    | exact hf 1 0
    | exact hf 1 1

private lemma metricGN_c2_at {y : ℝ × ℝ} (hy1 : y.1 ∈ Ico 0 gn.l₀) (hy2 : y.2 ∈ Ioo 0 gn.L)
    (a b : Slot5) :
    ContDiffAt ℝ 2 (fun q => gn.metricGN q a b) y := by
  have hF := gn.F_c2 y.1 hy1 y.2 hy2
  have hhs := gn.hs_c2 y.1 hy1 y.2 hy2
  have ha := fun k => gn.a_c2 k y.1 hy1 y.2 hy2
  have hβ := gn.β_c2 y.1 hy1 y.2 hy2
  have hC := fun k => gn.C_c2 k y.1 hy1 y.2 hy2
  have hf := fun u v => gn.f_c2 u v y.1 hy1 y.2 hy2
  have hfa0 := ((hf 0 0).mul (ha 0)).add ((hf 0 1).mul (ha 1))
  have hfa1 := ((hf 1 0).mul (ha 0)).add ((hf 1 1).mul (ha 1))
  have hfC0 := ((hf 0 0).mul (hC 0)).add ((hf 0 1).mul (hC 1))
  have hfC1 := ((hf 1 0).mul (hC 0)).add ((hf 1 1).mul (hC 1))
  have hgss := (hβ.add ((hC 0).mul hfC0)).add ((hC 1).mul hfC1)
  fin_cases a <;> fin_cases b <;>
    simp only [metricGN, Matrix.of_apply, Fin.isValue]
  all_goals first
    | exact contDiffAt_const
    | exact (contDiffAt_fst.pow 2).mul hF
    | exact contDiffAt_fst.mul hhs
    | exact contDiffAt_fst.mul hfa0
    | exact contDiffAt_fst.mul hfa1
    | exact hgss
    | exact hfC0
    | exact hfC1
    | exact hf 0 0
    | exact hf 0 1
    | exact hf 1 0
    | exact hf 1 1

/-- Vacuum holds for `pullbackMetric` on the open exterior collar `0 < r < l₀ / Γ(s(σ))`. -/
lemma pullbackMetric_ricci_zero {r σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁)
    (hr_pos : 0 < r) (hrl : gn.Γ (gn.sOfσ σ) * r < gn.l₀) (i j : Slot5) :
    ricci5 gn.pullbackMetric (r, σ) i j = 0 := by
  let U₂ : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.2 ∈ Ioo 0 gn.σ₁ ∧ gn.Γ (gn.sOfσ q.2) * q.1 < gn.l₀}
  let V₂ : Set (ℝ × ℝ) := Ioo 0 gn.l₀ ×ˢ Ioo 0 gn.L
  have hU₂ : IsOpen U₂ := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => gn.Γ (gn.sOfσ q.2) * q.1) (univ ×ˢ Ioo 0 gn.σ₁) :=
      ((gn.Γ_cont.comp (gn.sOfσ_spec.2.2.2.2.1.mono Ioo_subset_Icc_self)
        (fun t ht => Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 ht))).comp continuousOn_snd
        (fun q hq => hq.2)).mul continuousOn_fst
    have hopen1 : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 gn.σ₁} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
    have hsub : {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 gn.σ₁} ⊆ univ ×ˢ Ioo 0 gn.σ₁ :=
      fun q hq => ⟨trivial, hq.2⟩
    have hopen2 : IsOpen ({q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 gn.σ₁} ∩
        {q : ℝ × ℝ | gn.Γ (gn.sOfσ q.2) * q.1 < gn.l₀}) :=
      (hcont.mono hsub).isOpen_inter_preimage hopen1 (isOpen_Iio (a := gn.l₀))
    convert hopen2 using 1; ext q; simp [U₂, and_assoc]
  have hV₂ : IsOpen V₂ := isOpen_Ioo.prod isOpen_Ioo
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => (gn.Γ (gn.sOfσ q.2) * q.1, gn.sOfσ q.2)
  have hφ_c3 : ContDiffOn ℝ 3 φ U₂ := by
    have hs3 : ContDiffOn ℝ 3 (fun q : ℝ × ℝ => gn.sOfσ q.2) U₂ :=
      gn.sOfσ_deriv_and_c3.2.comp contDiffOn_snd (fun q hq => hq.2.1)
    have hΓ3 : ContDiffOn ℝ 3 (fun q : ℝ × ℝ => gn.Γ (gn.sOfσ q.2)) U₂ :=
      gn.Γ_c3_open.comp hs3 (fun q hq => gn.sOfσ_spec.2.2.2.1 hq.2.1)
    exact (hΓ3.mul contDiffOn_fst).prodMk hs3
  have hmaps : MapsTo φ U₂ V₂ := fun q hq =>
    ⟨⟨mul_pos (gn.Γ_pos _) hq.1, hq.2.2⟩, gn.sOfσ_spec.2.2.2.1 hq.2.1⟩
  have hG_c2 : ∀ a b, ContDiffOn ℝ 2 (fun y => gn.metricGN y a b) V₂ := fun a b y hy =>
    (gn.metricGN_c2_at ⟨hy.1.1.le, hy.1.2⟩ hy.2 a b).contDiffWithinAt
  have hg_c2 : ∀ a b, ContDiffOn ℝ 2 (fun q => gn.pullbackMetric q a b) U₂ :=
    fun a b q hq => (gn.pullbackMetric_c2_at hq.2.1 hq.1.le hq.2.2 a b).contDiffWithinAt
  have hmem_U : (r, σ) ∈ U₂ := ⟨hr_pos, hσ, hrl⟩
  have hdet_G : (gn.metricGN (φ (r, σ))).det ≠ 0 := by
    rw [gn.metricGN_det]
    have hmem := hmaps hmem_U
    have hβp := gn.β_pos _ (Ioo_subset_Icc_self hmem.1) _ (Ioo_subset_Icc_self hmem.2)
    have hdp := gn.detf_pos_open _ (Ioo_subset_Icc_self hmem.1) _ hmem.2
    nlinarith [mul_pos hβp hdp]
  have hdet_g : (gn.pullbackMetric (r, σ)).det ≠ 0 := by
    rw [gn.pullbackMetric_det hσ]
    have hmem := hmaps hmem_U
    have hβp := gn.β_pos _ (Ioo_subset_Icc_self hmem.1) _ (Ioo_subset_Icc_self hmem.2)
    have hdp := gn.detf_pos_open _ (Ioo_subset_Icc_self hmem.1) _ hmem.2
    have hΓp := gn.Γ_pos (gn.sOfσ σ)
    have hσ'p := gn.σ'_pos (gn.sOfσ_spec.2.2.2.1 hσ)
    have hpos : 0 < gn.Γ (gn.sOfσ σ) ^ 2 * (gn.σ' (gn.sOfσ σ))⁻¹ ^ 2 *
        gn.β (gn.Γ (gn.sOfσ σ) * r) (gn.sOfσ σ) * (gn.f (gn.Γ (gn.sOfσ σ) * r) (gn.sOfσ σ)).det := by
      positivity
    linarith
  exact ricci5_pullback_circular hU₂ hV₂ hφ_c3 hmaps hG_c2 (fun y _ => gn.metricGN_symm y)
    (fun y hy a b => gn.vacuum y.1 hy.1 y.2 hy.2 a b) hg_c2
    (fun q hq => gn.pullbackMetric_eq_jac hq.2.1) hmem_U hdet_g hdet_G i j

lemma toNHMetric_smoothAt {σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁) :
    gn.toNHMetric.SmoothAt σ := by
  have hs : gn.sOfσ σ ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hσ
  have hsc2 : ContDiffAt ℝ 2 gn.sOfσ σ :=
    (gn.sOfσ_deriv_and_c3.2.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hσ)
  have hΓc2 : ContDiffAt ℝ 2 (fun t => gn.Γ (gn.sOfσ t)) σ :=
    ContDiffAt.comp (g := gn.Γ) σ
      ((gn.Γ_c3_open.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hs)) hsc2
  have hcomp0 : ContDiffAt ℝ 2 (fun t : ℝ => ((0 : ℝ), gn.sOfσ t)) σ :=
    contDiffAt_const.prodMk hsc2
  have hFc2 : ContDiffAt ℝ 2 (fun t => gn.F 0 (gn.sOfσ t)) σ :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.F p.1 p.2) σ
      (gn.F_c2 0 ⟨le_rfl, gn.l₀_pos⟩ (gn.sOfσ σ) hs) hcomp0
  have hac2 : ∀ k, ContDiffAt ℝ 2 (fun t => gn.a 0 (gn.sOfσ t) k) σ := fun k =>
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.a p.1 p.2 k) σ
      (gn.a_c2 k 0 ⟨le_rfl, gn.l₀_pos⟩ (gn.sOfσ σ) hs) hcomp0
  have hfc2 : ∀ u v, ContDiffAt ℝ 2 (fun t => gn.f 0 (gn.sOfσ t) u v) σ := fun u v =>
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.f p.1 p.2 u v) σ
      (gn.f_c2 u v 0 ⟨le_rfl, gn.l₀_pos⟩ (gn.sOfσ σ) hs) hcomp0
  have hDc2 : ContDiffAt ℝ 2 (fun t => gn.D 0 (gn.sOfσ t)) σ := by
    unfold D
    exact (((hac2 0).mul (((hfc2 0 0).mul (hac2 0)).add ((hfc2 0 1).mul (hac2 1)))).add
      ((hac2 1).mul (((hfc2 1 0).mul (hac2 0)).add ((hfc2 1 1).mul (hac2 1))))).sub hFc2
  have hA0c2 : ContDiffAt ℝ 2 gn.toNHMetric.A₀ σ := (hΓc2.neg).mul hDc2
  have hk1c2 : ContDiffAt ℝ 2 gn.toNHMetric.k₁ σ := hΓc2.mul (hac2 0)
  have hk2c2 : ContDiffAt ℝ 2 gn.toNHMetric.k₂ σ := hΓc2.mul (hac2 1)
  have d1 : ∀ {u : ℝ → ℝ}, ContDiffAt ℝ 2 u σ → DifferentiableAt ℝ u σ :=
    fun hu => hu.differentiableAt (by norm_num)
  have d2 : ∀ {u : ℝ → ℝ}, ContDiffAt ℝ 2 u σ → DifferentiableAt ℝ (deriv u) σ := fun hu =>
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  exact
    { Γ_pos := gn.Γ_pos _
      detL_pos := by rw [gn.toNHMetric_detL]; exact gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ _ hs
      Γ_d := d1 hΓc2
      A₀_d := d1 hA0c2
      k₁_d := d1 hk1c2
      k₂_d := d1 hk2c2
      l₁₁_d := d1 (hfc2 0 0)
      l₁₂_d := d1 (hfc2 0 1)
      l₂₂_d := d1 (hfc2 1 1)
      Γ_dd := d2 hΓc2
      A₀_dd := d2 hA0c2
      k₁_dd := d2 hk1c2
      k₂_dd := d2 hk2c2
      l₁₁_dd := d2 (hfc2 0 0)
      l₁₂_dd := d2 (hfc2 0 1)
      l₂₂_dd := d2 (hfc2 1 1) }

lemma toNHMetric_metric_c2_at {r σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁) (i j : Slot5) :
    ContDiffAt ℝ 2 (fun q => gn.toNHMetric.metric q i j) (r, σ) := by
  have hs : gn.sOfσ σ ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hσ
  have hsc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.sOfσ q.2) (r, σ) :=
    ((gn.sOfσ_deriv_and_c3.2.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hσ)).comp (r, σ)
      contDiffAt_snd
  have hΓc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.Γ (gn.sOfσ q.2)) (r, σ) :=
    ContDiffAt.comp (g := gn.Γ) (r, σ)
      ((gn.Γ_c3_open.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hs)) hsc2
  have hcomp0 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ((0 : ℝ), gn.sOfσ q.2)) (r, σ) :=
    contDiffAt_const.prodMk hsc2
  have hFc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.F 0 (gn.sOfσ q.2)) (r, σ) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.F p.1 p.2) (r, σ)
      (gn.F_c2 0 ⟨le_rfl, gn.l₀_pos⟩ _ hs) hcomp0
  have hac2 : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.a 0 (gn.sOfσ q.2) k) (r, σ) := fun k =>
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.a p.1 p.2 k) (r, σ)
      (gn.a_c2 k 0 ⟨le_rfl, gn.l₀_pos⟩ _ hs) hcomp0
  have hfc2 : ∀ u v, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.f 0 (gn.sOfσ q.2) u v) (r, σ) := fun u v =>
    ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.f p.1 p.2 u v) (r, σ)
      (gn.f_c2 u v 0 ⟨le_rfl, gn.l₀_pos⟩ _ hs) hcomp0
  have hDc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.D 0 (gn.sOfσ q.2)) (r, σ) := by
    unfold D
    exact (((hac2 0).mul (((hfc2 0 0).mul (hac2 0)).add ((hfc2 0 1).mul (hac2 1)))).add
      ((hac2 1).mul (((hfc2 1 0).mul (hac2 0)).add ((hfc2 1 1).mul (hac2 1))))).sub hFc2
  have hA0c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.toNHMetric.A₀ q.2) (r, σ) := (hΓc2.neg).mul hDc2
  have hk1c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.toNHMetric.k₁ q.2) (r, σ) := hΓc2.mul (hac2 0)
  have hk2c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.toNHMetric.k₂ q.2) (r, σ) := hΓc2.mul (hac2 1)
  have hdetc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.toNHMetric.detL q.2) (r, σ) := by
    unfold NHMetric.detL toNHMetric
    exact ((hfc2 0 0).mul (hfc2 1 1)).sub ((hfc2 0 1).pow 2)
  have hdet_ne : gn.toNHMetric.detL σ ≠ 0 := by
    rw [gn.toNHMetric_detL]
    exact (gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ _ hs).ne'
  have hqk : ContDiffAt ℝ 2 (fun q : ℝ × ℝ =>
      gn.f 0 (gn.sOfσ q.2) 0 0 * gn.toNHMetric.k₁ q.2 ^ 2 +
        2 * gn.f 0 (gn.sOfσ q.2) 0 1 * gn.toNHMetric.k₁ q.2 * gn.toNHMetric.k₂ q.2 +
        gn.f 0 (gn.sOfσ q.2) 1 1 * gn.toNHMetric.k₂ q.2 ^ 2) (r, σ) :=
    (((hfc2 0 0).mul (hk1c2.pow 2)).add
      ((((contDiffAt_const (c := (2 : ℝ))).mul (hfc2 0 1)).mul hk1c2).mul hk2c2)).add
      ((hfc2 1 1).mul (hk2c2.pow 2))
  fin_cases i <;> fin_cases j <;>
    simp only [NHMetric.metric, toNHMetric, Matrix.of_apply, Fin.isValue]
  all_goals first
    | exact contDiffAt_const
    | exact (((hΓc2.mul hA0c2).mul (contDiffAt_fst.pow 2)).add ((contDiffAt_fst.pow 2).mul hqk))
    | exact hΓc2
    | exact contDiffAt_fst.mul (((hfc2 0 0).mul hk1c2).add ((hfc2 0 1).mul hk2c2))
    | exact contDiffAt_fst.mul (((hfc2 0 1).mul hk1c2).add ((hfc2 1 1).mul hk2c2))
    | exact hdetc2.inv hdet_ne
    | exact hfc2 0 0
    | exact hfc2 0 1
    | exact hfc2 1 1

lemma toNHMetric_det_ne_zero (r : ℝ) {σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁) :
    (gn.toNHMetric.metric (r, σ)).det ≠ 0 := by
  have hs := gn.toNHMetric_smoothAt hσ
  have hmul := gn.toNHMetric.metric_mul_inv (r, σ) hs.Γ_pos.ne' hs.detL_pos.ne'
  intro h0
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd
  exact zero_ne_one hd

/-- **The `δ → 0⁺` `C²`-scaling limit**: `ricci5 gn.toNHMetric.metric (r, σ) i j = 0` for every
`r : ℝ` and `σ ∈ (0, σ₁)`, derived from 5D vacuum of `metricGN` on the exterior `(0, l₀) × (0, L)`. -/
theorem toNHMetric_ricci_zero (r : ℝ) {σ : ℝ} (hσ : σ ∈ Ioo 0 gn.σ₁) (i j : Slot5) :
    ricci5 gn.toNHMetric.metric (r, σ) i j = 0 := by
  -- First prove for `r > 0` by taking the `δ → 0⁺` `C²`-limit of `scaleMetric δ gn.pullbackMetric`.
  have hpos : ∀ r' : ℝ, 0 < r' → ricci5 gn.toNHMetric.metric (r', σ) i j = 0 := by
    intro r' hr'
    have hs : gn.sOfσ σ ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hσ
    -- Express every entry of `scaleMetric δ gn.pullbackMetric` as `q.1^n * H(δ q.1, q.2)`
    -- matching `gn.toNHMetric.metric` at `δ = 0`.
    have hH_c2_entry : ∀ a b : Slot5,
        ∃ (n : ℕ) (H : ℝ × ℝ → ℝ),
          ContDiffAt ℝ 2 H (0, σ) ∧
          (∀ᶠ δ in 𝓝[>] (0 : ℝ),
            (fun q => scaleMetric δ gn.pullbackMetric q a b) =ᶠ[𝓝 (r', σ)]
              fun q => q.1 ^ n * H (δ * q.1, q.2)) ∧
          (fun q => gn.toNHMetric.metric q a b) =ᶠ[𝓝 (r', σ)]
            fun q => q.1 ^ n * H (0, q.2) := by
      -- Build the smooth coefficient functions `H(u, τ)` at `(0, σ)`:
      have hsc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.sOfσ q.2) (0, σ) :=
        ((gn.sOfσ_deriv_and_c3.2.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hσ)).comp (0, σ)
          contDiffAt_snd
      have hΓc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.Γ (gn.sOfσ q.2)) (0, σ) :=
        ContDiffAt.comp (g := gn.Γ) (0, σ)
          ((gn.Γ_c3_open.of_le (m := 2) (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hs)) hsc2
      have hdsc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (gn.σ' (gn.sOfσ q.2))⁻¹) (0, σ) :=
        (ContDiffAt.comp (g := gn.σ') (0, σ) (gn.σ'_c2_open.contDiffAt (isOpen_Ioo.mem_nhds hs)) hsc2).inv
          (gn.σ'_pos hs).ne'
      have hφc2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (gn.Γ (gn.sOfσ q.2) * q.1, gn.sOfσ q.2)) (0, σ) :=
        (hΓc2.mul contDiffAt_fst).prodMk hsc2
      have hφ0c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ((0 : ℝ), gn.sOfσ q.2)) (0, σ) :=
        contDiffAt_const.prodMk hsc2
      have hl0 : (0 : ℝ) ∈ Ico 0 gn.l₀ := ⟨le_rfl, gn.l₀_pos⟩
      have hF : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.F (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2)) (0, σ) :=
        ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.F p.1 p.2) (0, σ)
          (by simpa only [mul_zero] using gn.F_c2 0 hl0 (gn.sOfσ σ) hs) hφc2
      have hhs : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.hs (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2)) (0, σ) :=
        ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.hs p.1 p.2) (0, σ)
          (by simpa only [mul_zero] using gn.hs_c2 0 hl0 (gn.sOfσ σ) hs) hφc2
      have hhs0 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.hs 0 (gn.sOfσ q.2)) (0, σ) :=
        ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.hs p.1 p.2) (0, σ)
          (gn.hs_c2 0 hl0 (gn.sOfσ σ) hs) hφ0c2
      have ha : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) k) (0, σ) :=
        fun k => ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.a p.1 p.2 k) (0, σ)
          (by simpa only [mul_zero] using gn.a_c2 k 0 hl0 (gn.sOfσ σ) hs) hφc2
      have hβ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.β (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2)) (0, σ) :=
        ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.β p.1 p.2) (0, σ)
          (by simpa only [mul_zero] using gn.β_c2 0 hl0 (gn.sOfσ σ) hs) hφc2
      have hC : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) k) (0, σ) :=
        fun k => ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.C p.1 p.2 k) (0, σ)
          (by simpa only [mul_zero] using gn.C_c2 k 0 hl0 (gn.sOfσ σ) hs) hφc2
      have hf : ∀ u v, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) u v) (0, σ) :=
        fun u v => ContDiffAt.comp (g := fun p : ℝ × ℝ => gn.f p.1 p.2 u v) (0, σ)
          (by simpa only [mul_zero] using gn.f_c2 u v 0 hl0 (gn.sOfσ σ) hs) hφc2
      have hfa0 := ((hf 0 0).mul (ha 0)).add ((hf 0 1).mul (ha 1))
      have hfa1 := ((hf 1 0).mul (ha 0)).add ((hf 1 1).mul (ha 1))
      have hfC0 := ((hf 0 0).mul (hC 0)).add ((hf 0 1).mul (hC 1))
      have hfC1 := ((hf 1 0).mul (hC 0)).add ((hf 1 1).mul (hC 1))
      have hgss := (hβ.add ((hC 0).mul hfC0)).add ((hC 1).mul hfC1)
      have hnhds_σ : ∀ᶠ q : ℝ × ℝ in 𝓝 (r', σ), q.2 ∈ Ioo 0 gn.σ₁ :=
        continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hσ)
      have hδ_pos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ≠ 0 :=
        Filter.Eventually.mono self_mem_nhdsWithin fun δ (hδ : 0 < δ) => hδ.ne'
      intro a b
      fin_cases a <;> fin_cases b
      · -- (0, 0): `n = 2`, `H(u, τ) = Γ(s(τ))² * F(Γ(s(τ)) u, s(τ))`
        refine ⟨2, fun q => gn.Γ (gn.sOfσ q.2) ^ 2 * gn.F (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2),
          (hΓc2.pow 2).mul hF, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric, D, gn.f_symm 0 (gn.sOfσ q.2)]
          ring
      · -- (0, 1): `n = 0`, `H(u, τ) = Γ(s(τ))`
        refine ⟨0, fun q => gn.Γ (gn.sOfσ q.2), hΓc2, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric]
      · -- (0, 2): `n = 1`, `H(u, τ) = Γ(s(τ)) * (hs(Γ u, s) - hs(0, s)) * σ'(s)⁻¹` (vanishes at `u = 0`)
        refine ⟨1, fun q => gn.Γ (gn.sOfσ q.2) *
            (gn.hs (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) - gn.hs 0 (gn.sOfσ q.2)) *
            (gn.σ' (gn.sOfσ q.2))⁻¹,
          (hΓc2.mul (hhs.sub hhs0)).mul hdsc2, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric]
      · -- (0, 3): `n = 1`, `H(u, τ) = Γ(s) * fa0(Γ u, s)`
        refine ⟨1, fun q => gn.Γ (gn.sOfσ q.2) *
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 0 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 1 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1),
          hΓc2.mul hfa0, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric]
          exact Or.inl (by ring)
      · -- (0, 4): `n = 1`, `H(u, τ) = Γ(s) * fa1(Γ u, s)`
        refine ⟨1, fun q => gn.Γ (gn.sOfσ q.2) *
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 0 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 1 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1),
          hΓc2.mul hfa1, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric, gn.f_symm 0 (gn.sOfσ q.2)]
          exact Or.inl (by ring)
      · -- (1, 0)
        refine ⟨0, fun q => gn.Γ (gn.sOfσ q.2), hΓc2, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric]
      · -- (1, 1), (1, 2), (1, 3), (1, 4): identically 0
        refine ⟨0, fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun _ =>
          Filter.Eventually.of_forall fun _ => by simp [scaleMetric, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric]⟩
      · refine ⟨0, fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun _ =>
          Filter.Eventually.of_forall fun _ => by simp [scaleMetric, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric]⟩
      · refine ⟨0, fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun _ =>
          Filter.Eventually.of_forall fun _ => by simp [scaleMetric, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric]⟩
      · refine ⟨0, fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun _ =>
          Filter.Eventually.of_forall fun _ => by simp [scaleMetric, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric]⟩
      · -- (2, 0)
        refine ⟨1, fun q => gn.Γ (gn.sOfσ q.2) *
            (gn.hs (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) - gn.hs 0 (gn.sOfσ q.2)) *
            (gn.σ' (gn.sOfσ q.2))⁻¹,
          (hΓc2.mul (hhs.sub hhs0)).mul hdsc2, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric]
      · -- (2, 1)
        refine ⟨0, fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun _ =>
          Filter.Eventually.of_forall fun _ => by simp [scaleMetric, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric]⟩
      · -- (2, 2): `n = 0`, `H(u, τ) = gss(Γ u, s) * σ'(s)⁻²` → `(detL τ)⁻¹` at `u = 0`!
        refine ⟨0, fun q =>
            (gn.β (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) +
              gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 *
                (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 0 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
                 gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 1 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1) +
              gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 *
                (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 0 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
                 gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 1 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1)) *
              (gn.σ' (gn.sOfσ q.2))⁻¹ ^ 2,
          hgss.mul (hdsc2.pow 2), ?_, ?_⟩
        · refine Filter.Eventually.of_forall fun δ => Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
        · filter_upwards [hnhds_σ] with q hq
          have hsq : gn.sOfσ q.2 ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hq
          have hCq := gn.C_horizon (gn.sOfσ q.2) (Ioo_subset_Icc_self hsq)
          have hβp := gn.β_pos 0 ⟨le_rfl, gn.l₀_pos.le⟩ (gn.sOfσ q.2) (Ioo_subset_Icc_self hsq)
          have hdp := gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ (gn.sOfσ q.2) hsq
          simp [NHMetric.metric, hCq, gn.toNHMetric_detL]
          unfold σ'
          rw [mul_pow, Real.sq_sqrt hβp.le, Real.sq_sqrt hdp.le]
          field_simp [hβp.ne', hdp.ne']
      · -- (2, 3): `n = 0`, `H(u, τ) = fC0(Γ u, s) * σ'(s)⁻¹` (vanishes at `u = 0`)
        refine ⟨0, fun q =>
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 0 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 1 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1) *
              (gn.σ' (gn.sOfσ q.2))⁻¹,
          hfC0.mul hdsc2,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          ?_⟩
        filter_upwards [hnhds_σ] with q hq
        have hCq := gn.C_horizon (gn.sOfσ q.2) (Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 hq))
        simp [NHMetric.metric, hCq]
      · -- (2, 4)
        refine ⟨0, fun q =>
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 0 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 1 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1) *
              (gn.σ' (gn.sOfσ q.2))⁻¹,
          hfC1.mul hdsc2,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          ?_⟩
        filter_upwards [hnhds_σ] with q hq
        have hCq := gn.C_horizon (gn.sOfσ q.2) (Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 hq))
        simp [NHMetric.metric, hCq]
      · -- (3, 0)
        refine ⟨1, fun q => gn.Γ (gn.sOfσ q.2) *
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 0 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 1 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1),
          hΓc2.mul hfa0, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric]
          exact Or.inl (by ring)
      · -- (3, 1)
        refine ⟨0, fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun _ =>
          Filter.Eventually.of_forall fun _ => by simp [scaleMetric, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric]⟩
      · -- (3, 2)
        refine ⟨0, fun q =>
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 0 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 1 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1) *
              (gn.σ' (gn.sOfσ q.2))⁻¹,
          hfC0.mul hdsc2,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          ?_⟩
        filter_upwards [hnhds_σ] with q hq
        have hCq := gn.C_horizon (gn.sOfσ q.2) (Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 hq))
        simp [NHMetric.metric, hCq]
      · -- (3, 3)
        refine ⟨0, fun q => gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 0, hf 0 0,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric, toNHMetric]⟩
      · -- (3, 4)
        refine ⟨0, fun q => gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 1, hf 0 1,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric, toNHMetric]⟩
      · -- (4, 0)
        refine ⟨1, fun q => gn.Γ (gn.sOfσ q.2) *
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 0 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 1 * gn.a (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1),
          hΓc2.mul hfa1, ?_, ?_⟩
        · filter_upwards [hδ_pos] with δ hδ
          refine Filter.Eventually.of_forall fun q => ?_
          simp [scaleMetric, scaleFactor, pullbackMetric]
          field_simp [hδ]
        · refine Filter.Eventually.of_forall fun q => ?_
          simp [NHMetric.metric, toNHMetric, gn.f_symm 0 (gn.sOfσ q.2)]
          exact Or.inl (by ring)
      · -- (4, 1)
        refine ⟨0, fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun _ =>
          Filter.Eventually.of_forall fun _ => by simp [scaleMetric, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric]⟩
      · -- (4, 2)
        refine ⟨0, fun q =>
            (gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 0 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 0 +
             gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 1 * gn.C (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1) *
              (gn.σ' (gn.sOfσ q.2))⁻¹,
          hfC1.mul hdsc2,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          ?_⟩
        filter_upwards [hnhds_σ] with q hq
        have hCq := gn.C_horizon (gn.sOfσ q.2) (Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 hq))
        simp [NHMetric.metric, hCq]
      · -- (4, 3)
        refine ⟨0, fun q => gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 0, hf 1 0,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          Filter.Eventually.of_forall fun q => by
            simp [NHMetric.metric, toNHMetric, gn.f_symm 0 (gn.sOfσ q.2)]⟩
      · -- (4, 4)
        refine ⟨0, fun q => gn.f (gn.Γ (gn.sOfσ q.2) * q.1) (gn.sOfσ q.2) 1 1, hf 1 1,
          Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
            simp [scaleMetric, scaleFactor, pullbackMetric],
          Filter.Eventually.of_forall fun _ => by simp [NHMetric.metric, toNHMetric]⟩
    -- Apply `tendsto_c2_scaled_monomial` to every entry `(a, b)`
    have h0_lim : ∀ a b, Tendsto (fun δ => scaleMetric δ gn.pullbackMetric (r', σ) a b) (𝓝[>] 0)
        (𝓝 (gn.toNHMetric.metric (r', σ) a b)) := by
      intro a b
      obtain ⟨n, H, hHc2, hδ_eq, h0_eq⟩ := hH_c2_entry a b
      have hsc := tendsto_c2_scaled_monomial (r := r') (σ := σ) n hHc2
      have h0at : gn.toNHMetric.metric (r', σ) a b = r' ^ n * H (0, σ) := h0_eq.self_of_nhds
      rw [h0at]
      exact hsc.2.2.1.congr' (hδ_eq.mono fun δ hδ => hδ.self_of_nhds.symm)
    have h1_lim : ∀ c a b, Tendsto (fun δ => rate5 c (fun q => scaleMetric δ gn.pullbackMetric q a b) (r', σ))
        (𝓝[>] 0) (𝓝 (rate5 c (fun q => gn.toNHMetric.metric q a b) (r', σ))) := by
      intro c a b
      obtain ⟨n, H, hHc2, hδ_eq, h0_eq⟩ := hH_c2_entry a b
      have hsc := tendsto_c2_scaled_monomial (r := r') (σ := σ) n hHc2
      rw [rate5_congr_nhds c h0_eq]
      exact (hsc.2.2.2.1 c).congr' (hδ_eq.mono fun δ hδ => (rate5_congr_nhds c hδ).symm)
    have h2_lim : ∀ d c a b,
        Tendsto (fun δ => rate5 d (fun q => rate5 c (fun z => scaleMetric δ gn.pullbackMetric z a b) q) (r', σ))
          (𝓝[>] 0) (𝓝 (rate5 d (fun q => rate5 c (fun z => gn.toNHMetric.metric z a b) q) (r', σ))) := by
      intro d c a b
      obtain ⟨n, H, hHc2, hδ_eq, h0_eq⟩ := hH_c2_entry a b
      have hsc := tendsto_c2_scaled_monomial (r := r') (σ := σ) n hHc2
      have hr0_ev : (fun q => rate5 c (fun z => gn.toNHMetric.metric z a b) q) =ᶠ[𝓝 (r', σ)]
          fun q => rate5 c (fun z => z.1 ^ n * H (0, z.2)) q :=
        h0_eq.eventuallyEq_nhds.mono fun q hq => rate5_congr_nhds c hq
      rw [rate5_congr_nhds d hr0_ev]
      refine (hsc.2.2.2.2 d c).congr' ?_
      filter_upwards [hδ_eq] with δ hδ
      have hrδ_ev : (fun q => rate5 c (fun z => scaleMetric δ gn.pullbackMetric z a b) q) =ᶠ[𝓝 (r', σ)]
          fun q => rate5 c (fun z => z.1 ^ n * H (δ * z.1, z.2)) q :=
        hδ.eventuallyEq_nhds.mono fun q hq => rate5_congr_nhds c hq
      exact (rate5_congr_nhds d hrδ_ev).symm
    have hδ_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ gn.Γ (gn.sOfσ σ) * (δ * r') < gn.l₀ := by
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), gn.Γ (gn.sOfσ σ) * (δ * r') < gn.l₀ := by
        have ht : Tendsto (fun δ : ℝ => gn.Γ (gn.sOfσ σ) * (δ * r')) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun δ : ℝ => gn.Γ (gn.sOfσ σ) * (δ * r')) (𝓝 0) (𝓝 0) := by
            have := (tendsto_const_nhds (x := gn.Γ (gn.sOfσ σ))).mul
              ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const r')
            simpa using this
          exact h0.mono_left nhdsWithin_le_nhds
        exact ht.eventually (Iio_mem_nhds gn.l₀_pos)
      exact h1.and h2
    have h_ev_c2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (scaleMetric δ gn.pullbackMetric (r', σ)).det ≠ 0 ∧
        ∀ a b, ContDiffAt ℝ 2 (fun q => scaleMetric δ gn.pullbackMetric q a b) (r', σ) := by
      have hdet_lim : Tendsto (fun δ => (scaleMetric δ gn.pullbackMetric (r', σ)).det) (𝓝[>] 0)
          (𝓝 (gn.toNHMetric.metric (r', σ)).det) := by
        simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        exact tendsto_finsetSum _ fun τ _ =>
          tendsto_const_nhds.mul (tendsto_finsetProd _ fun k _ => h0_lim (τ k) k)
      have hdet_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (scaleMetric δ gn.pullbackMetric (r', σ)).det ≠ 0 :=
        hdet_lim.eventually (isOpen_ne.mem_nhds (gn.toNHMetric_det_ne_zero r' hσ))
      filter_upwards [hdet_ev, hδ_small] with δ hdetδ ⟨hδp, hδl⟩
      refine ⟨hdetδ, fun a b => ?_⟩
      have hpb_c2 := gn.pullbackMetric_c2_at hσ (mul_pos hδp hr').le hδl a b
      have hL : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (δ * q.1, q.2)) (r', σ) :=
        (contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd
      exact contDiffAt_const.mul
        (ContDiffAt.comp (g := fun q => gn.pullbackMetric q a b) (r', σ) hpb_c2 hL)
    have hric_lim := ricci5_tendsto_of_c2 (fun δ => scaleMetric δ gn.pullbackMetric)
      gn.toNHMetric.metric (r', σ) (gn.toNHMetric_det_ne_zero r' hσ)
      (fun a b => gn.toNHMetric_metric_c2_at hσ a b) h_ev_c2 h0_lim h1_lim h2_lim i j
    have hric_zero_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ricci5 (scaleMetric δ gn.pullbackMetric) (r', σ) i j = 0 := by
      filter_upwards [hδ_small] with δ ⟨hδp, hδl⟩
      have hopen : IsOpen {q : ℝ × ℝ | 0 < δ * q.1 ∧ q.2 ∈ Ioo 0 gn.σ₁ ∧
          gn.Γ (gn.sOfσ q.2) * (δ * q.1) < gn.l₀} := by
        have hcont : ContinuousOn (fun q : ℝ × ℝ => gn.Γ (gn.sOfσ q.2) * (δ * q.1)) (univ ×ˢ Ioo 0 gn.σ₁) :=
          ((gn.Γ_cont.comp (gn.sOfσ_spec.2.2.2.2.1.mono Ioo_subset_Icc_self)
            (fun t ht => Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 ht))).comp continuousOn_snd
            (fun q hq => hq.2)).mul (continuousOn_const.mul continuousOn_fst)
        have ho1 : IsOpen {q : ℝ × ℝ | 0 < δ * q.1 ∧ q.2 ∈ Ioo 0 gn.σ₁} :=
          (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
            (isOpen_Ioo.preimage continuous_snd)
        convert (hcont.mono (fun q hq => ⟨trivial, hq.2⟩)).isOpen_inter_preimage ho1 (isOpen_Iio (a := gn.l₀)) using 1
        ext q; simp [and_assoc]
      have hmem : (r', σ) ∈ {q : ℝ × ℝ | 0 < δ * q.1 ∧ q.2 ∈ Ioo 0 gn.σ₁ ∧
          gn.Γ (gn.sOfσ q.2) * (δ * q.1) < gn.l₀} := ⟨mul_pos hδp hr', hσ, hδl⟩
      have hdet_q : ∀ᶠ q in 𝓝 (r', σ), (gn.pullbackMetric (δ * q.1, q.2)).det ≠ 0 := by
        filter_upwards [hopen.mem_nhds hmem] with q hq
        rw [gn.pullbackMetric_det hq.2.1]
        have hsq := gn.sOfσ_spec.2.2.2.1 hq.2.1
        have hβp := gn.β_pos _ ⟨mul_nonneg (gn.Γ_pos _).le hq.1.le, hq.2.2.le⟩ _ (Ioo_subset_Icc_self hsq)
        have hdp := gn.detf_pos_open _ ⟨mul_nonneg (gn.Γ_pos _).le hq.1.le, hq.2.2.le⟩ _ hsq
        have hΓp := gn.Γ_pos (gn.sOfσ q.2)
        have hσ'p := gn.σ'_pos hsq
        have hp : 0 < gn.Γ (gn.sOfσ q.2) ^ 2 * (gn.σ' (gn.sOfσ q.2))⁻¹ ^ 2 *
            gn.β (gn.Γ (gn.sOfσ q.2) * (δ * q.1)) (gn.sOfσ q.2) *
            (gn.f (gn.Γ (gn.sOfσ q.2) * (δ * q.1)) (gn.sOfσ q.2)).det := by positivity
        linarith
      have hdiff_q : ∀ᶠ q in 𝓝 (r', σ), ∀ a b,
          DifferentiableAt ℝ (fun z => gn.pullbackMetric z a b) (δ * q.1, q.2) := by
        filter_upwards [hopen.mem_nhds hmem] with q hq a b
        exact (gn.pullbackMetric_c2_at hq.2.1 hq.1.le hq.2.2 a b).differentiableAt (by norm_num)
      have hΓdiff : ∀ a u v, DifferentiableAt ℝ
          (fun z => Coordinate.christoffel rate5 gn.pullbackMetric z a u v) (δ * r', σ) := fun a u v =>
        differentiableAt_christoffel_rate5
          (fun m n => gn.pullbackMetric_c2_at hσ (mul_pos hδp hr').le hδl m n) hdet_q.self_of_nhds a u v
      rw [scaleMetric_ricci hδp.ne' gn.pullbackMetric (r', σ) hdet_q hdiff_q hΓdiff i j,
        gn.pullbackMetric_ricci_zero hσ (mul_pos hδp hr') hδl i j, mul_zero]
    exact tendsto_nhds_unique hric_lim (tendsto_const_nhds.congr' (hric_zero_ev.mono fun _ h => h.symm))
  -- Now extend from `r > 0` to all `r : ℝ` using `scaleMetric (-1)` symmetry and continuity at `r = 0`.
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hscale_neg : scaleMetric (-1) gn.toNHMetric.metric = gn.toNHMetric.metric := by
      ext q a b
      fin_cases a <;> fin_cases b <;>
        simp [scaleMetric, scaleFactor, NHMetric.metric]
    have hdet_ev : ∀ᶠ q in 𝓝 (r, σ), (gn.toNHMetric.metric ((-1) * q.1, q.2)).det ≠ 0 := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hσ)] with q hq
      exact gn.toNHMetric_det_ne_zero ((-1) * q.1) hq
    have hdiff_ev : ∀ᶠ q in 𝓝 (r, σ), ∀ a b,
        DifferentiableAt ℝ (fun z => gn.toNHMetric.metric z a b) ((-1) * q.1, q.2) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hσ)] with q hq a b
      exact (gn.toNHMetric_metric_c2_at hq a b).differentiableAt (by norm_num)
    have hΓdiff : ∀ a u v, DifferentiableAt ℝ
        (fun z => Coordinate.christoffel rate5 gn.toNHMetric.metric z a u v) ((-1) * r, σ) := fun a u v =>
      differentiableAt_christoffel_rate5 (fun m n => gn.toNHMetric_metric_c2_at (r := (-1) * r) hσ m n)
        (gn.toNHMetric_det_ne_zero ((-1) * r) hσ) a u v
    have h1 := scaleMetric_ricci (δ := -1) (by norm_num) gn.toNHMetric.metric (r, σ)
      hdet_ev hdiff_ev hΓdiff i j
    rw [hscale_neg] at h1
    rw [h1, hpos ((-1) * r) (by linarith), mul_zero]
  · -- At `r = 0`: apply `ricci5_tendsto_of_c2` to radial translates `q ↦ metric (q.1 + δ, q.2)`!
    have htr_lim : Tendsto (fun δ : ℝ => ricci5 (fun q => gn.toNHMetric.metric (q.1 + δ, q.2)) (0, σ) i j)
        (𝓝[>] 0) (𝓝 (ricci5 gn.toNHMetric.metric (0, σ) i j)) := by
      have hmap : Tendsto (fun δ : ℝ => (δ, σ)) (𝓝[>] 0) (𝓝 ((0 : ℝ), σ)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      refine ricci5_tendsto_of_c2 (fun δ q => gn.toNHMetric.metric (q.1 + δ, q.2))
        gn.toNHMetric.metric (0, σ) (gn.toNHMetric_det_ne_zero 0 hσ)
        (fun a b => gn.toNHMetric_metric_c2_at hσ a b) ?_ ?_ ?_ ?_ i j
      · refine Filter.Eventually.of_forall fun δ => ⟨?_, fun a b => ?_⟩
        · simpa using gn.toNHMetric_det_ne_zero δ hσ
        · have hc2 := gn.toNHMetric_metric_c2_at (r := 0 + δ) hσ a b
          exact hc2.comp (0, σ) ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
      · intro a b
        have hc : Tendsto (fun δ : ℝ => gn.toNHMetric.metric (δ, σ) a b) (𝓝[>] 0)
            (𝓝 (gn.toNHMetric.metric (0, σ) a b)) :=
          (gn.toNHMetric_metric_c2_at (r := 0) hσ a b).continuousAt.tendsto.comp hmap
        exact hc.congr fun δ => by rw [zero_add]
      · intro c a b
        have hc : Tendsto (fun δ : ℝ => rate5 c (fun q => gn.toNHMetric.metric q a b) (δ, σ))
            (𝓝[>] 0) (𝓝 (rate5 c (fun q => gn.toNHMetric.metric q a b) (0, σ))) :=
          (rate5_contDiffAt (m := 1) (gn.toNHMetric_metric_c2_at (r := 0) hσ a b) c).continuousAt.tendsto.comp hmap
        exact hc.congr fun δ => by
          rw [rate5_translate_r c (fun z => gn.toNHMetric.metric z a b) δ (0, σ), zero_add]
      · intro d c a b
        have hc : Tendsto (fun δ : ℝ =>
            rate5 d (rate5 c (fun q => gn.toNHMetric.metric q a b)) (δ, σ))
            (𝓝[>] 0) (𝓝 (rate5 d (rate5 c (fun q => gn.toNHMetric.metric q a b)) (0, σ))) :=
          (rate5_contDiffAt (m := 0)
            (rate5_contDiffAt (m := 1) (gn.toNHMetric_metric_c2_at (r := 0) hσ a b) c) d).continuousAt.tendsto.comp hmap
        refine hc.congr fun δ => ?_
        have heq : (fun q => rate5 c (fun z => gn.toNHMetric.metric (z.1 + δ, z.2) a b) q) =
            fun q => rate5 c (fun z => gn.toNHMetric.metric z a b) (q.1 + δ, q.2) :=
          funext fun q => rate5_translate_r c (fun z => gn.toNHMetric.metric z a b) δ q
        rw [heq, rate5_translate_r d (rate5 c (fun z => gn.toNHMetric.metric z a b)) δ (0, σ), zero_add]
    have hzero_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ricci5 (fun q => gn.toNHMetric.metric (q.1 + δ, q.2)) (0, σ) i j = 0 := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [ricci5_translate_r, zero_add]
      exact hpos δ hδ
    exact tendsto_nhds_unique htr_lim (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm))
  · exact hpos r hr_pos

/-- General pole boundary-condition & integrability lemma for `s ↦ σ(s)` reparametrization:
for any `C²` function `u` on `[0, L]` with `u'(0) = u'(L) = 0`, the pulled-back flux
`σ ↦ detL(σ) * deriv (u ∘ sOfσ) σ` is continuous on `[0, σ₁]`, vanishes at `0` and `σ₁`,
and its derivative is `IntervalIntegrable` on `[0, σ₁]`. -/
private lemma reparam_flux_regularity {u u' u'' : ℝ → ℝ}
    (hu_d : ∀ s ∈ Icc 0 gn.L, HasDerivWithinAt u (u' s) (Icc 0 gn.L) s)
    (hu'_d : ∀ s ∈ Icc 0 gn.L, HasDerivWithinAt u' (u'' s) (Icc 0 gn.L) s)
    (hu'_cont : ContinuousOn u' (Icc 0 gn.L))
    (hu''_cont : ContinuousOn u'' (Icc 0 gn.L))
    (hu'_left : u' 0 = 0) (hu'_right : u' gn.L = 0) :
    ContinuousOn (fun σ => gn.toNHMetric.detL σ * deriv (fun t => u (gn.sOfσ t)) σ) (Icc 0 gn.σ₁) ∧
    gn.toNHMetric.detL 0 * deriv (fun t => u (gn.sOfσ t)) 0 = 0 ∧
    gn.toNHMetric.detL gn.σ₁ * deriv (fun t => u (gn.sOfσ t)) gn.σ₁ = 0 ∧
    IntervalIntegrable
      (fun σ => deriv (fun t => gn.toNHMetric.detL t * deriv (fun x => u (gn.sOfσ x)) t) σ)
      MeasureTheory.volume 0 gn.σ₁ := by
  let φ : ℝ → ℝ := fun s => Real.sqrt (gn.f 0 s).det
  let ψ : ℝ → ℝ := fun s => (φ s / Real.sqrt (gn.β 0 s)) * u' s
  have hφ0 : φ 0 = 0 := by simp [φ, gn.detf_axis_left 0 ⟨le_rfl, gn.l₀_pos.le⟩]
  have hφL : φ gn.L = 0 := by simp [φ, gn.detf_axis_right 0 ⟨le_rfl, gn.l₀_pos.le⟩]
  have hflux_eq : ∀ σ ∈ Icc 0 gn.σ₁,
      gn.toNHMetric.detL σ * deriv (fun t => u (gn.sOfσ t)) σ = ψ (gn.sOfσ σ) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with rfl | h0
    · rw [gn.toNHMetric_detL, gn.sOfσ_spec.1, gn.detf_axis_left 0 ⟨le_rfl, gn.l₀_pos.le⟩, zero_mul]
      simp [ψ, hφ0]
    · rcases eq_or_lt_of_le hσ.2 with rfl | h1
      · rw [gn.toNHMetric_detL, gn.sOfσ_spec.2.1, gn.detf_axis_right 0 ⟨le_rfl, gn.l₀_pos.le⟩, zero_mul]
        simp [ψ, hφL]
      · have hσ_oo : σ ∈ Ioo 0 gn.σ₁ := ⟨h0, h1⟩
        have hs : gn.sOfσ σ ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hσ_oo
        have hu_at : HasDerivAt u (u' (gn.sOfσ σ)) (gn.sOfσ σ) :=
          (hu_d (gn.sOfσ σ) (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have hcomp : HasDerivAt (fun t => u (gn.sOfσ t))
            (u' (gn.sOfσ σ) * (gn.σ' (gn.sOfσ σ))⁻¹) σ :=
          hu_at.comp σ (gn.sOfσ_deriv_and_c3.1 σ hσ_oo)
        rw [hcomp.deriv, gn.toNHMetric_detL]
        have hβp := gn.β_pos 0 ⟨le_rfl, gn.l₀_pos.le⟩ (gn.sOfσ σ) (Ioo_subset_Icc_self hs)
        have hdp := gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ (gn.sOfσ σ) hs
        dsimp only [ψ, φ, σ']
        have hsq : Real.sqrt (gn.f 0 (gn.sOfσ σ)).det ^ 2 =
            (gn.f 0 (gn.sOfσ σ)).det := Real.sq_sqrt hdp.le
        have hφp : Real.sqrt (gn.f 0 (gn.sOfσ σ)).det ≠ 0 := (Real.sqrt_pos.mpr hdp).ne'
        have hβsq : Real.sqrt (gn.β 0 (gn.sOfσ σ)) ≠ 0 := (Real.sqrt_pos.mpr hβp).ne'
        field_simp [hφp, hβsq]
        rw [hsq]; ring
  have hψ_cont : ContinuousOn ψ (Icc 0 gn.L) := by
    unfold ψ φ
    exact ((Real.continuous_sqrt.comp_continuousOn gn.detf0_cont).div
      (Real.continuous_sqrt.comp_continuousOn gn.β0_cont)
      (fun s hs => (Real.sqrt_pos.mpr (gn.β_pos 0 ⟨le_rfl, gn.l₀_pos.le⟩ s hs)).ne')).mul hu'_cont
  have hflux_cont : ContinuousOn
      (fun σ => gn.toNHMetric.detL σ * deriv (fun t => u (gn.sOfσ t)) σ) (Icc 0 gn.σ₁) :=
    (hψ_cont.comp gn.sOfσ_spec.2.2.2.2.1 gn.sOfσ_spec.2.2.1).congr hflux_eq
  have hleft : gn.toNHMetric.detL 0 * deriv (fun t => u (gn.sOfσ t)) 0 = 0 := by
    rw [hflux_eq 0 ⟨le_rfl, gn.σ₁_pos.le⟩, gn.sOfσ_spec.1]; simp [ψ, hφ0]
  have hright : gn.toNHMetric.detL gn.σ₁ * deriv (fun t => u (gn.sOfσ t)) gn.σ₁ = 0 := by
    rw [hflux_eq gn.σ₁ ⟨gn.σ₁_pos.le, le_rfl⟩, gn.sOfσ_spec.2.1]; simp [ψ, hφL]
  -- Define continuous quotient `q(s) = u'(s) / φ(s)` on `[0, L]` via its endpoint limits `u''(0)/φ'(0)` and `u''(L)/φ'(L)`.
  let qRatio : ℝ → ℝ := fun s =>
    if s = 0 then u'' 0 / gn.sqrtDetf0' 0
    else if s = gn.L then u'' gn.L / gn.sqrtDetf0' gn.L
    else u' s / φ s
  have hq_cont : ContinuousOn qRatio (Icc 0 gn.L) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · -- Continuity from the right at `s = 0` using `hasDerivWithinAt_iff_tendsto_slope`
      have h1 : Tendsto (fun t => (u' t - u' 0) / (t - 0)) (𝓝[>] (0 : ℝ)) (𝓝 (u'' 0)) := by
        have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hu'_d 0 ⟨le_rfl, gn.L_pos.le⟩)
        have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 gn.L \ {0}] 0 :=
          le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
            filter_upwards [Ioo_mem_nhdsGT gn.L_pos] with t ht
            exact ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))
        exact (hd.mono_left hle).congr fun t => by simp [slope_def_field]
      have h2 : Tendsto (fun t => (φ t - φ 0) / (t - 0)) (𝓝[>] (0 : ℝ)) (𝓝 (gn.sqrtDetf0' 0)) := by
        have hd := hasDerivWithinAt_iff_tendsto_slope.mp (gn.sqrtDetf0_deriv 0 ⟨le_rfl, gn.L_pos.le⟩)
        have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 gn.L \ {0}] 0 :=
          le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
            filter_upwards [Ioo_mem_nhdsGT gn.L_pos] with t ht
            exact ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))
        exact (hd.mono_left hle).congr fun t => by simp [slope_def_field, φ]
      have hdiv := h1.div h2 gn.sqrtDetf0'_left_pos.ne'
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      have hq0 : qRatio 0 = u'' 0 / gn.sqrtDetf0' 0 := by simp [qRatio]
      rw [hq0]
      intro ε hε
      have hev := (Metric.tendsto_nhds.mp hdiv) ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_spec⟩ := hev
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min δ gn.L, lt_min hδ gn.L_pos, fun x hx hmem => ?_⟩
      by_cases hx0 : x = 0
      · simp [qRatio, hx0, hε]
      · have hx_pos : 0 < x := lt_of_le_of_ne hmem.1 (Ne.symm hx0)
        have hx_lt_L : x < gn.L := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx
          exact hx.trans_le (min_le_right _ _)
        have hx_dist : dist x 0 < δ := hx.trans_le (min_le_left _ _)
        have hlt := hδ_spec hx_dist hx_pos
        have hq_val : qRatio x = (u' x - u' 0) / (x - 0) / ((φ x - φ 0) / (x - 0)) := by
          simp only [qRatio, hx0, hx_lt_L.ne, ↓reduceIte, hu'_left, hφ0, sub_zero]
          field_simp [hx_pos.ne']
        rwa [hq_val]
    · rcases eq_or_lt_of_le hs.2 with rfl | h1
      · -- Continuity from the left at `s = L`
        have h1 : Tendsto (fun t => (u' t - u' gn.L) / (t - gn.L)) (𝓝[<] gn.L) (𝓝 (u'' gn.L)) := by
          have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hu'_d gn.L ⟨gn.L_pos.le, le_rfl⟩)
          have hle : 𝓝[<] gn.L ≤ 𝓝[Icc 0 gn.L \ {gn.L}] gn.L :=
            le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
              filter_upwards [Ioo_mem_nhdsLT gn.L_pos] with t ht
              exact ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩))
          exact (hd.mono_left hle).congr fun t => by simp [slope_def_field]
        have h2 : Tendsto (fun t => (φ t - φ gn.L) / (t - gn.L)) (𝓝[<] gn.L) (𝓝 (gn.sqrtDetf0' gn.L)) := by
          have hd := hasDerivWithinAt_iff_tendsto_slope.mp (gn.sqrtDetf0_deriv gn.L ⟨gn.L_pos.le, le_rfl⟩)
          have hle : 𝓝[<] gn.L ≤ 𝓝[Icc 0 gn.L \ {gn.L}] gn.L :=
            le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
              filter_upwards [Ioo_mem_nhdsLT gn.L_pos] with t ht
              exact ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩))
          exact (hd.mono_left hle).congr fun t => by simp [slope_def_field, φ]
        have hdiv := h1.div h2 gn.sqrtDetf0'_right_neg.ne
        rw [ContinuousWithinAt, Metric.tendsto_nhds]
        have hqL : qRatio gn.L = u'' gn.L / gn.sqrtDetf0' gn.L := by simp [qRatio, gn.L_pos.ne']
        rw [hqL]
        intro ε hε
        have hev := (Metric.tendsto_nhds.mp hdiv) ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hδ_spec⟩ := hev
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨min δ gn.L, lt_min hδ gn.L_pos, fun x hx hmem => ?_⟩
        by_cases hxL : x = gn.L
        · simp [qRatio, gn.L_pos.ne', hxL, hε]
        · have hx_lt : x < gn.L := lt_of_le_of_ne hmem.2 hxL
          have hx_pos : 0 < x := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)] at hx
            have hle : min δ gn.L ≤ gn.L := min_le_right _ _
            linarith
          have hx_dist : dist x gn.L < δ := hx.trans_le (min_le_left _ _)
          have hlt := hδ_spec hx_dist hx_lt
          have hne : x - gn.L ≠ 0 := sub_ne_zero.mpr hx_lt.ne
          have hq_val : qRatio x =
              (u' x - u' gn.L) / (x - gn.L) / ((φ x - φ gn.L) / (x - gn.L)) := by
            simp only [qRatio, hx_pos.ne', hxL, ↓reduceIte, hu'_right, hφL, sub_zero]
            field_simp [hne]
          rwa [hq_val]
      · -- Interior point `s ∈ (0, L)`
        have hmem : Ioo 0 gn.L ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨h0, h1⟩
        have heq_ev : qRatio =ᶠ[𝓝 s] fun t => u' t / φ t := by
          filter_upwards [hmem] with t ht
          simp [qRatio, ht.1.ne', ht.2.ne]
        have hcont_at : ContinuousAt (fun t => u' t / φ t) s :=
          (hu'_cont.continuousAt (Icc_mem_nhds h0 h1)).div
            ((Real.continuous_sqrt.comp_continuousOn gn.detf0_cont).continuousAt (Icc_mem_nhds h0 h1))
            (Real.sqrt_pos.mpr (gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ s ⟨h0, h1⟩)).ne'
        exact (hcont_at.congr heq_ev.symm).continuousWithinAt
  -- Continuous majorant `gCont(s) = u''(s)/β₀(s) - β₀'(s) u'(s) / (2 β₀(s)²) + φ'(s) qRatio(s) / β₀(s)`
  let gCont : ℝ → ℝ := fun s =>
    u'' s / gn.β 0 s - gn.β0' s * u' s / (2 * gn.β 0 s ^ 2) +
      gn.sqrtDetf0' s * qRatio s / gn.β 0 s
  have hg_cont : ContinuousOn gCont (Icc 0 gn.L) := by
    have hβ_ne : ∀ s ∈ Icc 0 gn.L, gn.β 0 s ≠ 0 := fun s hs =>
      (gn.β_pos 0 ⟨le_rfl, gn.l₀_pos.le⟩ s hs).ne'
    have h2β2 : ∀ s ∈ Icc 0 gn.L, 2 * gn.β 0 s ^ 2 ≠ 0 := fun s hs =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hβ_ne s hs))
    exact ((hu''_cont.div gn.β0_cont hβ_ne).sub
      ((gn.β0'_cont.mul hu'_cont).div (continuousOn_const.mul (gn.β0_cont.pow 2)) h2β2)).add
      ((gn.sqrtDetf0'_cont.mul hq_cont).div gn.β0_cont hβ_ne)
  have hg_int : IntervalIntegrable (fun σ => gCont (gn.sOfσ σ)) MeasureTheory.volume 0 gn.σ₁ :=
    (hg_cont.comp gn.sOfσ_spec.2.2.2.2.1 gn.sOfσ_spec.2.2.1).intervalIntegrable_of_Icc gn.σ₁_pos.le
  -- Show the actual derivative agrees with `gCont ∘ sOfσ` on `(0, σ₁)` (hence a.e. on `[0, σ₁]`)
  have hderiv_ae : ∀ σ ∈ Ioo 0 gn.σ₁,
      deriv (fun t => gn.toNHMetric.detL t * deriv (fun x => u (gn.sOfσ x)) t) σ =
        gCont (gn.sOfσ σ) := by
    intro σ hσ
    have hs : gn.sOfσ σ ∈ Ioo 0 gn.L := gn.sOfσ_spec.2.2.2.1 hσ
    have hs_cc : gn.sOfσ σ ∈ Icc 0 gn.L := Ioo_subset_Icc_self hs
    have hβp := gn.β_pos 0 ⟨le_rfl, gn.l₀_pos.le⟩ (gn.sOfσ σ) hs_cc
    have hdp := gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ (gn.sOfσ σ) hs
    have hφ_at : HasDerivAt φ (gn.sqrtDetf0' (gn.sOfσ σ)) (gn.sOfσ σ) :=
      (gn.sqrtDetf0_deriv (gn.sOfσ σ) hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hβ_at : HasDerivAt (fun t => gn.β 0 t) (gn.β0' (gn.sOfσ σ)) (gn.sOfσ σ) :=
      (gn.β0_deriv (gn.sOfσ σ) hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hsqβ_at : HasDerivAt (fun t => Real.sqrt (gn.β 0 t))
        (gn.β0' (gn.sOfσ σ) / (2 * Real.sqrt (gn.β 0 (gn.sOfσ σ)))) (gn.sOfσ σ) := by
      have hcomp : HasDerivAt (fun t => Real.sqrt (gn.β 0 t))
          (1 / (2 * Real.sqrt (gn.β 0 (gn.sOfσ σ))) * gn.β0' (gn.sOfσ σ)) (gn.sOfσ σ) :=
        (Real.hasDerivAt_sqrt hβp.ne').comp (gn.sOfσ σ) hβ_at
      convert hcomp using 1; ring
    have hu'_at : HasDerivAt u' (u'' (gn.sOfσ σ)) (gn.sOfσ σ) :=
      (hu'_d (gn.sOfσ σ) hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hψ_at : HasDerivAt ψ
        ((gn.sqrtDetf0' (gn.sOfσ σ) * Real.sqrt (gn.β 0 (gn.sOfσ σ)) -
            φ (gn.sOfσ σ) * (gn.β0' (gn.sOfσ σ) / (2 * Real.sqrt (gn.β 0 (gn.sOfσ σ))))) /
            Real.sqrt (gn.β 0 (gn.sOfσ σ)) ^ 2 * u' (gn.sOfσ σ) +
          (φ (gn.sOfσ σ) / Real.sqrt (gn.β 0 (gn.sOfσ σ))) * u'' (gn.sOfσ σ)) (gn.sOfσ σ) :=
      (hφ_at.div hsqβ_at (Real.sqrt_pos.mpr hβp).ne').mul hu'_at
    have hcomp : HasDerivAt (fun t => ψ (gn.sOfσ t))
        (((gn.sqrtDetf0' (gn.sOfσ σ) * Real.sqrt (gn.β 0 (gn.sOfσ σ)) -
            φ (gn.sOfσ σ) * (gn.β0' (gn.sOfσ σ) / (2 * Real.sqrt (gn.β 0 (gn.sOfσ σ))))) /
            Real.sqrt (gn.β 0 (gn.sOfσ σ)) ^ 2 * u' (gn.sOfσ σ) +
          (φ (gn.sOfσ σ) / Real.sqrt (gn.β 0 (gn.sOfσ σ))) * u'' (gn.sOfσ σ)) *
          (gn.σ' (gn.sOfσ σ))⁻¹) σ :=
      hψ_at.comp σ (gn.sOfσ_deriv_and_c3.1 σ hσ)
    have hev : (fun t => gn.toNHMetric.detL t * deriv (fun x => u (gn.sOfσ x)) t) =ᶠ[𝓝 σ]
        fun t => ψ (gn.sOfσ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hσ] with t ht
      exact hflux_eq t (Ioo_subset_Icc_self ht)
    rw [hev.deriv_eq, hcomp.deriv]
    have hq_val : qRatio (gn.sOfσ σ) = u' (gn.sOfσ σ) / φ (gn.sOfσ σ) := by
      simp [qRatio, hs.1.ne', hs.2.ne]
    dsimp only [gCont, σ', φ] at *
    rw [hq_val]
    have hsqβ_ne : Real.sqrt (gn.β 0 (gn.sOfσ σ)) ≠ 0 := (Real.sqrt_pos.mpr hβp).ne'
    have hφ_ne : Real.sqrt (gn.f 0 (gn.sOfσ σ)).det ≠ 0 := (Real.sqrt_pos.mpr hdp).ne'
    have hsqβ_sq : Real.sqrt (gn.β 0 (gn.sOfσ σ)) ^ 2 = gn.β 0 (gn.sOfσ σ) := Real.sq_sqrt hβp.le
    rw [hsqβ_sq]
    field_simp [hβp.ne', hsqβ_ne, hφ_ne]
    rw [hsqβ_sq]; ring
  have hint : IntervalIntegrable
      (fun σ => deriv (fun t => gn.toNHMetric.detL t * deriv (fun x => u (gn.sOfσ x)) t) σ)
      MeasureTheory.volume 0 gn.σ₁ := by
    refine hg_int.congr_ae ?_
    have hne : ∀ᵐ σ ∂MeasureTheory.volume, σ ≠ gn.σ₁ := MeasureTheory.ae_iff.mpr (by simp)
    show ∀ᵐ σ ∂MeasureTheory.volume.restrict (uIoc 0 gn.σ₁),
      gCont (gn.sOfσ σ) = deriv (fun t => gn.toNHMetric.detL t * deriv (fun x => u (gn.sOfσ x)) t) σ
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le gn.σ₁_pos.le]
    filter_upwards [hne] with σ hne hmem
    exact (hderiv_ae σ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).symm
  exact ⟨hflux_cont, hleft, hright, hint⟩

/-- **Bridge 2(a) Main Theorem**: Every smooth 5D pure-vacuum circular Gaussian-null collar
unconditionally yields `gn.toNHMetric.VacuumHorizonData 0 gn.σ₁` in the `g_{σσ} = (detL σ)⁻¹` gauge. -/
theorem vacuumHorizonData : gn.toNHMetric.VacuumHorizonData 0 gn.σ₁ := by
  have hs_map := gn.sOfσ_spec.2.2.1
  have hs_cont := gn.sOfσ_spec.2.2.2.2.1
  have hF0_cont : ContinuousOn (fun s => gn.F 0 s) (Icc 0 gn.L) :=
    gn.F_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨⟨le_rfl, gn.l₀_pos.le⟩, hs⟩)
  have ha0_cont : ∀ i, ContinuousOn (fun s => gn.a 0 s i) (Icc 0 gn.L) := fun i =>
    (gn.a_cont i).comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨⟨le_rfl, gn.l₀_pos.le⟩, hs⟩)
  have hf0_cont : ∀ i j, ContinuousOn (fun s => gn.f 0 s i j) (Icc 0 gn.L) := fun i j =>
    (continuousOn_pi.mp (continuousOn_pi.mp
      (gn.f_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs => ⟨⟨le_rfl, gn.l₀_pos.le⟩, hs⟩)) i) j)
  have hD0_cont : ContinuousOn (fun s => gn.D 0 s) (Icc 0 gn.L) := by
    unfold D
    exact (((ha0_cont 0).mul (((hf0_cont 0 0).mul (ha0_cont 0)).add ((hf0_cont 0 1).mul (ha0_cont 1)))).add
      ((ha0_cont 1).mul (((hf0_cont 1 0).mul (ha0_cont 0)).add ((hf0_cont 1 1).mul (ha0_cont 1))))).sub hF0_cont
  -- Apply `reparam_flux_regularity` to `Γ`
  have hΓ_flux := gn.reparam_flux_regularity
    (u := gn.Γ) (u' := fun s => -gn.hs 0 s * gn.Γ s)
    (u'' := fun s => -gn.hs0' s * gn.Γ s + (-gn.hs 0 s) * (-gn.hs 0 s * gn.Γ s))
    (fun s hs => gn.Γ_hasDerivWithinAt hs)
    (fun s hs => by
      convert ((gn.hs0_deriv s hs).neg).mul (gn.Γ_hasDerivWithinAt hs) using 1)
    ((gn.hs0_cont.neg).mul gn.Γ_cont)
    (((gn.hs0'_cont.neg).mul gn.Γ_cont).add ((gn.hs0_cont.neg).mul ((gn.hs0_cont.neg).mul gn.Γ_cont)))
    (by simp [gn.hs0_left])
    (by simp [gn.hs0_right])
  -- Apply `reparam_flux_regularity` to `quadL v₁ v₂`
  have hquad_flux : ∀ v₁ v₂ : ℝ,
      ContinuousOn (fun σ => gn.toNHMetric.detL σ * deriv (gn.toNHMetric.quadL v₁ v₂) σ) (Icc 0 gn.σ₁) ∧
      gn.toNHMetric.detL 0 * deriv (gn.toNHMetric.quadL v₁ v₂) 0 = 0 ∧
      gn.toNHMetric.detL gn.σ₁ * deriv (gn.toNHMetric.quadL v₁ v₂) gn.σ₁ = 0 ∧
      IntervalIntegrable
        (fun σ => deriv (fun t => gn.toNHMetric.detL t * deriv (gn.toNHMetric.quadL v₁ v₂) t) σ)
        MeasureTheory.volume 0 gn.σ₁ := by
    intro v₁ v₂
    let u : ℝ → ℝ := fun s =>
      gn.f 0 s 0 0 * v₁ ^ 2 + 2 * gn.f 0 s 0 1 * v₁ * v₂ + gn.f 0 s 1 1 * v₂ ^ 2
    let u' : ℝ → ℝ := fun s =>
      gn.f0' 0 0 s * v₁ ^ 2 + 2 * gn.f0' 0 1 s * v₁ * v₂ + gn.f0' 1 1 s * v₂ ^ 2
    let u'' : ℝ → ℝ := fun s =>
      gn.f0'' 0 0 s * v₁ ^ 2 + 2 * gn.f0'' 0 1 s * v₁ * v₂ + gn.f0'' 1 1 s * v₂ ^ 2
    have hq_eq : gn.toNHMetric.quadL v₁ v₂ = fun t => u (gn.sOfσ t) := rfl
    rw [hq_eq]
    exact gn.reparam_flux_regularity
      (fun s hs => (((gn.f0_deriv 0 0 s hs).mul_const (v₁ ^ 2)).add
        ((((gn.f0_deriv 0 1 s hs).const_mul 2).mul_const v₁).mul_const v₂)).add
        ((gn.f0_deriv 1 1 s hs).mul_const (v₂ ^ 2)))
      (fun s hs => (((gn.f0'_deriv 0 0 s hs).mul_const (v₁ ^ 2)).add
        ((((gn.f0'_deriv 0 1 s hs).const_mul 2).mul_const v₁).mul_const v₂)).add
        ((gn.f0'_deriv 1 1 s hs).mul_const (v₂ ^ 2)))
      ((((gn.f0'_cont 0 0).mul continuousOn_const).add
        (((continuousOn_const.mul (gn.f0'_cont 0 1)).mul continuousOn_const).mul continuousOn_const)).add
        ((gn.f0'_cont 1 1).mul continuousOn_const))
      ((((gn.f0''_cont 0 0).mul continuousOn_const).add
        (((continuousOn_const.mul (gn.f0''_cont 0 1)).mul continuousOn_const).mul continuousOn_const)).add
        ((gn.f0''_cont 1 1).mul continuousOn_const))
      (by simp [gn.f0'_left])
      (by simp [gn.f0'_right])
  have hl'_cont : ∀ i j, ContinuousOn (deriv (fun t => gn.f 0 (gn.sOfσ t) i j)) (Ioo 0 gn.σ₁) := by
    intro i j
    have heq : EqOn (deriv (fun t => gn.f 0 (gn.sOfσ t) i j))
        (fun t => gn.f0' i j (gn.sOfσ t) * (gn.σ' (gn.sOfσ t))⁻¹) (Ioo 0 gn.σ₁) := by
      intro t ht
      have hs := gn.sOfσ_spec.2.2.2.1 ht
      have hd : HasDerivAt (fun x => gn.f 0 (gn.sOfσ x) i j)
          (gn.f0' i j (gn.sOfσ t) * (gn.σ' (gn.sOfσ t))⁻¹) t :=
        ((gn.f0_deriv i j _ (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).comp t (gn.sOfσ_deriv_and_c3.1 t ht)
      exact hd.deriv
    refine (((gn.f0'_cont i j).comp (hs_cont.mono Ioo_subset_Icc_self)
      (fun t ht => Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 ht))).mul
      ((gn.σ'_cont.comp (hs_cont.mono Ioo_subset_Icc_self)
        (fun t ht => Ioo_subset_Icc_self (gn.sOfσ_spec.2.2.2.1 ht))).inv₀
        (fun t ht => (gn.σ'_pos (gn.sOfσ_spec.2.2.2.1 ht)).ne'))).congr heq
  exact
    { lt := gn.σ₁_pos
      smooth_open := fun σ hσ => gn.toNHMetric_smoothAt hσ
      l₁₁_pos := fun σ hσ => gn.f00_pos _ (gn.sOfσ_spec.2.2.2.1 hσ)
      Γ_cont := gn.Γ_cont.comp hs_cont hs_map
      Γ_pos_closed := fun σ _ => gn.Γ_pos _
      A₀_cont := ((gn.Γ_cont.comp hs_cont hs_map).neg).mul (hD0_cont.comp hs_cont hs_map)
      k₁_cont := (gn.Γ_cont.comp hs_cont hs_map).mul ((ha0_cont 0).comp hs_cont hs_map)
      k₂_cont := (gn.Γ_cont.comp hs_cont hs_map).mul ((ha0_cont 1).comp hs_cont hs_map)
      l₁₁_cont := (hf0_cont 0 0).comp hs_cont hs_map
      l₁₂_cont := (hf0_cont 0 1).comp hs_cont hs_map
      l₂₂_cont := (hf0_cont 1 1).comp hs_cont hs_map
      DΓ'_cont := hΓ_flux.1
      DΓ'_left := hΓ_flux.2.1
      DΓ'_right := hΓ_flux.2.2.1
      Dl'_cont := fun v₁ v₂ => (hquad_flux v₁ v₂).1
      Dl'_left := fun v₁ v₂ => (hquad_flux v₁ v₂).2.1
      Dl'_right := fun v₁ v₂ => (hquad_flux v₁ v₂).2.2.1
      Dl'_integrable := fun v₁ v₂ => (hquad_flux v₁ v₂).2.2.2
      DΓ'_integrable := hΓ_flux.2.2.2
      l'_cont_open := ⟨hl'_cont 0 0, hl'_cont 0 1, hl'_cont 1 1⟩
      collapsing_pole := by
        obtain ⟨v₁, v₂, hnz, hq⟩ := gn.collapsing_pole
        refine ⟨v₁, v₂, hnz, ?_⟩
        dsimp only [NHMetric.quadL, toNHMetric]
        rw [gn.sOfσ_spec.1]
        exact hq
      ricci_zero := fun r σ hσ i j => gn.toNHMetric_ricci_zero r hσ i j }

/-- Constant horizon twist vector `k = Γ(0) a₀(0) : Fin 2 → ℝ`. -/
def kConst : Fin 2 → ℝ :=
  ![gn.Γ 0 * gn.a 0 0 0, gn.Γ 0 * gn.a 0 0 1]

/-- Constant positive horizon lapse product `C₀² = Γ(0) D₀(0) = -A₀ > 0`. -/
def C0sq : ℝ :=
  gn.Γ 0 * gn.D 0 0

/-- **End-to-end Bridge 2(a) Corollary**:
For any smooth 5D pure-vacuum circular Gaussian-null collar `gn` on `[0, l₀] × [0, L]`:
1. `Γ(s) a₀(s) = kConst` is constant on `[0, L]` with `kConst ≠ 0`.
2. `Γ(s) D₀(s) = C0sq > 0` is constant and strictly positive on `[0, L]`.
3. Consequently `D₀(s) = C0sq / Γ(s) > 0` uniformly across the closed horizon `[0, L]`. -/
theorem horizon_constancy_and_positivity :
    (∀ s ∈ Icc 0 gn.L, ∀ i : Fin 2, gn.Γ s * gn.a 0 s i = gn.kConst i) ∧
    (∀ s ∈ Icc 0 gn.L, gn.Γ s * gn.D 0 s = gn.C0sq) ∧
    0 < gn.C0sq ∧
    (∀ s ∈ Icc 0 gn.L, 0 < gn.D 0 s) ∧
    (gn.kConst 0 ≠ 0 ∨ gn.kConst 1 ≠ 0) := by
  have hvac := gn.vacuumHorizonData
  obtain ⟨hk1, hk2, hA0⟩ := NHMetric.constancy_of_vacuum hvac
  obtain ⟨hA0_neg, hk_nz⟩ := NHMetric.radial_coeff_neg_of_vacuum hvac
  have hσ_mem : ∀ s ∈ Icc 0 gn.L, gn.σMap s ∈ Icc 0 gn.σ₁ := fun s hs =>
    ⟨by rw [← gn.σMap_zero]; exact gn.σMap_strictMono.monotoneOn ⟨le_rfl, gn.L_pos.le⟩ hs hs.1,
     gn.σMap_strictMono.monotoneOn hs ⟨gn.L_pos.le, le_rfl⟩ hs.2⟩
  have hC0_pos : 0 < gn.C0sq := by
    have h1 : gn.toNHMetric.A₀ 0 = -gn.C0sq := by
      simp [toNHMetric, C0sq, gn.sOfσ_spec.1]
    linarith
  have hk_eq : ∀ s ∈ Icc 0 gn.L, ∀ i : Fin 2, gn.Γ s * gn.a 0 s i = gn.kConst i := by
    intro s hs i
    have hback := gn.sOfσ_spec.2.2.2.2.2.1 s hs
    fin_cases i
    · have h1 := hk1 (gn.σMap s) (hσ_mem s hs)
      simp only [toNHMetric, hback, gn.sOfσ_spec.1] at h1
      simpa [kConst] using h1
    · have h2 := hk2 (gn.σMap s) (hσ_mem s hs)
      simp only [toNHMetric, hback, gn.sOfσ_spec.1] at h2
      simpa [kConst] using h2
  have hD_eq : ∀ s ∈ Icc 0 gn.L, gn.Γ s * gn.D 0 s = gn.C0sq := by
    intro s hs
    have hback := gn.sOfσ_spec.2.2.2.2.2.1 s hs
    have h1 := hA0 (gn.σMap s) (hσ_mem s hs)
    simp only [toNHMetric, hback, gn.sOfσ_spec.1] at h1
    unfold C0sq; linarith
  have hD_pos : ∀ s ∈ Icc 0 gn.L, 0 < gn.D 0 s := fun s hs => by
    have heq := hD_eq s hs
    have hΓp := gn.Γ_pos s
    nlinarith
  have hknz : gn.kConst 0 ≠ 0 ∨ gn.kConst 1 ≠ 0 := by
    simpa [toNHMetric, kConst, gn.sOfσ_spec.1] using hk_nz
  exact ⟨hk_eq, hD_eq, hC0_pos, hD_pos, hknz⟩

end SmoothGaussianNullCollar

end

end TruthMines.Results.VacuumBlackLensNonexistence

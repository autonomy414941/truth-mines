module

public import TruthMines.Results.VacuumBlackLensNonexistence.DegenerateHorizonLimit
public import TruthMines.Results.WeylBlackLens.Statement.Boundary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact smooth harmonic Weyl conjugate in radially blown-up coordinates

This module constructs the exact harmonic conjugate `x(r, s) = r X(r, s)` of the doubled
area coordinate `y(r, s) = r Y(r, s)` on a smooth circular 5D degenerate (`κ = 0`) horizon
collar without real analyticity and without formal power-series assumptions, and closes
Bridge 2(b) from `SmoothGaussianNullCollar` (`DegenerateHorizonLimit.lean`):

1. **Conformal harmonicity ↔ closedness** (`orbit_harmonic_flux_identity`): For the orbit metric
   `q_orb = D⁻¹ ((dr / r + η ds)² + B² ds²)`, the 2D harmonic equation `Δ_{q_orb} y = 0`
   on `r > 0` is identically equivalent to closedness `∂_s Q = ∂_r S_form` of the smooth
   1-form `ω = Q dr + r (η Q - B P) ds`, where `P = Y + r Y_r` and `Q = (Y_s - η P) / B`.
2. **Exact smooth conjugate integral**: Setting `X(r, s) := ∫₀¹ Q(u r, s) du` and
   `x(r, s) := r X(r, s)` yields `∂_r x = Q` and `∂_s x = r (η Q - B P)` everywhere on the
   collar using closed-interval `HasDerivWithinAt` regularity and axis vanishing
   `Y(r, 0) = Y(r, L) = 0` for all `r ∈ [0, r₀]`.
3. **Exact semicircle law at `r = 0`**: On the horizon `r = 0`, `Y₀' = B₀ X₀` and
   `X₀' = -B₀ Y₀`, so `X₀² + Y₀² = c_*² > 0` is constant and `X₀ = c_* cos Θ₀`,
   `Y₀ = c_* sin Θ₀` with `Θ₀(s) = ∫₀ˢ B₀(u) du` and `Θ₀(L) = π`.
4. **Radially blown-up coordinates `(R, t)`, constructed axis inverses `(P1)`, and `(P2)`**:
   - `R(r, s) = √(x² + y²) = r P_*(r, s)` with `P_*(0, s) = c_* > 0`.
   - **(P1)** (`horizon_collapse_and_axes`): The entire horizon `{r = 0}` collapses to `(0, 0)`,
     both poles satisfy `y(r, 0) = y(r, L) = 0` for all `r ∈ [0, r₀]`, and nonzero endpoint
     derivatives `∂_r x(0, 0) = c_* > 0`, `∂_r x(0, L) = -c_* < 0` yield explicit continuous
     inverse axis parametrizations `r_right : (0, ε_R) → (0, r_R)` and
     `r_left : (-ε_L, 0) → (0, r_L)` tending to `0`.
   - **(P2)** (`puncture_limits_of_collar_map`): Smoothness in the collar gives finite rank-1
     one-sided Gram limits `G_±` satisfying `G_± *ᵥ n_H = 0` and matching `VacuumExterior.puncture`
     without externally assuming inverse axis maps.
5. **Bridge 2(b)** (`SmoothGaussianNullCollar.toNormalizedCollar`,
   `SmoothGaussianNullCollar.toNormalizedCollar_harmonic`): constructs `NormalizedCollar` and
   `NormalizedCollar.Harmonic` directly from a smooth 5D vacuum circular Gaussian-null collar
   using `horizon_constancy_and_positivity` (`D₀ > 0`), compactness shrinking to `D(Γ(s) r, s) > 0`,
   and 2D `q_orb`-harmonicity of `y = 2 √(-det G_3)` via `orbit_harmonic_flux_identity`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open TruthMines.Results.WeylBlackLens

/-- Symmetric antitone inverse helper derived from `exists_strictMono_inv`. -/
theorem exists_strictAnti_inv {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_anti : StrictAntiOn f (Icc a b)) :
    ∃ g : ℝ → ℝ,
      g (f b) = b ∧ g (f a) = a ∧
      MapsTo g (Icc (f b) (f a)) (Icc a b) ∧
      MapsTo g (Ioo (f b) (f a)) (Ioo a b) ∧
      ContinuousOn g (Icc (f b) (f a)) ∧
      (∀ x ∈ Icc a b, g (f x) = x) ∧
      (∀ y ∈ Icc (f b) (f a), f (g y) = y) := by
  have hneg_mono : StrictMonoOn (fun x => -f x) (Icc a b) :=
    fun x hx y hy hlt => neg_lt_neg (hf_anti hx hy hlt)
  obtain ⟨g₀, h0, h1, hmap, hmap_oo, hcont, hleft, hright⟩ :=
    exists_strictMono_inv hab hf_cont.neg hneg_mono
  refine ⟨fun y => g₀ (-y), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h0
  · intro y hy
    exact hmap ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  · intro y hy
    exact hmap_oo ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩
  · exact hcont.comp continuousOn_neg (fun y hy => ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩)
  · intro x hx; exact hleft x hx
  · intro y hy
    have h : -f (g₀ (-y)) = -y := hright (-y) ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
    linarith

/-! ## Conformal orbit-metric harmonicity and the smooth conjugate 1-form -/

/-- Exact equivalence between the 2D conformal harmonic flux of `y(r, s) = r Y(r, s)` with
respect to `q_orb = D⁻¹ ((dr/r + η ds)² + B² ds²)` and the smooth 1-form
`ω = Q dr + r (η Q - B P) ds`. Here `D` and `r⁻¹` cancel identically. -/
theorem orbit_harmonic_flux_identity {r D B η Y Yr Ys : ℝ}
    (hr : r ≠ 0) (hD : D ≠ 0) (hB : B ≠ 0) :
    let yr := Y + r * Yr
    let ys := r * Ys
    let P := Y + r * Yr
    let Q := (Ys - η * P) / B
    let S_form := r * (η * Q - B * P)
    let sqrtDetQ := B / (r * D)
    let q_rr := D * r ^ 2 * (1 + η ^ 2 / B ^ 2)
    let q_rs := -D * r * η / B ^ 2
    let q_ss := D / B ^ 2
    sqrtDetQ * (q_rr * yr + q_rs * ys) = -S_form ∧
    sqrtDetQ * (q_rs * yr + q_ss * ys) = Q := by
  dsimp only
  constructor <;> (field_simp; ring)

/-! ## Smooth normalized degenerate collar and exact harmonic conjugate -/

/-- A smooth normalized degenerate-horizon collar on `[0, r₀] × [0, L]` (`r₀ > 0, L > 0`)
after the radial rescaling `ℓ = Γ(s) r`. Axis vanishing `Y(r, 0) = Y(r, L) = 0` holds for
all `r ∈ [0, r₀]`, and partial derivatives use closed-interval `HasDerivWithinAt`. -/
structure NormalizedCollar where
  r₀ : ℝ
  L : ℝ
  r₀_pos : 0 < r₀
  L_pos : 0 < L
  Y : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  η : ℝ → ℝ → ℝ
  Yr : ℝ → ℝ → ℝ
  Ys : ℝ → ℝ → ℝ
  B_pos : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L, 0 < B r s
  η_horizon : ∀ s ∈ Icc 0 L, η 0 s = 0
  Y_axis_left : ∀ r ∈ Icc 0 r₀, Y r 0 = 0
  Y_axis_right : ∀ r ∈ Icc 0 r₀, Y r L = 0
  Y_horizon_pos : ∀ s ∈ Ioo 0 L, 0 < Y 0 s
  Ys_horizon_pos_left : 0 < Ys 0 0
  Y_hasDeriv_r : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L,
    HasDerivWithinAt (fun u => Y u s) (Yr r s) (Icc 0 r₀) r
  Y_hasDeriv_s : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L,
    HasDerivWithinAt (fun t => Y r t) (Ys r s) (Icc 0 L) s
  Y_cont : ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  B_cont : ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  η_cont : ContinuousOn (fun p : ℝ × ℝ => η p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  Yr_cont : ContinuousOn (fun p : ℝ × ℝ => Yr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  Ys_cont : ContinuousOn (fun p : ℝ × ℝ => Ys p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)

namespace NormalizedCollar

lemma Y_horizon_zero_left (col : NormalizedCollar) : col.Y 0 0 = 0 :=
  col.Y_axis_left 0 ⟨le_rfl, col.r₀_pos.le⟩

lemma Y_horizon_zero_right (col : NormalizedCollar) : col.Y 0 col.L = 0 :=
  col.Y_axis_right 0 ⟨le_rfl, col.r₀_pos.le⟩

/-- `P(r, s) = Y(r, s) + r Y_r(r, s) = ∂_r (r Y(r, s))`. -/
def P (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  col.Y r s + r * col.Yr r s

/-- `Q(r, s) = (Y_s(r, s) - η(r, s) P(r, s)) / B(r, s)` (the smooth `dr` component of `dx`). -/
def Q (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  (col.Ys r s - col.η r s * col.P r s) / col.B r s

/-- Smooth `ds` coefficient of `dx`: `S_form(r, s) = r (η(r, s) Q(r, s) - B(r, s) P(r, s))`. -/
def Sform (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  r * (col.η r s * col.Q r s - col.B r s * col.P r s)

/-- Doubled area coordinate `y(r, s) = r Y(r, s)`. -/
def y (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  r * col.Y r s

/-- Smooth radial quotient `X(r, s) = ∫₀¹ Q(u r, s) du` of the harmonic conjugate. -/
def X (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, col.Q (u * r) s

/-- Exact harmonic conjugate `x(r, s) = r X(r, s)`. -/
def x (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  r * col.X r s

/-- Radial blow-up factor `P_*(r, s) = √(X(r, s)² + Y(r, s)²)`. -/
def Pstar (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  Real.sqrt (col.X r s ^ 2 + col.Y r s ^ 2)

/-- Polar Weyl radius `R(r, s) = √(x(r, s)² + y(r, s)²)`. -/
def R (col : NormalizedCollar) (r s : ℝ) : ℝ :=
  Real.sqrt (col.x r s ^ 2 + col.y r s ^ 2)

/-- Leading horizon angular coordinate `Θ₀(s) = ∫₀ˢ B(0, u) du`. -/
def theta0 (col : NormalizedCollar) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, col.B 0 u

/-- Leading horizon semicircle radius `c_* = Y_s(0, 0) / B(0, 0) > 0`. -/
def cStar (col : NormalizedCollar) : ℝ :=
  col.Ys 0 0 / col.B 0 0

lemma cStar_pos (col : NormalizedCollar) : 0 < col.cStar :=
  div_pos col.Ys_horizon_pos_left (col.B_pos 0 ⟨le_rfl, col.r₀_pos.le⟩ 0 ⟨le_rfl, col.L_pos.le⟩)

lemma y_axis_left (col : NormalizedCollar) {r : ℝ} (hr : r ∈ Icc 0 col.r₀) :
    col.y r 0 = 0 := by
  simp [y, col.Y_axis_left r hr]

lemma y_axis_right (col : NormalizedCollar) {r : ℝ} (hr : r ∈ Icc 0 col.r₀) :
    col.y r col.L = 0 := by
  simp [y, col.Y_axis_right r hr]

lemma P_cont (col : NormalizedCollar) :
    ContinuousOn (fun p : ℝ × ℝ => col.P p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := by
  unfold P
  exact col.Y_cont.add (continuousOn_fst.mul col.Yr_cont)

lemma Q_cont (col : NormalizedCollar) :
    ContinuousOn (fun p : ℝ × ℝ => col.Q p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := by
  unfold Q
  exact (col.Ys_cont.sub (col.η_cont.mul col.P_cont)).div col.B_cont
    (fun p hp => (col.B_pos p.1 hp.1 p.2 hp.2).ne')

lemma y_cont (col : NormalizedCollar) :
    ContinuousOn (fun p : ℝ × ℝ => col.y p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) :=
  continuousOn_fst.mul col.Y_cont

lemma X_zero (col : NormalizedCollar) (s : ℝ) : col.X 0 s = col.Q 0 s := by
  simp [X]

lemma Q_horizon (col : NormalizedCollar) {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    col.Q 0 s = col.Ys 0 s / col.B 0 s := by
  simp [Q, col.η_horizon s hs]

lemma X_horizon_left (col : NormalizedCollar) : col.X 0 0 = col.cStar := by
  rw [X_zero, col.Q_horizon ⟨le_rfl, col.L_pos.le⟩, cStar]

/-- Exact radial integral identity `x(r, s) = ∫₀ʳ Q(u, s) du` for all `r ∈ [0, r₀]`. -/
theorem x_eq_integral (col : NormalizedCollar) (r s : ℝ) :
    col.x r s = ∫ u in (0 : ℝ)..r, col.Q u s := by
  unfold x X
  by_cases hr : r = 0
  · subst hr; simp
  · have hc := intervalIntegral.integral_comp_mul_right (fun u => col.Q u s) hr (a := (0 : ℝ)) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hc
    rw [hc]
    field_simp

lemma x_cont_r (col : NormalizedCollar) {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    ContinuousOn (fun r => col.x r s) (Icc 0 col.r₀) := by
  have heq : (fun r => col.x r s) = fun r => ∫ u in (0 : ℝ)..r, col.Q u s :=
    funext fun r => col.x_eq_integral r s
  rw [heq]
  have hQ_u : ContinuousOn (fun u => col.Q u s) (Icc 0 col.r₀) :=
    col.Q_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, hs⟩)
  have hint : IntervalIntegrable (fun u => col.Q u s) MeasureTheory.volume 0 col.r₀ :=
    hQ_u.intervalIntegrable_of_Icc col.r₀_pos.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [uIcc_of_le col.r₀_pos.le]; exact ⟨le_rfl, col.r₀_pos.le⟩)
  rwa [uIcc_of_le col.r₀_pos.le] at hc

/-- The radial derivative of the exact harmonic conjugate is `∂_r x(r, s) = Q(r, s)`. -/
theorem x_hasDeriv_r (col : NormalizedCollar) {r s : ℝ}
    (hr : r ∈ Ioo 0 col.r₀) (hs : s ∈ Icc 0 col.L) :
    HasDerivAt (fun u => col.x u s) (col.Q r s) r := by
  have heq : (fun u => col.x u s) = fun u => ∫ t in (0 : ℝ)..u, col.Q t s :=
    funext fun u => col.x_eq_integral u s
  rw [heq]
  have hQ_cont_u : ContinuousOn (fun u => col.Q u s) (Icc 0 col.r₀) :=
    col.Q_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, hs⟩)
  have hint : IntervalIntegrable (fun u => col.Q u s) MeasureTheory.volume 0 r :=
    (hQ_cont_u.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
  have hcontAt : ContinuousAt (fun u => col.Q u s) r :=
    hQ_cont_u.continuousAt (Icc_mem_nhds hr.1 hr.2)
  exact intervalIntegral.integral_hasDerivAt_right hint
    ⟨Ioo 0 col.r₀, isOpen_Ioo.mem_nhds hr,
      (hQ_cont_u.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    hcontAt

/-- Right-hand radial derivative of `x(u, s)` at `u = 0` is `Q(0, s) = X(0, s)`. -/
theorem x_hasDerivWithinAt_r_zero (col : NormalizedCollar) {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    HasDerivWithinAt (fun u => col.x u s) (col.Q 0 s) (Ici 0) 0 := by
  have hQ_cont_u : ContinuousOn (fun u => col.Q u s) (Icc 0 col.r₀) :=
    col.Q_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, hs⟩)
  have hcontW : ContinuousWithinAt (fun u => col.Q u s) (Ici 0) 0 :=
    (hQ_cont_u 0 ⟨le_rfl, col.r₀_pos.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE col.r₀_pos)
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hQ_ev := (Metric.tendsto_nhds.mp hcontW.tendsto) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hQ_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hQ_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ col.r₀, lt_min hδ_pos col.r₀_pos, fun u hu hmem => ?_⟩
  have hu_pos : 0 < u := lt_of_le_of_ne hmem.1 (Ne.symm hmem.2)
  have hu_le_r0 : u ≤ col.r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu
    exact (hu.trans_le (min_le_right _ _)).le
  have hu_lt_δ : u < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu
    exact hu.trans_le (min_le_left _ _)
  have hint_Q : IntervalIntegrable (fun t => col.Q t s) MeasureTheory.volume 0 u :=
    (hQ_cont_u.mono (Icc_subset_Icc_right hu_le_r0)).intervalIntegrable_of_Icc hu_pos.le
  have hdiff : slope (fun v => col.x v s) 0 u - col.Q 0 s =
      u⁻¹ * ∫ t in (0 : ℝ)..u, (col.Q t s - col.Q 0 s) := by
    rw [slope_def_field, col.x_eq_integral u s, col.x_eq_integral 0 s,
      intervalIntegral.integral_same, sub_zero, sub_zero,
      intervalIntegral.integral_sub hint_Q intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hu_pos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
  have hbound : |∫ t in (0 : ℝ)..u, (col.Q t s - col.Q 0 s)| ≤ (ε / 2) * |u - 0| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => col.Q t s - col.Q 0 s) (C := ε / 2)
      (a := (0 : ℝ)) (b := u) fun t ht => by
        rw [uIoc_of_le hu_pos.le] at ht
        have ht_dist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact ht.2.trans_lt hu_lt_δ
        have hlt := hδ ht_dist ht.1.le
        simpa [Real.dist_eq, Real.norm_eq_abs] using hlt.le
  rw [sub_zero, abs_of_pos hu_pos] at hbound
  have hle : u⁻¹ * |∫ t in (0 : ℝ)..u, (col.Q t s - col.Q 0 s)| ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hu_pos).le
    rwa [← mul_assoc, mul_comm (u⁻¹) (ε / 2), mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one] at h1
  linarith

/-- Harmonic closedness data: `∂_s Q(r, s) = ∂_r S_form(r, s)` on the collar, with
continuous `s`-derivative `Qs` on `[0, r₀] × [0, L]` and closed-interval `HasDerivWithinAt`.
By `orbit_harmonic_flux_identity`, this is equivalent to `q_orb`-harmonicity of `y = r Y`. -/
structure Harmonic (col : NormalizedCollar) where
  Qs : ℝ → ℝ → ℝ
  Qs_cont : ContinuousOn (fun p : ℝ × ℝ => Qs p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L)
  Q_hasDeriv_s : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 col.L,
    HasDerivWithinAt (fun t => col.Q r t) (Qs r s) (Icc 0 col.L) s
  Sform_hasDeriv_r : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 col.L,
    HasDerivWithinAt (fun u => col.Sform u s) (Qs r s) (Icc 0 col.r₀) r

/-- The exact conjugate `x(r, s) = r X(r, s)` satisfies `∂_s x(r, s) = S_form(r, s)`
everywhere on `[0, r₀] × (0, L)`, proving `dx = *_q dy` smoothly up to `r = 0`. -/
theorem x_hasDeriv_s {col : NormalizedCollar} (h : col.Harmonic)
    {r s : ℝ} (hr : r ∈ Icc 0 col.r₀) (hs : s ∈ Ioo 0 col.L) :
    HasDerivAt (fun t => col.x r t) (col.Sform r s) s := by
  have heq : (fun t => col.x r t) = fun t => ∫ u in (0 : ℝ)..r, col.Q u t :=
    funext fun t => col.x_eq_integral r t
  rw [heq]
  have hcomp_s : IsCompact (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp_s.exists_bound_of_continuousOn h.Qs_cont
  have hnhds : Ioo 0 col.L ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hQ_cont_u : ∀ t ∈ Icc 0 col.L, ContinuousOn (fun u => col.Q u t) (Icc 0 r) := fun t ht =>
    col.Q_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨⟨hu.1, hu.2.trans hr.2⟩, ht⟩)
  have hQs_cont_u : ContinuousOn (fun u => h.Qs u s) (Icc 0 r) :=
    h.Qs_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨⟨hu.1, hu.2.trans hr.2⟩, Ioo_subset_Icc_self hs⟩)
  have hmeas_F : ∀ᶠ t in 𝓝 s,
      MeasureTheory.AEStronglyMeasurable (fun u => col.Q u t)
        (MeasureTheory.volume.restrict (uIoc 0 r)) := by
    filter_upwards [hnhds] with t ht
    exact ((hQ_cont_u t (Ioo_subset_Icc_self ht)).mono
      (by rw [uIoc_of_le hr.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hint_F : IntervalIntegrable (fun u => col.Q u s) MeasureTheory.volume 0 r :=
    (hQ_cont_u s (Ioo_subset_Icc_self hs)).intervalIntegrable_of_Icc hr.1
  have hmeas_F' : MeasureTheory.AEStronglyMeasurable (fun u => h.Qs u s)
      (MeasureTheory.volume.restrict (uIoc 0 r)) :=
    (hQs_cont_u.mono (by rw [uIoc_of_le hr.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ u ∂MeasureTheory.volume, u ∈ uIoc 0 r → ∀ t ∈ Ioo 0 col.L, ‖h.Qs u t‖ ≤ M :=
    Filter.Eventually.of_forall fun u hu t ht => by
      rw [uIoc_of_le hr.1] at hu
      exact hM (u, t) ⟨⟨hu.1.le, hu.2.trans hr.2⟩, Ioo_subset_Icc_self ht⟩
  have hdiff : ∀ᵐ u ∂MeasureTheory.volume, u ∈ uIoc 0 r → ∀ t ∈ Ioo 0 col.L,
      HasDerivAt (fun x => col.Q u x) (h.Qs u t) t :=
    Filter.Eventually.of_forall fun u hu t ht => by
      rw [uIoc_of_le hr.1] at hu
      exact (h.Q_hasDeriv_s u ⟨hu.1.le, hu.2.trans hr.2⟩ t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hnhds hmeas_F hint_F hmeas_F' hbound intervalIntegrable_const hdiff).2
  have hS_cont_u : ContinuousOn (fun u => col.Sform u s) (Icc 0 r) :=
    fun u hu => (h.Sform_hasDeriv_r u ⟨hu.1, hu.2.trans hr.2⟩ s (Ioo_subset_Icc_self hs)).continuousWithinAt.mono
      (Icc_subset_Icc_right hr.2)
  have hftc : ∫ u in (0 : ℝ)..r, h.Qs u s = col.Sform r s := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hS_cont_u
      (fun u hu =>
        (h.Sform_hasDeriv_r u ⟨hu.1.le, hu.2.le.trans hr.2⟩ s (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le hr.2)))
      (hQs_cont_u.intervalIntegrable_of_Icc hr.1)
    simp only [Sform, zero_mul, sub_zero] at h1
    exact h1
  rwa [hftc] at hderiv

/-- Horizon ODE pair `(31)`: `Y₀' = B₀ X₀` and `X₀' = -B₀ Y₀` on `[0, L]` (in `HasDerivWithinAt`). -/
theorem horizon_semicircle_ode {col : NormalizedCollar} (h : col.Harmonic)
    {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    HasDerivWithinAt (fun t => col.Y 0 t) (col.B 0 s * col.X 0 s) (Icc 0 col.L) s ∧
    HasDerivWithinAt (fun t => col.X 0 t) (-col.B 0 s * col.Y 0 s) (Icc 0 col.L) s := by
  have hB := (col.B_pos 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs).ne'
  constructor
  · have hY := col.Y_hasDeriv_s 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs
    convert hY using 1
    rw [X_zero, col.Q_horizon hs]
    field_simp
  · have heq : (fun t => col.X 0 t) = fun t => col.Q 0 t := funext col.X_zero
    rw [heq]
    have hQ := h.Q_hasDeriv_s 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs
    have hS_d0 := h.Sform_hasDeriv_r 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs
    have hcont_g : ContinuousWithinAt (fun u => col.η u s * col.Q u s - col.B u s * col.P u s) (Ici 0) 0 := by
      have h1 : ContinuousOn (fun u => col.η u s * col.Q u s - col.B u s * col.P u s) (Icc 0 col.r₀) := by
        have hcomp : ContinuousOn (fun u : ℝ => (u, s)) (Icc 0 col.r₀) :=
          continuousOn_id.prodMk continuousOn_const
        exact ((col.η_cont.comp hcomp (fun u hu => ⟨hu, hs⟩)).mul
          (col.Q_cont.comp hcomp (fun u hu => ⟨hu, hs⟩))).sub
          ((col.B_cont.comp hcomp (fun u hu => ⟨hu, hs⟩)).mul
          (col.P_cont.comp hcomp (fun u hu => ⟨hu, hs⟩)))
      exact (h1 0 ⟨le_rfl, col.r₀_pos.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE col.r₀_pos)
    have hslope : Tendsto (fun u => (col.Sform u s - col.Sform 0 s) / (u - 0)) (𝓝[>] (0 : ℝ))
        (𝓝 (col.η 0 s * col.Q 0 s - col.B 0 s * col.P 0 s)) := by
      have ht := hcont_g.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp only [Sform, zero_mul, sub_zero]
      field_simp [hu.ne']
    have hslope2 : Tendsto (fun u => (col.Sform u s - col.Sform 0 s) / (u - 0)) (𝓝[>] (0 : ℝ))
        (𝓝 (h.Qs 0 s)) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp hS_d0
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 col.r₀ \ {0}] 0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT col.r₀_pos] with u hu
          exact ⟨Ioo_subset_Icc_self hu, hu.1.ne'⟩))
      have h1 := hd.mono_left hle
      refine h1.congr fun u => by simp [slope_def_field]
    have hQs0 : h.Qs 0 s = -col.B 0 s * col.Y 0 s := by
      have heq' := tendsto_nhds_unique hslope2 hslope
      simp only [col.η_horizon s hs, zero_mul, zero_sub, P] at heq'
      linarith
    rwa [hQs0] at hQ

/-- **Exact semicircle radius constancy**: `X(0, s)² + Y(0, s)² = c_*²` for all `s ∈ [0, L]`. -/
theorem horizon_semicircle_radius {col : NormalizedCollar} (h : col.Harmonic)
    {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    col.X 0 s ^ 2 + col.Y 0 s ^ 2 = col.cStar ^ 2 := by
  have hzero_w : ∀ t ∈ Icc 0 col.L,
      HasDerivWithinAt (fun u => col.X 0 u ^ 2 + col.Y 0 u ^ 2) 0 (Icc 0 col.L) t := by
    intro t ht
    obtain ⟨hY, hX⟩ := horizon_semicircle_ode h ht
    convert (hX.pow 2).add (hY.pow 2) using 1
    ring
  have hcont : ContinuousOn (fun u => col.X 0 u ^ 2 + col.Y 0 u ^ 2) (Icc 0 col.L) :=
    fun t ht => (hzero_w t ht).continuousWithinAt
  have hzero : ∀ t ∈ Ioo 0 col.L, HasDerivAt (fun u => col.X 0 u ^ 2 + col.Y 0 u ^ 2) 0 t :=
    fun t ht => (hzero_w t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hzero t ht).deriv)
  have hcl : EqOn (fun u => col.X 0 u ^ 2 + col.Y 0 u ^ 2) (fun _ => c) (Icc 0 col.L) :=
    Set.EqOn.of_subset_closure hc hcont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo col.L_pos.ne])
  have hconst : col.X 0 s ^ 2 + col.Y 0 s ^ 2 = col.X 0 0 ^ 2 + col.Y 0 0 ^ 2 :=
    (hcl hs).trans (hcl ⟨le_rfl, col.L_pos.le⟩).symm
  rw [hconst, col.X_horizon_left, col.Y_horizon_zero_left]
  ring

/-- **Exact semicircle trigonometric parametrization `(32)`**:
`X(0, s) = c_* cos Θ₀(s)` and `Y(0, s) = c_* sin Θ₀(s)` for all `s ∈ [0, L]`,
where `Θ₀(s) = ∫₀ˢ B(0, u) du`. -/
theorem horizon_semicircle_trig {col : NormalizedCollar} (h : col.Harmonic)
    {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    col.X 0 s = col.cStar * Real.cos (col.theta0 s) ∧
    col.Y 0 s = col.cStar * Real.sin (col.theta0 s) := by
  have hB0_cont : ContinuousOn (fun u => col.B 0 u) (Icc 0 col.L) :=
    col.B_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu => ⟨⟨le_rfl, col.r₀_pos.le⟩, hu⟩)
  have hθ_deriv : ∀ t ∈ Ioo 0 col.L, HasDerivAt col.theta0 (col.B 0 t) t := by
    intro t ht
    have hint : IntervalIntegrable (fun u => col.B 0 u) MeasureTheory.volume 0 t :=
      (hB0_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hc : ContinuousAt (fun u => col.B 0 u) t :=
      hB0_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_hasDerivAt_right hint
      ⟨Ioo 0 col.L, isOpen_Ioo.mem_nhds ht,
        (hB0_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      hc
  have hθ_cont : ContinuousOn col.theta0 (Icc 0 col.L) := by
    intro t ht
    have hint : IntervalIntegrable (fun u => col.B 0 u) MeasureTheory.volume 0 col.L :=
      hB0_cont.intervalIntegrable_of_Icc col.L_pos.le
    have hcont_all := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le col.L_pos.le]; exact ⟨le_rfl, col.L_pos.le⟩)
    rw [uIcc_of_le col.L_pos.le] at hcont_all
    exact hcont_all t ht
  let U (t : ℝ) := col.X 0 t * Real.cos (col.theta0 t) + col.Y 0 t * Real.sin (col.theta0 t)
  let V (t : ℝ) := -col.X 0 t * Real.sin (col.theta0 t) + col.Y 0 t * Real.cos (col.theta0 t)
  have hX0_cont : ContinuousOn (fun t => col.X 0 t) (Icc 0 col.L) :=
    fun t ht => (horizon_semicircle_ode h ht).2.continuousWithinAt
  have hY0_cont : ContinuousOn (fun t => col.Y 0 t) (Icc 0 col.L) :=
    fun t ht => (horizon_semicircle_ode h ht).1.continuousWithinAt
  have hU_zero : ∀ t ∈ Ioo 0 col.L, HasDerivAt U 0 t := by
    intro t ht
    obtain ⟨hYw, hXw⟩ := horizon_semicircle_ode h (Ioo_subset_Icc_self ht)
    have hY := hYw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hX := hXw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hθ := hθ_deriv t ht
    have hcos : HasDerivAt (fun u => Real.cos (col.theta0 u)) (-Real.sin (col.theta0 t) * col.B 0 t) t :=
      (Real.hasDerivAt_cos (col.theta0 t)).comp t hθ
    have hsin : HasDerivAt (fun u => Real.sin (col.theta0 u)) (Real.cos (col.theta0 t) * col.B 0 t) t :=
      (Real.hasDerivAt_sin (col.theta0 t)).comp t hθ
    convert (hX.mul hcos).add (hY.mul hsin) using 1
    ring
  have hV_zero : ∀ t ∈ Ioo 0 col.L, HasDerivAt V 0 t := by
    intro t ht
    obtain ⟨hYw, hXw⟩ := horizon_semicircle_ode h (Ioo_subset_Icc_self ht)
    have hY := hYw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hX := hXw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hθ := hθ_deriv t ht
    have hcos : HasDerivAt (fun u => Real.cos (col.theta0 u)) (-Real.sin (col.theta0 t) * col.B 0 t) t :=
      (Real.hasDerivAt_cos (col.theta0 t)).comp t hθ
    have hsin : HasDerivAt (fun u => Real.sin (col.theta0 u)) (Real.cos (col.theta0 t) * col.B 0 t) t :=
      (Real.hasDerivAt_sin (col.theta0 t)).comp t hθ
    have hnegX : HasDerivAt (fun u => -col.X 0 u) (-(-col.B 0 t * col.Y 0 t)) t := hX.neg
    convert (hnegX.mul hsin).add (hY.mul hcos) using 1
    ring
  have hU_const : U s = col.cStar := by
    have hU_cont : ContinuousOn U (Icc 0 col.L) :=
      (hX0_cont.mul (Real.continuous_cos.comp_continuousOn hθ_cont)).add
        (hY0_cont.mul (Real.continuous_sin.comp_continuousOn hθ_cont))
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hU_zero t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hU_zero t ht).deriv)
    have hcl : EqOn U (fun _ => c) (Icc 0 col.L) :=
      Set.EqOn.of_subset_closure hc hU_cont continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo col.L_pos.ne])
    rw [(hcl hs).trans (hcl ⟨le_rfl, col.L_pos.le⟩).symm]
    simp [U, theta0, col.X_horizon_left, col.Y_horizon_zero_left]
  have hV_const : V s = 0 := by
    have hV_cont : ContinuousOn V (Icc 0 col.L) :=
      ((hX0_cont.neg).mul (Real.continuous_sin.comp_continuousOn hθ_cont)).add
        (hY0_cont.mul (Real.continuous_cos.comp_continuousOn hθ_cont))
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hV_zero t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hV_zero t ht).deriv)
    have hcl : EqOn V (fun _ => c) (Icc 0 col.L) :=
      Set.EqOn.of_subset_closure hc hV_cont continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo col.L_pos.ne])
    rw [(hcl hs).trans (hcl ⟨le_rfl, col.L_pos.le⟩).symm]
    simp [V, theta0, col.Y_horizon_zero_left]
  have htrig := Real.sin_sq_add_cos_sq (col.theta0 s)
  constructor
  · linear_combination Real.cos (col.theta0 s) * hU_const - Real.sin (col.theta0 s) * hV_const -
      col.X 0 s * htrig
  · linear_combination Real.sin (col.theta0 s) * hU_const + Real.cos (col.theta0 s) * hV_const -
      col.Y 0 s * htrig

/-- **Exact endpoint angle**: `Θ₀(L) = π`, and consequently `X(0, L) = -c_* < 0`. -/
theorem horizon_semicircle_endpoint {col : NormalizedCollar} (h : col.Harmonic) :
    col.theta0 col.L = Real.pi ∧ col.X 0 col.L = -col.cStar := by
  have hB0_cont : ContinuousOn (fun u => col.B 0 u) (Icc 0 col.L) :=
    col.B_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu => ⟨⟨le_rfl, col.r₀_pos.le⟩, hu⟩)
  have hθ_strict : StrictMonoOn col.theta0 (Icc 0 col.L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 col.L)
    · have hint : IntervalIntegrable (fun u => col.B 0 u) MeasureTheory.volume 0 col.L :=
        hB0_cont.intervalIntegrable_of_Icc col.L_pos.le
      have hc := intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [uIcc_of_le col.L_pos.le]; exact ⟨le_rfl, col.L_pos.le⟩)
      rwa [uIcc_of_le col.L_pos.le] at hc
    · intro s hs
      rw [interior_Icc] at hs
      have hint : IntervalIntegrable (fun u => col.B 0 u) MeasureTheory.volume 0 s :=
        (hB0_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
      have hc : ContinuousAt (fun u => col.B 0 u) s :=
        hB0_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
      unfold theta0; rw [(intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo 0 col.L, isOpen_Ioo.mem_nhds hs,
          (hB0_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩ hc).deriv]
      exact col.B_pos 0 ⟨le_rfl, col.r₀_pos.le⟩ s (Ioo_subset_Icc_self hs)
  have hθ0 : col.theta0 0 = 0 := by simp [theta0]
  have hθL_pos : 0 < col.theta0 col.L := by
    rw [← hθ0]
    exact hθ_strict ⟨le_rfl, col.L_pos.le⟩ ⟨col.L_pos.le, le_rfl⟩ col.L_pos
  have hsin_L : Real.sin (col.theta0 col.L) = 0 := by
    have hY := (horizon_semicircle_trig h ⟨col.L_pos.le, le_rfl⟩).2
    rw [col.Y_horizon_zero_right] at hY
    exact (mul_eq_zero.mp hY.symm).resolve_left col.cStar_pos.ne'
  have hθ_le_pi : col.theta0 col.L ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hθ_cont : ContinuousOn col.theta0 (Icc 0 col.L) := by
      have hint : IntervalIntegrable (fun u => col.B 0 u) MeasureTheory.volume 0 col.L :=
        hB0_cont.intervalIntegrable_of_Icc col.L_pos.le
      have hc := intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [uIcc_of_le col.L_pos.le]; exact ⟨le_rfl, col.L_pos.le⟩)
      rwa [uIcc_of_le col.L_pos.le] at hc
    have hmem : Real.pi ∈ Icc (col.theta0 0) (col.theta0 col.L) := ⟨by rw [hθ0]; exact Real.pi_pos.le, hgt.le⟩
    obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc col.L_pos.le hθ_cont hmem
    have hs_oo : s ∈ Ioo 0 col.L := by
      refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
      · intro h0; rw [← h0, hθ0] at hθs; linarith [Real.pi_pos]
      · intro hL; rw [hL] at hθs; linarith
    have hYs := (horizon_semicircle_trig h hs).2
    rw [hθs, Real.sin_pi, mul_zero] at hYs
    linarith [col.Y_horizon_pos s hs_oo]
  have hθ_eq_pi : col.theta0 col.L = Real.pi := by
    by_contra hne
    have hlt : col.theta0 col.L < Real.pi := lt_of_le_of_ne hθ_le_pi hne
    have hpos := Real.sin_pos_of_pos_of_lt_pi hθL_pos hlt
    linarith
  refine ⟨hθ_eq_pi, ?_⟩
  have hXL := (horizon_semicircle_trig h ⟨col.L_pos.le, le_rfl⟩).1
  rw [hθ_eq_pi, Real.cos_pi] at hXL
  linarith

/-! ## Radial blow-up `(R, t)`, constructed axis inverses `(P1)`, and `(P2)` Gram limits -/

/-- `P_*(0, s) = c_* > 0` uniformly across the horizon interval `[0, L]`. -/
theorem Pstar_horizon {col : NormalizedCollar} (h : col.Harmonic)
    {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    col.Pstar 0 s = col.cStar := by
  unfold Pstar
  rw [horizon_semicircle_radius h hs, Real.sqrt_sq col.cStar_pos.le]

/-- Exact radial factorization `R(r, s) = r P_*(r, s)` for all `r ≥ 0`. -/
theorem R_eq_mul_Pstar (col : NormalizedCollar) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    col.R r s = r * col.Pstar r s := by
  unfold R Pstar x y
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Construction of the continuous inverse right-axis parametrization `r_right : [0, ε_R] → [0, r_R]`
from `∂_r x(0, 0) = Q(0, 0) = c_* > 0`. -/
theorem exists_right_axis_inverse (col : NormalizedCollar) :
    ∃ rR ∈ Ioc 0 col.r₀, ∃ εR > 0, ∃ r_right : ℝ → ℝ,
      (∀ r ∈ Ioo 0 rR, 0 < col.x r 0 ∧ col.y r 0 = 0) ∧
      r_right 0 = 0 ∧
      ContinuousOn r_right (Icc 0 εR) ∧
      MapsTo r_right (Ioo 0 εR) (Ioo 0 rR) ∧
      (∀ z ∈ Icc 0 εR, col.x (r_right z) 0 = z) ∧
      Tendsto r_right (End.right.germ 0) (𝓝 0) := by
  have hQ0_cont : ContinuousOn (fun u => col.Q u 0) (Icc 0 col.r₀) :=
    col.Q_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨hu, ⟨le_rfl, col.L_pos.le⟩⟩)
  have hQ0_pos : 0 < col.Q 0 0 := by
    rw [col.Q_horizon ⟨le_rfl, col.L_pos.le⟩]; exact col.cStar_pos
  have hcontW : ContinuousWithinAt (fun u => col.Q u 0) (Icc 0 col.r₀) 0 :=
    hQ0_cont 0 ⟨le_rfl, col.r₀_pos.le⟩
  have hev := hcontW.tendsto.eventually (Ioi_mem_nhds hQ0_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set rR := min (δ / 2) col.r₀
  have hrR_pos : 0 < rR := lt_min (half_pos hδ_pos) col.r₀_pos
  have hrR_le : rR ≤ col.r₀ := min_le_right _ _
  have hQ_pos_on : ∀ u ∈ Icc 0 rR, 0 < col.Q u 0 := fun u hu => by
    have hdist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    exact hδ hdist ⟨hu.1, hu.2.trans hrR_le⟩
  have hx_cont : ContinuousOn (fun u => col.x u 0) (Icc 0 rR) :=
    (col.x_cont_r ⟨le_rfl, col.L_pos.le⟩).mono (Icc_subset_Icc_right hrR_le)
  have hx_mono : StrictMonoOn (fun u => col.x u 0) (Icc 0 rR) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 rR) hx_cont
    intro u hu
    rw [interior_Icc] at hu
    rw [(col.x_hasDeriv_r ⟨hu.1, hu.2.trans_le hrR_le⟩ ⟨le_rfl, col.L_pos.le⟩).deriv]
    exact hQ_pos_on u (Ioo_subset_Icc_self hu)
  have hx0 : col.x 0 0 = 0 := by simp [x]
  set εR := col.x rR 0
  have hεR_pos : 0 < εR := by
    rw [← hx0]
    exact hx_mono ⟨le_rfl, hrR_pos.le⟩ ⟨hrR_pos.le, le_rfl⟩ hrR_pos
  obtain ⟨r_right, h0, _, _, hmap_oo, hcont_r, _, hright_inv⟩ :=
    exists_strictMono_inv hrR_pos hx_cont hx_mono
  rw [hx0] at h0 hmap_oo hcont_r hright_inv
  refine ⟨rR, ⟨hrR_pos, hrR_le⟩, εR, hεR_pos, r_right, ?_, h0, hcont_r, hmap_oo, hright_inv, ?_⟩
  · intro r hr
    refine ⟨?_, col.y_axis_left ⟨hr.1.le, hr.2.le.trans hrR_le⟩⟩
    calc (0 : ℝ) = col.x 0 0 := hx0.symm
      _ < col.x r 0 := hx_mono ⟨le_rfl, hrR_pos.le⟩ (Ioo_subset_Icc_self hr) hr.1
  · have hle : End.right.germ 0 ≤ 𝓝[Icc 0 εR] 0 :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsGT hεR_pos] with z hz
        exact Ioo_subset_Icc_self hz))
    have ht := (hcont_r 0 ⟨le_rfl, hεR_pos.le⟩).tendsto.mono_left hle
    rwa [h0] at ht

/-- Construction of the continuous inverse left-axis parametrization `r_left : [-ε_L, 0] → [0, r_L]`
from `∂_r x(0, L) = Q(0, L) = -c_* < 0`. -/
theorem exists_left_axis_inverse {col : NormalizedCollar} (h : col.Harmonic) :
    ∃ rL ∈ Ioc 0 col.r₀, ∃ εL > 0, ∃ r_left : ℝ → ℝ,
      (∀ r ∈ Ioo 0 rL, col.x r col.L < 0 ∧ col.y r col.L = 0) ∧
      r_left 0 = 0 ∧
      ContinuousOn r_left (Icc (-εL) 0) ∧
      MapsTo r_left (Ioo (-εL) 0) (Ioo 0 rL) ∧
      (∀ z ∈ Icc (-εL) 0, col.x (r_left z) col.L = z) ∧
      Tendsto r_left (End.left.germ 0) (𝓝 0) := by
  have hQL_cont : ContinuousOn (fun u => col.Q u col.L) (Icc 0 col.r₀) :=
    col.Q_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨hu, ⟨col.L_pos.le, le_rfl⟩⟩)
  have hQL_neg : col.Q 0 col.L < 0 := by
    rw [← col.X_zero col.L, (horizon_semicircle_endpoint h).2]
    exact neg_lt_zero.mpr col.cStar_pos
  have hcontW : ContinuousWithinAt (fun u => col.Q u col.L) (Icc 0 col.r₀) 0 :=
    hQL_cont 0 ⟨le_rfl, col.r₀_pos.le⟩
  have hev := hcontW.tendsto.eventually (Iio_mem_nhds hQL_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set rL := min (δ / 2) col.r₀
  have hrL_pos : 0 < rL := lt_min (half_pos hδ_pos) col.r₀_pos
  have hrL_le : rL ≤ col.r₀ := min_le_right _ _
  have hQ_neg_on : ∀ u ∈ Icc 0 rL, col.Q u col.L < 0 := fun u hu => by
    have hdist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    exact hδ hdist ⟨hu.1, hu.2.trans hrL_le⟩
  have hx_cont : ContinuousOn (fun u => col.x u col.L) (Icc 0 rL) :=
    (col.x_cont_r ⟨col.L_pos.le, le_rfl⟩).mono (Icc_subset_Icc_right hrL_le)
  have hx_anti : StrictAntiOn (fun u => col.x u col.L) (Icc 0 rL) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 rL) hx_cont
    intro u hu
    rw [interior_Icc] at hu
    rw [(col.x_hasDeriv_r ⟨hu.1, hu.2.trans_le hrL_le⟩ ⟨col.L_pos.le, le_rfl⟩).deriv]
    exact hQ_neg_on u (Ioo_subset_Icc_self hu)
  have hx0 : col.x 0 col.L = 0 := by simp [x]
  set εL := -col.x rL col.L
  have hεL_pos : 0 < εL := by
    have hlt : col.x rL col.L < col.x 0 col.L :=
      hx_anti ⟨le_rfl, hrL_pos.le⟩ ⟨hrL_pos.le, le_rfl⟩ hrL_pos
    rw [hx0] at hlt
    linarith
  have hneg_εL : col.x rL col.L = -εL := by dsimp only [εL]; ring
  obtain ⟨r_left, _, h0, _, hmap_oo, hcont_l, _, hright_inv⟩ :=
    exists_strictAnti_inv hrL_pos hx_cont hx_anti
  rw [hx0] at h0 hmap_oo hcont_l hright_inv
  rw [hneg_εL] at hmap_oo hcont_l hright_inv
  refine ⟨rL, ⟨hrL_pos, hrL_le⟩, εL, hεL_pos, r_left, ?_, h0, hcont_l, hmap_oo, hright_inv, ?_⟩
  · intro r hr
    refine ⟨?_, col.y_axis_right ⟨hr.1.le, hr.2.le.trans hrL_le⟩⟩
    rw [← hx0]
    exact hx_anti ⟨le_rfl, hrL_pos.le⟩ (Ioo_subset_Icc_self hr) hr.1
  · have hle : End.left.germ 0 ≤ 𝓝[Icc (-εL) 0] 0 :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsLT (show -εL < 0 by linarith)] with z hz
        exact Ioo_subset_Icc_self hz))
    have ht := (hcont_l 0 ⟨by linarith, le_rfl⟩).tendsto.mono_left hle
    rwa [h0] at ht

/-- **(P1) Single-point horizon collapse (`h = 0`), axis vanishing, and constructed inverse axis
parametrizations**:
1. The entire horizon `{r = 0, s ∈ [0, L]}` maps to the single Weyl puncture `(0, 0)`.
2. Both poles satisfy `y(r, 0) = y(r, L) = 0` for all `r ∈ [0, r₀]`.
3. The right pole `s = 0` maps onto an open right axis segment `(0, ε_R)` with continuous
   constructed inverse `r_right(z) → 0`.
4. The left pole `s = L` maps onto an open left axis segment `(-ε_L, 0)` with continuous
   constructed inverse `r_left(z) → 0`. -/
theorem horizon_collapse_and_axes {col : NormalizedCollar} (h : col.Harmonic) :
    (∀ s ∈ Icc 0 col.L, (col.y 0 s, col.x 0 s) = (0, 0)) ∧
    (∀ r ∈ Icc 0 col.r₀, col.y r 0 = 0 ∧ col.y r col.L = 0) ∧
    (∃ rR ∈ Ioc 0 col.r₀, ∃ εR > 0, ∃ r_right : ℝ → ℝ,
      (∀ r ∈ Ioo 0 rR, 0 < col.x r 0) ∧
      Tendsto r_right (End.right.germ 0) (𝓝 0) ∧
      ∀ z ∈ Ioo 0 εR, r_right z ∈ Ioo 0 rR ∧ col.x (r_right z) 0 = z ∧ col.y (r_right z) 0 = 0) ∧
    (∃ rL ∈ Ioc 0 col.r₀, ∃ εL > 0, ∃ r_left : ℝ → ℝ,
      (∀ r ∈ Ioo 0 rL, col.x r col.L < 0) ∧
      Tendsto r_left (End.left.germ 0) (𝓝 0) ∧
      ∀ z ∈ Ioo (-εL) 0, r_left z ∈ Ioo 0 rL ∧ col.x (r_left z) col.L = z ∧ col.y (r_left z) col.L = 0) := by
  obtain ⟨rR, hrR, εR, hεR, r_right, hxR, _, _, hmapR, hinvR, hlimR⟩ := col.exists_right_axis_inverse
  obtain ⟨rL, hrL, εL, hεL, r_left, hxL, _, _, hmapL, hinvL, hlimL⟩ := exists_left_axis_inverse h
  refine ⟨fun s _ => by simp [y, x], fun r hr => ⟨col.y_axis_left hr, col.y_axis_right hr⟩, ?_, ?_⟩
  · refine ⟨rR, hrR, εR, hεR, r_right, fun r hr => (hxR r hr).1, hlimR, fun z hz => ?_⟩
    have hm := hmapR hz
    exact ⟨hm, hinvR z (Ioo_subset_Icc_self hz), col.y_axis_left ⟨hm.1.le, hm.2.le.trans hrR.2⟩⟩
  · refine ⟨rL, hrL, εL, hεL, r_left, fun r hr => (hxL r hr).1, hlimL, fun z hz => ?_⟩
    have hm := hmapL hz
    exact ⟨hm, hinvL z (Ioo_subset_Icc_self hz), col.y_axis_right ⟨hm.1.le, hm.2.le.trans hrL.2⟩⟩

end NormalizedCollar

/-! ## (P2) Finite rank-1 one-sided Gram limits at the puncture -/

/-- Horizon null generator `n_H = (1, Ω₁, Ω₂)`. -/
def horizonGenerator (Ω : Fin 2 → ℝ) : Vec :=
  ![1, Ω 0, Ω 1]

/-- Stationary-basis `3 × 3` horizon Gram matrix `G_Ω(f)` associated with a `2 × 2` axial
block `f` and angular velocities `Ω = (Ω₁, Ω₂)`. -/
def gramFromAxial (Ω : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let fΩ0 := f 0 0 * Ω 0 + f 0 1 * Ω 1
  let fΩ1 := f 1 0 * Ω 0 + f 1 1 * Ω 1
  !![Ω 0 * fΩ0 + Ω 1 * fΩ1, -fΩ0, -fΩ1;
     -fΩ0, f 0 0, f 0 1;
     -fΩ1, f 1 0, f 1 1]

theorem gramFromAxial_symm (Ω : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : fᵀ = f) : (gramFromAxial Ω f)ᵀ = gramFromAxial Ω f := by
  have h10 : f 1 0 = f 0 1 := congrFun (congrFun hf 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramFromAxial, h10]

theorem gramFromAxial_mulVec_generator (Ω : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : fᵀ = f) :
    gramFromAxial Ω f *ᵥ horizonGenerator Ω = 0 := by
  have h10 : f 1 0 = f 0 1 := congrFun (congrFun hf 0) 1
  ext i
  fin_cases i <;>
    (simp [gramFromAxial, horizonGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10]; try ring)

theorem gramFromAxial_det_zero (Ω : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : fᵀ = f) : (gramFromAxial Ω f).det = 0 := by
  have h10 : f 1 0 = f 0 1 := congrFun (congrFun hf 0) 1
  rw [Matrix.det_fin_three]
  simp [gramFromAxial, h10]
  ring

/-- **(P2) Finite one-sided Gram limits matching `VacuumExterior.puncture` with constructed
axis inverses**: if `w.g (col.y r s, col.x r s) = G_col r s` along both polar axes `s = 0` and
`s = col.L` for a continuous collar Gram matrix `G_col`, then `w.g (0, z)` has finite one-sided
limits `G_col 0 col.L` (as `z → 0⁻`) and `G_col 0 0` (as `z → 0⁺`). -/
theorem puncture_limits_of_collar_map (col : NormalizedCollar) (h : col.Harmonic) (w : Weyl)
    (G_col : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hG_left : ContinuousOn (fun r => G_col r col.L) (Icc 0 col.r₀))
    (hG_right : ContinuousOn (fun r => G_col r 0) (Icc 0 col.r₀))
    (heq_left : ∀ r ∈ Ioo 0 col.r₀, w.g (col.y r col.L, col.x r col.L) = G_col r col.L)
    (heq_right : ∀ r ∈ Ioo 0 col.r₀, w.g (col.y r 0, col.x r 0) = G_col r 0) :
    Tendsto (fun z => w.g (0, z)) (End.left.germ 0) (𝓝 (G_col 0 col.L)) ∧
    Tendsto (fun z => w.g (0, z)) (End.right.germ 0) (𝓝 (G_col 0 0)) := by
  obtain ⟨rR, hrR, εR, hεR, r_right, _, _, _, hmapR, hinvR, hlimR⟩ := col.exists_right_axis_inverse
  obtain ⟨rL, hrL, εL, hεL, r_left, _, _, _, hmapL, hinvL, hlimL⟩ :=
    NormalizedCollar.exists_left_axis_inverse h
  constructor
  · have hlim_in : Tendsto r_left (End.left.germ 0) (𝓝[Icc 0 col.r₀] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlimL ?_
      filter_upwards [Ioo_mem_nhdsLT (show -εL < 0 by linarith)] with z hz
      have hm := hmapL hz
      exact ⟨hm.1.le, hm.2.le.trans hrL.2⟩
    have hcomp := (hG_left 0 ⟨le_rfl, col.r₀_pos.le⟩).tendsto.comp hlim_in
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show -εL < 0 by linarith)] with z hz
    have hm := hmapL hz
    have hmem : r_left z ∈ Ioo 0 col.r₀ := ⟨hm.1, hm.2.trans_le hrL.2⟩
    have hy0 := col.y_axis_right (Ioo_subset_Icc_self hmem)
    have hx0 := hinvL z (Ioo_subset_Icc_self hz)
    have he := heq_left (r_left z) hmem
    rw [hy0, hx0] at he
    exact he.symm
  · have hlim_in : Tendsto r_right (End.right.germ 0) (𝓝[Icc 0 col.r₀] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlimR ?_
      filter_upwards [Ioo_mem_nhdsGT hεR] with z hz
      have hm := hmapR hz
      exact ⟨hm.1.le, hm.2.le.trans hrR.2⟩
    have hcomp := (hG_right 0 ⟨le_rfl, col.r₀_pos.le⟩).tendsto.comp hlim_in
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hεR] with z hz
    have hm := hmapR hz
    have hmem : r_right z ∈ Ioo 0 col.r₀ := ⟨hm.1, hm.2.trans_le hrR.2⟩
    have hy0 := col.y_axis_left (Ioo_subset_Icc_self hmem)
    have hx0 := hinvR z (Ioo_subset_Icc_self hz)
    have he := heq_right (r_right z) hmem
    rw [hy0, hx0] at he
    exact he.symm

/-- Corollary matching the exact `VacuumExterior.puncture` existential signature. -/
theorem puncture_of_collar_map (col : NormalizedCollar) (h : col.Harmonic) (w : Weyl)
    (G_col : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hG_left : ContinuousOn (fun r => G_col r col.L) (Icc 0 col.r₀))
    (hG_right : ContinuousOn (fun r => G_col r 0) (Icc 0 col.r₀))
    (heq_left : ∀ r ∈ Ioo 0 col.r₀, w.g (col.y r col.L, col.x r col.L) = G_col r col.L)
    (heq_right : ∀ r ∈ Ioo 0 col.r₀, w.g (col.y r 0, col.x r 0) = G_col r 0) :
    ∀ d : End, ∃ G, Tendsto (fun z => w.g (0, z)) (d.germ 0) (𝓝 G) := by
  obtain ⟨hL, hR⟩ := puncture_limits_of_collar_map col h w G_col hG_left hG_right heq_left heq_right
  intro d
  cases d with
  | left => exact ⟨G_col 0 col.L, hL⟩
  | right => exact ⟨G_col 0 0, hR⟩

/-! ## Bridge 2(b): From `SmoothGaussianNullCollar` to `NormalizedCollar` and `Harmonic` -/

namespace SmoothGaussianNullCollar

private lemma D_cont_ls (gn : SmoothGaussianNullCollar) :
    ContinuousOn (fun p : ℝ × ℝ => gn.D p.1 p.2) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := by
  have hfe : ∀ i j : Fin 2,
      ContinuousOn (fun p : ℝ × ℝ => gn.f p.1 p.2 i j) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := fun i j =>
    continuousOn_pi.mp (continuousOn_pi.mp gn.f_cont i) j
  unfold D
  exact (((gn.a_cont 0).mul (((hfe 0 0).mul (gn.a_cont 0)).add ((hfe 0 1).mul (gn.a_cont 1)))).add
    ((gn.a_cont 1).mul (((hfe 1 0).mul (gn.a_cont 0)).add ((hfe 1 1).mul (gn.a_cont 1))))).sub
    gn.F_cont

/-- Compactness shrinking from Bridge 2(a): because `D(0, s) > 0` uniformly across the compact
horizon `[0, L]` (`horizon_constancy_and_positivity`), there exists `r₀ > 0` such that
`Γ(s) r ≤ l₀` and `D(Γ(s) r, s) > 0` on the entire closed collar `[0, r₀] × [0, L]`. -/
theorem exists_D_pos_radius (gn : SmoothGaussianNullCollar) :
    ∃ r₀ > 0, ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 gn.L,
      gn.Γ s * r ≤ gn.l₀ ∧ 0 < gn.D (gn.Γ s * r) s := by
  have hD0_pos : ∀ s ∈ Icc 0 gn.L, 0 < gn.D 0 s := gn.horizon_constancy_and_positivity.2.2.2.1
  have hΓ_bound : ∃ r₁ > 0, ∀ r ∈ Icc 0 r₁, ∀ s ∈ Icc 0 gn.L, gn.Γ s * r ≤ gn.l₀ := by
    obtain ⟨MΓ, hMΓ⟩ := isCompact_Icc.exists_bound_of_continuousOn gn.Γ_cont
    have hMΓ_pos : 0 < max MΓ 1 := lt_max_of_lt_right zero_lt_one
    refine ⟨gn.l₀ / max MΓ 1, div_pos gn.l₀_pos hMΓ_pos, fun r hr s hs => ?_⟩
    have hle : gn.Γ s ≤ max MΓ 1 := by
      have hb := hMΓ s hs
      rw [Real.norm_eq_abs, abs_of_pos (gn.Γ_pos s)] at hb
      exact hb.trans (le_max_left _ _)
    calc gn.Γ s * r ≤ max MΓ 1 * (gn.l₀ / max MΓ 1) :=
          mul_le_mul hle hr.2 hr.1 hMΓ_pos.le
      _ = gn.l₀ := mul_div_cancel₀ _ hMΓ_pos.ne'
  obtain ⟨r₁, hr₁_pos, hΓr_le⟩ := hΓ_bound
  have hD_cont_rs : ContinuousOn (fun p : ℝ × ℝ => gn.D (gn.Γ p.2 * p.1) p.2)
      (Icc 0 r₁ ×ˢ Icc 0 gn.L) :=
    gn.D_cont_ls.comp ((gn.Γ_cont.comp continuousOn_snd (fun p hp => hp.2)).mul continuousOn_fst
      |>.prodMk continuousOn_snd)
      (fun p hp => ⟨⟨mul_nonneg (gn.Γ_pos p.2).le hp.1.1, hΓr_le p.1 hp.1 p.2 hp.2⟩, hp.2⟩)
  let K : Set (ℝ × ℝ) :=
    (Icc 0 r₁ ×ˢ Icc 0 gn.L) ∩ (fun p : ℝ × ℝ => gn.D (gn.Γ p.2 * p.1) p.2) ⁻¹' Iic 0
  have hK_closed : IsClosed K :=
    hD_cont_rs.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed inter_subset_left
  by_cases hne : K.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hK_comp.exists_isMinOn hne continuousOn_fst
    have hp₀_pos : 0 < p₀.1 := by
      refine lt_of_le_of_ne hp₀.1.1.1 ?_
      intro h0
      have hpos : 0 < gn.D 0 p₀.2 := hD0_pos p₀.2 hp₀.1.2
      have hle : gn.D (gn.Γ p₀.2 * p₀.1) p₀.2 ≤ 0 := hp₀.2
      rw [← h0, mul_zero] at hle
      linarith
    have hr₀_le : p₀.1 / 2 ≤ r₁ := (half_lt_self hp₀_pos).le.trans hp₀.1.1.2
    refine ⟨p₀.1 / 2, half_pos hp₀_pos, fun r hr s hs =>
      ⟨hΓr_le r ⟨hr.1, hr.2.trans hr₀_le⟩ s hs, ?_⟩⟩
    by_contra hle
    push Not at hle
    have hmem : (r, s) ∈ K := ⟨⟨⟨hr.1, hr.2.trans hr₀_le⟩, hs⟩, hle⟩
    have hge : p₀.1 ≤ r := hmin hmem
    linarith [hr.2]
  · refine ⟨r₁, hr₁_pos, fun r hr s hs => ⟨hΓr_le r hr s hs, ?_⟩⟩
    by_contra hle
    push Not at hle
    exact hne ⟨(r, s), ⟨hr, hs⟩, hle⟩

/-- Exact 2D orbit-metric cross-term
`η(r, s) = h_s(Γ(s) r, s) - h_s(0, s) - (aᵀ f C)(Γ(s) r, s)`
obtained by completing the square in `(dφ₁, dφ₂, dv)` on `SmoothGaussianNullCollar.metricGN`
under the normalized radial substitution `λ = Γ(s) r`. -/
def orbitEta (gn : SmoothGaussianNullCollar) (r s : ℝ) : ℝ :=
  let l := gn.Γ s * r
  let fC0 := gn.f l s 0 0 * gn.C l s 0 + gn.f l s 0 1 * gn.C l s 1
  let fC1 := gn.f l s 1 0 * gn.C l s 0 + gn.f l s 1 1 * gn.C l s 1
  gn.hs l s - gn.hs 0 s - (gn.a l s 0 * fC0 + gn.a l s 1 * fC1)

lemma orbitEta_horizon (gn : SmoothGaussianNullCollar) {s : ℝ} (hs : s ∈ Icc 0 gn.L) :
    gn.orbitEta 0 s = 0 := by
  have hC0 : gn.C 0 s = 0 := gn.C_horizon s hs
  have hc0 : gn.C 0 s 0 = 0 := congrFun hC0 0
  have hc1 : gn.C 0 s 1 = 0 := congrFun hC0 1
  simp [orbitEta, hc0, hc1]

/-- Exact algebraic Schur-complement identity certifying that completing the square in
`(dφ₁, dφ₂, dv)` on `gn.metricGN (Γ(s) r, s)` with `dλ = Γ(s) (dr - h_s(0, s) r ds)` yields
the 2D orbit metric `q_orb = D⁻¹ ((dr / r + orbitEta(r, s) ds)² + β D ds²)`. -/
private lemma metricGN_schur_alg (Γ r F hs hs0 a0 a1 β c0 c1 f00 f01 f11 dv dr ds dφ0 dφ1 : ℝ)
    (hΓ : Γ ≠ 0) (hr : r ≠ 0)
    (hD : a0 * (f00 * a0 + f01 * a1) + a1 * (f01 * a0 + f11 * a1) - F ≠ 0) :
    let l := Γ * r
    let fa0 := f00 * a0 + f01 * a1
    let fa1 := f01 * a0 + f11 * a1
    let fC0 := f00 * c0 + f01 * c1
    let fC1 := f01 * c0 + f11 * c1
    let gss := β + c0 * fC0 + c1 * fC1
    let D := a0 * fa0 + a1 * fa1 - F
    let η := hs - hs0 - (a0 * fC0 + a1 * fC1)
    let dl := Γ * (dr - hs0 * r * ds)
    let ψ0 := dφ0 + l * a0 * dv + c0 * ds
    let ψ1 := dφ1 + l * a1 * dv + c1 * ds
    let ωv := dv - (dr / r + η * ds) / (l * D)
    dv * (l ^ 2 * F * dv + dl + l * hs * ds + l * fa0 * dφ0 + l * fa1 * dφ1) +
      dl * dv +
      ds * (l * hs * dv + gss * ds + fC0 * dφ0 + fC1 * dφ1) +
      dφ0 * (l * fa0 * dv + fC0 * ds + f00 * dφ0 + f01 * dφ1) +
      dφ1 * (l * fa1 * dv + fC1 * ds + f01 * dφ0 + f11 * dφ1) =
      (ψ0 * (f00 * ψ0 + f01 * ψ1) + ψ1 * (f01 * ψ0 + f11 * ψ1)) -
      l ^ 2 * D * ωv ^ 2 +
      (1 / D) * ((dr / r + η * ds) ^ 2 + (β * D) * ds ^ 2) := by
  dsimp only
  set l := Γ * r
  set fa0 := f00 * a0 + f01 * a1
  set fa1 := f01 * a0 + f11 * a1
  set fC0 := f00 * c0 + f01 * c1
  set fC1 := f01 * c0 + f11 * c1
  set gss := β + c0 * fC0 + c1 * fC1
  set D := a0 * fa0 + a1 * fa1 - F
  set η := hs - hs0 - (a0 * fC0 + a1 * fC1)
  set dl := Γ * (dr - hs0 * r * ds)
  set ψ0 := dφ0 + l * a0 * dv + c0 * ds
  set ψ1 := dφ1 + l * a1 * dv + c1 * ds
  set A := dr / r + η * ds
  have hl : l ≠ 0 := mul_ne_zero hΓ hr
  have hstep1 :
      -l ^ 2 * D * (dv - A / (l * D)) ^ 2 + (1 / D) * (A ^ 2 + (β * D) * ds ^ 2) =
      -l ^ 2 * D * dv ^ 2 + 2 * l * dv * A + β * ds ^ 2 := by
    field_simp [hl, hD]
    ring
  have hstep2 : l * A = Γ * dr + l * η * ds := by
    change (Γ * r) * (dr / r + η * ds) = Γ * dr + (Γ * r) * η * ds
    field_simp [hr]
  calc dv * (l ^ 2 * F * dv + dl + l * hs * ds + l * fa0 * dφ0 + l * fa1 * dφ1) +
        dl * dv +
        ds * (l * hs * dv + gss * ds + fC0 * dφ0 + fC1 * dφ1) +
        dφ0 * (l * fa0 * dv + fC0 * ds + f00 * dφ0 + f01 * dφ1) +
        dφ1 * (l * fa1 * dv + fC1 * ds + f01 * dφ0 + f11 * dφ1)
      = (ψ0 * (f00 * ψ0 + f01 * ψ1) + ψ1 * (f01 * ψ0 + f11 * ψ1)) +
        (-l ^ 2 * D * dv ^ 2 + 2 * dv * (Γ * dr + l * η * ds) + β * ds ^ 2) := by
          simp only [ψ0, ψ1, gss, D, η, dl, fa0, fa1, fC0, fC1, l]
          ring
    _ = (ψ0 * (f00 * ψ0 + f01 * ψ1) + ψ1 * (f01 * ψ0 + f11 * ψ1)) +
        (-l ^ 2 * D * dv ^ 2 + 2 * l * dv * A + β * ds ^ 2) := by
          rw [← hstep2]; ring
    _ = (ψ0 * (f00 * ψ0 + f01 * ψ1) + ψ1 * (f01 * ψ0 + f11 * ψ1)) -
        l ^ 2 * D * (dv - A / (l * D)) ^ 2 +
        (1 / D) * (A ^ 2 + (β * D) * ds ^ 2) := by
          linarith [hstep1]

lemma metricGN_schur_orbitEta (gn : SmoothGaussianNullCollar) {r s : ℝ}
    (hr : r ≠ 0) (hD : gn.D (gn.Γ s * r) s ≠ 0)
    (dv dr ds dφ0 dφ1 : ℝ) :
    let l := gn.Γ s * r
    let dl := gn.Γ s * (dr - gn.hs 0 s * r * ds)
    let u : Slot5 → ℝ := ![dv, dl, ds, dφ0, dφ1]
    let ψ0 := dφ0 + l * gn.a l s 0 * dv + gn.C l s 0 * ds
    let ψ1 := dφ1 + l * gn.a l s 1 * dv + gn.C l s 1 * ds
    let ωv := dv - (dr / r + gn.orbitEta r s * ds) / (l * gn.D l s)
    u ⬝ᵥ (gn.metricGN (l, s) *ᵥ u) =
      (ψ0 * (gn.f l s 0 0 * ψ0 + gn.f l s 0 1 * ψ1) +
        ψ1 * (gn.f l s 1 0 * ψ0 + gn.f l s 1 1 * ψ1)) -
      l ^ 2 * gn.D l s * ωv ^ 2 +
      (1 / gn.D l s) * ((dr / r + gn.orbitEta r s * ds) ^ 2 +
        (gn.β l s * gn.D l s) * ds ^ 2) := by
  have hΓ : gn.Γ s ≠ 0 := (gn.Γ_pos s).ne'
  have hf10 : gn.f (gn.Γ s * r) s 1 0 = gn.f (gn.Γ s * r) s 0 1 := gn.f_symm (gn.Γ s * r) s
  have hD' :
      gn.a (gn.Γ s * r) s 0 *
          (gn.f (gn.Γ s * r) s 0 0 * gn.a (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 0 1 * gn.a (gn.Γ s * r) s 1) +
        gn.a (gn.Γ s * r) s 1 *
          (gn.f (gn.Γ s * r) s 0 1 * gn.a (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 1 1 * gn.a (gn.Γ s * r) s 1) -
        gn.F (gn.Γ s * r) s ≠ 0 := by
    simpa [SmoothGaussianNullCollar.D, hf10] using hD
  have h := metricGN_schur_alg (gn.Γ s) r (gn.F (gn.Γ s * r) s) (gn.hs (gn.Γ s * r) s)
    (gn.hs 0 s) (gn.a (gn.Γ s * r) s 0) (gn.a (gn.Γ s * r) s 1) (gn.β (gn.Γ s * r) s)
    (gn.C (gn.Γ s * r) s 0) (gn.C (gn.Γ s * r) s 1) (gn.f (gn.Γ s * r) s 0 0)
    (gn.f (gn.Γ s * r) s 0 1) (gn.f (gn.Γ s * r) s 1 1) dv dr ds dφ0 dφ1 hΓ hr hD'
  have hdot5 : ∀ (a00 a01 a02 a03 a04 a10 a11 a12 a13 a14
      a20 a21 a22 a23 a24 a30 a31 a32 a33 a34 a40 a41 a42 a43 a44 u0 u1 u2 u3 u4 : ℝ),
      (![u0, u1, u2, u3, u4] : Slot5 → ℝ) ⬝ᵥ
        ((!![a00, a01, a02, a03, a04;
             a10, a11, a12, a13, a14;
             a20, a21, a22, a23, a24;
             a30, a31, a32, a33, a34;
             a40, a41, a42, a43, a44] : Matrix Slot5 Slot5 ℝ) *ᵥ
          (![u0, u1, u2, u3, u4] : Slot5 → ℝ)) =
        u0 * (a00 * u0 + a01 * u1 + a02 * u2 + a03 * u3 + a04 * u4) +
        u1 * (a10 * u0 + a11 * u1 + a12 * u2 + a13 * u3 + a14 * u4) +
        u2 * (a20 * u0 + a21 * u1 + a22 * u2 + a23 * u3 + a24 * u4) +
        u3 * (a30 * u0 + a31 * u1 + a32 * u2 + a33 * u3 + a34 * u4) +
        u4 * (a40 * u0 + a41 * u1 + a42 * u2 + a43 * u3 + a44 * u4) := by
    intros
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five]
    rfl
  have hlhs :
      (![dv, gn.Γ s * (dr - gn.hs 0 s * r * ds), ds, dφ0, dφ1] : Slot5 → ℝ) ⬝ᵥ
        (gn.metricGN (gn.Γ s * r, s) *ᵥ
          (![dv, gn.Γ s * (dr - gn.hs 0 s * r * ds), ds, dφ0, dφ1] : Slot5 → ℝ)) =
      dv * ((gn.Γ s * r) ^ 2 * gn.F (gn.Γ s * r) s * dv +
          gn.Γ s * (dr - gn.hs 0 s * r * ds) +
          gn.Γ s * r * gn.hs (gn.Γ s * r) s * ds +
          gn.Γ s * r * (gn.f (gn.Γ s * r) s 0 0 * gn.a (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 0 1 * gn.a (gn.Γ s * r) s 1) * dφ0 +
          gn.Γ s * r * (gn.f (gn.Γ s * r) s 0 1 * gn.a (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 1 1 * gn.a (gn.Γ s * r) s 1) * dφ1) +
        gn.Γ s * (dr - gn.hs 0 s * r * ds) * dv +
        ds * (gn.Γ s * r * gn.hs (gn.Γ s * r) s * dv +
          (gn.β (gn.Γ s * r) s +
            gn.C (gn.Γ s * r) s 0 * (gn.f (gn.Γ s * r) s 0 0 * gn.C (gn.Γ s * r) s 0 +
              gn.f (gn.Γ s * r) s 0 1 * gn.C (gn.Γ s * r) s 1) +
            gn.C (gn.Γ s * r) s 1 * (gn.f (gn.Γ s * r) s 0 1 * gn.C (gn.Γ s * r) s 0 +
              gn.f (gn.Γ s * r) s 1 1 * gn.C (gn.Γ s * r) s 1)) * ds +
          (gn.f (gn.Γ s * r) s 0 0 * gn.C (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 0 1 * gn.C (gn.Γ s * r) s 1) * dφ0 +
          (gn.f (gn.Γ s * r) s 0 1 * gn.C (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 1 1 * gn.C (gn.Γ s * r) s 1) * dφ1) +
        dφ0 * (gn.Γ s * r * (gn.f (gn.Γ s * r) s 0 0 * gn.a (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 0 1 * gn.a (gn.Γ s * r) s 1) * dv +
          (gn.f (gn.Γ s * r) s 0 0 * gn.C (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 0 1 * gn.C (gn.Γ s * r) s 1) * ds +
          gn.f (gn.Γ s * r) s 0 0 * dφ0 + gn.f (gn.Γ s * r) s 0 1 * dφ1) +
        dφ1 * (gn.Γ s * r * (gn.f (gn.Γ s * r) s 0 1 * gn.a (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 1 1 * gn.a (gn.Γ s * r) s 1) * dv +
          (gn.f (gn.Γ s * r) s 0 1 * gn.C (gn.Γ s * r) s 0 +
            gn.f (gn.Γ s * r) s 1 1 * gn.C (gn.Γ s * r) s 1) * ds +
          gn.f (gn.Γ s * r) s 0 1 * dφ0 + gn.f (gn.Γ s * r) s 1 1 * dφ1) := by
    unfold SmoothGaussianNullCollar.metricGN
    rw [hdot5]
    simp only [hf10]
    ring
  dsimp only
  rw [hlhs]
  simpa only [SmoothGaussianNullCollar.D, SmoothGaussianNullCollar.orbitEta, hf10] using h

/-- Smooth boundary regularity and 2D `q_orb`-harmonicity data on a shrunk collar radius `r₀ > 0`
for a `SmoothGaussianNullCollar`, closing Bridge 2(b) to `NormalizedCollar` and `Harmonic`. -/
structure CollarHarmonicData (gn : SmoothGaussianNullCollar) where
  r₀ : ℝ
  r₀_pos : 0 < r₀
  Γr_le : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 gn.L, gn.Γ s * r ≤ gn.l₀
  D_pos : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 gn.L, 0 < gn.D (gn.Γ s * r) s
  /-- Continuous partial derivatives `(Y_r, Y_s)` of `Y(r, s) = 2 Γ(s) √(D(Γ(s) r, s) det f(Γ(s) r, s))`. -/
  Yr : ℝ → ℝ → ℝ
  Ys : ℝ → ℝ → ℝ
  Yr_cont : ContinuousOn (fun p : ℝ × ℝ => Yr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 gn.L)
  Ys_cont : ContinuousOn (fun p : ℝ × ℝ => Ys p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 gn.L)
  Y_hasDeriv_r : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 gn.L,
    HasDerivWithinAt
      (fun u => 2 * gn.Γ s * Real.sqrt (gn.D (gn.Γ s * u) s * (gn.f (gn.Γ s * u) s).det))
      (Yr r s) (Icc 0 r₀) r
  Y_hasDeriv_s : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 gn.L,
    HasDerivWithinAt
      (fun t => 2 * gn.Γ t * Real.sqrt (gn.D (gn.Γ t * r) t * (gn.f (gn.Γ t * r) t).det))
      (Ys r s) (Icc 0 gn.L) s
  /-- Continuous partial derivatives `Qs = ∂_s Q` and `Sform_r = ∂_r S_form` on `[0, r₀] × [0, L]`. -/
  Qs : ℝ → ℝ → ℝ
  Sform_r : ℝ → ℝ → ℝ
  Qs_cont : ContinuousOn (fun p : ℝ × ℝ => Qs p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 gn.L)
  Sform_r_cont : ContinuousOn (fun p : ℝ × ℝ => Sform_r p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 gn.L)
  Q_hasDeriv_s : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 gn.L,
    let B (u t : ℝ) := Real.sqrt (gn.β (gn.Γ t * u) t * gn.D (gn.Γ t * u) t)
    let η (u t : ℝ) := gn.orbitEta u t
    let Y (u t : ℝ) := 2 * gn.Γ t * Real.sqrt (gn.D (gn.Γ t * u) t * (gn.f (gn.Γ t * u) t).det)
    let Q (u t : ℝ) := (Ys u t - η u t * (Y u t + u * Yr u t)) / B u t
    HasDerivWithinAt (fun t => Q r t) (Qs r s) (Icc 0 gn.L) s
  Sform_hasDeriv_r : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 gn.L,
    let B (u t : ℝ) := Real.sqrt (gn.β (gn.Γ t * u) t * gn.D (gn.Γ t * u) t)
    let η (u t : ℝ) := gn.orbitEta u t
    let Y (u t : ℝ) := 2 * gn.Γ t * Real.sqrt (gn.D (gn.Γ t * u) t * (gn.f (gn.Γ t * u) t).det)
    let P (u t : ℝ) := Y u t + u * Yr u t
    let Q (u t : ℝ) := (Ys u t - η u t * P u t) / B u t
    let Sform (u t : ℝ) := u * (η u t * Q u t - B u t * P u t)
    HasDerivWithinAt (fun u => Sform u s) (Sform_r r s) (Icc 0 r₀) r
  /-- 2D orbit-metric harmonicity `Δ_{q_orb} y = 0` on the open interior `(0, r₀) × (0, L)`:
  the divergence `∂_r(√det q (q^{rr} y_r + q^{rs} y_s)) + ∂_s(√det q (q^{rs} y_r + q^{ss} y_s))`
  vanishes identically on `(0, r₀) × (0, L)`. -/
  y_harmonic : ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Ioo 0 gn.L,
    let D (u t : ℝ) := gn.D (gn.Γ t * u) t
    let B (u t : ℝ) := Real.sqrt (gn.β (gn.Γ t * u) t * D u t)
    let η (u t : ℝ) := gn.orbitEta u t
    let Y (u t : ℝ) := 2 * gn.Γ t * Real.sqrt (D u t * (gn.f (gn.Γ t * u) t).det)
    let yr (u t : ℝ) := Y u t + u * Yr u t
    let ys (u t : ℝ) := u * Ys u t
    let sqrtDetQ (u t : ℝ) := B u t / (u * D u t)
    let q_rr (u t : ℝ) := D u t * u ^ 2 * (1 + η u t ^ 2 / B u t ^ 2)
    let q_rs (u t : ℝ) := -D u t * u * η u t / B u t ^ 2
    let q_ss (u t : ℝ) := D u t / B u t ^ 2
    deriv (fun u => sqrtDetQ u s * (q_rr u s * yr u s + q_rs u s * ys u s)) r +
      deriv (fun t => sqrtDetQ r t * (q_rs r t * yr r t + q_ss r t * ys r t)) s = 0

/-- **Bridge 2(b) — Construction of `NormalizedCollar` from `SmoothGaussianNullCollar`**:
maps `gn` in proper meridian coordinate `s ∈ [0, L]` to `NormalizedCollar`, proving strict
positivity of `B = √(β D)`, axis vanishing `Y(r, 0) = Y(r, L) = 0`, and positive endpoint slope
`Ys(0, 0) = 2 Γ(0) √(D(0, 0)) (√det f₀)'(0) > 0`. -/
def toNormalizedCollar {gn : SmoothGaussianNullCollar} (hd : gn.CollarHarmonicData) :
    NormalizedCollar where
  r₀ := hd.r₀
  L := gn.L
  r₀_pos := hd.r₀_pos
  L_pos := gn.L_pos
  Y := fun r s => 2 * gn.Γ s * Real.sqrt (gn.D (gn.Γ s * r) s * (gn.f (gn.Γ s * r) s).det)
  B := fun r s => Real.sqrt (gn.β (gn.Γ s * r) s * gn.D (gn.Γ s * r) s)
  η := gn.orbitEta
  Yr := hd.Yr
  Ys := hd.Ys
  B_pos := fun r hr s hs => Real.sqrt_pos.mpr
    (mul_pos (gn.β_pos _ ⟨mul_nonneg (gn.Γ_pos s).le hr.1, hd.Γr_le r hr s hs⟩ s hs)
      (hd.D_pos r hr s hs))
  η_horizon := fun s hs => gn.orbitEta_horizon hs
  Y_axis_left := fun r hr => by
    rw [gn.detf_axis_left _ ⟨mul_nonneg (gn.Γ_pos 0).le hr.1, hd.Γr_le r hr 0 ⟨le_rfl, gn.L_pos.le⟩⟩]
    simp
  Y_axis_right := fun r hr => by
    rw [gn.detf_axis_right _ ⟨mul_nonneg (gn.Γ_pos gn.L).le hr.1, hd.Γr_le r hr gn.L ⟨gn.L_pos.le, le_rfl⟩⟩]
    simp
  Y_horizon_pos := fun s hs => by
    have hs_cc := Ioo_subset_Icc_self hs
    have hD0 := hd.D_pos 0 ⟨le_rfl, hd.r₀_pos.le⟩ s hs_cc
    have hdet0 := gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ s hs
    simp only [mul_zero]
    exact mul_pos (mul_pos two_pos (gn.Γ_pos s)) (Real.sqrt_pos.mpr (mul_pos (by simpa using hD0) hdet0))
  Ys_horizon_pos_left := by
    have hYs0 := hd.Y_hasDeriv_s 0 ⟨le_rfl, hd.r₀_pos.le⟩ 0 ⟨le_rfl, gn.L_pos.le⟩
    have hD0_pos : 0 < gn.D 0 0 := by simpa using hd.D_pos 0 ⟨le_rfl, hd.r₀_pos.le⟩ 0 ⟨le_rfl, gn.L_pos.le⟩
    have hD0_eq : ∀ t ∈ Icc 0 gn.L, gn.Γ t * gn.D 0 t = gn.C0sq :=
      gn.horizon_constancy_and_positivity.2.1
    have hC0_pos : 0 < gn.C0sq := gn.horizon_constancy_and_positivity.2.2.1
    -- Along `r = 0`, `Y(0, t) = 2 √(C0sq * Γ(t)) * √(det f(0, t))`, whose right derivative at `0`
    -- is `2 √(C0sq * Γ(0)) * gn.sqrtDetf0' 0 > 0`!
    have hprod_eq : EqOn
        (fun t => 2 * gn.Γ t * Real.sqrt (gn.D (gn.Γ t * 0) t * (gn.f (gn.Γ t * 0) t).det))
        (fun t => 2 * Real.sqrt (gn.C0sq * gn.Γ t) * Real.sqrt (gn.f 0 t).det) (Icc 0 gn.L) := by
      intro t ht
      simp only [mul_zero]
      have hDt := hd.D_pos 0 ⟨le_rfl, hd.r₀_pos.le⟩ t ht
      simp only [mul_zero] at hDt
      have hΓp := gn.Γ_pos t
      rw [Real.sqrt_mul hDt.le, ← mul_assoc]
      congr 1
      have hsq : gn.Γ t * Real.sqrt (gn.D 0 t) = Real.sqrt (gn.C0sq * gn.Γ t) := by
        have h1 : gn.Γ t * Real.sqrt (gn.D 0 t) = Real.sqrt (gn.Γ t ^ 2 * gn.D 0 t) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΓp.le]
        rw [h1]
        congr 1
        have heq := hD0_eq t ht
        nlinarith
      linarith
    have hderiv_alt : HasDerivWithinAt
        (fun t => 2 * Real.sqrt (gn.C0sq * gn.Γ t) * Real.sqrt (gn.f 0 t).det)
        (2 * Real.sqrt (gn.C0sq * gn.Γ 0) * gn.sqrtDetf0' 0) (Icc 0 gn.L) 0 := by
      have hφ := gn.sqrtDetf0_deriv 0 ⟨le_rfl, gn.L_pos.le⟩
      have hφ0 : Real.sqrt (gn.f 0 0).det = 0 := by
        rw [gn.detf_axis_left 0 ⟨le_rfl, gn.l₀_pos.le⟩, Real.sqrt_zero]
      have hg_deriv : HasDerivWithinAt (fun t => 2 * Real.sqrt (gn.C0sq * gn.Γ t))
          (2 * (1 / (2 * Real.sqrt (gn.C0sq * gn.Γ 0)) * (gn.C0sq * (-gn.hs 0 0 * gn.Γ 0)))) (Icc 0 gn.L) 0 := by
        have h1 := (gn.Γ_hasDerivWithinAt ⟨le_rfl, gn.L_pos.le⟩).const_mul gn.C0sq
        have h2 := (Real.hasDerivAt_sqrt (mul_pos hC0_pos (gn.Γ_pos 0)).ne').comp_hasDerivWithinAt 0 h1
        exact h2.const_mul 2
      convert hg_deriv.mul hφ using 1
      rw [hφ0, mul_zero, zero_add]
    have hderiv_eq := hderiv_alt.congr hprod_eq (hprod_eq ⟨le_rfl, gn.L_pos.le⟩)
    have hu := uniqueDiffOn_Icc gn.L_pos 0 ⟨le_rfl, gn.L_pos.le⟩
    have hval : hd.Ys 0 0 = 2 * Real.sqrt (gn.C0sq * gn.Γ 0) * gn.sqrtDetf0' 0 :=
      (hYs0.derivWithin hu).symm.trans (hderiv_eq.derivWithin hu)
    rw [hval]
    exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hC0_pos (gn.Γ_pos 0))))
      gn.sqrtDetf0'_left_pos
  Y_hasDeriv_r := hd.Y_hasDeriv_r
  Y_hasDeriv_s := hd.Y_hasDeriv_s
  Y_cont := by
    have hD_ls : ContinuousOn (fun p : ℝ × ℝ => gn.D p.1 p.2) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := by
      have hfe : ∀ i j : Fin 2,
          ContinuousOn (fun p : ℝ × ℝ => gn.f p.1 p.2 i j) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := fun i j =>
        continuousOn_pi.mp (continuousOn_pi.mp gn.f_cont i) j
      unfold D
      exact (((gn.a_cont 0).mul (((hfe 0 0).mul (gn.a_cont 0)).add ((hfe 0 1).mul (gn.a_cont 1)))).add
        ((gn.a_cont 1).mul (((hfe 1 0).mul (gn.a_cont 0)).add ((hfe 1 1).mul (gn.a_cont 1))))).sub
        gn.F_cont
    have hdet_ls : ContinuousOn (fun p : ℝ × ℝ => (gn.f p.1 p.2).det) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := by
      have hfe : ∀ i j : Fin 2,
          ContinuousOn (fun p : ℝ × ℝ => gn.f p.1 p.2 i j) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := fun i j =>
        continuousOn_pi.mp (continuousOn_pi.mp gn.f_cont i) j
      simp only [Matrix.det_fin_two]
      exact ((hfe 0 0).mul (hfe 1 1)).sub ((hfe 0 1).mul (hfe 1 0))
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (gn.Γ p.2 * p.1, p.2)) (Icc 0 hd.r₀ ×ˢ Icc 0 gn.L) :=
      ((gn.Γ_cont.comp continuousOn_snd (fun p hp => hp.2)).mul continuousOn_fst).prodMk continuousOn_snd
    have hmaps : MapsTo (fun p : ℝ × ℝ => (gn.Γ p.2 * p.1, p.2))
        (Icc 0 hd.r₀ ×ˢ Icc 0 gn.L) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) :=
      fun p hp => ⟨⟨mul_nonneg (gn.Γ_pos p.2).le hp.1.1, hd.Γr_le p.1 hp.1 p.2 hp.2⟩, hp.2⟩
    exact (continuousOn_const.mul (gn.Γ_cont.comp continuousOn_snd (fun p hp => hp.2))).mul
      (Real.continuous_sqrt.comp_continuousOn ((hD_ls.mul hdet_ls).comp hmap hmaps))
  B_cont := by
    have hD_ls : ContinuousOn (fun p : ℝ × ℝ => gn.D p.1 p.2) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := by
      have hfe : ∀ i j : Fin 2,
          ContinuousOn (fun p : ℝ × ℝ => gn.f p.1 p.2 i j) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := fun i j =>
        continuousOn_pi.mp (continuousOn_pi.mp gn.f_cont i) j
      unfold D
      exact (((gn.a_cont 0).mul (((hfe 0 0).mul (gn.a_cont 0)).add ((hfe 0 1).mul (gn.a_cont 1)))).add
        ((gn.a_cont 1).mul (((hfe 1 0).mul (gn.a_cont 0)).add ((hfe 1 1).mul (gn.a_cont 1))))).sub
        gn.F_cont
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (gn.Γ p.2 * p.1, p.2)) (Icc 0 hd.r₀ ×ˢ Icc 0 gn.L) :=
      ((gn.Γ_cont.comp continuousOn_snd (fun p hp => hp.2)).mul continuousOn_fst).prodMk continuousOn_snd
    have hmaps : MapsTo (fun p : ℝ × ℝ => (gn.Γ p.2 * p.1, p.2))
        (Icc 0 hd.r₀ ×ˢ Icc 0 gn.L) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) :=
      fun p hp => ⟨⟨mul_nonneg (gn.Γ_pos p.2).le hp.1.1, hd.Γr_le p.1 hp.1 p.2 hp.2⟩, hp.2⟩
    exact Real.continuous_sqrt.comp_continuousOn ((gn.β_cont.mul hD_ls).comp hmap hmaps)
  η_cont := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (gn.Γ p.2 * p.1, p.2)) (Icc 0 hd.r₀ ×ˢ Icc 0 gn.L) :=
      ((gn.Γ_cont.comp continuousOn_snd (fun p hp => hp.2)).mul continuousOn_fst).prodMk continuousOn_snd
    have hmaps : MapsTo (fun p : ℝ × ℝ => (gn.Γ p.2 * p.1, p.2))
        (Icc 0 hd.r₀ ×ˢ Icc 0 gn.L) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) :=
      fun p hp => ⟨⟨mul_nonneg (gn.Γ_pos p.2).le hp.1.1, hd.Γr_le p.1 hp.1 p.2 hp.2⟩, hp.2⟩
    have hfe : ∀ i j : Fin 2,
        ContinuousOn (fun p : ℝ × ℝ => gn.f p.1 p.2 i j) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := fun i j =>
      continuousOn_pi.mp (continuousOn_pi.mp gn.f_cont i) j
    have haFC_ls : ContinuousOn
        (fun p : ℝ × ℝ =>
          gn.a p.1 p.2 0 * (gn.f p.1 p.2 0 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.C p.1 p.2 1) +
          gn.a p.1 p.2 1 * (gn.f p.1 p.2 1 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.C p.1 p.2 1))
        (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) :=
      ((gn.a_cont 0).mul (((hfe 0 0).mul (gn.C_cont 0)).add ((hfe 0 1).mul (gn.C_cont 1)))).add
        ((gn.a_cont 1).mul (((hfe 1 0).mul (gn.C_cont 0)).add ((hfe 1 1).mul (gn.C_cont 1))))
    unfold orbitEta
    exact ((gn.hs_cont.comp hmap hmaps).sub
      (gn.hs0_cont.comp continuousOn_snd (fun p hp => hp.2))).sub (haFC_ls.comp hmap hmaps)
  Yr_cont := hd.Yr_cont
  Ys_cont := hd.Ys_cont

/-- **Bridge 2(b) — Construction of `NormalizedCollar.Harmonic` from 2D `q_orb`-harmonicity**:
combines `orbit_harmonic_flux_identity` on `(0, r₀) × (0, L)` with density to deduce
`∂_s Q = ∂_r S_form` across the entire closed collar `[0, r₀] × [0, L]`. -/
def toNormalizedCollar_harmonic {gn : SmoothGaussianNullCollar} (hd : gn.CollarHarmonicData) :
    (gn.toNormalizedCollar hd).Harmonic where
  Qs := hd.Qs
  Qs_cont := hd.Qs_cont
  Q_hasDeriv_s := hd.Q_hasDeriv_s
  Sform_hasDeriv_r := by
    -- Prove `hd.Sform_r = hd.Qs` on `(0, r₀) × (0, L)` via `orbit_harmonic_flux_identity`,
    -- then extend to `[0, r₀] × [0, L]` by continuity (`Set.EqOn.of_subset_closure`).
    have heq_open : EqOn (fun p : ℝ × ℝ => hd.Sform_r p.1 p.2) (fun p : ℝ × ℝ => hd.Qs p.1 p.2)
        (Ioo 0 hd.r₀ ×ˢ Ioo 0 gn.L) := by
      rintro ⟨r, s⟩ ⟨hr, hs⟩
      let col := gn.toNormalizedCollar hd
      have hSr_at : HasDerivAt (fun u => col.Sform u s) (hd.Sform_r r s) r :=
        (hd.Sform_hasDeriv_r r (Ioo_subset_Icc_self hr) s (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hr.1 hr.2)
      have hQs_at : HasDerivAt (fun t => col.Q r t) (hd.Qs r s) s :=
        (hd.Q_hasDeriv_s r (Ioo_subset_Icc_self hr) s (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)
      have hJr_ev :
          (fun u =>
            (col.B u s / (u * gn.D (gn.Γ s * u) s)) *
              ((gn.D (gn.Γ s * u) s * u ^ 2 * (1 + col.η u s ^ 2 / col.B u s ^ 2)) *
                  (col.Y u s + u * col.Yr u s) +
                (-gn.D (gn.Γ s * u) s * u * col.η u s / col.B u s ^ 2) * (u * col.Ys u s))) =ᶠ[𝓝 r]
          fun u => -col.Sform u s := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        have hu_cc := Ioo_subset_Icc_self hu
        have hs_cc := Ioo_subset_Icc_self hs
        exact (orbit_harmonic_flux_identity hu.1.ne' (hd.D_pos u hu_cc s hs_cc).ne'
          (col.B_pos u hu_cc s hs_cc).ne').1
      have hJs_ev :
          (fun t =>
            (col.B r t / (r * gn.D (gn.Γ t * r) t)) *
              ((-gn.D (gn.Γ t * r) t * r * col.η r t / col.B r t ^ 2) *
                  (col.Y r t + r * col.Yr r t) +
                (gn.D (gn.Γ t * r) t / col.B r t ^ 2) * (r * col.Ys r t))) =ᶠ[𝓝 s]
          fun t => col.Q r t := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        have hr_cc := Ioo_subset_Icc_self hr
        have ht_cc := Ioo_subset_Icc_self ht
        exact (orbit_harmonic_flux_identity hr.1.ne' (hd.D_pos r hr_cc t ht_cc).ne'
          (col.B_pos r hr_cc t ht_cc).ne').2
      have hharm := hd.y_harmonic r hr s hs
      change deriv (fun u =>
        (col.B u s / (u * gn.D (gn.Γ s * u) s)) *
          ((gn.D (gn.Γ s * u) s * u ^ 2 * (1 + col.η u s ^ 2 / col.B u s ^ 2)) *
              (col.Y u s + u * col.Yr u s) +
            (-gn.D (gn.Γ s * u) s * u * col.η u s / col.B u s ^ 2) * (u * col.Ys u s))) r +
        deriv (fun t =>
          (col.B r t / (r * gn.D (gn.Γ t * r) t)) *
            ((-gn.D (gn.Γ t * r) t * r * col.η r t / col.B r t ^ 2) *
                (col.Y r t + r * col.Yr r t) +
              (gn.D (gn.Γ t * r) t / col.B r t ^ 2) * (r * col.Ys r t))) s = 0 at hharm
      have hSr_neg : HasDerivAt (fun u => -col.Sform u s) (-hd.Sform_r r s) r := hSr_at.neg
      rw [hJr_ev.deriv_eq, hJs_ev.deriv_eq, hSr_neg.deriv, hQs_at.deriv] at hharm
      linarith
    have hcl : EqOn (fun p : ℝ × ℝ => hd.Sform_r p.1 p.2) (fun p : ℝ × ℝ => hd.Qs p.1 p.2)
        (Icc 0 hd.r₀ ×ˢ Icc 0 gn.L) :=
      Set.EqOn.of_subset_closure heq_open hd.Sform_r_cont hd.Qs_cont
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        (by rw [closure_prod_eq, closure_Ioo hd.r₀_pos.ne, closure_Ioo gn.L_pos.ne])
    intro r hr s hs
    change r ∈ Icc 0 hd.r₀ at hr
    change s ∈ Icc 0 gn.L at hs
    have heq : hd.Sform_r r s = hd.Qs r s := hcl (x := (r, s)) ⟨hr, hs⟩
    rw [← heq]
    exact hd.Sform_hasDeriv_r r hr s hs

end SmoothGaussianNullCollar

end

end TruthMines.Results.VacuumBlackLensNonexistence

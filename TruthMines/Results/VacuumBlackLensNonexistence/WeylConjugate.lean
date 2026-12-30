module

public import TruthMines.Results.WeylBlackLens.Statement.Boundary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
collar without real analyticity and without formal power-series assumptions:

1. **Conformal harmonicity ↔ closedness**: For the orbit metric
   `q_orb = D⁻¹ ((dr / r + η ds)² + B² ds²)`, the 2D harmonic equation `Δ_{q_orb} y = 0`
   on `r > 0` is identically equivalent to closedness `∂_s Q = ∂_r S_form` of the smooth
   1-form `ω = Q dr + r (η Q - B P) ds`, where `P = Y + r Y_r` and `Q = (Y_s - η P) / B`.
2. **Exact smooth conjugate integral**: Setting `X(r, s) := ∫₀¹ Q(u r, s) du` and
   `x(r, s) := r X(r, s)` yields `∂_r x = Q` and `∂_s x = r (η Q - B P)` everywhere on the
   collar, eliminating logarithmic or fractional-power transition terms.
3. **Exact semicircle law at `r = 0`**: On the horizon `r = 0`, `Y₀' = B₀ X₀` and
   `X₀' = -B₀ Y₀`, so `X₀² + Y₀² = c_*² > 0` is constant and `X₀ = c_* cos Θ₀`,
   `Y₀ = c_* sin Θ₀` with `Θ₀(s) = ∫₀ˢ B₀(u) du` and `Θ₀(L) = π`.
4. **Radially blown-up coordinates `(R, t)` and `(P1)`, `(P2)`**:
   - `R(r, s) = √(x² + y²) = r P_*(r, s)` with `P_*(0, s) = c_* > 0`.
   - **(P1)**: The entire horizon `{r = 0}` collapses to `(0, 0)` (`h = 0`), while the two
     poles `s = 0` and `s = L` map to open right/left axis rays `(0, ε)` and `(-ε, 0)`.
   - **(P2)**: Smoothness in the collar gives finite rank-1 one-sided Gram limits `G_±`
     satisfying `G_± *ᵥ n_H = 0` and matching `VacuumExterior.puncture`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open TruthMines.Results.WeylBlackLens

/-- Mean-value constancy helper on a closed interval `[a, b]`. -/
lemma const_on_Icc_of_hasDerivAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : f x = f y := by
  rcases lt_trichotomy x y with hlt | rfl | hlt
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hlt
      (hcont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have : f y - f x = 0 := by
      have h0 : (f y - f x) / (y - x) = 0 := hslope.symm
      exact (div_eq_zero_iff.mp h0).resolve_right hne
    linarith
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hlt
      (hcont.mono (Icc_subset_Icc hy.1 hx.2))
      (fun z hz => hderiv z ⟨lt_of_le_of_lt hy.1 hz.1, lt_of_lt_of_le hz.2 hx.2⟩)
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have : f x - f y = 0 := by
      have h0 : (f x - f y) / (x - y) = 0 := hslope.symm
      exact (div_eq_zero_iff.mp h0).resolve_right hne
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
after the radial rescaling `ℓ = ε Γ(s) r`. -/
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
  Y_horizon_zero_left : Y 0 0 = 0
  Y_horizon_zero_right : Y 0 L = 0
  Y_horizon_pos : ∀ s ∈ Ioo 0 L, 0 < Y 0 s
  Ys_horizon_pos_left : 0 < Ys 0 0
  Y_hasDeriv_r : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L, HasDerivAt (fun u => Y u s) (Yr r s) r
  Y_hasDeriv_s : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L, HasDerivAt (fun t => Y r t) (Ys r s) s
  Y_cont : ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  B_cont : ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  η_cont : ContinuousOn (fun p : ℝ × ℝ => η p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  Yr_cont : ContinuousOn (fun p : ℝ × ℝ => Yr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)
  Ys_cont : ContinuousOn (fun p : ℝ × ℝ => Ys p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 L)

namespace NormalizedCollar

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

lemma P_cont (col : NormalizedCollar) :
    ContinuousOn (fun p : ℝ × ℝ => col.P p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := by
  unfold P
  exact col.Y_cont.add (continuousOn_fst.mul col.Yr_cont)

lemma Q_cont (col : NormalizedCollar) :
    ContinuousOn (fun p : ℝ × ℝ => col.Q p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := by
  unfold Q
  exact (col.Ys_cont.sub (col.η_cont.mul col.P_cont)).div col.B_cont
    (fun p hp => (col.B_pos p.1 hp.1 p.2 hp.2).ne')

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
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => col.Q t s - col.Q 0 s) (C := ε / 2)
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
continuous `s`-derivative `Qs` on `[0, r₀] × [0, L]`. By `orbit_harmonic_flux_identity`, this
is equivalent to `q_orb`-harmonicity of `y(r, s) = r Y(r, s)`. -/
structure Harmonic (col : NormalizedCollar) where
  Qs : ℝ → ℝ → ℝ
  Qs_cont : ContinuousOn (fun p : ℝ × ℝ => Qs p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L)
  Q_hasDeriv_s : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 col.L,
    HasDerivAt (fun t => col.Q r t) (Qs r s) s
  Sform_hasDeriv_r : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 col.L,
    HasDerivAt (fun u => col.Sform u s) (Qs r s) r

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
  have hnhds : Icc 0 col.L ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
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
    exact ((hQ_cont_u t ht).mono (by rw [uIoc_of_le hr.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hint_F : IntervalIntegrable (fun u => col.Q u s) MeasureTheory.volume 0 r :=
    (hQ_cont_u s (Ioo_subset_Icc_self hs)).intervalIntegrable_of_Icc hr.1
  have hmeas_F' : MeasureTheory.AEStronglyMeasurable (fun u => h.Qs u s)
      (MeasureTheory.volume.restrict (uIoc 0 r)) :=
    (hQs_cont_u.mono (by rw [uIoc_of_le hr.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ u ∂MeasureTheory.volume, u ∈ uIoc 0 r → ∀ t ∈ Icc 0 col.L, ‖h.Qs u t‖ ≤ M :=
    Filter.Eventually.of_forall fun u hu t ht => by
      rw [uIoc_of_le hr.1] at hu
      exact hM (u, t) ⟨⟨hu.1.le, hu.2.trans hr.2⟩, ht⟩
  have hdiff : ∀ᵐ u ∂MeasureTheory.volume, u ∈ uIoc 0 r → ∀ t ∈ Icc 0 col.L,
      HasDerivAt (fun x => col.Q u x) (h.Qs u t) t :=
    Filter.Eventually.of_forall fun u hu t ht => by
      rw [uIoc_of_le hr.1] at hu
      exact h.Q_hasDeriv_s u ⟨hu.1.le, hu.2.trans hr.2⟩ t ht
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hnhds hmeas_F hint_F hmeas_F' hbound intervalIntegrable_const hdiff).2
  have hftc : ∫ u in (0 : ℝ)..r, h.Qs u s = col.Sform r s := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [uIcc_of_le hr.1] at hu
        exact h.Sform_hasDeriv_r u ⟨hu.1, hu.2.trans hr.2⟩ s (Ioo_subset_Icc_self hs))
      (hQs_cont_u.intervalIntegrable_of_Icc hr.1)
    simp only [Sform, zero_mul, sub_zero] at h1
    exact h1
  rwa [hftc] at hderiv

/-- Horizon ODE pair `(31)`: `Y₀' = B₀ X₀` and `X₀' = -B₀ Y₀` on `[0, L]`. -/
theorem horizon_semicircle_ode {col : NormalizedCollar} (h : col.Harmonic)
    {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    HasDerivAt (fun t => col.Y 0 t) (col.B 0 s * col.X 0 s) s ∧
    HasDerivAt (fun t => col.X 0 t) (-col.B 0 s * col.Y 0 s) s := by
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
      have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hS_d0).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Ioi (0 : ℝ)) => (show (0 : ℝ) < x from hx).ne'))
      refine hd.congr fun u => ?_
      simp only [zero_add, sub_zero]
      ring
    have hQs0 : h.Qs 0 s = -col.B 0 s * col.Y 0 s := by
      have heq' := tendsto_nhds_unique hslope2 hslope
      simp only [col.η_horizon s hs, zero_mul, zero_sub, P] at heq'
      linarith
    rwa [hQs0] at hQ

/-- **Exact semicircle radius constancy**: `X(0, s)² + Y(0, s)² = c_*²` for all `s ∈ [0, L]`. -/
theorem horizon_semicircle_radius {col : NormalizedCollar} (h : col.Harmonic)
    {s : ℝ} (hs : s ∈ Icc 0 col.L) :
    col.X 0 s ^ 2 + col.Y 0 s ^ 2 = col.cStar ^ 2 := by
  have hzero : ∀ t ∈ Icc 0 col.L, HasDerivAt (fun u => col.X 0 u ^ 2 + col.Y 0 u ^ 2) 0 t := by
    intro t ht
    obtain ⟨hY, hX⟩ := horizon_semicircle_ode h ht
    convert (hX.pow 2).add (hY.pow 2) using 1
    ring
  have hcont : ContinuousOn (fun u => col.X 0 u ^ 2 + col.Y 0 u ^ 2) (Icc 0 col.L) :=
    fun t ht => (hzero t ht).continuousAt.continuousWithinAt
  have hconst := const_on_Icc_of_hasDerivAt_zero hcont
    (fun t ht => hzero t (Ioo_subset_Icc_self ht)) hs ⟨le_rfl, col.L_pos.le⟩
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
    fun t ht => (horizon_semicircle_ode h ht).2.continuousAt.continuousWithinAt
  have hY0_cont : ContinuousOn (fun t => col.Y 0 t) (Icc 0 col.L) :=
    fun t ht => (horizon_semicircle_ode h ht).1.continuousAt.continuousWithinAt
  have hU_zero : ∀ t ∈ Ioo 0 col.L, HasDerivAt U 0 t := by
    intro t ht
    obtain ⟨hY, hX⟩ := horizon_semicircle_ode h (Ioo_subset_Icc_self ht)
    have hθ := hθ_deriv t ht
    have hcos : HasDerivAt (fun u => Real.cos (col.theta0 u)) (-Real.sin (col.theta0 t) * col.B 0 t) t :=
      (Real.hasDerivAt_cos (col.theta0 t)).comp t hθ
    have hsin : HasDerivAt (fun u => Real.sin (col.theta0 u)) (Real.cos (col.theta0 t) * col.B 0 t) t :=
      (Real.hasDerivAt_sin (col.theta0 t)).comp t hθ
    convert (hX.mul hcos).add (hY.mul hsin) using 1
    ring
  have hV_zero : ∀ t ∈ Ioo 0 col.L, HasDerivAt V 0 t := by
    intro t ht
    obtain ⟨hY, hX⟩ := horizon_semicircle_ode h (Ioo_subset_Icc_self ht)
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
    have hc := const_on_Icc_of_hasDerivAt_zero hU_cont hU_zero hs ⟨le_rfl, col.L_pos.le⟩
    rw [hc]
    simp [U, theta0, col.X_horizon_left, col.Y_horizon_zero_left]
  have hV_const : V s = 0 := by
    have hV_cont : ContinuousOn V (Icc 0 col.L) :=
      ((hX0_cont.neg).mul (Real.continuous_sin.comp_continuousOn hθ_cont)).add
        (hY0_cont.mul (Real.continuous_cos.comp_continuousOn hθ_cont))
    have hc := const_on_Icc_of_hasDerivAt_zero hV_cont hV_zero hs ⟨le_rfl, col.L_pos.le⟩
    rw [hc]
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

/-! ## Radial blow-up `(R, t)`, `(P1)` horizon collapse, and `(P2)` Gram limits -/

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

/-- **(P1) Single-point horizon collapse (`h = 0`) and open adjacent axes**:
1. The entire horizon `{r = 0, s ∈ [0, L]}` maps to the single Weyl puncture `(0, 0)`.
2. The right pole `s = 0` maps into `{y = 0, x > 0}` for small `r > 0` (`∂_r x(0, 0) = c_* > 0`).
3. The left pole `s = L` maps into `{y = 0, x < 0}` for small `r > 0` (`∂_r x(0, L) = -c_* < 0`). -/
theorem horizon_collapse_and_axes {col : NormalizedCollar} (h : col.Harmonic) :
    (∀ s ∈ Icc 0 col.L, (col.y 0 s, col.x 0 s) = (0, 0)) ∧
    (∃ ε > 0, ∀ r ∈ Ioo 0 ε, 0 < col.x r 0) ∧
    (∃ ε > 0, ∀ r ∈ Ioo 0 ε, col.x r col.L < 0) := by
  refine ⟨fun s _ => by simp [y, x], ?_, ?_⟩
  · have hd := col.x_hasDerivWithinAt_r_zero ⟨le_rfl, col.L_pos.le⟩
    rw [col.Q_horizon ⟨le_rfl, col.L_pos.le⟩] at hd
    have hc : 0 < col.Ys 0 0 / col.B 0 0 := col.cStar_pos
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have h1 := (hslope.mono_left (nhdsWithin_mono (0 : ℝ) (fun r (hr : r ∈ Ioi (0 : ℝ)) =>
      ⟨(show (0 : ℝ) < r from hr).le, (show (0 : ℝ) < r from hr).ne'⟩))).eventually (Ioi_mem_nhds hc)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨ε, hε, hmem⟩ := h1
    refine ⟨ε, hε, fun r hr => ?_⟩
    have hpos := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2) hr.1
    simp only [slope_def_field, x, zero_mul, sub_zero] at hpos
    exact (div_pos_iff_of_pos_right hr.1).mp hpos
  · have hd := col.x_hasDerivWithinAt_r_zero ⟨col.L_pos.le, le_rfl⟩
    have hQL : col.Q 0 col.L = -col.cStar := by
      rw [← col.X_zero col.L]
      exact (horizon_semicircle_endpoint h).2
    rw [hQL] at hd
    have hc : -col.cStar < 0 := neg_lt_zero.mpr col.cStar_pos
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have h1 := (hslope.mono_left (nhdsWithin_mono (0 : ℝ) (fun r (hr : r ∈ Ioi (0 : ℝ)) =>
      ⟨(show (0 : ℝ) < r from hr).le, (show (0 : ℝ) < r from hr).ne'⟩))).eventually (Iio_mem_nhds hc)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨ε, hε, hmem⟩ := h1
    refine ⟨ε, hε, fun r hr => ?_⟩
    have hneg := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2) hr.1
    simp only [slope_def_field, x, zero_mul, sub_zero] at hneg
    exact (div_neg_iff.mp hneg).resolve_left (fun hc' => not_lt.mpr hr.1.le hc'.2) |>.1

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

/-- **(P2) Finite one-sided Gram limits matching `VacuumExterior.puncture`**:
If a `Weyl` chart `w` agrees along the two adjacent axes `z → 0⁺` and `z → 0⁻` with a smooth
collar Gram matrix `G_col(r, s)` evaluated at `(r_+(z), 0)` / `(r_-(z), L)` with
`r_±(z) → 0` as `z → 0±`, then `w.g (0, z)` has finite one-sided limits as `z → 0±`. -/
theorem puncture_limits_of_collar (w : Weyl)
    (G_left G_right : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (r_left r_right : ℝ → ℝ)
    (hG_left : ContinuousAt G_left 0)
    (hG_right : ContinuousAt G_right 0)
    (hr_left : Tendsto r_left (End.left.germ 0) (𝓝 0))
    (hr_right : Tendsto r_right (End.right.germ 0) (𝓝 0))
    (heq_left : ∀ᶠ z in End.left.germ 0, w.g (0, z) = G_left (r_left z))
    (heq_right : ∀ᶠ z in End.right.germ 0, w.g (0, z) = G_right (r_right z)) :
    ∀ d : End, ∃ G, Tendsto (fun z => w.g (0, z)) (d.germ 0) (𝓝 G) := by
  intro d
  cases d with
  | left =>
    exact ⟨G_left 0, (hG_left.tendsto.comp hr_left).congr' (heq_left.mono fun _ h => h.symm)⟩
  | right =>
    exact ⟨G_right 0, (hG_right.tendsto.comp hr_right).congr' (heq_right.mono fun _ h => h.symm)⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence

module

public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.WeylAsymptotics
public import TruthMines.Results.WeylBlackLens.Statement.Fields
public import TruthMines.Results.WeylBlackLens.Statement.Boundary
public import TruthMines.Results.WeylBlackLens.Statement.Exterior
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Asymptotic and Causal Witness Checks (§13.1–13.4)

This module verifies the explicit five-dimensional black-hole witnesses against the merged
`WeylBlackLens` target interfaces (`Weyl.Asymptotic`, `Weyl.TimeSlices`, and outer standard
axes `End.left.standard = (0, 1)` / `End.right.standard = (1, 0)` via
`outer_rod_standard_of_asymptotic`):

1. **§13.1 Schwarzschild–Tangherlini (`μ > 0`)**: general mass parameter `μ > 0`, doubled
   Weyl coordinates `(y, x) = (√(u(u - μ)) sin 2θ, (u - μ/2) cos 2θ)`, exact determinant
   `det G = -y² / 4`, Smarr-rod identity `κ |H| / (2 π²) = μ = h`, full `Weyl` chart
   `stWeyl μ`, exact logarithmic currents `stWeyl_gram`, `stWeyl_asymptotic`, all five
   fields of `stWeyl_timeSlices`, and outer standard axes.
2. **§13.2 General Myers–Perry (`μ > 0`, arbitrary unequal and oppositely signed spins `a, b`)**:
   unified subextremal (`h > 0`) and regular extremal (`h = 0, ab ≠ 0`) family with
   `(|a| + |b|)² ≤ μ`, exact Sherman–Morrison inverse `mpGramInv`, `det G = -Δ S_θ C_θ`,
   exact lapse `s = Σ Δ / (Σ Δ + μ A B)` and stationary shift `w_stat`, extremal expansion
   `w_stat + Ω = R (a/(u₀+a²)², b/(u₀+b²)²) + O(R²)` and
   `s = R² Σ(u₀, t) / (μ (u₀+a²)(u₀+b²)) + O(R³)` without ever dividing by `a² - b²`,
   full `Weyl` structure `mpWeyl P`, exact logarithmic currents `mpWeyl_gram`,
   `mpWeyl_asymptotic`, all five fields of `mpWeyl_timeSlices`, and outer standard axes.
3. **§13.3 Pomeransky–Sen'kov algebraic checks**: horizon length
   `h = 4 k² √(λ² - 4 ν) / (1 - ν)`, corner slope ratio `P₊ / P₋ = 1 / r_*`, extremal
   angular denominator positivity `(1 + c₁²)(1 + X²) + 4 c₁ X = (X + c₁)² + (1 + c₁ X)² > 0`,
   and constant leading shift coefficient `β`.
4. **§13.4 Global causality of the witnesses**: causal speed bound `|d'| ≤ √(C₁ C₂) d^j`
   and finite-time non-reachability of both simple (`j = 1`) and double (`j = 2`) horizons.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics

noncomputable section

open Set Filter Topology Matrix
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumLens

/-! ## Section 1: Prolate Spheroidal Coordinates `(w, t)` and Sector Limits -/

theorem rad_nonneg (i : ℝ) (p : Plane) : 0 ≤ rad i p := Real.sqrt_nonneg _

theorem rad_sq_eq (i : ℝ) (p : Plane) : rad i p ^ 2 = p.1 ^ 2 + (p.2 - i) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rad_pos_of_pos (i : ℝ) {p : Plane} (hp : 0 < p.1) : 0 < rad i p :=
  Real.sqrt_pos.mpr (by positivity)

theorem abs_sub_lt_rad (i : ℝ) {p : Plane} (hp : 0 < p.1) : |p.2 - i| < rad i p := by
  have hsq : |p.2 - i| ^ 2 < rad i p ^ 2 := by
    rw [sq_abs, rad_sq_eq]; nlinarith
  nlinarith [abs_nonneg (p.2 - i), rad_nonneg i p]

private theorem fin3_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
private theorem fin3_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
private theorem fin3_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

private theorem hasFDerivAt_div_const' {f : Plane → ℝ} {df : Plane →L[ℝ] ℝ} {p : Plane}
    (hf : HasFDerivAt f df p) (c : ℝ) :
    HasFDerivAt (fun q => f q / c) (c⁻¹ • df) p := by
  have h := hf.const_mul c⁻¹
  have hfun : (fun q => f q / c) = fun q => c⁻¹ * f q := by
    ext q; rw [div_eq_mul_inv, mul_comm]
  rw [hfun]
  exact h

private theorem hasFDerivAt_eq_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (heq : ∀ v, f' v = g' v) : HasFDerivAt f g' x := by
  rwa [ContinuousLinearMap.ext heq] at h

private theorem hasFDerivAt_div' {f g : Plane → ℝ} {df dg : Plane →L[ℝ] ℝ} {p : Plane}
    (hf : HasFDerivAt f df p) (hg : HasFDerivAt g dg p) (hgp : g p ≠ 0) :
    HasFDerivAt (fun q => f q / g q) (((g p)⁻¹) • df - (f p / g p ^ 2) • dg) p := by
  have hinv : HasFDerivAt (fun q => (g q)⁻¹) ((-(g p ^ 2)⁻¹) • dg) p :=
    (hasDerivAt_inv hgp).comp_hasFDerivAt p hg
  have hmul := hf.mul hinv
  have hfun : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ := by
    ext q; exact div_eq_mul_inv _ _
  rw [hfun]
  exact hasFDerivAt_eq_fderiv hmul fun v => by simp [smul_eq_mul, div_eq_mul_inv]; ring

private theorem hasFDerivAt_mat_of_entries {g : Plane → Mat} {A B : Mat} {p : Plane}
    (h : ∀ i j : Fin 3, HasFDerivAt (fun q => g q i j)
      (A i j • ContinuousLinearMap.fst ℝ ℝ ℝ + B i j • ContinuousLinearMap.snd ℝ ℝ ℝ) p) :
    HasFDerivAt g (jet A B) p := by
  have hpi : HasFDerivAt (fun q : Plane => fun i : Fin 3 => fun j : Fin 3 => g q i j)
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        A i j • ContinuousLinearMap.fst ℝ ℝ ℝ + B i j • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [hasFDerivAt_pi]; intro i; rw [hasFDerivAt_pi]; intro j; exact h i j
  have hL : (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        A i j • ContinuousLinearMap.fst ℝ ℝ ℝ + B i j • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (jet A B : Plane →L[ℝ] (Fin 3 → Fin 3 → ℝ)) := by
    apply ContinuousLinearMap.ext; intro v; ext i j
    change A i j * v.1 + B i j * v.2 = (v.1 • A + v.2 • B) i j
    simp [smul_eq_mul]; ring
  rw [hL] at hpi
  exact hpi

private theorem tendsto_mat_iff {α : Type*} {l : Filter α} {f : α → Mat} {M : Mat} :
    Tendsto f l (𝓝 M) ↔ ∀ i j : Fin 3, Tendsto (fun a => f a i j) l (𝓝 (M i j)) := by
  change Tendsto (fun a (i j : Fin 3) => f a i j) l (𝓝 (fun i j => M i j)) ↔ _
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem hasFDerivAt_rad (i : ℝ) {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (rad i)
      ((sn i p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (cs i p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hsum_pos : 0 < p.1 ^ 2 + (p.2 - i) ^ 2 := by positivity
  have hf1 : HasFDerivAt (fun q : Plane => q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_eq_fderiv
      ((hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)))
      fun v => by simp [smul_eq_mul]
  have hf2 : HasFDerivAt (fun q : Plane => (q.2 - i) ^ 2)
      ((2 * (p.2 - i)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hs : HasFDerivAt (fun q : Plane => q.2 - i) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub_const i
    have hsq : (fun q : Plane => (q.2 - i) ^ 2) = fun q => (q.2 - i) * (q.2 - i) := by
      ext q; ring
    rw [hsq]
    exact hasFDerivAt_eq_fderiv (hs.mul hs) fun v => by simp [smul_eq_mul]; ring
  have hsum := hf1.add hf2
  have hrt : HasFDerivAt (rad i) _ p :=
    ((hasDerivAt_id (p.1 ^ 2 + (p.2 - i) ^ 2)).sqrt hsum_pos.ne').comp_hasFDerivAt p hsum
  have hr_ne : rad i p ≠ 0 := (rad_pos_of_pos i hp).ne'
  refine hasFDerivAt_eq_fderiv hrt fun v => ?_
  simp [smul_eq_mul, sn, cs, rad]
  field_simp [hr_ne]

/-- Shifted prolate radial coordinate `w = (rad 0 p + rad h p) / 2` for a horizon `[0, h]`. -/
def wCoord (h : ℝ) (p : Plane) : ℝ := (rad 0 p + rad h p) / 2

/-- Prolate angular cosine `t = (2 x - h) / (rad 0 p + rad h p)`, smooth on `0 < p.1` for all `h ≥ 0`. -/
def tCoord (h : ℝ) (p : Plane) : ℝ := (2 * p.2 - h) / (rad 0 p + rad h p)

theorem rad_add_gt_h {h : ℝ} {p : Plane} (hp : 0 < p.1) : h < rad 0 p + rad h p := by
  have h0 : |p.2| < rad 0 p := by simpa using abs_sub_lt_rad 0 hp
  have hh : |p.2 - h| < rad h p := abs_sub_lt_rad h hp
  have htri : h ≤ |p.2| + |p.2 - h| := by
    linarith [le_abs_self p.2, neg_le_abs p.2, le_abs_self (p.2 - h), neg_le_abs (p.2 - h)]
  linarith

theorem wCoord_gt_half_h {h : ℝ} {p : Plane} (hp : 0 < p.1) : h / 2 < wCoord h p := by
  unfold wCoord; linarith [rad_add_gt_h (h := h) hp]

theorem wCoord_pos {h : ℝ} (hh : 0 ≤ h) {p : Plane} (hp : 0 < p.1) : 0 < wCoord h p := by
  linarith [wCoord_gt_half_h (h := h) hp]

theorem tCoord_mem_Ioo {h : ℝ} {p : Plane} (hp : 0 < p.1) : tCoord h p ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : |p.2| < rad 0 p := by simpa using abs_sub_lt_rad 0 hp
  have hh : |p.2 - h| < rad h p := abs_sub_lt_rad h hp
  have hsum_pos : 0 < rad 0 p + rad h p := by linarith [rad_pos_of_pos 0 hp, rad_pos_of_pos h hp]
  have habs : |2 * p.2 - h| < rad 0 p + rad h p := by
    have hsplit : 2 * p.2 - h = p.2 + (p.2 - h) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  rw [mem_Ioo, tCoord, lt_div_iff₀ hsum_pos, div_lt_iff₀ hsum_pos]
  have h1 := abs_lt.mp habs
  constructor <;> linarith

/-- Fundamental algebraic identities linking `(rad 0 p, rad h p, p.1, p.2)` to `(wCoord h p, tCoord h p)`. -/
theorem prolate_identities (h : ℝ) {p : Plane} (hp : 0 < p.1) :
    let w := wCoord h p
    let t := tCoord h p
    let c := h / 2
    rad 0 p = w + c * t ∧
    rad h p = w - c * t ∧
    p.2 = w * t + c ∧
    p.1 ^ 2 = (w ^ 2 - c ^ 2) * (1 - t ^ 2) ∧
    rad 0 p * rad h p = w ^ 2 - c ^ 2 * t ^ 2 := by
  intro w t c
  have hsum_pos : 0 < rad 0 p + rad h p := by linarith [rad_pos_of_pos 0 hp, rad_pos_of_pos h hp]
  have hdiff : rad 0 p - rad h p = h * t := by
    have hprod : (rad 0 p - rad h p) * (rad 0 p + rad h p) = h * (2 * p.2 - h) := by
      have h0 := rad_sq_eq 0 p
      have hh := rad_sq_eq h p
      nlinarith
    dsimp only [t, tCoord]
    rw [← mul_div_assoc, eq_div_iff hsum_pos.ne']
    exact hprod
  have hw : 2 * w = rad 0 p + rad h p := by dsimp only [w, wCoord]; ring
  have hc : 2 * c = h := by dsimp only [c]; ring
  have hdiff' : rad 0 p - rad h p = 2 * c * t := by rw [hc]; exact hdiff
  have hr0 : rad 0 p = w + c * t := by linarith
  have hrh : rad h p = w - c * t := by linarith
  have hx : p.2 = w * t + c := by
    have hwt : 2 * w * t = 2 * p.2 - h := by
      dsimp only [w, wCoord, t, tCoord]
      field_simp [hsum_pos.ne']
    linarith
  have hy2 : p.1 ^ 2 = (w ^ 2 - c ^ 2) * (1 - t ^ 2) := by
    have h0 : rad 0 p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by simpa using rad_sq_eq 0 p
    rw [hr0, hx] at h0
    have halg : (w + c * t) ^ 2 = (w ^ 2 - c ^ 2) * (1 - t ^ 2) + (w * t + c) ^ 2 := by ring
    linarith
  have hprod : rad 0 p * rad h p = w ^ 2 - c ^ 2 * t ^ 2 := by
    rw [hr0, hrh]; ring
  exact ⟨hr0, hrh, hx, hy2, hprod⟩

theorem hasFDerivAt_wCoord (h : ℝ) {p : Plane} (hp : 0 < p.1) :
    let w := wCoord h p
    let t := tCoord h p
    let c := h / 2
    let r0 := rad 0 p
    let rh := rad h p
    HasFDerivAt (wCoord h)
      ((p.1 * w / (r0 * rh)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((w ^ 2 - c ^ 2) * t / (r0 * rh)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  intro w t c r0 rh
  have h0 := hasFDerivAt_rad 0 hp
  have hh := hasFDerivAt_rad h hp
  have hdiv := hasFDerivAt_div_const' (h0.add hh) (2 : ℝ)
  obtain ⟨hr0, hrh, hx, _, _⟩ := prolate_identities h hp
  have hr0_ne : r0 ≠ 0 := (rad_pos_of_pos 0 hp).ne'
  have hrh_ne : rh ≠ 0 := (rad_pos_of_pos h hp).ne'
  refine hasFDerivAt_eq_fderiv hdiv fun v => ?_
  dsimp only [w, t, c, r0, rh] at hr0_ne hrh_ne ⊢
  simp [smul_eq_mul, sn, cs]
  field_simp [hr0_ne, hrh_ne]
  rw [hr0, hrh, hx]
  ring

theorem hasFDerivAt_tCoord (h : ℝ) {p : Plane} (hp : 0 < p.1) :
    let w := wCoord h p
    let t := tCoord h p
    let r0 := rad 0 p
    let rh := rad h p
    HasFDerivAt (tCoord h)
      ((-p.1 * t / (r0 * rh)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (w * (1 - t ^ 2) / (r0 * rh)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  intro w t r0 rh
  have hnum : HasFDerivAt (fun q : Plane => 2 * q.2 - h)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (2 : ℝ)).sub_const h
    simpa [smul_eq_mul] using h1
  have hden : HasFDerivAt (fun q : Plane => rad 0 q + rad h q)
      ((sn 0 p + sn h p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (cs 0 p + cs h p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_eq_fderiv ((hasFDerivAt_rad 0 hp).add (hasFDerivAt_rad h hp))
      fun v => by simp [smul_eq_mul]; ring
  have hsum_pos : 0 < r0 + rh := by linarith [rad_pos_of_pos 0 hp, rad_pos_of_pos h hp]
  have hq := hasFDerivAt_div' hnum hden hsum_pos.ne'
  obtain ⟨hr0, hrh, hx, _, _⟩ := prolate_identities h hp
  have hr0_ne : r0 ≠ 0 := (rad_pos_of_pos 0 hp).ne'
  have hrh_ne : rh ≠ 0 := (rad_pos_of_pos h hp).ne'
  have hw_pos : 0 < w := by
    have : 2 * w = r0 + rh := by linarith
    linarith
  refine hasFDerivAt_eq_fderiv hq fun v => ?_
  dsimp only [w, t, r0, rh] at hr0_ne hrh_ne hw_pos ⊢
  simp [smul_eq_mul, sn, cs]
  have hnum_eq : 2 * p.2 - h = 2 * wCoord h p * tCoord h p := by linarith
  have hden_eq : rad 0 p + rad h p = 2 * wCoord h p := by linarith
  rw [hnum_eq, hden_eq]
  field_simp [hr0_ne, hrh_ne, hw_pos.ne']
  rw [hr0, hrh, hx]
  ring

theorem wCoord_meridian_le {h : ℝ} (hh : 0 ≤ h) {p : Plane} (hp : 0 < p.1)
    (ht : p.2 ∈ Ioo (-1 : ℝ) 1) :
    wCoord h (Weyl.meridian h p) ≤ p.1 + h / 2 := by
  have h1m : 0 ≤ 1 - p.2 ^ 2 := by nlinarith [ht.1, ht.2]
  have hp_h : 0 ≤ h * p.1 := mul_nonneg hh hp.le
  have h2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hr0_sq : rad 0 (Weyl.meridian h p) ^ 2 ≤ (p.1 + h / 2) ^ 2 := by
    rw [rad_sq_eq]
    simp only [Weyl.meridian, sub_zero, mul_pow, Real.sq_sqrt h1m]
    nlinarith [ht.1, ht.2, hp_h, h2]
  have hrh_sq : rad h (Weyl.meridian h p) ^ 2 ≤ (p.1 + h / 2) ^ 2 := by
    rw [rad_sq_eq]
    simp only [Weyl.meridian, mul_pow, Real.sq_sqrt h1m]
    nlinarith [ht.1, ht.2, hp_h, h2]
  have hr0 : rad 0 (Weyl.meridian h p) ≤ p.1 + h / 2 := by
    nlinarith [rad_nonneg 0 (Weyl.meridian h p)]
  have hrh : rad h (Weyl.meridian h p) ≤ p.1 + h / 2 := by
    nlinarith [rad_nonneg h (Weyl.meridian h p)]
  unfold wCoord; linarith

theorem meridian_fst_pos {h : ℝ} {p : Plane} (hp : 0 < p.1) (ht : p.2 ∈ Ioo (-1 : ℝ) 1) :
    0 < (Weyl.meridian h p).1 := by
  simp only [Weyl.meridian]
  exact mul_pos hp (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))

/-! ### Uniform Sector Limits at Infinity -/

theorem sector_fst_div (u v : ℝ) :
    Tendsto (fun q : ℝ × Plane => (location q).1 / q.1) (sector u v) (𝓝 u) := by
  have h1 : Tendsto (fun q : ℝ × Plane => q.2.1) (sector u v) (𝓝 u) :=
    ((continuous_fst.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).comp tendsto_snd
  refine h1.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  simp only [location, mul_div_cancel_left₀ _ hq.ne']

theorem sector_snd_div (u v : ℝ) :
    Tendsto (fun q : ℝ × Plane => (location q).2 / q.1) (sector u v) (𝓝 v) := by
  have h1 : Tendsto (fun q : ℝ × Plane => q.2.2) (sector u v) (𝓝 v) :=
    ((continuous_snd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).comp tendsto_snd
  refine h1.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  simp only [location, mul_div_cancel_left₀ _ hq.ne']

theorem sector_rad_div (i : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    Tendsto (fun q : ℝ × Plane => rad i (location q) / q.1) (sector u v) (𝓝 1) := by
  have hx : Tendsto (fun q : ℝ × Plane => ((location q).2 - i) / q.1) (sector u v) (𝓝 v) := by
    have h := (sector_snd_div u v).sub ((tendsto_const_nhds (x := i)).div_atTop tendsto_fst)
    simpa only [sub_zero, sub_div] using h
  have ht := (((sector_fst_div u v).pow 2).add (hx.pow 2)).sqrt
  rw [huv, Real.sqrt_one] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hq.le]
  rfl

theorem sector_cs (i : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    Tendsto (fun q : ℝ × Plane => cs i (location q)) (sector u v) (𝓝 v) := by
  have hx : Tendsto (fun q : ℝ × Plane => ((location q).2 - i) / q.1) (sector u v) (𝓝 v) := by
    have h := (sector_snd_div u v).sub ((tendsto_const_nhds (x := i)).div_atTop tendsto_fst)
    simpa only [sub_zero, sub_div] using h
  have hdiv := hx.div (sector_rad_div i huv) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  exact div_div_div_cancel_right₀ hq.ne' _ _

theorem sector_sn (i : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    Tendsto (fun q : ℝ × Plane => sn i (location q)) (sector u v) (𝓝 u) := by
  have hdiv := (sector_fst_div u v).div (sector_rad_div i huv) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  exact div_div_div_cancel_right₀ hq.ne' _ _

theorem sector_wCoord_div (h : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    Tendsto (fun q : ℝ × Plane => wCoord h (location q) / q.1) (sector u v) (𝓝 1) := by
  have h1 := ((sector_rad_div 0 huv).add (sector_rad_div h huv)).div_const (2 : ℝ)
  have hlim : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [hlim] at h1
  refine h1.congr' ?_
  filter_upwards with q
  simp only [wCoord]; ring

theorem sector_tCoord (h : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    Tendsto (fun q : ℝ × Plane => tCoord h (location q)) (sector u v) (𝓝 v) := by
  have hnum : Tendsto (fun q : ℝ × Plane => (2 * (location q).2 - h) / q.1) (sector u v) (𝓝 (2 * v)) := by
    have h1 := ((sector_snd_div u v).const_mul (2 : ℝ)).sub
      ((tendsto_const_nhds (x := h)).div_atTop tendsto_fst)
    simpa only [sub_zero, mul_div_assoc, sub_div] using h1
  have hden : Tendsto (fun q : ℝ × Plane => (rad 0 (location q) + rad h (location q)) / q.1)
      (sector u v) (𝓝 2) := by
    have h1 := (sector_rad_div 0 huv).add (sector_rad_div h huv)
    simpa only [add_div, one_add_one_eq_two] using h1
  have hq := hnum.div hden two_ne_zero
  rw [mul_div_cancel_left₀ v two_ne_zero] at hq
  refine hq.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq'
  exact div_div_div_cancel_right₀ hq'.ne' _ _

/-! ## Section 2: §13.1 General 5D Schwarzschild–Tangherlini (`μ > 0`) -/

/-- Killing Gram matrix of 5D Schwarzschild–Tangherlini with mass parameter `μ > 0`. -/
def stGram (μ u θ : ℝ) : Mat :=
  diagonal ![-1 + μ / u, u * Real.sin θ ^ 2, u * Real.cos θ ^ 2]

/-- Doubled Weyl coordinates `(y, x)` for 5D Schwarzschild–Tangherlini (`u = r_BL²`). -/
def stY (μ u θ : ℝ) : ℝ := Real.sqrt (u * (u - μ)) * Real.sin (2 * θ)
def stX (μ u θ : ℝ) : ℝ := (u - μ / 2) * Real.cos (2 * θ)

theorem stGram_det {μ u : ℝ} (hμ : 0 < μ) (hu : μ ≤ u) (θ : ℝ) :
    (stGram μ u θ).det = -(stY μ u θ) ^ 2 / 4 := by
  have hu_pos : 0 < u := lt_of_lt_of_le hμ hu
  have hprod_nn : 0 ≤ u * (u - μ) := mul_nonneg hu_pos.le (sub_nonneg.mpr hu)
  simp only [stGram, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    stY, mul_pow, Real.sq_sqrt hprod_nn, Real.sin_two_mul]
  field_simp [hu_pos.ne']
  ring

/-- Smarr–rod normalization `κ |H| / (2 π²) = μ = h` for 5D Schwarzschild–Tangherlini (§13.1). -/
theorem stSmarr_rod_length {μ : ℝ} (hμ : 0 < μ) :
    (1 / Real.sqrt μ) * (2 * Real.pi ^ 2 * μ ^ ((3 : ℝ) / 2)) / (2 * Real.pi ^ 2) = μ := by
  have hpi : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hpow : μ ^ ((3 : ℝ) / 2) = μ * Real.sqrt μ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hμ.le (by norm_num)]
    norm_num
  rw [hpow]
  field_simp [hpi, hsq]

/-- Shifted Weyl chart `stWeyl μ` for 5D Schwarzschild–Tangherlini of horizon length `h = μ`,
with horizon interval `[0, μ]`. -/
def stWeyl (μ : ℝ) : Weyl where
  g p := diagonal
    ![-(rad 0 p + rad μ p - μ) / (rad 0 p + rad μ p + μ),
      (rad μ p - (p.2 - μ)) / 2,
      (rad 0 p + p.2) / 2]
  U p := diagonal ![cs 0 p - cs μ p, 1 + cs μ p, 1 - cs 0 p]
  V p := diagonal ![sn μ p - sn 0 p, -sn μ p, sn 0 p]
  Uy _ := 0
  Ux _ := 0
  Vy _ := 0
  Vx _ := 0

theorem stWeyl_coord_eq {μ u θ : ℝ} (hμ : 0 < μ) (hu : μ < u) :
    (stWeyl μ).g (stY μ u θ, μ / 2 + stX μ u θ) = stGram μ u θ := by
  have hprod_nn : 0 ≤ u * (u - μ) := by nlinarith
  have hcos_sq : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  have h1 : 0 ≤ (u - μ / 2) + (μ / 2) * Real.cos (2 * θ) := by
    have := Real.neg_one_le_cos (2 * θ); nlinarith
  have h2 : 0 ≤ (u - μ / 2) - (μ / 2) * Real.cos (2 * θ) := by
    have := Real.cos_le_one (2 * θ); nlinarith
  have hr0 : rad 0 (stY μ u θ, μ / 2 + stX μ u θ) = (u - μ / 2) + (μ / 2) * Real.cos (2 * θ) := by
    unfold rad stY stX
    have heq : (Real.sqrt (u * (u - μ)) * Real.sin (2 * θ)) ^ 2 +
        (μ / 2 + (u - μ / 2) * Real.cos (2 * θ) - 0) ^ 2 =
        ((u - μ / 2) + (μ / 2) * Real.cos (2 * θ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod_nn]
      have hs2 : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by linarith
      rw [hs2]; ring
    rw [heq, Real.sqrt_sq h1]
  have hrμ : rad μ (stY μ u θ, μ / 2 + stX μ u θ) = (u - μ / 2) - (μ / 2) * Real.cos (2 * θ) := by
    unfold rad stY stX
    have heq : (Real.sqrt (u * (u - μ)) * Real.sin (2 * θ)) ^ 2 +
        (μ / 2 + (u - μ / 2) * Real.cos (2 * θ) - μ) ^ 2 =
        ((u - μ / 2) - (μ / 2) * Real.cos (2 * θ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod_nn]
      have hs2 : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by linarith
      rw [hs2]; ring
    rw [heq, Real.sqrt_sq h2]
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hsin2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stWeyl, stGram]
  · rw [hr0, hrμ]
    have hu_ne : u ≠ 0 := by linarith
    have hsimp : u - μ / 2 + μ / 2 * Real.cos (2 * θ) + (u - μ / 2 - μ / 2 * Real.cos (2 * θ)) + μ = 2 * u := by ring
    rw [hsimp]; field_simp [hu_ne]; ring
  · rw [hrμ]; dsimp only [stX]; nlinarith
  · rw [hr0]; dsimp only [stX]; nlinarith

theorem stWeyl_det {μ : ℝ} (hμ : 0 < μ) {p : Plane} (hp : 0 < p.1) :
    ((stWeyl μ).g p).det = -p.1 ^ 2 / 4 := by
  obtain ⟨hr0, hrμ, hx, hy2, _⟩ := prolate_identities μ hp
  have hw_pos : 0 < wCoord μ p := wCoord_pos hμ.le hp
  simp only [stWeyl, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hr0, hrμ, hx, hy2]
  have hden_eq : wCoord μ p + μ / 2 * tCoord μ p + (wCoord μ p - μ / 2 * tCoord μ p) + μ =
      2 * wCoord μ p + μ := by ring
  have hden_ne : 2 * wCoord μ p + μ ≠ 0 := by linarith
  rw [hden_eq]
  field_simp [hden_ne]
  ring

theorem stWeyl_gram {μ : ℝ} (hμ : 0 < μ) {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (stWeyl μ).g
      (jet (p.1⁻¹ • ((stWeyl μ).U p * (stWeyl μ).g p))
           (p.1⁻¹ • ((stWeyl μ).V p * (stWeyl μ).g p))) p := by
  have h0 := hasFDerivAt_rad 0 hp
  have hμd := hasFDerivAt_rad μ hp
  have hr0_pos : 0 < rad 0 p := rad_pos_of_pos 0 hp
  have hrμ_pos : 0 < rad μ p := rad_pos_of_pos μ hp
  have hden_pos : 0 < rad 0 p + rad μ p + μ := by linarith
  have hs0 : HasFDerivAt (fun q : Plane => -(rad 0 q + rad μ q - μ) / (rad 0 q + rad μ q + μ))
      (((p.1⁻¹ * ((cs 0 p - cs μ p) * (-(rad 0 p + rad μ p - μ) / (rad 0 p + rad μ p + μ))))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((p.1⁻¹ * ((sn μ p - sn 0 p) * (-(rad 0 p + rad μ p - μ) / (rad 0 p + rad μ p + μ))))) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hnum := ((h0.add hμd).sub_const μ).neg
    have hden := (h0.add hμd).add_const μ
    have hq := hasFDerivAt_div' hnum hden hden_pos.ne'
    obtain ⟨hr0, hrμ, hx, hy2, _⟩ := prolate_identities μ hp
    refine hasFDerivAt_eq_fderiv hq fun v => ?_
    simp [smul_eq_mul, sn, cs]
    field_simp [hp.ne', hr0_pos.ne', hrμ_pos.ne', hden_pos.ne']
    rw [hr0, hrμ, hx]
    ring_nf
    rw [hy2]
    ring
  have hs1 : HasFDerivAt (fun q : Plane => (rad μ q - (q.2 - μ)) / 2)
      (((p.1⁻¹ * ((1 + cs μ p) * ((rad μ p - (p.2 - μ)) / 2)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((p.1⁻¹ * ((-sn μ p) * ((rad μ p - (p.2 - μ)) / 2)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hq := hasFDerivAt_div_const' (hμd.sub ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub_const μ)) (2 : ℝ)
    convert hq using 1
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul, sn, cs]
    have hrμ2 : rad μ p ^ 2 = p.1 ^ 2 + (p.2 - μ) ^ 2 := rad_sq_eq μ p
    field_simp [hp.ne', hrμ_pos.ne']
    linear_combination (v.1) * hrμ2
  have hs2 : HasFDerivAt (fun q : Plane => (rad 0 q + q.2) / 2)
      (((p.1⁻¹ * ((1 - cs 0 p) * ((rad 0 p + p.2) / 2)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((p.1⁻¹ * ((sn 0 p) * ((rad 0 p + p.2) / 2)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hq := hasFDerivAt_div_const' (h0.add (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))) (2 : ℝ)
    convert hq using 1
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul, sn, cs]
    have hr02 : rad 0 p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by simpa using rad_sq_eq 0 p
    field_simp [hp.ne', hr0_pos.ne']
    linear_combination (v.1) * hr02
  apply hasFDerivAt_mat_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [fin3_0, fin3_1, fin3_2, stWeyl,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ite_true, ite_false, mul_zero, zero_smul, add_zero,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  · exact hs0
  · exact hasFDerivAt_const (0 : ℝ) p
  · exact hasFDerivAt_const (0 : ℝ) p
  · exact hasFDerivAt_const (0 : ℝ) p
  · exact hs1
  · exact hasFDerivAt_const (0 : ℝ) p
  · exact hasFDerivAt_const (0 : ℝ) p
  · exact hasFDerivAt_const (0 : ℝ) p
  · exact hs2

theorem stWeyl_asymptotic (μ : ℝ) : (stWeyl μ).Asymptotic := by
  intro u v _ huv
  have hr0 := sector_rad_div 0 huv
  have hrμ := sector_rad_div μ huv
  have hx := sector_snd_div u v
  have hc0 := sector_cs 0 huv
  have hcμ := sector_cs μ huv
  have hs0 := sector_sn 0 huv
  have hsμ := sector_sn μ huv
  have hμR : Tendsto (fun q : ℝ × Plane => μ / q.1) (sector u v) (𝓝 0) :=
    (tendsto_const_nhds (x := μ)).div_atTop tendsto_fst
  refine ⟨?_, ?_, ?_⟩
  · rw [tendsto_mat_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fin3_0, fin3_1, fin3_2, metricScale, stWeyl, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ite_true, ite_false, and_self, and_false, false_and, not_true_eq_false, not_false_eq_true, ne_eq,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    · have hnum : Tendsto (fun q : ℝ × Plane => -((rad 0 (location q) / q.1 + rad μ (location q) / q.1) - μ / q.1))
          (sector u v) (𝓝 (-2)) := by
        have h := ((hr0.add hrμ).sub hμR).neg
        have hv : -((1 + 1 : ℝ) - 0) = -2 := by norm_num
        rw [hv] at h; exact h
      have hden : Tendsto (fun q : ℝ × Plane => (rad 0 (location q) / q.1 + rad μ (location q) / q.1) + μ / q.1)
          (sector u v) (𝓝 2) := by
        have h := (hr0.add hrμ).add hμR
        norm_num at h; exact h
      have hq := hnum.div hden two_ne_zero
      norm_num at hq
      refine hq.congr' ?_
      filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
        hden.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))] with q hq' hdp
      have hden_ne : rad 0 (location q) + rad μ (location q) + μ ≠ 0 := by
        have h1 : 0 < (rad 0 (location q) + rad μ (location q) + μ) / q.1 := by
          have : rad 0 (location q) / q.1 + rad μ (location q) / q.1 + μ / q.1 =
              (rad 0 (location q) + rad μ (location q) + μ) / q.1 := by ring
          linarith
        exact (div_pos_iff_of_pos_right hq').mp h1 |>.ne'
      dsimp only [Pi.div_apply]
      field_simp [hq'.ne', hden_ne]; ring
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · have h1 : Tendsto (fun q : ℝ × Plane => (rad μ (location q) / q.1 - (location q).2 / q.1 + μ / q.1) / 2)
          (sector u v) (𝓝 ((1 - v) / 2)) := by
        have h := (((hrμ.sub hx).add hμR).div_const (2 : ℝ))
        simpa only [add_zero] using h
      refine h1.congr' ?_
      filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq'
      field_simp [hq'.ne']; ring
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · have h1 : Tendsto (fun q : ℝ × Plane => (rad 0 (location q) / q.1 + (location q).2 / q.1) / 2)
          (sector u v) (𝓝 ((1 + v) / 2)) := (hr0.add hx).div_const (2 : ℝ)
      refine h1.congr' ?_
      filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with q hq'
      field_simp [hq'.ne']
  · rw [tendsto_mat_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fin3_0, fin3_1, fin3_2, currentScale, stWeyl, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ite_true, ite_false, and_self, and_false, false_and, not_true_eq_false, ne_eq,
        mul_zero,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    · simpa only [sub_self] using hc0.sub hcμ
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds.add hcμ
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds.sub hc0
  · rw [tendsto_mat_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fin3_0, fin3_1, fin3_2, currentScale, stWeyl, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ite_true, ite_false, and_self, and_false, false_and, not_true_eq_false, ne_eq,
        mul_zero,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    · simpa only [sub_self] using hsμ.sub hs0
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hsμ.neg
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hs0

theorem stWeyl_inverseGram_00 {μ : ℝ} (hμ : 0 < μ) {p : Plane} (hp : 0 < p.1) :
    (stWeyl μ).inverseGram p 0 0 = -((rad 0 p + rad μ p + μ) / (rad 0 p + rad μ p - μ)) := by
  have hgt : μ < rad 0 p + rad μ p := rad_add_gt_h (h := μ) hp
  have h1 : 0 < rad μ p - (p.2 - μ) := by
    have := abs_sub_lt_rad μ hp
    linarith [le_abs_self (p.2 - μ)]
  have h2 : 0 < rad 0 p + p.2 := by
    have := abs_sub_lt_rad 0 hp
    simp only [sub_zero] at this
    linarith [neg_le_abs p.2]
  let invM : Mat := diagonal
    ![-((rad 0 p + rad μ p + μ) / (rad 0 p + rad μ p - μ)),
      2 / (rad μ p - (p.2 - μ)),
      2 / (rad 0 p + p.2)]
  have hmul : (stWeyl μ).g p * invM = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stWeyl, invM]
    · have ha : rad 0 p + rad μ p - μ ≠ 0 := by linarith
      have hb : rad 0 p + rad μ p + μ ≠ 0 := by linarith
      field_simp [ha, hb]; ring
    · field_simp [h1.ne']
    · field_simp [h2.ne']
  have hdet_ne : ((stWeyl μ).g p).det ≠ 0 := by
    rw [stWeyl_det hμ hp]
    have hp2 : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne'
    intro h; apply hp2; linarith
  have hinv : ((stWeyl μ).g p)⁻¹ = invM := by
    calc ((stWeyl μ).g p)⁻¹ = ((stWeyl μ).g p)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = ((stWeyl μ).g p)⁻¹ * ((stWeyl μ).g p * invM) := by rw [hmul]
      _ = (((stWeyl μ).g p)⁻¹ * (stWeyl μ).g p) * invM := by rw [← Matrix.mul_assoc]
      _ = invM := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mul]
  show ((stWeyl μ).g p)⁻¹ 0 0 = _
  rw [hinv]; simp [invM]

theorem stWeyl_lapseSq {μ : ℝ} (hμ : 0 < μ) {p : Plane} (hp : 0 < p.1) :
    (stWeyl μ).lapseSq p = (rad 0 p + rad μ p - μ) / (rad 0 p + rad μ p + μ) := by
  unfold Weyl.lapseSq
  rw [stWeyl_inverseGram_00 hμ hp]
  rw [inv_neg, neg_neg, inv_div]

theorem stWeyl_timeSlices {μ : ℝ} (hμ : 0 < μ) : (stWeyl μ).TimeSlices μ where
  temporal p hp := by
    rw [stWeyl_inverseGram_00 hμ hp]
    have hgt := rad_add_gt_h (h := μ) hp
    have hnum : 0 < rad 0 p + rad μ p + μ := by linarith
    have hden : 0 < rad 0 p + rad μ p - μ := by linarith
    linarith [div_pos hnum hden]
  spatial p hp v hv0 := by
    have h1 : 0 ≤ (rad μ p - (p.2 - μ)) / 2 := by
      have := abs_sub_lt_rad μ hp; linarith [le_abs_self (p.2 - μ)]
    have h2 : 0 ≤ (rad 0 p + p.2) / 2 := by
      have := abs_sub_lt_rad 0 hp; simp only [sub_zero] at this; linarith [neg_le_abs p.2]
    simp only [stWeyl, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hv0, mul_zero, zero_add]
    have ha : 0 ≤ v 1 * ((rad μ p - (p.2 - μ)) / 2 * v 1) := by nlinarith [sq_nonneg (v 1)]
    have hb : 0 ≤ v 2 * ((rad 0 p + p.2) / 2 * v 2) := by nlinarith [sq_nonneg (v 2)]
    linarith
  bounded _ _ := ⟨1, fun p hp ht _ => by
    have hmp := meridian_fst_pos (h := μ) hp ht
    rw [stWeyl_lapseSq hμ hmp, div_le_one (by linarith [rad_add_gt_h (h := μ) hmp])]
    linarith⟩
  horizon := ⟨μ / 2, by positivity, fun p hp ht hR => by
    have hmp := meridian_fst_pos (h := μ) hp ht
    have hgt := rad_add_gt_h (h := μ) hmp
    have hw := wCoord_meridian_le hμ.le hp ht
    unfold wCoord at hw
    rw [stWeyl_lapseSq hμ hmp, div_le_iff₀ (by linarith)]
    linarith⟩
  far ε hε := ⟨0, fun p hp ht _ => by
    have hmp := meridian_fst_pos (h := μ) hp ht
    have hle : (stWeyl μ).lapseSq (Weyl.meridian μ p) ≤ 1 := by
      rw [stWeyl_lapseSq hμ hmp, div_le_one (by linarith [rad_add_gt_h (h := μ) hmp])]
      linarith
    linarith⟩

/-- Outer standard axes `(0, 1)` on the left and `(1, 0)` on the right for 5D
Schwarzschild–Tangherlini of any mass `μ > 0`. -/
theorem stWeyl_outer_standard (μ : ℝ) (d : End) {x₀ : ℝ} {u : ℤ × ℤ}
    (hprim : Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2))
    (hker : ∀ x : ℝ, (d = .left → x < x₀) → (d = .right → x₀ < x) →
      (stWeyl μ).g (0, x) *ᵥ rotation u = 0) :
    u = d.standard :=
  outer_rod_standard_of_asymptotic (stWeyl_asymptotic μ) d u hprim
    ⟨|x₀|, fun R hR => hker (d.sign * R)
      (fun hd => by subst hd; simp only [End.sign]; linarith [neg_le_abs x₀])
      (fun hd => by subst hd; simp only [End.sign]; linarith [le_abs_self x₀])⟩

/-! ## Section 3: §13.2 General 5D Myers–Perry (Subextremal & Extremal, Unequal/Opposite Spins) -/

/-- Physical parameters for a regular 5D Myers–Perry black hole (`μ > 0`, `(|a| + |b|)² ≤ μ`,
regular positive-area horizon `0 < h ∨ a * b ≠ 0`). Covers both subextremal (`h > 0`) and
extremal (`h = 0, |ab| > 0`) cases, including unequal (`|a| ≠ |b|`) and oppositely signed
(`a * b < 0`) spins without any division by `a² - b²`. -/
structure MPParams where
  μ : ℝ
  a : ℝ
  b : ℝ
  hμ : 0 < μ
  hbound : (|a| + |b|) ^ 2 ≤ μ
  hreg : (|a| + |b|) ^ 2 < μ ∨ a * b ≠ 0

namespace MPParams

def h (P : MPParams) : ℝ :=
  Real.sqrt ((P.μ - P.a ^ 2 - P.b ^ 2) ^ 2 - 4 * P.a ^ 2 * P.b ^ 2)

def mid (P : MPParams) : ℝ := (P.μ - P.a ^ 2 - P.b ^ 2) / 2
def uPlus (P : MPParams) : ℝ := P.mid + P.h / 2
def uMinus (P : MPParams) : ℝ := P.mid - P.h / 2

theorem disc_nonneg (P : MPParams) :
    0 ≤ (P.μ - P.a ^ 2 - P.b ^ 2) ^ 2 - 4 * P.a ^ 2 * P.b ^ 2 := by
  have ha2 : |P.a| ^ 2 = P.a ^ 2 := sq_abs P.a
  have hb2 : |P.b| ^ 2 = P.b ^ 2 := sq_abs P.b
  have h1 : 2 * |P.a| * |P.b| ≤ P.μ - P.a ^ 2 - P.b ^ 2 := by nlinarith [P.hbound]
  have h2 : (2 * |P.a| * |P.b|) ^ 2 = 4 * P.a ^ 2 * P.b ^ 2 := by nlinarith
  nlinarith [mul_nonneg (abs_nonneg P.a) (abs_nonneg P.b)]

theorem h_nonneg (P : MPParams) : 0 ≤ P.h := Real.sqrt_nonneg _

theorem h_sq (P : MPParams) :
    P.h ^ 2 = (P.μ - P.a ^ 2 - P.b ^ 2) ^ 2 - 4 * P.a ^ 2 * P.b ^ 2 :=
  Real.sq_sqrt P.disc_nonneg

theorem mid_ge_abs_ab (P : MPParams) : |P.a * P.b| ≤ P.mid := by
  have ha2 : |P.a| ^ 2 = P.a ^ 2 := sq_abs P.a
  have hb2 : |P.b| ^ 2 = P.b ^ 2 := sq_abs P.b
  rw [mid, abs_mul]
  nlinarith [P.hbound]

theorem uPlus_pos (P : MPParams) : 0 < P.uPlus := by
  rcases P.hreg with hsub | hab
  · have hdisc : 0 < (P.μ - P.a ^ 2 - P.b ^ 2) ^ 2 - 4 * P.a ^ 2 * P.b ^ 2 := by
      have ha2 : |P.a| ^ 2 = P.a ^ 2 := sq_abs P.a
      have hb2 : |P.b| ^ 2 = P.b ^ 2 := sq_abs P.b
      have h1 : 2 * |P.a| * |P.b| < P.μ - P.a ^ 2 - P.b ^ 2 := by nlinarith
      have h2 : (2 * |P.a| * |P.b|) ^ 2 = 4 * P.a ^ 2 * P.b ^ 2 := by nlinarith
      nlinarith [mul_nonneg (abs_nonneg P.a) (abs_nonneg P.b)]
    have hh : 0 < P.h := Real.sqrt_pos.mpr hdisc
    have hm : 0 ≤ P.mid := le_trans (abs_nonneg _) P.mid_ge_abs_ab
    unfold uPlus; linarith
  · have hab_pos : 0 < |P.a * P.b| := abs_pos.mpr hab
    unfold uPlus; linarith [P.mid_ge_abs_ab, P.h_nonneg]

theorem uMinus_nonneg (P : MPParams) : 0 ≤ P.uMinus := by
  have hsq : (P.h / 2) ^ 2 ≤ P.mid ^ 2 := by
    rw [div_pow, P.h_sq, mid]
    nlinarith [sq_nonneg (P.a * P.b)]
  have hm : 0 ≤ P.mid := le_trans (abs_nonneg _) P.mid_ge_abs_ab
  unfold uMinus; nlinarith [P.h_nonneg]

end MPParams

def mpA (a u : ℝ) : ℝ := u + a ^ 2
def mpB (b u : ℝ) : ℝ := u + b ^ 2
def mpS (t : ℝ) : ℝ := (1 - t) / 2
def mpC (t : ℝ) : ℝ := (1 + t) / 2
def mpSigma (a b u t : ℝ) : ℝ := u + a ^ 2 * mpC t + b ^ 2 * mpS t
def mpDelta (μ a b u : ℝ) : ℝ := mpA a u * mpB b u - μ * u

theorem MPParams.delta_eq_prolate (P : MPParams) (u : ℝ) :
    mpDelta P.μ P.a P.b u = (u - P.mid) ^ 2 - (P.h / 2) ^ 2 := by
  have hsq := P.h_sq
  unfold mpDelta mpA mpB MPParams.mid
  linarith

theorem MPParams.delta_eq_roots (P : MPParams) (u : ℝ) :
    mpDelta P.μ P.a P.b u = (u - P.uPlus) * (u - P.uMinus) := by
  rw [P.delta_eq_prolate]; unfold MPParams.uPlus MPParams.uMinus; ring

/-- Killing Gram matrix of general 5D Myers–Perry in `(u, t = cos 2θ)` coordinates (§13.2). -/
def mpGram (μ a b u t : ℝ) : Mat :=
  let A := mpA a u
  let B := mpB b u
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma a b u t
  !![-1 + μ / Sig, -(μ * a * S / Sig), -(μ * b * C / Sig);
     -(μ * a * S / Sig), A * S + μ * a ^ 2 * S ^ 2 / Sig, μ * a * b * S * C / Sig;
     -(μ * b * C / Sig), μ * a * b * S * C / Sig, B * C + μ * b ^ 2 * C ^ 2 / Sig]

/-- Explicit Sherman–Morrison inverse of `mpGram μ a b u t`. -/
def mpGramInv (μ a b u t : ℝ) : Mat :=
  let A := mpA a u
  let B := mpB b u
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma a b u t
  let Δ := mpDelta μ a b u
  let c := μ * A * B / (Sig * Δ)
  !![-1 - c, -(c * (a / A)), -(c * (b / B));
     -(c * (a / A)), (A * S)⁻¹ - c * (a / A) ^ 2, -(c * (a / A) * (b / B));
     -(c * (b / B)), -(c * (a / A) * (b / B)), (B * C)⁻¹ - c * (b / B) ^ 2]

/-- Myers–Perry squared lapse `s = Sig Δ / (Sig Δ + μ A B)` (§13.2). -/
def mpLapse (μ a b u t : ℝ) : ℝ :=
  mpSigma a b u t * mpDelta μ a b u /
    (mpSigma a b u t * mpDelta μ a b u + μ * mpA a u * mpB b u)

/-- Myers–Perry stationary angular shift `w_stat` (§13.2). -/
def mpWStat (μ a b u t : ℝ) : ℝ × ℝ :=
  let coeff := -(μ * mpA a u * mpB b u /
    (mpSigma a b u t * mpDelta μ a b u + μ * mpA a u * mpB b u))
  (coeff * (a / mpA a u), coeff * (b / mpB b u))

theorem mpGram_symm (μ a b u t : ℝ) : (mpGram μ a b u t)ᵀ = mpGram μ a b u t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mpGram]

/-- Exact determinant identity `det G = -Δ S_θ C_θ` for general Myers–Perry (§13.2). -/
theorem mpGram_det {μ a b u t : ℝ} (hSig : mpSigma a b u t ≠ 0) :
    (mpGram μ a b u t).det = -mpDelta μ a b u * mpS t * mpC t := by
  rw [Matrix.det_fin_three]
  simp only [mpGram, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
    Matrix.head_fin_const]
  have hSig_def : mpSigma a b u t = u + a ^ 2 * mpC t + b ^ 2 * mpS t := rfl
  have hΔ_def : mpDelta μ a b u = (u + a ^ 2) * (u + b ^ 2) - μ * u := rfl
  field_simp [hSig]
  rw [hSig_def, hΔ_def]
  unfold mpA mpB mpS mpC
  ring

/-- Exact matrix inverse identity `mpGram * mpGramInv = 1` via Sherman–Morrison. -/
theorem mpGram_mul_inv {μ a b u t : ℝ}
    (hA : mpA a u ≠ 0) (hB : mpB b u ≠ 0) (hS : mpS t ≠ 0) (hC : mpC t ≠ 0)
    (hSig : mpSigma a b u t ≠ 0) (hΔ : mpDelta μ a b u ≠ 0) :
    mpGram μ a b u t * mpGramInv μ a b u t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fin3_0, fin3_1, fin3_2, Matrix.mul_apply, Fin.sum_univ_three, mpGram, mpGramInv, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const, ite_true, ite_false,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;>
    (field_simp [hA, hB, hS, hC, hSig, hΔ]; simp only [mpSigma, mpDelta, mpA, mpB, mpS, mpC]; ring)

theorem mpGram_inv_eq {μ a b u t : ℝ}
    (hA : mpA a u ≠ 0) (hB : mpB b u ≠ 0) (hS : mpS t ≠ 0) (hC : mpC t ≠ 0)
    (hSig : mpSigma a b u t ≠ 0) (hΔ : mpDelta μ a b u ≠ 0) :
    (mpGram μ a b u t)⁻¹ = mpGramInv μ a b u t := by
  have hdet : (mpGram μ a b u t).det ≠ 0 := by
    rw [mpGram_det hSig]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΔ) hS) hC
  have hmul := mpGram_mul_inv (μ := μ) (a := a) (b := b) (u := u) (t := t) hA hB hS hC hSig hΔ
  calc (mpGram μ a b u t)⁻¹ = (mpGram μ a b u t)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (mpGram μ a b u t)⁻¹ * (mpGram μ a b u t * mpGramInv μ a b u t) := by rw [hmul]
    _ = ((mpGram μ a b u t)⁻¹ * mpGram μ a b u t) * mpGramInv μ a b u t := by rw [← Matrix.mul_assoc]
    _ = mpGramInv μ a b u t := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

/-- Exact lapse and stationary shift relations from `G⁻¹` (§13.2). -/
theorem mpGram_inv_lapse_and_shift {μ a b u t : ℝ}
    (hA : mpA a u ≠ 0) (hB : mpB b u ≠ 0) (hS : mpS t ≠ 0) (hC : mpC t ≠ 0)
    (hSig : mpSigma a b u t ≠ 0) (hΔ : mpDelta μ a b u ≠ 0)
    (hden : mpSigma a b u t * mpDelta μ a b u + μ * mpA a u * mpB b u ≠ 0) :
    (mpGram μ a b u t)⁻¹ 0 0 = -(mpLapse μ a b u t)⁻¹ ∧
    (mpGram μ a b u t)⁻¹ 0 1 / (-(mpGram μ a b u t)⁻¹ 0 0) = (mpWStat μ a b u t).1 ∧
    (mpGram μ a b u t)⁻¹ 0 2 / (-(mpGram μ a b u t)⁻¹ 0 0) = (mpWStat μ a b u t).2 := by
  rw [mpGram_inv_eq hA hB hS hC hSig hΔ]
  have h00 : -(mpGramInv μ a b u t 0 0) =
      (mpSigma a b u t * mpDelta μ a b u + μ * mpA a u * mpB b u) /
        (mpSigma a b u t * mpDelta μ a b u) := by
    simp only [mpGramInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    field_simp [hSig, hΔ]; ring
  refine ⟨?_, ?_, ?_⟩
  · have : mpGramInv μ a b u t 0 0 = -(mpLapse μ a b u t)⁻¹ := by
      unfold mpLapse
      have h1 := congrArg Neg.neg h00
      simp only [neg_neg] at h1
      rw [h1]; field_simp [hSig, hΔ, hden]
    exact this
  · rw [h00]
    simp only [mpGramInv, mpWStat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hA, hB, hSig, hΔ, hden]
  · rw [h00]
    simp only [mpGramInv, mpWStat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hA, hB, hSig, hΔ, hden]

/-- Nonnegativity of the angular block of `mpGram` on the exterior (`μ > 0, A, B, S, C, Sig > 0`). -/
theorem mpGram_spatial_nonneg {μ a b u t : ℝ}
    (hμ : 0 ≤ μ) (hA : 0 ≤ mpA a u) (hB : 0 ≤ mpB b u) (hS : 0 ≤ mpS t) (hC : 0 ≤ mpC t)
    (hSig : 0 < mpSigma a b u t) (v : Vec) (hv0 : v 0 = 0) :
    0 ≤ v ⬝ᵥ mpGram μ a b u t *ᵥ v := by
  have heq : v ⬝ᵥ mpGram μ a b u t *ᵥ v =
      mpA a u * mpS t * v 1 ^ 2 + mpB b u * mpC t * v 2 ^ 2 +
      μ / mpSigma a b u t * (a * mpS t * v 1 + b * mpC t * v 2) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, mpGram, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
      hv0, zero_mul, mul_zero, zero_add]
    field_simp [hSig.ne']
    ring
  rw [heq]
  positivity

/-! ### Extremal Myers–Perry Expansion (§13.2, arbitrary unequal & oppositely signed spins) -/

private lemma mp_extremal_shift_bound {μ c A₀ B₀ Smax S R : ℝ}
    (hμ : 0 < μ) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hSmax : 0 < Smax)
    (hR0 : 0 < R) (hS_pos : 0 < S) (hS_le : S ≤ Smax) :
    let D := S * R ^ 2 + μ * (A₀ + R) * (B₀ + R)
    |-(μ * (A₀ + R) * (B₀ + R) / D) * (c / (A₀ + R)) + c / A₀ - R * (c / A₀ ^ 2)| ≤
      (|c| / A₀ ^ 3 + Smax * |c| / (μ * A₀ ^ 2 * B₀)) * R ^ 2 := by
  intro D
  have hD_ge : μ * A₀ * B₀ ≤ D := by
    dsimp only [D]
    have h1 : 0 ≤ S * R ^ 2 := by positivity
    have h2 : A₀ * B₀ ≤ (A₀ + R) * (B₀ + R) := by nlinarith
    have h3 : μ * (A₀ * B₀) ≤ μ * ((A₀ + R) * (B₀ + R)) := mul_le_mul_of_nonneg_left h2 hμ.le
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hident : -(μ * (A₀ + R) * (B₀ + R) / D) * (c / (A₀ + R)) + c / A₀ - R * (c / A₀ ^ 2) =
      R ^ 2 * (-(c / (A₀ ^ 2 * (A₀ + R))) + S * c / (D * (A₀ + R))) := by
    field_simp [hA₀.ne', hD_pos.ne', (show A₀ + R ≠ 0 by linarith)]
    dsimp only [D]; ring
  rw [hident, abs_mul, abs_of_nonneg (sq_nonneg R)]
  have htri := abs_add_le (-(c / (A₀ ^ 2 * (A₀ + R)))) (S * c / (D * (A₀ + R)))
  have hA_pos1 : 0 < A₀ ^ 2 * (A₀ + R) := by positivity
  have hA_pos2 : 0 < D * (A₀ + R) := by positivity
  have ht1 : |-(c / (A₀ ^ 2 * (A₀ + R)))| ≤ |c| / A₀ ^ 3 := by
    rw [abs_neg, abs_div, abs_of_pos hA_pos1]
    have hden1 : A₀ ^ 3 ≤ A₀ ^ 2 * (A₀ + R) := by
      have := mul_le_mul_of_nonneg_left (show A₀ ≤ A₀ + R by linarith) (sq_nonneg A₀)
      linarith
    exact div_le_div_of_nonneg_left (abs_nonneg c) (by positivity) hden1
  have ht2 : |S * c / (D * (A₀ + R))| ≤ Smax * |c| / (μ * A₀ ^ 2 * B₀) := by
    rw [abs_div, abs_mul, abs_of_pos hS_pos, abs_of_pos hA_pos2]
    have hnum : S * |c| ≤ Smax * |c| := mul_le_mul_of_nonneg_right hS_le (abs_nonneg c)
    have hden : μ * A₀ ^ 2 * B₀ ≤ D * (A₀ + R) := by
      have := mul_le_mul hD_ge (show A₀ ≤ A₀ + R by linarith) hA₀.le hD_pos.le
      linarith
    exact div_le_div₀ (mul_nonneg hSmax.le (abs_nonneg c)) hnum (by positivity) hden
  have hsum : |-(c / (A₀ ^ 2 * (A₀ + R))) + S * c / (D * (A₀ + R))| ≤
      |c| / A₀ ^ 3 + Smax * |c| / (μ * A₀ ^ 2 * B₀) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg R)
  linarith

private lemma mp_extremal_lapse_bound {μ A₀ B₀ Smax S₀ R : ℝ}
    (hμ : 0 < μ) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hSmax : 0 < Smax)
    (hR0 : 0 < R) (hR1 : R < 1) (hS0_pos : 0 < S₀) (hS_le : S₀ + R ≤ Smax) :
    let S := S₀ + R
    let D := S * R ^ 2 + μ * (A₀ + R) * (B₀ + R)
    |S * R ^ 2 / D - R ^ 2 * S₀ / (μ * A₀ * B₀)| ≤
      ((A₀ + B₀ + 1) * Smax / (μ * A₀ ^ 2 * B₀ ^ 2) +
        1 / (μ * A₀ * B₀) + Smax ^ 2 / (μ ^ 2 * A₀ ^ 2 * B₀ ^ 2)) * R ^ 3 := by
  intro S D
  have hS_pos : 0 < S := by dsimp only [S]; linarith
  have hS0_le : S₀ ≤ Smax := by linarith
  have hD_ge : μ * A₀ * B₀ ≤ D := by
    dsimp only [D]
    have h1 : 0 ≤ S * R ^ 2 := by positivity
    have h2 : A₀ * B₀ ≤ (A₀ + R) * (B₀ + R) := by nlinarith
    have h3 : μ * (A₀ * B₀) ≤ μ * ((A₀ + R) * (B₀ + R)) := mul_le_mul_of_nonneg_left h2 hμ.le
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hμAB_pos : 0 < μ * A₀ * B₀ := by positivity
  have hident : S * R ^ 2 / D - R ^ 2 * S₀ / (μ * A₀ * B₀) =
      R ^ 3 * (1 / D - S₀ * (A₀ + B₀ + R) / (A₀ * B₀ * D) -
        R * (S * S₀) / (μ * A₀ * B₀ * D)) := by
    field_simp [hD_pos.ne', hμAB_pos.ne', hA₀.ne', hB₀.ne']
    dsimp only [D, S]; ring
  rw [hident, abs_mul, abs_of_nonneg (pow_nonneg hR0.le 3)]
  have ht1 : |1 / D| ≤ 1 / (μ * A₀ * B₀) := by
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hμAB_pos hD_ge
  have ht2 : |S₀ * (A₀ + B₀ + R) / (A₀ * B₀ * D)| ≤
      (A₀ + B₀ + 1) * Smax / (μ * A₀ ^ 2 * B₀ ^ 2) := by
    rw [abs_of_pos (by positivity)]
    have hnum : S₀ * (A₀ + B₀ + R) ≤ (A₀ + B₀ + 1) * Smax := by
      have := mul_le_mul hS0_le (show A₀ + B₀ + R ≤ A₀ + B₀ + 1 by linarith) (by positivity) hSmax.le
      linarith
    have hden : μ * A₀ ^ 2 * B₀ ^ 2 ≤ A₀ * B₀ * D := by
      have := mul_le_mul_of_nonneg_left hD_ge (by positivity : 0 ≤ A₀ * B₀)
      linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have ht3 : |R * (S * S₀) / (μ * A₀ * B₀ * D)| ≤
      Smax ^ 2 / (μ ^ 2 * A₀ ^ 2 * B₀ ^ 2) := by
    rw [abs_of_pos (by positivity)]
    have hnum : R * (S * S₀) ≤ Smax ^ 2 := by
      have hmul : S * S₀ ≤ Smax ^ 2 := by
        have := mul_le_mul hS_le hS0_le hS0_pos.le hSmax.le
        linarith [sq Smax]
      have := mul_le_mul hR1.le hmul (mul_nonneg hS_pos.le hS0_pos.le) zero_le_one
      linarith
    have hden : μ ^ 2 * A₀ ^ 2 * B₀ ^ 2 ≤ μ * A₀ * B₀ * D := by
      have := mul_le_mul_of_nonneg_left hD_ge hμAB_pos.le
      linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have h12 := abs_sub (1 / D) (S₀ * (A₀ + B₀ + R) / (A₀ * B₀ * D))
  have h123 := abs_sub (1 / D - S₀ * (A₀ + B₀ + R) / (A₀ * B₀ * D)) (R * (S * S₀) / (μ * A₀ * B₀ * D))
  have htri : |1 / D - S₀ * (A₀ + B₀ + R) / (A₀ * B₀ * D) - R * (S * S₀) / (μ * A₀ * B₀ * D)| ≤
      (A₀ + B₀ + 1) * Smax / (μ * A₀ ^ 2 * B₀ ^ 2) +
        1 / (μ * A₀ * B₀) + Smax ^ 2 / (μ ^ 2 * A₀ ^ 2 * B₀ ^ 2) := by linarith
  have hmul3 := mul_le_mul_of_nonneg_left htri (pow_nonneg hR0.le 3)
  linarith

/-- Exact extremal Myers–Perry horizon identities (`(|a| + |b|)² = μ`, `ab ≠ 0`):
`h = 0`, `u₊ = u₋ = |ab| > 0`, `Δ(u₀ + R) = R²`, constant leading shift vector
`w_stat + Ω = R (a/(u₀+a²)², b/(u₀+b²)²) + O(R²)`, and
`s = R² Sig(u₀, t) / (μ (u₀+a²)(u₀+b²)) + O(R³)`, uniformly in `t ∈ [-1, 1]`,
covering `0 < |a| ≠ |b|`, `|a| = |b|`, and `a * b < 0` with no division by `a² - b²`. -/
theorem mp_extremal_expansion {P : MPParams} (hext : (|P.a| + |P.b|) ^ 2 = P.μ) :
    let u₀ := |P.a * P.b|
    P.h = 0 ∧ P.uPlus = u₀ ∧ P.uMinus = u₀ ∧ 0 < u₀ ∧
    (∀ R : ℝ, mpDelta P.μ P.a P.b (u₀ + R) = R ^ 2) ∧
    (∃ C > 0, ∀ R ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      |(mpWStat P.μ P.a P.b (u₀ + R) t).1 + P.a / (u₀ + P.a ^ 2) -
          R * (P.a / (u₀ + P.a ^ 2) ^ 2)| ≤ C * R ^ 2 ∧
      |(mpWStat P.μ P.a P.b (u₀ + R) t).2 + P.b / (u₀ + P.b ^ 2) -
          R * (P.b / (u₀ + P.b ^ 2) ^ 2)| ≤ C * R ^ 2 ∧
      |mpLapse P.μ P.a P.b (u₀ + R) t -
          R ^ 2 * mpSigma P.a P.b u₀ t / (P.μ * (u₀ + P.a ^ 2) * (u₀ + P.b ^ 2))| ≤
          C * R ^ 3) := by
  intro u₀
  have hμ : 0 < P.μ := P.hμ
  have ha2 : |P.a| ^ 2 = P.a ^ 2 := sq_abs P.a
  have hb2 : |P.b| ^ 2 = P.b ^ 2 := sq_abs P.b
  have hmid : P.mid = u₀ := by
    unfold MPParams.mid; rw [← hext]; dsimp only [u₀]; rw [abs_mul]; nlinarith
  have hh0 : P.h = 0 := by
    unfold MPParams.h
    have hdisc : (P.μ - P.a ^ 2 - P.b ^ 2) ^ 2 - 4 * P.a ^ 2 * P.b ^ 2 = 0 := by
      rw [← hext]; nlinarith
    rw [hdisc, Real.sqrt_zero]
  have huP : P.uPlus = u₀ := by unfold MPParams.uPlus; rw [hmid, hh0]; ring
  have huM : P.uMinus = u₀ := by unfold MPParams.uMinus; rw [hmid, hh0]; ring
  have hu0_pos : 0 < u₀ := by rw [← huP]; exact P.uPlus_pos
  have hΔR : ∀ R : ℝ, mpDelta P.μ P.a P.b (u₀ + R) = R ^ 2 := fun R => by
    rw [P.delta_eq_roots, huP, huM]; ring
  refine ⟨hh0, huP, huM, hu0_pos, hΔR, ?_⟩
  set A₀ := u₀ + P.a ^ 2
  set B₀ := u₀ + P.b ^ 2
  have hA₀ : 0 < A₀ := by positivity
  have hB₀ : 0 < B₀ := by positivity
  set Sigmax := u₀ + 1 + P.a ^ 2 + P.b ^ 2
  have hSigmax : 0 < Sigmax := by positivity
  let C1 := |P.a| / A₀ ^ 3 + Sigmax * |P.a| / (P.μ * A₀ ^ 2 * B₀)
  let C2 := |P.b| / B₀ ^ 3 + Sigmax * |P.b| / (P.μ * B₀ ^ 2 * A₀)
  let C3 := (A₀ + B₀ + 1) * Sigmax / (P.μ * A₀ ^ 2 * B₀ ^ 2) +
            1 / (P.μ * A₀ * B₀) +
            Sigmax ^ 2 / (P.μ ^ 2 * A₀ ^ 2 * B₀ ^ 2)
  refine ⟨max (max C1 C2) C3 + 1, by positivity, fun R hR t ht => ?_⟩
  have hR0 : 0 < R := hR.1
  have hR1 : R < 1 := hR.2
  have hS0 : 0 ≤ mpS t := by unfold mpS; linarith [ht.2]
  have hC0 : 0 ≤ mpC t := by unfold mpC; linarith [ht.1]
  have hA_eq : mpA P.a (u₀ + R) = A₀ + R := by unfold mpA; ring
  have hB_eq : mpB P.b (u₀ + R) = B₀ + R := by unfold mpB; ring
  have hSig0_pos : 0 < mpSigma P.a P.b u₀ t := by unfold mpSigma; nlinarith
  have hSig_eq : mpSigma P.a P.b (u₀ + R) t = mpSigma P.a P.b u₀ t + R := by unfold mpSigma; ring
  have hSig_pos : 0 < mpSigma P.a P.b (u₀ + R) t := by rw [hSig_eq]; linarith
  have hSig_le : mpSigma P.a P.b (u₀ + R) t ≤ Sigmax := by
    unfold mpSigma mpS mpC; dsimp only [Sigmax]
    have h1 : P.a ^ 2 * ((1 + t) / 2) ≤ P.a ^ 2 := by nlinarith [sq_nonneg P.a, ht.2]
    have h2 : P.b ^ 2 * ((1 - t) / 2) ≤ P.b ^ 2 := by nlinarith [sq_nonneg P.b, ht.1]
    linarith
  have hw1 : |(mpWStat P.μ P.a P.b (u₀ + R) t).1 + P.a / A₀ - R * (P.a / A₀ ^ 2)| ≤ C1 * R ^ 2 := by
    have h := mp_extremal_shift_bound (c := P.a) hμ hA₀ hB₀ hSigmax hR0 hSig_pos hSig_le
    simpa only [mpWStat, hΔR R, hA_eq, hB_eq] using h
  have hw2 : |(mpWStat P.μ P.a P.b (u₀ + R) t).2 + P.b / B₀ - R * (P.b / B₀ ^ 2)| ≤ C2 * R ^ 2 := by
    have h := mp_extremal_shift_bound (c := P.b) hμ hB₀ hA₀ hSigmax hR0 hSig_pos hSig_le
    have heq : (mpWStat P.μ P.a P.b (u₀ + R) t).2 =
        -(P.μ * (B₀ + R) * (A₀ + R) /
          (mpSigma P.a P.b (u₀ + R) t * R ^ 2 + P.μ * (B₀ + R) * (A₀ + R))) * (P.b / (B₀ + R)) := by
      simp only [mpWStat, hΔR R, hA_eq, hB_eq]; ring
    rw [heq]; exact h
  have hs3 : |mpLapse P.μ P.a P.b (u₀ + R) t - R ^ 2 * mpSigma P.a P.b u₀ t / (P.μ * A₀ * B₀)| ≤
      C3 * R ^ 3 := by
    have h := mp_extremal_lapse_bound hμ hA₀ hB₀ hSigmax hR0 hR1 hSig0_pos (by rw [← hSig_eq]; exact hSig_le)
    simpa only [mpLapse, hΔR R, hA_eq, hB_eq, hSig_eq] using h
  have hle1 : C1 ≤ max (max C1 C2) C3 + 1 :=
    ((le_max_left C1 C2).trans (le_max_left _ C3)).trans (le_add_of_nonneg_right zero_le_one)
  have hle2 : C2 ≤ max (max C1 C2) C3 + 1 :=
    ((le_max_right C1 C2).trans (le_max_left _ C3)).trans (le_add_of_nonneg_right zero_le_one)
  have hle3 : C3 ≤ max (max C1 C2) C3 + 1 :=
    (le_max_right (max C1 C2) C3).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨?_, ?_, ?_⟩
  · exact hw1.trans (mul_le_mul_of_nonneg_right hle1 (sq_nonneg R))
  · exact hw2.trans (mul_le_mul_of_nonneg_right hle2 (sq_nonneg R))
  · exact hs3.trans (mul_le_mul_of_nonneg_right hle3 (pow_nonneg hR0.le 3))

/-! ### Full Myers–Perry `Weyl` Chart, Exact Currents, `Weyl.Asymptotic`, and `Weyl.TimeSlices` -/

/-- Partial derivative `∂_u (mpGram μ a b u t)`. -/
def mpGramDu (μ a b u t : ℝ) : Mat :=
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma a b u t
  !![-(μ / Sig ^ 2), μ * a * S / Sig ^ 2, μ * b * C / Sig ^ 2;
     μ * a * S / Sig ^ 2, S - μ * a ^ 2 * S ^ 2 / Sig ^ 2, -(μ * a * b * S * C / Sig ^ 2);
     μ * b * C / Sig ^ 2, -(μ * a * b * S * C / Sig ^ 2), C - μ * b ^ 2 * C ^ 2 / Sig ^ 2]

/-- Partial derivative `∂_t (mpGram μ a b u t)`. -/
def mpGramDt (μ a b u t : ℝ) : Mat :=
  let A := mpA a u
  let B := mpB b u
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma a b u t
  let Sigt := (a ^ 2 - b ^ 2) / 2
  !![-(μ * Sigt / Sig ^ 2),
     μ * a / (2 * Sig) + μ * a * S * Sigt / Sig ^ 2,
     -(μ * b / (2 * Sig)) + μ * b * C * Sigt / Sig ^ 2;
     μ * a / (2 * Sig) + μ * a * S * Sigt / Sig ^ 2,
     -(A / 2) - μ * a ^ 2 * S / Sig - μ * a ^ 2 * S ^ 2 * Sigt / Sig ^ 2,
     μ * a * b * (S - C) / (2 * Sig) - μ * a * b * S * C * Sigt / Sig ^ 2;
     -(μ * b / (2 * Sig)) + μ * b * C * Sigt / Sig ^ 2,
     μ * a * b * (S - C) / (2 * Sig) - μ * a * b * S * C * Sigt / Sig ^ 2,
     B / 2 + μ * b ^ 2 * C / Sig - μ * b ^ 2 * C ^ 2 * Sigt / Sig ^ 2]

/-- `S`-factored column 1 of `mpGramDu` (`mpGramDu · 1 = S • mpGramDuCol1`). -/
def mpGramDuCol1 (μ a b u t : ℝ) : Vec :=
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma a b u t
  ![μ * a / Sig ^ 2, 1 - μ * a ^ 2 * S / Sig ^ 2, -(μ * a * b * C / Sig ^ 2)]

/-- `C`-factored column 2 of `mpGramDu` (`mpGramDu · 2 = C • mpGramDuCol2`). -/
def mpGramDuCol2 (μ a b u t : ℝ) : Vec :=
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma a b u t
  ![μ * b / Sig ^ 2, -(μ * a * b * S / Sig ^ 2), 1 - μ * b ^ 2 * C / Sig ^ 2]

/-- Singularity-free right current `U = y G_y G⁻¹` for Myers–Perry (zero `S, C` denominators). -/
def mpCurrentU (P : MPParams) (p : Plane) : Mat :=
  let w := wCoord P.h p
  let t := tCoord P.h p
  let u := P.mid + w
  let r0 := rad 0 p
  let rh := rad P.h p
  let A := mpA P.a u
  let B := mpB P.b u
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma P.a P.b u t
  let Δ := mpDelta P.μ P.a P.b u
  let yuy := p.1 ^ 2 * w / (r0 * rh)
  let yty := -(p.1 ^ 2 * t / (r0 * rh))
  let Gu := mpGramDu P.μ P.a P.b u t
  let Gt := mpGramDt P.μ P.a P.b u t
  let Gu1 := mpGramDuCol1 P.μ P.a P.b u t
  let Gu2 := mpGramDuCol2 P.μ P.a P.b u t
  let wv : Vec := ![1, P.a / A, P.b / B]
  let c := P.μ * A * B / (Sig * Δ)
  fun i j =>
    let dterm : ℝ := match j with
      | 0 => -(yuy * Gu i 0 + yty * Gt i 0)
      | 1 => (yuy / A) * Gu1 i + (-(4 * Δ * C * t / (r0 * rh)) / A) * Gt i 1
      | 2 => (yuy / B) * Gu2 i + (-(4 * Δ * S * t / (r0 * rh)) / B) * Gt i 2
    let rterm : ℝ := -(c * (∑ k : Fin 3, (yuy * Gu i k + yty * Gt i k) * wv k) * wv j)
    dterm + rterm

/-- Singularity-free right current `V = y G_x G⁻¹` for Myers–Perry (zero `S, C` denominators). -/
def mpCurrentV (P : MPParams) (p : Plane) : Mat :=
  let w := wCoord P.h p
  let t := tCoord P.h p
  let u := P.mid + w
  let r0 := rad 0 p
  let rh := rad P.h p
  let A := mpA P.a u
  let B := mpB P.b u
  let S := mpS t
  let C := mpC t
  let Sig := mpSigma P.a P.b u t
  let Δ := mpDelta P.μ P.a P.b u
  let yux := p.1 * Δ * t / (r0 * rh)
  let ytx := p.1 * w * (1 - t ^ 2) / (r0 * rh)
  let Gu := mpGramDu P.μ P.a P.b u t
  let Gt := mpGramDt P.μ P.a P.b u t
  let Gu1 := mpGramDuCol1 P.μ P.a P.b u t
  let Gu2 := mpGramDuCol2 P.μ P.a P.b u t
  let wv : Vec := ![1, P.a / A, P.b / B]
  let c := P.μ * A * B / (Sig * Δ)
  fun i j =>
    let dterm : ℝ := match j with
      | 0 => -(yux * Gu i 0 + ytx * Gt i 0)
      | 1 => (yux / A) * Gu1 i + ((4 * p.1 * w * C / (r0 * rh)) / A) * Gt i 1
      | 2 => (yux / B) * Gu2 i + ((4 * p.1 * w * S / (r0 * rh)) / B) * Gt i 2
    let rterm : ℝ := -(c * (∑ k : Fin 3, (yux * Gu i k + ytx * Gt i k) * wv k) * wv j)
    dterm + rterm

/-- Full `Weyl` structure for general 5D Myers–Perry (both subextremal and regular extremal). -/
def mpWeyl (P : MPParams) : Weyl where
  g p := mpGram P.μ P.a P.b (P.mid + wCoord P.h p) (tCoord P.h p)
  U p := mpCurrentU P p
  V p := mpCurrentV P p
  Uy _ := 0
  Ux _ := 0
  Vy _ := 0
  Vx _ := 0

theorem MPParams.open_pos (P : MPParams) {p : Plane} (hp : 0 < p.1) :
    let u := P.mid + wCoord P.h p
    let t := tCoord P.h p
    P.uPlus < u ∧ 0 < u ∧ 0 < mpA P.a u ∧ 0 < mpB P.b u ∧
    0 < mpS t ∧ 0 < mpC t ∧ 0 < mpSigma P.a P.b u t ∧ 0 < mpDelta P.μ P.a P.b u := by
  intro u t
  have hw := wCoord_gt_half_h (h := P.h) hp
  have ht := tCoord_mem_Ioo (h := P.h) hp
  have huP : P.uPlus < u := by dsimp only [u, MPParams.uPlus]; linarith
  have hu0 : 0 < u := lt_trans P.uPlus_pos huP
  have hA : 0 < mpA P.a u := by unfold mpA; positivity
  have hB : 0 < mpB P.b u := by unfold mpB; positivity
  have hS : 0 < mpS t := by unfold mpS; linarith [ht.2]
  have hC : 0 < mpC t := by unfold mpC; linarith [ht.1]
  have hSig : 0 < mpSigma P.a P.b u t := by unfold mpSigma; positivity
  have hΔ : 0 < mpDelta P.μ P.a P.b u := by
    rw [P.delta_eq_roots]
    have huM : P.uMinus < u := by unfold MPParams.uMinus MPParams.uPlus at *; linarith [P.h_nonneg]
    exact mul_pos (sub_pos.mpr huP) (sub_pos.mpr huM)
  exact ⟨huP, hu0, hA, hB, hS, hC, hSig, hΔ⟩

/-- Exact area determinant `det G = -y² / 4` on the open half-plane for general Myers–Perry. -/
theorem mpWeyl_det (P : MPParams) {p : Plane} (hp : 0 < p.1) :
    ((mpWeyl P).g p).det = -p.1 ^ 2 / 4 := by
  obtain ⟨_, _, _, _, _, _, hSig, _⟩ := P.open_pos hp
  obtain ⟨_, _, _, hy2, _⟩ := prolate_identities P.h hp
  show (mpGram P.μ P.a P.b (P.mid + wCoord P.h p) (tCoord P.h p)).det = -p.1 ^ 2 / 4
  rw [mpGram_det hSig.ne', P.delta_eq_prolate]
  simp only [add_sub_cancel_left, mpS, mpC]
  linarith

theorem mpCurrentU_eq_mul_inv (P : MPParams) {p : Plane} (hp : 0 < p.1) :
    let w := wCoord P.h p
    let t := tCoord P.h p
    let u := P.mid + w
    let r0 := rad 0 p
    let rh := rad P.h p
    mpCurrentU P p =
      p.1 • (((p.1 * w / (r0 * rh)) • mpGramDu P.μ P.a P.b u t +
              (-p.1 * t / (r0 * rh)) • mpGramDt P.μ P.a P.b u t) *
             mpGramInv P.μ P.a P.b u t) := by
  intro w t u r0 rh
  dsimp only [w, t, u, r0, rh]
  obtain ⟨_, _, hA, hB, hS, hC, hSig, hΔ⟩ := P.open_pos hp
  obtain ⟨_, _, _, hy2, _⟩ := prolate_identities P.h hp
  have hΔ_eq : mpDelta P.μ P.a P.b (P.mid + wCoord P.h p) = wCoord P.h p ^ 2 - (P.h / 2) ^ 2 := by
    rw [P.delta_eq_prolate]; ring_nf
  have hy2' : p.1 ^ 2 = 4 * mpDelta P.μ P.a P.b (P.mid + wCoord P.h p) * mpS (tCoord P.h p) * mpC (tCoord P.h p) := by
    rw [hΔ_eq]; unfold mpS mpC; linarith
  have hr0 : rad 0 p ≠ 0 := (rad_pos_of_pos 0 hp).ne'
  have hrh : rad P.h p ≠ 0 := (rad_pos_of_pos P.h hp).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fin3_0, fin3_1, fin3_2, mpCurrentU, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
      Fin.sum_univ_three, smul_eq_mul, mpGramDu, mpGramDt, mpGramDuCol1, mpGramDuCol2,
      mpGramInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const] <;>
    (field_simp [hA.ne', hB.ne', hS.ne', hC.ne', hSig.ne', hΔ.ne', hr0, hrh];
     try rw [hy2']
     ring)

theorem mpCurrentV_eq_mul_inv (P : MPParams) {p : Plane} (hp : 0 < p.1) :
    let w := wCoord P.h p
    let t := tCoord P.h p
    let u := P.mid + w
    let r0 := rad 0 p
    let rh := rad P.h p
    mpCurrentV P p =
      p.1 • (((mpDelta P.μ P.a P.b u * t / (r0 * rh)) • mpGramDu P.μ P.a P.b u t +
              (w * (1 - t ^ 2) / (r0 * rh)) • mpGramDt P.μ P.a P.b u t) *
             mpGramInv P.μ P.a P.b u t) := by
  intro w t u r0 rh
  dsimp only [w, t, u, r0, rh]
  obtain ⟨_, _, hA, hB, hS, hC, hSig, hΔ⟩ := P.open_pos hp
  have h1t : 1 - tCoord P.h p ^ 2 = 4 * mpS (tCoord P.h p) * mpC (tCoord P.h p) := by unfold mpS mpC; ring
  have hr0 : rad 0 p ≠ 0 := (rad_pos_of_pos 0 hp).ne'
  have hrh : rad P.h p ≠ 0 := (rad_pos_of_pos P.h hp).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fin3_0, fin3_1, fin3_2, mpCurrentV, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
      Fin.sum_univ_three, smul_eq_mul, mpGramDu, mpGramDt, mpGramDuCol1, mpGramDuCol2,
      mpGramInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const] <;>
    (field_simp [hA.ne', hB.ne', hS.ne', hC.ne', hSig.ne', hΔ.ne', hr0, hrh];
     try rw [h1t]
     ring)

theorem hasFDerivAt_mpGram_entry {μ a b u t : ℝ} (hSig : mpSigma a b u t ≠ 0) (i j : Fin 3) :
    HasFDerivAt (fun ut : Plane => mpGram μ a b ut.1 ut.2 i j)
      ((mpGramDu μ a b u t i j) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (mpGramDt μ a b u t i j) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) := by
  have hu : HasFDerivAt (fun ut : Plane => ut.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_fst
  have ht : HasFDerivAt (fun ut : Plane => ut.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_snd
  have hA : HasFDerivAt (fun ut : Plane => mpA a ut.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, t) := by
    simpa [mpA] using hu.add_const (a ^ 2)
  have hB : HasFDerivAt (fun ut : Plane => mpB b ut.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, t) := by
    simpa [mpB] using hu.add_const (b ^ 2)
  have hS : HasFDerivAt (fun ut : Plane => mpS ut.2)
      ((-1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv (hasFDerivAt_div_const' ((hasFDerivAt_const (1 : ℝ) (u, t)).sub ht) (2 : ℝ))
      fun v => by simp [smul_eq_mul]; ring
  have hC : HasFDerivAt (fun ut : Plane => mpC ut.2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv (hasFDerivAt_div_const' ((hasFDerivAt_const (1 : ℝ) (u, t)).add ht) (2 : ℝ))
      fun v => by simp [smul_eq_mul]
  have hSigd : HasFDerivAt (fun ut : Plane => mpSigma a b ut.1 ut.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ((a ^ 2 - b ^ 2) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv ((hu.add (hC.const_mul (a ^ 2))).add (hS.const_mul (b ^ 2)))
      fun v => by simp [smul_eq_mul]; ring
  have h00 : HasFDerivAt (fun ut : Plane => -1 + μ / mpSigma a b ut.1 ut.2)
      ((mpGramDu μ a b u t 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (mpGramDt μ a b u t 0 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv
      ((hasFDerivAt_const (-1 : ℝ) (u, t)).add (hasFDerivAt_div' (hasFDerivAt_const μ (u, t)) hSigd hSig))
      fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]; field_simp [hSig]; ring
  have h01 : HasFDerivAt (fun ut : Plane => -(μ * a * mpS ut.2 / mpSigma a b ut.1 ut.2))
      ((mpGramDu μ a b u t 0 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (mpGramDt μ a b u t 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv (hasFDerivAt_div' (hS.const_mul (μ * a)) hSigd hSig).neg
      fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]; field_simp [hSig]; ring
  have h02 : HasFDerivAt (fun ut : Plane => -(μ * b * mpC ut.2 / mpSigma a b ut.1 ut.2))
      ((mpGramDu μ a b u t 0 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (mpGramDt μ a b u t 0 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv (hasFDerivAt_div' (hC.const_mul (μ * b)) hSigd hSig).neg
      fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]; field_simp [hSig]; ring
  have h11 : HasFDerivAt (fun ut : Plane => mpA a ut.1 * mpS ut.2 + μ * a ^ 2 * mpS ut.2 ^ 2 / mpSigma a b ut.1 ut.2)
      ((mpGramDu μ a b u t 1 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (mpGramDt μ a b u t 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv ((hA.mul hS).add (hasFDerivAt_div' ((hS.pow 2).const_mul (μ * a ^ 2)) hSigd hSig))
      fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]; field_simp [hSig]; ring
  have h12 : HasFDerivAt (fun ut : Plane => μ * a * b * mpS ut.2 * mpC ut.2 / mpSigma a b ut.1 ut.2)
      ((mpGramDu μ a b u t 1 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (mpGramDt μ a b u t 1 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv (hasFDerivAt_div' ((hS.const_mul (μ * a * b)).mul hC) hSigd hSig)
      fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]; field_simp [hSig]; ring
  have h22 : HasFDerivAt (fun ut : Plane => mpB b ut.1 * mpC ut.2 + μ * b ^ 2 * mpC ut.2 ^ 2 / mpSigma a b ut.1 ut.2)
      ((mpGramDu μ a b u t 2 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (mpGramDt μ a b u t 2 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_eq_fderiv ((hB.mul hC).add (hasFDerivAt_div' ((hC.pow 2).const_mul (μ * b ^ 2)) hSigd hSig))
      fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]; field_simp [hSig]; ring
  fin_cases i <;> fin_cases j <;> simp only [fin3_0, fin3_1, fin3_2]
  · exact h00
  · exact h01
  · exact h02
  · exact hasFDerivAt_eq_fderiv h01 fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]
  · exact h11
  · exact h12
  · exact hasFDerivAt_eq_fderiv h02 fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]
  · exact hasFDerivAt_eq_fderiv h12 fun v => by simp [mpGramDu, mpGramDt, smul_eq_mul]
  · exact h22

theorem hasFDerivAt_mpGram {μ a b u t : ℝ} (hSig : mpSigma a b u t ≠ 0) :
    HasFDerivAt (fun ut : Plane => mpGram μ a b ut.1 ut.2)
      (jet (mpGramDu μ a b u t) (mpGramDt μ a b u t)) (u, t) :=
  hasFDerivAt_mat_of_entries (hasFDerivAt_mpGram_entry hSig)

/-- Exact logarithmic current identity `dg = y⁻¹ (U g dy + V g dx)` on `0 < p.1` for general
Myers–Perry (both subextremal and regular extremal). -/
theorem mpWeyl_gram (P : MPParams) {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (mpWeyl P).g
      (jet (p.1⁻¹ • ((mpWeyl P).U p * (mpWeyl P).g p))
           (p.1⁻¹ • ((mpWeyl P).V p * (mpWeyl P).g p))) p := by
  obtain ⟨_, _, hA, hB, hS, hC, hSig, hΔ⟩ := P.open_pos hp
  set w := wCoord P.h p
  set t := tCoord P.h p
  set u := P.mid + w
  set r0 := rad 0 p
  set rh := rad P.h p
  have hΔ_eq : mpDelta P.μ P.a P.b u = w ^ 2 - (P.h / 2) ^ 2 := by
    rw [P.delta_eq_prolate]; simp [u]
  have hu_fd := (hasFDerivAt_wCoord P.h hp).const_add P.mid
  have ht_fd := hasFDerivAt_tCoord P.h hp
  have hinv_mul : mpGramInv P.μ P.a P.b u t * mpGram P.μ P.a P.b u t = 1 := by
    have hdet : (mpGram P.μ P.a P.b u t).det ≠ 0 := by
      rw [mpGram_det hSig.ne']; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΔ.ne') hS.ne') hC.ne'
    rw [← mpGram_inv_eq hA.ne' hB.ne' hS.ne' hC.ne' hSig.ne' hΔ.ne']
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hU_mul : p.1⁻¹ • ((mpWeyl P).U p * (mpWeyl P).g p) =
      (p.1 * w / (r0 * rh)) • mpGramDu P.μ P.a P.b u t +
      (-p.1 * t / (r0 * rh)) • mpGramDt P.μ P.a P.b u t := by
    show p.1⁻¹ • (mpCurrentU P p * mpGram P.μ P.a P.b u t) = _
    rw [mpCurrentU_eq_mul_inv P hp, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hp.ne', one_smul,
      Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
  have hV_mul : p.1⁻¹ • ((mpWeyl P).V p * (mpWeyl P).g p) =
      ((w ^ 2 - (P.h / 2) ^ 2) * t / (r0 * rh)) • mpGramDu P.μ P.a P.b u t +
      (w * (1 - t ^ 2) / (r0 * rh)) • mpGramDt P.μ P.a P.b u t := by
    show p.1⁻¹ • (mpCurrentV P p * mpGram P.μ P.a P.b u t) = _
    rw [mpCurrentV_eq_mul_inv P hp, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hp.ne', one_smul,
      Matrix.mul_assoc, hinv_mul, Matrix.mul_one, hΔ_eq]
  apply hasFDerivAt_mat_of_entries
  intro i j
  have hG_ij := hasFDerivAt_mpGram_entry (μ := P.μ) (a := P.a) (b := P.b) (u := u) (t := t) hSig.ne' i j
  have hcomp := hG_ij.comp p (hu_fd.prodMk ht_fd)
  change HasFDerivAt (fun q : Plane => (mpWeyl P).g q i j) _ p at hcomp
  refine hasFDerivAt_eq_fderiv hcomp fun v => ?_
  rw [hU_mul, hV_mul]
  dsimp only [w, t, r0, rh]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.add_apply, _root_.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- All five `Weyl.TimeSlices` conditions for general 5D Myers–Perry (both subextremal and
regular extremal, arbitrary unequal and oppositely signed spins `a, b`). -/
theorem mpWeyl_timeSlices (P : MPParams) : (mpWeyl P).TimeSlices P.h where
  temporal p hp := by
    obtain ⟨_, _, hA, hB, hS, hC, hSig, hΔ⟩ := P.open_pos hp
    have hden : 0 < mpSigma P.a P.b (P.mid + wCoord P.h p) (tCoord P.h p) *
        mpDelta P.μ P.a P.b (P.mid + wCoord P.h p) +
        P.μ * mpA P.a (P.mid + wCoord P.h p) * mpB P.b (P.mid + wCoord P.h p) := by
      have := P.hμ; positivity
    have hinv := (mpGram_inv_lapse_and_shift hA.ne' hB.ne' hS.ne' hC.ne' hSig.ne' hΔ.ne' hden.ne').1
    show (mpGram P.μ P.a P.b (P.mid + wCoord P.h p) (tCoord P.h p))⁻¹ 0 0 < 0
    rw [hinv]
    have hl : 0 < mpLapse P.μ P.a P.b (P.mid + wCoord P.h p) (tCoord P.h p) := by
      unfold mpLapse; exact div_pos (mul_pos hSig hΔ) hden
    linarith [inv_pos.mpr hl]
  spatial p hp v hv0 := by
    obtain ⟨_, _, hA, hB, hS, hC, hSig, _⟩ := P.open_pos hp
    exact mpGram_spatial_nonneg P.hμ.le hA.le hB.le hS.le hC.le hSig v hv0
  bounded _ _ := ⟨1, fun p hp ht _ => by
    have hmp := meridian_fst_pos (h := P.h) hp ht
    obtain ⟨_, _, hA, hB, hS, hC, hSig, hΔ⟩ := P.open_pos hmp
    have hden : 0 < mpSigma P.a P.b (P.mid + wCoord P.h (Weyl.meridian P.h p)) (tCoord P.h (Weyl.meridian P.h p)) *
        mpDelta P.μ P.a P.b (P.mid + wCoord P.h (Weyl.meridian P.h p)) +
        P.μ * mpA P.a (P.mid + wCoord P.h (Weyl.meridian P.h p)) *
          mpB P.b (P.mid + wCoord P.h (Weyl.meridian P.h p)) := by
      have := P.hμ; positivity
    have hinv := (mpGram_inv_lapse_and_shift hA.ne' hB.ne' hS.ne' hC.ne' hSig.ne' hΔ.ne' hden.ne').1
    unfold Weyl.lapseSq Weyl.inverseGram mpWeyl
    rw [hinv, inv_neg, neg_neg, inv_inv]
    unfold mpLapse
    rw [div_le_one hden]
    have := P.hμ; nlinarith [mul_pos hA hB]⟩
  horizon := by
    let R₀ := min (1 : ℝ) ((P.μ * P.uPlus ^ 2) / (2 * (P.uPlus + 1 + P.a ^ 2 + P.b ^ 2) * (1 + P.h)))
    have hR₀ : 0 < R₀ := by
      have := P.hμ; have := P.uPlus_pos; have := P.h_nonneg
      exact lt_min zero_lt_one (by positivity)
    refine ⟨R₀, hR₀, fun p hp ht hpR => ?_⟩
    have hmp := meridian_fst_pos (h := P.h) hp ht
    obtain ⟨huP, _, hA, hB, hS, hC, hSig, hΔ⟩ := P.open_pos hmp
    set w := wCoord P.h (Weyl.meridian P.h p)
    set t := tCoord P.h (Weyl.meridian P.h p)
    set u := P.mid + w
    have hden : 0 < mpSigma P.a P.b u t * mpDelta P.μ P.a P.b u + P.μ * mpA P.a u * mpB P.b u := by
      have := P.hμ; positivity
    have hinv := (mpGram_inv_lapse_and_shift hA.ne' hB.ne' hS.ne' hC.ne' hSig.ne' hΔ.ne' hden.ne').1
    unfold Weyl.lapseSq Weyl.inverseGram mpWeyl
    rw [hinv, inv_neg, neg_neg, inv_inv]
    unfold mpLapse
    rw [div_le_iff₀ hden]
    have hw_le : w ≤ p.1 + P.h / 2 := wCoord_meridian_le P.h_nonneg hp ht
    have hw_gt : P.h / 2 < w := wCoord_gt_half_h (h := P.h) hmp
    have hp1 : p.1 < 1 := lt_of_lt_of_le hpR (min_le_left _ _)
    have hp2 : p.1 < (P.μ * P.uPlus ^ 2) / (2 * (P.uPlus + 1 + P.a ^ 2 + P.b ^ 2) * (1 + P.h)) :=
      lt_of_lt_of_le hpR (min_le_right _ _)
    have hΔ_le : mpDelta P.μ P.a P.b u ≤ p.1 * (1 + P.h) := by
      rw [P.delta_eq_prolate]; simp only [u, add_sub_cancel_left]
      have hfac : w ^ 2 - (P.h / 2) ^ 2 = (w - P.h / 2) * (w + P.h / 2) := by ring
      rw [hfac]
      nlinarith [P.h_nonneg]
    have hSig_le : mpSigma P.a P.b u t ≤ P.uPlus + 1 + P.a ^ 2 + P.b ^ 2 := by
      have htI := tCoord_mem_Ioo (h := P.h) hmp
      have hu_le : u ≤ P.uPlus + 1 := by dsimp only [u, MPParams.uPlus]; linarith
      unfold mpSigma mpS mpC
      nlinarith [htI.1, htI.2, sq_nonneg P.a, sq_nonneg P.b]
    have hAB_ge : P.μ * P.uPlus ^ 2 ≤ P.μ * mpA P.a u * mpB P.b u := by
      have hA_ge : P.uPlus ≤ mpA P.a u := by unfold mpA; nlinarith
      have hB_ge : P.uPlus ≤ mpB P.b u := by unfold mpB; nlinarith
      have h1 : P.uPlus ^ 2 ≤ mpA P.a u * mpB P.b u := by nlinarith [P.uPlus_pos]
      nlinarith [P.hμ]
    have hSigΔ_le : mpSigma P.a P.b u t * mpDelta P.μ P.a P.b u ≤ P.μ * P.uPlus ^ 2 := by
      have h1 : mpSigma P.a P.b u t * mpDelta P.μ P.a P.b u ≤
          (P.uPlus + 1 + P.a ^ 2 + P.b ^ 2) * (p.1 * (1 + P.h)) :=
        mul_le_mul hSig_le hΔ_le hΔ.le (by positivity [P.uPlus_pos])
      have hpos_d : 0 < 2 * (P.uPlus + 1 + P.a ^ 2 + P.b ^ 2) * (1 + P.h) := by
        have := P.uPlus_pos; have := P.h_nonneg; positivity
      have h2 := (lt_div_iff₀ hpos_d).mp hp2
      have h3 : (P.uPlus + 1 + P.a ^ 2 + P.b ^ 2) * (p.1 * (1 + P.h)) =
          p.1 * (2 * (P.uPlus + 1 + P.a ^ 2 + P.b ^ 2) * (1 + P.h)) / 2 := by ring
      have h4 : 0 < P.μ * P.uPlus ^ 2 := by have := P.hμ; have := P.uPlus_pos; positivity
      linarith
    linarith
  far ε hε := ⟨0, fun p hp ht _ => by
    have hmp := meridian_fst_pos (h := P.h) hp ht
    obtain ⟨_, _, hA, hB, hS, hC, hSig, hΔ⟩ := P.open_pos hmp
    have hden : 0 < mpSigma P.a P.b (P.mid + wCoord P.h (Weyl.meridian P.h p)) (tCoord P.h (Weyl.meridian P.h p)) *
        mpDelta P.μ P.a P.b (P.mid + wCoord P.h (Weyl.meridian P.h p)) +
        P.μ * mpA P.a (P.mid + wCoord P.h (Weyl.meridian P.h p)) *
          mpB P.b (P.mid + wCoord P.h (Weyl.meridian P.h p)) := by
      have := P.hμ; positivity
    have hinv := (mpGram_inv_lapse_and_shift hA.ne' hB.ne' hS.ne' hC.ne' hSig.ne' hΔ.ne' hden.ne').1
    unfold Weyl.lapseSq Weyl.inverseGram mpWeyl
    rw [hinv, inv_neg, neg_neg, inv_inv]
    have hle : mpLapse P.μ P.a P.b (P.mid + wCoord P.h (Weyl.meridian P.h p)) (tCoord P.h (Weyl.meridian P.h p)) ≤ 1 := by
      unfold mpLapse; rw [div_le_one hden]; have := P.hμ; nlinarith [mul_pos hA hB]
    linarith⟩

private theorem mp_sector_scalars (P : MPParams) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    Tendsto (fun q : ℝ × Plane => (P.mid + wCoord P.h (location q)) / q.1) (sector u v) (𝓝 1) ∧
    Tendsto (fun q : ℝ × Plane => mpA P.a (P.mid + wCoord P.h (location q)) / q.1) (sector u v) (𝓝 1) ∧
    Tendsto (fun q : ℝ × Plane => mpB P.b (P.mid + wCoord P.h (location q)) / q.1) (sector u v) (𝓝 1) ∧
    Tendsto (fun q : ℝ × Plane => mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) / q.1)
      (sector u v) (𝓝 1) ∧
    Tendsto (fun q : ℝ × Plane => mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)) / q.1 ^ 2)
      (sector u v) (𝓝 1) ∧
    Tendsto (fun q : ℝ × Plane => mpS (tCoord P.h (location q))) (sector u v) (𝓝 ((1 - v) / 2)) ∧
    Tendsto (fun q : ℝ × Plane => mpC (tCoord P.h (location q))) (sector u v) (𝓝 ((1 + v) / 2)) := by
  have hw := sector_wCoord_div P.h huv
  have ht := sector_tCoord P.h huv
  have hc0 (c : ℝ) : Tendsto (fun q : ℝ × Plane => c / q.1) (sector u v) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_fst
  have hu : Tendsto (fun q : ℝ × Plane => (P.mid + wCoord P.h (location q)) / q.1) (sector u v) (𝓝 1) := by
    simpa only [add_div, zero_add] using (hc0 P.mid).add hw
  have hA : Tendsto (fun q : ℝ × Plane => mpA P.a (P.mid + wCoord P.h (location q)) / q.1) (sector u v) (𝓝 1) := by
    simpa only [mpA, add_div, add_zero] using hu.add (hc0 (P.a ^ 2))
  have hB : Tendsto (fun q : ℝ × Plane => mpB P.b (P.mid + wCoord P.h (location q)) / q.1) (sector u v) (𝓝 1) := by
    simpa only [mpB, add_div, add_zero] using hu.add (hc0 (P.b ^ 2))
  have hS : Tendsto (fun q : ℝ × Plane => mpS (tCoord P.h (location q))) (sector u v) (𝓝 ((1 - v) / 2)) :=
    (tendsto_const_nhds.sub ht).div_const (2 : ℝ)
  have hC : Tendsto (fun q : ℝ × Plane => mpC (tCoord P.h (location q))) (sector u v) (𝓝 ((1 + v) / 2)) :=
    (tendsto_const_nhds.add ht).div_const (2 : ℝ)
  have hSig : Tendsto (fun q : ℝ × Plane =>
      mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) / q.1) (sector u v) (𝓝 1) := by
    have h1 := (hu.add ((hc0 (P.a ^ 2)).mul hC)).add ((hc0 (P.b ^ 2)).mul hS)
    simp only [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards with q
    unfold mpSigma; ring
  have hΔ : Tendsto (fun q : ℝ × Plane =>
      mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)) / q.1 ^ 2) (sector u v) (𝓝 1) := by
    have h1 := (hA.mul hB).sub ((hc0 P.μ).mul hu)
    simp only [mul_one, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards with q
    unfold mpDelta; ring
  exact ⟨hu, hA, hB, hSig, hΔ, hS, hC⟩

/-- Generic limit for `∑ k, (α(q) * Gu(i, k) + β(q) * Gt(i, k)) * wv(k)` when `α(q)/R → Lα`
and `β(q) → Lβ`. Covers both `U` and `V` rank-1 terms simultaneously! -/
private theorem mp_sector_ne_zero (P : MPParams) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ∀ᶠ q : ℝ × Plane in sector u v,
      q.1 ≠ 0 ∧
      mpA P.a (P.mid + wCoord P.h (location q)) ≠ 0 ∧
      mpB P.b (P.mid + wCoord P.h (location q)) ≠ 0 ∧
      mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) ≠ 0 ∧
      mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)) ≠ 0 ∧
      rad 0 (location q) ≠ 0 ∧
      rad P.h (location q) ≠ 0 := by
  obtain ⟨_, hA, hB, hSig, hΔ, _, _⟩ := mp_sector_scalars P huv
  have hr0 := sector_rad_div 0 huv
  have hrh := sector_rad_div P.h huv
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
    hA.eventually (Ioi_mem_nhds zero_lt_one),
    hB.eventually (Ioi_mem_nhds zero_lt_one),
    hSig.eventually (Ioi_mem_nhds zero_lt_one),
    hΔ.eventually (Ioi_mem_nhds zero_lt_one),
    hr0.eventually (Ioi_mem_nhds zero_lt_one),
    hrh.eventually (Ioi_mem_nhds zero_lt_one)] with q hq hAp hBp hSigp hΔp hr0p hrhp
  refine ⟨hq.ne', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((div_pos_iff_of_pos_right hq).mp hAp).ne'
  · exact ((div_pos_iff_of_pos_right hq).mp hBp).ne'
  · exact ((div_pos_iff_of_pos_right hq).mp hSigp).ne'
  · exact ((div_pos_iff_of_pos_right (sq_pos_of_pos hq)).mp hΔp).ne'
  · exact ((div_pos_iff_of_pos_right hq).mp hr0p).ne'
  · exact ((div_pos_iff_of_pos_right hq).mp hrhp).ne'

private theorem mp_sector_rvec_generic (P : MPParams) {u v Lα Lβ : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
    {α β : ℝ × Plane → ℝ}
    (hα : Tendsto (fun q => α q / q.1) (sector u v) (𝓝 Lα))
    (hβ : Tendsto β (sector u v) (𝓝 Lβ)) (i : Fin 3) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × Plane =>
      let p := location q
      let w := wCoord P.h p
      let t := tCoord P.h p
      let uc := P.mid + w
      let wv : Vec := ![1, P.a / mpA P.a uc, P.b / mpB P.b uc]
      ∑ k : Fin 3, (α q * mpGramDu P.μ P.a P.b uc t i k + β q * mpGramDt P.μ P.a P.b uc t i k) * wv k)
      (sector u v) (𝓝 L) := by
  obtain ⟨_, hA_lim, hB_lim, hSig_lim, _, hS_lim, hC_lim⟩ := mp_sector_scalars P huv
  have hinv_lim : Tendsto (fun q : ℝ × Plane => (1 : ℝ) / q.1) (sector u v) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_fst
  have hc_lim (c : ℝ) : Tendsto (fun q : ℝ × Plane => c / q.1) (sector u v) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_fst
  have hinvSig : Tendsto (fun q : ℝ × Plane =>
      q.1 / mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hSig_lim.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hinvA : Tendsto (fun q : ℝ × Plane => q.1 / mpA P.a (P.mid + wCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hA_lim.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hinvB : Tendsto (fun q : ℝ × Plane => q.1 / mpB P.b (P.mid + wCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hB_lim.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hne := mp_sector_ne_zero P huv
  have h1Sig : Tendsto (fun q : ℝ × Plane =>
      1 / mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)))
      (sector u v) (𝓝 0) := by
    have h1 := hinv_lim.mul hinvSig; rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
    field_simp [hq, hSig_ne]
  have hE00 : Tendsto (fun q : ℝ × Plane =>
      let uc := P.mid + wCoord P.h (location q)
      let t := tCoord P.h (location q)
      α q * mpGramDu P.μ P.a P.b uc t 0 0 + β q * mpGramDt P.μ P.a P.b uc t 0 0) (sector u v) (𝓝 0) := by
    have ha := hα.mul ((tendsto_const_nhds (x := -P.μ)).mul (hinvSig.mul h1Sig))
    have hb := hβ.mul ((tendsto_const_nhds (x := -(P.μ * ((P.a ^ 2 - P.b ^ 2) / 2)))).mul (h1Sig.pow 2))
    have hab := ha.add hb
    have h0 : Lα * (-P.μ * (1 * 0)) + Lβ * (-(P.μ * ((P.a ^ 2 - P.b ^ 2) / 2)) * 0 ^ 2) = 0 := by ring
    rw [h0] at hab
    refine hab.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
    simp only [mpGramDu, mpGramDt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    field_simp [hq, hSig_ne]
  have hE01 : Tendsto (fun q : ℝ × Plane =>
      let uc := P.mid + wCoord P.h (location q)
      let t := tCoord P.h (location q)
      α q * mpGramDu P.μ P.a P.b uc t 0 1 + β q * mpGramDt P.μ P.a P.b uc t 0 1) (sector u v) (𝓝 0) := by
    have ha := hα.mul (((tendsto_const_nhds (x := P.μ * P.a)).mul hS_lim).mul (hinvSig.mul h1Sig))
    have hb := hβ.mul (((tendsto_const_nhds (x := P.μ * P.a / 2)).mul h1Sig).add
      (((tendsto_const_nhds (x := P.μ * P.a * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hS_lim).mul (h1Sig.pow 2)))
    have hab := ha.add hb
    have h0 : Lα * (P.μ * P.a * ((1 - v) / 2) * (1 * 0)) +
        Lβ * (P.μ * P.a / 2 * 0 + P.μ * P.a * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) * 0 ^ 2) = 0 := by ring
    rw [h0] at hab
    refine hab.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
    simp only [mpGramDu, mpGramDt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hq, hSig_ne]
  have hE02 : Tendsto (fun q : ℝ × Plane =>
      let uc := P.mid + wCoord P.h (location q)
      let t := tCoord P.h (location q)
      α q * mpGramDu P.μ P.a P.b uc t 0 2 + β q * mpGramDt P.μ P.a P.b uc t 0 2) (sector u v) (𝓝 0) := by
    have ha := hα.mul (((tendsto_const_nhds (x := P.μ * P.b)).mul hC_lim).mul (hinvSig.mul h1Sig))
    have hb := hβ.mul (((tendsto_const_nhds (x := -(P.μ * P.b / 2))).mul h1Sig).add
      (((tendsto_const_nhds (x := P.μ * P.b * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hC_lim).mul (h1Sig.pow 2)))
    have hab := ha.add hb
    have h0 : Lα * (P.μ * P.b * ((1 + v) / 2) * (1 * 0)) +
        Lβ * (-(P.μ * P.b / 2) * 0 + P.μ * P.b * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 + v) / 2) * 0 ^ 2) = 0 := by ring
    rw [h0] at hab
    refine hab.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
    simp only [mpGramDu, mpGramDt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hq, hSig_ne]
  have hE12 : Tendsto (fun q : ℝ × Plane =>
      let uc := P.mid + wCoord P.h (location q)
      let t := tCoord P.h (location q)
      α q * mpGramDu P.μ P.a P.b uc t 1 2 + β q * mpGramDt P.μ P.a P.b uc t 1 2) (sector u v) (𝓝 0) := by
    have ha := hα.mul ((((tendsto_const_nhds (x := -(P.μ * P.a * P.b))).mul hS_lim).mul hC_lim).mul (hinvSig.mul h1Sig))
    have hb := hβ.mul ((((tendsto_const_nhds (x := P.μ * P.a * P.b / 2)).mul (hS_lim.sub hC_lim)).mul h1Sig).sub
      (((((tendsto_const_nhds (x := P.μ * P.a * P.b * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hS_lim).mul hC_lim)).mul (h1Sig.pow 2)))
    have hab := ha.add hb
    have h0 : Lα * (-(P.μ * P.a * P.b) * ((1 - v) / 2) * ((1 + v) / 2) * (1 * 0)) +
        Lβ * (P.μ * P.a * P.b / 2 * ((1 - v) / 2 - (1 + v) / 2) * 0 -
          P.μ * P.a * P.b * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) * ((1 + v) / 2) * 0 ^ 2) = 0 := by ring
    rw [h0] at hab
    refine hab.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
    simp only [mpGramDu, mpGramDt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hq, hSig_ne]
  have hE11_a : Tendsto (fun q : ℝ × Plane =>
      let uc := P.mid + wCoord P.h (location q)
      let t := tCoord P.h (location q)
      (α q * mpGramDu P.μ P.a P.b uc t 1 1 + β q * mpGramDt P.μ P.a P.b uc t 1 1) * (P.a / mpA P.a uc))
      (sector u v) (𝓝 (Lα * ((1 - v) / 2) * P.a + Lβ * (-1 / 2) * P.a)) := by
    have ha := (hα.mul (hS_lim.sub (((tendsto_const_nhds (x := P.μ * P.a ^ 2)).mul (hS_lim.pow 2)).mul (h1Sig.pow 2)))).mul
      ((tendsto_const_nhds (x := P.a)).mul hinvA)
    have hb := (hβ.mul (((hA_lim.div_const 2).neg).sub
      (((tendsto_const_nhds (x := P.μ * P.a ^ 2)).mul hS_lim).mul (h1Sig.mul hinv_lim)) |>.sub
      (((tendsto_const_nhds (x := P.μ * P.a ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2))).mul (hS_lim.pow 2)).mul ((h1Sig.pow 2).mul hinv_lim)))).mul
      ((tendsto_const_nhds (x := P.a)).mul hinvA)
    have hab := ha.add hb
    have hlim : Lα * ((1 - v) / 2 - P.μ * P.a ^ 2 * ((1 - v) / 2) ^ 2 * 0 ^ 2) * (P.a * 1) +
        Lβ * (-(1 / 2) - P.μ * P.a ^ 2 * ((1 - v) / 2) * (0 * 0) -
          P.μ * P.a ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) ^ 2 * (0 ^ 2 * 0)) * (P.a * 1) =
        Lα * ((1 - v) / 2) * P.a + Lβ * (-1 / 2) * P.a := by ring
    rw [hlim] at hab
    refine hab.congr' ?_
    filter_upwards [hne] with q ⟨hq, hA_ne, _, hSig_ne, _, _, _⟩
    simp only [mpGramDu, mpGramDt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hq, hA_ne, hSig_ne]
  have hE22_b : Tendsto (fun q : ℝ × Plane =>
      let uc := P.mid + wCoord P.h (location q)
      let t := tCoord P.h (location q)
      (α q * mpGramDu P.μ P.a P.b uc t 2 2 + β q * mpGramDt P.μ P.a P.b uc t 2 2) * (P.b / mpB P.b uc))
      (sector u v) (𝓝 (Lα * ((1 + v) / 2) * P.b + Lβ * (1 / 2) * P.b)) := by
    have ha := (hα.mul (hC_lim.sub (((tendsto_const_nhds (x := P.μ * P.b ^ 2)).mul (hC_lim.pow 2)).mul (h1Sig.pow 2)))).mul
      ((tendsto_const_nhds (x := P.b)).mul hinvB)
    have hb := (hβ.mul (((hB_lim.div_const 2)).add
      (((tendsto_const_nhds (x := P.μ * P.b ^ 2)).mul hC_lim).mul (h1Sig.mul hinv_lim)) |>.sub
      (((tendsto_const_nhds (x := P.μ * P.b ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2))).mul (hC_lim.pow 2)).mul ((h1Sig.pow 2).mul hinv_lim)))).mul
      ((tendsto_const_nhds (x := P.b)).mul hinvB)
    have hab := ha.add hb
    have hlim : Lα * ((1 + v) / 2 - P.μ * P.b ^ 2 * ((1 + v) / 2) ^ 2 * 0 ^ 2) * (P.b * 1) +
        Lβ * (1 / 2 + P.μ * P.b ^ 2 * ((1 + v) / 2) * (0 * 0) -
          P.μ * P.b ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 + v) / 2) ^ 2 * (0 ^ 2 * 0)) * (P.b * 1) =
        Lα * ((1 + v) / 2) * P.b + Lβ * (1 / 2) * P.b := by ring
    rw [hlim] at hab
    refine hab.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, hB_ne, hSig_ne, _, _, _⟩
    simp only [mpGramDu, mpGramDt, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hq, hB_ne, hSig_ne]
  have hwa : Tendsto (fun q : ℝ × Plane => P.a / mpA P.a (P.mid + wCoord P.h (location q))) (sector u v) (𝓝 0) := by
    have h1 := (hc_lim P.a).mul hinvA; rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with q ⟨hq, hA_ne, _, _, _, _, _⟩
    field_simp [hq, hA_ne]
  have hwb : Tendsto (fun q : ℝ × Plane => P.b / mpB P.b (P.mid + wCoord P.h (location q))) (sector u v) (𝓝 0) := by
    have h1 := (hc_lim P.b).mul hinvB; rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, hB_ne, _, _, _, _⟩
    field_simp [hq, hB_ne]
  fin_cases i <;> simp only [fin3_0, fin3_1, fin3_2]
  · refine ⟨0, ?_⟩
    have h := (hE00.add (hE01.mul hwa)).add (hE02.mul hwb)
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards with q
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one]
  · refine ⟨Lα * ((1 - v) / 2) * P.a + Lβ * (-1 / 2) * P.a, ?_⟩
    have h := (hE01.add hE11_a).add (hE12.mul hwb)
    simp only [zero_add, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards with q
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one]
    have hs1 : mpGramDu P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 1 0 =
        mpGramDu P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 0 1 := by simp [mpGramDu]
    have hs2 : mpGramDt P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 1 0 =
        mpGramDt P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 0 1 := by simp [mpGramDt]
    rw [hs1, hs2]
  · refine ⟨Lα * ((1 + v) / 2) * P.b + Lβ * (1 / 2) * P.b, ?_⟩
    have h := (hE02.add (hE12.mul hwa)).add hE22_b
    simp only [zero_add, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards with q
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one]
    have hs1 : mpGramDu P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 2 0 =
        mpGramDu P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 0 2 := by simp [mpGramDu]
    have hs2 : mpGramDt P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 2 0 =
        mpGramDt P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 0 2 := by simp [mpGramDt]
    have hs3 : mpGramDu P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 2 1 =
        mpGramDu P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 1 2 := by simp [mpGramDu]
    have hs4 : mpGramDt P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 2 1 =
        mpGramDt P.μ P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) 1 2 := by simp [mpGramDt]
    rw [hs1, hs2, hs3, hs4]

/-- Generic current limit for both `U` and `V` of Myers–Perry!
Given `(α, β, γ₁, γ₂)` with `α/R → Lα`, `β → Lβ`, `γ₁ → Lγ₁`, `γ₂ → Lγ₂`,
the scaled current converges to `diagonal ![0, Lα + Lγ₁ * (-1/2), Lα + Lγ₂ * (1/2)]`. -/
private theorem mp_sector_current_generic (P : MPParams) {u v Lα Lβ Lγ₁ Lγ₂ : ℝ}
    (huv : u ^ 2 + v ^ 2 = 1)
    {α β γ₁ γ₂ : ℝ × Plane → ℝ}
    (hα : Tendsto (fun q => α q / q.1) (sector u v) (𝓝 Lα))
    (hβ : Tendsto β (sector u v) (𝓝 Lβ))
    (hγ₁ : Tendsto γ₁ (sector u v) (𝓝 Lγ₁))
    (hγ₂ : Tendsto γ₂ (sector u v) (𝓝 Lγ₂)) :
    Tendsto (fun q : ℝ × Plane =>
      let p := location q
      let uc := P.mid + wCoord P.h p
      let t := tCoord P.h p
      let A := mpA P.a uc
      let B := mpB P.b uc
      let Sig := mpSigma P.a P.b uc t
      let Δ := mpDelta P.μ P.a P.b uc
      let Gu := mpGramDu P.μ P.a P.b uc t
      let Gt := mpGramDt P.μ P.a P.b uc t
      let Gu1 := mpGramDuCol1 P.μ P.a P.b uc t
      let Gu2 := mpGramDuCol2 P.μ P.a P.b uc t
      let wv : Vec := ![1, P.a / A, P.b / B]
      let c := P.μ * A * B / (Sig * Δ)
      currentScale q.1 (fun i j =>
        let dterm : ℝ := match j with
          | 0 => -(α q * Gu i 0 + β q * Gt i 0)
          | 1 => (α q / A) * Gu1 i + (γ₁ q / A) * Gt i 1
          | 2 => (α q / B) * Gu2 i + (γ₂ q / B) * Gt i 2
        dterm + -(c * (∑ k : Fin 3, (α q * Gu i k + β q * Gt i k) * wv k) * wv j)))
      (sector u v) (𝓝 (diagonal ![0, Lα - Lγ₁ / 2, Lα + Lγ₂ / 2])) := by
  obtain ⟨_, hA_lim, hB_lim, hSig_lim, hΔ_lim, hS_lim, hC_lim⟩ := mp_sector_scalars P huv
  have hinv_lim : Tendsto (fun q : ℝ × Plane => (1 : ℝ) / q.1) (sector u v) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_fst
  have hc_lim (c : ℝ) : Tendsto (fun q : ℝ × Plane => c / q.1) (sector u v) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_fst
  have hinvSig : Tendsto (fun q : ℝ × Plane =>
      q.1 / mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hSig_lim.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hinvA : Tendsto (fun q : ℝ × Plane => q.1 / mpA P.a (P.mid + wCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hA_lim.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hinvB : Tendsto (fun q : ℝ × Plane => q.1 / mpB P.b (P.mid + wCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hB_lim.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hinvΔ : Tendsto (fun q : ℝ × Plane => q.1 ^ 2 / mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hΔ_lim.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hne := mp_sector_ne_zero P huv
  have h1Sig : Tendsto (fun q : ℝ × Plane =>
      1 / mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)))
      (sector u v) (𝓝 0) := by
    have h1 := hinv_lim.mul hinvSig; rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
    field_simp [hq, hSig_ne]
  have hR_c : Tendsto (fun q : ℝ × Plane =>
      q.1 * (P.μ * mpA P.a (P.mid + wCoord P.h (location q)) * mpB P.b (P.mid + wCoord P.h (location q)) /
        (mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)) *
          mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)))))
      (sector u v) (𝓝 P.μ) := by
    have h1 := (((tendsto_const_nhds (x := P.μ)).mul hA_lim).mul hB_lim).mul (hinvSig.mul hinvΔ)
    simp only [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, hΔ_ne, _, _⟩
    field_simp [hq, hSig_ne, hΔ_ne]
  rw [tendsto_mat_iff]; intro i j
  have hrt : Tendsto (fun q : ℝ × Plane =>
      let p := location q
      let uc := P.mid + wCoord P.h p
      let t := tCoord P.h p
      let wv : Vec := ![1, P.a / mpA P.a uc, P.b / mpB P.b uc]
      let c := P.μ * mpA P.a uc * mpB P.b uc / (mpSigma P.a P.b uc t * mpDelta P.μ P.a P.b uc)
      let rterm := -(c * (∑ k : Fin 3, (α q * mpGramDu P.μ P.a P.b uc t i k +
        β q * mpGramDt P.μ P.a P.b uc t i k) * wv k) * wv j)
      if i ≠ j ∧ j ≠ 0 then q.1 * rterm else rterm) (sector u v) (𝓝 0) := by
    obtain ⟨L, hL⟩ := mp_sector_rvec_generic P huv hα hβ i
    by_cases hcond : i ≠ j ∧ j ≠ 0
    · fin_cases j <;> simp only [fin3_0, fin3_1, fin3_2] at hcond ⊢
      · exact absurd rfl hcond.2
      · have h1 := ((hR_c.mul hL).mul ((hc_lim P.a).mul hinvA)).neg
        have h0 : -(P.μ * L * (0 * 1)) = 0 := by ring
        rw [h0] at h1
        refine h1.congr' ?_
        filter_upwards [hne] with q ⟨hq, hA_ne, _, hSig_ne, hΔ_ne, _, _⟩
        dsimp only
        split_ifs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hq, hA_ne, hSig_ne, hΔ_ne]
      · have h1 := ((hR_c.mul hL).mul ((hc_lim P.b).mul hinvB)).neg
        have h0 : -(P.μ * L * (0 * 1)) = 0 := by ring
        rw [h0] at h1
        refine h1.congr' ?_
        filter_upwards [hne] with q ⟨hq, _, hB_ne, hSig_ne, hΔ_ne, _, _⟩
        dsimp only
        split_ifs
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hq, hB_ne, hSig_ne, hΔ_ne]
    · have hwv_lim : ∃ M : ℝ, Tendsto (fun q : ℝ × Plane =>
          (![(1 : ℝ), P.a / mpA P.a (P.mid + wCoord P.h (location q)),
            P.b / mpB P.b (P.mid + wCoord P.h (location q))] : Vec) j) (sector u v) (𝓝 M) := by
        fin_cases j <;> simp only [fin3_0, fin3_1, fin3_2]
        · exact ⟨1, tendsto_const_nhds⟩
        · exact ⟨0, by
            have h1 := (hc_lim P.a).mul hinvA; rw [zero_mul] at h1
            refine h1.congr' ?_
            filter_upwards [hne] with q ⟨hq, hA_ne, _, _, _, _, _⟩
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hq, hA_ne]⟩
        · exact ⟨0, by
            have h1 := (hc_lim P.b).mul hinvB; rw [zero_mul] at h1
            refine h1.congr' ?_
            filter_upwards [hne] with q ⟨hq, _, hB_ne, _, _, _, _⟩
            simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            field_simp [hq, hB_ne]⟩
      obtain ⟨M, hM⟩ := hwv_lim
      have h1 := (((hR_c.mul hinv_lim).mul hL).mul hM).neg
      have h0 : -(P.μ * 0 * L * M) = 0 := by ring
      rw [h0] at h1
      refine h1.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, _, _⟩
      dsimp only
      simp only [hcond, ↓reduceIte]
      field_simp [hq]
  suffices hd : Tendsto (fun q : ℝ × Plane =>
      let p := location q
      let uc := P.mid + wCoord P.h p
      let t := tCoord P.h p
      let A := mpA P.a uc
      let B := mpB P.b uc
      let dterm : ℝ := match j with
        | 0 => -(α q * mpGramDu P.μ P.a P.b uc t i 0 + β q * mpGramDt P.μ P.a P.b uc t i 0)
        | 1 => (α q / A) * mpGramDuCol1 P.μ P.a P.b uc t i + (γ₁ q / A) * mpGramDt P.μ P.a P.b uc t i 1
        | 2 => (α q / B) * mpGramDuCol2 P.μ P.a P.b uc t i + (γ₂ q / B) * mpGramDt P.μ P.a P.b uc t i 2
      if i ≠ j ∧ j ≠ 0 then q.1 * dterm else dterm)
      (sector u v) (𝓝 ((diagonal ![0, Lα - Lγ₁ / 2, Lα + Lγ₂ / 2] : Mat) i j)) by
    have hsum := hd.add hrt
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards with q
    fin_cases j <;> simp only [fin3_0, fin3_1, fin3_2, currentScale] <;> split_ifs <;> ring
  fin_cases i <;> fin_cases j <;>
    simp only [fin3_0, fin3_1, fin3_2, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false,
      and_self, and_false, false_and, not_true_eq_false, not_false_eq_true, ne_eq,
      mpGramDu, mpGramDt, mpGramDuCol1, mpGramDuCol2, Matrix.of_apply, Matrix.cons_val',
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  · have ha := hα.mul ((tendsto_const_nhds (x := -P.μ)).mul (hinvSig.mul h1Sig))
    have hb := hβ.mul ((tendsto_const_nhds (x := -(P.μ * ((P.a ^ 2 - P.b ^ 2) / 2)))).mul (h1Sig.pow 2))
    have h := (ha.add hb).neg
    have h0 : -(Lα * (-P.μ * (1 * 0)) + Lβ * (-(P.μ * ((P.a ^ 2 - P.b ^ 2) / 2)) * 0 ^ 2)) = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩; field_simp [hq, hSig_ne]
  · have ha := (hα.mul hinvA).mul ((tendsto_const_nhds (x := P.μ * P.a)).mul (hinvSig.mul h1Sig))
    have hb := (hγ₁.mul hinvA).mul (((tendsto_const_nhds (x := P.μ * P.a / 2)).mul h1Sig).add
      (((tendsto_const_nhds (x := P.μ * P.a * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hS_lim).mul (h1Sig.pow 2)))
    have h := ha.add hb
    have h0 : Lα * 1 * (P.μ * P.a * (1 * 0)) +
        Lγ₁ * 1 * (P.μ * P.a / 2 * 0 + P.μ * P.a * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) * 0 ^ 2) = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, hA_ne, _, hSig_ne, _, _, _⟩; field_simp [hq, hA_ne, hSig_ne]
  · have ha := (hα.mul hinvB).mul ((tendsto_const_nhds (x := P.μ * P.b)).mul (hinvSig.mul h1Sig))
    have hb := (hγ₂.mul hinvB).mul (((tendsto_const_nhds (x := -(P.μ * P.b / 2))).mul h1Sig).add
      (((tendsto_const_nhds (x := P.μ * P.b * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hC_lim).mul (h1Sig.pow 2)))
    have h := ha.add hb
    have h0 : Lα * 1 * (P.μ * P.b * (1 * 0)) +
        Lγ₂ * 1 * (-(P.μ * P.b / 2) * 0 + P.μ * P.b * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 + v) / 2) * 0 ^ 2) = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, hB_ne, hSig_ne, _, _, _⟩; field_simp [hq, hB_ne, hSig_ne]
  · have ha := hα.mul (((tendsto_const_nhds (x := P.μ * P.a)).mul hS_lim).mul (hinvSig.mul h1Sig))
    have hb := hβ.mul (((tendsto_const_nhds (x := P.μ * P.a / 2)).mul h1Sig).add
      (((tendsto_const_nhds (x := P.μ * P.a * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hS_lim).mul (h1Sig.pow 2)))
    have h := (ha.add hb).neg
    have h0 : -(Lα * (P.μ * P.a * ((1 - v) / 2) * (1 * 0)) +
        Lβ * (P.μ * P.a / 2 * 0 + P.μ * P.a * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) * 0 ^ 2)) = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩; field_simp [hq, hSig_ne]
  · have ha := (hα.mul hinvA).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := P.μ * P.a ^ 2)).mul hS_lim).mul (h1Sig.pow 2)))
    have hb := (hγ₁.mul hinvA).mul
      (((hA_lim.div_const 2).neg).sub (((tendsto_const_nhds (x := P.μ * P.a ^ 2)).mul hS_lim).mul (h1Sig.mul hinv_lim)) |>.sub
        (((tendsto_const_nhds (x := P.μ * P.a ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2))).mul (hS_lim.pow 2)).mul ((h1Sig.pow 2).mul hinv_lim)))
    have h := ha.add hb
    have hlim : Lα * 1 * (1 - P.μ * P.a ^ 2 * ((1 - v) / 2) * 0 ^ 2) +
        Lγ₁ * 1 * (-(1 / 2) - P.μ * P.a ^ 2 * ((1 - v) / 2) * (0 * 0) -
          P.μ * P.a ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) ^ 2 * (0 ^ 2 * 0)) = Lα - Lγ₁ / 2 := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, hA_ne, _, hSig_ne, _, _, _⟩; field_simp [hq, hA_ne, hSig_ne]
  · have ha := (hα.mul hinvB).mul (((tendsto_const_nhds (x := -(P.μ * P.a * P.b))).mul hS_lim).mul (hinvSig.mul h1Sig))
    have hb := (hγ₂.mul hinvB).mul
      ((((tendsto_const_nhds (x := P.μ * P.a * P.b / 2)).mul (hS_lim.sub hC_lim)).mul h1Sig).sub
        (((((tendsto_const_nhds (x := P.μ * P.a * P.b * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hS_lim).mul hC_lim)).mul (h1Sig.pow 2)))
    have h := ha.add hb
    have h0 : Lα * 1 * (-(P.μ * P.a * P.b) * ((1 - v) / 2) * (1 * 0)) +
        Lγ₂ * 1 * (P.μ * P.a * P.b / 2 * ((1 - v) / 2 - (1 + v) / 2) * 0 -
          P.μ * P.a * P.b * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) * ((1 + v) / 2) * 0 ^ 2) = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, hB_ne, hSig_ne, _, _, _⟩; field_simp [hq, hB_ne, hSig_ne]
  · have ha := hα.mul (((tendsto_const_nhds (x := P.μ * P.b)).mul hC_lim).mul (hinvSig.mul h1Sig))
    have hb := hβ.mul (((tendsto_const_nhds (x := -(P.μ * P.b / 2))).mul h1Sig).add
      (((tendsto_const_nhds (x := P.μ * P.b * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hC_lim).mul (h1Sig.pow 2)))
    have h := (ha.add hb).neg
    have h0 : -(Lα * (P.μ * P.b * ((1 + v) / 2) * (1 * 0)) +
        Lβ * (-(P.μ * P.b / 2) * 0 + P.μ * P.b * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 + v) / 2) * 0 ^ 2)) = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩; field_simp [hq, hSig_ne]
  · have ha := (hα.mul hinvA).mul (((tendsto_const_nhds (x := -(P.μ * P.a * P.b))).mul hC_lim).mul (hinvSig.mul h1Sig))
    have hb := (hγ₁.mul hinvA).mul
      ((((tendsto_const_nhds (x := P.μ * P.a * P.b / 2)).mul (hS_lim.sub hC_lim)).mul h1Sig).sub
        (((((tendsto_const_nhds (x := P.μ * P.a * P.b * ((P.a ^ 2 - P.b ^ 2) / 2))).mul hS_lim).mul hC_lim)).mul (h1Sig.pow 2)))
    have h := ha.add hb
    have h0 : Lα * 1 * (-(P.μ * P.a * P.b) * ((1 + v) / 2) * (1 * 0)) +
        Lγ₁ * 1 * (P.μ * P.a * P.b / 2 * ((1 - v) / 2 - (1 + v) / 2) * 0 -
          P.μ * P.a * P.b * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 - v) / 2) * ((1 + v) / 2) * 0 ^ 2) = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, hA_ne, _, hSig_ne, _, _, _⟩; field_simp [hq, hA_ne, hSig_ne]
  · have ha := (hα.mul hinvB).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := P.μ * P.b ^ 2)).mul hC_lim).mul (h1Sig.pow 2)))
    have hb := (hγ₂.mul hinvB).mul
      (((hB_lim.div_const 2)).add (((tendsto_const_nhds (x := P.μ * P.b ^ 2)).mul hC_lim).mul (h1Sig.mul hinv_lim)) |>.sub
        (((tendsto_const_nhds (x := P.μ * P.b ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2))).mul (hC_lim.pow 2)).mul ((h1Sig.pow 2).mul hinv_lim)))
    have h := ha.add hb
    have hlim : Lα * 1 * (1 - P.μ * P.b ^ 2 * ((1 + v) / 2) * 0 ^ 2) +
        Lγ₂ * 1 * (1 / 2 + P.μ * P.b ^ 2 * ((1 + v) / 2) * (0 * 0) -
          P.μ * P.b ^ 2 * ((P.a ^ 2 - P.b ^ 2) / 2) * ((1 + v) / 2) ^ 2 * (0 ^ 2 * 0)) = Lα + Lγ₂ / 2 := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, hB_ne, hSig_ne, _, _, _⟩; field_simp [hq, hB_ne, hSig_ne]

/-- General 5D Myers–Perry (subextremal or regular extremal, arbitrary unequal or
oppositely signed spins) satisfies `Weyl.Asymptotic`. -/
theorem mpWeyl_asymptotic (P : MPParams) : (mpWeyl P).Asymptotic := by
  intro u v _ huv
  obtain ⟨_, hA, hB, hSig, hΔ, hS, hC⟩ := mp_sector_scalars P huv
  have hw := sector_wCoord_div P.h huv
  have hr0 := sector_rad_div 0 huv
  have hrh := sector_rad_div P.h huv
  have hy := sector_fst_div u v
  have ht := sector_tCoord P.h huv
  have hinv_lim : Tendsto (fun q : ℝ × Plane => (1 : ℝ) / q.1) (sector u v) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_fst
  have hinvSig : Tendsto (fun q : ℝ × Plane =>
      q.1 / mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)))
      (sector u v) (𝓝 1) := by
    have h1 := hSig.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr' (Eventually.of_forall fun q => inv_div _ _)
  have hne := mp_sector_ne_zero P huv
  have h1Sig : Tendsto (fun q : ℝ × Plane =>
      1 / mpSigma P.a P.b (P.mid + wCoord P.h (location q)) (tCoord P.h (location q)))
      (sector u v) (𝓝 0) := by
    have h1 := hinv_lim.mul hinvSig; rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
    field_simp [hq, hSig_ne]
  have hrad_inv : Tendsto (fun q : ℝ × Plane =>
      q.1 ^ 2 / (rad 0 (location q) * rad P.h (location q))) (sector u v) (𝓝 1) := by
    have h1 := (hr0.mul hrh).inv₀ (by norm_num : (1 : ℝ) * 1 ≠ 0)
    norm_num at h1
    refine h1.congr' ?_
    filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
    field_simp [hq, hr0_ne, hrh_ne]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: metricScale of mpGram
    rw [tendsto_mat_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fin3_0, fin3_1, fin3_2, metricScale, mpWeyl, mpGram, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.head_fin_const, ite_true, ite_false, and_self, and_false, false_and,
        not_true_eq_false, not_false_eq_true,
        ne_eq, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    · have h := (tendsto_const_nhds (x := (-1 : ℝ))).add
        ((tendsto_const_nhds (x := P.μ)).mul h1Sig)
      simp only [mul_zero, add_zero] at h
      refine h.congr' (Eventually.of_forall fun q => by ring)
    · have h := (((tendsto_const_nhds (x := -(P.μ * P.a))).mul hS).mul h1Sig)
      simp only [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun q => by ring)
    · have h := (((tendsto_const_nhds (x := -(P.μ * P.b))).mul hC).mul h1Sig)
      simp only [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun q => by ring)
    · have h := (((tendsto_const_nhds (x := -(P.μ * P.a))).mul hS).mul h1Sig)
      simp only [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun q => by ring)
    · have h := (hA.mul hS).add
        ((((tendsto_const_nhds (x := P.μ * P.a ^ 2)).mul (hS.pow 2)).mul h1Sig).mul hinv_lim)
      simp only [one_mul, mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
      field_simp [hq, hSig_ne]
    · have h := ((((tendsto_const_nhds (x := P.μ * P.a * P.b)).mul hS).mul hC).mul h1Sig)
      simp only [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun q => by ring)
    · have h := (((tendsto_const_nhds (x := -(P.μ * P.b))).mul hC).mul h1Sig)
      simp only [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun q => by ring)
    · have h := ((((tendsto_const_nhds (x := P.μ * P.a * P.b)).mul hS).mul hC).mul h1Sig)
      simp only [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun q => by ring)
    · have h := (hB.mul hC).add
        ((((tendsto_const_nhds (x := P.μ * P.b ^ 2)).mul (hC.pow 2)).mul h1Sig).mul hinv_lim)
      simp only [one_mul, mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, hSig_ne, _, _, _⟩
      field_simp [hq, hSig_ne]
  · -- Part 2: currentScale of mpCurrentU
    have hα : Tendsto (fun q : ℝ × Plane =>
        ((location q).1 ^ 2 * wCoord P.h (location q) /
          (rad 0 (location q) * rad P.h (location q))) / q.1)
        (sector u v) (𝓝 (u ^ 2)) := by
      have h := ((hy.pow 2).mul hw).mul hrad_inv
      simp only [mul_one] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hβ : Tendsto (fun q : ℝ × Plane =>
        -((location q).1 ^ 2 * tCoord P.h (location q) /
          (rad 0 (location q) * rad P.h (location q))))
        (sector u v) (𝓝 (-(u ^ 2 * v))) := by
      have h := (((hy.pow 2).mul ht).mul hrad_inv).neg
      simp only [mul_one] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hγ₁ : Tendsto (fun q : ℝ × Plane =>
        -(4 * mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)) *
          mpC (tCoord P.h (location q)) * tCoord P.h (location q) /
          (rad 0 (location q) * rad P.h (location q))))
        (sector u v) (𝓝 (-2 * (1 + v) * v)) := by
      have h := (((((tendsto_const_nhds (x := (4 : ℝ))).mul hΔ).mul hC).mul ht).mul hrad_inv).neg
      have hval : -(4 * 1 * ((1 + v) / 2) * v * 1) = -2 * (1 + v) * v := by ring
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hγ₂ : Tendsto (fun q : ℝ × Plane =>
        -(4 * mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)) *
          mpS (tCoord P.h (location q)) * tCoord P.h (location q) /
          (rad 0 (location q) * rad P.h (location q))))
        (sector u v) (𝓝 (-2 * (1 - v) * v)) := by
      have h := (((((tendsto_const_nhds (x := (4 : ℝ))).mul hΔ).mul hS).mul ht).mul hrad_inv).neg
      have hval : -(4 * 1 * ((1 - v) / 2) * v * 1) = -2 * (1 - v) * v := by ring
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hU := mp_sector_current_generic P huv hα hβ hγ₁ hγ₂
    have h1 : u ^ 2 - (-2 * (1 + v) * v) / 2 = 1 + v := by nlinarith
    have h2 : u ^ 2 + (-2 * (1 - v) * v) / 2 = 1 - v := by nlinarith
    rw [h1, h2] at hU
    exact hU
  · -- Part 3: currentScale of mpCurrentV
    have hα : Tendsto (fun q : ℝ × Plane =>
        ((location q).1 * mpDelta P.μ P.a P.b (P.mid + wCoord P.h (location q)) *
          tCoord P.h (location q) /
          (rad 0 (location q) * rad P.h (location q))) / q.1)
        (sector u v) (𝓝 (u * v)) := by
      have h := ((hy.mul hΔ).mul ht).mul hrad_inv
      simp only [mul_one] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hβ : Tendsto (fun q : ℝ × Plane =>
        (location q).1 * wCoord P.h (location q) * (1 - tCoord P.h (location q) ^ 2) /
          (rad 0 (location q) * rad P.h (location q)))
        (sector u v) (𝓝 (u * (1 - v ^ 2))) := by
      have h := ((hy.mul hw).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2))).mul hrad_inv
      simp only [mul_one] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hγ₁ : Tendsto (fun q : ℝ × Plane =>
        4 * (location q).1 * wCoord P.h (location q) * mpC (tCoord P.h (location q)) /
          (rad 0 (location q) * rad P.h (location q)))
        (sector u v) (𝓝 (2 * u * (1 + v))) := by
      have h := ((((tendsto_const_nhds (x := (4 : ℝ))).mul hy).mul hw).mul hC).mul hrad_inv
      have hval : 4 * u * 1 * ((1 + v) / 2) * 1 = 2 * u * (1 + v) := by ring
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hγ₂ : Tendsto (fun q : ℝ × Plane =>
        4 * (location q).1 * wCoord P.h (location q) * mpS (tCoord P.h (location q)) /
          (rad 0 (location q) * rad P.h (location q)))
        (sector u v) (𝓝 (2 * u * (1 - v))) := by
      have h := ((((tendsto_const_nhds (x := (4 : ℝ))).mul hy).mul hw).mul hS).mul hrad_inv
      have hval : 4 * u * 1 * ((1 - v) / 2) * 1 = 2 * u * (1 - v) := by ring
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [hne] with q ⟨hq, _, _, _, _, hr0_ne, hrh_ne⟩
      field_simp [hq, hr0_ne, hrh_ne]
    have hV := mp_sector_current_generic P huv hα hβ hγ₁ hγ₂
    have h1 : u * v - 2 * u * (1 + v) / 2 = -u := by ring
    have h2 : u * v + 2 * u * (1 - v) / 2 = u := by ring
    rw [h1, h2] at hV
    exact hV

/-- Outer standard axes `(0, 1)` on the left and `(1, 0)` on the right for general
5D Myers–Perry (subextremal or extremal). -/
theorem mpWeyl_outer_standard (P : MPParams) (d : End) {x₀ : ℝ} {u : ℤ × ℤ}
    (hprim : Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2))
    (hker : ∀ x : ℝ, (d = .left → x < x₀) → (d = .right → x₀ < x) →
      (mpWeyl P).g (0, x) *ᵥ rotation u = 0) :
    u = d.standard :=
  outer_rod_standard_of_asymptotic (mpWeyl_asymptotic P) d u hprim
    ⟨|x₀|, fun R hR => hker (d.sign * R)
      (fun hd => by subst hd; simp only [End.sign]; linarith [neg_le_abs x₀])
      (fun hd => by subst hd; simp only [End.sign]; linarith [le_abs_self x₀])⟩

/-! ## Section 4: §13.3 Pomeransky–Sen'kov Doubly Spinning Ring Algebraic Witness Checks -/

/-- Pomeransky–Sen'kov doubled canonical `x` coordinate in ring coordinates `(X, Y)`. -/
def psX (k lam nu X Y : ℝ) : ℝ :=
  2 * k ^ 2 * (1 - X * Y) * (2 + lam * (X + Y) + 2 * nu * X * Y) /
    ((X - Y) ^ 2 * (1 - nu))

/-- Pomeransky–Sen'kov exterior horizon root `Y_h = (-λ + √(λ² - 4ν)) / (2ν)`. -/
def psYh (lam nu : ℝ) : ℝ := (-lam + Real.sqrt (lam ^ 2 - 4 * nu)) / (2 * nu)

/-- §13.3 horizon rod length check:
`psX(1, Y_h) - psX(-1, Y_h) = 4 k² √(λ² - 4ν) / (1 - ν)`. -/
theorem ps_horizon_length {k lam nu : ℝ} (hnu0 : 0 < nu) (hnu1 : nu < 1)
    (hlam_lo : 2 * Real.sqrt nu ≤ lam) (hlam_hi : lam < 1 + nu) :
    psX k lam nu 1 (psYh lam nu) - psX k lam nu (-1) (psYh lam nu) =
      4 * k ^ 2 * Real.sqrt (lam ^ 2 - 4 * nu) / (1 - nu) := by
  have hdisc : 4 * nu ≤ lam ^ 2 := by
    have hsq := mul_self_le_mul_self (by positivity) hlam_lo
    have hr : (2 * Real.sqrt nu) * (2 * Real.sqrt nu) = 4 * nu := by
      have := Real.mul_self_sqrt hnu0.le; linarith
    nlinarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  set s := Real.sqrt (lam ^ 2 - 4 * nu) with hs_def
  set Y := psYh lam nu with hY_def
  have hs_sq : s ^ 2 = lam ^ 2 - 4 * nu := Real.sq_sqrt (by linarith)
  have h1nu : 1 - nu ≠ 0 := by linarith
  have h2nuY : 2 * nu * Y + lam = s := by
    rw [hY_def, psYh, ← hs_def]; field_simp [hnu0.ne']; ring
  have hquad : nu * Y ^ 2 + lam * Y + 1 = 0 := by
    have h1 : (2 * nu * Y + lam) ^ 2 = s ^ 2 := by rw [h2nuY]
    rw [hs_sq] at h1
    nlinarith
  have h1mY : 1 - Y ≠ 0 := by
    intro h; have hY1 : Y = 1 := by linarith
    rw [hY1] at hquad; linarith
  have h1pY : 1 + Y ≠ 0 := by
    intro h; have hYm1 : Y = -1 := by linarith
    rw [hYm1] at hquad; linarith
  have h1 : psX k lam nu 1 Y =
      2 * k ^ 2 * (2 + lam * (1 + Y) + 2 * nu * Y) / ((1 - Y) * (1 - nu)) := by
    unfold psX; field_simp [h1mY, h1nu]
  have h2 : psX k lam nu (-1) Y =
      2 * k ^ 2 * (2 + lam * (-1 + Y) - 2 * nu * Y) / ((1 + Y) * (1 - nu)) := by
    unfold psX
    have hm : (-1 - Y) ^ 2 = (1 + Y) ^ 2 := by ring
    rw [hm]; field_simp [h1pY, h1nu]; ring
  rw [h1, h2]
  field_simp [h1mY, h1pY, h1nu]
  have hpoly : 2 * lam * (1 + Y ^ 2) + 4 * (1 + nu) * Y =
      2 * (2 * nu * Y + lam) * (1 - Y ^ 2) + 4 * Y * (nu * Y ^ 2 + lam * Y + 1) := by ring
  rw [h2nuY, hquad] at hpoly
  linear_combination 2 * k ^ 2 * hpoly

/-- §13.3 corner slope check at `(X, Y) = (1, -1)`:
the corner coordinate is `x_* = 2 k²`, the derivatives along `Y = -1, X = 1 - δ` and
`X = 1, Y = -1 - δ` have exact magnitudes `k² P_- / (1 - ν)` and `k² P_+ / (1 - ν)`,
and both side ratios equal `P_+ / P_- = 1 / r_*`. -/
theorem ps_corner_slope_check {k lam nu : ℝ} (hk : k ≠ 0) (hnu1 : nu < 1)
    (hPm : 0 < 1 + nu - lam) (hPp : 0 < 1 + nu + lam) :
    psX k lam nu 1 (-1) = 2 * k ^ 2 ∧
    HasDerivAt (fun δ => psX k lam nu (1 - δ) (-1)) (k ^ 2 * (1 + nu - lam) / (1 - nu)) 0 ∧
    HasDerivAt (fun δ => psX k lam nu 1 (-1 - δ)) (-(k ^ 2 * (1 + nu + lam) / (1 - nu))) 0 ∧
    (k ^ 2 * (1 + nu + lam) / (1 - nu)) / (k ^ 2 * (1 + nu - lam) / (1 - nu)) =
      (1 + nu + lam) / (1 + nu - lam) ∧
    (k ^ 2 * (1 + nu + lam) ^ 2 / ((1 - nu) * (1 + nu - lam))) /
      (k ^ 2 * (1 + nu + lam) / (1 - nu)) = (1 + nu + lam) / (1 + nu - lam) := by
  have h1nu : 1 - nu ≠ 0 := by linarith
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold psX; field_simp [h1nu]; ring
  · have hfn : (fun δ => psX k lam nu (1 - δ) (-1)) =
        fun δ => (2 * k ^ 2 * ((2 - δ) * (2 - 2 * nu + (2 * nu - lam) * δ))) /
          ((2 - δ) ^ 2 * (1 - nu)) := by
      ext δ; unfold psX; congr 1 <;> ring
    rw [hfn]
    have h1 : HasDerivAt (fun δ : ℝ => 2 - δ) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (2 : ℝ)
    have h2 : HasDerivAt (fun δ : ℝ => 2 - 2 * nu + (2 * nu - lam) * δ) (2 * nu - lam) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * nu - lam)).const_add (2 - 2 * nu)
    have hnum := (h1.mul h2).const_mul (2 * k ^ 2)
    have hden := (h1.pow 2).mul_const (1 - nu)
    have hq := hnum.div hden (by positivity : (2 - (0 : ℝ)) ^ 2 * (1 - nu) ≠ 0)
    have hval : ((2 * k ^ 2 * (-1 * (2 - 2 * nu + (2 * nu - lam) * 0) + (2 - 0) * (2 * nu - lam))) *
          ((2 - 0) ^ 2 * (1 - nu)) -
        2 * k ^ 2 * ((2 - 0) * (2 - 2 * nu + (2 * nu - lam) * 0)) *
          (2 * (2 - 0) ^ (2 - 1) * -1 * (1 - nu))) /
        ((2 - 0) ^ 2 * (1 - nu)) ^ 2 = k ^ 2 * (1 + nu - lam) / (1 - nu) := by
      field_simp [h1nu]; ring
    rw [← hval]; exact hq
  · have hfn : (fun δ => psX k lam nu 1 (-1 - δ)) =
        fun δ => (2 * k ^ 2 * ((2 + δ) * (2 - 2 * nu - (2 * nu + lam) * δ))) /
          ((2 + δ) ^ 2 * (1 - nu)) := by
      ext δ; unfold psX; congr 1 <;> ring
    rw [hfn]
    have h1 : HasDerivAt (fun δ : ℝ => 2 + δ) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (2 : ℝ)
    have h2 : HasDerivAt (fun δ : ℝ => 2 - 2 * nu - (2 * nu + lam) * δ) (-(2 * nu + lam)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * nu + lam)).const_sub (2 - 2 * nu)
    have hnum := (h1.mul h2).const_mul (2 * k ^ 2)
    have hden := (h1.pow 2).mul_const (1 - nu)
    have hq := hnum.div hden (by positivity : (2 + (0 : ℝ)) ^ 2 * (1 - nu) ≠ 0)
    have hval : ((2 * k ^ 2 * (1 * (2 - 2 * nu - (2 * nu + lam) * 0) + (2 + 0) * -(2 * nu + lam))) *
          ((2 + 0) ^ 2 * (1 - nu)) -
        2 * k ^ 2 * ((2 + 0) * (2 - 2 * nu - (2 * nu + lam) * 0)) *
          (2 * (2 + 0) ^ (2 - 1) * 1 * (1 - nu))) /
        ((2 + 0) ^ 2 * (1 - nu)) ^ 2 = -(k ^ 2 * (1 + nu + lam) / (1 - nu)) := by
      field_simp [h1nu]; ring
    rw [← hval]; exact hq
  · field_simp [hk2, h1nu, hPm.ne', hPp.ne']
  · field_simp [hk2, h1nu, hPm.ne', hPp.ne']

/-- §13.3 extremal Pomeransky–Sen'kov angular denominator positivity and puncture identities. -/
theorem ps_extremal_puncture_checks {k c₁ X : ℝ} (hk : k ≠ 0) (hc0 : 0 < c₁) (hc1 : c₁ < 1)
    (hX : 1 + c₁ * X ≠ 0) :
    (1 + c₁ ^ 2) * (1 + X ^ 2) + 4 * c₁ * X = (X + c₁) ^ 2 + (1 + c₁ * X) ^ 2 ∧
    0 < (1 + c₁ ^ 2) * (1 + X ^ 2) + 4 * c₁ * X ∧
    1 - ((X + c₁) / (1 + c₁ * X)) ^ 2 = (1 - c₁ ^ 2) * (1 - X ^ 2) / (1 + c₁ * X) ^ 2 ∧
    ((1 - c₁) ^ 2 / (4 * k)) / (4 * k ^ 2 * c₁ ^ 2 / (1 - c₁ ^ 2)) =
      (1 - c₁) ^ 2 * (1 - c₁ ^ 2) / (16 * k ^ 3 * c₁ ^ 2) := by
  have hid : (1 + c₁ ^ 2) * (1 + X ^ 2) + 4 * c₁ * X = (X + c₁) ^ 2 + (1 + c₁ * X) ^ 2 := by ring
  refine ⟨hid, ?_, ?_, ?_⟩
  · rw [hid]; positivity
  · rw [div_pow, one_sub_div (pow_ne_zero 2 hX)]; congr 1; ring
  · have h1c : 1 - c₁ ^ 2 ≠ 0 := by nlinarith
    field_simp [hk, hc0.ne', h1c]; ring

/-! ## Section 5: §13.4 Global Causality and Finite-Time Horizon Non-Reachability -/

/-- §13.4 causal speed bound: completing the square in the angular velocities of a causal curve
with `-s + q_dd v_d² + Q_ang(ω) ≤ 0` and `Q_ang(ω) ≥ 0` yields `q_dd v_d² ≤ s`, and under
`s ≤ C₁ d^j` and `C₂⁻¹ d^(-j) ≤ q_dd` yields `|v_d| ≤ √(C₁ C₂) d^j`. -/
theorem causal_speed_bound {s qdd vd Qang C₁ C₂ d : ℝ} {j : ℕ}
    (hQ : 0 ≤ Qang) (hcausal : -s + qdd * vd ^ 2 + Qang ≤ 0)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hd : 0 < d)
    (hs : s ≤ C₁ * d ^ j) (hq : C₂⁻¹ * d ^ (-(j : ℤ)) ≤ qdd) :
    qdd * vd ^ 2 ≤ s ∧ |vd| ≤ Real.sqrt (C₁ * C₂) * d ^ j := by
  have h1 : qdd * vd ^ 2 ≤ s := by linarith
  refine ⟨h1, ?_⟩
  have hdj : 0 < d ^ j := pow_pos hd j
  have hdjz : d ^ (-(j : ℤ)) = (d ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hq' : (C₂ * d ^ j)⁻¹ ≤ qdd := by
    rw [mul_inv, ← hdjz]; exact hq
  have hsq : vd ^ 2 ≤ (Real.sqrt (C₁ * C₂) * d ^ j) ^ 2 := by
    have hmul : (C₂ * d ^ j)⁻¹ * vd ^ 2 ≤ C₁ * d ^ j :=
      le_trans (mul_le_mul_of_nonneg_right hq' (sq_nonneg vd)) (le_trans h1 hs)
    have hpos : 0 < C₂ * d ^ j := mul_pos hC₂ hdj
    have h2 : vd ^ 2 ≤ (C₁ * d ^ j) * (C₂ * d ^ j) := by
      have := mul_le_mul_of_nonneg_left hmul hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm (C₂ * d ^ j)] at this; exact this
    have h3 : (Real.sqrt (C₁ * C₂) * d ^ j) ^ 2 = (C₁ * C₂) * (d ^ j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₁ hC₂.le)]
    rw [h3]; nlinarith
  have hrhs : 0 ≤ Real.sqrt (C₁ * C₂) * d ^ j := mul_nonneg (Real.sqrt_nonneg _) hdj.le
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg vd]

/-- §13.4 nonextremal (`j = 1`) horizon non-reachability in finite stationary time:
any `C¹` positive radial coordinate `d(t)` with `|d'(t)| ≤ C d(t)` on `[t₀, t₁]` satisfies
`d(t₁) ≥ d(t₀) exp(-C (t₁ - t₀)) > 0`. -/
theorem horizon_unreachable_simple {d : ℝ → ℝ} {C t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁)
    (hd_pos : ∀ t ∈ Icc t₀ t₁, 0 < d t)
    (hd_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ d t)
    (hspeed : ∀ t ∈ Icc t₀ t₁, |deriv d t| ≤ C * d t) :
    0 < d t₀ * Real.exp (-C * (t₁ - t₀)) ∧ d t₀ * Real.exp (-C * (t₁ - t₀)) ≤ d t₁ := by
  let F : ℝ → ℝ := fun t => d t * Real.exp (C * (t - t₀))
  have hF_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivAt F ((deriv d t + C * d t) * Real.exp (C * (t - t₀))) t := by
    intro t ht'
    have hd1 : HasDerivAt d (deriv d t) t := (hd_diff t ht').hasDerivAt
    have he1 : HasDerivAt (fun s => Real.exp (C * (s - t₀))) (Real.exp (C * (t - t₀)) * C) t := by
      have hl : HasDerivAt (fun s => C * (s - t₀)) C t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul C
      exact hl.exp
    convert hd1.mul he1 using 1; ring
  have hF_mono : MonotoneOn F (Icc t₀ t₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
    · exact fun t ht' => (hF_deriv t ht').continuousAt.continuousWithinAt
    · exact fun t ht' => (hF_deriv t (interior_subset ht')).differentiableAt.differentiableWithinAt
    · intro t ht'
      have ht'' := interior_subset ht'
      rw [(hF_deriv t ht'').deriv]
      have h1 : -deriv d t ≤ C * d t := (abs_le.mp (hspeed t ht'')).1 |> fun h => by linarith
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hle : F t₀ ≤ F t₁ := hF_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hF0 : F t₀ = d t₀ := by simp [F]
  rw [hF0] at hle
  have hexp_pos : 0 < Real.exp (-C * (t₁ - t₀)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hle hexp_pos.le
  have hcancel : F t₁ * Real.exp (-C * (t₁ - t₀)) = d t₁ := by
    dsimp [F]
    rw [mul_assoc, ← Real.exp_add]
    have : C * (t₁ - t₀) + -C * (t₁ - t₀) = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  refine ⟨mul_pos (hd_pos t₀ (left_mem_Icc.mpr ht)) hexp_pos, ?_⟩
  rwa [hcancel] at hmul

/-- §13.4 extremal (`j = 2`) horizon non-reachability in finite stationary time:
any `C¹` positive radial coordinate `d(t)` with `|d'(t)| ≤ C d(t)²` on `[t₀, t₁]` satisfies
`d(t₁) ≥ d(t₀) / (1 + C d(t₀) (t₁ - t₀)) > 0`. -/
theorem horizon_unreachable_double {d : ℝ → ℝ} {C t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hC : 0 ≤ C)
    (hd_pos : ∀ t ∈ Icc t₀ t₁, 0 < d t)
    (hd_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ d t)
    (hspeed : ∀ t ∈ Icc t₀ t₁, |deriv d t| ≤ C * d t ^ 2) :
    d t₀ / (1 + C * d t₀ * (t₁ - t₀)) ≤ d t₁ := by
  let G : ℝ → ℝ := fun t => (d t)⁻¹ - C * (t - t₀)
  have hG_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivAt G (-(deriv d t / d t ^ 2) - C) t := by
    intro t ht'
    have hd1 : HasDerivAt d (deriv d t) t := (hd_diff t ht').hasDerivAt
    have hinv : HasDerivAt (fun s => (d s)⁻¹) (-(deriv d t) / d t ^ 2) t :=
      hd1.inv (hd_pos t ht').ne'
    have hl : HasDerivAt (fun s => C * (s - t₀)) C t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul C
    convert hinv.sub hl using 1; ring
  have hG_anti : AntitoneOn G (Icc t₀ t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    · exact fun t ht' => (hG_deriv t ht').continuousAt.continuousWithinAt
    · exact fun t ht' => (hG_deriv t (interior_subset ht')).differentiableAt.differentiableWithinAt
    · intro t ht'
      have ht'' := interior_subset ht'
      rw [(hG_deriv t ht'').deriv]
      have hpos : 0 < d t ^ 2 := sq_pos_of_pos (hd_pos t ht'')
      have h1 : -(C * d t ^ 2) ≤ deriv d t := (abs_le.mp (hspeed t ht'')).1
      have h2 : -C ≤ deriv d t / d t ^ 2 := by
        rw [le_div_iff₀ hpos]; linarith
      linarith
  have hle : G t₁ ≤ G t₀ := hG_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hG0 : G t₀ = (d t₀)⁻¹ := by simp [G]
  rw [hG0] at hle
  have hd0 : 0 < d t₀ := hd_pos t₀ (left_mem_Icc.mpr ht)
  have hd1 : 0 < d t₁ := hd_pos t₁ (right_mem_Icc.mpr ht)
  have hden_pos : 0 < 1 + C * d t₀ * (t₁ - t₀) := by
    have : 0 ≤ C * d t₀ * (t₁ - t₀) := mul_nonneg (mul_nonneg hC hd0.le) (by linarith)
    linarith
  rw [div_le_iff₀ hden_pos]
  have hinv_le : (d t₁)⁻¹ ≤ (d t₀)⁻¹ + C * (t₁ - t₀) := by
    dsimp [G] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right hinv_le (mul_pos hd0 hd1).le
  have hL : (d t₁)⁻¹ * (d t₀ * d t₁) = d t₀ := by field_simp [hd1.ne']
  have hR : ((d t₀)⁻¹ + C * (t₁ - t₀)) * (d t₀ * d t₁) = d t₁ * (1 + C * d t₀ * (t₁ - t₀)) := by
    field_simp [hd0.ne']
  linarith

end

end TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics

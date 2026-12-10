import TruthMines.UnitEquilateralTriangleDensity.PeriodicTorusReduction
import TruthMines.UnitEquilateralTriangleDensity.BesselJZeroBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spectral Dual Upper Bound on `(ℝ / ℤ)²` and `ℝ²`

Formalizes the `O(2) × (ℝ / ℤ)²` averaging and 2D Fourier–Bessel dual method:
1. Full orthogonal group action `orthoAct (σ : Bool) (θ : ℝ) : Plane → Plane` and general
   Euclidean planar isometries `IsPlanarIsometry`, including algebraic criteria from unit complex
   multipliers `(c, s)` with `c² + s² = 1`.
2. `O(2) × Torus2` subset correlation functional `torusSubprob L S pts` as an iterated integral,
   together with permutation invariance and full `E(2)` Euclidean isometry invariance.
3. Exact 2D Fourier–Parseval–Bessel expansion of 2-point correlations:
   `torusSubprob L S [p, q] = d² + ∑'_{n ≠ 0} ‖F̂(n)‖² J₀((2π ‖n‖ / L) dist p q)`
   with `∑'_{n ≠ 0} ‖F̂(n)‖² = d - d²`.
4. Master dual upper bound theorem `volume_torus_le_of_spectral_certificate`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

noncomputable section

open MeasureTheory Set


/-- Optional reflection across the first axis `(x, y) ↦ (x, -y)`. -/
def reflectPlane (σ : Bool) (p : Plane) : Plane :=
  if σ then mkPlane (p 0) (-p 1) else p

/-- Counterclockwise rotation in `Plane = ℝ²` by angle `θ`. -/
def rotatePlane (θ : ℝ) (p : Plane) : Plane :=
  mkPlane (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)

/-- Full orthogonal action `O(2)` parameterized by `(σ : Bool, θ : ℝ)`. -/
def orthoAct (σ : Bool) (θ : ℝ) (p : Plane) : Plane :=
  rotatePlane θ (reflectPlane σ p)

@[simp]
lemma reflectPlane_false (p : Plane) : reflectPlane false p = p := rfl

lemma reflectPlane_add (σ : Bool) (p q : Plane) :
    reflectPlane σ (p + q) = reflectPlane σ p + reflectPlane σ q := by
  cases σ
  · rfl
  · ext i; fin_cases i
    · simp [reflectPlane]
    · simp [reflectPlane]; ring

lemma rotatePlane_add (θ : ℝ) (p q : Plane) :
    rotatePlane θ (p + q) = rotatePlane θ p + rotatePlane θ q := by
  ext i; fin_cases i <;> (simp [rotatePlane]; ring)

lemma orthoAct_add (σ : Bool) (θ : ℝ) (p q : Plane) :
    orthoAct σ θ (p + q) = orthoAct σ θ p + orthoAct σ θ q := by
  simp only [orthoAct, reflectPlane_add, rotatePlane_add]

lemma reflectPlane_sub (σ : Bool) (p q : Plane) :
    reflectPlane σ (p - q) = reflectPlane σ p - reflectPlane σ q := by
  cases σ
  · rfl
  · ext i; fin_cases i
    · simp [reflectPlane]
    · simp [reflectPlane]; ring

lemma rotatePlane_sub (θ : ℝ) (p q : Plane) :
    rotatePlane θ (p - q) = rotatePlane θ p - rotatePlane θ q := by
  ext i; fin_cases i <;> (simp [rotatePlane]; ring)

lemma orthoAct_sub (σ : Bool) (θ : ℝ) (p q : Plane) :
    orthoAct σ θ (p - q) = orthoAct σ θ p - orthoAct σ θ q := by
  simp only [orthoAct, reflectPlane_sub, rotatePlane_sub]

@[simp]
lemma orthoAct_zero (σ : Bool) (θ : ℝ) : orthoAct σ θ 0 = 0 := by
  ext i; fin_cases i <;> cases σ <;> simp [orthoAct, rotatePlane, reflectPlane]

lemma rotatePlane_rotatePlane (θ φ : ℝ) (p : Plane) :
    rotatePlane θ (rotatePlane φ p) = rotatePlane (θ + φ) p := by
  ext i
  fin_cases i <;> (simp [rotatePlane, Real.cos_add, Real.sin_add]; ring)

lemma reflectPlane_reflectPlane (σ₁ σ₂ : Bool) (p : Plane) :
    reflectPlane σ₁ (reflectPlane σ₂ p) = reflectPlane (xor σ₁ σ₂) p := by
  cases σ₁ <;> cases σ₂ <;> ext i <;> fin_cases i <;> simp [reflectPlane]

lemma reflectPlane_true_rotatePlane (φ : ℝ) (p : Plane) :
    reflectPlane true (rotatePlane φ p) = rotatePlane (-φ) (reflectPlane true p) := by
  ext i
  fin_cases i
  · simp [reflectPlane, rotatePlane, Real.cos_neg, Real.sin_neg]
  · simp [reflectPlane, rotatePlane, Real.cos_neg, Real.sin_neg]; ring

lemma orthoAct_orthoAct (σ₁ : Bool) (θ : ℝ) (σ₂ : Bool) (φ : ℝ) (p : Plane) :
    orthoAct σ₁ θ (orthoAct σ₂ φ p) =
      orthoAct (xor σ₁ σ₂) (θ + (if σ₁ then -φ else φ)) p := by
  cases σ₁
  · simp [orthoAct, rotatePlane_rotatePlane]
  · simp only [orthoAct, reflectPlane_true_rotatePlane, reflectPlane_reflectPlane,
      rotatePlane_rotatePlane, ↓reduceIte]

theorem dist_orthoAct (σ : Bool) (θ : ℝ) (p q : Plane) :
    dist (orthoAct σ θ p) (orthoAct σ θ q) = dist p q := by
  have hsq : dist (orthoAct σ θ p) (orthoAct σ θ q) ^ 2 = dist p q ^ 2 := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq θ
    cases σ
    · simp only [orthoAct, reflectPlane_false, rotatePlane, mkPlane_zero, mkPlane_one]
      linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hcs
    · simp only [orthoAct, reflectPlane, ↓reduceIte, rotatePlane, mkPlane_zero, mkPlane_one]
      linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hcs
  have h1 : 0 ≤ dist (orthoAct σ θ p) (orthoAct σ θ q) := dist_nonneg
  have h2 : 0 ≤ dist p q := dist_nonneg
  nlinarith

lemma continuous_orthoAct_theta (σ : Bool) (p : Plane) :
    Continuous (fun θ : ℝ => orthoAct σ θ p) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun θ : ℝ =>
      Real.cos θ * (reflectPlane σ p) 0 - Real.sin θ * (reflectPlane σ p) 1
    fun_prop
  · change Continuous fun θ : ℝ =>
      Real.sin θ * (reflectPlane σ p) 0 + Real.cos θ * (reflectPlane σ p) 1
    fun_prop

/-- General planar Euclidean isometry `p ↦ orthoAct σ₀ φ p + v`. -/
def IsPlanarIsometry (T : Plane → Plane) : Prop :=
  ∃ (σ₀ : Bool) (φ : ℝ) (v : Plane), ∀ p : Plane, T p = orthoAct σ₀ φ p + v

/-- Any planar map `p ↦ (c x ∓ s y, s x ± c y) + v` with `c² + s² = 1` is an `E(2)` isometry. -/
theorem isPlanarIsometry_of_unit_linear {conj : Bool} {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (v : Plane) :
    IsPlanarIsometry (fun p : Plane =>
      mkPlane (c * p 0 - s * (if conj then -p 1 else p 1))
        (s * p 0 + c * (if conj then -p 1 else p 1)) + v) := by
  let z : ℂ := ⟨c, s⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have h : c * c + s * s = 1 := by linear_combination hcs
    rw [h, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let φ : ℝ := Complex.arg z
  have hc : Real.cos φ = c := by
    have h := Complex.cos_arg hz_ne
    dsimp [φ, z] at h; rw [hz_norm, div_one] at h; exact h
  have hs : Real.sin φ = s := by
    have h := Complex.sin_arg z
    dsimp [φ, z] at h; rw [hz_norm, div_one] at h; exact h
  refine ⟨conj, φ, v, fun p => ?_⟩
  cases conj <;> ext i <;> fin_cases i <;>
    simp [orthoAct, rotatePlane, reflectPlane, hc, hs]

/-- Surjectivity of `planeToTorus L` for `L ≠ 0`. -/
lemma planeToTorus_surjective {L : ℝ} (hL : L ≠ 0) :
    Function.Surjective (planeToTorus L) := by
  intro x
  obtain ⟨r₀, hr₀⟩ := Quotient.exists_rep (x 0)
  obtain ⟨r₁, hr₁⟩ := Quotient.exists_rep (x 1)
  refine ⟨mkPlane (r₀ * L) (r₁ * L), ?_⟩
  ext i
  fin_cases i
  · change (((r₀ * L) / L : ℝ) : UnitAddCircle) = x 0
    rw [mul_div_cancel_right₀ r₀ hL]; exact hr₀
  · change (((r₁ * L) / L : ℝ) : UnitAddCircle) = x 1
    rw [mul_div_cancel_right₀ r₁ hL]; exact hr₁

/-- Pointwise product of torus set indicators along a rigid-transformed list of planar points. -/
def torusPointProd (L : ℝ) (S : Set Torus2) (pts : List Plane)
    (σ : Bool) (θ : ℝ) (x : Torus2) : ℝ :=
  (pts.map fun p => S.indicator (1 : Torus2 → ℝ)
    (x + planeToTorus L (orthoAct σ θ p))).prod

/-- `O(2) × Torus2`-averaged simultaneous inclusion probability of `pts`. -/
def torusSubprob (L : ℝ) (S : Set Torus2) (pts : List Plane) : ℝ :=
  (1 / 2 : ℝ) *
    ((1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ x : Torus2, torusPointProd L S pts false θ x) +
     (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ x : Torus2, torusPointProd L S pts true θ x))

/-- Radial 2-point correlation `f_S(r) = torusSubprob L S [0, (r, 0)]` on `Torus2`. -/
def torusRadialCorr (L : ℝ) (S : Set Torus2) (r : ℝ) : ℝ :=
  torusSubprob L S [0, mkPlane r 0]

lemma torusPointProd_bounds (L : ℝ) (S : Set Torus2) (pts : List Plane)
    (σ : Bool) (θ : ℝ) (x : Torus2) :
    0 ≤ torusPointProd L S pts σ θ x ∧ torusPointProd L S pts σ θ x ≤ 1 := by
  unfold torusPointProd
  induction pts with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      have h0 : 0 ≤ S.indicator (1 : Torus2 → ℝ) (x + planeToTorus L (orthoAct σ θ p)) := by
        by_cases hm : x + planeToTorus L (orthoAct σ θ p) ∈ S <;> simp [hm]
      have h1 : S.indicator (1 : Torus2 → ℝ) (x + planeToTorus L (orthoAct σ θ p)) ≤ 1 := by
        by_cases hm : x + planeToTorus L (orthoAct σ θ p) ∈ S <;> simp [hm]
      exact ⟨mul_nonneg h0 ih.1, by nlinarith [ih.1, ih.2]⟩

lemma measurable_torusPointProd_uncurry (L : ℝ) {S : Set Torus2} (hS : MeasurableSet S)
    (pts : List Plane) (σ : Bool) :
    Measurable (fun z : ℝ × Torus2 => torusPointProd L S pts σ z.1 z.2) := by
  induction pts with
  | nil =>
      change Measurable fun _ : ℝ × Torus2 => (1 : ℝ)
      exact measurable_const
  | cons p ps ih =>
      change Measurable fun z : ℝ × Torus2 =>
        S.indicator (1 : Torus2 → ℝ) (z.2 + planeToTorus L (orthoAct σ z.1 p)) *
          torusPointProd L S ps σ z.1 z.2
      have hshift : Measurable (fun z : ℝ × Torus2 =>
          z.2 + planeToTorus L (orthoAct σ z.1 p)) := by
        refine Measurable.of_eval fun i => ?_
        change Measurable fun z : ℝ × Torus2 =>
          z.2 i + (planeToTorus L (orthoAct σ z.1 p)) i
        exact ((measurable_pi_apply i).comp measurable_snd).add
          (((measurable_pi_apply i).comp (measurable_planeToTorus L)).comp
            ((continuous_orthoAct_theta σ p).measurable.comp measurable_fst))
      have hind : Measurable (S.indicator (1 : Torus2 → ℝ)) :=
        measurable_const.indicator hS
      exact (hind.comp hshift).mul ih

lemma integrable_torusPointProd_x (L : ℝ) {S : Set Torus2} (hS : MeasurableSet S)
    (pts : List Plane) (σ : Bool) (θ : ℝ) :
    Integrable (fun x : Torus2 => torusPointProd L S pts σ θ x) := by
  have hm : Measurable (fun x : Torus2 => torusPointProd L S pts σ θ x) := by
    induction pts with
    | nil =>
        change Measurable fun _ : Torus2 => (1 : ℝ)
        exact measurable_const
    | cons p ps ih =>
        change Measurable fun x : Torus2 =>
          S.indicator (1 : Torus2 → ℝ) (x + planeToTorus L (orthoAct σ θ p)) *
            torusPointProd L S ps σ θ x
        exact ((measurable_const.indicator hS).comp (measurable_id.add measurable_const)).mul ih
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  have hb := torusPointProd_bounds L S pts σ θ x
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

lemma intervalIntegrable_inner_torusPointProd (L : ℝ) {S : Set Torus2} (hS : MeasurableSet S)
    (pts : List Plane) (σ : Bool) :
    IntervalIntegrable (fun θ : ℝ => ∫ x : Torus2, torusPointProd L S pts σ θ x)
      volume 0 (2 * Real.pi) := by
  have hsm : StronglyMeasurable (fun θ : ℝ => ∫ x : Torus2, torusPointProd L S pts σ θ x) :=
    (measurable_torusPointProd_uncurry L hS pts σ).stronglyMeasurable.integral_prod_right'
  refine IntegrableOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)
  have hnn : 0 ≤ ∫ x : Torus2, torusPointProd L S pts σ θ x :=
    integral_nonneg fun x => (torusPointProd_bounds L S pts σ θ x).1
  have hle1 : ∫ x : Torus2, torusPointProd L S pts σ θ x ≤ 1 := by
    calc ∫ x : Torus2, torusPointProd L S pts σ θ x
        ≤ ∫ _x : Torus2, (1 : ℝ) :=
          integral_mono (integrable_torusPointProd_x L hS pts σ θ) (integrable_const 1)
            fun x => (torusPointProd_bounds L S pts σ θ x).2
      _ = 1 := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle1

@[simp]
theorem torusSubprob_nil (L : ℝ) (S : Set Torus2) :
    torusSubprob L S [] = 1 := by
  unfold torusSubprob torusPointProd
  have huniv : (volume : Measure Torus2).real univ = 1 := by simp [Measure.real]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [List.map_nil, List.prod_nil, integral_const, huniv, smul_eq_mul,
    intervalIntegral.integral_const, sub_zero]
  field_simp [hpi]
  ring

theorem torusSubprob_singleton (L : ℝ) {S : Set Torus2} (hS : MeasurableSet S) (p : Plane) :
    torusSubprob L S [p] = (volume S).toReal := by
  have hinner : ∀ (σ : Bool) (θ : ℝ),
      (∫ x : Torus2, torusPointProd L S [p] σ θ x) = (volume S).toReal := by
    intro σ θ
    unfold torusPointProd
    simp only [List.map_singleton, List.prod_singleton]
    rw [integral_add_right_eq_self (μ := (volume : Measure Torus2))
      (fun x : Torus2 => S.indicator (1 : Torus2 → ℝ) x)
      (planeToTorus L (orthoAct σ θ p))]
    rw [integral_indicator hS]
    simp [Measure.real]
  unfold torusSubprob
  simp_rw [hinner]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hpi]
  ring

theorem torusSubprob_perm (L : ℝ) (S : Set Torus2) {pts₁ pts₂ : List Plane}
    (hp : pts₁.Perm pts₂) :
    torusSubprob L S pts₁ = torusSubprob L S pts₂ := by
  have hprod : ∀ σ θ x, torusPointProd L S pts₁ σ θ x = torusPointProd L S pts₂ σ θ x := by
    intro σ θ x
    exact (hp.map _).prod_eq
  unfold torusSubprob
  simp_rw [hprod]

/-- Full `E(2)` Euclidean isometry invariance of `torusSubprob`. -/
theorem torusSubprob_map_isometry (L : ℝ) (S : Set Torus2) (pts : List Plane)
    {T : Plane → Plane} (hT : IsPlanarIsometry T) :
    torusSubprob L S (pts.map T) = torusSubprob L S pts := by
  rcases hT with ⟨σ₀, φ, v, hTv⟩
  let G : Bool → ℝ → ℝ := fun σ θ => ∫ x : Torus2, torusPointProd L S pts σ θ x
  have hper : ∀ σ : Bool, Function.Periodic (G σ) (2 * Real.pi) := by
    intro σ θ
    dsimp [G]
    congr 1; ext x
    unfold torusPointProd
    congr 2; ext p
    simp [orthoAct, rotatePlane, Real.cos_periodic θ, Real.sin_periodic θ]
  have hinner_shift : ∀ (σ : Bool) (θ : ℝ),
      (∫ x : Torus2, torusPointProd L S (pts.map T) σ θ x) =
        G (xor σ σ₀) (θ + (if σ then -φ else φ)) := by
    intro σ θ
    have hrew : ∀ x : Torus2,
        torusPointProd L S (pts.map T) σ θ x =
          torusPointProd L S pts (xor σ σ₀) (θ + (if σ then -φ else φ))
            (x + planeToTorus L (orthoAct σ θ v)) := by
      intro x
      unfold torusPointProd
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_apply]
      congr 1
      rw [hTv p, orthoAct_add, orthoAct_orthoAct, planeToTorus_add,
        add_comm (planeToTorus L _) (planeToTorus L (orthoAct σ θ v)), ← add_assoc]
    simp_rw [hrew]
    exact integral_add_right_eq_self (μ := (volume : Measure Torus2))
      (fun y : Torus2 => torusPointProd L S pts (xor σ σ₀) (θ + (if σ then -φ else φ)) y)
      (planeToTorus L (orthoAct σ θ v))
  have htheta : ∀ (σ : Bool),
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ x : Torus2, torusPointProd L S (pts.map T) σ θ x) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), G (xor σ σ₀) θ := by
    intro σ
    simp_rw [hinner_shift σ]
    let δ : ℝ := if σ then -φ else φ
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), G (xor σ σ₀) (θ + δ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), G (xor σ σ₀) θ
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) δ]
    simpa [zero_add] using (hper (xor σ σ₀)).intervalIntegral_add_eq δ 0
  unfold torusSubprob
  rw [htheta false, htheta true]
  cases σ₀
  · simp [G]
  · simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
    dsimp [G]; ring

/-! ### 2D Fourier–Parseval–Bessel Expansion of 2-Point Correlations -/

private lemma fourier_map_add (m : ℤ) (x y : UnitAddCircle) :
    fourier m (x + y) = fourier m x * fourier m y := by
  change (((m • (x + y)).toCircle : ℂ)) = ((m • x).toCircle : ℂ) * ((m • y).toCircle : ℂ)
  rw [smul_add, AddCircle.toCircle_add]
  rfl

private lemma mFourier_map_add (n : Fin 2 → ℤ) (x y : Torus2) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  change (∏ i : Fin 2, fourier (n i) (x i + y i)) =
    (∏ i : Fin 2, fourier (n i) (x i)) * (∏ i : Fin 2, fourier (n i) (y i))
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    fourier_map_add, fourier_map_add]
  ring

private lemma mFourier_neg_left (n : Fin 2 → ℤ) (x : Torus2) :
    UnitAddTorus.mFourier (-n) x = UnitAddTorus.mFourier n (-x) := by
  change (∏ i : Fin 2, ((((-n i) • x i).toCircle : ℂ))) =
    ∏ i : Fin 2, (((n i • (-x i)).toCircle : ℂ))
  congr 1; ext i
  rw [neg_smul, smul_neg]

private lemma mFourier_neg_arg (n : Fin 2 → ℤ) (x : Torus2) :
    UnitAddTorus.mFourier (-n) (-x) = UnitAddTorus.mFourier n x := by
  rw [mFourier_neg_left, neg_neg]

private lemma mFourierCoeff_translate (f : Torus2 → ℂ) (a : Torus2) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => f (x + a)) n =
      UnitAddTorus.mFourier n a * UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [smul_eq_mul]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure Torus2))
    (fun u : Torus2 => UnitAddTorus.mFourier (-n) (u + (-a)) * f u) a
  simp only [add_neg_cancel_right] at hshift
  change (∫ x : Torus2, UnitAddTorus.mFourier (-n) x * f (x + a)) =
    UnitAddTorus.mFourier n a * ∫ x : Torus2, UnitAddTorus.mFourier (-n) x * f x
  rw [hshift]
  have hrew : ∀ u : Torus2,
      UnitAddTorus.mFourier (-n) (u + -a) * f u =
        UnitAddTorus.mFourier n a * (UnitAddTorus.mFourier (-n) u * f u) := by
    intro u
    rw [mFourier_map_add (-n) u (-a), mFourier_neg_arg n a]
    ring
  simp_rw [hrew]
  exact integral_const_mul (UnitAddTorus.mFourier n a) _

private lemma re_mFourier_planeToTorus {L : ℝ} (hL : L ≠ 0) (n : Fin 2 → ℤ) (δ : Plane) :
    (UnitAddTorus.mFourier n (planeToTorus L δ)).re =
      Real.cos ((2 * Real.pi / L) * ((n 0 : ℝ) * δ 0 + (n 1 : ℝ) * δ 1)) := by
  let θ : ℝ := (2 * Real.pi / L) * ((n 0 : ℝ) * δ 0 + (n 1 : ℝ) * δ 1)
  change (∏ i : Fin 2, fourier (n i) ((δ i / L : ℝ) : UnitAddCircle)).re = Real.cos θ
  rw [Fin.prod_univ_two, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * ((δ 0 / L : ℝ) : ℂ) / ((1 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ) * ((δ 1 / L : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      (θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    field_simp [hLc]
  rw [hexp, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma memLp_indicator_shift {S : Set Torus2} (hS : MeasurableSet S) (a : Torus2) :
    MemLp (fun x : Torus2 => S.indicator (1 : Torus2 → ℂ) (x + a)) 2 (volume : Measure Torus2) := by
  have hm : Measurable (fun x : Torus2 => S.indicator (1 : Torus2 → ℂ) (x + a)) :=
    (measurable_const.indicator hS).comp (measurable_id.add measurable_const)
  refine (memLp_top_of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)).mono_exponent le_top
  by_cases hx : x + a ∈ S
  · rw [Set.indicator_of_mem hx, Pi.one_apply, norm_one]
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one

private lemma dist_zero_mkPlane_zero (r : ℝ) : dist (0 : Plane) (mkPlane r 0) = |r| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [PiLp.zero_apply, mkPlane_zero, mkPlane_one, Real.dist_eq, zero_sub, abs_neg,
    sub_zero, abs_zero]
  have h : |r| ^ 2 + (0 : ℝ) ^ 2 = |r| ^ 2 := by ring
  rw [h]
  exact Real.sqrt_sq (abs_nonneg r)

/-- Exact 2D Fourier–Bessel series for 2-point torus correlations. -/
theorem hasSum_torusSubprob_pair {L : ℝ} (hL : 0 < L) {S : Set Torus2} (hS : MeasurableSet S)
    (p q : Plane) :
    let fC : Torus2 → ℂ := S.indicator (1 : Torus2 → ℂ)
    HasSum (fun n : Fin 2 → ℤ =>
      ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
        besselJ0 ((2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L) * dist p q))
      (torusSubprob L S [p, q]) := by
  intro fC
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hmem_fC : MemLp fC 2 (volume : Measure Torus2) := by
    simpa [fC, add_zero] using memLp_indicator_shift hS 0
  let F0 : Lp ℂ 2 (volume : Measure Torus2) := hmem_fC.toLp fC
  have hcoeff_F0 : ∀ n : Fin 2 → ℤ,
      UnitAddTorus.mFourierCoeff (F0 : Torus2 → ℂ) n = UnitAddTorus.mFourierCoeff fC n := by
    intro n
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hmem_fC.coeFn_toLp] with t ht
    rw [ht]
  have hsum_sq : Summable (fun n : Fin 2 → ℤ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) := by
    have hs := (UnitAddTorus.hasSum_sq_mFourierCoeff F0).summable
    simpa only [hcoeff_F0] using hs
  -- Step 1: For fixed `(σ, θ)`, expand the inner `Torus2` integral as a cosine series.
  have hinner_series : ∀ (σ : Bool) (θ : ℝ),
      HasSum (fun n : Fin 2 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
          Real.cos ((2 * Real.pi / L) *
            ((n 0 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 0 +
             (n 1 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 1)))
        (∫ x : Torus2, torusPointProd L S [p, q] σ θ x) := by
    intro σ θ
    let a : Torus2 := planeToTorus L (orthoAct σ θ p)
    let b : Torus2 := planeToTorus L (orthoAct σ θ q)
    let fp : Torus2 → ℂ := fun x => fC (x + a)
    let fq : Torus2 → ℂ := fun x => fC (x + b)
    have hm_fp : MemLp fp 2 (volume : Measure Torus2) := memLp_indicator_shift hS a
    have hm_fq : MemLp fq 2 (volume : Measure Torus2) := memLp_indicator_shift hS b
    let Fp : Lp ℂ 2 (volume : Measure Torus2) := hm_fp.toLp fp
    let Fq : Lp ℂ 2 (volume : Measure Torus2) := hm_fq.toLp fq
    have hparseval := Complex.reCLM.hasSum (UnitAddTorus.hasSum_prod_mFourierCoeff Fp Fq)
    have hcoeff_Fp : ∀ n, UnitAddTorus.mFourierCoeff (Fp : Torus2 → ℂ) n =
        UnitAddTorus.mFourier n a * UnitAddTorus.mFourierCoeff fC n := by
      intro n
      have hc : UnitAddTorus.mFourierCoeff (Fp : Torus2 → ℂ) n = UnitAddTorus.mFourierCoeff fp n := by
        unfold UnitAddTorus.mFourierCoeff
        refine integral_congr_ae ?_
        filter_upwards [hm_fp.coeFn_toLp] with t ht; rw [ht]
      rw [hc]; exact mFourierCoeff_translate fC a n
    have hcoeff_Fq : ∀ n, UnitAddTorus.mFourierCoeff (Fq : Torus2 → ℂ) n =
        UnitAddTorus.mFourier n b * UnitAddTorus.mFourierCoeff fC n := by
      intro n
      have hc : UnitAddTorus.mFourierCoeff (Fq : Torus2 → ℂ) n = UnitAddTorus.mFourierCoeff fq n := by
        unfold UnitAddTorus.mFourierCoeff
        refine integral_congr_ae ?_
        filter_upwards [hm_fq.coeFn_toLp] with t ht; rw [ht]
      rw [hc]; exact mFourierCoeff_translate fC b n
    have hterm_eq : ∀ n : Fin 2 → ℤ,
        Complex.reCLM ((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (Fp : Torus2 → ℂ) n) *
          UnitAddTorus.mFourierCoeff (Fq : Torus2 → ℂ) n) =
        ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
          Real.cos ((2 * Real.pi / L) *
            ((n 0 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 0 +
             (n 1 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 1)) := by
      intro n
      rw [hcoeff_Fp n, hcoeff_Fq n, RingHom.map_mul]
      have hconj_mF : (starRingEnd ℂ) (UnitAddTorus.mFourier n a) =
          UnitAddTorus.mFourier n (-a) := by
        rw [← UnitAddTorus.mFourier_neg, mFourier_neg_left]
      have hba : -a + b = planeToTorus L (orthoAct σ θ q - orthoAct σ θ p) := by
        have h1 : planeToTorus L (orthoAct σ θ q - orthoAct σ θ p) + a = b := by
          dsimp [a, b]
          rw [← planeToTorus_add, sub_add_cancel]
        rw [← h1, add_comm (-a), add_assoc, add_neg_cancel, add_zero]
      have hmul :
          ((starRingEnd ℂ) (UnitAddTorus.mFourier n a) *
            (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff fC n)) *
          (UnitAddTorus.mFourier n b * UnitAddTorus.mFourierCoeff fC n) =
          ((UnitAddTorus.mFourierCoeff fC n *
              (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff fC n)) *
            UnitAddTorus.mFourier n (planeToTorus L (orthoAct σ θ q - orthoAct σ θ p))) := by
        rw [hconj_mF, ← hba, mFourier_map_add n (-a) b]
        ring
      change (((starRingEnd ℂ) (UnitAddTorus.mFourier n a) *
          (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff fC n)) *
        (UnitAddTorus.mFourier n b * UnitAddTorus.mFourierCoeff fC n)).re = _
      rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change (((‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 : ℝ) : ℂ) *
        UnitAddTorus.mFourier n (planeToTorus L (orthoAct σ θ q - orthoAct σ θ p))).re = _
      rw [Complex.re_ofReal_mul, re_mFourier_planeToTorus hL_ne]
    have hint_eq :
        Complex.reCLM (∫ t : Torus2, (starRingEnd ℂ) ((Fp : Torus2 → ℂ) t) * (Fq : Torus2 → ℂ) t) =
        ∫ x : Torus2, torusPointProd L S [p, q] σ θ x := by
      have hcongr :
          (∫ t : Torus2, (starRingEnd ℂ) ((Fp : Torus2 → ℂ) t) * (Fq : Torus2 → ℂ) t) =
          ∫ x : Torus2, ((torusPointProd L S [p, q] σ θ x : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [hm_fp.coeFn_toLp, hm_fq.coeFn_toLp] with x hxp hxq
        rw [hxp, hxq]
        unfold torusPointProd fp fq fC
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        by_cases h1 : x + a ∈ S <;> by_cases h2 : x + b ∈ S <;> simp [a, b, h1, h2]
      change (∫ t : Torus2, (starRingEnd ℂ) ((Fp : Torus2 → ℂ) t) * (Fq : Torus2 → ℂ) t).re = _
      have hofReal :
          (∫ x : Torus2, ((torusPointProd L S [p, q] σ θ x : ℝ) : ℂ)) =
          ((∫ x : Torus2, torusPointProd L S [p, q] σ θ x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (integrable_torusPointProd_x L hS [p, q] σ θ)
      rw [hcongr, hofReal, Complex.ofReal_re]
    simpa only [hterm_eq, hint_eq] using hparseval
  -- Step 2: Integrate the cosine series over `θ ∈ [0, 2π]` for each `σ : Bool`.
  have htheta_series : ∀ σ : Bool,
      HasSum (fun n : Fin 2 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
          besselJ0 ((2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L) * dist p q))
        ((1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ x : Torus2, torusPointProd L S [p, q] σ θ x) := by
    intro σ
    let F : (Fin 2 → ℤ) → ℝ → ℝ := fun n θ =>
      ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
        Real.cos ((2 * Real.pi / L) *
          ((n 0 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 0 +
           (n 1 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 1))
    have hF_int := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := F)
      (f := fun θ => ∫ x : Torus2, torusPointProd L S [p, q] σ θ x)
      (bound := fun n _ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2)
      (fun n => by
        have hc : Continuous (F n) := by
          dsimp [F]
          refine continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul ?_))
          refine (continuous_const.mul ?_).add (continuous_const.mul ?_)
          · exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
              ((continuous_orthoAct_theta σ q).sub (continuous_orthoAct_theta σ p))
          · exact ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp
              ((continuous_orthoAct_theta σ q).sub (continuous_orthoAct_theta σ p))
        exact hc.aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun θ _ => by
        have hnn : 0 ≤ ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 := sq_nonneg _
        dsimp [F]
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _))
      (Filter.Eventually.of_forall fun _ _ => hsum_sq)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => hinner_series σ θ)
    have hscaled := hF_int.mul_left (1 / (2 * Real.pi))
    refine hscaled.congr_fun fun n => ?_
    dsimp [F]
    rw [intervalIntegral.integral_const_mul]
    suffices havg :
        (1 / (2 * Real.pi)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((2 * Real.pi / L) *
              ((n 0 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 0 +
               (n 1 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 1))) =
        besselJ0 ((2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L) * dist p q) by
      change ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
          besselJ0 ((2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L) * dist p q) =
        (1 / (2 * Real.pi)) *
          (‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((2 * Real.pi / L) *
                ((n 0 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 0 +
                 (n 1 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 1)))
      rw [← havg]
      ring
    let Δ : Plane := reflectPlane σ q - reflectPlane σ p
    let A : ℝ := (2 * Real.pi / L) * ((n 0 : ℝ) * Δ 0 + (n 1 : ℝ) * Δ 1)
    let B : ℝ := (2 * Real.pi / L) * (-(n 0 : ℝ) * Δ 1 + (n 1 : ℝ) * Δ 0)
    have hlin_cos : ∀ θ : ℝ,
        Real.cos ((2 * Real.pi / L) *
          ((n 0 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 0 +
           (n 1 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 1)) =
        Real.cos (1 * (A * Real.cos θ + B * Real.sin θ)) := by
      intro θ
      congr 1
      have hsub : orthoAct σ θ q - orthoAct σ θ p = rotatePlane θ Δ := by
        dsimp [Δ]; rw [← reflectPlane_sub, ← orthoAct, orthoAct_sub]
      rw [hsub]
      dsimp [A, B, rotatePlane]
      ring
    have hint_cos :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((2 * Real.pi / L) *
            ((n 0 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 0 +
             (n 1 : ℝ) * (orthoAct σ θ q - orthoAct σ θ p) 1))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (1 * (A * Real.cos θ + B * Real.sin θ)) :=
      intervalIntegral.integral_congr fun θ _ => hlin_cos θ
    rw [hint_cos, integral_cos_linear_eq_besselJ0 A B 1, mul_one]
    congr 1
    have hΔ_sq : Δ 0 ^ 2 + Δ 1 ^ 2 = dist p q ^ 2 := by
      have hd : dist (reflectPlane σ q) (reflectPlane σ p) = dist p q := by
        have h0 := dist_orthoAct σ 0 q p
        have hr0 : ∀ w : Plane, orthoAct σ 0 w = reflectPlane σ w := by
          intro w; ext i; fin_cases i
          · change Real.cos 0 * (reflectPlane σ w) 0 - Real.sin 0 * (reflectPlane σ w) 1 =
              (reflectPlane σ w) 0
            simp
          · change Real.sin 0 * (reflectPlane σ w) 0 + Real.cos 0 * (reflectPlane σ w) 1 =
              (reflectPlane σ w) 1
            simp
        rw [hr0, hr0, dist_comm q p] at h0
        exact h0
      rw [← hd, EuclideanSpace.dist_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
      rfl
    have hAB_sq : A ^ 2 + B ^ 2 =
        ((2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L) * dist p q) ^ 2 := by
      have hpoly : A ^ 2 + B ^ 2 =
          (2 * Real.pi / L) ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) * (Δ 0 ^ 2 + Δ 1 ^ 2) := by
        dsimp [A, B]; ring
      rw [hpoly, hΔ_sq]
      have hnsq : Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) ^ 2 =
          (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
      calc (2 * Real.pi / L) ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) * dist p q ^ 2
          = (2 * Real.pi / L) ^ 2 *
              Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) ^ 2 * dist p q ^ 2 := by rw [hnsq]
        _ = ((2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L) * dist p q) ^ 2 := by
              ring
    rw [hAB_sq, Real.sqrt_sq (by positivity)]
  -- Step 3: Average `σ = false` and `σ = true`.
  have hsum_both := ((htheta_series false).add (htheta_series true)).mul_left (1 / 2 : ℝ)
  unfold torusSubprob
  refine hsum_both.congr_fun fun n => ?_
  ring

/-- 2-point torus correlation depends only on the Euclidean distance `dist p q`. -/
theorem torusSubprob_pair_eq_radialCorr {L : ℝ} (hL : 0 < L) {S : Set Torus2}
    (hS : MeasurableSet S) (p q : Plane) :
    torusSubprob L S [p, q] = torusRadialCorr L S (dist p q) := by
  have h1 := hasSum_torusSubprob_pair hL hS p q
  have h2 := hasSum_torusSubprob_pair hL hS (0 : Plane) (mkPlane (dist p q) 0)
  rw [dist_zero_mkPlane_zero, abs_of_nonneg dist_nonneg] at h2
  exact h1.unique h2

/-- Parseval identity for `fC = S.indicator 1`: zero mode is `d²` and total norm-squared is `d`. -/
lemma mFourierCoeff_indicator_zero_and_sum {S : Set Torus2} (hS : MeasurableSet S) :
    let fC : Torus2 → ℂ := S.indicator (1 : Torus2 → ℂ)
    ‖UnitAddTorus.mFourierCoeff fC 0‖ ^ 2 = ((volume S).toReal) ^ 2 ∧
      HasSum (fun n : Fin 2 → ℤ => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2)
        ((volume S).toReal) := by
  intro fC
  have hmem_fC : MemLp fC 2 (volume : Measure Torus2) := by
    simpa [fC, add_zero] using memLp_indicator_shift hS 0
  let F0 : Lp ℂ 2 (volume : Measure Torus2) := hmem_fC.toLp fC
  have hcoeff_F0 : ∀ n : Fin 2 → ℤ,
      UnitAddTorus.mFourierCoeff (F0 : Torus2 → ℂ) n = UnitAddTorus.mFourierCoeff fC n := by
    intro n
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hmem_fC.coeFn_toLp] with t ht; rw [ht]
  constructor
  · unfold UnitAddTorus.mFourierCoeff
    simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
    have hint : (∫ t : Torus2, fC t) = ((volume S).toReal : ℂ) := by
      dsimp [fC]
      rw [integral_indicator hS]
      simp [Measure.real]
    rw [hint, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have hs := UnitAddTorus.hasSum_sq_mFourierCoeff F0
    simp only [hcoeff_F0] at hs
    have hrhs : (∫ t : Torus2, ‖(F0 : Torus2 → ℂ) t‖ ^ 2) = (volume S).toReal := by
      have heq : (∫ t : Torus2, ‖(F0 : Torus2 → ℂ) t‖ ^ 2) =
          ∫ t : Torus2, S.indicator (1 : Torus2 → ℝ) t := by
        refine integral_congr_ae ?_
        filter_upwards [hmem_fC.coeFn_toLp] with t ht
        rw [ht]
        by_cases hx : t ∈ S <;> simp [fC, hx]
      rw [heq, integral_indicator hS]
      simp [Measure.real]
    simpa only [hrhs] using hs

private lemma hasSum_weighted_radialCorr {L : ℝ} (hL : 0 < L) {S : Set Torus2}
    (hS : MeasurableSet S) (rwList : List (ℝ × ℝ)) :
    let fC : Torus2 → ℂ := S.indicator (1 : Torus2 → ℂ)
    HasSum (fun n : Fin 2 → ℤ =>
      ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
        (rwList.map fun rw =>
          rw.2 * besselJ0 (rw.1 *
            (2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L))).sum)
      ((rwList.map fun rw => rw.2 * torusRadialCorr L S rw.1).sum) := by
  intro fC
  have hb_even : ∀ x : ℝ, besselJ0 (-x) = besselJ0 x := by
    intro x
    unfold besselJ0 besselDeriv
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one, neg_mul, Real.cos_neg]
  induction rwList with
  | nil =>
      simp only [List.map_nil, List.sum_nil, mul_zero]
      exact hasSum_zero
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd_raw := hasSum_torusSubprob_pair hL hS 0 (mkPlane hd.1 0)
      have hb_abs : ∀ t : ℝ, besselJ0 (|hd.1| * t) = besselJ0 (hd.1 * t) := by
        intro t
        rcases le_total 0 hd.1 with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0, neg_mul, hb_even]
      have hhd :
          HasSum (fun n : Fin 2 → ℤ =>
            ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 *
              (hd.2 * besselJ0 (hd.1 *
                (2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L))))
            (hd.2 * torusRadialCorr L S hd.1) := by
        refine (hhd_raw.mul_left hd.2).congr_fun fun n => ?_
        rw [dist_zero_mkPlane_zero, mul_comm _ |hd.1|, hb_abs]
        ring
      refine (hhd.add ih).congr_fun fun n => ?_
      ring

/-- Spectral lower bound on a weighted sum of radial 2-point torus correlations. -/
theorem spectral_weighted_pair_lower_bound {L : ℝ} (hL : 0 < L) {S : Set Torus2}
    (hS : MeasurableSet S) (rwList : List (ℝ × ℝ)) {a : ℝ}
    (hfloor : ∀ t : ℝ, 0 < t →
      a ≤ (rwList.map fun rw => rw.2 * besselJ0 (rw.1 * t)).sum) :
    let d : ℝ := (volume S).toReal
    let H0 : ℝ := (rwList.map fun rw => rw.2).sum
    a * d + (H0 - a) * d ^ 2 ≤
      (rwList.map fun rw => rw.2 * torusRadialCorr L S rw.1).sum := by
  intro d H0
  let fC : Torus2 → ℂ := S.indicator (1 : Torus2 → ℂ)
  obtain ⟨hzero, htot⟩ := mFourierCoeff_indicator_zero_and_sum hS
  change ‖UnitAddTorus.mFourierCoeff fC 0‖ ^ 2 = d ^ 2 at hzero
  have hcomb := hasSum_weighted_radialCorr hL hS rwList
  have hlower_series :
      HasSum (fun n : Fin 2 → ℤ =>
        a * ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 +
          (if n = 0 then (H0 - a) * d ^ 2 else 0))
        (a * d + (H0 - a) * d ^ 2) := by
    have h1 : HasSum (fun n : Fin 2 → ℤ => a * ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2) (a * d) :=
      htot.mul_left a
    have h2 : HasSum (fun n : Fin 2 → ℤ => if n = 0 then (H0 - a) * d ^ 2 else 0)
        ((H0 - a) * d ^ 2) := hasSum_ite_eq (0 : Fin 2 → ℤ) ((H0 - a) * d ^ 2)
    exact h1.add h2
  refine hasSum_le (fun n => ?_) hlower_series hcomb
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, mul_zero, zero_div]
    have hsum0 : (rwList.map fun rw => rw.2 * besselJ0 0).sum = H0 := by
      dsimp [H0]
      congr 1
      refine List.map_congr_left fun rw _ => ?_
      rw [besselJ0_zero, mul_one]
    rw [hzero, hsum0]
    linarith
  · simp only [hn, ↓reduceIte, add_zero]
    have hnorm_pos : 0 < (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 := by
      have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
        by_contra hboth
        apply hn
        ext i; fin_cases i
        · exact Classical.not_not.mp fun h => hboth (Or.inl h)
        · exact Classical.not_not.mp fun h => hboth (Or.inr h)
      rcases hne with h0 | h1
      · have h0r : (n 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
        positivity
      · have h1r : (n 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
        positivity
    have ht_pos : 0 < 2 * Real.pi * Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / L := by
      have hs : 0 < Real.sqrt ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) := Real.sqrt_pos.mpr hnorm_pos
      positivity
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hfloor _ ht_pos) (sq_nonneg _)

/-! ### Standalone List-Sum Integration Helpers -/

private lemma integrable_list_sum_x {α : Type*} (l : List α) (w : α → ℝ) (g : α → Torus2 → ℝ)
    (hg : ∀ a : α, Integrable (g a) (volume : Measure Torus2)) :
    Integrable (fun x : Torus2 => (l.map fun a => w a * g a x).sum)
      (volume : Measure Torus2) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      have hfn : (fun x : Torus2 => (List.map (fun a => w a * g a x) (hd :: tl)).sum) =
          (fun x : Torus2 => w hd * g hd x + (List.map (fun a => w a * g a x) tl).sum) := by
        ext x; simp
      rw [hfn]
      exact ((hg hd).const_mul (w hd)).add ih

private lemma integral_list_sum_x {α : Type*} (l : List α) (w : α → ℝ) (g : α → Torus2 → ℝ)
    (hg : ∀ a : α, Integrable (g a) (volume : Measure Torus2)) :
    (∫ x : Torus2, (l.map fun a => w a * g a x).sum) =
      (l.map fun a => w a * ∫ x : Torus2, g a x).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      have hfn : (fun x : Torus2 => (List.map (fun a => w a * g a x) (hd :: tl)).sum) =
          (fun x : Torus2 => w hd * g hd x + (List.map (fun a => w a * g a x) tl).sum) := by
        ext x; simp
      rw [hfn, integral_add ((hg hd).const_mul (w hd)) (integrable_list_sum_x tl w g hg),
        integral_const_mul, ih]
      simp

private lemma intervalIntegrable_list_sum_theta {α : Type*} (l : List α) (w : α → ℝ)
    (g : α → ℝ → ℝ) (hg : ∀ a : α, IntervalIntegrable (g a) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun θ : ℝ => (l.map fun a => w a * g a θ).sum)
      volume 0 (2 * Real.pi) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      have hfn : (fun θ : ℝ => (List.map (fun a => w a * g a θ) (hd :: tl)).sum) =
          (fun θ : ℝ => w hd * g hd θ + (List.map (fun a => w a * g a θ) tl).sum) := by
        ext θ; simp
      rw [hfn]
      exact ((hg hd).const_mul (w hd)).add ih

private lemma intervalIntegral_list_sum_theta {α : Type*} (l : List α) (w : α → ℝ)
    (g : α → ℝ → ℝ) (hg : ∀ a : α, IntervalIntegrable (g a) volume 0 (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (l.map fun a => w a * g a θ).sum) =
      (l.map fun a => w a * ∫ θ in (0 : ℝ)..(2 * Real.pi), g a θ).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      have hfn : (fun θ : ℝ => (List.map (fun a => w a * g a θ) (hd :: tl)).sum) =
          (fun θ : ℝ => w hd * g hd θ + (List.map (fun a => w a * g a θ) tl).sum) := by
        ext θ; simp
      rw [hfn, intervalIntegral.integral_add ((hg hd).const_mul (w hd))
          (intervalIntegrable_list_sum_theta tl w g hg),
        intervalIntegral.integral_const_mul, ih]
      simp

private lemma list_sum_torusSubprob_decomp {N : ℕ} (L : ℝ) (S : Set Torus2) (P : Fin N → Plane)
    (mons : List (ℤ × List (Fin N))) :
    (mons.map fun term => (term.1 : ℝ) * torusSubprob L S (term.2.map P)).sum =
      (1 / 2 : ℝ) *
        ((1 / (2 * Real.pi)) *
          (mons.map fun term =>
            (term.1 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ x : Torus2, torusPointProd L S (term.2.map P) false θ x).sum +
         (1 / (2 * Real.pi)) *
          (mons.map fun term =>
            (term.1 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ x : Torus2, torusPointProd L S (term.2.map P) true θ x).sum) := by
  induction mons with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      unfold torusSubprob
      ring

/-- Linearity of `O(2) × Torus2` averaging over a weighted list of monomials bounded pointwise by `B`
on all triangle-free Boolean masks. -/
theorem averaged_monomial_sum_le_of_mask_bound {N : ℕ} {L : ℝ} (hL : 0 < L)
    {S : Set Torus2} (hS : MeasurableSet S) (hAvoid : AvoidsTorusEquilateralTriangle L S)
    (P : Fin N → Plane) (tris : List (Fin N × Fin N × Fin N))
    (htris : ∀ t ∈ tris, IsUnitEquilateralTriangle (P t.1) (P t.2.1) (P t.2.2))
    (mons : List (ℤ × List (Fin N))) {B : ℝ}
    (hmask : ∀ m : Fin N → Bool,
      (∀ t ∈ tris, !(m t.1 && m t.2.1 && m t.2.2) = true) →
      (mons.map fun term => if term.2.all m then (term.1 : ℝ) else 0).sum ≤ B) :
    (mons.map fun term => (term.1 : ℝ) * torusSubprob L S (term.2.map P)).sum ≤ B := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hpt : ∀ (σ : Bool) (θ : ℝ) (x : Torus2),
      (mons.map fun term =>
        (term.1 : ℝ) * torusPointProd L S (term.2.map P) σ θ x).sum ≤ B := by
    intro σ θ x
    classical
    let m : Fin N → Bool := fun i => decide (x + planeToTorus L (orthoAct σ θ (P i)) ∈ S)
    have hm_avoid : ∀ t ∈ tris, !(m t.1 && m t.2.1 && m t.2.2) = true := by
      intro t ht
      obtain ⟨x₀, rfl⟩ := planeToTorus_surjective hL_ne x
      have htri_img : IsUnitEquilateralTriangle
          (x₀ + orthoAct σ θ (P t.1))
          (x₀ + orthoAct σ θ (P t.2.1))
          (x₀ + orthoAct σ θ (P t.2.2)) := by
        obtain ⟨h12, h23, h13⟩ := htris t ht
        refine ⟨?_, ?_, ?_⟩
        · rw [dist_add_left, dist_orthoAct]; exact h12
        · rw [dist_add_left, dist_orthoAct]; exact h23
        · rw [dist_add_left, dist_orthoAct]; exact h13
      have hnot := hAvoid htri_img
      simp only [planeToTorus_add] at hnot
      by_cases h1 : planeToTorus L x₀ + planeToTorus L (orthoAct σ θ (P t.1)) ∈ S <;>
      by_cases h2 : planeToTorus L x₀ + planeToTorus L (orthoAct σ θ (P t.2.1)) ∈ S <;>
      by_cases h3 : planeToTorus L x₀ + planeToTorus L (orthoAct σ θ (P t.2.2)) ∈ S <;>
      simp [m, h1, h2, h3] at hnot ⊢
    have hprod_eq : ∀ idxs : List (Fin N),
        torusPointProd L S (idxs.map P) σ θ x = if idxs.all m then 1 else 0 := by
      intro idxs
      unfold torusPointProd
      induction idxs with
      | nil => simp
      | cons i is ih =>
          simp only [List.map_cons, List.prod_cons, List.all_cons]
          rw [ih]
          by_cases hi : x + planeToTorus L (orthoAct σ θ (P i)) ∈ S <;>
            simp [m, hi]
    have hsum_eq :
        (mons.map fun term =>
          (term.1 : ℝ) * torusPointProd L S (term.2.map P) σ θ x).sum =
        (mons.map fun term => if term.2.all m then (term.1 : ℝ) else 0).sum := by
      congr 1
      refine List.map_congr_left fun term _ => ?_
      rw [hprod_eq term.2]
      split_ifs <;> ring
    rw [hsum_eq]
    exact hmask m hm_avoid
  have hbound_sigma : ∀ σ : Bool,
      (1 / (2 * Real.pi)) *
        (mons.map fun term =>
          (term.1 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ x : Torus2, torusPointProd L S (term.2.map P) σ θ x).sum ≤ B := by
    intro σ
    rw [← intervalIntegral_list_sum_theta mons (fun term => (term.1 : ℝ))
      (fun term θ => ∫ x : Torus2, torusPointProd L S (term.2.map P) σ θ x)
      (fun term => intervalIntegrable_inner_torusPointProd L hS (term.2.map P) σ)]
    have hle_x : ∀ θ : ℝ,
        (mons.map fun term =>
          (term.1 : ℝ) * ∫ x : Torus2, torusPointProd L S (term.2.map P) σ θ x).sum ≤ B := by
      intro θ
      rw [← integral_list_sum_x mons (fun term => (term.1 : ℝ))
        (fun term x => torusPointProd L S (term.2.map P) σ θ x)
        (fun term => integrable_torusPointProd_x L hS (term.2.map P) σ θ)]
      calc (∫ x : Torus2, (mons.map fun term =>
              (term.1 : ℝ) * torusPointProd L S (term.2.map P) σ θ x).sum)
          ≤ ∫ _x : Torus2, B :=
            integral_mono
              (integrable_list_sum_x mons (fun term => (term.1 : ℝ))
                (fun term x => torusPointProd L S (term.2.map P) σ θ x)
                (fun term => integrable_torusPointProd_x L hS (term.2.map P) σ θ))
              (integrable_const B) (hpt σ θ)
        _ = B := by simp
    have h2pi_pos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hint_le := intervalIntegral.integral_mono_on h2pi_pos
      (intervalIntegrable_list_sum_theta mons (fun term => (term.1 : ℝ))
        (fun term θ => ∫ x : Torus2, torusPointProd L S (term.2.map P) σ θ x)
        (fun term => intervalIntegrable_inner_torusPointProd L hS (term.2.map P) σ))
      intervalIntegrable_const fun θ _ => hle_x θ
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (mons.map fun term =>
              (term.1 : ℝ) * ∫ x : Torus2, torusPointProd L S (term.2.map P) σ θ x).sum
        ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * B) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = B := by field_simp [hpi]
  rw [list_sum_torusSubprob_decomp L S P mons]
  linarith [hbound_sigma false, hbound_sigma true]

/-- **Master Spectral Dual Bound on `(ℝ / ℤ)²`:**
Given a triangle-avoiding mask bound `≤ B`, isometric cancellation leaving `K · d` plus radial
pair terms `rwList`, and a certified spectral floor `a`, we obtain `(volume S).toReal ≤ u_bound`. -/
theorem volume_torus_le_of_spectral_certificate {N : ℕ} {L : ℝ} (hL : 0 < L)
    {S : Set Torus2} (hS : MeasurableSet S) (hAvoid : AvoidsTorusEquilateralTriangle L S)
    (P : Fin N → Plane) (tris : List (Fin N × Fin N × Fin N))
    (htris : ∀ t ∈ tris, IsUnitEquilateralTriangle (P t.1) (P t.2.1) (P t.2.2))
    (mons : List (ℤ × List (Fin N))) (rwList : List (ℝ × ℝ))
    {K B a u_bound : ℝ}
    (hmask : ∀ m : Fin N → Bool,
      (∀ t ∈ tris, !(m t.1 && m t.2.1 && m t.2.2) = true) →
      (mons.map fun term => if term.2.all m then (term.1 : ℝ) else 0).sum ≤ B)
    (hdecomp :
      K * (volume S).toReal +
        (rwList.map fun rw => rw.2 * torusRadialCorr L S rw.1).sum =
      (mons.map fun term => (term.1 : ℝ) * torusSubprob L S (term.2.map P)).sum)
    (hfloor : ∀ t : ℝ, 0 < t →
      a ≤ (rwList.map fun rw => rw.2 * besselJ0 (rw.1 * t)).sum)
    (hu_nonneg : 0 ≤ u_bound)
    (hKa_pos : 0 < K + a)
    (hH0a_nonneg : 0 ≤ (rwList.map fun rw => rw.2).sum - a)
    (hquad : B ≤ u_bound * (K + a + ((rwList.map fun rw => rw.2).sum - a) * u_bound)) :
    (volume S).toReal ≤ u_bound := by
  set d : ℝ := (volume S).toReal
  set H0 : ℝ := (rwList.map fun rw => rw.2).sum
  have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
  have hupper := averaged_monomial_sum_le_of_mask_bound hL hS hAvoid P tris htris mons hmask
  rw [← hdecomp] at hupper
  have hspec := spectral_weighted_pair_lower_bound hL hS rwList hfloor
  change a * d + (H0 - a) * d ^ 2 ≤ (rwList.map fun rw => rw.2 * torusRadialCorr L S rw.1).sum
    at hspec
  have hqd_le : d * (K + a + (H0 - a) * d) ≤ B := by
    have hlin : K * d + (a * d + (H0 - a) * d ^ 2) ≤ B := by linarith
    have heq : d * (K + a + (H0 - a) * d) = K * d + (a * d + (H0 - a) * d ^ 2) := by ring
    linarith
  by_contra hgt
  have hlt : u_bound < d := lt_of_not_ge hgt
  have hdiff :
      d * (K + a + (H0 - a) * d) - u_bound * (K + a + (H0 - a) * u_bound) =
      (d - u_bound) * ((K + a) + (H0 - a) * (d + u_bound)) := by ring
  have hpos1 : 0 < d - u_bound := sub_pos.mpr hlt
  have hnn2 : 0 ≤ (H0 - a) * (d + u_bound) := mul_nonneg hH0a_nonneg (by linarith)
  have hpos2 : 0 < (K + a) + (H0 - a) * (d + u_bound) := by linarith
  have hprod_pos : 0 < (d - u_bound) * ((K + a) + (H0 - a) * (d + u_bound)) :=
    mul_pos hpos1 hpos2
  linarith

end

end TruthMines.UnitEquilateralTriangleDensity

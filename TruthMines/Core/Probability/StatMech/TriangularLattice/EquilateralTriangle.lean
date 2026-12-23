module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Core.Probability.StatMech.TriangularLattice.Faces

/-!
# Holomorphic functions in an equilateral triangle

Let `ω = exp (2 π i / 3)`. In the coordinates `(x, y)` of the point `x + y ω`, the set
`0 ≤ y ≤ x ≤ 1` is an equilateral triangle with the corners `0`, `1` and `1 + ω`.

* `differentiableOn_of_parallelogram`: let the integrals of a continuous function along the
  boundaries of the parallelograms in the triangle with sides in the directions `1` and `ω` vanish.
  Then the function is holomorphic in the interior of the triangle;
* `eq_barycentric`: if three continuous functions with sum `1` vanish on one side each, and if their
  combination with the weights `ω ^ i` is holomorphic in the interior, then they are the barycentric
  coordinates.
  This is the last step in Smirnov's proof of Cardy's formula.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory Filter Topology Set

/-- The third root of unity `exp (2 π i / 3)`. -/
noncomputable def cubeRoot : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem one_add_cubeRoot : 1 + cubeRoot + cubeRoot ^ 2 = 0 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [cubeRoot, sq] <;> linarith

theorem cubeRoot_pow_three : cubeRoot ^ 3 = 1 := by
  linear_combination (cubeRoot - 1) * one_add_cubeRoot

/-- The power of the root of unity with an exponent in `ZMod 3`. -/
noncomputable def cubeRootPow (i : ZMod 3) : ℂ := cubeRoot ^ i.val

@[simp] theorem cubeRootPow_zero : cubeRootPow 0 = 1 := pow_zero _
@[simp] theorem cubeRootPow_one : cubeRootPow 1 = cubeRoot := pow_one _
@[simp] theorem cubeRootPow_two : cubeRootPow 2 = cubeRoot ^ 2 := rfl

/-! ## Coordinates -/

/-- The first coordinate of `z = x + y * cubeRoot`. -/
noncomputable def coordX (z : ℂ) : ℝ := z.re + z.im / √3

/-- The second coordinate of `z = x + y * cubeRoot`. -/
noncomputable def coordY (z : ℂ) : ℝ := 2 * z.im / √3

theorem coord_eq (z : ℂ) : (coordX z : ℂ) + coordY z * cubeRoot = z := by
  have h : √3 ≠ 0 := by positivity
  apply Complex.ext <;> simp [coordX, coordY, cubeRoot] <;> field_simp
  ring

theorem coordX_point (x y : ℝ) : coordX (x + y * cubeRoot) = x := by
  have h : √3 ≠ 0 := by positivity
  simp [coordX, cubeRoot]; field_simp; ring

theorem coordY_point (x y : ℝ) : coordY (x + y * cubeRoot) = y := by
  have h : √3 ≠ 0 := by positivity
  simp [coordY, cubeRoot]; field_simp

@[fun_prop] theorem continuous_coordX : Continuous coordX := by unfold coordX; fun_prop
@[fun_prop] theorem continuous_coordY : Continuous coordY := by unfold coordY; fun_prop

theorem coordX_sub (z w : ℂ) : coordX z - coordX w = coordX (z - w) := by
  simp [coordX]; ring

theorem coordY_sub (z w : ℂ) : coordY z - coordY w = coordY (z - w) := by
  simp [coordY]; ring

theorem one_le_sqrt_three : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)

theorem abs_coordX_le (z : ℂ) : |coordX z| ≤ 2 * ‖z‖ := by
  have h₁ : |z.im / √3| ≤ |z.im| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < √3)]
    exact div_le_self (abs_nonneg _) one_le_sqrt_three
  have h₂ := abs_add_le z.re (z.im / √3)
  have h₃ := Complex.abs_re_le_norm z
  have h₄ := Complex.abs_im_le_norm z
  unfold coordX
  linarith

theorem abs_coordY_le (z : ℂ) : |coordY z| ≤ 2 * ‖z‖ := by
  have h₁ : |2 * z.im / √3| ≤ |2 * z.im| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < √3)]
    exact div_le_self (abs_nonneg _) one_le_sqrt_three
  have h₄ := Complex.abs_im_le_norm z
  rw [abs_mul, abs_two] at h₁
  unfold coordY
  linarith

/-- The interior of the triangle. -/
def openTriangle : Set ℂ := {z | 0 < coordY z ∧ coordY z < coordX z ∧ coordX z < 1}

theorem isOpen_openTriangle : IsOpen openTriangle :=
  (isOpen_lt continuous_const continuous_coordY).inter
    ((isOpen_lt continuous_coordY continuous_coordX).inter
      (isOpen_lt continuous_coordX continuous_const))

theorem norm_cubeRoot : ‖cubeRoot‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 (by
    rw [← norm_pow, cubeRoot_pow_three, norm_one])

theorem isOpen_abs_sub_lt {f : ℂ → ℝ} (hf : Continuous f) (a δ : ℝ) : IsOpen {z | |f z - a| < δ} :=
  isOpen_lt (by fun_prop) continuous_const

/-! ## Morera's theorem for parallelograms -/

section Morera

variable {φ : ℝ → ℝ → ℂ}

/-- The integrals of `φ` along the boundaries of the parallelograms in the triangle vanish. -/
def ParallelogramLaw (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ s s' t t', s ≤ s' → t ≤ t' → 0 < t → t' < s → s' < 1 →
    (∫ x in s..s', φ x t) - (∫ x in s..s', φ x t') +
      cubeRoot * ((∫ y in t..t', φ s' y) - ∫ y in t..t', φ s y) = 0

/-- A continuous function which satisfies the parallelogram law is holomorphic in the interior of
the triangle. -/
theorem differentiableOn_of_parallelogram (hφ : Continuous (Function.uncurry φ))
    (h : ParallelogramLaw φ) :
    DifferentiableOn ℂ (fun z ↦ φ (coordX z) (coordY z)) openTriangle := by
  intro z₀ hz₀
  obtain ⟨h₁, h₂, h₃⟩ := hz₀
  set x₀ := coordX z₀
  set y₀ := coordY z₀
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδ₃⟩ : ∃ δ > 0, 0 < y₀ - δ ∧ y₀ + δ < x₀ - δ ∧ x₀ + δ < 1 := by
    refine ⟨min (y₀ / 2) (min ((x₀ - y₀) / 3) ((1 - x₀) / 2)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    · linarith [min_le_left (y₀ / 2) (min ((x₀ - y₀) / 3) ((1 - x₀) / 2))]
    · linarith [(min_le_right (y₀ / 2) (min ((x₀ - y₀) / 3) ((1 - x₀) / 2))).trans
        (min_le_left _ _)]
    · linarith [(min_le_right (y₀ / 2) (min ((x₀ - y₀) / 3) ((1 - x₀) / 2))).trans
        (min_le_right _ _)]
  have hφx (t : ℝ) : Continuous fun x ↦ φ x t := hφ.comp (by fun_prop : Continuous fun x ↦ (x, t))
  have hφy (s : ℝ) : Continuous fun y ↦ φ s y := hφ.comp (by fun_prop : Continuous fun y ↦ (s, y))
  -- The law holds for oriented parallelograms.
  have law {s s' t t' : ℝ} (hs : |s - x₀| < δ) (hs' : |s' - x₀| < δ) (ht : |t - y₀| < δ)
      (ht' : |t' - y₀| < δ) : (∫ x in s..s', φ x t) - (∫ x in s..s', φ x t') +
      cubeRoot * ((∫ y in t..t', φ s' y) - ∫ y in t..t', φ s y) = 0 := by
    wlog hss : s ≤ s' generalizing s s'
    · have := this hs' hs (le_of_not_ge hss)
      rw [intervalIntegral.integral_symm s' s, intervalIntegral.integral_symm s' s]
      linear_combination -this
    wlog htt : t ≤ t' generalizing t t'
    · have := this ht' ht (le_of_not_ge htt)
      rw [intervalIntegral.integral_symm t' t, intervalIntegral.integral_symm t' t]
      linear_combination -this
    rw [abs_lt] at hs hs' ht ht'
    exact h s s' t t' hss htt (by linarith) (by linarith) (by linarith)
  -- The primitive.
  let P (z : ℂ) : ℂ := (∫ s in x₀..coordX z, φ s y₀) +
    cubeRoot * ∫ t in y₀..coordY z, φ (coordX z) t
  set U : Set ℂ := {z | |coordX z - x₀| < δ ∧ |coordY z - y₀| < δ} with hU
  have hUo : IsOpen U := (isOpen_abs_sub_lt continuous_coordX _ _).inter
    (isOpen_abs_sub_lt continuous_coordY _ _)
  have hzU : z₀ ∈ U := by simp [hU, x₀, y₀, hδ]
  have hP {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : P w - P z =
      (∫ s in coordX z..coordX w, φ s (coordY w)) +
        cubeRoot * ∫ t in coordY z..coordY w, φ (coordX z) t := by
    have h₄ := law hz.1 hw.1 (t := y₀) (by simpa using hδ) hw.2
    have h₅ := intervalIntegral.integral_add_adjacent_intervals
      ((hφx y₀).intervalIntegrable (μ := volume) x₀ (coordX z))
      ((hφx y₀).intervalIntegrable (coordX z) (coordX w))
    have h₆ := intervalIntegral.integral_add_adjacent_intervals
      ((hφy (coordX z)).intervalIntegrable (μ := volume) y₀ (coordY z))
      ((hφy (coordX z)).intervalIntegrable (coordY z) (coordY w))
    simp only [P]
    linear_combination h₄ - h₅ - cubeRoot * h₆
  have hderiv {z : ℂ} (hz : z ∈ U) : HasDerivAt P (φ (coordX z) (coordY z)) z := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hcont := Metric.continuousAt_iff.1 (hφ.continuousAt (x := (coordX z, coordY z))) (c / 4)
      (by positivity)
    obtain ⟨ρ, hρ, hcont⟩ := hcont
    have hclose {a b : ℝ} (ha : |a - coordX z| < ρ) (hb : |b - coordY z| < ρ) :
        ‖φ a b - φ (coordX z) (coordY z)‖ ≤ c / 4 := by
      rw [← dist_eq_norm]
      exact (hcont (x := (a, b)) (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt ha hb)).le
    have hev : ∀ᶠ w in 𝓝 z, w ∈ U ∧ |coordX w - coordX z| < ρ ∧ |coordY w - coordY z| < ρ := by
      exact Filter.Eventually.and (hUo.mem_nhds hz) (Filter.Eventually.and
        ((isOpen_abs_sub_lt continuous_coordX _ _).mem_nhds (by simpa using hρ))
        ((isOpen_abs_sub_lt continuous_coordY _ _).mem_nhds (by simpa using hρ)))
    filter_upwards [hev] with w ⟨hw, hwx, hwy⟩
    have h₁ : P w - P z - (w - z) • φ (coordX z) (coordY z) =
        (∫ s in coordX z..coordX w, (φ s (coordY w) - φ (coordX z) (coordY z))) +
          cubeRoot * ∫ t in coordY z..coordY w, (φ (coordX z) t - φ (coordX z) (coordY z)) := by
      rw [hP hz hw, intervalIntegral.integral_sub ((hφx _).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub
        ((hφy _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const]
      simp only [smul_eq_mul, Complex.real_smul]
      push_cast
      linear_combination φ (coordX z) (coordY z) * (coord_eq w - coord_eq z)
    rw [h₁]
    have h₂ : ‖∫ s in coordX z..coordX w, (φ s (coordY w) - φ (coordX z) (coordY z))‖ ≤
        c / 4 * |coordX w - coordX z| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ hclose
        ((abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)).trans_lt hwx) hwy
    have h₃ : ‖∫ t in coordY z..coordY w, (φ (coordX z) t - φ (coordX z) (coordY z))‖ ≤
        c / 4 * |coordY w - coordY z| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ hclose (by simpa using hρ)
        ((abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)).trans_lt hwy)
    have h₄ := abs_coordX_le (w - z)
    have h₅ := abs_coordY_le (w - z)
    rw [← coordX_sub] at h₄
    rw [← coordY_sub] at h₅
    calc _ ≤ c / 4 * |coordX w - coordX z| + c / 4 * |coordY w - coordY z| := by
          refine (norm_add_le _ _).trans (add_le_add h₂ ?_)
          rwa [norm_mul, norm_cubeRoot, one_mul]
      _ ≤ c / 4 * (2 * ‖w - z‖) + c / 4 * (2 * ‖w - z‖) := by gcongr
      _ = c * ‖w - z‖ := by ring
  have hPd : DifferentiableOn ℂ P U := fun z hz ↦
    (hderiv hz).differentiableAt.differentiableWithinAt
  have h₄ := (hPd.deriv hUo).differentiableAt (hUo.mem_nhds hzU)
  exact (h₄.congr_of_eventuallyEq (Filter.eventually_of_mem (hUo.mem_nhds hzU) fun z hz ↦
    (hderiv hz).deriv.symm)).differentiableWithinAt

end Morera

/-! ## Barycentric coordinates -/

section Barycentric

variable {g : ZMod 3 → ℝ → ℝ → ℝ} {x y : ℝ}

/-- The barycentric coordinates of the point with the coordinates `x` and `y`. -/
def barycentric (x y : ℝ) : ZMod 3 → ℝ := ![1 - x, x - y, y]

@[simp] theorem barycentric_zero : barycentric x y 0 = 1 - x := rfl
@[simp] theorem barycentric_one : barycentric x y 1 = x - y := rfl
@[simp] theorem barycentric_two : barycentric x y 2 = y := rfl

theorem sum_cubeRootPow_mul (d : ZMod 3 → ℝ) : ∑ i, cubeRootPow i * d i =
    ⟨d 0 - (d 1 + d 2) / 2, √3 / 2 * (d 1 - d 2)⟩ := by
  have h₁ : (0 + 1 : ZMod 3) = 1 := rfl
  have h₂ : (0 + 2 : ZMod 3) = 2 := rfl
  have h₃ : cubeRoot ^ 2 = -1 - cubeRoot := by linear_combination one_add_cubeRoot
  rw [sum_zmod_three _ 0, h₁, h₂, cubeRootPow_zero, cubeRootPow_one, cubeRootPow_two, h₃]
  apply Complex.ext <;> simp [cubeRoot] <;> ring

/-- If the sum of the three weights is zero, then the real part of the third power of their
combination is a multiple of their product. -/
theorem re_sum_pow_three (d : ZMod 3 → ℝ) (hd : ∑ i, d i = 0) :
    ((∑ i, cubeRootPow i * d i) ^ 3).re = 27 / 2 * (d 0 * d 1 * d 2) := by
  have h₁ : (0 + 1 : ZMod 3) = 1 := rfl
  have h₂ : (0 + 2 : ZMod 3) = 2 := rfl
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [sum_zmod_three _ 0, h₁, h₂] at hd
  have hd : d 0 = -(d 1 + d 2) := by linarith
  rw [sum_cubeRootPow_mul]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hd]
  linear_combination 9 / 8 * (d 1 + d 2) * (d 1 - d 2) ^ 2 * h

theorem isLinearMap_coordX : IsLinearMap ℝ coordX :=
  ⟨fun z w ↦ by simp [coordX]; ring, fun c z ↦ by simp [coordX]; ring⟩

theorem isLinearMap_coordY : IsLinearMap ℝ coordY :=
  ⟨fun z w ↦ by simp [coordY]; ring, fun c z ↦ by simp [coordY]; ring⟩

theorem convex_openTriangle : Convex ℝ openTriangle := by
  have h : IsLinearMap ℝ fun z ↦ coordX z - coordY z :=
    ⟨fun z w ↦ by rw [isLinearMap_coordX.map_add, isLinearMap_coordY.map_add]; ring,
      fun c z ↦ by rw [isLinearMap_coordX.map_smul, isLinearMap_coordY.map_smul, smul_sub]⟩
  have h' : openTriangle = {z | 0 < coordY z} ∩ ({z | 0 < coordX z - coordY z} ∩
      {z | coordX z < 1}) := by
    ext z; simp [openTriangle]
  rw [h']
  exact (convex_halfSpace_gt isLinearMap_coordY 0).inter
    ((convex_halfSpace_gt h 0).inter (convex_halfSpace_lt isLinearMap_coordX 1))

/-- The triangle is the closure of its interior. -/
theorem closure_openTriangle :
    closure openTriangle = {z | 0 ≤ coordY z ∧ coordY z ≤ coordX z ∧ coordX z ≤ 1} := by
  refine Subset.antisymm (closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_) ?_
  · exact (isClosed_le continuous_const continuous_coordY).inter
      ((isClosed_le continuous_coordY continuous_coordX).inter
        (isClosed_le continuous_coordX continuous_const))
  · rintro z ⟨h₁, h₂, h₃⟩
    let w : ℂ := (2 / 3 : ℝ) + (1 / 3 : ℝ) * cubeRoot
    have hX : coordX w = 2 / 3 := coordX_point _ _
    have hY : coordY w = 1 / 3 := coordY_point _ _
    have ht : Tendsto (fun t : ℝ ↦ (1 - t) • z + t • w) (𝓝[>] 0) (𝓝 z) := by
      have : Tendsto (fun t : ℝ ↦ (1 - t) • z + t • w) (𝓝 0)
          (𝓝 ((1 - (0 : ℝ)) • z + (0 : ℝ) • w)) :=
        Continuous.tendsto (by fun_prop) 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht₀, ht₁⟩
    have h₄ : coordX ((1 - t) • z + t • w) = (1 - t) * coordX z + t * (2 / 3) := by
      rw [isLinearMap_coordX.map_add, isLinearMap_coordX.map_smul, isLinearMap_coordX.map_smul, hX,
        smul_eq_mul, smul_eq_mul]
    have h₅ : coordY ((1 - t) • z + t • w) = (1 - t) * coordY z + t * (1 / 3) := by
      rw [isLinearMap_coordY.map_add, isLinearMap_coordY.map_smul, isLinearMap_coordY.map_smul, hY,
        smul_eq_mul, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [h₅]
      have := mul_nonneg (sub_pos.2 ht₁).le h₁
      linarith
    · rw [h₄, h₅]
      have := mul_le_mul_of_nonneg_left h₂ (sub_pos.2 ht₁).le
      linarith
    · rw [h₄]
      have := mul_le_mul_of_nonneg_left h₃ (sub_pos.2 ht₁).le
      linarith

theorem isBounded_openTriangle : Bornology.IsBounded openTriangle := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := hz
  rw [mem_closedBall_zero_iff, ← coord_eq z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_cubeRoot, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (h₁.trans h₂), abs_of_pos h₁]
  linarith

theorem sum_barycentric (x y : ℝ) : ∑ i, barycentric x y i = 1 := by
  have h := sum_zmod_three (barycentric x y) 0
  refine h.trans ?_
  change 1 - x + (x - y) + y = 1
  ring

/-- **The barycentric coordinates.** Three continuous functions with sum `1` on the triangle, each
of which vanishes on one side, are the barycentric coordinates if their combination with the weights
`cubeRoot ^ i` is holomorphic in the interior. -/
theorem eq_barycentric (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (hsum : ∀ x y, 0 ≤ y → y ≤ x → x ≤ 1 → ∑ i, g i x y = 1)
    (h₀ : ∀ y, 0 ≤ y → y ≤ 1 → g 0 1 y = 0) (h₁ : ∀ x, 0 ≤ x → x ≤ 1 → g 1 x x = 0)
    (h₂ : ∀ x, 0 ≤ x → x ≤ 1 → g 2 x 0 = 0)
    (hd : DifferentiableOn ℂ (fun z ↦ ∑ i, cubeRootPow i * g i (coordX z) (coordY z)) openTriangle)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) (i : ZMod 3) : g i x y = barycentric x y i := by
  let d (z : ℂ) (i : ZMod 3) : ℝ :=
    g i (coordX z) (coordY z) - barycentric (coordX z) (coordY z) i
  let D (z : ℂ) : ℂ := ∑ i, cubeRootPow i * d z i
  -- The difference to the barycentric coordinates is holomorphic.
  have hL (z : ℂ) : ∑ i, cubeRootPow i * (barycentric (coordX z) (coordY z) i : ℂ) =
      1 + (cubeRoot - 1) * z := by
    have h := sum_zmod_three (fun i ↦ cubeRootPow i * (barycentric (coordX z) (coordY z) i : ℂ)) 0
    refine h.trans ?_
    change cubeRootPow 0 * ((1 - coordX z : ℝ) : ℂ) +
      cubeRootPow 1 * ((coordX z - coordY z : ℝ) : ℂ) + cubeRootPow 2 * ((coordY z : ℝ) : ℂ) = _
    rw [cubeRootPow_zero, cubeRootPow_one, cubeRootPow_two]
    push_cast
    linear_combination (cubeRoot - 1) * coord_eq z
  have hD (z : ℂ) : D z = ∑ i, cubeRootPow i * (g i (coordX z) (coordY z) : ℂ) -
      (1 + (cubeRoot - 1) * z) := by
    rw [← hL, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [d]; push_cast; ring
  have hDd : DifferentiableOn ℂ D openTriangle := by
    have : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + (cubeRoot - 1) * z) openTriangle := by fun_prop
    exact (hd.sub this).congr fun z _ ↦ hD z
  have hDc : Continuous D := by
    have hgc (i : ZMod 3) : Continuous fun z ↦ g i (coordX z) (coordY z) :=
      (hg i).comp (by fun_prop : Continuous fun z ↦ (coordX z, coordY z))
    have : D = fun z ↦ ∑ i, cubeRootPow i * (g i (coordX z) (coordY z) : ℂ) -
      (1 + (cubeRoot - 1) * z) := funext hD
    rw [this]
    fun_prop
  have hdsum {z : ℂ} (hz : z ∈ closure openTriangle) : ∑ i, d z i = 0 := by
    rw [closure_openTriangle] at hz
    simp only [d]
    rw [Finset.sum_sub_distrib, hsum _ _ hz.1 hz.2.1 hz.2.2, sum_barycentric, sub_self]
  -- On the boundary the third power is imaginary.
  have hfr {z : ℂ} (hz : z ∈ frontier openTriangle) : (D z ^ 3).re = 0 := by
    have hzc := frontier_subset_closure hz
    rw [re_sum_pow_three _ (hdsum hzc)]
    have hz' : z ∉ openTriangle := by
      rw [frontier, isOpen_openTriangle.interior_eq] at hz
      exact hz.2
    rw [closure_openTriangle] at hzc
    obtain ⟨h₃, h₄, h₅⟩ := hzc
    have : coordX z = 1 ∨ coordX z = coordY z ∨ coordY z = 0 := by
      by_contra! h
      exact hz' ⟨lt_of_le_of_ne h₃ h.2.2.symm, lt_of_le_of_ne h₄ h.2.1.symm, lt_of_le_of_ne h₅ h.1⟩
    rcases this with h | h | h
    · have : d z 0 = 0 := by 
        simp only [d, h, barycentric_zero, sub_self, sub_zero]; exact h₀ _ h₃ (h ▸ h₄)
      rw [this]; ring
    · have : d z 1 = 0 := by
        simp only [d, h, barycentric_one, sub_self, sub_zero]; exact h₁ _ h₃ (h ▸ h₅)
      rw [this]; ring
    · have : d z 2 = 0 := by
        simp only [d, h, barycentric_two, sub_zero]; exact h₂ _ (h ▸ h₄) h₅
      rw [this]; ring
  -- By the maximum principle it is imaginary everywhere.
  have hexp (σ : ℝ) {z : ℂ} (hz : z ∈ closure openTriangle) : σ * (D z ^ 3).re ≤ 0 := by
    have h : DiffContOnCl ℂ (fun z ↦ Complex.exp (σ * D z ^ 3)) openTriangle :=
      ⟨((hDd.pow 3).const_mul _).cexp, by fun_prop⟩
    have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_openTriangle h (C := 1)
      (fun z hz ↦ by
        rw [Complex.norm_exp, Complex.re_ofReal_mul, hfr hz, mul_zero, Real.exp_zero]) hz
    rwa [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_le_one_iff] at this
  have hre {z : ℂ} (hz : z ∈ closure openTriangle) : (D z ^ 3).re = 0 := by
    have h₃ := hexp 1 hz
    have h₄ := hexp (-1) hz
    linarith
  -- Hence it is constant, and it vanishes at a corner.
  have hne : openTriangle.Nonempty := by
    refine closure_nonempty_iff.1 ⟨0, ?_⟩
    rw [closure_openTriangle]
    simp [coordX, coordY]
  obtain ⟨c, hc⟩ := ((hDd.pow 3).analyticOnNhd isOpen_openTriangle).eq_const_of_re_eq_const
    (fun z hz ↦ hre (subset_closure hz)) isOpen_openTriangle
    ⟨hne, convex_openTriangle.isPreconnected⟩
  have hc' : closure openTriangle ⊆ {z | D z ^ 3 = c} :=
    closure_minimal hc (isClosed_eq (by fun_prop) continuous_const)
  have h0 : (0 : ℂ) ∈ closure openTriangle := by
    rw [closure_openTriangle]; simp [coordX, coordY]
  have hX0 : coordX 0 = 0 := by simp [coordX]
  have hY0 : coordY 0 = 0 := by simp [coordY]
  have hc0 : c = 0 := by
    have h₃ : d 0 1 = 0 := by simp [d, hX0, hY0, h₁ 0 le_rfl zero_le_one]
    have h₄ : d 0 2 = 0 := by simp [d, hX0, hY0, h₂ 0 le_rfl zero_le_one]
    have h₅ : d 0 0 = 0 := by
      have := hdsum h0
      rw [sum_zmod_three _ 0] at this
      have h₆ : (0 + 1 : ZMod 3) = 1 := rfl
      have h₇ : (0 + 2 : ZMod 3) = 2 := rfl
      rw [h₆, h₇, h₃, h₄] at this
      linarith
    have h₆ : D 0 = 0 := by
      simp only [D]
      rw [sum_cubeRootPow_mul, h₃, h₄, h₅]
      apply Complex.ext <;> simp
    rw [← hc' h0, h₆]
    simp
  -- The point with the coordinates `x` and `y`.
  set z : ℂ := x + y * cubeRoot
  have hzX : coordX z = x := coordX_point x y
  have hzY : coordY z = y := coordY_point x y
  have hz : z ∈ closure openTriangle := by
    rw [closure_openTriangle]
    exact ⟨by rwa [hzY], by rwa [hzX, hzY], by rwa [hzX]⟩
  have hDz : D z = 0 := pow_eq_zero_iff three_ne_zero |>.1 ((hc' hz).trans hc0)
  have hsumz := hdsum hz
  simp only [D] at hDz
  rw [sum_cubeRootPow_mul] at hDz
  have h₃ := congrArg Complex.re hDz
  have h₄ := congrArg Complex.im hDz
  simp only [Complex.zero_re, Complex.zero_im] at h₃ h₄
  have h₅ : d z 1 - d z 2 = 0 := (mul_eq_zero.1 h₄).resolve_left (by positivity)
  have h₆ : (0 + 1 : ZMod 3) = 1 := rfl
  have h₇ : (0 + 2 : ZMod 3) = 2 := rfl
  rw [sum_zmod_three _ 0, h₆, h₇] at hsumz
  have h₈ : d z i = 0 := by
    obtain rfl | rfl | rfl := zmod_three_eq i <;> linarith
  simp only [d, hzX, hzY] at h₈
  linarith

end Barycentric

end TruthMines.Core.Probability.StatMech.TriangularLattice

import TruthMines.BoussinesqPlaneBlowup.RayWave

/-!
# Covectors close to their limit

In rescaled time the covector of a wave on a tilted layer is `(a, l / δ)`, where `a` is close to
`horizontal κ` and `l` is close to `-accShear κ`. We derive the bounds for the coefficients of the wave
equation, and the size and the angular velocity of the covector.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- The covector `(a, l / δ)` is close to its limit, together with its first derivative. -/
structure Cov (κ δ ι : ℝ) (a a' l l' : ℝ → ℝ) : Prop where
  κl : 19 / 100 ≤ κ
  κu : κ ≤ 23 / 100
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 10 ^ 20
  da : ∀ γ ∈ J, HasDerivWithinAt a (a' γ) J γ
  dl : ∀ γ ∈ J, HasDerivWithinAt l (l' γ) J γ
  a_near : ∀ γ ∈ J, |a γ - horizontal κ γ| ≤ ι
  a'_near : ∀ γ ∈ J, |a' γ - slope κ γ| ≤ ι
  l_near : ∀ γ ∈ J, |l γ + accShear κ γ| ≤ ι * (γ ^ 2 + δ)
  l'_near : ∀ γ ∈ J, |l' γ + shearRate κ γ| ≤ ι * (γ + δ)

/-- The rescaled squared length `δ² |k|²` of the covector. -/
def sqn (δ : ℝ) (a l : ℝ → ℝ) (γ : ℝ) : ℝ := δ ^ 2 * a γ ^ 2 + l γ ^ 2

namespace Cov

variable {κ δ : ℝ} {a a' l l' : ℝ → ℝ} {γ : ℝ}

/-- Small perturbations of the covector. -/
theorem perturb {ι η : ℝ} (h : Cov κ δ ι a a' l l') {b b' m m' : ℝ → ℝ}
    (db : ∀ γ ∈ J, HasDerivWithinAt b (b' γ) J γ) (dm : ∀ γ ∈ J, HasDerivWithinAt m (m' γ) J γ)
    (h1 : ∀ γ ∈ J, |b γ - a γ| ≤ η) (h2 : ∀ γ ∈ J, |b' γ - a' γ| ≤ η)
    (h3 : ∀ γ ∈ J, |m γ - l γ| ≤ η * δ) (h4 : ∀ γ ∈ J, |m' γ - l' γ| ≤ η * δ) :
    Cov κ δ (ι + η) b b' m m' := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (h1 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨h.κl, h.κu, h.δ0, h.δ1, db, dm, fun γ hγ => ?_, fun γ hγ => ?_, fun γ hγ => ?_,
    fun γ hγ => ?_⟩
  · have := abs_sub_le (b γ) (a γ) (horizontal κ γ)
    linarith [h1 γ hγ, h.a_near γ hγ]
  · have := abs_sub_le (b' γ) (a' γ) (slope κ γ)
    linarith [h2 γ hγ, h.a'_near γ hγ]
  · have h5 := abs_sub_le (m γ) (l γ) (-accShear κ γ)
    rw [sub_neg_eq_add, sub_neg_eq_add] at h5
    have := mul_nonneg hη (sq_nonneg γ)
    linarith [h3 γ hγ, h.l_near γ hγ]
  · have h5 := abs_sub_le (m' γ) (l' γ) (-shearRate κ γ)
    rw [sub_neg_eq_add, sub_neg_eq_add] at h5
    have := mul_nonneg hη hγ.1
    linarith [h4 γ hγ, h.l'_near γ hγ]

variable (h : Cov κ δ (1 / 10 ^ 6) a a' l l')
include h

theorem range (hγ : γ ∈ J) : InRange κ γ := ⟨h.κl, h.κu, hγ.1, hγ.2⟩

theorem δ_sq : δ ^ 2 ≤ δ / 10 ^ 20 := by
  have := mul_le_mul_of_nonneg_left h.δ1 h.δ0.le
  linarith

theorem le_a_one (hγ : γ ∈ J) (h1 : γ ≤ 1) : 59 / 100 ≤ a γ := by
  linarith [(abs_le.mp (h.a_near γ hγ)).1, (h.range hγ).le_horizontal_one h1]

theorem abs_a_le (hγ : γ ∈ J) : |a γ| ≤ 8 / 5 := by
  have h1 := abs_le.mp (h.a_near γ hγ)
  rw [abs_le]
  constructor <;> linarith [(h.range hγ).horizontal_le, (h.range hγ).le_horizontal]

theorem l_le (hγ : γ ∈ J) : l γ ≤ -(31 / 100) * γ ^ 2 + δ / 10 ^ 6 := by
  linarith [(abs_le.mp (h.l_near γ hγ)).2, (h.range hγ).le_accShear, sq_nonneg γ]

theorem abs_l_le (hγ : γ ∈ J) : |l γ| ≤ 8 := by
  have h1 := abs_le.mp (h.l_near γ hγ)
  have h2 : γ ^ 2 ≤ (23 / 5) ^ 2 := pow_le_pow_left₀ hγ.1 hγ.2 2
  have h3 := h.δ1
  rw [abs_le]
  constructor <;> linarith [(h.range hγ).accShear_nonneg, (h.range hγ).accShear_le']

theorem le_abs_l (hγ : γ ∈ J) (h1 : 1 ≤ γ) : 3 / 10 ≤ |l γ| := by
  have h2 := h.l_le hγ
  have h3 := h.δ1
  have h4 : 1 ≤ γ ^ 2 := one_le_pow₀ h1
  have h5 := neg_abs_le (l γ)
  linarith

theorem le_sqn (hγ : γ ∈ J) : δ ^ 2 / 3 ≤ sqn δ a l γ := by
  simp only [sqn]
  rcases le_total γ 1 with h1 | h1
  · have h2 : (59 / 100 : ℝ) ^ 2 ≤ a γ ^ 2 := pow_le_pow_left₀ (by norm_num) (h.le_a_one hγ h1) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)
    linarith [sq_nonneg (l γ), sq_nonneg δ]
  · have h2 : (3 / 10 : ℝ) ^ 2 ≤ |l γ| ^ 2 := pow_le_pow_left₀ (by norm_num) (h.le_abs_l hγ h1) 2
    rw [sq_abs] at h2
    have h3 := mul_nonneg (sq_nonneg δ) (sq_nonneg (a γ))
    linarith [h.δ_sq, h.δ1]

theorem sqn_pos (hγ : γ ∈ J) : 0 < sqn δ a l γ :=
  lt_of_lt_of_le (by have := h.δ0; positivity) (h.le_sqn hγ)

theorem sqn_le (hγ : γ ∈ J) : sqn δ a l γ ≤ 100 := by
  have h1 : |a γ| ^ 2 ≤ (8 / 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h.abs_a_le hγ) 2
  have h2 : |l γ| ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h.abs_l_le hγ) 2
  rw [sq_abs] at h1 h2
  have h3 : δ ^ 2 ≤ 1 := by linarith [h.δ_sq, h.δ1]
  have h4 := mul_le_mul h3 h1 (sq_nonneg _) zero_le_one
  simp only [sqn]
  linarith

theorem accShear_sq_le (hγ : γ ∈ J) :
    accShear κ γ ^ 2 ≤ (1 + 1 / 10 ^ 4) * sqn δ a l γ := by
  have hK0 := (h.range hγ).accShear_nonneg
  have h1 : accShear κ γ ≤ |l γ| + 1 / 10 ^ 6 * (γ ^ 2 + δ) := by
    have h2 := (abs_le.mp (h.l_near γ hγ)).2
    linarith [neg_abs_le (l γ)]
  have h2 := (h.range hγ).le_accShear
  have hδ := h.δ0
  have hl := abs_nonneg (l γ)
  have h3 : accShear κ γ ≤ (1 + 1 / 10 ^ 5) * (|l γ| + 1 / 10 ^ 6 * δ) := by linarith
  have h4 := pow_le_pow_left₀ hK0 h3 2
  have h5 : |l γ| ^ 2 ≤ sqn δ a l γ := by
    rw [sq_abs]; simp only [sqn]; linarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (a γ))]
  have h6 := h.le_sqn hγ
  have h7 : (|l γ| + 1 / 10 ^ 6 * δ) ^ 2 ≤ (1 + 1 / 10 ^ 5) * sqn δ a l γ := by
    nlinarith [sq_nonneg (|l γ| - δ)]
  rw [mul_pow] at h4
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ (1 + 1 / 10 ^ 5) ^ 2)
  have h9 := (h.sqn_pos hγ).le
  norm_num at h4 h8 ⊢
  linarith

theorem sqn_le_late (hγ : γ ∈ J) (h1 : 1 / 100 ≤ γ) :
    sqn δ a l γ ≤ (1 + 1 / 10 ^ 3) * accShear κ γ ^ 2 := by
  have h2 := (h.range hγ).le_accShear
  have hδ := h.δ0
  have hδ1 := h.δ1
  have h3 : (1 / 100 : ℝ) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hK : 32 / 10 ^ 6 ≤ accShear κ γ := by linarith
  have h4 : |l γ| ≤ (1 + 1 / 10 ^ 5) * accShear κ γ := by
    have h5 := abs_le.mp (h.l_near γ hγ)
    rw [abs_le]
    constructor <;> linarith
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h6 := pow_le_pow_left₀ (abs_nonneg _) (h.abs_a_le hγ) 2
  rw [sq_abs] at h5 h6
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg δ)
  have h8 : (32 / 10 ^ 6 : ℝ) ^ 2 ≤ accShear κ γ ^ 2 := pow_le_pow_left₀ (by norm_num) hK 2
  have h9 := h.δ_sq
  simp only [sqn]
  rw [mul_pow] at h5
  norm_num at h5 h7 h8 h9 hδ1 ⊢
  linarith

theorem a_le_inner (hγ : γ ∈ J) (h1 : γ ≤ 1 / 100) : |a γ| ≤ 1 + 1 / 10 ^ 6 := by
  have h2 := abs_le.mp (h.a_near γ hγ)
  have h3 := (h.range hγ).accShear_nonneg
  have h4 : 0 ≤ (1 - κ * γ) * accShear κ γ :=
    mul_nonneg (by nlinarith [h.κu, hγ.1]) h3
  have h5 := h.le_a_one hγ (by linarith)
  simp only [horizontal] at h2
  rw [abs_le]
  constructor <;> linarith

theorem sqn_le_inner (hγ : γ ∈ J) (h1 : γ ≤ 1 / 100) :
    sqn δ a l γ ≤ ((1 + 1 / 10 ^ 5) * (δ + γ ^ 2 / 2)) ^ 2 := by
  have hδ := h.δ0
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (h.a_le_inner hγ h1) 2
  rw [sq_abs] at h2
  have h3 : |l γ| ≤ (1 + 1 / 10 ^ 5) * (γ ^ 2 / 2) + δ / 10 ^ 6 := by
    have h5 := abs_le.mp (h.l_near γ hγ)
    have h6 := (h.range hγ).accShear_le
    have h7 := (h.range hγ).accShear_nonneg
    rw [abs_le]
    constructor <;> linarith [sq_nonneg γ]
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)
  have h6 := mul_nonneg hδ.le (sq_nonneg γ)
  simp only [sqn]
  nlinarith [sq_nonneg δ, sq_nonneg (γ ^ 2)]

theorem sqn_inner (hγ : γ ∈ Icc 0 (√δ)) :
    499 / 500 * δ ^ 2 ≤ sqn δ a l γ ∧ sqn δ a l γ ≤ 127 / 100 * δ ^ 2 := by
  have hδ := h.δ0
  have hδ1 := h.δ1
  have hs : √δ ≤ 1 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num at hδ1 ⊢; linarith
  have h2 : γ ^ 2 ≤ δ := by
    calc γ ^ 2 ≤ √δ ^ 2 := pow_le_pow_left₀ hγ.1 hγ.2 2
      _ = δ := Real.sq_sqrt hδ.le
  have hJ : γ ∈ J := ⟨hγ.1, by linarith [hγ.2]⟩
  constructor
  · have h3 : 999 / 1000 ≤ a γ := by
      have h4 := (abs_le.mp (h.a_near γ hJ)).1
      have h5 := (h.range hJ).one_sub_le_horizontal
      norm_num at hδ1 h4
      linarith
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h3 2) (sq_nonneg δ)
    simp only [sqn]
    linarith [sq_nonneg (l γ), sq_nonneg δ]
  · have h3 := h.a_le_inner hJ (by linarith [hγ.2])
    have h4 : |l γ| ≤ 51 / 100 * δ := by
      have h5 := abs_le.mp (h.l_near γ hJ)
      have h6 := (h.range hJ).accShear_le
      have h7 := (h.range hJ).accShear_nonneg
      rw [abs_le]
      constructor <;> linarith
    have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs] at h5 h6
    have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg δ)
    simp only [sqn]
    norm_num at h7
    nlinarith [sq_nonneg δ]

/-- The coefficients of the wave equation for the covector `(a, l / δ)`. -/
theorem toCoef {β : ℝ} (hβ : |β - 1| ≤ 1 / 10 ^ 6) :
    Coef κ δ a a' (fun γ => β / sqn δ a l γ) := by
  have hβ1 := abs_le.mp hβ
  have hβ0 : 0 < β := by linarith
  have hδ := h.δ0
  refine ⟨h.κl, h.κu, h.δ0, h.δ1, ?_, h.da, fun γ hγ => (h.a_near γ hγ).trans (by norm_num),
    fun γ hγ => (h.a'_near γ hγ).trans (by norm_num), fun γ hγ => div_pos hβ0 (h.sqn_pos hγ),
    fun γ hγ => ?_, fun γ hγ => ?_, fun γ hγ => ?_, fun γ hγ => ?_⟩
  · refine continuousOn_const.div ?_ fun γ hγ => (h.sqn_pos hγ).ne'
    have ca : ContinuousOn a J := fun γ hγ => (h.da γ hγ).continuousWithinAt
    have cl : ContinuousOn l J := fun γ hγ => (h.dl γ hγ).continuousWithinAt
    exact (continuousOn_const.mul (ca.pow 2)).add (cl.pow 2)
  · rw [div_mul_eq_mul_div, div_le_iff₀ (h.sqn_pos hγ)]
    have h1 := h.accShear_sq_le hγ
    have h2 := mul_le_mul_of_nonneg_left h1 hβ0.le
    have h3 := (h.sqn_pos hγ).le
    have h4 : β * ((1 + 1 / 10 ^ 4) * sqn δ a l γ) ≤
        (1 + 1 / 10 ^ 6) * ((1 + 1 / 10 ^ 4) * sqn δ a l γ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · have h1 := h.sqn_inner hγ
    have hJ : γ ∈ J := ⟨hγ.1, hγ.2.trans (by
      rw [Real.sqrt_le_left (by norm_num)]; have := h.δ1; norm_num at this ⊢; linarith)⟩
    have h2 := h.sqn_pos hJ
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      nlinarith [sq_nonneg δ]
    · rw [div_mul_eq_mul_div, div_le_iff₀ h2]
      nlinarith [sq_nonneg δ]
  · have hJ : γ ∈ J := ⟨by linarith [hγ.1], hγ.2⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (h.sqn_pos hJ)]
    have h1 := h.sqn_le_late hJ hγ.1
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - 1 / 10 ^ 6 ≤ β)
      (sq_nonneg (accShear κ γ))
    linarith [sq_nonneg (accShear κ γ)]
  · have hJ : γ ∈ J := ⟨hγ.1, by linarith [hγ.2]⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (h.sqn_pos hJ), one_mul]
    refine (h.sqn_le_inner hJ hγ.2).trans ?_
    have h1 : 101 / 100 * (δ + γ ^ 2 / 2) ≤ 2 * δ + 101 / 100 * (γ ^ 2 / 2) := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 1 - 1 / 10 ^ 6 ≤ β)
      (sq_nonneg (2 * δ + 101 / 100 * (γ ^ 2 / 2)))
    rw [mul_pow] at h2 ⊢
    have h4 := sq_nonneg (δ + γ ^ 2 / 2)
    norm_num at h2 h3 ⊢
    linarith

/-- The angular velocity of the covector. -/
theorem angular_near (hγ : γ ∈ J) :
    |a γ * l' γ - l γ * a' γ + (shearRate κ γ - κ * accShear κ γ ^ 2)| ≤
      1 / 10 ^ 4 * (γ + δ) := by
  have hr := h.range hγ
  have e : a γ * l' γ - l γ * a' γ + (shearRate κ γ - κ * accShear κ γ ^ 2) =
      (a γ - horizontal κ γ) * l' γ + horizontal κ γ * (l' γ + shearRate κ γ) -
        (l γ + accShear κ γ) * a' γ + accShear κ γ * (a' γ - slope κ γ) := by
    simp only [horizontal, slope]; ring
  have hδ := h.δ0
  have hδ1 := h.δ1
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have b1 : |l' γ| ≤ 2 * (γ + δ) := by
    have h1 := abs_le.mp (h.l'_near γ hγ)
    rw [abs_le]
    constructor <;> linarith [hr.shearRate_nonneg, hr.shearRate_le]
  have b2 : |horizontal κ γ| ≤ 3 / 2 := abs_le.mpr ⟨hr.le_horizontal, hr.horizontal_le⟩
  have b3 : |a' γ| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub (a' γ) (slope κ γ)
    linarith [h.a'_near γ hγ, hr.abs_slope_le]
  have b4 : γ ^ 2 ≤ 23 / 5 * γ := by nlinarith
  have b5 : |accShear κ γ| ≤ 23 / 10 * γ := by
    rw [abs_of_nonneg hr.accShear_nonneg]
    linarith [hr.accShear_le]
  have t1 : |(a γ - horizontal κ γ) * l' γ| ≤ 1 / 10 ^ 6 * (2 * (γ + δ)) := by
    rw [abs_mul]; exact mul_le_mul (h.a_near γ hγ) b1 (abs_nonneg _) (by norm_num)
  have t2 : |horizontal κ γ * (l' γ + shearRate κ γ)| ≤ 3 / 2 * (1 / 10 ^ 6 * (γ + δ)) := by
    rw [abs_mul]; exact mul_le_mul b2 (h.l'_near γ hγ) (abs_nonneg _) (by norm_num)
  have t3 : |(l γ + accShear κ γ) * a' γ| ≤ 1 / 10 ^ 6 * (γ ^ 2 + δ) * 3 := by
    rw [abs_mul]; exact mul_le_mul (h.l_near γ hγ) b3 (abs_nonneg _) (by positivity)
  have t4 : |accShear κ γ * (a' γ - slope κ γ)| ≤ 23 / 10 * γ * (1 / 10 ^ 6) := by
    rw [abs_mul]; exact mul_le_mul b5 (h.a'_near γ hγ) (abs_nonneg _) (by positivity)
  rw [e]
  have s1 := abs_add_le ((a γ - horizontal κ γ) * l' γ + horizontal κ γ * (l' γ + shearRate κ γ) -
        (l γ + accShear κ γ) * a' γ) (accShear κ γ * (a' γ - slope κ γ))
  have s2 := abs_sub ((a γ - horizontal κ γ) * l' γ + horizontal κ γ * (l' γ + shearRate κ γ))
        ((l γ + accShear κ γ) * a' γ)
  have s3 := abs_add_le ((a γ - horizontal κ γ) * l' γ) (horizontal κ γ * (l' γ + shearRate κ γ))
  linarith

theorem abs_angular_le (hγ : γ ∈ J) : |a γ * l' γ - l γ * a' γ| ≤ 10 := by
  have h1 := h.angular_near hγ
  have h2 := (h.range hγ).abs_angular_le
  have h3 := h.δ1
  have h4 := abs_sub_le (a γ * l' γ - l γ * a' γ)
    (-(shearRate κ γ - κ * accShear κ γ ^ 2)) 0
  rw [sub_neg_eq_add, sub_zero, sub_zero, abs_neg] at h4
  linarith [hγ.2]

theorem angular_nonpos (hγ : γ ∈ Icc δ 1) : a γ * l' γ - l γ * a' γ ≤ 0 := by
  have hJ : γ ∈ J := ⟨h.δ0.le.trans hγ.1, by linarith [hγ.2]⟩
  have h1 := (abs_le.mp (h.angular_near hJ)).2
  have h2 := (h.range hJ).le_angular hγ.2
  linarith [hγ.1, h.δ0]

theorem l_neg (hγ : γ ∈ Icc (√δ / 10) (23 / 5)) : l γ < 0 := by
  have hs : 0 < √δ := Real.sqrt_pos.mpr h.δ0
  have hJ : γ ∈ J := ⟨by linarith [hγ.1], hγ.2⟩
  have h1 := h.l_le hJ
  have h2 : (√δ / 10) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (by positivity) hγ.1 2
  rw [div_pow, Real.sq_sqrt h.δ0.le] at h2
  linarith [h.δ0]

end Cov

end TruthMines.BoussinesqPlaneBlowup.Ray

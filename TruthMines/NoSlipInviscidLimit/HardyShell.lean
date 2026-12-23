module

public import TruthMines.NoSlipInviscidLimit.Tangency

/-!
# A Hardy identity in a shell

For a stream function `φ` that vanishes on the boundary, the quantity `ρ ∇φ - φ ∇ρ` equals
`ρ² ∇(φ / ρ)`. Its component along the boundary is `ρ` times the normal velocity. An exact identity
expresses a weighted integral of its square by the product of `φ` and the vorticity. In a shell
`{2h < -ρ ≤ 2k}` the integral with the weight `|ρ|⁻³` is therefore bounded by the vorticity in the
shell and a constant that does not depend on the ratio `k / h`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

section Identity

variable {Ω : SmoothDomain} {φ : Plane → ℝ} {g : ℝ → ℝ}

variable (Ω) in
/-- The square of `ρ ∇φ - φ ∇ρ`, which is `ρ² ∇(φ / ρ)` away from the boundary. -/
def relGradSq (φ : Plane → ℝ) (x : Plane) : ℝ :=
  (Ω.ρ x * pd 0 φ x - φ x * pd 0 Ω.ρ x) ^ 2 + (Ω.ρ x * pd 1 φ x - φ x * pd 1 Ω.ρ x) ^ 2

theorem relGradSq_nonneg (φ : Plane → ℝ) (x : Plane) : 0 ≤ relGradSq Ω φ x := by
  unfold relGradSq
  positivity

theorem continuous_relGradSq (hφ : ContDiff ℝ ∞ φ) : Continuous (relGradSq Ω φ) := by
  have h1 := Ω.smooth.continuous
  have h2 := hφ.continuous
  have h3 : ∀ i, Continuous (pd i φ) := fun i => (contDiff_pd i hφ).continuous
  have h4 : ∀ i, Continuous (pd i Ω.ρ) := fun i => (contDiff_pd i Ω.smooth).continuous
  exact (((h1.mul (h3 0)).sub (h2.mul (h4 0))).pow 2).add
    (((h1.mul (h3 1)).sub (h2.mul (h4 1))).pow 2)

/-- The coefficient of `φ² |∇ρ|²` in the identity. -/
def gradCoeff (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  3 * g s + 3 * s * deriv g s + s ^ 2 * deriv (deriv g) s / 2

/-- The coefficient of `φ² Δρ` in the identity. -/
def lapCoeff (g : ℝ → ℝ) (s : ℝ) : ℝ := (4 * s * g s + s ^ 2 * deriv g s) / 2

theorem contDiff_lapCoeff (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lapCoeff g) :=
  (((contDiff_const.mul contDiff_id).mul hg).add
    ((contDiff_id.pow 2).mul (contDiff_infty_iff_deriv.mp hg).2)).div_const 2

theorem contDiff_gradCoeff (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (gradCoeff g) := by
  have hg1 := (contDiff_infty_iff_deriv.mp hg).2
  have hg2 := (contDiff_infty_iff_deriv.mp hg1).2
  exact ((contDiff_const.mul hg).add ((contDiff_const.mul contDiff_id).mul hg1)).add
    (((contDiff_id.pow 2).mul hg2).div_const 2)

theorem deriv_lapCoeff (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    deriv (lapCoeff g) s = gradCoeff g s - g s := by
  have hg1 := (contDiff_infty_iff_deriv.mp hg).2
  have d0 : HasDerivAt g (deriv g s) s := (hg.differentiable (by simp) s).hasDerivAt
  have d1 : HasDerivAt (deriv g) (deriv (deriv g) s) s :=
    (hg1.differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun y => 4 * y * g y) (4 * g s + 4 * s * deriv g s) s := by
    have h := ((hasDerivAt_id s).const_mul 4).fun_mul d0
    simpa using h
  have h2 : HasDerivAt (fun y => y ^ 2 * deriv g y)
      (2 * s * deriv g s + s ^ 2 * deriv (deriv g) s) s := by
    have h := (hasDerivAt_pow 2 s).fun_mul d1
    simpa using h
  have h3 := ((h1.fun_add h2).div_const 2).deriv
  rw [show lapCoeff g = fun y => (4 * y * g y + y ^ 2 * deriv g y) / 2 from rfl, h3, gradCoeff]
  ring

variable (Ω) in
/-- The right side of the Hardy identity. -/
def hardyDensity (g : ℝ → ℝ) (φ : Plane → ℝ) (x : Plane) : ℝ :=
  φ x ^ 2 * (gradCoeff g (Ω.ρ x) * (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2) +
    lapCoeff g (Ω.ρ x) * lap Ω.ρ x) - Ω.ρ x ^ 2 * g (Ω.ρ x) * (φ x * lap φ x)

theorem continuous_hardyDensity (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) :
    Continuous (hardyDensity Ω g φ) := by
  have h1 := Ω.smooth.continuous
  have h2 := hφ.continuous
  have h3 : ∀ i, Continuous (pd i Ω.ρ) := fun i => (contDiff_pd i Ω.smooth).continuous
  exact ((h2.pow 2).mul ((((contDiff_gradCoeff hg).continuous.comp h1).mul
    (((h3 0).pow 2).add ((h3 1).pow 2))).add (((contDiff_lapCoeff hg).continuous.comp h1).mul
      (contDiff_lap Ω.smooth).continuous))).sub (((h1.pow 2).mul (hg.continuous.comp h1)).mul
        (h2.mul (contDiff_lap hφ).continuous))

/-- **Hardy identity.** For a smooth function `φ` that vanishes on the boundary and a smooth weight
`g` of the defining function. -/
theorem integral_relGradSq (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ z, Ω.ρ z = 0 → φ z = 0)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x in Ω.carrier, g (Ω.ρ x) * relGradSq Ω φ x = ∫ x in Ω.carrier, hardyDensity Ω g φ x := by
  have hρ := Ω.smooth
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun s => s ^ 2 * g s := ⟨_, rfl⟩
  have hac : ContDiff ℝ ∞ a := by
    rw [ha]
    exact (contDiff_id.pow 2).mul hg
  have da : ∀ s, deriv a s = 2 * s * g s + s ^ 2 * deriv g s := fun s => by
    have h1 : HasDerivAt (fun y => y ^ 2 * g y) (2 * s * g s + s ^ 2 * deriv g s) s := by
      have h := (hasDerivAt_pow 2 s).fun_mul (hg.differentiable (by simp) s).hasDerivAt
      simpa using h
    rw [ha, h1.deriv]
  have hk := contDiff_lapCoeff hg
  let F : Fin 2 → Plane → ℝ := fun i x =>
    a (Ω.ρ x) * (φ x * pd i φ x) - lapCoeff g (Ω.ρ x) * (φ x * φ x * pd i Ω.ρ x)
  have c1 : ∀ i, ContDiff ℝ ∞ fun x => a (Ω.ρ x) * (φ x * pd i φ x) := fun i =>
    (hac.comp hρ).mul (hφ.mul (contDiff_pd i hφ))
  have c2 : ∀ i, ContDiff ℝ ∞ fun x => lapCoeff g (Ω.ρ x) * (φ x * φ x * pd i Ω.ρ x) := fun i =>
    (hk.comp hρ).mul ((hφ.mul hφ).mul (contDiff_pd i hρ))
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => (c1 i).sub (c2 i)
  have hF0 : ∀ i z, Ω.ρ z = 0 → F i z = 0 := fun i z hz => by
    simp only [F, hφ0 z hz]
    ring
  have hdF : ∀ i x, pd i (F i) x =
      a (Ω.ρ x) * (φ x * pd i (pd i φ) x + pd i φ x * pd i φ x) +
        φ x * pd i φ x * (deriv a (Ω.ρ x) * pd i Ω.ρ x) -
      (lapCoeff g (Ω.ρ x) * (φ x * φ x * pd i (pd i Ω.ρ) x +
          pd i Ω.ρ x * (φ x * pd i φ x + φ x * pd i φ x)) +
        φ x * φ x * pd i Ω.ρ x * (deriv (lapCoeff g) (Ω.ρ x) * pd i Ω.ρ x)) := by
    intro i x
    have e1 := pd_sub i (c1 i) (c2 i) x
    have e2 := pd_mul i (f := fun y => a (Ω.ρ y)) (g := fun y => φ y * pd i φ y) (hac.comp hρ)
      (hφ.mul (contDiff_pd i hφ)) x
    have e3 := pd_mul i (f := fun y => lapCoeff g (Ω.ρ y)) (g := fun y => φ y * φ y * pd i Ω.ρ y)
      (hk.comp hρ) ((hφ.mul hφ).mul (contDiff_pd i hρ)) x
    have e4 := pd_mul i (f := fun y => φ y * φ y) (g := pd i Ω.ρ) (hφ.mul hφ)
      (contDiff_pd i hρ) x
    rw [pd_comp i hac hρ, pd_mul i hφ (contDiff_pd i hφ)] at e2
    rw [pd_comp i hk hρ, e4, pd_mul i hφ hφ] at e3
    rw [e2, e3] at e1
    exact e1
  have hpoint : ∀ x, g (Ω.ρ x) * relGradSq Ω φ x =
      (pd 0 (F 0) x + pd 1 (F 1) x) + hardyDensity Ω g φ x := by
    intro x
    rw [hdF 0, hdF 1, deriv_lapCoeff hg, da, relGradSq, hardyDensity, lap, lap, gradCoeff,
      lapCoeff, ha]
    ring
  have c4 := (contDiff_pd 0 (hF 0)).continuous
  have c5 := (contDiff_pd 1 (hF 1)).continuous
  have e1 : ∫ x in Ω.carrier, (pd 0 (F 0) x + pd 1 (F 1) x) = 0 := by
    refine (integral_carrier_add Ω c4 c5).trans ?_
    rw [integral_pd_carrier Ω 0 (hF 0) (hF0 0), integral_pd_carrier Ω 1 (hF 1) (hF0 1), add_zero]
  rw [setIntegral_congr_fun Ω.measurableSet_carrier fun x _ => hpoint x]
  refine (integral_carrier_add Ω (c4.add c5) (continuous_hardyDensity hφ hg)).trans ?_
  rw [show ∫ x in Ω.carrier, (pd 0 (F 0) + pd 1 (F 1)) x = 0 from e1, zero_add]

end Identity

section Kernel

variable {h k s : ℝ}

theorem cutProfile_eq_one (hh : 0 < h) (hs : -s ≤ h) : cutProfile h s = 1 := by
  have h1 : -s / h - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hh]
    exact hs
  rw [cutProfile, Real.smoothTransition.zero_of_nonpos h1, sub_zero]

theorem cutProfile_eq_zero (hh : 0 < h) (hs : 2 * h ≤ -s) : cutProfile h s = 0 := by
  have h1 : 2 ≤ -s / h := by rwa [le_div_iff₀ hh]
  rw [cutProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem cutProfile_nonneg (h s : ℝ) : 0 ≤ cutProfile h s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem cutProfile_le_one (h s : ℝ) : cutProfile h s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

/-- Up to the distance `h` the derivatives of the cutoff vanish. -/
theorem deriv_cutProfile_eq_zero_of_le (hh : 0 < h) (hs : -s ≤ h) :
    deriv (cutProfile h) s = 0 ∧ deriv (deriv (cutProfile h)) s = 0 := by
  have h1 : EqOn (deriv (cutProfile h)) (fun _ => 0) (Ioi (-h)) := fun r hr => by
    have h2 : cutProfile h =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact cutProfile_eq_one hh (by linarith [mem_Ioi.mp hy])
    rw [h2.deriv_eq, deriv_const]
  have h3 : EqOn (deriv (deriv (cutProfile h))) (fun _ => 0) (Ioi (-h)) := fun r hr => by
    have h4 : deriv (cutProfile h) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hr] with y hy using h1 hy
    rw [h4.deriv_eq, deriv_const]
  have hs' : s ∈ closure (Ioi (-h)) := by
    rw [closure_Ioi]
    exact mem_Ici.mpr (by linarith)
  have hc := contDiff_deriv_cutProfile h
  exact ⟨h1.closure hc.continuous continuous_const hs',
    h3.closure (contDiff_infty_iff_deriv.mp hc).2.continuous continuous_const hs'⟩

/-- Beyond the distance `2h` the derivatives of the cutoff vanish. -/
theorem deriv_cutProfile_eq_zero (hh : 0 < h) (hs : 2 * h < -s) :
    deriv (cutProfile h) s = 0 ∧ deriv (deriv (cutProfile h)) s = 0 := by
  have h1 : cutProfile h =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_neg).mem_nhds hs] with r hr
    exact cutProfile_eq_zero hh (le_of_lt hr)
  have h2 : deriv (cutProfile h) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [h1.eventually_nhds] with r hr
    rw [(show cutProfile h =ᶠ[𝓝 r] fun _ => 0 from hr).deriv_eq, deriv_const]
  exact ⟨h2.self_of_nhds, by rw [h2.deriv_eq, deriv_const]⟩

/-- The profile of a shell: one for `4h ≤ -s ≤ k`, zero for `-s ≤ 2h` and for `2k ≤ -s`. -/
def shellProfile (h k s : ℝ) : ℝ := cutProfile k s * (1 - cutProfile (2 * h) s)

/-- The weight `|s|⁻³`, cut off to the shell. -/
def shellKernel (h k s : ℝ) : ℝ := shellProfile h k s / (-s) ^ 3

theorem contDiff_shellProfile (h k : ℝ) : ContDiff ℝ ∞ (shellProfile h k) :=
  (contDiff_cutProfile k).mul (contDiff_const.sub (contDiff_cutProfile (2 * h)))

theorem shellProfile_nonneg (h k s : ℝ) : 0 ≤ shellProfile h k s :=
  mul_nonneg (cutProfile_nonneg _ _) (sub_nonneg.mpr (cutProfile_le_one _ _))

theorem shellProfile_le_one (h k s : ℝ) : shellProfile h k s ≤ 1 :=
  (mul_le_of_le_one_left (sub_nonneg.mpr (cutProfile_le_one _ _)) (cutProfile_le_one _ _)).trans
    (sub_le_self _ (cutProfile_nonneg _ _))

theorem shellProfile_eq_zero_of_le (hh : 0 < h) (hs : -s ≤ 2 * h) : shellProfile h k s = 0 := by
  rw [shellProfile, cutProfile_eq_one (by positivity) hs, sub_self, mul_zero]

theorem shellProfile_eq_zero_of_ge (hk : 0 < k) (hs : 2 * k ≤ -s) : shellProfile h k s = 0 := by
  rw [shellProfile, cutProfile_eq_zero hk hs, zero_mul]

theorem shellProfile_eq_one (hh : 0 < h) (hk : 0 < k) (h1 : 4 * h ≤ -s) (h2 : -s ≤ k) :
    shellProfile h k s = 1 := by
  rw [shellProfile, cutProfile_eq_one hk h2, cutProfile_eq_zero (by positivity) (by linarith)]
  ring

theorem contDiff_shellKernel (hh : 0 < h) (k : ℝ) : ContDiff ℝ ∞ (shellKernel h k) := by
  refine contDiff_iff_contDiffAt.mpr fun s => ?_
  by_cases hs : -s < 2 * h
  · have h1 : shellKernel h k =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_neg continuous_const).mem_nhds hs] with r hr
      rw [shellKernel, shellProfile_eq_zero_of_le hh (le_of_lt hr), zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have h1 : (-s) ^ 3 ≠ 0 := by
      have : 0 < -s := by linarith [not_lt.mp hs]
      positivity
    exact (contDiff_shellProfile h k).contDiffAt.div (contDiffAt_id.neg.pow 3) h1

theorem shellKernel_nonneg (hs : s ≤ 0) : 0 ≤ shellKernel h k s := by
  have h1 : 0 ≤ -s := by linarith
  exact div_nonneg (shellProfile_nonneg _ _ _) (by positivity)

theorem pow_mul_shellKernel (hh : 0 < h) (k s : ℝ) :
    s ^ 3 * shellKernel h k s = -shellProfile h k s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [shellProfile_eq_zero_of_le hh (by simpa using hh.le)]
    simp
  · rw [shellKernel, show (-s) ^ 3 = -s ^ 3 by ring]
    field_simp

/-- First and second derivatives of the relation between kernel and profile. -/
theorem shellKernel_relations (hh : 0 < h) (k s : ℝ) :
    2 * s * lapCoeff (shellKernel h k) s =
        s ^ 2 * shellKernel h k s - deriv (shellProfile h k) s ∧
      2 * s * gradCoeff (shellKernel h k) s = -deriv (deriv (shellProfile h k)) s := by
  have hg := contDiff_shellKernel hh k
  have hg1 := (contDiff_infty_iff_deriv.mp hg).2
  have d0 : ∀ s, HasDerivAt (shellKernel h k) (deriv (shellKernel h k) s) s := fun s =>
    (hg.differentiable (by simp) s).hasDerivAt
  have d1 : ∀ s, HasDerivAt (deriv (shellKernel h k)) (deriv (deriv (shellKernel h k)) s) s :=
    fun s => (hg1.differentiable (by simp) s).hasDerivAt
  have hT : (fun y => y ^ 3 * shellKernel h k y) = fun y => -shellProfile h k y :=
    funext fun y => pow_mul_shellKernel hh k y
  have e1 : ∀ s, 3 * s ^ 2 * shellKernel h k s + s ^ 3 * deriv (shellKernel h k) s =
      -deriv (shellProfile h k) s := fun s => by
    have h1 : HasDerivAt (fun y => y ^ 3 * shellKernel h k y)
        (3 * s ^ 2 * shellKernel h k s + s ^ 3 * deriv (shellKernel h k) s) s := by
      have h := (hasDerivAt_pow 3 s).fun_mul (d0 s)
      simpa using h
    rw [← h1.deriv, hT, deriv.fun_neg]
  have e2 : 6 * s * shellKernel h k s + 6 * s ^ 2 * deriv (shellKernel h k) s +
      s ^ 3 * deriv (deriv (shellKernel h k)) s = -deriv (deriv (shellProfile h k)) s := by
    have h1 : HasDerivAt
        (fun y => 3 * y ^ 2 * shellKernel h k y + y ^ 3 * deriv (shellKernel h k) y)
        ((6 * s * shellKernel h k s + 3 * s ^ 2 * deriv (shellKernel h k) s) +
          (3 * s ^ 2 * deriv (shellKernel h k) s +
            s ^ 3 * deriv (deriv (shellKernel h k)) s)) s := by
      have h2 := (((hasDerivAt_pow 2 s).const_mul 3).fun_mul (d0 s)).fun_add
        ((hasDerivAt_pow 3 s).fun_mul (d1 s))
      refine h2.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have h3 : (fun y => 3 * y ^ 2 * shellKernel h k y + y ^ 3 * deriv (shellKernel h k) y) =
        fun y => -deriv (shellProfile h k) y := funext e1
    have h4 := h1.deriv
    rw [h3, deriv.fun_neg] at h4
    rw [h4]
    ring
  refine ⟨?_, ?_⟩
  · rw [lapCoeff]
    linear_combination e1 s
  · rw [gradCoeff]
    linear_combination e2

theorem deriv_shellProfile (h k s : ℝ) : deriv (shellProfile h k) s =
    deriv (cutProfile k) s * (1 - cutProfile (2 * h) s) -
      cutProfile k s * deriv (cutProfile (2 * h)) s := by
  have d : ∀ r, HasDerivAt (cutProfile r) (deriv (cutProfile r) s) s := fun r =>
    ((contDiff_cutProfile r).differentiable (by simp) s).hasDerivAt
  have h1 := ((d k).fun_mul ((d (2 * h)).const_sub 1)).deriv
  rw [show shellProfile h k = fun s => cutProfile k s * (1 - cutProfile (2 * h) s) from rfl, h1]
  ring

theorem deriv_deriv_shellProfile (h k s : ℝ) : deriv (deriv (shellProfile h k)) s =
    deriv (deriv (cutProfile k)) s * (1 - cutProfile (2 * h) s) -
      2 * (deriv (cutProfile k) s * deriv (cutProfile (2 * h)) s) -
        cutProfile k s * deriv (deriv (cutProfile (2 * h))) s := by
  have d : ∀ r, HasDerivAt (cutProfile r) (deriv (cutProfile r) s) s := fun r =>
    ((contDiff_cutProfile r).differentiable (by simp) s).hasDerivAt
  have d' : ∀ r, HasDerivAt (deriv (cutProfile r)) (deriv (deriv (cutProfile r)) s) s := fun r =>
    ((contDiff_deriv_cutProfile r).differentiable (by simp) s).hasDerivAt
  have h1 := (((d' k).fun_mul ((d (2 * h)).const_sub 1)).fun_sub
    ((d k).fun_mul (d' (2 * h)))).deriv
  rw [show deriv (shellProfile h k) = fun s => deriv (cutProfile k) s * (1 - cutProfile (2 * h) s) -
    cutProfile k s * deriv (cutProfile (2 * h)) s from funext (deriv_shellProfile h k), h1]
  ring

/-- Bounds for the derivatives of the profile. They are large only in the part of the shell next to
its lower end. -/
theorem exists_bound_shellProfile : ∃ P : ℝ, 1 ≤ P ∧ ∀ h k, 0 < h → 2 * h ≤ k → ∀ s, s < 0 →
    -s * |deriv (shellProfile h k) s| ≤ P ∧
      |deriv (shellProfile h k) s| ≤ P / k + (if -s ≤ 4 * h then P / h else 0) ∧
      -s * |deriv (deriv (shellProfile h k)) s| ≤ P / k + (if -s ≤ 4 * h then P / h else 0) ∧
      (2 * k < -s → deriv (shellProfile h k) s = 0 ∧ deriv (deriv (shellProfile h k)) s = 0) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_cutProfile
  have hC0 : 0 < C := by linarith
  -- a cutoff at height `r`
  have hcut : ∀ r, 0 < r → ∀ s, s < 0 → -s * |deriv (cutProfile r) s| ≤ 2 * C ∧
      -s * |deriv (deriv (cutProfile r)) s| ≤ if -s ≤ 2 * r then 2 * C / r else 0 := by
    intro r hr s hs
    by_cases h1 : -s ≤ 2 * r
    · rw [ite_eq_left h1]
      have h2 := hb r hr s
      constructor
      · calc -s * |deriv (cutProfile r) s| ≤ 2 * r * (C / r) :=
              mul_le_mul h1 h2.1 (abs_nonneg _) (by positivity)
          _ = 2 * C := by field_simp
      · calc -s * |deriv (deriv (cutProfile r)) s| ≤ 2 * r * (C / r ^ 2) :=
              mul_le_mul h1 h2.2 (abs_nonneg _) (by positivity)
          _ = 2 * C / r := by field_simp
    · have h2 := deriv_cutProfile_eq_zero hr (not_le.mp h1)
      rw [ite_eq_right h1, h2.1, h2.2, abs_zero, mul_zero]
      exact ⟨by positivity, le_rfl⟩
  refine ⟨6 * C ^ 2, by nlinarith, fun h k hh hhk s hs => ?_⟩
  have hk : 0 < k := by linarith
  have h2h : 0 < 2 * h := by positivity
  have hs0 : 0 < -s := by linarith
  have a1 := hcut k hk s hs
  have a2 := hcut (2 * h) h2h s hs
  have b1 : |1 - cutProfile (2 * h) s| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (cutProfile_le_one _ _))]
    exact sub_le_self _ (cutProfile_nonneg _ _)
  have b2 : |cutProfile k s| ≤ 1 := by
    rw [abs_of_nonneg (cutProfile_nonneg _ _)]
    exact cutProfile_le_one _ _
  have hCC : C ≤ C ^ 2 := by nlinarith
  have b3 : |deriv (shellProfile h k) s| ≤
      |deriv (cutProfile k) s| + |deriv (cutProfile (2 * h)) s| := by
    rw [deriv_shellProfile]
    refine (abs_sub_le_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) b1
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) b2
  refine ⟨?_, ?_, ?_, fun hsk => ?_⟩
  · calc -s * |deriv (shellProfile h k) s|
        ≤ -s * (|deriv (cutProfile k) s| + |deriv (cutProfile (2 * h)) s|) := by gcongr
      _ = -s * |deriv (cutProfile k) s| + -s * |deriv (cutProfile (2 * h)) s| := by ring
      _ ≤ 2 * C + 2 * C := add_le_add a1.1 a2.1
      _ ≤ 6 * C ^ 2 := by linarith
  · refine b3.trans (add_le_add ((hb k hk s).1.trans ?_) ?_)
    · gcongr
      linarith [sq_nonneg C]
    · split_ifs with h1
      · refine (hb (2 * h) h2h s).1.trans ?_
        rw [div_le_div_iff₀ h2h hh]
        nlinarith
      · rw [(deriv_cutProfile_eq_zero h2h (by linarith [not_le.mp h1])).1, abs_zero]
  · have h1 : |deriv (cutProfile k) s| ≤ C / k := (hb k hk s).1
    have h2 : -s * |deriv (deriv (cutProfile k)) s| ≤ 2 * C / k := by
      refine a1.2.trans ?_
      split_ifs
      · exact le_rfl
      · positivity
    have h3 : -s * |deriv (deriv (cutProfile (2 * h))) s| ≤ if -s ≤ 4 * h then C / h else 0 := by
      refine a2.2.trans (le_of_eq ?_)
      rw [show 2 * (2 * h) = 4 * h by ring, show 2 * C / (2 * h) = C / h by field_simp]
    have h4 : (if -s ≤ 4 * h then C / h else 0) ≤ if -s ≤ 4 * h then 6 * C ^ 2 / h else 0 := by
      split_ifs
      · gcongr
        linarith [sq_nonneg C]
      · exact le_rfl
    rw [deriv_deriv_shellProfile]
    calc -s * |deriv (deriv (cutProfile k)) s * (1 - cutProfile (2 * h) s) -
          2 * (deriv (cutProfile k) s * deriv (cutProfile (2 * h)) s) -
            cutProfile k s * deriv (deriv (cutProfile (2 * h))) s|
        ≤ -s * (|deriv (deriv (cutProfile k)) s| * 1 +
            2 * (C / k * |deriv (cutProfile (2 * h)) s|) +
              1 * |deriv (deriv (cutProfile (2 * h))) s|) := by
          gcongr
          refine (abs_sub_le_add _ _).trans (add_le_add ((abs_sub_le_add _ _).trans
            (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul]
            gcongr
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            gcongr
          · rw [abs_mul]
            gcongr
      _ = -s * |deriv (deriv (cutProfile k)) s| +
            2 * (C / k) * (-s * |deriv (cutProfile (2 * h)) s|) +
              -s * |deriv (deriv (cutProfile (2 * h))) s| := by ring
      _ ≤ 2 * C / k + 2 * (C / k) * (2 * C) + if -s ≤ 4 * h then C / h else 0 :=
          add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left a2.1 (by positivity))) h3
      _ ≤ 6 * C ^ 2 / k + if -s ≤ 4 * h then 6 * C ^ 2 / h else 0 := by
          refine add_le_add ?_ h4
          rw [show 2 * C / k + 2 * (C / k) * (2 * C) = (2 * C + 4 * C ^ 2) / k by ring]
          gcongr
          linarith
  · have h1 := deriv_cutProfile_eq_zero hk hsk
    have h2 := deriv_cutProfile_eq_zero h2h (by linarith : 2 * (2 * h) < -s)
    rw [deriv_shellProfile, deriv_deriv_shellProfile, h1.1, h1.2, h2.1, h2.2]
    constructor <;> ring

/-- The coefficients of the Hardy identity for the kernel of a shell. -/
theorem shellCoeff_le (hh : 0 < h) (hs : s < 0) {P q : ℝ}
    (h1 : -s * |deriv (shellProfile h k) s| ≤ P)
    (h2 : -s * |deriv (deriv (shellProfile h k)) s| ≤ q) :
    s ^ 2 * |lapCoeff (shellKernel h k) s| ≤ (1 + P) / 2 ∧
      s ^ 2 * |gradCoeff (shellKernel h k) s| ≤ q / 2 := by
  obtain ⟨r1, r2⟩ := shellKernel_relations hh k s
  have r0 := pow_mul_shellKernel hh k s
  have hs0 : |s| = -s := abs_of_neg hs
  constructor
  · have e1 : 2 * (s ^ 2 * lapCoeff (shellKernel h k) s) =
        -(shellProfile h k s + s * deriv (shellProfile h k) s) := by
      linear_combination s * r1 + r0
    have e2 : 2 * (s ^ 2 * |lapCoeff (shellKernel h k) s|) =
        |shellProfile h k s + s * deriv (shellProfile h k) s| := by
      rw [← abs_neg (shellProfile h k s + _), ← e1, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg s)]
    have e3 : |shellProfile h k s + s * deriv (shellProfile h k) s| ≤ 1 + P := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (shellProfile_nonneg _ _ _)]
        exact shellProfile_le_one _ _ _
      · rw [abs_mul, hs0]
        exact h1
    linarith
  · have e1 : 2 * (s ^ 2 * gradCoeff (shellKernel h k) s) =
        -(s * deriv (deriv (shellProfile h k)) s) := by
      linear_combination s * r2
    have e2 : 2 * (s ^ 2 * |gradCoeff (shellKernel h k) s|) =
        -s * |deriv (deriv (shellProfile h k)) s| := by
      rw [← hs0, ← abs_mul, ← abs_neg (s * _), ← e1, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg s)]
    linarith

end Kernel

end TruthMines.NoSlipInviscidLimit

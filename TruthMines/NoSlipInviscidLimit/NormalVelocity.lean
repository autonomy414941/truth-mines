module

public import TruthMines.NoSlipInviscidLimit.Frame
public import TruthMines.NoSlipInviscidLimit.HardyShell

/-!
# The normal velocity in a shell near the wall

The Hardy identity bounds the normal velocity in a shell by the `L¹` norm of the vorticity in the
shell. If the speed is at most `M`, the integral of `|ρ|⁻³ |ρ ∇φ - φ ∇ρ|²` over the shell is at most
`C M ∫ |Δφ| + C M²`, and `C` does not depend on the ratio of the two radii of the shell. The
integral of the vorticity itself over the shell is bounded by the speed. It is therefore enough to
know the part of the vorticity with one sign.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable {Ω : SmoothDomain} {φ f : Plane → ℝ} {h k : ℝ}

section Shell

variable (Ω) in
theorem exists_bound_rho : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ Ω.carrier,
    (∀ i, |pd i Ω.ρ x| ≤ B) ∧ ∀ i j, |pd i (pd j Ω.ρ) x| ≤ B := by
  have h1 : ∀ i, ContDiff ℝ ∞ (pd i Ω.ρ) := fun i => contDiff_pd i Ω.smooth
  let F : Plane → ℝ := fun x => (∑ i, |pd i Ω.ρ x|) + ∑ i, ∑ j, |pd i (pd j Ω.ρ) x|
  have hF : Continuous F := (continuous_finsetSum _ fun i _ => (h1 i).continuous.abs).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (contDiff_pd i (h1 j)).continuous.abs)
  obtain ⟨C, hC⟩ := Ω.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun x hx => ?_⟩
  have h2 : (∑ i, |pd i Ω.ρ x|) + ∑ i, ∑ j, |pd i (pd j Ω.ρ) x| ≤ max 1 C :=
    ((le_abs_self _).trans (hC x (subset_closure hx))).trans (le_max_right _ _)
  have h3 : 0 ≤ ∑ i, |pd i Ω.ρ x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4 : 0 ≤ ∑ i, ∑ j, |pd i (pd j Ω.ρ) x| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · intro i
    have h5 := Finset.single_le_sum (f := fun i => |pd i Ω.ρ x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith
  · intro i j
    have h5 := Finset.single_le_sum (f := fun i => ∑ j, |pd i (pd j Ω.ρ) x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h6 := Finset.single_le_sum (f := fun j => |pd i (pd j Ω.ρ) x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith

theorem sum_sq_le {x : Plane} {B : ℝ} (h1 : ∀ i, |pd i Ω.ρ x| ≤ B) :
    pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2 ≤ 2 * B ^ 2 := by
  have h3 : ∀ i, pd i Ω.ρ x ^ 2 ≤ B ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
  linarith [h3 0, h3 1]

theorem abs_pd_le {x : Plane} {M : ℝ} (h1 : ‖rotGrad φ x‖ ≤ M) :
    |pd 0 φ x| ≤ M ∧ |pd 1 φ x| ≤ M := by
  have h2 := (PiLp.norm_apply_le (rotGrad φ x) 1).trans h1
  have h3 := (PiLp.norm_apply_le (rotGrad φ x) 0).trans h1
  rw [rotGrad_apply_one, Real.norm_eq_abs] at h2
  rw [rotGrad_apply_zero, Real.norm_eq_abs, abs_neg] at h3
  exact ⟨h2, h3⟩

/-- Beyond the shell the right side of the Hardy identity vanishes. -/
theorem hardyDensity_eq_zero (hh : 0 < h) (hk : 0 < k) {x : Plane}
    (h0 : deriv (shellProfile h k) (Ω.ρ x) = 0 ∧ deriv (deriv (shellProfile h k)) (Ω.ρ x) = 0)
    (hxk : 2 * k < -(Ω.ρ x)) : hardyDensity Ω (shellKernel h k) φ x = 0 := by
  obtain ⟨r1, r2⟩ := shellKernel_relations hh k (Ω.ρ x)
  have hg : shellKernel h k (Ω.ρ x) = 0 := by
    rw [shellKernel, shellProfile_eq_zero_of_ge hk hxk.le, zero_div]
  have hs : 2 * Ω.ρ x ≠ 0 := by
    have : 2 * Ω.ρ x < 0 := by linarith
    exact this.ne
  rw [hg, h0.1, mul_zero, sub_zero] at r1
  rw [h0.2, neg_zero] at r2
  rw [hardyDensity, hg, (mul_eq_zero.mp r1).resolve_left hs, (mul_eq_zero.mp r2).resolve_left hs]
  ring

/-- Pointwise bound for the right side of the Hardy identity in the strip. -/
theorem hardyDensity_le (hh : 0 < h) {x : Plane} (hx : Ω.ρ x < 0) {P B D q : ℝ} (hB : 1 ≤ B)
    (h1 : ∀ i, |pd i Ω.ρ x| ≤ B) (h2 : ∀ i j, |pd i (pd j Ω.ρ) x| ≤ B)
    (hφ : |φ x| ≤ D * (-(Ω.ρ x)))
    (p1 : -(Ω.ρ x) * |deriv (shellProfile h k) (Ω.ρ x)| ≤ P)
    (p2 : -(Ω.ρ x) * |deriv (deriv (shellProfile h k)) (Ω.ρ x)| ≤ q) :
    hardyDensity Ω (shellKernel h k) φ x ≤ D * (shellProfile h k (Ω.ρ x) * |lap φ x|) +
      (D ^ 2 * (B * (1 + P)) + D ^ 2 * (B ^ 2 * q)) := by
  obtain ⟨q1, q2⟩ := shellCoeff_le hh hx p1 p2
  have r0 := pow_mul_shellKernel hh k (Ω.ρ x)
  have hB0 : 0 ≤ B := by linarith
  have hg0 : 0 ≤ shellKernel h k (Ω.ρ x) := shellKernel_nonneg hx.le
  have hφ2 : φ x ^ 2 ≤ D ^ 2 * Ω.ρ x ^ 2 := by
    calc φ x ^ 2 = |φ x| ^ 2 := (sq_abs _).symm
      _ ≤ (D * (-(Ω.ρ x))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hφ 2
      _ = _ := by ring
  have hS := sum_sq_le h1
  have hR : |lap Ω.ρ x| ≤ 2 * B := (abs_add_le _ _).trans (by linarith [h2 0 0, h2 1 1])
  have t1 : φ x ^ 2 * (gradCoeff (shellKernel h k) (Ω.ρ x) *
      (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2)) ≤ D ^ 2 * (B ^ 2 * q) := by
    calc φ x ^ 2 * (gradCoeff (shellKernel h k) (Ω.ρ x) * (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2))
        ≤ φ x ^ 2 * (|gradCoeff (shellKernel h k) (Ω.ρ x)| *
            (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2)) := by
          gcongr
          exact le_abs_self _
      _ ≤ (D ^ 2 * Ω.ρ x ^ 2) * (|gradCoeff (shellKernel h k) (Ω.ρ x)| * (2 * B ^ 2)) := by
          gcongr
      _ = D ^ 2 * (2 * B ^ 2) * (Ω.ρ x ^ 2 * |gradCoeff (shellKernel h k) (Ω.ρ x)|) := by ring
      _ ≤ D ^ 2 * (2 * B ^ 2) * (q / 2) := mul_le_mul_of_nonneg_left q2 (by positivity)
      _ = _ := by ring
  have t2 : φ x ^ 2 * (lapCoeff (shellKernel h k) (Ω.ρ x) * lap Ω.ρ x) ≤
      D ^ 2 * (B * (1 + P)) := by
    calc φ x ^ 2 * (lapCoeff (shellKernel h k) (Ω.ρ x) * lap Ω.ρ x)
        ≤ φ x ^ 2 * (|lapCoeff (shellKernel h k) (Ω.ρ x)| * |lap Ω.ρ x|) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_mul _ _).le) (sq_nonneg _)
      _ ≤ (D ^ 2 * Ω.ρ x ^ 2) * (|lapCoeff (shellKernel h k) (Ω.ρ x)| * (2 * B)) := by
          gcongr
      _ = D ^ 2 * (2 * B) * (Ω.ρ x ^ 2 * |lapCoeff (shellKernel h k) (Ω.ρ x)|) := by ring
      _ ≤ D ^ 2 * (2 * B) * ((1 + P) / 2) := mul_le_mul_of_nonneg_left q1 (by positivity)
      _ = _ := by ring
  have t3 : -(Ω.ρ x ^ 2 * shellKernel h k (Ω.ρ x) * (φ x * lap φ x)) ≤
      D * (shellProfile h k (Ω.ρ x) * |lap φ x|) := by
    calc -(Ω.ρ x ^ 2 * shellKernel h k (Ω.ρ x) * (φ x * lap φ x))
        ≤ |Ω.ρ x ^ 2 * shellKernel h k (Ω.ρ x) * (φ x * lap φ x)| := neg_le_abs _
      _ = Ω.ρ x ^ 2 * shellKernel h k (Ω.ρ x) * (|φ x| * |lap φ x|) := by
          rw [abs_mul, abs_mul (φ x), abs_of_nonneg (mul_nonneg (sq_nonneg _) hg0)]
      _ ≤ Ω.ρ x ^ 2 * shellKernel h k (Ω.ρ x) * (D * (-(Ω.ρ x)) * |lap φ x|) := by
          gcongr
      _ = D * (-(Ω.ρ x ^ 3 * shellKernel h k (Ω.ρ x)) * |lap φ x|) := by ring
      _ = _ := by rw [r0, neg_neg]
  rw [hardyDensity, mul_add]
  linarith

variable (Ω) in
/-- The integral of a function that is bounded by constants on two strips. -/
theorem integral_le_two_strips {F : Plane → ℝ} (hF : Continuous F) {a b r r' : ℝ}
    (hpt : ∀ x ∈ Ω.carrier, F x ≤
      (Ω.strip r).indicator (fun _ => a) x + (Ω.strip r').indicator (fun _ => b) x) :
    ∫ x in Ω.carrier, F x ≤ a * volume.real (Ω.strip r) + b * volume.real (Ω.strip r') := by
  have hS := Ω.measurableSet_strip
  have s1 : ∀ r, Ω.carrier ∩ Ω.strip r = Ω.strip r := fun r => inter_eq_right.mpr fun x hx => hx.1
  have i1 : ∀ r c, Integrable (fun x => (Ω.strip r).indicator (fun _ => (c : ℝ)) x)
      (volume.restrict Ω.carrier) := fun r c => (integrable_const c).indicator (hS r)
  refine (setIntegral_mono_on (integrable_carrier_of_continuous Ω hF)
    ((i1 r a).fun_add (i1 r' b)) Ω.measurableSet_carrier hpt).trans (le_of_eq ?_)
  rw [integral_add (i1 r a) (i1 r' b), setIntegral_indicator (hS r), setIntegral_indicator (hS r'),
    s1, s1, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  ring

variable (Ω) in
/-- The weighted integral of `|ρ ∇φ - φ ∇ρ|²` over a shell is at most a multiple of the integral of
the absolute value of the vorticity over the shell, with a constant that does not depend on the
shell. -/
theorem exists_relGradSq_bound_abs : ∃ C k₀ : ℝ, 1 ≤ C ∧ 0 < k₀ ∧ ∀ φ, IsNoSlipStream Ω φ →
    ∀ M, 0 ≤ M → ∀ h k, 0 < h → 2 * h ≤ k → k ≤ k₀ → (∀ x ∈ Ω.strip k, ‖rotGrad φ x‖ ≤ M) →
      ∫ x in Ω.carrier, shellKernel h k (Ω.ρ x) * relGradSq Ω φ x ≤
        C * M * (∫ x in Ω.carrier, shellProfile h k (Ω.ρ x) * |lap φ x|) + C * M ^ 2 := by
  obtain ⟨C₁, δ, hC₁, hδ, hstream⟩ := exists_stream_bound Ω
  obtain ⟨V, h₀, hV, hh₀, hvol⟩ := Ω.exists_strip_volume
  obtain ⟨B, hB, hρ⟩ := exists_bound_rho Ω
  obtain ⟨P, hP, hprof⟩ := exists_bound_shellProfile
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hP0 : 0 ≤ P := by linarith
  refine ⟨C₁ + C₁ ^ 2 * V * (B * (1 + P) + 3 * (B ^ 2 * P)), min (δ / 2) (min h₀ 1), ?_,
    by positivity, fun φ hφ M hM h k hh hhk hk hb => ?_⟩
  · have : 0 ≤ C₁ ^ 2 * V * (B * (1 + P) + 3 * (B ^ 2 * P)) := by positivity
    linarith
  have hk0 : 0 < k := by linarith
  have hkδ : 2 * k ≤ δ := by linarith [hk.trans (min_le_left _ _)]
  have hkh₀ : k ≤ h₀ := hk.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk1 : k ≤ 1 := hk.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2h : 0 < 2 * h := by positivity
  let D : ℝ := C₁ * M
  have hD : 0 ≤ D := by positivity
  let a : ℝ := D ^ 2 * (B * (1 + P)) + D ^ 2 * (B ^ 2 * (P / k))
  let b : ℝ := D ^ 2 * (B ^ 2 * (P / h))
  have ha : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  let W : Plane → ℝ := fun x => shellProfile h k (Ω.ρ x) * |lap φ x|
  have hWc : Continuous W := ((contDiff_shellProfile h k).continuous.comp Ω.smooth.continuous).mul
    (contDiff_lap hφ.smooth).continuous.abs
  have hW0 : ∀ x, 0 ≤ W x := fun x => mul_nonneg (shellProfile_nonneg _ _ _) (abs_nonneg _)
  have hg := contDiff_shellKernel hh k
  have hHc := continuous_hardyDensity (Ω := Ω) hφ.smooth hg
  -- pointwise bound
  have hpt : ∀ x ∈ Ω.carrier, hardyDensity Ω (shellKernel h k) φ x - D * W x ≤
      (Ω.strip k).indicator (fun _ => a) x + (Ω.strip (2 * h)).indicator (fun _ => b) x := by
    intro x hx
    have hx0 : Ω.ρ x < 0 := hx
    obtain ⟨p1, -, p2, p3⟩ := hprof h k hh hhk (Ω.ρ x) hx0
    have n3 : 0 ≤ (Ω.strip (2 * h)).indicator (fun _ : Plane => b) x :=
      indicator_nonneg (fun _ _ => hb0) _
    by_cases hxk : x ∈ Ω.strip k
    · have hφx : |φ x| ≤ D * (-(Ω.ρ x)) :=
        hstream φ hφ M hM (2 * k) hkδ (fun y hy hyk => hb y ⟨hy, hyk⟩) x hx hxk.2
      have h1 := hardyDensity_le (φ := φ) hh hx0 hB (hρ x hx).1 (hρ x hx).2 hφx p1 p2
      have h3 : D ^ 2 * (B ^ 2 * (P / k + if -(Ω.ρ x) ≤ 4 * h then P / h else 0)) ≤
          D ^ 2 * (B ^ 2 * (P / k)) + (Ω.strip (2 * h)).indicator (fun _ => b) x := by
        rw [mul_add, mul_add]
        refine add_le_add le_rfl ?_
        by_cases h4 : -(Ω.ρ x) ≤ 4 * h
        · rw [ite_eq_left h4, indicator_of_mem (show x ∈ Ω.strip (2 * h) from ⟨hx, by linarith⟩)]
        · rw [ite_eq_right h4, mul_zero, mul_zero]
          exact n3
      rw [indicator_of_mem hxk]
      simp only [a, W]
      linarith
    · have hlt := lt_of_notMem_strip hx hxk
      rw [hardyDensity_eq_zero hh hk0 (p3 hlt) hlt]
      have n1 : 0 ≤ D * W x := mul_nonneg hD (hW0 x)
      have n2 : 0 ≤ (Ω.strip k).indicator (fun _ : Plane => a) x :=
        indicator_nonneg (fun _ _ => ha) _
      linarith
  have h1 := integral_le_two_strips Ω
    (F := fun x => hardyDensity Ω (shellKernel h k) φ x - D * W x)
      (hHc.sub (continuous_const.mul hWc)) hpt
  have h2 : ∫ x in Ω.carrier, (hardyDensity Ω (shellKernel h k) φ x - D * W x) =
      (∫ x in Ω.carrier, hardyDensity Ω (shellKernel h k) φ x) - D * ∫ x in Ω.carrier, W x := by
    rw [integral_carrier_sub Ω (g := fun x => D * W x) hHc (continuous_const.mul hWc),
      integral_const_mul]
  rw [h2] at h1
  have hI : 0 ≤ ∫ x in Ω.carrier, W x := integral_nonneg hW0
  have v1 : a * volume.real (Ω.strip k) ≤ D ^ 2 * V * (B * (1 + P) + B ^ 2 * P) := by
    calc a * volume.real (Ω.strip k) ≤ a * (V * k) :=
          mul_le_mul_of_nonneg_left (hvol k hk0 hkh₀) ha
      _ = D ^ 2 * V * (B * (1 + P) * k + B ^ 2 * P) := by
          simp only [a]
          field_simp
      _ ≤ D ^ 2 * V * (B * (1 + P) * 1 + B ^ 2 * P) := by gcongr
      _ = _ := by ring
  have v2 : b * volume.real (Ω.strip (2 * h)) ≤ D ^ 2 * V * (2 * (B ^ 2 * P)) := by
    calc b * volume.real (Ω.strip (2 * h)) ≤ b * (V * (2 * h)) :=
          mul_le_mul_of_nonneg_left (hvol (2 * h) h2h (hhk.trans hkh₀)) hb0
      _ = _ := by
          simp only [b]
          field_simp
  rw [integral_relGradSq hφ.smooth hφ.zero hg]
  have hMW : 0 ≤ M * ∫ x in Ω.carrier, W x := mul_nonneg hM hI
  have hK : 0 ≤ C₁ ^ 2 * V * (B * (1 + P) + 3 * (B ^ 2 * P)) := by positivity
  calc ∫ x in Ω.carrier, hardyDensity Ω (shellKernel h k) φ x
      ≤ D * (∫ x in Ω.carrier, W x) + D ^ 2 * V * (B * (1 + P) + 3 * (B ^ 2 * P)) := by linarith
    _ = C₁ * (M * ∫ x in Ω.carrier, W x) +
          C₁ ^ 2 * V * (B * (1 + P) + 3 * (B ^ 2 * P)) * M ^ 2 := by
        simp only [D]
        ring
    _ ≤ (C₁ + C₁ ^ 2 * V * (B * (1 + P) + 3 * (B ^ 2 * P))) * (M * ∫ x in Ω.carrier, W x) +
          (C₁ + C₁ ^ 2 * V * (B * (1 + P) + 3 * (B ^ 2 * P))) * M ^ 2 := by
        gcongr
        · linarith
        · linarith
    _ = _ := by ring

variable (Ω) in
/-- The integral of the vorticity over a shell against a slowly varying function is bounded by the
speed, whatever the ratio of the radii of the shell. -/
theorem exists_weighted_vorticity_bound : ∃ C k₀ : ℝ, 1 ≤ C ∧ 0 < k₀ ∧ ∀ φ, IsNoSlipStream Ω φ →
    ∀ M, 0 ≤ M → ∀ L, 0 ≤ L → ∀ a : Plane → ℝ, ContDiff ℝ ∞ a → ∀ h k, 0 < h → 2 * h ≤ k →
      k ≤ k₀ → (∀ x ∈ Ω.strip k, ‖rotGrad φ x‖ ≤ M) →
        (∀ x ∈ Ω.strip k, |a x| ≤ 1 ∧ ∀ i, |pd i a x| ≤ L) →
          -(∫ x in Ω.carrier, shellProfile h k (Ω.ρ x) * a x * lap φ x) ≤ C * (1 + L) * M := by
  obtain ⟨V, h₀, hV, hh₀, hvol⟩ := Ω.exists_strip_volume
  obtain ⟨B, hB, hρ⟩ := exists_bound_rho Ω
  obtain ⟨P, hP, hprof⟩ := exists_bound_shellProfile
  have hB0 : 0 ≤ B := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hK0 : 0 ≤ V * B * P := by positivity
  refine ⟨1 + 2 * V + 6 * (V * B * P), min h₀ 1, by linarith, by positivity,
    fun φ hφ M hM L hL a ha h k hh hhk hk hb hab => ?_⟩
  have hk0 : 0 < k := by linarith
  have hkh₀ : k ≤ h₀ := hk.trans (min_le_left _ _)
  have hk1 : k ≤ 1 := hk.trans (min_le_right _ _)
  have h2h : 0 < 2 * h := by positivity
  have hη : ContDiff ℝ ∞ fun x => shellProfile h k (Ω.ρ x) :=
    (contDiff_shellProfile h k).comp Ω.smooth
  let w : Plane → ℝ := fun x => shellProfile h k (Ω.ρ x) * a x
  have hw : ContDiff ℝ ∞ w := hη.mul ha
  have dw : ∀ i x, pd i w x = shellProfile h k (Ω.ρ x) * pd i a x +
      a x * (deriv (shellProfile h k) (Ω.ρ x) * pd i Ω.ρ x) := fun i x => by
    have e1 := pd_mul i hη ha x
    rw [pd_comp i (contDiff_shellProfile h k) Ω.smooth] at e1
    exact e1
  have hparts := integral_grad_mul_grad Ω hw hφ
  rw [← hparts]
  let c : ℝ := 2 * M * (L + B * (P / k))
  let d : ℝ := 2 * M * (B * (P / h))
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  have hcont : Continuous fun x => pd 0 w x * pd 0 φ x + pd 1 w x * pd 1 φ x :=
    ((contDiff_pd 0 hw).continuous.mul (contDiff_pd 0 hφ.smooth).continuous).add
      ((contDiff_pd 1 hw).continuous.mul (contDiff_pd 1 hφ.smooth).continuous)
  have hpt : ∀ x ∈ Ω.carrier, pd 0 w x * pd 0 φ x + pd 1 w x * pd 1 φ x ≤
      (Ω.strip k).indicator (fun _ => c) x + (Ω.strip (2 * h)).indicator (fun _ => d) x := by
    intro x hx
    have hx0 : Ω.ρ x < 0 := hx
    obtain ⟨-, p1, -, p3⟩ := hprof h k hh hhk (Ω.ρ x) hx0
    have n2 : 0 ≤ (Ω.strip (2 * h)).indicator (fun _ : Plane => d) x :=
      indicator_nonneg (fun _ _ => hd) _
    by_cases hxk : x ∈ Ω.strip k
    · obtain ⟨g0, g1⟩ := abs_pd_le (hb x hxk)
      obtain ⟨a0, a1⟩ := hab x hxk
      have h1 : ∀ i, |pd i w x| ≤ L + B * |deriv (shellProfile h k) (Ω.ρ x)| := fun i => by
        rw [dw]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · have h2 : |shellProfile h k (Ω.ρ x)| ≤ 1 := by
            rw [abs_of_nonneg (shellProfile_nonneg _ _ _)]
            exact shellProfile_le_one _ _ _
          simpa using abs_mul_le_of_le h2 (a1 i)
        · have h2 := abs_mul_le_of_le a0 (abs_mul_le_of_le
            (le_refl |deriv (shellProfile h k) (Ω.ρ x)|) ((hρ x hx).1 i))
          linarith
      have h2 : pd 0 w x * pd 0 φ x + pd 1 w x * pd 1 φ x ≤
          2 * M * (L + B * |deriv (shellProfile h k) (Ω.ρ x)|) := by
        have h3 := (le_abs_self _).trans (abs_mul_le_of_le (h1 0) g0)
        have h4 := (le_abs_self _).trans (abs_mul_le_of_le (h1 1) g1)
        linarith
      have h3 : 2 * M * (B * (if -(Ω.ρ x) ≤ 4 * h then P / h else 0)) ≤
          (Ω.strip (2 * h)).indicator (fun _ => d) x := by
        by_cases h4 : -(Ω.ρ x) ≤ 4 * h
        · rw [ite_eq_left h4, indicator_of_mem (show x ∈ Ω.strip (2 * h) from ⟨hx, by linarith⟩)]
        · rw [ite_eq_right h4, mul_zero, mul_zero]
          exact n2
      have h4 : 2 * M * (L + B * |deriv (shellProfile h k) (Ω.ρ x)|) ≤
          2 * M * (L + B * (P / k + if -(Ω.ρ x) ≤ 4 * h then P / h else 0)) := by gcongr
      rw [indicator_of_mem hxk]
      simp only [c]
      linarith
    · have hlt := lt_of_notMem_strip hx hxk
      have h1 : ∀ i, pd i w x = 0 := fun i => by
        rw [dw, shellProfile_eq_zero_of_ge hk0 hlt.le, (p3 hlt).1]
        ring
      rw [h1, h1, indicator_of_notMem hxk]
      linarith
  refine (integral_le_two_strips Ω hcont hpt).trans ?_
  have v1 : c * volume.real (Ω.strip k) ≤ 2 * M * V * (L + B * P) := by
    calc c * volume.real (Ω.strip k) ≤ c * (V * k) :=
          mul_le_mul_of_nonneg_left (hvol k hk0 hkh₀) hc
      _ = 2 * M * V * (L * k + B * P) := by
          simp only [c]
          field_simp
      _ ≤ 2 * M * V * (L * 1 + B * P) := by gcongr
      _ = _ := by ring
  have v2 : d * volume.real (Ω.strip (2 * h)) ≤ 2 * M * V * (2 * (B * P)) := by
    calc d * volume.real (Ω.strip (2 * h)) ≤ d * (V * (2 * h)) :=
          mul_le_mul_of_nonneg_left (hvol (2 * h) h2h (hhk.trans hkh₀)) hd
      _ = _ := by
          simp only [d]
          field_simp
  have h1 : 0 ≤ M * (1 + L) := by positivity
  have h2 : 0 ≤ 6 * (V * B * P) * (M * L) := by positivity
  have h3 : 0 ≤ 2 * V * M := by positivity
  linarith

variable (Ω) in
/-- **Shell bound.** The weighted integral of `|ρ ∇φ - φ ∇ρ|²` over a shell is at most a multiple of
the integral of `|Δφ| + a Δφ` over the shell. Here `a` is any slowly varying function with values
between `-1` and `1`. For `a = 1` only the positive part of the vorticity enters, and for `a = -1`
only the negative part. The constant does not depend on the shell. -/
theorem exists_relGradSq_bound : ∃ C k₀ : ℝ, 1 ≤ C ∧ 0 < k₀ ∧ ∀ φ, IsNoSlipStream Ω φ →
    ∀ M, 0 ≤ M → ∀ L, 0 ≤ L → ∀ a : Plane → ℝ, ContDiff ℝ ∞ a → ∀ h k, 0 < h → 2 * h ≤ k →
      k ≤ k₀ → (∀ x ∈ Ω.strip k, ‖rotGrad φ x‖ ≤ M) →
        (∀ x ∈ Ω.strip k, |a x| ≤ 1 ∧ ∀ i, |pd i a x| ≤ L) →
          ∫ x in Ω.carrier, shellKernel h k (Ω.ρ x) * relGradSq Ω φ x ≤
            C * M * (∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x)) +
              C * (1 + L) * M ^ 2 := by
  obtain ⟨C₁, k₁, hC₁, hk₁, h₁⟩ := exists_relGradSq_bound_abs Ω
  obtain ⟨C₂, k₂, hC₂, hk₂, h₂⟩ := exists_weighted_vorticity_bound Ω
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  refine ⟨C₁ * (1 + C₂), min k₁ k₂, by nlinarith, lt_min hk₁ hk₂,
    fun φ hφ M hM L hL a ha h k hh hhk hk hb hab => ?_⟩
  have hk0 : 0 < k := by linarith
  have e1 := h₁ φ hφ M hM h k hh hhk (hk.trans (min_le_left _ _)) hb
  have e2 := h₂ φ hφ M hM L hL a ha h k hh hhk (hk.trans (min_le_right _ _)) hb hab
  have hη : Continuous fun x => shellProfile h k (Ω.ρ x) :=
    (contDiff_shellProfile h k).continuous.comp Ω.smooth.continuous
  have hω : Continuous (lap φ) := (contDiff_lap hφ.smooth).continuous
  have hF : Continuous fun x => |lap φ x| + a x * lap φ x := hω.abs.add (ha.continuous.mul hω)
  have hmeas := (Ω.measurableSet_strip k).diff (Ω.measurableSet_strip h)
  have hsub : Ω.strip k \ Ω.strip h ⊆ Ω.carrier := fun x hx => hx.1.1
  have hF0 : ∀ x ∈ Ω.strip k, 0 ≤ |lap φ x| + a x * lap φ x := fun x hx => by
    have h3 := abs_mul_le_of_le (hab x hx).1 (le_refl |lap φ x|)
    linarith [neg_abs_le (a x * lap φ x)]
  -- split off the weighted integral
  have e3 : ∫ x in Ω.carrier, shellProfile h k (Ω.ρ x) * |lap φ x| =
      (∫ x in Ω.carrier, shellProfile h k (Ω.ρ x) * (|lap φ x| + a x * lap φ x)) -
        ∫ x in Ω.carrier, shellProfile h k (Ω.ρ x) * a x * lap φ x := by
    rw [← integral_carrier_sub Ω
      (f := fun x => shellProfile h k (Ω.ρ x) * (|lap φ x| + a x * lap φ x))
      (g := fun x => shellProfile h k (Ω.ρ x) * a x * lap φ x) (hη.mul hF)
      ((hη.mul ha.continuous).mul hω)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e4 : ∫ x in Ω.carrier, shellProfile h k (Ω.ρ x) * (|lap φ x| + a x * lap φ x) ≤
      ∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier hsub
      fun x hx => ?_]
    · refine setIntegral_mono_on
        (IntegrableOn.mono_set (integrable_carrier_of_continuous Ω (hη.mul hF)) hsub)
        (IntegrableOn.mono_set (integrable_carrier_of_continuous Ω hF) hsub) hmeas fun x hx => ?_
      exact mul_le_of_le_one_left (hF0 x hx.1) (shellProfile_le_one _ _ _)
    · have h3 : shellProfile h k (Ω.ρ x) = 0 := by
        by_cases hxk : x ∈ Ω.strip k
        · have hxh : x ∈ Ω.strip h := by
            by_contra hcon
            exact hx.2 ⟨hxk, hcon⟩
          exact shellProfile_eq_zero_of_le hh hxh.2
        · exact shellProfile_eq_zero_of_ge hk0 (lt_of_notMem_strip hx.1 hxk).le
      rw [h3, zero_mul]
  have hI : 0 ≤ ∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x) :=
    setIntegral_nonneg hmeas fun x hx => hF0 x hx.1
  have hCM : 0 ≤ C₁ * M := by positivity
  calc ∫ x in Ω.carrier, shellKernel h k (Ω.ρ x) * relGradSq Ω φ x
      ≤ C₁ * M * (∫ x in Ω.carrier, shellProfile h k (Ω.ρ x) * |lap φ x|) + C₁ * M ^ 2 := e1
    _ ≤ C₁ * M * ((∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x)) +
          C₂ * (1 + L) * M) + C₁ * M ^ 2 := by
        gcongr
        rw [e3]
        linarith
    _ = C₁ * 1 * M * (∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x)) +
          C₁ * (1 + C₂ * (1 + L)) * M ^ 2 := by ring
    _ ≤ C₁ * (1 + C₂) * M * (∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x)) +
          C₁ * ((1 + C₂) * (1 + L)) * M ^ 2 := by
        gcongr
        · linarith
        · nlinarith
    _ = _ := by ring

end Shell

section Normal

theorem normal_eq (φ : Plane → ℝ) (x : Plane) :
    fderiv ℝ Ω.ρ x (rotGrad φ x) = pd 0 φ x * pd 1 Ω.ρ x - pd 1 φ x * pd 0 Ω.ρ x := by
  rw [fderiv_apply_eq, rotGrad_apply_zero, rotGrad_apply_one]
  ring

theorem rho_sq_mul_normal_sq_le (φ : Plane → ℝ) (x : Plane) :
    Ω.ρ x ^ 2 * fderiv ℝ Ω.ρ x (rotGrad φ x) ^ 2 ≤
      (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2) * relGradSq Ω φ x := by
  have h1 := sq_nonneg (pd 0 Ω.ρ x * (Ω.ρ x * pd 0 φ x - φ x * pd 0 Ω.ρ x) +
    pd 1 Ω.ρ x * (Ω.ρ x * pd 1 φ x - φ x * pd 1 Ω.ρ x))
  have h2 : (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2) * relGradSq Ω φ x -
      Ω.ρ x ^ 2 * fderiv ℝ Ω.ρ x (rotGrad φ x) ^ 2 =
        (pd 0 Ω.ρ x * (Ω.ρ x * pd 0 φ x - φ x * pd 0 Ω.ρ x) +
          pd 1 Ω.ρ x * (Ω.ρ x * pd 1 φ x - φ x * pd 1 Ω.ρ x)) ^ 2 := by
    rw [normal_eq, relGradSq]
    ring
  linarith

/-- In the middle of the shell the squared normal velocity is controlled by the density of the
Hardy identity. -/
theorem normal_sq_le (hh : 0 < h) (hk : 0 < k) {x : Plane} (h1 : 4 * h ≤ -(Ω.ρ x))
    (h2 : -(Ω.ρ x) ≤ k) (φ : Plane → ℝ) :
    fderiv ℝ Ω.ρ x (rotGrad φ x) ^ 2 ≤ (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2) * (-(Ω.ρ x)) *
      (shellKernel h k (Ω.ρ x) * relGradSq Ω φ x) := by
  have hd : 0 < -(Ω.ρ x) := by linarith
  have h3 := rho_sq_mul_normal_sq_le (Ω := Ω) φ x
  have h4 : (-(Ω.ρ x)) ^ 2 * ((pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2) * (-(Ω.ρ x)) *
      (shellKernel h k (Ω.ρ x) * relGradSq Ω φ x)) =
        (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2) * relGradSq Ω φ x := by
    have h5 : (-(Ω.ρ x)) ^ 3 ≠ 0 := by positivity
    rw [shellKernel, shellProfile_eq_one hh hk h1 h2]
    generalize pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2 = S
    generalize relGradSq Ω φ x = R
    generalize -(Ω.ρ x) = d at *
    field_simp
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (-(Ω.ρ x)) ^ 2)
  rw [h4, neg_sq]
  exact h3

end Normal

end TruthMines.NoSlipInviscidLimit

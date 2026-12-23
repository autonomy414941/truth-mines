module

public import TruthMines.NoSlipInviscidLimit.Dissipative
public import TruthMines.NoSlipInviscidLimit.NormalVelocity

/-!
# The wall flux and the normal velocity

The density of the wall flux at scale `r` is at most `M |N| / r + M²`, up to a constant, where `N`
is the normal velocity and `M` bounds the speed. The first term is present only in the outer half
`{r < -ρ ≤ 2r}` of the layer. Together with the Hardy identity this bounds the flux by the density
of that identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable {Ω : SmoothDomain} {φ f : Plane → ℝ} {h k : ℝ}

section Density

/-- Second derivatives of the stream function of the wall layer. -/
theorem pd_pd_wallCut_mul (hf : ContDiff ℝ ∞ f) (i j : Fin 2) (h : ℝ) (x : Plane) :
    pd i (pd j fun y => wallCut Ω h y * f y) x = wallCut Ω h x * pd i (pd j f) x +
      cutSlope Ω h x * (pd i Ω.ρ x * pd j f x + pd j Ω.ρ x * pd i f x + f x * pd i (pd j Ω.ρ) x) +
        deriv (deriv (cutProfile h)) (Ω.ρ x) * f x * (pd i Ω.ρ x * pd j Ω.ρ x) := by
  have hX := contDiff_wallCut Ω h
  have hX1 := contDiff_cutSlope Ω h
  have hρ := Ω.smooth
  have e1 : (pd j fun y => wallCut Ω h y * f y) =
      fun y => wallCut Ω h y * pd j f y + f y * (cutSlope Ω h y * pd j Ω.ρ y) := funext fun y => by
    rw [pd_mul j hX hf, pd_wallCut]
  have e2 : pd i (cutSlope Ω h) x = deriv (deriv (cutProfile h)) (Ω.ρ x) * pd i Ω.ρ x :=
    pd_comp i (contDiff_deriv_cutProfile h) hρ x
  rw [e1, pd_add i (hX.mul (contDiff_pd j hf)) (hf.mul (hX1.mul (contDiff_pd j hρ))),
    pd_mul i hX (contDiff_pd j hf), pd_mul i hf (hX1.mul (contDiff_pd j hρ)),
    pd_mul i hX1 (contDiff_pd j hρ), pd_wallCut, e2]
  ring

/-- The quadratic form of the derivative of a rotated gradient. -/
theorem inner_fderiv_rotGrad (hf : ContDiff ℝ ∞ f) (x v : Plane) :
    ⟪v, fderiv ℝ (rotGrad f) x v⟫ =
      v 0 * (-(v 0 * pd 0 (pd 1 f) x) - v 1 * pd 1 (pd 1 f) x) +
        v 1 * (v 0 * pd 0 (pd 0 f) x + v 1 * pd 1 (pd 0 f) x) := by
  have hv : v = v 0 • unit 0 + v 1 • unit 1 := by
    ext i
    fin_cases i <;> simp
  have h0 := fderiv_rotGrad_unit hf x 0
  have h1 := fderiv_rotGrad_unit hf x 1
  have e : fderiv ℝ (rotGrad f) x v =
      v 0 • fderiv ℝ (rotGrad f) x (unit 0) + v 1 • fderiv ℝ (rotGrad f) x (unit 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  rw [inner_eq, e]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0.1, h0.2, h1.1, h1.2]
  ring

/-- The density of the wall flux. -/
theorem inner_fderiv_wallLayer (hf : ContDiff ℝ ∞ f) (h : ℝ) (x v : Plane) :
    ⟪v, fderiv ℝ (wallLayer Ω h f) x v⟫ = wallCut Ω h x * ⟪v, fderiv ℝ (rotGrad f) x v⟫ +
      cutSlope Ω h x * f x * ⟪v, fderiv ℝ (rotGrad Ω.ρ) x v⟫ +
      cutSlope Ω h x * ((v 0 * pd 0 Ω.ρ x + v 1 * pd 1 Ω.ρ x) * (v 1 * pd 0 f x - v 0 * pd 1 f x) +
        (v 0 * pd 0 f x + v 1 * pd 1 f x) * (v 1 * pd 0 Ω.ρ x - v 0 * pd 1 Ω.ρ x)) +
      deriv (deriv (cutProfile h)) (Ω.ρ x) * f x *
        ((v 0 * pd 0 Ω.ρ x + v 1 * pd 1 Ω.ρ x) * (v 1 * pd 0 Ω.ρ x - v 0 * pd 1 Ω.ρ x)) := by
  have hX : ContDiff ℝ ∞ fun y => wallCut Ω h y * f y := (contDiff_wallCut Ω h).mul hf
  rw [show wallLayer Ω h f = rotGrad fun y => wallCut Ω h y * f y from rfl,
    inner_fderiv_rotGrad hX, inner_fderiv_rotGrad hf, inner_fderiv_rotGrad Ω.smooth,
    pd_pd_wallCut_mul hf, pd_pd_wallCut_mul hf, pd_pd_wallCut_mul hf, pd_pd_wallCut_mul hf]
  ring

/-- If `f` is nearly constant along the level lines of `ρ`, the component of `∇f` along a vector is
controlled by the component of `∇ρ`. -/
theorem abs_component_le {v₀ v₁ p₀ p₁ f₀ f₁ M B C e m : ℝ} (hv₀ : |v₀| ≤ M) (hv₁ : |v₁| ≤ M)
    (hp₀ : |p₀| ≤ B) (hp₁ : |p₁| ≤ B) (hf₀ : |f₀| ≤ C) (hf₁ : |f₁| ≤ C)
    (he : |f₀ * p₁ - f₁ * p₀| ≤ e) (hm : 0 < m) (hS : m ≤ p₀ ^ 2 + p₁ ^ 2) :
    |v₀ * f₀ + v₁ * f₁| ≤ (2 * (C * B) * |v₀ * p₀ + v₁ * p₁| + e * (2 * (M * B))) / m := by
  have e1 : (p₀ ^ 2 + p₁ ^ 2) * (v₀ * f₀ + v₁ * f₁) =
      (f₀ * p₀ + f₁ * p₁) * (v₀ * p₀ + v₁ * p₁) - (f₀ * p₁ - f₁ * p₀) * (v₁ * p₀ - v₀ * p₁) := by
    ring
  have h1 : |f₀ * p₀ + f₁ * p₁| ≤ 2 * (C * B) := by
    linarith [abs_add_le (f₀ * p₀) (f₁ * p₁), abs_mul_le_of_le hf₀ hp₀, abs_mul_le_of_le hf₁ hp₁]
  have h2 : |v₁ * p₀ - v₀ * p₁| ≤ 2 * (M * B) := by
    linarith [abs_sub_le_add (v₁ * p₀) (v₀ * p₁), abs_mul_le_of_le hv₁ hp₀,
      abs_mul_le_of_le hv₀ hp₁]
  rw [le_div_iff₀ hm]
  calc |v₀ * f₀ + v₁ * f₁| * m ≤ |v₀ * f₀ + v₁ * f₁| * (p₀ ^ 2 + p₁ ^ 2) := by gcongr
    _ = |(p₀ ^ 2 + p₁ ^ 2) * (v₀ * f₀ + v₁ * f₁)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p₀ ^ 2 + p₁ ^ 2), mul_comm]
    _ ≤ |(f₀ * p₀ + f₁ * p₁) * (v₀ * p₀ + v₁ * p₁)| +
          |(f₀ * p₁ - f₁ * p₀) * (v₁ * p₀ - v₀ * p₁)| := by
        rw [e1]
        exact abs_sub_le_add _ _
    _ ≤ 2 * (C * B) * |v₀ * p₀ + v₁ * p₁| + e * (2 * (M * B)) :=
        add_le_add (abs_mul_le_of_le h1 le_rfl) (abs_mul_le_of_le he h2)

variable (Ω) in
/-- Pointwise bound for the density of the wall flux. The normal velocity enters only in the outer
half of the layer. -/
theorem exists_flux_density_bound {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ A r₀ : ℝ, 1 ≤ A ∧ 0 < r₀ ∧ ∀ f, ContDiff ℝ ∞ f → FrameBound Ω C δ f → ∀ r, 0 < r → r ≤ r₀ →
      ∀ x ∈ Ω.carrier, ∀ (v : Plane) (M : ℝ), ‖v‖ ≤ M →
        |⟪v, fderiv ℝ (wallLayer Ω r f) x v⟫| ≤ (Ω.strip r).indicator (fun _ => A * M ^ 2) x +
          (Ω.strip r \ Ω.strip (r / 2)).indicator
            (fun x => A * M / r * |fderiv ℝ Ω.ρ x v|) x := by
  obtain ⟨m, hm, hnd⟩ := Ω.exists_nondegenerate
  obtain ⟨B, hB, hρ⟩ := exists_bound_rho Ω
  obtain ⟨P, hP, hcut⟩ := exists_bound_cutProfile
  have hC0 : 0 < C := by linarith
  have hB0 : 0 < B := by linarith
  have hP0 : 0 < P := by linarith
  let A : ℝ := C + 8 * (P * C * B) + 2 * (P * C) + 4 * (P * C * B) +
    12 * (P * C * B ^ 2 / (m ^ 2 / 2))
  have hAC : C ≤ A := by
    have : 0 ≤ 8 * (P * C * B) + 2 * (P * C) + 4 * (P * C * B) +
      12 * (P * C * B ^ 2 / (m ^ 2 / 2)) := by positivity
    simp only [A]
    linarith
  refine ⟨A, min (δ / 2) (m / 4), hC.trans hAC, by positivity,
    fun f hf hfr r hr hr₀ x hx v M hv => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg v).trans hv
  have hrδ : 2 * r ≤ δ := by linarith [hr₀.trans (min_le_left _ _)]
  have hrm : 2 * r < m := by linarith [hr₀.trans (min_le_right _ _)]
  have hv0 : ∀ i, |v i| ≤ M := fun i => (PiLp.norm_apply_le v i).trans hv
  have hQf : |⟪v, fderiv ℝ (rotGrad f) x v⟫| ≤ C * M ^ 2 := by
    calc |⟪v, fderiv ℝ (rotGrad f) x v⟫| ≤ ‖v‖ * ‖fderiv ℝ (rotGrad f) x v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖fderiv ℝ (rotGrad f) x‖ * ‖v‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (C * M) := by
          gcongr
          exact hfr.gradient x hx
      _ = _ := by ring
  have hX : |wallCut Ω r x * ⟪v, fderiv ℝ (rotGrad f) x v⟫| ≤ C * M ^ 2 := by
    have h1 := abs_mul_le_of_le (abs_wallCut_le_one (Ω := Ω) r x) hQf
    linarith
  rw [inner_fderiv_wallLayer hf]
  by_cases hxr : x ∈ Ω.strip r
  · rw [indicator_of_mem hxr]
    by_cases hx2 : x ∈ Ω.strip (r / 2)
    · -- the inner half of the layer
      have h1 := deriv_cutProfile_eq_zero_of_le hr (s := Ω.ρ x) (by linarith [hx2.2])
      rw [indicator_of_notMem fun h => h.2 hx2, cutSlope, h1.1, h1.2]
      have h2 : C * M ^ 2 ≤ A * M ^ 2 := by gcongr
      simpa using hX.trans h2
    · -- the outer half of the layer
      rw [indicator_of_mem (show x ∈ Ω.strip r \ Ω.strip (r / 2) from ⟨hxr, hx2⟩)]
      have hd : 0 < -(Ω.ρ x) := by linarith [hxr.1]
      have hd2 : -(Ω.ρ x) ≤ 2 * r := hxr.2
      have c1 : |cutSlope Ω r x| ≤ P / r := (hcut r hr _).1
      have c2 : |deriv (deriv (cutProfile r)) (Ω.ρ x)| ≤ P / r ^ 2 := (hcut r hr _).2
      have p1 : ∀ i, |pd i Ω.ρ x| ≤ B := (hρ x hx).1
      have p2 : ∀ i j, |pd i (pd j Ω.ρ) x| ≤ B := (hρ x hx).2
      have f1 : |f x| ≤ 2 * C * r := by
        calc |f x| ≤ C * (-(Ω.ρ x)) := hfr.stream x hx (hd2.trans hrδ)
          _ ≤ C * (2 * r) := by gcongr
          _ = _ := by ring
      have f2 := abs_pd_le (hfr.velocity x hx)
      have f3 : |pd 0 f x * pd 1 Ω.ρ x - pd 1 f x * pd 0 Ω.ρ x| ≤ 2 * C * r := by
        rw [← normal_eq]
        calc |fderiv ℝ Ω.ρ x (rotGrad f x)| ≤ C * (-(Ω.ρ x)) := hfr.normal x hx (hd2.trans hrδ)
          _ ≤ C * (2 * r) := by gcongr
          _ = _ := by ring
      have hS : m ^ 2 / 2 ≤ pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2 := by
        have h1 := hnd x hx (lt_of_le_of_lt hd2 hrm)
        have h2 := SmoothDomain.norm_sq_le_sum (fderiv ℝ Ω.ρ x)
        rw [Fin.sum_univ_two] at h2
        have h3 : m ^ 2 ≤ ‖fderiv ℝ Ω.ρ x‖ ^ 2 := pow_le_pow_left₀ hm.le h1 2
        simp only [pd]
        linarith
      rw [fderiv_apply_eq Ω.ρ x v]
      generalize hN : v 0 * pd 0 Ω.ρ x + v 1 * pd 1 Ω.ρ x = N
      have g1 := abs_component_le (hv0 0) (hv0 1) (p1 0) (p1 1) f2.1 f2.2 f3 (by positivity) hS
      rw [hN] at g1
      have g2 : |v 1 * pd 0 Ω.ρ x - v 0 * pd 1 Ω.ρ x| ≤ 2 * (M * B) := by
        linarith [abs_sub_le_add (v 1 * pd 0 Ω.ρ x) (v 0 * pd 1 Ω.ρ x),
          abs_mul_le_of_le (hv0 1) (p1 0), abs_mul_le_of_le (hv0 0) (p1 1)]
      have g3 : |v 1 * pd 0 f x - v 0 * pd 1 f x| ≤ 2 * (M * C) := by
        linarith [abs_sub_le_add (v 1 * pd 0 f x) (v 0 * pd 1 f x),
          abs_mul_le_of_le (hv0 1) f2.1, abs_mul_le_of_le (hv0 0) f2.2]
      have hQρ : |⟪v, fderiv ℝ (rotGrad Ω.ρ) x v⟫| ≤ 4 * (B * M ^ 2) := by
        rw [inner_fderiv_rotGrad Ω.smooth]
        have q1 : ∀ i j, |v 0 * pd i (pd j Ω.ρ) x| ≤ M * B := fun i j =>
          abs_mul_le_of_le (hv0 0) (p2 i j)
        have q2 : ∀ i j, |v 1 * pd i (pd j Ω.ρ) x| ≤ M * B := fun i j =>
          abs_mul_le_of_le (hv0 1) (p2 i j)
        have q3 : |-(v 0 * pd 0 (pd 1 Ω.ρ) x) - v 1 * pd 1 (pd 1 Ω.ρ) x| ≤ 2 * (M * B) := by
          have := abs_sub_le_add (-(v 0 * pd 0 (pd 1 Ω.ρ) x)) (v 1 * pd 1 (pd 1 Ω.ρ) x)
          rw [abs_neg] at this
          linarith [q1 0 1, q2 1 1]
        have q4 : |v 0 * pd 0 (pd 0 Ω.ρ) x + v 1 * pd 1 (pd 0 Ω.ρ) x| ≤ 2 * (M * B) := by
          linarith [abs_add_le (v 0 * pd 0 (pd 0 Ω.ρ) x) (v 1 * pd 1 (pd 0 Ω.ρ) x), q1 0 0, q2 1 0]
        refine (abs_add_le _ _).trans ((add_le_add (abs_mul_le_of_le (hv0 0) q3)
          (abs_mul_le_of_le (hv0 1) q4)).trans (le_of_eq ?_))
        ring
      -- the four terms
      have t2 : |cutSlope Ω r x * f x * ⟪v, fderiv ℝ (rotGrad Ω.ρ) x v⟫| ≤
          8 * (P * C * B) * M ^ 2 := by
        refine (abs_mul_le_of_le (abs_mul_le_of_le c1 f1) hQρ).trans (le_of_eq ?_)
        field_simp
        ring
      have t3 : |cutSlope Ω r x * (N * (v 1 * pd 0 f x - v 0 * pd 1 f x) +
          (v 0 * pd 0 f x + v 1 * pd 1 f x) * (v 1 * pd 0 Ω.ρ x - v 0 * pd 1 Ω.ρ x))| ≤
            (2 * (P * C) + 4 * (P * C * B ^ 2 / (m ^ 2 / 2))) * (M / r * |N|) +
              8 * (P * C * B ^ 2 / (m ^ 2 / 2)) * M ^ 2 := by
        refine (abs_mul_le_of_le c1 ((abs_add_le _ _).trans (add_le_add
          (abs_mul_le_of_le le_rfl g3) (abs_mul_le_of_le g1 g2)))).trans (le_of_eq ?_)
        field_simp
        ring
      have t4 : |deriv (deriv (cutProfile r)) (Ω.ρ x) * f x *
          (N * (v 1 * pd 0 Ω.ρ x - v 0 * pd 1 Ω.ρ x))| ≤ 4 * (P * C * B) * (M / r * |N|) := by
        refine (abs_mul_le_of_le (abs_mul_le_of_le c2 f1) (abs_mul_le_of_le le_rfl g2)).trans
          (le_of_eq ?_)
        field_simp
        ring
      have hMN : 0 ≤ M / r * |N| := by positivity
      have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
      have hK : 0 ≤ P * C * B ^ 2 / (m ^ 2 / 2) := by positivity
      have hPC : 0 ≤ P * C := by positivity
      have hPCB : 0 ≤ P * C * B := by positivity
      have u1 : (C + 8 * (P * C * B) + 8 * (P * C * B ^ 2 / (m ^ 2 / 2))) * M ^ 2 ≤ A * M ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hM2
        simp only [A]
        linarith
      have u2 : (2 * (P * C) + 4 * (P * C * B ^ 2 / (m ^ 2 / 2)) + 4 * (P * C * B)) *
          (M / r * |N|) ≤ A * (M / r * |N|) := by
        refine mul_le_mul_of_nonneg_right ?_ hMN
        simp only [A]
        linarith
      have u3 : A * M / r * |N| = A * (M / r * |N|) := by ring
      rw [u3]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hX t2)) t3)) t4).trans ?_)
      linarith
  · -- beyond the layer
    have hlt := lt_of_notMem_strip hx hxr
    have h1 := deriv_cutProfile_eq_zero hr hlt
    have h2 : wallCut Ω r x = 0 := cutProfile_eq_zero hr hlt.le
    rw [indicator_of_notMem hxr, indicator_of_notMem fun h => hxr h.1, cutSlope, h1.1, h1.2, h2]
    simp

end Density

section Flux

variable (Ω) in
/-- **The flux through one layer inside a shell.** The parameter `κ` is free. -/
theorem exists_flux_shell_bound {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ A r₀ : ℝ, 1 ≤ A ∧ 0 < r₀ ∧ ∀ f, ContDiff ℝ ∞ f → FrameBound Ω C δ f →
      ∀ φ, ContDiff ℝ ∞ φ → ∀ M, 0 ≤ M → ∀ h r k, 0 < h → 4 * h ≤ r → 2 * r ≤ k → r ≤ r₀ →
        (∀ x ∈ Ω.strip r, ‖rotGrad φ x‖ ≤ M) → ∀ κ, 0 < κ →
          |wallFlux Ω r f (rotGrad φ)| ≤ A * M / κ * (∫ x in Ω.strip r \ Ω.strip (r / 2),
            shellKernel h k (Ω.ρ x) * relGradSq Ω φ x) + A * (M * κ + M ^ 2 * r) := by
  obtain ⟨A, r₁, hA, hr₁, hden⟩ := exists_flux_density_bound Ω hC hδ
  obtain ⟨V, h₀, hV, hh₀, hvol⟩ := Ω.exists_strip_volume
  obtain ⟨B, hB, hρ⟩ := exists_bound_rho Ω
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  refine ⟨A * (B ^ 2 + V), min r₁ h₀, by nlinarith, lt_min hr₁ hh₀,
    fun f hf hfr φ hφ M hM h r k hh hhr hrk hr hb κ hκ => ?_⟩
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := by linarith
  let G : Plane → ℝ := fun x => shellKernel h k (Ω.ρ x) * relGradSq Ω φ x
  have hGc : Continuous G := ((contDiff_shellKernel hh k).continuous.comp Ω.smooth.continuous).mul
    (continuous_relGradSq hφ)
  have hG0 : ∀ x ∈ Ω.carrier, 0 ≤ G x := fun x hx =>
    mul_nonneg (shellKernel_nonneg (le_of_lt hx)) (relGradSq_nonneg φ x)
  have hSr := Ω.measurableSet_strip r
  have hS2 := Ω.measurableSet_strip (r / 2)
  -- pointwise bound
  have hpt : ∀ x ∈ Ω.carrier, ‖⟪rotGrad φ x, fderiv ℝ (wallLayer Ω r f) x (rotGrad φ x)⟫‖ ≤
      (Ω.strip r).indicator (fun _ => A * M ^ 2 + A * M * κ / r) x +
        (Ω.strip r \ Ω.strip (r / 2)).indicator (fun x => A * B ^ 2 * M / κ * G x) x := by
    intro x hx
    rw [Real.norm_eq_abs]
    by_cases hxr : x ∈ Ω.strip r
    · refine (hden f hf hfr r hr0 (hr.trans (min_le_left _ _)) x hx (rotGrad φ x) M
        (hb x hxr)).trans ?_
      rw [indicator_of_mem hxr, indicator_of_mem hxr]
      have h0 : 0 ≤ A * M * κ / r := by positivity
      by_cases hx2 : x ∈ Ω.strip (r / 2)
      · rw [indicator_of_notMem fun h => h.2 hx2, indicator_of_notMem fun h => h.2 hx2]
        linarith
      · have hmem : x ∈ Ω.strip r \ Ω.strip (r / 2) := ⟨hxr, hx2⟩
        rw [indicator_of_mem hmem, indicator_of_mem hmem]
        have hd := lt_of_notMem_strip hx hx2
        have hd2 : -(Ω.ρ x) ≤ 2 * r := hxr.2
        have hd0 : 0 ≤ -(Ω.ρ x) := by linarith
        have h2 := normal_sq_le (Ω := Ω) hh hk0 (x := x) (by linarith) (by linarith) φ
        generalize fderiv ℝ Ω.ρ x (rotGrad φ x) = N at h2 ⊢
        have hS := sum_sq_le (hρ x hx).1
        have h3 : N ^ 2 ≤ 4 * B ^ 2 * r * G x := by
          calc N ^ 2 ≤ (pd 0 Ω.ρ x ^ 2 + pd 1 Ω.ρ x ^ 2) * (-(Ω.ρ x)) * G x := h2
            _ ≤ 2 * B ^ 2 * (2 * r) * G x :=
                mul_le_mul_of_nonneg_right (mul_le_mul hS hd2 hd0 (by positivity)) (hG0 x hx)
            _ = _ := by ring
        have h4 : |N| ≤ N ^ 2 / (4 * κ) + κ := by
          have h5 : N ^ 2 / (4 * κ) + κ - |N| = (|N| - 2 * κ) ^ 2 / (4 * κ) := by
            rw [← sq_abs N]
            field_simp
            ring
          have h6 : 0 ≤ (|N| - 2 * κ) ^ 2 / (4 * κ) := by positivity
          linarith
        have h5 : A * M / r * |N| ≤ A * M * κ / r + A * B ^ 2 * M / κ * G x := by
          calc A * M / r * |N| ≤ A * M / r * (4 * B ^ 2 * r * G x / (4 * κ) + κ) := by
                refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
                gcongr
            _ = _ := by
                field_simp
                ring
        linarith
    · have h1 := hden f hf hfr r hr0 (hr.trans (min_le_left _ _)) x hx (rotGrad φ x) _ le_rfl
      rw [indicator_of_notMem hxr, indicator_of_notMem fun h => hxr h.1] at h1 ⊢
      exact h1
  -- integration
  have i1 : Integrable (fun x => (Ω.strip r).indicator (fun _ => A * M ^ 2 + A * M * κ / r) x)
      (volume.restrict Ω.carrier) := (integrable_const _).indicator hSr
  have i2 : Integrable (fun x => (Ω.strip r \ Ω.strip (r / 2)).indicator
      (fun x => A * B ^ 2 * M / κ * G x) x) (volume.restrict Ω.carrier) :=
    ((integrable_carrier_of_continuous Ω hGc).const_mul _).indicator (hSr.diff hS2)
  have s1 : Ω.carrier ∩ (Ω.strip r \ Ω.strip (r / 2)) = Ω.strip r \ Ω.strip (r / 2) :=
    inter_eq_right.mpr fun x hx => hx.1.1
  have s2 : Ω.carrier ∩ Ω.strip r = Ω.strip r := inter_eq_right.mpr fun x hx => hx.1
  have h1 := norm_integral_le_of_norm_le (i1.fun_add i2)
    (ae_restrict_of_forall_mem Ω.measurableSet_carrier hpt)
  rw [integral_add i1 i2, setIntegral_indicator hSr, setIntegral_indicator (hSr.diff hS2), s1, s2,
    setIntegral_const, smul_eq_mul, integral_const_mul] at h1
  have hI : 0 ≤ ∫ x in Ω.strip r \ Ω.strip (r / 2), G x :=
    setIntegral_nonneg (hSr.diff hS2) fun x hx => hG0 x hx.1.1
  have v1 : volume.real (Ω.strip r) * (A * M ^ 2 + A * M * κ / r) ≤
      A * V * (M * κ + M ^ 2 * r) := by
    calc volume.real (Ω.strip r) * (A * M ^ 2 + A * M * κ / r)
        ≤ V * r * (A * M ^ 2 + A * M * κ / r) := by
          gcongr
          exact hvol r hr0 (hr.trans (min_le_right _ _))
      _ = _ := by
          field_simp
          ring
  have hMκ : 0 ≤ M / κ * ∫ x in Ω.strip r \ Ω.strip (r / 2), G x := mul_nonneg (by positivity) hI
  have hMr : 0 ≤ M * κ + M ^ 2 * r := by positivity
  rw [← Real.norm_eq_abs, wallFlux]
  refine h1.trans ?_
  have e1 : A * B ^ 2 * M / κ * ∫ x in Ω.strip r \ Ω.strip (r / 2), G x =
      A * B ^ 2 * (M / κ * ∫ x in Ω.strip r \ Ω.strip (r / 2), G x) := by ring
  have e2 : A * (B ^ 2 + V) * M / κ * ∫ x in Ω.strip r \ Ω.strip (r / 2), G x =
      A * (B ^ 2 + V) * (M / κ * ∫ x in Ω.strip r \ Ω.strip (r / 2), G x) := by ring
  rw [e1, e2]
  have w1 : A * B ^ 2 * (M / κ * ∫ x in Ω.strip r \ Ω.strip (r / 2), G x) ≤
      A * (B ^ 2 + V) * (M / κ * ∫ x in Ω.strip r \ Ω.strip (r / 2), G x) := by
    gcongr
    linarith
  have w2 : A * V * (M * κ + M ^ 2 * r) ≤ A * (B ^ 2 + V) * (M * κ + M ^ 2 * r) := by
    gcongr
    linarith
  linarith

end Flux

end TruthMines.NoSlipInviscidLimit

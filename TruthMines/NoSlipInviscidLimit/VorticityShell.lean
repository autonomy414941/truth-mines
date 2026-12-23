module

public import TruthMines.NoSlipInviscidLimit.FluxNormal
public import TruthMines.NoSlipInviscidLimit.Unsteady

/-!
# Failure of the inviscid limit needs vorticity of both signs at every scale

Suppose that the speed of the no-slip flows is bounded near the wall. If convergence to the Euler
flow fails, then along a sequence of viscosities the shell `{2h < -ρ ≤ 2k}` carries vorticity of
both signs: the space-time integral of the positive part and that of the negative part are both at
least `η log (k / h)`. This holds for every shell between a multiple of `ν` and a small constant
height whose ratio `k / h` is large. In particular convergence holds if, near the wall, the part of
the vorticity with one sign is `o(log (1 / ν))` in `L¹`. The open problem itself is not settled
here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

section Vorticity

variable {Ω : SmoothDomain} {T : ℝ}

/-- The vorticity of a planar velocity field. -/
def vorticity (v : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ v x (unit 0) 1 - fderiv ℝ v x (unit 1) 0

theorem vorticity_rotGrad {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    vorticity (rotGrad φ) x = lap φ x := by
  rw [vorticity, (fderiv_rotGrad_unit hφ x 0).2, (fderiv_rotGrad_unit hφ x 1).1, sub_neg_eq_add,
    lap]

theorem IsClassicalNoSlipFlow.vorticity_eq {ν : ℝ} {u : ℝ → Plane → Plane} {φ q : ℝ → Plane → ℝ}
    (hC : IsClassicalNoSlipFlow Ω T ν u φ q) {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Plane}
    (hx : x ∈ Ω.carrier) : vorticity (u t) x = lap (φ t) x := by
  have h1 : u t =ᶠ[𝓝 x] rotGrad (φ t) := by
    filter_upwards [Ω.isOpen_carrier.mem_nhds hx] with y hy using hC.velocity t ht y hy
  rw [vorticity, h1.fderiv_eq]
  exact vorticity_rotGrad (hC.stream t ht).smooth x

/-- Weights with values between `-1` and `1` whose partial derivatives are at most `L` in the strip
`{0 < -ρ ≤ 2k}`. Nothing is assumed about the dependence on time. -/
structure IsSlowWeight (Ω : SmoothDomain) (T L k : ℝ) (a : ℝ → Plane → ℝ) : Prop where
  smooth : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (a t)
  bound : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k, |a t x| ≤ 1 ∧ ∀ i, |pd i (a t) x| ≤ L

theorem IsSlowWeight.mono {L k k' : ℝ} {a : ℝ → Plane → ℝ} (ha : IsSlowWeight Ω T L k' a)
    (hk : k ≤ k') : IsSlowWeight Ω T L k a :=
  ⟨ha.smooth, fun t ht x hx => ha.bound t ht x (strip_mono Ω hk hx)⟩

theorem isSlowWeight_const (Ω : SmoothDomain) (T k : ℝ) {c : ℝ → ℝ} (hc : ∀ t, |c t| ≤ 1) :
    IsSlowWeight Ω T 0 k fun t _ => c t :=
  ⟨fun _ _ => contDiff_const, fun t _ x _ => ⟨hc t, fun i => by simp [pd]⟩⟩

/-- The space-time integral of `|ω| + a ω` over the shell `{2h < -ρ ≤ 2k}`, where `ω` is the
vorticity of `u`. For `a = 0` this is the integral of `|ω|`. For `a = 1` it is twice the integral of
the positive part, and for `a = -1` twice that of the negative part. -/
def shellVorticity (Ω : SmoothDomain) (T h k : ℝ) (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) :
    ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω.strip k \ Ω.strip h,
    ENNReal.ofReal (|vorticity (u t) x| + a t x * vorticity (u t) x)

theorem shellVorticity_mono {h h' k k' : ℝ} (hh : h' ≤ h) (hk : k ≤ k') (a : ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) : shellVorticity Ω T h k a u ≤ shellVorticity Ω T h' k' a u :=
  lintegral_mono fun _ => lintegral_mono_set fun _ hx =>
    ⟨strip_mono Ω hk hx.1, fun hc => hx.2 (strip_mono Ω hh hc)⟩

/-- The space-time integral over the shell of the part of the vorticity with the less frequent sign:
at each time the smaller one of the integrals of the positive and of the negative part. -/
def minorVorticity (Ω : SmoothDomain) (T h k : ℝ) (u : ℝ → Plane → Plane) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, min (∫⁻ x in Ω.strip k \ Ω.strip h, ENNReal.ofReal (vorticity (u t) x))
    (∫⁻ x in Ω.strip k \ Ω.strip h, ENNReal.ofReal (-vorticity (u t) x))

theorem minorVorticity_mono {h h' k k' : ℝ} (hh : h' ≤ h) (hk : k ≤ k')
    (u : ℝ → Plane → Plane) : minorVorticity Ω T h k u ≤ minorVorticity Ω T h' k' u := by
  have h1 : Ω.strip k \ Ω.strip h ⊆ Ω.strip k' \ Ω.strip h' := fun _ hx =>
    ⟨strip_mono Ω hk hx.1, fun hc => hx.2 (strip_mono Ω hh hc)⟩
  exact lintegral_mono fun _ => min_le_min (lintegral_mono_set h1) (lintegral_mono_set h1)

/-- The part with the less frequent sign is selected by a weight that depends only on time. -/
theorem exists_shellVorticity_eq (Ω : SmoothDomain) (T h k : ℝ) (u : ℝ → Plane → Plane) :
    ∃ c : ℝ → ℝ, (∀ t, |c t| ≤ 1) ∧
      shellVorticity Ω T h k (fun t _ => c t) u = 2 * minorVorticity Ω T h k u := by
  classical
  let A : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ω.strip k \ Ω.strip h, ENNReal.ofReal (vorticity (u t) x)
  let B : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ω.strip k \ Ω.strip h, ENNReal.ofReal (-vorticity (u t) x)
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h3 : ∀ y : ℝ, ENNReal.ofReal (|y| + 1 * y) = 2 * ENNReal.ofReal y := fun y => by
    rw [← h2, ← ENNReal.ofReal_mul (by norm_num)]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      congr 1
      ring
    · rw [abs_of_nonpos hy, ENNReal.ofReal_of_nonpos (by linarith),
        ENNReal.ofReal_of_nonpos (by linarith)]
  have h4 : ∀ y : ℝ, ENNReal.ofReal (|y| + -1 * y) = 2 * ENNReal.ofReal (-y) := fun y => by
    rw [← h3, abs_neg]
    congr 1
    ring
  refine ⟨fun t => if A t ≤ B t then 1 else -1, fun t => ?_, ?_⟩
  · show |if A t ≤ B t then (1 : ℝ) else -1| ≤ 1
    split_ifs <;> simp
  · rw [shellVorticity, minorVorticity, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_congr fun t => ?_
    by_cases ht : A t ≤ B t
    · simp only [ht, ite_true, h3]
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact congrArg _ (min_eq_left ht).symm
    · simp only [ht, ite_false, h4]
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact congrArg _ (min_eq_right (not_le.mp ht).le).symm

end Vorticity

section Sums

variable {Ω : SmoothDomain}

/-- The sum of the integrals is at most the integral of the sum, without measurability. -/
theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- A bound for the integral of `|F|` over the time interval bounds the integral of `F` up to each
time. -/
theorem intervalIntegral_le_of_lintegral {F : ℝ → ℝ} {T η : ℝ} (hη : 0 ≤ η)
    (hF : ∫⁻ t in Ioo 0 T, ‖F t‖ₑ ≤ ENNReal.ofReal η) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in 0..t, F s ≤ η := by
  rw [intervalIntegral.integral_of_le ht.1]
  refine (le_abs_self _).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff hη, ← Real.enorm_eq_ofReal_abs]
  calc ‖∫ s in Ioc 0 t, F s‖ₑ ≤ ∫⁻ s in Ioc 0 t, ‖F s‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ s in Ioc 0 T, ‖F s‖ₑ := lintegral_mono_set (Ioc_subset_Ioc_right ht.2)
    _ = ∫⁻ s in Ioo 0 T, ‖F s‖ₑ := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
    _ ≤ ENNReal.ofReal η := hF

/-- Integrals over dyadic layers add up to at most the integral over the domain. -/
theorem sum_dyadic_le {G : Plane → ℝ} (hG : Continuous G) (hG0 : ∀ x ∈ Ω.carrier, 0 ≤ G x)
    {a : ℝ} (ha : 0 < a) (J : ℕ) :
    ∑ j ∈ Finset.range J, ∫ x in Ω.strip (a * 2 ^ (j + 1)) \ Ω.strip (a * 2 ^ (j + 1) / 2), G x ≤
      ∫ x in Ω.carrier, G x := by
  let I : ℕ → ℝ := fun j => ∫ x in Ω.strip (a * 2 ^ j), G x
  have h1 : ∀ j, ∫ x in Ω.strip (a * 2 ^ (j + 1)) \ Ω.strip (a * 2 ^ (j + 1) / 2), G x =
      I (j + 1) - I j := fun j => by
    have h2 : a * 2 ^ j ≤ a * 2 ^ (j + 1) := by
      have : (0 : ℝ) < a * 2 ^ j := by positivity
      rw [pow_succ]
      linarith
    rw [show a * 2 ^ (j + 1) / 2 = a * 2 ^ j by ring]
    exact setIntegral_sdiff (Ω.measurableSet_strip _) (integrableOn_strip Ω hG _)
      (strip_mono Ω h2)
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_range_sub]
  have h2 : 0 ≤ I 0 := setIntegral_nonneg (Ω.measurableSet_strip _) fun x hx => hG0 x hx.1
  have h3 : I J ≤ ∫ x in Ω.carrier, G x :=
    setIntegral_mono_set (integrable_carrier_of_continuous Ω hG)
      (ae_restrict_of_forall_mem Ω.measurableSet_carrier hG0)
        (LE.le.eventuallyLE fun _ hx => hx.1)
  linarith

variable (Ω) in
/-- **The fluxes through the dyadic layers of a shell, added up.** The vorticity enters once, while
the number of layers is `J`. -/
theorem exists_sum_flux_bound {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ A r₀ : ℝ, 1 ≤ A ∧ 0 < r₀ ∧ ∀ f, ContDiff ℝ ∞ f → FrameBound Ω C δ f →
      ∀ φ, IsNoSlipStream Ω φ → ∀ M, 0 ≤ M → ∀ L, 0 ≤ L → ∀ a : Plane → ℝ, ContDiff ℝ ∞ a →
        ∀ h k, 0 < h → 2 * h ≤ k → k ≤ r₀ → (∀ x ∈ Ω.strip k, ‖rotGrad φ x‖ ≤ M) →
          (∀ x ∈ Ω.strip k, |a x| ≤ 1 ∧ ∀ i, |pd i a x| ≤ L) →
            ∀ J : ℕ, 2 * h * 2 ^ (J + 1) ≤ k → ∀ κ, 0 < κ →
              ∑ j ∈ Finset.range J, |wallFlux Ω (2 * h * 2 ^ (j + 1)) f (rotGrad φ)| ≤
                A * M ^ 2 / κ * (∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x)) +
                  (A * (1 + L) * M ^ 3 / κ + J * (A * (M * κ + M ^ 2 * k))) := by
  obtain ⟨A, r₀, hA, hr₀, hflux⟩ := exists_flux_shell_bound Ω hC hδ
  obtain ⟨D, k₀, hD, hk₀, hshell⟩ := exists_relGradSq_bound Ω
  have hA0 : 0 < A := by linarith
  have hD0 : 0 < D := by linarith
  refine ⟨A * D, min r₀ k₀, one_le_mul_of_one_le_of_one_le hA hD, lt_min hr₀ hk₀,
    fun f hf hfr φ hφ M hM L hL a ha h k hh hhk hk hb hab J hJ κ hκ => ?_⟩
  have hk0 : 0 < k := by linarith
  let G : Plane → ℝ := fun x => shellKernel h k (Ω.ρ x) * relGradSq Ω φ x
  have hGc : Continuous G := ((contDiff_shellKernel hh k).continuous.comp Ω.smooth.continuous).mul
    (continuous_relGradSq hφ.smooth)
  have hG0 : ∀ x ∈ Ω.carrier, 0 ≤ G x := fun x hx =>
    mul_nonneg (shellKernel_nonneg (le_of_lt hx)) (relGradSq_nonneg φ x)
  have h1 : ∀ j ∈ Finset.range J, |wallFlux Ω (2 * h * 2 ^ (j + 1)) f (rotGrad φ)| ≤
      A * M / κ * (∫ x in Ω.strip (2 * h * 2 ^ (j + 1)) \ Ω.strip (2 * h * 2 ^ (j + 1) / 2), G x) +
        A * (M * κ + M ^ 2 * k) := by
    intro j hj
    have hjJ : j + 1 ≤ J := Finset.mem_range.mp hj
    have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ (j + 1) := pow_le_pow_right₀ one_le_two (by omega)
    have h3 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ J := pow_le_pow_right₀ one_le_two hjJ
    have h4 : 4 * h ≤ 2 * h * 2 ^ (j + 1) := by nlinarith
    have h5 : 2 * (2 * h * 2 ^ (j + 1)) ≤ k := by
      calc 2 * (2 * h * 2 ^ (j + 1)) ≤ 2 * (2 * h * 2 ^ J) := by gcongr
        _ = 2 * h * 2 ^ (J + 1) := by ring
        _ ≤ k := hJ
    have h6 : 2 * h * 2 ^ (j + 1) ≤ k := by
      have : 0 < 2 * h * 2 ^ (j + 1) := by positivity
      linarith
    refine (hflux f hf hfr φ hφ.smooth M hM h _ k hh h4 h5 (h6.trans (hk.trans (min_le_left _ _)))
      (fun x hx => hb x (strip_mono Ω h6 hx)) κ hκ).trans ?_
    gcongr
  have h2 := hshell φ hφ M hM L hL a ha h k hh hhk (hk.trans (min_le_right _ _)) hb hab
  have h3 := sum_dyadic_le hGc hG0 (by positivity : 0 < 2 * h) J
  calc ∑ j ∈ Finset.range J, |wallFlux Ω (2 * h * 2 ^ (j + 1)) f (rotGrad φ)|
      ≤ ∑ j ∈ Finset.range J, (A * M / κ *
          (∫ x in Ω.strip (2 * h * 2 ^ (j + 1)) \ Ω.strip (2 * h * 2 ^ (j + 1) / 2), G x) +
            A * (M * κ + M ^ 2 * k)) := Finset.sum_le_sum h1
    _ = A * M / κ * (∑ j ∈ Finset.range J,
          ∫ x in Ω.strip (2 * h * 2 ^ (j + 1)) \ Ω.strip (2 * h * 2 ^ (j + 1) / 2), G x) +
            J * (A * (M * κ + M ^ 2 * k)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ A * M / κ * (D * M * (∫ x in Ω.strip k \ Ω.strip h, (|lap φ x| + a x * lap φ x)) +
          D * (1 + L) * M ^ 2) + J * (A * D * (M * κ + M ^ 2 * k)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)) ?_
        gcongr
        exact le_mul_of_one_le_right hA0.le hD
    _ = _ := by ring

end Sums

section Criterion

variable {Ω : SmoothDomain} {T : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}

/-- **Vorticity criterion for one shell.** For every bound `M` of the speed near the wall and every
`ε > 0` there are constants such that the following holds. Consider a shell between the heights
`h ≥ s ν` and `k ≤ k₀` with `k ≥ Λ h`, and a slowly varying weight `a`. If the space-time integral
of `|ω| + a ω` over the shell is at most `η log (k / h)`, then the no-slip flow stays `ε`-close to
the Euler flow. -/
theorem IsEulerFlow.exists_vorticity_criterion (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) (M : ℝ)
    {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s Λ k₀ η : ℝ, 0 < s ∧ 1 < Λ ∧ 0 < k₀ ∧ 0 < η ∧ ∀ ν, 0 < ν →
      ∀ (u : ℝ → Plane → Plane) (G : ℝ → Plane → Plane →L[ℝ] Plane) (φ q : ℝ → Plane → ℝ),
        IsNoSlipNavierStokes Ω T ν u₀ u G → IsClassicalNoSlipFlow Ω T ν u φ q →
          ∀ h k, s * ν ≤ h → Λ * h ≤ k → k ≤ k₀ →
            (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k, ‖u t x‖ ≤ M) → ∀ a, IsSlowWeight Ω T L k a →
              shellVorticity Ω T h k a u ≤ ENNReal.ofReal (η * Real.log (k / h)) →
                ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ ε := by
  obtain ⟨N, hN1, hMN⟩ : ∃ N : ℝ, 1 ≤ N ∧ M ≤ N := ⟨max 1 M, le_max_left _ _, le_max_right _ _⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨C, δ, hC, hδ, hfr⟩ := exists_frameBound hE.smooth_stream T hE.boundary
  obtain ⟨A, r₀, hA, hr₀, hsum⟩ := exists_sum_flux_bound Ω hC hδ
  obtain ⟨η₀, hη₀, hcrit⟩ := hE.exists_gap_criterion hT hε
  have hA0 : 0 < A := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = η₀ / (8 * T * A * N) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = A * (1 + L) * N ^ 3 / κ * T := ⟨_, rfl⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℝ, l₀ = max 6 (8 * Y / η₀) := ⟨_, rfl⟩
  have hl₀6 : 6 ≤ l₀ := by
    rw [hl₀]
    exact le_max_left _ _
  refine ⟨1 / η₀, Real.exp l₀, min r₀ (min η₀ (η₀ / (8 * T * A * N ^ 2))),
    η₀ * κ / (8 * A * N ^ 2), by positivity, Real.one_lt_exp_iff.mpr (by linarith), by positivity,
    by positivity, fun ν hν u G φ q hNS hCl h k hsh hΛ hk hbd a ha hω => ?_⟩
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hsh
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hΛ
  have hkr : k ≤ r₀ := hk.trans (min_le_left _ _)
  have hkη : k ≤ η₀ := hk.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hkN : T * (A * (N ^ 2 * k)) ≤ η₀ / 8 := by
    have h1 : k ≤ η₀ / (8 * T * A * N ^ 2) :=
      hk.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc T * (A * (N ^ 2 * k)) ≤ T * (A * (N ^ 2 * (η₀ / (8 * T * A * N ^ 2)))) := by gcongr
      _ = η₀ / 8 := by field_simp
  -- the number of layers
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log (k / h) := ⟨_, rfl⟩
  have hkh : 0 < k / h := by positivity
  have hll : l₀ ≤ l := by
    rw [hl, Real.le_log_iff_exp_le hkh, le_div_iff₀ hh]
    exact hΛ
  have hkh4 : 4 ≤ k / h := by
    have h1 := Real.add_one_le_exp l
    rw [hl, Real.exp_log hkh, ← hl] at h1
    linarith
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (x := k / h / 4) (y := 2) (by linarith) one_lt_two
  have hJk : 2 * h * 2 ^ (J + 1) ≤ k := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hh] at hJ1
    calc 2 * h * 2 ^ (J + 1) = 2 ^ J * 4 * h := by ring
      _ ≤ k := hJ1
  have hJl : l ≤ J + 3 := by
    have h1 : k / h ≤ 2 ^ (J + 3) := by
      rw [div_lt_iff₀ (by norm_num)] at hJ2
      calc k / h ≤ 2 ^ (J + 1) * 4 := hJ2.le
        _ = _ := by ring
    calc l ≤ Real.log (2 ^ (J + 3)) := by
          rw [hl]
          exact Real.log_le_log hkh h1
      _ = ((J + 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ ((J + 3 : ℕ) : ℝ) * 1 := by
          gcongr
          exact (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      _ = J + 3 := by
          push_cast
          ring
  have hJ0 : (3 : ℝ) ≤ J := by linarith
  have hJ2l : l ≤ 2 * J := by linarith
  have hhk2 : 2 * h ≤ k := by
    rw [le_div_iff₀ hh] at hkh4
    linarith
  -- the fluxes at one time
  let r : ℕ → ℝ := fun j => 2 * h * 2 ^ (j + 1)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = A * (1 + L) * N ^ 3 / κ + J * (A * (N * κ + N ^ 2 * k)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    positivity
  have hslice : ∀ t ∈ Ioo 0 T, ∑ j ∈ Finset.range J, ‖wallFlux Ω (r j) (ψ t) (u t)‖ₑ ≤
      ENNReal.ofReal (A * N ^ 2 / κ) * (∫⁻ x in Ω.strip k \ Ω.strip h,
        ENNReal.ofReal (|vorticity (u t) x| + a t x * vorticity (u t) x)) + ENNReal.ofReal b := by
    intro t ht
    have hφ := hCl.stream t ht
    have hvel : ∀ x ∈ Ω.strip k, ‖rotGrad (φ t) x‖ ≤ N := fun x hx => by
      rw [← hCl.velocity t ht x hx.1]
      exact (hbd t ht x hx).trans hMN
    have h1 : ∀ r, wallFlux Ω r (ψ t) (u t) = wallFlux Ω r (ψ t) (rotGrad (φ t)) := fun r =>
      setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => by
        simp only [hCl.velocity t ht x hx]
    have h2 := hsum (ψ t) (contDiff_slice hE.smooth_stream t) (hfr t (Ioo_subset_Icc_self ht))
      (φ t) hφ N hN0.le L hL (a t) (ha.smooth t ht) h k hh hhk2 hkr hvel (ha.bound t ht) J hJk κ hκ0
    have hωc : Continuous (lap (φ t)) := (contDiff_lap hφ.smooth).continuous
    have hFc : Continuous fun x => |lap (φ t) x| + a t x * lap (φ t) x :=
      hωc.abs.add ((ha.smooth t ht).continuous.mul hωc)
    have hmeas := (Ω.measurableSet_strip k).diff (Ω.measurableSet_strip h)
    have hF0 : ∀ x ∈ Ω.strip k \ Ω.strip h, 0 ≤ |lap (φ t) x| + a t x * lap (φ t) x :=
      fun x hx => by
        have h3 := abs_mul_le_of_le (ha.bound t ht x hx.1).1 (le_refl |lap (φ t) x|)
        linarith [neg_abs_le (a t x * lap (φ t) x)]
    have h3 : ENNReal.ofReal (∫ x in Ω.strip k \ Ω.strip h,
        (|lap (φ t) x| + a t x * lap (φ t) x)) = ∫⁻ x in Ω.strip k \ Ω.strip h,
          ENNReal.ofReal (|vorticity (u t) x| + a t x * vorticity (u t) x) := by
      rw [ofReal_integral_eq_lintegral_ofReal (IntegrableOn.mono_set (integrableOn_strip Ω hFc k)
        (sdiff_subset : Ω.strip k \ Ω.strip h ⊆ Ω.strip k)) (ae_restrict_of_forall_mem hmeas hF0)]
      exact setLIntegral_congr_fun hmeas fun x hx => by
        simp only [hCl.vorticity_eq ht hx.1.1]
    have h5 : 0 ≤ ∫ x in Ω.strip k \ Ω.strip h, (|lap (φ t) x| + a t x * lap (φ t) x) :=
      setIntegral_nonneg hmeas hF0
    calc ∑ j ∈ Finset.range J, ‖wallFlux Ω (r j) (ψ t) (u t)‖ₑ
        = ENNReal.ofReal (∑ j ∈ Finset.range J, |wallFlux Ω (r j) (ψ t) (rotGrad (φ t))|) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
          exact Finset.sum_congr rfl fun j _ => by rw [h1, Real.enorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (A * N ^ 2 / κ * (∫ x in Ω.strip k \ Ω.strip h,
            (|lap (φ t) x| + a t x * lap (φ t) x)) + b) := by
          rw [hb]
          exact ENNReal.ofReal_le_ofReal h2
      _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg (by positivity) h5) hb0,
            ENNReal.ofReal_mul (by positivity), h3]
  -- integration in time
  have htotal : ∑ j ∈ Finset.range J, ∫⁻ t in Ioo 0 T, ‖wallFlux Ω (r j) (ψ t) (u t)‖ₑ ≤
      ENNReal.ofReal (3 / 4 * (J * η₀)) := by
    calc ∑ j ∈ Finset.range J, ∫⁻ t in Ioo 0 T, ‖wallFlux Ω (r j) (ψ t) (u t)‖ₑ
        ≤ ∫⁻ t in Ioo 0 T, ∑ j ∈ Finset.range J, ‖wallFlux Ω (r j) (ψ t) (u t)‖ₑ :=
          sum_lintegral_le _ _
      _ ≤ ∫⁻ t in Ioo 0 T, (ENNReal.ofReal (A * N ^ 2 / κ) * (∫⁻ x in Ω.strip k \ Ω.strip h,
            ENNReal.ofReal (|vorticity (u t) x| + a t x * vorticity (u t) x)) +
              ENNReal.ofReal b) := setLIntegral_mono' measurableSet_Ioo hslice
      _ = ENNReal.ofReal (A * N ^ 2 / κ) * shellVorticity Ω T h k a u +
            ENNReal.ofReal b * ENNReal.ofReal T := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Ioo,
            sub_zero]
          rfl
      _ ≤ ENNReal.ofReal (A * N ^ 2 / κ) * ENNReal.ofReal (η₀ * κ / (8 * A * N ^ 2) * l) +
            ENNReal.ofReal b * ENNReal.ofReal T := by
          rw [hl]
          gcongr
      _ = ENNReal.ofReal (A * N ^ 2 / κ * (η₀ * κ / (8 * A * N ^ 2) * l) + b * T) := by
          have hl0 : 0 ≤ l := by linarith
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hb0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : A * N ^ 2 / κ * (η₀ * κ / (8 * A * N ^ 2) * l) = η₀ * l / 8 := by
            field_simp
          have h2 : η₀ * l ≤ η₀ * (2 * J) := by gcongr
          have h3 : 8 * Y ≤ 2 * J * η₀ := by
            have h4 : 8 * Y / η₀ ≤ 2 * J := by
              refine le_trans ?_ (hll.trans hJ2l)
              rw [hl₀]
              exact le_max_right _ _
            rwa [div_le_iff₀ hη₀] at h4
          have h5 : T * (A * (N * κ)) = η₀ / 8 := by
            rw [hκ]
            field_simp
          have h6 : b * T = Y + J * (T * (A * (N * κ)) + T * (A * (N ^ 2 * k))) := by
            rw [hb, hY]
            ring
          have h7 : (J : ℝ) * (T * (A * (N * κ)) + T * (A * (N ^ 2 * k))) ≤
              J * (η₀ / 8 + η₀ / 8) := by
            rw [h5]
            gcongr
          rw [h1, h6]
          linarith
  -- a layer with small flux
  obtain ⟨j, hj, hjη⟩ : ∃ j ∈ Finset.range J,
      ∫⁻ t in Ioo 0 T, ‖wallFlux Ω (r j) (ψ t) (u t)‖ₑ ≤ ENNReal.ofReal η₀ := by
    by_contra hcon
    push Not at hcon
    have h1 : ENNReal.ofReal (J * η₀) ≤
        ∑ j ∈ Finset.range J, ∫⁻ t in Ioo 0 T, ‖wallFlux Ω (r j) (ψ t) (u t)‖ₑ := by
      calc ENNReal.ofReal (J * η₀) = (Finset.range J).card • ENNReal.ofReal η₀ := by
            rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ fun j hj => (hcon j hj).le
    have h2 := h1.trans htotal
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 : 0 < J * η₀ := by positivity
    linarith
  have hrj : 0 < r j := by positivity
  have hhr : h ≤ r j := by
    have h1 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ one_le_two
    simp only [r]
    nlinarith
  have hrk : r j ≤ k := by
    refine le_trans ?_ hJk
    simp only [r]
    gcongr
    · exact one_le_two
    · exact (Finset.mem_range.mp hj).le
  refine hcrit ν hν u G hNS (r j) hrj (hrk.trans hkη) ?_ fun t ht =>
    intervalIntegral_le_of_lintegral hη₀.le hjη ht
  rw [div_le_iff₀ hrj]
  have h1 : ν ≤ η₀ * h := by
    calc ν = η₀ * (1 / η₀ * ν) := by field_simp
      _ ≤ η₀ * h := by gcongr
  exact h1.trans (by gcongr)

/-- The criterion for the part of the vorticity with the less frequent sign. -/
theorem IsEulerFlow.exists_minorVorticity_criterion (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s Λ k₀ η : ℝ, 0 < s ∧ 1 < Λ ∧ 0 < k₀ ∧ 0 < η ∧ ∀ ν, 0 < ν →
      ∀ (u : ℝ → Plane → Plane) (G : ℝ → Plane → Plane →L[ℝ] Plane) (φ q : ℝ → Plane → ℝ),
        IsNoSlipNavierStokes Ω T ν u₀ u G → IsClassicalNoSlipFlow Ω T ν u φ q →
          ∀ h k, s * ν ≤ h → Λ * h ≤ k → k ≤ k₀ →
            (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k, ‖u t x‖ ≤ M) →
              minorVorticity Ω T h k u ≤ ENNReal.ofReal (η * Real.log (k / h)) →
                ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ ε := by
  obtain ⟨s, Λ, k₀, η, hs, hΛ, hk₀, hη, hcrit⟩ := hE.exists_vorticity_criterion hT M le_rfl hε
  refine ⟨s, Λ, k₀, η / 2, hs, hΛ, hk₀, by positivity,
    fun ν hν u G φ q hNS hCl h k hsh hΛh hk hbd hω => ?_⟩
  obtain ⟨c, hc, hcω⟩ := exists_shellVorticity_eq Ω T h k u
  refine hcrit ν hν u G φ q hNS hCl h k hsh hΛh hk hbd _ (isSlowWeight_const Ω T k hc) ?_
  rw [hcω]
  calc 2 * minorVorticity Ω T h k u
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (η / 2 * Real.log (k / h)) := by
        rw [show ENNReal.ofReal 2 = 2 by norm_num]
        gcongr
    _ = ENNReal.ofReal (η * Real.log (k / h)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

theorem half_log_le {s k x : ℝ} (hs : 0 < s) (hk : 0 < k) (hx : 0 < x) (hxk : x ≤ (k / s) ^ 2) :
    1 / 2 * Real.log (1 / x) ≤ Real.log (k / (s * x)) := by
  have h1 : Real.log x ≤ 2 * Real.log (k / s) := by
    calc Real.log x ≤ Real.log ((k / s) ^ 2) := Real.log_le_log hx hxk
      _ = _ := by
          rw [Real.log_pow]
          norm_num
  have h2 : Real.log (k / (s * x)) = Real.log (k / s) - Real.log x := by
    rw [← div_div, Real.log_div (by positivity) hx.ne']
  rw [h2, one_div x, Real.log_inv]
  linarith

/-- **An `L¹` criterion for the inviscid limit.** Suppose that in a fixed neighbourhood of the wall
the speed is bounded and the part of the vorticity with the less frequent sign has a space-time
integral of size `o(log (1 / ν))`. Then the no-slip flows converge to the Euler flow. In particular
this holds if the vorticity near the wall has one sign, or if it is bounded in `L¹`. -/
theorem convergesToEuler_of_minorVorticity {u : ℝ → ℝ → Plane → Plane}
    {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane} {φ q : ℝ → ℝ → Plane → ℝ}
    (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hC : ∀ ν > 0, IsClassicalNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M k₁ : ℝ} (hk₁ : 0 < k₁)
    (hM : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k₁, ‖u ν t x‖ ≤ M)
    (hω : ∀ c > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      minorVorticity Ω T 0 k₁ (u ν) ≤ ENNReal.ofReal (c * Real.log (1 / ν))) :
    ConvergesToEuler Ω T u fun t => rotGrad (ψ t) := by
  rw [convergesToEuler_iff_forall]
  intro ε hε
  obtain ⟨s, Λ, k₀, η, hs, hΛ, hk₀, hη, hcrit⟩ := hE.exists_minorVorticity_criterion hT M hε
  obtain ⟨k, hk0, hkk₀, hkk₁⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ k₀ ∧ k ≤ k₁ :=
    ⟨min k₀ k₁, lt_min hk₀ hk₁, min_le_left _ _, min_le_right _ _⟩
  have hΛ0 : 0 < Λ := by linarith
  have hsmall : 0 < min (k / (Λ * s)) ((k / s) ^ 2) := by positivity
  filter_upwards [hM, hω (η / 2) (by positivity), Ioc_mem_nhdsGT hsmall] with ν h1 h2 h3
  have hν : 0 < ν := h3.1
  have hν1 : Λ * (s * ν) ≤ k := by
    have h4 := h3.2.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  have h5 := half_log_le hs hk0 hν (h3.2.trans (min_le_right _ _))
  refine hcrit ν hν (u ν) (G ν) (φ ν) (q ν) (hN ν hν) (hC ν hν) (s * ν) k le_rfl hν1 hkk₀
    (fun t ht x hx => h1 t ht x (strip_mono Ω hkk₁ hx)) ?_
  refine (minorVorticity_mono (by positivity) hkk₁ _).trans
    (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  calc η / 2 * Real.log (1 / ν) = η * (1 / 2 * Real.log (1 / ν)) := by ring
    _ ≤ η * Real.log (k / (s * ν)) := by gcongr

/-- **Vorticity at a fixed distance from the wall is enough.** Suppose that the speed is bounded in
a neighbourhood of the wall. Suppose also that for every `c > 0` there are arbitrarily small heights
`h` such that the part of the vorticity with the less frequent sign, integrated over the points of
this neighbourhood with `-ρ > 2h`, is at most `c log (1 / h)` for all small `ν`. Then the no-slip
flows converge to the Euler flow. Nothing is assumed about the vorticity closer to the wall. -/
theorem convergesToEuler_of_interior_vorticity {u : ℝ → ℝ → Plane → Plane}
    {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane} {φ q : ℝ → ℝ → Plane → ℝ}
    (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hC : ∀ ν > 0, IsClassicalNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M k₁ : ℝ} (hk₁ : 0 < k₁)
    (hM : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k₁, ‖u ν t x‖ ≤ M)
    (hω : ∀ c > 0, ∃ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      minorVorticity Ω T h k₁ (u ν) ≤ ENNReal.ofReal (c * Real.log (1 / h))) :
    ConvergesToEuler Ω T u fun t => rotGrad (ψ t) := by
  rw [convergesToEuler_iff_forall]
  intro ε hε
  obtain ⟨s, Λ, k₀, η, hs, hΛ, hk₀, hη, hcrit⟩ := hE.exists_minorVorticity_criterion hT M hε
  obtain ⟨k, hk0, hkk₀, hkk₁⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ k₀ ∧ k ≤ k₁ :=
    ⟨min k₀ k₁, lt_min hk₀ hk₁, min_le_left _ _, min_le_right _ _⟩
  have hΛ0 : 0 < Λ := by linarith
  have hsmall : 0 < min (k / Λ) ((k / 1) ^ 2) := by positivity
  obtain ⟨h, hev, h3⟩ :=
    ((hω (η / 2) (by positivity)).and_eventually (Ioc_mem_nhdsGT hsmall)).exists
  have hh : 0 < h := h3.1
  have hΛh : Λ * h ≤ k := by
    have h4 := h3.2.trans (min_le_left _ _)
    rw [le_div_iff₀ hΛ0] at h4
    linarith
  have h5 := half_log_le one_pos hk0 hh (h3.2.trans (min_le_right _ _))
  rw [one_mul] at h5
  filter_upwards [hM, hev, Ioc_mem_nhdsGT (by positivity : 0 < h / s)] with ν h1 h2 h6
  have hν : 0 < ν := h6.1
  have hsν : s * ν ≤ h := by
    have h7 := h6.2
    rw [le_div_iff₀ hs] at h7
    linarith
  refine hcrit ν hν (u ν) (G ν) (φ ν) (q ν) (hN ν hν) (hC ν hν) h k hsν hΛh hkk₀
    (fun t ht x hx => h1 t ht x (strip_mono Ω hkk₁ hx)) ?_
  refine (minorVorticity_mono le_rfl hkk₁ _).trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  calc η / 2 * Real.log (1 / h) = η * (1 / 2 * Real.log (1 / h)) := by ring
    _ ≤ η * Real.log (k / h) := by gcongr

/-- **Failure needs vorticity at every scale.** Suppose that the speed is bounded in a neighbourhood
of the wall and that convergence fails. Then along a sequence of viscosities that tends to zero the
following holds for every shell between a multiple of `ν` and a constant height whose ratio `k / h`
is large: for all slowly varying weights `a` the space-time integral of `|ω| + a ω` over the shell
exceeds `η log (k / h)`. -/
theorem exists_vorticity_of_not_convergesToEuler {u : ℝ → ℝ → Plane → Plane}
    {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane} {φ q : ℝ → ℝ → Plane → ℝ}
    (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hC : ∀ ν > 0, IsClassicalNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M L k₁ : ℝ} (hL : 0 ≤ L)
    (hk₁ : 0 < k₁)
    (hM : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k₁, ‖u ν t x‖ ≤ M)
    (hfail : ¬ ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) :
    ∃ s Λ k₀ η : ℝ, 0 < s ∧ 1 < Λ ∧ 0 < k₀ ∧ 0 < η ∧ ∃ᶠ ν in 𝓝[>] (0 : ℝ),
      ∀ h k, s * ν ≤ h → Λ * h ≤ k → k ≤ k₀ → ∀ a, IsSlowWeight Ω T L k a →
        ENNReal.ofReal (η * Real.log (k / h)) < shellVorticity Ω T h k a (u ν) := by
  rw [convergesToEuler_iff_forall] at hfail
  push Not at hfail
  obtain ⟨ε, hε, hfreq⟩ := hfail
  obtain ⟨s, Λ, k₀, η, hs, hΛ, hk₀, hη, hcrit⟩ := hE.exists_vorticity_criterion hT M hL hε
  refine ⟨s, Λ, min k₀ k₁, η, hs, hΛ, lt_min hk₀ hk₁, hη, ?_⟩
  refine (hfreq.and_eventually (hM.and self_mem_nhdsWithin)).mono ?_
  rintro ν ⟨⟨t, ht, hgap⟩, h1, hν⟩ h k hsh hΛh hk a ha
  by_contra hcon
  exact absurd (hcrit ν hν (u ν) (G ν) (φ ν) (q ν) (hN ν hν) (hC ν hν) h k hsh hΛh
    (hk.trans (min_le_left _ _))
    (fun t ht x hx => h1 t ht x (strip_mono Ω (hk.trans (min_le_right _ _)) hx)) a ha
    (not_lt.mp hcon) t ht) (not_le.mpr hgap)

/-- **Failure needs both signs of the vorticity at every scale.** Under the same assumptions the
part of the vorticity with the less frequent sign has a space-time integral of more than
`η log (k / h)` in each of these shells. -/
theorem exists_minorVorticity_of_not_convergesToEuler {u : ℝ → ℝ → Plane → Plane}
    {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane} {φ q : ℝ → ℝ → Plane → ℝ}
    (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hC : ∀ ν > 0, IsClassicalNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M k₁ : ℝ} (hk₁ : 0 < k₁)
    (hM : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k₁, ‖u ν t x‖ ≤ M)
    (hfail : ¬ ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) :
    ∃ s Λ k₀ η : ℝ, 0 < s ∧ 1 < Λ ∧ 0 < k₀ ∧ 0 < η ∧ ∃ᶠ ν in 𝓝[>] (0 : ℝ),
      ∀ h k, s * ν ≤ h → Λ * h ≤ k → k ≤ k₀ →
        ENNReal.ofReal (η * Real.log (k / h)) < minorVorticity Ω T h k (u ν) := by
  rw [convergesToEuler_iff_forall] at hfail
  push Not at hfail
  obtain ⟨ε, hε, hfreq⟩ := hfail
  obtain ⟨s, Λ, k₀, η, hs, hΛ, hk₀, hη, hcrit⟩ := hE.exists_minorVorticity_criterion hT M hε
  refine ⟨s, Λ, min k₀ k₁, η, hs, hΛ, lt_min hk₀ hk₁, hη, ?_⟩
  refine (hfreq.and_eventually (hM.and self_mem_nhdsWithin)).mono ?_
  rintro ν ⟨⟨t, ht, hgap⟩, h1, hν⟩ h k hsh hΛh hk
  by_contra hcon
  exact absurd (hcrit ν hν (u ν) (G ν) (φ ν) (q ν) (hN ν hν) (hC ν hν) h k hsh hΛh
    (hk.trans (min_le_left _ _))
    (fun t ht x hx => h1 t ht x (strip_mono Ω (hk.trans (min_le_right _ _)) hx))
    (not_lt.mp hcon) t ht) (not_le.mpr hgap)

end Criterion

end TruthMines.NoSlipInviscidLimit

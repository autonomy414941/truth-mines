module

public import TruthMines.CyclicCubicTwoPartBsd.X024CharacterTwistsAndCyclicCubicLSeries
public import TruthMines.CyclicCubicTwoPartBsd.NumberFieldTwoDescentEquivalence
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `Γ₀(24)` Modular Symbols, Mod-`4` Cusp Potential, and Sextic-Twist Mod-`2` Dichotomy

Establishes the complete modular-symbol table of `x024CuspForm ∈ S₂(Γ₀(24))` on
`Γ₀(24) \ SL(2, ℤ) ≃ ℙ¹(ℤ/24ℤ)`, the mod-`4` cusp potential `(maninPhi u r : ZMod 4) = 1` for
`gcd(u, r) = gcd(r, 24) = 1`, the `p`-independent odd rational quadratic-twist central `L`-factor
`x024TwistRatFactor q : ℤ` (`M_5 = 1`, `M_{29} = 1`, `M_{53} = 9`, `M_{101} = 1`), the cyclic-cubic
central `L`-factor `x024CyclicCubicFactor p hp3 : ℕ` (`N_7 = 1`, `N_{13} = 1`, `N_{19} = 9`), and
the sextic-twist Hecke–Euler mod-`2` dichotomy (`4 ∣ N_{p, q}` when `q` splits in `K_p`, and
`¬ (2 ∣ N_{p, q}) ↔ ¬ (2 ∣ N_p)` when `q` is inert in `K_p`), together with rank-`0` Weak and
`2`-part Strong Birch–Swinnerton-Dyer assembly over `CyclicCubicField p`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Function MeasureTheory Set Polynomial WeierstrassCurve NumberField
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups CongruenceSubgroup ModularForm Pointwise BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: Primitive `G24` on `ℍ`, Horocycle Cusp Boundary Limits, and `Γ₀(24)`-Invariant `modSym` -/

section PrimitiveAndCuspLimits

/-- `n`-th term of the holomorphic primitive `G₂₄(z) = ∑_{n ≥ 1} (a_n / n) e^{2 π i n z}`. -/
def G24Term (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then 0
  else ((x024An n : ℂ) / (n : ℂ)) * Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * z)

/-- `n`-th term of `G₂₄'(z) = 2 π i ∑_{n ≥ 1} a_n e^{2 π i n z} = 2 π i f₂₄(z)`. -/
def G24TermDeriv (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I) *
    ((x024An n : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * z))

/-- Holomorphic primitive `G₂₄ : ℂ → ℂ` on `{z : ℂ | 0 < z.im}` vanishing at `i ∞`. -/
def G24 (z : ℂ) : ℂ :=
  ∑' n : ℕ, G24Term n z

private def G24DerivBound (y₀ : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi) * ((n : ℝ) ^ 2 * (Real.exp (-(2 * Real.pi * y₀))) ^ n)

private theorem norm_exp_two_pi_I_mul (n : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * z)‖ =
      Real.exp (-2 * Real.pi * (n : ℝ) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have : 2 * (Real.pi : ℂ) * I * (n : ℂ) * z =
      ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (I * z) := by push_cast; ring
  rw [this, Complex.mul_re]
  simp [Complex.mul_re, Complex.mul_im]

private theorem norm_G24Term_le (n : ℕ) (z : ℂ) :
    ‖G24Term n z‖ ≤ (n : ℝ) * Real.exp (-2 * Real.pi * (n : ℝ) * z.im) := by
  unfold G24Term
  split_ifs with hn
  · subst hn; simp
  · rw [norm_mul, norm_div, Complex.norm_natCast n, norm_exp_two_pi_I_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_iff₀ hn_pos]
    have h1 : ‖(x024An n : ℂ)‖ ≤ (n : ℝ) ^ 2 := by
      have hsq : |(x024An n : ℝ)| ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast abs_x024An_le_sq n
      simpa [Complex.norm_intCast] using hsq
    linarith [h1, show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]

private theorem norm_G24TermDeriv_le (n : ℕ) (z : ℂ) :
    ‖G24TermDeriv n z‖ ≤
      (2 * Real.pi) * ((n : ℝ) ^ 2 * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)) := by
  unfold G24TermDeriv
  rw [norm_mul, norm_mul (x024An n : ℂ), norm_exp_two_pi_I_mul]
  have h2pi : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2pi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hsq : |(x024An n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast abs_x024An_le_sq n
  simpa [Complex.norm_intCast] using hsq

private theorem hasDerivAt_G24Term (n : ℕ) (z : ℂ) :
    HasDerivAt (G24Term n) (G24TermDeriv n z) z := by
  by_cases hn : n = 0
  · subst hn
    have h0 : G24Term 0 = fun _ ↦ (0 : ℂ) := by ext w; simp [G24Term]
    have hd0 : G24TermDeriv 0 z = 0 := by simp [G24TermDeriv, x024An_zero]
    rw [h0, hd0]
    exact hasDerivAt_const z 0
  · have hfn : G24Term n = fun w : ℂ ↦
        ((x024An n : ℂ) / (n : ℂ)) * Complex.exp ((2 * (Real.pi : ℂ) * I * (n : ℂ)) * w) := by
      ext w; simp [G24Term, hn]
    rw [hfn]
    let c : ℂ := 2 * (Real.pi : ℂ) * I * (n : ℂ)
    have hlin : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
      simpa using (hasDerivAt_id' z).const_mul c
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w))
        (Complex.exp (c * z) * c) z :=
      (Complex.hasDerivAt_exp (c * z)).comp z hlin
    have hmul := hexp.const_mul ((x024An n : ℂ) / (n : ℂ))
    refine hmul.congr_deriv ?_
    unfold G24TermDeriv
    dsimp [c]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn_ne]

private theorem summable_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (Real.exp (-c)) ^ n) := by
  refine summable_pow_mul_geometric_of_norm_lt_one k ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Complex derivative `G₂₄'(z) = 2 π i · f₂₄(z)` on `{z : ℂ | 0 < z.im}`. -/
theorem hasDerivAt_G24 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt G24 ((2 * (Real.pi : ℂ) * I) * x024CuspForm ⟨z, hz⟩) z := by
  have hy₀_pos : 0 < z.im / 2 := half_pos hz
  have hc_pos : 0 < 2 * Real.pi * (z.im / 2) := by positivity
  have hU_open : IsOpen {w : ℂ | z.im / 2 < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ {w : ℂ | z.im / 2 < w.im} :=
    (convex_Ioi (z.im / 2)).linear_preimage Complex.imCLM.toLinearMap
  have hz_mem : z ∈ {w : ℂ | z.im / 2 < w.im} := by change z.im / 2 < z.im; linarith
  have hu : Summable (G24DerivBound (z.im / 2)) :=
    (summable_pow_mul_exp_neg hc_pos 2).mul_left (2 * Real.pi)
  have hg' : ∀ n : ℕ, ∀ w ∈ {w : ℂ | z.im / 2 < w.im},
      ‖G24TermDeriv n w‖ ≤ G24DerivBound (z.im / 2) n := by
    intro n w hw
    refine (norm_G24TermDeriv_le n w).trans ?_
    unfold G24DerivBound
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hw' : z.im / 2 ≤ w.im := le_of_lt hw
    have h1 : (n : ℝ) * (2 * Real.pi * (z.im / 2)) ≤ (n : ℝ) * (2 * Real.pi * w.im) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (by positivity)) (Nat.cast_nonneg n)
    linarith
  have hg0 : Summable (fun n : ℕ ↦ G24Term n z) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * (Real.exp (-(2 * Real.pi * (z.im / 2)))) ^ n)
      (summable_pow_mul_exp_neg hc_pos 1) fun n ↦ ?_
    rw [pow_one]
    refine (norm_G24Term_le n z).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hle : z.im / 2 ≤ z.im := by linarith
    have h1 : (n : ℝ) * (2 * Real.pi * (z.im / 2)) ≤ (n : ℝ) * (2 * Real.pi * z.im) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (Nat.cast_nonneg n)
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
    hu hU_open hU_conv.isPreconnected (fun n w _ ↦ hasDerivAt_G24Term n w) hg' hz_mem hg0 hz_mem
  refine hd.congr_deriv ?_
  have hq := ModularForm.hasSum_qExpansion (f := x024CuspForm) zero_lt_one
    (one_mem_strictPeriods_gamma0GL 24) ⟨z, hz⟩
  have hq_mul := hq.mul_left (2 * (Real.pi : ℂ) * I)
  have hq_eq : HasSum (fun n : ℕ ↦ G24TermDeriv n z)
      ((2 * (Real.pi : ℂ) * I) * x024CuspForm ⟨z, hz⟩) := by
    refine hq_mul.congr_fun fun n ↦ ?_
    rw [qExpansion_x024CuspForm_coeff n]
    unfold G24TermDeriv Function.Periodic.qParam
    simp only [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    congr 1
    congr 1
    ring
  exact hq_eq.tsum_eq

/-- Uniform exponential decay bound `‖G₂₄(z)‖ ≤ C · e^{-π Im(z)}` for `1 ≤ z.im`. -/
theorem norm_G24_le_of_one_le_im {z : ℂ} (hz : 1 ≤ z.im) :
    ‖G24 z‖ ≤ Real.exp (-Real.pi * z.im) *
      (∑' n : ℕ, (n : ℝ) ^ 1 * (Real.exp (-Real.pi)) ^ n) := by
  have hsum_dom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * (Real.exp (-Real.pi)) ^ n) :=
    summable_pow_mul_exp_neg Real.pi_pos 1
  have hterm : ∀ n : ℕ,
      ‖G24Term n z‖ ≤ Real.exp (-Real.pi * z.im) * ((n : ℝ) ^ 1 * (Real.exp (-Real.pi)) ^ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [G24Term]
    · refine (norm_G24Term_le n z).trans ?_
      rw [pow_one, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsub_nn : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
      have hprod : 2 * (n : ℝ) - 1 ≤ (2 * (n : ℝ) - 1) * z.im :=
        le_mul_of_one_le_right hsub_nn hz
      have hsum_le : z.im + (n : ℝ) ≤ 2 * (n : ℝ) * z.im := by linarith
      have hpi_mul := mul_le_mul_of_nonneg_left hsum_le Real.pi_pos.le
      linarith
  have hsum_G : Summable (fun n : ℕ ↦ ‖G24Term n z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsum_dom.mul_left _)
  calc ‖G24 z‖
      ≤ ∑' n : ℕ, ‖G24Term n z‖ := norm_tsum_le_tsum_norm hsum_G
    _ ≤ ∑' n : ℕ, Real.exp (-Real.pi * z.im) * ((n : ℝ) ^ 1 * (Real.exp (-Real.pi)) ^ n) :=
        Summable.tsum_le_tsum hterm hsum_G (hsum_dom.mul_left _)
    _ = Real.exp (-Real.pi * z.im) * (∑' n : ℕ, (n : ℝ) ^ 1 * (Real.exp (-Real.pi)) ^ n) :=
        tsum_mul_left

/-- `G₂₄(g t) → 0` whenever `Im(g t) → +∞`. -/
theorem tendsto_G24_of_im_tendsto_atTop {α : Type*} {l : Filter α} {g : α → ℂ}
    (hg : Tendsto (fun t ↦ (g t).im) l atTop) :
    Tendsto (fun t ↦ G24 (g t)) l (𝓝 0) := by
  let C : ℝ := ∑' n : ℕ, (n : ℝ) ^ 1 * (Real.exp (-Real.pi)) ^ n
  have h0 : Tendsto (fun t ↦ Real.exp (-Real.pi * (g t).im) * C) l (𝓝 0) := by
    have hneg : Tendsto (fun t ↦ -Real.pi * (g t).im) l atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) hg
    simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const C
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hg.eventually (eventually_ge_atTop (1 : ℝ))] with t ht
  exact norm_G24_le_of_one_le_im ht

private theorem coe_ofComplex_I_mul {t : ℝ} (ht : 0 < t) :
    ((UpperHalfPlane.ofComplex (I * (t : ℂ)) : ℍ) : ℂ) = I * (t : ℂ) := by
  have him : 0 < (I * (t : ℂ)).im := by simp [ht]
  exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos him)

private theorem integrableOn_shift_x024CuspForm (b : ℤ) (r : ℕ) (hr : 0 < r) :
    IntegrableOn
      (fun t : ℝ ↦ x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ))))
      (Set.Ioi (0 : ℝ)) := by
  have : NeZero (24 * r ^ 2) := ⟨by positivity⟩
  have h := integrableOn_cuspForm_imagAxis (shiftX024CuspForm b r hr)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  exact shiftX024CuspForm_apply b r hr _

/-- Vertical-ray integral identity `G₂₄(b / r + i ε) = 2π ∫_ε^∞ f₂₄(b / r + i t) dt` for `0 < ε`. -/
theorem G24_eq_Ioi_integral (b : ℤ) (r : ℕ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    G24 ((((b : ℝ) / (r : ℝ) : ℝ) : ℂ) + I * (ε : ℂ)) =
      (2 * (Real.pi : ℂ)) *
        ∫ t : ℝ in Set.Ioi ε,
          x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ))) := by
  let φ : ℝ → ℂ := fun t ↦ (((b : ℝ) / (r : ℝ) : ℝ) : ℂ) + I * (t : ℂ)
  let F : ℝ → ℂ := fun t ↦ G24 (φ t)
  let F' : ℝ → ℂ := fun t ↦
    -(2 * (Real.pi : ℂ)) * x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ)))
  have hderiv : ∀ t ∈ Set.Ici ε, HasDerivAt F (F' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hε ht
    have him : 0 < (φ t).im := by simp [φ, ht_pos]
    have hφ : HasDerivAt φ I t := by
      simpa [φ] using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul I).const_add
        (((b : ℝ) / (r : ℝ) : ℝ) : ℂ))
    have hd := (hasDerivAt_G24 him).comp t hφ
    refine hd.congr_deriv ?_
    have htau : (⟨φ t, him⟩ : ℍ) = shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ)) := by
      ext
      rw [shiftGL_smul_coe, coe_ofComplex_I_mul ht_pos]
      dsimp [φ]
      ring
    rw [htau]
    dsimp [F']
    calc (2 * (Real.pi : ℂ) * I) *
            x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ))) * I
        = (2 * (Real.pi : ℂ) * (I * I)) *
            x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ))) := by ring
      _ = -(2 * (Real.pi : ℂ)) *
            x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ))) := by
          rw [Complex.I_mul_I]; ring
  have hint : IntegrableOn F' (Set.Ioi ε) :=
    ((integrableOn_shift_x024CuspForm b r hr).mono_set (Set.Ioi_subset_Ioi hε.le)).const_mul
      (-(2 * (Real.pi : ℂ)))
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_G24_of_im_tendsto_atTop ?_
    have : (fun t : ℝ ↦ (φ t).im) = id := by ext t; simp [φ]
    rw [this]
    exact tendsto_id
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp [F, F', φ] at hftc
  rw [MeasureTheory.integral_const_mul, zero_sub, neg_mul, neg_inj] at hftc
  exact hftc.symm

/-- Vertical-ray boundary limit `lim_{ε → 0⁺} G₂₄(b / r + i ε) = phiCusp b r hr`. -/
theorem tendsto_G24_vertical_ray (b : ℤ) (r : ℕ) (hr : 0 < r) :
    Tendsto (fun y : ℝ ↦ G24 ((((b : ℝ) / (r : ℝ) : ℝ) : ℂ) + I * (y : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (phiCusp b r hr)) := by
  let g : ℝ → ℂ := fun t ↦ x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (t : ℂ)))
  have hint : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_shift_x024CuspForm b r hr
  have hcov : AECover (volume.restrict (Set.Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ))
      (fun y : ℝ ↦ Set.Ioi y) :=
    aecover_Ioi_of_Ioi (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hint_tend : Tendsto (fun y : ℝ ↦ ∫ t in Set.Ioi y, g t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) := by
    refine (hcov.integral_tendsto_of_countably_generated hint).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left (le_of_lt hy)]
  rw [phiCusp_eq_period_integral]
  refine (hint_tend.const_mul (2 * (Real.pi : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (G24_eq_Ioi_integral b r hr hy).symm

/-- Scaling numerator and denominator by `k > 0` leaves `phiCusp` unchanged. -/
theorem phiCusp_scale (k : ℕ) (hk : 0 < k) (b : ℤ) (r : ℕ) (hr : 0 < r) :
    phiCusp ((k : ℤ) * b) (k * r) (Nat.mul_pos hk hr) = phiCusp b r hr := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdiv_r : (((k : ℤ) * b : ℤ) : ℝ) / ((k * r : ℕ) : ℝ) = (b : ℝ) / (r : ℝ) := by
    push_cast
    exact mul_div_mul_left (b : ℝ) (r : ℝ) hk_ne
  rw [phiCusp_eq_period_integral, phiCusp_eq_period_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  congr 1
  ext
  rw [shiftGL_smul_coe, shiftGL_smul_coe, hdiv_r]

/-- Extended cusp value `cuspLimit a c` at `a / c ∈ ℙ¹(ℚ)` (`0` when `c = 0`, and `phiCusp` of
`a / c` when `c ≠ 0`). -/
def cuspLimit (a c : ℤ) : ℂ :=
  if hc : c = 0 then 0
  else if hpos : 0 < c then
    phiCusp a c.toNat (by omega)
  else
    phiCusp (-a) (-c).toNat (by omega)

@[simp]
theorem cuspLimit_zero_denom (a : ℤ) : cuspLimit a 0 = 0 := by
  simp [cuspLimit]

theorem cuspLimit_of_pos (a : ℤ) {r : ℕ} (hr : 0 < r) :
    cuspLimit a (r : ℤ) = phiCusp a r hr := by
  unfold cuspLimit
  split_ifs with hc0 hc_pos
  · exfalso; exact (Nat.cast_ne_zero.mpr hr.ne') hc0
  · rfl
  · exfalso; exact hc_pos (Nat.cast_pos.mpr hr)

theorem cuspLimit_neg_neg (a c : ℤ) : cuspLimit (-a) (-c) = cuspLimit a c := by
  unfold cuspLimit
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · rfl
  · rfl
  · simp

theorem cuspLimit_neg_left_re (a c : ℤ) :
    (cuspLimit (-a) c).re = (cuspLimit a c).re := by
  unfold cuspLimit
  split_ifs with h1 h2
  · rfl
  · rw [phiCusp_neg a, Complex.star_def, Complex.conj_re]
  · rw [neg_neg, phiCusp_neg a, Complex.star_def, Complex.conj_re]

theorem cuspLimit_periodic (a k c : ℤ) :
    cuspLimit (a + k * c) c = cuspLimit a c := by
  unfold cuspLimit
  split_ifs with hc0 hgt
  · rfl
  · have hto : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hgt.le
    have harg : a + k * c = a + k * (c.toNat : ℤ) := by rw [hto]
    rw [harg, phiCusp_periodic]
  · have hto : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg (by omega)
    have harg : -(a + k * c) = -a + k * ((-c).toNat : ℤ) := by rw [hto]; ring
    rw [harg, phiCusp_periodic]

theorem cuspLimit_scale_nat {k : ℕ} (hk : 0 < k) (a c : ℤ) :
    cuspLimit ((k : ℤ) * a) ((k : ℤ) * c) = cuspLimit a c := by
  have hk_z : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · have hkc_lt : (k : ℤ) * c < 0 := mul_neg_of_pos_of_neg hk_z hlt
    unfold cuspLimit
    split_ifs <;> try nlinarith
    have hto : (-((k : ℤ) * c)).toNat = k * (-c).toNat := by
      have h1' : ((-((k : ℤ) * c)).toNat : ℤ) = ((k * (-c).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by linarith), Nat.cast_mul, Int.toNat_of_nonneg (by omega)]
        ring
      exact Nat.cast_injective h1'
    have harg : -((k : ℤ) * a) = (k : ℤ) * (-a) := by ring
    have hr_nc : 0 < (-c).toNat := by omega
    have hphi : ∀ (n : ℕ) (hn : n = k * (-c).toNat) (hpos : 0 < n),
        phiCusp ((k : ℤ) * (-a)) n hpos = phiCusp (-a) (-c).toNat hr_nc := by
      rintro _ rfl _
      exact phiCusp_scale k hk (-a) (-c).toNat hr_nc
    rw [harg]
    exact hphi _ hto _
  · simp [cuspLimit]
  · have hkc_gt : 0 < (k : ℤ) * c := mul_pos hk_z hgt
    unfold cuspLimit
    split_ifs <;> try nlinarith
    have hto : ((k : ℤ) * c).toNat = k * c.toNat := by
      have h1' : ((((k : ℤ) * c).toNat : ℕ) : ℤ) = ((k * c.toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hkc_gt.le, Nat.cast_mul, Int.toNat_of_nonneg hgt.le]
      exact Nat.cast_injective h1'
    have hr_c : 0 < c.toNat := by omega
    have hphi : ∀ (n : ℕ) (hn : n = k * c.toNat) (hpos : 0 < n),
        phiCusp ((k : ℤ) * a) n hpos = phiCusp a c.toNat hr_c := by
      rintro _ rfl _
      exact phiCusp_scale k hk a c.toNat hr_c
    exact hphi _ hto _

theorem tendsto_G24_vertical_cuspLimit (a c : ℤ) (hc : c ≠ 0) :
    Tendsto (fun y : ℝ ↦ G24 ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + I * (y : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (cuspLimit a c)) := by
  unfold cuspLimit
  split_ifs with hc0 hgt
  · exact absurd hc0 hc
  · have hr : 0 < c.toNat := by omega
    have hdiv : (a : ℝ) / (c : ℝ) = (a : ℝ) / (c.toNat : ℝ) := by
      have hto : (c.toNat : ℝ) = (c : ℝ) := by
        have : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hgt.le
        exact_mod_cast this
      rw [hto]
    simpa [hdiv] using tendsto_G24_vertical_ray a c.toNat hr
  · have hr : 0 < (-c).toNat := by omega
    have hdiv : (a : ℝ) / (c : ℝ) = ((-a : ℤ) : ℝ) / ((-c).toNat : ℝ) := by
      have hto : ((-c).toNat : ℝ) = -(c : ℝ) := by
        have : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hto]; push_cast; rw [neg_div_neg_eq]
    simpa [hdiv] using tendsto_G24_vertical_ray (-a) (-c).toNat hr

/-- Standard generators `S = !![0, -1; 1, 0]` and `U = !![0, -1; 1, -1]` of `SL(2, ℤ)`. -/
def matS : SL(2, ℤ) :=
  ⟨!![0, -1; 1, 0], by decide⟩

def matU : SL(2, ℤ) :=
  ⟨!![0, -1; 1, -1], by decide⟩

/-- Reflection conjugation `conjJ [[a, b], [c, d]] = [[a, -b], [-c, d]] ∈ SL(2, ℤ)`. -/
def conjJ (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have hd := g.prop
    rw [Matrix.det_fin_two] at hd ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith⟩

/-- All-cusp vanishing `Tendsto (x024CuspForm ∣[2] γ) atImInfty (𝓝 0)` for every `γ ∈ SL(2, ℤ)`. -/
theorem tendsto_x024CuspForm_slash_SL2_atImInfty (γ : SL(2, ℤ)) :
    Tendsto ((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] γ) atImInfty (𝓝 0) := by
  have hexpr :
      ((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] γ) =
        fun z : ℍ ↦ (1 / 4 : ℂ) *
          ((thetaSqScale 2 ∣[(1 : ℤ)] γ) z * (thetaSqScale 12 ∣[(1 : ℤ)] γ) z -
            (thetaSqScale 4 ∣[(1 : ℤ)] γ) z * (thetaSqScale 6 ∣[(1 : ℤ)] γ) z) := by
    ext z
    change (x024CuspFormFn ∣[(2 : ℤ)] γ) z = _
    simp only [ModularForm.SL_slash_apply, x024CuspFormFn]
    have hz : UpperHalfPlane.denom γ z ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
    rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by decide, zpow_add₀ hz]
    ring
  rw [hexpr]
  have ht2 := tendsto_thetaSqScale_slash_atImInfty 2 (by decide) γ
  have ht4 := tendsto_thetaSqScale_slash_atImInfty 4 (by decide) γ
  have ht6 := tendsto_thetaSqScale_slash_atImInfty 6 (by decide) γ
  have ht12 := tendsto_thetaSqScale_slash_atImInfty 12 (by decide) γ
  have hlim := ((ht2.mul ht12).sub (ht4.mul ht6)).const_mul (1 / 4 : ℂ)
  rw [thetaScaleLimit_f24_cancel γ, sub_self, mul_zero] at hlim
  exact hlim

private theorem sl2_coe_smul (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℂ) * (z : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ))) := by
  change ((Matrix.SpecialLinearGroup.mapGL ℝ g • z : ℍ) : ℂ) = _
  have hdet : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val := by
    simp
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

/-- **Horocycle Cusp Boundary Limit Theorem for `G₂₄`**:
For every `h ∈ SL(2, ℤ)`, `lim_{ε → 0⁺} G₂₄(h • (i ε)) = cuspLimit (h 0 1) (h 1 1)`. -/
theorem tendsto_G24_smul_imagAxis (h : SL(2, ℤ)) :
    Tendsto (fun ε : ℝ ↦ G24 ((h • UpperHalfPlane.ofComplex (I * (ε : ℂ)) : ℍ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (cuspLimit (h 0 1) (h 1 1))) := by
  let A : ℤ := h 0 0
  let B : ℤ := h 0 1
  let C : ℤ := h 1 0
  let D : ℤ := h 1 1
  have hdet_int : A * D - B * C = 1 := by
    have hd := h.prop; rwa [Matrix.det_fin_two] at hd
  by_cases hD0 : D = 0
  · have hBC : -(B * C) = 1 := by
      have : A * 0 - B * C = 1 := hD0 ▸ hdet_int
      linarith
    have hC_ne : (C : ℝ) ≠ 0 := by
      intro h0
      have hCz : C = 0 := by exact_mod_cast h0
      rw [hCz] at hBC; omega
    have hBC_r : (B : ℝ) * (C : ℝ) = -1 := by
      have : B * C = -1 := by linarith
      exact_mod_cast this
    have him_top : Tendsto
        (fun ε : ℝ ↦ (((h • UpperHalfPlane.ofComplex (I * (ε : ℂ)) : ℍ) : ℂ)).im)
        (𝓝[>] (0 : ℝ)) atTop := by
      have heq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          (((h • UpperHalfPlane.ofComplex (I * (ε : ℂ)) : ℍ) : ℂ)).im = ε⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := hε
        have hε_ne : ε ≠ 0 := hε_pos.ne'
        rw [sl2_coe_smul]
        change (((A : ℂ) * (UpperHalfPlane.ofComplex (I * (ε : ℂ)) : ℂ) + (B : ℂ)) /
          ((C : ℂ) * (UpperHalfPlane.ofComplex (I * (ε : ℂ)) : ℂ) + (D : ℂ))).im = ε⁻¹
        rw [coe_ofComplex_I_mul hε_pos, hD0]
        simp only [Int.cast_zero, add_zero]
        have hfrac : ((A : ℂ) * (I * (ε : ℂ)) + (B : ℂ)) / ((C : ℂ) * (I * (ε : ℂ))) =
            (((A : ℝ) / (C : ℝ) : ℝ) : ℂ) + I * ((ε⁻¹ : ℝ) : ℂ) := by
          have hCc_ne : (C : ℂ) ≠ 0 := by exact_mod_cast hC_ne
          have hεc_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_ne
          have hC_sq_c : (C : ℂ) ^ 2 = 1 := by
            have hdvd : C ∣ 1 := ⟨-B, by linarith⟩
            rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h1 | h1 <;>
              [rw [show (C : ℂ) = 1 by exact_mod_cast h1];
               rw [show (C : ℂ) = -1 by exact_mod_cast h1]] <;> norm_num
          have hBC_c : (B : ℂ) = -((C : ℂ)⁻¹) := by
            apply mul_right_cancel₀ hCc_ne
            rw [neg_mul, inv_mul_cancel₀ hCc_ne]
            exact_mod_cast hBC_r
          rw [hBC_c]
          push_cast
          field_simp [hCc_ne, hεc_ne, I_ne_zero]
          ring_nf
          rw [I_sq, hC_sq_c]
          ring
        rw [hfrac]
        simp
      exact tendsto_inv_nhdsGT_zero.congr' (EventuallyEq.symm heq)
    change Tendsto _ _ (𝓝 (cuspLimit B D))
    rw [hD0, cuspLimit_zero_denom]
    exact tendsto_G24_of_im_tendsto_atTop him_top
  · have hDr_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
    have hDc_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD0
    have hD2_pos : 0 < (D : ℝ) ^ 2 := sq_pos_of_ne_zero hDr_ne
    let yFn : ℝ → ℝ := fun ε ↦ ε / ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2)
    have hy_pos : ∀ {ε : ℝ}, 0 < ε → 0 < yFn ε := fun {ε} hε ↦
      div_pos hε (by positivity)
    have hy_tend_0 : Tendsto yFn (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hcont : ContinuousAt yFn 0 := by
        dsimp [yFn]
        refine ContinuousAt.div continuousAt_id ?_ (by simpa using hD2_pos.ne')
        exact continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))
      have ht : Tendsto yFn (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [yFn] using hcont.tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds ht
    have hy_tend_gt : Tendsto yFn (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hy_tend_0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hy_pos hε
    have hvert : Tendsto
        (fun ε : ℝ ↦ G24 ((((B : ℝ) / (D : ℝ) : ℝ) : ℂ) + I * (yFn ε : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (cuspLimit B D)) :=
      (tendsto_G24_vertical_cuspLimit B D hD0).comp hy_tend_gt
    suffices hdiff_zero : Tendsto
        (fun ε : ℝ ↦ G24 ((h • UpperHalfPlane.ofComplex (I * (ε : ℂ)) : ℍ) : ℂ) -
          G24 ((((B : ℝ) / (D : ℝ) : ℝ) : ℂ) + I * (yFn ε : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) by
      simpa using hdiff_zero.add hvert
    rw [Metric.tendsto_nhds]
    intro r_tol hr_tol
    let K_const : ℝ := (2 * Real.pi) * (|(C : ℝ)| * ((D : ℝ) ^ 2 + (C : ℝ) ^ 2) / |(D : ℝ)| ^ 3)
    let r_tol' : ℝ := r_tol / (K_const + 1)
    have hK_nn : 0 ≤ K_const := by dsimp [K_const]; positivity
    have hη'_pos : 0 < r_tol' := div_pos hr_tol (by linarith)
    have hcusp := tendsto_x024CuspForm_slash_SL2_atImInfty (h * matS)
    have hev_cusp : ∀ᶠ z : ℍ in atImInfty,
        ‖((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] (h * matS)) z‖ < r_tol' :=
      (Metric.tendsto_nhds.mp hcusp) r_tol' hη'_pos |> fun h1 ↦ by
        filter_upwards [h1] with z hz; simpa using hz
    rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev_cusp
    obtain ⟨Y₀, hY₀⟩ := hev_cusp
    let Y₁ : ℝ := max 1 Y₀
    have hY₁_pos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 Y₀)
    have hmem_nhds : Set.Ioo (0 : ℝ) (min 1 (Y₁⁻¹)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hY₁_pos))
    filter_upwards [hmem_nhds] with ε ⟨hε_pos, hε_lt⟩
    have hε_le1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hε_lt (min_le_left _ _))
    have hε_lt_inv : ε < Y₁⁻¹ := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hY₁_le_inv : Y₁ ≤ ε⁻¹ := by
      rw [le_inv_comm₀ hY₁_pos hε_pos]
      exact hε_lt_inv.le
    have hY₀_le_inv : Y₀ ≤ ε⁻¹ := le_trans (le_max_right 1 Y₀) hY₁_le_inv
    rw [dist_zero_right]
    have hyε : 0 < yFn ε := hy_pos hε_pos
    let seg : ℝ → ℂ := fun t ↦
      (((B : ℝ) / (D : ℝ) + ((C : ℝ) / (D : ℝ)) * t * ε * yFn ε : ℝ) : ℂ) + I * (yFn ε : ℂ)
    have hseg0 : seg 0 = (((B : ℝ) / (D : ℝ) : ℝ) : ℂ) + I * (yFn ε : ℂ) := by
      simp [seg]
    have hseg1 : seg 1 = ((h • UpperHalfPlane.ofComplex (I * (ε : ℂ)) : ℍ) : ℂ) := by
      rw [sl2_coe_smul, coe_ofComplex_I_mul hε_pos]
      change seg 1 = ((A : ℂ) * (I * (ε : ℂ)) + (B : ℂ)) / ((C : ℂ) * (I * (ε : ℂ)) + (D : ℂ))
      dsimp [seg, yFn]
      have hdet_r : (A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ) = 1 := by exact_mod_cast hdet_int
      have hden_r : (D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2 ≠ 0 := by positivity
      have hden_c : (C : ℂ) * (I * (ε : ℂ)) + (D : ℂ) ≠ 0 := by
        intro h0
        have hre0 := congrArg Complex.re h0
        simp at hre0
        exact hD0 hre0
      have hden_rc : ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast hden_r
      have hq : (((A : ℂ) * (I * (ε : ℂ)) + (B : ℂ)) /
          ((C : ℂ) * (I * (ε : ℂ)) + (D : ℂ))) =
          ((((B : ℝ) * (D : ℝ) + (A : ℝ) * (C : ℝ) * ε ^ 2) /
            ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2) : ℝ) : ℂ) +
          I * ((((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) * ε /
            ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2) : ℝ) : ℂ) := by
        rw [div_eq_iff hden_c]
        apply mul_right_cancel₀ hden_rc
        have hcast1 : ((((B : ℝ) * (D : ℝ) + (A : ℝ) * (C : ℝ) * ε ^ 2) /
            ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2) : ℝ) : ℂ) =
            ((B : ℂ) * (D : ℂ) + (A : ℂ) * (C : ℂ) * (ε : ℂ) ^ 2) /
              ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2) := by push_cast; rfl
        have hcast2 : ((((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) * ε /
            ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2) : ℝ) : ℂ) =
            (((A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ)) * (ε : ℂ)) /
              ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2) := by push_cast; rfl
        rw [hcast1, hcast2]
        symm
        calc (((B : ℂ) * (D : ℂ) + (A : ℂ) * (C : ℂ) * (ε : ℂ) ^ 2) /
                ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2) +
              I * ((((A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ)) * (ε : ℂ)) /
                ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2))) *
              ((C : ℂ) * (I * (ε : ℂ)) + (D : ℂ)) *
              ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2)
            = ((((B : ℂ) * (D : ℂ) + (A : ℂ) * (C : ℂ) * (ε : ℂ) ^ 2) /
                  ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2) *
                  ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2)) +
                I * ((((A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ)) * (ε : ℂ)) /
                  ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2) *
                  ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2))) *
                ((C : ℂ) * (I * (ε : ℂ)) + (D : ℂ)) := by ring
          _ = (((B : ℂ) * (D : ℂ) + (A : ℂ) * (C : ℂ) * (ε : ℂ) ^ 2) +
                I * (((A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ)) * (ε : ℂ))) *
                ((C : ℂ) * (I * (ε : ℂ)) + (D : ℂ)) := by
              rw [div_mul_cancel₀ _ hden_rc, div_mul_cancel₀ _ hden_rc]
          _ = ((A : ℂ) * (I * (ε : ℂ)) + (B : ℂ)) *
                ((D : ℂ) ^ 2 + (C : ℂ) ^ 2 * (ε : ℂ) ^ 2) := by
              ring_nf; rw [I_sq]; ring
      rw [hq]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
        field_simp [hDr_ne, hden_r]
        linear_combination -ε ^ 2 * (C : ℝ) * hdet_r
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_re, one_mul, zero_add, hdet_r]
    rw [← hseg1, ← hseg0]
    let M_bound : ℝ :=
      (2 * Real.pi) * (|(C : ℝ)| / |(D : ℝ)| * ε * yFn ε) * (r_tol' / ((D : ℝ) ^ 2 * (yFn ε) ^ 2))
    have hderiv_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ f' : ℂ, HasDerivAt (fun s : ℝ ↦ G24 (seg s)) f' t ∧ ‖f'‖ ≤ M_bound := by
      intro t ht
      have him_seg : 0 < (seg t).im := by simp [seg, hyε]
      let w_t : ℍ := ⟨seg t, him_seg⟩
      have hseg_d : HasDerivAt seg ((((C : ℝ) / (D : ℝ)) * ε * yFn ε : ℝ) : ℂ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (B : ℝ) / (D : ℝ) + ((C : ℝ) / (D : ℝ)) * s * ε * yFn ε)
            (((C : ℝ) / (D : ℝ)) * ε * yFn ε) t := by
          have := (((hasDerivAt_id' t).const_mul ((C : ℝ) / (D : ℝ))).mul_const ε).mul_const (yFn ε)
          simpa [mul_assoc] using this.const_add ((B : ℝ) / (D : ℝ))
        simpa [seg] using h1.ofReal_comp.add_const (I * (yFn ε : ℂ))
      have hd_comp := (hasDerivAt_G24 him_seg).comp t hseg_d
      refine ⟨_, hd_comp, ?_⟩
      let γ : SL(2, ℤ) := h * matS
      let z_t : ℍ := γ⁻¹ • w_t
      have hw_eq : γ • z_t = w_t := smul_inv_smul γ w_t
      have hγ_entries : γ 0 0 = B ∧ γ 0 1 = -A ∧ γ 1 0 = D ∧ γ 1 1 = -C := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · change (h.1 * matS.1) 0 0 = B; simp [matS, B, Matrix.mul_apply, Fin.sum_univ_two]
        · change (h.1 * matS.1) 0 1 = -A; simp [matS, A, Matrix.mul_apply, Fin.sum_univ_two]
        · change (h.1 * matS.1) 1 0 = D; simp [matS, D, Matrix.mul_apply, Fin.sum_univ_two]
        · change (h.1 * matS.1) 1 1 = -C; simp [matS, C, Matrix.mul_apply, Fin.sum_univ_two]
      have hγinv_entries : γ⁻¹ 0 0 = -C ∧ γ⁻¹ 0 1 = A ∧ γ⁻¹ 1 0 = -D ∧ γ⁻¹ 1 1 = B := by
        let M_inv : SL(2, ℤ) :=
          ⟨!![-C, A; -D, B], by
            rw [Matrix.det_fin_two]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith [hdet_int]⟩
        have hmul : γ * M_inv = 1 := by
          ext r s
          change (γ.1 * M_inv.1) r s = (1 : Matrix (Fin 2) (Fin 2) ℤ) r s
          fin_cases r <;> fin_cases s <;>
            simp only [M_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
              ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, not_false_eq_true,
              hγ_entries.1, hγ_entries.2.1, hγ_entries.2.2.1, hγ_entries.2.2.2]
          · linear_combination hdet_int
          · ring
          · ring
          · linear_combination hdet_int
        have hinv : γ⁻¹ = M_inv := mul_eq_one_iff_inv_eq.mp hmul
        rw [hinv]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hDw_sub_B : (D : ℂ) * (w_t : ℂ) - (B : ℂ) =
          (((C : ℝ) * t * ε * yFn ε : ℝ) : ℂ) + I * (((D : ℝ) * yFn ε : ℝ) : ℂ) := by
        change (D : ℂ) * seg t - (B : ℂ) = _
        dsimp [seg]
        push_cast
        field_simp [hDc_ne]
        ring
      have hDw_norm_ge : (D : ℝ) ^ 2 * (yFn ε) ^ 2 ≤ ‖(D : ℂ) * (w_t : ℂ) - (B : ℂ)‖ ^ 2 := by
        rw [hDw_sub_B, Complex.sq_norm]
        simp [Complex.normSq_apply]
        nlinarith [sq_nonneg ((C : ℝ) * t * ε * yFn ε)]
      have hDw_ne : (D : ℂ) * (w_t : ℂ) - (B : ℂ) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hDw_norm_ge
        nlinarith [mul_pos hD2_pos (sq_pos_of_pos hyε)]
      have hz_coe : (z_t : ℂ) = ((C : ℂ) * (w_t : ℂ) - (A : ℂ)) / ((D : ℂ) * (w_t : ℂ) - (B : ℂ)) := by
        have hsl := sl2_coe_smul γ⁻¹ w_t
        change ((γ⁻¹ • w_t : ℍ) : ℂ) = _
        rw [hsl, hγinv_entries.1, hγinv_entries.2.1, hγinv_entries.2.2.1,
          hγinv_entries.2.2.2]
        push_cast
        rw [show (-(C : ℂ) * (w_t : ℂ) + (A : ℂ)) = -((C : ℂ) * (w_t : ℂ) - (A : ℂ)) by ring,
          show (-(D : ℂ) * (w_t : ℂ) + (B : ℂ)) = -((D : ℂ) * (w_t : ℂ) - (B : ℂ)) by ring,
          neg_div_neg_eq]
      have hdenom_γ : UpperHalfPlane.denom γ z_t = -(((D : ℂ) * (w_t : ℂ) - (B : ℂ))⁻¹) := by
        change (γ 1 0 : ℂ) * (z_t : ℂ) + (γ 1 1 : ℂ) = _
        rw [hγ_entries.2.2.1, hγ_entries.2.2.2, hz_coe]
        have hdet_c : (A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ) = 1 := by exact_mod_cast hdet_int
        generalize (w_t : ℂ) = wc at hDw_ne ⊢
        push_cast
        field_simp [hDw_ne]
        linear_combination -hdet_c
      have hz_im : Y₀ ≤ z_t.im := by
        refine le_trans hY₀_le_inv ?_
        have hz_alg : (z_t : ℂ) = (((C : ℝ) / (D : ℝ) : ℝ) : ℂ) -
            ((D : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ)))⁻¹ := by
          rw [hz_coe]
          have hdet_c : (A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ) = 1 := by exact_mod_cast hdet_int
          have hprod_ne : (D : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ)) ≠ 0 :=
            mul_ne_zero hDc_ne hDw_ne
          have hc_div : (((C : ℝ) / (D : ℝ) : ℝ) : ℂ) = (C : ℂ) / (D : ℂ) := by push_cast; rfl
          rw [hc_div]
          apply mul_right_cancel₀ hprod_ne
          calc (((C : ℂ) * (w_t : ℂ) - (A : ℂ)) / ((D : ℂ) * (w_t : ℂ) - (B : ℂ))) *
                ((D : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ)))
              = (((C : ℂ) * (w_t : ℂ) - (A : ℂ)) / ((D : ℂ) * (w_t : ℂ) - (B : ℂ)) *
                  ((D : ℂ) * (w_t : ℂ) - (B : ℂ))) * (D : ℂ) := by ring
            _ = ((C : ℂ) * (w_t : ℂ) - (A : ℂ)) * (D : ℂ) := by rw [div_mul_cancel₀ _ hDw_ne]
            _ = (C : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ)) - 1 := by
                linear_combination -hdet_c
            _ = ((C : ℂ) / (D : ℂ) * (D : ℂ)) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ)) -
                  ((D : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ)))⁻¹ *
                    ((D : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ))) := by
                rw [div_mul_cancel₀ _ hDc_ne, inv_mul_cancel₀ hprod_ne]
            _ = ((C : ℂ) / (D : ℂ) - ((D : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ)))⁻¹) *
                  ((D : ℂ) * ((D : ℂ) * (w_t : ℂ) - (B : ℂ))) := by ring
        have hz_im_eq : z_t.im =
            yFn ε / (((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * t ^ 2 * ε ^ 2) * (yFn ε) ^ 2) := by
          change (z_t : ℂ).im = _
          rw [hz_alg, hDw_sub_B]
          have hDc_real : (D : ℂ) = ((D : ℝ) : ℂ) := by push_cast; rfl
          have hlet : (D : ℂ) * ((((C : ℝ) * t * ε * yFn ε : ℝ) : ℂ) +
              I * (((D : ℝ) * yFn ε : ℝ) : ℂ)) =
              ((((D : ℝ) * (C : ℝ) * t * ε * yFn ε : ℝ) : ℂ) +
                I * (((D : ℝ) ^ 2 * yFn ε : ℝ) : ℂ)) := by
            rw [hDc_real]
            push_cast
            ring
          rw [hlet]
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.inv_im,
            Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.mul_im, Complex.I_re,
            zero_mul, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im, one_mul, zero_add]
          rw [neg_div, neg_neg]
          have hnsq : ((D : ℝ) * (C : ℝ) * t * ε * yFn ε) * ((D : ℝ) * (C : ℝ) * t * ε * yFn ε) +
              ((D : ℝ) ^ 2 * yFn ε) * ((D : ℝ) ^ 2 * yFn ε) =
              (D : ℝ) ^ 2 * ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * t ^ 2 * ε ^ 2) * (yFn ε) ^ 2 := by ring
          rw [hnsq]
          field_simp [hDr_ne]
        rw [hz_im_eq]
        dsimp [yFn]
        have ht_sq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hnum_pos : 0 < (D : ℝ) ^ 2 + (C : ℝ) ^ 2 * t ^ 2 * ε ^ 2 := by positivity
        have hden_pos : 0 < (D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2 := by positivity
        have hsimpl : (ε / ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2)) /
            (((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * t ^ 2 * ε ^ 2) *
              (ε / ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2)) ^ 2) =
            ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2) /
              (ε * ((D : ℝ) ^ 2 + (C : ℝ) ^ 2 * t ^ 2 * ε ^ 2)) := by
          field_simp [hε_pos.ne', hden_pos.ne', hnum_pos.ne']
        rw [hsimpl, inv_eq_one_div, div_le_div_iff₀ hε_pos (mul_pos hε_pos hnum_pos)]
        have hterm_le : (C : ℝ) ^ 2 * t ^ 2 * ε ^ 2 ≤ (C : ℝ) ^ 2 * ε ^ 2 := by
          have : 0 ≤ (C : ℝ) ^ 2 * ε ^ 2 := by positivity
          nlinarith
        have hsum_le : (D : ℝ) ^ 2 + (C : ℝ) ^ 2 * t ^ 2 * ε ^ 2 ≤
            (D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hsum_le hε_pos.le]
      have hslash_lt : ‖((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] γ) z_t‖ < r_tol' :=
        hY₀ z_t.im hz_im z_t rfl
      have hfw : x024CuspForm w_t =
          ((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] γ) z_t *
            (((D : ℂ) * (w_t : ℂ) - (B : ℂ)) ^ 2)⁻¹ := by
        have hsl : ((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] γ) z_t =
            x024CuspForm (γ • z_t) * (UpperHalfPlane.denom γ z_t) ^ (-2 : ℤ) := by
          rw [ModularForm.SL_slash_apply]
        rw [hw_eq, hdenom_γ] at hsl
        have hpow : (-(((D : ℂ) * (w_t : ℂ) - (B : ℂ))⁻¹)) ^ (-2 : ℤ) =
            ((D : ℂ) * (w_t : ℂ) - (B : ℂ)) ^ 2 := by
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, neg_sq, inv_pow, inv_inv]
        rw [hpow] at hsl
        rw [hsl, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hDw_ne), mul_one]
      have hnorm_fw : ‖x024CuspForm w_t‖ ≤ r_tol' / ((D : ℝ) ^ 2 * (yFn ε) ^ 2) := by
        rw [hfw, norm_mul, norm_inv, norm_pow]
        have hden_pos : 0 < (D : ℝ) ^ 2 * (yFn ε) ^ 2 := mul_pos hD2_pos (sq_pos_of_pos hyε)
        calc ‖((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] γ) z_t‖ * (‖(D : ℂ) * (w_t : ℂ) - (B : ℂ)‖ ^ 2)⁻¹
            ≤ r_tol' * ((D : ℝ) ^ 2 * (yFn ε) ^ 2)⁻¹ := by
              refine mul_le_mul hslash_lt.le ?_ (by positivity) hη'_pos.le
              exact inv_anti₀ hden_pos hDw_norm_ge
          _ = r_tol' / ((D : ℝ) ^ 2 * (yFn ε) ^ 2) := div_eq_mul_inv _ _
      have h2pi_norm : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [norm_mul, norm_mul (2 * (Real.pi : ℂ) * I), h2pi_norm,
        Complex.norm_real, Real.norm_eq_abs]
      have habs_seg : |((C : ℝ) / (D : ℝ)) * ε * yFn ε| =
          |(C : ℝ)| / |(D : ℝ)| * ε * yFn ε := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hε_pos, abs_of_pos hyε]
      rw [habs_seg]
      dsimp [M_bound]
      have hfac : 0 ≤ (2 * Real.pi) * (|(C : ℝ)| / |(D : ℝ)| * ε * yFn ε) := by positivity
      calc 2 * Real.pi * ‖x024CuspForm w_t‖ * (|(C : ℝ)| / |(D : ℝ)| * ε * yFn ε)
          = (2 * Real.pi) * (|(C : ℝ)| / |(D : ℝ)| * ε * yFn ε) * ‖x024CuspForm w_t‖ := by ring
        _ ≤ (2 * Real.pi) * (|(C : ℝ)| / |(D : ℝ)| * ε * yFn ε) *
              (r_tol' / ((D : ℝ) ^ 2 * (yFn ε) ^ 2)) :=
            mul_le_mul_of_nonneg_left hnorm_fw hfac
    have hmvt : ‖G24 (seg 1) - G24 (seg 0)‖ ≤ M_bound * ‖(1 : ℝ) - 0‖ := by
      refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ G24 (seg s))
        (f' := fun s : ℝ ↦ deriv (fun u : ℝ ↦ G24 (seg u)) s)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_) ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩
      · obtain ⟨f', hf', _⟩ := hderiv_bound s hs
        rw [hf'.deriv]
        exact hf'.hasDerivWithinAt
      · obtain ⟨f', hf', hle⟩ := hderiv_bound s hs
        rwa [hf'.deriv]
    rw [sub_zero, norm_one, mul_one] at hmvt
    have hM_le : M_bound ≤ K_const * r_tol' := by
      dsimp [M_bound, K_const, yFn]
      have hy_ne : yFn ε ≠ 0 := hyε.ne'
      have habsD_ne : |(D : ℝ)| ≠ 0 := abs_ne_zero.mpr hDr_ne
      have habsD_sq : |(D : ℝ)| ^ 2 = (D : ℝ) ^ 2 := sq_abs (D : ℝ)
      have hrewrite : (2 * Real.pi) * (|(C : ℝ)| / |(D : ℝ)| * ε * yFn ε) *
          (r_tol' / ((D : ℝ) ^ 2 * (yFn ε) ^ 2)) =
          (2 * Real.pi) * (|(C : ℝ)| * (ε / yFn ε) / |(D : ℝ)| ^ 3) * r_tol' := by
        rw [← habsD_sq]
        field_simp [hy_ne, habsD_ne]
      rw [hrewrite]
      have hdiv_y : ε / yFn ε = (D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2 := by
        dsimp [yFn]
        have hden_pos : (D : ℝ) ^ 2 + (C : ℝ) ^ 2 * ε ^ 2 ≠ 0 := by positivity
        field_simp [hε_pos.ne', hden_pos]
      rw [hdiv_y]
      refine mul_le_mul_of_nonneg_right ?_ hη'_pos.le
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε_pos, hε_le1]
      nlinarith [mul_le_mul_of_nonneg_left hε2 (sq_nonneg (C : ℝ))]
    have hK_lt : K_const * r_tol' < r_tol := by
      dsimp [r_tol']
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt (hmvt.trans hM_le) hK_lt

/-- **`Γ₀(24)` Period-Cocycle Constancy on `ℍ`**:
For every `γ ∈ Γ₀(24)` and `z₁, z₂ ∈ ℍ`, `G₂₄(γ • z₁) - G₂₄(γ • z₂) = G₂₄(z₁) - G₂₄(z₂)`. -/
theorem G24_gamma0_sub_eq {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 24) (z₁ z₂ : ℍ) :
    G24 ((γ • z₁ : ℍ) : ℂ) - G24 ((γ • z₂ : ℍ) : ℂ) =
      G24 (z₁ : ℂ) - G24 (z₂ : ℂ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap
  let c : ℂ := (γ 1 0 : ℂ)
  let d : ℂ := (γ 1 1 : ℂ)
  let a : ℂ := (γ 0 0 : ℂ)
  let b : ℂ := (γ 0 1 : ℂ)
  have hdet_c : a * d - b * c = 1 := by
    have hd := γ.prop; rw [Matrix.det_fin_two] at hd
    dsimp [a, b, c, d]; exact_mod_cast hd
  let mob : ℂ → ℂ := fun w ↦ (a * w + b) / (c * w + d)
  let H : ℂ → ℂ := fun w ↦ G24 (mob w) - G24 w
  have hmob_eq : ∀ z : ℍ, mob (z : ℂ) = ((γ • z : ℍ) : ℂ) := fun z ↦
    (sl2_coe_smul γ z).symm
  have hden_ne : ∀ w ∈ U, c * w + d ≠ 0 := by
    intro w hw
    have : c * w + d = UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (⟨w, hw⟩ : ℍ) := by
      simp [UpperHalfPlane.denom, c, d]
    rw [this]
    exact UpperHalfPlane.denom_ne_zero _ (⟨w, hw⟩ : ℍ)
  have hH_deriv : ∀ w ∈ U, HasDerivAt H 0 w := by
    intro w hw
    let z_w : ℍ := ⟨w, hw⟩
    have hcw : c * w + d ≠ 0 := hden_ne w hw
    have hmob_im : 0 < (mob w).im := by
      rw [hmob_eq z_w]; exact (γ • z_w).im_pos
    have hmob_d : HasDerivAt mob ((c * w + d) ^ 2)⁻¹ w := by
      have hnum : HasDerivAt (fun u : ℂ ↦ a * u + b) a w := by
        simpa using ((hasDerivAt_id' w).const_mul a).add_const b
      have hden : HasDerivAt (fun u : ℂ ↦ c * u + d) c w := by
        simpa using ((hasDerivAt_id' w).const_mul c).add_const d
      refine (hnum.div hden hcw).congr_deriv ?_
      field_simp [hcw]
      linear_combination hdet_c
    have hG_mob := (hasDerivAt_G24 hmob_im).comp w hmob_d
    have hG_w := hasDerivAt_G24 hw
    refine (hG_mob.sub hG_w).congr_deriv ?_
    have htau_eq : (⟨mob w, hmob_im⟩ : ℍ) = γ • z_w := by
      ext; exact hmob_eq z_w
    rw [htau_eq]
    have hγ_mem_GL : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ gamma0GL 24 := ⟨γ, hγ, rfl⟩
    have hslash_eq : ((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] γ) z_w = x024CuspForm z_w := by
      have h1 := x024CuspForm.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ) hγ_mem_GL
      exact congrFun h1 z_w
    rw [ModularForm.SL_slash_apply] at hslash_eq
    have hden_eq : UpperHalfPlane.denom γ z_w = c * w + d := by
      simp [UpperHalfPlane.denom, c, d, z_w]
    rw [hden_eq, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast] at hslash_eq
    rw [mul_assoc, hslash_eq, sub_self]
  have hH_diff : DifferentiableOn ℂ H U := fun w hw ↦
    (hH_deriv w hw).differentiableAt.differentiableWithinAt
  have hconst : H (z₁ : ℂ) = H (z₂ : ℂ) := by
    refine hU_conv.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hH_diff (fun w hw ↦ ?_)
      z₁.im_pos z₂.im_pos
    rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hw) (hH_deriv w hw).differentiableAt,
      (hH_deriv w hw).hasFDerivAt.fderiv]
    ext
    simp
  dsimp [H] at hconst
  rw [hmob_eq z₁, hmob_eq z₂] at hconst
  linear_combination hconst

/-- Complex modular symbol `{g(∞), g(0)} = cuspLimit (g 0 1) (g 1 1) - cuspLimit (g 0 0) (g 1 0)`. -/
def modSymCpx (g : SL(2, ℤ)) : ℂ :=
  cuspLimit (g 0 1) (g 1 1) - cuspLimit (g 0 0) (g 1 0)

/-- Real modular symbol `modSym g = Re(modSymCpx g)`. -/
def modSym (g : SL(2, ℤ)) : ℝ :=
  (modSymCpx g).re

/-- **`Γ₀(24)`-Left-Invariance of `modSymCpx` and `modSym`**:
For every `γ ∈ Γ₀(24)` and `g ∈ SL(2, ℤ)`, `modSymCpx (γ * g) = modSymCpx g` and
`modSym (γ * g) = modSym g`. -/
theorem modSymCpx_gamma0_mul {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 24)
    (g : SL(2, ℤ)) :
    modSymCpx (γ * g) = modSymCpx g := by
  have hcolS : ∀ m : SL(2, ℤ),
      cuspLimit ((m * matS) 0 1) ((m * matS) 1 1) = cuspLimit (m 0 0) (m 1 0) := by
    intro m
    have h01 : (m * matS) 0 1 = -m 0 0 := by
      change (m.1 * matS.1) 0 1 = -m.1 0 0
      simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (m * matS) 1 1 = -m 1 0 := by
      change (m.1 * matS.1) 1 1 = -m.1 1 0
      simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h01, h11, cuspLimit_neg_neg]
  have ht1 := (tendsto_G24_smul_imagAxis (γ * g)).sub (tendsto_G24_smul_imagAxis (γ * g * matS))
  have ht2 := (tendsto_G24_smul_imagAxis g).sub (tendsto_G24_smul_imagAxis (g * matS))
  rw [hcolS (γ * g)] at ht1
  rw [hcolS g] at ht2
  refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε _
  let z₀ : ℍ := UpperHalfPlane.ofComplex (I * (ε : ℂ))
  have h1 : (γ * g) • z₀ = γ • (g • z₀) := mul_smul γ g z₀
  have h2 : (γ * g * matS) • z₀ = γ • ((g * matS) • z₀) := by
    rw [mul_assoc, mul_smul]
  rw [h1, h2]
  exact (G24_gamma0_sub_eq hγ (g • z₀) ((g * matS) • z₀)).symm

theorem modSym_gamma0_mul {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 24)
    (g : SL(2, ℤ)) :
    modSym (γ * g) = modSym g := by
  unfold modSym
  rw [modSymCpx_gamma0_mul hγ g]

/-- `modSym g` depends only on the projective bottom row `[g 1 0 : g 1 1] ∈ ℙ¹(ℤ/24ℤ)`. -/
theorem modSym_eq_of_projEquiv {g₁ g₂ : SL(2, ℤ)} {u : (ZMod 24)ˣ}
    (hc : (g₁ 1 0 : ZMod 24) = (u : ZMod 24) * (g₂ 1 0 : ZMod 24))
    (hd : (g₁ 1 1 : ZMod 24) = (u : ZMod 24) * (g₂ 1 1 : ZMod 24)) :
    modSym g₁ = modSym g₂ := by
  let γ : SL(2, ℤ) := g₁ * g₂⁻¹
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 24 := by
    rw [CongruenceSubgroup.Gamma0_mem]
    have hdet : g₂ 0 0 * g₂ 1 1 - g₂ 0 1 * g₂ 1 0 = 1 := by
      have := g₂.prop; rwa [Matrix.det_fin_two] at this
    let M₂ : SL(2, ℤ) :=
      ⟨!![g₂ 1 1, -g₂ 0 1; -g₂ 1 0, g₂ 0 0], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith⟩
    have hm : g₂ * M₂ = 1 := by
      ext i j
      change (g₂.1 * M₂.1) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
      fin_cases i <;> fin_cases j <;>
        simp [M₂, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    have heq : g₂⁻¹ = M₂ := mul_eq_one_iff_inv_eq.mp hm
    have h10 : γ 1 0 = g₁ 1 0 * g₂ 1 1 - g₁ 1 1 * g₂ 1 0 := by
      change (g₁.1 * (g₂⁻¹).1) 1 0 = _
      rw [heq]
      simp [M₂, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    change (γ 1 0 : ZMod 24) = 0
    rw [h10]
    push_cast
    rw [hc, hd]
    ring
  have hg1 : g₁ = γ * g₂ := by simp [γ]
  rw [hg1, modSym_gamma0_mul hγ g₂]

/-- Manin `2`-term relation `modSym g + modSym (g * matS) = 0`. -/
theorem modSym_mul_S (g : SL(2, ℤ)) : modSym g + modSym (g * matS) = 0 := by
  unfold modSym modSymCpx
  have h00 : (g * matS) 0 0 = g 0 1 := by
    change (g.1 * matS.1) 0 0 = g.1 0 1; simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (g * matS) 0 1 = -g 0 0 := by
    change (g.1 * matS.1) 0 1 = -g.1 0 0; simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (g * matS) 1 0 = g 1 1 := by
    change (g.1 * matS.1) 1 0 = g.1 1 1; simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (g * matS) 1 1 = -g 1 0 := by
    change (g.1 * matS.1) 1 1 = -g.1 1 0; simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h01, h10, h11, cuspLimit_neg_neg]
  simp

/-- Manin `3`-term relation `modSym g + modSym (g * matU) + modSym (g * (matU * matU)) = 0`. -/
theorem modSym_mul_U (g : SL(2, ℤ)) :
    modSym g + modSym (g * matU) + modSym (g * (matU * matU)) = 0 := by
  unfold modSym modSymCpx
  have hU_00 : (g * matU) 0 0 = g 0 1 := by
    change (g.1 * matU.1) 0 0 = g.1 0 1; simp [matU, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_01 : (g * matU) 0 1 = -(g 0 0 + g 0 1) := by
    change (g.1 * matU.1) 0 1 = -(g.1 0 0 + g.1 0 1)
    simp [matU, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hU_10 : (g * matU) 1 0 = g 1 1 := by
    change (g.1 * matU.1) 1 0 = g.1 1 1; simp [matU, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_11 : (g * matU) 1 1 = -(g 1 0 + g 1 1) := by
    change (g.1 * matU.1) 1 1 = -(g.1 1 0 + g.1 1 1)
    simp [matU, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hU2 : (matU * matU).1 = !![-1, 1; -1, 0] := by decide
  have hU2_00 : (g * (matU * matU)) 0 0 = -(g 0 0 + g 0 1) := by
    change (g.1 * (matU * matU).1) 0 0 = -(g.1 0 0 + g.1 0 1)
    rw [hU2]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hU2_01 : (g * (matU * matU)) 0 1 = g 0 0 := by
    change (g.1 * (matU * matU).1) 0 1 = g.1 0 0
    rw [hU2]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hU2_10 : (g * (matU * matU)) 1 0 = -(g 1 0 + g 1 1) := by
    change (g.1 * (matU * matU).1) 1 0 = -(g.1 1 0 + g.1 1 1)
    rw [hU2]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hU2_11 : (g * (matU * matU)) 1 1 = g 1 0 := by
    change (g.1 * (matU * matU).1) 1 1 = g.1 1 0
    rw [hU2]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hU_00, hU_01, hU_10, hU_11, hU2_00, hU2_01, hU2_10, hU2_11]
  simp only [Complex.sub_re]
  ring

/-- Real-part reflection symmetry `modSym (conjJ g) = modSym g`. -/
theorem modSym_conjJ (g : SL(2, ℤ)) : modSym (conjJ g) = modSym g := by
  unfold modSym modSymCpx
  have h00 : (conjJ g) 0 0 = g 0 0 := by rfl
  have h01 : (conjJ g) 0 1 = -g 0 1 := by rfl
  have h10 : (conjJ g) 1 0 = -g 1 0 := by rfl
  have h11 : (conjJ g) 1 1 = g 1 1 := by rfl
  rw [h00, h01, h10, h11]
  simp only [Complex.sub_re]
  rw [cuspLimit_neg_left_re (g 0 1) (g 1 1),
    ← cuspLimit_neg_neg (g 0 0) (-g 1 0), neg_neg, cuspLimit_neg_left_re (g 0 0) (g 1 0)]

/-- Normalization at the identity matrix `1 ∈ SL(2, ℤ)`:
`modSym 1 = (1 / 8 : ℝ) * realPeriod x024Curve`. -/
theorem modSym_one : modSym 1 = (1 / 8 : ℝ) * realPeriod x024Curve := by
  unfold modSym modSymCpx
  have h00 : (1 : SL(2, ℤ)) 0 0 = 1 := rfl
  have h01 : (1 : SL(2, ℤ)) 0 1 = 0 := rfl
  have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
  have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
  rw [h00, h01, h10, h11, cuspLimit_zero_denom, sub_zero,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, cuspLimit_of_pos 0 Nat.one_pos,
    phiCusp_zero 1 Nat.one_pos, modularHasseWeilL_x024CuspForm_one]
  simp

end PrimitiveAndCuspLimits

/-! ## Section 2: Pointwise and Shifted-Period Hecke `T_ℓ` Identity for Primes `ℓ ≥ 5` -/

section HeckePeriodIdentity

private theorem sum_exp_div_prime {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) :
    (∑ k : Fin ℓ, Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (k.val : ℂ) / (ℓ : ℂ))) =
      if ℓ ∣ n then (ℓ : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) / (ℓ : ℂ))
  have hrew : (∑ k : Fin ℓ,
      Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (k.val : ℂ) / (ℓ : ℂ))) =
      ∑ k ∈ Finset.range ℓ, ζ ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (k : ℂ) / (ℓ : ℂ))) ℓ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hrew]
  by_cases hdvd : ℓ ∣ n
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
      have harg : 2 * (Real.pi : ℂ) * I * (((ℓ * m : ℕ) : ℂ)) / (ℓ : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        push_cast; field_simp [hℓ_ne]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
      have hpi_ne : 2 * (Real.pi : ℂ) * I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hnc : (n : ℂ) = (m : ℂ) * (ℓ : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        have := congrArg (· * (ℓ : ℂ)) hm
        rw [div_mul_cancel₀ _ hℓ_ne] at this
        linear_combination this
      have hnz : (n : ℤ) = (ℓ : ℤ) * m := by
        have : (n : ℤ) = m * (ℓ : ℤ) := by exact_mod_cast hnc
        linarith
      exact hdvd (Int.natCast_dvd_natCast.mp ⟨m, hnz⟩)
    have hζ_pow : ζ ^ ℓ = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
      have harg : (ℓ : ℂ) * (2 * (Real.pi : ℂ) * I * (n : ℂ) / (ℓ : ℂ)) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        field_simp [hℓ_ne]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

private theorem x024An_hecke_recurrence_all {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3)
    (m : ℕ) :
    x024An (ℓ * m) + (if ℓ ∣ m then (ℓ : ℤ) * x024An (m / ℓ) else 0) =
      x024An ℓ * x024An m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [x024An_zero]
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    let k : ℕ := padicValNat ℓ m
    have hpow_dvd : ℓ ^ k ∣ m := pow_padicValNat_dvd
    obtain ⟨t, ht⟩ := hpow_dvd
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · simp at ht; omega
      · exact h
    have hnot_dvd_t : ¬ (ℓ ∣ t) := by
      intro hd
      obtain ⟨s, rfl⟩ := hd
      have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at ht; omega
      have h1 : padicValNat ℓ (ℓ ^ k * (ℓ * s)) = k + 1 + padicValNat ℓ s := by
        rw [padicValNat.mul (pow_ne_zero k hℓ.ne_zero) (mul_ne_zero hℓ.ne_zero hs_ne),
          padicValNat.prime_pow, padicValNat.mul hℓ.ne_zero hs_ne, padicValNat.self hℓ.one_lt,
          add_assoc, add_comm 1]
      have hk_def : k = padicValNat ℓ m := rfl
      rw [ht, h1] at hk_def
      omega
    have hcop_t : ∀ r : ℕ, Nat.Coprime (ℓ ^ r) t := fun r ↦
      (hℓ.coprime_iff_not_dvd.mpr hnot_dvd_t).pow_left r
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hm_eq : m = t := by rw [ht, hk0, pow_zero, one_mul]
      rw [hm_eq]
      simp only [hnot_dvd_t, ↓reduceIte, add_zero]
      exact x024An_mul_of_coprime (hℓ.coprime_iff_not_dvd.mpr hnot_dvd_t)
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hdvd_m : ℓ ∣ m := by
        rw [ht, hj, pow_succ']; exact ⟨ℓ ^ j * t, by ring⟩
      have hdiv_m : m / ℓ = ℓ ^ j * t := by
        rw [ht, hj, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hℓ.pos]
      have hmul_m : ℓ * m = ℓ ^ (j + 2) * t := by
        rw [ht, hj]; ring
      simp only [hdvd_m, ↓reduceIte]
      rw [hdiv_m, hmul_m, ht, hj,
        x024An_mul_of_coprime (hcop_t (j + 2)),
        x024An_mul_of_coprime (hcop_t j),
        x024An_mul_of_coprime (hcop_t (j + 1)),
        x024An_prime_pow_succ_succ hℓ hℓ2 hℓ3 j]
      ring

private theorem hasSum_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun n : ℕ ↦ ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s' hj ih =>
    have h1 : HasSum (f j) (a j) := hf j (Finset.mem_insert_self j s')
    have h2 : HasSum (fun n ↦ ∑ i ∈ s', f i n) (∑ i ∈ s', a i) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hj] using h1.add h2

/-- Pointwise Hecke `T_ℓ` eigenform equation on `ℍ` for `x024CuspForm` at every prime `ℓ ≥ 5`. -/
theorem x024CuspForm_hecke_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (τ : ℍ) :
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ.pos
    have him_mul : 0 < ((ℓ : ℂ) * (τ : ℂ)).im := by
      have : ((ℓ : ℂ) * (τ : ℂ)).im = (ℓ : ℝ) * τ.im := by simp [Complex.mul_im]
      rw [this]; exact mul_pos hℓ_pos τ.im_pos
    have him_div : ∀ k : Fin ℓ, 0 < (((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ)).im := fun k ↦ by
      have : (((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ)).im = τ.im / (ℓ : ℝ) := by
        have hdiv : ((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ) =
            ((τ : ℂ) + ((k.val : ℝ) : ℂ)) / ((ℓ : ℝ) : ℂ) := by push_cast; rfl
        rw [hdiv, Complex.div_ofReal_im]
        simp
      rw [this]; exact div_pos τ.im_pos hℓ_pos
    (ℓ : ℂ) * x024CuspForm ⟨(ℓ : ℂ) * (τ : ℂ), him_mul⟩ +
      ((ℓ : ℂ)⁻¹) * (∑ k : Fin ℓ, x024CuspForm ⟨((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ), him_div k⟩) =
      (x024An ℓ : ℂ) * x024CuspForm τ := by
  intro hℓ_pos him_mul him_div
  let q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
  let q_root : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / (ℓ : ℂ))
  have hsum_base := ModularForm.hasSum_qExpansion (f := x024CuspForm) zero_lt_one
    (one_mem_strictPeriods_gamma0GL 24) τ
  have hsum_mul_raw := ModularForm.hasSum_qExpansion (f := x024CuspForm) zero_lt_one
    (one_mem_strictPeriods_gamma0GL 24) ⟨(ℓ : ℂ) * (τ : ℂ), him_mul⟩
  have hsum_div_raw : ∀ k : Fin ℓ,
      HasSum (fun n : ℕ ↦ (x024An n : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (k.val : ℂ) / (ℓ : ℂ)) * q_root ^ n))
        (x024CuspForm ⟨((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ), him_div k⟩) := by
    intro k
    have hs := ModularForm.hasSum_qExpansion (f := x024CuspForm) zero_lt_one
      (one_mem_strictPeriods_gamma0GL 24) ⟨((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ), him_div k⟩
    refine hs.congr_fun fun n ↦ ?_
    rw [qExpansion_x024CuspForm_coeff n]
    congr 1
    unfold Function.Periodic.qParam q_root
    simp only [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    rw [← Complex.exp_add]
    congr 1
    have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    field_simp [hℓ_ne]
    ring
  have hsum_div_avg :
      HasSum (fun n : ℕ ↦ (if ℓ ∣ n then (x024An n : ℂ) * q_root ^ n else 0))
        (((ℓ : ℂ)⁻¹) *
          ∑ k : Fin ℓ, x024CuspForm ⟨((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ), him_div k⟩) := by
    have hfin := hasSum_finset_sum (Finset.univ : Finset (Fin ℓ))
      (fun k _ ↦ hsum_div_raw k)
    have hscaled := hfin.mul_left ((ℓ : ℂ)⁻¹)
    refine (hscaled.congr_fun fun n ↦ ?_)
    symm
    have hpull : (∑ k : Fin ℓ,
        ((ℓ : ℂ)⁻¹) * ((x024An n : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (k.val : ℂ) / (ℓ : ℂ)) * q_root ^ n))) =
        ((ℓ : ℂ)⁻¹) *
          (∑ k : Fin ℓ, Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (k.val : ℂ) / (ℓ : ℂ))) *
          ((x024An n : ℂ) * q_root ^ n) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.mul_sum, hpull, sum_exp_div_prime hℓ.pos n]
    have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    split_ifs with hdvd
    · rw [inv_mul_cancel₀ hℓ_ne, one_mul]
    · simp
  have hinj : Function.Injective (fun m : ℕ ↦ ℓ * m) :=
    mul_right_injective₀ hℓ.ne_zero
  have hsum_div_m :
      HasSum (fun m : ℕ ↦ (x024An (ℓ * m) : ℂ) * q ^ m)
        (((ℓ : ℂ)⁻¹) *
          ∑ k : Fin ℓ, x024CuspForm ⟨((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ), him_div k⟩) := by
    have hcomp : HasSum
        ((fun n : ℕ ↦ if ℓ ∣ n then (x024An n : ℂ) * q_root ^ n else 0) ∘ (fun m : ℕ ↦ ℓ * m))
        (((ℓ : ℂ)⁻¹) *
          ∑ k : Fin ℓ, x024CuspForm ⟨((τ : ℂ) + (k.val : ℂ)) / (ℓ : ℂ), him_div k⟩) := by
      refine (hinj.hasSum_iff ?_).mpr hsum_div_avg
      intro n hn
      have hndvd : ¬ (ℓ ∣ n) := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
      simp [hndvd]
    refine hcomp.congr_fun fun m ↦ ?_
    dsimp [Function.comp_apply]
    have hdvd_lm : ℓ ∣ ℓ * m := ⟨m, rfl⟩
    simp only [hdvd_lm, ↓reduceIte]
    congr 1
    dsimp [q_root, q, Function.Periodic.qParam]
    simp only [div_one, ← Complex.exp_nat_mul]
    congr 1
    have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    push_cast
    field_simp [hℓ_ne]
  have hsum_mul_d :
      HasSum (fun d : ℕ ↦ ((ℓ : ℂ) * (x024An d : ℂ)) * q ^ (ℓ * d))
        ((ℓ : ℂ) * x024CuspForm ⟨(ℓ : ℂ) * (τ : ℂ), him_mul⟩) := by
    refine (hsum_mul_raw.mul_left (ℓ : ℂ)).congr_fun fun d ↦ ?_
    rw [qExpansion_x024CuspForm_coeff d]
    have hqp : Function.Periodic.qParam 1 ((⟨(ℓ : ℂ) * (τ : ℂ), him_mul⟩ : ℍ) : ℂ) ^ d =
        q ^ (ℓ * d) := by
      dsimp [q, Function.Periodic.qParam]
      simp only [div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hqp]; ring
  have hsum_mul_m :
      HasSum (fun m : ℕ ↦ (if ℓ ∣ m then (ℓ : ℂ) * (x024An (m / ℓ) : ℂ) else 0) * q ^ m)
        ((ℓ : ℂ) * x024CuspForm ⟨(ℓ : ℂ) * (τ : ℂ), him_mul⟩) := by
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro m hm
      have hndvd : ¬ (ℓ ∣ m) := fun ⟨d, hd⟩ ↦ hm ⟨d, hd.symm⟩
      simp [hndvd]
    · refine hsum_mul_d.congr_fun fun d ↦ ?_
      dsimp [Function.comp_apply]
      have hdvd_ld : ℓ ∣ ℓ * d := ⟨d, rfl⟩
      simp only [hdvd_ld, ↓reduceIte, Nat.mul_div_cancel_left d hℓ.pos]
  have hsum_lhs := hsum_mul_m.add hsum_div_m
  have hsum_rhs :
      HasSum (fun m : ℕ ↦ ((x024An ℓ : ℂ) * (x024An m : ℂ)) * q ^ m)
        ((x024An ℓ : ℂ) * x024CuspForm τ) := by
    refine (hsum_base.mul_left (x024An ℓ : ℂ)).congr_fun fun m ↦ ?_
    rw [qExpansion_x024CuspForm_coeff m]
    dsimp [q]
    ring
  refine hsum_lhs.unique (hsum_rhs.congr_fun fun m ↦ ?_)
  have hrec := congrArg (Int.cast : ℤ → ℂ) (x024An_hecke_recurrence_all hℓ hℓ2 hℓ3 m)
  push_cast at hrec
  split_ifs at hrec ⊢ with hdvd
  · linear_combination q ^ m * hrec
  · linear_combination q ^ m * hrec

/-- **Shifted-Period Hecke `T_ℓ` Identity (`ℓ` prime, `ℓ ≥ 5`)**:
For every prime `ℓ` (`ℓ ≠ 2`, `ℓ ≠ 3`), `b : ℤ`, and `r : ℕ` (`hr : 0 < r`),
`phiCusp (ℓ * b) r hr + ∑ k : Fin ℓ, phiCusp (b + k * r) (ℓ * r) _ = x024An ℓ * phiCusp b r hr`. -/
theorem phiCusp_hecke_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3)
    (b : ℤ) (r : ℕ) (hr : 0 < r) :
    phiCusp ((ℓ : ℤ) * b) r hr +
      (∑ k : Fin ℓ, phiCusp (b + (k.val : ℤ) * (r : ℤ)) (ℓ * r) (Nat.mul_pos hℓ.pos hr)) =
      (x024An ℓ : ℂ) * phiCusp b r hr := by
  have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ.pos
  let f_base : ℝ → ℂ := fun u ↦
    x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (I * (u : ℂ)))
  let f_mul : ℝ → ℂ := fun u ↦
    x024CuspForm (shiftGL ((ℓ : ℤ) * b) r • UpperHalfPlane.ofComplex (I * (u : ℂ)))
  let f_div : Fin ℓ → ℝ → ℂ := fun k u ↦
    x024CuspForm (shiftGL (b + (k.val : ℤ) * (r : ℤ)) (ℓ * r) •
      UpperHalfPlane.ofComplex (I * (u : ℂ)))
  have hint_mul_raw : IntegrableOn f_mul (Set.Ioi (0 : ℝ)) :=
    integrableOn_shift_x024CuspForm ((ℓ : ℤ) * b) r hr
  have hint_div_raw : ∀ k : Fin ℓ, IntegrableOn (f_div k) (Set.Ioi (0 : ℝ)) := fun k ↦
    integrableOn_shift_x024CuspForm (b + (k.val : ℤ) * (r : ℤ)) (ℓ * r) (Nat.mul_pos hℓ.pos hr)
  have h_resc_mul :
      (∫ u : ℝ in Set.Ioi (0 : ℝ), (ℓ : ℂ) * f_mul ((ℓ : ℝ) * u)) =
        ∫ v : ℝ in Set.Ioi (0 : ℝ), f_mul v := by
    rw [MeasureTheory.integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi f_mul (0 : ℝ) hℓ_r
    rw [mul_zero] at hcomp
    rw [hcomp, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero), one_mul]
  have h_resc_div : ∀ k : Fin ℓ,
      (∫ u : ℝ in Set.Ioi (0 : ℝ), ((ℓ : ℂ)⁻¹) * f_div k (((ℓ : ℝ)⁻¹) * u)) =
        ∫ v : ℝ in Set.Ioi (0 : ℝ), f_div k v := by
    intro k
    rw [MeasureTheory.integral_const_mul]
    have hinv_pos : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.mpr hℓ_r
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (f_div k) (0 : ℝ) hinv_pos
    rw [mul_zero, inv_inv] at hcomp
    rw [hcomp, Complex.real_smul, Complex.ofReal_natCast,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero), one_mul]
  have hint_mul_scaled :
      IntegrableOn (fun u : ℝ ↦ (ℓ : ℂ) * f_mul ((ℓ : ℝ) * u)) (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ f_mul ((ℓ : ℝ) * u)) (Set.Ioi (0 : ℝ)) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff f_mul (0 : ℝ) hℓ_r).mpr
        (by simpa using hint_mul_raw)
    exact h1.const_mul (ℓ : ℂ)
  have hint_div_scaled : ∀ k : Fin ℓ,
      IntegrableOn (fun u : ℝ ↦ ((ℓ : ℂ)⁻¹) * f_div k (((ℓ : ℝ)⁻¹) * u)) (Set.Ioi (0 : ℝ)) := by
    intro k
    have hinv_pos : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.mpr hℓ_r
    have h1 : IntegrableOn (fun u : ℝ ↦ f_div k (((ℓ : ℝ)⁻¹) * u)) (Set.Ioi (0 : ℝ)) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (f_div k) (0 : ℝ) hinv_pos).mpr
        (by simpa using hint_div_raw k)
    exact h1.const_mul ((ℓ : ℂ)⁻¹)
  have hpoint : ∀ u ∈ Set.Ioi (0 : ℝ),
      (ℓ : ℂ) * f_mul ((ℓ : ℝ) * u) +
        (∑ k : Fin ℓ, ((ℓ : ℂ)⁻¹) * f_div k (((ℓ : ℝ)⁻¹) * u)) =
        (x024An ℓ : ℂ) * f_base u := by
    intro u hu
    simp only [Set.mem_Ioi] at hu
    let τ : ℍ := shiftGL b r • UpperHalfPlane.ofComplex (I * (u : ℂ))
    have hhecke := x024CuspForm_hecke_prime hℓ hℓ2 hℓ3 τ
    rw [← Finset.mul_sum]
    refine Eq.trans ?_ hhecke
    congr 1
    · congr 1
      dsimp [f_mul, τ]
      congr 1
      ext
      rw [shiftGL_smul_coe, coe_ofComplex_I_mul (mul_pos hℓ_r hu)]
      change _ = (ℓ : ℂ) * ((shiftGL b r • UpperHalfPlane.ofComplex (I * (u : ℂ)) : ℍ) : ℂ)
      rw [shiftGL_smul_coe, coe_ofComplex_I_mul hu]
      push_cast
      ring
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [f_div, τ]
      congr 1
      ext
      have hinv_u : 0 < (ℓ : ℝ)⁻¹ * u := mul_pos (inv_pos.mpr hℓ_r) hu
      rw [shiftGL_smul_coe, coe_ofComplex_I_mul hinv_u]
      change _ =
        (((shiftGL b r • UpperHalfPlane.ofComplex (I * (u : ℂ)) : ℍ) : ℂ) + (k.val : ℂ)) / (ℓ : ℂ)
      rw [shiftGL_smul_coe, coe_ofComplex_I_mul hu]
      have hℓ_ne_c : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      have hr_ne_c : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      push_cast
      field_simp [hℓ_ne_c, hr_ne_c]
      ring
  have hint_eq :
      (∫ u : ℝ in Set.Ioi (0 : ℝ), f_mul u) +
        (∑ k : Fin ℓ, ∫ u : ℝ in Set.Ioi (0 : ℝ), f_div k u) =
        (x024An ℓ : ℂ) * ∫ u : ℝ in Set.Ioi (0 : ℝ), f_base u := by
    rw [← h_resc_mul]
    have hsum_resc : (∑ k : Fin ℓ, ∫ u : ℝ in Set.Ioi (0 : ℝ), f_div k u) =
        ∫ u : ℝ in Set.Ioi (0 : ℝ), ∑ k : Fin ℓ, ((ℓ : ℂ)⁻¹) * f_div k (((ℓ : ℝ)⁻¹) * u) := by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ hint_div_scaled k)]
      exact Finset.sum_congr rfl fun k _ ↦ (h_resc_div k).symm
    have hint_sum : IntegrableOn
        (fun u : ℝ ↦ ∑ k : Fin ℓ, ((ℓ : ℂ)⁻¹) * f_div k (((ℓ : ℝ)⁻¹) * u)) (Set.Ioi (0 : ℝ)) :=
      MeasureTheory.integrable_finsetSum Finset.univ (fun k _ ↦ hint_div_scaled k)
    rw [hsum_resc, ← MeasureTheory.integral_add hint_mul_scaled hint_sum,
      ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint
  rw [phiCusp_eq_period_integral ((ℓ : ℤ) * b) r hr,
    phiCusp_eq_period_integral b r hr]
  have hsum_phi :
      (∑ k : Fin ℓ, phiCusp (b + (k.val : ℤ) * (r : ℤ)) (ℓ * r) (Nat.mul_pos hℓ.pos hr)) =
        (2 * (Real.pi : ℂ)) * ∑ k : Fin ℓ, ∫ u : ℝ in Set.Ioi (0 : ℝ), f_div k u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact phiCusp_eq_period_integral _ _ _
  rw [hsum_phi]
  change (2 * (Real.pi : ℂ)) * (∫ u : ℝ in Set.Ioi (0 : ℝ), f_mul u) +
      (2 * (Real.pi : ℂ)) * (∑ k : Fin ℓ, ∫ u : ℝ in Set.Ioi (0 : ℝ), f_div k u) =
    (x024An ℓ : ℂ) * ((2 * (Real.pi : ℂ)) * ∫ u : ℝ in Set.Ioi (0 : ℝ), f_base u)
  linear_combination (2 * (Real.pi : ℂ)) * hint_eq

end HeckePeriodIdentity

/-! ## Section 3: `48`-Coset `ℙ¹(ℤ/24ℤ)` Modular-Symbol Table, `maninPhi`, and Mod-`4` Cusp Potential -/

section ManinTableAndModFourPotential

def cosetAPacked : ℕ := 0x413d43414141413f413f3f3f413f413f413f3f3f3f3f3f40404040404040404040404040404040404040404040404041
def cosetBPacked : ℕ := 0x403e41404140413f403b3c3d423e413f403a3b3c3d3e3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f40
def cosetCPacked : ℕ := 0x4c4848484646444444434343434343434342424242424241414141414141414141414141414141414141414141414140
def cosetDPacked : ℕ := 0x4145434147414543414e4b4847454442414b494745434157565554535251504f4e4d4c4b4a4948474645444342414041
def maninValPacked : ℕ := 0x3f3f413f4040413f41403e3f423e41404242403e3e4042403e3e3f4040404142424041404242414040403f3e3e403f41
def p1FlatPacked : ℕ := 0x2030405060708090a0b0c0d0e0f1011121314151617180119001a001b001c001d001e0019001a001b001c001d001e001f2000212200232400202500222600241f00252100262300270028002900270028002900270028002900270028002900060b101502070c111603080d121704090e1318050a0f14012a0000002a002b0000002b002a0000002a002b0000002b00080f16050c1302091017060d14030a1118070e15040b12012c002d002e002c002d002e002c002d002e002c002d002e00252600212300222400261f002320002425001f21002022001b001a0019001e001d001c001b001a0019001e001d001c000c170a1508130611040f020d180b16091407120510030e012f0000002f002f0000002f002f0000002f002f0000002f000e03100512071409160b180d020f0411061308150a170c011c001d001e0019001a001b001c001d001e0019001a001b00222000211f002524002023001f26002422002321002625002e002d002c002e002d002c002e002d002c002e002d002c00120b04150e0718110a03140d0617100902130c05160f08012b0000002b002a0000002a002b0000002b002a0000002a00140f0a0518130e090417120d080316110c070215100b06012900280027002900280027002900280027002900280027002326002125001f2400262200252000242300222100201f001e001d001c001b001a0019001e001d001c001b001a0019001817161514131211100f0e0d0c0b0a090807060504030201000000000000000000000000000000000000000000000000
def p1UnitPacked : ℕ := 0x1717171717171717171717171717171717171717171717171701170117011701170117010b010b010b010b010b010b011717011717011717010717010717010707010707010707011701170117011101050111010b010b010b010501110105011313131313131313131313131313131313131313131313131701010113011701010113010b01010107010b01010107011111111111111111111111111111111111111111111111111701170117011101050111010b010b010b010501110105010d0501050d010d05010d0d010505010d0501050d010d05011301070113011301070113010701130107010701130107010d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d170101011301110101010d010b01010107010501010101010b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b110105011101110105011101050111010501050111010501130b010b1301130b011313010b0b01130b010b1301130b011301070113010d010d010d01070113010701010101010101070707070707070707070707070707070707070707070707110101010d01110101010d010501010101010501010101010505050505050505050505050505050505050505050505051301070113010d010d010d010701130107010101010101011111011111011111010111010111010101010101010101010d010d010d010d010d010d01010101010101010101010101010101010101010101010101010101010101010101010101170101011301110101010d010b0101010701050101010101
private def sRowArgsPacked : ℕ := 0x24211d1a1716151311100f0d0c0b0a090807060504030200
private def uRowArgsPacked : ℕ := 0x15100f0c0b0a090807060504030200

private def A48RowPacked (i : ℕ) : ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            0x404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404041
          else
            if i < 2 then
              0x404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404141
            else
              0x404040404040404040404040404040404040404040404041404040404040404040404040404040404040404040414040
        else
          if i < 4 then
            0x404040404040404040404040404040404041404040404040404040404040404040404040404040404040404041404040
          else
            if i < 5 then
              0x404040404040404040404040414040404040404040404040404040404040404040404040404040404040404140404040
            else
              0x404040404040414040404040404040404040404040404040404040404040404040404040404040404040414040404040
      else
        if i < 9 then
          if i < 7 then
            0x404040404040404040404040404040404040404040404040404040414040404040404040404040404041404040404040
          else
            if i < 8 then
              0x404040404140404040404040404040404040404040404040404040404040404040404040404040404140404040404040
            else
              0x404040404040404040404040404040404040404040404040404040404041404040404040404040414040404040404040
        else
          if i < 10 then
            0x404140404040404040404040404040404040404040404040404040404040404040404040404041404040404040404040
          else
            if i < 11 then
              0x404040404040404040404040404140404040404040404040404040404040404040404040404140404040404040404040
            else
              0x404040404040404040404040404040404040404140404040404040404040404040404040414040404040404040404040
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            0x404040404040404040404040404040404040404040404040404040404040404040414041404040404040404040404040
          else
            if i < 14 then
              0x414040404040404040404040404040404040404040404040404040404040404040404140404040404040404040404040
            else
              0x404040404040404040404040404040404040404041404040404040404040404041404040404040404040404040404040
        else
          if i < 16 then
            0x404040404040404040404140404040404040404040404040404040404040404140404040404040404040404040404040
          else
            if i < 17 then
              0x404040414040404040404040404040404040404040404040404040404040414040404040404040404040404040404040
            else
              0x404040404041404040404040404040404040404040404040404040404140404040404040404040404040404040404040
      else
        if i < 21 then
          if i < 19 then
            0x404040404040404041404040404040404040404040404040404041404040404040404040404040404040404040404040
          else
            if i < 20 then
              0x404040404040404040404040404040404140404040404040404140404040404040404040404040404040404040404040
            else
              0x404040404040404040404040404040404040404040404140414040404040404040404040404040404040404040404040
        else
          if i < 22 then
            0x404040404040404040414040404040404040404040414040404040404040404040404040404040404040404040404040
          else
            if i < 23 then
              0x404040404040404040404040404040414040414040404040404040404040404040404040404040404040404040404040
            else
              0x404040404040404140404040404041404040404040404040404040404040404040404040404040404040404040404040
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            0x404041404040404040404041404040404040404040404040404040404040404040404040404040404040404040404040
          else
            if i < 26 then
              0x404040404040404040404040404040404040404040404041404040404040404040404040404040404040404040404141
            else
              0x404040404040404040404040404040404041404040404040414040404040404040404040404040404040404040414040
        else
          if i < 28 then
            0x404040404040404040404040414040404040414040404040404040404040404040404040404040404040404041404040
          else
            if i < 29 then
              0x404040404040414040404040404041404040404040404040404040404040404040404040404040404040404140404040
            else
              0x404040404040404041404040404040404040404040404040404040414040404040404040404040404040414040404040
      else
        if i < 33 then
          if i < 31 then
            0x404040404140404040404040404040404040404040404040404040404140404040404040404040404041404040404040
          else
            if i < 32 then
              0x404040404041404040404040404040404040404040404040404040404041404040404040404040404140404040404040
            else
              0x404140404040404040404040404040404040404040404040404040404040414040404040404040414040404040404040
        else
          if i < 34 then
            0x404041404040404040404040404140404040404040404040404040404040404040404040404041404040404040404040
          else
            if i < 35 then
              0x404040404040404040404040404040414040404140404040404040404040404040404040404140404040404040404040
            else
              0x404040404040404040404040404040404040404041404040404040404040404040414040414040404040404040404040
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            0x414040404040404040404040404040404040404040404040404040404040404040404141404040404040404040404040
          else
            if i < 38 then
              0x404040404040404040404140404040404040404040414040404040404040404041404040404040404040404040404040
            else
              0x404040414040404040404041404040404040404040404040404040404040404140404040404040404040404040404040
        else
          if i < 40 then
            0x404040404040404140404040404040404140404040404040404041404040404040404040404040404040404040404040
          else
            if i < 41 then
              0x404040404040404040404040404040404040404040404040404140404040404040404040404040404040403f40404040
            else
              0x404040404040414040404040404140404040404041414040404040404040404040404040404040404041414042404048
      else
        if i < 45 then
          if i < 43 then
            0x404040404040404040414040414040414040404040404040414040404040404040404040414140404040404244404048
          else
            if i < 44 then
              0x404040404040404140404040404041404040404040424140404040404040404140404040404140414040404443404048
            else
              0x404040404140404040404040404041404140414040414040404042414040404040404040404040404140454042404048
        else
          if i < 46 then
            0x404140404040404041404041404040404040404140414040404040404241404040404040404040404642414042404048
          else
            if i < 47 then
              0x404040404041404140404042404240404040404041424040404040404040434140404041404043404141414043404048
            else
              0x404040414040414040404040404140414040404043414040404140404040414040404842404040414041414043404048

private def W8RowPacked (i : ℕ) : ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            0x404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404048
          else
            if i < 2 then
              0x404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404838
            else
              0x404040404040404040404040404040404040404040403840404040404040404040404040404040404040404040484840
        else
          if i < 4 then
            0x40404040404141414140403f3f40404040404141413f3f403f3f3f403f3f404040404141403f4040403f3e3e41414130
          else
            if i < 5 then
              0x404040404140413e3e3c3d3c3c3c3c3c3d3d3e3e3c4141444144403f424243444343444444434443434241443f3f3f30
            else
              0x404040414040403d3c3f3f3f3f3f3f3f3f3f3e3b3e404041444140404342414141414141414141414041454240404038
      else
        if i < 9 then
          if i < 7 then
            0x404040404040403838404040404040404040383840404040484040404848404040404040404040404048484040404040
          else
            if i < 8 then
              0x4040414040403f3f3f404041414041403f3d3e3f4040403f414040404141414040403f3f3f403f404342424040404040
            else
              0x404040404040403838404040404040403838383840404040484040404848484040404040404040484848484040404040
        else
          if i < 10 then
            0x4041404040403e3c3c3f40404141413c3c3d3c3d4140403f433f4040444443414040403f3f3f44444344453f40404048
          else
            if i < 11 then
              0x4040404041403d3e3e4041444444404041413e3e44414140413c403f42423f403f3f3c3c3c43403f3f42453c3f3f3f50
            else
              0x4040404040413d41414444474740444444444141413f3f3c3f3f3f403f3f3c3c3c3c3939403f3c3c3c3f423e41414150
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            0x404040404040404040404048404040404040404040404040404040404040404040403840404040404040404040404040
          else
            if i < 14 then
              0x4140404040403e404141413e40404141424241414140403f3f3f40403f3f3e3e3f3f424040403f3e3e3f403f40404048
            else
              0x404040404040404040404038404040404040404040404040404040404040404040404848404040404040404040404040
        else
          if i < 16 then
            0x4040404040413d414144443f3f40444444444141413f3f3c3f3f3f403f3f3c3c3c444141403f3c3c3c3f423e41414150
          else
            if i < 17 then
              0x4040404041403d4646484144444448484949464644414138393c403f3a3a37383f3f3c3c3c3b3837373a3d3c3f3f3f50
            else
              0x4041404040403e44443f404041414144444544454140403f3b3f40403c3c3b414040403f3f3f3c3c3b3c3d3f40404048
      else
        if i < 21 then
          if i < 19 then
            0x404040404040404848404040404040404848484840404040384040403838384040404040404040403838384040404040
          else
            if i < 20 then
              0x4040414040403f4747404041414041403f4546474040403f394040403939414040403f3f3f403f403b3a3a4040404040
            else
              0x404040404040404848404040404040404040484840404040384040403838404040404040404040404040384040404040
        else
          if i < 22 then
            0x4040404140404045443f3f3f3f3f3f3f3f3f3e433e4040413c4140403b424141414141414141414140413d4240404038
          else
            if i < 23 then
              0x40404040414041463e3c3d3c3c3c3c3c3d3d3e3e3c4141444144403f424243444343444444434443434241443f3f3f30
            else
              0x40404040404141414140403f3f40404040404141414747403f3f3f403f3f404040404141403f4040403f3e3e39393930
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            0x404040404040404040404040404040404040404040404840404040404040404040404040404040404040404040403840
          else
            if i < 26 then
              0x40404040403f3f3f3f4040414140404040403f3f3f393940414141484141404040403f3f404140404041424247474750
            else
              0x40404040413f40454544454545444444454545454342423c3a3d413f3b3b3b3c3b3b3b3b3c3c3c3b3b3b3b3e3e3e3e40
        else
          if i < 28 then
            0x40404040403f433f3f3c3c4141403c3c3c3c3f3f3f414144414141404141444444443f3f4041444444413e423f3f3f30
          else
            if i < 29 then
              0x40404040403f433f3f3c3c3939403c3c3c3c3f3f3f4141444141414041414444444447474841444444413e423f3f3f30
            else
              0x40404040413f403d3d3c3d3d3d3c3c3c3d3d3d3d434242444245413f4343434443434343444444434343433e3e3e3e40
      else
        if i < 33 then
          if i < 31 then
            0x40404040403f3f3f3f4040414140404040403f3f3f414140414141404141404040403f3f4041404040414242473f3f50
          else
            if i < 32 then
              0x404040403f403f3a424443444444444443434242443f3f3c3f3c4041463e3d3c3d3d3c3c3c3d3c3d3d3e3f3c41414150
            else
              0x404040403f4140434344434343444444434343433d3e3e3c3e433f413d3d3d3c3d3d3d3d3c3c3c3d3d3d3d4242424240
        else
          if i < 34 then
            0x404040413f403f3f3e4342434343434342424045423f3f3d433d404141403e3d3e3e3d3d3d3e3d3e3d3f3c3e41414148
          else
            if i < 35 then
              0x404040403f40434242403f3c3c3c40403f3f42423c3f3f403f4440413e3e41404141444444454041413e3b4441414130
            else
              0x404040403f403f42424443444444444443434242443f3f3c3f3c40413e3e3d3c3d3d3c3c3c3d3c3d3d3e3f4441414150
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            0x404140403f40413e3e3f3f3c3d3d393c3b3c3e3f3d3f3f47424340414242444141414443434444454442404341414138
          else
            if i < 38 then
              0x404040403f40433a3a383f3c3c3c383837373a3a3c3f3f48474440414646494849414444444548494946434441414130
            else
              0x404040403f41403b3b3c3b3b3b3c3c3c3b3b3b3b3d3e3e44464347414545454445454545444444454545454242424240
        else
          if i < 40 then
            0x4040403f4040403b3c414141414141414141423d4240403f443f404045463f3f3f3f3f3f3f3f3f3f403f433e40404048
          else
            if i < 41 then
              0x4040403f41404141423d3e3d3d3d3d3d3e3e403b3e4141434543403f3f4042434242434343424342434144423f3f3f38
            else
              0x4040403f404040434441414141414141414142454240403f3c3f40403d3e3f3f3f3f3f3f3f3f3f3f403f433e40404048
      else
        if i < 45 then
          if i < 43 then
            0x40403f40404041393940403f3f403f40413b3a3940404041474040404747474040404141414041404546464040404040
          else
            if i < 44 then
              0x40403f40404041414140403f3f403f4041434241404040413f4040403f3f3f404040414141404140453e3e4040404040
            else
              0x403f40404040423c3c4140403f3f3f3c3c3b3c3b3f404041454140404444454740404041414144444544434140404038
        else
          if i < 46 then
            0x403f404041403f42424141444343474445444241434141413e3d403f3e3e3c3f3f3f3c3d3d3c3c3b3c3e403d3f3f3f48
          else
            if i < 47 then
              0x403f404040404244444140403f3f3f44444344433f4040413d4140403c3c3d3f404040414141443c3d3c3b4140404038
            else
              0x3f404040404042403f3f3f4240403f3f3e3e3f3f3f404041414140404141424241414640404041424241404140404038

@[inline] def unpackSignedByte (packed idx : ℕ) : ℤ :=
  (((packed >>> (8 * idx)) &&& 255 : ℕ) : ℤ) - 64

@[inline] def unpackNatByte (packed idx : ℕ) : ℕ :=
  (packed >>> (8 * idx)) &&& 255

def cosetAEntry (i : ℕ) : ℤ := unpackSignedByte cosetAPacked i
def cosetBEntry (i : ℕ) : ℤ := unpackSignedByte cosetBPacked i
def cosetCEntry (i : ℕ) : ℤ := unpackSignedByte cosetCPacked i
def cosetDEntry (i : ℕ) : ℤ := unpackSignedByte cosetDPacked i

/-- Exposed structural extended Euclidean recursion `xgcdFuel fuel a b = (g, x, y)`. -/
def xgcdFuel : ℕ → ℕ → ℕ → ℕ × ℤ × ℤ
  | 0, a, _ => (a, 1, 0)
  | fuel + 1, a, b =>
    if b = 0 then (a, 1, 0)
    else
      let r := xgcdFuel fuel b (a % b)
      (r.1, r.2.2, r.2.1 - ((a / b : ℕ) : ℤ) * r.2.2)

private theorem xgcdFuel_spec :
    ∀ (fuel a b : ℕ), b ≤ fuel →
      (xgcdFuel fuel a b).1 ∣ a ∧
      (xgcdFuel fuel a b).1 ∣ b ∧
      ((xgcdFuel fuel a b).1 : ℤ) =
        (a : ℤ) * (xgcdFuel fuel a b).2.1 + (b : ℤ) * (xgcdFuel fuel a b).2.2
  | 0, a, b, hb => by
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb
      subst hb0
      simp [xgcdFuel]
  | fuel + 1, a, b, hb => by
      by_cases hb0 : b = 0
      · subst hb0; simp [xgcdFuel]
      · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
        have hmod_lt : a % b < b := Nat.mod_lt a hb_pos
        obtain ⟨hd1, hd2, hbez⟩ := xgcdFuel_spec fuel b (a % b) (by omega)
        simp only [xgcdFuel, hb0, ↓reduceIte]
        have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
        have hda : (xgcdFuel fuel b (a % b)).1 ∣ a := by
          have hda' : (xgcdFuel fuel b (a % b)).1 ∣ b * (a / b) + a % b :=
            Nat.dvd_add (Nat.dvd_mul_right_of_dvd hd1 _) hd2
          rwa [hdiv] at hda'
        refine ⟨hda, hd1, ?_⟩
        have hdivZ : (a : ℤ) = (b : ℤ) * ((a / b : ℕ) : ℤ) + ((a % b : ℕ) : ℤ) := by
          exact_mod_cast hdiv.symm
        calc ((xgcdFuel fuel b (a % b)).1 : ℤ)
            = (b : ℤ) * (xgcdFuel fuel b (a % b)).2.1 +
                ((a % b : ℕ) : ℤ) * (xgcdFuel fuel b (a % b)).2.2 := hbez
          _ = ((b : ℤ) * ((a / b : ℕ) : ℤ) + ((a % b : ℕ) : ℤ)) * (xgcdFuel fuel b (a % b)).2.2 +
                (b : ℤ) * ((xgcdFuel fuel b (a % b)).2.1 -
                  ((a / b : ℕ) : ℤ) * (xgcdFuel fuel b (a % b)).2.2) := by ring
          _ = (a : ℤ) * (xgcdFuel fuel b (a % b)).2.2 +
                (b : ℤ) * ((xgcdFuel fuel b (a % b)).2.1 -
                  ((a / b : ℕ) : ℤ) * (xgcdFuel fuel b (a % b)).2.2) := by rw [← hdivZ]

/-- Exposed structural gcd `gcdFast a b = Nat.gcd a b`. -/
def gcdFast (a b : ℕ) : ℕ :=
  (xgcdFuel b a b).1

theorem gcdFast_eq_gcd (a b : ℕ) : gcdFast a b = Nat.gcd a b := by
  obtain ⟨hda, hdb, hbez⟩ := xgcdFuel_spec b a b (le_refl b)
  refine Nat.dvd_antisymm (Nat.dvd_gcd hda hdb) ?_
  have hdZ : ((Nat.gcd a b : ℕ) : ℤ) ∣ (gcdFast a b : ℤ) := by
    unfold gcdFast
    rw [hbez]
    exact dvd_add
      (dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left a b) _)
      (dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_right a b) _)
  exact Int.ofNat_dvd.mp hdZ

/-- Exposed extended gcd of `(u : ℤ)` and `(r : ℕ)` via `(u % r).toNat`. -/
def xgcdInt (u : ℤ) (r : ℕ) : ℕ × ℤ × ℤ :=
  if r = 0 then (u.natAbs, 1, 0)
  else xgcdFuel r (u % (r : ℤ)).toNat r

private theorem xgcdInt_fst_eq_gcd (u : ℤ) {r : ℕ} (hr : 0 < r) :
    (xgcdInt u r).1 = Int.gcd u (r : ℤ) := by
  have hrZ : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr hr
  unfold xgcdInt
  simp only [hr.ne', ↓reduceIte]
  set uNat : ℕ := (u % (r : ℤ)).toNat
  have huNat : (uNat : ℤ) = u % (r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg u hrZ.ne')
  obtain ⟨hd_uNat, hd_r, hbez⟩ := xgcdFuel_spec r uNat r (le_refl r)
  set g : ℕ := (xgcdFuel r uNat r).1
  have hdiv_u : (r : ℤ) * (u / (r : ℤ)) + (uNat : ℤ) = u := by
    rw [huNat]; exact Int.mul_ediv_add_emod u (r : ℤ)
  have hg_u : (g : ℤ) ∣ u := by
    rw [← hdiv_u]
    exact dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hd_r) _) (by exact_mod_cast hd_uNat)
  have hg_r : (g : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hd_r
  have hg_dvd_gcd : g ∣ Int.gcd u (r : ℤ) := Int.dvd_gcd hg_u hg_r
  have hgcd_dvd_g : Int.gcd u (r : ℤ) ∣ g := by
    have hgcd_uNat : (Int.gcd u (r : ℤ) : ℤ) ∣ (uNat : ℤ) := by
      have : (uNat : ℤ) = u - (r : ℤ) * (u / (r : ℤ)) := by linarith
      rw [this]
      exact dvd_sub (Int.gcd_dvd_left u (r : ℤ))
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right u (r : ℤ)) _)
    have hdZ : (Int.gcd u (r : ℤ) : ℤ) ∣ (g : ℤ) := by
      rw [hbez]
      exact dvd_add (dvd_mul_of_dvd_left hgcd_uNat _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right u (r : ℤ)) _)
    exact Int.ofNat_dvd.mp hdZ
  exact Nat.dvd_antisymm hg_dvd_gcd hgcd_dvd_g

def sumRange {R : Type*} [AddCommMonoid R] : ℕ → (ℕ → R) → R
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_eq_finset_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    sumRange n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, Finset.sum_range_succ]

def sumFin48 {R : Type*} [AddCommMonoid R] (f : Fin 48 → R) : R :=
  sumRange 48 (fun k ↦ if h : k < 48 then f ⟨k, h⟩ else 0)

theorem sumFin48_eq_univ_sum {R : Type*} [AddCommMonoid R] (f : Fin 48 → R) :
    sumFin48 f = ∑ i : Fin 48, f i := by
  let g : ℕ → R := fun k ↦ if h : k < 48 then f ⟨k, h⟩ else 0
  have h1 : sumFin48 f = ∑ k ∈ Finset.range 48, g k := sumRange_eq_finset_sum 48 g
  have h2 : (∑ i : Fin 48, g i.val) = ∑ k ∈ Finset.range 48, g k :=
    Fin.sum_univ_eq_sum_range g 48
  rw [h1, ← h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [g]
  simp [i.isLt]

private theorem complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
  map_sum Complex.reAddGroupHom f s

private theorem coset_det (i : Fin 48) :
    cosetAEntry i.val * cosetDEntry i.val -
      cosetBEntry i.val * cosetCEntry i.val = 1 := by
  revert i; decide

/-- Explicit `SL(2, ℤ)` coset representatives for `Γ₀(24) \ SL(2, ℤ) ≃ ℙ¹(ℤ/24ℤ)`. -/
def cosetSL2 (i : Fin 48) : SL(2, ℤ) :=
  ⟨!![cosetAEntry i.val, cosetBEntry i.val;
      cosetCEntry i.val, cosetDEntry i.val], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact coset_det i⟩

private theorem cosetSL2_zero : cosetSL2 0 = 1 := by
  ext r s
  change (cosetSL2 0).1 r s = (1 : Matrix (Fin 2) (Fin 2) ℤ) r s
  fin_cases r <;> fin_cases s <;> decide

/-- Integer modular-symbol table `maninVal i ∈ {-2, -1, 0, 1, 2}` on the `48` cosets of `Γ₀(24)`. -/
def maninVal (i : Fin 48) : ℤ :=
  unpackSignedByte maninValPacked i.val

/-- `O(1)` lookup mapping a primitive pair `(c, d) ∈ (ℤ/24ℤ)²` to its `ℙ¹(ℤ/24ℤ)` index in `Fin 48`. -/
def p1Index (c d : ZMod 24) : Fin 48 :=
  ⟨(unpackNatByte p1FlatPacked (c.val * 24 + d.val)) % 48, Nat.mod_lt _ (by decide)⟩

private theorem p1Index_fin_spec :
    ∀ c d : Fin 24,
      gcdFast (gcdFast c.val d.val) 24 = 1 →
      let idx := (unpackNatByte p1FlatPacked (c.val * 24 + d.val)) % 48
      let u := unpackNatByte p1UnitPacked (c.val * 24 + d.val)
      gcdFast u 24 = 1 ∧
      ((c.val : ℤ) - (u : ℤ) * cosetCEntry idx) % 24 = 0 ∧
      ((d.val : ℤ) - (u : ℤ) * cosetDEntry idx) % 24 = 0 := by
  decide

private theorem zmod24_eq_of_sub_emod_zero {x y : ℤ} (h : (x - y) % 24 = 0) :
    (x : ZMod 24) = (y : ZMod 24) := by
  rcases Int.dvd_of_emod_eq_zero h with ⟨q, hq⟩
  have hsub : (x : ZMod 24) - (y : ZMod 24) = 0 := by
    rw [← Int.cast_sub, hq, Int.cast_mul]
    have h24 : ((24 : ℤ) : ZMod 24) = 0 := by decide
    rw [h24, zero_mul]
  exact sub_eq_zero.mp hsub

private theorem prim24_of_bezout {cZ dZ : ℤ} (hbez : ∃ a b : ℤ, a * cZ + b * dZ = 1) :
    Nat.gcd (Nat.gcd (cZ : ZMod 24).val (dZ : ZMod 24).val) 24 = 1 := by
  rcases hbez with ⟨a, b, hab⟩
  set k : ℕ := Nat.gcd (Nat.gcd (cZ : ZMod 24).val (dZ : ZMod 24).val) 24
  have hk24 : (k : ℤ) ∣ 24 := by exact_mod_cast Nat.gcd_dvd_right _ 24
  have hk_cd : k ∣ Nat.gcd (cZ : ZMod 24).val (dZ : ZMod 24).val := Nat.gcd_dvd_left _ 24
  have hkc_val : (k : ℤ) ∣ ((cZ : ZMod 24).val : ℤ) := by
    exact_mod_cast Nat.dvd_trans hk_cd (Nat.gcd_dvd_left _ _)
  have hkd_val : (k : ℤ) ∣ ((dZ : ZMod 24).val : ℤ) := by
    exact_mod_cast Nat.dvd_trans hk_cd (Nat.gcd_dvd_right _ _)
  have hc_diff : (24 : ℤ) ∣ ((cZ : ZMod 24).val : ℤ) - cZ := by
    change ((24 : ℕ) : ℤ) ∣ ((cZ : ZMod 24).val : ℤ) - cZ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  have hd_diff : (24 : ℤ) ∣ ((dZ : ZMod 24).val : ℤ) - dZ := by
    change ((24 : ℕ) : ℤ) ∣ ((dZ : ZMod 24).val : ℤ) - dZ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  have hkc : (k : ℤ) ∣ cZ := by
    have h1 : (k : ℤ) ∣ ((cZ : ZMod 24).val : ℤ) - cZ := dvd_trans hk24 hc_diff
    have h2 := dvd_sub hkc_val h1
    rwa [sub_sub_cancel] at h2
  have hkd : (k : ℤ) ∣ dZ := by
    have h1 : (k : ℤ) ∣ ((dZ : ZMod 24).val : ℤ) - dZ := dvd_trans hk24 hd_diff
    have h2 := dvd_sub hkd_val h1
    rwa [sub_sub_cancel] at h2
  have hk1 : (k : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hkc a) (dvd_mul_of_dvd_right hkd b)
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hk1)

theorem p1Index_spec (c d : ZMod 24)
    (hprim : Nat.gcd (Nat.gcd c.val d.val) 24 = 1) :
    ∃ u : (ZMod 24)ˣ,
      c = (u : ZMod 24) * (cosetSL2 (p1Index c d) 1 0 : ZMod 24) ∧
      d = (u : ZMod 24) * (cosetSL2 (p1Index c d) 1 1 : ZMod 24) := by
  let cf : Fin 24 := ⟨c.val, c.val_lt⟩
  let df : Fin 24 := ⟨d.val, d.val_lt⟩
  have hprim' : gcdFast (gcdFast cf.val df.val) 24 = 1 := by
    simpa [gcdFast_eq_gcd, cf, df] using hprim
  obtain ⟨hu_cop', hc_mod, hd_mod⟩ := p1Index_fin_spec cf df hprim'
  have hu_cop : Nat.Coprime (unpackNatByte p1UnitPacked (c.val * 24 + d.val)) 24 := by
    rw [Nat.coprime_iff_gcd_eq_one, ← gcdFast_eq_gcd]; exact hu_cop'
  refine ⟨ZMod.unitOfCoprime _ hu_cop, ?_, ?_⟩
  · rw [ZMod.coe_unitOfCoprime]
    have hc_eq := zmod24_eq_of_sub_emod_zero hc_mod
    have h10 : cosetSL2 (p1Index c d) 1 0 =
        cosetCEntry ((unpackNatByte p1FlatPacked (c.val * 24 + d.val)) % 48) := rfl
    rw [h10]
    simpa [cf, ZMod.natCast_zmod_val] using hc_eq
  · rw [ZMod.coe_unitOfCoprime]
    have hd_eq := zmod24_eq_of_sub_emod_zero hd_mod
    have h11 : cosetSL2 (p1Index c d) 1 1 =
        cosetDEntry ((unpackNatByte p1FlatPacked (c.val * 24 + d.val)) % 48) := rfl
    rw [h11]
    simpa [df, ZMod.natCast_zmod_val] using hd_eq

/-- Every `g ∈ SL(2, ℤ)` has `modSym g = modSym (cosetSL2 (p1Index (g 1 0) (g 1 1)))`. -/
theorem modSym_eq_cosetSL2 (g : SL(2, ℤ)) :
    modSym g = modSym (cosetSL2 (p1Index (g 1 0 : ZMod 24) (g 1 1 : ZMod 24))) := by
  have hdet : (-g 0 1) * g 1 0 + g 0 0 * g 1 1 = 1 := by
    have hd := g.prop; rw [Matrix.det_fin_two] at hd; linarith
  have hprim := prim24_of_bezout ⟨-g 0 1, g 0 0, hdet⟩
  obtain ⟨u, hc, hd⟩ := p1Index_spec (g 1 0 : ZMod 24) (g 1 1 : ZMod 24) hprim
  exact modSym_eq_of_projEquiv hc hd

/-- Exposed reduced Bezout denominator step `x₀ ∈ {1, ..., r - 1}`. -/
def bezoutX (u : ℤ) (r : ℕ) : ℕ :=
  (((xgcdInt u r).2.1) % (r : ℤ)).toNat

/-- Exposed companion Bezout numerator `y₀`. -/
def bezoutY (u : ℤ) (r : ℕ) : ℤ :=
  let u₀ := u % (r : ℤ)
  let t := xgcdInt u r
  t.2.2 + u₀ * (t.2.1 / (r : ℤ))

private theorem bezoutX_lt (u : ℤ) {r : ℕ} (hr : 2 ≤ r) : bezoutX u r < r := by
  unfold bezoutX
  have hrZ : (0 : ℤ) < (r : ℤ) := by omega
  have hnn : 0 ≤ ((xgcdInt u r).2.1) % (r : ℤ) := Int.emod_nonneg _ hrZ.ne'
  have hlt : ((xgcdInt u r).2.1) % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos _ hrZ
  omega

private theorem bezoutXY_spec (u : ℤ) {r : ℕ} (hr : 2 ≤ r)
    (hcop : Int.gcd u (r : ℤ) = 1) :
    0 < bezoutX u r ∧
    bezoutX u r < r ∧
    (u % (r : ℤ)) * (bezoutX u r : ℤ) + bezoutY u r * (r : ℤ) = 1 ∧
    Int.gcd (bezoutY u r) (bezoutX u r : ℤ) = 1 := by
  have hr_pos : 0 < r := by omega
  have hrZ : (0 : ℤ) < (r : ℤ) := by omega
  set u₀ : ℤ := u % (r : ℤ)
  have hg_eq : (xgcdInt u r).1 = 1 := (xgcdInt_fst_eq_gcd u hr_pos).trans hcop
  have hab₀ : 1 = u₀ * (xgcdInt u r).2.1 + (r : ℤ) * (xgcdInt u r).2.2 := by
    have hspec := (xgcdFuel_spec r (u % (r : ℤ)).toNat r (le_refl r)).2.2
    have hto : ((u % (r : ℤ)).toNat : ℤ) = u₀ :=
      Int.toNat_of_nonneg (Int.emod_nonneg u hrZ.ne')
    have hxg : xgcdInt u r = xgcdFuel r (u % (r : ℤ)).toNat r := by
      unfold xgcdInt; simp [hr_pos.ne']
    rw [← hxg, hg_eq, Nat.cast_one, hto] at hspec
    exact hspec
  have hnn : 0 ≤ ((xgcdInt u r).2.1) % (r : ℤ) := Int.emod_nonneg _ hrZ.ne'
  have hxZ : ((bezoutX u r : ℕ) : ℤ) = ((xgcdInt u r).2.1) % (r : ℤ) := by
    unfold bezoutX; exact Int.toNat_of_nonneg hnn
  have hdivA : (r : ℤ) * ((xgcdInt u r).2.1 / (r : ℤ)) + (bezoutX u r : ℤ) =
      (xgcdInt u r).2.1 := by
    rw [hxZ]; exact Int.mul_ediv_add_emod _ _
  have heq : u₀ * (bezoutX u r : ℤ) + bezoutY u r * (r : ℤ) = 1 := by
    change u₀ * (bezoutX u r : ℤ) +
      ((xgcdInt u r).2.2 + u₀ * ((xgcdInt u r).2.1 / (r : ℤ))) * (r : ℤ) = 1
    calc u₀ * (bezoutX u r : ℤ) +
            ((xgcdInt u r).2.2 + u₀ * ((xgcdInt u r).2.1 / (r : ℤ))) * (r : ℤ)
        = u₀ * ((r : ℤ) * ((xgcdInt u r).2.1 / (r : ℤ)) + (bezoutX u r : ℤ)) +
            (r : ℤ) * (xgcdInt u r).2.2 := by ring
      _ = u₀ * (xgcdInt u r).2.1 + (r : ℤ) * (xgcdInt u r).2.2 := by rw [hdivA]
      _ = 1 := hab₀.symm
  have hx_pos : 0 < bezoutX u r := by
    by_contra h0
    have hxz : bezoutX u r = 0 := by omega
    rw [hxz, Nat.cast_zero, mul_zero, zero_add] at heq
    have hd1 : (r : ℤ) ∣ 1 := ⟨bezoutY u r, by linarith⟩
    have : r = 1 := Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)
    omega
  have hcop_yx : Int.gcd (bezoutY u r) (bezoutX u r : ℤ) = 1 := by
    have hd1 : (Int.gcd (bezoutY u r) (bezoutX u r : ℤ) : ℤ) ∣ 1 := by
      rw [← heq]
      exact dvd_add
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (bezoutY u r) (bezoutX u r : ℤ)) u₀)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_left (bezoutY u r) (bezoutX u r : ℤ)) (r : ℤ))
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)
  exact ⟨hx_pos, bezoutX_lt u hr, heq, hcop_yx⟩

/-- Fuel-recursive `48`-coset decomposition vector of `(u, r)`. -/
def bezoutVecFuel : ℕ → ℤ → ℕ → (Fin 48 → ℤ)
  | 0, _, _ => fun i ↦ if i.val = 0 then 1 else 0
  | fuel + 1, u, r =>
    if r ≤ 1 then
      fun i ↦ if i.val = 0 then 1 else 0
    else
      let x₀ := bezoutX u r
      let y₀ := bezoutY u r
      let idx := p1Index (x₀ : ZMod 24) (r : ZMod 24)
      fun i ↦ bezoutVecFuel fuel y₀ x₀ i + (if i = idx then 1 else 0)

private theorem bezoutVecFuel_eq_of_le :
    ∀ (fuel : ℕ) (u : ℤ) (r : ℕ), r ≤ fuel →
      bezoutVecFuel fuel u r = bezoutVecFuel r u r
  | 0, u, r, hr => by
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0; rfl
  | fuel + 1, u, r, hr => by
      by_cases h1 : r ≤ 1
      · rcases r with _ | _ | r'
        · ext i; simp [bezoutVecFuel]
        · ext i; simp [bezoutVecFuel]
        · omega
      · have hr2 : 2 ≤ r := by omega
        rcases r with _ | r'
        · omega
        · have hx_lt : bezoutX u (r' + 1) < r' + 1 := bezoutX_lt u hr2
          have hx_le_r' : bezoutX u (r' + 1) ≤ r' := by omega
          have hx_le_fuel : bezoutX u (r' + 1) ≤ fuel := by omega
          ext i
          simp only [bezoutVecFuel, h1, ↓reduceIte]
          rw [bezoutVecFuel_eq_of_le fuel _ _ hx_le_fuel,
            bezoutVecFuel_eq_of_le r' _ _ hx_le_r']

/-- Canonical `48`-coset decomposition vector of any cusp `(u : ℤ) / (r : ℕ)` (`0` when `r = 0`). -/
def bezoutVec (u : ℤ) (r : ℕ) : Fin 48 → ℤ :=
  if r = 0 then fun _ ↦ 0
  else
    let d := (xgcdInt u r).1
    bezoutVecFuel (r / d) (u / (d : ℤ)) (r / d)

private theorem phiCusp_re_eq_sum_bezoutVecFuel_of_coprime :
    ∀ (r : ℕ) (hr : 0 < r) (u : ℤ), Int.gcd u (r : ℤ) = 1 →
      (phiCusp u r hr).re = ∑ i : Fin 48, (bezoutVecFuel r u r i : ℝ) * modSym (cosetSL2 i) := by
  intro r
  refine Nat.strong_induction_on r fun r ih hr u hcop ↦ ?_
  by_cases h1 : r ≤ 1
  · have hr1 : r = 1 := by omega
    subst hr1
    have hper : phiCusp u 1 Nat.one_pos = phiCusp 0 1 Nat.one_pos := by
      have := phiCusp_periodic 0 u 1 Nat.one_pos
      simpa using this
    have hphi01 : (phiCusp 0 1 Nat.one_pos).re = modSym 1 := by
      unfold modSym modSymCpx
      have h00 : (1 : SL(2, ℤ)) 0 0 = 1 := rfl
      have h01 : (1 : SL(2, ℤ)) 0 1 = 0 := rfl
      have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
      have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
      rw [h00, h01, h10, h11, cuspLimit_zero_denom, sub_zero,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, cuspLimit_of_pos 0 Nat.one_pos]
    have hsum : (∑ i : Fin 48, (bezoutVecFuel 1 u 1 i : ℝ) * modSym (cosetSL2 i)) =
        modSym (cosetSL2 0) := by
      have hvec : ∀ i : Fin 48, (bezoutVecFuel 1 u 1 i : ℝ) * modSym (cosetSL2 i) =
          if i = 0 then modSym (cosetSL2 0) else 0 := by
        intro i
        by_cases hi : i = 0
        · subst hi; simp [bezoutVecFuel]
        · have hival : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [bezoutVecFuel, hi, hival]
      simp_rw [hvec]
      simp
    rw [hper, hphi01, hsum, cosetSL2_zero]
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨hx_pos, hx_lt, hbez, hcop_yx⟩ := bezoutXY_spec u hr2 hcop
    set x₀ := bezoutX u r
    set y₀ := bezoutY u r
    set u₀ := u % (r : ℤ)
    let hmat : SL(2, ℤ) :=
      ⟨!![y₀, -u₀; (x₀ : ℤ), (r : ℤ)], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hbez]⟩
    have hms : modSym hmat = (phiCusp u r hr).re - (phiCusp y₀ x₀ hx_pos).re := by
      unfold modSym modSymCpx
      have h00 : hmat 0 0 = y₀ := rfl
      have h01 : hmat 0 1 = -u₀ := rfl
      have h10 : hmat 1 0 = (x₀ : ℤ) := rfl
      have h11 : hmat 1 1 = (r : ℤ) := rfl
      rw [h00, h01, h10, h11, Complex.sub_re, cuspLimit_neg_left_re u₀ (r : ℤ),
        cuspLimit_of_pos u₀ hr, cuspLimit_of_pos y₀ hx_pos]
      have hu_eq : u₀ + (u / (r : ℤ)) * (r : ℤ) = u := by
        have := Int.mul_ediv_add_emod u (r : ℤ)
        dsimp [u₀]; linarith
      have hper := phiCusp_periodic u₀ (u / (r : ℤ)) r hr
      rw [hu_eq] at hper
      rw [hper]
    have hcoset : modSym hmat =
        modSym (cosetSL2 (p1Index (x₀ : ZMod 24) (r : ZMod 24))) := by
      simpa [hmat] using modSym_eq_cosetSL2 hmat
    have hih := ih x₀ hx_lt hx_pos y₀ hcop_yx
    have hstep : bezoutVecFuel r u r =
        fun i ↦ bezoutVecFuel x₀ y₀ x₀ i +
          (if i = p1Index (x₀ : ZMod 24) (r : ZMod 24) then 1 else 0) := by
      rcases r with _ | r'
      · omega
      · ext i
        simp only [bezoutVecFuel, h1, ↓reduceIte]
        rw [bezoutVecFuel_eq_of_le r' y₀ x₀ (by omega)]
    rw [hstep]
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [← hih]
    have hsingle :
        (∑ i : Fin 48,
          ((if i = p1Index (x₀ : ZMod 24) (r : ZMod 24) then (1 : ℤ) else 0 : ℤ) : ℝ) *
            modSym (cosetSL2 i)) =
        modSym (cosetSL2 (p1Index (x₀ : ZMod 24) (r : ZMod 24))) := by
      have hfn : ∀ i : Fin 48,
          ((if i = p1Index (x₀ : ZMod 24) (r : ZMod 24) then (1 : ℤ) else 0 : ℤ) : ℝ) *
            modSym (cosetSL2 i) =
          if i = p1Index (x₀ : ZMod 24) (r : ZMod 24) then
            modSym (cosetSL2 (p1Index (x₀ : ZMod 24) (r : ZMod 24))) else 0 := by
        intro i
        by_cases hi : i = p1Index (x₀ : ZMod 24) (r : ZMod 24)
        · subst hi; simp only [↓reduceIte, Int.cast_one, one_mul]
        · simp only [hi, ↓reduceIte, Int.cast_zero, zero_mul]
      simp_rw [hfn]
      simp
    rw [hsingle, ← hcoset, hms]
    ring

/-- **Exact `48`-Coset Decomposition of `(phiCusp u r hr).re` for All `u : ℤ` and `r > 0`**. -/
theorem phiCusp_re_eq_sum_bezoutVec (u : ℤ) (r : ℕ) (hr : 0 < r) :
    (phiCusp u r hr).re = ∑ i : Fin 48, (bezoutVec u r i : ℝ) * modSym (cosetSL2 i) := by
  set d : ℕ := Int.gcd u (r : ℤ)
  have hd_xgcd : (xgcdInt u r).1 = d := xgcdInt_fst_eq_gcd u hr
  have hd_dvd_u : (d : ℤ) ∣ u := Int.gcd_dvd_left u (r : ℤ)
  have hd_dvd_rZ : (d : ℤ) ∣ (r : ℤ) := Int.gcd_dvd_right u (r : ℤ)
  have hd_dvd_r : d ∣ r := Int.ofNat_dvd.mp hd_dvd_rZ
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_r hr
  set u' : ℤ := u / (d : ℤ)
  set r' : ℕ := r / d
  have hu_eq : (d : ℤ) * u' = u := Int.mul_ediv_cancel' hd_dvd_u
  have hr_eq : d * r' = r := Nat.mul_div_cancel' hd_dvd_r
  have hr'_pos : 0 < r' := by
    by_contra h0
    have hr'0 : r' = 0 := Nat.eq_zero_of_not_pos h0
    have hr0 : r = 0 := by rw [← hr_eq, hr'0, mul_zero]
    exact hr.ne' hr0
  have hcop' : Int.gcd u' (r' : ℤ) = 1 := by
    have hab := Int.gcd_eq_gcd_ab u (r : ℤ)
    have hrZ_eq : (r : ℤ) = (d : ℤ) * (r' : ℤ) := by exact_mod_cast hr_eq.symm
    have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hbez' : u' * Int.gcdA u (r : ℤ) + (r' : ℤ) * Int.gcdB u (r : ℤ) = 1 := by
      apply mul_left_cancel₀ hd_ne
      calc (d : ℤ) * (u' * Int.gcdA u (r : ℤ) + (r' : ℤ) * Int.gcdB u (r : ℤ))
          = ((d : ℤ) * u') * Int.gcdA u (r : ℤ) + ((d : ℤ) * (r' : ℤ)) * Int.gcdB u (r : ℤ) := by ring
        _ = u * Int.gcdA u (r : ℤ) + (r : ℤ) * Int.gcdB u (r : ℤ) := by rw [hu_eq, ← hrZ_eq]
        _ = (d : ℤ) * 1 := by rw [← hab, mul_one]
    have hd1 : (Int.gcd u' (r' : ℤ) : ℤ) ∣ 1 := by
      rw [← hbez']
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left u' (r' : ℤ)) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right u' (r' : ℤ)) _)
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)
  have hphi_eq : phiCusp u r hr = phiCusp u' r' hr'_pos := by
    have : ∀ (n : ℕ) (hn : n = d * r') (hpos : 0 < n),
        phiCusp ((d : ℤ) * u') n hpos = phiCusp u' r' hr'_pos := by
      rintro _ rfl _
      exact phiCusp_scale d hd_pos u' r' hr'_pos
    rw [← hu_eq]
    exact this r hr_eq.symm hr
  have hbv : bezoutVec u r = bezoutVecFuel r' u' r' := by
    unfold bezoutVec
    simp [hr.ne', hd_xgcd, u', r']
  rw [hbv, hphi_eq]
  exact phiCusp_re_eq_sum_bezoutVecFuel_of_coprime r' hr'_pos u' hcop'

private def A48Entry (e j : Fin 48) : ℤ :=
  unpackSignedByte (A48RowPacked e.val) j.val

private def W8Entry (i e : Fin 48) : ℤ :=
  unpackSignedByte (W8RowPacked i.val) e.val

private def sIdxFast (i : Fin 48) : Fin 48 :=
  p1Index (cosetDEntry i.val : ZMod 24) (-cosetCEntry i.val : ZMod 24)

private def uIdxFast (i : Fin 48) : Fin 48 :=
  p1Index (cosetDEntry i.val : ZMod 24) (-(cosetCEntry i.val + cosetDEntry i.val) : ZMod 24)

private def u2IdxFast (i : Fin 48) : Fin 48 :=
  p1Index (-(cosetCEntry i.val + cosetDEntry i.val) : ZMod 24) (cosetCEntry i.val : ZMod 24)

private def jIdxFast (i : Fin 48) : Fin 48 :=
  p1Index (-cosetCEntry i.val : ZMod 24) (cosetDEntry i.val : ZMod 24)

private def hecke5Row (b : ℤ) (r : ℕ) (j : Fin 48) : ℤ :=
  bezoutVec (5 * b) r j +
    sumRange 5 (fun k ↦ bezoutVec (b + (k : ℤ) * (r : ℤ)) (5 * r) j) +
    2 * bezoutVec b r j

private def t5PairB (t : Fin 7) : ℤ :=
  match t.val with
  | 0 => 0
  | _ => 1

private def t5PairR (t : Fin 7) : ℕ :=
  match t.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | 5 => 8
  | _ => 12

private theorem t5PairR_pos (t : Fin 7) : 0 < t5PairR t := by
  revert t; decide

private theorem x024An_five : x024An 5 = -2 := by
  have h1 := congrArg (PowerSeries.coeff 5) psF24_mul4_eq_four_X_mul_shift
  have h4 : (4 : PowerSeries ℤ) = PowerSeries.C (4 : ℤ) := (map_ofNat PowerSeries.C 4).symm
  rw [h4, PowerSeries.coeff_C_mul, show (5 : ℕ) = 4 + 1 from rfl,
    PowerSeries.coeff_succ_X_mul, psF24ShiftInt, PowerSeries.coeff_mk] at h1
  have hval : psF24_mul4.coeff 5 = -8 := by
    dsimp only [psF24_mul4]
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [psThSq, PowerSeries.coeff_mk]
    decide
  linarith

private theorem A48_row0_spec (j : Fin 48) :
    A48Entry 0 j = (if j = 0 then 1 else 0) := by
  revert j; decide

private theorem A48_sRow_spec (k : Fin 24) (j : Fin 48) :
    let i : Fin 48 := ⟨(unpackNatByte sRowArgsPacked k.val) % 48, Nat.mod_lt _ (by decide)⟩
    A48Entry ⟨k.val + 1, by omega⟩ j =
      (if j = i then 1 else 0) + (if j = sIdxFast i then 1 else 0) := by
  revert k j; decide

private theorem A48_uRow_spec (k : Fin 15) (j : Fin 48) :
    let i : Fin 48 := ⟨(unpackNatByte uRowArgsPacked k.val) % 48, Nat.mod_lt _ (by decide)⟩
    A48Entry ⟨k.val + 25, by omega⟩ j =
      (if j = i then 1 else 0) + (if j = uIdxFast i then 1 else 0) +
        (if j = u2IdxFast i then 1 else 0) := by
  revert k j; decide

private theorem A48_jRow_spec (j : Fin 48) :
    let i4 : Fin 48 := ⟨4, by decide⟩
    A48Entry ⟨40, by decide⟩ j =
      (if j = jIdxFast i4 then 1 else 0) - (if j = i4 then 1 else 0) := by
  revert j; decide

set_option maxRecDepth 20000 in
private theorem A48_t5Row_spec (t : Fin 7) (j : Fin 48) :
    A48Entry ⟨t.val + 41, by omega⟩ j = hecke5Row (t5PairB t) (t5PairR t) j := by
  revert t j; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private theorem W8_mul_A48_spec (i j : Fin 48) :
    sumFin48 (fun e ↦ W8Entry i e * A48Entry e j) = (if i = j then 8 else 0) := by
  revert i j; decide

private theorem W8_col0_spec (i : Fin 48) :
    W8Entry i 0 = 8 * maninVal i := by
  revert i; decide

private theorem A48_system_holds (e : Fin 48) :
    (∑ j : Fin 48, (A48Entry e j : ℝ) * modSym (cosetSL2 j)) =
      if e = 0 then (1 / 8 : ℝ) * realPeriod x024Curve else 0 := by
  have hsingle : ∀ idx : Fin 48,
      (∑ j : Fin 48, ((if j = idx then (1 : ℤ) else 0 : ℤ) : ℝ) * modSym (cosetSL2 j)) =
        modSym (cosetSL2 idx) := by
    intro idx
    have hfn : ∀ j : Fin 48,
        ((if j = idx then (1 : ℤ) else 0 : ℤ) : ℝ) * modSym (cosetSL2 j) =
          if j = idx then modSym (cosetSL2 idx) else 0 := by
      intro j
      by_cases hj : j = idx
      · subst hj; simp only [↓reduceIte, Int.cast_one, one_mul]
      · simp only [hj, ↓reduceIte, Int.cast_zero, zero_mul]
    simp_rw [hfn]; simp
  by_cases he0 : e.val = 0
  · have he : e = 0 := Fin.ext he0
    subst he
    simp only [↓reduceIte]
    simp_rw [A48_row0_spec]
    rw [hsingle 0, cosetSL2_zero, modSym_one]
  · have he_ne : e ≠ 0 := fun h ↦ he0 (congrArg Fin.val h)
    simp only [he_ne, ↓reduceIte]
    by_cases hs : e.val ≤ 24
    · let k : Fin 24 := ⟨e.val - 1, by omega⟩
      have he_eq : e = ⟨k.val + 1, by omega⟩ := by ext; dsimp [k]; omega
      rw [he_eq]
      let i : Fin 48 := ⟨(unpackNatByte sRowArgsPacked k.val) % 48, Nat.mod_lt _ (by decide)⟩
      have hrow : ∀ j : Fin 48, A48Entry ⟨k.val + 1, by omega⟩ j =
          (if j = i then 1 else 0) + (if j = sIdxFast i then 1 else 0) := A48_sRow_spec k
      simp_rw [hrow, Int.cast_add, add_mul, Finset.sum_add_distrib, hsingle i, hsingle (sIdxFast i)]
      have hs_eq : modSym (cosetSL2 i * matS) = modSym (cosetSL2 (sIdxFast i)) := by
        have h10 : (cosetSL2 i * matS) 1 0 = cosetDEntry i.val := by
          change ((cosetSL2 i).1 * matS.1) 1 0 = _
          simp [cosetSL2, matS, Matrix.mul_apply, Fin.sum_univ_two]
        have h11 : (cosetSL2 i * matS) 1 1 = -cosetCEntry i.val := by
          change ((cosetSL2 i).1 * matS.1) 1 1 = _
          simp [cosetSL2, matS, Matrix.mul_apply, Fin.sum_univ_two]
        unfold sIdxFast
        have hm := modSym_eq_cosetSL2 (cosetSL2 i * matS)
        rw [h10, h11] at hm
        push_cast at hm
        exact hm
      rw [← hs_eq]
      exact modSym_mul_S (cosetSL2 i)
    · by_cases hu : e.val ≤ 39
      · let k : Fin 15 := ⟨e.val - 25, by omega⟩
        have he_eq : e = ⟨k.val + 25, by omega⟩ := by ext; dsimp [k]; omega
        rw [he_eq]
        let i : Fin 48 := ⟨(unpackNatByte uRowArgsPacked k.val) % 48, Nat.mod_lt _ (by decide)⟩
        have hrow : ∀ j : Fin 48, A48Entry ⟨k.val + 25, by omega⟩ j =
            (if j = i then 1 else 0) + (if j = uIdxFast i then 1 else 0) +
              (if j = u2IdxFast i then 1 else 0) := A48_uRow_spec k
        simp_rw [hrow, Int.cast_add, add_mul, Finset.sum_add_distrib,
          hsingle i, hsingle (uIdxFast i), hsingle (u2IdxFast i)]
        have hu1_eq : modSym (cosetSL2 i * matU) = modSym (cosetSL2 (uIdxFast i)) := by
          have h10 : (cosetSL2 i * matU) 1 0 = cosetDEntry i.val := by
            change ((cosetSL2 i).1 * matU.1) 1 0 = _
            simp [cosetSL2, matU, Matrix.mul_apply, Fin.sum_univ_two]
          have h11 : (cosetSL2 i * matU) 1 1 = -(cosetCEntry i.val + cosetDEntry i.val) := by
            change ((cosetSL2 i).1 * matU.1) 1 1 = _
            simp [cosetSL2, matU, Matrix.mul_apply, Fin.sum_univ_two]; ring
          unfold uIdxFast
          have hm := modSym_eq_cosetSL2 (cosetSL2 i * matU)
          rw [h10, h11] at hm
          push_cast at hm
          exact hm
        have hu2_eq : modSym (cosetSL2 i * (matU * matU)) = modSym (cosetSL2 (u2IdxFast i)) := by
          have hU2 : (matU * matU).1 = !![-1, 1; -1, 0] := by decide
          have h10 : (cosetSL2 i * (matU * matU)) 1 0 = -(cosetCEntry i.val + cosetDEntry i.val) := by
            change ((cosetSL2 i).1 * (matU * matU).1) 1 0 = _
            rw [hU2]; simp [cosetSL2, Matrix.mul_apply, Fin.sum_univ_two]; ring
          have h11 : (cosetSL2 i * (matU * matU)) 1 1 = cosetCEntry i.val := by
            change ((cosetSL2 i).1 * (matU * matU).1) 1 1 = _
            rw [hU2]; simp [cosetSL2, Matrix.mul_apply, Fin.sum_univ_two]
          unfold u2IdxFast
          have hm := modSym_eq_cosetSL2 (cosetSL2 i * (matU * matU))
          rw [h10, h11] at hm
          push_cast at hm
          exact hm
        rw [← hu1_eq, ← hu2_eq]
        exact modSym_mul_U (cosetSL2 i)
      · by_cases hj40 : e.val = 40
        · have he_eq : e = ⟨40, by decide⟩ := Fin.ext hj40
          rw [he_eq]
          let i4 : Fin 48 := ⟨4, by decide⟩
          have hrow : ∀ j : Fin 48, A48Entry ⟨40, by decide⟩ j =
              (if j = jIdxFast i4 then 1 else 0) - (if j = i4 then 1 else 0) := A48_jRow_spec
          simp_rw [hrow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
            hsingle (jIdxFast i4), hsingle i4]
          have hj_eq : modSym (conjJ (cosetSL2 i4)) = modSym (cosetSL2 (jIdxFast i4)) := by
            have h10 : (conjJ (cosetSL2 i4)) 1 0 = -cosetCEntry i4.val := rfl
            have h11 : (conjJ (cosetSL2 i4)) 1 1 = cosetDEntry i4.val := rfl
            unfold jIdxFast
            have hm := modSym_eq_cosetSL2 (conjJ (cosetSL2 i4))
            rw [h10, h11] at hm
            push_cast at hm
            exact hm
          rw [← hj_eq, modSym_conjJ]
          ring
        · let t : Fin 7 := ⟨e.val - 41, by omega⟩
          have he_eq : e = ⟨t.val + 41, by omega⟩ := by ext; dsimp [t]; omega
          rw [he_eq]
          set b := t5PairB t
          set r := t5PairR t
          have hr : 0 < r := t5PairR_pos t
          simp_rw [A48_t5Row_spec t]
          unfold hecke5Row
          simp_rw [sumRange_eq_finset_sum 5, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
            Int.cast_sum, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range 5)]
          rw [← phiCusp_re_eq_sum_bezoutVec (5 * b) r hr,
            ← phiCusp_re_eq_sum_bezoutVec b r hr]
          have h5r : 0 < 5 * r := Nat.mul_pos (by decide) hr
          have hsum5 :
              (∑ k ∈ Finset.range 5, ∑ j : Fin 48,
                (bezoutVec (b + (k : ℤ) * (r : ℤ)) (5 * r) j : ℝ) * modSym (cosetSL2 j)) =
              ∑ k : Fin 5, (phiCusp (b + (k.val : ℤ) * (r : ℤ)) (5 * r) h5r).re := by
            have h1 := Fin.sum_univ_eq_sum_range
              (fun k : ℕ ↦ (phiCusp (b + (k : ℤ) * (r : ℤ)) (5 * r) h5r).re) 5
            rw [h1]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact (phiCusp_re_eq_sum_bezoutVec (b + (k : ℤ) * (r : ℤ)) (5 * r) h5r).symm
          rw [hsum5]
          have hhecke := congrArg Complex.re
            (phiCusp_hecke_prime (ℓ := 5) (by decide) (by decide) (by decide) b r hr)
          rw [Complex.add_re, complex_re_sum, x024An_five] at hhecke
          have hrhs : (((-2 : ℤ) : ℂ) * phiCusp b r hr).re = -2 * (phiCusp b r hr).re := by
            have : ((-2 : ℤ) : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
            rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
          rw [hrhs, Nat.cast_ofNat] at hhecke
          linarith

/-- **Complete Evaluation of the `48` `Γ₀(24)` Modular Symbols**:
For every `i : Fin 48`, `modSym (cosetSL2 i) = (maninVal i : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve)`. -/
theorem modSym_cosetSL2_eq (i : Fin 48) :
    modSym (cosetSL2 i) = (maninVal i : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve) := by
  set ω₀ : ℝ := (1 / 8 : ℝ) * realPeriod x024Curve
  have hcomb :
      (∑ e : Fin 48, (W8Entry i e : ℝ) * (∑ j : Fin 48, (A48Entry e j : ℝ) * modSym (cosetSL2 j))) =
        ∑ e : Fin 48, (W8Entry i e : ℝ) * (if e = 0 then ω₀ else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [A48_system_holds e]
  have hrhs :
      (∑ e : Fin 48, (W8Entry i e : ℝ) * (if e = 0 then ω₀ else 0)) =
        8 * ((maninVal i : ℝ) * ω₀) := by
    have hfn : ∀ e : Fin 48,
        (W8Entry i e : ℝ) * (if e = 0 then ω₀ else 0) =
          if e = 0 then (W8Entry i 0 : ℝ) * ω₀ else 0 := by
      intro e
      by_cases he : e = 0
      · subst he; simp only [↓reduceIte]
      · simp only [he, ↓reduceIte, mul_zero]
    simp_rw [hfn]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W8_col0_spec i,
      Int.cast_mul, Int.cast_ofNat]
    ring
  have hlhs :
      (∑ e : Fin 48, (W8Entry i e : ℝ) * (∑ j : Fin 48, (A48Entry e j : ℝ) * modSym (cosetSL2 j))) =
        8 * modSym (cosetSL2 i) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hdiag : ∀ j : Fin 48,
        (∑ e : Fin 48, (W8Entry i e : ℝ) * (A48Entry e j : ℝ)) = if i = j then 8 else 0 := by
      intro j
      have hZ := W8_mul_A48_spec i j
      rw [sumFin48_eq_univ_sum] at hZ
      have hR : ((∑ e : Fin 48, W8Entry i e * A48Entry e j : ℤ) : ℝ) =
          ((if i = j then (8 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
      push_cast at hR
      exact hR
    simp_rw [hdiag]
    have hfn : ∀ j : Fin 48,
        (if i = j then (8 : ℝ) else 0) * modSym (cosetSL2 j) =
          if j = i then 8 * modSym (cosetSL2 i) else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij; simp only [↓reduceIte]
      · have hne : i ≠ j := fun h ↦ hij h.symm
        simp only [hij, hne, ↓reduceIte, zero_mul]
    simp_rw [hfn]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlhs, hrhs] at hcomb
  linarith

/-- Computable integer period factor `maninPhi u r : ℤ` attached to `(phiCusp u r _).re`. -/
def maninPhi (u : ℤ) (r : ℕ) : ℤ :=
  sumFin48 (fun i ↦ bezoutVec u r i * maninVal i)

theorem maninPhi_eq_sum (u : ℤ) (r : ℕ) :
    maninPhi u r = ∑ i : Fin 48, bezoutVec u r i * maninVal i :=
  sumFin48_eq_univ_sum (fun i ↦ bezoutVec u r i * maninVal i)

/-- **Exact Rational-Integer Cusp-Period Formula for All `u : ℤ` and `r > 0`**:
`(phiCusp u r hr).re = (maninPhi u r : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve)`. -/
theorem phiCusp_re_eq_maninPhi (u : ℤ) (r : ℕ) (hr : 0 < r) :
    (phiCusp u r hr).re = (maninPhi u r : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve) := by
  rw [phiCusp_re_eq_sum_bezoutVec u r hr, maninPhi_eq_sum]
  simp_rw [modSym_cosetSL2_eq, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]

theorem maninPhi_zero_one : maninPhi 0 1 = 1 := by
  decide

private theorem eq_of_mul_eighth_realPeriod_eq {a b : ℤ}
    (h : (a : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve) =
      (b : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve)) : a = b := by
  have hpos : 0 < (1 / 8 : ℝ) * realPeriod x024Curve :=
    mul_pos (by norm_num) realPeriod_x024Curve_pos
  exact Int.cast_injective (mul_right_cancel₀ hpos.ne' h)

theorem maninPhi_periodic (u k : ℤ) {r : ℕ} (hr : 0 < r) :
    maninPhi (u + k * (r : ℤ)) r = maninPhi u r := by
  apply eq_of_mul_eighth_realPeriod_eq
  rw [← phiCusp_re_eq_maninPhi _ r hr, ← phiCusp_re_eq_maninPhi u r hr,
    phiCusp_periodic u k r hr]

theorem maninPhi_neg (u : ℤ) {r : ℕ} (hr : 0 < r) :
    maninPhi (-u) r = maninPhi u r := by
  apply eq_of_mul_eighth_realPeriod_eq
  rw [← phiCusp_re_eq_maninPhi (-u) r hr, ← phiCusp_re_eq_maninPhi u r hr,
    phiCusp_neg u r hr, Complex.star_def, Complex.conj_re]

theorem maninPhi_scale {m : ℕ} (hm : 0 < m) (u : ℤ) {r : ℕ} (hr : 0 < r) :
    maninPhi ((m : ℤ) * u) (m * r) = maninPhi u r := by
  apply eq_of_mul_eighth_realPeriod_eq
  rw [← phiCusp_re_eq_maninPhi _ _ (Nat.mul_pos hm hr),
    ← phiCusp_re_eq_maninPhi u r hr, phiCusp_scale m hm u r hr]

theorem maninPhi_zero {r : ℕ} (hr : 0 < r) : maninPhi 0 r = 1 := by
  have h := maninPhi_scale hr 0 Nat.one_pos
  simpa [maninPhi_zero_one] using h

/-- **Exact Integer Hecke `T_ℓ` Identity for `maninPhi` at Every Prime `ℓ ≥ 5`**. -/
theorem maninPhi_hecke_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3)
    (b : ℤ) {r : ℕ} (hr : 0 < r) :
    maninPhi ((ℓ : ℤ) * b) r +
      (∑ k : Fin ℓ, maninPhi (b + (k.val : ℤ) * (r : ℤ)) (ℓ * r)) =
      x024An ℓ * maninPhi b r := by
  apply eq_of_mul_eighth_realPeriod_eq
  have hhecke := congrArg Complex.re (phiCusp_hecke_prime hℓ hℓ2 hℓ3 b r hr)
  rw [Complex.add_re, complex_re_sum] at hhecke
  have hrhs : ((x024An ℓ : ℂ) * phiCusp b r hr).re =
      (x024An ℓ : ℝ) * (phiCusp b r hr).re := by
    have : (x024An ℓ : ℂ) = ((x024An ℓ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hrhs] at hhecke
  have hℓr : 0 < ℓ * r := Nat.mul_pos hℓ.pos hr
  simp_rw [phiCusp_re_eq_maninPhi ((ℓ : ℤ) * b) r hr,
    phiCusp_re_eq_maninPhi _ (ℓ * r) hℓr,
    phiCusp_re_eq_maninPhi b r hr] at hhecke
  rw [Int.cast_add, Int.cast_sum, Int.cast_mul, add_mul, Finset.sum_mul]
  linarith

/-- Mod-`4` cusp potential `cuspMod4 : ZMod 24 → ZMod 4` classifying cusps by `gcdFast c.val 24`. -/
def cuspMod4 (c : ZMod 24) : ZMod 4 :=
  let g := gcdFast c.val 24
  if g = 1 then 1
  else if g = 2 then 3
  else if g = 3 then 3
  else if g = 6 then 1
  else if g = 8 then 2
  else if g = 12 then 2
  else 0

private theorem maninVal_p1Index_mod4_fin :
    ∀ c d : Fin 24,
      gcdFast (gcdFast c.val d.val) 24 = 1 →
      (maninVal (p1Index (c.val : ZMod 24) (d.val : ZMod 24)) : ZMod 4) =
        cuspMod4 (d.val : ZMod 24) - cuspMod4 (c.val : ZMod 24) := by
  decide

private theorem maninVal_p1Index_mod4 (c d : ZMod 24)
    (hprim : Nat.gcd (Nat.gcd c.val d.val) 24 = 1) :
    (maninVal (p1Index c d) : ZMod 4) = cuspMod4 d - cuspMod4 c := by
  let cf : Fin 24 := ⟨c.val, c.val_lt⟩
  let df : Fin 24 := ⟨d.val, d.val_lt⟩
  have hprim' : gcdFast (gcdFast cf.val df.val) 24 = 1 := by
    simpa [gcdFast_eq_gcd, cf, df] using hprim
  have h := maninVal_p1Index_mod4_fin cf df hprim'
  simpa [cf, df, ZMod.natCast_zmod_val] using h

/-- **Mod-`4` Cusp Potential Theorem**:
For every reduced fraction `u / r` (`0 < r`, `Int.gcd u (r : ℤ) = 1`),
`(maninPhi u r : ZMod 4) = cuspMod4 (r : ZMod 24)`. -/
theorem maninPhi_mod4_eq_cuspMod4 (u : ℤ) {r : ℕ} (hr : 0 < r)
    (hcop : Int.gcd u (r : ℤ) = 1) :
    (maninPhi u r : ZMod 4) = cuspMod4 (r : ZMod 24) := by
  have hfuel : ∀ (m : ℕ) (hm : 0 < m) (v : ℤ), Int.gcd v (m : ℤ) = 1 →
      ((∑ i : Fin 48, bezoutVecFuel m v m i * maninVal i : ℤ) : ZMod 4) =
        cuspMod4 (m : ZMod 24) := by
    intro m
    refine Nat.strong_induction_on m fun m ih hm v hv ↦ ?_
    by_cases h1 : m ≤ 1
    · have hm1 : m = 1 := by omega
      subst hm1
      have hvec : ∀ i : Fin 48, bezoutVecFuel 1 v 1 i * maninVal i =
          if i = 0 then maninVal 0 else 0 := by
        intro i
        by_cases hi : i = 0
        · subst hi; simp [bezoutVecFuel]
        · have hival : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [bezoutVecFuel, hi, hival]
      simp_rw [hvec]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      decide
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hx_pos, hx_lt, hbez, hcop_yx⟩ := bezoutXY_spec v hm2 hv
      set x₀ := bezoutX v m
      set y₀ := bezoutY v m
      have hstep : bezoutVecFuel m v m =
          fun i ↦ bezoutVecFuel x₀ y₀ x₀ i +
            (if i = p1Index (x₀ : ZMod 24) (m : ZMod 24) then 1 else 0) := by
        rcases m with _ | m'
        · omega
        · ext i
          simp only [bezoutVecFuel, h1, ↓reduceIte]
          rw [bezoutVecFuel_eq_of_le m' y₀ x₀ (by omega)]
      rw [hstep]
      simp only [add_mul, Finset.sum_add_distrib, Int.cast_add]
      rw [ih x₀ hx_lt hx_pos y₀ hcop_yx]
      have hsingle :
          (∑ i : Fin 48,
            (if i = p1Index (x₀ : ZMod 24) (m : ZMod 24) then (1 : ℤ) else 0) * maninVal i) =
          maninVal (p1Index (x₀ : ZMod 24) (m : ZMod 24)) := by
        have hfn : ∀ i : Fin 48,
            (if i = p1Index (x₀ : ZMod 24) (m : ZMod 24) then (1 : ℤ) else 0) * maninVal i =
              if i = p1Index (x₀ : ZMod 24) (m : ZMod 24) then
                maninVal (p1Index (x₀ : ZMod 24) (m : ZMod 24)) else 0 := by
          intro i
          by_cases hi : i = p1Index (x₀ : ZMod 24) (m : ZMod 24)
          · subst hi; simp only [↓reduceIte, one_mul]
          · simp only [hi, ↓reduceIte, zero_mul]
        simp_rw [hfn]; simp
      rw [hsingle]
      have hprim := prim24_of_bezout ⟨v % (m : ℤ), y₀, hbez⟩
      have hcast_x : ((x₀ : ℤ) : ZMod 24) = (x₀ : ZMod 24) := Int.cast_natCast x₀
      have hcast_m : ((m : ℤ) : ZMod 24) = (m : ZMod 24) := Int.cast_natCast m
      rw [hcast_x, hcast_m] at hprim
      rw [maninVal_p1Index_mod4 (x₀ : ZMod 24) (m : ZMod 24) hprim]
      ring
  have hbv : bezoutVec u r = bezoutVecFuel r u r := by
    unfold bezoutVec
    rw [xgcdInt_fst_eq_gcd u hr, hcop]
    simp [hr.ne']
  rw [maninPhi_eq_sum, hbv]
  exact hfuel r hr u hcop

theorem maninPhi_mod4_eq_one (u : ℤ) {r : ℕ} (hr : 0 < r)
    (hcop : Int.gcd u (r : ℤ) = 1) (h24 : Nat.Coprime r 24) :
    (maninPhi u r : ZMod 4) = 1 := by
  rw [maninPhi_mod4_eq_cuspMod4 u hr hcop]
  unfold cuspMod4
  have hval : (r : ZMod 24).val = r % 24 := ZMod.val_natCast (n := 24) r
  have hgcd : gcdFast (r : ZMod 24).val 24 = 1 := by
    rw [gcdFast_eq_gcd, hval, ← Nat.gcd_rec 24 r, Nat.gcd_comm 24 r]
    exact h24
  dsimp only
  rw [hgcd]
  rfl

theorem four_dvd_maninPhi_sub_one (u : ℤ) {r : ℕ} (hr : 0 < r)
    (hcop : Int.gcd u (r : ℤ) = 1) (h24 : Nat.Coprime r 24) :
    (4 : ℤ) ∣ maninPhi u r - 1 := by
  change ((4 : ℕ) : ℤ) ∣ maninPhi u r - 1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [maninPhi_mod4_eq_one u hr hcop h24, sub_self]

end ManinTableAndModFourPotential


/-! ## Section 4: `p`-Independent Odd Rational Quadratic-Twist Factor `x024TwistRatFactor q` -/

section RationalQuadraticTwistOddFactor

/-- Exposed Euler-criterion Legendre sign `(b / q) ∈ {-1, 1}` for `1 ≤ b ≤ q - 1`. -/
def eulerSign (q b : ℕ) : ℤ :=
  if (b ^ ((q - 1) / 2)) % q = 1 then 1 else -1

/-- Exposed rational quadratic-twist Manin sum `∑_{b = 1}^{q - 1} (b / q) · maninPhi b q`. -/
def x024TwistManinSum (q : ℕ) : ℤ :=
  sumRange (q - 1) (fun k ↦ eulerSign q (k + 1) * maninPhi ((k + 1 : ℕ) : ℤ) q)

/-- Sign `±1` of the real quadratic Gauss sum `gaussSum (quadTwistChar q) ZMod.stdAddChar`. -/
def x024TwistGaussSign (q : ℕ) [Fact q.Prime] : ℤ :=
  if 0 ≤ (gaussSum (quadTwistChar q) ZMod.stdAddChar).re then 1 else -1

/-- **`p`-Independent Rational Quadratic-Twist Central `L`-Factor `M_q : ℤ`**:
Normalized integer central value `L(X₀(24)^{(q)}, 1) / Ω_ℝ(X₀(24)^{(q)})` over `ℚ`. -/
def x024TwistRatFactor (q : ℕ) [Fact q.Prime] : ℤ :=
  x024TwistGaussSign q * (x024TwistManinSum q / 8)

private theorem zmod_sum_eq_zero_add_Icc {R : Type*} [AddCommMonoid R]
    (r : ℕ) [hr : Fact r.Prime] (f : ZMod r → R) :
    (∑ x : ZMod r, f x) = f 0 + ∑ b ∈ Finset.Icc 1 (r - 1), f (b : ZMod r) := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have huniv : (Finset.univ : Finset (ZMod r)) =
      insert (0 : ZMod r) ((Finset.Icc 1 (r - 1)).image (fun b : ℕ ↦ (b : ZMod r))) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, true_iff]
    by_cases hx0 : x.val = 0
    · left; rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
    · right
      refine ⟨x.val, ⟨by omega, ?_⟩, ZMod.natCast_zmod_val x⟩
      have := x.val_lt; omega
  have hnot_mem : (0 : ZMod r) ∉ (Finset.Icc 1 (r - 1)).image (fun b : ℕ ↦ (b : ZMod r)) := by
    rw [Finset.mem_image]
    rintro ⟨b, hb, h0⟩
    rw [Finset.mem_Icc] at hb
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hb.1 h0
    omega
  have hinj : Set.InjOn (fun b : ℕ ↦ (b : ZMod r)) (Finset.Icc 1 (r - 1)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hb₁ hb₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  rw [huniv, Finset.sum_insert hnot_mem, Finset.sum_image hinj]

private theorem sum_Icc_eq_two_mul_half {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (F : ℕ → ℤ) (hsym : ∀ k ∈ Finset.Icc 1 (m - 1), F (m - k) = F k) :
    (∑ k ∈ Finset.Icc 1 (m - 1), F k) = 2 * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), F k := by
  set h := (m - 1) / 2
  have hpart : Finset.Icc 1 (m - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (m - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (m - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hbij : (∑ k ∈ Finset.Icc (h + 1) (m - 1), F k) = ∑ k ∈ Finset.Icc 1 h, F k := by
    refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨m - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      have hmem : m - k ∈ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
      have hsub : m - (m - k) = k := by omega
      have hs := hsym (m - k) hmem
      rwa [hsub] at hs
  rw [hbij, two_mul]

private theorem eulerSign_eq_quadraticChar {q : ℕ} [hq : Fact q.Prime] (hq24 : q % 24 = 5)
    {b : ℕ} (hb : b ∈ Finset.Icc 1 (q - 1)) :
    eulerSign q b = quadraticChar (ZMod q) (b : ZMod q) := by
  simp only [Finset.mem_Icc] at hb
  have hq_gt1 : 1 < q := hq.out.one_lt
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hb.1 h0
    omega
  have hchar2 : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hpow := quadraticChar_eq_pow_of_char_ne_two' hchar2 (b : ZMod q)
  rw [ZMod.card] at hpow
  have hdiv : q / 2 = (q - 1) / 2 := by omega
  rw [hdiv, ← Nat.cast_pow] at hpow
  unfold eulerSign
  split_ifs with hmod
  · have h1 : ((b ^ ((q - 1) / 2) : ℕ) : ZMod q) = 1 := by
      rw [← ZMod.val_eq_one hq_gt1, ZMod.val_natCast]
      exact hmod
    rw [h1] at hpow
    rcases quadraticChar_dichotomy hb_ne with hq1 | hqm1
    · exact hq1.symm
    · exfalso
      rw [hqm1, Int.cast_neg, Int.cast_one] at hpow
      have h20 : (2 : ZMod q) = 0 := by linear_combination -hpow
      rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h20
      have := Nat.le_of_dvd (by decide) h20
      omega
  · rcases quadraticChar_dichotomy hb_ne with hq1 | hqm1
    · exfalso
      rw [hq1, Int.cast_one] at hpow
      have hval := congrArg ZMod.val hpow
      rw [ZMod.val_natCast, ZMod.val_one'' hq.out.ne_one] at hval
      exact hmod hval.symm
    · exact hqm1.symm

private theorem x024TwistManinSum_eq_Icc (q : ℕ) :
    x024TwistManinSum q =
      ∑ b ∈ Finset.Icc 1 (q - 1), eulerSign q b * maninPhi (b : ℤ) q := by
  unfold x024TwistManinSum
  rw [sumRange_eq_finset_sum]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k₁ _ k₂ _ h; omega
  · intro b hb; rw [Finset.mem_Icc] at hb
    exact ⟨b - 1, by rw [Finset.mem_range]; omega, by omega⟩
  · intro k _; rfl

private theorem x024An_prime_eq_sub_card {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    x024An q = (q : ℤ) + 1 -
      (Nat.card (x024CurveInt.baseChange (ZMod q)).toAffine.Point : ℤ) := by
  rw [← x024Curve_LFunction_eq_x024An q]
  have hchar := (x024AlgCurve_LFunction_characterization.2.2.2.2 hq hq2 hq3).1
  have hcurve : x024AlgCurveInt = x024CurveInt :=
    (splitCubicCurve_eq_cubicTwoTorsionCurve (-2 : ℤ) 1 2).symm
  rwa [show x024AlgCurve = x024Curve from rfl, hcurve] at hchar

private theorem coprime_twentyFour_of_mod_eq_five {q : ℕ} (hq24 : q % 24 = 5) :
    Nat.Coprime q 24 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec 24 q, hq24]
  decide

private theorem int_gcd_eq_one_of_prime_of_mem_Icc {q : ℕ} (hq : q.Prime)
    {b : ℕ} (hb : b ∈ Finset.Icc 1 (q - 1)) :
    Int.gcd (b : ℤ) (q : ℤ) = 1 := by
  rw [Finset.mem_Icc] at hb
  change Nat.gcd b q = 1
  rw [Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one, hq.coprime_iff_not_dvd]
  intro hdvd
  have := Nat.le_of_dvd hb.1 hdvd
  omega

private theorem sum_quadraticChar_Icc_eq_zero {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) :
    (∑ b ∈ Finset.Icc 1 (q - 1), quadraticChar (ZMod q) (b : ZMod q)) = 0 := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq2
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
  have hne1 : quadraticChar (ZMod q) ≠ 1 := by
    intro h1
    have := DFunLike.congr_fun h1 (u : ZMod q)
    rw [hu, MulChar.one_apply u.isUnit] at this
    omega
  have hsum_all : (∑ x : ZMod q, quadraticChar (ZMod q) x) = 0 :=
    MulChar.sum_eq_zero_of_ne_one hne1
  have hsplit := zmod_sum_eq_zero_add_Icc q (quadraticChar (ZMod q))
  rw [MulChar.map_zero, zero_add] at hsplit
  exact hsplit.symm.trans hsum_all

private theorem sixteen_dvd_x024TwistManinSum_add_card {q : ℕ} [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    (16 : ℤ) ∣ x024TwistManinSum q +
      (Nat.card (x024CurveInt.baseChange (ZMod q)).toAffine.Point : ℤ) := by
  have hq_pos : 0 < q := hq.out.pos
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hcop24 := coprime_twentyFour_of_mod_eq_five hq24
  set Nq : ℤ := (Nat.card (x024CurveInt.baseChange (ZMod q)).toAffine.Point : ℤ)
  have hhecke0 := maninPhi_hecke_prime hq.out hq2 hq3 0 Nat.one_pos
  simp only [mul_zero, Nat.cast_one, mul_one, zero_add, maninPhi_zero_one] at hhecke0
  have hsum_fin :
      (∑ k : Fin q, maninPhi (k.val : ℤ) q) =
        1 + ∑ b ∈ Finset.Icc 1 (q - 1), maninPhi (b : ℤ) q := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ maninPhi (k : ℤ) q) q]
    have hrg : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (q - 1) := by simp
    rw [hrg, Finset.sum_insert h0_not, Nat.cast_zero, maninPhi_zero hq_pos]
  rw [hsum_fin, x024An_prime_eq_sub_card hq.out hq2 hq3] at hhecke0
  have hsum_manin : (∑ b ∈ Finset.Icc 1 (q - 1), maninPhi (b : ℤ) q) = ((q - 1 : ℕ) : ℤ) - Nq := by
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    linarith
  have hsum_qc := sum_quadraticChar_Icc_eq_zero (q := q) hq2
  have hS_eq : x024TwistManinSum q =
      ∑ b ∈ Finset.Icc 1 (q - 1), quadraticChar (ZMod q) (b : ZMod q) * maninPhi (b : ℤ) q := by
    rw [x024TwistManinSum_eq_Icc]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [eulerSign_eq_quadraticChar hq24 hb]
  have hdiff_id :
      x024TwistManinSum q + Nq =
        ∑ b ∈ Finset.Icc 1 (q - 1),
          (quadraticChar (ZMod q) (b : ZMod q) - 1) * (maninPhi (b : ℤ) q - 1) := by
    have hexp :
        (∑ b ∈ Finset.Icc 1 (q - 1),
          (quadraticChar (ZMod q) (b : ZMod q) - 1) * (maninPhi (b : ℤ) q - 1)) =
        (∑ b ∈ Finset.Icc 1 (q - 1), quadraticChar (ZMod q) (b : ZMod q) * maninPhi (b : ℤ) q) -
          (∑ b ∈ Finset.Icc 1 (q - 1), maninPhi (b : ℤ) q) -
          (∑ b ∈ Finset.Icc 1 (q - 1), quadraticChar (ZMod q) (b : ZMod q)) +
          (∑ _b ∈ Finset.Icc 1 (q - 1), (1 : ℤ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hcard_one : (∑ _b ∈ Finset.Icc 1 (q - 1), (1 : ℤ)) = ((q - 1 : ℕ) : ℤ) := by
      simp
    rw [hexp, ← hS_eq, hsum_manin, hsum_qc, hcard_one]
    ring
  rw [hdiff_id]
  have hqc_neg1 : quadraticChar (ZMod q) (-1 : ZMod q) = 1 := by
    have h := quadTwistChar_neg_one_of_mod_four_eq_one q hq4
    unfold quadTwistChar at h
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom] at h
    exact_mod_cast h
  have hsym : ∀ b ∈ Finset.Icc 1 (q - 1),
      (quadraticChar (ZMod q) ((q - b : ℕ) : ZMod q) - 1) * (maninPhi ((q - b : ℕ) : ℤ) q - 1) =
        (quadraticChar (ZMod q) (b : ZMod q) - 1) * (maninPhi (b : ℤ) q - 1) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hcast_zmod : ((q - b : ℕ) : ZMod q) = (-1 : ZMod q) * (b : ZMod q) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_one_mul]
    have hqc_sym : quadraticChar (ZMod q) ((q - b : ℕ) : ZMod q) =
        quadraticChar (ZMod q) (b : ZMod q) := by
      rw [hcast_zmod, map_mul, hqc_neg1, one_mul]
    have hmp_sym : maninPhi ((q - b : ℕ) : ℤ) q = maninPhi (b : ℤ) q := by
      have hZ : ((q - b : ℕ) : ℤ) = -(b : ℤ) + 1 * (q : ℤ) := by omega
      rw [hZ, maninPhi_periodic (-(b : ℤ)) 1 hq_pos, maninPhi_neg (b : ℤ) hq_pos]
    rw [hqc_sym, hmp_sym]
  rw [sum_Icc_eq_two_mul_half (by omega) (by omega) _ hsym]
  have h8_sum : (8 : ℤ) ∣
      ∑ b ∈ Finset.Icc 1 ((q - 1) / 2),
        (quadraticChar (ZMod q) (b : ZMod q) - 1) * (maninPhi (b : ℤ) q - 1) := by
    refine Finset.dvd_sum fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    have hb_full : b ∈ Finset.Icc 1 (q - 1) := by rw [Finset.mem_Icc]; omega
    have hb_ne : (b : ZMod q) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd hb.1 h0; omega
    have h2 : (2 : ℤ) ∣ quadraticChar (ZMod q) (b : ZMod q) - 1 := by
      rcases quadraticChar_dichotomy hb_ne with h1 | hm1
      · rw [h1]; exact ⟨0, by norm_num⟩
      · rw [hm1]; exact ⟨-1, by norm_num⟩
    have h4 : (4 : ℤ) ∣ maninPhi (b : ℤ) q - 1 :=
      four_dvd_maninPhi_sub_one (b : ℤ) hq_pos
        (int_gcd_eq_one_of_prime_of_mem_Icc hq.out hb_full) hcop24
    simpa [show (2 : ℤ) * 4 = 8 by norm_num] using mul_dvd_mul h2 h4
  rcases h8_sum with ⟨k, hk⟩
  exact ⟨k, by rw [hk]; ring⟩

private theorem eight_dvd_and_not_sixteen_dvd_of_padicValNat_three {N : ℕ}
    (hval : padicValNat 2 N = 3) : 8 ∣ N ∧ ¬ (16 ∣ N) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : N ≠ 0 := by
    intro h0
    rw [h0] at hval
    simp at hval
  have h8 : 2 ^ 3 ∣ N := (padicValNat_dvd_iff_le hne).mpr (by rw [hval])
  have h16 : ¬ (2 ^ 4 ∣ N) := by
    rw [padicValNat_dvd_iff_le hne, hval]
    omega
  exact ⟨h8, h16⟩

theorem eight_dvd_and_not_sixteen_dvd_x024TwistManinSum {q : ℕ} [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    (8 : ℤ) ∣ x024TwistManinSum q ∧ ¬ ((16 : ℤ) ∣ x024TwistManinSum q) := by
  set C := Nat.card (x024CurveInt.baseChange (ZMod q)).toAffine.Point
  obtain ⟨h8C_nat, hnot16C_nat⟩ := eight_dvd_and_not_sixteen_dvd_of_padicValNat_three
    (padicValNat_two_card_x024Curve_zmod_eq_three hq24)
  have h8C : (8 : ℤ) ∣ (C : ℤ) := Int.ofNat_dvd.mpr h8C_nat
  have hnot16C : ¬ ((16 : ℤ) ∣ (C : ℤ)) := fun h ↦ hnot16C_nat (Int.ofNat_dvd.mp h)
  have h16_sum := sixteen_dvd_x024TwistManinSum_add_card hq24
  have h8_sum : (8 : ℤ) ∣ x024TwistManinSum q + (C : ℤ) :=
    dvd_trans ⟨2, by norm_num⟩ h16_sum
  refine ⟨?_, ?_⟩
  · have h := dvd_sub h8_sum h8C
    rwa [add_sub_cancel_right] at h
  · intro h16S
    have h := dvd_sub h16_sum h16S
    rw [add_sub_cancel_left] at h
    exact hnot16C h

/-- **`x024TwistRatFactor q` Is Odd (Hence Nonzero) for Every Prime `q % 24 = 5`**. -/
theorem not_two_dvd_x024TwistRatFactor (q : ℕ) [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    ¬ ((2 : ℤ) ∣ x024TwistRatFactor q) := by
  obtain ⟨h8, hnot16⟩ := eight_dvd_and_not_sixteen_dvd_x024TwistManinSum hq24
  have hmul : 8 * (x024TwistManinSum q / 8) = x024TwistManinSum q :=
    Int.mul_ediv_cancel' h8
  have hodd_div : ¬ ((2 : ℤ) ∣ x024TwistManinSum q / 8) := by
    rintro ⟨k, hk⟩
    apply hnot16
    refine ⟨k, ?_⟩
    linarith
  intro h2
  unfold x024TwistRatFactor x024TwistGaussSign at h2
  split_ifs at h2
  · rw [one_mul] at h2; exact hodd_div h2
  · rw [neg_one_mul, dvd_neg] at h2; exact hodd_div h2

/-- **Exact Central `L`-Value Identity Over `ℚ` for `x024Twist q` (`q % 24 = 5`)**. -/
theorem x024TwistEntireL_one_eq_x024TwistRatFactor
    (q : ℕ) [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    0 < realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ)) ∧
    x024TwistEntireL q 1 =
      (((x024TwistRatFactor q : ℝ) *
        realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ)) : ℝ) : ℂ) := by
  have hq_pos : 0 < q := hq.out.pos
  have hq4 : q % 4 = 1 := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR_pos
  have hper_eq : realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ)) =
      realPeriod x024Curve / Real.sqrt (q : ℝ) := by
    rw [realWeierstrassPeriod_map_rat_eq_realPeriod, realPeriod_x024Twist_eq hq_pos]
  have hper_pos : 0 < realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ)) := by
    rw [hper_eq]
    exact div_pos realPeriod_x024Curve_pos hsqrt_pos
  refine ⟨hper_pos, ?_⟩
  rw [x024TwistEntireL_one q hq24]
  have hsum_zmod :
      (∑ b : ZMod q, quadTwistChar q b * ((phiCusp (b.val : ℤ) q hq_pos).re : ℂ)) =
        ((x024TwistManinSum q : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve) : ℝ) := by
    rw [zmod_sum_eq_zero_add_Icc q, MulChar.map_zero, zero_mul, zero_add]
    have hterms :
        (∑ b ∈ Finset.Icc 1 (q - 1),
          quadTwistChar q (b : ZMod q) * ((phiCusp ((b : ZMod q).val : ℤ) q hq_pos).re : ℂ)) =
        ∑ b ∈ Finset.Icc 1 (q - 1),
          (((eulerSign q b * maninPhi (b : ℤ) q : ℤ) : ℝ) *
            ((1 / 8 : ℝ) * realPeriod x024Curve) : ℂ) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_lt : b < q := by rw [Finset.mem_Icc] at hb; omega
      rw [ZMod.val_natCast_of_lt hb_lt, phiCusp_re_eq_maninPhi (b : ℤ) q hq_pos]
      have hqc : quadTwistChar q (b : ZMod q) = (eulerSign q b : ℂ) := by
        unfold quadTwistChar
        simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
        rw [eulerSign_eq_quadraticChar hq24 hb]
      rw [hqc]
      push_cast
      ring
    rw [hterms, ← Finset.sum_mul, x024TwistManinSum_eq_Icc]
    push_cast
    rfl
  rw [hsum_zmod]
  obtain ⟨h8, _⟩ := eight_dvd_and_not_sixteen_dvd_x024TwistManinSum hq24
  have hdiv8 : (x024TwistManinSum q : ℝ) * (1 / 8 : ℝ) =
      ((x024TwistManinSum q / 8 : ℤ) : ℝ) := by
    have hmul : 8 * (x024TwistManinSum q / 8) = x024TwistManinSum q := Int.mul_ediv_cancel' h8
    have hmulR : (8 : ℝ) * ((x024TwistManinSum q / 8 : ℤ) : ℝ) = (x024TwistManinSum q : ℝ) := by
      exact_mod_cast hmul
    linarith
  rw [hper_eq]
  have hsqrt_ne : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  rcases gaussSum_quadTwistChar_eq_sqrt_or_neg_sqrt q hq4 with hpos | hneg
  · have hsign : x024TwistGaussSign q = 1 := by
      unfold x024TwistGaussSign
      rw [hpos, Complex.ofReal_re]
      exact ite_eq_left hsqrt_pos.le
    unfold x024TwistRatFactor
    rw [hpos, hsign, one_mul]
    have h1 : ((x024TwistManinSum q : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve)) =
        ((x024TwistManinSum q / 8 : ℤ) : ℝ) * realPeriod x024Curve := by
      calc (x024TwistManinSum q : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve)
          = ((x024TwistManinSum q : ℝ) * (1 / 8 : ℝ)) * realPeriod x024Curve := by ring
        _ = ((x024TwistManinSum q / 8 : ℤ) : ℝ) * realPeriod x024Curve := by rw [hdiv8]
    rw [h1]
    push_cast
    field_simp [hsqrt_ne]
  · have hsign : x024TwistGaussSign q = -1 := by
      unfold x024TwistGaussSign
      rw [hneg, Complex.neg_re, Complex.ofReal_re]
      have hnot : ¬ (0 ≤ -Real.sqrt (q : ℝ)) := by linarith
      exact ite_eq_right hnot
    unfold x024TwistRatFactor
    rw [hneg, hsign]
    have h1 : ((x024TwistManinSum q : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve)) =
        ((x024TwistManinSum q / 8 : ℤ) : ℝ) * realPeriod x024Curve := by
      calc (x024TwistManinSum q : ℝ) * ((1 / 8 : ℝ) * realPeriod x024Curve)
          = ((x024TwistManinSum q : ℝ) * (1 / 8 : ℝ)) * realPeriod x024Curve := by ring
        _ = ((x024TwistManinSum q / 8 : ℤ) : ℝ) * realPeriod x024Curve := by rw [hdiv8]
    rw [h1]
    push_cast
    field_simp [hsqrt_ne]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem x024TwistManinSum_explicit :
    x024TwistManinSum 5 = 8 ∧
    x024TwistManinSum 29 = 8 ∧
    x024TwistManinSum 53 = 72 ∧
    x024TwistManinSum 101 = 8 := by
  decide

/-- **Explicit Non-Triviality Witnesses `M_5 = 1, M_{29} = 1, M_{53} = 9 (≠ 1), M_{101} = 1`**. -/
theorem x024TwistRatFactor_explicit :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI : Fact (Nat.Prime 29) := ⟨by decide⟩
    letI : Fact (Nat.Prime 53) := ⟨by decide⟩
    letI : Fact (Nat.Prime 101) := ⟨by decide⟩
    x024TwistRatFactor 5 = 1 ∧
    x024TwistRatFactor 29 = 1 ∧
    x024TwistRatFactor 53 = 9 ∧
    x024TwistRatFactor 101 = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hsign : ∀ (q : ℕ) [hq : Fact q.Prime],
      (q = 5 ∨ q = 29 ∨ q = 53 ∨ q = 101) → x024TwistGaussSign q = 1 := by
    intro q _ hmem
    unfold x024TwistGaussSign
    rw [gaussSum_quadTwistChar_eq_sqrt_of_mem hmem, Complex.ofReal_re]
    exact ite_eq_left (Real.sqrt_nonneg _)
  obtain ⟨h5, h29, h53, h101⟩ := x024TwistManinSum_explicit
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold x024TwistRatFactor; rw [hsign 5 (Or.inl rfl), h5]; norm_num
  · unfold x024TwistRatFactor; rw [hsign 29 (Or.inr (Or.inl rfl)), h29]; norm_num
  · unfold x024TwistRatFactor; rw [hsign 53 (Or.inr (Or.inr (Or.inl rfl))), h53]; norm_num
  · unfold x024TwistRatFactor; rw [hsign 101 (Or.inr (Or.inr (Or.inr rfl))), h101]; norm_num

end RationalQuadraticTwistOddFactor

/-! ## Section 5: Eisenstein-Integer Norms `N_p`, `N_{p, q}`, `T_q` Mod-`2` Dichotomy, and Rank-`0` BSD Assembly -/

section CyclicCubicAndSexticTwistDichotomy

open IsDedekindDomain
open scoped Classical

private theorem prime_ge_seven_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    7 ≤ p := by
  by_contra hlt
  have hlt7 : p < 7 := by omega
  interval_cases p <;> first | omega | exact absurd hp (by decide)

/-- Embedding `(c₀, c₁) ↦ c₀ + c₁ ω` of `ℤ × ℤ ≃ ℤ[ω]` into `ℂ`. -/
def zOmegaToC (z : ℤ × ℤ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * cubicOmega

/-- Multiplication `(x₀ + x₁ ω)(y₀ + y₁ ω)` on `ℤ × ℤ` (`ω² = -1 - ω`). -/
def zOmegaMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Norm `N_{ℚ(ω)/ℚ}(c₀ + c₁ ω) = c₀² - c₀ c₁ + c₁²` on `ℤ × ℤ`. -/
def zOmegaNorm (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

private theorem zOmegaNorm_nonneg (z : ℤ × ℤ) : 0 ≤ zOmegaNorm z := by
  have h4 : 4 * zOmegaNorm z = (2 * z.1 - z.2) ^ 2 + 3 * z.2 ^ 2 := by
    unfold zOmegaNorm; ring
  nlinarith [sq_nonneg (2 * z.1 - z.2), sq_nonneg z.2]

private theorem cubicOmega_im_eq : cubicOmega.im = Real.sqrt 3 / 2 := by
  have him : cubicOmega.im = Real.sin (2 * Real.pi / 3) := by
    unfold cubicOmega
    let θ : ℝ := 2 * Real.pi / 3
    have harg : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((θ : ℂ) * Complex.I) := by
      dsimp [θ]; push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  rw [him]
  have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]

private theorem zOmegaToC_injective : Function.Injective zOmegaToC := by
  intro x y hxy
  have him := congrArg Complex.im hxy
  simp only [zOmegaToC, Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im,
    Complex.intCast_re, zero_mul, add_zero, cubicOmega_im_eq] at him
  have hrt_ne : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have h2_eq : x.2 = y.2 := Int.cast_injective (mul_right_cancel₀ hrt_ne him)
  have h1_c : (x.1 : ℂ) = (y.1 : ℂ) := by
    unfold zOmegaToC at hxy
    rw [h2_eq] at hxy
    exact add_right_cancel hxy
  exact Prod.ext (Int.cast_injective h1_c) h2_eq

private theorem zOmegaToC_scale (k : ℤ) (x : ℤ × ℤ) :
    zOmegaToC (k * x.1, k * x.2) = (k : ℂ) * zOmegaToC x := by
  unfold zOmegaToC; push_cast; ring

private theorem zOmegaToC_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    zOmegaToC (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2) = ∑ i ∈ s, zOmegaToC (f i) := by
  unfold zOmegaToC
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]

private theorem zOmegaToC_mul (x y : ℤ × ℤ) :
    zOmegaToC (zOmegaMul x y) = zOmegaToC x * zOmegaToC y := by
  unfold zOmegaToC zOmegaMul
  have hsq : cubicOmega ^ 2 = -1 - cubicOmega := by
    linear_combination cubicOmega_sq_add_cubicOmega_add_one
  push_cast
  calc ((x.1 : ℂ) * (y.1 : ℂ) - (x.2 : ℂ) * (y.2 : ℂ)) +
          ((x.1 : ℂ) * (y.2 : ℂ) + (x.2 : ℂ) * (y.1 : ℂ) - (x.2 : ℂ) * (y.2 : ℂ)) * cubicOmega
      = ((x.1 : ℂ) + (x.2 : ℂ) * cubicOmega) * ((y.1 : ℂ) + (y.2 : ℂ) * cubicOmega) -
          (x.2 : ℂ) * (y.2 : ℂ) * (cubicOmega ^ 2 - (-1 - cubicOmega)) := by ring
    _ = ((x.1 : ℂ) + (x.2 : ℂ) * cubicOmega) * ((y.1 : ℂ) + (y.2 : ℂ) * cubicOmega) := by
          rw [hsq, sub_self, mul_zero, sub_zero]

private theorem zOmegaToC_mul_star (z : ℤ × ℤ) :
    zOmegaToC z * star (zOmegaToC z) = (zOmegaNorm z : ℂ) := by
  have hstar : star (zOmegaToC z) = (z.1 : ℂ) + (z.2 : ℂ) * cubicOmega ^ 2 := by
    change (starRingEnd ℂ) ((z.1 : ℂ) + (z.2 : ℂ) * cubicOmega) = _
    rw [map_add, map_mul, map_intCast, map_intCast]
    change (z.1 : ℂ) + (z.2 : ℂ) * star cubicOmega = _
    rw [star_cubicOmega]
  rw [hstar]
  unfold zOmegaToC zOmegaNorm
  have hcub := cubicOmega_cubed
  have hsq : cubicOmega ^ 2 + cubicOmega = -1 := by
    linear_combination cubicOmega_sq_add_cubicOmega_add_one
  push_cast
  calc ((z.1 : ℂ) + (z.2 : ℂ) * cubicOmega) * ((z.1 : ℂ) + (z.2 : ℂ) * cubicOmega ^ 2)
      = (z.1 : ℂ) ^ 2 + (z.1 : ℂ) * (z.2 : ℂ) * (cubicOmega ^ 2 + cubicOmega) +
          (z.2 : ℂ) ^ 2 * cubicOmega ^ 3 := by ring
    _ = (z.1 : ℂ) ^ 2 - (z.1 : ℂ) * (z.2 : ℂ) + (z.2 : ℂ) ^ 2 := by
          rw [hsq, hcub]; ring

/-- `ℤ[ω]`-coordinates of `(cubicTwistChar p hp3)⁻¹ x` (`(0, 0)` at `x = 0`). -/
def cubicInvCoord (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (x : ZMod p) : ℤ × ℤ :=
  if hx : x = 0 then (0, 0)
  else
    match (cubicCosetIndex p hp3 (Units.mk0 x hx)).val with
    | 0 => (1, 0)
    | 1 => (-1, -1)
    | _ => (0, 1)

private theorem zOmegaToC_cubicInvCoord (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (x : ZMod p) :
    zOmegaToC (cubicInvCoord p hp3 x) = (cubicTwistChar p hp3)⁻¹ x := by
  unfold cubicInvCoord
  split_ifs with hx
  · subst hx; simp [zOmegaToC, MulChar.map_zero]
  · let u : (ZMod p)ˣ := Units.mk0 x hx
    have hval : (cubicTwistChar p hp3)⁻¹ x = (cubicOmega ^ (cubicCosetIndex p hp3 u).val)⁻¹ := by
      rw [MulChar.inv_apply_eq_inv']
      change (cubicTwistChar p hp3 (u : ZMod p))⁻¹ = _
      rw [cubicTwistChar_unit_apply]
    rw [hval]
    have hcub := cubicOmega_cubed
    have hsq : cubicOmega ^ 2 = -1 - cubicOmega := by
      linear_combination cubicOmega_sq_add_cubicOmega_add_one
    generalize (cubicCosetIndex p hp3 u) = idx
    fin_cases idx
    · simp [zOmegaToC]
    · change zOmegaToC (-1, -1) = (cubicOmega ^ 1)⁻¹
      rw [pow_one]
      have hinv : cubicOmega⁻¹ = cubicOmega ^ 2 :=
        inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hcub)
      rw [hinv, hsq]
      unfold zOmegaToC; push_cast; ring
    · change zOmegaToC (0, 1) = (cubicOmega ^ 2)⁻¹
      have hinv : (cubicOmega ^ 2)⁻¹ = cubicOmega :=
        inv_eq_of_mul_eq_one_right (by simpa [pow_succ] using hcub)
      rw [hinv]
      unfold zOmegaToC; push_cast; ring

private theorem sum_cubicInvCoord_eq_zero (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    (∑ b ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (b : ZMod p)).1) = 0 ∧
    (∑ b ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (b : ZMod p)).2) = 0 := by
  have hχ_ne : (cubicTwistChar p hp3)⁻¹ ≠ 1 := by
    intro h1
    apply cubicTwistChar_ne_one p hp3
    rw [← inv_inv (cubicTwistChar p hp3), h1, inv_one]
  have hsum_all : (∑ x : ZMod p, (cubicTwistChar p hp3)⁻¹ x) = 0 :=
    MulChar.sum_eq_zero_of_ne_one hχ_ne
  rw [zmod_sum_eq_zero_add_Icc p, MulChar.map_zero, zero_add] at hsum_all
  have hC : zOmegaToC
      (∑ b ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (b : ZMod p)).1,
       ∑ b ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (b : ZMod p)).2) =
      zOmegaToC (0, 0) := by
    rw [zOmegaToC_sum]
    simp_rw [zOmegaToC_cubicInvCoord]
    rw [hsum_all]
    simp [zOmegaToC]
  have heq := zOmegaToC_injective hC
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private theorem cubicInvCoord_neg (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (x : ZMod p) :
    cubicInvCoord p hp3 (-x) = cubicInvCoord p hp3 x := by
  apply zOmegaToC_injective
  rw [zOmegaToC_cubicInvCoord, zOmegaToC_cubicInvCoord,
    show (-x : ZMod p) = (-1 : ZMod p) * x by ring, map_mul,
    MulChar.inv_apply_eq_inv', cubicTwistChar_neg_one p hp3, inv_one, one_mul]

/-- Raw Eisenstein-integer period sum `A_p ∈ ℤ[ω]` for `x024Curve.baseChange K_p`. -/
def x024CubicRawPair (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℤ × ℤ :=
  (∑ a ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (a : ZMod p)).1 * maninPhi (a : ℤ) p,
   ∑ a ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (a : ZMod p)).2 * maninPhi (a : ℤ) p)

/-- Scaled Eisenstein-integer factor `α_p = A_p / 8 ∈ ℤ[ω]`. -/
def x024CubicAlphaPair (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℤ × ℤ :=
  ((x024CubicRawPair p hp3).1 / 8, (x024CubicRawPair p hp3).2 / 8)

/-- **Canonical Non-Negative Integer Central `L`-Factor `N_p : ℕ` of `X₀(24) / CyclicCubicField p`**:
`N_p = N_{ℚ(ω)/ℚ}(A_p / 8)`. -/
def x024CyclicCubicFactor (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℕ :=
  (zOmegaNorm (x024CubicAlphaPair p hp3)).toNat

private theorem coprime_twentyFour_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) : Nat.Coprime p 24 := by
  have hp_ge7 := prime_ge_seven_of_mod_three_eq_one hp hp3
  have hnot2 : ¬ (p ∣ 2) := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  have hnot3 : ¬ (p ∣ 3) := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  have hfac : (24 : ℕ) = 2 ^ 3 * 3 := by decide
  rw [hfac, Nat.coprime_mul_iff_right]
  exact ⟨(hp.coprime_iff_not_dvd.mpr hnot2).pow_right 3, hp.coprime_iff_not_dvd.mpr hnot3⟩

private theorem eight_dvd_x024CubicRawPair (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    (8 : ℤ) ∣ (x024CubicRawPair p hp3).1 ∧ (8 : ℤ) ∣ (x024CubicRawPair p hp3).2 := by
  have hp_ge7 := prime_ge_seven_of_mod_three_eq_one hp.out hp3
  have hp_pos : 0 < p := hp.out.pos
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hcop24 := coprime_twentyFour_of_prime_mod_three_eq_one hp.out hp3
  obtain ⟨hsum1, hsum2⟩ := sum_cubicInvCoord_eq_zero p hp3
  have hcoord : ∀ (proj : ℤ × ℤ → ℤ),
      (∑ a ∈ Finset.Icc 1 (p - 1), proj (cubicInvCoord p hp3 (a : ZMod p)) = 0) →
      (8 : ℤ) ∣ ∑ a ∈ Finset.Icc 1 (p - 1),
        proj (cubicInvCoord p hp3 (a : ZMod p)) * maninPhi (a : ℤ) p := by
    intro proj hzero
    have hsub :
        (∑ a ∈ Finset.Icc 1 (p - 1),
          proj (cubicInvCoord p hp3 (a : ZMod p)) * maninPhi (a : ℤ) p) =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          proj (cubicInvCoord p hp3 (a : ZMod p)) * (maninPhi (a : ℤ) p - 1) := by
      have hexp :
          (∑ a ∈ Finset.Icc 1 (p - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) * (maninPhi (a : ℤ) p - 1)) =
          (∑ a ∈ Finset.Icc 1 (p - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) * maninPhi (a : ℤ) p) -
          (∑ a ∈ Finset.Icc 1 (p - 1), proj (cubicInvCoord p hp3 (a : ZMod p))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hexp, hzero, sub_zero]
    rw [hsub]
    have hsym : ∀ a ∈ Finset.Icc 1 (p - 1),
        proj (cubicInvCoord p hp3 ((p - a : ℕ) : ZMod p)) * (maninPhi ((p - a : ℕ) : ℤ) p - 1) =
          proj (cubicInvCoord p hp3 (a : ZMod p)) * (maninPhi (a : ℤ) p - 1) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have hcast : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      have hmp : maninPhi ((p - a : ℕ) : ℤ) p = maninPhi (a : ℤ) p := by
        have hZ : ((p - a : ℕ) : ℤ) = -(a : ℤ) + 1 * (p : ℤ) := by omega
        rw [hZ, maninPhi_periodic (-(a : ℤ)) 1 hp_pos, maninPhi_neg (a : ℤ) hp_pos]
      rw [hcast, cubicInvCoord_neg, hmp]
    rw [sum_Icc_eq_two_mul_half (by omega) hp_odd _ hsym]
    have h4_sum : (4 : ℤ) ∣
        ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
          proj (cubicInvCoord p hp3 (a : ZMod p)) * (maninPhi (a : ℤ) p - 1) := by
      refine Finset.dvd_sum fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      have ha_full : a ∈ Finset.Icc 1 (p - 1) := by rw [Finset.mem_Icc]; omega
      exact dvd_mul_of_dvd_right
        (four_dvd_maninPhi_sub_one (a : ℤ) hp_pos
          (int_gcd_eq_one_of_prime_of_mem_Icc hp.out ha_full) hcop24) _
    rcases h4_sum with ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩
  exact ⟨hcoord Prod.fst hsum1, hcoord Prod.snd hsum2⟩

/-- **Exact Scaled Central `L`-Value Identity `(8 : ℂ) * L(E_p, 1) = N_p * Ω(E_p / K_p)`**. -/
theorem eight_mul_x024CyclicCubicEntireL_one_eq
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (8 : ℂ) * x024CyclicCubicEntireL p hp3 1 =
      (((x024CyclicCubicFactor p hp3 : ℝ) *
        globalMinimalArchimedeanPeriod (x024Curve.baseChange (CyclicCubicField p)) : ℝ) : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : 0 < p := hp.out.pos
  have hp_ne_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [eight_mul_x024CyclicCubicEntireL_one p hp3,
    globalMinimalArchimedeanPeriod_baseChange_cyclicCubicField x024Curve p hp3]
  have hS_eq :
      (∑ b : ZMod p, (cubicTwistChar p hp3)⁻¹ b * ((phiCusp (b.val : ℤ) p hp_pos).re : ℂ)) =
        zOmegaToC (x024CubicAlphaPair p hp3) * (realPeriod x024Curve : ℂ) := by
    rw [zmod_sum_eq_zero_add_Icc p, MulChar.map_zero, zero_mul, zero_add]
    have hterms :
        (∑ a ∈ Finset.Icc 1 (p - 1),
          (cubicTwistChar p hp3)⁻¹ (a : ZMod p) *
            ((phiCusp ((a : ZMod p).val : ℤ) p hp_pos).re : ℂ)) =
        zOmegaToC (x024CubicRawPair p hp3) *
          (((1 / 8 : ℝ) * realPeriod x024Curve : ℝ) : ℂ) := by
      unfold x024CubicRawPair zOmegaToC
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_lt : a < p := by rw [Finset.mem_Icc] at ha; omega
      rw [ZMod.val_natCast_of_lt ha_lt, phiCusp_re_eq_maninPhi (a : ℤ) p hp_pos,
        ← zOmegaToC_cubicInvCoord]
      unfold zOmegaToC
      push_cast; ring
    rw [hterms]
    obtain ⟨h8_1, h8_2⟩ := eight_dvd_x024CubicRawPair p hp3
    have hraw_eq : x024CubicRawPair p hp3 =
        (8 * (x024CubicAlphaPair p hp3).1, 8 * (x024CubicAlphaPair p hp3).2) :=
      Prod.ext (Int.mul_ediv_cancel' h8_1).symm (Int.mul_ediv_cancel' h8_2).symm
    rw [hraw_eq, zOmegaToC_scale 8 (x024CubicAlphaPair p hp3)]
    push_cast; ring
  have hstar_S : star (zOmegaToC (x024CubicAlphaPair p hp3) * (realPeriod x024Curve : ℂ)) =
      star (zOmegaToC (x024CubicAlphaPair p hp3)) * (realPeriod x024Curve : ℂ) := by
    rw [star_mul', show star (realPeriod x024Curve : ℂ) = (realPeriod x024Curve : ℂ) from
      Complex.conj_ofReal _]
  rw [hS_eq, hstar_S]
  have hnorm_cast : ((x024CyclicCubicFactor p hp3 : ℝ) : ℂ) =
      (zOmegaNorm (x024CubicAlphaPair p hp3) : ℂ) := by
    unfold x024CyclicCubicFactor
    have hto : ((zOmegaNorm (x024CubicAlphaPair p hp3)).toNat : ℤ) =
        zOmegaNorm (x024CubicAlphaPair p hp3) :=
      Int.toNat_of_nonneg (zOmegaNorm_nonneg _)
    exact_mod_cast hto
  have hprod_alpha := zOmegaToC_mul_star (x024CubicAlphaPair p hp3)
  calc ((realPeriod x024Curve : ℂ) / (p : ℂ)) *
          (zOmegaToC (x024CubicAlphaPair p hp3) * (realPeriod x024Curve : ℂ)) *
          (star (zOmegaToC (x024CubicAlphaPair p hp3)) * (realPeriod x024Curve : ℂ))
      = (zOmegaToC (x024CubicAlphaPair p hp3) * star (zOmegaToC (x024CubicAlphaPair p hp3))) *
          ((realPeriod x024Curve : ℂ) ^ 3 / (p : ℂ)) := by
            field_simp [hp_ne_c]
    _ = (((x024CyclicCubicFactor p hp3 : ℝ) *
          ((realPeriod x024Curve) ^ 3 / (p : ℝ)) : ℝ) : ℂ) := by
            rw [hprod_alpha, ← hnorm_cast]
            push_cast; ring

private def cubicExpCoord (p g : ℕ) (sign : Bool) : ℤ × ℤ :=
  (sumRange (p - 1) (fun k ↦
      let rem := if sign then (3 - k % 3) % 3 else k % 3
      let c0 : ℤ := if rem = 0 then 1 else if rem = 2 then -1 else 0
      c0 * maninPhi (((g ^ k) % p : ℕ) : ℤ) p),
   sumRange (p - 1) (fun k ↦
      let rem := if sign then (3 - k % 3) % 3 else k % 3
      let c1 : ℤ := if rem = 1 then 1 else if rem = 2 then -1 else 0
      c1 * maninPhi (((g ^ k) % p : ℕ) : ℤ) p))

private theorem x024CyclicCubicFactor_of_primRoot (p g : ℕ) [hp : Fact p.Prime]
    (hp3 : p % 3 = 1) (hg_pos : 0 < g) (_hg_lt : g < p)
    (hsurj : ∀ a ∈ Finset.Icc 1 (p - 1), ∃ k ∈ Finset.range (p - 1), (g ^ k) % p = a)
    (hnocube : (g ^ ((p - 1) / 3)) % p ≠ 1) :
    x024CyclicCubicFactor p hp3 =
      (zOmegaNorm ((cubicExpCoord p g true).1 / 8, (cubicExpCoord p g true).2 / 8)).toNat ∨
    x024CyclicCubicFactor p hp3 =
      (zOmegaNorm ((cubicExpCoord p g false).1 / 8, (cubicExpCoord p g false).2 / 8)).toNat := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hg_ne0 : (g : ZMod p) ≠ 0 := by
    intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hg_pos h0; omega
  let ug : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg_ne0
  have hbij_set : Finset.image (fun k : ℕ ↦ (g ^ k) % p) (Finset.range (p - 1)) =
      Finset.Icc 1 (p - 1) := by
    have hsub : Finset.Icc 1 (p - 1) ⊆
        Finset.image (fun k : ℕ ↦ (g ^ k) % p) (Finset.range (p - 1)) := by
      intro a ha
      obtain ⟨k, hk, hka⟩ := hsurj a ha
      exact Finset.mem_image.mpr ⟨k, hk, hka⟩
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have hc1 : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp
    have hc2 : (Finset.range (p - 1)).card = p - 1 := Finset.card_range (p - 1)
    calc (Finset.image (fun k : ℕ ↦ (g ^ k) % p) (Finset.range (p - 1))).card
        ≤ (Finset.range (p - 1)).card := Finset.card_image_le
      _ = (Finset.Icc 1 (p - 1)).card := by rw [hc1, hc2]
  have hinj_exp : Set.InjOn (fun k : ℕ ↦ (g ^ k) % p) (Finset.range (p - 1)) := by
    have hcard_eq : (Finset.image (fun k : ℕ ↦ (g ^ k) % p) (Finset.range (p - 1))).card =
        (Finset.range (p - 1)).card := by
      rw [hbij_set]; simp
    exact Finset.injOn_of_card_image_eq hcard_eq
  have hidx_ne0 : cubicCosetIndex p hp3 ug ≠ 0 := by
    intro h0
    have hm := (cubicCosetIndex_eq_iff p hp3 ug 0).mp h0
    rw [mem_cubicCosetFinset_iff] at hm
    simp only [Fin.val_zero, pow_zero, inv_one, one_mul] at hm
    rw [mem_cubicPowerZModSubgroup_iff_pow_eq_one p hp3 ug, Units.ext_iff,
      Units.val_pow_eq_pow_val, Units.val_one] at hm
    have hv := congrArg ZMod.val hm
    change (((g : ZMod p) ^ ((p - 1) / 3)).val) = (1 : ZMod p).val at hv
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' hp.out.ne_one] at hv
    exact hnocube hv
  have hcases : cubicCosetIndex p hp3 ug = 1 ∨ cubicCosetIndex p hp3 ug = 2 := by
    generalize cubicCosetIndex p hp3 ug = idx at hidx_ne0
    fin_cases idx
    · exact False.elim (hidx_ne0 rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hraw_of_sign : ∀ (sign : Bool),
      (if sign then cubicCosetIndex p hp3 ug = 1 else cubicCosetIndex p hp3 ug = 2) →
      x024CubicRawPair p hp3 = cubicExpCoord p g sign := by
    intro sign hsg
    apply zOmegaToC_injective
    unfold x024CubicRawPair cubicExpCoord zOmegaToC
    rw [sumRange_eq_finset_sum, sumRange_eq_finset_sum]
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [← hbij_set, Finset.sum_image hinj_exp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set a := (g ^ k) % p
    have ha_cast : (a : ZMod p) = (ug : ZMod p) ^ k := by
      dsimp [a, ug]
      rw [ZMod.natCast_mod, Nat.cast_pow]
    have hlhs :
        ((cubicInvCoord p hp3 (a : ZMod p)).1 : ℂ) * (maninPhi (a : ℤ) p : ℂ) +
          ((cubicInvCoord p hp3 (a : ZMod p)).2 : ℂ) * (maninPhi (a : ℤ) p : ℂ) * cubicOmega =
        ((cubicTwistChar p hp3)⁻¹ (a : ZMod p)) * (maninPhi (a : ℤ) p : ℂ) := by
      have hz := zOmegaToC_cubicInvCoord p hp3 (a : ZMod p)
      unfold zOmegaToC at hz
      rw [← hz]; ring
    rw [hlhs, ha_cast, MulChar.inv_apply_eq_inv', map_pow, cubicTwistChar_unit_apply, ← inv_pow]
    set rem := if sign then (3 - k % 3) % 3 else k % 3
    set c0 : ℤ := if rem = 0 then 1 else if rem = 2 then -1 else 0
    set c1 : ℤ := if rem = 1 then 1 else if rem = 2 then -1 else 0
    have hrhs :
        (c0 : ℂ) * (maninPhi (a : ℤ) p : ℂ) + (c1 : ℂ) * (maninPhi (a : ℤ) p : ℂ) * cubicOmega =
          ((c0 : ℂ) + (c1 : ℂ) * cubicOmega) * (maninPhi (a : ℤ) p : ℂ) := by ring
    change _ = (c0 : ℂ) * (maninPhi (a : ℤ) p : ℂ) +
      (c1 : ℂ) * (maninPhi (a : ℤ) p : ℂ) * cubicOmega
    rw [hrhs]
    congr 1
    have hcub := cubicOmega_cubed
    have hsq : cubicOmega ^ 2 = -1 - cubicOmega := by
      linear_combination cubicOmega_sq_add_cubicOmega_add_one
    have hinv1 : cubicOmega⁻¹ = cubicOmega ^ 2 :=
      inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hcub)
    have hinv2 : (cubicOmega ^ 2)⁻¹ = cubicOmega :=
      inv_eq_of_mul_eq_one_right (by simpa [pow_succ] using hcub)
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsg
      rw [hsg]
      change ((cubicOmega ^ 2)⁻¹) ^ k = (c0 : ℂ) + (c1 : ℂ) * cubicOmega
      rw [hinv2, cubicOmega_pow_mod_three k]
      dsimp [c0, c1, rem]
      have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hk3 with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2, hsq]; ring
    · simp only [↓reduceIte] at hsg
      rw [hsg, Fin.val_one, pow_one, hinv1, ← pow_mul, cubicOmega_pow_mod_three (2 * k)]
      have h2k : (2 * k) % 3 = (3 - k % 3) % 3 := by omega
      rw [h2k]
      dsimp [c0, c1, rem]
      have hr3 : (3 - k % 3) % 3 = 0 ∨ (3 - k % 3) % 3 = 1 ∨ (3 - k % 3) % 3 = 2 := by omega
      rcases hr3 with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2, hsq]; ring
  rcases hcases with h1 | h2
  · left
    have hr := hraw_of_sign true (by simp [h1])
    unfold x024CyclicCubicFactor x024CubicAlphaPair
    rw [hr]
  · right
    have hr := hraw_of_sign false (by simp [h2])
    unfold x024CyclicCubicFactor x024CubicAlphaPair
    rw [hr]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- **Explicit Central `L`-Factors `(N_7, N_{13}, N_{19}) = (1, 1, 9)`**. -/
theorem x024CyclicCubicFactor_explicit :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Fact (Nat.Prime 13) := ⟨by decide⟩
    letI : Fact (Nat.Prime 19) := ⟨by decide⟩
    x024CyclicCubicFactor 7 (by decide) = 1 ∧
    x024CyclicCubicFactor 13 (by decide) = 1 ∧
    x024CyclicCubicFactor 19 (by decide) = 9 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases x024CyclicCubicFactor_of_primRoot 7 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) with h | h <;> (rw [h]; decide)
  · rcases x024CyclicCubicFactor_of_primRoot 13 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) with h | h <;> (rw [h]; decide)
  · rcases x024CyclicCubicFactor_of_primRoot 19 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) with h | h <;> (rw [h]; decide)

/-- Raw Eisenstein-integer period sum `B_{p, q} ∈ ℤ[ω]` for `(x024Twist q).baseChange K_p`. -/
def x024SexticRawPair (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℤ × ℤ :=
  (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
      (cubicInvCoord p hp3 (a : ZMod p)).1 * quadraticChar (ZMod q) (b : ZMod q) *
        maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q),
   ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
      (cubicInvCoord p hp3 (a : ZMod p)).2 * quadraticChar (ZMod q) (b : ZMod q) *
        maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q))

/-- Scaled Eisenstein-integer factor `β_{p, q} = B_{p, q} / 8 ∈ ℤ[ω]`. -/
def x024SexticBetaPair (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℤ × ℤ :=
  ((x024SexticRawPair p q hp3).1 / 8, (x024SexticRawPair p q hp3).2 / 8)

/-- **Canonical Non-Negative Integer Sextic-Twist Factor `N_{p, q} : ℕ`**:
`N_{p, q} = N_{ℚ(ω)/ℚ}(B_{p, q} / 8)`. -/
def x024SexticFactor (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℕ :=
  (zOmegaNorm (x024SexticBetaPair p q hp3)).toNat

private theorem int_gcd_crt_eq_one {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (ha : a ∈ Finset.Icc 1 (p - 1)) (hb : b ∈ Finset.Icc 1 (q - 1)) :
    Int.gcd ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) ((p * q : ℕ) : ℤ) = 1 := by
  have hcop_a : Nat.Coprime a p := by
    rw [Finset.mem_Icc] at ha
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; have := Nat.le_of_dvd ha.1 hd; omega
  have hcop_b : Nat.Coprime b q := by
    rw [Finset.mem_Icc] at hb
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hd; have := Nat.le_of_dvd hb.1 hd; omega
  have hcop_qp : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun hd ↦
    hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  change Nat.gcd (a * q + b * p) (p * q) = 1
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_right]
  refine ⟨?_, ?_⟩
  · have h1 : Nat.Coprime (a * q + b * p) p ↔ Nat.Coprime (a * q) p := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        Nat.gcd_comm, Nat.gcd_rec p (a * q + b * p), Nat.add_mul_mod_self_right,
        ← Nat.gcd_rec p (a * q), Nat.gcd_comm]
    rw [h1]
    exact hcop_a.mul_left hcop_qp
  · have h1 : Nat.Coprime (a * q + b * p) q ↔ Nat.Coprime (b * p) q := by
      rw [add_comm, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        Nat.gcd_comm, Nat.gcd_rec q (b * p + a * q), Nat.add_mul_mod_self_right,
        ← Nat.gcd_rec q (b * p), Nat.gcd_comm]
    rw [h1]
    exact hcop_b.mul_left hcop_qp.symm

private theorem eight_dvd_x024SexticRawPair (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5) :
    (8 : ℤ) ∣ (x024SexticRawPair p q hp3).1 ∧ (8 : ℤ) ∣ (x024SexticRawPair p q hp3).2 := by
  have hp_ge7 := prime_ge_seven_of_mod_three_eq_one hp.out hp3
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hq2 : q ≠ 2 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.out.pos hq.out.pos
  have hcop24 : Nat.Coprime (p * q) 24 :=
    (coprime_twentyFour_of_prime_mod_three_eq_one hp.out hp3).mul_left
      (coprime_twentyFour_of_mod_eq_five hq24)
  have hsum_qc := sum_quadraticChar_Icc_eq_zero (q := q) hq2
  have hqc_neg1 : quadraticChar (ZMod q) (-1 : ZMod q) = 1 := by
    have h := quadTwistChar_neg_one_of_mod_four_eq_one q hq4
    unfold quadTwistChar at h
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom] at h
    exact_mod_cast h
  have hcoord : ∀ (proj : ℤ × ℤ → ℤ),
      (8 : ℤ) ∣ ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
        proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
          maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) := by
    intro proj
    have hsub :
        (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
          proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
            maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q)) =
        ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
          proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
            (maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) - 1) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hexp :
          (∑ b ∈ Finset.Icc 1 (q - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
              (maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) - 1)) =
          (∑ b ∈ Finset.Icc 1 (q - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q)) -
          proj (cubicInvCoord p hp3 (a : ZMod p)) *
            (∑ b ∈ Finset.Icc 1 (q - 1), quadraticChar (ZMod q) (b : ZMod q)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hexp, hsum_qc, mul_zero, sub_zero]
    rw [hsub]
    let F : ℕ → ℤ := fun a ↦
      ∑ b ∈ Finset.Icc 1 (q - 1),
        proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
          (maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) - 1)
    have hF_sym : ∀ a ∈ Finset.Icc 1 (p - 1), F (p - a) = F a := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      dsimp [F]
      refine Finset.sum_bij (fun b _ ↦ q - b) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Icc] at hb ⊢; omega
      · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨q - b, by rw [Finset.mem_Icc]; omega, by omega⟩
      · intro b hb
        rw [Finset.mem_Icc] at hb
        have hpa : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        have hqc_b : quadraticChar (ZMod q) (b : ZMod q) =
            quadraticChar (ZMod q) ((q - b : ℕ) : ZMod q) := by
          have hc : ((q - b : ℕ) : ZMod q) = (-1 : ZMod q) * (b : ZMod q) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_one_mul]
          rw [hc, map_mul, hqc_neg1, one_mul]
        have hmp :
            maninPhi (((p - a : ℕ) : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) =
              maninPhi ((a : ℤ) * (q : ℤ) + ((q - b : ℕ) : ℤ) * (p : ℤ)) (p * q) := by
          have hZ : (((p - a : ℕ) : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) =
              -(((a : ℤ) * (q : ℤ) + ((q - b : ℕ) : ℤ) * (p : ℤ))) +
                2 * ((p * q : ℕ) : ℤ) := by
            have hpaZ : ((p - a : ℕ) : ℤ) = (p : ℤ) - (a : ℤ) := Int.ofNat_sub (by omega)
            have hqbZ : ((q - b : ℕ) : ℤ) = (q : ℤ) - (b : ℤ) := Int.ofNat_sub (by omega)
            rw [hpaZ, hqbZ, Nat.cast_mul]; ring
          rw [hZ, maninPhi_periodic _ 2 hpq_pos, maninPhi_neg _ hpq_pos]
        rw [hpa, cubicInvCoord_neg, hqc_b, hmp]
    change (8 : ℤ) ∣ ∑ a ∈ Finset.Icc 1 (p - 1), F a
    rw [sum_Icc_eq_two_mul_half (by omega) hp_odd F hF_sym]
    have h4_sum : (4 : ℤ) ∣ ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), F a := by
      refine Finset.dvd_sum fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      have ha_full : a ∈ Finset.Icc 1 (p - 1) := by rw [Finset.mem_Icc]; omega
      refine Finset.dvd_sum fun b hb ↦ ?_
      exact dvd_mul_of_dvd_right
        (four_dvd_maninPhi_sub_one _ hpq_pos
          (int_gcd_crt_eq_one hp.out hq.out hqp ha_full hb) hcop24) _
    rcases h4_sum with ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩
  exact ⟨hcoord Prod.fst, hcoord Prod.snd⟩

/-- **Exact Central `L`-Value Factorization `L(E_{p, q}, 1) = (M_q * N_{p, q}) * Ω(E_{p, q} / K_p)`
Using the `p`-Independent Rational Factor `M_q = x024TwistRatFactor q`**. -/
theorem x024TwistCyclicCubicEntireL_one_eq
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    x024TwistCyclicCubicEntireL p q hp3 1 =
      ((((x024TwistRatFactor q * (x024SexticFactor p q hp3 : ℤ) : ℤ) : ℝ) *
        globalMinimalArchimedeanPeriod
          ((x024Twist q).baseChange (CyclicCubicField p)) : ℝ) : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hp_pos : 0 < p := hp.out.pos
  have hq_pos : 0 < q := hq.out.pos
  have hpq_pos : 0 < p * q := Nat.mul_pos hp_pos hq_pos
  rw [x024TwistCyclicCubicEntireL_one p q hp3 hq24,
    (x024TwistEntireL_one_eq_x024TwistRatFactor q hq24).2,
    realWeierstrassPeriod_map_rat_eq_realPeriod, realPeriod_x024Twist_eq hq_pos,
    (globalMinimalArchimedeanPeriod_x024Twist_eq p q hp3 hq_pos).2]
  have hSpq_eq :
      (∑ a : ZMod p, ∑ b : ZMod q,
        ((cubicTwistChar p hp3)⁻¹ a * quadTwistChar q b) *
          ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ))
            (p * q) hpq_pos).re : ℂ)) =
      zOmegaToC (x024SexticBetaPair p q hp3) * (realPeriod x024Curve : ℂ) := by
    rw [zmod_sum_eq_zero_add_Icc p]
    have hzero_p : (∑ b : ZMod q,
        ((cubicTwistChar p hp3)⁻¹ 0 * quadTwistChar q b) *
          ((phiCusp (((0 : ZMod p).val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ))
            (p * q) hpq_pos).re : ℂ)) = 0 := by
      simp [MulChar.map_zero]
    rw [hzero_p, zero_add]
    have hterms :
        (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b : ZMod q,
          ((cubicTwistChar p hp3)⁻¹ (a : ZMod p) * quadTwistChar q b) *
            ((phiCusp (((a : ZMod p).val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ))
              (p * q) hpq_pos).re : ℂ)) =
        zOmegaToC (x024SexticRawPair p q hp3) *
          (((1 / 8 : ℝ) * realPeriod x024Curve : ℝ) : ℂ) := by
      unfold x024SexticRawPair zOmegaToC
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_lt : a < p := by rw [Finset.mem_Icc] at ha; omega
      rw [zmod_sum_eq_zero_add_Icc q, MulChar.map_zero, mul_zero, zero_mul, zero_add,
        Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_lt : b < q := by rw [Finset.mem_Icc] at hb; omega
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt,
        phiCusp_re_eq_maninPhi _ (p * q) hpq_pos, ← zOmegaToC_cubicInvCoord]
      have hqc : quadTwistChar q (b : ZMod q) = (quadraticChar (ZMod q) (b : ZMod q) : ℂ) := by
        unfold quadTwistChar; simp
      rw [hqc]
      unfold zOmegaToC
      push_cast; ring
    rw [hterms]
    obtain ⟨h8_1, h8_2⟩ := eight_dvd_x024SexticRawPair p q hp3 hqp hq24
    have hraw_eq : x024SexticRawPair p q hp3 =
        (8 * (x024SexticBetaPair p q hp3).1, 8 * (x024SexticBetaPair p q hp3).2) :=
      Prod.ext (Int.mul_ediv_cancel' h8_1).symm (Int.mul_ediv_cancel' h8_2).symm
    rw [hraw_eq, zOmegaToC_scale 8 (x024SexticBetaPair p q hp3)]
    push_cast; ring
  have hstar_Spq : star (zOmegaToC (x024SexticBetaPair p q hp3) * (realPeriod x024Curve : ℂ)) =
      star (zOmegaToC (x024SexticBetaPair p q hp3)) * (realPeriod x024Curve : ℂ) := by
    rw [star_mul', show star (realPeriod x024Curve : ℂ) = (realPeriod x024Curve : ℂ) from
      Complex.conj_ofReal _]
  rw [hSpq_eq, hstar_Spq]
  have hnorm_cast : (x024SexticFactor p q hp3 : ℂ) =
      (zOmegaNorm (x024SexticBetaPair p q hp3) : ℂ) := by
    unfold x024SexticFactor
    have hto : ((zOmegaNorm (x024SexticBetaPair p q hp3)).toNat : ℤ) =
        zOmegaNorm (x024SexticBetaPair p q hp3) :=
      Int.toNat_of_nonneg (zOmegaNorm_nonneg _)
    exact_mod_cast hto
  have hprod_beta := zOmegaToC_mul_star (x024SexticBetaPair p q hp3)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hrt_ne : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq_pos)).ne'
  push_cast
  rw [hnorm_cast, ← hprod_beta]
  field_simp [hp_ne, hq_ne, hrt_ne]

/-- **Sextic-Twist Hecke–Euler Mod-`2` Congruence in `ℤ[ω]`**:
`β_{p, q} ≡ -(χ_p⁻¹(q) + 1) · α_p (mod 2 ℤ[ω])`, yielding `4 ∣ N_{p, q}` when `q` splits in `K_p`
and `¬ (2 ∣ N_{p, q}) ↔ ¬ (2 ∣ N_p)` when `q` is inert in `K_p`. -/
theorem x024SexticFactor_mod_two_dichotomy
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (¬ IsInertPrimeInNumberField (CyclicCubicField p) q → 4 ∣ x024SexticFactor p q hp3) ∧
    (IsInertPrimeInNumberField (CyclicCubicField p) q →
      (¬ (2 ∣ x024SexticFactor p q hp3) ↔ ¬ (2 ∣ x024CyclicCubicFactor p hp3))) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_ge7 := prime_ge_seven_of_mod_three_eq_one hp.out hp3
  have hp_pos : 0 < p := hp.out.pos
  have hq_pos : 0 < q := hq.out.pos
  have hpq_pos : 0 < p * q := Nat.mul_pos hp_pos hq_pos
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hcop24 : Nat.Coprime (p * q) 24 :=
    (coprime_twentyFour_of_prime_mod_three_eq_one hp.out hp3).mul_left
      (coprime_twentyFour_of_mod_eq_five hq24)
  obtain ⟨hsum1, hsum2⟩ := sum_cubicInvCoord_eq_zero p hp3
  have hqc_neg1 : quadraticChar (ZMod q) (-1 : ZMod q) = 1 := by
    have h := quadTwistChar_neg_one_of_mod_four_eq_one q hq4
    unfold quadTwistChar at h
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom] at h
    exact_mod_cast h
  -- Step 1: Replace `quadraticChar (ZMod q) b` by `1` modulo `16` in both coordinates of `B_{p, q}`
  let UPair : ℤ × ℤ :=
    (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
        (cubicInvCoord p hp3 (a : ZMod p)).1 *
          maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q),
     ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
        (cubicInvCoord p hp3 (a : ZMod p)).2 *
          maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q))
  have h16_diff : (16 : ℤ) ∣ (x024SexticRawPair p q hp3).1 - UPair.1 ∧
      (16 : ℤ) ∣ (x024SexticRawPair p q hp3).2 - UPair.2 := by
    have hcoord : ∀ (proj : ℤ × ℤ → ℤ),
        (∑ a ∈ Finset.Icc 1 (p - 1), proj (cubicInvCoord p hp3 (a : ZMod p)) = 0) →
        (16 : ℤ) ∣
          (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q)) -
          (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) *
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q)) := by
      intro proj hzero
      have hrewrite :
          (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) * quadraticChar (ZMod q) (b : ZMod q) *
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q)) -
          (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) *
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q)) =
          ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
            proj (cubicInvCoord p hp3 (a : ZMod p)) *
              (quadraticChar (ZMod q) (b : ZMod q) - 1) *
              (maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) - 1) := by
        have hvanish :
            (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
              proj (cubicInvCoord p hp3 (a : ZMod p)) *
                (quadraticChar (ZMod q) (b : ZMod q) - 1)) = 0 := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, hzero, zero_mul]
        rw [← sub_zero (_ - _), ← hvanish, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hrewrite]
      let F : ℕ → ℤ := fun a ↦
        ∑ b ∈ Finset.Icc 1 (q - 1),
          proj (cubicInvCoord p hp3 (a : ZMod p)) *
            (quadraticChar (ZMod q) (b : ZMod q) - 1) *
            (maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) - 1)
      have hF_sym : ∀ a ∈ Finset.Icc 1 (p - 1), F (p - a) = F a := by
        intro a ha; rw [Finset.mem_Icc] at ha; dsimp [F]
        refine Finset.sum_bij (fun b _ ↦ q - b) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_Icc] at hb ⊢; omega
        · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
        · intro b hb; rw [Finset.mem_Icc] at hb
          exact ⟨q - b, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro b hb; rw [Finset.mem_Icc] at hb
          have hpa : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
          have hqc_b : quadraticChar (ZMod q) (b : ZMod q) =
              quadraticChar (ZMod q) ((q - b : ℕ) : ZMod q) := by
            have hc : ((q - b : ℕ) : ZMod q) = (-1 : ZMod q) * (b : ZMod q) := by
              rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_one_mul]
            rw [hc, map_mul, hqc_neg1, one_mul]
          have hmp :
              maninPhi (((p - a : ℕ) : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) =
                maninPhi ((a : ℤ) * (q : ℤ) + ((q - b : ℕ) : ℤ) * (p : ℤ)) (p * q) := by
            have hZ : (((p - a : ℕ) : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) =
                -(((a : ℤ) * (q : ℤ) + ((q - b : ℕ) : ℤ) * (p : ℤ))) +
                  2 * ((p * q : ℕ) : ℤ) := by
              have hpaZ : ((p - a : ℕ) : ℤ) = (p : ℤ) - (a : ℤ) := Int.ofNat_sub (by omega)
              have hqbZ : ((q - b : ℕ) : ℤ) = (q : ℤ) - (b : ℤ) := Int.ofNat_sub (by omega)
              rw [hpaZ, hqbZ, Nat.cast_mul]; ring
            rw [hZ, maninPhi_periodic _ 2 hpq_pos, maninPhi_neg _ hpq_pos]
          rw [hpa, cubicInvCoord_neg, hqc_b, hmp]
      change (16 : ℤ) ∣ ∑ a ∈ Finset.Icc 1 (p - 1), F a
      rw [sum_Icc_eq_two_mul_half (by omega) hp_odd F hF_sym]
      have h8_sum : (8 : ℤ) ∣ ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), F a := by
        refine Finset.dvd_sum fun a ha ↦ ?_
        rw [Finset.mem_Icc] at ha
        have ha_full : a ∈ Finset.Icc 1 (p - 1) := by rw [Finset.mem_Icc]; omega
        refine Finset.dvd_sum fun b hb ↦ ?_
        have hb_ne : (b : ZMod q) ≠ 0 := by
          rw [Finset.mem_Icc] at hb; intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
          have := Nat.le_of_dvd hb.1 h0; omega
        have h2 : (2 : ℤ) ∣ quadraticChar (ZMod q) (b : ZMod q) - 1 := by
          rcases quadraticChar_dichotomy hb_ne with h1 | hm1
          · rw [h1]; exact ⟨0, by norm_num⟩
          · rw [hm1]; exact ⟨-1, by norm_num⟩
        have h4 : (4 : ℤ) ∣ maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) - 1 :=
          four_dvd_maninPhi_sub_one _ hpq_pos
            (int_gcd_crt_eq_one hp.out hq.out hqp ha_full hb) hcop24
        have h8 : (8 : ℤ) ∣
            (quadraticChar (ZMod q) (b : ZMod q) - 1) *
              (maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) - 1) := by
          simpa [show (2 : ℤ) * 4 = 8 by norm_num] using mul_dvd_mul h2 h4
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right h8 _
      rcases h8_sum with ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩
    exact ⟨hcoord Prod.fst hsum1, hcoord Prod.snd hsum2⟩
  -- Step 2: Evaluate `UPair` explicitly via `maninPhi_hecke_prime` at `ℓ = q` and reindexing on `(ZMod p)ˣ`
  have hUPair_eq :
      zOmegaToC UPair =
        ((x024An q : ℂ) * cubicTwistChar p hp3 (q : ZMod p) -
          (cubicTwistChar p hp3)⁻¹ (q : ZMod p) - 1) *
          zOmegaToC (x024CubicRawPair p hp3) := by
    have hT_a : ∀ a ∈ Finset.Icc 1 (p - 1),
        (∑ b ∈ Finset.Icc 1 (q - 1),
          maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q)) =
        x024An q * maninPhi ((a : ℤ) * (q : ℤ)) p -
          maninPhi ((q : ℤ) * ((a : ℤ) * (q : ℤ))) p -
          maninPhi (a : ℤ) p := by
      intro a _
      have hhecke := maninPhi_hecke_prime hq.out hq2 hq3 ((a : ℤ) * (q : ℤ)) hp_pos
      rw [Nat.mul_comm q p] at hhecke
      have hfin :
          (∑ k : Fin q, maninPhi ((a : ℤ) * (q : ℤ) + (k.val : ℤ) * (p : ℤ)) (p * q)) =
          maninPhi (a : ℤ) p +
            ∑ b ∈ Finset.Icc 1 (q - 1),
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun k : ℕ ↦ maninPhi ((a : ℤ) * (q : ℤ) + (k : ℤ) * (p : ℤ)) (p * q)) q]
        have hrg : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (q - 1) := by simp
        rw [hrg, Finset.sum_insert h0_not, Nat.cast_zero, zero_mul, add_zero]
        have hsc : maninPhi ((a : ℤ) * (q : ℤ)) (p * q) = maninPhi (a : ℤ) p := by
          rw [mul_comm (a : ℤ) (q : ℤ), Nat.mul_comm p q]
          exact maninPhi_scale hq_pos (a : ℤ) hp_pos
        rw [hsc]
      linarith
    have hU_c : zOmegaToC UPair =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          (cubicTwistChar p hp3)⁻¹ (a : ZMod p) *
            ((∑ b ∈ Finset.Icc 1 (q - 1),
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) : ℤ) : ℂ) := by
      dsimp [UPair]
      simp_rw [← Finset.mul_sum]
      unfold zOmegaToC
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hz := zOmegaToC_cubicInvCoord p hp3 (a : ZMod p)
      unfold zOmegaToC at hz
      rw [← hz]; ring
    have hA_c : zOmegaToC (x024CubicRawPair p hp3) =
        ∑ x : ZMod p, (cubicTwistChar p hp3)⁻¹ x * (maninPhi (x.val : ℤ) p : ℂ) := by
      rw [zmod_sum_eq_zero_add_Icc p, MulChar.map_zero, zero_mul, zero_add]
      unfold x024CubicRawPair zOmegaToC
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_lt : a < p := by rw [Finset.mem_Icc] at ha; omega
      rw [ZMod.val_natCast_of_lt ha_lt]
      have hz := zOmegaToC_cubicInvCoord p hp3 (a : ZMod p)
      unfold zOmegaToC at hz
      rw [← hz]; ring
    have hshift : ∀ (m : ℕ), m ≠ 0 → ¬ (p ∣ m) →
        (∑ a ∈ Finset.Icc 1 (p - 1),
          (cubicTwistChar p hp3)⁻¹ (a : ZMod p) * (maninPhi ((a : ℤ) * (m : ℤ)) p : ℂ)) =
        cubicTwistChar p hp3 (m : ZMod p) * zOmegaToC (x024CubicRawPair p hp3) := by
      intro m _ hnot_dvd
      have hm_ne0 : (m : ZMod p) ≠ 0 := fun h0 ↦ hnot_dvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
      let um : (ZMod p)ˣ := Units.mk0 (m : ZMod p) hm_ne0
      have hsum_zmod :
          (∑ a ∈ Finset.Icc 1 (p - 1),
            (cubicTwistChar p hp3)⁻¹ (a : ZMod p) * (maninPhi ((a : ℤ) * (m : ℤ)) p : ℂ)) =
          ∑ x : ZMod p,
            (cubicTwistChar p hp3)⁻¹ x * (maninPhi ((x * (m : ZMod p)).val : ℤ) p : ℂ) := by
        rw [zmod_sum_eq_zero_add_Icc p, MulChar.map_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 2
        have hval_mod : (((a : ZMod p) * (m : ZMod p)).val : ℤ) = ((a * m) % p : ℕ) := by
          rw [← Nat.cast_mul, ZMod.val_natCast]
        have hper_am : maninPhi ((a : ℤ) * (m : ℤ)) p = maninPhi (((a * m) % p : ℕ) : ℤ) p := by
          have hdiv : (a : ℤ) * (m : ℤ) =
              (((a * m) % p : ℕ) : ℤ) + (((a * m) / p : ℕ) : ℤ) * (p : ℤ) := by
            have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod (a * m) p)
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1
            linarith
          rw [hdiv, maninPhi_periodic _ _ hp_pos]
        rw [hval_mod, ← hper_am]
      rw [hsum_zmod, hA_c, Finset.mul_sum]
      refine Finset.sum_bij (fun x _ ↦ x * (um : ZMod p)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        exact mul_right_cancel₀ um.ne_zero h
      · intro y _
        refine ⟨y * ((um⁻¹ : (ZMod p)ˣ) : ZMod p), Finset.mem_univ _, ?_⟩
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      · intro x _
        change (cubicTwistChar p hp3)⁻¹ x * (maninPhi ((x * (m : ZMod p)).val : ℤ) p : ℂ) =
          cubicTwistChar p hp3 (um : ZMod p) *
            ((cubicTwistChar p hp3)⁻¹ (x * (um : ZMod p)) *
              (maninPhi ((x * (um : ZMod p)).val : ℤ) p : ℂ))
        rw [map_mul, ← mul_assoc, MulChar.inv_apply_eq_inv' (cubicTwistChar p hp3) (um : ZMod p)]
        have hum_ne : cubicTwistChar p hp3 (um : ZMod p) ≠ 0 := by
          rw [cubicTwistChar_unit_apply]
          exact pow_ne_zero _ (by intro h0; have := cubicOmega_cubed; rw [h0] at this; norm_num at this)
        have : cubicTwistChar p hp3 (um : ZMod p) *
            ((cubicTwistChar p hp3)⁻¹ x * (cubicTwistChar p hp3 (um : ZMod p))⁻¹) =
            (cubicTwistChar p hp3)⁻¹ x := by
          field_simp [hum_ne]
        rw [this]
        rfl
    have hnot_p_dvd_q : ¬ (p ∣ q) := fun hd ↦
      hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp hd).symm
    have hnot_p_dvd_q2 : ¬ (p ∣ q * q) := fun hd ↦
      hnot_p_dvd_q (hp.out.dvd_mul.mp hd |>.elim id id)
    rw [hU_c]
    have hexp_U :
        (∑ a ∈ Finset.Icc 1 (p - 1),
          (cubicTwistChar p hp3)⁻¹ (a : ZMod p) *
            ((∑ b ∈ Finset.Icc 1 (q - 1),
              maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q) : ℤ) : ℂ)) =
        (x024An q : ℂ) *
          (∑ a ∈ Finset.Icc 1 (p - 1),
            (cubicTwistChar p hp3)⁻¹ (a : ZMod p) * (maninPhi ((a : ℤ) * (q : ℤ)) p : ℂ)) -
        (∑ a ∈ Finset.Icc 1 (p - 1),
          (cubicTwistChar p hp3)⁻¹ (a : ZMod p) * (maninPhi ((a : ℤ) * ((q * q : ℕ) : ℤ)) p : ℂ)) -
        (∑ a ∈ Finset.Icc 1 (p - 1),
          (cubicTwistChar p hp3)⁻¹ (a : ZMod p) * (maninPhi (a : ℤ) p : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hT_a a ha]
      have hqq : (q : ℤ) * ((a : ℤ) * (q : ℤ)) = (a : ℤ) * ((q * q : ℕ) : ℤ) := by
        push_cast; ring
      rw [hqq]
      push_cast; ring
    rw [hexp_U, hshift q hq_pos.ne' hnot_p_dvd_q,
      hshift (q * q) (Nat.mul_ne_zero hq_pos.ne' hq_pos.ne') hnot_p_dvd_q2,
      show (∑ a ∈ Finset.Icc 1 (p - 1),
        (cubicTwistChar p hp3)⁻¹ (a : ZMod p) * (maninPhi (a : ℤ) p : ℂ)) =
        1 * zOmegaToC (x024CubicRawPair p hp3) by
        simpa using hshift 1 one_ne_zero (by intro hd; have := Nat.le_of_dvd zero_lt_one hd; omega)]
    have hχ_sq : cubicTwistChar p hp3 ((q * q : ℕ) : ZMod p) =
        (cubicTwistChar p hp3)⁻¹ (q : ZMod p) := by
      have hq_ne0 : (q : ZMod p) ≠ 0 := fun h0 ↦ hnot_p_dvd_q ((ZMod.natCast_eq_zero_iff q p).mp h0)
      let uq : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq_ne0
      rw [Nat.cast_mul, map_mul, MulChar.inv_apply_eq_inv']
      have h3 := DFunLike.congr_fun (cubicTwistChar_pow_three p hp3) (uq : ZMod p)
      rw [MulChar.pow_apply' _ (by decide : 3 ≠ 0), MulChar.one_apply uq.isUnit] at h3
      have h3' : (cubicTwistChar p hp3 (q : ZMod p) * cubicTwistChar p hp3 (q : ZMod p)) *
          cubicTwistChar p hp3 (q : ZMod p) = 1 := by
        change (cubicTwistChar p hp3 (uq : ZMod p) * cubicTwistChar p hp3 (uq : ZMod p)) *
          cubicTwistChar p hp3 (uq : ZMod p) = 1
        linear_combination h3
      exact eq_inv_of_mul_eq_one_left h3'
    rw [hχ_sq]
    ring
  -- Step 3: Deduce the mod-`2` relation on `β_{p, q} = B_{p, q} / 8` and `α_p = A_p / 8`
  have h2_an : (2 : ℤ) ∣ x024An q := by
    rw [x024An_prime_eq_sub_card hq.out hq2 hq3]
    obtain ⟨h8C, _⟩ := eight_dvd_and_not_sixteen_dvd_of_padicValNat_three
      (padicValNat_two_card_x024Curve_zmod_eq_three hq24)
    have h2C : (2 : ℤ) ∣ (Nat.card (x024CurveInt.baseChange (ZMod q)).toAffine.Point : ℤ) :=
      dvd_trans ⟨4, by norm_num⟩ (Int.ofNat_dvd.mpr h8C)
    have h2_q1 : (2 : ℤ) ∣ (q : ℤ) + 1 := ⟨(q : ℤ) / 2 + 1, by omega⟩
    exact dvd_sub h2_q1 h2C
  obtain ⟨h8A1, h8A2⟩ := eight_dvd_x024CubicRawPair p hp3
  obtain ⟨h8B1, h8B2⟩ := eight_dvd_x024SexticRawPair p q hp3 hqp hq24
  have hA_eq : zOmegaToC (x024CubicRawPair p hp3) =
      (8 : ℂ) * zOmegaToC (x024CubicAlphaPair p hp3) := by
    have h1 := Int.mul_ediv_cancel' h8A1
    have h2 := Int.mul_ediv_cancel' h8A2
    unfold zOmegaToC x024CubicAlphaPair
    rw [← show ((8 * ((x024CubicRawPair p hp3).1 / 8) : ℤ) : ℂ) = (x024CubicRawPair p hp3).1 by
      exact_mod_cast h1,
      ← show ((8 * ((x024CubicRawPair p hp3).2 / 8) : ℤ) : ℂ) = (x024CubicRawPair p hp3).2 by
      exact_mod_cast h2]
    push_cast; ring
  have hB_eq : zOmegaToC (x024SexticRawPair p q hp3) =
      (8 : ℂ) * zOmegaToC (x024SexticBetaPair p q hp3) := by
    have h1 := Int.mul_ediv_cancel' h8B1
    have h2 := Int.mul_ediv_cancel' h8B2
    unfold zOmegaToC x024SexticBetaPair
    rw [← show ((8 * ((x024SexticRawPair p q hp3).1 / 8) : ℤ) : ℂ) = (x024SexticRawPair p q hp3).1 by
      exact_mod_cast h1,
      ← show ((8 * ((x024SexticRawPair p q hp3).2 / 8) : ℤ) : ℂ) = (x024SexticRawPair p q hp3).2 by
      exact_mod_cast h2]
    push_cast; ring
  rcases h16_diff.1 with ⟨d₁, hd₁⟩
  rcases h16_diff.2 with ⟨d₂, hd₂⟩
  rcases h2_an with ⟨m_an, hm_an⟩
  have hq_ne0_p : (q : ZMod p) ≠ 0 := by
    intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h0).symm
  let c_q : ℤ × ℤ := cubicInvCoord p hp3 (q : ZMod p)
  let c_q_bar : ℤ × ℤ := cubicInvCoord p hp3 ((q : ZMod p)⁻¹)
  have hc_q_bar : zOmegaToC c_q_bar = cubicTwistChar p hp3 (q : ZMod p) := by
    dsimp [c_q_bar]
    rw [zOmegaToC_cubicInvCoord, MulChar.inv_apply_eq_inv']
    apply inv_eq_of_mul_eq_one_left
    rw [← map_mul, mul_inv_cancel₀ hq_ne0_p, map_one]
  have hB_U_c : zOmegaToC (x024SexticRawPair p q hp3) - zOmegaToC UPair =
      (16 : ℂ) * zOmegaToC (d₁, d₂) := by
    unfold zOmegaToC
    have h1c : ((x024SexticRawPair p q hp3).1 : ℂ) - (UPair.1 : ℂ) = (16 : ℂ) * (d₁ : ℂ) := by
      exact_mod_cast hd₁
    have h2c : ((x024SexticRawPair p q hp3).2 : ℂ) - (UPair.2 : ℂ) = (16 : ℂ) * (d₂ : ℂ) := by
      exact_mod_cast hd₂
    linear_combination h1c + cubicOmega * h2c
  set remPair : ℤ × ℤ :=
    (d₁ + (zOmegaMul (m_an * c_q_bar.1, m_an * c_q_bar.2) (x024CubicAlphaPair p hp3)).1,
     d₂ + (zOmegaMul (m_an * c_q_bar.1, m_an * c_q_bar.2) (x024CubicAlphaPair p hp3)).2)
  have hbeta_pair :
      x024SexticBetaPair p q hp3 =
        ((zOmegaMul (-(c_q.1 + 1), -c_q.2) (x024CubicAlphaPair p hp3)).1 + 2 * remPair.1,
         (zOmegaMul (-(c_q.1 + 1), -c_q.2) (x024CubicAlphaPair p hp3)).2 + 2 * remPair.2) := by
    apply zOmegaToC_injective
    apply mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0)
    rw [← hB_eq]
    have hUP := hUPair_eq
    rw [hA_eq, hm_an, ← hc_q_bar, ← zOmegaToC_cubicInvCoord p hp3 (q : ZMod p)] at hUP
    have hmul1 := zOmegaToC_mul (-(c_q.1 + 1), -c_q.2) (x024CubicAlphaPair p hp3)
    have hmul2 := zOmegaToC_mul (m_an * c_q_bar.1, m_an * c_q_bar.2) (x024CubicAlphaPair p hp3)
    have hlin :
        zOmegaToC
          ((zOmegaMul (-(c_q.1 + 1), -c_q.2) (x024CubicAlphaPair p hp3)).1 + 2 * remPair.1,
           (zOmegaMul (-(c_q.1 + 1), -c_q.2) (x024CubicAlphaPair p hp3)).2 + 2 * remPair.2) =
        zOmegaToC (zOmegaMul (-(c_q.1 + 1), -c_q.2) (x024CubicAlphaPair p hp3)) +
          (2 : ℂ) * (zOmegaToC (d₁, d₂) +
            zOmegaToC (zOmegaMul (m_an * c_q_bar.1, m_an * c_q_bar.2)
              (x024CubicAlphaPair p hp3))) := by
      dsimp only [remPair]
      unfold zOmegaToC
      push_cast; ring
    have hneg_c : zOmegaToC (-(c_q.1 + 1), -c_q.2) = -zOmegaToC c_q - 1 := by
      unfold zOmegaToC; push_cast; ring
    have hmc : zOmegaToC (m_an * c_q_bar.1, m_an * c_q_bar.2) = (m_an : ℂ) * zOmegaToC c_q_bar := by
      unfold zOmegaToC; push_cast; ring
    rw [hlin, hmul1, hmul2, hneg_c, hmc]
    push_cast at hUP
    change zOmegaToC (x024SexticRawPair p q hp3) = _
    linear_combination hB_U_c + hUP
  obtain ⟨hsplit_dic, hinert_dic⟩ := cubicTwistChar_prime_dichotomy p hp3 hq.out hqp
  constructor
  · intro hnot_in
    obtain ⟨_, hχinv1⟩ := hsplit_dic hnot_in
    have hcq_eq : c_q = (1, 0) := by
      apply zOmegaToC_injective
      dsimp [c_q]
      rw [zOmegaToC_cubicInvCoord, hχinv1]
      simp [zOmegaToC]
    have hfac_eq : (-(c_q.1 + 1), -c_q.2) = (-2, 0) := by rw [hcq_eq]; norm_num
    rw [hfac_eq] at hbeta_pair
    have h2_b1 : (2 : ℤ) ∣ (x024SexticBetaPair p q hp3).1 := by
      rw [congrArg Prod.fst hbeta_pair]; unfold zOmegaMul; dsimp
      exact ⟨-(x024CubicAlphaPair p hp3).1 + remPair.1, by ring⟩
    have h2_b2 : (2 : ℤ) ∣ (x024SexticBetaPair p q hp3).2 := by
      rw [congrArg Prod.snd hbeta_pair]; unfold zOmegaMul; dsimp
      exact ⟨-(x024CubicAlphaPair p hp3).2 + remPair.2, by ring⟩
    rcases h2_b1 with ⟨k₁, hk₁⟩
    rcases h2_b2 with ⟨k₂, hk₂⟩
    have h4Z : (4 : ℤ) ∣ zOmegaNorm (x024SexticBetaPair p q hp3) := by
      unfold zOmegaNorm
      rw [hk₁, hk₂]
      exact ⟨k₁ ^ 2 - k₁ * k₂ + k₂ ^ 2, by ring⟩
    unfold x024SexticFactor
    have hto : ((zOmegaNorm (x024SexticBetaPair p q hp3)).toNat : ℤ) =
        zOmegaNorm (x024SexticBetaPair p q hp3) :=
      Int.toNat_of_nonneg (zOmegaNorm_nonneg _)
    exact Int.ofNat_dvd.mp (hto.symm ▸ h4Z)
  · intro hin
    obtain ⟨hsum_χ, hprod_χ⟩ := hinert_dic hin
    have hfac_eq_bar : (-(c_q.1 + 1), -c_q.2) = c_q_bar := by
      apply zOmegaToC_injective
      rw [hc_q_bar]
      have hz := zOmegaToC_cubicInvCoord p hp3 (q : ZMod p)
      change zOmegaToC (-(c_q.1 + 1), -c_q.2) = _
      unfold zOmegaToC at hz ⊢
      push_cast
      linear_combination -hz - hsum_χ
    rw [hfac_eq_bar] at hbeta_pair
    have hnorm_cbar : zOmegaNorm c_q_bar = 1 := by
      have hc := zOmegaToC_mul_star c_q_bar
      rw [hc_q_bar, star_cubicTwistChar_apply, hprod_χ] at hc
      exact_mod_cast hc.symm
    have hnorm_mul : ∀ x y : ℤ × ℤ, zOmegaNorm (zOmegaMul x y) = zOmegaNorm x * zOmegaNorm y := by
      intro x y
      unfold zOmegaNorm zOmegaMul; dsimp; ring
    have hnorm_mod2 :
        (2 : ℤ) ∣ zOmegaNorm (x024SexticBetaPair p q hp3) -
          zOmegaNorm (x024CubicAlphaPair p hp3) := by
      set u := zOmegaMul c_q_bar (x024CubicAlphaPair p hp3)
      have hnu : zOmegaNorm u = zOmegaNorm (x024CubicAlphaPair p hp3) := by
        rw [hnorm_mul, hnorm_cbar, one_mul]
      rw [← hnu, hbeta_pair]
      unfold zOmegaNorm; dsimp
      exact ⟨2 * remPair.1 ^ 2 - 2 * remPair.1 * remPair.2 + 2 * remPair.2 ^ 2 +
          2 * u.1 * remPair.1 - u.1 * remPair.2 - u.2 * remPair.1 + 2 * u.2 * remPair.2,
        by ring⟩
    have hiffZ :
        (2 : ℤ) ∣ zOmegaNorm (x024SexticBetaPair p q hp3) ↔
          (2 : ℤ) ∣ zOmegaNorm (x024CubicAlphaPair p hp3) := by
      constructor
      · intro h1; have h := dvd_sub h1 hnorm_mod2; rwa [sub_sub_cancel] at h
      · intro h2; have h := dvd_add hnorm_mod2 h2; rwa [sub_add_cancel] at h
    have htoB : ((x024SexticFactor p q hp3 : ℕ) : ℤ) =
        zOmegaNorm (x024SexticBetaPair p q hp3) :=
      Int.toNat_of_nonneg (zOmegaNorm_nonneg _)
    have htoA : ((x024CyclicCubicFactor p hp3 : ℕ) : ℤ) =
        zOmegaNorm (x024CubicAlphaPair p hp3) :=
      Int.toNat_of_nonneg (zOmegaNorm_nonneg _)
    exact not_congr ⟨fun h ↦ Int.ofNat_dvd.mp (htoA ▸ (hiffZ.mp (htoB ▸ Int.ofNat_dvd.mpr h))),
      fun h ↦ Int.ofNat_dvd.mp (htoB ▸ (hiffZ.mpr (htoA ▸ Int.ofNat_dvd.mpr h)))⟩

/-- Canonical empty `Fin 0` Mordell–Weil basis modulo torsion for rank-`0` curves. -/
def emptyMordellWeilBasis {K : Type} [Field K] (W : WeierstrassCurve K) :
    Fin 0 → W.toAffine.Point :=
  Fin.elim0

/-- Rank-`0` `IsNumberFieldMordellWeilBasisModTorsion` whenever every `K`-point is torsion. -/
theorem isNumberFieldMordellWeilBasisModTorsion_empty {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (htors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q) :
    IsNumberFieldMordellWeilBasisModTorsion W (emptyMordellWeilBasis W) := by
  refine ⟨linearIndependent_empty_type, fun Q ↦ ⟨Q, Fin.elim0, htors Q, by simp⟩⟩

/-- General rank-`0` constructor for `NumberFieldWeakBsdFor` and `NumberFieldStrongBsdAtPrimeFor · 2`. -/
theorem rankZero_weakBsd_and_twoPartStrongBsd
    {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hmin : IsNumberFieldGlobalMinimalModel W)
    (htors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q)
    (hfin_tors : Finite {Q : W.toAffine.Point // IsOfFinAddOrder Q})
    (hsha : Subsingleton (numberFieldShaPrimary W 2))
    (hfin_tam : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      numberFieldLocalTamagawa W v).Finite)
    {L_an : ℂ → ℂ} (hL : HasEntireNumberFieldHasseWeilL W L_an)
    {q_an : ℚ} (hq_ne : q_an ≠ 0)
    (hper_pos : 0 < globalMinimalArchimedeanPeriod W)
    (hL1 : L_an 1 = (((q_an : ℝ) * globalMinimalArchimedeanPeriod W : ℝ) : ℂ)) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    NumberFieldWeakBsdFor W ∧
    (padicValRat 2 q_an =
        padicValRat 2 (((numberFieldShaPrimaryCard W 2 : ℚ) *
          (numberFieldGlobalTamagawa W : ℚ)) / ((numberFieldTorsionCard W : ℚ) ^ 2)) →
      0 < q_an → NumberFieldStrongBsdAtPrimeFor W 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbasis := isNumberFieldMordellWeilBasisModTorsion_empty W htors
  have hL1_ne : L_an 1 ≠ 0 := by
    rw [hL1, ne_eq, Complex.ofReal_eq_zero]
    exact mul_ne_zero (Rat.cast_ne_zero.mpr hq_ne) hper_pos.ne'
  have han1 : AnalyticAt ℂ L_an 1 := hL.1 1 trivial
  have hord : analyticOrderAt L_an 1 = (0 : ENat) :=
    han1.analyticOrderAt_eq_zero.mpr hL1_ne
  refine ⟨⟨0, emptyMordellWeilBasis W, L_an, hbasis, hfin_tors, hL, hord⟩,
    fun hpadic hq_pos ↦ ?_⟩
  have hminFor : IsNumberFieldGlobalMinimalModelFor W W :=
    ⟨⟨1, one_smul _ W⟩, hmin⟩
  have hreg : numberFieldBsdRegulator W (emptyMordellWeilBasis W) = 1 := by
    unfold numberFieldBsdRegulator
    exact Matrix.det_fin_zero
  have htend : Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ 0) (𝓝[≠] (1 : ℂ))
      (𝓝 ((((q_an : ℝ) * globalMinimalArchimedeanPeriod W *
        numberFieldBsdRegulator W (emptyMordellWeilBasis W)) : ℝ) : ℂ)) := by
    simp only [pow_zero, div_one, hreg, mul_one, ← hL1]
    exact han1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨W, inferInstance, 0, emptyMordellWeilBasis W, L_an, q_an, hq_pos, hminFor, hbasis,
    hfin_tors, Finite.of_subsingleton, hfin_tam, hL, hord, htend, hpadic⟩

theorem numberFieldShaPrimaryCard_eq_one_of_subsingleton
    {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) (ℓ : ℕ)
    (hsub : Subsingleton (numberFieldShaPrimary W ℓ)) :
    numberFieldShaPrimaryCard W ℓ = 1 := by
  let _ : Unique (numberFieldShaPrimary W ℓ) :=
    { default := 0
      uniq := fun x ↦ hsub.elim x 0 }
  exact Nat.card_unique

end CyclicCubicAndSexticTwistDichotomy


end TruthMines.CyclicCubicTwoPartBsd

end

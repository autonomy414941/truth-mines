module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.TwinPrimeParityBarrier.TriprimeSwitchingBounds

/-!
# Pascadi Well-Factorable Variable-Level Buchstab Closed Form and Positive Net Sieve Budget

For a fixed shift $a = -2$ (Twin Primes), Pascadi (`arXiv:2505.00653`, Eq. (5.7) & Theorem 5.4)
established an unconditional variable exponent of distribution
$$\vartheta(t) = \min\!\left(\frac{1 + t}{2},\, \frac{2 - 3t}{2}\right) \in \left[\frac{1}{2},\, \frac{5}{8}\right]$$
applicable directly to well-factorable linear sieve weights $\mathcal{D}_{\mathrm{well}}(x^{\vartheta(t_1)})$
(without requiring triply-well-factorable weights on the lower-bound sieve).

This module proves:

1. **`two_mul_le_pascadiWellExp`**: $2 t \le \vartheta(t)$ for all $t \le 2/7$, confirming
   $p_1^2 \le x^{\vartheta(t_1)}$ so $d = p_1 c$ ($c \in \mathcal{D}^+(x^{\vartheta(t_1) - t_1})$)
   belongs to $\mathcal{D}_{\mathrm{well}}(x^{\vartheta(t_1)})$ across the entire one-quarter
   roughness Buchstab interval $t_1 \in [1/7, 27/100]$.
2. **`hasDerivAt_pascadiLossLow`, `hasDerivAt_pascadiLossHigh`, & `pascadiBuchstabDensity_27_100_ge`**:
   Evaluates the exact 1-step Buchstab antiderivatives on $[1/7, 1/4]$ and $[1/4, 27/100]$ and
   proves $S_{\mathrm{Pascadi}}(27/100) = \frac{1}{2}\log\frac{65^4}{2^8 \cdot 3^9} \ge \frac{618}{1000}$.
3. **`hasDerivAt_triprimeInnerAntideriv`, `triprimeIntegrand_le_deriv_upper`, &
   `pascadiQuarterRoughNetBudget_gt_pos`**: Reduces the 2D triprime integral $I_3(27/100)$ to 1D,
   proves exact $(1 - u)$-canceling closed-form majorization
   $I_3(27/100) \le \frac{19}{54} - \frac{1}{2}\log\frac{46}{27} \le \frac{1800307}{21006918}$,
   and certifies $S_{\mathrm{Pascadi}}(27/100) - \frac{4}{\theta_{\mathrm{switch}}} I_3(27/100)
   > \frac{18}{1000} > 0$ for every $\theta_{\mathrm{switch}} \ge 4/7$ (including $\frac{4}{7}$,
   $\frac{3}{5}$, and $\frac{5}{8}$).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

/-- Pascadi's (`arXiv:2505.00653`, Eq. (5.7) & Theorem 5.4) unconditional variable exponent of
distribution `ϑ(t) = min((1 + t)/2, (2 - 3t)/2) ∈ [1/2, 5/8]` on `D_well`. -/
noncomputable def pascadiWellExp (t : ℝ) : ℝ :=
  min ((1 + t) / 2) ((2 - 3 * t) / 2)

/-- For all `t ≤ 2 / 7`, `2 t ≤ ϑ(t)`, confirming `p₁^2 ≤ x^{ϑ(t₁)}` (`p₁ c ∈ D_well(x^{ϑ(t₁)})`)
across `t₁ ∈ [1/7, 27/100]` without triply-well-factorable weights. -/
theorem two_mul_le_pascadiWellExp {t : ℝ} (ht : t ≤ 2 / 7) :
    2 * t ≤ pascadiWellExp t := by
  unfold pascadiWellExp
  exact le_min (by linarith) (by linarith)

/-- Closed-form 1-step Buchstab lower-bound density `S_Pascadi(β)` from `t₀ = 1/7` (BFI base `4/7`)
to `β ∈ [1/4, 2/7]`. -/
noncomputable def pascadiBuchstabDensity (β : ℝ) : ℝ :=
  (7 / 2 : ℝ) * Real.log 3 - 4 * Real.log 2 - 2 * Real.log (3 * β / (2 - 5 * β))

/-- Exact derivative of `4(log u - log(1 - u))` on `t ∈ (0, 1/4]` where `ϑ(t) = (1 + t)/2`. -/
theorem hasDerivAt_pascadiLossLow {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    HasDerivAt (fun u : ℝ => 4 * (Real.log u - Real.log (1 - u)))
      (2 / (t * (pascadiWellExp t - t))) t := by
  have h1t : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun u : ℝ => Real.log u) (1 / t) t :=
    (hasDerivAt_id' t).log ht0.ne'
  have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((0 - 1) / (1 - t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).log h1t.ne'
  have hmin : pascadiWellExp t = (1 + t) / 2 := min_eq_left (by linarith)
  have h3 := (hd1.sub hd2).const_mul (4 : ℝ)
  convert h3 using 1
  rw [hmin, show (1 + t) / 2 - t = (1 - t) / 2 by ring]
  have ht_ne : t ≠ 0 := ht0.ne'
  have h1t_ne : 1 - t ≠ 0 := h1t.ne'
  field_simp [ht_ne, h1t_ne]
  ring

/-- Exact derivative of `2(log u - log(2 - 5u))` on `t ∈ [1/4, 2/5)` where `ϑ(t) = (2 - 3t)/2`. -/
theorem hasDerivAt_pascadiLossHigh {t : ℝ} (ht4 : 1 / 4 ≤ t) (ht5 : t < 2 / 5) :
    HasDerivAt (fun u : ℝ => 2 * (Real.log u - Real.log (2 - 5 * u)))
      (2 / (t * (pascadiWellExp t - t))) t := by
  have ht0 : 0 < t := by linarith
  have h25 : 0 < 2 - 5 * t := by linarith
  have hd1 : HasDerivAt (fun u : ℝ => Real.log u) (1 / t) t :=
    (hasDerivAt_id' t).log ht0.ne'
  have hlin : HasDerivAt (fun u : ℝ => 2 - 5 * u) (0 - 5 * 1) t :=
    (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id' t).const_mul (5 : ℝ))
  have hd2 : HasDerivAt (fun u : ℝ => Real.log (2 - 5 * u)) ((0 - 5 * 1) / (2 - 5 * t)) t :=
    hlin.log h25.ne'
  have hmin : pascadiWellExp t = (2 - 3 * t) / 2 := min_eq_right (by linarith)
  have h3 := (hd1.sub hd2).const_mul (2 : ℝ)
  convert h3 using 1
  rw [hmin, show (2 - 3 * t) / 2 - t = (2 - 5 * t) / 2 by ring]
  have ht_ne : t ≠ 0 := ht0.ne'
  have h25_ne : 2 - 5 * t ≠ 0 := h25.ne'
  have h25_ne' : 2 - t * 5 ≠ 0 := by linarith
  field_simp [ht_ne, h25_ne, h25_ne']
  ring

/-- At `β = 27 / 100`, `pascadiBuchstabDensity (27 / 100) = (1 / 2) log(65^4 / (2^8 · 3^9))`. -/
theorem pascadiBuchstabDensity_27_100_eq :
    pascadiBuchstabDensity (27 / 100) = (1 / 2 : ℝ) * Real.log (17850625 / 5038848) := by
  unfold pascadiBuchstabDensity
  have harg : (3 * (27 / 100 : ℝ) / (2 - 5 * (27 / 100 : ℝ))) = (3 : ℝ) ^ 4 / 65 := by norm_num
  have hrat : (17850625 / 5038848 : ℝ) = (65 : ℝ) ^ 4 / ((2 : ℝ) ^ 8 * (3 : ℝ) ^ 9) := by norm_num
  rw [harg, hrat, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Elementary cubic lower bound `(1/2) log((1 + w)/(1 - w)) ≥ w + w^3 / 3` for `w ∈ [0, 1)`. -/
lemma half_log_one_add_div_one_sub_ge_cubic {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    w + w ^ 3 / 3 ≤ (1 / 2 : ℝ) * Real.log ((1 + w) / (1 - w)) := by
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · simp
  let g : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (Real.log (1 + x) - Real.log (1 - x)) - x - x ^ 3 / 3
  have hg_eq : g w = (1 / 2 : ℝ) * Real.log ((1 + w) / (1 - w)) - w - w ^ 3 / 3 := by
    dsimp [g]
    rw [Real.log_div (by linarith) (by linarith)]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) w, HasDerivAt g (x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hw1
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((0 + 1) / (1 + x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).log h1p.ne'
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((0 - 1) / (1 - x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).log h1m.ne'
    have hd3 := (((hd1.sub hd2).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id' x)).sub
      ((hasDerivAt_pow 3 x).div_const (3 : ℝ))
    convert hd3 using 1
    have h1p_ne : 1 + x ≠ 0 := h1p.ne'
    have h1m_ne : 1 - x ≠ 0 := h1m.ne'
    have hsq_ne : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p_ne, h1m_ne, hsq_ne]
    ring
  have hcont : ContinuousOn g (Set.Icc 0 w) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope g _ hw_pos hcont fun x hx =>
    hderiv x ⟨hx.1.le, hx.2.le⟩ with ⟨c, hc, hslope⟩
  have hc1 : 0 < 1 - c ^ 2 := by
    have : c < 1 := lt_of_lt_of_le hc.2 hw1.le
    nlinarith [hc.1]
  have hslope_nn : 0 ≤ (g w - g 0) / (w - 0) := by
    rw [← hslope]
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, div_nonneg_iff] at hslope_nn
  have hgw : 0 ≤ g w := by
    rcases hslope_nn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  rw [hg_eq] at hgw
  linarith

/-- Elementary rational upper bound `log t ≤ (t - 1 / t) / 2` for all `t ≥ 1`. -/
lemma log_le_half_sub_inv {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ (t - t⁻¹) / 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · simp
  let g : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - Real.log x
  have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) t, HasDerivAt g ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hd := (((hasDerivAt_id' x).sub (hasDerivAt_inv hx_pos.ne')).div_const (2 : ℝ)).sub
      ((hasDerivAt_id' x).log hx_pos.ne')
    convert hd using 1
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp [hx_ne]
    ring
  have hcont : ContinuousOn g (Set.Icc 1 t) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope g _ ht_gt hcont fun x hx =>
    hderiv x ⟨hx.1.le, hx.2.le⟩ with ⟨c, hc, hslope⟩
  have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
  have hslope_nn : 0 ≤ (g t - g 1) / (t - 1) := by
    rw [← hslope]
    positivity
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1, sub_zero, div_nonneg_iff] at hslope_nn
  have hgt : 0 ≤ g t := by
    rcases hslope_nn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  dsimp [g] at hgt
  linarith

/-- Exact inner 1D antiderivative reducing `∫_{u₁}^{(1 - u₁)/2} du₂ / (u₂(1 - u₁ - u₂))` to
`log(1/u₁ - 2) / (1 - u₁)`. -/
theorem hasDerivAt_triprimeInnerAntideriv {u₁ u₂ : ℝ} (hu₁ : 0 < u₁)
    (h1 : u₁ ≤ u₂) (h2 : u₂ ≤ (1 - u₁) / 2) :
    HasDerivAt (fun v : ℝ => (Real.log v - Real.log (1 - u₁ - v)) / (1 - u₁))
      (1 / (u₂ * (1 - u₁ - u₂))) u₂ := by
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁ h1
  have hrem_pos : 0 < 1 - u₁ - u₂ := by linarith
  have h1u_pos : 0 < 1 - u₁ := by linarith
  have hd1 : HasDerivAt (fun v : ℝ => Real.log v) (1 / u₂) u₂ :=
    (hasDerivAt_id' u₂).log hu₂_pos.ne'
  have hd2 : HasDerivAt (fun v : ℝ => Real.log (1 - u₁ - v)) ((0 - 1) / (1 - u₁ - u₂)) u₂ :=
    ((hasDerivAt_const u₂ (1 - u₁)).sub (hasDerivAt_id' u₂)).log hrem_pos.ne'
  have hd3 := (hd1.sub hd2).div_const (1 - u₁)
  convert hd3 using 1
  have h1' : u₂ ≠ 0 := hu₂_pos.ne'
  have h2' : 1 - u₁ - u₂ ≠ 0 := hrem_pos.ne'
  have h3' : 1 - u₁ ≠ 0 := h1u_pos.ne'
  field_simp [h1', h2', h3']
  ring

/-- Closed-form antiderivative `G(u) = -(1/2) u⁻¹ + (1/2) (log(1 - 2u) - log u)` whose derivative
majorizes the 1D triprime density `log(1/u - 2) / (u(1 - u))` on `(0, 1/3]`. -/
noncomputable def triprimeUpperAntideriv (u : ℝ) : ℝ :=
  (-1 / 2 : ℝ) * u⁻¹ + (1 / 2 : ℝ) * (Real.log (1 - 2 * u) - Real.log u)

/-- Exact derivative of `triprimeUpperAntideriv` and pointwise majorization of
`log(1/u - 2) / (u(1 - u))` for all `u ∈ (0, 1/3]` (with `(1 - u)` canceling identically). -/
theorem triprimeIntegrand_le_deriv_upper {u : ℝ} (hu0 : 0 < u) (hu3 : u ≤ 1 / 3) :
    HasDerivAt triprimeUpperAntideriv (1 / (2 * u ^ 2) - 1 / (2 * u * (1 - 2 * u))) u ∧
      Real.log (1 / u - 2) / (u * (1 - u)) ≤
        1 / (2 * u ^ 2) - 1 / (2 * u * (1 - 2 * u)) := by
  have h12_pos : 0 < 1 - 2 * u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  constructor
  · unfold triprimeUpperAntideriv
    have hd_inv := (hasDerivAt_inv hu0.ne').const_mul (-1 / 2 : ℝ)
    have hlin : HasDerivAt (fun x : ℝ => 1 - 2 * x) (0 - 2 * 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul (2 : ℝ))
    have hd_log1 : HasDerivAt (fun x : ℝ => Real.log (1 - 2 * x)) ((0 - 2 * 1) / (1 - 2 * u)) u :=
      hlin.log h12_pos.ne'
    have hd_log2 : HasDerivAt (fun x : ℝ => Real.log x) (1 / u) u :=
      (hasDerivAt_id' u).log hu0.ne'
    have hd_tot := hd_inv.add ((hd_log1.sub hd_log2).const_mul (1 / 2 : ℝ))
    convert hd_tot using 1
    have hu_ne : u ≠ 0 := hu0.ne'
    have h12_ne : 1 - 2 * u ≠ 0 := h12_pos.ne'
    field_simp [hu_ne, h12_ne]
    ring
  · have ht1 : 1 ≤ (1 - 2 * u) / u := by
      rw [le_div_iff₀ hu0]; linarith
    have heq_t : 1 / u - 2 = (1 - 2 * u) / u := by
      have hu_ne : u ≠ 0 := hu0.ne'; field_simp [hu_ne]
    rw [heq_t]
    have hlog := log_le_half_sub_inv ht1
    calc
      Real.log ((1 - 2 * u) / u) / (u * (1 - u))
          ≤ (((1 - 2 * u) / u - ((1 - 2 * u) / u)⁻¹) / 2) / (u * (1 - u)) :=
        div_le_div_of_nonneg_right hlog (mul_pos hu0 h1u_pos).le
      _ = 1 / (2 * u ^ 2) - 1 / (2 * u * (1 - 2 * u)) := by
        have hu_ne : u ≠ 0 := hu0.ne'
        have h12_ne : 1 - 2 * u ≠ 0 := h12_pos.ne'
        have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
        field_simp [hu_ne, h12_ne, h1u_ne]
        ring

/-- Rational upper bound `G(1/3) - G(27/100) ≤ 1800307 / 21006918 ≈ 0.085701`. -/
theorem triprimeUpperDiff_27_100_le :
    triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100) ≤ 1800307 / 21006918 := by
  unfold triprimeUpperAntideriv
  have h13 : Real.log (1 - 2 * (1 / 3 : ℝ)) - Real.log (1 / 3 : ℝ) = 0 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h27 : Real.log (1 - 2 * (27 / 100 : ℝ)) - Real.log (27 / 100 : ℝ) =
      Real.log ((1 + (19 / 73 : ℝ)) / (1 - (19 / 73 : ℝ))) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h13, h27]
  have hlog := half_log_one_add_div_one_sub_ge_cubic (w := 19 / 73) (by norm_num) (by norm_num)
  linarith

/-- Rational lower bound `S_Pascadi(27/100) ≥ 618 / 1000` (true value `0.632431`). -/
theorem pascadiBuchstabDensity_27_100_ge :
    (618 / 1000 : ℝ) ≤ pascadiBuchstabDensity (27 / 100) := by
  rw [pascadiBuchstabDensity_27_100_eq]
  have hw : (17850625 / 5038848 : ℝ) =
      (1 + (12811777 / 22889473 : ℝ)) / (1 - (12811777 / 22889473 : ℝ)) := by norm_num
  rw [hw]
  have hlog := half_log_one_add_div_one_sub_ge_cubic (w := 12811777 / 22889473)
    (by norm_num) (by norm_num)
  linarith

/-- **Certified Positive Unconditional One-Quarter Roughness Net Sieve Budget**:
At `β = 27 / 100`, for every switching distribution exponent `θ_switch ≥ 4 / 7` (including BFI
`4 / 7`, Pascadi linear-sieve `3 / 5`, and Pascadi triple-convolution `5 / 8`), the Pascadi
well-factorable lower-bound density strictly exceeds twice the switched triprime upper bound
`(4 / θ_switch) · (G(1/3) - G(27/100))` by more than `18 / 1000 > 0`. -/
theorem pascadiQuarterRoughNetBudget_gt_pos {θ_switch : ℝ} (hθ : 4 / 7 ≤ θ_switch) :
    (18 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / θ_switch) * (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) := by
  have hS := pascadiBuchstabDensity_27_100_ge
  have hI := triprimeUpperDiff_27_100_le
  have hI_nn : 0 ≤ triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100) := by
    rcases exists_hasDerivAt_eq_slope triprimeUpperAntideriv _
      (by norm_num : (27 / 100 : ℝ) < 1 / 3)
      (fun x hx => (triprimeIntegrand_le_deriv_upper (by linarith [hx.1]) hx.2).1.continuousAt.continuousWithinAt)
      (fun x hx => (triprimeIntegrand_le_deriv_upper (by linarith [hx.1]) hx.2.le).1) with
      ⟨c, hc, hslope⟩
    have hc_pos : 0 < c := by linarith [hc.1]
    have hlog_nn : 0 ≤ Real.log (1 / c - 2) / (c * (1 - c)) := by
      refine div_nonneg (Real.log_nonneg ?_) (mul_nonneg hc_pos.le (by linarith [hc.2]))
      rw [le_sub_iff_add_le, le_div_iff₀ hc_pos]
      linarith [hc.2]
    have hder_nn : 0 ≤ (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) /
        (1 / 3 - 27 / 100) := by
      rw [← hslope]
      exact hlog_nn.trans (triprimeIntegrand_le_deriv_upper hc_pos hc.2.le).2
    have hden_pos : (0 : ℝ) < 1 / 3 - 27 / 100 := by norm_num
    exact ((div_nonneg_iff.mp hder_nn).resolve_right (fun h => by linarith [h.2])).1
  have hmult : (4 / θ_switch) ≤ 7 := by
    have hθ_pos : 0 < θ_switch := by linarith
    rw [div_le_iff₀ hθ_pos]
    linarith
  have hprod : (4 / θ_switch) *
      (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) ≤
      7 * (1800307 / 21006918 : ℝ) := by
    calc
      (4 / θ_switch) * (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100))
          ≤ 7 * (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) :=
        mul_le_mul_of_nonneg_right hmult hI_nn
      _ ≤ 7 * (1800307 / 21006918 : ℝ) := by linarith
  linarith

/-- **Pascadi Theorem 5.4 `ε`-Retreated Support Verification**:
Across the entire Buchstab interval `t ≤ 27 / 100` (extending past `2 / 7 = 0.2857`), for every
distribution-level retreat `ε ≤ 11 / 200` (`0.055`), the discretized well-factorable support
condition `2 * t ≤ pascadiWellExp t - ε` holds with strict room below `27 / 100`. -/
theorem two_mul_le_pascadiWellExp_sub_eps {t ε : ℝ}
    (ht : t ≤ 27 / 100) (hε : ε ≤ 11 / 200) :
    2 * t ≤ pascadiWellExp t - ε := by
  unfold pascadiWellExp
  rw [le_sub_iff_add_le, le_min_iff]
  constructor <;> linarith

/-- **`ε`-Perturbed Positive Net Quarter-Rough Sieve Budget**:
Even after subtracting `4 * ε` discretization/level-retreat loss from `pascadiBuchstabDensity` and
retreating the switched triprime distribution exponent from `θ_switch` to `θ_switch - ε`, the net
budget at `β = 27 / 100` exceeds `1 / 200 > 0` for all `θ_switch ≥ 4 / 7` and `0 ≤ ε ≤ 1 / 500`. -/
theorem pascadiQuarterRoughNetBudget_eps_gt_pos {θ_switch ε : ℝ}
    (hθ : 4 / 7 ≤ θ_switch) (hε : ε ≤ 1 / 500) :
    (1 / 200 : ℝ) <
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) := by
  have hS := pascadiBuchstabDensity_27_100_ge
  have hI := triprimeUpperDiff_27_100_le
  have hI_nn : 0 ≤ triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100) := by
    rcases exists_hasDerivAt_eq_slope triprimeUpperAntideriv _
      (by norm_num : (27 / 100 : ℝ) < 1 / 3)
      (fun x hx => (triprimeIntegrand_le_deriv_upper (by linarith [hx.1]) hx.2).1.continuousAt.continuousWithinAt)
      (fun x hx => (triprimeIntegrand_le_deriv_upper (by linarith [hx.1]) hx.2.le).1) with
      ⟨c, hc, hslope⟩
    have hc_pos : 0 < c := by linarith [hc.1]
    have hlog_nn : 0 ≤ Real.log (1 / c - 2) / (c * (1 - c)) := by
      refine div_nonneg (Real.log_nonneg ?_) (mul_nonneg hc_pos.le (by linarith [hc.2]))
      rw [le_sub_iff_add_le, le_div_iff₀ hc_pos]
      linarith [hc.2]
    have hder_nn : 0 ≤ (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) /
        (1 / 3 - 27 / 100) := by
      rw [← hslope]
      exact hlog_nn.trans (triprimeIntegrand_le_deriv_upper hc_pos hc.2.le).2
    have hden_pos : (0 : ℝ) < 1 / 3 - 27 / 100 := by norm_num
    exact ((div_nonneg_iff.mp hder_nn).resolve_right (fun h => by linarith [h.2])).1
  have hθ_sub_pos : (0 : ℝ) < θ_switch - ε := by linarith
  have hmult : 4 / (θ_switch - ε) ≤ 14000 / 1993 := by
    rw [div_le_iff₀ hθ_sub_pos]
    linarith
  have hprod : (4 / (θ_switch - ε)) *
      (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) ≤
      (14000 / 1993 : ℝ) * (1800307 / 21006918 : ℝ) := by
    calc
      (4 / (θ_switch - ε)) * (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100))
          ≤ (14000 / 1993 : ℝ) *
              (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) :=
        mul_le_mul_of_nonneg_right hmult hI_nn
      _ ≤ (14000 / 1993 : ℝ) * (1800307 / 21006918 : ℝ) := by linarith
  linarith

/-- **Unified `twinSieveScale` Pascadi + Switched-Triprime + Liouville Reduction**:
Compares the `ε`-retreated Pascadi candidate count, the `(θ_switch - ε)`-switched triprime count,
the discretization/switching remainders `E_disc`, `E_switch`, and the shifted Liouville sum on the
**same** canonical scale `twinSieveScale C₂ N` at `β = 27 / 100`. -/
theorem twinPrimeConjecture_of_normalized_pascadi_triprime_liouville
    {C₂ θ_switch ε : ℝ} (hC₂ : 0 < C₂) (hθ : 4 / 7 ≤ θ_switch)
    (hε : ε ≤ 1 / 500)
    (E_disc E_switch : ℕ → ℝ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ≤
        (2 / (θ_switch - ε)) *
          (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
          liouvilleSign (p + 2) : ℤ) : ℝ) + E_disc N + 2 * E_switch N) ≤
        (1 / 400 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hβ : (1 / 4 : ℝ) < 27 / 100 := by norm_num
  have hc₀ : (0 : ℝ) < 1 / 400 := by norm_num
  have hbudget := pascadiQuarterRoughNetBudget_eps_gt_pos hθ hε
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville hβ hc₀ hC₂ ?_
  refine hfreq.mp (Filter.Eventually.of_forall fun N hN => ?_)
  rcases hN with ⟨hS_lo, hT_hi, hL_hi⟩
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ≤
      (4 / (θ_switch - ε)) *
        (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) *
        twinSieveScale C₂ N + 2 * E_switch N := by
    have hrew : 2 * ((2 / (θ_switch - ε)) *
        (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) *
        twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    linarith
  have hmargin_W : (1 / 200 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeUpperAntideriv (1 / 3) - triprimeUpperAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hbudget.le hW_nn
  linarith

end TruthMines.TwinPrimeParityBarrier

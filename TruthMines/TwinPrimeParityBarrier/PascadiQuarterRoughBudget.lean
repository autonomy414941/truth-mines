module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.TwinPrimeParityBarrier.BilinearSpectralCancellation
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

/-- Tightened rational lower bound `S_Pascadi(27/100) ≥ 632 / 1000` (true value `0.632431`),
obtained by factoring `17850625 / 5038848 = (3 / 2)^3 * (17850625 / 17006112)`. -/
theorem pascadiBuchstabDensity_27_100_ge_632 :
    (632 / 1000 : ℝ) ≤ pascadiBuchstabDensity (27 / 100) := by
  rw [pascadiBuchstabDensity_27_100_eq]
  have hfac : (17850625 / 5038848 : ℝ) = (3 / 2 : ℝ) ^ 3 * (17850625 / 17006112 : ℝ) := by
    norm_num
  rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hw1 : (3 / 2 : ℝ) = (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) := by norm_num
  have hw2 : (17850625 / 17006112 : ℝ) =
      (1 + (844513 / 34856737 : ℝ)) / (1 - (844513 / 34856737 : ℝ)) := by norm_num
  rw [hw1, hw2]
  have hl1 := half_log_one_add_div_one_sub_ge_cubic (w := 1 / 5) (by norm_num) (by norm_num)
  have hl2 := half_log_one_add_div_one_sub_ge_cubic (w := 844513 / 34856737)
    (by norm_num) (by norm_num)
  push_cast
  linarith

/-- Simpson's fourth-order rational upper bound on `Real.log t` for all `t ≥ 1`:
`log t ≤ ((t - 1) / 6) * (1 + 8 / (1 + t) + 1 / t)` (with derivative excess
`(x - 1)^4 / (6 x^2 (1 + x)^2) ≥ 0`). -/
lemma log_le_simpson_rational {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ ((t - 1) / 6) * (1 + 8 / (1 + t) + 1 / t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · norm_num
  let g : ℝ → ℝ := fun x =>
    (x - 1) / 6 + (4 / 3 : ℝ) * (1 - 2 * (1 + x)⁻¹) + (1 - x⁻¹) / 6 - Real.log x
  have hg_eq : g t = ((t - 1) / 6) * (1 + 8 / (1 + t) + 1 / t) - Real.log t := by
    dsimp [g]
    have ht0 : t ≠ 0 := by linarith
    have ht1 : 1 + t ≠ 0 := by linarith
    field_simp [ht0, ht1]
    ring
  have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) t,
      HasDerivAt g ((x - 1) ^ 4 / (6 * x ^ 2 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have h1x_pos : 0 < 1 + x := by linarith
    have hd1 := ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))).div_const (6 : ℝ)
    have hd2 := ((hasDerivAt_const x (1 : ℝ)).sub
      ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).inv h1x_pos.ne').const_mul (2 : ℝ))).const_mul
      (4 / 3 : ℝ)
    have hd3 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_inv hx_pos.ne')).div_const (6 : ℝ)
    have hd4 : HasDerivAt Real.log (1 / x) x := (hasDerivAt_id' x).log hx_pos.ne'
    convert ((hd1.add hd2).add hd3).sub hd4 using 1
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have h1x_ne : 1 + x ≠ 0 := h1x_pos.ne'
    dsimp
    field_simp [hx_ne, h1x_ne]
    ring
  have hcont : ContinuousOn g (Set.Icc 1 t) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope g _ ht_gt hcont fun x hx =>
    hderiv x ⟨hx.1.le, hx.2.le⟩ with ⟨c, hc, hslope⟩
  have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
  have hslope_nn : 0 ≤ (g t - g 1) / (t - 1) := by
    rw [← hslope]
    positivity
  have hg1 : g 1 = 0 := by simp [g]; norm_num
  rw [hg1, sub_zero, div_nonneg_iff] at hslope_nn
  have hgt : 0 ≤ g t := by
    rcases hslope_nn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  rw [hg_eq] at hgt
  linarith

/-- Closed-form Simpson-majorized triprime antiderivative
`G_simp(u) = -(15u + 1)/(6u(1 - u)) + (7/6) log u - (4/3) log(1 - u) + (1/6) log(1 - 2u)`. -/
noncomputable def triprimeSimpsonAntideriv (u : ℝ) : ℝ :=
  (-1 / 6 : ℝ) * u⁻¹ + (-8 / 3 : ℝ) * (1 - u)⁻¹ +
    (7 / 6 : ℝ) * Real.log u - (4 / 3 : ℝ) * Real.log (1 - u) +
    (1 / 6 : ℝ) * Real.log (1 - 2 * u)

/-- Exact derivative of `triprimeSimpsonAntideriv` and pointwise majorization of the 1D triprime
density `log(1/u - 2) / (u(1 - u))` on `(0, 1/3]`. -/
theorem triprimeIntegrand_le_deriv_simpson {u : ℝ} (hu0 : 0 < u) (hu3 : u ≤ 1 / 3) :
    HasDerivAt triprimeSimpsonAntideriv
        ((1 - 3 * u) * (1 + 6 * u - 15 * u ^ 2) /
          (6 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u))) u ∧
      Real.log (1 / u - 2) / (u * (1 - u)) ≤
        (1 - 3 * u) * (1 + 6 * u - 15 * u ^ 2) /
          (6 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u)) := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h12_pos : 0 < 1 - 2 * u := by linarith
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
  have h12_ne : 1 - 2 * u ≠ 0 := h12_pos.ne'
  constructor
  · unfold triprimeSimpsonAntideriv
    have hd1 := (hasDerivAt_inv hu_ne).const_mul (-1 / 6 : ℝ)
    have hlin1 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
    have hd2 := (hlin1.inv h1u_ne).const_mul (-8 / 3 : ℝ)
    have hd3 := ((hasDerivAt_id' u).log hu_ne).const_mul (7 / 6 : ℝ)
    have hd4 := (hlin1.log h1u_ne).const_mul (4 / 3 : ℝ)
    have hlin2 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (0 - 2 * 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul 2)
    have hd5 := (hlin2.log h12_ne).const_mul (1 / 6 : ℝ)
    convert (((hd1.add hd2).add hd3).sub hd4).add hd5 using 1
    have h12_ne' : 1 - u * 2 ≠ 0 := by linarith
    field_simp [hu_ne, h1u_ne, h12_ne, h12_ne']
    ring
  · have ht1 : 1 ≤ (1 - 2 * u) / u := by rw [le_div_iff₀ hu0]; linarith
    have heq_t : 1 / u - 2 = (1 - 2 * u) / u := by field_simp [hu_ne]
    rw [heq_t]
    have hsimp := log_le_simpson_rational ht1
    calc
      Real.log ((1 - 2 * u) / u) / (u * (1 - u))
          ≤ ((((1 - 2 * u) / u - 1) / 6) *
              (1 + 8 / (1 + (1 - 2 * u) / u) + 1 / ((1 - 2 * u) / u))) /
              (u * (1 - u)) :=
            div_le_div_of_nonneg_right hsimp (mul_pos hu0 h1u_pos).le
      _ = (1 - 3 * u) * (1 + 6 * u - 15 * u ^ 2) /
            (6 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u)) := by
            have hsum_ne : u + (1 - 2 * u) ≠ 0 := by linarith
            field_simp [hu_ne, h1u_ne, h12_ne, hsum_ne]
            ring

/-- Tight rational upper bound `G_simp(1/3) - G_simp(27/100) ≤ 835 / 10000` (true value `0.083399`). -/
theorem triprimeSimpsonDiff_27_100_le :
    triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100) ≤ 835 / 10000 := by
  unfold triprimeSimpsonAntideriv
  have hlog_comb :
      ((7 / 6 : ℝ) * Real.log (1 / 3) - (4 / 3 : ℝ) * Real.log (1 - 1 / 3) +
        (1 / 6 : ℝ) * Real.log (1 - 2 * (1 / 3))) -
      ((7 / 6 : ℝ) * Real.log (27 / 100) - (4 / 3 : ℝ) * Real.log (1 - 27 / 100) +
        (1 / 6 : ℝ) * Real.log (1 - 2 * (27 / 100))) =
      (1 / 6 : ℝ) * (4 * Real.log (3 / 2) +
        Real.log (806460091894081 / 623604416550048)) := by
    have l13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    have l23 : Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 - Real.log 3 := by
      rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    have l123 : Real.log (1 - 2 * (1 / 3 : ℝ)) = -Real.log 3 := by
      rw [show (1 - 2 * (1 / 3 : ℝ)) = 1 / 3 by norm_num, l13]
    have l27 : Real.log (27 / 100 : ℝ) = 3 * Real.log 3 - Real.log 100 := by
      rw [show (27 / 100 : ℝ) = (3 : ℝ) ^ 3 / 100 by norm_num,
        Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; rfl
    have l73 : Real.log (1 - (27 / 100 : ℝ)) = Real.log 73 - Real.log 100 := by
      rw [show (1 - (27 / 100 : ℝ)) = 73 / 100 by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    have l46 : Real.log (1 - 2 * (27 / 100 : ℝ)) = Real.log 2 + Real.log 23 - Real.log 100 := by
      rw [show (1 - 2 * (27 / 100 : ℝ)) = (2 * 23) / 100 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    have l32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have lrem : Real.log (806460091894081 / 623604416550048 : ℝ) =
        8 * Real.log 73 - (5 * Real.log 2 + 25 * Real.log 3 + Real.log 23) := by
      rw [show (806460091894081 / 623604416550048 : ℝ) =
          (73 : ℝ) ^ 8 / (((2 : ℝ) ^ 5 * (3 : ℝ) ^ 25) * 23) by norm_num,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [l13, l23, l123, l27, l73, l46, l32, lrem]
    ring
  have hub1 := log_le_simpson_rational (t := 3 / 2) (by norm_num)
  have hub2 := log_le_simpson_rational (t := 806460091894081 / 623604416550048) (by norm_num)
  linarith

/-- **Positive Net Sieve Budget Even at the Unsplit Cutoff `θ_switch = 54 / 100 = 2 * (27 / 100)`**:
Resolves the `z₀ ≤ D = ⌊N^{0.27}⌋₊` (`z₀^2 ≤ N^{0.54}`) budget check: for **every** switching
exponent `θ_switch ≥ 54 / 100` (including the unsplit cutoff `54 / 100` as well as `4 / 7`,
`3 / 5`, and `5 / 8`), the Pascadi well-factorable density exceeds twice the Simpson-majorized
switched triprime bound by more than `13 / 1000 > 0`. -/
theorem pascadiQuarterRoughNetBudget_unsplit54_gt_pos {θ_switch : ℝ}
    (hθ : 54 / 100 ≤ θ_switch) :
    (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / θ_switch) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
  have hS := pascadiBuchstabDensity_27_100_ge_632
  have hI := triprimeSimpsonDiff_27_100_le
  have hI_nn : 0 ≤ triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100) := by
    rcases exists_hasDerivAt_eq_slope triprimeSimpsonAntideriv _
      (by norm_num : (27 / 100 : ℝ) < 1 / 3)
      (fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1]) hx.2).1.continuousAt.continuousWithinAt)
      (fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1]) hx.2.le).1) with
      ⟨c, hc, hslope⟩
    have hc_pos : 0 < c := by linarith [hc.1]
    have hlog_nn : 0 ≤ Real.log (1 / c - 2) / (c * (1 - c)) := by
      refine div_nonneg (Real.log_nonneg ?_) (mul_nonneg hc_pos.le (by linarith [hc.2]))
      rw [le_sub_iff_add_le, le_div_iff₀ hc_pos]
      linarith [hc.2]
    have hder_nn : 0 ≤ (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) /
        (1 / 3 - 27 / 100) := by
      rw [← hslope]
      exact hlog_nn.trans (triprimeIntegrand_le_deriv_simpson hc_pos hc.2.le).2
    have hden_pos : (0 : ℝ) < 1 / 3 - 27 / 100 := by norm_num
    exact ((div_nonneg_iff.mp hder_nn).resolve_right (fun h => by linarith [h.2])).1
  have hmult : 4 / θ_switch ≤ 200 / 27 := by
    have hθ_pos : 0 < θ_switch := by linarith
    rw [div_le_iff₀ hθ_pos]
    linarith
  have hprod : (4 / θ_switch) *
      (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) ≤
      (200 / 27 : ℝ) * (835 / 10000 : ℝ) := by
    calc
      (4 / θ_switch) * (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))
          ≤ (200 / 27 : ℝ) *
              (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
        mul_le_mul_of_nonneg_right hmult hI_nn
      _ ≤ (200 / 27 : ℝ) * (835 / 10000 : ℝ) := by linarith
  linarith

/-- **End-to-End Connected Global Switched-Selberg + Pascadi + Off-Diagonal Bilinear Theorem**:
Links `siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg` (`TriprimeSwitchingBounds`),
`pascadiQuarterRoughNetBudget_unsplit54_gt_pos` (`PascadiQuarterRoughBudget`, valid for all
`θ_switch ≥ 54 / 100`), and `abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving`
(`BilinearSpectralCancellation`) on the canonical scale `twinSieveScale C₂ N` at `β = 27 / 100`. -/
theorem twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear
    {C₂ θ_switch ε η : ℝ} (hC₂ : 0 < C₂) (hθ : 54 / 100 ≤ θ_switch - ε)
    (hε : 0 ≤ ε) (hε_hi : ε ≤ 1 / 1000) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (U V : ℕ → Finset ℕ) (α β : ℕ → ℕ → ℝ)
    (E_disc E_switch E_rem : ℕ → ℝ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      2 ≤ (U N).card ∧ 1 ≤ (V N).card ∧
      (∀ u ∈ U N, |α N u| ≤ 1) ∧ (∀ v ∈ V N, |β N v| ≤ 1) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∑ u₁ ∈ U N, ∑ u₂ ∈ (U N).erase u₁,
        α N u₁ * α N u₂ *
          ∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ)) ≤
        (1 - η) * ((U N).card : ℝ) * (((U N).card : ℝ) - 1) * ((V N).card : ℝ) ∧
      |((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, liouvilleSign (p + 2) : ℤ) : ℝ) -
        bilinearCorrelation (U N) (V N) (α N) (β N) (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
          E_rem N ∧
      (Real.sqrt (1 - η * (1 - 1 / ((U N).card : ℝ))) *
          ((U N).card : ℝ) * ((V N).card : ℝ) +
        E_rem N + E_disc N + 2 * E_switch N) ≤
        (5 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hβ : (1 / 4 : ℝ) < 27 / 100 := by norm_num
  have hc₀ : (0 : ℝ) < 4 / 1000 := by norm_num
  have hbudget := pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville hβ hc₀ hC₂ ?_
  refine hfreq.mp (Filter.Eventually.of_forall fun N hN => ?_)
  rcases hN with ⟨hz₀1, hlam1, hU, hV, hα, hβw, hS_lo, hT_selb, hoff, hdecomp, herr⟩
  have hT_card := siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg
    (z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊) (D := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊) (N := N)
    hz₀1 (lam N) hlam1
  have hT_hi := hT_card.trans hT_selb
  have hbil := (abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving
    (U N) (V N) (α N) (β N) 2 hU hV hη0 hη1 hα hβw hoff).1
  have h1 := (abs_le.mp hdecomp).2
  have h2 := le_abs_self (bilinearCorrelation (U N) (V N) (α N) (β N)
    (fun n => (liouvilleSign (n + 2) : ℝ)))
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ≤
      (4 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N + 2 * E_switch N := by
    have hrew : 2 * ((2 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    linarith
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  have _ := hε
  linarith

end TruthMines.TwinPrimeParityBarrier

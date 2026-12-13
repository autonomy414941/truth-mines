import TruthMines.AbcSpectrum.Mangoldt

/-!
# Logarithmic savings on the odd primes

For the odd primes up to `X`, both the cardinality and the sum of
`log X - log p` contribute a full `X / log X` to the budget. The
second estimate comes from partial summation, so there is no need for a
second-order error estimate in the prime number theorem.
-/

open Filter MeasureTheory Real Asymptotics Chebyshev
open scoped Topology

noncomputable section

namespace AbcSpectrum

theorem theta_ratio : Tendsto (fun u => θ u / u) atTop (𝓝 1) := by
  have hs : sqrt =o[atTop] (fun u => u) := by
    refine isLittleO_iff_tendsto' (Eventually.of_forall fun x h => by change x = 0 at h; simp [h]) |>.mpr ?_
    refine tendsto_sqrt_atTop.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp
    field_simp
    exact (sq_sqrt hx.le).symm
  have hp := psi_ratio.sub (isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).tendsto_div_nhds_zero
  rw [sub_zero] at hp
  exact hp.congr (fun _ => by simp [sub_div])

theorem primes_ratio :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x/log x)) atTop (𝓝 1) := by
  have h := theta_ratio.add integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hℓ : 0 < log x := log_pos (by linarith)
  have h₀ : 0 < x := by linarith
  rw [primeCounting_eq_theta_div_log_add_integral hx, add_div]
  congr 1
  field_simp

lemma tendsto_size : Tendsto (fun X => X / log X) atTop atTop := by
  have h : Tendsto (fun X => log X / X) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (log_pos hx) (zero_lt_one.trans hx)
  exact h.inv_tendsto_nhdsGT_zero.congr (fun _ => inv_div _ _)

def primes (X : ℝ) : Finset ℕ := ⌊X⌋₊.primesLE.erase 2

def number (X : ℝ) : ℝ := (primes X).card
def cost (X : ℝ) : ℝ := ∑ p ∈ primes X, log p

private lemma mem_two {X : ℝ} (hX : 2 ≤ X) : 2 ∈ ⌊X⌋₊.primesLE :=
  Nat.mem_primesLE.mpr ⟨Nat.le_floor (by norm_num; assumption),Nat.prime_two⟩

private lemma number_eq {X : ℝ} (hX : 2 ≤ X) :
    number X = Nat.primeCounting ⌊X⌋₊ - (1:ℝ) := by
  unfold number primes
  rw [Finset.card_erase_of_mem (mem_two hX), Nat.cast_sub
    (Finset.card_pos.mpr ⟨2,mem_two hX⟩), Nat.cast_one, Nat.primesLE_card_eq_primeCounting]

private lemma cost_eq {X : ℝ} (hX : 2 ≤ X) : cost X = θ X - log 2 := by
  rw [cost, primes, theta_eq_sum_primesLE, Finset.sum_erase_eq_sub (mem_two hX), Nat.cast_ofNat]

theorem number_ratio :
    Tendsto (fun x => number x / (x/log x)) atTop (𝓝 1) := by
  have h := primes_ratio.sub tendsto_size.inv_tendsto_atTop
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  simp only [number_eq hx, sub_div, one_div, Pi.inv_apply]

theorem cost_ratio : Tendsto (fun x => cost x / x) atTop (𝓝 1) := by
  have h := theta_ratio.sub (tendsto_const_nhds (x := log 2) |>.div_atTop tendsto_id)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  simp only [cost_eq hx, sub_div, id_eq]

private def density (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊ / t

private lemma int_density {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable density volume a b := by
  have hm : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  unfold density
  simp_rw [div_eq_mul_inv]
  refine hm.intervalIntegrable.mul_continuousOn (continuousOn_id.inv₀ ?_)
  rw [Set.uIcc_of_le hb]
  intro x hx
  exact (show 0 < x by linarith [hx.1]).ne'

private lemma integral_lower {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ a : ℝ, 2 ≤ a ∧ ∀ x, a ≤ x → (x-a)*(d/log x) ≤ ∫ t in 2..x, density t := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and
    (primes_ratio.eventually (eventually_gt_nhds hd')))
  have ha₂ := (ha a le_rfl).1
  refine ⟨a,ha₂,fun x hx => ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (int_density (le_refl 2) ha₂) (int_density ha₂ hx)]
  have hp : 0 ≤ ∫ t in 2..a, density t := by
    apply intervalIntegral.integral_nonneg ha₂
    exact fun t ht => div_nonneg (by positivity) (by linarith [ht.1])
  apply le_add_of_nonneg_of_le hp
  suffices (∫ _t in a..x, d/log x) ≤ ∫ t in a..x, density t by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using this
  apply intervalIntegral.integral_mono_on hx intervalIntegrable_const (int_density ha₂ hx)
  intro t ht
  have ht₂ : 2 ≤ t := ha₂.trans ht.1
  have ht₀ : 0 < t := by linarith
  have hℓ : 0 < log t := log_pos (by linarith)
  refine (div_le_div_of_nonneg_left hd.le hℓ (log_le_log ht₀ ht.2)).trans ?_
  have h := (lt_div_iff₀ (div_pos ht₀ hℓ)).mp (ha t ht.1).2
  rw [density, le_div_iff₀ ht₀, div_mul_eq_mul_div, mul_div_assoc]
  exact h.le

/-- Total logarithmic saving measured against charging `log X` for every prime. -/
theorem saving {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ X in atTop, d * (X/log X) ≤ number X * log X - cost X := by
  obtain ⟨c, hdc, hc⟩ := exists_between hd'
  obtain ⟨a, ha, h⟩ := integral_lower (hd.trans hdc) hc
  have hL : Tendsto (fun X : ℝ => (a*c + log X^2) / X) atTop (𝓝 0) := by
    simp_rw [add_div]
    simpa using ((tendsto_const_nhds (x := a*c)).div_atTop
      (tendsto_id (α := ℝ))).add (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop a, hL.eventually (eventually_lt_nhds
      (sub_pos.mpr hdc))] with X hX he
  have hX₂ := ha.trans hX
  have hx : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  rw [number_eq hX₂, cost_eq hX₂, theta_eq_primeCounting_mul_log_sub_integral hX₂]
  change d * (X/log X) ≤ _ - (_ - (∫ t in 2..X, density t) - log 2)
  have hB : d * (X/log X) + log X ≤ (X-a)*(c/log X) := by
    have := (div_lt_iff₀ hx).mp he
    field_simp
    linarith
  linarith [(h X hX), log_pos (show (1:ℝ) < 2 by norm_num)]

end AbcSpectrum

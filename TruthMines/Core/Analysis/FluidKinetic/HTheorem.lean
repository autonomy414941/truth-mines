module

public import TruthMines.Core.Analysis.FluidKinetic.CollisionOperator

/-!
# Boltzmann's H-theorem

The entropy dissipation of a velocity density `f` is

`D(f) = ¼ ∫∫∫ B (f(v') f(w') - f(v) f(w)) (log (f(v') f(w')) - log (f(v) f(w))) dω dw dv ∈ [0, ∞]`.

* `h_theorem`: `∫ Q(f) log f = -D(f)` with `D(f)` finite, so `∫ Q(f) log f ≤ 0`. This holds in every
  dimension, for kernels of at most linear growth and admissible densities: positive, with three
  moments, and with a logarithm of at most quadratic growth. Every measurable density between two
  centred Gaussians is admissible (`isAdmissible_of_gaussian_bounds`).
* `entropyDissipation_eq_zero_iff`: suppose that `dim E ≥ 2` and that the kernel is positive away from
  grazing collisions. For an integrable nonnegative density `f` of positive mass, `D(f)` vanishes if and
  only if `f` is the Maxwellian with its own mass, mean velocity and temperature.
* `equilibrium_tfae`: under all of these hypotheses together, `∫ Q(f) log f = 0`, `Q(f) = 0` almost
  everywhere, and `f` Maxwellian are equivalent.

The two extra hypotheses in the equality case cannot be dropped. In dimension one a collision only
exchanges the velocities, so `Q(f) = 0` and `D(f) = 0` for every `f`, and the same holds in every
dimension for the kernel `B = 0`.

## References

* L. Boltzmann, *Weitere Studien über das Wärmegleichgewicht unter Gasmolekülen* (1872).
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Section II.7.
* C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Section 3.2.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, Section 1.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic

/-! ### The entropy gap -/

/-- The function `(a - b) (log a - log b)` on nonnegative numbers, with value `∞` when exactly one of
the two is zero. -/
def entropyGap (a b : ℝ) : ℝ≥0∞ :=
  if a = b then 0
  else if 0 < a ∧ 0 < b then ENNReal.ofReal ((a - b) * (Real.log a - Real.log b)) else ∞

theorem mul_log_sub_log_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < (a - b) * (Real.log a - Real.log b) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (Real.log_lt_log ha h))
  · exact mul_pos (sub_pos.2 h) (sub_pos.2 (Real.log_lt_log hb h))

theorem mul_log_sub_log_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases eq_or_ne a b with rfl | h
  · simp
  · exact (mul_log_sub_log_pos ha hb h).le

theorem entropyGap_eq_zero_iff {a b : ℝ} : entropyGap a b = 0 ↔ a = b := by
  unfold entropyGap
  split_ifs with h h'
  · simp [h]
  · simp only [ENNReal.ofReal_eq_zero, not_le.2 (mul_log_sub_log_pos h'.1 h'.2 h), h]
  · simp [h]

theorem entropyGap_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    entropyGap a b = ENNReal.ofReal ((a - b) * (Real.log a - Real.log b)) := by
  unfold entropyGap
  split_ifs with h h'
  · simp [h]
  · rfl
  · exact absurd ⟨ha, hb⟩ h'

theorem measurable_entropyGap : Measurable fun p : ℝ × ℝ => entropyGap p.1 p.2 := by
  unfold entropyGap
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    (Measurable.ite ?_ (by fun_prop) measurable_const)
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Grazing collisions, with relative velocity orthogonal to the apse direction, are negligible. -/
theorem ae_inner_apse_ne_zero :
    ∀ᵐ x ∂collisionMeasure E, ⟪x.1.1 - x.1.2, (x.2 : E)⟫ ≠ 0 := by
  have hmeas : MeasurableSet {q : sphere (0 : E) 1 × (E × E) | ⟪q.2.1 - q.2.2, (q.1 : E)⟫ = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have : (volume : Measure (E × E)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E).prod (volume : Measure E)).IsAddHaarMeasure
  have hzero : ∀ ω : sphere (0 : E) 1,
      (volume : Measure (E × E)) {p | ⟪p.1 - p.2, (ω : E)⟫ = 0} = 0 := by
    intro ω
    let L : E × E →ₗ[ℝ] ℝ :=
      (innerₛₗ ℝ (ω : E)) ∘ₗ (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
    have hL : ∀ p : E × E, L p = ⟪p.1 - p.2, (ω : E)⟫ := fun p => by
      rw [real_inner_comm]
      rfl
    have hker : {p : E × E | ⟪p.1 - p.2, (ω : E)⟫ = 0} = (LinearMap.ker L : Set (E × E)) := by
      ext p
      simp [← hL p]
    rw [hker]
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have h1 : L ((ω : E), 0) = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
    rw [hL] at h1
    simp at h1
  have hnull : ((volume : Measure E).toSphere.prod (volume : Measure (E × E)))
      {q : sphere (0 : E) 1 × (E × E) | ⟪q.2.1 - q.2.2, (q.1 : E)⟫ = 0} = 0 :=
    (Measure.measure_prod_null hmeas).2 (ae_of_all _ hzero)
  have hswap : MeasurePreserving Prod.swap (collisionMeasure E)
      ((volume : Measure E).toSphere.prod (volume : Measure (E × E))) :=
    Measure.measurePreserving_swap
  have hae : ∀ᵐ q ∂(volume : Measure E).toSphere.prod (volume : Measure (E × E)),
      ⟪q.2.1 - q.2.2, (q.1 : E)⟫ ≠ 0 := by
    rw [ae_iff]
    simpa using hnull
  exact hswap.quasiMeasurePreserving.ae hae

/-! ### Admissible densities -/

/-- The densities for which the entropy production is absolutely convergent: positive, with three
moments, and with a logarithm of at most quadratic growth. -/
structure IsAdmissible (f : E → ℝ) : Prop where
  /-- The density is positive. -/
  pos : ∀ᵐ v, 0 < f v
  /-- The density has three moments. -/
  moment : Integrable fun v => (1 + ‖v‖) ^ 3 * f v
  /-- The logarithm of the density grows at most quadratically. -/
  log_growth : ∃ A : ℝ, ∀ᵐ v, |Real.log (f v)| ≤ A * (1 + ‖v‖) ^ 2

theorem IsAdmissible.integrable {f : E → ℝ}
    (hf : IsAdmissible f) : Integrable f := by
  refine hf.moment.norm.mono' (aestronglyMeasurable_of_moment hf.moment) (ae_of_all _ fun v => ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖v‖) ^ 3)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg v]))

theorem IsAdmissible.mass_pos {f : E → ℝ}
    (hf : IsAdmissible f) : 0 < mass f := by
  rw [mass, integral_pos_iff_support_of_nonneg_ae (hf.pos.mono fun v hv => hv.le) hf.integrable]
  have h : Function.support f =ᵐ[volume] (univ : Set E) := by
    filter_upwards [hf.pos] with v hv
    exact propext ⟨fun _ => trivial, fun _ => hv.ne'⟩
  rw [measure_congr h]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- Every measurable density between two centred Gaussians is admissible. -/
theorem isAdmissible_of_gaussian_bounds {f : E → ℝ} (hf : AEStronglyMeasurable f volume)
    {c₁ β₁ c₂ β₂ : ℝ} (hc₁ : 0 < c₁) (hβ₂ : 0 < β₂)
    (h₁ : ∀ᵐ v, c₁ * Real.exp (-β₁ * ‖v‖ ^ 2) ≤ f v)
    (h₂ : ∀ᵐ v, f v ≤ c₂ * Real.exp (-β₂ * ‖v‖ ^ 2)) : IsAdmissible f := by
  have hpos : ∀ᵐ v, 0 < f v := h₁.mono fun v hv => (by positivity : (0 : ℝ) < _).trans_le hv
  refine ⟨hpos, ?_, |Real.log c₁| + |β₁| + |Real.log c₂|, ?_⟩
  · have hdom := (integrable_one_add_norm_pow_mul_exp hβ₂ (0 : E) 3).const_mul c₂
    refine hdom.mono' ((by fun_prop : Measurable fun v : E =>
      (1 + ‖v‖) ^ 3).aestronglyMeasurable.mul hf) ?_
    filter_upwards [hpos, h₂] with v hv hv₂
    rw [Real.norm_of_nonneg (by positivity), sub_zero, mul_left_comm]
    gcongr
  · filter_upwards [hpos, h₁, h₂] with v hv hv₁ hv₂
    have hc₂ : 0 < c₂ := by
      by_contra hc
      exact absurd (hv.trans_le hv₂) (not_lt.2
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Real.exp_nonneg _)))
    have hl := Real.log_le_log (by positivity) hv₁
    have hu := Real.log_le_log hv hv₂
    rw [Real.log_mul hc₁.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
    rw [Real.log_mul hc₂.ne' (Real.exp_ne_zero _), Real.log_exp] at hu
    have hn := norm_nonneg v
    have hsq : ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by gcongr; linarith
    have hone : 1 ≤ (1 + ‖v‖) ^ 2 := one_le_pow₀ (by linarith)
    have a1 := mul_le_mul_of_nonneg_left hone (abs_nonneg (Real.log c₁))
    have a2 := mul_le_mul_of_nonneg_left hone (abs_nonneg (Real.log c₂))
    have a3 := mul_le_mul_of_nonneg_left hsq (abs_nonneg β₁)
    have a4 := mul_le_mul_of_nonneg_right (le_abs_self β₁) (sq_nonneg ‖v‖)
    have a5 : 0 ≤ β₂ * ‖v‖ ^ 2 := by positivity
    have a6 : 0 ≤ |Real.log c₂| * (1 + ‖v‖) ^ 2 := by positivity
    have a7 : 0 ≤ |Real.log c₁| * (1 + ‖v‖) ^ 2 := by positivity
    have a8 : 0 ≤ |β₁| * (1 + ‖v‖) ^ 2 := by positivity
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c₁)]
    · linarith [le_abs_self (Real.log c₂)]

namespace CollisionKernel

variable (K : CollisionKernel) {f : E → ℝ}

theorem ae_weight_pos (hK : K.IsPositive) : ∀ᵐ x ∂collisionMeasure E, 0 < K.weight x := by
  filter_upwards [ae_inner_apse_ne_zero (E := E)] with x hx
  exact hK _ _ (abs_pos.2 hx) (abs_inner_apse_le x)

/-- **The entropy dissipation functional** of the Boltzmann collision operator. -/
def entropyDissipation (f : E → ℝ) : ℝ≥0∞ :=
  4⁻¹ * ∫⁻ x, ENNReal.ofReal (K.weight x) *
    entropyGap (f (scatter x).1.1 * f (scatter x).1.2) (f x.1.1 * f x.1.2) ∂collisionMeasure E

/-- **Equality case of the H-theorem.** In dimension at least two and for a kernel that is positive
away from grazing collisions, the entropy dissipation of an integrable nonnegative density of positive
mass vanishes if and only if the density is a Maxwellian. -/
theorem entropyDissipation_eq_zero_iff (hd : 2 ≤ finrank ℝ E) (hK : K.IsPositive)
    (hf : Integrable f) (h0 : 0 ≤ᵐ[volume] f) (hpos : 0 < mass f) :
    K.entropyDissipation f = 0 ↔ f =ᵐ[volume] localMaxwellian f := by
  rw [← ae_detailedBalance_iff hd hf h0 hpos, entropyDissipation]
  have hin : AEMeasurable (fun x : Collision E => f x.1.1 * f x.1.2) (collisionMeasure E) :=
    (hf.aestronglyMeasurable.comp_fst.comp_fst.mul
      hf.aestronglyMeasurable.comp_snd.comp_fst).aemeasurable
  have hout : AEMeasurable (fun x : Collision E => f (scatter x).1.1 * f (scatter x).1.2)
      (collisionMeasure E) :=
    hin.comp_quasiMeasurePreserving measurePreserving_scatter.quasiMeasurePreserving
  have hmeas : AEMeasurable (fun x : Collision E => ENNReal.ofReal (K.weight x) *
      entropyGap (f (scatter x).1.1 * f (scatter x).1.2) (f x.1.1 * f x.1.2))
      (collisionMeasure E) :=
    K.measurable_weight.ennreal_ofReal.aemeasurable.mul
      (measurable_entropyGap.comp_aemeasurable (hout.prodMk hin))
  rw [mul_eq_zero, or_iff_right (by simp), lintegral_eq_zero_iff' hmeas]
  constructor
  · intro h
    filter_upwards [h, K.ae_weight_pos hK] with x hx hw
    rw [Pi.zero_apply, mul_eq_zero, or_iff_right (by simpa using hw)] at hx
    exact entropyGap_eq_zero_iff.1 hx
  · intro h
    filter_upwards [h] with x hx
    rw [Pi.zero_apply, entropyGap_eq_zero_iff.2 hx, mul_zero]

/-! ### The H-theorem -/

/-- **Boltzmann's H-theorem.** For a kernel of at most linear growth and an admissible density, the
entropy dissipation is finite and `∫ Q(f) log f = -D(f)`. -/
theorem h_theorem {C : ℝ} (hK : K.HasLinearGrowth C) (hf : IsAdmissible f) :
    Integrable (fun v => K.collisionOperator f v * Real.log (f v)) ∧
      K.entropyDissipation f ≠ ∞ ∧
      ∫ v, K.collisionOperator f v * Real.log (f v) = -(K.entropyDissipation f).toReal := by
  obtain ⟨A, hA⟩ := hf.log_growth
  have hfm := aestronglyMeasurable_of_moment hf.moment
  have hint := K.integrable_netFlux_mul hK hf.moment (φ := fun v => Real.log (f v))
    (Real.measurable_log.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable hA
  obtain ⟨hq, hquarter⟩ := K.integral_collisionOperator_mul_eq_quarter
    (φ := fun v => Real.log (f v)) hint
  set P : Collision E → ℝ := fun x => K.weight x *
    ((f (scatter x).1.1 * f (scatter x).1.2 - f x.1.1 * f x.1.2) *
      (Real.log (f (scatter x).1.1 * f (scatter x).1.2) - Real.log (f x.1.1 * f x.1.2))) with hP
  have hpos : ∀ᵐ x ∂collisionMeasure E, 0 < f x.1.1 * f x.1.2 ∧
      0 < f (scatter x).1.1 * f (scatter x).1.2 := by
    filter_upwards [ae_collision_of_ae hf.pos, ae_scatter_of_ae hf.pos] with x h1 h2
    exact ⟨mul_pos h1.1 h1.2, mul_pos h2.1 h2.2⟩
  have hPeq : (fun x => K.netFlux f x * (Real.log (f x.1.1) + Real.log (f x.1.2) -
      Real.log (f (scatter x).1.1) - Real.log (f (scatter x).1.2))) =ᵐ[collisionMeasure E]
        fun x => -P x := by
    filter_upwards [ae_collision_of_ae hf.pos, ae_scatter_of_ae hf.pos] with x h1 h2
    rw [hP, netFlux, flux_scatter, flux]
    simp only
    rw [Real.log_mul h1.1.ne' h1.2.ne', Real.log_mul h2.1.ne' h2.2.ne']
    ring
  have hPint : Integrable P (collisionMeasure E) := by
    simpa using (hq.congr hPeq).neg
  have hP0 : 0 ≤ᵐ[collisionMeasure E] P := by
    filter_upwards [hpos] with x hx
    exact mul_nonneg (K.weight_nonneg x) (mul_log_sub_log_nonneg hx.2 hx.1)
  have hD : K.entropyDissipation f = 4⁻¹ * ∫⁻ x, ENNReal.ofReal (P x) ∂collisionMeasure E := by
    rw [entropyDissipation]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    rw [entropyGap_of_pos hx.2 hx.1, ← ENNReal.ofReal_mul (K.weight_nonneg x)]
  refine ⟨(K.integral_collisionOperator_mul hint).1, ?_, ?_⟩
  · rw [hD]
    exact ENNReal.mul_ne_top (by simp) hPint.lintegral_lt_top.ne
  · rw [hquarter, integral_congr_ae hPeq, integral_neg, hD, ENNReal.toReal_mul,
      integral_eq_lintegral_of_nonneg_ae hP0 hPint.aestronglyMeasurable]
    norm_num

/-- The collision operator does not increase Boltzmann's functional. -/
theorem integral_collisionOperator_mul_log_nonpos {C : ℝ} (hK : K.HasLinearGrowth C)
    (hf : IsAdmissible f) : ∫ v, K.collisionOperator f v * Real.log (f v) ≤ 0 := by
  rw [(K.h_theorem hK hf).2.2]
  exact neg_nonpos.2 ENNReal.toReal_nonneg

/-- Almost everywhere equal densities have almost everywhere equal collision operators. -/
theorem collisionOperator_congr {g : E → ℝ} (h : f =ᵐ[volume] g) :
    K.collisionOperator f =ᵐ[volume] K.collisionOperator g := by
  have hnet : ∀ᵐ x ∂collisionMeasure E, K.netFlux f x = K.netFlux g x := by
    filter_upwards [ae_collision_of_ae h, ae_scatter_of_ae h] with x h1 h2
    rw [netFlux, netFlux, flux_scatter, flux_scatter, flux, flux, h1.1, h1.2, h2.1, h2.2]
  have hassoc := (measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E)
    (volume : Measure E).toSphere).symm
  have h' := Measure.ae_ae_of_ae_prod (hassoc.quasiMeasurePreserving.ae hnet)
  filter_upwards [h'] with v hv
  exact integral_congr_ae hv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Gain and loss balance in every collision between particles of a Maxwellian gas. -/
theorem netFlux_maxwellian (ρ : ℝ) (u : E) (T : ℝ) (x : Collision E) :
    K.netFlux (maxwellian ρ u T) x = 0 := by
  rw [netFlux, flux_scatter, flux, ← mul_sub]
  have := maxwellian_collide ρ u T (norm_apse x) x.1
  change K.weight x * (maxwellian ρ u T (collide (x.2 : E) x.1).1 *
    maxwellian ρ u T (collide (x.2 : E) x.1).2 - _) = 0
  rw [this, sub_self, mul_zero]

/-- The collision operator vanishes on Maxwellians. -/
theorem collisionOperator_maxwellian (ρ : ℝ) (u : E) (T : ℝ) (v : E) :
    K.collisionOperator (maxwellian ρ u T) v = 0 := by
  simp [collisionOperator, K.netFlux_maxwellian]

/-- **Equilibria of the Boltzmann equation.** For an admissible density in dimension at least two and
a positive kernel of at most linear growth, the following are equivalent: the entropy production
vanishes, the collision operator vanishes, the density is a Maxwellian. -/
theorem equilibrium_tfae (hd : 2 ≤ finrank ℝ E) (hpos : K.IsPositive) {C : ℝ}
    (hK : K.HasLinearGrowth C) (hf : IsAdmissible f) :
    List.TFAE [∫ v, K.collisionOperator f v * Real.log (f v) = 0,
      K.collisionOperator f =ᵐ[volume] 0,
      f =ᵐ[volume] localMaxwellian f] := by
  tfae_have 1 → 3 := by
    intro h
    rw [(K.h_theorem hK hf).2.2, neg_eq_zero,
      ENNReal.toReal_eq_zero_iff, or_iff_left (K.h_theorem hK hf).2.1] at h
    exact (K.entropyDissipation_eq_zero_iff hd hpos hf.integrable
      (hf.pos.mono fun v hv => hv.le) hf.mass_pos).1 h
  tfae_have 3 → 2 := by
    intro h
    filter_upwards [K.collisionOperator_congr h] with v hv
    rw [hv]
    exact K.collisionOperator_maxwellian _ _ _ v
  tfae_have 2 → 1 := by
    intro h
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with v hv
    rw [hv]
    simp
  tfae_finish

end CollisionKernel

end TruthMines.Core.Analysis.FluidKinetic

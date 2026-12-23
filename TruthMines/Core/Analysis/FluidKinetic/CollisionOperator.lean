module

public import Mathlib.MeasureTheory.Function.L2Space
public import TruthMines.Core.Analysis.FluidKinetic.HydrodynamicFields

/-!
# The Boltzmann collision operator

For a collision kernel `B` depending on the relative speed `‖v - w‖` and on the size
`|⟨v - w, ω⟩|` of its normal component, the Boltzmann collision operator is

`Q(f)(v) = ∫∫ B (f(v') f(w') - f(v) f(w)) dω dw`,

an integral over the velocity `w` of the collision partner and over the apse direction `ω` in the
unit sphere with its surface measure. Hard spheres have `B = |⟨v - w, ω⟩|`. The directions `ω` and `-ω`
describe the same collision, so this is twice the integral over a hemisphere used in some texts.

The two symmetries of a collision, exchange of the particles and reversal, give the weak form

`∫ Q(f) φ = ¼ ∫∫∫ B (f(v') f(w') - f(v) f(w)) (φ(v) + φ(w) - φ(v') - φ(w'))`

and with it the conservation of mass, momentum and energy.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Sections II.4–II.6.
* C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Section 3.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace

namespace TruthMines.Core.Analysis.FluidKinetic

/-- A collision kernel, as a function of the relative speed `s` and of the size `c ≤ s` of the
component of the relative velocity along the apse direction. -/
structure CollisionKernel where
  /-- The collision rate. -/
  rate : ℝ → ℝ → ℝ
  rate_nonneg : ∀ s c, 0 ≤ c → c ≤ s → 0 ≤ rate s c
  measurable_rate : Measurable (Function.uncurry rate)

namespace CollisionKernel

/-- The hard-sphere kernel `|⟨v - w, ω⟩|`. -/
def hardSphere : CollisionKernel where
  rate _ c := c
  rate_nonneg _ _ h _ := h
  measurable_rate := measurable_snd

/-- Every collision that is not grazing has a positive rate. -/
def IsPositive (K : CollisionKernel) : Prop := ∀ s c, 0 < c → c ≤ s → 0 < K.rate s c

/-- The rate grows at most linearly in the relative speed. This covers hard spheres, and hard
potentials and Maxwell molecules with a bounded angular cutoff. -/
def HasLinearGrowth (K : CollisionKernel) (C : ℝ) : Prop :=
  ∀ s c, 0 ≤ c → c ≤ s → K.rate s c ≤ C * (1 + s)

theorem isPositive_hardSphere : hardSphere.IsPositive := fun _ _ h _ => h

theorem hasLinearGrowth_hardSphere : hardSphere.HasLinearGrowth 1 := fun s c _ h => by
  change c ≤ 1 * (1 + s)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : CollisionKernel)

/-- The rate of a collision. -/
def weight (x : Collision E) : ℝ :=
  K.rate ‖x.1.1 - x.1.2‖ |⟪x.1.1 - x.1.2, (x.2 : E)⟫|

theorem weight_nonneg (x : Collision E) : 0 ≤ K.weight x :=
  K.rate_nonneg _ _ (abs_nonneg _) (abs_inner_apse_le x)

@[simp] theorem weight_scatter (x : Collision E) : K.weight (scatter x) = K.weight x := by
  unfold weight scatter
  rw [norm_collide_sub (norm_apse x), inner_collide_sub (norm_apse x), abs_neg]

@[simp] theorem weight_exchange (x : Collision E) : K.weight (exchange x) = K.weight x := by
  unfold weight exchange
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev, ← neg_sub x.1.1 x.1.2, inner_neg_left, abs_neg]

/-- The rate at which particles with the incoming velocities of `x` meet. -/
def flux (f : E → ℝ) (x : Collision E) : ℝ := K.weight x * (f x.1.1 * f x.1.2)

theorem flux_exchange (f : E → ℝ) (x : Collision E) : K.flux f (exchange x) = K.flux f x := by
  rw [flux, weight_exchange, flux, exchange, Prod.fst_swap, Prod.snd_swap, mul_comm (f x.1.2)]

theorem flux_scatter (f : E → ℝ) (x : Collision E) :
    K.flux f (scatter x) = K.weight x * (f (scatter x).1.1 * f (scatter x).1.2) := by
  rw [flux, weight_scatter]

/-- The gain minus the loss of a collision. -/
def netFlux (f : E → ℝ) (x : Collision E) : ℝ := K.flux f (scatter x) - K.flux f x

theorem netFlux_scatter (f : E → ℝ) (x : Collision E) :
    K.netFlux f (scatter x) = -K.netFlux f x := by
  rw [netFlux, netFlux, scatter_scatter, neg_sub]

theorem netFlux_exchange (f : E → ℝ) (x : Collision E) :
    K.netFlux f (exchange x) = K.netFlux f x := by
  rw [netFlux, netFlux, scatter_exchange, flux_exchange, flux_exchange]

/-- The net flux written out. -/
theorem netFlux_eq (f : E → ℝ) (v w : E) (ω : sphere (0 : E) 1) :
    K.netFlux f ((v, w), ω) = K.rate ‖v - w‖ |⟪v - w, (ω : E)⟫| *
      (f (v - ⟪v - w, (ω : E)⟫ • (ω : E)) * f (w + ⟪v - w, (ω : E)⟫ • (ω : E)) - f v * f w) := by
  rw [netFlux, flux_scatter, flux, ← mul_sub]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_weight : Measurable (K.weight : Collision E → ℝ) := by
  have h : Measurable fun x : Collision E =>
      (‖x.1.1 - x.1.2‖, |⟪x.1.1 - x.1.2, (x.2 : E)⟫|) := by fun_prop
  exact K.measurable_rate.comp h

/-- **The Boltzmann collision operator** `Q(f)(v)`: gain minus loss, integrated over the velocity of
the collision partner and the apse direction. -/
def collisionOperator (f : E → ℝ) (v : E) : ℝ :=
  ∫ y : E × sphere (0 : E) 1, K.netFlux f ((v, y.1), y.2)
    ∂(volume : Measure E).prod (volume : Measure E).toSphere

/-- The collision operator written out. -/
theorem collisionOperator_eq (f : E → ℝ) (v : E) :
    K.collisionOperator f v =
      ∫ y : E × sphere (0 : E) 1, K.rate ‖v - y.1‖ |⟪v - y.1, (y.2 : E)⟫| *
        (f (v - ⟪v - y.1, (y.2 : E)⟫ • (y.2 : E)) * f (y.1 + ⟪v - y.1, (y.2 : E)⟫ • (y.2 : E)) -
          f v * f y.1) ∂(volume : Measure E).prod (volume : Measure E).toSphere := by
  simp_rw [collisionOperator, netFlux_eq]

/-! ### Weak form -/

variable {f φ : E → ℝ}

/-- Testing the collision operator integrates the net flux over all collisions. -/
theorem integral_collisionOperator_mul
    (h : Integrable (fun x => K.netFlux f x * φ x.1.1) (collisionMeasure E)) :
    Integrable (fun v => K.collisionOperator f v * φ v) ∧
      ∫ v, K.collisionOperator f v * φ v =
        ∫ x, K.netFlux f x * φ x.1.1 ∂collisionMeasure E := by
  have hassoc := (measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E)
    (volume : Measure E).toSphere).symm
  have hcm : collisionMeasure E =
      ((volume : Measure E).prod volume).prod (volume : Measure E).toSphere := rfl
  rw [hcm] at h ⊢
  have h' := (hassoc.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  have hinner : ∀ v : E, ∫ y : E × sphere (0 : E) 1,
      ((fun x : Collision E => K.netFlux f x * φ x.1.1) ∘ MeasurableEquiv.prodAssoc.symm) (v, y)
        ∂(volume : Measure E).prod (volume : Measure E).toSphere =
      K.collisionOperator f v * φ v := fun v =>
    integral_mul_const (φ v) fun y : E × sphere (0 : E) 1 => K.netFlux f ((v, y.1), y.2)
  constructor
  · exact h'.integral_prod_left.congr (ae_of_all _ hinner)
  · rw [← hassoc.integral_comp' fun x : Collision E => K.netFlux f x * φ x.1.1]
    exact ((integral_prod _ h').trans (integral_congr_ae (ae_of_all _ hinner))).symm

/-- **The weak form of the collision operator**, symmetrized over exchange and reversal. -/
theorem integral_collisionOperator_mul_eq_quarter
    (h : Integrable (fun x => K.netFlux f x * φ x.1.1) (collisionMeasure E)) :
    Integrable (fun x => K.netFlux f x *
      (φ x.1.1 + φ x.1.2 - φ (scatter x).1.1 - φ (scatter x).1.2)) (collisionMeasure E) ∧
    ∫ v, K.collisionOperator f v * φ v =
      1 / 4 * ∫ x, K.netFlux f x *
        (φ x.1.1 + φ x.1.2 - φ (scatter x).1.1 - φ (scatter x).1.2) ∂collisionMeasure E := by
  have hS : MeasurePreserving (scatterEquiv (E := E)) (collisionMeasure E) (collisionMeasure E) :=
    measurePreserving_scatter
  have hX : MeasurePreserving (exchangeEquiv (E := E)) (collisionMeasure E) (collisionMeasure E) :=
    measurePreserving_exchange
  have h2 : Integrable (fun x => K.netFlux f x * φ x.1.2) (collisionMeasure E) := by
    refine ((hX.integrable_comp_emb exchangeEquiv.measurableEmbedding).2 h).congr
      (ae_of_all _ fun x => ?_)
    exact congrArg (· * φ x.1.2) (K.netFlux_exchange f x)
  have i2 : ∫ x, K.netFlux f x * φ x.1.2 ∂collisionMeasure E =
      ∫ x, K.netFlux f x * φ x.1.1 ∂collisionMeasure E := by
    rw [← hX.integral_comp' (fun x => K.netFlux f x * φ x.1.1)]
    exact integral_congr_ae (ae_of_all _ fun x =>
      (congrArg (· * φ x.1.2) (K.netFlux_exchange f x)).symm)
  have hrev : ∀ ψ : Collision E → ℝ,
      Integrable (fun x => K.netFlux f x * ψ x) (collisionMeasure E) →
        Integrable (fun x => K.netFlux f x * ψ (scatter x)) (collisionMeasure E) ∧
          ∫ x, K.netFlux f x * ψ (scatter x) ∂collisionMeasure E =
            -∫ x, K.netFlux f x * ψ x ∂collisionMeasure E := by
    intro ψ hψ
    have e : ∀ x, K.netFlux f x * ψ (scatter x) =
        -((fun x => K.netFlux f x * ψ x) (scatterEquiv x)) := fun x => by
      change _ = -(K.netFlux f (scatter x) * ψ (scatter x))
      rw [netFlux_scatter]
      ring
    simp_rw [e]
    refine ⟨((hS.integrable_comp_emb scatterEquiv.measurableEmbedding).2 hψ).neg, ?_⟩
    rw [integral_neg, hS.integral_comp' (fun x => K.netFlux f x * ψ x)]
  obtain ⟨h3, i3⟩ := hrev (fun x => φ x.1.1) h
  obtain ⟨h4, i4⟩ := hrev (fun x => φ x.1.2) h2
  have e : ∀ x : Collision E, K.netFlux f x *
      (φ x.1.1 + φ x.1.2 - φ (scatter x).1.1 - φ (scatter x).1.2) =
        K.netFlux f x * φ x.1.1 + K.netFlux f x * φ x.1.2 -
          K.netFlux f x * φ (scatter x).1.1 - K.netFlux f x * φ (scatter x).1.2 := fun x => by
    ring
  simp_rw [e]
  have h12 : Integrable (fun x => K.netFlux f x * φ x.1.1 + K.netFlux f x * φ x.1.2)
      (collisionMeasure E) := h.add h2
  have h123 : Integrable (fun x => K.netFlux f x * φ x.1.1 + K.netFlux f x * φ x.1.2 -
      K.netFlux f x * φ (scatter x).1.1) (collisionMeasure E) := h12.sub h3
  refine ⟨h123.sub h4, ?_⟩
  rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h h2, i4, i3, i2,
    (K.integral_collisionOperator_mul h).2]
  ring

/-- Collision invariants are conserved by the collision operator. -/
theorem integral_collisionOperator_mul_eq_zero (hφ : IsCollisionInvariant φ)
    (h : Integrable (fun x => K.netFlux f x * φ x.1.1) (collisionMeasure E)) :
    ∫ v, K.collisionOperator f v * φ v = 0 := by
  rw [(K.integral_collisionOperator_mul_eq_quarter h).2]
  have e : ∀ x : Collision E,
      φ x.1.1 + φ x.1.2 - φ (scatter x).1.1 - φ (scatter x).1.2 = 0 := fun x => by
    have := hφ (x.2 : E) (norm_apse x) x.1
    change φ x.1.1 + φ x.1.2 - φ (collide (x.2 : E) x.1).1 - φ (collide (x.2 : E) x.1).2 = 0
    linarith
  simp [e]

/-! ### Integrability from moments -/

/-- For a kernel of at most linear growth, three moments of `f` make the flux integrable against
functions of quadratic growth in the velocities. -/
theorem integrable_flux_mul {C : ℝ} (hK : K.HasLinearGrowth C)
    (hf : Integrable fun v => (1 + ‖v‖) ^ 3 * f v) {ψ : Collision E → ℝ}
    (hψ : AEStronglyMeasurable ψ (collisionMeasure E)) {A : ℝ}
    (hb : ∀ᵐ x ∂collisionMeasure E, |ψ x| ≤ A * ((1 + ‖x.1.1‖) * (1 + ‖x.1.2‖)) ^ 2) :
    Integrable (fun x => K.flux f x * ψ x) (collisionMeasure E) := by
  have hfm := aestronglyMeasurable_of_moment hf
  have hC : 0 ≤ C := by
    have := (K.rate_nonneg 0 0 le_rfl le_rfl).trans (hK 0 0 le_rfl le_rfl)
    linarith
  have hdom : Integrable (fun x : Collision E => C * A *
      (‖(1 + ‖x.1.1‖) ^ 3 * f x.1.1‖ * ‖(1 + ‖x.1.2‖) ^ 3 * f x.1.2‖)) (collisionMeasure E) :=
    ((hf.norm.mul_prod hf.norm).comp_fst (volume : Measure E).toSphere).const_mul (C * A)
  have hmeas : AEStronglyMeasurable (fun x => K.flux f x * ψ x) (collisionMeasure E) :=
    (K.measurable_weight.aestronglyMeasurable.mul
      (hfm.comp_fst.comp_fst.mul hfm.comp_snd.comp_fst)).mul hψ
  refine hdom.mono' hmeas ?_
  filter_upwards [hb] with x hx
  set a := ‖x.1.1‖ with ha
  set b := ‖x.1.2‖ with hb'
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hw : K.weight x ≤ C * ((1 + a) * (1 + b)) := by
    refine (hK _ _ (abs_nonneg _) (abs_inner_apse_le x)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC
    have := norm_sub_le x.1.1 x.1.2
    nlinarith [mul_nonneg ha0 hb0]
  have hstep : K.weight x * |ψ x| ≤
      C * ((1 + a) * (1 + b)) * (A * ((1 + a) * (1 + b)) ^ 2) :=
    mul_le_mul hw hx (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, flux, abs_mul, abs_mul, abs_mul, abs_of_nonneg (K.weight_nonneg x),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 + a) ^ 3), abs_of_nonneg (by positivity : 0 ≤ (1 + b) ^ 3)]
  calc K.weight x * (|f x.1.1| * |f x.1.2|) * |ψ x|
      = K.weight x * |ψ x| * (|f x.1.1| * |f x.1.2|) := by ring
    _ ≤ C * ((1 + a) * (1 + b)) * (A * ((1 + a) * (1 + b)) ^ 2) * (|f x.1.1| * |f x.1.2|) := by
        gcongr
    _ = _ := by ring

/-- The net flux is integrable against test functions of quadratic growth. -/
theorem integrable_netFlux_mul {C : ℝ} (hK : K.HasLinearGrowth C)
    (hf : Integrable fun v => (1 + ‖v‖) ^ 3 * f v) (hφ : AEStronglyMeasurable φ volume) {A : ℝ}
    (hb : ∀ᵐ v, |φ v| ≤ A * (1 + ‖v‖) ^ 2) :
    Integrable (fun x => K.netFlux f x * φ x.1.1) (collisionMeasure E) := by
  have hS : MeasurePreserving (scatterEquiv (E := E)) (collisionMeasure E) (collisionMeasure E) :=
    measurePreserving_scatter
  have hb' : ∀ᵐ v, |φ v| ≤ |A| * (1 + ‖v‖) ^ 2 := hb.mono fun v hv =>
    hv.trans (by gcongr; exact le_abs_self A)
  have hφ1 : AEStronglyMeasurable (fun x : Collision E => φ x.1.1) (collisionMeasure E) :=
    hφ.comp_fst.comp_fst
  have hloss : Integrable (fun x => K.flux f x * φ x.1.1) (collisionMeasure E) := by
    refine K.integrable_flux_mul hK hf hφ1 (A := |A|) ?_
    filter_upwards [ae_collision_of_ae hb'] with x hx
    refine hx.1.trans ?_
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x.1.2])
  have hgain : Integrable (fun x => K.flux f x * φ (scatter x).1.1) (collisionMeasure E) := by
    refine K.integrable_flux_mul hK hf
      (hφ1.comp_measurePreserving measurePreserving_scatter) (A := |A|) ?_
    filter_upwards [ae_scatter_of_ae hb'] with x hx
    refine hx.1.trans ?_
    gcongr
    exact one_add_norm_scatter_le x
  have hgain' : Integrable (fun x => K.flux f (scatter x) * φ x.1.1) (collisionMeasure E) := by
    refine ((hS.integrable_comp_emb scatterEquiv.measurableEmbedding).2 hgain).congr
      (ae_of_all _ fun x => ?_)
    change K.flux f (scatter x) * φ (scatter (scatter x)).1.1 = _
    rw [scatter_scatter]
  refine (hgain'.sub hloss).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, netFlux]
  ring

/-- **Conservation of mass, momentum and energy** by the Boltzmann collision operator, for kernels
of at most linear growth and densities with three moments. -/
theorem collisionOperator_conservation {C : ℝ} (hK : K.HasLinearGrowth C)
    (hf : Integrable fun v => (1 + ‖v‖) ^ 3 * f v) :
    ∫ v, K.collisionOperator f v = 0 ∧ ∫ v, K.collisionOperator f v • v = 0 ∧
      ∫ v, K.collisionOperator f v * ‖v‖ ^ 2 = 0 := by
  have h1 := K.integrable_netFlux_mul (φ := fun _ => 1) hK hf (by fun_prop) (A := 1)
    (ae_of_all _ fun v => by
      rw [abs_one, one_mul]
      exact one_le_pow₀ (by linarith [norm_nonneg v]))
  have h2 := K.integrable_netFlux_mul (φ := fun v => ‖v‖ ^ 2) hK hf (by fun_prop) (A := 1)
    (ae_of_all _ fun v => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      gcongr
      linarith)
  have hn := K.integrable_netFlux_mul (φ := fun v => ‖v‖) hK hf (by fun_prop) (A := 1)
    (ae_of_all _ fun v => by
      rw [abs_of_nonneg (norm_nonneg _), one_mul]
      nlinarith [norm_nonneg v])
  have hin : ∀ e : E, Integrable (fun x => K.netFlux f x * ⟪e, x.1.1⟫) (collisionMeasure E) :=
    fun e => K.integrable_netFlux_mul (φ := fun v => ⟪e, v⟫) hK hf (by fun_prop) (A := ‖e‖)
      (ae_of_all _ fun v => by
        refine (abs_real_inner_le_norm e v).trans ?_
        gcongr
        nlinarith [norm_nonneg v])
  have hQ : Integrable (K.collisionOperator f) := by
    simpa using (K.integral_collisionOperator_mul (φ := fun _ => 1) h1).1
  have hQv : Integrable fun v => K.collisionOperator f v • v := by
    refine (K.integral_collisionOperator_mul hn).1.norm.mono'
      (hQ.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun v => ?_)
    rw [norm_smul, norm_mul, norm_norm]
  refine ⟨?_, ?_, ?_⟩
  · have h := K.integral_collisionOperator_mul_eq_zero (φ := fun _ => 1)
      (by simpa using isCollisionInvariant_affine_add_norm_sq (E := E) 1 0 0) h1
    simpa only [mul_one] using h
  · refine ext_inner_left ℝ fun e => ?_
    rw [inner_zero_right, ← integral_inner hQv]
    simp_rw [real_inner_smul_right]
    exact K.integral_collisionOperator_mul_eq_zero (φ := fun v => ⟪e, v⟫)
      (by simpa using isCollisionInvariant_affine_add_norm_sq (E := E) 0 e 0) (hin e)
  · exact K.integral_collisionOperator_mul_eq_zero (φ := fun v => ‖v‖ ^ 2)
      (by simpa using isCollisionInvariant_affine_add_norm_sq (E := E) 0 0 1) h2

end CollisionKernel

end TruthMines.Core.Analysis.FluidKinetic

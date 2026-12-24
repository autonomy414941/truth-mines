module

public import TruthMines.Core.Probability.StatMech.Loewner.ChainSpace
public import TruthMines.Core.Probability.StatMech.Loewner.ScalingCharacterization

/-!
# Chordal Schramm–Loewner evolution and Schramm's theorem

`sleMeasure κ` is the law of chordal `SLE_κ` in the upper half-plane from `0` to `∞`, for `κ ≥ 0`:
the law of the Loewner chain with the driving function `√κ B` for a Brownian motion `B`. It is a
probability measure on the space `LoewnerChain`.

**Schramm's theorem** (`exists_eq_sleMeasure_iff`): a probability measure on `LoewnerChain` is the
law of `SLE_κ` for some `κ ≥ 0` if and only if a random chain `K` with this law has the following
two properties.

* Scale invariance (`IsScaleInvariant`): for all `a > 0`, the chain `t ↦ a K_{t / a ^ 2}` has the
  same law as `K`.
* The domain Markov property (`HasDomainMarkovProperty`): for all `s ≥ 0`, the chain
  `t ↦ g_s (K_{s+t} \ K_s) - U_s` has the same law as `K` and is independent of the hulls `K_r` with
  `r ≤ s`. Here `U` is the driving function of `K`, and `g_s` is its Loewner map at time `s`, the
  mapping-out function of `K_s`.

The parameter `κ` is determined by the law (`sleMeasure_injective`). For `κ = 0` the driving
function is `0`, and the chain is not random.

This is Theorem 9.1 of Berestycki and Norris, with two differences in the setting.

* Their chains are defined by the local growth property and the half-plane capacity `2 t`. By
  Loewner's theorem these are the chains with a continuous driving function, which is the definition
  of `LoewnerChain`. The direction of Loewner's theorem that gives the driving function is not
  proved here.
* They state the independence for the driving function up to time `s` instead of the hulls. For
  `s > 0` this is the same by `LoewnerChain.past_eq_comap`. For `s = 0` the hull `K_0` is empty, so
  the independence of the hulls is no condition. The other conditions imply that `U_0 = 0` almost
  surely, so the two forms of the property agree here, too.

In the proof, the two properties become the Brownian scaling and the stationary independent
increments of the driving function, and `exists_eq_map_wienerMeasure` applies.

References:

* O. Schramm, *Scaling limits of loop-erased random walks and uniform spanning trees*, Israel J.
  Math. 118 (2000) 221–288.
* N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*, 2016, Theorems 8.5 and 9.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The hulls for the scaled driving function `t ↦ a U (t / a ^ 2)` are `a K_{t / a ^ 2}`. -/
theorem loewnerHull_scalePath {a : ℝ≥0} (ha : 0 < a) (U : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    loewnerHull (drivingExt (scalePath a U)) t =
      (fun z : ℂ ↦ (a : ℝ) * z) '' loewnerHull (drivingExt U) (t / a ^ 2 : ℝ≥0) := by
  have ha' : (0 : ℝ) < a := ha
  have h1 := loewnerHull_affine (U := drivingExt U) (t := (t / a ^ 2 : ℝ≥0)) ha' 0
  have h2 : ((a : ℝ) ^ 2 * ((t / a ^ 2 : ℝ≥0) : ℝ)) = t := by
    push_cast
    field_simp
  have h3 : (fun r ↦ (a : ℝ) * drivingExt U (r / (a : ℝ) ^ 2) + 0) =
      drivingExt (scalePath a U) := by
    ext r
    have h4 : (r / (a : ℝ) ^ 2).toNNReal = r.toNNReal / a ^ 2 := by
      rw [Real.toNNReal_div' (by positivity)]
      simp [Real.toNNReal_pow]
    simp [drivingExt, h4]
  rw [h2, h3] at h1
  simpa using h1

/-- The hulls for the driving function `t ↦ U (s + t) - U s` are `g_s (K_{s+t} \ K_s) - U_s`. -/
theorem loewnerHull_shiftPath (s : ℝ≥0) (U : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    loewnerHull (drivingExt (shiftPath s U)) t =
      (fun z ↦ loewnerMap (drivingExt U) s z - (U s : ℝ)) ''
        (loewnerHull (drivingExt U) (s + t : ℝ≥0) \ loewnerHull (drivingExt U) s) := by
  have h1 := image_loewnerHull_diff (continuous_drivingExt U) s.coe_nonneg t.coe_nonneg
  have h2 := loewnerHull_affine (U := fun r ↦ drivingExt U (s + r)) (t := t) one_pos (-U s)
  have h3 : EqOn (fun r ↦ (1 : ℝ) * drivingExt U (s + r / 1 ^ 2) + -U s)
      (drivingExt (shiftPath s U)) (Icc 0 t) := by
    intro r hr
    have h4 : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
      rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]
    simp [drivingExt, h4, sub_eq_add_neg]
  have h5 : (1 : ℝ) ^ 2 * t = t := by simp
  rw [h5] at h2
  rw [← loewnerHull_congr h3, h2, ← h1, image_image, NNReal.coe_add]
  simp [sub_eq_add_neg]

namespace LoewnerChain

/-! ## Scaling and the chain after a time -/

/-- The scaled chain `t ↦ a K_{t / a ^ 2}`. -/
def scale (a : ℝ≥0) (ha : 0 < a) (K : LoewnerChain) : LoewnerChain where
  hull t := (fun z : ℂ ↦ (a : ℝ) * z) '' K.hull (t / a ^ 2)
  exists_driving := ⟨scalePath a K.driving, fun t ↦ by rw [loewnerHull_scalePath ha, K.hull_eq]⟩

/-- The chain after time `s`, mapped back to the upper half-plane by the mapping-out function `g_s`
of `K_s` and centred at the position `U_s` of the driving function:
`t ↦ g_s (K_{s+t} \ K_s) - U_s`. -/
noncomputable def after (s : ℝ≥0) (K : LoewnerChain) : LoewnerChain where
  hull t := (fun z ↦ loewnerMap (drivingExt K.driving) s z - (K.driving s : ℝ)) ''
    (K.hull (s + t) \ K.hull s)
  exists_driving := ⟨shiftPath s K.driving, fun t ↦ by
    rw [loewnerHull_shiftPath, K.hull_eq, K.hull_eq]⟩

/-- The driving function of the scaled chain is `t ↦ a U (t / a ^ 2)`. -/
theorem scale_eq (a : ℝ≥0) (ha : 0 < a) (K : LoewnerChain) :
    K.scale a ha = ofDriving (scalePath a K.driving) :=
  LoewnerChain.ext (funext fun t ↦ by
    simp only [scale, ofDriving]
    rw [loewnerHull_scalePath ha, K.hull_eq])

/-- The driving function of the chain after time `s` is `t ↦ U (s + t) - U s`. -/
theorem after_eq (s : ℝ≥0) (K : LoewnerChain) :
    K.after s = ofDriving (shiftPath s K.driving) :=
  LoewnerChain.ext (funext fun t ↦ by
    simp only [after, ofDriving]
    rw [loewnerHull_shiftPath, K.hull_eq, K.hull_eq])

@[simp]
theorem driving_scale (a : ℝ≥0) (ha : 0 < a) (K : LoewnerChain) :
    (K.scale a ha).driving = scalePath a K.driving := by
  rw [scale_eq, driving_ofDriving]

@[simp]
theorem driving_after (s : ℝ≥0) (K : LoewnerChain) :
    (K.after s).driving = shiftPath s K.driving := by
  rw [after_eq, driving_ofDriving]

theorem measurable_scale (a : ℝ≥0) (ha : 0 < a) : Measurable (scale a ha) := by
  rw [show scale a ha = ofDriving ∘ scalePath a ∘ driving from funext (scale_eq a ha)]
  exact measurable_ofDriving.comp ((measurable_scalePath a).comp measurable_driving)

theorem measurable_after (s : ℝ≥0) : Measurable (after s) := by
  rw [show after s = ofDriving ∘ shiftPath s ∘ driving from funext (after_eq s)]
  exact measurable_ofDriving.comp ((measurable_shiftPath s).comp measurable_driving)

end LoewnerChain

/-! ## Scale invariance and the domain Markov property -/

open LoewnerChain

/-- The law `μ` of a random Loewner chain `K` is **scale invariant** if for every `a > 0` the scaled
chain `t ↦ a K_{t / a ^ 2}` has the law `μ`. -/
def IsScaleInvariant (μ : Measure LoewnerChain) : Prop :=
  ∀ (a : ℝ≥0) (ha : 0 < a), μ.map (scale a ha) = μ

/-- The law `μ` of a random Loewner chain `K` has the **domain Markov property** if for every time
`s ≥ 0` the chain `t ↦ g_s (K_{s+t} \ K_s) - U_s` has the law `μ` and is independent of the hulls
`K_r` for `r ≤ s`. -/
structure HasDomainMarkovProperty (μ : Measure LoewnerChain) : Prop where
  map_after : ∀ s, μ.map (after s) = μ
  indep : ∀ s, Indep (past s) (MeasurableSpace.comap (after s) inferInstance) μ

/-! ## Schramm–Loewner evolution -/

/-- The law of **chordal Schramm–Loewner evolution** `SLE_κ` in the upper half-plane from `0` to
`∞`: the law of the Loewner chain with the driving function `√κ B`, where `B` is a Brownian
motion. -/
noncomputable def sleMeasure (κ : ℝ≥0) : Measure LoewnerChain :=
  wienerMeasure.map fun B ↦ ofDriving (√(κ : ℝ) • B)

instance (κ : ℝ≥0) : IsProbabilityMeasure (sleMeasure κ) := by
  have hh : Measurable fun B : C(ℝ≥0, ℝ) ↦ ofDriving (√(κ : ℝ) • B) :=
    measurable_ofDriving.comp (by fun_prop)
  rw [sleMeasure, Measure.isProbabilityMeasure_map_iff hh.aemeasurable]
  infer_instance

/-- The driving function of `SLE_κ` has the law of `√κ B`. -/
theorem map_driving_sleMeasure (κ : ℝ≥0) :
    (sleMeasure κ).map driving = wienerMeasure.map fun B ↦ √(κ : ℝ) • B := by
  have hc : Measurable fun B : C(ℝ≥0, ℝ) ↦ √(κ : ℝ) • B := by fun_prop
  have hh : Measurable fun B : C(ℝ≥0, ℝ) ↦ ofDriving (√(κ : ℝ) • B) := measurable_ofDriving.comp hc
  rw [sleMeasure, Measure.map_map measurable_driving hh]
  congr 1
  ext1 B
  simp

/-- A measure on Loewner chains is the law of `SLE_κ` if and only if the driving function has the
law of `√κ B`. -/
theorem eq_sleMeasure_iff {μ : Measure LoewnerChain} {κ : ℝ≥0} :
    μ = sleMeasure κ ↔ μ.map driving = wienerMeasure.map fun B ↦ √(κ : ℝ) • B := by
  rw [← map_driving_sleMeasure]
  exact (drivingEquiv.map_measurableEquiv_injective.eq_iff (a := μ)).symm

/-! ### The two properties for `SLE_κ` -/

/-- Wiener measure is invariant under Brownian scaling. -/
theorem map_scalePath_wienerMeasure {a : ℝ≥0} (ha : 0 < a) :
    wienerMeasure.map (scalePath a) = wienerMeasure := by
  refine ((hasLaw_wienerMeasure_iff (measurable_scalePath a).aemeasurable).2 ?_).map_eq
  have h1 := isBrownianReal_wienerMeasure.smul (c := (a ^ 2)⁻¹) (by positivity)
  convert h1 using 3 with t f
  rw [scalePath_apply, div_eq_inv_mul]
  congr 1
  simp

/-- The increments of Brownian motion after time `s` are a Brownian motion. -/
theorem map_shiftPath_wienerMeasure (s : ℝ≥0) :
    wienerMeasure.map (shiftPath s) = wienerMeasure :=
  ((hasLaw_wienerMeasure_iff (measurable_shiftPath s).aemeasurable).2
    (isBrownianReal_wienerMeasure.shift s)).map_eq

private theorem comap_le_of_eval {X : Type*} {m : MeasurableSpace X} {g : X → C(ℝ≥0, ℝ)}
    (h : ∀ t, Measurable fun x ↦ g x t) : MeasurableSpace.comap g inferInstance ≤ m :=
  (ContinuousMap.measurable_iff_eval.2 h).comap_le

/-- The increments of Brownian motion after time `s` are independent of the path up to time `s`. -/
theorem indepFun_stopPath_shiftPath (s : ℝ≥0) :
    IndepFun (stopPath s) (shiftPath s) wienerMeasure := by
  have h1 := (isBrownianReal_wienerMeasure.indepFun_shift s).symm
  refine indep_of_indep_of_le h1 (comap_le_of_eval fun t ↦ ?_) (comap_le_of_eval fun t ↦ ?_)
  · exact (measurable_pi_apply (⟨min t s, min_le_right _ _⟩ : Iic s)).comp
      (comap_measurable fun (f : C(ℝ≥0, ℝ)) (t : Iic s) ↦ f t)
  · exact (measurable_pi_apply t).comp
      (comap_measurable fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f (s + t) - f s)

private theorem indep_map {X Y : Type*} [MeasurableSpace X] {m₁ m₂ : MeasurableSpace Y}
    [mY : MeasurableSpace Y] {P : Measure X} {h : X → Y} (hh : Measurable h) (h₁ : m₁ ≤ mY)
    (h₂ : m₂ ≤ mY) :
    Indep m₁ m₂ (P.map h) ↔ Indep (m₁.comap h) (m₂.comap h) P := by
  rw [Indep_iff, Indep_iff]
  constructor
  · rintro H _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    have := H A B hA hB
    rwa [Measure.map_apply hh ((h₁ _ hA).inter (h₂ _ hB)), Measure.map_apply hh (h₁ _ hA),
      Measure.map_apply hh (h₂ _ hB), preimage_inter] at this
  · intro H A B hA hB
    rw [Measure.map_apply hh ((h₁ _ hA).inter (h₂ _ hB)), Measure.map_apply hh (h₁ _ hA),
      Measure.map_apply hh (h₂ _ hB), preimage_inter]
    exact H _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩

/-- **`SLE_κ` is scale invariant.** -/
theorem isScaleInvariant_sleMeasure (κ : ℝ≥0) : IsScaleInvariant (sleMeasure κ) := by
  intro a ha
  rw [eq_sleMeasure_iff, Measure.map_map measurable_driving (measurable_scale a ha)]
  have h1 : driving ∘ scale a ha = scalePath a ∘ driving := funext fun K ↦ driving_scale a ha K
  rw [h1, ← Measure.map_map (measurable_scalePath a) measurable_driving, map_driving_sleMeasure,
    Measure.map_map (measurable_scalePath a) (by fun_prop)]
  conv_rhs => rw [← map_scalePath_wienerMeasure ha,
    Measure.map_map (by fun_prop) (measurable_scalePath a)]
  congr 1
  ext B t
  simp
  ring

/-- **`SLE_κ` has the domain Markov property.** -/
theorem hasDomainMarkovProperty_sleMeasure (κ : ℝ≥0) :
    HasDomainMarkovProperty (sleMeasure κ) := by
  have hc : Measurable fun B : C(ℝ≥0, ℝ) ↦ √(κ : ℝ) • B := by fun_prop
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [eq_sleMeasure_iff, Measure.map_map measurable_driving (measurable_after s)]
    have h1 : driving ∘ after s = shiftPath s ∘ driving := funext fun K ↦ driving_after s K
    rw [h1, ← Measure.map_map (measurable_shiftPath s) measurable_driving, map_driving_sleMeasure,
      Measure.map_map (measurable_shiftPath s) hc]
    conv_rhs => rw [← map_shiftPath_wienerMeasure s, Measure.map_map hc (measurable_shiftPath s)]
    congr 1
    ext B t
    simp
    ring
  · have hh : Measurable fun B : C(ℝ≥0, ℝ) ↦ ofDriving (√(κ : ℝ) • B) :=
      measurable_ofDriving.comp hc
    refine (indep_map (mY := inferInstance) hh (past_le s) (measurable_after s).comap_le).2 ?_
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indepFun_stopPath_shiftPath s) ?_) ?_
    · rw [MeasurableSpace.comap_comp]
      have h1 : after s ∘ (fun B : C(ℝ≥0, ℝ) ↦ ofDriving (√(κ : ℝ) • B)) =
          (fun B : C(ℝ≥0, ℝ) ↦ ofDriving (√(κ : ℝ) • B)) ∘ shiftPath s := by
        ext1 B
        simp only [Function.comp_apply, after_eq, driving_ofDriving]
        congr 1
        ext t
        simp
        ring
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hh.comap_le
    · refine (MeasurableSpace.comap_mono (past_le_comap s)).trans ?_
      rw [MeasurableSpace.comap_comp]
      have h1 : (fun K : LoewnerChain ↦ stopPath s K.driving) ∘
          (fun B : C(ℝ≥0, ℝ) ↦ ofDriving (√(κ : ℝ) • B)) =
          (fun B : C(ℝ≥0, ℝ) ↦ √(κ : ℝ) • B) ∘ stopPath s := by
        ext B t
        simp
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hc.comap_le

/-! ## Schramm's theorem -/

/-- **Schramm's theorem**: the law of a random Loewner chain is the law of `SLE_κ` for some `κ ≥ 0`
if and only if it is scale invariant and has the domain Markov property. -/
theorem exists_eq_sleMeasure_iff (μ : Measure LoewnerChain) [IsProbabilityMeasure μ] :
    (∃ κ, μ = sleMeasure κ) ↔ IsScaleInvariant μ ∧ HasDomainMarkovProperty μ := by
  constructor
  · rintro ⟨κ, rfl⟩
    exact ⟨isScaleInvariant_sleMeasure κ, hasDomainMarkovProperty_sleMeasure κ⟩
  rintro ⟨hscale, hmarkov⟩
  have : IsProbabilityMeasure (μ.map driving) := by
    rw [Measure.isProbabilityMeasure_map_iff measurable_driving.aemeasurable]
    infer_instance
  have h1 (a : ℝ≥0) (ha : 0 < a) : (μ.map driving).map (scalePath a) = μ.map driving := by
    conv_rhs => rw [← hscale a ha, Measure.map_map measurable_driving (measurable_scale a ha)]
    rw [Measure.map_map (measurable_scalePath a) measurable_driving]
    congr 1
    ext1 K
    simp
  have h2 (s : ℝ≥0) : (μ.map driving).map (shiftPath s) = μ.map driving := by
    conv_rhs => rw [← hmarkov.map_after s,
      Measure.map_map measurable_driving (measurable_after s)]
    rw [Measure.map_map (measurable_shiftPath s) measurable_driving]
    congr 1
    ext1 K
    simp
  have h3 (s : ℝ≥0) (hs : 0 < s) : IndepFun (stopPath s) (shiftPath s) (μ.map driving) := by
    refine (indep_map (mY := inferInstance) measurable_driving (measurable_stopPath s).comap_le
      (measurable_shiftPath s).comap_le).2 ?_
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hmarkov.indep s) ?_)
      (past_eq_comap hs).ge
    have h4 : shiftPath s ∘ driving = driving ∘ after s :=
      funext fun K ↦ (driving_after s K).symm
    rw [h4, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_driving.comap_le
  obtain ⟨κ, hκ⟩ := exists_eq_map_wienerMeasure (μ.map driving) h1 h2 h3
  exact ⟨κ, eq_sleMeasure_iff.2 hκ⟩

/-- The parameter `κ` is determined by the law of `SLE_κ`. -/
theorem sleMeasure_injective : Function.Injective sleMeasure := by
  intro κ κ' h
  have h1 (κ : ℝ≥0) : ((sleMeasure κ).map driving).map (fun U ↦ U 1) = gaussianReal 0 κ := by
    rw [map_driving_sleMeasure, Measure.map_map (ContinuousMap.measurable_eval 1) (by fun_prop)]
    have h2 : (fun U : C(ℝ≥0, ℝ) ↦ U 1) ∘ (fun B : C(ℝ≥0, ℝ) ↦ √(κ : ℝ) • B) =
        (√(κ : ℝ) * ·) ∘ fun B ↦ B 1 := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (ContinuousMap.measurable_eval 1),
      (isBrownianReal_wienerMeasure.hasLaw_eval 1).map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  have h2 : Var[id; gaussianReal 0 κ] = Var[id; gaussianReal 0 κ'] := by rw [← h1, h, h1]
  rw [variance_id_gaussianReal, variance_id_gaussianReal] at h2
  exact_mod_cast h2

end TruthMines.Core.Probability.StatMech

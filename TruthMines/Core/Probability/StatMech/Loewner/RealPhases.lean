module

public import TruthMines.Core.Probability.StatMech.Loewner.BesselFlow
public import TruthMines.Core.Probability.StatMech.Loewner.SchrammLoewner

/-!
# The phases of SLE on the real line

Let `K_t` be the hulls of `SLE_κ`. We prove the Rohde–Schramm dichotomy for finite lifetime
(equivalently, hull-closure membership) of real points:

* if `κ ≤ 4`, then almost surely no real point `x ≠ 0` lies in the closure of a hull `K_t`
  (`ae_forall_notMem_closure_hull`);
* if `κ > 4`, then almost surely every real point lies in the closure of `K_t` for some `t`
  (`ae_forall_exists_mem_closure_hull`).

The hulls are defined by the Loewner equation, so the statements and the proofs do not use the
existence of the trace, and the second statement does not exclude points on the trace. In Rohde and
Schramm's terminology (arXiv math/0106036, p. 29), a point `z` is *swallowed* only when
`z ∉ γ[0, ∞)` and `z ∈ K_t` for some `t`; their Theorem 6.4 shows that almost surely no point of
`ℍ̄ \ {0}` is swallowed when `κ ∉ (4, 8)`, while Lemma 6.5 establishes finite lifetime
(`P[τ(z) < ∞] = 1`) for `κ > 4`.

Reference: S. Rohde, O. Schramm, *Basic properties of SLE*, Ann. of Math. 161 (2005), 883–924,
Section 6 (Lemma 6.2, Theorem 6.4, and Lemma 6.5 with the remark following it in arXiv
math/0106036).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory ProbabilityTheory LoewnerChain
open scoped NNReal

/-- An event has probability one for `SLE_κ` if it has probability one for the driving function
`√κ B`. No measurability is needed. -/
theorem ae_sleMeasure_iff {κ : ℝ≥0} {p : LoewnerChain → Prop} :
    (∀ᵐ K ∂sleMeasure κ, p K) ↔ ∀ᵐ B ∂wienerMeasure, p (ofDriving (√(κ : ℝ) • B)) := by
  rcases eq_or_ne (√(κ : ℝ)) 0 with hκ | hκ
  · have : MeasurableSingletonClass LoewnerChain := ⟨fun K ↦ by
      have h1 := measurable_driving (measurableSet_singleton K.driving)
      convert h1 using 1
      ext L
      exact drivingEquiv.injective.eq_iff.symm⟩
    simp [sleMeasure, hκ, Measure.map_const, ae_dirac_eq]
  · let e : C(ℝ≥0, ℝ) ≃ᵐ LoewnerChain :=
      (Homeomorph.smulOfNeZero (√(κ : ℝ)) hκ).toMeasurableEquiv.trans drivingEquiv.symm
    change (∀ᵐ K ∂wienerMeasure.map e, p K) ↔ _
    rw [ae_iff, e.map_apply]
    rfl

/-- Brownian motion starts at `0`. -/
theorem ae_wienerMeasure_apply_zero : ∀ᵐ B ∂wienerMeasure, B 0 = 0 :=
  isBrownianReal_wienerMeasure.toIsPreBrownianReal.eval_zero_ae_eq_zero

/-- The driving point `U_0` lies in the closure of every hull `K_t` with `t > 0`. -/
theorem ofReal_mem_closure_loewnerHull {U : ℝ → ℝ} (hU : Continuous U) {t : ℝ} (ht : 0 < t) :
    (U 0 : ℂ) ∈ closure (loewnerHull U t) := by
  have h1 : (U 0 : ℂ) ∈ ⋂ t > 0,
      closure (loewnerMap U 0 '' (loewnerHull U (0 + t) \ loewnerHull U 0)) := by
    rw [iInter_closure_image_loewnerHull hU le_rfl]
    exact mem_singleton _
  have h2 := mem_iInter₂.1 h1 t ht
  rw [image_loewnerHull_diff hU le_rfl ht.le] at h2
  simpa using h2

/-- The trajectories of real points for the driving function `√κ B`. -/
theorem mem_closure_hull_ofDriving_iff {κ : ℝ≥0} {B : C(ℝ≥0, ℝ)} (hB : B 0 = 0) {x : ℝ}
    (hx : x ≠ 0) (t : ℝ≥0) :
    (x : ℂ) ∈ closure ((ofDriving (√(κ : ℝ) • B)).hull t) ↔
      ¬ Survives (besselDriving (if 0 < x then -√(κ : ℝ) else √(κ : ℝ)) B) t (|x| : ℝ) := by
  have hU : drivingExt (√(κ : ℝ) • B) = besselDriving (-√(κ : ℝ)) B := by
    ext r
    simp [besselDriving, noise, drivingExt, hB, mul_comm]
  change (x : ℂ) ∈ closure (loewnerHull (drivingExt (√(κ : ℝ) • B)) t) ↔ _
  rw [mem_closure_loewnerHull_iff_not_survives (continuous_drivingExt _)
    t.coe_nonneg (by rwa [hU, besselDriving_zero]), hU]
  rcases hx.lt_or_gt with h | h
  · have h1 : (fun r ↦ -besselDriving (-√(κ : ℝ)) B r) = besselDriving (√(κ : ℝ)) B := by
      ext r
      simp [besselDriving, noise]
    rw [ite_eq_right h.le.not_gt, abs_of_neg h, ← survives_neg_iff, Complex.ofReal_neg, h1]
  · rw [ite_eq_left h, abs_of_pos h]

/-- **The simple phase on the real line.** For `κ ≤ 4`, almost surely no hull of `SLE_κ` has a real
point other than `0` in its closure. -/
theorem ae_forall_notMem_closure_hull {κ : ℝ≥0} (hκ : κ ≤ 4) :
    ∀ᵐ K ∂sleMeasure κ, ∀ (t : ℝ≥0) (x : ℝ), x ≠ 0 → (x : ℂ) ∉ closure (K.hull t) := by
  have hκ' : (κ : ℝ) ≤ 4 := by exact_mod_cast hκ
  have hsq : √(κ : ℝ) ^ 2 = κ := Real.sq_sqrt κ.2
  rw [ae_sleMeasure_iff]
  filter_upwards [ae_wienerMeasure_apply_zero,
    ae_forall_survives (v := √(κ : ℝ)) (by rw [hsq]; exact hκ'),
    ae_forall_survives (v := -√(κ : ℝ)) (by rw [neg_sq, hsq]; exact hκ')] with B hB h1 h2 t x hx
  rw [mem_closure_hull_ofDriving_iff hB hx, not_not]
  split_ifs
  · exact h2 _ (abs_pos.2 hx) t
  · exact h1 _ (abs_pos.2 hx) t

/-- **The finite-lifetime (hull-closure) phase on the real line.** For `κ > 4`, almost surely
every real point lies in the closure of some hull of `SLE_κ`. (This does not exclude points on the
trace, so for `κ ≥ 8` it is not swallowing in Rohde–Schramm's sense.) -/
theorem ae_forall_exists_mem_closure_hull {κ : ℝ≥0} (hκ : 4 < κ) :
    ∀ᵐ K ∂sleMeasure κ, ∀ x : ℝ, ∃ t : ℝ≥0, (x : ℂ) ∈ closure (K.hull t) := by
  have hκ' : 4 < (κ : ℝ) := by exact_mod_cast hκ
  have hsq : √(κ : ℝ) ^ 2 = κ := Real.sq_sqrt κ.2
  rw [ae_sleMeasure_iff]
  filter_upwards [ae_wienerMeasure_apply_zero,
    ae_forall_exists_not_survives (v := √(κ : ℝ)) (by rw [hsq]; exact hκ'),
    ae_forall_exists_not_survives (v := -√(κ : ℝ)) (by rw [neg_sq, hsq]; exact hκ')]
    with B hB h1 h2 x
  rcases eq_or_ne x 0 with rfl | hx
  · have h3 := ofReal_mem_closure_loewnerHull
      (continuous_drivingExt (√(κ : ℝ) • B)) one_pos
    refine ⟨1, ?_⟩
    change _ ∈ closure (loewnerHull (drivingExt (√(κ : ℝ) • B)) ((1 : ℝ≥0) : ℝ))
    simpa [drivingExt, hB] using h3
  · have h3 : ∃ t : ℝ, 0 ≤ t ∧ ¬ Survives
        (besselDriving (if 0 < x then -√(κ : ℝ) else √(κ : ℝ)) B) t (|x| : ℝ) := by
      split_ifs
      · exact h2 _ (abs_pos.2 hx)
      · exact h1 _ (abs_pos.2 hx)
    obtain ⟨t, ht, h⟩ := h3
    exact ⟨⟨t, ht⟩, (mem_closure_hull_ofDriving_iff hB hx _).2 h⟩

end TruthMines.Core.Probability.StatMech

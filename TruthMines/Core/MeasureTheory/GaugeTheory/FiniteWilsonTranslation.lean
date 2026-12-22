module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Translation invariance of the finite periodic Wilson law

The same coordinate permutations preserve each plaquette contribution and the product
Haar law. Both the mesoscopic plaquette argument and the infinite-volume spatial
translation action use this finite identity.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory
open scoped BigOperators Matrix

/-- 4D torus link translation `(x, μ) ↦ (x + a, μ)` by `a : Site4D L`. -/
def translateLinkEquiv {L : Fin 4 → ℕ} (a : Site4D L) : Link4D L ≃ Link4D L where
  toFun e := (e.1 + a, e.2)
  invFun e := (e.1 - a, e.2)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

/-- 4D torus plaquette translation `(x, μ, ν) ↦ (x + a, μ, ν)` by `a : Site4D L`. -/
def translatePlaquetteEquiv {L : Fin 4 → ℕ} (a : Site4D L) : Plaquette4D L ≃ Plaquette4D L where
  toFun p := ⟨(p.1.1 + a, p.1.2), p.2⟩
  invFun p := ⟨(p.1.1 - a, p.1.2), p.2⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨x, μ, ν⟩, _⟩
    simp
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨x, μ, ν⟩, _⟩
    simp

/-- 4D torus gauge-field shift `(translateConfig a U)(x, μ) = U(x + a, μ)`. -/
def translateConfig {N : ℕ} {L : Fin 4 → ℕ} (a : Site4D L) (U : GaugeConfig N L) :
    GaugeConfig N L :=
  fun e => U (translateLinkEquiv a e)

theorem continuous_translateConfig {N : ℕ} {L : Fin 4 → ℕ} (a : Site4D L) :
    Continuous (translateConfig (N := N) a) :=
  continuous_pi fun e => continuous_apply (translateLinkEquiv a e)

theorem shiftSite_add {L : Fin 4 → ℕ} (x a : Site4D L) (μ : Fin 4) :
    shiftSite x μ + a = shiftSite (x + a) μ := by
  funext ν
  unfold shiftSite
  by_cases hν : ν = μ
  · subst hν
    simp [add_right_comm]
  · simp [Function.update_of_ne hν]

@[simp] theorem translateLinkEquiv_apply {L : Fin 4 → ℕ} (a : Site4D L) (e : Link4D L) :
    translateLinkEquiv a e = (e.1 + a, e.2) := rfl

@[simp] theorem translatePlaquetteEquiv_mk {L : Fin 4 → ℕ} (a : Site4D L)
    (x : Site4D L) (μ ν : Fin 4) (h : μ < ν) :
    translatePlaquetteEquiv a ⟨(x, (μ, ν)), h⟩ = ⟨(x + a, (μ, ν)), h⟩ := rfl

theorem plaquetteHolonomy_translateConfig {N : ℕ} {L : Fin 4 → ℕ}
    (a : Site4D L) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (translateConfig a U) p =
      plaquetteHolonomy U (translatePlaquetteEquiv a p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  rw [translatePlaquetteEquiv_mk]
  unfold plaquetteHolonomy translateConfig
  simp only [translateLinkEquiv_apply]
  rw [shiftSite_add x a μ, shiftSite_add x a ν]

theorem wilsonAction_translateConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (β : ℝ) (a : Site4D L) (U : GaugeConfig N L) :
    wilsonAction β (translateConfig a U) = wilsonAction β U := by
  unfold wilsonAction
  congr 1
  simp_rw [plaquetteHolonomy_translateConfig]
  exact Fintype.sum_equiv (translatePlaquetteEquiv a)
    (fun p => 1 - ((plaquetteHolonomy U (translatePlaquetteEquiv a p)).1.trace.re) / (N : ℝ))
    (fun q => 1 - ((plaquetteHolonomy U q).1.trace.re) / (N : ℝ))
    (fun _ => rfl)

theorem measurePreserving_translateConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (a : Site4D L) :
    MeasurePreserving (translateConfig (N := N) a) (configHaar N L) (configHaar N L) := by
  have hmeas := (continuous_translateConfig (N := N) a).measurable
  refine ⟨hmeas, ?_⟩
  unfold configHaar
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (translateConfig (N := N) a) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D L => s ((translateLinkEquiv a).symm e)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, translateConfig]
    constructor
    · intro h e
      have h1 := h ((translateLinkEquiv a).symm e)
      rwa [Equiv.apply_symm_apply] at h1
    · intro h e
      have h1 := h (translateLinkEquiv a e)
      rwa [Equiv.symm_apply_apply] at h1
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv (translateLinkEquiv a).symm
    (fun e => sunHaar N (s ((translateLinkEquiv a).symm e)))
    (fun q => sunHaar N (s q))
    (fun _ => rfl)

theorem wilsonExpectation_translateConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (β : ℝ) (a : Site4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β (fun U => F (translateConfig a U)) =
      wilsonExpectation N L β F := by
  unfold wilsonExpectation
  congr 1
  have hmp := measurePreserving_translateConfig (N := N) a
  let G : GaugeConfig N L → ℝ := fun U => F U * boltzmannWeight β U
  have hG_cont : Continuous G := hF.mul (continuous_boltzmannWeight β)
  have hrew : (fun U => F (translateConfig a U) * boltzmannWeight β U) =
      fun U => G (translateConfig a U) := by
    funext U
    dsimp only [G]
    unfold boltzmannWeight
    rw [wilsonAction_translateConfig]
  rw [hrew, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hG_cont.aestronglyMeasurable,
    hmp.map_eq]

/-- The periodic translation symmetry preserves the normalized Wilson law,
not just its expectation on a single observable class. -/
theorem measurePreserving_translateConfig_wilsonMeasure {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (a : Site4D L) :
    MeasurePreserving (translateConfig a) (wilsonMeasure N L β) (wilsonMeasure N L β) :=
  measurePreserving_wilsonMeasure_of_configHaar β (measurePreserving_translateConfig a)
    (wilsonAction_translateConfig β a)

end TruthMines.Core.MeasureTheory.GaugeTheory

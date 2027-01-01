/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SeparatedMovingTests
public import TruthMines.Results.YangMills4DMassGap.Witness
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The exact one-cell displacement in floor-sampled site reflection.
The reflection acts on the actual infinite link field; no approximation
of any individual running observable is made. -/

@[expose] public section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology SchwartzMap
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Results.YangMills4DMassGap

noncomputable section

def floorSite (a : ℝ) (x : Euclidean4) : SiteZ4 :=
  fun i => ⌊x i / a⌋

theorem floorSite_reflect (a : ℝ) (x : Euclidean4)
    (hx : x 0 / a ≠ (⌊x 0/a⌋ : ℝ)) :
    floorSite a (timeFlip x) = timeSite (-1) (reflectSite (floorSite a x)) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [floorSite, timeFlip_apply, timeSite, reflectSite,
      Function.update_self]
    apply Int.floor_eq_iff.2
    push_cast
    have h₀ := lt_of_le_of_ne (Int.floor_le (x 0/a)) hx.symm
    have h₁ := Int.lt_floor_add_one (x 0/a)
    rw [neg_div]
    constructor <;> linarith
  · simp [floorSite, timeSite, reflectSite, hi]

theorem floorSite_add_time (a : ℝ) (ha : a≠0) (x : Euclidean4) :
    floorSite a (x+timeVector a)=timeSite 1 (floorSite a x) := by
  funext i
  by_cases hi : i=0
  · subst i
    simp only [floorSite, PiLp.add_apply,timeVector_time,add_div,div_self ha,timeSite,
      Function.update_self]
    exact_mod_cast Int.floor_add_intCast (x 0/a) 1
  · simp [floorSite,timeSite,timeVector,EuclideanSpace.single,hi]

theorem floorSite_timeFlip_shift (a : ℝ) (ha : a ≠ 0) (x : Euclidean4)
    (hx : x 0 / a ≠ (⌊x 0/a⌋ : ℝ)) :
    floorSite a (timeFlip x + timeVector a) = reflectSite (floorSite a x) := by
  rw [floorSite_add_time a ha, floorSite_reflect _ _ hx, timeSite_add]
  norm_num [timeSite_zero]

private theorem gridHyperplane_null (c : ℝ) :
    (volume : Measure Euclidean4) {x | x 0 = c} = 0 := by
  let s : Set (Fin 4 → ℝ) := {x | x 0 = c}
  have hs : MeasurableSet s := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  calc
    _ = volume ((WithLp.ofLp : Euclidean4 → Fin 4 → ℝ) ⁻¹' s) := rfl
    _ = volume s := (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage hs.nullMeasurableSet
    _ = 0 := Measure.pi_hyperplane (μ := fun _ : Fin 4 => (volume : Measure ℝ)) 0 c

/-- The exceptional mesh hyperplanes are a genuine null set. -/
theorem floorSite_reflect_ae {a : ℝ} (ha : a ≠ 0) :
    ∀ᵐ x : Euclidean4 ∂volume, floorSite a (timeFlip x + timeVector a) =
      reflectSite (floorSite a x) := by
  have h (j : ℤ) : ∀ᵐ x : Euclidean4 ∂volume, x 0 ≠ (j : ℝ)*a := by
    rw [ae_iff]
    simpa only [not_ne_iff] using gridHyperplane_null ((j : ℝ)*a)
  filter_upwards [ae_all_iff.2 h] with x hx
  apply floorSite_timeFlip_shift a ha x
  intro he
  exact hx ⌊x 0/a⌋ ((div_eq_iff ha).mp he)

private theorem reflectSite_add (d x : SiteZ4) :
    reflectSite (x+d) = reflectSite x + reflectSite d := by
  funext i
  by_cases hi : i=0 <;> simp [reflectSite, hi, add_comm]

/-- The full translation/reflection relation, with inverses of temporal links. -/
theorem latticeTranslate_reflection_exact {G : Type*} [Inv G]
    (d : SiteZ4) (u : LinkField G) :
    latticeTranslate d (reflection u) = reflection (latticeTranslate (reflectSite d) u) := by
  funext e
  by_cases h : e.2=0 <;>
    simp [latticeTranslate, reflection, h, reflectSite_add, timeSite_add_offset]

/-- Site-reflected arbitrary observable, including all internal stencil
reflection, differs only by the single mesh displacement in its sampled
argument. The null set is independent of the observable. -/
theorem reflectedPartner_floorSample_ae {G Label : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (O : ℕ → Label → C(LinkField G, ℂ)) (k : ℕ) (l : Label) {a : ℝ} (ha : a≠0)
    (u : LinkField G) :
    ∀ᵐ x : Euclidean4 ∂volume,
      star (O k l (latticeTranslate (floorSite a x) (reflection u))) =
        reflectedPartnerObs O k l (latticeTranslate (floorSite a (timeFlip x + timeVector a)) u) := by
  filter_upwards [floorSite_reflect_ae ha] with x hx
  rw [latticeTranslate_reflection_exact, ← hx]
  rfl

/-- At the actual mesh-sampled plane, the temporal holonomy shift cancels
the floor shift, whereas the spatial plaquette retains one cell. -/
theorem plane_floor_reflection_ae {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) {μ ν : Fin 4} (hμν : μ<ν)
    {a : ℝ} (ha : a≠0) (u : LinkField G) :
    ∀ᵐ x : Euclidean4 ∂volume,
      plaquettePlaneRaw ρ μ ν (latticeTranslate (floorSite a x) (reflection u)) =
        plaquettePlaneRaw ρ μ ν
          (latticeTranslate (floorSite a (if μ=0 then timeFlip x else timeFlip x + timeVector a)) u) := by
  filter_upwards [floorSite_reflect_ae ha] with x hx
  rw [latticeTranslate_reflection_exact, plaquettePlaneRaw_reflection ρ hμν,
    latticeTranslate_add]
  by_cases hμ : μ=0
  · simp only [hμ]
    congr 2
    rw [← hx,floorSite_add_time a ha]
    funext i
    by_cases hi : i=0 <;> simp [timeSite,hi]
  · simp [hμ,hx]

/-- Actual joint reflected-double convergence is stable under independent
moving arguments. It applies in particular to the one-cell displacement
on the reflected slots. -/
theorem HasReflectedDoubleOffDiagLimit.moving
    {G Label : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} {hρ : Continuous ρ}
    {a β : ℕ→ℝ} {M : ℕ→Fin 4→ℕ} {b₀ : ℝ}
    {hTr : YangMillsScalingTrajectory a β M b₀}
    {O : ℕ→Label→C(LinkField G,ℂ)} {φ : ℕ→ℕ} {F : Family Label}
    (hd : HasReflectedDoubleOffDiagLimit ρ hρ hTr O φ F) :
    ∃ F₂ : Family (Label ⊕ Label),
      (∀ n w (f : Test n), UniformlyNonCoincident f → F₂ n (Sum.inl ∘ w) f=F n w f) ∧
      let _ := hTr.neZero
      let _ : Fact (Continuous ρ) := ⟨hρ⟩
      ∀ n w (f : Test n), UniformlyNonCoincident f →
        ∀ h : ℕ→Fin n→Euclidean4, Tendsto h atTop (𝓝 0) →
          Tendsto (fun k=>latticeSchwinger (periodicWilsonLaw ρ (M (φ k)) (β (φ k)))
            (reflectedDoubleObs O (φ k)) (a (φ k)) n w (f.compSubConstCLM ℂ (h k)))
            atTop (𝓝 (F₂ n w f)) := by
  let _ := hTr.neZero
  let _ : Fact (Continuous ρ) := ⟨hρ⟩
  obtain ⟨F₂,he,hl⟩ := hd
  refine ⟨F₂,he,?_⟩
  intro _ _ n w f hf h hh
  exact separated_moving_test_tendsto
    (fun k=>latticeSchwinger (periodicWilsonLaw ρ (M (φ k)) (β (φ k)))
      (reflectedDoubleObs O (φ k)) (a (φ k)) n w)
    (F₂ n w) (hl n w) f hf h hh

end
end TruthMines.Results.YangMills4DMassGap
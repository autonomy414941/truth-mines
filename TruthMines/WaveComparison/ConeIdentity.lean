import TruthMines.WaveComparison.SphereAverage
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The averaged identity along a backward light cone

Let `u` be `C²` on `J × ℝ³` with `J` open. On the backward light cone of `(t₀, x₀)` put
`χ(r, e) = (u + r u_t + r ∂_e u)(t₀ - r, x₀ + r e)`. The average of `χ(r, ·)` over rotations equals
`u(t₀, x₀)` at `r = 0`, and its derivative in `r` is `-r` times the average of `u_tt - Δu` over the
sphere of radius `r` at time `t₀ - r`. This is Kirchhoff's formula in differential form.
-/

open MeasureTheory Set TruthMines.Core.OrthogonalHaar
open scoped Laplacian

namespace TruthMines.WaveComparison

/-- The point of the backward light cone of `(t₀, x₀)` at distance `r` in the direction `e`. -/
noncomputable def conePt (t₀ : ℝ) (x₀ e : E3) (r : ℝ) : ℝ × E3 := (t₀ - r, x₀ + r • e)

theorem hasDerivAt_conePt (t₀ : ℝ) (x₀ e : E3) (r : ℝ) :
    HasDerivAt (conePt t₀ x₀ e) ((-1 : ℝ), e) r := by
  have h1 : HasDerivAt (fun a : ℝ => t₀ - a) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub t₀
  have h2 : HasDerivAt (fun a : ℝ => x₀ + a • e) e r := by
    simpa using ((hasDerivAt_id r).smul_const e).const_add x₀
  exact h1.prodMk h2

section Abstract

variable {U : ℝ × E3 → ℝ} {D : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ}
  {D₂ : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ} {J : Set ℝ}

/-- The quantity `u + r (u_t + ∂_e u)` on the backward light cone. -/
noncomputable def coneQ (U : ℝ × E3 → ℝ) (D : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ) (t₀ : ℝ) (x₀ : E3) (r : ℝ)
    (g : Orth 3) : ℝ :=
  U (conePt t₀ x₀ (frame g 0) r) + r * D (conePt t₀ x₀ (frame g 0) r) (1, frame g 0)

/-- The derivative of `coneQ` in `r`. -/
noncomputable def coneQDeriv (D : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ)
    (D₂ : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ) (t₀ : ℝ) (x₀ : E3) (r : ℝ) (g : Orth 3) : ℝ :=
  2 * D (conePt t₀ x₀ (frame g 0) r) (0, frame g 0)
    + r * (D₂ (conePt t₀ x₀ (frame g 0) r) (0, frame g 0) (0, frame g 0)
      - D₂ (conePt t₀ x₀ (frame g 0) r) (1, 0) (1, 0))

theorem coneQ_zero (U : ℝ × E3 → ℝ) (D : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ) (t₀ : ℝ) (x₀ : E3)
    (g : Orth 3) : coneQ U D t₀ x₀ 0 g = U (t₀, x₀) := by
  simp [coneQ, conePt]

theorem hasDerivAt_coneQ {t₀ : ℝ} {x₀ : E3} {r : ℝ} {g : Orth 3}
    (hU : HasFDerivAt U (D (conePt t₀ x₀ (frame g 0) r)) (conePt t₀ x₀ (frame g 0) r))
    (hD : HasFDerivAt D (D₂ (conePt t₀ x₀ (frame g 0) r)) (conePt t₀ x₀ (frame g 0) r))
    (hsymm : ∀ v w, D₂ (conePt t₀ x₀ (frame g 0) r) v w = D₂ (conePt t₀ x₀ (frame g 0) r) w v) :
    HasDerivAt (fun a => coneQ U D t₀ x₀ a g) (coneQDeriv D D₂ t₀ x₀ r g) r := by
  have hp := hasDerivAt_conePt t₀ x₀ (frame g 0) r
  have h1 := hU.comp_hasDerivAt r hp
  have h2 := hD.comp_hasDerivAt r hp
  have h3 := h2.clm_apply (hasDerivAt_const r ((1 : ℝ), frame g 0))
  have h4 := h1.add ((hasDerivAt_id r).mul h3)
  refine h4.congr_deriv ?_
  have v1 : ((-1 : ℝ), frame g 0) = ((0 : ℝ), frame g 0) - ((1 : ℝ), (0 : E3)) := by simp
  have v2 : ((1 : ℝ), frame g 0) = ((1 : ℝ), (0 : E3)) + ((0 : ℝ), frame g 0) := by simp
  rw [coneQDeriv, v1, v2]
  simp only [id, map_add, map_sub, sub_apply, map_zero, add_zero, Function.comp_apply]
  rw [hsymm ((1 : ℝ), (0 : E3)) ((0 : ℝ), frame g 0)]
  ring

theorem continuous_conePt (t₀ : ℝ) (x₀ : E3) :
    Continuous (fun q : ℝ × Orth 3 => conePt t₀ x₀ (frame q.2 0) q.1) :=
  (continuous_const.sub continuous_fst).prodMk
    (continuous_const.add (continuous_fst.smul ((continuous_frame 0).comp continuous_snd)))

theorem mapsTo_conePt (t₀ : ℝ) (x₀ : E3) :
    MapsTo (fun q : ℝ × Orth 3 => conePt t₀ x₀ (frame q.2 0) q.1)
      (((fun r => t₀ - r) ⁻¹' J) ×ˢ univ) (J ×ˢ univ) :=
  fun _ hq => ⟨hq.1, mem_univ _⟩

theorem continuousOn_coneQ (hU : ContinuousOn U (J ×ˢ univ)) (hD : ContinuousOn D (J ×ˢ univ))
    (t₀ : ℝ) (x₀ : E3) :
    ContinuousOn (fun q : ℝ × Orth 3 => coneQ U D t₀ x₀ q.1 q.2)
      (((fun r => t₀ - r) ⁻¹' J) ×ˢ univ) := by
  have hc := (continuous_conePt t₀ x₀).continuousOn (s := ((fun r => t₀ - r) ⁻¹' J) ×ˢ univ)
  have h1 : Continuous (fun q : ℝ × Orth 3 => ((1 : ℝ), frame q.2 0)) :=
    continuous_const.prodMk ((continuous_frame 0).comp continuous_snd)
  exact (hU.comp hc (mapsTo_conePt t₀ x₀)).add
    (continuous_fst.continuousOn.mul
      ((hD.comp hc (mapsTo_conePt t₀ x₀)).clm_apply h1.continuousOn))

theorem continuousOn_coneQDeriv (hD : ContinuousOn D (J ×ˢ univ))
    (hD₂ : ContinuousOn D₂ (J ×ˢ univ)) (t₀ : ℝ) (x₀ : E3) :
    ContinuousOn (fun q : ℝ × Orth 3 => coneQDeriv D D₂ t₀ x₀ q.1 q.2)
      (((fun r => t₀ - r) ⁻¹' J) ×ˢ univ) := by
  have hc := (continuous_conePt t₀ x₀).continuousOn (s := ((fun r => t₀ - r) ⁻¹' J) ×ˢ univ)
  have h0 : ContinuousOn (fun q : ℝ × Orth 3 => ((0 : ℝ), frame q.2 0))
      (((fun r => t₀ - r) ⁻¹' J) ×ˢ univ) :=
    (continuous_const.prodMk ((continuous_frame 0).comp continuous_snd)).continuousOn
  have hD' := hD.comp hc (mapsTo_conePt t₀ x₀)
  have hD₂' := hD₂.comp hc (mapsTo_conePt t₀ x₀)
  exact (continuousOn_const.mul (hD'.clm_apply h0)).add
    (continuous_fst.continuousOn.mul (((hD₂'.clm_apply h0).clm_apply h0).sub
      ((hD₂'.clm_apply continuousOn_const).clm_apply continuousOn_const)))

theorem hasDerivAt_integral_coneQ (hJ : IsOpen J)
    (hU : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt U (D z) z)
    (hD : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt D (D₂ z) z)
    (hsymm : ∀ z ∈ J ×ˢ (univ : Set E3), ∀ v w, D₂ z v w = D₂ z w v)
    (hD₂c : ContinuousOn D₂ (J ×ˢ univ)) (t₀ : ℝ) (x₀ : E3) {r : ℝ} (hr : t₀ - r ∈ J) :
    HasDerivAt (fun a => ∫ g, coneQ U D t₀ x₀ a g ∂(orthHaar 3))
      (∫ g, coneQDeriv D D₂ t₀ x₀ r g ∂(orthHaar 3)) r := by
  have hUc : ContinuousOn U (J ×ˢ univ) := fun z hz => (hU z hz).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (J ×ˢ univ) := fun z hz => (hD z hz).continuousAt.continuousWithinAt
  have hs : IsOpen ((fun r => t₀ - r) ⁻¹' J) := hJ.preimage (continuous_const.sub continuous_id)
  refine hasDerivAt_integral_of_compact (μ := orthHaar 3) (F := coneQ U D t₀ x₀)
    (F' := coneQDeriv D D₂ t₀ x₀) hs hr (fun a ha g => ?_) (fun a ha => ?_)
    (continuousOn_coneQDeriv hDc hD₂c t₀ x₀)
  · have hz : conePt t₀ x₀ (frame g 0) a ∈ J ×ˢ (univ : Set E3) := ⟨ha, mem_univ _⟩
    exact hasDerivAt_coneQ (hU _ hz) (hD _ hz) (hsymm _ hz)
  · have h := continuousOn_coneQ hUc hDc t₀ x₀
    rw [← continuousOn_univ]
    exact ContinuousOn.uncurry_left (f := coneQ U D t₀ x₀) a ha h

end Abstract

end TruthMines.WaveComparison

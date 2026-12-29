module

public import TruthMines.Results.VacuumCurvatureContinuation.ReturnToAxis
import Mathlib.Tactic.Positivity

/-! # An endpoint in the given maximal development for the original axis -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Setup

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {E : Tetrad} {R Λ M r A T d S : ℝ} {q : V}
  {c : Setup (dev.pullbackMetric Φ) E R Λ M r} (w : c.Width A T)
  (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

include w W

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]

theorem Width.window_limit (hmax : IsMaximalVacuumDevelopment4 dev)
    (hd : dilation r d) (he : slopeCost Λ M*T ≤ r/256)
    (ho : direct (wedge T r) (c.patch d)) (hs : 0 < S) (ht : S < T) :
    ∃ x : X, ∀ O ∈ 𝓝 x, ∃ a : ℝ, 0 < a ∧
      ∀ q ∈ cone S, -a < q 0 → Φ (c.patch d q) ∈ O := by
  have hl : (2:ℝ) ≤ 4 := by norm_num
  let U := w.window W hd he ho hs ht
  obtain ⟨B,hp,hb⟩ := w.mixed_bound W hd he
  exact endpoint hmax hs hl U (shape_budget U hl hp (fun _ hq =>
    hb _ (cone_wedge ht c.size.pos hq)))

omit w in
theorem axis_endpoint (c : Setup (dev.pullbackMetric Φ) E R Λ M r)
    (hmax : IsMaximalVacuumDevelopment4 dev) : ∃ x, Tendsto (Φ ∘ center) (𝓝[<] 0) (𝓝 x) := by
  have hr := c.size.pos
  obtain ⟨A,T,w,he⟩ := c.width (show 0 < r/256 by positivity)
  obtain ⟨d,hd,ho⟩ := c.choose_sign w
  obtain ⟨S,hs,ht⟩ := exists_between w.pos
  obtain ⟨x,hx⟩ := w.window_limit W hmax hd he ho hs ht
  refine ⟨x,tendsto_def.mpr ?_⟩
  intro O hO
  obtain ⟨a,ha,hh⟩ := hx O hO
  have h₀ := Ioo_mem_nhdsLT (neg_neg_of_pos c.ctrl.data.pos)
  filter_upwards [h₀,c.clock_limit.eventually_const_lt (neg_neg_of_pos hs),
    c.clock_limit.eventually_const_lt (neg_neg_of_pos ha)] with t ht' htS hta
  have hv := c.home_cone hd ⟨ht'.1.le,ht'.2⟩ htS.le
  have hm := hh _ hv hta
  rw [c.home_eq hd ht' (w.full (cone_wedge ht hr hv))] at hm
  exact hm

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

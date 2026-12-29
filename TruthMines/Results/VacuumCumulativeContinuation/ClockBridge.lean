module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement.Window
public import TruthMines.Results.VacuumShrinkingEndContinuation.Defs

/-! # Chart, curve and vacuum dictionary for the continuation theorem -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCumulativeContinuation

namespace Atlas

open TruthMines.VacuumShrinkingEndContinuation

variable {X : Type*} [TopologicalSpace X] (P : Presentation X)

def book : SmoothOrientedAtlas4 X where
  charts := P.charts
  covers := P.covers
  contDiff_transition := fun e he f hf => (P.changes e he f hf).1
  orient_transition := fun e he f hf => (P.changes e he f hf).2

theorem compatible_iff {e : Chart X} :
    compatible P e ↔ IsCompatibleOrientedChart4 (book P) e := by
  constructor
  · intro h
    exact ⟨fun f hf => (h f hf).1.1,fun f hf => (h f hf).1.2,
      fun f hf => (h f hf).2.1,fun f hf => (h f hf).2.2⟩
  intro h f hf
  exact ⟨⟨h.contDiff_to_atlas f hf,h.orient_to_atlas f hf⟩,
    h.contDiff_from_atlas f hf,h.orient_from_atlas f hf⟩

theorem curve_iff {γ : ℝ → X} :
    IsInextendibleCausalCurveAtlas4 (book P) P.metric P.future γ ↔
      causal P univ γ ∧ (¬∃ p, Tendsto γ atTop (𝓝 p)) ∧ (¬∃ p, Tendsto γ atBot (𝓝 p)) := by
  constructor
  · intro h
    refine ⟨⟨h.continuous_γ.continuousOn,?_,?_⟩,h.future_inextendible,h.past_inextendible⟩
    · intro e he a b _ hab _
      exact h.locally_lipschitz e he a b hab
    intro e he
    filter_upwards [h.ae_future_causal e he] with t ht
    exact fun _ => ht
  rintro ⟨⟨h0,h1,h2⟩,hf,hp⟩
  refine ⟨continuousOn_univ.mp h0,fun e he a b hab => h1 e he a b (mem_univ _) hab (mem_univ _),
    ?_,hf,hp⟩
  intro e he
  filter_upwards [h2 e he] with t ht
  exact ht (by simp)

theorem piece_iff {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) :
    causal P (Icc a b) γ ↔ IsFutureCausalSegmentAtlas4 (book P) P.metric P.future a b γ := by
  constructor
  · rintro ⟨hc,hl,hf⟩
    refine ⟨hab,hc,?_,?_⟩
    · intro e he u v au uv vb
      exact hl e he u v ⟨au,uv.trans vb⟩ uv ⟨au.trans uv,vb⟩
    intro e he
    simpa only [interior_Icc] using hf e he
  intro h
  refine ⟨h.continuousOn,?_,?_⟩
  · intro e he u v hu uv hv
    exact h.locally_lipschitz e he u v hu.1 uv hv.2
  intro e he
  rw [interior_Icc]
  exact h.ae_future_causal e he

/-- Presentation as a development. All Ricci components reduce to Core's
coordinate calculus, including the order of contraction. -/
def asDevelopment {S₀ : Set X} (h : cauchy P S₀) : VacuumDevelopment4 X where
  atlas := book P
  gChart := P.metric
  timeVec := P.future
  cauchySlice := S₀
  smooth_g := fun e he => (P.equation e he).1
  vacuum_g := by
    intro e he
    have v := (P.equation e he).2
    exact ⟨⟨fun q hq => (v q hq).1,fun q hq => (v q hq).2.1,fun q hq => (v q hq).2.2.1,
      fun q hq => (v q hq).2.2.2.1⟩,fun q hq => (v q hq).2.2.2.2⟩
  transform_g := by
    intro e he f hf q hq i j
    exact congrArg (fun m : Mat => m i j) (P.transition e he f hf q hq).1
  smooth_timeVec := fun e he => (P.clock e he).1
  timelike_timeVec := fun e he => (P.clock e he).2
  transform_timeVec := by
    intro e he f hf q hq i
    exact congrFun (P.transition e he f hf q hq).2 i
  spacelike_cauchySlice := by
    intro p hp
    obtain ⟨e,ok,hm,cut,pos⟩ := h.1 p hp
    exact ⟨e,(compatible_iff P).mp ok,hm,cut,pos⟩
  cauchy_property := by
    intro γ hγ
    obtain ⟨u,v,w⟩ := (curve_iff P).mp hγ
    exact h.2 γ u v w

def present (D : VacuumDevelopment4 X) : Presentation X where
  charts := D.atlas.charts
  covers := D.atlas.covers
  changes := fun e he f hf =>
    ⟨D.atlas.contDiff_transition e he f hf,D.atlas.orient_transition e he f hf⟩
  metric := D.gChart
  future := D.timeVec
  equation := by
    intro e he
    have h := D.vacuum_g e he
    have v := h.lorentzian
    exact ⟨D.smooth_g e he,fun q hq => ⟨v.symm q hq,v.det_neg q hq,v.exists_timelike q hq,
      v.spatial_posDef q hq,h.ricci_eq_zero q hq⟩⟩
  clock := fun e he => ⟨D.smooth_timeVec e he,D.timelike_timeVec e he⟩
  transition := by
    intro e he f hf q hq
    exact ⟨Matrix.ext (D.transform_g e he f hf q hq),funext (D.transform_timeVec e he f hf q hq)⟩

theorem present_cauchy (D : VacuumDevelopment4 X) : cauchy (present D) D.cauchySlice := by
  constructor
  · intro p hp
    obtain ⟨e,ok,hm,cut,pos⟩ := D.spacelike_cauchySlice p hp
    exact ⟨e,(compatible_iff (present D)).mpr ok,hm,cut,pos⟩
  intro γ h f p
  exact D.cauchy_property γ ((curve_iff (present D)).mpr ⟨h,f,p⟩)

theorem reaches_iff {S₀ : Set X} (h : cauchy P S₀) {p q : X} :
    reaches P p q ↔ HasFutureCausalCurve4 (asDevelopment P h) p q := by
  constructor
  · rintro ⟨a,b,γ,lt,ca,u,v⟩
    exact ⟨a,b,γ,lt,(piece_iff P lt.le).mp ca,u,v⟩
  rintro ⟨a,b,γ,lt,ca,u,v⟩
  exact ⟨a,b,γ,lt,(piece_iff P lt.le).mpr ca,u,v⟩

end Atlas

end TruthMines.Results.VacuumCumulativeContinuation

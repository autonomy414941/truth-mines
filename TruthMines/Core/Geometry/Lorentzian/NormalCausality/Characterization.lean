module

public import TruthMines.Core.Geometry.Lorentzian.NormalCausality.Causal

/-!
# The causal characterization of normal neighborhoods

Minguzzi, *Lorentzian causality theory* (2019), Corollary 2.10, in the
existing smooth piecewise-smooth curve convention: the relative strict
future, closed causal future (including the base point), and horismos are
exactly the actual exponential images of the base timelike cone, causal
cone, and future lightlike cone with zero, respectively. This is proved
in every genuine normal chart as above and such charts exist around
every point. All curve pieces are required to stay in that domain.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalChartAt
open CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M}
variable (N : NormalChartAt G p) (T : TimeOrientation G)

/-- The actual coordinate logarithm of a smooth piece staying in a normal
chart is smooth, lies in its tangent domain, and transports its derivative
back to the native curve velocity. -/
theorem piece_chart_data {r q : M} (c : SmoothCurvePiece I₀ r q)
    (into : MapsTo c.curve (Icc c.start c.finish) N.exp.target) :
    let x := (N.exp.symm : M → E) ∘ c.curve
    ∀ t ∈ Icc c.start c.finish, ContDiffAt ℝ ∞ x t ∧ x t ∈ N.exp.source ∧
      N.exp (x t) = c.curve t ∧ mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t) =
        curveVelocity (I := I₀) c.curve t := by
  intro x t ht
  refine ⟨contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas N.atlas (into ht)).comp t (c.smooth t ht)),
    N.exp.map_target (into ht),N.exp.right_inv (into ht),?_⟩
  exact chart_velocity N.exp.symm N.atlas (into ht) (c.smooth t ht)

/-- A genuine timelike piece within the normal region takes its base
point, or any point of the open radial future cone, into that open cone. -/
theorem timelikePieceWithin_preserves {r q : M} (h : T.TimelikePieceWithin N.exp.target r q)
    (hr : r = p ∨ T.FutureTimelikeAt p (N.exp.symm r)) :
    T.FutureTimelikeAt p (N.exp.symm q) := by
  obtain ⟨c,hc,into⟩ := h
  let x := (N.exp.symm : M → E) ∘ c.curve
  have data := N.piece_chart_data c into
  have future (t : ℝ) (ht : t ∈ Icc c.start c.finish) :
      T.FutureTimelikeAt (N.exp (x t)) (mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t)) := by
    obtain ⟨_,_,eq,vel⟩ := data t ht
    unfold TimeOrientation.FutureTimelikeAt
    rw [vel,eq]
    exact hc.2 t ht
  have start : x c.start = N.exp.symm r := congrArg (fun u : M => N.exp.symm u) c.start_eq
  have finish : x c.finish = N.exp.symm q := congrArg (fun u : M => N.exp.symm u) c.finish_eq
  rw [←finish]
  rcases hr with hr | hr
  · exact N.timelike_from_origin T c.ordered x (fun t ht => (data t ht).1)
      (fun t ht => (data t ht).2.1) future (start.trans (hr ▸ N.symm_base))
  · exact N.timelike_preserves_strict T c.ordered.le x (fun t ht => (data t ht).1)
      (fun t ht => (data t ht).2.1) future (start.symm ▸ hr)

/-- A genuine causal piece in the normal region preserves the closed
radial future cone. -/
theorem causalPieceWithin_preserves {r q : M} (h : T.CausalPieceWithin N.exp.target r q)
    (hr : G.FutureCausalAt (T.field p) (N.exp.symm r)) :
    G.FutureCausalAt (T.field p) (N.exp.symm q) := by
  obtain ⟨c,hc,into⟩ := h
  let x := (N.exp.symm : M → E) ∘ c.curve
  have data := N.piece_chart_data c into
  have future (t : ℝ) (ht : t ∈ Icc c.start c.finish) :
      G.FutureCausalAt (T.field (N.exp (x t))) (mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t)) := by
    obtain ⟨_,_,eq,vel⟩ := data t ht
    unfold LorentzianMetric.FutureCausalAt
    rw [vel,eq]
    exact (hc t ht).1
  have start : x c.start = N.exp.symm r := congrArg (fun u : M => N.exp.symm u) c.start_eq
  have finish : x c.finish = N.exp.symm q := congrArg (fun u : M => N.exp.symm u) c.finish_eq
  rw [←finish]
  exact N.causal_preserves_closed T c.ordered.le x (fun t ht => (data t ht).1)
    (fun t ht => (data t ht).2.1) future (start.symm ▸ hr)

/-- Relative chronological future is exactly the exponential image of
the strict base future timelike cone. -/
theorem chronological_iff {v : E} (hv : v ∈ N.exp.source) :
    T.ChronologicalWithin N.exp.target p (N.exp v) ↔ T.FutureTimelikeAt p v := by
  constructor
  · intro h
    have strict : ∀ q, T.ChronologicalWithin N.exp.target p q → T.FutureTimelikeAt p (N.exp.symm q) := by
      intro q hq
      induction hq with
      | single h => exact N.timelikePieceWithin_preserves T h (Or.inl rfl)
      | tail _ h ih => exact N.timelikePieceWithin_preserves T h (Or.inr ih)
    have endpoint := strict _ h
    rw [N.exp.left_inv hv] at endpoint
    exact endpoint
  · intro h
    exact Relation.TransGen.single
      ⟨N.radialPiece v hv,N.radialPiece_timelike T hv h.1 h.2,N.radialPiece_inside hv⟩

/-- Relative causal future, including the trivial path at the base, is
exactly the exponential image of the closed future causal cone. -/
theorem causal_iff {v : E} (hv : v ∈ N.exp.source) :
    T.CausalWithin N.exp.target p (N.exp v) ↔ G.FutureCausalAt (T.field p) v := by
  constructor
  · intro h
    have closed : ∀ q, Relation.ReflTransGen (T.CausalPieceWithin N.exp.target) p q →
        G.FutureCausalAt (T.field p) (N.exp.symm q) := by
      intro q hq
      induction hq with
      | refl => rw [N.symm_base]; simp [LorentzianMetric.FutureCausalAt]
      | tail _ h ih => exact N.causalPieceWithin_preserves T h ih
    have endpoint := closed _ h.2
    rw [N.exp.left_inv hv] at endpoint
    exact endpoint
  · intro h
    by_cases hz : v = 0
    · rw [hz,N.exp_zero]
      exact ⟨N.exp_target_mem,Relation.ReflTransGen.refl⟩
    exact ⟨N.exp_target_mem,Relation.ReflTransGen.single
      ⟨N.radialPiece v hv,N.radialPiece_causal T hv h hz,N.radialPiece_inside hv⟩⟩

/-- Relative horismos is exactly the exponential image of the future null
cone with the zero vector. -/
theorem horismos_iff {v : E} (hv : v ∈ N.exp.source) :
    T.HorismosWithin N.exp.target p (N.exp v) ↔
      G.FutureCausalAt (T.field p) v ∧ G.form p v v = 0 := by
  unfold TimeOrientation.HorismosWithin
  rw [N.causal_iff T hv,N.chronological_iff T hv]
  constructor
  · rintro ⟨h,notstrict⟩
    refine ⟨h,le_antisymm h.1 ?_⟩
    by_contra! neg
    have nz : v ≠ 0 := by intro hz; simp [hz] at neg
    have orient : G.form p (T.field p) v < 0 := lt_of_le_of_ne h.2
      (fun eq => (ObserverFrame.positive_perpendicular G (T.timelike p) nz eq).not_ge h.1)
    exact notstrict ⟨neg,orient⟩
  · rintro ⟨h,eq⟩
    exact ⟨h,fun strict => (ne_of_lt strict.1) eq⟩

/-- All three relative causal relations in every actual normal domain.
This is Corollary 2.10 of Minguzzi for the native curve convention. -/
theorem causal_characterization (v : E) (hv : v ∈ N.exp.source) :
    (T.ChronologicalWithin N.exp.target p (N.exp v) ↔ T.FutureTimelikeAt p v) ∧
    (T.CausalWithin N.exp.target p (N.exp v) ↔ G.FutureCausalAt (T.field p) v) ∧
    (T.HorismosWithin N.exp.target p (N.exp v) ↔
      G.FutureCausalAt (T.field p) v ∧ G.form p v v = 0) :=
  ⟨N.chronological_iff T hv,N.causal_iff T hv,N.horismos_iff T hv⟩

/-- Every point admits a genuine normal region having the three exact
local causal characterizations, with the actual affine geodesics given
by the normal chart. -/
theorem exists_causal_normal_neighborhood :
    ∃ C : NormalChartAt G p, ∀ v ∈ C.exp.source,
      (T.ChronologicalWithin C.exp.target p (C.exp v) ↔ T.FutureTimelikeAt p v) ∧
      (T.CausalWithin C.exp.target p (C.exp v) ↔ G.FutureCausalAt (T.field p) v) ∧
      (T.HorismosWithin C.exp.target p (C.exp v) ↔
        G.FutureCausalAt (T.field p) v ∧ G.form p v v = 0) := by
  obtain ⟨C⟩ := exists_normalChartAt G p
  exact ⟨C,C.causal_characterization T⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalChartAt

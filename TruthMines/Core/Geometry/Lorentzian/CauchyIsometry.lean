module

public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Cauchy surfaces under genuine time-oriented local isometries

The timelike cones, parameterized curves and both relative endpoints are transported; no separate hypothesis on the inverse map is needed.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {E H M V K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K] {L : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold L ∞ N]
  {G : LorentzianMetric I M} {H' : LorentzianMetric L N}

/-- The local isometry takes the chosen future field into the same future
timelike cone as the other field; equality of the two fields is not required. -/
def TimeOrientation.Preserves (T : TimeOrientation G) (S : TimeOrientation H')
    (e : OpenPartialHomeomorph M N) : Prop :=
  ∀ x ∈ e.source, H'.form (e x) (S.field (e x)) (mfderiv I L e x (T.field x)) < 0

private theorem inverseTangent {e : OpenPartialHomeomorph M N} (h : G.IsLocalIsometry H' e)
    {y : N} (hy : y ∈ e.target) (w : TangentSpace L y) :
    mfderiv I L e (e.symm y) (mfderiv L I e.symm y w) = w := by
  have hd : e.MDifferentiable I L :=
    ⟨h.1.mdifferentiableOn (by simp),h.2.1.mdifferentiableOn (by simp)⟩
  exact (hd.symm.mfderiv hy).left_inv w

theorem LorentzianMetric.IsLocalIsometry.inverse {e : OpenPartialHomeomorph M N}
    (h : G.IsLocalIsometry H' e) : H'.IsLocalIsometry G e.symm := by
  refine ⟨h.2.1,h.1,?_⟩
  intro y hy u v
  have eq := (h.2.2 (e.symm y) (e.map_target hy) (mfderiv L I e.symm y u) (mfderiv L I e.symm y v)).symm
  rw [inverseTangent h hy u,inverseTangent h hy v] at eq
  exact eq.trans (congrArg (fun z : N => H'.form z u v) (e.right_inv hy))

/-- Time orientation is preserved by the inverse of an orientation-preserving
local isometry. -/
theorem TimeOrientation.Preserves.inverse {T : TimeOrientation G} {S : TimeOrientation H'}
    {e : OpenPartialHomeomorph M N} (h : G.IsLocalIsometry H' e) (orient : T.Preserves S e) :
    S.Preserves T e.symm := by
  intro y hy
  have q := h.2.2 (e.symm y) (e.map_target hy) (T.field (e.symm y)) (mfderiv L I e.symm y (S.field y))
  rw [inverseTangent h hy (S.field y)] at q
  have ht := orient (e.symm y) (e.map_target hy)
  let w : V := mfderiv I L e (e.symm y) (T.field (e.symm y))
  have hh : H'.form (e (e.symm y)) (S.field (e (e.symm y))) w < 0 := ht
  have hh' : H'.form y (S.field y) w < 0 :=
    (congrArg (fun z : N => H'.form z (S.field z) w) (e.right_inv hy)).symm.trans_lt hh
  have q' : H'.form y w (S.field y) = G.form (e.symm y) (T.field (e.symm y))
      (mfderiv L I e.symm y (S.field y)) :=
    (congrArg (fun z : N => H'.form z w (S.field y)) (e.right_inv hy)).symm.trans q
  exact q'.symm.trans_lt ((H'.symmetric y w (S.field y)).trans_lt hh')

/-- The locus where an actual smooth tangent map preserves the future cone
is open in its source. Time-orienting vector fields themselves need only be
continuous, not differentiable. -/
theorem TimeOrientation.isOpen_preserving_locus (T : TimeOrientation G) (S : TimeOrientation H')
    (e : OpenPartialHomeomorph M N) (h : G.IsLocalIsometry H' e) :
    IsOpen (e.source ∩ {x | H'.form (e x) (S.field (e x)) (mfderiv I L e x (T.field x)) < 0}) := by
  let b (q : e.source) := e q.1
  have cb : Continuous b := h.1.continuousOn.restrict
  let v (q : e.source) := TotalSpace.mk' E q.1 (T.field q.1)
  have cv : Continuous v := T.continuous.comp continuous_subtype_val
  have cm : Continuous (tangentMap I L e ∘ v) := continuous_iff_continuousAt.2 fun q =>
    (((h.1.contMDiffAt (e.open_source.mem_nhds q.2)).continuousAt_tangentMap
      (x₀ := v q) (by simp)).comp cv.continuousAt)
  have continuous : Continuous (fun q : e.source => H'.form (b q) (S.field (b q))
      (mfderiv I L e q.1 (T.field q.1))) :=
    H'.toPseudoRiemannianMetric.continuous_pair cb (S.continuous.comp cb) cm
  have good := e.open_source.isOpenMap_subtype_val _ (isOpen_lt continuous (continuous_const (y := (0:ℝ))))
  convert good using 1
  ext x
  exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,fun ⟨z,hz,eq⟩ => eq ▸ ⟨z.2,hz⟩⟩

/-- One future timelike vector with future image determines the observer
orientation of a metric isometry at that point. -/
theorem TimeOrientation.preserves_at_of_one_future [FiniteDimensional ℝ V]
    (T : TimeOrientation G) (S : TimeOrientation H') (e : OpenPartialHomeomorph M N)
    (h : G.IsLocalIsometry H' e) {x : M} (hx : x ∈ e.source) (n : TangentSpace I x)
    (nt : G.form x n n < 0) (nf : G.form x (T.field x) n < 0)
    (nf' : H'.form (e x) (S.field (e x)) (mfderiv I L e x n) < 0) :
    H'.form (e x) (S.field (e x)) (mfderiv I L e x (T.field x)) < 0 := by
  let d := mfderiv I L e x
  have vn : H'.form (e x) (d n) (d n) < 0 := (h.2.2 x hx n n).trans_lt nt
  have vt : H'.form (e x) (d (T.field x)) (d (T.field x)) < 0 :=
    (h.2.2 x hx _ _).trans_lt (T.timelike x)
  have cross : H'.form (e x) (d n) (d (T.field x)) < 0 :=
    (h.2.2 x hx _ _).trans_lt ((G.symmetric x n (T.field x)).trans_lt nf)
  have ns : H'.form (e x) (d n) (S.field (e x)) < 0 := (H'.symmetric (e x) _ _).trans_lt nf'
  have nz : d (T.field x) ≠ 0 := by intro eq; simp [eq] at vt
  exact H'.pair_neg_of_future vn (S.timelike _) ns ⟨vt.le,cross.le⟩ nz
/-- Composition with a time-orientation-preserving local isometry sends a
genuine future-timelike curve to a future-timelike curve. -/
theorem TimeOrientation.IsFutureTimelikeCurveOn.map_isometry [FiniteDimensional ℝ V]
    {T : TimeOrientation G} {S : TimeOrientation H'} {e : OpenPartialHomeomorph M N}
    (h : G.IsLocalIsometry H' e) (orient : T.Preserves S e)
    {γ : ℝ → M} {J : Set ℝ} (oj : IsOpen J) (fut : T.IsFutureTimelikeCurveOn J γ)
    (into : MapsTo γ J e.source) : S.IsFutureTimelikeCurveOn J ((e : M → N) ∘ γ) := by
  refine ⟨h.1.comp fut.1 into,?_⟩
  intro t ht
  let x := γ t
  let v := curveVelocity (I := I) γ t
  let d := mfderiv I L e x
  have eq : curveVelocity (I := L) ((e : M → N) ∘ γ) t = d v := by
    exact mfderiv_comp_apply (g := (e : M → N)) (f := γ) t
      ((h.1.contMDiffAt (e.open_source.mem_nhds (into ht))).mdifferentiableAt (by simp))
      ((fut.1.contMDiffAt (oj.mem_nhds ht)).mdifferentiableAt (by simp)) (1 : ℝ)
  have vv : H'.form (e x) (d v) (d v) < 0 := (h.2.2 x (into ht) v v).trans_lt (fut.2 t ht).1
  have tt : H'.form (e x) (d (T.field x)) (d (T.field x)) < 0 :=
    (h.2.2 x (into ht) _ _).trans_lt (T.timelike x)
  have tv : H'.form (e x) (d (T.field x)) (d v) < 0 :=
    (h.2.2 x (into ht) _ _).trans_lt (fut.2 t ht).2
  have ts : H'.form (e x) (d (T.field x)) (S.field (e x)) < 0 :=
    (H'.symmetric (e x) _ _).trans_lt (orient x (into ht))
  have nz : d v ≠ 0 := by intro z; simp [z] at vv
  rw [eq]
  exact ⟨vv,H'.pair_neg_of_future tt (S.timelike (e x)) ts ⟨vv.le,tv.le⟩ nz⟩

/-- Endpoint-freeness is transported by a genuine homeomorphism of open
regions; endpoint existence is measured in the indicated region. -/
theorem EndpointFreeOn.map_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {γ : ℝ → Y} {J : Set ℝ}
    (into : MapsTo γ J e.target) (free : EndpointFreeOn γ J e.target) :
    EndpointFreeOn ((e.symm : Y → X) ∘ γ) J e.source := by
  intro x hx
  have back (l : Filter J) (lim : Tendsto (fun t : J => e.symm (γ t.1)) l (𝓝 x)) :
      Tendsto (fun t : J => γ t.1) l (𝓝 (e x)) :=
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).tendsto.comp lim).congr'
      (.of_forall fun t => e.right_inv (into t.2))
  exact ⟨fun lim => (free (e x) (e.map_source hx)).1 (back atBot lim),
    fun lim => (free (e x) (e.map_source hx)).2 (back atTop lim)⟩

/-- A smooth time-oriented local isometry transports the entire Cauchy
property to its target, for all inextendible smooth timelike curves and
without supplying a causal inverse as a hypothesis. -/
theorem TimeOrientation.IsCauchyOn.image_isometry [FiniteDimensional ℝ E]
    {T : TimeOrientation G} {S : TimeOrientation H'} {e : OpenPartialHomeomorph M N}
    (h : G.IsLocalIsometry H' e) (orient : T.Preserves S e) {A : Set M}
    (cau : T.IsCauchyOn A e.source) : S.IsCauchyOn (e '' A) e.target := by
  refine ⟨fun _ ⟨x,hx,eq⟩ => eq ▸ e.map_source (cau.1 hx),?_⟩
  intro J nj oj ord γ fut into free
  obtain ⟨r,hr,uniq⟩ := cau.2 J nj oj ord ((e.symm : N → M) ∘ γ)
    (fut.map_isometry h.inverse (orient.inverse h) oj into)
    (fun t ht => e.map_target (into ht)) (free.map_inverse e into)
  refine ⟨r,⟨hr.1,e.symm (γ r),hr.2,e.right_inv (into hr.1)⟩,?_⟩
  rintro s ⟨sj,x,xa,eq⟩
  apply uniq s
  refine ⟨sj,?_⟩
  change e.symm (γ s) ∈ A
  rw [← eq,e.left_inv (cau.1 xa)]
  exact xa

end
end TruthMines.Core.Geometry.Lorentzian

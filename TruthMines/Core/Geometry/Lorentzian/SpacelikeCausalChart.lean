module

public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
public import TruthMines.Core.Geometry.Lorentzian.NormalCoordinates
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart

/-!
# Positive chart time near a spacelike marking

The signed pairing against the true unit normal identifies the time coordinate.
Continuity of the closed future cone then gives uniform spacetime control,
including at points not on the initial hypersurface.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)
variable {m : SpacelikeMarking G X S} {u : OpenPartialHomeomorph S X}
  {e : OpenPartialHomeomorph M (ℝ × X)} {D : Set X}

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- In an embedded chart no distant pieces of the same initial surface appear.
All nearby marked points, and only those, have time zero. -/
theorem SpacelikeMarking.NormalCoordinatesOn.marked_patch (h : m.NormalCoordinatesOn u e D)
    {p : S} (hp : p ∈ u.source) (hd : u p ∈ D) :
    ∃ O : Set M, IsOpen O ∧ m.map p ∈ O ∧ O ⊆ e.source ∧
      (∀ x ∈ O, x ∈ range m.map ↔ (e x).1 = 0) ∧
      ∀ s : S, m.map s ∈ O → (e (m.map s)).2 ∈ D ∧
        mfderiv Iₚ Iₘ e.symm (e (m.map s)) ((1:ℝ), (0:X)) = m.normal s := by
  let J := u.source ∩ u ⁻¹' D
  have oj : IsOpen J := u.continuousOn.isOpen_inter_preimage u.open_source h.spatial
  obtain ⟨Q,oq,eqQ⟩ := m.embedded.isEmbedding.toIsInducing.isOpen_iff.1 oj
  have memQ (s : S) : m.map s ∈ Q ↔ s ∈ J := by change s ∈ m.map ⁻¹' Q ↔ _; rw [eqQ]
  have eqmark {s : S} (hs : s ∈ J) : m.map s ∈ e.source ∧ e (m.map s) = (0,u s) := by
    obtain ⟨_,ey,inv,_⟩ := h.slice (u s) hs.2
    rw [u.left_inv hs.1] at inv
    exact ⟨inv ▸ e.map_target ey,inv ▸ e.right_inv ey⟩
  let O := Q ∩ (e.source ∩ e ⁻¹' (Prod.snd ⁻¹' D))
  have op : IsOpen O := oq.inter (e.continuousOn.isOpen_inter_preimage e.open_source
    (h.spatial.preimage continuous_snd))
  have pj : p ∈ J := ⟨hp,hd⟩
  have po : m.map p ∈ O := ⟨(memQ p).2 pj,(eqmark pj).1,by change (e (m.map p)).2 ∈ D; rw [(eqmark pj).2]; exact hd⟩
  refine ⟨O,op,po,fun _ hx => hx.2.1,?_,?_⟩
  · intro x hx
    constructor
    · rintro ⟨s,rfl⟩
      exact congrArg Prod.fst (eqmark ((memQ s).1 hx.1)).2
    · intro zero
      have split : e x = (0,(e x).2) := Prod.ext zero rfl
      have along := (h.slice (e x).2 hx.2.2).2.2.1
      exact ⟨u.symm (e x).2,along.symm.trans ((congrArg e.symm split).symm.trans (e.left_inv hx.2.1))⟩
  · intro s hs
    have js := (memQ s).1 hs.1
    have calcJet := (h.slice (u s) js.2).2.2.2 ((1:ℝ),(0:X))
    refine ⟨hs.2.2,?_⟩
    rw [(eqmark js).2]
    let A : X →L[ℝ] V := (mfderiv Iₛ Iₘ m.map (u.symm (u s))).comp (mfderiv Iₛ Iₛ u.symm (u s))
    let n : V := m.normal (u.symm (u s))
    let B : (ℝ × X) →L[ℝ] V := mfderiv Iₚ Iₘ e.symm (0,u s)
    have jet : B (1,0) = A 0 + (1 : ℝ) • n := calcJet
    have nb : B (1,0) = n := by simpa only [map_zero,zero_add,one_smul] using jet
    exact nb.trans (congrArg (fun q : S => (m.normal q : V)) (u.left_inv js.1))

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] in
/-- At each marked point chart time is strictly positive on the native
nonzero future cone: the signed metric pairing against the unit normal
actually evaluates to minus the time component of the chart vector. -/
theorem SpacelikeMarking.NormalCoordinatesOn.future_time (h : m.NormalCoordinatesOn u e D)
    (T : TimeOrientation G) (orient : ∀ s : S, G.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    {y : X} (hy : y ∈ D) (v : ℝ × X) (nz : v ≠ 0)
    (vf : G.FutureCausalAt (T.field (e.symm (0,y))) (mfderiv Iₚ Iₘ e.symm (0,y) v)) :
    0 < v.1 := by
  let s := u.symm y
  let n : V := m.normal s
  let d : (ℝ × X) →L[ℝ] V := mfderiv Iₚ Iₘ e.symm (0,y)
  obtain ⟨_,ey,sl,j⟩ := h.slice y hy
  have de : e.MDifferentiable Iₘ Iₚ :=
    ⟨h.smooth.mdifferentiableOn (by simp),h.inverse.mdifferentiableOn (by simp)⟩
  have notzero : d v ≠ 0 := fun eq => nz ((de.symm.mfderiv_injective ey) (eq.trans d.map_zero.symm))
  have tn : G.form (e.symm (0,y)) n n < 0 := by
    rw [show G.form (e.symm (0,y)) n n = G.form (m.map s) n n from congrArg (fun q : M => G.form q n n) sl]
    exact (m.unit s).trans_lt (by norm_num)
  have fn : G.form (e.symm (0,y)) (T.field (e.symm (0,y))) n < 0 :=
    (congrArg (fun q : M => G.form q (T.field q) n) sl).trans_lt (orient s)
  have neg := G.pair_neg_of_future (T.timelike _) tn fn vf notzero
  have signed : G.form (m.map s) n (d v) = -v.1 := by
    change G.form (m.map (u.symm y)) (m.normal (u.symm y)) (mfderiv Iₚ Iₘ e.symm (0,y) v) = _
    rw [j v,map_add,map_smul,m.orth,m.unit]
    simp
  have id := congrArg (fun q : M => G.form q n (d v)) sl
  exact neg_lt_zero.1 ((id.trans signed).symm.trans_lt neg)

omit [CompleteSpace X] [CompleteSpace V] in
/-- Quantitative, oriented bound on the actual chart velocity in a whole
neighborhood, not only along the initial hypersurface. -/
theorem SpacelikeMarking.NormalCoordinatesOn.cone_near (h : m.NormalCoordinatesOn u e D)
    (T : TimeOrientation G) (orient : ∀ s : S, G.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    {y : X} (hy : y ∈ D) :
    ∃ U : Set (ℝ × X), IsOpen U ∧ (0,y) ∈ U ∧ U ⊆ e.target ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ e.source, e x ∈ U → ∀ w : TangentSpace Iₘ x, G.form x w w < 0 → G.form x (T.field x) w < 0 →
        0 < (mfderiv Iₘ Iₚ e x w).1 ∧ ‖(mfderiv Iₘ Iₚ e x w).2‖ ≤ c * (mfderiv Iₘ Iₚ e x w).1 := by
  obtain ⟨U,ou,pt,ut,c,hc,sp⟩ := T.chart_cone_speed e h.inverse (h.slice y hy).2.1
    (ContinuousLinearMap.fst ℝ ℝ X) (fun v nz cone => h.future_time T orient hy v nz cone)
  refine ⟨U,ou,pt,ut,c,hc,?_⟩
  intro x hx xU w timelike future
  have de : e.MDifferentiable Iₘ Iₚ :=
    ⟨h.smooth.mdifferentiableOn (by simp),h.inverse.mdifferentiableOn (by simp)⟩
  let z : ℝ × X := mfderiv Iₘ Iₚ e x w
  have nonzero : w ≠ 0 := by intro eq; simp [eq] at timelike
  have zn : z ≠ 0 := fun eq => nonzero ((de.mfderiv_injective hx) (eq.trans (map_zero _).symm))
  have cancel : mfderiv Iₚ Iₘ e.symm (e x) z = w := (de.mfderiv hx).left_inv w
  have fut : G.FutureCausalAt (T.field (e.symm (e x))) (mfderiv Iₚ Iₘ e.symm (e x) z) := by
    let v : V := w
    rw [cancel]
    exact (congrArg (fun q : M => G.FutureCausalAt (T.field q) v) (e.left_inv hx)).mpr ⟨timelike.le,future.le⟩
  have estimate : ‖z‖ ≤ c * z.1 := sp (e x) xU z fut
  exact ⟨pos_of_mul_pos_right ((norm_pos_iff.2 zn).trans_le estimate) hc.le,(norm_snd_le z).trans estimate⟩

end
end TruthMines.Core.Geometry.Lorentzian

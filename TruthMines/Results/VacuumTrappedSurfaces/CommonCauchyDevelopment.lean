module

public import TruthMines.Core.Geometry.Lorentzian.CauchyHypersurface
public import TruthMines.Core.Geometry.Lorentzian.CauchyIsometry
public import TruthMines.Results.VacuumTrappedSurfaces.WholeMarkedGeometricUniqueness

/-!
# A common Cauchy development of two marked vacuum spacetimes

This is the common-development half of Sbierski, *On the existence of a
maximal Cauchy development for the Einstein equations*, Theorem 2.6. Starting
from two actual smooth time-oriented Ricci-flat spacetimes with the same
marked initial geometry, find one isometry of whole open neighborhoods in
which the markings are genuine Cauchy surfaces. The neighborhoods can lie
inside arbitrary prescribed open neighborhoods in both spacetimes.
This does not assert a maximal development or existence from arbitrary data.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
noncomputable section
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M N : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {H : LorentzianMetric I₄ N}

/-- Intrinsic geometric uniqueness on a common Cauchy development of the
entire data surface. The one isometry preserves the marked embedding, chosen
normal and time orientation; its source and target satisfy the unrestricted
smooth-timelike-curve Cauchy criterion, and the comparison is still unique
as a germ along the whole marking. -/
theorem common_marked_vacuum_cauchy_development
    [SecondCountableTopology M] [T2Space M] [Nonempty M]
    [SecondCountableTopology N] [T2Space N] [Nonempty N]
    (m : SpacelikeMarking G S) (n : SpacelikeMarking H S)
    (tg : TimeOrientation G) (th : TimeOrientation H)
    (fm : ∀ s : S, G.form (m.map s) (tg.field (m.map s)) (m.normal s) < 0)
    (fn : ∀ s : S, H.form (n.map s) (th.field (n.map s)) (n.normal s) < 0)
    (vg : G.IsVacuum) (vh : H.IsVacuum)
    (first : ∀ s : S, ∀ v w : TangentSpace I₃ s,
      G.sliceFlat I₃ m.map s v w = H.sliceFlat I₃ n.map s v w)
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (km : m.HasSecondForm K) (kn : n.HasSecondForm K)
    {P : Set M} (op : IsOpen P) (pm : range m.map ⊆ P)
    {Q : Set N} (oq : IsOpen Q) (qn : range n.map ⊆ Q) :
    ∃ F : OpenPartialHomeomorph M N, F.source ⊆ P ∧ F.target ⊆ Q ∧
      G.IsLocalIsometry H F ∧ tg.Preserves th F ∧ (∀ p, PreservesMarkingAt m n F p) ∧
      (ConnectedSpace S → IsConnected F.source ∧ IsConnected F.target) ∧
      tg.IsCauchyOn (range m.map) F.source ∧ th.IsCauchyOn (range n.map) F.target ∧
      ∀ D : OpenPartialHomeomorph M N, range m.map ⊆ D.source → G.IsLocalIsometry H D →
        (∀ p, PreservesMarkingAt m n D p) → ∃ U : Set M, IsOpen U ∧ range m.map ⊆ U ∧
          U ⊆ F.source ∩ D.source ∧ EqOn (F : M → N) (D : M → N) U := by
  obtain ⟨E,ms,_,iso,mark,unique⟩ := marked_vacuum_developments_isometric_near_initial_surface
    m n vg vh first K km kn
  have point (s : S) : E (m.map s) = n.map s := (mark s).1.self_of_nhds
  let O := E.source ∩ {x | H.form (E x) (th.field (E x)) (mfderiv I₄ I₄ E x (tg.field x)) < 0}
  have oO : IsOpen O := tg.isOpen_preserving_locus th E iso
  have mo : range m.map ⊆ O := by
    rintro _ ⟨s,rfl⟩
    have src := ms (mem_range_self s)
    let normal : Vec4 := n.normal s
    have jet : (mfderiv I₄ I₄ E (m.map s) (m.normal s) : Vec4) = normal :=
      congrArg (fun z : TangentBundle I₄ N => (z.2 : Vec4)) (mark s).2.self_of_nhds
    have nt : H.form (E (m.map s)) (th.field (E (m.map s)))
        (mfderiv I₄ I₄ E (m.map s) (m.normal s)) < 0 := by
      rw [jet]
      exact (congrArg (fun z : N => H.form z (th.field z) normal) (point s)).trans_lt (fn s)
    exact ⟨src,tg.preserves_at_of_one_future th E iso src (m.normal s)
      ((m.unit s).trans_lt (by norm_num)) (fm s) nt⟩
  let B := (O ∩ P) ∩ (E.source ∩ E ⁻¹' Q)
  have oB : IsOpen B := (oO.inter op).inter (E.continuousOn.isOpen_inter_preimage E.open_source oq)
  have bm : range m.map ⊆ B := by
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨mo (mem_range_self s),pm (mem_range_self s)⟩,ms (mem_range_self s),
      by change E (m.map s) ∈ Q; rw [point]; exact qn (mem_range_self s)⟩
  obtain ⟨W,oW,mW,wB,conW,cauchy⟩ := m.exists_cauchy_neighborhood tg
    splitChart.symm.toLinearEquiv.finrank_eq fm oB bm
  let F := E.restrOpen W oW
  have domain : F.source = W := inter_eq_right.2 fun x hx => (wB hx).2.1
  have fc : tg.IsCauchyOn (range m.map) F.source := domain.symm ▸ cauchy
  have fs : G.IsLocalIsometry H F :=
    ⟨iso.1.mono (fun _ h => h.1),iso.2.1.mono (fun _ h => h.1),fun x hx => iso.2.2 x hx.1⟩
  have orientation : tg.Preserves th F := fun _ hx => (wB hx.2).1.1.2
  have images : F '' range m.map = range n.map := by
    ext y; constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨s,(point s).symm⟩
    · rintro ⟨s,rfl⟩
      exact ⟨m.map s,mem_range_self _,point s⟩
  have dest : th.IsCauchyOn (range n.map) F.target := images ▸ fc.image_isometry fs orientation
  have conn (cs : ConnectedSpace S) : IsConnected F.source ∧ IsConnected F.target := by
    have sc : IsConnected F.source := domain.symm ▸ conW cs
    exact ⟨sc,F.image_source_eq_target ▸ sc.image F F.continuousOn⟩
  refine ⟨F,fun _ hx => (wB hx.2).1.2,?_,fs,orientation,mark,conn,fc,dest,?_⟩
  · intro y hy
    have em : E.symm y ∈ W := hy.2
    exact (E.right_inv hy.1) ▸ (wB em).2.2
  · intro D dsrc diso dm
    obtain ⟨U,ou,mu,us,eq⟩ := unique D dsrc diso dm
    exact ⟨U ∩ W,ou.inter oW,fun _ hx => ⟨mu hx,mW hx⟩,
      fun x hx => ⟨domain.symm ▸ hx.2,(us hx.1).2⟩,fun _ hx => eq hx.1⟩
end
end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment

module

public import TruthMines.VacuumApparentHorizonPenrose.OutermostMOTSFoliation
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Weak outer boundaries relative to a selected end

Here the exterior is an open connected domain containing the selected
asymptotic end, as in Mars, §3. The interior is its entire complement in
the punctured manifold. Only local defining functions are used. Nothing is
prescribed about the location of the other end. The more general support
comparison from MaximumPrinciple applies to every such interior.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-- Closed side of a compact, locally defined C² weak outer boundary.
    Connected open sets in Euclidean space are path connected. -/
structure SelectedEndRegion (g k : Sym2Field3) (D : Set Vec3) : Prop where
  subset : D ⊆ puncturedSpace3
  exterior_open : IsOpen (puncturedSpace3 \ D)
  exterior_connected : IsConnected (puncturedSpace3 \ D)
  outer_end : ∃ r : ℝ, 0 < r ∧ ∀ x : Vec3, r ≤ ‖x‖ → x ∈ puncturedSpace3 \ D
  compact : IsCompact (puncturedSpace3 ∩ frontier D)
  nonempty : (puncturedSpace3 ∩ frontier D).Nonempty
  boundary : ∀ x ∈ puncturedSpace3 ∩ frontier D,
    ∃ F : Vec3 → ℝ, ContDiffAt ℝ 2 F x ∧ F x = 0 ∧
      (∑ i : Fin 3, (pderiv3 i F x) ^ 2) ≠ 0 ∧
      (∀ᶠ z in 𝓝 x, z ∈ D ↔ F z ≤ 0) ∧ futureOuterExpansion3 g k F x ≤ 0

def selectedTrappedRegion (g k : Sym2Field3) : Set Vec3 :=
  ⋃ (D : Set Vec3) (_ : SelectedEndRegion g k D), D

lemma SelectedEndRegion.weak {g k : Sym2Field3} {D : Set Vec3}
    (h : SelectedEndRegion g k D) : WeakOuterDomain g k D := by
  refine ⟨h.subset,?_,?_,?_⟩
  · intro A hA ha
    have he : A ∩ D = A \ (puncturedSpace3 \ D) := by
      ext x
      exact ⟨fun hx => ⟨hx.1,fun hn => hn.2 hx.2⟩,
        fun hx => ⟨hx.1,Classical.byContradiction fun hn => hx.2 ⟨ha hx.1, hn⟩⟩⟩
    rw [he]
    exact hA.sdiff h.exterior_open
  · obtain ⟨r,_,hr⟩ := h.outer_end
    exact ⟨r,fun x hx => lt_of_not_ge fun hn => (hr x hn).2 hx⟩
  · intro x hx
    by_cases hi : D ∈ 𝓝 x
    · exact Or.inl hi
    have hf : x ∈ puncturedSpace3 ∩ frontier D :=
      ⟨h.subset hx,subset_closure hx,fun he => hi (mem_interior_iff_mem_nhds.mp he)⟩
    obtain ⟨F,hd,he,hr,hl,hθ⟩ := h.boundary x hf
    refine Or.inr ⟨F,hd,hr,hθ,?_⟩
    filter_upwards [hl] with z hz hle
    exact hz.mpr (hle.trans he.le)

lemma selected_closedSide {g k : Sym2Field3} {S : BoundingSurfaceP3}
    (hw : IsWeaklyFutureOuterTrappedP3 g k S) (hp : IsPathConnected S.exteriorRegion) :
    SelectedEndRegion g k (closedSide S) := by
  have he : puncturedSpace3 \ closedSide S = S.exteriorRegion := by
    ext x
    exact ⟨fun hx => ⟨hx.1,lt_of_not_ge fun hn => hx.2 ⟨hx.1,hn⟩⟩,
      fun hx => ⟨hx.1,fun hn => not_lt_of_ge (show S.definingFn x ≤ 0 from hn.2) hx.2⟩⟩
  refine ⟨inter_subset_left, he.symm ▸ isOpen_boundingSurface_exteriorRegion S,
    he.symm ▸ hp.isConnected,?_,?_,?_,?_⟩
  · rw [he]
    obtain ⟨r,hr,hs⟩ := S.outer_end_pos
    exact ⟨r,hr,fun x hx => ⟨norm_pos_iff.mp (hr.trans_le hx),hs x hx⟩⟩
  · rw [← frontier_closedSide]
    exact S.compact_carrier
  · rw [← frontier_closedSide]
    exact S.nonempty_carrier
  · rw [← frontier_closedSide]
    intro x hx
    have hn := isOpen_puncturedSpace3.mem_nhds (S.subset_punctured hx)
    refine ⟨S.definingFn,S.contDiffOn_definingFn.contDiffAt hn,hx,S.regular_carrier x hx,?_,
      hw x hx⟩
    filter_upwards [hn] with z hz
    exact ⟨fun hs => hs.2, fun hle => ⟨hz,hle⟩⟩

namespace SolvesAxGraph

variable {f : ℝ → ℝ} (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds)

include hf hc in
private lemma piece {J : Set ℝ} (hJ : IsPathConnected J) :
    IsPathConnected {x : Vec3 | x ≠ 0 ∧ axLevel f x ∈ J} := by
  let U := Metric.sphere (0 : Vec3) 1
  let r : ℝ × Vec3 → ℝ := fun p => isoRadiusOfRho axCScale axR (p.1 + f (p.2 2))
  let Φ : ℝ × Vec3 → Vec3 := fun p => r p • p.2
  have hr := ax_admissible hc
  have hn : ∀ w ∈ U, ‖w‖ = 1 := by
    intro w hw
    simpa [U, Metric.mem_sphere,dist_zero_right] using hw
  have hw : MapsTo (fun p : ℝ × Vec3 => p.2 2) (J ×ˢ U) (Ioo (-9 / 8) (9 / 8)) := by
    intro p hp
    exact unit_mem_window (abs_le.mp ((abs_coord_le_norm3 p.2 2).trans_eq (hn _ hp.2)))
  have ht : Continuous (fun p : ℝ × Vec3 => p.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp continuous_snd
  have hR : ContinuousOn r (J ×ˢ U) :=
    (contDiff_isoRadiusOfRho axCScale hr).continuous.comp_continuousOn
      (continuous_fst.continuousOn.add (hf.c2.continuousOn.comp ht.continuousOn hw))
  have hΦ : ContinuousOn Φ (J ×ˢ U) := hR.smul continuous_snd.continuousOn
  have hs : IsPathConnected U :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp [Vec3]) _ zero_le_one
  have he : Φ '' (J ×ˢ U) = {x : Vec3 | x ≠ 0 ∧ axLevel f x ∈ J} := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hp0 : 0 < r p := isoRadiusOfRho_pos axCScale_pos axR _
      have hnorm : ‖Φ p‖ = r p := by
        dsimp [Φ]
        rw [norm_smul,hn _ hp.2,Real.norm_eq_abs,abs_of_pos hp0,mul_one]
      have hne : Φ p ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hp0)
      have hcos : polarCos3 (Φ p) = p.2 2 := by
        unfold polarCos3
        rw [hnorm]
        change r p * p.2 2 / r p = _
        exact mul_div_cancel_left₀ _ hp0.ne'
      refine ⟨hne,?_⟩
      unfold axLevel
      rw [axisymmetricDefiningFn_of_ne_zero _ _ _ hne,hnorm,hcos]
      unfold r
      rw [isoRhoOfRadius_isoRadiusOfRho axCScale_pos hr,add_sub_cancel_right]
      exact hp.1
    · rintro ⟨hne,hx⟩
      have hu : 0 < ‖x‖ := norm_pos_iff.mpr hne
      let w : Vec3 := ‖x‖⁻¹ • x
      have hwu : w ∈ U := by
        rw [show U = Metric.sphere (0 : Vec3) 1 from rfl,Metric.mem_sphere,dist_zero_right]
        dsimp [w]
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']
      refine ⟨(axLevel f x,w),⟨hx,hwu⟩,?_⟩
      have hw2 : w 2 = polarCos3 x := by dsimp [w,polarCos3]; ring
      have hrad : r (axLevel f x,w) = ‖x‖ := by
        dsimp [r,axLevel]
        rw [axisymmetricDefiningFn_of_ne_zero _ _ _ hne,hw2,sub_add_cancel,
          isoRadiusOfRho_isoRhoOfRadius axCScale_pos hr hu]
      change r (axLevel f x,w) • w = x
      rw [hrad]
      dsimp [w]
      rw [smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
  rw [← he]
  exact (hJ.prod hs).image' hΦ

include hf hc in
lemma paths :
    IsPathConnected (hf.surface hc).carrier ∧ IsPathConnected (hf.surface hc).exteriorRegion := by
  constructor
  · have he : (hf.surface hc).carrier = {x : Vec3 | x ≠ 0 ∧ axLevel f x ∈ ({0} : Set ℝ)} := by
      ext x
      exact ⟨fun hx => ⟨(hf.surface hc).subset_punctured hx,hx⟩,fun hx => hx.2⟩
    rw [he]
    exact hf.piece hc (isPathConnected_singleton 0)
  · exact hf.piece hc ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPathConnected ⟨1,zero_lt_one⟩)

include hf hc in
theorem selected (hg : AxisymmetricGraphBounds) :
    IsPathConnected (hf.surface hc).carrier ∧
    SelectedEndRegion axMetric axTensor (closedSide (hf.surface hc)) ∧
    selectedTrappedRegion axMetric axTensor = closedSide (hf.surface hc) ∧
    (hf.surface hc).carrier = puncturedSpace3 ∩ frontier (selectedTrappedRegion axMetric axTensor) := by
  obtain ⟨hp,he⟩ := hf.paths hc
  have hs := selected_closedSide
    (show IsWeaklyFutureOuterTrappedP3 axMetric axTensor (hf.surface hc)
      from fun x hx => (hf.mots hc x hx).le) he
  have htr : selectedTrappedRegion axMetric axTensor = closedSide (hf.surface hc) := by
    unfold selectedTrappedRegion
    exact Subset.antisymm (iUnion₂_subset fun D hD => hf.confinement hc hg D hD.weak)
      (fun _ hx => mem_iUnion₂.mpr ⟨_,hs,hx⟩)
  exact ⟨hp,hs,htr,by rw [htr,frontier_closedSide]⟩

end SolvesAxGraph


end TruthMines.VacuumApparentHorizonPenrose

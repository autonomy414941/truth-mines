module

public import TruthMines.Topology.ContinuousExtensions.Statement
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.PartitionOfUnity

/-!
# Proof of Dugundji's Simultaneous Linear and Isometric Extension Theorems

Constructs the Dugundji extension operator via a locally finite partition of unity on `Aᶜ`
subordinate to the open ball covering `{B(u, infDist(u, A) / 3) | u ∈ Aᶜ}`, proving:
- `dugundji_simultaneous_linear_extension_proof` (Dugundji 1951, Theorems 4.1 & 5.1), and
- `dugundji_isometric_linear_extension_proof` (Dugundji 1951, Theorems 4.1 & 5.1).
-/

set_option autoImplicit false

open scoped BoundedContinuousFunction Topology

namespace TruthMines.Topology.ContinuousExtensions.Proof

universe u v

private lemma dugundji_metric_simultaneous_linear_extension
    {X : Type u} [MetricSpace X]
    {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    ∃ Φ : C(A, E) →ₗ[ℝ] C(X, E),
      (∀ (f : C(A, E)) (a : A), Φ f a.1 = f a) ∧
      (∀ f : C(A, E), Set.range (Φ f) ⊆ convexHull ℝ (Set.range f)) := by
  classical
  let U : Set X := Aᶜ
  have hinfPos : ∀ y : U, 0 < Metric.infDist y.1 A := fun y =>
    (Metric.infDist_pos_iff_notMem_closure hAne).mp (by rw [hA.closure_eq]; exact y.2)
  let V : U → Set U := fun y => Subtype.val ⁻¹' Metric.ball y.1 (Metric.infDist y.1 A / 3)
  have hV_open : ∀ y : U, IsOpen (V y) := fun y =>
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hV_cover : (Set.univ : Set U) ⊆ ⋃ y : U, V y := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    show y.1 ∈ Metric.ball y.1 (Metric.infDist y.1 A / 3)
    rw [Metric.mem_ball, dist_self]
    linarith [hinfPos y]
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate (X := U) isClosed_univ V hV_open hV_cover
  have ha_exists : ∀ y : U, ∃ a : A, dist y.1 a.1 < 2 * Metric.infDist y.1 A := by
    intro y
    have hlt : Metric.infDist y.1 A < 2 * Metric.infDist y.1 A := by linarith [hinfPos y]
    obtain ⟨a, haA, hda⟩ := (Metric.infDist_lt_iff hAne).mp hlt
    exact ⟨⟨a, haA⟩, hda⟩
  choose a ha using ha_exists
  let rawExt : C(A, E) → X → E := fun f x =>
    if hx : x ∈ A then f ⟨x, hx⟩ else ∑ᶠ y : U, φ y ⟨x, hx⟩ • f (a y)
  have hrawExt_mem : ∀ (f : C(A, E)) (x : X),
      rawExt f x ∈ convexHull ℝ (Set.range f) := by
    intro f x
    by_cases hx : x ∈ A
    · simp only [rawExt, hx, ↓reduceDIte]
      exact subset_convexHull ℝ (Set.range f) ⟨⟨x, hx⟩, rfl⟩
    · simp only [rawExt, hx, ↓reduceDIte]
      exact φ.finsum_smul_mem_convex (g := fun y _ => f (a y)) (Set.mem_univ (⟨x, hx⟩ : U))
        (fun y _ => subset_convexHull ℝ (Set.range f) ⟨a y, rfl⟩)
        (convex_convexHull ℝ (Set.range f))
  have hrawExt_cont : ∀ f : C(A, E), Continuous (rawExt f) := by
    intro f
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ A
    · rw [ContinuousAt, show rawExt f x₀ = f ⟨x₀, hx₀⟩ by simp [rawExt, hx₀]]
      rw [(LocallyConvexSpace.convex_basis (𝕜 := ℝ) (f ⟨x₀, hx₀⟩)).tendsto_right_iff]
      intro W ⟨hW_nhds, hW_conv⟩
      have hf_nhds : f ⁻¹' W ∈ 𝓝 (⟨x₀, hx₀⟩ : A) := f.continuous.continuousAt hW_nhds
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hf_nhds
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x₀ (by positivity : 0 < δ / 6)) ?_
      intro x hx_ball
      rw [Metric.mem_ball] at hx_ball
      by_cases hx : x ∈ A
      · simp only [Set.mem_ofPred_eq, id_eq, rawExt, hx, ↓reduceDIte]
        have hx_sub : (⟨x, hx⟩ : A) ∈ Metric.ball (⟨x₀, hx₀⟩ : A) δ := by
          rw [Metric.mem_ball, Subtype.dist_eq]
          linarith
        exact hδ hx_sub
      · simp only [Set.mem_ofPred_eq, id_eq, rawExt, hx, ↓reduceDIte]
        refine φ.finsum_smul_mem_convex (g := fun y _ => f (a y)) (Set.mem_univ (⟨x, hx⟩ : U)) ?_ hW_conv
        intro y hy
        have hy_ball : (⟨x, hx⟩ : U) ∈ V y := hφ y (subset_closure hy)
        have hxy : dist x y.1 < Metric.infDist y.1 A / 3 := hy_ball
        have hinf_le : Metric.infDist y.1 A ≤ dist y.1 x₀ :=
          Metric.infDist_le_dist_of_mem hx₀
        have htri1 : dist y.1 x₀ ≤ dist y.1 x + dist x x₀ := dist_triangle y.1 x x₀
        have hinf_bound : Metric.infDist y.1 A < (3 / 2 : ℝ) * dist x x₀ := by
          rw [dist_comm] at hxy
          linarith
        have hdist_ay : dist (a y).1 x₀ < δ := by
          have h1 : dist (a y).1 x₀ ≤ dist (a y).1 y.1 + dist y.1 x₀ := dist_triangle _ _ _
          have h2 : dist (a y).1 y.1 < 2 * Metric.infDist y.1 A := by
            rw [dist_comm]
            exact ha y
          rw [dist_comm] at hxy
          linarith
        have hay_sub : a y ∈ Metric.ball (⟨x₀, hx₀⟩ : A) δ := by
          rw [Metric.mem_ball, Subtype.dist_eq]
          exact hdist_ay
        exact hδ hay_sub
    · have hU_cont : Continuous (fun y : U => ∑ᶠ z : U, φ z y • f (a z)) :=
        hφ.continuous_finsum_smul hV_open (fun _ => continuousOn_const)
      have hU_on : ContinuousOn (rawExt f) U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : U.domRestrict (rawExt f) = fun y : U => ∑ᶠ z : U, φ z y • f (a z) := by
          funext y
          have hy : y.1 ∉ A := y.2
          simp [rawExt, hy]
        rw [heq]
        exact hU_cont
      exact hU_on.continuousAt (hA.isOpen_compl.mem_nhds hx₀)
  let extMap : C(A, E) → C(X, E) := fun f => ⟨rawExt f, hrawExt_cont f⟩
  have hext_add : ∀ f g : C(A, E), extMap (f + g) = extMap f + extMap g := by
    intro f g
    ext x
    by_cases hx : x ∈ A
    · simp [extMap, rawExt, hx]
    · simp only [extMap, ContinuousMap.coe_mk, ContinuousMap.add_apply, rawExt, hx, ↓reduceDIte]
      have hfin : (Function.support fun y : U => φ y ⟨x, hx⟩).Finite :=
        φ.locallyFinite.point_finite ⟨x, hx⟩
      have hfin_f : (Function.support fun y : U => φ y ⟨x, hx⟩ • f (a y)).Finite :=
        hfin.subset (fun y hy => fun h0 => hy (by simp [h0]))
      have hfin_g : (Function.support fun y : U => φ y ⟨x, hx⟩ • g (a y)).Finite :=
        hfin.subset (fun y hy => fun h0 => hy (by simp [h0]))
      simp_rw [smul_add]
      exact finsum_add_distrib hfin_f hfin_g
  have hext_smul : ∀ (c : ℝ) (f : C(A, E)), extMap (c • f) = c • extMap f := by
    intro c f
    ext x
    by_cases hx : x ∈ A
    · simp [extMap, rawExt, hx]
    · simp only [extMap, ContinuousMap.coe_mk, ContinuousMap.smul_apply, rawExt, hx, ↓reduceDIte]
      simp_rw [smul_comm (φ _ ⟨x, hx⟩) c]
      exact (smul_finsum c (fun y : U => φ y ⟨x, hx⟩ • f (a y))).symm
  refine ⟨{ toFun := extMap, map_add' := hext_add, map_smul' := hext_smul }, ?_, ?_⟩
  · intro f b
    simp [extMap, rawExt, b.2]
  · intro f y ⟨x, hx⟩
    rw [← hx]
    exact hrawExt_mem f x

public theorem dugundji_simultaneous_linear_extension_proof :
    Claim.dugundji_simultaneous_linear_extension := by
  intro X _ _ A hA hAne E _ _ _ _ _ _
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact dugundji_metric_simultaneous_linear_extension hA hAne

public theorem dugundji_isometric_linear_extension_proof :
    Claim.dugundji_isometric_linear_extension := by
  intro X _ _ A hA hAne E _ _
  obtain ⟨Φ, hΦ_ext, hΦ_hull⟩ := dugundji_simultaneous_linear_extension_proof (E := E) hA hAne
  have hbound : ∀ (f : A →ᵇ E) (x : X), ‖Φ f.toContinuousMap x‖ ≤ ‖f‖ := by
    intro f x
    have hsub : Set.range f.toContinuousMap ⊆ Metric.closedBall (0 : E) ‖f‖ := by
      rintro y ⟨a, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact BoundedContinuousFunction.norm_coe_le_norm f a
    have hmem : Φ f.toContinuousMap x ∈ Metric.closedBall (0 : E) ‖f‖ :=
      convexHull_min hsub (convex_closedBall (0 : E) ‖f‖)
        (hΦ_hull f.toContinuousMap ⟨x, rfl⟩)
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  let toBCF : (A →ᵇ E) → (X →ᵇ E) := fun f =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (Φ f.toContinuousMap) (Φ f.toContinuousMap).continuous ‖f‖ (hbound f)
  have htoBCF_coe : ∀ (f : A →ᵇ E) (x : X), toBCF f x = Φ f.toContinuousMap x := fun _ _ => rfl
  let Ψ : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E) :=
    { toFun := toBCF
      map_add' := fun f g => by
        ext x
        rw [BoundedContinuousFunction.add_apply, htoBCF_coe, htoBCF_coe, htoBCF_coe]
        have hfg : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl
        rw [hfg, map_add, ContinuousMap.add_apply]
      map_smul' := fun c f => by
        ext x
        rw [BoundedContinuousFunction.smul_apply, htoBCF_coe, htoBCF_coe, RingHom.id_apply]
        have hcf : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
        rw [hcf, map_smul, ContinuousMap.smul_apply]
      norm_map' := fun f => by
        apply le_antisymm
        · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (hbound f)
        · refine (BoundedContinuousFunction.norm_le (norm_nonneg (toBCF f))).mpr fun a => ?_
          change ‖f.toContinuousMap a‖ ≤ ‖toBCF f‖
          rw [← hΦ_ext f.toContinuousMap a]
          exact BoundedContinuousFunction.norm_coe_le_norm (toBCF f) a.1 }
  refine ⟨Ψ, ?_, ?_⟩
  · intro f a
    exact hΦ_ext f.toContinuousMap a
  · intro f
    exact hΦ_hull f.toContinuousMap

end TruthMines.Topology.ContinuousExtensions.Proof

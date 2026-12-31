module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Holomorphic maps of complex tori

A holomorphic map from a compact complex torus to a discrete complex
lattice quotient is the translation by its value at the origin of a
unique lattice-preserving complex-linear lift. Conversely, for two
discrete lattice quotients every such translation and lift descend
to a unique holomorphic map, without a compactness assumption.
The forward proof uses the periodic derivative of a covering lift
and Liouville's theorem.

Reference: Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 1, §2.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

variable {V W : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [NormedSpace ℂ V] [NormedSpace ℂ W] [FiniteDimensional ℝ V] in
private theorem lattice_valued_const {K : Submodule ℤ W} [DiscreteTopology K]
    {g : V → W} (hg : Continuous g) (hK : ∀ x, g x ∈ K) (x : V) : g x = g 0 := by
  let δ : V → K := fun y => ⟨g y, hK y⟩
  have hδ : Continuous δ := hg.subtype_mk _
  have hδ' : IsLocallyConstant δ := fun s => (isOpen_discrete s).preimage hδ
  exact congrArg Subtype.val (hδ'.apply_eq_of_preconnectedSpace x 0)

private theorem affine_of_lattice_periodic_derivative
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Submodule ℤ W) [DiscreteTopology K] {g : V → W}
    (hg : ContDiff ℂ ω g) (hperiod : ∀ x w : V, w ∈ L → g (x + w) - g x ∈ K) :
    ∃ A : V →L[ℂ] W, (∀ w ∈ L, A w ∈ K) ∧ ∀ x, g x = g 0 + A x := by
  have hshift (w : V) (hw : w ∈ L) (x : V) : g (x + w) = g x + (g w - g 0) := by
    have h := lattice_valued_const (K := K) (g := fun y => g (y + w) - g y)
      ((hg.continuous.comp (continuous_id.add continuous_const)).sub hg.continuous)
      (fun y => hperiod y w hw) x
    rw [zero_add] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hd : Differentiable ℂ g := hg.differentiable (by simp)
  have hdper (x w : V) (hw : w ∈ L) : fderiv ℂ g (x + w) = fderiv ℂ g x := by
    have h₁ : HasFDerivAt (fun y => g (y + w)) (fderiv ℂ g (x + w)) x := by
      simpa [Function.comp_def] using
        ((hd (x + w)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const w))
    have h₂ := (hd x).hasFDerivAt.add_const (g w - g 0)
    rw [show (fun y => g (y + w)) = (fun y => g y + (g w - g 0)) from funext (hshift w hw)] at h₁
    exact h₁.unique h₂
  have hD : ContDiff ℂ 1 (fderiv ℂ g) := hg.fderiv_right (by simp)
  have hcompact := IsZLattice.isCompact_range_of_periodic L (fderiv ℂ g) hD.continuous hdper
  let A := fderiv ℂ g 0
  have hA (x : V) : fderiv ℂ g x = A :=
    (hD.differentiable one_ne_zero).apply_eq_apply_of_bounded hcompact.isBounded x 0
  have hzero (x : V) : HasFDerivAt (fun y : V => g y - A y) (0 : V →L[ℂ] W) x := by
    have h := (hd x).hasFDerivAt.sub (A.hasFDerivAt : HasFDerivAt (fun y : V => A y) A x)
    rw [hA x, sub_self] at h
    exact h
  have haff (x : V) : g x = g 0 + A x := by
    have hc := is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun y : V => g y - A y)
      (fun y => (hzero y).differentiableAt)
      (fun y => (hzero y).fderiv) x 0
    have hc' : g x - A x = g 0 := by simpa only [map_zero, sub_zero] using hc
    exact sub_eq_iff_eq_add.mp hc'
  refine ⟨A, ?_, haff⟩
  intro w hw
  have h := hperiod 0 w hw
  simpa only [zero_add, haff w, add_sub_cancel_left] using h

@[expose] public section

/-- Any analytic map between genuine complex tori is an affine map of the
underlying vector spaces modulo the lattices. Its linear part is unique. -/
theorem torus_analytic_affine
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Submodule ℤ W) [DiscreteTopology K]
    (f : ComplexTorus L → ComplexTorus K)
    (hf : let _ := torusChartedSpace L; let _ := torusChartedSpace K
      ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, W) ω f) :
    ∃! A : V →L[ℂ] W, (∀ w ∈ L, A w ∈ K) ∧
      ∀ x, f (QuotientAddGroup.mk x) = f 0 + QuotientAddGroup.mk (A x) := by
  let _ := torusChartedSpace L
  let _ := torusChartedSpace K
  let _ : LocallyPathConnectedSpace V := .of_bases
    (fun x : V => Metric.nhds_basis_ball)
    (fun x ε hε => (convex_ball x ε).isPathConnected (Metric.nonempty_ball.2 hε))
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  let q := QuotientAddGroup.mk' K.toAddSubgroup
  have hfp : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, W) ω (f ∘ p) := hf.comp (torus_projection_analytic L)
  let b : C(V, ComplexTorus K) := ⟨f ∘ p, hfp.continuous⟩
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (f 0)
  have hc' : QuotientAddGroup.mk c = b 0 := by
    change q c = f (p 0)
    rw [map_zero]
    exact hc
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    (torus_projection_covering K).existsUnique_continuousMap_lifts b 0 c hc'
  have hg' (x : V) : q (g x) = f (p x) := congrFun hg x
  have hgA : ContDiff ℂ ω g := torus_contDiff_of_continuous_lift g.continuous hfp hg'
  have hper (x w : V) (hw : w ∈ L) : g (x + w) - g x ∈ K := by
    change g (x + w) - g x ∈ K.toAddSubgroup
    apply (QuotientAddGroup.eq_zero_iff _).1
    show q (g (x + w) - g x) = 0
    have hzero : p w = 0 := (QuotientAddGroup.eq_zero_iff _).2 hw
    rw [map_sub, sub_eq_zero, hg', hg', map_add, hzero, add_zero]
  obtain ⟨A, hAL, hA⟩ := affine_of_lattice_periodic_derivative L K hgA hper
  have hAf (x : V) : f (p x) = f 0 + q (A x) := by
    have h0 : q (g 0) = f 0 := by simpa only [map_zero] using hg' 0
    rw [← hg', hA x, map_add, h0]
  refine ⟨A, ⟨hAL, hAf⟩, ?_⟩
  rintro B ⟨hBL, hBf⟩
  have hdiff (x : V) : B x - A x ∈ K := by
    change B x - A x ∈ K.toAddSubgroup
    apply (QuotientAddGroup.eq_zero_iff _).1
    show q (B x - A x) = 0
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((hBf x).symm.trans (hAf x))
  have hz (x : V) : B x - A x = 0 := by
    simpa only [map_zero, sub_self] using
      lattice_valued_const (K := K) (g := fun y => B y - A y)
        (B.continuous.sub A.continuous) hdiff x
  ext x
  exact sub_eq_zero.mp (hz x)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Every lattice-preserving complex linear map and chosen torus translation
descend to a unique analytic map on the actual quotients. -/
theorem existsUnique_analytic_torus_affine_map
    (L : Submodule ℤ V) [DiscreteTopology L]
    (K : Submodule ℤ W) [DiscreteTopology K]
    (A : V →L[ℂ] W) (hA : ∀ x ∈ L, A x ∈ K) (b : ComplexTorus K) :
    ∃! f : ComplexTorus L → ComplexTorus K,
      (let _ := torusChartedSpace L; let _ := torusChartedSpace K
        ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, W) ω f) ∧
      ∀ x, f (QuotientAddGroup.mk x) = b + QuotientAddGroup.mk (A x) := by
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  let q := QuotientAddGroup.mk' K.toAddSubgroup
  let P : V →+ ComplexTorus K := q.comp A.toAddMonoidHom
  have hker : L.toAddSubgroup ≤ P.ker := fun x hx =>
    (QuotientAddGroup.eq_zero_iff _).2 (hA x hx)
  let F := QuotientAddGroup.lift L.toAddSubgroup P hker
  let f := fun t => b + F t
  have hf (x : V) : f (p x) = b + q (A x) := rfl
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective b
  have hf' (x : V) : f (p x) = q (w + A x) := by
    rw [hf, map_add, show q w = b from hw]
  refine ⟨f, ⟨torus_contMDiff_of_analytic_lift L K f (fun x => w + A x)
    (contDiff_const.add A.contDiff) hf', hf⟩, ?_⟩
  rintro f' ⟨_, h⟩
  funext t
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact (h x).trans (hf x).symm

end

end
end TruthMines.Core.AlgebraicGeometry.Hodge

module

public import TruthMines.Results.BlackHoleUniqueness.RaisedNormalFrame
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
/-! # Existence of smooth locally defined frames that are normal and signed at a point -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness
namespace TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
structure SignedPointFrame (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (p : M) where
  basis : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)
  signed : ∀ i j, g.form p (basis i) (basis j) = if i=j then BelRobinson.weight i else 0
  field : Fin 4 → Fld
  value : ∀ i, field i p = basis i
  normal : ∀ i, D (field i) p = 0
  smooth : ∀ i, ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (field i q)) (chartAt Vec4 p).source

theorem signedPointFrame_nonempty (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (p : M) : Nonempty (SignedPointFrame g D p) := by
  obtain ⟨t,htime,-⟩ := g.index_one p
  have hd : Module.finrank ℝ Vec4 = 4 := by simp [Vec4]
  obtain ⟨b,-,hw⟩ := ObserverFrame.observer_basis_signed g hd htime
  choose F hF hN hS using fun i : Fin 4 => exists_normal_extension g.toPseudoRiemannianMetric D hg ht
    (chartAt Vec4 p) (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p) (b i)
  exact ⟨⟨b,hw,F,hF,hN,hS⟩⟩
theorem SignedPointFrame.diff {g : LorentzianMetric I₄ M}
    {D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)} {p : M}
    (N : SignedPointFrame g D p) (i : Fin 4) :
    MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (N.field i q)) p :=
  ((N.smooth i p (mem_chart_source Vec4 p)).contMDiffAt
    ((chartAt Vec4 p).open_source.mem_nhds (mem_chart_source Vec4 p))).mdifferentiableAt (by simp)
end TruthMines.BlackHoleUniqueness.ManifoldNormalFrame

module

public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.SprayFlow

/-! # Smoothness of the actual connection spray in an atlas chart

The finite sum evaluates the already defined connection symbol itself;
no auxiliary connection or separate regularity assumption about the
operator-valued symbol is required.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Bundle FiberBundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The genuine smooth affine connection induces a smooth spray on
the entire chart tangent domain. -/
theorem chartSpray_smooth (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) :
    ContDiffOn ℝ ∞ (spray (fun y => AtlasChart.connectionSymbol b c D (c.symm y)))
      (c.target ×ˢ (univ : Set E)) := by
  let Γ := fun y => AtlasChart.connectionSymbol b c D (c.symm y)
  let S (j : ι) := AtlasChart.field c (b j)
  let C (j i : ι) (y : E) := AtlasConnection.coordinateVelocity c (along D (S i) (S j)) (c.symm y)
  have hS (j : ι) : CMDiff[c.source] ∞ (T% (S j)) :=
    fun _ hq => (AtlasChart.field_smooth c hc (b j) hq).contMDiffWithinAt
  have hC (j i : ι) : ContDiffOn ℝ ∞ (C j i) c.target := by
    intro y hy
    have hp := c.map_target hy
    have hY := (((hreg c.source c.open_source).contMDiff (σ := S j) (hS j)).clm_bundle_apply
      (hS i)).contMDiffAt (c.open_source.mem_nhds hp)
    have h := AtlasConnection.coordinateVelocity_smooth c hc hp (along D (S i) (S j)) hY
    exact (h.comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt
  have hexpand (q : E × E) : Γ q.1 q.2 q.2 =
      ∑ j : ι, ∑ i : ι, (b.coord j q.2 * b.coord i q.2) • C j i q.1 := by
    let w := ∑ j : ι, b.coord j q.2 • b j
    have hw : w = q.2 := by simpa only [w,Module.Basis.coord_apply] using b.sum_repr q.2
    calc
      Γ q.1 q.2 q.2 = Γ q.1 w w := by rw [hw]
      _ = _ := by
        dsimp only [w]
        simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [show Γ q.1 (b j) (b i) = C j i q.1 from
          AtlasChart.connectionSymbol_basis b c D (c.symm q.1) i j]
        rw [mul_comm (b.coord i q.2) (b.coord j q.2)]
  have hb (j : ι) : ContDiff ℝ ∞ (fun q : E × E => b.coord j q.2) :=
    (b.coord j).toContinuousLinearMap.contDiff.comp contDiff_snd
  have hsum : ContDiffOn ℝ ∞
      (fun q : E × E => ∑ j : ι, ∑ i : ι, (b.coord j q.2 * b.coord i q.2) • C j i q.1)
      (c.target ×ˢ (univ : Set E)) := by
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.sum
    intro i _
    exact ((hb j).mul (hb i)).contDiffOn.smul
      ((hC j i).comp contDiff_fst.contDiffOn (fun _ h => h.1))
  have hΓv : ContDiffOn ℝ ∞ (fun q : E × E => Γ q.1 q.2 q.2)
      (c.target ×ˢ (univ : Set E)) := hsum.congr (fun q _ => hexpand q)
  exact contDiff_snd.contDiffOn.prodMk hΓv.neg

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential

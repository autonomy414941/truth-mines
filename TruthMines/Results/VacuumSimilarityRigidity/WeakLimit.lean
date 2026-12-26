module

public import TruthMines.Results.VacuumSimilarityRigidity.TestFormula

/-! # Passing to the weak curvature of a strong connection limit -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Core.Analysis
local notation "μ" => (volume.restrict patch)
local notation "test" => IsC1TestOn (Metric.ball (0 : V) 1)

/-- Continuity at the critical exponent. No derivatives of any limiting
coefficient occur in this calculation. -/
theorem weak_continuity {Γ : ℕ → Symbols} {A : Symbols}
    (h : StrongLimit Γ A) (reg : ∀ n a i b, PatchC1 (Γ n a i b))
    (a b i j : Fin 4) {ψ : V → ℝ} (hψ : test ψ) :
    Tendsto (fun n => weakCurvature (Γ n) a b i j ψ) atTop
      (𝓝 (weakCurvature A a b i j ψ)) := by
  have ha (a i b : Fin 4) (n : ℕ) : MemLp (Γ n a i b) 2 μ :=
    patch_memLp (reg n a i b).cont
  have der (k l : Fin 4) := fixed_limit (ha a k b) (h a k b).1 (h a k b).2
    (hψ.continuous_fderiv_apply (axes l)).continuousOn
  have quad (k l m : Fin 4) := quadratic_limit (ha m l b) (h m l b).1 (h m l b).2
    (ha a k m) (h a k m).1 (h a k m).2 hψ.1.continuous.continuousOn
  unfold weakCurvature
  refine ((der i j).sub (der j i)).add ?_
  exact tendsto_finsetSum _ fun m _ => (quad i j m).sub (quad j i m)

local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)
variable (r : Region g D)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht
local notation "J" => current g D hs ht r.observer
local notation "ρ" => energy g D hs ht r.observer
variable (z : Zooms r)

include hs in
theorem zoom_regular (n : ℕ) (a i b : Fin 4) :
    PatchC1 (coefficients D (z.e n) a i b) := fun _ hy =>
  (coefficients_regular hs (z.atlas n) a i b (z.covers n hy)).of_le (by simp)

theorem tested_component (n : ℕ) (a b i j : Fin 4) {ψ : V → ℝ} (hψ : test ψ) :
    weakCurvature (coefficients D (z.e n)) a b i j ψ =
      ∫ y in patch, component hs ht (z.e n) a b i j y * ψ y := by
  rw [weak_curvature_integral _ (zoom_regular hs r z n) a b i j hψ]
  refine setIntegral_congr_fun measurable_patch fun y hy => ?_
  rw [component_formula hs ht (z.atlas n) a b i j (z.covers n hy)]

theorem component_memLp (n : ℕ) (a b i j : Fin 4) :
    MemLp (component hs ht (z.e n) a b i j) 2 μ :=
  patch_memLp fun _ hy =>
    (component_regular hs ht (z.atlas n) a b i j (z.covers n hy)).continuousAt.continuousWithinAt

include hc hr in
theorem weak_vanishes [T2Space M] (a b i j : Fin 4) {ψ : V → ℝ} (hψ : test ψ) :
    Tendsto (fun n => weakCurvature (coefficients D (z.e n)) a b i j ψ)
      atTop (𝓝 0) := by
  let f (n : ℕ) := component hs ht (z.e n) a b i j
  have ha : ∀ n, MemLp (f n) 2 μ := fun n => component_memLp hs ht r z n a b i j
  have hz : MemLp (fun _ => (0 : ℝ)) 2 μ := patch_memLp continuousOn_const
  have h : Tendsto (fun n => ∫ y in patch, (f n y - 0) ^ 2) atTop (𝓝 0) := by
    simp only [sub_zero]
    exact curvature_vanishes hs ht hc hr r z a b i j
  simp_rw [tested_component hs ht r z _ a b i j hψ]
  simpa only [zero_mul, integral_zero] using fixed_limit ha hz h hψ.1.continuous.continuousOn

end TruthMines.Results.VacuumSimilarityRigidity

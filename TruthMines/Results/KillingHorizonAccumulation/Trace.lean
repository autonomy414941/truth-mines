module

public import TruthMines.Results.StationaryNullConfinement.Einstein
public import Mathlib.Tactic.FinCases

/-! The mixed Ricci equation at a null Killing direction in dimension four. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
open TruthMines.Results.StationaryNullConfinement
namespace TruthMines.Results.KillingHorizonAccumulation

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}

local notation "V" => TangentSpace I₀ p
variable {k e : TangentSpace 𝓘(ℝ,E) p} {b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ,E) p)}
  (fr : Adapted g p k e b) (unit : g.form p e e = 1)
  (met : g.Compatible D) (ht : D.torsion = 0)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • g.form x)

include fr unit in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem exchange :
    Adapted g p k (b 3) (b.reindex (Equiv.swap (2 : Fin 4) 3)) := by
  have ff : g.form p (b 3) (b 3) = 1 := by rw [fr.pair]; rfl
  refine ⟨by simp [Equiv.swap_apply_def,fr.1],by simp,by rw [ff]; exact one_pos,?_⟩
  funext i j
  simp only [Module.Basis.reindex_apply,fr.pair,unit]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

include met ht fr unit ein in
omit [T2Space M] in
private theorem mixed :
    Λ =
      g.form p (curvatureTensor D hs ht p k e e) (b 1) +
      g.form p (curvatureTensor D hs ht p k (b 3) (b 3)) (b 1) -
      g.form p (curvatureTensor D hs ht p (b 1) k k) (b 1) := by
  let n := b 1
  let R := curvatureTensor D hs ht p
  let J := ((R.flip k).flip n).toLinearMap
  have nk : g.form p n k = 1 := by rw [← fr.1,fr.pair]; rfl
  have z : g.form p (J k) n = 0 := by
    change g.form p (R k k n) n = 0
    have s : g.form p (R k k n) n = -g.form p (R k k n) n :=
      curvatureTensor_metric_skew g D met hs ht p k k n n
    linarith only [s]
  have h : g.form p (J n) k = -g.form p (R n k k) n :=
    curvatureTensor_metric_skew g D met hs ht p n k n k
  have pair (x : V) : g.form p (J x) x = g.form p (R k x x) n := by
    have s : R x k x = -R k x x := curvature_skew D (extend E x) (extend E k) (extend E x) p
    change g.form p (R x k n) x = _
    rw [show g.form p (R x k n) x = -g.form p (R x k x) n from
      curvatureTensor_metric_skew g D met hs ht p x k n x,s,map_neg,neg_apply,neg_neg]
  have tr : ricciTensor D hs ht p n k = g.form p (J k) n + g.form p (J n) k +
      g.form p (J e) e + g.form p (J (b 3)) (b 3) := full_trace fr unit J
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,nk,mul_one,z,h,pair e,pair (b 3)] at tr
  rw [tr]
  change (0 + -g.form p (R n k k) n + g.form p (R k e e) n +
    g.form p (R k (b 3) (b 3)) n) = _
  unfold R n
  ring

include met ht fr unit ein in
omit [T2Space M] in
theorem tidal_trace :
    2*g.form p (curvatureTensor D hs ht p k e e) (b 1) =
      Λ + g.form p (curvatureTensor D hs ht p (b 1) k k) (b 1) := by
  have ex := exchange fr unit
  have tr := ricci_trace met fr hs ht
  have tr' := ricci_trace met ex hs ht
  have ff : g.form p (b 3) (b 3) = 1 := by rw [fr.pair]; rfl
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,unit,mul_one] at tr
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,ff,mul_one] at tr'
  simp only [Module.Basis.reindex_apply,Equiv.symm_swap,Equiv.swap_apply_right] at tr'
  rw [show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide,fr.2.1,switch_pair met ht hs e] at tr'
  linarith only [tr,tr',mixed fr unit met ht ein]

end TruthMines.Results.KillingHorizonAccumulation

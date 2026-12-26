module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The actual Ricci trace in a null frame adapted to T. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {ht : D.torsion = 0} {Λ m : ℝ}

/-- A null frame adapted to the generator k and the spacelike symmetry t.
The screen basis is (t,e), with e unit. Only a pointwise basis is required. -/
def Adapted (g : PseudoRiemannianMetric I₀ M) (p : M)
    (k t : TangentSpace I₀ p) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p)) : Prop :=
  b 0 = k ∧ b 2 = t ∧ 0 < g.form p t t ∧
    (fun i j => g.form p (b i) (b j)) =
      ![![0,1,0,0], ![1,0,0,0], ![0,0,g.form p t t,0], ![0,0,0,1]]

local notation "V" => TangentSpace I₀ p
variable {k t : TangentSpace 𝓘(ℝ,E) p}
  {b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ,E) p)}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Adapted.pair (h : Adapted g p k t b) (i j : Fin 4) :
    g.form p (b i) (b j) =
      ![![0,1,0,0], ![1,0,0,0], ![0,0,g.form p t t,0], ![0,0,0,1]] i j :=
  congrFun (congrFun h.2.2.2 i) j

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Adapted.normal (h : Adapted g p k t b) (v : V)
    (h₀ : g.form p v k = 0) (h₂ : g.form p v t = 0) (h₃ : g.form p v (b 3) = 0) :
    v = g.form p v (b 1) • k := by
  apply g.nondegenerate p
  suffices (g.form p v).toLinearMap = (g.form p (g.form p v (b 1) • k)).toLinearMap from
    ContinuousLinearMap.ext (fun z => DFunLike.congr_fun this z)
  apply b.ext
  intro i
  change g.form p v (b i) = g.form p (g.form p v (b 1) • k) (b i)
  rw [map_smul,smul_apply,smul_eq_mul,← h.1,h.pair]
  rw [← h.1] at h₀
  rw [← h.2.1] at h₂
  fin_cases i <;> simp [h₀,h₂,h₃]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Adapted.trace (h : Adapted g p k t b) (J : V →ₗ[ℝ] V)
    (sym : ∀ v w, g.form p (J v) w = g.form p (J w) v)
    (zero : J t = 0) :
    LinearMap.trace ℝ V J = 2 * g.form p (J k) (b 1) + g.form p (J (b 3)) (b 3) := by
  let flip : Fin 4 → Fin 4 := ![1,0,2,3]
  have coord (i : Fin 4) (hi : i ≠ 2) :
      b.coord i = (g.form p (b (flip i))).toLinearMap := by
    apply b.ext
    intro j
    change b.repr (b j) i = g.form p (b (flip i)) (b j)
    rw [h.pair]
    fin_cases i <;> fin_cases j <;> simp [flip] at hi ⊢
  have entry (i : Fin 4) (hi : i ≠ 2) :
      LinearMap.toMatrix b b J i i = g.form p (J (b i)) (b (flip i)) := by
    rw [LinearMap.toMatrix_apply,g.symmetric]
    exact DFunLike.congr_fun (coord i hi) (J (b i))
  have z : LinearMap.toMatrix b b J 2 2 = 0 := by
    rw [LinearMap.toMatrix_apply,h.2.1,zero]
    simp
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_four,z,
    entry 0 (by decide),entry 1 (by decide),entry 3 (by decide)]
  change g.form p (J (b 0)) (b 1) + g.form p (J (b 1)) (b 0) + 0 +
    g.form p (J (b 3)) (b 3) = _
  rw [sym (b 1) (b 0),h.1]
  ring

omit [T2Space M] in
theorem jacobi_pair (met : g.Compatible D)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (ht : D.torsion = 0) (t v w : V) :
    g.form p (curvatureTensor D hs ht p v t t) w =
      g.form p (curvatureTensor D hs ht p w t t) v := by
  let R := curvatureTensor D hs ht p
  have skew (u v w : V) : R u v w = -R v u w :=
    curvature_skew D (extend E u) (extend E v) (extend E w) p
  have last (u v w z : V) : g.form p (R u v w) z = -g.form p (R u v z) w :=
    curvatureTensor_metric_skew g D met hs ht p u v w z
  have a := congrArg (fun z => g.form p z t) (curvatureTensor_bianchi D hs ht p v t w)
  change g.form p (R v t w + R t w v + R w v t) t = g.form p 0 t at a
  rw [skew t w v] at a
  simp only [map_add,add_apply,map_neg,neg_apply,map_zero,zero_apply] at a
  change g.form p (R v t t) w = g.form p (R w t t) v
  linarith only [a,last v t w t,last w t v t,last w v t t]

omit [T2Space M] in
theorem ricci_trace (met : g.Compatible D) (h : Adapted g p k t b)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (ht : D.torsion = 0) :
    ricciTensor D hs ht p t t =
      2 * g.form p (curvatureTensor D hs ht p k t t) (b 1) +
        g.form p (curvatureTensor D hs ht p (b 3) t t) (b 3) := by
  let R := curvatureTensor D hs ht p
  let J := ((R.flip t).flip t).toLinearMap
  have skew (u v w : V) : R u v w = -R v u w :=
    curvature_skew D (extend E u) (extend E v) (extend E w) p
  have z : J t = 0 := by
    change R t t t = 0
    apply g.nondegenerate p
    ext w
    have a := congrArg (fun z => g.form p z w) (skew t t t)
    simp only [map_neg,neg_apply,map_zero,zero_apply] at a ⊢
    linarith
  exact h.trace J (jacobi_pair met hs ht t) z

end TruthMines.Results.ErgoregionNullLifetime

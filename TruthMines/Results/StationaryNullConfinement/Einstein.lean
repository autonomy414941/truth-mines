module

public import TruthMines.Results.ErgoregionNullLifetime.Frame
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Two Jacobi contractions in a frame (k,n,e,f) with unit e. The Killing direction
can have a large k component, so it is never normalized by a vanishing norm. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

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

section

local notation "V" => TangentSpace I₀ p
variable {k e : TangentSpace 𝓘(ℝ,E) p} {b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ,E) p)}
  (fr : Adapted g p k e b)

include fr in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem transverse_pair {u v : V} (uk : g.form p u k = 0) (ue : g.form p u e = 0)
    (vk : g.form p v k = 0) :
    g.form p u v = g.form p u (b 3) * g.form p v (b 3) := by
  have kk : g.form p (b 3) k = 0 := by rw [← fr.1,fr.pair]; rfl
  have ke : g.form p (b 3) e = 0 := by rw [← fr.2.1,fr.pair]; rfl
  have ff : g.form p (b 3) (b 3) = 1 := by rw [fr.pair]; rfl
  have z := fr.normal (u - g.form p u (b 3) • b 3)
    (by simp [uk,kk]) (by simp [ue,ke]) (by simp [ff])
  have h := congrArg (fun x => g.form p v x) z
  rw [map_sub,map_smul,smul_eq_mul,map_smul,smul_eq_mul,vk,mul_zero] at h
  rw [g.symmetric p u v]
  exact sub_eq_zero.mp h

include fr in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem transverse_sq {u : V} (uk : g.form p u k = 0) (ue : g.form p u e = 0) :
    g.form p u u = g.form p u (b 3) ^ 2 := by
  rw [transverse_pair fr uk ue uk,pow_two]

include fr in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem full_trace (unit : g.form p e e = 1) (J : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V J =
      g.form p (J k) (b 1) + g.form p (J (b 1)) k +
        g.form p (J e) e + g.form p (J (b 3)) (b 3) := by
  let flip : Fin 4 → Fin 4 := ![1,0,2,3]
  have coord (i : Fin 4) :
      b.coord i = (g.form p (b (flip i))).toLinearMap := by
    apply b.ext
    intro j
    change b.repr (b j) i = g.form p (b (flip i)) (b j)
    rw [fr.pair,unit]
    fin_cases i <;> fin_cases j <;> simp [flip]
  have entry (i : Fin 4) :
      LinearMap.toMatrix b b J i i = g.form p (J (b i)) (b (flip i)) := by
    rw [LinearMap.toMatrix_apply,g.symmetric]
    exact DFunLike.congr_fun (coord i) (J (b i))
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_four,entry]
  change g.form p (J (b 0)) (b 1) + g.form p (J (b 1)) (b 0) +
    g.form p (J (b 2)) (b 2) + g.form p (J (b 3)) (b 3) = _
  rw [fr.1,fr.2.1]

include fr in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem transverse_trace (unit : g.form p e e = 1)
    (J : V →ₗ[ℝ] V) (z : J k = 0)
    (sym : ∀ u v, g.form p (J u) v = g.form p (J v) u) :
    LinearMap.trace ℝ V J = g.form p (J e) e + g.form p (J (b 3)) (b 3) := by
  rw [full_trace fr unit,sym (b 1) k,z,map_zero,zero_apply,zero_add,zero_add]

omit [T2Space M] in
theorem switch_pair (met : g.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (u v : V) :
    g.form p (curvatureTensor D hs ht p u v v) u =
      g.form p (curvatureTensor D hs ht p v u u) v := by
  have s : curvatureTensor D hs ht p u v u = -curvatureTensor D hs ht p v u u :=
    curvature_skew D (extend E u) (extend E v) (extend E u) p
  rw [curvatureTensor_metric_skew g D met hs ht p u v v u,s,map_neg,neg_apply,neg_neg]

omit [T2Space M] in
theorem skew_zero (met : g.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (u v : V) : g.form p (curvatureTensor D hs ht p u v v) v = 0 := by
  linarith only [curvatureTensor_metric_skew g D met hs ht p u v v v]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem trace_scale (J : V → V)
    (sym : ∀ u v, g.form p (J u) v = g.form p (J v) u)
    (h : Adapted g p k e b) {P : ℝ} (line : J k = P • k)
    {t : V} (tk : g.form p t k = 0) (te : g.form p t e = 0) :
    g.form p (J t) t = g.form p t t * g.form p (J (b 3)) (b 3) := by
  have a : g.form p (J t) k = 0 := by rw [sym,line,map_smul,smul_apply,g.symmetric p k t,tk,smul_zero]
  have b' : g.form p (J (b 3)) k = 0 := by
    rw [sym,line,map_smul,smul_apply,← h.1,h.pair]
    simp
  rw [g.symmetric p (J t),transverse_pair h tk te a,sym,
    g.symmetric p (J (b 3)),transverse_pair h tk te b',
    transverse_sq h tk te]
  ring

end

/-! The k,k and e,e Einstein traces. Only two tangential curvature
pairings are needed from the differential geometry of the leaf. -/

section

local notation "V" => TangentSpace I₀ p
variable {k e t : TangentSpace 𝓘(ℝ,E) p}
  {b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ,E) p)}
  (met : g.Compatible D) (ht : D.torsion = 0)
  (fr : Adapted g p k e b) (unit : g.form p e e = 1)
  (tk : g.form p t k = 0) (te : g.form p t e = 0) (pt : 0 < g.form p t t)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • g.form x)

include met ht fr unit tk te pt ein in
omit [T2Space M] in
private theorem null_contraction
    (h : g.form p (curvatureTensor D hs ht p k t t) k = 0) :
    g.form p (curvatureTensor D hs ht p k e e) k = 0 := by
  let R := curvatureTensor D hs ht p
  let J := ((R.flip k).flip k).toLinearMap
  have kill : J k = 0 := by
    apply g.nondegenerate p
    ext w
    have s : R k k k = -R k k k := curvature_skew D (extend E k) (extend E k) (extend E k) p
    have hh := congrArg (fun z => g.form p z w) s
    change g.form p (R k k k) w = g.form p 0 w
    simp only [map_neg,neg_apply,map_zero,zero_apply] at hh ⊢
    linarith only [hh]
  have sym : ∀ u v, g.form p (J u) v = g.form p (J v) u :=
    jacobi_pair met hs ht k
  have kline : J k = (0 : ℝ) • k := by rw [kill,zero_smul]
  have zero : g.form p (J (b 3)) (b 3) = 0 := by
    rw [switch_pair met ht hs] at h
    change g.form p (J t) t = 0 at h
    rw [trace_scale J sym fr kline tk te] at h
    exact (mul_eq_zero.mp h).resolve_left pt.ne'
  have null : g.form p k k = 0 := by rw [← fr.1,fr.pair]; rfl
  have tr : ricciTensor D hs ht p k k =
      g.form p (J e) e + g.form p (J (b 3)) (b 3) :=
    transverse_trace fr unit J kill sym
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,null,mul_zero,zero,add_zero] at tr
  rw [switch_pair met ht hs]
  exact tr.symm

include fr tk te pt in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem screen_line (J : V → V)
    (sym : ∀ u v, g.form p (J u) v = g.form p (J v) u)
    (zero : g.form p (J k) k = 0) (o : g.form p (J t) k = 0)
    (eqe : g.form p (J k) e = 0) :
    J k = g.form p (J k) (b 1) • k := by
  apply fr.normal _ zero eqe
  have nt : g.form p t (b 3) ≠ 0 := fun h =>
    pt.ne' (by rw [transverse_sq fr tk te,h,zero_pow (by decide : 2 ≠ 0)])
  rw [sym t k,g.symmetric p (J k) t,transverse_pair fr tk te zero] at o
  exact (mul_eq_zero.mp o).resolve_left nt

include met ht fr unit tk te pt ein in
omit [T2Space M] in
theorem transverse_einstein
    (n : g.form p (curvatureTensor D hs ht p k t t) k = 0)
    (o : g.form p (curvatureTensor D hs ht p t e e) k = 0) :
    ∃ P : ℝ, curvatureTensor D hs ht p k e e = P • k ∧
      g.form p (curvatureTensor D hs ht p e t t) e = g.form p t t * (Λ - 2*P) := by
  -- Only the pairings of this Jacobi operator enter the trace.
  let J := fun v => curvatureTensor D hs ht p v e e
  have sym : ∀ u v, g.form p (J u) v = g.form p (J v) u :=
    jacobi_pair met hs ht e
  have zero : g.form p (J k) k = 0 := null_contraction met ht fr unit tk te pt ein n
  let P := g.form p (J k) (b 1)
  have line : J k = P • k :=
    screen_line fr tk te pt J sym zero o (skew_zero met ht hs k e)
  have tr := ricci_trace met fr hs ht
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,unit,mul_one] at tr
  have first : curvatureTensor D hs ht p k e e = P • k := line
  have second := (trace_scale J sym fr line tk te).trans
    (congrArg (g.form p t t * ·) (eq_sub_of_add_eq' tr.symm))
  exact Exists.intro P (And.intro first ((switch_pair met ht hs e t).trans second))

include fr tk te in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem transverse_square {s : V} (sk : g.form p s k = 0) (se : g.form p s e = 0) :
    (g.form p s t)^2 = g.form p s s * g.form p t t := by
  rw [transverse_pair fr sk se tk, transverse_sq fr tk te, transverse_sq fr sk se, mul_pow]

end

end TruthMines.Results.StationaryNullConfinement

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.EinsteinTensor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Intrinsic symmetry of Ricci and the dimension-two Einstein tensor

The ordinary trace is invariant under dual transpose and conjugation by
the nondegenerate metric. A metric-skew curvature endomorphism therefore
has trace zero; the genuine first Bianchi identity gives symmetry of
Ricci in every finite dimension and signature.

In dimension two the genuine lowered curvature has only one independent
component. Contracting the actual signed orthonormal frame gives
Ric = (Scal / 2) g, so the Einstein tensor vanishes identically.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

private theorem trace_curvature_eq_zero (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (g : PseudoRiemannianMetric I₀ M)
    (hc : g.Compatible D) (a b : (TangentSpace I₀ p)) :
    LinearMap.trace ℝ (TangentSpace I₀ p) ((curvatureTensor D hs ht p) a b).toLinearMap = 0 := by
  let A : (TangentSpace I₀ p) →ₗ[ℝ] (TangentSpace I₀ p) := ((curvatureTensor D hs ht p) a b).toLinearMap
  let e := g.musical p
  have hadj : e.conj A = -Module.Dual.transpose A := by
    ext l u
    change g.form p (A (e.symm l)) u = -l (A u)
    calc
      _ = -g.form p (A u) (e.symm l) :=
        curvatureTensor_metric_skew g D hc hs ht p a b (e.symm l) u
      _ = -g.form p (e.symm l) (A u) := congrArg Neg.neg (g.symmetric p _ _)
      _ = _ := congrArg Neg.neg (congrArg (fun f : Module.Dual ℝ (TangentSpace I₀ p) => f (A u))
        (e.apply_symm_apply l))
  have h := LinearMap.trace_conj' A e
  have hn := map_neg (LinearMap.trace ℝ (Module.Dual ℝ (TangentSpace I₀ p))) (Module.Dual.transpose A)
  rw [hadj,hn,LinearMap.trace_transpose'] at h
  change LinearMap.trace ℝ (TangentSpace I₀ p) A = 0
  linarith only [h]

/-- Symmetry of the actual Ricci tensor for a smooth compatible
torsion-free connection. The metric need not be positive definite. -/
theorem ricciTensor_symmetric (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (g : PseudoRiemannianMetric I₀ M)
    (hc : g.Compatible D) (u v : (TangentSpace I₀ p)) :
    ricciTensor D hs ht p u v = ricciTensor D hs ht p v u := by
  let A : (TangentSpace I₀ p) →ₗ[ℝ] (TangentSpace I₀ p) := ((((curvatureTensor D hs ht p)).flip v).flip u).toLinearMap
  let B : (TangentSpace I₀ p) →ₗ[ℝ] (TangentSpace I₀ p) := ((((curvatureTensor D hs ht p)).flip u).flip v).toLinearMap
  let C : (TangentSpace I₀ p) →ₗ[ℝ] (TangentSpace I₀ p) := ((curvatureTensor D hs ht p) v u).toLinearMap
  have h : A - B = -C := by
    ext x
    change (curvatureTensor D hs ht p) x v u - (curvatureTensor D hs ht p) x u v = -(curvatureTensor D hs ht p) v u x
    have hcyc := curvatureTensor_bianchi D hs ht p x v u
    have hsk : (curvatureTensor D hs ht p) u x v = -(curvatureTensor D hs ht p) x u v :=
      curvature_skew D (extend E u) (extend E x) (extend E v) p
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      _ = (curvatureTensor D hs ht p) x v u + (curvatureTensor D hs ht p) v u x + (curvatureTensor D hs ht p) u x v := by rw [hsk]; abel
      _ = 0 := hcyc
  have htr := congrArg (LinearMap.trace ℝ (TangentSpace I₀ p)) h
  rw [map_sub,map_neg,show LinearMap.trace ℝ (TangentSpace I₀ p) C = 0 from
    trace_curvature_eq_zero D hs ht p g hc v u,neg_zero] at htr
  change LinearMap.trace ℝ (TangentSpace I₀ p) A = LinearMap.trace ℝ (TangentSpace I₀ p) B
  exact sub_eq_zero.mp htr

/-- The Ricci contraction in any actual signed orthonormal frame. The
negative sign is forced by the repository's lowered-curvature slot order. -/
theorem ricciTensor_eq_signed_sum (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (g : LorentzianMetric I₀ M)
    (hc : g.toPseudoRiemannianMetric.Compatible D) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (ε : ι → ℝ)
    (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, g.form p (b i) (b j) = if i = j then ε i else 0)
    (u v : (TangentSpace I₀ p)) :
    ricciTensor D hs ht p u v =
      -(∑ i, ε i * (loweredRiemann g.toPseudoRiemannianMetric D hs ht p).eval
        (b i) v (b i) u) := by
  let A : (TangentSpace I₀ p) →ₗ[ℝ] (TangentSpace I₀ p) := ((((curvatureTensor D hs ht p)).flip v).flip u).toLinearMap
  change LinearMap.trace ℝ (TangentSpace I₀ p) A = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change (∑ i, LinearMap.toMatrix b b A i i) = _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  let G := g.toPseudoRiemannianMetric
  let e := G.musical p
  have he : g.form p (e.symm (b.coord i)) (A (b i)) = b.coord i (A (b i)) :=
    congrArg (fun f : Module.Dual ℝ (TangentSpace I₀ p) => f (A (b i))) (e.apply_symm_apply (b.coord i))
  have hr : e.symm (b.coord i) = ε i • b i :=
    BelRobinson.metric_raise_coord_indexed g b ε hε hb i
  calc
    _ = g.form p (e.symm (b.coord i)) (A (b i)) := he.symm
    _ = ε i * g.form p (b i) (A (b i)) := by rw [hr]; simp
    _ = ε i * g.form p ((curvatureTensor D hs ht p) (b i) v u) (b i) := by
      rw [g.symmetric p]; rfl
    _ = _ := by
      rw [curvatureTensor_metric_skew G D hc hs ht p (b i) v u (b i),
        loweredRiemann_eval]
      ring

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- In dimension two the Ricci tensor is one half the scalar curvature
times the actual metric, with no field equation assumed. -/
theorem ricciTensor_dimension_two (g : LorentzianMetric I₀ M) (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (p : M) (hn : Module.finrank ℝ E = 2) :
    ricciTensor D hs ht p =
      (g.toPseudoRiemannianMetric.scalarCurvature p D hs ht / 2) • g.form p := by
  classical
  obtain ⟨t,htim,_⟩ := g.index_one p
  obtain ⟨b,_,hb⟩ := ObserverFrame.observer_basis_signed_indexed g (0 : Fin 2)
    (by simpa using hn) htim
  let ε (i : Fin 2) : ℝ := if i = 0 then -1 else 1
  have hε (i : Fin 2) : ε i * ε i = 1 := by
    by_cases h : i = 0 <;> simp [ε,h]
  let G := g.toPseudoRiemannianMetric
  let F (i j k l : Fin 2) := (loweredRiemann G D hs ht p).eval (b i) (b j) (b k) (b l)
  have hfirst (i j k l : Fin 2) : F i j k l = -F j i k l :=
    have e : curvatureTensor D hs ht p (b i) (b j) (b k) =
        -curvatureTensor D hs ht p (b j) (b i) (b k) :=
      curvature_skew D (extend E (b i)) (extend E (b j)) (extend E (b k)) p
    simp only [F,loweredRiemann_eval,e,map_neg,neg_apply]
  have hlast (i j k l : Fin 2) : F i j k l = -F i j l k :=
    curvatureTensor_metric_skew G D hc hs ht p _ _ _ _
  have hfirst0 (i k l : Fin 2) : F i i k l = 0 := by
    linarith only [hfirst i i k l]
  have hlast0 (i j k : Fin 2) : F i j k k = 0 := by
    linarith only [hlast i j k k]
  have hswap : F 1 0 1 0 = F 0 1 0 1 := by
    rw [hfirst 1 0 1 0,hlast 0 1 1 0,neg_neg]
  let K := F 0 1 0 1
  have hframe (i j : Fin 2) : ricciTensor D hs ht p (b i) (b j) =
      K * g.form p (b i) (b j) := by
    rw [ricciTensor_eq_signed_sum D hs ht p g hc b ε hε hb,
      hb]
    change -(∑ k, ε k * F k j k i) = K * (if i = j then ε i else 0)
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two,ε,hfirst0,hlast0,hswap,K] <;> ring
  have hlin : (ricciTensor D hs ht p).toLinearMap =
      (K • g.form p).toLinearMap := by
    apply b.ext
    intro i
    have hh : (ricciTensor D hs ht p (b i)).toLinearMap =
        ((K • g.form p) (b i)).toLinearMap := by
      apply b.ext
      intro j
      exact hframe i j
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hh v
  have hRic : ricciTensor D hs ht p = K • g.form p := by
    apply ContinuousLinearMap.ext
    intro u
    exact DFunLike.congr_fun hlin u
  have hScal : G.scalarCurvature p D hs ht = 2*K := by
    unfold PseudoRiemannianMetric.scalarCurvature
    rw [hRic,map_smul,G.metricTrace_form,hn]
    simp <;> ring
  change ricciTensor D hs ht p = (G.scalarCurvature p D hs ht/2) • g.form p
  rw [hRic,hScal,show 2*K/2=K by ring]

/-- The Einstein tensor vanishes for every two-dimensional Lorentzian
metric with its genuine Levi-Civita connection. -/
theorem einsteinTensor_dimension_two_eq_zero (g : LorentzianMetric I₀ M) (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (p : M) (hn : Module.finrank ℝ E = 2) :
    g.toPseudoRiemannianMetric.einsteinTensor p D hs ht = 0 := by
  unfold PseudoRiemannianMetric.einsteinTensor
  rw [ricciTensor_dimension_two g D hs ht hc p hn]
  ext u v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,sub_self]

end TruthMines.Core.Geometry.Lorentzian.LorentzianMetric

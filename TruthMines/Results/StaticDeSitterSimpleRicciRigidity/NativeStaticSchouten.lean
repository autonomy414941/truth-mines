/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTensorRegularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three-dimensional curvature reconstruction on the actual static shell

In three dimensions skewness in the two curvature pairs makes the Ricci
contraction determine the entire curvature tensor. The elementary finite
coefficient calculation is applied to the genuine tangent curvature in an
actual orthonormal basis; its trace is the already-proved static scalar
curvature. No independent curvature or Einstein equation is postulated. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle Finset
open scoped ContDiff Manifold Topology BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

private theorem skewFour_zero_of_trace (D : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h₁ : ∀ i j k l, D i j k l = -D j i k l)
    (h₂ : ∀ i j k l, D i j k l = -D i j l k)
    (htr : ∀ i j, (∑ a, D a j i a) = 0) :
    ∀ i j k l, D i j k l = 0 := by
  have hd₁ (i k l : Fin 3) : D i i k l = 0 := by linarith only [h₁ i i k l]
  have hd₂ (i j k : Fin 3) : D i j k k = 0 := by linarith only [h₂ i j k k]
  have tr (i j : Fin 3) : D 0 j i 0 + D 1 j i 1 + D 2 j i 2 = 0 := by
    simpa only [Fin.sum_univ_three] using htr i j
  have t0 : D 0 1 0 1 + D 0 2 0 2 = 0 := by
    linarith only [tr 0 0, hd₁ 0 0 0, h₁ 1 0 0 1, h₁ 2 0 0 2]
  have t1 : D 0 1 0 1 + D 1 2 1 2 = 0 := by
    linarith only [tr 1 1, h₂ 0 1 1 0, hd₁ 1 1 1, h₁ 2 1 1 2]
  have t2 : D 0 2 0 2 + D 1 2 1 2 = 0 := by
    linarith only [tr 2 2, h₂ 0 2 2 0, h₂ 1 2 2 1, hd₁ 2 2 2]
  have z0101 : D 0 1 0 1 = 0 := by linarith only [t0, t1, t2]
  have z0202 : D 0 2 0 2 = 0 := by linarith only [t0, t1, t2]
  have z1212 : D 1 2 1 2 = 0 := by linarith only [t0, t1, t2]
  have z0102 : D 0 1 0 2 = 0 := by linarith only [tr 2 1, hd₁ 1 2 1, hd₂ 2 1 2, h₂ 0 1 2 0]
  have z0112 : D 0 1 1 2 = 0 := by linarith only [tr 2 0, hd₁ 0 2 0, hd₂ 2 0 2, h₁ 1 0 2 1, h₂ 0 1 2 1]
  have z0201 : D 0 2 0 1 = 0 := by linarith only [tr 1 2, hd₁ 2 1 2, hd₂ 1 2 1, h₂ 0 2 1 0]
  have z0212 : D 0 2 1 2 = 0 := by linarith only [tr 1 0, hd₁ 0 1 0, hd₂ 1 0 1, h₁ 2 0 1 2]
  have z1201 : D 1 2 0 1 = 0 := by linarith only [tr 0 2, hd₁ 2 0 2, hd₂ 0 2 0]
  have z1202 : D 1 2 0 2 = 0 := by linarith only [tr 0 1, hd₁ 1 0 1, hd₂ 0 1 0, h₁ 2 1 0 2]
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · exact hd₁ 0 0 0
  · exact hd₁ 0 0 1
  · exact hd₁ 0 0 2
  · exact hd₁ 0 1 0
  · exact hd₁ 0 1 1
  · exact hd₁ 0 1 2
  · exact hd₁ 0 2 0
  · exact hd₁ 0 2 1
  · exact hd₁ 0 2 2
  · exact hd₂ 0 1 0
  · exact z0101
  · exact z0102
  · change D 0 1 1 0 = 0
    rw [h₂ 0 1 1 0, z0101]
    simp
  · exact hd₂ 0 1 1
  · exact z0112
  · change D 0 1 2 0 = 0
    rw [h₂ 0 1 2 0, z0102]
    simp
  · change D 0 1 2 1 = 0
    rw [h₂ 0 1 2 1, z0112]
    simp
  · exact hd₂ 0 1 2
  · exact hd₂ 0 2 0
  · exact z0201
  · exact z0202
  · change D 0 2 1 0 = 0
    rw [h₂ 0 2 1 0, z0201]
    simp
  · exact hd₂ 0 2 1
  · exact z0212
  · change D 0 2 2 0 = 0
    rw [h₂ 0 2 2 0, z0202]
    simp
  · change D 0 2 2 1 = 0
    rw [h₂ 0 2 2 1, z0212]
    simp
  · exact hd₂ 0 2 2
  · exact hd₂ 1 0 0
  · change D 1 0 0 1 = 0
    rw [h₁ 1 0 0 1, z0101]
    simp
  · change D 1 0 0 2 = 0
    rw [h₁ 1 0 0 2, z0102]
    simp
  · change D 1 0 1 0 = 0
    rw [h₁ 1 0 1 0, h₂ 0 1 1 0, z0101]
    simp
  · exact hd₂ 1 0 1
  · change D 1 0 1 2 = 0
    rw [h₁ 1 0 1 2, z0112]
    simp
  · change D 1 0 2 0 = 0
    rw [h₁ 1 0 2 0, h₂ 0 1 2 0, z0102]
    simp
  · change D 1 0 2 1 = 0
    rw [h₁ 1 0 2 1, h₂ 0 1 2 1, z0112]
    simp
  · exact hd₂ 1 0 2
  · exact hd₁ 1 0 0
  · exact hd₁ 1 0 1
  · exact hd₁ 1 0 2
  · exact hd₁ 1 1 0
  · exact hd₁ 1 1 1
  · exact hd₁ 1 1 2
  · exact hd₁ 1 2 0
  · exact hd₁ 1 2 1
  · exact hd₁ 1 2 2
  · exact hd₂ 1 2 0
  · exact z1201
  · exact z1202
  · change D 1 2 1 0 = 0
    rw [h₂ 1 2 1 0, z1201]
    simp
  · exact hd₂ 1 2 1
  · exact z1212
  · change D 1 2 2 0 = 0
    rw [h₂ 1 2 2 0, z1202]
    simp
  · change D 1 2 2 1 = 0
    rw [h₂ 1 2 2 1, z1212]
    simp
  · exact hd₂ 1 2 2
  · exact hd₂ 2 0 0
  · change D 2 0 0 1 = 0
    rw [h₁ 2 0 0 1, z0201]
    simp
  · change D 2 0 0 2 = 0
    rw [h₁ 2 0 0 2, z0202]
    simp
  · change D 2 0 1 0 = 0
    rw [h₁ 2 0 1 0, h₂ 0 2 1 0, z0201]
    simp
  · exact hd₂ 2 0 1
  · change D 2 0 1 2 = 0
    rw [h₁ 2 0 1 2, z0212]
    simp
  · change D 2 0 2 0 = 0
    rw [h₁ 2 0 2 0, h₂ 0 2 2 0, z0202]
    simp
  · change D 2 0 2 1 = 0
    rw [h₁ 2 0 2 1, h₂ 0 2 2 1, z0212]
    simp
  · exact hd₂ 2 0 2
  · exact hd₂ 2 1 0
  · change D 2 1 0 1 = 0
    rw [h₁ 2 1 0 1, z1201]
    simp
  · change D 2 1 0 2 = 0
    rw [h₁ 2 1 0 2, z1202]
    simp
  · change D 2 1 1 0 = 0
    rw [h₁ 2 1 1 0, h₂ 1 2 1 0, z1201]
    simp
  · exact hd₂ 2 1 1
  · change D 2 1 1 2 = 0
    rw [h₁ 2 1 1 2, z1212]
    simp
  · change D 2 1 2 0 = 0
    rw [h₁ 2 1 2 0, h₂ 1 2 2 0, z1202]
    simp
  · change D 2 1 2 1 = 0
    rw [h₁ 2 1 2 1, h₂ 1 2 2 1, z1212]
    simp
  · exact hd₂ 2 1 2
  · exact hd₁ 2 0 0
  · exact hd₁ 2 0 1
  · exact hd₁ 2 0 2
  · exact hd₁ 2 1 0
  · exact hd₁ 2 1 1
  · exact hd₁ 2 1 2
  · exact hd₁ 2 2 0
  · exact hd₁ 2 2 1
  · exact hd₁ 2 2 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

/-- A positive actual tangent metric has an orthonormal basis. The auxiliary
norm is local to this pointwise algebraic construction. -/
theorem static_exists_orthonormalBasis (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p),
      ∀ i j, S.g.form p (b i) (b j) = if i = j then 1 else 0 := by
  classical
  let T := TangentSpace I3 p
  let C : InnerProductSpace.Core ℝ T :=
    { inner := fun u v => S.g.form p u v
      conj_inner_symm := fun u v => by simp [S.g.symmetric p u v]
      re_inner_nonneg := fun v => by
        change 0 ≤ S.g.form p v v
        by_cases h : v = 0
        · simp [h]
        · exact (S.riemannian p v h).le
      add_left := fun u v w => by simp
      smul_left := fun r u v => by simp
      definite := fun v h => by
        by_contra hv
        exact (S.riemannian p v hv).ne' h }
  let _ : InnerProductSpace.Core ℝ T := C
  let _ : NormedAddCommGroup T := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ T := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ T)
  let B := stdOrthonormalBasis ℝ T
  have hdim : Module.finrank ℝ T = 3 := by
    change Module.finrank ℝ Euc3 = 3
    simp [Euc3]
  let e : Fin 3 ≃ Fin (Module.finrank ℝ T) := finCongr hdim.symm
  let b := B.toBasis.reindex e.symm
  refine ⟨b, ?_⟩
  intro i j
  have hh := (orthonormal_iff_ite.mp B.orthonormal) (e i) (e j)
  change S.g.form p (B.toBasis (e i)) (B.toBasis (e j)) = _ at hh
  change S.g.form p ((B.toBasis.reindex e.symm) i) ((B.toBasis.reindex e.symm) j) = _
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  simpa [Function.Injective.eq_iff e.injective] using hh

theorem staticCurvature_first_skew (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (a b c : TangentSpace I3 p) :
    curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p a b c =
      - curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p b a c :=
  curvature_skew S.cov (FiberBundle.extend Euc3 a) (FiberBundle.extend Euc3 b)
    (FiberBundle.extend Euc3 c) p

/-- Actual Ricci as the ordinary trace of the true curvature operator in
a positive orthonormal tangent basis. -/
theorem staticRicci_orthonormal_sum (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p))
    (hb : ∀ i j, S.g.form p (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I3 p) :
    S.ricci p u v = ∑ i, S.g.form p
      (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p (b i) v u) (b i) := by
  classical
  let R := curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
  change LinearMap.trace ℝ (TangentSpace I3 p) ((R.flip v).flip u).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change (∑ i, LinearMap.toMatrix b b ((R.flip v).flip u).toLinearMap i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  let w := R (b i) v u
  change b.repr w i = S.g.form p w (b i)
  have eq : S.g.form p w (b i) = b.repr w i := calc
    _ = S.g.form p (∑ j, b.repr w j • b j) (b i) :=
      congrArg (fun z => S.g.form p z (b i)) (b.sum_repr w).symm
    _ = ∑ j, b.repr w j * (if j = i then 1 else 0) := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hb]
    _ = _ := by simp [mul_ite]
  exact eq.symm

theorem staticRicci_symmetric (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (u v : TangentSpace I3 p) : S.ricci p u v = S.ricci p v u := by
  obtain ⟨b, hb⟩ := static_exists_orthonormalBasis S p
  rw [staticRicci_orthonormal_sum S p b hb u v, staticRicci_orthonormal_sum S p b hb v u]
  apply Finset.sum_congr rfl
  intro i _
  let R := curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
  have hb₁ := curvatureTensor_bianchi S.cov S.cov_smooth S.cov_torsionFree p (b i) v u
  change R (b i) v u + R v u (b i) + R u (b i) v = 0 at hb₁
  rw [show R u (b i) v = -R (b i) u v from staticCurvature_first_skew S p u (b i) v] at hb₁
  have h := congrArg (fun w => S.g.form p w (b i)) hb₁
  simp only [map_add, add_apply, map_neg, neg_apply, map_zero, zero_apply] at h
  have hz := staticCurvature_metric_skew S p v u (b i) (b i)
  change S.g.form p (R v u (b i)) (b i) =
    - S.g.form p (R v u (b i)) (b i) at hz
  change S.g.form p (R (b i) v u) (b i) = S.g.form p (R (b i) u v) (b i)
  linarith only [h, hz]

theorem staticRicci_diagonal_sum (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p))
    (hb : ∀ i j, S.g.form p (b i) (b j) = if i = j then 1 else 0) :
    (∑ i, S.ricci p (b i) (b i)) = 2 * S.Λ := by
  classical
  have h := staticScalar_eq S p
  change S.g.metricTrace p (S.ricci p) = _ at h
  rw [staticMetricTrace_eq_inverseGram_sum S.g p b (S.ricci p)] at h
  have hg : ChartMetricGram.gram S.g p b = 1 := by
    ext i j
    exact (hb i j).trans (Matrix.one_apply (i := i) (j := j)).symm
  rw [hg] at h
  simp only [inv_one] at h
  simpa [Matrix.one_apply, ite_mul] using h

/-- The genuine three-dimensional Riemann curvature reconstruction in an
orthonormal basis; the curvature convention is R(a,b)c paired with d. -/
theorem staticSchouten_in_basis (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p))
    (hb : ∀ i j, S.g.form p (b i) (b j) = if i = j then 1 else 0)
    (i j k l : Fin 3) :
    S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
      (b i) (b j) (b k)) (b l) =
      S.ricci p (b j) (b k) * S.g.form p (b i) (b l) -
      S.ricci p (b i) (b k) * S.g.form p (b j) (b l) +
      S.ricci p (b i) (b l) * S.g.form p (b j) (b k) -
      S.ricci p (b j) (b l) * S.g.form p (b i) (b k) -
      S.Λ * (S.g.form p (b j) (b k) * S.g.form p (b i) (b l) -
        S.g.form p (b i) (b k) * S.g.form p (b j) (b l)) := by
  let r (i j : Fin 3) := S.ricci p (b i) (b j)
  let g (i j : Fin 3) := S.g.form p (b i) (b j)
  let R (i j k l : Fin 3) := S.g.form p
    (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p (b i) (b j) (b k)) (b l)
  let P (i j k l : Fin 3) :=
    r j k * g i l - r i k * g j l + r i l * g j k - r j l * g i k -
      S.Λ * (g j k * g i l - g i k * g j l)
  let D (i j k l : Fin 3) := R i j k l - P i j k l
  have hR₁ (i j k l : Fin 3) : R i j k l = -R j i k l := by
    dsimp only [R]
    rw [staticCurvature_first_skew S p (b i) (b j) (b k), map_neg, neg_apply]
  have hR₂ (i j k l : Fin 3) : R i j k l = -R i j l k :=
    staticCurvature_metric_skew S p (b i) (b j) (b k) (b l)
  have hD₁ (i j k l : Fin 3) : D i j k l = -D j i k l := by
    dsimp only [D]
    rw [hR₁ i j k l]
    dsimp only [P]
    ring
  have hD₂ (i j k l : Fin 3) : D i j k l = -D i j l k := by
    dsimp only [D]
    rw [hR₂ i j k l]
    dsimp only [P]
    ring
  have hRtr (i j : Fin 3) : (∑ a, R a j i a) = r i j :=
    (staticRicci_orthonormal_sum S p b hb (b i) (b j)).symm
  have hg (i j : Fin 3) : g i j = if i = j then 1 else 0 := hb i j
  have hr (i j : Fin 3) : r i j = r j i := staticRicci_symmetric S p (b i) (b j)
  have hsum : r 0 0 + r 1 1 + r 2 2 = 2 * S.Λ := by
    simpa only [Fin.sum_univ_three] using staticRicci_diagonal_sum S p b hb
  have hPtr (i j : Fin 3) : (∑ a, P a j i a) = r i j := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_three, P, hg] <;>
      norm_num <;>
      linarith only [hsum, hr 0 1, hr 0 2, hr 1 2]
  have hDtr (i j : Fin 3) : (∑ a, D a j i a) = 0 := by
    dsimp only [D]
    rw [Finset.sum_sub_distrib, hRtr, hPtr, sub_self]
  have hz := skewFour_zero_of_trace D hD₁ hD₂ hDtr i j k l
  exact sub_eq_zero.mp hz


private theorem staticClm_eq_on_basis {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    (B : Module.Basis (Fin 3) ℝ T) (L K : T →L[ℝ] ℝ)
    (h : ∀ i, L (B i) = K (B i)) (x : T) : L x = K x := by
  have heq : L.toLinearMap = K.toLinearMap := B.ext h
  exact DFunLike.congr_fun heq x

/-- Three-dimensional Schouten reconstruction on arbitrary actual tangent
vectors, still with the native curvature convention R(a,b)c paired with d. -/
theorem staticSchouten (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (a b c d : TangentSpace I3 p) :
    S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p a b c) d =
      S.ricci p b c * S.g.form p a d - S.ricci p a c * S.g.form p b d +
      S.ricci p a d * S.g.form p b c - S.ricci p b d * S.g.form p a c -
      S.Λ * (S.g.form p b c * S.g.form p a d - S.g.form p a c * S.g.form p b d) := by
  obtain ⟨B, hB⟩ := static_exists_orthonormalBasis S p
  let T := TangentSpace I3 p
  let G := S.g.form p
  let E := S.ricci p
  let R := curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
  let Q (a b c d : T) := E b c * G a d - E a c * G b d +
    E a d * G b c - E b d * G a c - S.Λ * (G b c * G a d - G a c * G b d)
  let Eqn (a b c d : T) : Prop := G (R a b c) d = Q a b c d
  have base (i j k l : Fin 3) : Eqn (B i) (B j) (B k) (B l) :=
    staticSchouten_in_basis S p B hB i j k l
  have stepD (a b c : T) (h : ∀ l, Eqn a b c (B l)) (d : T) : Eqn a b c d := by
    let L : T →L[ℝ] ℝ := G (R a b c)
    let K : T →L[ℝ] ℝ := (E b c) • G a - (E a c) • G b + (G b c) • E a -
      (G a c) • E b - S.Λ • ((G b c) • G a - (G a c) • G b)
    have hk (d₀ : T) : K d₀ = Q a b c d₀ := by
      simp only [K, Q, sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    have eq (i : Fin 3) : L (B i) = K (B i) := by
      rw [hk]
      exact h i
    exact (staticClm_eq_on_basis (T := TangentSpace I3 p) B L K eq d).trans (hk d)
  have stepC (a b d : T) (h : ∀ k, Eqn a b (B k) d) (c : T) : Eqn a b c d := by
    let L : T →L[ℝ] ℝ := (G.flip d).comp (R a b)
    let K : T →L[ℝ] ℝ := (G a d) • E b - (G b d) • E a + (E a d) • G b -
      (E b d) • G a - S.Λ • ((G a d) • G b - (G b d) • G a)
    have hk (c₀ : T) : K c₀ = Q a b c₀ d := by
      simp only [K, Q, sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    have eq (i : Fin 3) : L (B i) = K (B i) := by
      rw [hk]
      exact h i
    exact (staticClm_eq_on_basis (T := TangentSpace I3 p) B L K eq c).trans (hk c)
  have stepB (a c d : T) (h : ∀ j, Eqn a (B j) c d) (b : T) : Eqn a b c d := by
    let L : T →L[ℝ] ℝ := (G.flip d).comp ((R a).flip c)
    let K : T →L[ℝ] ℝ := (G a d) • E.flip c - (E a c) • G.flip d +
      (E a d) • G.flip c - (G a c) • E.flip d -
      S.Λ • ((G a d) • G.flip c - (G a c) • G.flip d)
    have hk (b₀ : T) : K b₀ = Q a b₀ c d := by
      simp only [K, Q, sub_apply, add_apply, smul_apply, smul_eq_mul]
      change G a d * E b₀ c - E a c * G b₀ d + E a d * G b₀ c -
        G a c * E b₀ d - S.Λ * (G a d * G b₀ c - G a c * G b₀ d) = _
      ring
    have eq (i : Fin 3) : L (B i) = K (B i) := by
      rw [hk]
      exact h i
    exact (staticClm_eq_on_basis (T := TangentSpace I3 p) B L K eq b).trans (hk b)
  have stepA (b c d : T) (h : ∀ i, Eqn (B i) b c d) (a : T) : Eqn a b c d := by
    let L : T →L[ℝ] ℝ := (G.flip d).comp ((R.flip b).flip c)
    let K : T →L[ℝ] ℝ := (E b c) • G.flip d - (G b d) • E.flip c +
      (G b c) • E.flip d - (E b d) • G.flip c -
      S.Λ • ((G b c) • G.flip d - (G b d) • G.flip c)
    have hk (a₀ : T) : K a₀ = Q a₀ b c d := by
      simp only [K, Q, sub_apply, add_apply, smul_apply, smul_eq_mul]
      change E b c * G a₀ d - G b d * E a₀ c + G b c * E a₀ d -
        E b d * G a₀ c - S.Λ * (G b c * G a₀ d - G b d * G a₀ c) = _
      ring
    have eq (i : Fin 3) : L (B i) = K (B i) := by
      rw [hk]
      exact h i
    exact (staticClm_eq_on_basis (T := TangentSpace I3 p) B L K eq a).trans (hk a)
  exact stepA b c d (fun i =>
    stepB (B i) c d (fun j =>
      stepC (B i) (B j) d (fun k => stepD (B i) (B j) (B k) (base i j k) d) c) b) a

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity

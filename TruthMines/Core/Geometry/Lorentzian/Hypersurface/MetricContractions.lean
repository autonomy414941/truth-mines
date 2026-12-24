module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.MeanCurvature
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex

/-! # Actual inverse-Gram contractions of native initial tensors

A single contraction and the double contraction of a covariant two-tensor
are evaluated in an arbitrary tangent basis by the inverse Gram matrix,
and in a positive orthonormal basis by the ordinary diagonal sums.
These are the basis-change identities required for comparing the
intrinsic Einstein initial constraints with their chart equations.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle Finset
open scoped ContDiff Manifold Topology BigOperators Matrix
namespace TruthMines.Core.Geometry.Lorentzian.ChartMetricGram
variable {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
local notation "Iₛ" => 𝓘(ℝ,X)
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [CompleteSpace X] in
/-- The inverse Gram entries are the contractions of actual coordinate
covectors against an orthonormal tangent basis. -/
theorem inverseGram_orthonormal (g : PseudoRiemannianMetric Iₛ S) (s : S)
    (e : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (b : Module.Basis κ ℝ (TangentSpace Iₛ s))
    (ob : ∀ p q, g.form s (b p) (b q) = if p = q then 1 else 0) (i j : ι) :
    (gram g s e)⁻¹ i j = ∑ a : κ, e.repr (b a) i * e.repr (b a) j := by
  classical
  let w : TangentSpace Iₛ s := (g.form s).inverse ((e.coord j).toContinuousLinearMap)
  have pair (v : TangentSpace Iₛ s) : g.form s w v = e.repr v j :=
    congrArg (fun L : TangentSpace Iₛ s →L[ℝ] ℝ => L v)
      ((g.form_isInvertible s).self_apply_inverse ((e.coord j).toContinuousLinearMap))
  have raised := congrFun (raise_components g s e w) i
  change (∑ a, (gram g s e)⁻¹ i a * g.form s w (e a)) = e.repr w i at raised
  simp_rw [pair] at raised
  have ih : (gram g s e)⁻¹ i j = e.repr w i := by
    simpa [Module.Basis.repr_self,Finsupp.single_apply,mul_ite] using raised
  let gf : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ :=
    { toFun := fun x => (g.form s x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }
  have repr (a : κ) : b.repr w a = e.repr (b a) j := by
    have h := repr_signedBasis gf b (fun _ => 1) (by simp) ob w a
    change b.repr w a = (1:ℝ) * g.form s w (b a) at h
    simpa only [one_mul,pair] using h
  calc
    _ = e.repr w i := ih
    _ = e.repr (∑ a, b.repr w a • b a) i :=
      congrArg (fun v => e.repr v i) (b.sum_repr w).symm
    _ = ∑ a, b.repr w a * e.repr (b a) i := by
      simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    _ = _ := by simp_rw [repr,mul_comm]

omit [CompleteSpace X] in
/-- A covariant contraction in arbitrary coordinates is the same actual
diagonal contraction in an orthonormal basis. -/
theorem contract_orthonormal (g : PseudoRiemannianMetric Iₛ S) (s : S)
    (e : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (b : Module.Basis κ ℝ (TangentSpace Iₛ s))
    (ob : ∀ p q, g.form s (b p) (b q) = if p = q then 1 else 0)
    (P : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ) :
    (∑ i : ι, ∑ j : ι, (gram g s e)⁻¹ i j * P (e i) (e j)) = ∑ a : κ, P (b a) (b a) := by
  classical
  have expand (a : κ) :
      P (b a) (b a) = ∑ i, ∑ j, e.repr (b a) i * e.repr (b a) j * P (e i) (e j) := by
    calc
      _ = P (∑ i, e.repr (b a) i • e i) (∑ j, e.repr (b a) j • e j) := by
        simp only [e.sum_repr]
      _ = _ := by
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  symm
  calc
    _ = ∑ a, ∑ i, ∑ j, e.repr (b a) i * e.repr (b a) j * P (e i) (e j) :=
      Finset.sum_congr rfl fun a _ => expand a
    _ = ∑ i, ∑ a, ∑ j, e.repr (b a) i * e.repr (b a) j * P (e i) (e j) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, e.repr (b a) i * e.repr (b a) j * P (e i) (e j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,← inverseGram_orthonormal g s e b ob]

omit [CompleteSpace X] in
/-- The actual squared tensor norm in any basis is the double inverse-Gram
contraction, equal to the sum of its squared orthonormal entries. -/
theorem normSq_orthonormal (g : PseudoRiemannianMetric Iₛ S) (s : S)
    (e : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (b : Module.Basis κ ℝ (TangentSpace Iₛ s))
    (ob : ∀ p q, g.form s (b p) (b q) = if p = q then 1 else 0)
    (K : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ l : ι, (gram g s e)⁻¹ i a * (gram g s e)⁻¹ j l *
      K (e i) (e j) * K (e a) (e l)) = ∑ p : κ, ∑ q : κ, (K (b p) (b q))^2 := by
  classical
  let G := (gram g s e)⁻¹
  let T (i j a l : ι) := G i a * G j l * K (e i) (e j) * K (e a) (e l)
  have first (j l : ι) :
      (∑ i, ∑ a, G i a * (K (e i) (e j) * K (e a) (e l))) =
        ∑ p, K (b p) (e j) * K (b p) (e l) := by
    let P : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ :=
      { toFun := fun u => (K u (e j)) • K.flip (e l)
        map_add' := by intro x y; simp only [map_add,LinearMap.add_apply,add_smul]
        map_smul' := by intro r x; simp only [RingHom.id_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_smul] }
    exact contract_orthonormal g s e b ob P
  have second (p : κ) :
      (∑ j, ∑ l, G j l * (K (b p) (e j) * K (b p) (e l))) =
        ∑ q, K (b p) (b q) * K (b p) (b q) := by
    let P : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ :=
      { toFun := fun u => (K (b p) u) • K (b p)
        map_add' := by intro x y; rw [map_add,add_smul]
        map_smul' := by intro r x; simp only [RingHom.id_apply,map_smul,smul_eq_mul,mul_smul] }
    exact contract_orthonormal g s e b ob P
  change (∑ i, ∑ j, ∑ a, ∑ l, T i j a l) = _
  calc
    _ = ∑ j, ∑ i, ∑ a, ∑ l, T i j a l := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ a, T i j a l := by
      apply Finset.sum_congr rfl; intro j _
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, ∑ a, T i j a l :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ l, G j l * (∑ i, ∑ a, G i a * (K (e i) (e j) * K (e a) (e l))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro a _
      dsimp [T]; ring
    _ = ∑ j, ∑ l, ∑ p, G j l * (K (b p) (e j) * K (b p) (e l)) := by
      simp_rw [first, Finset.mul_sum]
    _ = ∑ j, ∑ p, ∑ l, G j l * (K (b p) (e j) * K (b p) (e l)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ p, ∑ j, ∑ l, G j l * (K (b p) (e j) * K (b p) (e l)) := Finset.sum_comm
    _ = _ := by simp_rw [second,pow_two]

end TruthMines.Core.Geometry.Lorentzian.ChartMetricGram

module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondForm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Signed trace contractions on the native hypersurface

An orthonormal basis of the actual positive induced metric extends by the
actual unit normal to a signed orthonormal ambient basis. Trace identities
therefore compute the existing intrinsic Ricci tensors without new
coordinate definitions.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle Finset
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

section Algebra

variable {T ι : Type*} [AddCommGroup T] [Module ℝ T] [Fintype ι] [DecidableEq ι]

/-- Coordinates in an actual signed orthonormal basis are the signed
metric pairings. -/
theorem repr_signedBasis (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ)
    (b : Module.Basis ι ℝ T) (ε : ι → ℝ) (he : ∀ i, ε i * ε i = 1)
    (gram : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (v : T) (i : ι) : b.repr v i = ε i * g v (b i) := by
  classical
  have hh : g v (b i) = b.repr v i * ε i := by
    calc
      _ = g (∑ j, b.repr v j • b j) (b i) :=
        congrArg (fun w => g w (b i)) (b.sum_repr v).symm
      _ = ∑ j, b.repr v j * (if j = i then ε j else 0) := by
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,gram]
      _ = _ := by simp [mul_ite]
  rw [hh]
  calc
    _ = b.repr v i * 1 := (mul_one _).symm
    _ = b.repr v i * (ε i * ε i) := by rw [he]
    _ = _ := by ring

/-- The ordinary trace in a signed orthonormal basis is the signed sum of
the genuine lowered diagonal coefficients. -/
theorem trace_signedBasis (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ)
    (b : Module.Basis ι ℝ T) (ε : ι → ℝ) (he : ∀ i, ε i * ε i = 1)
    (gram : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (F : T →ₗ[ℝ] T) :
    LinearMap.trace ℝ T F = ∑ i, ε i * g (F (b i)) (b i) := by
  classical
  have : FiniteDimensional ℝ T := b.finiteDimensional_of_finite
  have repr (v : T) (i : ι) : b.repr v i = ε i * g v (b i) :=
    repr_signedBasis g b ε he gram v i
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_congr rfl
  intro i _
  change (LinearMap.toMatrix b b F) i i = _
  rw [LinearMap.toMatrix_apply]
  exact repr _ _

end Algebra

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace PseudoRiemannianMetric

omit [CompleteSpace X] in
/-- A positive metric form has an actual finite orthonormal basis in
each tangent space. Only the auxiliary inner-product norm is local to
this algebraic construction. -/
theorem exists_orthonormalBasis_of_positive (g : PseudoRiemannianMetric Iₛ S)
    (positive : ∀ s : S, ∀ v : TangentSpace Iₛ s, v ≠ 0 → 0 < g.form s v v) (s : S) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace Iₛ s))) ℝ (TangentSpace Iₛ s),
      ∀ i j, g.form s (b i) (b j) = if i = j then 1 else 0 := by
  classical
  let T := TangentSpace Iₛ s
  let C : InnerProductSpace.Core ℝ T :=
    { inner := fun u v => g.form s u v
      conj_inner_symm := fun u v => by simp [g.symmetric s u v]
      re_inner_nonneg := fun v => by
        change 0 ≤ g.form s v v
        by_cases h : v = 0
        · simp [h]
        · exact (positive s v h).le
      add_left := fun u v w => by simp
      smul_left := fun u v r => by simp
      definite := fun v h => by
        by_contra hv
        exact (positive s v hv).ne' h }
  let _ : InnerProductSpace.Core ℝ T := C
  let _ : NormedAddCommGroup T := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ T := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ T)
  let B := stdOrthonormalBasis ℝ T
  refine ⟨B.toBasis,?_⟩
  intro i j
  have hh := (orthonormal_iff_ite.mp B.orthonormal) i j
  change g.form s (B.toBasis i) (B.toBasis j) = _ at hh
  exact hh

end PseudoRiemannianMetric

namespace SpacelikeMarking
variable (m : SpacelikeMarking G X S)

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The induced positive metric has an actual orthonormal tangent basis. -/
theorem exists_induced_orthonormalBasis (s : S) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace Iₛ s))) ℝ (TangentSpace Iₛ s),
      ∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0 :=
  m.inducedMetric.exists_orthonormalBasis_of_positive m.inducedForm_positive s

namespace GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D)

/-- Together with the actual unit normal, the pushed-forward orthonormal
basis of the hypersurface is a genuine signed ambient tangent basis. -/
theorem exists_signedBasis (L : (ℝ × X) ≃L[ℝ] V) {ι : Type*} (s : S) (hs : s ∈ A.domain)
    (b : Module.Basis ι ℝ (TangentSpace Iₛ s)) :
    ∃ B : Module.Basis (Unit ⊕ ι) ℝ (TangentSpace Iₘ (m.map s)),
      B (Sum.inl ()) = m.normal s ∧ ∀ i, B (Sum.inr i) = mfderiv Iₛ Iₘ m.map s (b i) := by
  let du := A.chart_invertible.mfderiv hs.1
  have ap := A.ambientChart_point L s hs
  obtain ⟨e,he⟩ := AtlasConnection.mvfderiv_chart_isInvertible _ (A.ambientChart_atlas L) ap
  let B := ((Module.Basis.singleton Unit ℝ).prod (b.map du.toLinearEquiv)).map
    (L.toLinearEquiv.trans e.symm.toLinearEquiv)
  refine ⟨B,?_,?_⟩
  · have eq : B (Sum.inl ()) = e.symm (L (1,0)) := by
      change e.symm (L (((Module.Basis.singleton Unit ℝ).prod (b.map du.toLinearEquiv)) (Sum.inl ()))) = _
      simp [Module.Basis.prod_apply]
    rw [eq,← A.normal_field_slice L s hs]
    apply e.injective
    rw [e.apply_symm_apply]
    change L (1,0) = e.toContinuousLinearMap (AtlasChart.field (A.ambientChart L) (L (1,0)) (m.map s))
    rw [he]
    exact (AtlasChart.push_field (A.ambientChart L) (A.ambientChart_atlas L) (L (1,0)) ap).symm
  · intro i
    have eq : B (Sum.inr i) = e.symm (L (0,mfderiv Iₛ Iₛ A.u s (b i))) := by
      change e.symm (L (((Module.Basis.singleton Unit ℝ).prod (b.map du.toLinearEquiv)) (Sum.inr i))) = _
      rw [Module.Basis.prod_apply]
      rfl
    have hu : AtlasChart.field A.u (mfderiv Iₛ Iₛ A.u s (b i)) s = b i :=
      (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas _ hs.1)
    rw [eq]
    calc
      _ = A.adaptedField L (0,mfderiv Iₛ Iₛ A.u s (b i)) (m.map s) := by
        apply e.injective
        rw [e.apply_symm_apply]
        change _ = e.toContinuousLinearMap (AtlasChart.field (A.ambientChart L) _ (m.map s))
        rw [he]
        exact (AtlasChart.push_field _ (A.ambientChart_atlas L) _ ap).symm
      _ = _ := (A.spatial_field_slice L s hs _).trans (congrArg (mfderiv Iₛ Iₘ m.map s) hu)


/-- Ricci contraction in the actual ambient signed orthonormal basis. -/
theorem ambientRicci_trace (L : (ℝ × X) ≃L[ℝ] V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (htor : D.torsion = 0) (s : S) (hs : s ∈ A.domain)
    (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (gram : ∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace Iₘ (m.map s)) :
    CurvatureOperator.ricciTensor D hreg htor (m.map s) u v =
      -G.form (m.map s) (CurvatureOperator.curvatureTensor D hreg htor (m.map s) (m.normal s) v u) (m.normal s) +
      ∑ i, G.form (m.map s) (CurvatureOperator.curvatureTensor D hreg htor (m.map s)
        (mfderiv Iₛ Iₘ m.map s (b i)) v u) (mfderiv Iₛ Iₘ m.map s (b i)) := by
  classical
  obtain ⟨B,Bn,Bs⟩ := A.exists_signedBasis L s hs b
  let ε : Unit ⊕ ι → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)
  have ε2 (i : Unit ⊕ ι) : ε i * ε i = 1 := by cases i <;> norm_num [ε]
  have bg (i j : Unit ⊕ ι) : G.form (m.map s) (B i) (B j) = if i = j then ε i else 0 := by
    rcases i with i | i <;> rcases j with j | j
    · cases i
      cases j
      simpa [Bn,ε] using m.unit s
    · cases i
      simp [Bn,Bs,m.orth]
    · cases j
      rw [G.symmetric]
      simp [Bn,Bs,m.orth]
    · simpa [Bs,ε,SpacelikeMarking.inducedMetric,SpacelikeMarking.inducedForm] using gram i j
  let R := CurvatureOperator.curvatureTensor D hreg htor (m.map s)
  let F := ((R.flip v).flip u).toLinearMap
  -- The inner argument is also regarded as an ordinary linear form.
  let gf : TangentSpace Iₘ (m.map s) →ₗ[ℝ] TangentSpace Iₘ (m.map s) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (G.form (m.map s) x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }
  have tr := trace_signedBasis gf B ε ε2 bg F
  change LinearMap.trace ℝ (TangentSpace Iₘ (m.map s)) F =
    ∑ i, ε i * G.form (m.map s) (R (B i) v u) (B i) at tr
  rw [Fintype.sum_sum_type] at tr
  simp only [Fintype.sum_unique,ε,Sum.elim_inl,Sum.elim_inr,Bn,Bs,neg_one_mul,one_mul] at tr
  exact tr

end GaussianPatch

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The ordinary Ricci trace on the induced metric using its actual
orthonormal tangent basis. -/
theorem inducedRicci_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ConnS) (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
    (stor : C.torsion = 0) (s : S)
    (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (gram : ∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace Iₛ s) :
    CurvatureOperator.ricciTensor C sreg stor s u v =
      ∑ i, m.inducedMetric.form s (CurvatureOperator.curvatureTensor C sreg stor s (b i) v u) (b i) := by
  let R := CurvatureOperator.curvatureTensor C sreg stor s
  let F := ((R.flip v).flip u).toLinearMap
  let gf : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ :=
    { toFun := fun x => (m.inducedMetric.form s x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }
  have tr := trace_signedBasis gf b (fun _ => 1) (by simp) gram F
  change LinearMap.trace ℝ (TangentSpace Iₛ s) F =
    ∑ i, (1:ℝ) * m.inducedMetric.form s (R (b i) v u) (b i) at tr
  simp only [one_mul] at tr
  exact tr

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

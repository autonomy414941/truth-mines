module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.MeanCurvature
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-! # Intrinsic Hamiltonian and momentum constraints

Contracting the native Gauss and Codazzi relations in an actual
orthonormal tangent basis proves the vacuum constraint equations on
any embedded spacelike hypersurface. Both sides use the actual
Levi-Civita connection and genuine curvature, not an assumed coordinate
constraint or an independent component model.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle Finset
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking.GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D) (L : (ℝ × X) ≃L[ℝ] V)
  (K : ∀ s : S, TangentSpace 𝓘(ℝ,X) s →L[ℝ] TangentSpace 𝓘(ℝ,X) s →L[ℝ] ℝ)
  (C : CovariantDerivative 𝓘(ℝ,X) X (TangentSpace 𝓘(ℝ,X) : S → Type _))

/-- The Hamiltonian and momentum constraints obtained by contraction in
any actual orthonormal spatial basis. The scalar curvature, trace, squared
norm and divergence here are their ordinary finite basis expressions. -/
theorem nativeVacuumConstraints
    (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (smet : m.inducedMetric.Compatible C) (stor : C.torsion = 0)
    (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
    (hK : m.HasSecondForm K)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (symK : ∀ s v w, K s v w = K s w v)
    (s : S) (hs : s ∈ A.domain)
    (eqK : K s = m.normalDerivativeForm D (A.adaptedField L (1,0)) s)
    (vac : CurvatureOperator.ricciTensor D hreg htor (m.map s) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (gram : ∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0) :
    ((∑ i, CurvatureOperator.ricciTensor C sreg stor s (b i) (b i)) +
      (m.meanCurvature K s)^2 - ∑ i, ∑ j, (K s (b i) (b j))^2 = 0) ∧
      ∀ v : TangentSpace Iₛ s,
        (∑ i, covariantSecondFormAt C K s (b i) (b i) v) -
          mvfderiv Iₛ (m.meanCurvature K) s v = 0 := by
  classical
  let p := m.map s
  let n := m.normal s
  let g := G.toPseudoRiemannianMetric
  let h := m.inducedMetric
  let e := fun i => mfderiv Iₛ Iₘ m.map s (b i)
  let R := CurvatureOperator.curvatureTensor D hreg htor p
  let Scurv := CurvatureOperator.curvatureTensor C sreg stor s
  have skew (u v w : TangentSpace Iₘ p) : R u v w = -R v u w := by
    change CurvatureOperator.pointCurvature D p u v w = -CurvatureOperator.pointCurvature D p v u w
    exact CurvatureOperator.curvature_skew D _ _ _ _
  have metricSkew (u v w z : TangentSpace Iₘ p) :
      g.form p (R u v w) z = -g.form p (R u v z) w :=
    CurvatureOperator.curvatureTensor_metric_skew g D hmet hreg htor p u v w z
  have ric (u v : TangentSpace Iₘ p) :
      -g.form p (R n v u) n + ∑ i, g.form p (R (e i) v u) (e i) = 0 := by
    have hr := A.ambientRicci_trace L hreg htor s hs b gram u v
    rw [vac,zero_apply,zero_apply] at hr
    exact hr.symm
  have nzero (v : TangentSpace Iₘ p) : g.form p (R n v n) n = 0 := by
    have q := metricSkew n v n n
    linarith
  have nn : ∑ i, g.form p (R (e i) n n) (e i) = 0 := by
    have q := ric n n
    rw [nzero n,neg_zero,zero_add] at q
    exact q
  have scalar : ∑ i, ∑ j, g.form p (R (e j) (e i) (e i)) (e j) = 0 := by
    calc
      _ = ∑ i, g.form p (R n (e i) (e i)) n := by
        apply Finset.sum_congr rfl
        intro i _
        have q := ric (e i) (e i)
        linarith
      _ = ∑ i, g.form p (R (e i) n n) (e i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [metricSkew n (e i) (e i) n,skew n (e i) n,map_neg,neg_apply,neg_neg]
      _ = 0 := nn
  have gauss (i j : ι) :
      g.form p (R (e j) (e i) (e i)) (e j) =
        h.form s (Scurv (b j) (b i) (b i)) (b j) +
          K s (b i) (b i) * K s (b j) (b j) - (K s (b i) (b j))^2 := by
    have eq := A.nativeGauss L K C hmet htor hreg smet stor sreg hK smoothK s hs eqK (b j) (b i) (b i) (b j)
    rw [symK s (b j) (b i),← pow_two] at eq
    exact eq
  have ris (i : ι) :
      ∑ j, h.form s (Scurv (b j) (b i) (b i)) (b j) =
        CurvatureOperator.ricciTensor C sreg stor s (b i) (b i) :=
    (m.inducedRicci_trace C sreg stor s b gram (b i) (b i)).symm
  constructor
  · rw [m.meanCurvature_eq_sum K s b gram]
    simp_rw [gauss,Finset.sum_sub_distrib,Finset.sum_add_distrib,ris] at scalar
    have hh : (∑ i, ∑ j, K s (b i) (b i) * K s (b j) (b j)) =
        (∑ i, K s (b i) (b i))^2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,pow_two]
    rw [hh] at scalar
    exact scalar
  · intro v
    rw [(m.meanCurvature_rate K C smet smoothK s b gram v).2,← Finset.sum_sub_distrib]
    let dv := mfderiv Iₛ Iₘ m.map s v
    have hr := ric n dv
    rw [nzero dv,neg_zero,zero_add] at hr
    have mom (i : ι) :
        g.form p (R (e i) dv n) (e i) =
        -(covariantSecondFormAt C K s (b i) (b i) v -
          covariantSecondFormAt C K s v (b i) (b i)) := by
      have hc := A.nativeCodazzi K C L hmet htor hreg smet stor sreg hK smoothK s hs eqK (b i) v (b i)
      rw [covariantSecondFormAt_symmetric C K symK s (b i) v (b i)] at hc
      rw [metricSkew (e i) dv n (e i),hc]
    simp_rw [mom,Finset.sum_neg_distrib] at hr
    linarith

end SpacelikeMarking.GaussianPatch

namespace SpacelikeMarking

/-- The complete native hypersurface geometry, in one downstream interface.
It contains the actual first and second forms, their smoothness and
geometric characterization, the uncontracted Gauss and Codazzi equations
on all tangent vectors, and their vacuum contractions. -/
structure NativeGaussCodazzi (m : SpacelikeMarking G X S) (D : Conn)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (C : ConnS) (stor : C.torsion = 0)
    (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) : Prop where
  compatible : m.inducedMetric.Compatible C
  second_smooth : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞ (fun s => TotalSpace.mk' Bilin s (K s))
  symmetric : ∀ s u v, K s u v = K s v u
  second : m.HasSecondForm K
  gauss : ∀ (s : S) (u v w x : TangentSpace Iₛ s),
    G.form (m.map s) (CurvatureOperator.curvatureTensor D hreg htor (m.map s)
      (mfderiv Iₛ Iₘ m.map s u) (mfderiv Iₛ Iₘ m.map s v) (mfderiv Iₛ Iₘ m.map s w))
      (mfderiv Iₛ Iₘ m.map s x) =
    m.inducedMetric.form s (CurvatureOperator.curvatureTensor C sreg stor s u v w) x +
      K s v w * K s u x - K s u w * K s v x
  codazzi : ∀ (s : S) (u v w : TangentSpace Iₛ s),
    G.form (m.map s) (CurvatureOperator.curvatureTensor D hreg htor (m.map s)
      (mfderiv Iₛ Iₘ m.map s u) (mfderiv Iₛ Iₘ m.map s v) (mfderiv Iₛ Iₘ m.map s w))
      (m.normal s) =
      covariantSecondFormAt C K s u v w - covariantSecondFormAt C K s v u w
  orthonormal : ∀ s : S,
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace Iₛ s))) ℝ (TangentSpace Iₛ s),
      ∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0
  constraints : ∀ (s : S), CurvatureOperator.ricciTensor D hreg htor (m.map s) = 0 →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace Iₛ s)),
        (∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0) →
        ((∑ i, CurvatureOperator.ricciTensor C sreg stor s (b i) (b i)) +
          (m.meanCurvature K s)^2 - ∑ i, ∑ j, (K s (b i) (b j))^2 = 0) ∧
        ∀ v, (∑ i, covariantSecondFormAt C K s (b i) (b i) v) -
          mvfderiv Iₛ (m.meanCurvature K) s v = 0

/-- Construct the entire Gauss-Codazzi geometry for any genuine spacelike
embedding with its prescribed unit normal and a smooth compatible
torsion-free ambient connection. The first and second forms are not
assumed; the native induced connection, full curvature identities and
vacuum constraints are outputs. -/
theorem exists_nativeGaussCodazzi (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (D : Conn) (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U) :
    ∃ (C : ConnS) (stor : C.torsion = 0)
      (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
      (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ),
      m.NativeGaussCodazzi D htor hreg C stor sreg K := by
  obtain ⟨C,smet,stor⟩ := AtlasConnection.existsCompatibleTorsionFree m.inducedMetric
  have sreg := m.inducedMetric.compatible_torsionFree_smooth C smet stor
  let L : (ℝ × X) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq dim
  obtain ⟨K,smoothK,symK,hK,eqK⟩ := m.exists_nativeSecondForm L D hmet htor
  refine ⟨C,stor,sreg,K,⟨smet,smoothK,symK,hK,?_,?_,m.exists_induced_orthonormalBasis,?_⟩⟩
  · intro s u v w x
    obtain ⟨A,hs⟩ := m.exists_gaussianPatch dim D hmet htor s
    exact A.nativeGauss L K C hmet htor hreg smet stor sreg hK smoothK s hs (eqK A s hs) u v w x
  · intro s u v w
    obtain ⟨A,hs⟩ := m.exists_gaussianPatch dim D hmet htor s
    exact A.nativeCodazzi K C L hmet htor hreg smet stor sreg hK smoothK s hs (eqK A s hs) u v w
  · intro s hvac ι _ _ b gram
    obtain ⟨A,hs⟩ := m.exists_gaussianPatch dim D hmet htor s
    exact A.nativeVacuumConstraints L K C hmet htor hreg smet stor sreg hK smoothK symK s hs
      (eqK A s hs) hvac b gram


/-- Genuine initial forms and both vacuum constraints for a spacelike
embedding in a smooth vacuum spacetime. The ambient connection is supplied
by the existing vacuum predicate; the induced connection and second form
are constructed. The full uncontracted identities are returned by
`exists_nativeGaussCodazzi`. -/
theorem vacuum_initialForms (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (vac : G.IsVacuum) :
    ∃ (C : ConnS) (stor : C.torsion = 0)
      (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
      (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ),
      m.inducedMetric.Compatible C ∧
      ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞ (fun s => TotalSpace.mk' Bilin s (K s)) ∧
      (∀ s u v, K s u v = K s v u) ∧ m.HasSecondForm K ∧
      ∀ (s : S) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace Iₛ s)),
        (∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0) →
        ((∑ i, CurvatureOperator.ricciTensor C sreg stor s (b i) (b i)) +
          (m.meanCurvature K s)^2 - ∑ i, ∑ j, (K s (b i) (b j))^2 = 0) ∧
        ∀ v, (∑ i, covariantSecondFormAt C K s (b i) (b i) v) -
          mvfderiv Iₛ (m.meanCurvature K) s v = 0 := by
  obtain ⟨D,hmet,htor,hreg,hvac⟩ := vac
  obtain ⟨C,stor,sreg,K,H⟩ := m.exists_nativeGaussCodazzi dim D hmet htor hreg
  exact ⟨C,stor,sreg,K,H.compatible,H.second_smooth,H.symmetric,H.second,
    fun s _ _ _ b gram => H.constraints s (hvac (m.map s)) b gram⟩

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

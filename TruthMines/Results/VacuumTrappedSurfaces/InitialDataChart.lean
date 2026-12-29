module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ChartData
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondTensor
public import TruthMines.Results.VacuumTrappedSurfaces.GaussianConstraints
public import TruthMines.Results.VacuumTrappedSurfaces.EmbeddedInitialForms
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.ChartGeometry

/-! # From true intrinsic initial data to the established local Einstein PDE

The native constraints on an arbitrary three-manifold imply the exact
existing three-dimensional coordinate vacuum constraints in every smooth
atlas chart. No coordinate constraints are additional hypotheses.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle
open scoped ContDiff Manifold Topology BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
namespace TruthMines.VacuumTrappedSurfaces.InitialDataChart
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ,Vec3) ∞ S]
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "Conn" => CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _)
abbrev basis3 : Module.Basis (Fin 3) ℝ Vec3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
local notation "β" => basis3

private theorem basis_apply (i : Fin 3) : β i = basisVec3 i :=
  EuclideanSpace.basisFun_apply (Fin 3) ℝ i

/-- The metric of the genuine initial data on a real manifold atlas chart. -/
def metric (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3) : Sym2Field3 :=
  formCoordinates c d.metric.form

/-- The second form of the same data on the same chart. -/
def second (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3) : Sym2Field3 :=
  formCoordinates c d.second

/-- On a boundaryless chart, the pre-existing marked-development coordinate
form is exactly the pre-existing divergence Gram matrix. This connects the
same metric interface to both the Einstein and divergence APIs. -/
theorem metric_eq_divergenceGram (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) {y : Vec3} (hy : y∈c.target) :
    metric d c y = ManifoldDivergence.chartGram d.metric c y := by
  ext i j
  have E : ((c.extend I₃).symm : Vec3 → S) = c.symm := by
    rw [c.extend_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id]
  have der (k : Fin 3) : mfderivWithin I₃ I₃ (c.extend I₃).symm (range I₃) y (EuclideanSpace.single k 1) =
      AtlasChart.field c (basisVec3 k) (c.symm y) := by
    rw [E,show range I₃ = univ by simp,mfderivWithin_univ]
    exact (AtlasChart.field_eq_inverse_derivative c hc hy (basisVec3 k)).symm
  unfold metric formCoordinates ManifoldDivergence.chartGram
  rw [der,der]
  rfl

omit [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S] in
private theorem extendTarget (c : OpenPartialHomeomorph S Vec3) : (c.extend I₃).target = c.target := by
  rw [c.extend_target',modelWithCornersSelf_coe,Set.image_id]

theorem chart_smooth (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    (∀ i j, ContDiffOn ℝ ∞ (fun y => metric d c y i j) c.target) ∧
    ∀ i j, ContDiffOn ℝ ∞ (fun y => second d c y i j) c.target := by
  constructor
  · intro i j
    have R := ManifoldDivergence.chartGram_contDiffOn d.metric hc i j
    rw [extendTarget] at R
    exact R.congr (fun y hy => congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (metric_eq_divergenceGram d c hc hy))
  · intro i j
    exact AtlasChart.formInChart_smooth c hc d.second d.second_smooth (basisVec3 i) (basisVec3 j)

private theorem metricSymm (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3) (y : Vec3) :
    (metric d c y).IsSymm := by
  ext i j
  change metric d c y j i = metric d c y i j
  exact d.metric.symmetric _ _ _

private theorem metricEq (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (p : S) (hp : p ∈ c.source) (B : Module.Basis (Fin 3) ℝ (TangentSpace I₃ p))
    (hB : ∀ i, B i = AtlasChart.field c (β i) p) :
    metric d c (c p) = ChartMetricGram.gram d.metric p B := by
  ext i j
  unfold metric formCoordinates ChartMetricGram.gram
  rw [←basis_apply i,←basis_apply j,c.left_inv hp,hB,hB]

private theorem secondEq (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (p : S) (hp : p ∈ c.source) (B : Module.Basis (Fin 3) ℝ (TangentSpace I₃ p))
    (hB : ∀ i, B i = AtlasChart.field c (β i) p) (i j : Fin 3) :
    second d c (c p) i j = d.second p (B i) (B j) := by
  unfold second formCoordinates
  rw [←basis_apply i,←basis_apply j,c.left_inv hp,hB,hB]

private theorem coeffEq (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : Conn) (hmet : d.metric.Compatible C) (ht : C.torsion = 0)
    (p : S) (hp : p ∈ c.source) (k i j : Fin 3) :
    AtlasChart.connectionCoefficient β c C p k i j =
      christoffel3 (metric d c) (c p) k i j := by
  rw [AtlasChart.connectionCoefficient_eq_gram β d.metric c C hmet ht hc p hp k i j]
  simp only [christoffel3,pderiv3,metric,formCoordinates,basis_apply]
  rfl

private theorem ricciEq (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : Conn) (hmet : d.metric.Compatible C) (ht : C.torsion = 0)
    (hs : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn Vec3 ∞ C.toFun U)
    (p : S) (hp : p ∈ c.source) (i j : Fin 3) :
    CurvatureOperator.ricciTensor C hs ht p (AtlasChart.field c (β i) p)
      (AtlasChart.field c (β j) p) = ricci3 (metric d c) (c p) i j := by
  let Γ := christoffel3 (metric d c)
  have rate (a k i j : Fin 3) : AtlasChart.connectionCoefficientRate β c C p a k i j =
      pderiv3 a (fun y => Γ y k i j) (c p) := by
    unfold AtlasChart.connectionCoefficientRate pderiv3
    rw [basis_apply]
    apply congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 a))
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
    have h := coeffEq d c hc C hmet ht (c.symm y) (c.map_target hy) k i j
    rwa [c.right_inv hy] at h
  have sym (y : Vec3) (k i j : Fin 3) : Γ y k i j = Γ y k j i :=
    christoffel3_symm (metricSymm d c) y k i j
  have ds (a k i j : Fin 3) :
      pderiv3 a (fun y => Γ y k i j) (c p) = pderiv3 a (fun y => Γ y k j i) (c p) :=
    congrArg (fun F : Vec3 → ℝ => pderiv3 a F (c p)) (funext fun y => sym y k i j)
  rw [AtlasChart.ricciTensor_basis β c hc C hs ht hp j i]
  simp_rw [rate,coeffEq d c hc C hmet ht p hp]
  unfold ricci3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change pderiv3 a (fun y => Γ y a j i) (c p) - pderiv3 j (fun y => Γ y a a i) (c p) +
      ∑ k, (Γ (c p) k j i * Γ (c p) a a k - Γ (c p) k a i * Γ (c p) a j k) =
    pderiv3 a (fun y => Γ y a i j) (c p) - pderiv3 j (fun y => Γ y a i a) (c p) +
      ∑ k, (Γ (c p) a a k * Γ (c p) k i j - Γ (c p) a j k * Γ (c p) k i a)
  rw [ds a a j i,ds j a a i]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [sym (c p) k j i,sym (c p) k a i]
  ring

private theorem covariantEq (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : Conn) (hmet : d.metric.Compatible C) (ht : C.torsion = 0)
    (p : S) (hp : p ∈ c.source) (a b i : Fin 3) :
    SpacelikeMarking.covariantSecondFormAt C d.second p
      (AtlasChart.field c (β a) p) (AtlasChart.field c (β b) p) (AtlasChart.field c (β i) p) =
      pderiv3 a (fun y => second d c y b i) (c p) -
        (∑ k, christoffel3 (metric d c) (c p) k a b * second d c (c p) k i) -
        ∑ k, christoffel3 (metric d c) (c p) k a i * second d c (c p) b k := by
  let E := fun j : Fin 3 => AtlasChart.field c (β j) p
  let Γ := christoffel3 (metric d c) (c p)
  have symbol (a b : Fin 3) :
      AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c C p (β b) (β a)) p =
        ∑ k, Γ k a b • E k := by
    have eq := (AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Vec3) c hc C hp (β b) (β a)).trans
      (AtlasChart.connectionSymbol_apply β c hc C hp (β b) (β a)).symm
    rw [eq]
    let v := AtlasChart.connectionSymbol β c C p (β b) (β a)
    have rep (k : Fin 3) : basis3.repr v k = Γ k a b := by
      change basis3.repr (AtlasChart.connectionSymbol β c C p (β b) (β a)) k = _
      rw [AtlasChart.connectionSymbol_basis]
      exact coeffEq d c hc C hmet ht p hp k a b
    change (mfderiv I₃ I₃ c p).inverse v = ∑ k, Γ k a b • (mfderiv I₃ I₃ c p).inverse (β k)
    rw [← basis3.sum_repr v]
    simp only [map_sum,map_smul,rep]
  have sec (j k : Fin 3) : d.second p (E j) (E k) = second d c (c p) j k := by
    unfold second formCoordinates
    rw [c.left_inv hp]
    simp only [E,basis_apply]
  rw [← SpacelikeMarking.covariantSecondForm_eqAt c hc d.second C d.second_smooth p hp _ _ _
    (AtlasChart.field_mdifferentiable c hc (β b) hp) (AtlasChart.field_mdifferentiable c hc (β i) hp),
    SpacelikeMarking.covariantSecondForm_chart c hc d.second C p hp (β a) (β b) (β i),
    symbol a b,symbol a i]
  have secfun : (fun y => AtlasChart.formInChart c d.second y (β b) (β i)) = fun y => second d c y b i := by
    funext y
    rw [basis_apply,basis_apply]
    rfl
  rw [secfun]
  change fderiv ℝ (fun y => second d c y b i) (c p) (β a) -
    d.second p (∑ k, Γ k a b • E k) (E i) -
    d.second p (E b) (∑ k, Γ k a i • E k) = _
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,sec,basis_apply,pderiv3,Γ]

private theorem traceEq (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) (p : S) (hp : p ∈ c.source) :
    covTrace3 (metric d c) (second d c) (c p) = d.metric.meanCurvature d.second p := by
  obtain ⟨B,hB,_⟩ := AtlasChart.tangentBasis_of_chart β c hc hp
  obtain ⟨b,hb⟩ := d.metric.exists_orthonormalBasis_of_positive d.positive p
  let P : TangentSpace I₃ p →ₗ[ℝ] TangentSpace I₃ p →ₗ[ℝ] ℝ :=
    { toFun := fun x => (d.second p x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }
  have tr := ChartMetricGram.contract_orthonormal d.metric p B b hb P
  change (∑ i, ∑ j, (ChartMetricGram.gram d.metric p B)⁻¹ i j * d.second p (B i) (B j)) =
    ∑ i, d.second p (b i) (b i) at tr
  rw [← metricEq d c p hp B hB,← d.metric.meanCurvature_eq_sum d.second p b hb] at tr
  simp_rw [← secondEq d c p hp B hB] at tr
  exact tr

/-- Every actual chart of native constrained data supplies exactly the
coordinate Einstein vacuum constraints used by the established smooth
local harmonic-gauge Cauchy theorem. -/
theorem chart_constraints (d : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    SatisfiesVacuumConstraints3 (metric d c) (second d c) c.target := by
  obtain ⟨C,ht,hs,hmet,H⟩ := d.constraints
  have pos (y : Vec3) (hy : y∈c.target) : (metric d c y).PosDef := by
    rw [metric_eq_divergenceGram d c hc hy]
    exact ManifoldDivergence.chartGram_posDef_of_positive d.metric d.positive hc (extendTarget c ▸ hy)

  have sym (y : Vec3) (_ : y ∈ c.target) : (second d c y).IsSymm := by
    ext i j
    change second d c y j i = second d c y i j
    exact d.second_symmetric _ _ _
  have all (p : S) (hp : p ∈ c.source) :
      scalarCurvature3 (metric d c) (c p) + (covTrace3 (metric d c) (second d c) (c p))^2 -
        covNormSq3 (metric d c) (second d c) (c p) = 0 ∧
      ∀ i : Fin 3, covDiv3 (metric d c) (second d c) (c p) i -
        pderiv3 i (covTrace3 (metric d c) (second d c)) (c p) = 0 := by
    obtain ⟨B,hB,_⟩ := AtlasChart.tangentBasis_of_chart β c hc hp
    obtain ⟨b,hb⟩ := d.metric.exists_orthonormalBasis_of_positive d.positive p
    have constraints := H p b hb
    have ge := metricEq d c p hp B hB
    have ke := secondEq d c p hp B hB
    have rEq (i j : Fin 3) : CurvatureOperator.ricciTensor C hs ht p (B i) (B j) =
        ricci3 (metric d c) (c p) i j := by
      rw [hB,hB]
      exact ricciEq d c hc C hmet ht hs p hp i j
    let R : TangentSpace I₃ p →ₗ[ℝ] TangentSpace I₃ p →ₗ[ℝ] ℝ :=
      { toFun := fun u => (CurvatureOperator.ricciTensor C hs ht p u).toLinearMap
        map_add' := by intro x y; ext z; simp
        map_smul' := by intro r x; ext z; simp }
    have scalar := ChartMetricGram.contract_orthonormal d.metric p B b hb R
    change (∑ i, ∑ j, (ChartMetricGram.gram d.metric p B)⁻¹ i j *
        CurvatureOperator.ricciTensor C hs ht p (B i) (B j)) =
      ∑ i, CurvatureOperator.ricciTensor C hs ht p (b i) (b i) at scalar
    rw [← ge] at scalar
    simp_rw [rEq] at scalar
    let K : TangentSpace I₃ p →ₗ[ℝ] TangentSpace I₃ p →ₗ[ℝ] ℝ :=
      { toFun := fun u => (d.second p u).toLinearMap
        map_add' := by intro x y; ext z; simp
        map_smul' := by intro r x; ext z; simp }
    have norm := ChartMetricGram.normSq_orthonormal d.metric p B b hb K
    change (∑ i, ∑ j, ∑ a, ∑ l, (ChartMetricGram.gram d.metric p B)⁻¹ i a *
        (ChartMetricGram.gram d.metric p B)⁻¹ j l * d.second p (B i) (B j) * d.second p (B a) (B l)) =
      ∑ i, ∑ j, (d.second p (b i) (b j))^2 at norm
    simp_rw [← ge,← ke] at norm
    constructor
    · unfold scalarCurvature3 covNormSq3
      rw [scalar,traceEq d c hc p hp,norm]
      exact constraints.1
    · intro i
      let w := AtlasChart.field c (β i) p
      let L := SpacelikeMarking.covariantSecondFormBilinear d.second C d.second_smooth p w
      have div := ChartMetricGram.contract_orthonormal d.metric p B b hb L
      change (∑ a, ∑ j, (ChartMetricGram.gram d.metric p B)⁻¹ a j *
        SpacelikeMarking.covariantSecondFormAt C d.second p (B a) (B j) w) =
        ∑ a, SpacelikeMarking.covariantSecondFormAt C d.second p (b a) (b a) w at div
      simp_rw [← ge,hB] at div
      change (∑ a, ∑ j, (metric d c (c p))⁻¹ a j *
        SpacelikeMarking.covariantSecondFormAt C d.second p (AtlasChart.field c (β a) p)
          (AtlasChart.field c (β j) p) (AtlasChart.field c (β i) p)) = _ at div
      simp_rw [covariantEq d c hc C hmet ht p hp] at div
      have rate : mvfderiv I₃ (d.metric.meanCurvature d.second) p w =
          pderiv3 i (covTrace3 (metric d c) (second d c)) (c p) := by
        calc
          _ = fderiv ℝ (fun y => d.metric.meanCurvature d.second (c.symm y)) (c p) (β i) :=
            AtlasChart.rate c hc hp (d.metric.meanCurvature d.second) (β i)
          _ = _ := by
            unfold pderiv3
            rw [basis_apply]
            apply congrArg (fun A : Vec3 →L[ℝ] ℝ => A (basisVec3 i))
            apply Filter.EventuallyEq.fderiv_eq
            filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
            have t := traceEq d c hc (c.symm y) (c.map_target hy)
            rw [c.right_inv hy] at t
            exact t.symm
      unfold covDiv3
      rw [div,← rate]
      exact constraints.2 w
  refine ⟨pos,sym,?_,?_⟩
  · intro y hy
    have h := (all (c.symm y) (c.map_target hy)).1
    rwa [c.right_inv hy] at h
  · intro y hy i
    have h := (all (c.symm y) (c.map_target hy)).2 i
    rwa [c.right_inv hy] at h

end TruthMines.VacuumTrappedSurfaces.InitialDataChart

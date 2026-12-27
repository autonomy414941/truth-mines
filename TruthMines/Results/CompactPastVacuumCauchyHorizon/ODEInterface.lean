module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.MisnerCore

/-!
# Decoupled 3D Pure-Vacuum ODE Interface and Top-Level Claim Assembly

Defines the decoupled interface connecting the three independent 3D Riemannian / initial-data
modules to the already-proved 4D spacetime theorems (`MGHDBridge.lean` and `MisnerCore.lean`):

1. `PuncturedBridgePackage3` (produced by `S1S2BridgeODE.lean`): punctured smooth 3-manifold
   `S ≅ (S¹ × S²) \ {p_*}` with circle retraction `π_S1`, solid-torus flat-Misner chart `c_tor`,
   disjoint punctured flat-Kasner collar chart `c_punc` onto `{0 < ‖X‖ < 7}`, and smooth interior
   bridge data `D_bridge`.
2. `ExteriorFamilyPackage3` (produced by `ExteriorPolynomialODE.lean`): one-ended asymptotically
   flat structure `E` (`E.numEnds = 1`), base exterior data `D₀`, and for every compact `C ⊇ K₀`
   the continuum family `family : Set.Icc (0 : ℝ) 1 → AsymptoticallyFlatVacuumData3 E` inside
   `protectedFiber3 E C D₀` with strictly monotone exterior scalar-curvature decay exponents.
3. `ScalarCurvaturePowerNonIsometry3` (proved by `NonIsometricFamily.lean`): distinct positive
   exterior scalar-curvature decay exponents on a one-ended AF 3-manifold preclude global smooth
   Riemannian isometry (`¬ AreRiemannianIsometric3`).
4. `claim_of_packages`: kernel-checked top-level assembly proving
   `Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon` directly from (1)–(3).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle Finset
open scoped Manifold ContDiff Real BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

local notation "I₃" => 𝓘(ℝ, Vec3)
local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Constant flat-Kasner extrinsic-curvature bilinear form `diag(+2, +2, -1)` on `Vec3 = ℝ³`,
satisfying `tr_δ K = +3` and `|K|_δ² = 2² + 2² + (-1)² = 9 = (tr_δ K)²`. -/
def flatKasnerBilin3 : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  (2 : ℝ) • ((EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.proj (0 : Fin 3)) +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.proj (1 : Fin 3))) -
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.proj (2 : Fin 3))

@[simp]
lemma flatKasnerBilin3_apply (u v : Vec3) :
    flatKasnerBilin3 u v = 2 * (u 0 * v 0 + u 1 * v 1) - u 2 * v 2 := by
  simp [flatKasnerBilin3, EuclideanSpace.proj]
  ring

lemma flatKasnerBilin3_symm (u v : Vec3) :
    flatKasnerBilin3 u v = flatKasnerBilin3 v u := by
  simp only [flatKasnerBilin3_apply]
  ring

section ChartToIntrinsicInitialData

open TruthMines.VacuumTrappedSurfaces
open TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
open scoped Matrix

theorem positive_of_local_chart_posDef3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (hpos_chart : ∀ p : S, ∃ c : OpenPartialHomeomorph S Vec3,
      c ∈ IsManifold.maximalAtlas I₃ ∞ S ∧ p ∈ c.source ∧
      (formCoordinates c g₃.form (c p)).PosDef) :
    ∀ p : S, ∀ v : TangentSpace I₃ p, v ≠ 0 → 0 < g₃.form p v v := by
  let β : Module.Basis (Fin 3) ℝ Vec3 := InitialDataChart.basis3
  have hβ_apply : ∀ i : Fin 3, β i = basisVec3 i :=
    fun i => EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  intro p v hv
  obtain ⟨c, hc, hp, hpos_c⟩ := hpos_chart p
  obtain ⟨B, hB, _⟩ := AtlasChart.tangentBasis_of_chart β c hc hp
  let w : Fin 3 → ℝ := B.repr v
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv
    rw [← B.sum_repr v]
    have : ∀ i : Fin 3, B.repr v i = 0 := fun i => congrFun h0 i
    simp [this]
  have hquad : g₃.form p v v =
      dotProduct (star w) ((formCoordinates c g₃.form (c p)).mulVec w) := by
    have hv_exp : v = w 0 • B 0 + w 1 • B 1 + w 2 • B 2 := by
      have hrepr := (B.sum_repr v).symm
      simpa only [Fin.sum_univ_three, w, add_assoc] using hrepr
    have hij : ∀ i j : Fin 3, g₃.form p (B i) (B j) = formCoordinates c g₃.form (c p) i j := by
      intro i j
      unfold formCoordinates
      rw [c.left_inv hp, hB i, hB j, hβ_apply i, hβ_apply j]
    rw [hv_exp]
    simp only [map_add, map_smul, add_apply, _root_.smul_apply, smul_eq_mul, hij,
      star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hpos_c).2 hw_ne

private theorem coeffEq_of_chart3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (hmet : g₃.Compatible C) (ht : C.torsion = 0)
    (q : S) (hq : q ∈ c.source) (k i j : Fin 3) :
    AtlasChart.connectionCoefficient InitialDataChart.basis3 c C q k i j =
      christoffel3 (formCoordinates c g₃.form) (c q) k i j := by
  have hβ_apply : ∀ idx : Fin 3, InitialDataChart.basis3 idx = basisVec3 idx :=
    fun idx => EuclideanSpace.basisFun_apply (Fin 3) ℝ idx
  rw [AtlasChart.connectionCoefficient_eq_gram InitialDataChart.basis3 g₃ c C hmet ht hc q hq k i j]
  simp only [christoffel3, pderiv3, formCoordinates, hβ_apply]
  rfl

private theorem traceEq_of_chart3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (hpos : ∀ p : S, ∀ v : TangentSpace I₃ p, v ≠ 0 → 0 < g₃.form p v v)
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (q : S) (hq : q ∈ c.source) :
    covTrace3 (formCoordinates c g₃.form) (formCoordinates c K) (c q) =
      g₃.meanCurvature K q := by
  let β : Module.Basis (Fin 3) ℝ Vec3 := InitialDataChart.basis3
  have hβ_apply : ∀ i : Fin 3, β i = basisVec3 i :=
    fun i => EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  obtain ⟨Bq, hBq, _⟩ := AtlasChart.tangentBasis_of_chart β c hc hq
  obtain ⟨bq, hbq⟩ := g₃.exists_orthonormalBasis_of_positive hpos q
  let Pq : TangentSpace I₃ q →ₗ[ℝ] TangentSpace I₃ q →ₗ[ℝ] ℝ :=
    { toFun := fun x => (K q x).toLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp }
  have tr := ChartMetricGram.contract_orthonormal g₃ q Bq bq hbq Pq
  change (∑ i, ∑ j, (ChartMetricGram.gram g₃ q Bq)⁻¹ i j * K q (Bq i) (Bq j)) =
    ∑ i, K q (bq i) (bq i) at tr
  have hge : formCoordinates c g₃.form (c q) = ChartMetricGram.gram g₃ q Bq := by
    ext i j
    unfold formCoordinates ChartMetricGram.gram
    rw [← hβ_apply i, ← hβ_apply j, c.left_inv hq, hBq, hBq]
  have hke : ∀ i j : Fin 3, formCoordinates c K (c q) i j = K q (Bq i) (Bq j) := by
    intro i j
    unfold formCoordinates
    rw [← hβ_apply i, ← hβ_apply j, c.left_inv hq, hBq, hBq]
  rw [← hge, ← g₃.meanCurvature_eq_sum K q bq hbq] at tr
  simp_rw [← hke] at tr
  exact tr

private theorem ricciEq_of_chart3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (hmet : g₃.Compatible C) (ht : C.torsion = 0)
    (hs : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn Vec3 ∞ C.toFun U)
    (p : S) (hp : p ∈ c.source) (i j : Fin 3) :
    CurvatureOperator.ricciTensor C hs ht p
      (AtlasChart.field c (InitialDataChart.basis3 i) p)
      (AtlasChart.field c (InitialDataChart.basis3 j) p) =
      ricci3 (formCoordinates c g₃.form) (c p) i j := by
  let β : Module.Basis (Fin 3) ℝ Vec3 := InitialDataChart.basis3
  have hβ_apply : ∀ idx : Fin 3, β idx = basisVec3 idx :=
    fun idx => EuclideanSpace.basisFun_apply (Fin 3) ℝ idx
  let gC := formCoordinates c g₃.form
  let Γ := christoffel3 gC
  have hmetricSymm (y : Vec3) : (gC y).IsSymm := by
    ext a b
    change gC y b a = gC y a b
    exact g₃.symmetric _ _ _
  have rate (a k i' j' : Fin 3) :
      AtlasChart.connectionCoefficientRate β c C p a k i' j' =
        pderiv3 a (fun y => Γ y k i' j') (c p) := by
    unfold AtlasChart.connectionCoefficientRate pderiv3
    rw [hβ_apply]
    apply congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 a))
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
    have h := coeffEq_of_chart3 g₃ c hc C hmet ht (c.symm y) (c.map_target hy) k i' j'
    rwa [c.right_inv hy] at h
  have sym (y : Vec3) (k i' j' : Fin 3) : Γ y k i' j' = Γ y k j' i' :=
    christoffel3_symm hmetricSymm y k i' j'
  have ds (a k i' j' : Fin 3) :
      pderiv3 a (fun y => Γ y k i' j') (c p) = pderiv3 a (fun y => Γ y k j' i') (c p) :=
    congrArg (fun F : Vec3 → ℝ => pderiv3 a F (c p)) (funext fun y => sym y k i' j')
  rw [AtlasChart.ricciTensor_basis InitialDataChart.basis3 c hc C hs ht hp j i]
  dsimp only [β] at rate
  simp_rw [rate, coeffEq_of_chart3 g₃ c hc C hmet ht p hp]
  unfold ricci3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change pderiv3 a (fun y => Γ y a j i) (c p) - pderiv3 j (fun y => Γ y a a i) (c p) +
      ∑ k, (Γ (c p) k j i * Γ (c p) a a k - Γ (c p) k a i * Γ (c p) a j k) =
    pderiv3 a (fun y => Γ y a i j) (c p) - pderiv3 j (fun y => Γ y a i a) (c p) +
      ∑ k, (Γ (c p) a a k * Γ (c p) k i j - Γ (c p) a j k * Γ (c p) k i a)
  rw [ds a a j i, ds j a a i]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [sym (c p) k j i, sym (c p) k a i]
  ring

private theorem covariantEq_of_chart3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (hK_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)) ∞
      (fun s => TotalSpace.mk' (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) s (K s)))
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (hmet : g₃.Compatible C) (ht : C.torsion = 0)
    (p : S) (hp : p ∈ c.source) (a b' i : Fin 3) :
    SpacelikeMarking.covariantSecondFormAt C K p
      (AtlasChart.field c (InitialDataChart.basis3 a) p)
      (AtlasChart.field c (InitialDataChart.basis3 b') p)
      (AtlasChart.field c (InitialDataChart.basis3 i) p) =
      pderiv3 a (fun y => formCoordinates c K y b' i) (c p) -
        (∑ k, christoffel3 (formCoordinates c g₃.form) (c p) k a b' *
          formCoordinates c K (c p) k i) -
        ∑ k, christoffel3 (formCoordinates c g₃.form) (c p) k a i *
          formCoordinates c K (c p) b' k := by
  let β : Module.Basis (Fin 3) ℝ Vec3 := InitialDataChart.basis3
  have hβ_apply : ∀ idx : Fin 3, β idx = basisVec3 idx :=
    fun idx => EuclideanSpace.basisFun_apply (Fin 3) ℝ idx
  let gC := formCoordinates c g₃.form
  let kC := formCoordinates c K
  let Ef := fun j : Fin 3 => AtlasChart.field c (β j) p
  let Γp := christoffel3 gC (c p)
  have symbol (a' b'' : Fin 3) :
      AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c C p (β b'') (β a')) p =
        ∑ k, Γp k a' b'' • Ef k := by
    have eq := (AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Vec3) c hc C hp (β b'') (β a')).trans
      (AtlasChart.connectionSymbol_apply β c hc C hp (β b'') (β a')).symm
    rw [eq]
    let v := AtlasChart.connectionSymbol β c C p (β b'') (β a')
    have rep (k : Fin 3) : β.repr v k = Γp k a' b'' := by
      change β.repr (AtlasChart.connectionSymbol β c C p (β b'') (β a')) k = _
      rw [AtlasChart.connectionSymbol_basis]
      exact coeffEq_of_chart3 g₃ c hc C hmet ht p hp k a' b''
    change (mfderiv I₃ I₃ c p).inverse v = ∑ k, Γp k a' b'' • (mfderiv I₃ I₃ c p).inverse (β k)
    rw [← β.sum_repr v]
    simp only [map_sum, map_smul, rep]
  have sec (j k : Fin 3) : K p (Ef j) (Ef k) = kC (c p) j k := by
    dsimp only [kC]
    unfold formCoordinates
    rw [c.left_inv hp]
    simp only [Ef, hβ_apply]
  rw [← SpacelikeMarking.covariantSecondForm_eqAt c hc K C hK_smooth p hp _ _ _
    (AtlasChart.field_mdifferentiable c hc (β b') hp) (AtlasChart.field_mdifferentiable c hc (β i) hp),
    SpacelikeMarking.covariantSecondForm_chart c hc K C p hp (β a) (β b') (β i),
    symbol a b', symbol a i]
  have secfun : (fun y => AtlasChart.formInChart c K y (β b') (β i)) = fun y => kC y b' i := by
    funext y
    rw [hβ_apply, hβ_apply]
    rfl
  rw [secfun]
  change fderiv ℝ (fun y => kC y b' i) (c p) (β a) -
    K p (∑ k, Γp k a b' • Ef k) (Ef i) -
    K p (Ef b') (∑ k, Γp k a i • Ef k) = _
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, sec, hβ_apply, pderiv3, Γp, gC, kC]

private theorem covariantSecondFormAt_add_right3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (hK_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)) ∞
      (fun s => TotalSpace.mk' (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) s (K s)))
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (p : S) (hp : p ∈ c.source) (u₁ u₂ w₁ w₂ : TangentSpace I₃ p) :
    SpacelikeMarking.covariantSecondFormAt C K p u₁ u₂ (w₁ + w₂) =
      SpacelikeMarking.covariantSecondFormAt C K p u₁ u₂ w₁ +
        SpacelikeMarking.covariantSecondFormAt C K p u₁ u₂ w₂ := by
  rw [SpacelikeMarking.covariantSecondFormAt_chart c hc K C hK_smooth p hp u₁ u₂ (w₁ + w₂),
    SpacelikeMarking.covariantSecondFormAt_chart c hc K C hK_smooth p hp u₁ u₂ w₁,
    SpacelikeMarking.covariantSecondFormAt_chart c hc K C hK_smooth p hp u₁ u₂ w₂]
  have hfield_add : ∀ x y : Vec3,
      AtlasChart.field c (x + y) p = AtlasChart.field c x p + AtlasChart.field c y p :=
    fun x y => map_add (mfderiv I₃ I₃ c p).inverse x y
  simp only [map_add, add_apply, hfield_add]
  ring

private theorem covariantSecondFormAt_smul_right3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (hK_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)) ∞
      (fun s => TotalSpace.mk' (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) s (K s)))
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (p : S) (hp : p ∈ c.source) (u₁ u₂ w : TangentSpace I₃ p) (r : ℝ) :
    SpacelikeMarking.covariantSecondFormAt C K p u₁ u₂ (r • w) =
      r * SpacelikeMarking.covariantSecondFormAt C K p u₁ u₂ w := by
  rw [SpacelikeMarking.covariantSecondFormAt_chart c hc K C hK_smooth p hp u₁ u₂ (r • w),
    SpacelikeMarking.covariantSecondFormAt_chart c hc K C hK_smooth p hp u₁ u₂ w]
  have hfield_smul : ∀ (a : ℝ) (x : Vec3),
      AtlasChart.field c (a • x) p = a • AtlasChart.field c x p :=
    fun a x => map_smul (mfderiv I₃ I₃ c p).inverse a x
  simp only [map_smul, _root_.smul_apply, hfield_smul, smul_eq_mul]
  ring

theorem satisfiesVacuumConstraints3_of_local_charts
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (hpos : ∀ p : S, ∀ v : TangentSpace I₃ p, v ≠ 0 → 0 < g₃.form p v v)
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (hK_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)) ∞
      (fun s => TotalSpace.mk' (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) s (K s)))
    (hlocal : ∀ p : S, ∃ c : OpenPartialHomeomorph S Vec3,
      c ∈ IsManifold.maximalAtlas I₃ ∞ S ∧ p ∈ c.source ∧
      (formCoordinates c g₃.form (c p)).PosDef ∧
      scalarCurvature3 (formCoordinates c g₃.form) (c p) +
        (covTrace3 (formCoordinates c g₃.form) (formCoordinates c K) (c p)) ^ 2 -
        covNormSq3 (formCoordinates c g₃.form) (formCoordinates c K) (c p) = 0 ∧
      ∀ i : Fin 3,
        covDiv3 (formCoordinates c g₃.form) (formCoordinates c K) (c p) i -
          pderiv3 i (covTrace3 (formCoordinates c g₃.form) (formCoordinates c K)) (c p) = 0) :
    g₃.SatisfiesVacuumConstraints K := by
  let β : Module.Basis (Fin 3) ℝ Vec3 := InitialDataChart.basis3
  have hβ_apply : ∀ i : Fin 3, β i = basisVec3 i :=
    fun i => EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  obtain ⟨C, hmet, ht⟩ := AtlasConnection.existsCompatibleTorsionFree g₃
  have hs : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn Vec3 ∞ C.toFun U :=
    g₃.compatible_torsionFree_smooth C hmet ht
  refine ⟨C, ht, hs, hmet, ?_⟩
  intro p b hb
  obtain ⟨c, hc, hp, _, hHam_c, hMom_c⟩ := hlocal p
  obtain ⟨B, hB, _⟩ := AtlasChart.tangentBasis_of_chart β c hc hp
  let gC := formCoordinates c g₃.form
  let kC := formCoordinates c K
  have hge : gC (c p) = ChartMetricGram.gram g₃ p B := by
    ext i j
    dsimp only [gC]
    unfold formCoordinates ChartMetricGram.gram
    rw [← hβ_apply i, ← hβ_apply j, c.left_inv hp, hB, hB]
  have hke : ∀ i j : Fin 3, kC (c p) i j = K p (B i) (B j) := by
    intro i j
    dsimp only [kC]
    unfold formCoordinates
    rw [← hβ_apply i, ← hβ_apply j, c.left_inv hp, hB, hB]
  have hricci : ∀ i j : Fin 3,
      CurvatureOperator.ricciTensor C hs ht p (B i) (B j) = ricci3 gC (c p) i j := by
    intro i j
    rw [hB i, hB j]
    exact ricciEq_of_chart3 g₃ c hc C hmet ht hs p hp i j
  let R_lin : TangentSpace I₃ p →ₗ[ℝ] TangentSpace I₃ p →ₗ[ℝ] ℝ :=
    { toFun := fun u => (CurvatureOperator.ricciTensor C hs ht p u).toLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp }
  have hscalar := ChartMetricGram.contract_orthonormal g₃ p B b hb R_lin
  change (∑ i, ∑ j, (ChartMetricGram.gram g₃ p B)⁻¹ i j *
      CurvatureOperator.ricciTensor C hs ht p (B i) (B j)) =
    ∑ i, CurvatureOperator.ricciTensor C hs ht p (b i) (b i) at hscalar
  rw [← hge] at hscalar
  simp_rw [hricci] at hscalar
  let K_lin : TangentSpace I₃ p →ₗ[ℝ] TangentSpace I₃ p →ₗ[ℝ] ℝ :=
    { toFun := fun u => (K p u).toLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp }
  have hnorm := ChartMetricGram.normSq_orthonormal g₃ p B b hb K_lin
  change (∑ i, ∑ j, ∑ a, ∑ l, (ChartMetricGram.gram g₃ p B)⁻¹ i a *
      (ChartMetricGram.gram g₃ p B)⁻¹ j l * K p (B i) (B j) * K p (B a) (B l)) =
    ∑ i, ∑ j, (K p (b i) (b j)) ^ 2 at hnorm
  simp_rw [← hge, ← hke] at hnorm
  refine ⟨?_, ?_⟩
  · rw [← hscalar, ← traceEq_of_chart3 g₃ hpos K c hc p hp, ← hnorm]
    exact hHam_c
  · have hbasis_zero : ∀ i : Fin 3,
        (∑ a, SpacelikeMarking.covariantSecondFormAt C K p (b a) (b a) (B i)) -
          mvfderiv I₃ (g₃.meanCurvature K) p (B i) = 0 := by
      intro i
      rw [hB i]
      let wi := AtlasChart.field c (β i) p
      let L := SpacelikeMarking.covariantSecondFormBilinear K C hK_smooth p wi
      have hdiv := ChartMetricGram.contract_orthonormal g₃ p B b hb L
      change (∑ a, ∑ j, (ChartMetricGram.gram g₃ p B)⁻¹ a j *
          SpacelikeMarking.covariantSecondFormAt C K p (B a) (B j) wi) =
        ∑ a, SpacelikeMarking.covariantSecondFormAt C K p (b a) (b a) wi at hdiv
      simp_rw [← hge, hB] at hdiv
      change (∑ a, ∑ j, (gC (c p))⁻¹ a j *
          SpacelikeMarking.covariantSecondFormAt C K p
            (AtlasChart.field c (InitialDataChart.basis3 a) p)
            (AtlasChart.field c (InitialDataChart.basis3 j) p)
            (AtlasChart.field c (InitialDataChart.basis3 i) p)) = _ at hdiv
      simp_rw [covariantEq_of_chart3 g₃ K hK_smooth c hc C hmet ht p hp] at hdiv
      have hrate : mvfderiv I₃ (g₃.meanCurvature K) p wi =
          pderiv3 i (covTrace3 gC kC) (c p) := by
        calc
          mvfderiv I₃ (g₃.meanCurvature K) p (AtlasChart.field c (β i) p) =
              fderiv ℝ (fun y => g₃.meanCurvature K (c.symm y)) (c p) (β i) :=
            AtlasChart.rate c hc hp (g₃.meanCurvature K) (β i)
          _ = pderiv3 i (covTrace3 gC kC) (c p) := by
            unfold pderiv3
            rw [hβ_apply]
            apply congrArg (fun A : Vec3 →L[ℝ] ℝ => A (basisVec3 i))
            apply Filter.EventuallyEq.fderiv_eq
            filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
            have t := traceEq_of_chart3 g₃ hpos K c hc (c.symm y) (c.map_target hy)
            rw [c.right_inv hy] at t
            exact t.symm
      dsimp only [gC, kC] at hdiv hrate
      rw [← hdiv, hrate]
      exact hMom_c i
    intro v
    have hv_exp : v = (B.repr v 0) • B 0 + (B.repr v 1) • B 1 + (B.repr v 2) • B 2 := by
      have hrepr := (B.sum_repr v).symm
      simpa only [Fin.sum_univ_three, add_assoc] using hrepr
    let F_mom : TangentSpace I₃ p → ℝ := fun w =>
      (∑ a, SpacelikeMarking.covariantSecondFormAt C K p (b a) (b a) w) -
        mvfderiv I₃ (g₃.meanCurvature K) p w
    have hF_add : ∀ w₁ w₂ : TangentSpace I₃ p, F_mom (w₁ + w₂) = F_mom w₁ + F_mom w₂ := by
      intro w₁ w₂
      dsimp only [F_mom]
      simp_rw [covariantSecondFormAt_add_right3 K hK_smooth c hc C p hp _ _ w₁ w₂]
      rw [Finset.sum_add_distrib, map_add]
      ring
    have hF_smul : ∀ (r : ℝ) (w : TangentSpace I₃ p), F_mom (r • w) = r * F_mom w := by
      intro r w
      dsimp only [F_mom]
      simp_rw [covariantSecondFormAt_smul_right3 K hK_smooth c hc C p hp _ _ w r]
      rw [← Finset.mul_sum, map_smul, smul_eq_mul]
      ring
    change F_mom v = 0
    rw [hv_exp, hF_add, hF_add, hF_smul, hF_smul, hF_smul]
    dsimp only [F_mom]
    rw [hbasis_zero 0, hbasis_zero 1, hbasis_zero 2]
    ring

/-- Universal chart-to-intrinsic 3D Einstein vacuum initial data constructor:
any smooth symmetric bilinear metric `g₃` and second fundamental form `K` on a smooth 3-manifold `S`
whose coordinate matrices `(formCoordinates c g₃.form, formCoordinates c K)` are positive-definite
and satisfy the 3D coordinate Hamiltonian and momentum constraint equations at `c p` in some smooth
atlas chart `c` around each point `p : S` form a genuine `VacuumInitialData Vec3 S`. -/
def vacuumInitialData3_of_local_charts
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g₃ : PseudoRiemannianMetric I₃ S)
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (hK_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)) ∞
      (fun s => TotalSpace.mk' (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) s (K s)))
    (hK_symm : ∀ s u v, K s u v = K s v u)
    (hlocal : ∀ p : S, ∃ c : OpenPartialHomeomorph S Vec3,
      c ∈ IsManifold.maximalAtlas I₃ ∞ S ∧ p ∈ c.source ∧
      (formCoordinates c g₃.form (c p)).PosDef ∧
      scalarCurvature3 (formCoordinates c g₃.form) (c p) +
        (covTrace3 (formCoordinates c g₃.form) (formCoordinates c K) (c p)) ^ 2 -
        covNormSq3 (formCoordinates c g₃.form) (formCoordinates c K) (c p) = 0 ∧
      ∀ i : Fin 3,
        covDiv3 (formCoordinates c g₃.form) (formCoordinates c K) (c p) i -
          pderiv3 i (covTrace3 (formCoordinates c g₃.form) (formCoordinates c K)) (c p) = 0) :
    VacuumInitialData Vec3 S where
  metric := g₃
  positive := positive_of_local_chart_posDef3 g₃ fun p =>
    let ⟨c, hc, hp, hpos_c, _, _⟩ := hlocal p
    ⟨c, hc, hp, hpos_c⟩
  second := K
  second_smooth := hK_smooth
  second_symmetric := hK_symm
  constraints := satisfiesVacuumConstraints3_of_local_charts g₃
    (positive_of_local_chart_posDef3 g₃ fun p =>
      let ⟨c, hc, hp, hpos_c, _, _⟩ := hlocal p
      ⟨c, hc, hp, hpos_c⟩)
    K hK_smooth hlocal

end ChartToIntrinsicInitialData

/-- Pointwise exterior power-law enclosure `c_lo ‖y‖^{-p} ≤ R_g(e⁻¹ y) ≤ c_hi ‖y‖^{-p}` of the
intrinsic 3D scalar curvature on `E.endChart 0`, expressed via the algebraic Hamiltonian-constraint
quantity `|K(s)|_{g(s)}² - (tr_g K(s))²` in a `g(s)`-orthonormal tangent basis `b`. -/
def HasVacuumScalarCurvatureBoundsOnEnd3
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (D : AsymptoticallyFlatVacuumData3 E)
    (p R_start c_lo c_hi : ℝ) : Prop :=
  0 < p ∧ E.R₀ + 1 ≤ R_start ∧ 0 < c_lo ∧ c_lo ≤ c_hi ∧
    ∀ y : Vec3, R_start ≤ ‖y‖ →
      let s := (E.endChart ⟨0, E.one_le_numEnds⟩).symm y
      ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ s))) ℝ (TangentSpace I₃ s),
        (∀ i j, D.toVacuumInitialData.metric.form s (b i) (b j) = if i = j then 1 else 0) ∧
        c_lo * ‖y‖ ^ (-p) ≤
          (∑ i, ∑ j, (D.toVacuumInitialData.second s (b i) (b j)) ^ 2) -
            (D.toVacuumInitialData.metric.meanCurvature D.toVacuumInitialData.second s) ^ 2 ∧
        (∑ i, ∑ j, (D.toVacuumInitialData.second s (b i) (b j)) ^ 2) -
          (D.toVacuumInitialData.metric.meanCurvature D.toVacuumInitialData.second s) ^ 2 ≤
          c_hi * ‖y‖ ^ (-p)

/-- Target proposition proved by `NonIsometricFamily.lean`: on any one-ended (`E.numEnds = 1`)
asymptotically flat 3-manifold `(S, E)`, two vacuum initial data sets whose exterior scalar
curvatures decay at distinct positive power rates `p₁ ≠ p₂` cannot be globally Riemannian
isometric. -/
def ScalarCurvaturePowerNonIsometry3 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S),
    E.numEnds = 1 →
    ∀ (D₁ D₂ : AsymptoticallyFlatVacuumData3 E)
      (p₁ p₂ R₁ c₁ C₁ R₂ c₂ C₂ : ℝ),
      HasVacuumScalarCurvatureBoundsOnEnd3 E D₁ p₁ R₁ c₁ C₁ →
      HasVacuumScalarCurvatureBoundsOnEnd3 E D₂ p₂ R₂ c₂ C₂ →
      p₁ ≠ p₂ →
      ¬ AreRiemannianIsometric3
          D₁.toVacuumInitialData.metric D₂.toVacuumInitialData.metric

/-- Smooth connected Hausdorff second-countable 3-manifold carrier for `PuncturedBridgePackage3`. -/
structure PuncturedBridgeSpace3 where
  S : Type
  [ts : TopologicalSpace S]
  [t2 : T2Space S]
  [sc : SecondCountableTopology S]
  [conn : ConnectedSpace S]
  [ne : Nonempty S]
  [cs : ChartedSpace Vec3 S]
  [man : IsManifold I₃ ∞ S]

attribute [instance] PuncturedBridgeSpace3.ts PuncturedBridgeSpace3.t2
  PuncturedBridgeSpace3.sc PuncturedBridgeSpace3.conn PuncturedBridgeSpace3.ne
  PuncturedBridgeSpace3.cs PuncturedBridgeSpace3.man

/-- Target package constructed by `S1S2BridgeODE.lean`: punctured smooth 3-manifold
`S ≅ (S¹ × S²) \ {p_*}` bridging the solid-torus flat-Misner core `(misner3MetricBilin,
misner3SecondBilin)` to a punctured flat-Kasner ball `(euclidBilin3, flatKasnerBilin3)` on
`{X ∈ Vec3 | 0 < ‖X‖ < 7}` via elementary 1D vacuum ODEs. -/
structure PuncturedBridgePackage3 where
  space : PuncturedBridgeSpace3
  π_S1 : space.S → Circle
  hπ_cont : Continuous π_S1
  c_tor : OpenPartialHomeomorph space.S Vec3
  hc_tor_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ space.S
  hc_tor_tgt : c_tor.target = torusBaseSet3
  hπ_ring : ∀ θ : ℝ,
    π_S1 (c_tor.symm (mkVec3 (10 * Real.cos θ) (10 * Real.sin θ) 0)) = Circle.exp θ
  K₀ : Set space.S
  hK₀_compact : IsCompact K₀
  hU_sub_K₀ : c_tor.source ⊆ K₀
  c_punc : OpenPartialHomeomorph space.S Vec3
  hc_punc_atlas : c_punc ∈ IsManifold.maximalAtlas I₃ ∞ space.S
  hc_punc_tgt : c_punc.target = {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ < 7}
  hK₀_disj_punc : Disjoint K₀ c_punc.source
  isCompact_compl_puncBall : ∀ r₁ : ℝ, 0 < r₁ → r₁ < 7 →
    IsCompact (Set.univ \ (c_punc.symm '' {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ < r₁}))
  isClosed_puncClosedBall : ∀ r₁ : ℝ, 0 < r₁ → r₁ < 7 →
    IsClosed (c_punc.symm '' {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ ≤ r₁})
  D_bridge : VacuumInitialData Vec3 space.S
  hD_tor_met : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
    D_bridge.metric.form s v₁ v₂ =
      misner3MetricBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂)
  hD_tor_sec : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
    D_bridge.second s v₁ v₂ =
      misner3SecondBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂)
  hD_punc_met : ∀ X : Vec3, 0 < ‖X‖ → ‖X‖ < 7 →
    chartBilin3 c_punc D_bridge.metric.form X = euclidBilin3
  hD_punc_sec : ∀ X : Vec3, 0 < ‖X‖ → ‖X‖ < 7 →
    chartBilin3 c_punc D_bridge.second X = flatKasnerBilin3

/-- Properness at the puncture `0 ∈ Vec3`: any compact subset `K ⊆ B.space.S` is disjoint from a
sufficiently small punctured ball `B.c_punc.symm '' {0 < ‖X‖ ≤ δ}`, so `B.c_punc.symm` sends
`𝓝[≠] 0` to `cocompact B.space.S`. -/
lemma PuncturedBridgePackage3.tendsto_punc_symm_cocompact (B : PuncturedBridgePackage3) :
    Tendsto B.c_punc.symm (𝓝[≠] (0 : Vec3)) (cocompact B.space.S) := by
  rw [hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  let r_n : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n : ℕ, 0 < r_n n := fun n => by dsimp [r_n]; positivity
  have hr_lt7 : ∀ n : ℕ, r_n n < 7 := fun n => by
    dsimp [r_n]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  let O : ℕ → Set B.space.S := fun n =>
    (B.c_punc.symm '' {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ ≤ r_n n})ᶜ
  have hO_open : ∀ n : ℕ, IsOpen (O n) := fun n =>
    (B.isClosed_puncClosedBall (r_n n) (hr_pos n) (hr_lt7 n)).isOpen_compl
  have hO_mono : Monotone O := by
    intro m n hmn s hs hmem
    apply hs
    rcases hmem with ⟨X, ⟨hX0, hXn⟩, rfl⟩
    refine ⟨X, ⟨hX0, hXn.trans ?_⟩, rfl⟩
    dsimp [r_n]
    gcongr
  have hcover : K ⊆ ⋃ n : ℕ, O n := by
    intro s _
    rw [mem_iUnion]
    by_cases hs : s ∈ B.c_punc.source
    · have hXt : B.c_punc s ∈ B.c_punc.target := B.c_punc.map_source hs
      rw [B.hc_punc_tgt] at hXt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖B.c_punc s‖)
      refine ⟨N, ?_⟩
      intro hmem
      rcases hmem with ⟨X, ⟨hX0, hXN⟩, hsymm⟩
      have hX_tgt : X ∈ B.c_punc.target := by
        rw [B.hc_punc_tgt]
        exact ⟨hX0, lt_of_le_of_lt hXN (hr_lt7 N)⟩
      have hX_eq : X = B.c_punc s := by
        rw [← hsymm, B.c_punc.right_inv hX_tgt]
      rw [hX_eq] at hXN
      have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hgt : 1 / ((N : ℝ) + 1) < ‖B.c_punc s‖ := by
        rw [div_lt_iff₀ hposN]
        have h1 : 1 < (N : ℝ) * ‖B.c_punc s‖ := (div_lt_iff₀ hXt.1).mp hN
        linarith [hXt.1]
      linarith
    · refine ⟨0, ?_⟩
      intro hmem
      rcases hmem with ⟨X, ⟨hX0, hX0_le⟩, rfl⟩
      apply hs
      apply B.c_punc.map_target
      rw [B.hc_punc_tgt]
      exact ⟨hX0, lt_of_le_of_lt hX0_le (hr_lt7 0)⟩
  obtain ⟨N, hK_sub⟩ := hK.elim_directed_cover O hO_open hcover hO_mono.directed_le
  have hmem_nhds : {X : Vec3 | ‖X‖ < r_n N} ∩ {(0 : Vec3)}ᶜ ∈ 𝓝[≠] (0 : Vec3) := by
    rw [mem_nhdsWithin]
    refine ⟨Metric.ball (0 : Vec3) (r_n N), Metric.isOpen_ball, Metric.mem_ball_self (hr_pos N), ?_⟩
    intro X ⟨hXb, hX0⟩
    refine ⟨?_, hX0⟩
    simpa [Metric.mem_ball, dist_zero_right] using hXb
  filter_upwards [hmem_nhds] with X ⟨hXlt, hXne⟩
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hXne)
  intro hmemK
  apply hK_sub hmemK
  exact ⟨X, ⟨hXpos, hXlt.le⟩, rfl⟩

/-- Target package constructed by `ExteriorPolynomialODE.lean` for any `B : PuncturedBridgePackage3`. -/
structure ExteriorFamilyPackage3 (B : PuncturedBridgePackage3) where
  E : AsymptoticallyFlatStructure3 B.space.S
  hEnds : E.numEnds = 1
  D₀ : AsymptoticallyFlatVacuumData3 E
  hD₀_on_K₀_met : ∀ s ∈ B.K₀,
    D₀.toVacuumInitialData.metric.form s = B.D_bridge.metric.form s
  hD₀_on_K₀_sec : ∀ s ∈ B.K₀,
    D₀.toVacuumInitialData.second s = B.D_bridge.second s
  familyOfCompact : ∀ (C : Set B.space.S), IsCompact C → B.K₀ ⊆ C →
    ∃ (family : Set.Icc (0 : ℝ) 1 → AsymptoticallyFlatVacuumData3 E)
      (expFn R_fn cLoFn cHiFn : Set.Icc (0 : ℝ) 1 → ℝ),
      StrictMono expFn ∧
      (∀ α : Set.Icc (0 : ℝ) 1, family α ∈ protectedFiber3 E C D₀) ∧
      (∀ α : Set.Icc (0 : ℝ) 1,
        HasVacuumScalarCurvatureBoundsOnEnd3 E (family α)
          (expFn α) (R_fn α) (cLoFn α) (cHiFn α))

/-- **Top-Level Assembly Theorem**: combines `PuncturedBridgePackage3` (`S1S2BridgeODE.lean`),
`ExteriorFamilyPackage3` (`ExteriorPolynomialODE.lean`), and `ScalarCurvaturePowerNonIsometry3`
(`NonIsometricFamily.lean`) with `exists_maximalGloballyHyperbolicVacuumDevelopment4`
(`MGHDBridge.lean`) and `misnerCore_horizon_extensions_of_chart` (`MisnerCore.lean`) to establish
`Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon`. -/
public theorem claim_of_packages
    (B : PuncturedBridgePackage3)
    (F : ExteriorFamilyPackage3 B)
    (H_noniso : ScalarCurvaturePowerNonIsometry3) :
    Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon := by
  refine ⟨B.space.S, B.space.ts, B.space.t2, B.space.sc, B.space.conn,
    B.space.cs, B.space.man, F.E, F.D₀, B.K₀, F.hEnds, B.hK₀_compact, ?_⟩
  intro C hC_comp hK₀_sub_C
  have hD₀_mem : F.D₀ ∈ protectedFiber3 F.E C F.D₀ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨family, expFn, R_fn, cLoFn, cHiFn, hmono, hfam_mem, hfam_curv⟩ :=
    F.familyOfCompact C hC_comp hK₀_sub_C
  refine ⟨hD₀_mem, ⟨family, hfam_mem, ?_⟩, ?_⟩
  · intro α β hab
    exact H_noniso F.E F.hEnds (family α) (family β)
      (expFn α) (expFn β) (R_fn α) (cLoFn α) (cHiFn α) (R_fn β) (cLoFn β) (cHiFn β)
      (hfam_curv α) (hfam_curv β) (hmono.injective.ne hab)
  · intro D hD_mem
    refine ⟨exists_maximalGloballyHyperbolicVacuumDevelopment4 D.toVacuumInitialData, ?_⟩
    intro M tsM t2M scM connM csM manM g T m hmax
    let : TopologicalSpace M := tsM
    let : ChartedSpace Vec4 M := csM
    have hD_met : ∀ s ∈ B.c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
        D.toVacuumInitialData.metric.form s v₁ v₂ =
          misner3MetricBilin (B.c_tor s)
            (mfderiv I₃ I₃ B.c_tor s v₁) (mfderiv I₃ I₃ B.c_tor s v₂) := by
      intro s hs v₁ v₂
      have hsK₀ : s ∈ B.K₀ := B.hU_sub_K₀ hs
      have hsC : s ∈ C := hK₀_sub_C hsK₀
      rw [hD_mem.1 s hsC, F.hD₀_on_K₀_met s hsK₀]
      exact B.hD_tor_met s hs v₁ v₂
    have hD_sec : ∀ s ∈ B.c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
        D.toVacuumInitialData.second s v₁ v₂ =
          misner3SecondBilin (B.c_tor s)
            (mfderiv I₃ I₃ B.c_tor s v₁) (mfderiv I₃ I₃ B.c_tor s v₂) := by
      intro s hs v₁ v₂
      have hsK₀ : s ∈ B.K₀ := B.hU_sub_K₀ hs
      have hsC : s ∈ C := hK₀_sub_C hsK₀
      rw [hD_mem.2 s hsC, F.hD₀_on_K₀_sec s hsK₀]
      exact B.hD_tor_sec s hs v₁ v₂
    exact misnerCore_horizon_extensions_of_chart
      B.π_S1 B.hπ_cont B.c_tor B.hc_tor_atlas B.hc_tor_tgt B.hπ_ring
      B.K₀ B.hU_sub_K₀ D.toVacuumInitialData hD_met hD_sec hmax

end TruthMines.Results.CompactPastVacuumCauchyHorizon

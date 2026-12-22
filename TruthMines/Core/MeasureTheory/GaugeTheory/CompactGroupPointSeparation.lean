module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarConvolution
public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryMatrixCoordinates
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.UrysohnsLemma

/-!
# Point separation for compact Hausdorff groups

The averaged rank-one operator of a strongly continuous unitary orbit
is compact, symmetric and equivariant. The compact spectral theorem
then gives density of the finite-dimensional invariant subspaces.
The existing unitary-coordinate API and the faithful Haar regular
action turn this into separation by finite-dimensional matrix entries,
without assuming one faithful matrix representation.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Topology
open Module End
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (hρ : ∀ v : E, Continuous fun g => ρ g v)

private def orbitRankOne (v : E) (g : G) : E →L[ℂ] E :=
  InnerProductSpace.rankOne ℂ (ρ g v) (ρ g v)

include hρ

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
private theorem continuous_orbitRankOne (v : E) : Continuous (orbitRankOne ρ v) := by
  have h₁ : Continuous (fun g => ContinuousLinearMap.toSpanSingleton ℂ (ρ g v)) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℂ E).continuous.comp (hρ v)
  have h₂ : Continuous (fun g => (innerSL ℂ) (ρ g v)) := (innerSL ℂ).continuous.comp (hρ v)
  have he : orbitRankOne ρ v = fun g =>
      ContinuousLinearMap.toSpanSingleton ℂ (ρ g v) ∘L (innerSL ℂ) (ρ g v) := by
    funext g
    exact InnerProductSpace.rankOne_def' (ρ g v) (ρ g v)
  rw [he]
  exact h₁.clm_comp h₂

omit [IsTopologicalGroup G] [CompleteSpace E] in
private theorem integrable_orbitRankOne (v : E) : Integrable (orbitRankOne ρ v) μ :=
  (continuous_orbitRankOne ρ hρ v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit hρ in
private def averagedOrbitRankOne (v : E) : E →L[ℂ] E :=
  ∫ g, orbitRankOne ρ v g ∂μ

omit [IsTopologicalGroup G] in
private theorem averagedOrbitRankOne_isCompactOperator (v : E) :
    IsCompactOperator (averagedOrbitRankOne μ ρ v) := by
  let C := compactOperator (RingHom.id ℂ) E E
  have hC : IsClosed (C : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
  have hg (g : G) : orbitRankOne ρ v g ∈ C := by
    change IsCompactOperator (InnerProductSpace.rankOne ℂ (ρ g v) (ρ g v))
    rw [InnerProductSpace.rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (ρ g v))).comp_clm (innerSL ℂ (ρ g v))
  exact (C.restrictScalars ℝ).convex.integral_mem hC
    (Filter.Eventually.of_forall hg) (integrable_orbitRankOne μ ρ hρ v)

omit [IsTopologicalGroup G] in
private theorem averagedOrbitRankOne_inner (v u w : E) :
    ⟪u, averagedOrbitRankOne μ ρ v w⟫_ℂ =
      ∫ g, ⟪u, ρ g v⟫_ℂ * ⟪ρ g v, w⟫_ℂ ∂μ := by
  let P := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E w)
  change P (∫ g, orbitRankOne ρ v g ∂μ) = _
  rw [← P.integral_comp_comm (integrable_orbitRankOne μ ρ hρ v)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  change ⟪u, orbitRankOne ρ v g w⟫_ℂ = _
  rw [orbitRankOne, InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]

omit [IsTopologicalGroup G] in
private theorem averagedOrbitRankOne_isSymmetric (v : E) :
    (averagedOrbitRankOne μ ρ v).IsSymmetric := by
  intro u w
  change ⟪averagedOrbitRankOne μ ρ v u, w⟫_ℂ = ⟪u, averagedOrbitRankOne μ ρ v w⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (averagedOrbitRankOne μ ρ v u) w, averagedOrbitRankOne_inner μ ρ hρ,
    averagedOrbitRankOne_inner μ ρ hρ, ← integral_conj]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  simp only [map_mul, inner_conj_symm, mul_comm]

variable [Measure.IsMulLeftInvariant μ]

private theorem averagedOrbitRankOne_commutes (v u : E) (h : G) :
    averagedOrbitRankOne μ ρ v (ρ h u) = ρ h (averagedOrbitRankOne μ ρ v u) := by
  have heval (w : E) : averagedOrbitRankOne μ ρ v w = ∫ g, orbitRankOne ρ v g w ∂μ :=
    ((ContinuousLinearMap.apply ℂ E w).integral_comp_comm
      (integrable_orbitRankOne μ ρ hρ v)).symm
  rw [heval, heval]
  let L : E →L[ℂ] E := (ρ h).toContinuousLinearEquiv
  change (∫ g, orbitRankOne ρ v g (ρ h u) ∂μ) = L (∫ g, orbitRankOne ρ v g u ∂μ)
  have hI : Integrable (fun g => orbitRankOne ρ v g u) μ :=
    ((continuous_orbitRankOne ρ hρ v).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← L.integral_comp_comm hI]
  have hme : MeasurableEmbedding (fun g : G => h * g) := (Homeomorph.mulLeft h).measurableEmbedding
  have hshift : (∫ g, orbitRankOne ρ v (h * g) (ρ h u) ∂μ) =
      ∫ g, orbitRankOne ρ v g (ρ h u) ∂μ := by
    let F (g : G) := orbitRankOne ρ v g (ρ h u)
    change (∫ g, F (h * g) ∂μ) = ∫ g, F g ∂μ
    rw [← hme.integral_map, map_mul_left_eq_self]
  rw [← hshift]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  have he : ρ (h * g) v = ρ h (ρ g v) := by rw [map_mul]; rfl
  change orbitRankOne ρ v (h * g) (ρ h u) = ρ h (orbitRankOne ρ v g u)
  simp only [orbitRankOne, InnerProductSpace.rankOne_apply, he, LinearIsometryEquiv.inner_map_map,
    map_smul]

private theorem averagedOrbitRankOne_ne_zero {v : E} (hv : v ≠ 0) :
    averagedOrbitRankOne μ ρ v ≠ 0 := by
  let q (g : G) := ‖⟪ρ g v, v⟫_ℂ‖ ^ 2
  have hq : Continuous q := ((hρ v).inner continuous_const).norm.pow 2
  have hq1 : 0 < q 1 := by
    have he : ρ (1 : G) v = v := by rw [map_one]; rfl
    dsimp [q]
    rw [he]
    exact pow_pos (norm_pos_iff.mpr (inner_self_eq_zero.not.mpr hv)) 2
  let inst : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) univ isCompact_univ (by simp)
  have ho : Function.support q ∈ 𝓝 (1 : G) :=
    (isOpen_ne_fun hq continuous_const).mem_nhds hq1.ne'
  have hpos : 0 < ∫ g, q g ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
      (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
      (Measure.measure_pos_of_mem_nhds μ ho)
  have hreal : (⟪v, averagedOrbitRankOne μ ρ v v⟫_ℂ).re = ∫ g, q g ∂μ := by
    rw [averagedOrbitRankOne_inner μ ρ hρ]
    have hc : Continuous (fun g => ⟪v, ρ g v⟫_ℂ * ⟪ρ g v, v⟫_ℂ) :=
      (continuous_const.inner (hρ v)).mul ((hρ v).inner continuous_const)
    have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    change RCLike.re (∫ g, ⟪v, ρ g v⟫_ℂ * ⟪ρ g v, v⟫_ℂ ∂μ) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro g
    change (⟪v, ρ g v⟫_ℂ * ⟪ρ g v, v⟫_ℂ).re = q g
    rw [← inner_conj_symm (𝕜 := ℂ) v (ρ g v), mul_comm, Complex.mul_conj]
    exact (Complex.sq_norm _).symm
  intro hzero
  rw [hzero, zero_apply, inner_zero_right, Complex.zero_re] at hreal
  exact hpos.ne' hreal.symm

omit hρ in
/-- Vectors belonging to some finite-dimensional invariant subspace of the representation. -/
private def finiteInvariantVectors : Set E :=
  {v | ∃ W : Submodule ℂ E, v ∈ W ∧ FiniteDimensional ℂ W ∧
    ∀ (g : G) (w : E), w ∈ W → ρ g w ∈ W}

include μ

/-- The finite-dimensional invariant subspaces of a strongly continuous
unitary action of a compact group have dense span. -/
private theorem dense_span_finiteInvariantVectors :
    Dense (Submodule.span ℂ (finiteInvariantVectors ρ) : Set E) := by
  classical
  let S := Submodule.span ℂ (finiteInvariantVectors ρ)
  have hstab (g : G) (v : E) (hv : v ∈ S) : ρ g v ∈ S := by
    refine Submodule.span_induction (p := fun w _ => ρ g w ∈ S) ?_ ?_ ?_ ?_ hv
    · rintro w ⟨W, hw, hfin, hstable⟩
      exact Submodule.subset_span ⟨W, hstable g w hw, hfin, hstable⟩
    · simp
    · intro w z _ _ hw hz
      rw [map_add]
      exact S.add_mem hw hz
    · intro c w _ hw
      rw [map_smul]
      exact S.smul_mem c hw
  have horth : Sᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff Sᗮ).mpr
    intro v hv
    by_contra hv0
    let T := averagedOrbitRankOne μ ρ v
    have hcompact : IsCompactOperator T := averagedOrbitRankOne_isCompactOperator μ ρ hρ v
    have hsymm : T.IsSymmetric := averagedOrbitRankOne_isSymmetric μ ρ hρ v
    have hnz : T ≠ 0 := averagedOrbitRankOne_ne_zero μ ρ hρ hv0
    have hex : ∃ c : ℂ, Module.End.HasEigenvalue T.toLinearMap c ∧ c ≠ 0 := by
      by_contra! h
      exact hnz ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hcompact hsymm).mp h)
    obtain ⟨c, hc, hc0⟩ := hex
    let W := Module.End.eigenspace T.toLinearMap c
    have hW : W ≠ ⊥ := hasEigenvalue_iff.mp hc
    have hfin : FiniteDimensional ℂ W := ContinuousLinearMap.finite_dimensional_eigenspace hcompact c hc0
    have hWs (g : G) (w : E) (hw : w ∈ W) : ρ g w ∈ W := by
      have hw' : T w = c • w := mem_eigenspace_iff.mp hw
      apply mem_eigenspace_iff.mpr
      change T (ρ g w) = _
      rw [averagedOrbitRankOne_commutes μ ρ hρ, hw', map_smul]
    have hWsub : W ≤ S := fun w hw => Submodule.subset_span ⟨W, hw, hfin, hWs⟩
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hW
    have hOrb (g : G) : ρ g v ∈ Sᗮ := by
      apply (S.mem_orthogonal _).mpr
      intro u hu
      have hz := (S.mem_orthogonal _).mp hv (ρ g⁻¹ u) (hstab g⁻¹ u hu)
      have he : ρ g (ρ g⁻¹ u) = u := by
        change (ρ g * ρ g⁻¹) u = u
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      calc
        ⟪u, ρ g v⟫_ℂ = ⟪ρ g (ρ g⁻¹ u), ρ g v⟫_ℂ := congrArg (fun w => ⟪w, ρ g v⟫_ℂ) he.symm
        _ = 0 := by rw [LinearIsometryEquiv.inner_map_map]; exact hz
    have hTw : T w ∈ Sᗮ := by
      change averagedOrbitRankOne μ ρ v w ∈ Sᗮ
      rw [show averagedOrbitRankOne μ ρ v w = ∫ g, orbitRankOne ρ v g w ∂μ from
        ((ContinuousLinearMap.apply ℂ E w).integral_comp_comm
          (integrable_orbitRankOne μ ρ hρ v)).symm]
      have hI : Integrable (fun g => orbitRankOne ρ v g w) μ :=
        ((continuous_orbitRankOne ρ hρ v).clm_apply continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      apply ((Sᗮ).restrictScalars ℝ).convex.integral_mem S.isClosed_orthogonal _ hI
      exact Filter.Eventually.of_forall (fun g => (Sᗮ).smul_mem ⟪ρ g v, w⟫_ℂ (hOrb g))
    have hw' : T w = c • w := mem_eigenspace_iff.mp hw
    have hwo : w ∈ Sᗮ := by
      have hh := (Sᗮ).smul_mem c⁻¹ hTw
      rw [hw', smul_smul, inv_mul_cancel₀ hc0, one_smul] at hh
      exact hh
    exact hw0 (inner_self_eq_zero.mp ((S.mem_orthogonal _).mp hwo w (hWsub hw)))
  have htop : S.topologicalClosure = ⊤ := S.topologicalClosure_eq_top_iff.mpr horth
  change Dense (S : Set E)
  rw [dense_iff_closure_eq, ← S.topologicalClosure_coe, htop]
  rfl

open CompactGraph
open CompactGraph.RepCoeff

omit μ hρ in
private def restrictedUnitaryRepresentation (W : Submodule ℂ E)
    (hW : ∀ (g : G) (w : E), w ∈ W → ρ g w ∈ W) : Representation ℂ G W where
  toFun g := (ρ g).toLinearEquiv.toLinearMap.restrict (hW g)
  map_one' := LinearMap.ext fun w => Subtype.ext (by change ρ 1 w = w; rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun w => Subtype.ext (by
    change ρ (g * h) w = ρ g (ρ h w)
    rw [map_mul]
    rfl)

private theorem eq_one_of_finite_unitary_coordinates (g : G)
    (h : ∀ (n : ℕ) (π : G →* Matrix.unitaryGroup (Fin n) ℂ), Continuous π → π g = 1) :
    ρ g = 1 := by
  classical
  have hv : ∀ v ∈ finiteInvariantVectors ρ, ρ g v = v := by
    rintro _ ⟨W, hv, hfin, hW⟩
    let instW := hfin
    let σ := restrictedUnitaryRepresentation ρ W hW
    let b := stdOrthonormalBasis ℂ W
    have hp : PreservesInner σ := fun a x y => (ρ a).inner_map_map x y
    have hc : ContinuousOrbits σ := fun w => (hρ (w : E)).subtype_mk _
    let π := unitaryMatrixCoordinates σ hp b
    have hπ : π g = 1 := h _ π (continuous_unitaryMatrixCoordinates σ hp b hc)
    have hM : (σ g).toMatrix b.toBasis b.toBasis = 1 :=
      congrArg Subtype.val hπ
    have hσ : σ g = 1 := by
      apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
      rw [LinearMap.toMatrix_one]
      exact hM
    have hfix := LinearMap.congr_fun hσ ⟨_, hv⟩
    exact congrArg Subtype.val hfix
  have hS : ∀ v ∈ Submodule.span ℂ (finiteInvariantVectors ρ), ρ g v = v := by
    intro v hm
    refine Submodule.span_induction (p := fun v _ => ρ g v = v) hv (map_zero _) ?_ ?_ hm
    · intro u w _ _ hu hw
      rw [map_add, hu, hw]
    · intro c u _ hu
      rw [map_smul, hu]
  have he : (fun v : E => ρ g v) = id := (ρ g).continuous.ext_on
    (dense_span_finiteInvariantVectors μ ρ hρ) continuous_id hS
  ext v
  exact congrFun he v

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

noncomputable section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulRightInvariant μ]

omit [CompactSpace G] [IsProbabilityMeasure μ] in
private theorem rightRegular_mul (g h : G) (v : HaarL2 μ) :
    rightRegular μ (g * h) v = rightRegular μ g (rightRegular μ h v) := by
  change Lp.compMeasurePreserving (fun x => x * (g * h)) (measurePreserving_mul_right μ (g * h)) v =
    Lp.compMeasurePreserving (fun x => x * g) (measurePreserving_mul_right μ g)
      (Lp.compMeasurePreserving (fun x => x * h) (measurePreserving_mul_right μ h) v)
  simpa only [Function.comp_def, mul_assoc] using
    (Lp.compMeasurePreserving_comp_apply v (measurePreserving_mul_right μ h)
      (measurePreserving_mul_right μ g))

omit [CompactSpace G] [IsProbabilityMeasure μ] in
private theorem rightRegular_one (v : HaarL2 μ) : rightRegular μ 1 v = v := by
  let F (φ : {f : G → G // MeasurePreserving f μ μ}) :=
    Lp.compMeasurePreserving φ.val φ.property v
  have he : (⟨fun x : G => x * 1, measurePreserving_mul_right μ 1⟩ :
      {f : G → G // MeasurePreserving f μ μ}) = ⟨id, MeasurePreserving.id μ⟩ :=
    Subtype.ext (funext mul_one)
  calc
    _ = F ⟨fun x : G => x * 1, measurePreserving_mul_right μ 1⟩ := rfl
    _ = F ⟨id, MeasurePreserving.id μ⟩ := congrArg F he
    _ = _ := Lp.compMeasurePreserving_id_apply v

private def regularUnitaryEquiv (g : G) : HaarL2 μ ≃ₗᵢ[ℂ] HaarL2 μ where
  toFun := rightRegular μ g
  invFun := rightRegular μ g⁻¹
  left_inv v := by rw [← rightRegular_mul, inv_mul_cancel, rightRegular_one]
  right_inv v := by rw [← rightRegular_mul, mul_inv_cancel, rightRegular_one]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := (rightRegular μ g).norm_map

private def rightRegularRepresentation : G →* (HaarL2 μ ≃ₗᵢ[ℂ] HaarL2 μ) where
  toFun := regularUnitaryEquiv μ
  map_one' := by
    apply LinearIsometryEquiv.ext
    exact rightRegular_one μ
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    exact rightRegular_mul μ g h

variable [T2Space G] [μ.WeaklyRegular] [Measure.IsMulLeftInvariant μ]

include μ in
/-- Finite-dimensional unitary representations detect every nonidentity
element of a compact Hausdorff group, with no faithful matrix model assumed. -/
theorem exists_unitaryMatrix_detects_ne_one (g : G) (hg : g ≠ 1) :
    ∃ (n : ℕ) (π : G →* Matrix.unitaryGroup (Fin n) ℂ), Continuous π ∧ π g ≠ 1 := by
  classical
  by_contra! h
  let R := rightRegularRepresentation μ
  have hR (v : HaarL2 μ) : Continuous (fun x => R x v) := continuous_rightRegular μ v
  have he := eq_one_of_finite_unitary_coordinates μ R hR g h
  have hDis : Disjoint ({1} : Set G) {g} := Set.disjoint_left.mpr
    (fun x hx hx' => hg ((Set.mem_singleton_iff.mp hx').symm.trans (Set.mem_singleton_iff.mp hx)))
  obtain ⟨u, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton hDis
  let F : C(G, ℂ) := ⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hF0 : F 1 = 0 := congrArg Complex.ofReal (h0 (Set.mem_singleton 1))
  have hF1 : F g = 1 := congrArg Complex.ofReal (h1 (Set.mem_singleton g))
  have hL : rightRegular μ g (haarToL2 μ F) = haarToL2 μ F :=
    congrArg (fun E : HaarL2 μ ≃ₗᵢ[ℂ] HaarL2 μ => E (haarToL2 μ F)) he
  rw [rightRegular_haarToL2] at hL
  let inst : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) univ isCompact_univ (by simp)
  have hEq := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ hL
  have hG := congrArg (fun f : C(G, ℂ) => f 1) hEq
  change F (1 * g) = F 1 at hG
  rw [one_mul, hF1, hF0] at hG
  exact one_ne_zero hG

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

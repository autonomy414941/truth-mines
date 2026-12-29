module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.Averaging
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TruthMines.Results.HereditarilyIndecomposableIsometries.AverageProjection

/-!
# Almost orthogonal conjugates of a finite-rank projection

Let `𝒢` be a group of surjective linear isometries of a real normed space `E`, each a finite-rank
perturbation of the identity. Let `T ∈ 𝒢` and let `P` be the projection onto the range of `T - 1`
along the fixed space of `T`. If every nonzero vector in the range of `P` has an orbit spanning an
infinite-dimensional subspace, then for each finite subset `s` of `𝒢` and each `η > 0` there is
`g ∈ 𝒢` such that the conjugate `g P g⁻¹` is `η`-orthogonal to `h P h⁻¹` for all `h ∈ s`.

The trace inner product of two conjugates does not depend on the finite-dimensional subspace in
which it is computed. It is made small by averaging in a large subspace, and it is then compared
with operator norms in the subspace spanned by the ranges of the two conjugates, whose dimension is
at most twice the rank of `P`.
-/

@[expose] public section

open Module Set
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The group of isometries `g` such that `g - 1` takes values in a given subspace. -/
def movingSubgroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (L : Submodule 𝕜 E) : Subgroup (E ≃ₗᵢ[𝕜] E) where
  carrier := {g | ∀ x, g x - x ∈ L}
  one_mem' x := by simp
  mul_mem' {g h} hg hh x := by
    have h1 : (g * h) x - x = (g (h x) - h x) + (h x - x) := by
      change g (h x) - x = _
      abel
    rw [h1]
    exact L.add_mem (hg _) (hh x)
  inv_mem' {g} hg x := by
    have h := L.neg_mem (hg (g⁻¹ x))
    have h1 : g (g⁻¹ x) = x := g.apply_symm_apply x
    rwa [h1, neg_sub] at h

/-- Finitely many finite-rank perturbations of the identity move all vectors along one
finite-dimensional subspace. -/
theorem exists_finiteDimensional_moving {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (K : Finset (E ≃ₗᵢ[𝕜] E))
    (hK : ∀ g ∈ K, ∃ M : Submodule 𝕜 E, FiniteDimensional 𝕜 M ∧ ∀ x, g x - x ∈ M) :
    ∃ L : Submodule 𝕜 E, FiniteDimensional 𝕜 L ∧ ∀ g ∈ K, g ∈ movingSubgroup L := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert g K _ ih =>
    obtain ⟨L, hLfin, hL⟩ := ih fun h hh => hK h (Finset.mem_insert_of_mem hh)
    obtain ⟨M, hMfin, hM⟩ := hK g (Finset.mem_insert_self g K)
    refine ⟨M ⊔ L, inferInstance, fun h hh x => ?_⟩
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact (le_sup_left : M ≤ M ⊔ L) (hM x)
    · exact (le_sup_right : L ≤ M ⊔ L) (hL h hh x)

/-- If the orbits of all nonzero vectors in a finite-dimensional subspace `F` span
infinite-dimensional subspaces, then finitely many group elements suffice to make the spans of all
these orbits large. -/
theorem exists_finset_orbit_finrank (𝒢 : Set (E ≃ₗᵢ[ℝ] E)) (F : Submodule ℝ E)
    [FiniteDimensional ℝ F] (horb : ∀ x ∈ F, x ≠ 0 →
      ¬ FiniteDimensional ℝ (Submodule.span ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g x) '' 𝒢))) (N : ℕ) :
    ∃ t : Finset (E ≃ₗᵢ[ℝ] E), (∀ g ∈ t, g ∈ 𝒢) ∧ ∀ x ∈ F, x ≠ 0 →
      N ≤ finrank ℝ (Submodule.span ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g x) '' t)) := by
  classical
  have h1 : ∀ x ∈ Metric.sphere (0 : F) 1, ∃ g : Fin N → E ≃ₗᵢ[ℝ] E, (∀ i, g i ∈ 𝒢) ∧
      LinearIndependent ℝ fun i => g i (x : E) := by
    intro x hx
    have hx0 : (x : E) ≠ 0 := by
      intro h
      have h2 : x = 0 := Subtype.ext h
      rw [h2] at hx
      simp at hx
    obtain ⟨b, hb, hspan, hli⟩ :=
      exists_linearIndependent ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g (x : E)) '' 𝒢)
    have hinf : b.Infinite := by
      intro hbfin
      apply horb x x.2 hx0
      rw [← hspan]
      exact FiniteDimensional.span_of_finite ℝ hbfin
    have : Infinite b := hinf.to_subtype
    let e : Fin N ↪ b := Fin.valEmbedding.trans (Infinite.natEmbedding b)
    have h2 : ∀ i, ∃ g ∈ 𝒢, g (x : E) = (e i : E) := fun i => hb (e i).2
    choose g hg hgx using h2
    refine ⟨g, hg, ?_⟩
    have h3 : (fun i => g i (x : E)) = (Subtype.val : b → E) ∘ e := funext hgx
    rw [h3]
    exact hli.comp e e.injective
  choose g hg hgli using h1
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨q, hq⟩ := (isCompact_sphere (0 : F) 1).elim_nhds_subcover'
    (fun x hx => {y : F | LinearIndependent ℝ fun i => g x hx i (y : E)}) fun x hx => by
      have h2 : IsOpen {y : F | LinearIndependent ℝ fun i => g x hx i (y : E)} := by
        have h3 : Continuous fun y : F => fun i => g x hx i (y : E) :=
          continuous_pi fun i => (g x hx i).continuous.comp continuous_subtype_val
        exact isOpen_setOfPred_linearIndependent.preimage h3
      exact h2.mem_nhds (hgli x hx)
  refine ⟨q.biUnion fun x => Finset.univ.image (g x x.2), fun h hh => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hg _ _ i
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : F := ‖x‖⁻¹ • ⟨x, hx⟩
    have hy : y ∈ Metric.sphere (0 : F) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hxn.ne'
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hq hy)
    have h2 : LinearIndependent ℝ fun i => g z z.2 i (y : E) := hyz
    have h3 := finrank_span_eq_card h2
    rw [Fintype.card_fin] at h3
    refine le_of_eq_of_le h3.symm ?_
    have : FiniteDimensional ℝ (Submodule.span ℝ ((fun h : E ≃ₗᵢ[ℝ] E => h x) ''
        (q.biUnion fun x => Finset.univ.image (g x x.2)))) :=
      FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have h4 : g z z.2 i (y : E) = ‖x‖⁻¹ • g z z.2 i x := by
      change g z z.2 i (‖x‖⁻¹ • x) = _
      rw [map_smul]
    change g z z.2 i (y : E) ∈ _
    rw [h4]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨g z z.2 i, ?_, rfl⟩)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨z, hz, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)

/-- A Euclidean model of a finite-dimensional subspace, with the induced orthogonal action of the
isometries that move all vectors along this subspace. -/
theorem exists_model_action (L : Submodule ℝ E) [FiniteDimensional ℝ L] :
    ∃ (φ : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)))
      (w : (E ≃ₗᵢ[ℝ] E) →
        EuclideanSpace ℝ (Fin (finrank ℝ L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L))),
      (∀ x, auerbachConst (finrank ℝ L) * ‖x‖ ^ 2 ≤ ‖φ x‖ ^ 2 ∧ ‖φ x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
      ∀ g ∈ movingSubgroup L, ∀ (x : L) (hx : g x ∈ L), w g (φ x) = φ ⟨g x, hx⟩ := by
  classical
  obtain ⟨φ, hφ, hi⟩ := exists_euclidean_model L
  let u : (L ≃ₗᵢ[ℝ] L) →
      EuclideanSpace ℝ (Fin (finrank ℝ L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)) := fun g =>
    { (φ.symm.trans g.toLinearEquiv).trans φ with
      norm_map' := fun ξ => by
        change ‖φ (g (φ.symm ξ))‖ = ‖ξ‖
        rw [hi, φ.apply_symm_apply] }
  let w : (E ≃ₗᵢ[ℝ] E) →
      EuclideanSpace ℝ (Fin (finrank ℝ L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)) := fun g =>
    if h : ∀ x, g x - x ∈ L then u (restrictIsometry L g h) else 1
  have hw : ∀ g (h : ∀ x, g x - x ∈ L), w g = u (restrictIsometry L g h) := fun g h =>
    dite_eq_left h
  refine ⟨φ, w, hφ, fun g hg x hx => ?_⟩
  have h1 : ∀ x, g x - x ∈ L := hg
  rw [hw g h1]
  change φ (restrictIsometry L g h1 (φ.symm (φ x))) = _
  rw [φ.symm_apply_apply]
  rfl

section ModelOp

variable {L : Submodule ℝ E} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

/-- An operator with values in a subspace `L`, transported to a model `H` of `L`. -/
noncomputable def modelOp (φ : L ≃ₗ[ℝ] H) (A : E →L[ℝ] E) (hA : ∀ x, A x ∈ L) : H →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    (φ.conj ((A : E →ₗ[ℝ] E).restrict (p := L) (q := L) fun x _ => hA x))

theorem modelOp_apply (φ : L ≃ₗ[ℝ] H) (A : E →L[ℝ] E) (hA : ∀ x, A x ∈ L) (x : L) :
    modelOp φ A hA (φ x) = φ ⟨A x, hA x⟩ := by
  change φ ((A : E →ₗ[ℝ] E).restrict (p := L) (q := L) (fun x _ => hA x) (φ.symm (φ x))) = _
  rw [φ.symm_apply_apply]
  rfl

theorem modelOp_comp (φ : L ≃ₗ[ℝ] H) (A B : E →L[ℝ] E) (hA : ∀ x, A x ∈ L) (hB : ∀ x, B x ∈ L)
    (hAB : ∀ x, (A.comp B) x ∈ L) :
    (modelOp φ A hA).comp (modelOp φ B hB) = modelOp φ (A.comp B) hAB := by
  ext ξ
  obtain ⟨x, rfl⟩ := φ.surjective ξ
  rw [ContinuousLinearMap.comp_apply, modelOp_apply, modelOp_apply, modelOp_apply]
  rfl

/-- The trace of an operator computed in a subspace containing its range. -/
noncomputable def traceOn (L : Submodule ℝ E) (A : E →L[ℝ] E) (hA : ∀ x, A x ∈ L) : ℝ :=
  LinearMap.trace ℝ L ((A : E →ₗ[ℝ] E).restrict (p := L) (q := L) fun x _ => hA x)

theorem opTrace_modelOp (φ : L ≃ₗ[ℝ] H) (A : E →L[ℝ] E) (hA : ∀ x, A x ∈ L) :
    opTrace H (modelOp φ A hA) = traceOn L A hA :=
  LinearMap.trace_conj' _ φ

/-- The trace does not depend on the finite-dimensional subspace in which it is computed. -/
theorem traceOn_eq_of_le {M L : Submodule ℝ E} [FiniteDimensional ℝ L] (h : M ≤ L) (A : E →L[ℝ] E)
    (hA : ∀ x, A x ∈ M) : traceOn L A (fun x => h (hA x)) = traceOn M A hA := by
  let M' : Submodule ℝ L := M.comap L.subtype
  let e : M' ≃ₗ[ℝ] M := Submodule.comapSubtypeEquivOfLe h
  let AL : L →ₗ[ℝ] L := (A : E →ₗ[ℝ] E).restrict (p := L) (q := L) fun x _ => h (hA x)
  have h1 : ∀ x, AL x ∈ M' := fun x => hA x
  have h2 := LinearMap.trace_restrict_eq_of_forall_mem M' AL h1
  change LinearMap.trace ℝ L AL = LinearMap.trace ℝ M _
  rw [← h2, ← LinearMap.trace_conj' _ e]
  congr 1

/-- The model of the projection onto the range of `T - 1` along the fixed space of `T`. -/
theorem IsMovingProjection.modelOp {T : E ≃ₗᵢ[ℝ] E} {P : E →L[ℝ] E} (hP : IsMovingProjection T P)
    (φ : L ≃ₗ[ℝ] H) (u : H ≃ₗᵢ[ℝ] H) (hu : ∀ (x : L) (hx : T x ∈ L), u (φ x) = φ ⟨T x, hx⟩)
    (hT : T ∈ movingSubgroup L) (hPL : ∀ x, P x ∈ L) :
    IsMovingProjection u (HereditarilyIndecomposableIsometries.modelOp φ P hPL) := by
  have hTL : ∀ x ∈ L, T x ∈ L := fun x hx => by simpa using L.add_mem (hT x) hx
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective ξ
    obtain ⟨y, hy⟩ := hP.mem_range x
    refine ⟨φ ⟨P y, hPL y⟩, ?_⟩
    rw [modelOp_apply, hu _ (hTL _ (hPL y)), ← map_sub]
    congr 1
    ext
    change P x = T (P y) - P y
    rw [hP.sub_apply, hy]
  · obtain ⟨x, rfl⟩ := φ.surjective ξ
    rw [modelOp_apply, ← map_sub, hu _ (hTL _ (Submodule.sub_mem _ x.2 (hPL x)))]
    congr 1
    ext
    exact hP.sub_fixed x

end ModelOp

/-- For orthogonal projections `p` and `q`, the trace of `p q` is nonnegative and bounds the square
of the norm of `p` on the range of `q`. -/
theorem norm_sq_le_opTrace_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {p q : H →L[ℝ] H} (hp : ∀ x y, inner ℝ (p x) y = inner ℝ x (p y))
    (hpp : ∀ x, p (p x) = p x) (hq : ∀ x y, inner ℝ (q x) y = inner ℝ x (q y))
    (hqq : ∀ x, q (q x) = q x) :
    0 ≤ opTrace H (p.comp q) ∧ ∀ x, ‖p (q x)‖ ^ 2 ≤ opTrace H (p.comp q) * ‖q x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ H
  have h1 : opTrace H (p.comp q) = ∑ i, ‖p (q (b i))‖ ^ 2 := by
    have h2 : p.comp q = (p.comp q).comp q := by
      ext x
      simp [hqq]
    rw [h2, opTrace_comp_comm, opTrace_eq_sum_inner b]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℝ (b i) (q (p (q (b i)))) = _
    rw [← hq, ← hpp, ← hp, real_inner_self_eq_norm_sq, hpp]
  refine ⟨by rw [h1]; positivity, fun x => ?_⟩
  have h2 : p (q x) = ∑ i, inner ℝ (b i) (q x) • p (q (b i)) := by
    conv_lhs => rw [← hqq x, ← b.sum_repr' (q x)]
    simp only [map_sum, map_smul]
  have h3 : ‖p (q x)‖ ≤ ∑ i, |inner ℝ (b i) (q x)| * ‖p (q (b i))‖ := by
    rw [h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  calc ‖p (q x)‖ ^ 2 ≤ (∑ i, |inner ℝ (b i) (q x)| * ‖p (q (b i))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ ≤ (∑ i, |inner ℝ (b i) (q x)| ^ 2) * ∑ i, ‖p (q (b i))‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = opTrace H (p.comp q) * ‖q x‖ ^ 2 := by
        rw [h1, mul_comm]
        congr 1
        rw [← b.sum_sq_norm_inner_right (q x)]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs]

/-- The trace of the product of two moving projections controls the norm of the product, with a
constant depending only on the dimension of a subspace containing both ranges. -/
theorem norm_sq_le_traceOn_mul {T₁ T₂ : E ≃ₗᵢ[ℝ] E} {P₁ P₂ : E →L[ℝ] E}
    (h₁ : IsMovingProjection T₁ P₁) (h₂ : IsMovingProjection T₂ P₂) (M : Submodule ℝ E)
    [FiniteDimensional ℝ M] (hM₁ : ∀ x, P₁ x ∈ M) (hM₂ : ∀ x, P₂ x ∈ M)
    (hM : ∀ x, (P₁.comp P₂) x ∈ M) :
    0 ≤ traceOn M (P₁.comp P₂) hM ∧ ∀ x, auerbachConst (finrank ℝ M) * ‖P₁ (P₂ x)‖ ^ 2 ≤
      traceOn M (P₁.comp P₂) hM * ‖P₂ x‖ ^ 2 := by
  obtain ⟨φ, w, hφ, hw⟩ := exists_model_action M
  have hT₁ : T₁ ∈ movingSubgroup M := fun x => by rw [← h₁.apply_sub]; exact hM₁ _
  have hT₂ : T₂ ∈ movingSubgroup M := fun x => by rw [← h₂.apply_sub]; exact hM₂ _
  have hp := h₁.modelOp φ (w T₁) (hw T₁ hT₁) hT₁ hM₁
  have hq := h₂.modelOp φ (w T₂) (hw T₂ hT₂) hT₂ hM₂
  have h3 := norm_sq_le_opTrace_mul hp.inner_eq hp.idem hq.inner_eq hq.idem
  rw [modelOp_comp φ P₁ P₂ hM₁ hM₂ hM, opTrace_modelOp] at h3
  refine ⟨h3.1, fun x => ?_⟩
  have h4 := h3.2 (φ ⟨P₂ x, hM₂ x⟩)
  rw [modelOp_apply, modelOp_apply] at h4
  have h5 : (⟨P₂ (P₂ x), hM₂ _⟩ : M) = ⟨P₂ x, hM₂ x⟩ := Subtype.ext (h₂.idem x)
  rw [h5] at h4
  exact (hφ _).1.trans (h4.trans (mul_le_mul_of_nonneg_left (hφ _).2 h3.1))

theorem finrank_range_conjIsometry (g : E ≃ₗᵢ[ℝ] E) (P : E →L[ℝ] E) :
    finrank ℝ (conjIsometry g P : E →ₗ[ℝ] E).range = finrank ℝ (P : E →ₗ[ℝ] E).range := by
  have h1 : (conjIsometry g P : E →ₗ[ℝ] E).range =
      (P : E →ₗ[ℝ] E).range.map (g.toLinearEquiv : E →ₗ[ℝ] E) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨P (g.symm x), ⟨g.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨g x, ?_⟩
      change g (P (g.symm (g x))) = g (P x)
      rw [g.symm_apply_apply]
  rw [h1, LinearEquiv.finrank_map_eq]

/-- **Almost orthogonal conjugates.** Let `𝒢` be a group of finite-rank isometries, `T ∈ 𝒢`, and `P`
the projection onto the range of `T - 1` along the fixed space of `T`. If the orbits of all nonzero
vectors in the range of `P` span infinite-dimensional subspaces, then some conjugate of `P` under
`𝒢` is almost orthogonal to finitely many given conjugates. -/
theorem exists_almost_orthogonal_conjugate (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) {T : E ≃ₗᵢ[ℝ] E} (hT : T ∈ 𝒢) {P : E →L[ℝ] E}
    (hP : IsMovingProjection T P)
    (horb : ∀ x, x ≠ 0 → P x = x →
      ¬ FiniteDimensional ℝ (Submodule.span ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g x) '' 𝒢)))
    (s : Finset (E ≃ₗᵢ[ℝ] E)) (hs : ∀ h ∈ s, h ∈ 𝒢) {η : ℝ} (hη : 0 < η) :
    ∃ g ∈ 𝒢, ∀ h ∈ s, ‖(conjIsometry h P).comp (conjIsometry g P)‖ ≤ η ∧
      ‖(conjIsometry g P).comp (conjIsometry h P)‖ ≤ η := by
  classical
  let F : Submodule ℝ E := (P : E →ₗ[ℝ] E).range
  have hFP : ∀ x ∈ F, P x = x := by
    rintro _ ⟨x, rfl⟩
    exact hP.idem x
  have hFfin : FiniteDimensional ℝ F := by
    obtain ⟨M, hMfin, hM⟩ := hfin T hT
    refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hP.mem_range x
    change P x ∈ M
    rw [hy]
    exact hM y
  let r : ℕ := finrank ℝ F
  let c : ℝ := auerbachConst (r + r)
  have hc : 0 < c := auerbachConst_pos _
  let κ : ℝ := c * (η / 2) ^ 2
  have hκ : 0 < κ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (s.card * (r : ℝ) ^ 2 / κ)
  rw [div_lt_iff₀ hκ, mul_comm (N : ℝ)] at hN
  obtain ⟨t, ht𝒢, ht⟩ := exists_finset_orbit_finrank (𝒢 : Set (E ≃ₗᵢ[ℝ] E)) F
    (fun x hx hx0 => horb x hx0 (hFP x hx)) N
  let K : Finset (E ≃ₗᵢ[ℝ] E) := insert T (t ∪ s)
  have hK : ∀ g ∈ K, g ∈ 𝒢 := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hT
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact ht𝒢 g hg
      · exact hs g hg
  obtain ⟨L, hLfin, hL⟩ := exists_finiteDimensional_moving K fun g hg => hfin g (hK g hg)
  let Γ₀ : Subgroup (E ≃ₗᵢ[ℝ] E) := 𝒢 ⊓ movingSubgroup L
  have hKΓ : ∀ g ∈ K, g ∈ Γ₀ := fun g hg => ⟨hK g hg, hL g hg⟩
  have hTΓ : T ∈ Γ₀ := hKΓ T (Finset.mem_insert_self _ _)
  have htΓ : ∀ g ∈ t, g ∈ Γ₀ := fun g hg =>
    hKΓ g (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  have hsΓ : ∀ g ∈ s, g ∈ Γ₀ := fun g hg =>
    hKΓ g (Finset.mem_insert_of_mem (Finset.mem_union_right _ hg))
  have hΓL : ∀ g ∈ Γ₀, ∀ x ∈ L, g x ∈ L := fun g hg x hx => by
    simpa using L.add_mem (hg.2 x) hx
  obtain ⟨φ, w, -, hw⟩ := exists_model_action L
  have hPL : ∀ x, P x ∈ L := by
    intro x
    obtain ⟨y, hy⟩ := hP.mem_range x
    rw [hy]
    exact hTΓ.2 y
  let p := modelOp φ P hPL
  have hp : IsMovingProjection (w T) p := hP.modelOp φ (w T) (hw T hTΓ.2) hTΓ.2 hPL
  have hconjL : ∀ g ∈ Γ₀, ∀ x, conjIsometry g P x ∈ L := fun g hg x => hΓL g hg _ (hPL _)
  have hconj : ∀ g (hg : g ∈ Γ₀),
      conjIsometry (w g) p = modelOp φ (conjIsometry g P) (hconjL g hg) := by
    intro g hg
    ext1 ξ
    obtain ⟨x, rfl⟩ := φ.surjective ξ
    have hgx : g.symm x ∈ L := hΓL g⁻¹ (Γ₀.inv_mem hg) x x.2
    have h1 : (w g).symm (φ x) = φ ⟨g.symm x, hgx⟩ := by
      rw [LinearIsometryEquiv.symm_apply_eq, hw g hg.2 _ (by simp)]
      congr 1
      ext
      simp
    rw [conjIsometry_apply, h1, modelOp_apply, hw g hg.2 _ (hΓL g hg _ (hPL _)), modelOp_apply]
    rfl
  let H := EuclideanSpace ℝ (Fin (finrank ℝ L))
  let 𝒰 : Set (H ≃ₗᵢ[ℝ] H) := w '' Γ₀
  have hne : 𝒰.Nonempty := ⟨_, T, hTΓ, rfl⟩
  have hmul : ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, v.trans u ∈ 𝒰 := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨g * h, Γ₀.mul_mem hg hh, ?_⟩
    ext1 ξ
    obtain ⟨x, rfl⟩ := φ.surjective ξ
    rw [hw _ (Γ₀.mul_mem hg hh).2 x (hΓL _ (Γ₀.mul_mem hg hh) x x.2),
      LinearIsometryEquiv.trans_apply, hw h hh.2 x (hΓL h hh x x.2),
      hw g hg.2 _ (hΓL g hg _ (hΓL h hh x x.2))]
    rfl
  have horbit : ∀ ξ : H, ξ ≠ 0 → p ξ = ξ →
      N ≤ finrank ℝ (Submodule.span ℝ ((fun u : H ≃ₗᵢ[ℝ] H => u ξ) '' 𝒰)) := by
    intro ξ hξ hpξ
    obtain ⟨x, rfl⟩ := φ.surjective ξ
    have hx0 : (x : E) ≠ 0 := by
      intro h
      have h1 : x = 0 := Subtype.ext h
      rw [h1, map_zero] at hξ
      exact hξ rfl
    have hPx : P x = x := by
      rw [modelOp_apply] at hpξ
      exact congrArg Subtype.val (φ.injective hpξ)
    refine (ht x ⟨x, hPx⟩ hx0).trans ?_
    let Ψ : H →ₗ[ℝ] E := L.subtype.comp (φ.symm : H →ₗ[ℝ] L)
    refine le_trans ?_ (Submodule.finrank_map_le Ψ _)
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨w g (φ x), Submodule.subset_span ⟨w g, ⟨g, htΓ g hg, rfl⟩, rfl⟩, ?_⟩
    rw [hw g (htΓ g hg).2 x (hΓL g (htΓ g hg) x x.2)]
    simp [Ψ]
  have hrank : finrank ℝ (p : H →ₗ[ℝ] H).range ≤ r := by
    have hFL : F ≤ L := by
      rintro _ ⟨x, rfl⟩
      exact hPL x
    have h1 : (p : H →ₗ[ℝ] H).range ≤ (F.comap L.subtype).map (φ : L →ₗ[ℝ] H) := by
      rintro _ ⟨ξ, rfl⟩
      obtain ⟨x, rfl⟩ := φ.surjective ξ
      exact ⟨⟨P x, hPL x⟩, ⟨x, rfl⟩, (modelOp_apply φ P hPL x).symm⟩
    exact (Submodule.finrank_mono h1).trans ((Submodule.finrank_map_le _ _).trans
      (Submodule.comapSubtypeEquivOfLe hFL).finrank_eq.le)
  obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_sum_opTrace_conj_lt 𝒰 hne hmul p hp.inner_eq hp.idem
    (fun Z hZ x => hp.commute (hZ _ ⟨T, hTΓ, rfl⟩) x) horbit s w
    (fun i hi => ⟨i, hsΓ i hi, rfl⟩) (κ := κ) (lt_of_le_of_lt (by gcongr) hN)
  have key : ∀ h₁ ∈ Γ₀, ∀ h₂ ∈ Γ₀,
      opTrace H ((conjIsometry (w h₁) p).comp (conjIsometry (w h₂) p)) < κ →
      ‖(conjIsometry h₁ P).comp (conjIsometry h₂ P)‖ ≤ η := by
    intro h₁ hh₁ h₂ hh₂ hlt₁
    let P₁ := conjIsometry h₁ P
    let P₂ := conjIsometry h₂ P
    let M : Submodule ℝ E := (P₁ : E →ₗ[ℝ] E).range ⊔ (P₂ : E →ₗ[ℝ] E).range
    have hM₁ : ∀ x, P₁ x ∈ M := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
    have hM₂ : ∀ x, P₂ x ∈ M := fun x => Submodule.mem_sup_right ⟨x, rfl⟩
    have hML : M ≤ L := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact hconjL h₁ hh₁ x
      · rintro _ ⟨x, rfl⟩
        exact hconjL h₂ hh₂ x
    have : FiniteDimensional ℝ M := Submodule.finiteDimensional_of_le hML
    have : FiniteDimensional ℝ (P₁ : E →ₗ[ℝ] E).range :=
      Submodule.finiteDimensional_of_le (le_sup_left : _ ≤ M)
    have : FiniteDimensional ℝ (P₂ : E →ₗ[ℝ] E).range :=
      Submodule.finiteDimensional_of_le (le_sup_right : _ ≤ M)
    have hMr : finrank ℝ M ≤ r + r := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      rw [finrank_range_conjIsometry, finrank_range_conjIsometry]
    have hM : ∀ x, (P₁.comp P₂) x ∈ M := fun x => hM₁ _
    rw [hconj h₁ hh₁, hconj h₂ hh₂, modelOp_comp φ P₁ P₂ _ _ fun x => hML (hM x),
      opTrace_modelOp, traceOn_eq_of_le hML _ hM] at hlt₁
    have h3 := (norm_sq_le_traceOn_mul (hP.conj h₁) (hP.conj h₂) M hM₁ hM₂ hM).2
    refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun x => ?_
    have h4 : c * ‖P₁ (P₂ x)‖ ^ 2 ≤ c * (η * ‖x‖) ^ 2 := by
      calc c * ‖P₁ (P₂ x)‖ ^ 2 ≤ auerbachConst (finrank ℝ M) * ‖P₁ (P₂ x)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (auerbachConst_anti hMr) (sq_nonneg _)
        _ ≤ κ * ‖P₂ x‖ ^ 2 :=
            (h3 x).trans (mul_le_mul_of_nonneg_right hlt₁.le (sq_nonneg _))
        _ ≤ κ * (2 * ‖x‖) ^ 2 := by
            gcongr
            exact (hP.conj h₂).norm_apply_le x
        _ = c * (η * ‖x‖) ^ 2 := by simp only [κ]; ring
    have h5 := le_of_mul_le_mul_left h4 hc
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h5
  refine ⟨g, hg.1, fun h hh => ?_⟩
  have hnn : ∀ i ∈ s, 0 ≤ opTrace H ((conjIsometry (w i) p).comp (conjIsometry (w g) p)) :=
    fun i _ => (norm_sq_le_opTrace_mul (hp.conj (w i)).inner_eq (hp.conj (w i)).idem
      (hp.conj (w g)).inner_eq (hp.conj (w g)).idem).1
  have hlt' := lt_of_le_of_lt (Finset.single_le_sum hnn hh) hlt
  refine ⟨key h (hsΓ h hh) g hg hlt', key g hg h (hsΓ h hh) ?_⟩
  rwa [opTrace_comp_comm]

end TruthMines.Results.HereditarilyIndecomposableIsometries

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.IndexMap

import Mathlib.Topology.Order.Compact

/-!
# Cone `CA`, suspension `SA`, and the suspension isomorphism `K₁(A) ≃+ K₀(SA)`

Reusing Mathlib's `ZeroAtInftyContinuousMap` (`NonUnitalCStarAlgebra C₀(α, A)`) and
`ContinuousMap` (`CStarAlgebra C(α, A)`), this module defines:

* `Cone A := C₀(Set.Ioc (0 : ℝ) 1, A)` and `Suspension A := C₀(Set.Ioo (0 : ℝ) 1, A)`,
  together with their functorial maps `Cone.map` and `Suspension.map`.
* The short exact sequence `0 → Suspension A →[toCone] Cone A →[evalOne] A → 0`.
* Contractibility of `Cone A` (`Cone.homotopic_id_zero`), yielding
  `Subsingleton (K0 (Cone A))` and `Subsingleton (K1 (Cone A))`.
* `Suspension.k1EquivK0 : K1 A ≃+ K0 (Suspension A)` (Rørdam Theorem 10.1.3) and its naturality
  `Suspension.k1EquivK0_naturality`, deduced directly from the six-term left exact sequence in
  `IndexMap.lean`.
* The homeomorphism `iooHomeomorphCircleCompl : Set.Ioo (0 : ℝ) 1 ≃ₜ ({(1 : Circle)}ᶜ : Set Circle)`,
  the circle model `Suspension.circleEquiv`, and for unital C*-algebras the natural isomorphism
  `Suspension.k1EquivKerEvalOne : K1 (Suspension A) ≃+ (K1Unital.map (Suspension.circleEvalOne A) _).ker`.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 10 (Section 10.1, incl. Theorem 10.1.3).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. IV (§9).
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 8.
-/

@[expose] public section

open scoped CStarAlgebra

open Filter Topology ZeroAtInfty

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

/-- The cone `CA = C₀((0, 1], A)` of a C*-algebra `A`. -/
abbrev Cone (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  C₀(Set.Ioc (0 : ℝ) 1, A)

/-- The suspension `SA = C₀((0, 1), A)` of a C*-algebra `A`. -/
abbrev Suspension (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  C₀(Set.Ioo (0 : ℝ) 1, A)

/-- Pointwise postcomposition functor on `C₀(α, ·)` for a non-unital `⋆`-homomorphism between
C*-algebras. -/
noncomputable def zeroAtInftyMap {α A B : Type*} [TopologicalSpace α]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    C₀(α, A) →⋆ₙₐ[ℂ] C₀(α, B) where
  toFun f :=
    { toFun := fun x => φ (f x)
      continuous_toFun := (map_continuous φ).comp f.continuous
      zero_at_infty' := by
        have h := ((map_continuous φ).tendsto 0).comp (zero_at_infty f)
        rw [_root_.map_zero] at h
        exact h }
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp
  map_mul' f g := by ext x; simp
  map_star' f := by ext x; exact map_star φ (f x)
  map_smul' c f := by ext x; simp

@[simp]
lemma zeroAtInftyMap_apply {α A B : Type*} [TopologicalSpace α]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)
    (f : C₀(α, A)) (x : α) :
    zeroAtInftyMap φ f x = φ (f x) := rfl

lemma zeroAtInftyMap_id {α A : Type*} [TopologicalSpace α] [NonUnitalCStarAlgebra A] :
    zeroAtInftyMap (α := α) (NonUnitalStarAlgHom.id ℂ A) = NonUnitalStarAlgHom.id ℂ C₀(α, A) := by
  ext f x; rfl

lemma zeroAtInftyMap_comp {α A B C : Type*} [TopologicalSpace α]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    zeroAtInftyMap (α := α) (ψ.comp φ) = (zeroAtInftyMap ψ).comp (zeroAtInftyMap φ) := by
  ext f x; rfl

lemma zeroAtInftyMap_injective {α A B : Type*} [TopologicalSpace α]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {φ : A →⋆ₙₐ[ℂ] B} (hφ : Function.Injective φ) :
    Function.Injective (zeroAtInftyMap (α := α) φ) := by
  intro f g h
  ext x
  exact hφ (congrFun (congrArg DFunLike.coe h) x)

namespace Cone

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- Functorial map `Cone(φ) : CA →⋆ₙₐ[ℂ] CB`. -/
noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : Cone A →⋆ₙₐ[ℂ] Cone B :=
  zeroAtInftyMap φ

@[simp]
lemma map_apply (φ : A →⋆ₙₐ[ℂ] B) (f : Cone A) (t : Set.Ioc (0 : ℝ) 1) :
    map φ f t = φ (f t) := rfl

/-- Evaluation at `1 ∈ (0, 1]`. -/
noncomputable def evalOne (A : Type*) [NonUnitalCStarAlgebra A] : Cone A →⋆ₙₐ[ℂ] A where
  toFun f := f ⟨1, by norm_num, le_rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evalOne_apply (f : Cone A) : evalOne A f = f ⟨1, by norm_num, le_rfl⟩ := rfl

/-- A function on `Set.Ioc 0 1` vanishing at `cocompact` tends to `0` as `t → 0⁺`. -/
private lemma tendsto_zero_of_zero_at_infty (f : Cone A) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : Set.Ioc (0 : ℝ) 1, t.1 < δ → ‖f t‖ < ε := by
  intro ε hε
  obtain ⟨K, hK, hKb⟩ := mem_cocompact.mp
    (Metric.tendsto_nhds.mp (zero_at_infty f) ε hε)
  by_cases hne : K.Nonempty
  · have hcomp : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn (hne.image Subtype.val) continuousOn_id
    obtain ⟨s₀, -, hs₀⟩ := ht₀
    refine ⟨s₀.1, s₀.2.1, fun t ht => ?_⟩
    have htK : t ∉ K := fun hmem => by
      have := hmin ⟨t, hmem, rfl⟩
      rw [← hs₀] at this
      exact not_lt_of_ge this ht
    simpa [dist_zero_right] using hKb htK
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun t _ => ?_⟩
    have htK : t ∉ K := by simp [hne]
    simpa [dist_zero_right] using hKb htK

/-- Evaluation at `1` is surjective (using `t ↦ t • a`). -/
lemma evalOne_surjective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Surjective (evalOne A) := by
  intro a
  refine ⟨{
    toFun := fun t => (t.1 : ℝ) • a
    continuous_toFun := continuous_subtype_val.smul continuous_const
    zero_at_infty' := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ := ε / (‖a‖ + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      let K : Set (Set.Ioc (0 : ℝ) 1) := {t | min δ 1 ≤ t.1}
      have hK_comp : IsCompact K := by
        have h1 : IsCompact (Set.Icc (min δ 1) 1) := isCompact_Icc
        have hsub : Set.Icc (min δ 1) 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx =>
          ⟨lt_of_lt_of_le (lt_min hδ one_pos) hx.1, hx.2⟩
        have heq : K = Subtype.val ⁻¹' Set.Icc (min δ 1) 1 := by
          ext t; simp [K, t.2.2]
        rw [heq]
        exact (Topology.IsEmbedding.subtypeVal).isCompact_iff.mpr (by
          rw [Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub)]
          exact h1)
      refine mem_cocompact.mpr ⟨K, hK_comp, fun t ht => ?_⟩
      have hlt : t.1 < δ := by
        simp only [K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ht
        by_cases hδ1 : δ ≤ 1
        · rwa [min_eq_left hδ1] at ht
        · push Not at hδ1; exact lt_of_le_of_lt t.2.2 hδ1
      change dist (t.1 • a) 0 < ε
      simp only [dist_zero_right, norm_smul, Real.norm_of_nonneg t.2.1.le]
      calc t.1 * ‖a‖ ≤ δ * ‖a‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg a)
        _ < δ * (‖a‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
        _ = ε := div_mul_cancel₀ ε (by positivity)
  }, ?_⟩
  change (1 : ℝ) • a = a; exact one_smul ℝ a

/-- Extension of `f : Cone A` to the closed interval `[0, 1]` with value `0` at `0`. -/
noncomputable def toIcc (f : Cone A) : C(Set.Icc (0 : ℝ) 1, A) where
  toFun t := if h : 0 < t.1 then f ⟨t.1, h, t.2.2⟩ else 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h : 0 < t.1
    · have hopen : IsOpen {s : Set.Icc (0 : ℝ) 1 | 0 < s.1} :=
        isOpen_lt continuous_const continuous_subtype_val
      have hcont_sub : Continuous (fun s : {s : Set.Icc (0 : ℝ) 1 | 0 < s.1} =>
          f ⟨s.1.1, s.2, s.1.2.2⟩) :=
        f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      have hmem : t ∈ {s : Set.Icc (0 : ℝ) 1 | 0 < s.1} := h
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hca := hcont_sub.continuousAt (x := ⟨t, hmem⟩)
      rw [ContinuousAt, Metric.tendsto_nhds] at hca
      have hnhd := hca ε hε
      have hmem_nhd : ∀ᶠ s : Set.Icc (0 : ℝ) 1 in 𝓝 t,
          ∃ hs : 0 < s.1, dist (f ⟨s.1, hs, s.2.2⟩) (f ⟨t.1, h, t.2.2⟩) < ε := by
        have hopen_mem := hopen.mem_nhds hmem
        have hpre : Tendsto (fun s : {s : Set.Icc (0 : ℝ) 1 | 0 < s.1} => s.1)
            (𝓝 ⟨t, hmem⟩) (𝓝 t) := continuous_subtype_val.continuousAt
        rw [Metric.nhds_basis_ball.eventually_iff] at hnhd ⊢
        obtain ⟨δ, hδ, hball⟩ := hnhd
        refine ⟨min δ t.1, lt_min hδ h, fun s hs => ?_⟩
        have hs0 : 0 < s.1 := by
          have hd : |s.1 - t.1| < t.1 :=
            lt_of_lt_of_le (by simpa [Subtype.dist_eq, Real.dist_eq] using hs) (min_le_right _ _)
          linarith [(abs_lt.mp hd).1]
        refine ⟨hs0, hball (show dist (⟨s, hs0⟩ : {x : Set.Icc (0 : ℝ) 1 // 0 < x.1}) ⟨t, hmem⟩ < δ from
          lt_of_lt_of_le hs (min_le_left _ _))⟩
      filter_upwards [hmem_nhd] with s ⟨hs, hdist⟩
      simp [h, hs, hdist]
    · have ht0 : t.1 = 0 := le_antisymm (not_lt.mp h) t.2.1
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := tendsto_zero_of_zero_at_infty f ε hε
      rw [Metric.nhds_basis_ball.eventually_iff]
      refine ⟨δ, hδ, fun s hs => ?_⟩
      simp only [h, ↓reduceDIte, dist_zero_right]
      by_cases hs0 : 0 < s.1
      · simp only [hs0, ↓reduceDIte]
        have hlt : s.1 < δ := by
          have hd : |s.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hs
          rw [ht0, sub_zero, abs_of_pos hs0] at hd
          exact hd
        exact hbound ⟨s.1, hs0, s.2.2⟩ hlt
      · simp [hs0, hε]

/-- Straight-line contraction homotopy `H_t(f)(s) = f(t * s)` on `Cone A`. -/
private noncomputable def contractHom (A : Type*) [NonUnitalCStarAlgebra A]
    (t : unitInterval) : Cone A →⋆ₙₐ[ℂ] Cone A where
  toFun f :=
    { toFun := fun s => toIcc f ⟨t.1 * s.1,
        mul_nonneg t.2.1 s.2.1.le, by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩
      continuous_toFun :=
        (toIcc f).continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      zero_at_infty' := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        by_cases ht0 : t.1 = 0
        · refine Eventually.of_forall fun s => ?_
          simp [toIcc, ht0, hε]
        · have htp : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          obtain ⟨δ, hδ, hbound⟩ := tendsto_zero_of_zero_at_infty f ε hε
          let K : Set (Set.Ioc (0 : ℝ) 1) := {s | min (δ / t.1) 1 ≤ s.1}
          have hK_comp : IsCompact K := by
            have hsub : Set.Icc (min (δ / t.1) 1) 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx =>
              ⟨lt_of_lt_of_le (lt_min (div_pos hδ htp) one_pos) hx.1, hx.2⟩
            have heq : K = Subtype.val ⁻¹' Set.Icc (min (δ / t.1) 1) 1 := by
              ext s; simp [K, s.2.2]
            rw [heq]
            exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
              rw [Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub)]
              exact isCompact_Icc)
          refine mem_cocompact.mpr ⟨K, hK_comp, fun s hs => ?_⟩
          have hlt : t.1 * s.1 < δ := by
            simp only [K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hs
            have : s.1 < δ / t.1 := by
              by_cases h1 : δ / t.1 ≤ 1
              · rwa [min_eq_left h1] at hs
              · push Not at h1; exact lt_of_le_of_lt s.2.2 h1
            rwa [lt_div_iff₀' htp] at this
          have hpos : 0 < t.1 * s.1 := mul_pos htp s.2.1
          have hle1 : t.1 * s.1 ≤ 1 := by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]
          change dist (toIcc f ⟨t.1 * s.1, mul_nonneg t.2.1 s.2.1.le, hle1⟩) 0 < ε
          rw [dist_zero_right]
          change ‖if h : 0 < t.1 * s.1 then f ⟨t.1 * s.1, h, hle1⟩ else 0‖ < ε
          rw [dite_eq_left hpos]
          exact hbound ⟨t.1 * s.1, hpos, hle1⟩ hlt }
  map_zero' := by ext s; simp [toIcc]
  map_add' f g := by
    ext s; change (if h : 0 < t.1 * s.1 then (f + g) _ else 0) =
      (if h : 0 < t.1 * s.1 then f _ else 0) + (if h : 0 < t.1 * s.1 then g _ else 0)
    by_cases h : 0 < t.1 * s.1 <;> simp [h]
  map_mul' f g := by
    ext s; change (if h : 0 < t.1 * s.1 then (f * g) _ else 0) =
      (if h : 0 < t.1 * s.1 then f _ else 0) * (if h : 0 < t.1 * s.1 then g _ else 0)
    by_cases h : 0 < t.1 * s.1 <;> simp [h]
  map_star' f := by
    ext s; change (if h : 0 < t.1 * s.1 then (star f) _ else 0) =
      star (if h : 0 < t.1 * s.1 then f _ else 0)
    by_cases h : 0 < t.1 * s.1 <;> simp [h]
  map_smul' c f := by
    ext s; change (if h : 0 < t.1 * s.1 then (c • f) _ else 0) =
      c • (if h : 0 < t.1 * s.1 then f _ else 0)
    by_cases h : 0 < t.1 * s.1 <;> simp [h]

/-- The cone `CA` is homotopy equivalent to `0` (`id ∼_h 0`). -/
theorem homotopic_id_zero (A : Type*) [NonUnitalCStarAlgebra A] :
    K0.NonUnitalStarAlgHomHomotopic (NonUnitalStarAlgHom.id ℂ (Cone A)) 0 :=
  ⟨fun t => contractHom A (unitInterval.symm t),
    by
      ext f s
      simp only [unitInterval.symm_zero]
      change (if h : 0 < (1 : ℝ) * s.1 then f ⟨(1 : ℝ) * s.1, h, by rw [one_mul]; exact s.2.2⟩ else 0) = f s
      simp only [one_mul, dite_eq_left s.2.1],
    by ext f s; simp [contractHom, toIcc],
    fun f => (by
    rw [Metric.continuous_iff]
    intro t ε hε
    have huc := isCompact_univ.uniformContinuousOn_of_continuous (toIcc f).continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t' ht' => ?_⟩
    have hle : ‖contractHom A t' f - contractHom A t f‖ ≤ ε / 2 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (half_pos hε).le]
      intro s
      have hd : dist (⟨t'.1 * s.1, mul_nonneg t'.2.1 s.2.1.le,
            by nlinarith [t'.2.1, t'.2.2, s.2.1, s.2.2]⟩ : Set.Icc (0 : ℝ) 1)
          ⟨t.1 * s.1, mul_nonneg t.2.1 s.2.1.le,
            by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩ < δ := by
        change |t'.1 * s.1 - t.1 * s.1| < δ
        rw [← sub_mul, abs_mul, abs_of_pos s.2.1]
        calc |t'.1 - t.1| * s.1 ≤ |t'.1 - t.1| * 1 :=
              mul_le_mul_of_nonneg_left s.2.2 (abs_nonneg _)
          _ = dist t' t := by simp [Subtype.dist_eq, Real.dist_eq]
          _ < δ := ht'
      have := hdist _ (Set.mem_univ _) _ (Set.mem_univ _) hd
      rw [dist_eq_norm] at this
      exact this.le
    rw [dist_eq_norm]
    linarith : Continuous (fun t : unitInterval => contractHom A t f)).comp unitInterval.continuous_symm⟩

/-- Contractibility: `K₀(CA) = 0`. -/
instance subsingleton_K0 (A : Type*) [NonUnitalCStarAlgebra A] :
    Subsingleton (K0 (Cone A)) := by
  refine subsingleton_iff.mpr fun x y => ?_
  have h0 : K0.map (NonUnitalStarAlgHom.id ℂ (Cone A)) = K0.map (0 : Cone A →⋆ₙₐ[ℂ] Cone A) :=
    K0.map_eq_of_homotopic (homotopic_id_zero A)
  rw [K0.map_id, K0.map_zero] at h0
  have hx : x = 0 := congrFun (congrArg DFunLike.coe h0) x
  have hy : y = 0 := congrFun (congrArg DFunLike.coe h0) y
  rw [hx, hy]

/-- Contractibility: `K₁(CA) = 0`. -/
instance subsingleton_K1 (A : Type*) [NonUnitalCStarAlgebra A] :
    Subsingleton (K1 (Cone A)) := by
  refine subsingleton_iff.mpr fun x y => ?_
  have h0 : K1.map (NonUnitalStarAlgHom.id ℂ (Cone A)) = K1.map (0 : Cone A →⋆ₙₐ[ℂ] Cone A) :=
    K1.map_eq_of_homotopic (homotopic_id_zero A)
  rw [K1.map_id, K1.map_zero] at h0
  have hx : x = 0 := congrFun (congrArg DFunLike.coe h0) x
  have hy : y = 0 := congrFun (congrArg DFunLike.coe h0) y
  rw [hx, hy]

end Cone

namespace Suspension

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- Functorial map `Suspension(φ) : SA →⋆ₙₐ[ℂ] SB`. -/
noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : Suspension A →⋆ₙₐ[ℂ] Suspension B :=
  zeroAtInftyMap φ

@[simp]
lemma map_apply (φ : A →⋆ₙₐ[ℂ] B) (f : Suspension A) (t : Set.Ioo (0 : ℝ) 1) :
    map φ f t = φ (f t) := rfl

lemma map_id : map (NonUnitalStarAlgHom.id ℂ A) = NonUnitalStarAlgHom.id ℂ (Suspension A) :=
  zeroAtInftyMap_id

lemma map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  zeroAtInftyMap_comp ψ φ

lemma map_injective {φ : A →⋆ₙₐ[ℂ] B} (hφ : Function.Injective φ) :
    Function.Injective (map φ) :=
  zeroAtInftyMap_injective hφ

/-- A function `f : Suspension A` tends to `0` near both `0` and `1`. -/
lemma tendsto_endpoints (f : Suspension A) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : Set.Ioo (0 : ℝ) 1, (t.1 < δ ∨ 1 - δ < t.1) → ‖f t‖ < ε := by
  intro ε hε
  obtain ⟨K, hK, hKb⟩ := mem_cocompact.mp
    (Metric.tendsto_nhds.mp (zero_at_infty f) ε hε)
  by_cases hne : K.Nonempty
  · have hcomp : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    obtain ⟨a, ⟨sa, -, hsa⟩, hmin⟩ := hcomp.exists_isMinOn (hne.image Subtype.val) continuousOn_id
    obtain ⟨b, ⟨sb, -, hsb⟩, hmax⟩ := hcomp.exists_isMaxOn (hne.image Subtype.val) continuousOn_id
    refine ⟨min sa.1 (1 - sb.1), lt_min sa.2.1 (sub_pos.mpr sb.2.2), fun t ht => ?_⟩
    have htK : t ∉ K := fun hmem => by
      rcases ht with hlt | hgt
      · have h1 := hmin ⟨t, hmem, rfl⟩
        rw [← hsa] at h1
        exact not_lt_of_ge h1 (lt_of_lt_of_le hlt (min_le_left _ _))
      · have h1 : t.1 ≤ sb.1 := by simpa [hsb] using hmax ⟨t, hmem, rfl⟩
        exact not_lt_of_ge h1 (by linarith [min_le_right sa.1 (1 - sb.1)])
    simpa [dist_zero_right] using hKb htK
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 2, by norm_num, fun t _ => ?_⟩
    have htK : t ∉ K := by simp [hne]
    simpa [dist_zero_right] using hKb htK

/-- Inclusion `SA →⋆ₙₐ[ℂ] CA` extending by `0` at `1`. -/
noncomputable def toCone (A : Type*) [NonUnitalCStarAlgebra A] :
    Suspension A →⋆ₙₐ[ℂ] Cone A where
  toFun f :=
    { toFun := fun t => if h : t.1 < 1 then f ⟨t.1, t.2.1, h⟩ else 0
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro t
        by_cases h : t.1 < 1
        · rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          have hca : ContinuousAt (fun s : Set.Ioo (0 : ℝ) 1 => f s) ⟨t.1, t.2.1, h⟩ :=
            f.continuous.continuousAt
          rw [ContinuousAt, Metric.tendsto_nhds] at hca
          obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hca ε hε)
          refine Metric.nhds_basis_ball.eventually_iff.mpr
            ⟨min δ (1 - t.1), lt_min hδ (sub_pos.mpr h), fun s hs => ?_⟩
          have hs1 : s.1 < 1 := by
            have hd : |s.1 - t.1| < 1 - t.1 :=
              lt_of_lt_of_le (by simpa [Subtype.dist_eq, Real.dist_eq] using hs)
                (min_le_right _ _)
            linarith [(abs_lt.mp hd).2]
          simp only [h, hs1, ↓reduceDIte]
          exact hball (show dist (⟨s.1, s.2.1, hs1⟩ : Set.Ioo (0 : ℝ) 1) ⟨t.1, t.2.1, h⟩ < δ from
            lt_of_lt_of_le hs (min_le_left _ _))
        · have ht1 : t.1 = 1 := le_antisymm t.2.2 (not_lt.mp h)
          rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨δ, hδ, hbound⟩ := tendsto_endpoints f ε hε
          refine Metric.nhds_basis_ball.eventually_iff.mpr ⟨δ, hδ, fun s hs => ?_⟩
          simp only [h, ↓reduceDIte, dist_zero_right]
          by_cases hs1 : s.1 < 1
          · simp only [hs1, ↓reduceDIte]
            have hd : |s.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hs
            rw [ht1] at hd
            exact hbound ⟨s.1, s.2.1, hs1⟩ (Or.inr (by linarith [(abs_lt.mp hd).1]))
          · simp [hs1, hε]
      zero_at_infty' := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hbound⟩ := tendsto_endpoints f ε hε
        let K : Set (Set.Ioc (0 : ℝ) 1) := {s | min δ 1 ≤ s.1}
        have hK_comp : IsCompact K := by
          have hsub : Set.Icc (min δ 1) 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx =>
            ⟨lt_of_lt_of_le (lt_min hδ one_pos) hx.1, hx.2⟩
          have heq : K = Subtype.val ⁻¹' Set.Icc (min δ 1) 1 := by
            ext s; simp [K, s.2.2]
          rw [heq]
          exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
            rw [Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub)]
            exact isCompact_Icc)
        refine mem_cocompact.mpr ⟨K, hK_comp, fun s hs => ?_⟩
        have hlt : s.1 < δ := by
          simp only [K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hs
          by_cases hδ1 : δ ≤ 1
          · rwa [min_eq_left hδ1] at hs
          · push Not at hδ1; exact lt_of_le_of_lt s.2.2 hδ1
        change dist (if h : s.1 < 1 then f ⟨s.1, s.2.1, h⟩ else 0) 0 < ε
        rw [dist_zero_right]
        by_cases hs1 : s.1 < 1
        · simp only [hs1, ↓reduceDIte]
          exact hbound ⟨s.1, s.2.1, hs1⟩ (Or.inl hlt)
        · simp [hs1, hε] }
  map_zero' := by ext s; simp
  map_add' f g := by ext s; by_cases h : s.1 < 1 <;> simp [h]
  map_mul' f g := by ext s; by_cases h : s.1 < 1 <;> simp [h]
  map_star' f := by ext s; by_cases h : s.1 < 1 <;> simp [h]
  map_smul' c f := by ext s; by_cases h : s.1 < 1 <;> simp [h]

@[simp]
lemma toCone_apply_lt (f : Suspension A) (t : Set.Ioc (0 : ℝ) 1) (ht : t.1 < 1) :
    toCone A f t = f ⟨t.1, t.2.1, ht⟩ := dite_eq_left ht

@[simp]
lemma toCone_apply_one (f : Suspension A) :
    toCone A f ⟨1, by norm_num, le_rfl⟩ = 0 := by
  simp [toCone]

lemma toCone_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (toCone A) := by
  intro f g h
  ext t
  have := congrFun (congrArg DFunLike.coe h) ⟨t.1, t.2.1, t.2.2.le⟩
  simpa [toCone, t.2.2] using this

/-- Exactness of `0 → SA →[toCone] CA →[evalOne] A → 0`. -/
lemma exact_toCone_evalOne (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Exact (toCone A) (Cone.evalOne A) := by
  intro g
  constructor
  · intro hg
    refine ⟨{
      toFun := fun t => g ⟨t.1, t.2.1, t.2.2.le⟩
      continuous_toFun := g.continuous.comp (continuous_subtype_val.subtype_mk _)
      zero_at_infty' := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ₀, hδ₀, hb₀⟩ := Cone.tendsto_zero_of_zero_at_infty g ε hε
        have hcg : ContinuousAt (fun s : Set.Ioc (0 : ℝ) 1 => g s) ⟨1, by norm_num, le_rfl⟩ :=
          g.continuous.continuousAt
        rw [ContinuousAt, Metric.tendsto_nhds] at hcg
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hcg ε hε)
        let δ := min (min δ₀ δ₁) (1 / 3)
        have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by norm_num)
        have hδ_le : δ ≤ 1 - δ := by
          have : δ ≤ 1 / 3 := min_le_right _ _
          linarith
        let K : Set (Set.Ioo (0 : ℝ) 1) := {t | t.1 ∈ Set.Icc δ (1 - δ)}
        have hK_comp : IsCompact K := by
          have hsub : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
            ⟨lt_of_lt_of_le hδ hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
          have heq : K = Subtype.val ⁻¹' Set.Icc δ (1 - δ) := rfl
          rw [heq]
          exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
            rw [Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub)]
            exact isCompact_Icc)
        refine mem_cocompact.mpr ⟨K, hK_comp, fun t ht => ?_⟩
        simp only [K, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at ht
        change dist (g ⟨t.1, t.2.1, t.2.2.le⟩) 0 < ε
        rw [dist_zero_right]
        rcases ht with hlt | hgt
        · exact hb₀ ⟨t.1, t.2.1, t.2.2.le⟩
            (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _)))
        · have hdist : dist (⟨t.1, t.2.1, t.2.2.le⟩ : Set.Ioc (0 : ℝ) 1)
              ⟨1, by norm_num, le_rfl⟩ < δ₁ := by
            change |t.1 - 1| < δ₁
            rw [abs_of_neg (sub_neg.mpr t.2.2)]
            have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
            linarith
          have := hb₁ hdist
          rwa [show g ⟨1, by norm_num, le_rfl⟩ = 0 from hg, dist_zero_right] at this
    }, ?_⟩
    ext t
    by_cases h : t.1 < 1
    · rw [toCone_apply_lt _ _ h]; rfl
    · have ht1 : t = ⟨1, by norm_num, le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 (not_lt.mp h))
      rw [ht1, toCone_apply_one, show g ⟨1, by norm_num, le_rfl⟩ = 0 from hg]
  · rintro ⟨f, rfl⟩
    exact toCone_apply_one f

/-- **The suspension isomorphism** `θ_A : K₁(A) ≃+ K₀(SA)` (Rørdam Theorem 10.1.3),
defined as the index map of the cone exact sequence `0 → SA → CA → A → 0`. -/
noncomputable def k1EquivK0 (A : Type*) [NonUnitalCStarAlgebra A] :
    K1 A ≃+ K0 (Suspension A) :=
  AddEquiv.ofBijective
    (K1.indexMap (toCone_injective A) (Cone.evalOne_surjective A) (exact_toCone_evalOne A))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (K1.exact_map_indexMap (toCone_injective A)
        (Cone.evalOne_surjective A) (exact_toCone_evalOne A) x).mp hx
      have hy : y = 0 := Subsingleton.elim y 0
      rw [hy, _root_.map_zero],
    fun y => by
      have hy0 : K0.map (toCone A) y = 0 := Subsingleton.elim _ _
      exact (K1.exact_indexMap_map (toCone_injective A)
        (Cone.evalOne_surjective A) (exact_toCone_evalOne A) y).mp hy0⟩

/-- Naturality of the suspension isomorphism `θ_A : K₁(A) ≃+ K₀(SA)`. -/
theorem k1EquivK0_naturality (φ : A →⋆ₙₐ[ℂ] B) :
    (K0.map (map φ)).comp (k1EquivK0 A).toAddMonoidHom =
      (k1EquivK0 B).toAddMonoidHom.comp (K1.map φ) :=
  K1.indexMap_naturality
    (toCone_injective A) (Cone.evalOne_surjective A) (exact_toCone_evalOne A)
    (toCone_injective B) (Cone.evalOne_surjective B) (exact_toCone_evalOne B)
    (map φ) (Cone.map φ) φ
    (by ext f t; by_cases h : t.1 < 1
        · change Cone.map φ (toCone A f) t = toCone B (map φ f) t
          rw [Cone.map_apply, toCone_apply_lt _ _ h, toCone_apply_lt _ _ h, map_apply]
        · have ht1 : t = ⟨1, by norm_num, le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 (not_lt.mp h))
          rw [ht1]; change Cone.map φ (toCone A f) _ = toCone B (map φ f) _
          rw [Cone.map_apply, toCone_apply_one, toCone_apply_one, _root_.map_zero])
    (by ext f; rfl)

/-- Homeomorphism `(0, 1) ≃ₜ Circle \ {1}` given by `t ↦ exp(2πit)`. -/
noncomputable def iooHomeomorphCircleCompl :
    Set.Ioo (0 : ℝ) 1 ≃ₜ ({(1 : Circle)}ᶜ : Set Circle) := by
  let f : Set.Icc (0 : ℝ) 1 → Circle := fun t => Circle.exp (2 * Real.pi * t.1)
  have hf_cont : Continuous f :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hf_closed : IsClosedMap f := hf_cont.isClosedMap
  have hmem_compl : ∀ t : Set.Icc (0 : ℝ) 1, f t = 1 ↔ t.1 = 0 ∨ t.1 = 1 := by
    intro t
    constructor
    · intro h
      have hce : Complex.exp ((2 * Real.pi * t.1 : ℝ) * Complex.I) = 1 :=
        congrArg Subtype.val h
      rw [Complex.exp_eq_one_iff] at hce
      obtain ⟨k, hk⟩ := hce
      have hreal : t.1 = k := by
        have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)) Complex.I_ne_zero
        have : (t.1 : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          push_cast at hk
          linear_combination hk
        exact_mod_cast this
      have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hreal ▸ t.2.1 : (0 : ℝ) ≤ k)
      have hk1 : k ≤ 1 := by exact_mod_cast (hreal ▸ t.2.2 : (k : ℝ) ≤ 1)
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> [left; right] <;> simpa using hreal
    · rintro (h0 | h1)
      · simp [f, h0, Circle.exp_zero]
      · simp only [f, h1, mul_one]
        apply Subtype.ext
        change Complex.exp (↑(2 * Real.pi) * Complex.I) = 1
        simp [Complex.exp_two_pi_mul_I]
  have hbij : Function.Bijective (fun t : Set.Ioo (0 : ℝ) 1 =>
      (⟨Circle.exp (2 * Real.pi * t.1), by
        have := (hmem_compl ⟨t.1, t.2.1.le, t.2.2.le⟩).not.mpr
          (by rintro (h | h) <;> linarith [t.2.1, t.2.2])
        simpa [Set.mem_compl_iff, Set.mem_singleton_iff, f] using this⟩ :
        ({(1 : Circle)}ᶜ : Set Circle))) := by
    constructor
    · intro t₁ t₂ heq
      have hce : Complex.exp ((2 * Real.pi * t₁.1 : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * t₂.1 : ℝ) * Complex.I) :=
        congrArg (fun z : ({(1 : Circle)}ᶜ : Set Circle) => (z.1 : ℂ)) heq
      rw [Complex.exp_eq_exp_iff_exists_int] at hce
      obtain ⟨k, hk⟩ := hce
      have hreal : t₁.1 = t₂.1 + k := by
        have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)) Complex.I_ne_zero
        have : (t₁.1 : ℂ) = (t₂.1 : ℂ) + (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          push_cast at hk
          linear_combination hk
        exact_mod_cast this
      have hk_zero : k = 0 := by
        have h1 : (-1 : ℝ) < k := by linarith [t₁.2.1, t₂.2.2]
        have h2 : (k : ℝ) < 1 := by linarith [t₁.2.2, t₂.2.1]
        have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      exact Subtype.ext (by simp [hreal, hk_zero])
    · rintro ⟨z, hz⟩
      have hne1 : (z : ℂ) ≠ 1 := fun h => hz (Subtype.ext h)
      have hnorm : ‖(z : ℂ)‖ = 1 := by simp
      let θ := Complex.arg (z : ℂ)
      have hθ_ne : θ ≠ 0 := by
        intro h0
        apply hne1
        rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ), hnorm,
          show (z : ℂ).arg = 0 from h0]
        simp
      have hθ_mem := Complex.arg_mem_Ioc (z : ℂ)
      let t : ℝ := if 0 < θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
        by_cases hpos : 0 < θ
        · simp only [t, hpos, ↓reduceIte]
          exact ⟨div_pos hpos (by positivity),
            (div_lt_one (by positivity)).mpr (by linarith [hθ_mem.2, Real.pi_pos])⟩
        · simp only [t, hpos, ↓reduceIte]
          have hneg : θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hθ_ne
          exact ⟨div_pos (by linarith [hθ_mem.1, Real.pi_pos]) (by positivity),
            (div_lt_one (by positivity)).mpr (by linarith)⟩
      refine ⟨⟨t, ht_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
      change Complex.exp (↑(2 * Real.pi * t) * Complex.I) = (z : ℂ)
      by_cases hpos : 0 < θ
      · simp only [t, hpos, ↓reduceIte, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
        simpa [hnorm, θ] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      · simp only [t, hpos, ↓reduceIte, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
        have hadd : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
        rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        simpa [hnorm, θ] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  let e : Set.Ioo (0 : ℝ) 1 ≃ ({(1 : Circle)}ᶜ : Set Circle) := Equiv.ofBijective _ hbij
  have he_cont : Continuous e :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have he_closed : IsClosedMap e := by
    intro F hF
    rw [isClosed_induced_iff] at hF ⊢
    obtain ⟨F', hF'_closed, rfl⟩ := hF
    let G : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' F'
    have hG_closed : IsClosed G := hF'_closed.preimage continuous_subtype_val
    refine ⟨f '' G, hf_closed G hG_closed, ?_⟩
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨t, htG, hft⟩
      have ht_oo : t.1 ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne t.2.1 (fun h0 => hz ?_), lt_of_le_of_ne t.2.2 (fun h1 => hz ?_)⟩
        · have := (hmem_compl t).mpr (Or.inl h0.symm); rw [hft] at this; exact this
        · have := (hmem_compl t).mpr (Or.inr h1); rw [hft] at this; exact this
      exact ⟨⟨t.1, ht_oo⟩, htG, Subtype.ext hft⟩
    · rintro ⟨t, htF', hft⟩
      exact ⟨⟨t.1, t.2.1.le, t.2.2.le⟩, htF', congrArg Subtype.val hft⟩
  exact { toEquiv := e
          continuous_toFun := he_cont
          continuous_invFun := continuous_iff_isClosed.mpr fun s hs => by
            have heq : e.invFun ⁻¹' s = e.toFun '' s := by
              ext y; constructor
              · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
              · rintro ⟨x, hx, rfl⟩; simpa using hx
            rw [heq]; exact he_closed s hs }

/-- Circle model of the suspension: `SA ≃⋆ₐ[ℂ] C₀(Circle \ {1}, A)`. -/
noncomputable def circleEquiv (A : Type*) [NonUnitalCStarAlgebra A] :
    Suspension A ≃⋆ₐ[ℂ] C₀(({(1 : Circle)}ᶜ : Set Circle), A) :=
  let toF : Suspension A →⋆ₙₐ[ℂ] C₀(({(1 : Circle)}ᶜ : Set Circle), A) :=
    { toFun := fun f =>
        { toFun := fun z => f (iooHomeomorphCircleCompl.symm z)
          continuous_toFun := f.continuous.comp iooHomeomorphCircleCompl.symm.continuous
          zero_at_infty' := (zero_at_infty f).comp (by
            rw [Filter.tendsto_def]; intro s hs
            obtain ⟨K, hK, hKb⟩ := mem_cocompact.mp hs
            refine mem_cocompact.mpr ⟨iooHomeomorphCircleCompl '' K,
              hK.image iooHomeomorphCircleCompl.continuous, fun z hz => hKb ?_⟩
            intro hm; exact hz ⟨iooHomeomorphCircleCompl.symm z, hm,
              iooHomeomorphCircleCompl.apply_symm_apply z⟩) }
      map_zero' := by ext z; rfl
      map_add' := fun _ _ => by ext z; rfl
      map_mul' := fun _ _ => by ext z; rfl
      map_star' := fun _ => by ext z; rfl
      map_smul' := fun _ _ => by ext z; rfl }
  let invF : C₀(({(1 : Circle)}ᶜ : Set Circle), A) →⋆ₙₐ[ℂ] Suspension A :=
    { toFun := fun g =>
        { toFun := fun t => g (iooHomeomorphCircleCompl t)
          continuous_toFun := g.continuous.comp iooHomeomorphCircleCompl.continuous
          zero_at_infty' := (zero_at_infty g).comp (by
            rw [Filter.tendsto_def]; intro s hs
            obtain ⟨K, hK, hKb⟩ := mem_cocompact.mp hs
            refine mem_cocompact.mpr ⟨iooHomeomorphCircleCompl.symm '' K,
              hK.image iooHomeomorphCircleCompl.symm.continuous, fun t ht => hKb ?_⟩
            intro hm; exact ht ⟨iooHomeomorphCircleCompl t, hm,
              iooHomeomorphCircleCompl.symm_apply_apply t⟩) }
      map_zero' := by ext t; rfl
      map_add' := fun _ _ => by ext t; rfl
      map_mul' := fun _ _ => by ext t; rfl
      map_star' := fun _ => by ext t; rfl
      map_smul' := fun _ _ => by ext t; rfl }
  StarAlgEquiv.ofNonUnitalStarAlgHom toF invF
    (by ext f t; simp [toF, invF])
    (by ext g z; simp [toF, invF])

open scoped Classical in
/-- Extending a function in `C₀(Circle \ {1}, A)` to `C(Circle, A)` by `0` at `1`. -/
noncomputable def circleComplToCircle (A : Type*) [NonUnitalCStarAlgebra A] :
    C₀(({(1 : Circle)}ᶜ : Set Circle), A) →⋆ₙₐ[ℂ] C(Circle, A) where
  toFun g :=
    { toFun := fun z => if h : z = 1 then 0 else g ⟨z, h⟩
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases h : z = 1
        · subst h
          rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨K, hK, hKb⟩ := mem_cocompact.mp
            (Metric.tendsto_nhds.mp (zero_at_infty g) ε hε)
          have hK_closed : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
          have h1_not : (1 : Circle) ∉ Subtype.val '' K := by
            rintro ⟨⟨w, hw⟩, -, rfl⟩; exact hw rfl
          filter_upwards [hK_closed.isOpen_compl.mem_nhds h1_not] with w hw
          simp only [↓reduceDIte, dist_zero_right]
          by_cases hw1 : w = 1
          · simp [hw1, hε]
          · simp only [hw1, ↓reduceDIte]
            have hnotK : (⟨w, hw1⟩ : ({(1 : Circle)}ᶜ : Set Circle)) ∉ K :=
              fun hm => hw ⟨⟨w, hw1⟩, hm, rfl⟩
            simpa [dist_zero_right] using hKb hnotK
        · rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          have hca : ContinuousAt g ⟨z, h⟩ := g.continuous.continuousAt
          rw [ContinuousAt, Metric.tendsto_nhds] at hca
          obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hca ε hε)
          refine Metric.nhds_basis_ball.eventually_iff.mpr
            ⟨min δ (dist z 1), lt_min hδ (dist_pos.mpr h), fun w hw => ?_⟩
          have hw1 : w ≠ 1 := fun heq => by
            have hdw : dist z 1 < min δ (dist z 1) := by simp [heq, dist_comm] at hw
            exact lt_irrefl (dist z 1) (lt_of_lt_of_le hdw (min_le_right _ _))
          simp only [h, hw1, ↓reduceDIte]
          exact hball (show dist (⟨w, hw1⟩ : ({(1 : Circle)}ᶜ : Set Circle)) ⟨z, h⟩ < δ from
            lt_of_lt_of_le hw (min_le_left _ _)) }
  map_zero' := by ext z; simp
  map_add' f g := by ext z; change (if h : z = 1 then 0 else (f + g) _) = (if h : z = 1 then 0 else f _) + (if h : z = 1 then 0 else g _); by_cases h : z = 1 <;> simp [h]
  map_mul' f g := by ext z; change (if h : z = 1 then 0 else (f * g) _) = (if h : z = 1 then 0 else f _) * (if h : z = 1 then 0 else g _); by_cases h : z = 1 <;> simp [h]
  map_star' f := by ext z; change (if h : z = 1 then 0 else (star f) _) = star (if h : z = 1 then 0 else f _); by_cases h : z = 1 <;> simp [h]
  map_smul' c f := by ext z; change (if h : z = 1 then 0 else (c • f) _) = c • (if h : z = 1 then 0 else f _); by_cases h : z = 1 <;> simp [h]

/-- Inclusion `SA →⋆ₙₐ[ℂ] C(Circle, A)` via `circleEquiv` and extension by `0` at `1`. -/
noncomputable def toCircle (A : Type*) [NonUnitalCStarAlgebra A] :
    Suspension A →⋆ₙₐ[ℂ] C(Circle, A) :=
  (circleComplToCircle A).comp (circleEquiv A).toNonUnitalStarAlgHom

lemma toCircle_apply_one (f : Suspension A) : toCircle A f 1 = 0 := by
  simp [toCircle, circleComplToCircle]

lemma toCircle_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (toCircle A) := by
  classical
  intro f g h
  apply (circleEquiv A).injective
  ext ⟨z, hz⟩
  have := congrFun (congrArg DFunLike.coe h) z
  change (if h' : z = 1 then 0 else circleEquiv A f ⟨z, h'⟩) =
    (if h' : z = 1 then 0 else circleEquiv A g ⟨z, h'⟩) at this
  have hne : z ≠ 1 := hz
  simp only [hne, ↓reduceDIte] at this; exact this

/-- Evaluation at `1 : Circle`, as a unital `⋆`-homomorphism `C(Circle, A) →⋆ₐ[ℂ] A`. -/
noncomputable def circleEvalOne (A : Type*) [CStarAlgebra A] : C(Circle, A) →⋆ₐ[ℂ] A where
  toFun g := g 1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

lemma toCircle_exact_evalOne (A : Type*) [CStarAlgebra A] :
    Function.Exact (toCircle A) (circleEvalOne A).toNonUnitalStarAlgHom := by
  intro g
  constructor
  · intro hg
    have hg1 : g 1 = 0 := hg
    let g₀ : C₀(({(1 : Circle)}ᶜ : Set Circle), A) :=
      { toFun := fun z => g z.1
        continuous_toFun := g.continuous.comp continuous_subtype_val
        zero_at_infty' := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hca : ContinuousAt g 1 := g.continuous.continuousAt
          rw [ContinuousAt, Metric.tendsto_nhds] at hca
          obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hca ε hε)
          let K : Set ({(1 : Circle)}ᶜ : Set Circle) := {z | δ ≤ dist z.1 1}
          have hK_comp : IsCompact K := by
            have hcl : IsClosed {w : Circle | δ ≤ dist w 1} :=
              isClosed_le continuous_const (continuous_id.dist continuous_const)
            have hsub : {w : Circle | δ ≤ dist w 1} ⊆ ({(1 : Circle)}ᶜ : Set Circle) := by
              intro w hw h1; rw [Set.mem_ofPred_eq, h1, dist_self] at hw; linarith
            exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
              rw [show Subtype.val '' K = {w : Circle | δ ≤ dist w 1} by
                ext w; constructor
                · rintro ⟨z, hz, rfl⟩; exact hz
                · intro hw; exact ⟨⟨w, hsub hw⟩, hw, rfl⟩]
              exact hcl.isCompact)
          refine mem_cocompact.mpr ⟨K, hK_comp, fun z hz => ?_⟩
          have hlt : dist z.1 1 < δ := by simpa [K] using hz
          have := hball hlt
          rwa [hg1] at this }
    refine ⟨(circleEquiv A).symm g₀, ?_⟩
    ext z
    by_cases hz : z ≠ 1
    · simp [toCircle, circleComplToCircle, hz, g₀]
    · push Not at hz; subst hz; simp [toCircle_apply_one, hg1]
  · rintro ⟨f, rfl⟩
    exact toCircle_apply_one f

/-- Postcomposition by a unital `⋆`-homomorphism `f : A →⋆ₐ[ℂ] B` on `C(Circle, A)`. -/
def circleMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) :
    C(Circle, A) →⋆ₐ[ℂ] C(Circle, B) where
  toFun g := ⟨f ∘ g, (map_continuous f).comp g.continuous⟩
  map_one' := by ext z; exact map_one f
  map_mul' g h := by ext z; exact map_mul f (g z) (h z)
  map_zero' := by ext z; exact map_zero f
  map_add' g h := by ext z; exact map_add f (g z) (h z)
  map_star' g := by ext z; exact map_star f (g z)
  commutes' c := by ext z; exact f.commutes c

lemma circleMap_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (g : C(Circle, A)) (z : Circle) :
    circleMap f g z = f (g z) := rfl

lemma circleMap_comp_toCircle {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) :
    (circleMap f).toNonUnitalStarAlgHom.comp (toCircle A) =
      (toCircle B).comp (map f.toNonUnitalStarAlgHom) := by
  ext g z
  change f (circleComplToCircle A (circleEquiv A g) z) =
    circleComplToCircle B (circleEquiv B (map f.toNonUnitalStarAlgHom g)) z
  by_cases hz : z ≠ 1
  · simp [circleComplToCircle, hz, circleEquiv, map_apply]
  · push Not at hz; subst hz; simp [circleComplToCircle]

private lemma equivK1Unital_eq_map_starLift {C : Type*} [CStarAlgebra C] (y : K1 C) :
    K1.equivK1Unital C y =
      K1Unital.map (Unitization.starLift (NonUnitalStarAlgHom.id ℂ C))
        (map_continuous _) y := by
  change K1Unital.map (StarAlgHom.snd ℂ ℂ C) continuous_snd
    (K1Unital.map (K0.unitizationSplitEquiv C).toStarAlgHom
      (map_continuous (K0.unitizationSplitEquiv C).toStarAlgHom) y) = _
  have := congrFun (congrArg DFunLike.coe
    (K1Unital.map_comp (StarAlgHom.snd ℂ ℂ C) continuous_snd
      (K0.unitizationSplitEquiv C).toStarAlgHom
      (map_continuous (K0.unitizationSplitEquiv C).toStarAlgHom))) y
  exact this.symm

/-- Naturality of `K1.equivK1Unital` with respect to unital `⋆`-homomorphisms. -/
lemma equivK1Unital_map_of_unital {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (x : K1 A) :
    K1.equivK1Unital B (K1.map f.toNonUnitalStarAlgHom x) =
      K1Unital.map f (map_continuous f) (K1.equivK1Unital A x) := by
  have hcomp : f.comp (Unitization.starLift (NonUnitalStarAlgHom.id ℂ A)) =
      (Unitization.starLift (NonUnitalStarAlgHom.id ℂ B)).comp
        (Unitization.starMap f.toNonUnitalStarAlgHom) := by
    apply StarAlgHom.ext; intro z
    cases z using Unitization.ind with
    | inl_add_inr c a =>
      simp only [StarAlgHom.comp_apply, map_add,
        Unitization.starMap_inr, ← Unitization.algebraMap_eq_inl,
        AlgHomClass.commutes]
      congr 1
      change f (Unitization.starLift.symm (Unitization.starLift (NonUnitalStarAlgHom.id ℂ A)) a) =
        Unitization.starLift.symm (Unitization.starLift (NonUnitalStarAlgHom.id ℂ B)) (f a)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  rw [equivK1Unital_eq_map_starLift, equivK1Unital_eq_map_starLift]
  have h1 := congrFun (congrArg DFunLike.coe
    (K1Unital.map_comp (Unitization.starLift (NonUnitalStarAlgHom.id ℂ B))
      (map_continuous _) (Unitization.starMap f.toNonUnitalStarAlgHom)
      (map_continuous _))) x
  have h2 := congrFun (congrArg DFunLike.coe
    (K1Unital.map_comp f (map_continuous f)
      (Unitization.starLift (NonUnitalStarAlgHom.id ℂ A))
      (map_continuous _))) x
  change K1Unital.map _ _ (K1Unital.map _ _ x) = K1Unital.map _ _ (K1Unital.map _ _ x)
  rw [AddMonoidHom.comp_apply] at h1 h2; rw [← h1, ← h2]
  exact congrArg (fun g => K1Unital.map g (map_continuous g) x) hcomp.symm

/-- For unital `A`, `K₁(SA) ≃+ ker(K₁(ev₁) : K₁(C(Circle, A)) → K₁(A))`, obtained from
split-exactness of `0 → SA → C(Circle, A) → A → 0` and `K1.equivK1Unital`. -/
noncomputable def k1EquivKerEvalOne (A : Type*) [CStarAlgebra A] :
    K1 (Suspension A) ≃+
      (K1Unital.map (circleEvalOne A) (map_continuous (circleEvalOne A))).ker := by
  let constMap : A →⋆ₙₐ[ℂ] C(Circle, A) :=
    { toFun := fun a => ContinuousMap.const Circle a
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_surj : Function.Surjective (circleEvalOne A).toNonUnitalStarAlgHom :=
    fun a => ⟨constMap a, rfl⟩
  have hs : (circleEvalOne A).toNonUnitalStarAlgHom.comp constMap =
      NonUnitalStarAlgHom.id ℂ A := by
    ext a; rfl
  have hmem : ∀ x : K1 (Suspension A),
      K1Unital.map (circleEvalOne A) (map_continuous (circleEvalOne A))
        (K1.equivK1Unital C(Circle, A) (K1.map (toCircle A) x)) = 0 := fun x => by
    rw [← equivK1Unital_map_of_unital (circleEvalOne A)]
    have h0 : K1.map (circleEvalOne A).toNonUnitalStarAlgHom (K1.map (toCircle A) x) = 0 := by
      have := congrFun (congrArg DFunLike.coe
        (K1.map_comp (circleEvalOne A).toNonUnitalStarAlgHom (toCircle A))) x
      have hcomp : (circleEvalOne A).toNonUnitalStarAlgHom.comp (toCircle A) = 0 := by
        ext f; exact toCircle_apply_one f
      rw [show K1.map (circleEvalOne A).toNonUnitalStarAlgHom (K1.map (toCircle A) x) =
          K1.map ((circleEvalOne A).toNonUnitalStarAlgHom.comp (toCircle A)) x from this.symm,
        hcomp, K1.map_zero]
      rfl
    rw [h0, _root_.map_zero]
  let f : K1 (Suspension A) →+
      (K1Unital.map (circleEvalOne A) (map_continuous (circleEvalOne A))).ker :=
    { toFun := fun x => ⟨K1.equivK1Unital C(Circle, A) (K1.map (toCircle A) x), hmem x⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : K1.map (toCircle A) x = K1.map (toCircle A) y :=
      (K1.equivK1Unital C(Circle, A)).injective (congrArg Subtype.val hxy)
    exact K1.map_injective_of_splitExact (toCircle_injective A) (toCircle_exact_evalOne A) hs h1
  · rintro ⟨y, hy⟩
    let z : K1 C(Circle, A) := (K1.equivK1Unital C(Circle, A)).symm y
    have hz : K1.map (circleEvalOne A).toNonUnitalStarAlgHom z = 0 := by
      apply (K1.equivK1Unital A).injective
      rw [equivK1Unital_map_of_unital (circleEvalOne A), AddEquiv.apply_symm_apply,
        _root_.map_zero]
      exact hy
    obtain ⟨x, hx⟩ := (K1.halfExact (toCircle_injective A) hev_surj
      (toCircle_exact_evalOne A) z).mp hz
    exact ⟨x, Subtype.ext (by
      change K1.equivK1Unital C(Circle, A) (K1.map (toCircle A) x) = y
      rw [hx, AddEquiv.apply_symm_apply])⟩

lemma k1EquivKerEvalOne_val (A : Type*) [CStarAlgebra A] (x : K1 (Suspension A)) :
    (k1EquivKerEvalOne A x).val =
      K1.equivK1Unital C(Circle, A) (K1.map (toCircle A) x) := rfl

lemma k1EquivKerEvalOne_naturality {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (x : K1 (Suspension A)) :
    (k1EquivKerEvalOne B (K1.map (map f.toNonUnitalStarAlgHom) x)).val =
      K1Unital.map (circleMap f) (map_continuous (circleMap f))
        (k1EquivKerEvalOne A x).val := by
  simp only [k1EquivKerEvalOne_val, ← equivK1Unital_map_of_unital (circleMap f)]
  congr 1
  have h1 := congrFun (congrArg DFunLike.coe (K1.map_comp (toCircle B) (map f.toNonUnitalStarAlgHom))) x
  have h2 := congrFun (congrArg DFunLike.coe
    (K1.map_comp (circleMap f).toNonUnitalStarAlgHom (toCircle A))) x
  rw [show K1.map (toCircle B) (K1.map (map f.toNonUnitalStarAlgHom) x) =
      K1.map ((toCircle B).comp (map f.toNonUnitalStarAlgHom)) x from h1.symm,
    show K1.map (circleMap f).toNonUnitalStarAlgHom (K1.map (toCircle A) x) =
      K1.map ((circleMap f).toNonUnitalStarAlgHom.comp (toCircle A)) x from h2.symm,
    circleMap_comp_toCircle]

end Suspension

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

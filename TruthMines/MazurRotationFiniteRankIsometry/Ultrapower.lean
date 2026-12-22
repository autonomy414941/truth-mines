module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TruthMines.MazurRotationFiniteRankIsometry.Transitive

/-!
# From almost transitive to transitive norms

The ultrapower of a normed space `E` along a free ultrafilter on `ℕ` is the quotient of the bounded
sequences by the sequences whose norms tend to `0` along the ultrafilter. If the norm of `E` is
almost transitive, then the norm of the ultrapower is transitive. A finite-rank isometry of `E`
induces a finite-rank isometry of the ultrapower, and `E` embeds isometrically as the constant
sequences.
-/

@[expose] public section

open Filter Topology BoundedContinuousFunction

namespace TruthMines.MazurRotationFiniteRankIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bounded sequences whose norms tend to `0` along the free ultrafilter `hyperfilter ℕ`. -/
def nullSequences (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (ℕ →ᵇ E) where
  carrier := {f | Tendsto (fun n => ‖f n‖) (hyperfilter ℕ) (𝓝 0)}
  add_mem' := fun {f g} hf hg => by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_add_le (f n) (g n)) ?_
    simpa using Tendsto.add hf hg
  zero_mem' := by simp
  smul_mem' := fun c f hf => by
    have := Tendsto.const_mul ‖c‖ hf
    simpa [norm_smul] using this

theorem mem_nullSequences {f : ℕ →ᵇ E} :
    f ∈ nullSequences E ↔ Tendsto (fun n => ‖f n‖) (hyperfilter ℕ) (𝓝 0) := Iff.rfl

instance : IsClosed (nullSequences E : Set (ℕ →ᵇ E)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  rw [SetLike.mem_coe, mem_nullSequences, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (mem_nullSequences.mp hg) (ε / 2) (half_pos hε)]
    with n hn
  rw [dist_zero_right, norm_norm] at hn ⊢
  have h1 : ‖(f - g) n‖ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm n
  rw [dist_eq_norm] at hfg
  have h2 : ‖f n‖ ≤ ‖(f - g) n‖ + ‖g n‖ := by
    have := norm_add_le ((f - g) n) (g n)
    simpa using this
  linarith

/-- The ultrapower of `E` along the free ultrafilter `hyperfilter ℕ`. -/
abbrev Ultrapower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  (ℕ →ᵇ E) ⧸ nullSequences E

/-- The norm of a class in the ultrapower is the limit of the norms of the coordinates. -/
theorem tendsto_norm_ultrapower (f : ℕ →ᵇ E) :
    Tendsto (fun n => ‖f n‖) (hyperfilter ℕ)
      (𝓝 ‖(Submodule.Quotient.mk f : Ultrapower E)‖) := by
  obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ‖f‖)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => ‖f n‖) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact univ_mem' fun n => ⟨norm_nonneg _, f.norm_coe_le_norm n⟩)
  have hL' : Tendsto (fun n => ‖f n‖) (hyperfilter ℕ) (𝓝 L) := hL
  have hL0 : 0 ≤ L := ge_of_tendsto' hL' fun n => norm_nonneg _
  suffices h : ‖(Submodule.Quotient.mk f : Ultrapower E)‖ = L by rwa [h]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · -- truncate `f` where its norm exceeds `L + ε`
    classical
    have hbound : ∀ n, ‖if ‖f n‖ ≤ L + ε then f n else 0‖ ≤ L + ε := fun n => by
      split_ifs with h
      · exact h
      · rw [norm_zero]; positivity
    let g : ℕ →ᵇ E := ofNormedAddCommGroupDiscrete _ (L + ε) hbound
    have hfg : (Submodule.Quotient.mk f : Ultrapower E) = Submodule.Quotient.mk g := by
      refine (Submodule.Quotient.eq _).mpr (mem_nullSequences.mpr ?_)
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hL'.eventually_lt_const (lt_add_of_pos_right L hε)] with n hn
      have : g n = f n := ite_eq_left hn.le
      rw [BoundedContinuousFunction.sub_apply, this, sub_self, norm_zero]
    rw [hfg]
    exact (Submodule.Quotient.norm_mk_le _ g).trans ((norm_le (by positivity)).mpr hbound)
  · obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk f : Ultrapower E) hε
    have h1 : f - m ∈ nullSequences E := (Submodule.Quotient.eq _).mp hm.symm
    have h2 := le_of_tendsto_of_tendsto' hL' (Tendsto.add_const ‖m‖ h1) fun n => by
      have h3 := norm_add_le ((f - m) n) (m n)
      have h4 := m.norm_coe_le_norm n
      rw [BoundedContinuousFunction.sub_apply, sub_add_cancel] at h3
      rw [BoundedContinuousFunction.sub_apply]
      linarith
    linarith

/-- Coordinatewise application of a sequence of isometries to a bounded sequence. -/
noncomputable def sequenceMap (S : ℕ → E ≃ₗᵢ[ℝ] E) : (ℕ →ᵇ E) →ₗ[ℝ] (ℕ →ᵇ E) where
  toFun f := ofNormedAddCommGroupDiscrete (fun n => S n (f n)) ‖f‖ fun n => by
    simpa using f.norm_coe_le_norm n
  map_add' f g := by ext n; simp
  map_smul' c f := by ext n; simp

theorem sequenceMap_apply (S : ℕ → E ≃ₗᵢ[ℝ] E) (f : ℕ →ᵇ E) (n : ℕ) :
    sequenceMap S f n = S n (f n) := rfl

theorem sequenceMap_mem (S : ℕ → E ≃ₗᵢ[ℝ] E) :
    nullSequences E ≤ (nullSequences E).comap (sequenceMap S) := fun f hf => by
  rw [Submodule.mem_comap, mem_nullSequences]
  simpa only [sequenceMap_apply, LinearIsometryEquiv.norm_map] using mem_nullSequences.mp hf

/-- The isometry of the ultrapower induced by a sequence of isometries of `E`. -/
noncomputable def liftIsometry (S : ℕ → E ≃ₗᵢ[ℝ] E) : Ultrapower E ≃ₗᵢ[ℝ] Ultrapower E where
  toFun := (nullSequences E).mapQ (nullSequences E) (sequenceMap S) (sequenceMap_mem S)
  invFun := (nullSequences E).mapQ (nullSequences E) (sequenceMap fun n => (S n).symm)
    (sequenceMap_mem _)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine congrArg Submodule.Quotient.mk ?_
    ext n
    simp [sequenceMap_apply]
  right_inv x := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine congrArg Submodule.Quotient.mk ?_
    ext n
    simp [sequenceMap_apply]
  norm_map' x := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine tendsto_nhds_unique (tendsto_norm_ultrapower (sequenceMap S f)) ?_
    simpa only [sequenceMap_apply, LinearIsometryEquiv.norm_map] using tendsto_norm_ultrapower f

theorem liftIsometry_mk (S : ℕ → E ≃ₗᵢ[ℝ] E) (f : ℕ →ᵇ E) :
    liftIsometry S (Submodule.Quotient.mk f) = Submodule.Quotient.mk (sequenceMap S f) := rfl

/-- The isometric embedding of `E` into its ultrapower as the constant sequences. -/
noncomputable def constEmbedding (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗᵢ[ℝ] Ultrapower E where
  toFun x := Submodule.Quotient.mk (const ℕ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := tendsto_nhds_unique (tendsto_norm_ultrapower (const ℕ x)) tendsto_const_nhds

theorem constEmbedding_apply (x : E) :
    constEmbedding E x = Submodule.Quotient.mk (const ℕ x) := rfl

/-- The norm of `E` is almost transitive: every orbit of the group of surjective linear isometries
on the unit sphere is dense in the unit sphere. -/
def IsAlmostTransitiveNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ S : E ≃ₗᵢ[ℝ] E, ‖S x - y‖ < ε

theorem IsAlmostTransitiveNorm.exists_norm_sub_le (h : IsAlmostTransitiveNorm E) (x y : E)
    {ε : ℝ} (hε : 0 < ε) : ∃ S : E ≃ₗᵢ[ℝ] E, ‖S x - y‖ ≤ |‖x‖ - ‖y‖| + ε := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, by simp [hε.le]⟩
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨1, by simp [hε.le]⟩
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨S, hS⟩ := h (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']) (ε / ‖x‖) (div_pos hε hx')
  refine ⟨S, ?_⟩
  have h1 : S x - y = ‖x‖ • (S (‖x‖⁻¹ • x) - ‖y‖⁻¹ • y) + (‖x‖ - ‖y‖) • (‖y‖⁻¹ • y) := by
    rw [map_smul, smul_sub, smul_inv_smul₀ hx'.ne', sub_smul, smul_inv_smul₀ hy'.ne']
    abel
  have h2 : ‖‖x‖ • (S (‖x‖⁻¹ • x) - ‖y‖⁻¹ • y)‖ ≤ ε := by
    rw [norm_smul, norm_norm]
    calc ‖x‖ * ‖S (‖x‖⁻¹ • x) - ‖y‖⁻¹ • y‖ ≤ ‖x‖ * (ε / ‖x‖) :=
          mul_le_mul_of_nonneg_left hS.le hx'.le
      _ = ε := mul_div_cancel₀ ε hx'.ne'
  have h3 : ‖(‖x‖ - ‖y‖) • (‖y‖⁻¹ • y)‖ = |‖x‖ - ‖y‖| := by
    rw [norm_smul, Real.norm_eq_abs, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne',
      mul_one]
  rw [h1, add_comm |‖x‖ - ‖y‖| ε]
  exact (norm_add_le _ _).trans (add_le_add h2 h3.le)

/-- The ultrapower of a space with an almost transitive norm has a transitive norm. -/
theorem IsAlmostTransitiveNorm.isTransitiveNorm_ultrapower (h : IsAlmostTransitiveNorm E) :
    IsTransitiveNorm (Ultrapower E) := by
  intro x y hx hy
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  choose S hS using fun n : ℕ =>
    h.exists_norm_sub_le (f n) (g n) (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨liftIsometry S, ?_⟩
  rw [liftIsometry_mk]
  refine (Submodule.Quotient.eq _).mpr (mem_nullSequences.mpr ?_)
  have h1 : Tendsto (fun n => |‖f n‖ - ‖g n‖|) (hyperfilter ℕ) (𝓝 0) := by
    have := ((tendsto_norm_ultrapower f).sub (tendsto_norm_ultrapower g)).abs
    rwa [hx, hy, sub_self, abs_zero] at this
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hS n) h3

/-- A finite-rank isometry of `E` induces a finite-rank isometry of the ultrapower. -/
theorem IsFiniteRankIsometry.liftIsometry_const {T : E ≃ₗᵢ[ℝ] E} (hT : IsFiniteRankIsometry T) :
    IsFiniteRankIsometry (liftIsometry fun _ : ℕ => T) := by
  obtain ⟨M, hM, h⟩ := hT
  have hproper : ProperSpace M := FiniteDimensional.proper ℝ M
  refine ⟨M.map (constEmbedding E).toLinearMap, inferInstance, fun x => ?_⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  -- the sequence `T (f n) - f n` is bounded in `M`, so it converges along the ultrafilter
  let u : ℕ → M := fun n => ⟨T (f n) - f n, h _⟩
  have hu : ∀ n, u n ∈ Metric.closedBall (0 : M) (2 * ‖f‖) := fun n => by
    rw [mem_closedBall_zero_iff]
    change ‖T (f n) - f n‖ ≤ _
    have h1 := norm_sub_le (T (f n)) (f n)
    have h2 := f.norm_coe_le_norm n
    rw [LinearIsometryEquiv.norm_map] at h1
    linarith
  obtain ⟨m, -, hm⟩ := (isCompact_closedBall (0 : M) (2 * ‖f‖)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map u) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact univ_mem' hu)
  refine ⟨m, m.2, ?_⟩
  change constEmbedding E m = _
  rw [constEmbedding_apply, liftIsometry_mk, ← Submodule.Quotient.mk_sub]
  refine ((Submodule.Quotient.eq _).mpr (mem_nullSequences.mpr ?_)).symm
  have h1 : Tendsto (fun n => ‖u n - m‖) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hm
  exact h1

theorem liftIsometry_const_ne_one {T : E ≃ₗᵢ[ℝ] E} (hT : T ≠ 1) :
    (liftIsometry fun _ : ℕ => T) ≠ 1 := fun h => hT (by
  ext x
  refine (constEmbedding E).injective ?_
  have h1 : (liftIsometry fun _ : ℕ => T) (constEmbedding E x) = constEmbedding E x := by
    rw [h]; rfl
  exact h1)

end TruthMines.MazurRotationFiniteRankIsometry

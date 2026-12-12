import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.FieldUniformSubexponentialAbc

/-!
# Height & Siegel-Conductor Base Change, Multipunctured `ℙ¹`, Thue–Mahler Equations, and Monic Polynomial Discriminants

This module builds the second unifying pillar of `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential`,
connecting the field-uniform sub-exponential `abc` inequality of `FieldUniformSubexponentialAbc`
to hyperbolic `S`-integral geometry on `ℙ¹ \ D`, general Thue–Mahler equations, and monic
polynomials of prescribed discriminant over arbitrary algebraic number fields `K`:

1. **Two-Sided Height & Siegel-Conductor Base Change Across Number-Field Extensions (`K ⊆ L`)**:
   - `absoluteLogHeight_le_baseChange` and `absoluteLogHeight_baseChange_le`: unconditional
     two-sided absolute logarithmic Weil height comparison under `algebraMap K L` via
     `NumberField.exists_nat_le_mulHeight₁` and `InfinitePlace.comap_surjective`.
   - `restrictFinitePlace`, `liftFinitePlaceSet`, and `siegelLogConductor_liftFinitePlaceSet_le`:
     finite-place restriction along `K ⊆ L` preserving `S`-integrality and `S`-units, with
     `siegelLogConductor (liftFinitePlaceSet L S) ≤ [K : ℚ] * siegelLogConductor S` independent of
     the extension field `L` and `[L : K]`.
2. **Multipunctured Projective Line `ℙ¹ \ D` (`|D| ≥ 3`)**:
   - `multipunctured_p1_split_field_uniform_subexponential`: field-uniform, discriminant-polynomial
     sub-exponential Siegel height bound across all `[K : ℚ] ≤ d_max` when `3` punctures lie in `K`.
   - `multipunctured_p1_siegel_subexponential`: unconditional `S`-uniform sub-exponential Siegel
     bound for a fixed separable puncture divisor `D ∈ K[X]` (`3 ≤ D.natDegree`), working in the
     single fixed splitting field `D.SplittingField` (where per-field sub-exponential `abc` already
     suffices qualitatively, while `uniform_number_field_abc_discriminant_polynomial` makes the
     splitting-field dependence explicit).
3. **Thue–Mahler Equations `F_hom(X, Y) = δ` (`3 ≤ deg F`, `F` separable)**:
   - `split_thue_mahler_field_uniform_subexponential`, `thue_mahler_subexponential_bound`, and
     `thue_mahler_projective_sunit_subexponential_bound`: lowers the dependence on the Siegel
     conductor `r_K(S)` from exponential (`exp(C * r_K(S))`) in Győry–Le Fourn (*Acta Arithmetica*
     214, 2024, Theorem D, p. 318) to sub-exponential `exp(C₁ * subexpPsi W_δ)` with
     `W_δ = max (r_K(S) + 2 * h_K(δ)) 16` (at the trade-off of placing `2 * h_K(δ)` inside
     `subexpPsi` when `δ` varies, whereas `thue_mahler_projective_sunit_subexponential_bound` covers
     pure `S`-unit right-hand sides without a `δ`-height term).
4. **Monic Polynomials of Prescribed Nonzero Discriminant (`3 ≤ deg P`)**:
   - `monic_polynomial_discriminant_field_uniform_in_splitting_field` and
     `monic_polynomial_discriminant_subexponential_bound`: bounds all root differences `h(α_i - α_j)`
     and trace-centered shifted roots `h(α_i - (1 / m) ∑_j α_j)` uniformly across all splitting
     extensions `[L : ℚ] ≤ d_max` (directly exercising field-uniformity across varying `L`),
     lowering the `r_K(S)` dependence of Győry–Le Fourn (*Acta Arithmetica* 214, 2024, Theorem 3.1,
     p. 320) from exponential to sub-exponential in `r_K(S) + 2 * h_K(P.discr)`.
-/

set_option autoImplicit false

namespace TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: `S`-Integrality, `S`-Units, Siegel Conductor & Base Change (`K ⊆ L`) -/

/-- An element `x : K` is `S`-integral (`x ∈ 𝓞_{K, S}`) if `v x ≤ 1` at every finite place
`v ∉ S`. -/
def IsSIntegral {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (x : K) : Prop :=
  ∀ v : FinitePlace K, v ∉ S → v x ≤ 1

/-- An element `x : K` is an `S`-unit (`x ∈ 𝓞_{K, S}ˣ`) if `x ≠ 0` and `v x = 1` at every finite
place `v ∉ S`. -/
def IsSUnit {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (x : K) : Prop :=
  x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ S → v x = 1

/-- Normalized Siegel logarithmic conductor
`r_K(S) = (∑_{v ∈ S} log N(v)) / [K : ℚ]` of a finite set of finite places `S`. -/
noncomputable def siegelLogConductor {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (Module.finrank ℚ K : ℝ)

lemma siegelLogConductor_nonneg {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) : 0 ≤ siegelLogConductor S := by
  refine div_nonneg (Finset.sum_nonneg fun v _ => Real.log_nonneg ?_) (finrank_rat_cast_pos K).le
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le

lemma siegelLogConductor_mono {K : Type*} [Field K] [NumberField K]
    {S₁ S₂ : Finset (FinitePlace K)} (hsub : S₁ ⊆ S₂) :
    siegelLogConductor S₁ ≤ siegelLogConductor S₂ := by
  refine div_le_div_of_nonneg_right ?_ (finrank_rat_cast_pos K).le
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => Real.log_nonneg ?_
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le

lemma siegelLogConductor_union_le {K : Type*} [Field K] [NumberField K]
    (S₁ S₂ : Finset (FinitePlace K)) :
    siegelLogConductor (S₁ ∪ S₂) ≤ siegelLogConductor S₁ + siegelLogConductor S₂ := by
  unfold siegelLogConductor
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (finrank_rat_cast_pos K).le
  have hnn : 0 ≤ ∑ v ∈ S₁ ∩ S₂, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    refine Finset.sum_nonneg fun v _ => Real.log_nonneg ?_
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hu := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
    (f := fun v : FinitePlace K => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
  linarith

lemma IsSIntegral.mono {K : Type*} [Field K] [NumberField K]
    {S₁ S₂ : Finset (FinitePlace K)} (hsub : S₁ ⊆ S₂) {x : K} (hx : IsSIntegral S₁ x) :
    IsSIntegral S₂ x :=
  fun v hv => hx v fun h1 => hv (hsub h1)

lemma IsSIntegral.zero {K : Type*} [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    IsSIntegral S (0 : K) :=
  fun v _ => by rw [map_zero]; exact zero_le_one

lemma IsSIntegral.one {K : Type*} [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    IsSIntegral S (1 : K) :=
  fun v _ => by rw [map_one]

lemma IsSIntegral.neg {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSIntegral S x) :
    IsSIntegral S (-x) :=
  fun v hv => by rw [map_neg_eq_map]; exact hx v hv

lemma IsSIntegral.add {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSIntegral S x) (hy : IsSIntegral S y) :
    IsSIntegral S (x + y) :=
  fun v hv => (FinitePlace.add_le v x y).trans (max_le (hx v hv) (hy v hv))

lemma IsSIntegral.sub {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSIntegral S x) (hy : IsSIntegral S y) :
    IsSIntegral S (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma IsSIntegral.mul {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSIntegral S x) (hy : IsSIntegral S y) :
    IsSIntegral S (x * y) :=
  fun v hv => by rw [map_mul]; exact (mul_le_mul_of_nonneg_left (hy v hv) (apply_nonneg v x)).trans (by simpa using hx v hv)

lemma IsSIntegral.pow {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSIntegral S x) (n : ℕ) :
    IsSIntegral S (x ^ n) :=
  fun v hv => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v x) (hx v hv)

lemma IsSIntegral.ringOfIntegers_coe {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (a : 𝓞 K) :
    IsSIntegral S (a : K) := by
  intro v _
  rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact FinitePlace.norm_le_one K v.maximalIdeal a

lemma IsSIntegral.natCast {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) :
    IsSIntegral S (n : K) := by
  have h : (n : K) = ((n : 𝓞 K) : K) := by simp
  rw [h]; exact IsSIntegral.ringOfIntegers_coe S (n : 𝓞 K)

lemma IsSIntegral.intCast {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (z : ℤ) :
    IsSIntegral S (z : K) := by
  have h : (z : K) = ((z : 𝓞 K) : K) := by simp
  rw [h]; exact IsSIntegral.ringOfIntegers_coe S (z : 𝓞 K)

lemma IsSIntegral.finset_sum {K ι : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} (I : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ I, IsSIntegral S (f i)) :
    IsSIntegral S (∑ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [IsSIntegral.zero]
  | cons a T ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a T)).add
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma IsSIntegral.finset_prod {K ι : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} (I : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ I, IsSIntegral S (f i)) :
    IsSIntegral S (∏ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [IsSIntegral.one]
  | cons a T ha ih =>
    rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a T)).mul
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma IsSUnit.mono {K : Type*} [Field K] [NumberField K]
    {S₁ S₂ : Finset (FinitePlace K)} (hsub : S₁ ⊆ S₂) {x : K} (hx : IsSUnit S₁ x) :
    IsSUnit S₂ x :=
  ⟨hx.1, fun v hv => hx.2 v fun h1 => hv (hsub h1)⟩

lemma IsSUnit.isSIntegral {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSIntegral S x :=
  fun v hv => (hx.2 v hv).le

lemma IsSUnit.one {K : Type*} [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    IsSUnit S (1 : K) :=
  ⟨one_ne_zero, fun v _ => map_one v⟩

lemma IsSUnit.neg {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSUnit S (-x) :=
  ⟨neg_ne_zero.mpr hx.1, fun v hv => by rw [map_neg_eq_map]; exact hx.2 v hv⟩

lemma IsSUnit.mul {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSUnit S x) (hy : IsSUnit S y) :
    IsSUnit S (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun v hv => by rw [map_mul, hx.2 v hv, hy.2 v hv, mul_one]⟩

lemma IsSUnit.inv {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSUnit S (x⁻¹) :=
  ⟨inv_ne_zero hx.1, fun v hv => by rw [map_inv₀, hx.2 v hv, inv_one]⟩

lemma IsSUnit.div {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSUnit S x) (hy : IsSUnit S y) :
    IsSUnit S (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

lemma IsSUnit.pow {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) (n : ℕ) :
    IsSUnit S (x ^ n) :=
  ⟨pow_ne_zero n hx.1, fun v hv => by rw [map_pow, hx.2 v hv, one_pow]⟩

lemma IsSUnit.zpow {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) (n : ℤ) :
    IsSUnit S (x ^ n) :=
  ⟨zpow_ne_zero n hx.1, fun v hv => by rw [map_zpow₀, hx.2 v hv, one_zpow]⟩

lemma IsSUnit.of_mul_isSUnit {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K}
    (hx : IsSIntegral S x) (hy : IsSIntegral S y) (hxy : IsSUnit S (x * y)) :
    IsSUnit S x ∧ IsSUnit S y := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy.1
  refine ⟨⟨hx0, fun v hv => ?_⟩, ⟨hy0, fun v hv => ?_⟩⟩
  · have hmul : v x * v y = 1 := by rw [← map_mul]; exact hxy.2 v hv
    have hx_le : v x ≤ 1 := hx v hv
    have hy_le : v y ≤ 1 := hy v hv
    have hy_pos : 0 < v y := FinitePlace.pos_iff.mpr hy0
    nlinarith
  · have hmul : v x * v y = 1 := by rw [← map_mul]; exact hxy.2 v hv
    have hx_le : v x ≤ 1 := hx v hv
    have hy_le : v y ≤ 1 := hy v hv
    have hx_pos : 0 < v x := FinitePlace.pos_iff.mpr hx0
    nlinarith

lemma IsSUnit.of_finset_prod_isSUnit {K ι : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {I : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ I, IsSIntegral S (f i)) (hprod : IsSUnit S (∏ i ∈ I, f i)) :
    ∀ i ∈ I, IsSUnit S (f i) := by
  induction I using Finset.cons_induction with
  | empty =>
    intro i hi; exact False.elim (Finset.notMem_empty i hi)
  | cons a T ha ih =>
    rw [Finset.prod_cons] at hprod
    have hT_int : IsSIntegral S (∏ b ∈ T, f b) :=
      IsSIntegral.finset_prod T fun b hb => hf b (Finset.mem_cons_of_mem hb)
    obtain ⟨ha_u, hT_u⟩ :=
      IsSUnit.of_mul_isSUnit (hf a (Finset.mem_cons_self a T)) hT_int hprod
    intro i hi
    rcases Finset.mem_cons.mp hi with rfl | hiT
    · exact ha_u
    · exact ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)) hT_u i hiT

/-- Finite set of finite places where a nonzero element `x : K` fails to be a unit (`v x ≠ 1`). -/
noncomputable def sUnitSupport {K : Type*} [Field K] [NumberField K]
    (x : K) (hx : x ≠ 0) : Finset (FinitePlace K) :=
  (FinitePlace.hasFiniteMulSupport hx).toFinset

lemma mem_sUnitSupport_iff {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) (v : FinitePlace K) :
    v ∈ sUnitSupport x hx ↔ v x ≠ 1 := by
  unfold sUnitSupport
  exact (FinitePlace.hasFiniteMulSupport hx).mem_toFinset

lemma isSUnit_sUnitSupport {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    IsSUnit (sUnitSupport x hx) x :=
  ⟨hx, fun v hv => by_contra fun hne => hv ((mem_sUnitSupport_iff hx v).mpr hne)⟩

/-- Any nonzero `x : K` has `siegelLogConductor (sUnitSupport x hx) ≤ 2 * absoluteLogHeight x`. -/
lemma siegelLogConductor_sUnitSupport_le {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    siegelLogConductor (sUnitSupport x hx) ≤ 2 * absoluteLogHeight x := by
  let S := sUnitSupport x hx
  have hpt :
      ∀ v ∈ S,
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
          Real.posLog (v x) + Real.posLog (v (x⁻¹)) := by
    intro v hv
    have hv_ne : v x ≠ 1 := (mem_sUnitSupport_iff hx v).mp hv
    have hv_eq := finitePlace_eq_absNorm_zpow_neg_count v hx
    set ord_v : ℤ :=
      FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)
    change v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_v) at hv_eq
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg hgt.le
    have hord_ne : ord_v ≠ 0 := by
      intro h0; apply hv_ne; rw [hv_eq, h0, neg_zero, zpow_zero]
    rcases lt_or_gt_of_ne hord_ne with hneg | hpos
    · have hk : (1 : ℝ) ≤ (-ord_v : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -ord_v by omega)
      have hvx_gt1 : 1 ≤ v x := by
        rw [hv_eq]; exact one_le_zpow₀ hgt.le (by omega)
      have hpos1 : Real.posLog (v x) =
          (-ord_v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [Real.posLog_eq_log_max_one (apply_nonneg v x), max_eq_right hvx_gt1,
          hv_eq, Real.log_zpow, Int.cast_neg]
      have hpos2 : 0 ≤ Real.posLog (v (x⁻¹)) := Real.posLog_nonneg
      nlinarith
    · have hk : (1 : ℝ) ≤ (ord_v : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ord_v by omega)
      have hvinv_eq : v (x⁻¹) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ ord_v := by
        rw [map_inv₀, hv_eq, ← zpow_neg, neg_neg]
      have hvinv_gt1 : 1 ≤ v (x⁻¹) := by
        rw [hvinv_eq]; exact one_le_zpow₀ hgt.le (by omega)
      have hpos2 : Real.posLog (v (x⁻¹)) =
          (ord_v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [Real.posLog_eq_log_max_one (apply_nonneg v _), max_eq_right hvinv_gt1,
          hvinv_eq, Real.log_zpow]
      have hpos1 : 0 ≤ Real.posLog (v x) := Real.posLog_nonneg
      nlinarith
  have hfin_le :
      ∀ y : K, y ≠ 0 → (∑ v ∈ S, Real.posLog (v y)) ≤ Height.logHeight₁ y := by
    intro y hy
    have hsupp : (fun v : FinitePlace K => Real.posLog (v y)).HasFiniteSupport := by
      refine (FinitePlace.hasFiniteMulSupport hy).subset fun v hv => ?_
      rw [Function.mem_support] at hv
      rw [Function.mem_mulSupport]
      intro h1; apply hv; rw [h1, Real.posLog_one]
    let T := hsupp.toFinset
    have hsub :
        ∑ v ∈ S, Real.posLog (v y) ≤ ∑ v ∈ S ∪ T, Real.posLog (v y) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => Real.posLog_nonneg
    have heq :
        (∑ᶠ v : FinitePlace K, Real.posLog (v y)) = ∑ v ∈ S ∪ T, Real.posLog (v y) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      exact Finset.mem_coe.mpr (Finset.mem_union_right S (hsupp.mem_toFinset.mpr hv))
    have hinf_nn : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w y) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq y, heq]
    linarith
  have hsum_le :
      (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        2 * Height.logHeight₁ x := by
    calc
      (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ v ∈ S, (Real.posLog (v x) + Real.posLog (v (x⁻¹))) := Finset.sum_le_sum hpt
      _ = (∑ v ∈ S, Real.posLog (v x)) + (∑ v ∈ S, Real.posLog (v (x⁻¹))) :=
          Finset.sum_add_distrib
      _ ≤ Height.logHeight₁ x + Height.logHeight₁ (x⁻¹) :=
          add_le_add (hfin_le x hx) (hfin_le (x⁻¹) (inv_ne_zero hx))
      _ = 2 * Height.logHeight₁ x := by rw [Height.logHeight₁_inv]; ring
  unfold siegelLogConductor absoluteLogHeight
  have hn_pos := finrank_rat_cast_pos K
  calc
    (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (Module.finrank ℚ K : ℝ)
      ≤ (2 * Height.logHeight₁ x) / (Module.finrank ℚ K : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = 2 * (Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)) := by ring

/-- If `x ∈ K \ {0, 1}` satisfies `IsSUnit S x` and `IsSUnit S (1 - x)`, then
`logarithmicRadical x ≤ siegelLogConductor S`. -/
lemma logarithmicRadical_le_siegelLogConductor {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hux : IsSUnit S x) (hu1x : IsSUnit S (1 - x)) :
    logarithmicRadical x ≤ siegelLogConductor S := by
  have hsub : abcFinSupport x hx0 hx1 ⊆ S := by
    intro v hv
    by_contra hnot
    rcases (mem_abcFinSupport_iff hx0 hx1 v).mp hv with h1 | h2
    · exact h1 (hux.2 v hnot)
    · exact h2 (hu1x.2 v hnot)
  have hn_pos := finrank_rat_cast_pos K
  have hsum_le :
      (∑ v ∈ abcFinSupport x hx0 hx1,
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => Real.log_nonneg ?_
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hrad_eq := finrank_mul_logarithmicRadical_eq hx0 hx1
  unfold siegelLogConductor
  rw [le_div_iff₀ hn_pos, mul_comm]
  linarith

/-! ### Absolute Logarithmic Weil Height Algebra & Base Change (`K ⊆ L`) -/

lemma absoluteLogHeight_zero {K : Type*} [Field K] [NumberField K] :
    absoluteLogHeight (0 : K) = 0 := by
  simp [absoluteLogHeight, Height.logHeight₁_zero]

lemma absoluteLogHeight_one {K : Type*} [Field K] [NumberField K] :
    absoluteLogHeight (1 : K) = 0 := by
  simp [absoluteLogHeight, Height.logHeight₁_one]

lemma absoluteLogHeight_neg {K : Type*} [Field K] [NumberField K] (x : K) :
    absoluteLogHeight (-x) = absoluteLogHeight x := by
  simp [absoluteLogHeight, Height.logHeight₁_neg]

lemma absoluteLogHeight_inv {K : Type*} [Field K] [NumberField K] (x : K) :
    absoluteLogHeight (x⁻¹) = absoluteLogHeight x := by
  simp [absoluteLogHeight, Height.logHeight₁_inv]

lemma absoluteLogHeight_pow {K : Type*} [Field K] [NumberField K] (x : K) (m : ℕ) :
    absoluteLogHeight (x ^ m) = (m : ℝ) * absoluteLogHeight x := by
  unfold absoluteLogHeight
  rw [Height.logHeight₁_pow, mul_div_assoc]

lemma absoluteLogHeight_mul_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x * y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  unfold absoluteLogHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (finrank_rat_cast_pos K).le

lemma absoluteLogHeight_div_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x / y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  rw [div_eq_mul_inv, ← absoluteLogHeight_inv y]
  exact absoluteLogHeight_mul_le x (y⁻¹)

lemma absoluteLogHeight_add_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x + y) ≤ Real.log 2 + absoluteLogHeight x + absoluteLogHeight y := by
  unfold absoluteLogHeight
  have hn := finrank_rat_cast_pos K
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank K] at h
  have hdiv := div_le_div_of_nonneg_right h hn.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hn.ne'] at hdiv
  exact hdiv

lemma absoluteLogHeight_sub_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x - y) ≤ Real.log 2 + absoluteLogHeight x + absoluteLogHeight y := by
  rw [sub_eq_add_neg, ← absoluteLogHeight_neg y]
  exact absoluteLogHeight_add_le x (-y)

lemma absoluteLogHeight_finset_prod_le {K ι : Type*} [Field K] [NumberField K]
    (I : Finset ι) (f : ι → K) :
    absoluteLogHeight (∏ i ∈ I, f i) ≤ ∑ i ∈ I, absoluteLogHeight (f i) := by
  unfold absoluteLogHeight
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le I f) (finrank_rat_cast_pos K).le

lemma absoluteLogHeight_finset_sum_le {K ι : Type*} [Field K] [NumberField K]
    (I : Finset ι) (f : ι → K) :
    absoluteLogHeight (∑ i ∈ I, f i) ≤
      Real.log (I.card : ℝ) + ∑ i ∈ I, absoluteLogHeight (f i) := by
  unfold absoluteLogHeight
  have hn := finrank_rat_cast_pos K
  have h := Height.logHeight₁_sum_le I f
  rw [NumberField.totalWeight_eq_finrank K] at h
  have hdiv := div_le_div_of_nonneg_right h hn.le
  rw [add_div, mul_div_cancel_left₀ _ hn.ne', Finset.sum_div] at hdiv
  exact hdiv

private lemma real_one_le_prod {ι : Type*} (A : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ A, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ A, f i := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a B ha ih =>
    rw [Finset.prod_cons]
    have h1 := hf a (Finset.mem_cons_self a B)
    have h2 := ih fun b hb => hf b (Finset.mem_cons_of_mem hb)
    nlinarith

private lemma infinitePlace_max_one_le_mulHeight₁ {F : Type*} [Field F] [NumberField F]
    (w : InfinitePlace F) (y : F) :
    max (w y) 1 ≤ Height.mulHeight₁ y := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, max_eq_right zero_le_one]
    exact Height.one_le_mulHeight₁ 0
  · rw [NumberField.mulHeight₁_eq y]
    have harch :
        max (w y) 1 ≤ ∏ u : InfinitePlace F, (max (u y) 1) ^ u.mult := by
      rw [← Finset.mul_prod_erase Finset.univ (fun u : InfinitePlace F => (max (u y) 1) ^ u.mult)
        (Finset.mem_univ w)]
      have h1 : max (w y) 1 ≤ (max (w y) 1) ^ w.mult := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_max_right (w y) 1) InfinitePlace.mult_pos
      have h2 : (1 : ℝ) ≤ ∏ u ∈ Finset.univ.erase w, (max (u y) 1) ^ u.mult :=
        real_one_le_prod _ _ fun u _ => one_le_pow₀ (le_max_right (u y) 1)
      exact h1.trans (le_mul_of_one_le_right
        (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _) h2)
    have hsupp : (fun v : FinitePlace F => max (v y) 1).HasFiniteMulSupport := by
      refine (FinitePlace.hasFiniteMulSupport hy).subset fun v hv => ?_
      rw [Function.mem_mulSupport] at hv ⊢
      intro h1; apply hv; rw [h1, max_self]
    have hfin : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace F, max (v y) 1 := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (fun v hv => Finset.mem_coe.mpr (hsupp.mem_toFinset.mpr hv))]
      exact real_one_le_prod _ _ fun v _ => le_max_right (v y) 1
    calc
      max (w y) 1 = max (w y) 1 * 1 := (mul_one _).symm
      _ ≤ (∏ u : InfinitePlace F, (max (u y) 1) ^ u.mult) * (∏ᶠ v : FinitePlace F, max (v y) 1) :=
          mul_le_mul harch hfin zero_le_one
            (Finset.prod_nonneg fun u _ => pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)

private lemma mulHeight₁_le_sq_of_nat_mul_integral {F : Type*} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) {m : ℕ} (hm : m ≠ 0) {a : 𝓞 F} (ha : (m : F) * x = (a : F))
    {B : ℝ} (hB1 : 1 ≤ B) (hm_le : (m : ℝ) ≤ B)
    (hw_le : ∀ w : InfinitePlace F, max (w x) 1 ≤ B) :
    Height.mulHeight₁ x ≤ B ^ (2 * Module.finrank ℚ F) := by
  have hm_F : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have ha_ne : (a : F) ≠ 0 := by rw [← ha]; exact mul_ne_zero hm_F hx
  have hx_div : x = (a : F) / (m : F) := by
    rw [← ha, mul_div_cancel_left₀ _ hm_F]
  let t : Fin 2 → F := ![(a : F), (m : F)]
  have ht_ne : t ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [t, hm_F]⟩
  have hmul_eq : Height.mulHeight₁ x = Height.mulHeight t := by
    rw [hx_div, Height.mulHeight₁_div_eq_mulHeight]
  rw [hmul_eq, NumberField.mulHeight_eq ht_ne]
  have hsupp_t : (fun v : FinitePlace F => ⨆ i : Fin 2, v (t i)).HasFiniteMulSupport := by
    refine Function.HasFiniteMulSupport.iSup fun i => ?_
    fin_cases i
    · exact FinitePlace.hasFiniteMulSupport ha_ne
    · exact FinitePlace.hasFiniteMulSupport hm_F
  have hfin_le1 : (∏ᶠ v : FinitePlace F, ⨆ i : Fin 2, v (t i)) ≤ 1 := by
    have hpt : ∀ v : FinitePlace F, (⨆ i : Fin 2, v (t i)) ≤ 1 := by
      intro v
      refine ciSup_le fun i => ?_
      fin_cases i
      · simp only [t, Fin.zero_eta, Matrix.cons_val_zero]
        exact IsSIntegral.ringOfIntegers_coe ∅ a v (Finset.notMem_empty v)
      · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact IsSIntegral.natCast ∅ m v (Finset.notMem_empty v)
    calc
      (∏ᶠ v : FinitePlace F, ⨆ i : Fin 2, v (t i))
        ≤ ∏ᶠ _v : FinitePlace F, (1 : ℝ) :=
          finprod_le_finprod₀ hsupp_t
            (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t)
            (by simp [Function.HasFiniteMulSupport]) hpt
      _ = 1 := finprod_one
  have harch_pt : ∀ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ≤ B ^ 2 := by
    intro w
    have hwm : w (m : F) = (m : ℝ) := InfinitePlace.map_natCast w m
    have hwa : w (a : F) = (m : ℝ) * w x := by
      rw [← ha, map_mul, hwm]
    have hsup : (⨆ i : Fin 2, w (t i)) ≤ (m : ℝ) * max (w x) 1 := by
      refine ciSup_le fun i => ?_
      fin_cases i
      · simp only [t, Fin.zero_eta, Matrix.cons_val_zero, hwa]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg m)
      · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hwm]
        calc
          (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
          _ ≤ (m : ℝ) * max (w x) 1 :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg m)
    calc
      (⨆ i : Fin 2, w (t i)) ≤ (m : ℝ) * max (w x) 1 := hsup
      _ ≤ B * B := mul_le_mul hm_le (hw_le w) (by positivity) (zero_le_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have harch_prod :
      (∏ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ^ w.mult) ≤
        B ^ (2 * Module.finrank ℚ F) := by
    calc
      (∏ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ^ w.mult)
        ≤ ∏ w : InfinitePlace F, (B ^ 2) ^ w.mult := by
          refine Finset.prod_le_prod₀
            (fun w _ => pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w.val t) _)
            fun w _ => pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w.val t) (harch_pt w) _
      _ = (B ^ 2) ^ (Module.finrank ℚ F) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      _ = B ^ (2 * Module.finrank ℚ F) := (pow_mul B 2 _).symm
  calc
    (∏ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ^ w.mult) *
        (∏ᶠ v : FinitePlace F, ⨆ i : Fin 2, v (t i))
      ≤ B ^ (2 * Module.finrank ℚ F) * 1 :=
        mul_le_mul harch_prod hfin_le1
          (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t)
          (pow_nonneg (zero_le_one.trans hB1) _)
    _ = B ^ (2 * Module.finrank ℚ F) := mul_one _

/-- **Descent of Absolute Logarithmic Weil Height (`K ⊆ L`)**:
For any extension of algebraic number fields `K ⊆ L` (`[Algebra K L]`) and any `x : K`,
`absoluteLogHeight x ≤ 2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (algebraMap K L x)`. -/
theorem absoluteLogHeight_le_baseChange {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : K) :
    absoluteLogHeight x ≤
      2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (algebraMap K L x) := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, absoluteLogHeight_zero, absoluteLogHeight_zero, mul_zero]
  · have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    obtain ⟨m, hm, hm_le, hm_int_L⟩ := NumberField.exists_nat_le_mulHeight₁ (algebraMap K L x)
    have hm_int_K : IsIntegral ℤ ((m : K) * x) := by
      rcases hm_int_L with ⟨P, hP_monic, hP_eval⟩
      refine ⟨P, hP_monic, ?_⟩
      have hmap :
          Polynomial.eval₂ (algebraMap ℤ L) (algebraMap K L ((m : K) * x)) P =
            algebraMap K L (Polynomial.eval₂ (algebraMap ℤ K) ((m : K) * x) P) := by
        have hcomp : algebraMap ℤ L = (algebraMap K L).comp (algebraMap ℤ K) :=
          RingHom.ext_int _ _
        rw [hcomp, ← Polynomial.hom_eval₂]
      have hmul_map : (m : L) * algebraMap K L x = algebraMap K L ((m : K) * x) := by
        rw [map_mul, map_natCast]
      rw [hmul_map] at hP_eval
      exact (algebraMap K L).injective (by rw [← hmap, hP_eval, map_zero])
    let a : 𝓞 K := ⟨(m : K) * x, hm_int_K⟩
    have ha : (m : K) * x = (a : K) := rfl
    set B : ℝ := Height.mulHeight₁ (algebraMap K L x)
    have hB1 : 1 ≤ B := Height.one_le_mulHeight₁ _
    have hw_le : ∀ w : InfinitePlace K, max (w x) 1 ≤ B := by
      intro w
      obtain ⟨w_L, hw_L⟩ := InfinitePlace.comap_surjective (K := L) w
      have hwx : w x = w_L (algebraMap K L x) := by
        rw [← hw_L, InfinitePlace.comap_apply]
      rw [hwx]
      exact infinitePlace_max_one_le_mulHeight₁ w_L (algebraMap K L x)
    have hmul_le := mulHeight₁_le_sq_of_nat_mul_integral hx hm ha hB1 hm_le hw_le
    have hlog := Real.log_le_log (Height.mulHeight₁_pos x) hmul_le
    rw [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow,
      ← Height.logHeight₁_eq_log_mulHeight₁] at hlog
    unfold absoluteLogHeight
    have hnK := finrank_rat_cast_pos K
    have hnL := finrank_rat_cast_pos L
    have hdiv := div_le_div_of_nonneg_right hlog hnK.le
    calc
      Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)
        ≤ (((2 * Module.finrank ℚ K : ℕ) : ℝ) * Height.logHeight₁ (algebraMap K L x)) /
            (Module.finrank ℚ K : ℝ) := hdiv
      _ = 2 * Height.logHeight₁ (algebraMap K L x) := by
          push_cast; field_simp [hnK.ne']
      _ = 2 * (Module.finrank ℚ L : ℝ) *
            (Height.logHeight₁ (algebraMap K L x) / (Module.finrank ℚ L : ℝ)) := by
          field_simp [hnL.ne']

/-- **Ascent of Absolute Logarithmic Weil Height (`K ⊆ L`)**:
For any extension of algebraic number fields `K ⊆ L` (`[Algebra K L]`) and any `x : K`,
`absoluteLogHeight (algebraMap K L x) ≤ 2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight x`. -/
theorem absoluteLogHeight_baseChange_le {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : K) :
    absoluteLogHeight (algebraMap K L x) ≤
      2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight x := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, absoluteLogHeight_zero, absoluteLogHeight_zero, mul_zero]
  · have hxL : algebraMap K L x ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hx
    obtain ⟨m, hm, hm_le, hm_int_K⟩ := NumberField.exists_nat_le_mulHeight₁ x
    have hm_int_L : IsIntegral ℤ ((m : L) * algebraMap K L x) := by
      have hmap : (m : L) * algebraMap K L x = algebraMap K L ((m : K) * x) := by
        rw [map_mul, map_natCast]
      rw [hmap]
      rcases hm_int_K with ⟨P, hP_monic, hP_eval⟩
      refine ⟨P, hP_monic, ?_⟩
      have hcomp : algebraMap ℤ L = (algebraMap K L).comp (algebraMap ℤ K) :=
        RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.hom_eval₂, hP_eval, map_zero]
    let aL : 𝓞 L := ⟨(m : L) * algebraMap K L x, hm_int_L⟩
    have haL : (m : L) * algebraMap K L x = (aL : L) := rfl
    set B : ℝ := Height.mulHeight₁ x
    have hB1 : 1 ≤ B := Height.one_le_mulHeight₁ x
    have hw_le : ∀ w_L : InfinitePlace L, max (w_L (algebraMap K L x)) 1 ≤ B := by
      intro w_L
      let w_K : InfinitePlace K := w_L.comap (algebraMap K L)
      have hwx : w_L (algebraMap K L x) = w_K x := rfl
      rw [hwx]
      exact infinitePlace_max_one_le_mulHeight₁ w_K x
    have hmul_le := mulHeight₁_le_sq_of_nat_mul_integral hxL hm haL hB1 hm_le hw_le
    have hlog := Real.log_le_log (Height.mulHeight₁_pos _) hmul_le
    rw [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow,
      ← Height.logHeight₁_eq_log_mulHeight₁] at hlog
    unfold absoluteLogHeight
    have hnK := finrank_rat_cast_pos K
    have hnL := finrank_rat_cast_pos L
    have hdiv := div_le_div_of_nonneg_right hlog hnL.le
    calc
      Height.logHeight₁ (algebraMap K L x) / (Module.finrank ℚ L : ℝ)
        ≤ (((2 * Module.finrank ℚ L : ℕ) : ℝ) * Height.logHeight₁ x) /
            (Module.finrank ℚ L : ℝ) := hdiv
      _ = 2 * Height.logHeight₁ x := by
          push_cast; field_simp [hnL.ne']
      _ = 2 * (Module.finrank ℚ K : ℝ) *
            (Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)) := by
          field_simp [hnK.ne']

/-! ### Finite-Place Restriction & Siegel Logarithmic Conductor Base Change (`K ⊆ L`) -/

/-- Restriction of a finite place `w : FinitePlace L` to `FinitePlace K` along `[Algebra K L]`. -/
noncomputable def restrictFinitePlace (K : Type*) {L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) : FinitePlace K :=
  FinitePlace.equivHeightOneSpectrum.symm
    ⟨w.maximalIdeal.asIdeal.under (𝓞 K),
      Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal,
      Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot⟩

lemma finitePlace_algebraMap_eq_pow_restrict {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) =
      (restrictFinitePlace K w x) ^
        (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) := by
  let v_spec : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨w.maximalIdeal.asIdeal.under (𝓞 K),
      Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal,
      Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot⟩
  have : w.maximalIdeal.asIdeal.LiesOver v_spec.asIdeal := ⟨rfl⟩
  have hw_eq : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply w
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v_spec w.maximalIdeal x
  rwa [hw_eq] at h

lemma restrictFinitePlace_ramification_mul_inertia_pos (K : Type*) {L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) :
    0 < w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) := by
  let p : Ideal (𝓞 K) := w.maximalIdeal.asIdeal.under (𝓞 K)
  have : p.IsPrime := Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal
  have : w.maximalIdeal.asIdeal.LiesOver p := ⟨rfl⟩
  exact mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

lemma finitePlace_algebraMap_le_one_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) ≤ 1 ↔ restrictFinitePlace K w x ≤ 1 := by
  rw [finitePlace_algebraMap_eq_pow_restrict]
  have hm_pos := restrictFinitePlace_ramification_mul_inertia_pos K w
  have hnn : 0 ≤ restrictFinitePlace K w x := apply_nonneg _ _
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hpow : 1 < (restrictFinitePlace K w x) ^
        (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) :=
      one_lt_pow₀ hgt hm_pos.ne'
    linarith
  · intro h
    exact pow_le_one₀ hnn h

lemma finitePlace_algebraMap_eq_one_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = 1 ↔ restrictFinitePlace K w x = 1 := by
  rw [finitePlace_algebraMap_eq_pow_restrict]
  have hm_pos := restrictFinitePlace_ramification_mul_inertia_pos K w
  exact pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hm_pos.ne'

private lemma primeOver_int_ne_bot {L : Type*} [Field L] [NumberField L]
    {p_Z : Ideal ℤ} [p_Z.IsPrime] (hp_Z : p_Z ≠ ⊥) (Q : p_Z.primesOver (𝓞 L)) :
    Q.1 ≠ ⊥ := by
  intro hbot
  have hover : Q.1.under ℤ = p_Z := Q.2.2.over.symm
  rw [hbot] at hover
  apply hp_Z
  rw [← hover]
  exact Ideal.comap_bot_of_injective (algebraMap ℤ (𝓞 L))
    (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))

/-- All finite places of `L` lying above the rational prime ideal `v.maximalIdeal.asIdeal.under ℤ`. -/
private noncomputable def rationalFiberFinitePlaces (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] (v : FinitePlace K) :
    Finset (FinitePlace L) :=
  let p_Z : Ideal ℤ := v.maximalIdeal.asIdeal.under ℤ
  have : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) v.maximalIdeal.asIdeal
  have hp_Z : p_Z ≠ ⊥ := Ideal.under_ne_bot ℤ v.maximalIdeal.ne_bot
  (Finset.univ : Finset (p_Z.primesOver (𝓞 L))).image fun Q =>
    FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩

/-- Lifted finite-place set `S_L = {w : FinitePlace L | restrictFinitePlace K w ∈ S}`. -/
noncomputable def liftFinitePlaceSet (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) : Finset (FinitePlace L) :=
  (S.biUnion (rationalFiberFinitePlaces L)).filter fun w => restrictFinitePlace K w ∈ S

lemma mem_liftFinitePlaceSet_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) (w : FinitePlace L) :
    w ∈ liftFinitePlaceSet L S ↔ restrictFinitePlace K w ∈ S := by
  simp only [liftFinitePlaceSet, Finset.mem_filter, and_iff_right_iff_imp]
  intro hvS
  refine Finset.mem_biUnion.mpr ⟨restrictFinitePlace K w, hvS, ?_⟩
  let v := restrictFinitePlace K w
  have hv_max :
      v.maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.under (𝓞 K) := by
    dsimp only [v, restrictFinitePlace]
    have h := FinitePlace.equivHeightOneSpectrum.apply_symm_apply
      ⟨w.maximalIdeal.asIdeal.under (𝓞 K),
        Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal,
        Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot⟩
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
  let p_Z : Ideal ℤ := v.maximalIdeal.asIdeal.under ℤ
  have : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) v.maximalIdeal.asIdeal
  have hp_Z : p_Z ≠ ⊥ := Ideal.under_ne_bot ℤ v.maximalIdeal.ne_bot
  have hQ_under : w.maximalIdeal.asIdeal.under ℤ = p_Z := by
    dsimp only [p_Z]
    rw [hv_max]
    have hcomp : algebraMap ℤ (𝓞 L) =
        (algebraMap (𝓞 K) (𝓞 L)).comp (algebraMap ℤ (𝓞 K)) := RingHom.ext_int _ _
    ext z
    simp only [Ideal.under_def, Ideal.mem_comap, hcomp, RingHom.comp_apply]
  let Q : p_Z.primesOver (𝓞 L) :=
    ⟨w.maximalIdeal.asIdeal, ⟨w.maximalIdeal.isPrime, ⟨hQ_under.symm⟩⟩⟩
  refine Finset.mem_image.mpr ⟨Q, Finset.mem_univ Q, ?_⟩
  have hspec :
      (⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩ : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) =
        w.maximalIdeal := by
    ext1; rfl
  rw [hspec]
  exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply w

lemma IsSIntegral.baseChange (L : Type*) {K : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSIntegral S x) :
    IsSIntegral (liftFinitePlaceSet L S) (algebraMap K L x) := by
  intro w hw
  rw [mem_liftFinitePlaceSet_iff] at hw
  exact (finitePlace_algebraMap_le_one_iff w x).mpr (hx (restrictFinitePlace K w) hw)

lemma IsSUnit.baseChange (L : Type*) {K : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSUnit (liftFinitePlaceSet L S) (algebraMap K L x) := by
  refine ⟨(map_ne_zero (algebraMap K L)).mpr hx.1, fun w hw => ?_⟩
  rw [mem_liftFinitePlaceSet_iff] at hw
  exact (finitePlace_algebraMap_eq_one_iff w x).mpr (hx.2 (restrictFinitePlace K w) hw)

/-- **Siegel Logarithmic Conductor Base-Change Bound (`K ⊆ L`)**:
For any extension of number fields `K ⊆ L` (`[Algebra K L]`) and any finite set
`S : Finset (FinitePlace K)`,
`siegelLogConductor (liftFinitePlaceSet L S) ≤ (Module.finrank ℚ K : ℝ) * siegelLogConductor S`.

Crucially, the factor `[K : ℚ]` depends **only on the base field `K`** and is completely
independent of the extension field `L` and `[L : K]`. -/
theorem siegelLogConductor_liftFinitePlaceSet_le (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) :
    siegelLogConductor (liftFinitePlaceSet L S) ≤
      (Module.finrank ℚ K : ℝ) * siegelLogConductor S := by
  have hnK := finrank_rat_cast_pos K
  have hnL := finrank_rat_cast_pos L
  have hlog_nn : ∀ w : FinitePlace L, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    intro w
    refine Real.log_nonneg ?_
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have hfiber_le :
      ∀ v : FinitePlace K,
        (∑ w ∈ rationalFiberFinitePlaces L v,
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
          (Module.finrank ℚ L : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v
    let p_Z : Ideal ℤ := v.maximalIdeal.asIdeal.under ℤ
    have : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) v.maximalIdeal.asIdeal
    have hp_Z : p_Z ≠ ⊥ := Ideal.under_ne_bot ℤ v.maximalIdeal.ne_bot
    have : v.maximalIdeal.asIdeal.LiesOver p_Z := ⟨rfl⟩
    have hv_pow := Ideal.absNorm_pow_inertiaDeg p_Z v.maximalIdeal.asIdeal
    have hv_gt1 : 1 < v.maximalIdeal.asIdeal.absNorm :=
      NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hfv_pos : 0 < v.maximalIdeal.asIdeal.inertiaDeg ℤ :=
      v.maximalIdeal.asIdeal.inertiaDeg_pos ℤ
    have hpZ_ge2 : 2 ≤ p_Z.absNorm := by
      by_contra hlt
      interval_cases h : p_Z.absNorm
      · rw [zero_pow hfv_pos.ne'] at hv_pow; omega
      · rw [one_pow] at hv_pow; omega
    have hpZ_le_v : (p_Z.absNorm : ℝ) ≤ (v.maximalIdeal.asIdeal.absNorm : ℝ) := by
      have hnat : p_Z.absNorm ≤ v.maximalIdeal.asIdeal.absNorm := by
        rw [← hv_pow]
        exact Nat.le_self_pow hfv_pos.ne' p_Z.absNorm
      exact_mod_cast hnat
    have hpZ_pos : (0 : ℝ) < (p_Z.absNorm : ℝ) := by exact_mod_cast (show 0 < p_Z.absNorm by omega)
    let φ : p_Z.primesOver (𝓞 L) → FinitePlace L :=
      fun Q => FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩
    have hsum_im :
        (∑ w ∈ rationalFiberFinitePlaces L v,
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
          ∑ Q : p_Z.primesOver (𝓞 L),
            Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) :=
      by
        have him : ∀ A : Finset (p_Z.primesOver (𝓞 L)),
            (∑ w ∈ A.image φ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
              ∑ Q ∈ A, Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) := by
          intro A
          induction A using Finset.cons_induction with
          | empty => simp
          | cons a B ha ih =>
            rw [Finset.cons_eq_insert, Finset.image_insert, Finset.sum_insert ha]
            by_cases hmem : φ a ∈ B.image φ
            · rw [Finset.insert_eq_of_mem hmem]
              linarith [ih, hlog_nn (φ a)]
            · rw [Finset.sum_insert hmem]
              linarith [ih]
        exact him Finset.univ
    have hφ_norm :
        ∀ Q : p_Z.primesOver (𝓞 L),
          Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) =
            (Q.1.inertiaDeg ℤ : ℝ) * Real.log (p_Z.absNorm : ℝ) := by
      intro Q
      have : Q.1.IsPrime := Q.2.1
      have : Q.1.LiesOver p_Z := Q.2.2
      have hmax : (φ Q).maximalIdeal.asIdeal = Q.1 := by
        dsimp only [φ]
        have h := FinitePlace.equivHeightOneSpectrum.apply_symm_apply
          ⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩
        exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
      rw [hmax, ← Ideal.absNorm_pow_inertiaDeg p_Z Q.1, Nat.cast_pow, Real.log_pow]
    have hsum_f :
        (∑ Q : p_Z.primesOver (𝓞 L), Q.1.inertiaDeg ℤ) ≤ Module.finrank ℚ L := by
      have hri := Ideal.sum_ramification_inertia_eq_finrank p_Z (𝓞 L)
      rw [NumberField.RingOfIntegers.rank L] at hri
      rw [← hri]
      refine Finset.sum_le_sum fun Q _ => ?_
      have : Q.1.IsPrime := Q.2.1
      have : Q.1.LiesOver p_Z := Q.2.2
      exact Nat.le_mul_of_pos_left _ (Q.1.ramificationIdx_pos ℤ)
    calc
      (∑ w ∈ rationalFiberFinitePlaces L v,
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ Q : p_Z.primesOver (𝓞 L),
            Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) := hsum_im
      _ = (∑ Q : p_Z.primesOver (𝓞 L), (Q.1.inertiaDeg ℤ : ℝ)) *
            Real.log (p_Z.absNorm : ℝ) := by
          simp_rw [hφ_norm]
          rw [← Finset.sum_mul]
      _ ≤ (Module.finrank ℚ L : ℝ) * Real.log (p_Z.absNorm : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_f)
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p_Z.absNorm by omega)))
      _ ≤ (Module.finrank ℚ L : ℝ) * Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpZ_pos hpZ_le_v) hnL.le
  have htot_sum :
      (∑ w ∈ liftFinitePlaceSet L S,
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
        (Module.finrank ℚ L : ℝ) *
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    calc
      (∑ w ∈ liftFinitePlaceSet L S,
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ w ∈ S.biUnion (rationalFiberFinitePlaces L),
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => hlog_nn w
      _ ≤ ∑ v ∈ S, ∑ w ∈ rationalFiberFinitePlaces L v,
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
          by
            have hbi : ∀ A : Finset (FinitePlace K),
                (∑ w ∈ A.biUnion (rationalFiberFinitePlaces L),
                    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
                  ∑ v ∈ A, ∑ w ∈ rationalFiberFinitePlaces L v,
                    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
              intro A
              induction A using Finset.cons_induction with
              | empty => simp
              | cons a B ha ih =>
                rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
                have hnn_inter : 0 ≤ ∑ w ∈ rationalFiberFinitePlaces L a ∩ B.biUnion (rationalFiberFinitePlaces L),
                    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
                  Finset.sum_nonneg fun w _ => hlog_nn w
                have hu := Finset.sum_union_inter (s₁ := rationalFiberFinitePlaces L a)
                  (s₂ := B.biUnion (rationalFiberFinitePlaces L))
                  (f := fun w : FinitePlace L => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
                linarith [ih, hnn_inter, hu]
            exact hbi S
      _ ≤ ∑ v ∈ S, (Module.finrank ℚ L : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => hfiber_le v
      _ = (Module.finrank ℚ L : ℝ) *
            (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
          rw [← Finset.mul_sum]
  unfold siegelLogConductor
  calc
    (∑ w ∈ liftFinitePlaceSet L S,
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) / (Module.finrank ℚ L : ℝ)
      ≤ ((Module.finrank ℚ L : ℝ) *
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) /
          (Module.finrank ℚ L : ℝ) :=
        div_le_div_of_nonneg_right htot_sum hnL.le
    _ = ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        mul_div_cancel_left₀ _ hnL.ne'
    _ = (Module.finrank ℚ K : ℝ) *
          ((∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
            (Module.finrank ℚ K : ℝ)) := by
        field_simp [hnK.ne']

/-! ### Sub-Exponential Growth Function `subexpPsi W = W * log (log W) / log W` & Affine Shift -/

/-- Canonical sub-exponential growth exponent `Ψ(W) = W * log (log W) / log W`. -/
noncomputable def subexpPsi (W : ℝ) : ℝ :=
  W * Real.log (Real.log W) / Real.log W

lemma log_sixteen_ge_two : (2 : ℝ) ≤ Real.log 16 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)

lemma half_le_log_log_of_sixteen_le {W : ℝ} (hW : 16 ≤ W) :
    (1 / 2 : ℝ) ≤ Real.log (Real.log W) := by
  have hlog2 : (2 : ℝ) ≤ Real.log W :=
    log_sixteen_ge_two.trans (Real.log_le_log (by norm_num) hW)
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact exp_half_le_two.trans hlog2

lemma two_le_subexpPsi {W : ℝ} (hW : 16 ≤ W) : 2 ≤ subexpPsi W :=
  two_le_W_mul_log_log_div_log hW

lemma subexpPsi_mono {R W : ℝ} (hR : 16 ≤ R) (hRW : R ≤ W) :
    subexpPsi R ≤ subexpPsi W := by
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < W := by linarith
  set t₁ : ℝ := Real.log R
  set t₂ : ℝ := Real.log W
  have ht₁_ge2 : 2 ≤ t₁ := log_sixteen_ge_two.trans (Real.log_le_log (by norm_num) hR)
  have ht₁_le_t₂ : t₁ ≤ t₂ := Real.log_le_log hR_pos hRW
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₂_pos : 0 < t₂ := by linarith
  set u : ℝ := t₂ - t₁
  have hu_nn : 0 ≤ u := sub_nonneg.mpr ht₁_le_t₂
  have hW_eq : W = R * Real.exp u := by
    have h1 : Real.exp t₂ = Real.exp (t₁ + u) := by congr 1; dsimp only [u]; ring
    rw [Real.exp_add, Real.exp_log hR_pos, Real.exp_log hW_pos] at h1
    exact h1
  have ht₂_le : t₂ ≤ t₁ * Real.exp u := by
    calc
      t₂ = t₁ + u := by dsimp only [u]; ring
      _ ≤ t₁ + t₁ * u := by nlinarith only [ht₁_ge2, hu_nn]
      _ = t₁ * (1 + u) := by ring
      _ ≤ t₁ * Real.exp u :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) ht₁_pos.le
  have hdiv_le : R / t₁ ≤ W / t₂ := by
    rw [div_le_div_iff₀ ht₁_pos ht₂_pos, hW_eq]
    have hm := mul_le_mul_of_nonneg_left ht₂_le hR_pos.le
    linarith
  have hlog_le : Real.log t₁ ≤ Real.log t₂ := Real.log_le_log ht₁_pos ht₁_le_t₂
  have hlog_nn : 0 ≤ Real.log t₁ := Real.log_nonneg (by linarith)
  unfold subexpPsi
  have hrw1 : R * Real.log t₁ / t₁ = (R / t₁) * Real.log t₁ := by ring
  have hrw2 : W * Real.log t₂ / t₂ = (W / t₂) * Real.log t₂ := by ring
  change R * Real.log t₁ / t₁ ≤ W * Real.log t₂ / t₂
  rw [hrw1, hrw2]
  exact mul_le_mul hdiv_le hlog_le hlog_nn (div_nonneg hW_pos.le ht₂_pos.le)

lemma subexpPsi_mul_le {W M : ℝ} (hW : 16 ≤ W) (hM : 1 ≤ M) :
    subexpPsi (M * W) ≤ (M * (2 * M + 1)) * subexpPsi W := by
  have hW_pos : 0 < W := by linarith
  have hM_pos : 0 < M := by linarith
  have hMW_pos : 0 < M * W := mul_pos hM_pos hW_pos
  have hlogW_ge2 : 2 ≤ Real.log W := log_sixteen_ge_two.trans (Real.log_le_log (by norm_num) hW)
  have hlogW_pos : 0 < Real.log W := by linarith
  have hW_le_MW : W ≤ M * W := le_mul_of_one_le_left hW_pos.le hM
  have hlogW_le_MW : Real.log W ≤ Real.log (M * W) := Real.log_le_log hW_pos hW_le_MW
  have hlogMW_pos : 0 < Real.log (M * W) := hlogW_pos.trans_le hlogW_le_MW
  have hlogMW_le : Real.log (M * W) ≤ (M + 1) * Real.log W := by
    rw [Real.log_mul hM_pos.ne' hW_pos.ne']
    have hlogM_le : Real.log M ≤ M := by
      rw [Real.log_le_iff_le_exp hM_pos]
      exact self_le_exp M
    nlinarith only [hlogM_le, hlogW_ge2, hM]
  have hloglogMW_le :
      Real.log (Real.log (M * W)) ≤ (2 * M + 1) * Real.log (Real.log W) := by
    have h1 := Real.log_le_log hlogMW_pos hlogMW_le
    rw [Real.log_mul (by linarith) hlogW_pos.ne'] at h1
    have hlogM1 : Real.log (M + 1) ≤ M := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      linarith [Real.add_one_le_exp M]
    have hhalf := half_le_log_log_of_sixteen_le hW
    nlinarith only [h1, hlogM1, hhalf, hM]
  have hdiv_le : (M * W) / Real.log (M * W) ≤ M * (W / Real.log W) := by
    calc
      (M * W) / Real.log (M * W)
        ≤ (M * W) / Real.log W :=
          div_le_div_of_nonneg_left hMW_pos.le hlogW_pos hlogW_le_MW
      _ = M * (W / Real.log W) := mul_div_assoc M W _
  have hloglogMW_nn : 0 ≤ Real.log (Real.log (M * W)) :=
    Real.log_nonneg (by linarith)
  unfold subexpPsi
  calc
    (M * W) * Real.log (Real.log (M * W)) / Real.log (M * W)
      = ((M * W) / Real.log (M * W)) * Real.log (Real.log (M * W)) := by ring
    _ ≤ (M * (W / Real.log W)) * ((2 * M + 1) * Real.log (Real.log W)) :=
        mul_le_mul hdiv_le hloglogMW_le hloglogMW_nn (by positivity)
    _ = (M * (2 * M + 1)) * (W * Real.log (Real.log W) / Real.log W) := by ring

/-- **Affine Shift Bound for `subexpPsi`**:
Whenever `R ≤ A * W + B` with `0 ≤ A` and `0 ≤ B`, setting `R₀ = max R 16` and `W₀ = max W 16`,
`subexpPsi R₀ ≤ ((A + B + 1) * (2 * (A + B + 1) + 1)) * subexpPsi W₀`. -/
lemma subexpPsi_affine_le {R W A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : R ≤ A * W + B) :
    subexpPsi (max R 16) ≤
      ((A + B + 1) * (2 * (A + B + 1) + 1)) * subexpPsi (max W 16) := by
  set R₀ : ℝ := max R 16
  set W₀ : ℝ := max W 16
  set M : ℝ := A + B + 1
  have hR₀_ge16 : 16 ≤ R₀ := le_max_right _ _
  have hW₀_ge16 : 16 ≤ W₀ := le_max_right _ _
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith
  have hR₀_le : R₀ ≤ M * W₀ := by
    refine max_le ?_ ?_
    · have hW_le : W ≤ W₀ := le_max_left _ _
      calc
        R ≤ A * W + B := hR
        _ ≤ A * W₀ + B * 1 := add_le_add (mul_le_mul_of_nonneg_left hW_le hA) (by linarith)
        _ ≤ A * W₀ + B * W₀ + 1 * W₀ := by nlinarith only [hA, hB, hW₀_ge16]
        _ = M * W₀ := by dsimp only [M]; ring
    · nlinarith only [hW₀_ge16, hM_ge1]
  exact (subexpPsi_mono hR₀_ge16 hR₀_le).trans (subexpPsi_mul_le hW₀_ge16 hM_ge1)


/-! ## Section 2: Multipunctured Projective Line `ℙ¹ \ D` (`|D| ≥ 3`) — Sub-Exponential Siegel Bounds -/

/-- **Three-Puncture Cross-Ratio Field-Uniform Sub-Exponential Height Bound**:
Across all algebraic number fields `K` with `[K : ℚ] ≤ d_max`, for any three pairwise distinct
punctures `α₁, α₂, α₃ ∈ K`, any finite set of places `S : Finset (FinitePlace K)`, and any
`x ∈ K \ {α₁, α₂, α₃}` whose puncture ratios `(x - α₁) / (x - α₃)` and `(x - α₂) / (x - α₃)` are
`S`-units, `absoluteLogHeight x` is bounded explicitly and sub-exponentially in
`siegelLogConductor S` with polynomial dependence on `|discr K|` and the puncture heights. -/
theorem cross_ratio_three_punctures_height_bound (d_max : ℕ)
    {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K ≤ d_max)
    {α₁ α₂ α₃ : K} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) (h31 : α₃ ≠ α₁)
    (S : Finset (FinitePlace K)) {x : K}
    (hx1 : x ≠ α₁) (hx2 : x ≠ α₂) (hx3 : x ≠ α₃)
    (hu13 : IsSUnit S ((x - α₁) / (x - α₃)))
    (hu23 : IsSUnit S ((x - α₂) / (x - α₃))) :
    let C := uniformAbcConst d_max
    let H_α := absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight α₃
    let W₀ := max (siegelLogConductor S) 16
    absoluteLogHeight x ≤
      5 + 4 * H_α +
        |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) *
          Real.exp (C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) := by
  intro C H_α W₀
  have hd21 : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd23 : α₂ - α₃ ≠ 0 := sub_ne_zero.mpr h23
  have hd13 : α₁ - α₃ ≠ 0 := sub_ne_zero.mpr h31.symm
  have hd31 : α₃ - α₁ ≠ 0 := sub_ne_zero.mpr h31
  have hdx1 : x - α₁ ≠ 0 := sub_ne_zero.mpr hx1
  have hdx2 : x - α₂ ≠ 0 := sub_ne_zero.mpr hx2
  have hdx3 : x - α₃ ≠ 0 := sub_ne_zero.mpr hx3
  let r₁ : K := (x - α₁) / (x - α₃)
  let r₂ : K := (x - α₂) / (x - α₃)
  let u : K := r₁ * ((α₂ - α₃) / (α₂ - α₁))
  have hr₁_ne : r₁ ≠ 0 := div_ne_zero hdx1 hdx3
  have hr₂_ne : r₂ ≠ 0 := div_ne_zero hdx2 hdx3
  have hu0 : u ≠ 0 := mul_ne_zero hr₁_ne (div_ne_zero hd23 hd21)
  have h1_sub_u : 1 - u = -(r₂ * ((α₁ - α₃) / (α₂ - α₁))) := by
    dsimp only [u, r₁, r₂]
    field_simp [hdx3, hd21]
    ring
  have h1u_ne : 1 - u ≠ 0 := by
    rw [h1_sub_u]
    exact neg_ne_zero.mpr (mul_ne_zero hr₂_ne (div_ne_zero hd13 hd21))
  have hu1 : u ≠ 1 := fun h => h1u_ne (by rw [h, sub_self])
  -- Enlarge `S` by the unit supports of `α₂ - α₃`, `α₂ - α₁`, `α₁ - α₃`
  let S₂₃ := sUnitSupport (α₂ - α₃) hd23
  let S₂₁ := sUnitSupport (α₂ - α₁) hd21
  let S₁₃ := sUnitSupport (α₁ - α₃) hd13
  let S_tot := S ∪ (S₂₃ ∪ (S₂₁ ∪ S₁₃))
  have hsub_S : S ⊆ S_tot := Finset.subset_union_left
  have hsub_23 : S₂₃ ⊆ S_tot :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hsub_21 : S₂₁ ⊆ S_tot :=
    (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have hsub_13 : S₁₃ ⊆ S_tot :=
    (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right
  have hu_unit : IsSUnit S_tot u :=
    (hu13.mono hsub_S).mul
      (((isSUnit_sUnitSupport hd23).mono hsub_23).div ((isSUnit_sUnitSupport hd21).mono hsub_21))
  have h1u_unit : IsSUnit S_tot (1 - u) := by
    rw [h1_sub_u]
    exact ((hu23.mono hsub_S).mul
      (((isSUnit_sUnitSupport hd13).mono hsub_13).div
        ((isSUnit_sUnitSupport hd21).mono hsub_21))).neg
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hHα_nn : 0 ≤ H_α := by
    dsimp only [H_α]
    linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂,
      absoluteLogHeight_nonneg α₃]
  have hrad_u : logarithmicRadical u ≤ 1 * siegelLogConductor S + (6 + 8 * H_α) := by
    have h1 := logarithmicRadical_le_siegelLogConductor hu0 hu1 hu_unit h1u_unit
    have hc1 := siegelLogConductor_union_le S (S₂₃ ∪ (S₂₁ ∪ S₁₃))
    have hc2 := siegelLogConductor_union_le S₂₃ (S₂₁ ∪ S₁₃)
    have hc3 := siegelLogConductor_union_le S₂₁ S₁₃
    have hb23 := siegelLogConductor_sUnitSupport_le hd23
    have hb21 := siegelLogConductor_sUnitSupport_le hd21
    have hb13 := siegelLogConductor_sUnitSupport_le hd13
    have hs23 := absoluteLogHeight_sub_le α₂ α₃
    have hs21 := absoluteLogHeight_sub_le α₂ α₁
    have hs13 := absoluteLogHeight_sub_le α₁ α₃
    dsimp only [H_α] at hHα_nn ⊢
    linarith
  have hpsi_u :
      subexpPsi (max (logarithmicRadical u) 16) ≤
        ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀ := by
    have hrad_u' : logarithmicRadical u ≤ 1 * siegelLogConductor S + (18 + 16 * H_α) := by
      linarith
    have haff := subexpPsi_affine_le (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 18 + 16 * H_α)
      hrad_u'
    have hsum_eq : (1 : ℝ) + (18 + 16 * H_α) + 1 = 20 + 16 * H_α := by ring
    rwa [hsum_eq] at haff
  -- Apply `uniform_number_field_abc_discriminant_polynomial` to `u`
  have habc := uniform_number_field_abc_discriminant_polynomial d_max hdeg hu0 hu1
  dsimp only at habc
  have hC_pos : 0 < C := uniformAbcConst_pos d_max
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hpow_nn : 0 ≤ |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) :=
    Real.rpow_nonneg (zero_le_one.trans hdiscr_ge1) _
  have hu_bound :
      absoluteLogHeight u ≤
        |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) *
          Real.exp (C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) := by
    have hexp_le :
        Real.exp (C * (max (logarithmicRadical u) 16 *
            Real.log (Real.log (max (logarithmicRadical u) 16)) /
            Real.log (max (logarithmicRadical u) 16))) ≤
          Real.exp (C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hpsi_u hC_pos.le
      have hrw : C * (((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) =
          C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀ := by ring
      rw [hrw] at hm
      exact hm
    exact habc.trans (mul_le_mul_of_nonneg_left hexp_le hpow_nn)
  -- Recover `x = α₃ + (α₃ - α₁) / (r₁ - 1)` where `r₁ = u * ((α₂ - α₁) / (α₂ - α₃))`
  have hr₁_eq : r₁ = u * ((α₂ - α₁) / (α₂ - α₃)) := by
    dsimp only [u]; field_simp [hd23, hd21]
  have hr₁_sub : r₁ - 1 = (α₃ - α₁) / (x - α₃) := by
    dsimp only [r₁]; field_simp [hdx3]; ring
  have hr₁_sub_ne : r₁ - 1 ≠ 0 := by
    rw [hr₁_sub]; exact div_ne_zero hd31 hdx3
  have hx_rec : x = α₃ + (α₃ - α₁) / (r₁ - 1) := by
    rw [hr₁_sub]
    field_simp [hd31, hdx3]
    ring
  have hx_h : absoluteLogHeight x ≤ 5 + 4 * H_α + absoluteLogHeight u := by
    have h1 : absoluteLogHeight x ≤
        Real.log 2 + absoluteLogHeight α₃ + absoluteLogHeight ((α₃ - α₁) / (r₁ - 1)) := by
      rw [hx_rec]; exact absoluteLogHeight_add_le _ _
    have h2 := absoluteLogHeight_div_le (α₃ - α₁) (r₁ - 1)
    have h3 : absoluteLogHeight (r₁ - 1) ≤ Real.log 2 + absoluteLogHeight r₁ := by
      have hs := absoluteLogHeight_sub_le r₁ 1
      rwa [absoluteLogHeight_one, add_zero] at hs
    have h4 : absoluteLogHeight r₁ ≤
        absoluteLogHeight u + absoluteLogHeight (α₂ - α₁) + absoluteLogHeight (α₂ - α₃) := by
      rw [hr₁_eq]
      linarith [absoluteLogHeight_mul_le u ((α₂ - α₁) / (α₂ - α₃)),
        absoluteLogHeight_div_le (α₂ - α₁) (α₂ - α₃)]
    have hs31 := absoluteLogHeight_sub_le α₃ α₁
    have hs21 := absoluteLogHeight_sub_le α₂ α₁
    have hs23 := absoluteLogHeight_sub_le α₂ α₃
    dsimp only [H_α]
    linarith [h1, h2, h3, h4, hs31, hs21, hs23, hlog2_le1,
      absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂, absoluteLogHeight_nonneg α₃]
  linarith [hx_h, hu_bound]

/-- **Field-Uniform Sub-Exponential Siegel Theorem on `ℙ¹ \ {α₁, α₂, α₃}`**:
For every degree bound `d_max : ℕ`, every algebraic number field `K` with `[K : ℚ] ≤ d_max`, any
three distinct punctures `α₁, α₂, α₃ ∈ K`, any finite set of places `S`, and any `S`-integral
`x ∈ K` such that `(x - α₁) * (x - α₂) * (x - α₃)` is an `S`-unit, `absoluteLogHeight x` is
bounded sub-exponentially in `siegelLogConductor S` with explicit constants depending **only on
`d_max`**, polynomial dependence on `|discr K|`, and zero dependence on `h_K` or `R_K`. -/
theorem multipunctured_p1_split_field_uniform_subexponential (d_max : ℕ)
    {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K ≤ d_max)
    {α₁ α₂ α₃ : K} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) (h31 : α₃ ≠ α₁)
    (S : Finset (FinitePlace K))
    (hα₁_int : IsSIntegral S α₁) (hα₂_int : IsSIntegral S α₂) (hα₃_int : IsSIntegral S α₃)
    {x : K} (hx_int : IsSIntegral S x)
    (hprod_unit : IsSUnit S ((x - α₁) * (x - α₂) * (x - α₃))) :
    let C := uniformAbcConst d_max
    let H_α := absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight α₃
    let W₀ := max (siegelLogConductor S) 16
    absoluteLogHeight x ≤
      5 + 4 * H_α +
        |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) *
          Real.exp (C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) := by
  obtain ⟨hu12, hu3⟩ := IsSUnit.of_mul_isSUnit
    ((hx_int.sub hα₁_int).mul (hx_int.sub hα₂_int)) (hx_int.sub hα₃_int) hprod_unit
  obtain ⟨hu1, hu2⟩ := IsSUnit.of_mul_isSUnit (hx_int.sub hα₁_int) (hx_int.sub hα₂_int) hu12
  have hx1 : x ≠ α₁ := fun h => hu1.1 (by rw [h, sub_self])
  have hx2 : x ≠ α₂ := fun h => hu2.1 (by rw [h, sub_self])
  have hx3 : x ≠ α₃ := fun h => hu3.1 (by rw [h, sub_self])
  exact cross_ratio_three_punctures_height_bound d_max hdeg h12 h23 h31 S hx1 hx2 hx3
    (hu1.div hu3) (hu2.div hu3)


/-! ### Splitting-Field Infrastructure, Polynomial Coefficient Bad Places & Root `S`-Integrality -/

lemma charZero_of_ringHom {K L : Type*} [Field K] [CharZero K] [Field L] (φ : K →+* L) :
    CharZero L :=
  ⟨fun _ _ h => Nat.cast_injective (R := K) (φ.injective (by simpa only [map_natCast] using h))⟩

lemma absoluteLogHeight_natCast_le {K : Type*} [Field K] [NumberField K] (m : ℕ) :
    absoluteLogHeight (m : K) ≤ Real.log (m : ℝ) := by
  have heq : (m : K) = ∑ _i ∈ Finset.range m, (1 : K) := by simp
  rw [heq]
  have hsum := absoluteLogHeight_finset_sum_le (Finset.range m) (fun _ => (1 : K))
  simpa only [Finset.card_range, absoluteLogHeight_one, Finset.sum_const_zero, add_zero] using hsum

lemma multiset_map_prod_eq_finset_prod {α β : Type*} [DecidableEq α] [CommMonoid β]
    {s : Multiset α} (hs : s.Nodup) (f : α → β) :
    (s.map f).prod = ∏ a ∈ s.toFinset, f a := by
  change (s.map f).prod = (s.toFinset.val.map f).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hs]

lemma multiset_toFinset_card_of_nodup {α : Type*} [DecidableEq α]
    {s : Multiset α} (hs : s.Nodup) :
    s.toFinset.card = s.card := by
  change Multiset.card s.toFinset.val = Multiset.card s
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hs]

lemma multiset_erase_toFinset_of_nodup {α : Type*} [DecidableEq α]
    {s : Multiset α} (hs : s.Nodup) (a : α) :
    (s.erase a).toFinset = s.toFinset.erase a := by
  ext x
  simp only [Multiset.mem_toFinset, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa
    have hcnt : Multiset.count x (s.erase x) = 0 := by
      have hle : Multiset.count x s ≤ 1 := Multiset.nodup_iff_count_le_one.mp hs x
      rw [Multiset.count_erase_self]
      omega
    simp [Multiset.count_eq_zero.mp hcnt]
  · simp [hxa, Multiset.mem_erase_of_ne hxa]

lemma finitePlace_finset_sum_le {K ι : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (I : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ I, v (f i) ≤ B) :
    v (∑ i ∈ I, f i) ≤ B := by
  induction I using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    exact hB
  | cons a T ha ih =>
    rw [Finset.sum_cons]
    exact (FinitePlace.add_le v (f a) (∑ b ∈ T, f b)).trans
      (max_le (hf a (Finset.mem_cons_self a T))
        (ih fun b hb => hf b (Finset.mem_cons_of_mem hb)))

/-- **Ultrametric Root `S`-Integrality Criterion**:
If `P : L[X]` has `1 ≤ P.natDegree`, `IsSUnit S P.leadingCoeff`, and `S`-integral lower
coefficients (`∀ i < P.natDegree, IsSIntegral S (P.coeff i)`), then every root `α ∈ L` of `P`
is `S`-integral (`IsSIntegral S α`). -/
lemma isSIntegral_root_of_leadingCoeff_unit {L : Type*} [Field L] [NumberField L]
    {S : Finset (FinitePlace L)} {P : L[X]} (hm : 1 ≤ P.natDegree)
    (hlc : IsSUnit S P.leadingCoeff)
    (hcoeff : ∀ i < P.natDegree, IsSIntegral S (P.coeff i))
    {α : L} (hroot : P.eval α = 0) :
    IsSIntegral S α := by
  intro w hw
  by_contra hgt
  push Not at hgt
  have hpos : 0 < w α := zero_lt_one.trans hgt
  set m : ℕ := P.natDegree
  have heval :
      (∑ i ∈ Finset.range m, P.coeff i * α ^ i) + P.leadingCoeff * α ^ m = 0 := by
    have h1 := P.eval_eq_sum_range α
    rw [hroot] at h1
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at h1
    exact h1.symm
  have hlc_pow : P.leadingCoeff * α ^ m = -(∑ i ∈ Finset.range m, P.coeff i * α ^ i) :=
    eq_neg_of_add_eq_zero_right heval
  have hlhs : w (P.leadingCoeff * α ^ m) = (w α) ^ m := by
    rw [map_mul, map_pow, hlc.2 w hw, one_mul]
  have hrhs : w (-(∑ i ∈ Finset.range m, P.coeff i * α ^ i)) ≤ (w α) ^ (m - 1) := by
    rw [map_neg_eq_map]
    refine finitePlace_finset_sum_le w (Finset.range m) (fun i => P.coeff i * α ^ i)
      (pow_nonneg hpos.le _) fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hi_le : i ≤ m - 1 := Nat.le_sub_one_of_lt hi_lt
    calc
      w (P.coeff i * α ^ i) = w (P.coeff i) * (w α) ^ i := by rw [map_mul, map_pow]
      _ ≤ 1 * (w α) ^ (m - 1) :=
          mul_le_mul (hcoeff i hi_lt w hw) (pow_le_pow_right₀ hgt.le hi_le)
            (pow_nonneg hpos.le i) zero_le_one
      _ = (w α) ^ (m - 1) := one_mul _
  have hlt_pow : (w α) ^ (m - 1) < (w α) ^ m := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_rhs => rw [hm_eq, pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hpos _) hgt
  rw [hlc_pow] at hlhs
  linarith

/-- Finite set of finite places where any nonzero coefficient of `P : K[X]` fails to be a unit.
Depends **only on `P`** (completely independent of `S` and of solutions). -/
noncomputable def polyCoeffBadPlaces {K : Type*} [Field K] [NumberField K] (P : K[X]) :
    Finset (FinitePlace K) :=
  (Finset.range (P.natDegree + 1)).biUnion fun i =>
    if h : P.coeff i = 0 then ∅ else sUnitSupport (P.coeff i) h

lemma isSUnit_leadingCoeff_polyCoeffBadPlaces {K : Type*} [Field K] [NumberField K]
    {P : K[X]} (hP : P ≠ 0) :
    IsSUnit (polyCoeffBadPlaces P) P.leadingCoeff := by
  have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hsub : sUnitSupport (P.coeff P.natDegree) hlc ⊆ polyCoeffBadPlaces P := by
    intro v hv
    unfold polyCoeffBadPlaces
    refine Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    simp only [*, ↓reduceDIte]
  rw [← Polynomial.coeff_natDegree]
  exact (isSUnit_sUnitSupport hlc).mono hsub

lemma isSIntegral_coeff_polyCoeffBadPlaces {K : Type*} [Field K] [NumberField K]
    (P : K[X]) (i : ℕ) :
    IsSIntegral (polyCoeffBadPlaces P) (P.coeff i) := by
  by_cases hi : i < P.natDegree + 1
  · by_cases hc : P.coeff i = 0
    · rw [hc]; exact IsSIntegral.zero _
    · have hsub : sUnitSupport (P.coeff i) hc ⊆ polyCoeffBadPlaces P := by
        intro v hv
        unfold polyCoeffBadPlaces
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
        simp only [*, ↓reduceDIte]
      exact ((isSUnit_sUnitSupport hc).mono hsub).isSIntegral
  · have hgt : P.natDegree < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    exact IsSIntegral.zero _

/-- **Unconditional Sub-Exponential Siegel Theorem on `ℙ¹ \ D` (`3 ≤ D.natDegree`)**:
For every algebraic number field `K` and every separable polynomial `D : K[X]` with
`3 ≤ D.natDegree`, there exist explicit positive constants `C₀, C₁ > 0` (depending only on `K`
and `D`, completely independent of the finite set of places `S` and of `x`) such that for every
finite set `S : Finset (FinitePlace K)` and every `S`-integral point `x ∈ K` whose evaluation
`D.eval x` is an `S`-unit,
`absoluteLogHeight x ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem multipunctured_p1_siegel_subexponential
    {K : Type*} [Field K] [NumberField K]
    (D : K[X]) (hsep : D.Separable) (hdeg : 3 ≤ D.natDegree) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : K),
        IsSIntegral S x →
        IsSUnit S (D.eval x) →
        let W₀ := max (siegelLogConductor S) 16
        absoluteLogHeight x ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let L := D.SplittingField
  have : CharZero L := charZero_of_ringHom (algebraMap K L)
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := {}
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  let φ : K →+* L := algebraMap K L
  let D_L : L[X] := D.map φ
  have hdeg_L : D_L.natDegree = D.natDegree := D.natDegree_map_eq_of_injective φ.injective
  have hDL0 : D_L ≠ 0 := by
    intro h; have := congrArg Polynomial.natDegree h
    rw [hdeg_L, Polynomial.natDegree_zero] at this; omega
  have hsp : D_L.Splits := Polynomial.SplittingField.splits D
  have hsep_L : D_L.Separable := hsep.map
  have hnodup : D_L.roots.Nodup := Polynomial.nodup_roots hsep_L
  let R : Finset L := D_L.roots.toFinset
  have hcard_R : R.card = D.natDegree := by
    rw [multiset_toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hcard3 : 3 ≤ R.card := by omega
  obtain ⟨T, hTR, hT_card⟩ := Finset.le_card_iff_exists_subset_card.mp hcard3
  obtain ⟨α₁, α₂, α₃, h12, h13, h23, hT_eq⟩ := Finset.card_eq_three.mp hT_card
  have hα₁_R : α₁ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₂_R : α₂ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₃_R : α₃ ∈ R := hTR (by rw [hT_eq]; simp)
  let S_D : Finset (FinitePlace K) := polyCoeffBadPlaces D
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_L : ℝ := (Module.finrank ℚ L : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnL_pos : 0 < n_L := finrank_rat_cast_pos L
  let B_D : ℝ := n_K * siegelLogConductor S_D
  have hBD_nn : 0 ≤ B_D := mul_nonneg hnK_pos.le (siegelLogConductor_nonneg S_D)
  let M_aff : ℝ := (n_K + B_D + 1) * (2 * (n_K + B_D + 1) + 1)
  have hMaff_pos : 0 < M_aff := by
    dsimp only [M_aff]; nlinarith only [hnK_pos, hBD_nn]
  let C_L : ℝ := uniformAbcConst (Module.finrank ℚ L)
  have hCL_pos : 0 < C_L := uniformAbcConst_pos (Module.finrank ℚ L)
  let H_α : ℝ := absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight α₃
  have hHα_nn : 0 ≤ H_α := by
    dsimp only [H_α]
    linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂,
      absoluteLogHeight_nonneg α₃]
  let D_fac : ℝ := |(NumberField.discr L : ℝ)| ^ (C_L / n_L)
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDfac_pos : 0 < D_fac := Real.rpow_pos_of_pos (zero_lt_one.trans_le hdiscr_ge1) _
  let C₀ : ℝ := 2 * n_L * (5 + 4 * H_α + D_fac)
  let C₁ : ℝ := C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * M_aff
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]; nlinarith only [hnL_pos, hHα_nn, hDfac_pos]
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    have h20 : 0 < (20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1) := by nlinarith only [hHα_nn]
    exact mul_pos (mul_pos hCL_pos h20) hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S x hx_int hDx_unit => ?_⟩
  intro W₀
  let S' : Finset (FinitePlace K) := S ∪ S_D
  let S_L : Finset (FinitePlace L) := liftFinitePlaceSet L S'
  have hsub_S : S ⊆ S' := Finset.subset_union_left
  have hsub_SD : S_D ⊆ S' := Finset.subset_union_right
  have hlc_L : IsSUnit S_L D_L.leadingCoeff := by
    have hlc_eq : D_L.leadingCoeff = φ D.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective φ.injective D
    rw [hlc_eq]
    exact ((isSUnit_leadingCoeff_polyCoeffBadPlaces hD0).mono hsub_SD).baseChange L
  have hcoeff_L : ∀ i < D_L.natDegree, IsSIntegral S_L (D_L.coeff i) := by
    intro i _
    rw [Polynomial.coeff_map]
    exact ((isSIntegral_coeff_polyCoeffBadPlaces D i).mono hsub_SD).baseChange L
  have hroot_int : ∀ a ∈ R, IsSIntegral S_L a := by
    intro a ha
    have ha_root : D_L.eval a = 0 :=
      (Polynomial.mem_roots hDL0).mp (Multiset.mem_toFinset.mp ha)
    exact isSIntegral_root_of_leadingCoeff_unit (by omega) hlc_L hcoeff_L ha_root
  let x_L : L := φ x
  have hxL_int : IsSIntegral S_L x_L := (hx_int.mono hsub_S).baseChange L
  have heval_L :
      φ (D.eval x) = D_L.leadingCoeff * ∏ a ∈ R, (x_L - a) := by
    have h1 : φ (D.eval x) = D_L.eval x_L := by
      dsimp only [D_L, x_L]
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
    rw [h1, hsp.eval_eq_prod_roots x_L, multiset_map_prod_eq_finset_prod hnodup]
  have hprod_R_unit : IsSUnit S_L (∏ a ∈ R, (x_L - a)) := by
    have hDxL_unit : IsSUnit S_L (φ (D.eval x)) := (hDx_unit.mono hsub_S).baseChange L
    rw [heval_L] at hDxL_unit
    have hdiv := hDxL_unit.div hlc_L
    have hrw : D_L.leadingCoeff * (∏ a ∈ R, (x_L - a)) / D_L.leadingCoeff =
        ∏ a ∈ R, (x_L - a) := mul_div_cancel_left₀ _ hlc_L.1
    rwa [hrw] at hdiv
  have hfac_unit : ∀ a ∈ R, IsSUnit S_L (x_L - a) :=
    IsSUnit.of_finset_prod_isSUnit (fun a ha => hxL_int.sub (hroot_int a ha)) hprod_R_unit
  have h3_unit : IsSUnit S_L ((x_L - α₁) * (x_L - α₂) * (x_L - α₃)) :=
    ((hfac_unit α₁ hα₁_R).mul (hfac_unit α₂ hα₂_R)).mul (hfac_unit α₃ hα₃_R)
  have hbound_L := multipunctured_p1_split_field_uniform_subexponential
    (Module.finrank ℚ L) le_rfl h12 h23 h13.symm S_L
    (hroot_int α₁ hα₁_R) (hroot_int α₂ hα₂_R) (hroot_int α₃ hα₃_R) hxL_int h3_unit
  dsimp only at hbound_L
  have hcond_L : siegelLogConductor S_L ≤ n_K * siegelLogConductor S + B_D := by
    have h1 := siegelLogConductor_liftFinitePlaceSet_le L S'
    have h2 := siegelLogConductor_union_le S S_D
    have hm := mul_le_mul_of_nonneg_left h2 hnK_pos.le
    dsimp only [B_D, n_K] at *
    linarith
  have hpsi_L :
      subexpPsi (max (siegelLogConductor S_L) 16) ≤ M_aff * subexpPsi W₀ :=
    subexpPsi_affine_le hnK_pos.le hBD_nn hcond_L
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi_ge2 : 2 ≤ subexpPsi W₀ := two_le_subexpPsi (le_max_right _ _)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have hexp_L_le :
      Real.exp (C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) *
          subexpPsi (max (siegelLogConductor S_L) 16)) ≤
        Real.exp (C₁ * subexpPsi W₀) := by
    apply Real.exp_le_exp.mpr
    have hcoef_pos : 0 ≤ C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) := by
      have h20 : 0 ≤ (20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1) := by nlinarith only [hHα_nn]
      exact mul_nonneg hCL_pos.le h20
    have hm := mul_le_mul_of_nonneg_left hpsi_L hcoef_pos
    dsimp only [C₁]
    linarith
  have hxL_le :
      absoluteLogHeight x_L ≤ (5 + 4 * H_α + D_fac) * Real.exp (C₁ * subexpPsi W₀) := by
    have h1 :
        5 + 4 * H_α + D_fac *
            Real.exp (C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) *
              subexpPsi (max (siegelLogConductor S_L) 16)) ≤
          (5 + 4 * H_α) * Real.exp (C₁ * subexpPsi W₀) +
            D_fac * Real.exp (C₁ * subexpPsi W₀) := by
      have ha : 5 + 4 * H_α ≤ (5 + 4 * H_α) * Real.exp (C₁ * subexpPsi W₀) :=
        le_mul_of_one_le_right (by linarith) hexp_ge1
      have hb :
          D_fac * Real.exp (C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) *
              subexpPsi (max (siegelLogConductor S_L) 16)) ≤
            D_fac * Real.exp (C₁ * subexpPsi W₀) :=
        mul_le_mul_of_nonneg_left hexp_L_le hDfac_pos.le
      linarith
    calc
      absoluteLogHeight x_L
        ≤ (5 + 4 * H_α) * Real.exp (C₁ * subexpPsi W₀) +
            D_fac * Real.exp (C₁ * subexpPsi W₀) := hbound_L.trans h1
      _ = (5 + 4 * H_α + D_fac) * Real.exp (C₁ * subexpPsi W₀) := by ring
  calc
    absoluteLogHeight x
      ≤ 2 * n_L * absoluteLogHeight x_L := absoluteLogHeight_le_baseChange x
    _ ≤ 2 * n_L * ((5 + 4 * H_α + D_fac) * Real.exp (C₁ * subexpPsi W₀)) :=
        mul_le_mul_of_nonneg_left hxL_le (by positivity)
    _ = C₀ * Real.exp (C₁ * subexpPsi W₀) := by dsimp only [C₀]; ring


/-! ## Section 3: Thue–Mahler Equations — Sub-Exponential Height Bounds over Number Fields

Improves Győry–Le Fourn (*Acta Arithmetica* 214, 2024, Theorem D, p. 318) from exponential
dependence on `siegelLogConductor S` to sub-exponential `exp (C₁ * subexpPsi W₀)` across
arbitrary algebraic number fields `K`, with polynomial dependence on `|discr K|` in the split
field-uniform regime. -/

/-- Binary homogenization `F_hom(x, y) = ∑_{i=0}^{deg F} c_i x^i y^{deg F - i}` of a univariate
polynomial `F`. -/
noncomputable def homogenizeEval {R : Type*} [CommSemiring R] (F : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * x ^ i * y ^ (F.natDegree - i)

lemma map_homogenizeEval {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (F : K[X]) (x y : K) :
    φ (homogenizeEval F x y) = homogenizeEval (F.map φ) (φ x) (φ y) := by
  unfold homogenizeEval
  rw [F.natDegree_map_eq_of_injective φ.injective, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, map_mul, map_mul, map_pow, map_pow]

/-- Exact linear-factor decomposition of `homogenizeEval F x y` over any field where `F` is
separable and splits (`F ≠ 0`), valid for **all** `(x, y)` including `y = 0`. -/
lemma homogenizeEval_eq_leadingCoeff_mul_prod_roots {L : Type*} [Field L]
    {F : L[X]} (_hF0 : F ≠ 0) (hsp : F.Splits) (hsep : F.Separable) (x y : L) :
    homogenizeEval F x y =
      F.leadingCoeff * ∏ a ∈ F.roots.toFinset, (x - a * y) := by
  have hnodup : F.roots.Nodup := Polynomial.nodup_roots hsep
  let R : Finset L := F.roots.toFinset
  have hcard : R.card = F.natDegree := by
    dsimp only [R]
    rw [multiset_toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots]
  by_cases hy : y = 0
  · subst hy
    have hrhs : F.leadingCoeff * ∏ a ∈ R, (x - a * 0) = F.leadingCoeff * x ^ F.natDegree := by
      simp [hcard]
    rw [hrhs]
    unfold homogenizeEval
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree]
    have hzero : ∑ i ∈ Finset.range F.natDegree, F.coeff i * x ^ i * (0 : L) ^ (F.natDegree - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : i < F.natDegree := Finset.mem_range.mp hi
      rw [zero_pow (by omega), mul_zero]
    rw [hzero, zero_add]
  · have hlhs : homogenizeEval F x y = y ^ F.natDegree * F.eval (x / y) := by
      unfold homogenizeEval
      rw [F.eval_eq_sum_range (x / y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ F.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hy_pow : y ^ F.natDegree = y ^ i * y ^ (F.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      have hyi_ne : y ^ i ≠ 0 := pow_ne_zero i hy
      rw [div_pow, hy_pow]
      field_simp [hyi_ne]
    rw [hlhs, hsp.eval_eq_prod_roots (x / y), multiset_map_prod_eq_finset_prod hnodup]
    change y ^ F.natDegree * (F.leadingCoeff * ∏ a ∈ R, (x / y - a)) =
      F.leadingCoeff * ∏ a ∈ R, (x - a * y)
    have hprod_y : y ^ F.natDegree * ∏ a ∈ R, (x / y - a) = ∏ a ∈ R, (x - a * y) := by
      have hy_card : y ^ F.natDegree = ∏ _a ∈ R, y := by simp [hcard]
      rw [hy_card, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      field_simp [hy]
    calc
      y ^ F.natDegree * (F.leadingCoeff * ∏ a ∈ R, (x / y - a))
        = F.leadingCoeff * (y ^ F.natDegree * ∏ a ∈ R, (x / y - a)) := by ring
      _ = F.leadingCoeff * ∏ a ∈ R, (x - a * y) := by rw [hprod_y]

/-- **Siegel's Three-Linear-Form Ratio Height Bound**:
Given three distinct slopes `α₁, α₂, α₃ ∈ L` (`[L : ℚ] ≤ d_max`) and `(X, Y) ∈ L × L` such that
`L_k = X - α_k * Y` (`k = 1, 2, 3`) are `S`-units, bounds `absoluteLogHeight (L₁ / L₃)`
sub-exponentially in `siegelLogConductor S` via the 3-term identity
`(α₂ - α₃) L₁ + (α₃ - α₁) L₂ + (α₁ - α₂) L₃ = 0`. -/
theorem siegel_three_linear_forms_ratio_bound (d_max : ℕ)
    {L : Type*} [Field L] [NumberField L] (hdeg : Module.finrank ℚ L ≤ d_max)
    {α₁ α₂ α₃ : L} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) (h31 : α₃ ≠ α₁)
    (S : Finset (FinitePlace L)) {X Y : L}
    (hu1 : IsSUnit S (X - α₁ * Y))
    (hu2 : IsSUnit S (X - α₂ * Y))
    (hu3 : IsSUnit S (X - α₃ * Y)) :
    let C := uniformAbcConst d_max
    let H_α := absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight α₃
    let W₀ := max (siegelLogConductor S) 16
    absoluteLogHeight ((X - α₁ * Y) / (X - α₃ * Y)) ≤
      2 + 2 * H_α +
        |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
          Real.exp (C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) := by
  intro C H_α W₀
  have hd21 : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd23 : α₂ - α₃ ≠ 0 := sub_ne_zero.mpr h23
  have hd31 : α₃ - α₁ ≠ 0 := sub_ne_zero.mpr h31
  let L₁ : L := X - α₁ * Y
  let L₂ : L := X - α₂ * Y
  let L₃ : L := X - α₃ * Y
  let u : L := ((α₂ - α₃) / (α₂ - α₁)) * (L₁ / L₃)
  have hu0 : u ≠ 0 := mul_ne_zero (div_ne_zero hd23 hd21) (div_ne_zero hu1.1 hu3.1)
  have h1_sub_u : 1 - u = ((α₃ - α₁) / (α₂ - α₁)) * (L₂ / L₃) := by
    dsimp only [u, L₁, L₂, L₃]
    field_simp [hd21, hu3.1]
    ring
  have h1u_ne : 1 - u ≠ 0 := by
    rw [h1_sub_u]
    exact mul_ne_zero (div_ne_zero hd31 hd21) (div_ne_zero hu2.1 hu3.1)
  have hu1_ne : u ≠ 1 := fun h => h1u_ne (by rw [h, sub_self])
  let S₂₃ := sUnitSupport (α₂ - α₃) hd23
  let S₂₁ := sUnitSupport (α₂ - α₁) hd21
  let S₃₁ := sUnitSupport (α₃ - α₁) hd31
  let S_tot := S ∪ (S₂₃ ∪ (S₂₁ ∪ S₃₁))
  have hsub_S : S ⊆ S_tot := Finset.subset_union_left
  have hsub_23 : S₂₃ ⊆ S_tot := Finset.subset_union_left.trans Finset.subset_union_right
  have hsub_21 : S₂₁ ⊆ S_tot :=
    (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have hsub_31 : S₃₁ ⊆ S_tot :=
    (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right
  have hu_unit : IsSUnit S_tot u :=
    (((isSUnit_sUnitSupport hd23).mono hsub_23).div ((isSUnit_sUnitSupport hd21).mono hsub_21)).mul
      ((hu1.mono hsub_S).div (hu3.mono hsub_S))
  have h1u_unit : IsSUnit S_tot (1 - u) := by
    rw [h1_sub_u]
    exact (((isSUnit_sUnitSupport hd31).mono hsub_31).div
      ((isSUnit_sUnitSupport hd21).mono hsub_21)).mul ((hu2.mono hsub_S).div (hu3.mono hsub_S))
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hrad_u : logarithmicRadical u ≤ 1 * siegelLogConductor S + (18 + 16 * H_α) := by
    have h1 := logarithmicRadical_le_siegelLogConductor hu0 hu1_ne hu_unit h1u_unit
    have hc1 := siegelLogConductor_union_le S (S₂₃ ∪ (S₂₁ ∪ S₃₁))
    have hc2 := siegelLogConductor_union_le S₂₃ (S₂₁ ∪ S₃₁)
    have hc3 := siegelLogConductor_union_le S₂₁ S₃₁
    have hb23 := siegelLogConductor_sUnitSupport_le hd23
    have hb21 := siegelLogConductor_sUnitSupport_le hd21
    have hb31 := siegelLogConductor_sUnitSupport_le hd31
    have hs23 := absoluteLogHeight_sub_le α₂ α₃
    have hs21 := absoluteLogHeight_sub_le α₂ α₁
    have hs31 := absoluteLogHeight_sub_le α₃ α₁
    dsimp only [H_α]
    linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂,
      absoluteLogHeight_nonneg α₃]
  have hHα_nn : 0 ≤ H_α := by
    dsimp only [H_α]
    linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂,
      absoluteLogHeight_nonneg α₃]
  have hpsi_u :
      subexpPsi (max (logarithmicRadical u) 16) ≤
        ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀ := by
    have haff := subexpPsi_affine_le (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : 0 ≤ 18 + 16 * H_α) hrad_u
    have hsum_eq : (1 : ℝ) + (18 + 16 * H_α) + 1 = 20 + 16 * H_α := by ring
    rwa [hsum_eq] at haff
  have habc := uniform_number_field_abc_discriminant_polynomial d_max hdeg hu0 hu1_ne
  dsimp only at habc
  have hC_pos : 0 < C := uniformAbcConst_pos d_max
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hpow_nn : 0 ≤ |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) :=
    Real.rpow_nonneg (zero_le_one.trans hdiscr_ge1) _
  have hu_bound :
      absoluteLogHeight u ≤
        |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
          Real.exp (C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) := by
    have hexp_le :
        Real.exp (C * (max (logarithmicRadical u) 16 *
            Real.log (Real.log (max (logarithmicRadical u) 16)) /
            Real.log (max (logarithmicRadical u) 16))) ≤
          Real.exp (C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hpsi_u hC_pos.le
      have hrw : C * (((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀) =
          C * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * subexpPsi W₀ := by ring
      rw [hrw] at hm
      exact hm
    exact habc.trans (mul_le_mul_of_nonneg_left hexp_le hpow_nn)
  have hrat_eq : L₁ / L₃ = u * ((α₂ - α₁) / (α₂ - α₃)) := by
    dsimp only [u]; field_simp [hd21, hd23]
  have hrat_h : absoluteLogHeight (L₁ / L₃) ≤ 2 + 2 * H_α + absoluteLogHeight u := by
    rw [hrat_eq]
    have h1 := absoluteLogHeight_mul_le u ((α₂ - α₁) / (α₂ - α₃))
    have h2 := absoluteLogHeight_div_le (α₂ - α₁) (α₂ - α₃)
    have hs21 := absoluteLogHeight_sub_le α₂ α₁
    have hs23 := absoluteLogHeight_sub_le α₂ α₃
    dsimp only [H_α]
    linarith [h1, h2, hs21, hs23, hlog2_le1,
      absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂, absoluteLogHeight_nonneg α₃]
  change absoluteLogHeight (L₁ / L₃) ≤ _
  linarith [hrat_h, hu_bound]

/-- **Split Thue–Mahler Field-Uniform Sub-Exponential Height Bound**:
Across all algebraic number fields `K` with `[K : ℚ] ≤ d_max`, for any finite set of distinct
`S`-integral roots `R : Finset K` with `3 ≤ R.card`, any nonzero `S`-unit leading coefficient
`c₀ : K`, and any `S`-integral pair `(X, Y) ∈ K × K` whose split form
`c₀ * ∏ a ∈ R, (X - a * Y) = δ` is a nonzero element of `K`, both `absoluteLogHeight X` and
`absoluteLogHeight Y` are bounded explicitly and sub-exponentially in
`siegelLogConductor S + 2 * absoluteLogHeight δ` with polynomial dependence on `|discr K|` and
zero dependence on `h_K` or `R_K`. -/
theorem split_thue_mahler_field_uniform_subexponential (d_max : ℕ)
    {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K ≤ d_max)
    (R : Finset K) (hcard3 : 3 ≤ R.card)
    (S : Finset (FinitePlace K)) (hR_int : ∀ a ∈ R, IsSIntegral S a)
    {c₀ δ : K} (hc₀ : IsSUnit S c₀) (hδ0 : δ ≠ 0)
    {X Y : K} (hX_int : IsSIntegral S X) (hY_int : IsSIntegral S Y)
    (heq : c₀ * (∏ a ∈ R, (X - a * Y)) = δ) :
    let C := uniformAbcConst d_max
    let H_R := ∑ a ∈ R, absoluteLogHeight a
    let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
    max (absoluteLogHeight X) (absoluteLogHeight Y) ≤
      8 + 8 * H_R + absoluteLogHeight c₀ + absoluteLogHeight δ +
        2 * |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) *
          Real.exp (C * ((20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1)) * subexpPsi W_δ) := by
  intro C H_R W_δ
  let S_δ : Finset (FinitePlace K) := S ∪ sUnitSupport δ hδ0
  have hsub_S : S ⊆ S_δ := Finset.subset_union_left
  have hsub_δ : sUnitSupport δ hδ0 ⊆ S_δ := Finset.subset_union_right
  have hcond_δ : siegelLogConductor S_δ ≤ siegelLogConductor S + 2 * absoluteLogHeight δ :=
    (siegelLogConductor_union_le S _).trans
      (add_le_add_right (siegelLogConductor_sUnitSupport_le hδ0) _)
  have hW_le : max (siegelLogConductor S_δ) 16 ≤ W_δ :=
    max_le_max_right 16 hcond_δ
  have hpsi_le : subexpPsi (max (siegelLogConductor S_δ) 16) ≤ subexpPsi W_δ :=
    subexpPsi_mono (le_max_right _ _) hW_le
  have hδ_unit : IsSUnit S_δ δ := (isSUnit_sUnitSupport hδ0).mono hsub_δ
  have hc₀_unit : IsSUnit S_δ c₀ := hc₀.mono hsub_S
  have hprod_unit : IsSUnit S_δ (∏ a ∈ R, (X - a * Y)) := by
    have hdiv := hδ_unit.div hc₀_unit
    have hrw : δ / c₀ = ∏ a ∈ R, (X - a * Y) := by
      rw [← heq]; exact mul_div_cancel_left₀ _ hc₀.1
    rwa [hrw] at hdiv
  have hL_int : ∀ a ∈ R, IsSIntegral S_δ (X - a * Y) := fun a ha =>
    (hX_int.mono hsub_S).sub (((hR_int a ha).mono hsub_S).mul (hY_int.mono hsub_S))
  have hL_unit : ∀ a ∈ R, IsSUnit S_δ (X - a * Y) :=
    IsSUnit.of_finset_prod_isSUnit hL_int hprod_unit
  obtain ⟨T, hTR, hT_card⟩ := Finset.le_card_iff_exists_subset_card.mp hcard3
  obtain ⟨α₁, α₂, α₃, h12, h13, h23, hT_eq⟩ := Finset.card_eq_three.mp hT_card
  have hα₁_R : α₁ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₂_R : α₂ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₃_R : α₃ ∈ R := hTR (by rw [hT_eq]; simp)
  have hHR_nn : 0 ≤ H_R := Finset.sum_nonneg fun a _ => absoluteLogHeight_nonneg a
  have h3_le_HR :
      ∀ {b₁ b₂ b₃ : K}, b₁ ∈ R → b₂ ∈ R → b₃ ∈ R →
        b₁ ≠ b₂ → b₂ ≠ b₃ → b₃ ≠ b₁ →
        absoluteLogHeight b₁ + absoluteLogHeight b₂ + absoluteLogHeight b₃ ≤ H_R := by
    intro b₁ b₂ b₃ hb1 hb2 hb3 hne12 hne23 hne31
    let U : Finset K := {b₁, b₂, b₃}
    have hU_sub : U ⊆ R := by
      intro z hz
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hsum_U :
        ∑ z ∈ U, absoluteLogHeight z =
          absoluteLogHeight b₁ + absoluteLogHeight b₂ + absoluteLogHeight b₃ := by
      have hb1_not : b₁ ∉ ({b₂, b₃} : Finset K) := by
        simp [hne12, hne31.symm]
      have hb2_not : b₂ ∉ ({b₃} : Finset K) := by simp [hne23]
      dsimp only [U]
      rw [Finset.sum_insert hb1_not, Finset.sum_insert hb2_not, Finset.sum_singleton, ← add_assoc]
    rw [← hsum_U]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun z _ _ => absoluteLogHeight_nonneg z
  let D_fac : ℝ := |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ))
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDfac_nn : 0 ≤ D_fac := Real.rpow_nonneg (zero_le_one.trans hdiscr_ge1) _
  have hC_pos : 0 < C := uniformAbcConst_pos d_max
  let E_star : ℝ :=
    Real.exp (C * ((20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1)) * subexpPsi W_δ)
  have hpsi_pos : 0 ≤ subexpPsi (max (siegelLogConductor S_δ) 16) := by
    have := two_le_subexpPsi (le_max_right (siegelLogConductor S_δ) 16); linarith
  -- Bound `absoluteLogHeight ((X - α₁ * Y) / (X - a * Y))` for every `a ∈ R`
  have hratio_all :
      ∀ a ∈ R,
        absoluteLogHeight ((X - α₁ * Y) / (X - a * Y)) ≤ 2 + 2 * H_R + D_fac * E_star := by
    intro a ha
    by_cases ha1 : a = α₁
    · rw [ha1, div_self (hL_unit α₁ hα₁_R).1, absoluteLogHeight_one]
      have hDE_nn : 0 ≤ D_fac * E_star := mul_nonneg hDfac_nn (Real.exp_pos _).le
      linarith
    · by_cases ha2 : a = α₂
      · rw [ha2]
        -- Use triple `(α₁, α₃, α₂)`
        have hb := siegel_three_linear_forms_ratio_bound d_max hdeg h13 h23.symm h12.symm S_δ
          (hL_unit α₁ hα₁_R) (hL_unit α₃ hα₃_R) (hL_unit α₂ hα₂_R)
        dsimp only at hb
        have hH_le := h3_le_HR hα₁_R hα₃_R hα₂_R h13 h23.symm h12.symm
        have hexp_le :
            Real.exp (C * ((20 + 16 * (absoluteLogHeight α₁ + absoluteLogHeight α₃ +
                absoluteLogHeight α₂)) * (2 * (20 + 16 * (absoluteLogHeight α₁ +
                absoluteLogHeight α₃ + absoluteLogHeight α₂)) + 1)) *
                subexpPsi (max (siegelLogConductor S_δ) 16)) ≤ E_star := by
          apply Real.exp_le_exp.mpr
          have hH_nn : 0 ≤ absoluteLogHeight α₁ + absoluteLogHeight α₃ + absoluteLogHeight α₂ := by
            linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₃,
              absoluteLogHeight_nonneg α₂]
          have hpoly_le :
              (20 + 16 * (absoluteLogHeight α₁ + absoluteLogHeight α₃ + absoluteLogHeight α₂)) *
                (2 * (20 + 16 * (absoluteLogHeight α₁ + absoluteLogHeight α₃ +
                  absoluteLogHeight α₂)) + 1) ≤
                (20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1) := by
            nlinarith only [hH_le, hH_nn, hHR_nn]
          have hm1 := mul_le_mul hpoly_le hpsi_le hpsi_pos (by nlinarith only [hHR_nn])
          have hm2 := mul_le_mul_of_nonneg_left hm1 hC_pos.le
          linarith
        have hmul := mul_le_mul_of_nonneg_left hexp_le hDfac_nn
        linarith
      · -- `a ≠ α₁` and `a ≠ α₂`: use triple `(α₁, α₂, a)`
        have hb := siegel_three_linear_forms_ratio_bound d_max hdeg h12 (Ne.symm ha2) ha1 S_δ
          (hL_unit α₁ hα₁_R) (hL_unit α₂ hα₂_R) (hL_unit a ha)
        dsimp only at hb
        have hH_le := h3_le_HR hα₁_R hα₂_R ha h12 (Ne.symm ha2) ha1
        have hexp_le :
            Real.exp (C * ((20 + 16 * (absoluteLogHeight α₁ + absoluteLogHeight α₂ +
                absoluteLogHeight a)) * (2 * (20 + 16 * (absoluteLogHeight α₁ +
                absoluteLogHeight α₂ + absoluteLogHeight a)) + 1)) *
                subexpPsi (max (siegelLogConductor S_δ) 16)) ≤ E_star := by
          apply Real.exp_le_exp.mpr
          have hH_nn : 0 ≤ absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight a := by
            linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂,
              absoluteLogHeight_nonneg a]
          have hpoly_le :
              (20 + 16 * (absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight a)) *
                (2 * (20 + 16 * (absoluteLogHeight α₁ + absoluteLogHeight α₂ +
                  absoluteLogHeight a)) + 1) ≤
                (20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1) := by
            nlinarith only [hH_le, hH_nn, hHR_nn]
          have hm1 := mul_le_mul hpoly_le hpsi_le hpsi_pos (by nlinarith only [hHR_nn])
          have hm2 := mul_le_mul_of_nonneg_left hm1 hC_pos.le
          linarith
        have hmul := mul_le_mul_of_nonneg_left hexp_le hDfac_nn
        linarith
  -- Recover `L₁^m = (δ / c₀) * ∏ a ∈ R, (L₁ / L_a)` where `m = R.card ≥ 3`
  let m : ℕ := R.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard3
  have hL1_pow :
      (X - α₁ * Y) ^ m = (δ / c₀) * ∏ a ∈ R, ((X - α₁ * Y) / (X - a * Y)) := by
    have h1 : (X - α₁ * Y) ^ m = ∏ _a ∈ R, (X - α₁ * Y) := by simp [m]
    have h2 :
        (∏ a ∈ R, (X - a * Y)) * (∏ a ∈ R, ((X - α₁ * Y) / (X - a * Y))) =
          ∏ _a ∈ R, (X - α₁ * Y) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha => ?_
      exact mul_div_cancel₀ _ (hL_unit a ha).1
    have h3 : δ / c₀ = ∏ a ∈ R, (X - a * Y) := by
      rw [← heq]; exact mul_div_cancel_left₀ _ hc₀.1
    rw [h1, h3, h2]
  have hL1_h :
      absoluteLogHeight (X - α₁ * Y) ≤
        (absoluteLogHeight δ + absoluteLogHeight c₀) / 3 +
          (2 + 2 * H_R + D_fac * E_star) := by
    have hp := absoluteLogHeight_pow (X - α₁ * Y) m
    rw [hL1_pow] at hp
    have hmul := absoluteLogHeight_mul_le (δ / c₀) (∏ a ∈ R, ((X - α₁ * Y) / (X - a * Y)))
    have hdiv_dc := absoluteLogHeight_div_le δ c₀
    have hprod_le := (absoluteLogHeight_finset_prod_le R
      (fun a => (X - α₁ * Y) / (X - a * Y))).trans (Finset.sum_le_sum hratio_all)
    rw [Finset.sum_const, nsmul_eq_mul] at hprod_le
    have hm_ineq :
        (m : ℝ) * absoluteLogHeight (X - α₁ * Y) ≤
          (absoluteLogHeight δ + absoluteLogHeight c₀) +
            (m : ℝ) * (2 + 2 * H_R + D_fac * E_star) := by
      linarith [hp, hmul, hdiv_dc, hprod_le]
    have hdiv_m := (le_div_iff₀ hm_pos).mpr (by linarith [hm_ineq] :
      absoluteLogHeight (X - α₁ * Y) * (m : ℝ) ≤
        (absoluteLogHeight δ + absoluteLogHeight c₀) +
          (m : ℝ) * (2 + 2 * H_R + D_fac * E_star))
    rw [add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv_m
    have hdc_div :
        (absoluteLogHeight δ + absoluteLogHeight c₀) / (m : ℝ) ≤
          (absoluteLogHeight δ + absoluteLogHeight c₀) / 3 :=
      div_le_div_of_nonneg_left
        (add_nonneg (absoluteLogHeight_nonneg δ) (absoluteLogHeight_nonneg c₀))
        (by norm_num) hm_ge3
    linarith
  -- Recover `L₂ = (X - α₁ * Y) / ((X - α₁ * Y) / (X - α₂ * Y))`? Wait: divide by `m ≥ 3` gives `1/3` of `D_fac * E_star` if we instead recover `L₂` SYMMETRICALLY by the exact same `m`-th power argument for `α₂`!
  have hL2_h :
      absoluteLogHeight (X - α₂ * Y) ≤
        (absoluteLogHeight δ + absoluteLogHeight c₀) / 3 +
          (2 + 2 * H_R + D_fac * E_star) := by
    -- Exact same `m`-th power bound centered at `α₂`!
    have hratio2_all :
        ∀ a ∈ R,
          absoluteLogHeight ((X - α₂ * Y) / (X - a * Y)) ≤ 2 + 2 * H_R + D_fac * E_star := by
      intro a ha
      by_cases ha2 : a = α₂
      · rw [ha2, div_self (hL_unit α₂ hα₂_R).1, absoluteLogHeight_one]
        have hDE_nn : 0 ≤ D_fac * E_star := mul_nonneg hDfac_nn (Real.exp_pos _).le
        linarith
      · by_cases ha1 : a = α₁
        · rw [ha1]
          have hinv :
              absoluteLogHeight ((X - α₂ * Y) / (X - α₁ * Y)) =
                absoluteLogHeight ((X - α₁ * Y) / (X - α₂ * Y)) := by
            rw [← absoluteLogHeight_inv ((X - α₁ * Y) / (X - α₂ * Y)), inv_div]
          rw [hinv]
          exact hratio_all α₂ hα₂_R
        · have hb := siegel_three_linear_forms_ratio_bound d_max hdeg h12.symm (Ne.symm ha1) ha2
            S_δ (hL_unit α₂ hα₂_R) (hL_unit α₁ hα₁_R) (hL_unit a ha)
          dsimp only at hb
          have hH_le := h3_le_HR hα₂_R hα₁_R ha h12.symm (Ne.symm ha1) ha2
          have hexp_le :
              Real.exp (C * ((20 + 16 * (absoluteLogHeight α₂ + absoluteLogHeight α₁ +
                  absoluteLogHeight a)) * (2 * (20 + 16 * (absoluteLogHeight α₂ +
                  absoluteLogHeight α₁ + absoluteLogHeight a)) + 1)) *
                  subexpPsi (max (siegelLogConductor S_δ) 16)) ≤ E_star := by
            apply Real.exp_le_exp.mpr
            have hH_nn : 0 ≤ absoluteLogHeight α₂ + absoluteLogHeight α₁ + absoluteLogHeight a := by
              linarith [absoluteLogHeight_nonneg α₂, absoluteLogHeight_nonneg α₁,
                absoluteLogHeight_nonneg a]
            have hpoly_le :
                (20 + 16 * (absoluteLogHeight α₂ + absoluteLogHeight α₁ + absoluteLogHeight a)) *
                  (2 * (20 + 16 * (absoluteLogHeight α₂ + absoluteLogHeight α₁ +
                    absoluteLogHeight a)) + 1) ≤
                  (20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1) := by
              nlinarith only [hH_le, hH_nn, hHR_nn]
            have hm1 := mul_le_mul hpoly_le hpsi_le hpsi_pos (by nlinarith only [hHR_nn])
            have hm2 := mul_le_mul_of_nonneg_left hm1 hC_pos.le
            linarith
          have hmul := mul_le_mul_of_nonneg_left hexp_le hDfac_nn
          linarith
    have hL2_pow :
        (X - α₂ * Y) ^ m = (δ / c₀) * ∏ a ∈ R, ((X - α₂ * Y) / (X - a * Y)) := by
      have h1 : (X - α₂ * Y) ^ m = ∏ _a ∈ R, (X - α₂ * Y) := by simp [m]
      have h2 :
          (∏ a ∈ R, (X - a * Y)) * (∏ a ∈ R, ((X - α₂ * Y) / (X - a * Y))) =
            ∏ _a ∈ R, (X - α₂ * Y) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a ha => mul_div_cancel₀ _ (hL_unit a ha).1
      have h3 : δ / c₀ = ∏ a ∈ R, (X - a * Y) := by
        rw [← heq]; exact mul_div_cancel_left₀ _ hc₀.1
      rw [h1, h3, h2]
    have hp := absoluteLogHeight_pow (X - α₂ * Y) m
    rw [hL2_pow] at hp
    have hmul := absoluteLogHeight_mul_le (δ / c₀) (∏ a ∈ R, ((X - α₂ * Y) / (X - a * Y)))
    have hdiv_dc := absoluteLogHeight_div_le δ c₀
    have hprod_le := (absoluteLogHeight_finset_prod_le R
      (fun a => (X - α₂ * Y) / (X - a * Y))).trans (Finset.sum_le_sum hratio2_all)
    rw [Finset.sum_const, nsmul_eq_mul] at hprod_le
    have hm_ineq :
        (m : ℝ) * absoluteLogHeight (X - α₂ * Y) ≤
          (absoluteLogHeight δ + absoluteLogHeight c₀) +
            (m : ℝ) * (2 + 2 * H_R + D_fac * E_star) := by
      linarith [hp, hmul, hdiv_dc, hprod_le]
    have hdiv_m := (le_div_iff₀ hm_pos).mpr (by linarith [hm_ineq] :
      absoluteLogHeight (X - α₂ * Y) * (m : ℝ) ≤
        (absoluteLogHeight δ + absoluteLogHeight c₀) +
          (m : ℝ) * (2 + 2 * H_R + D_fac * E_star))
    rw [add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv_m
    have hdc_div :
        (absoluteLogHeight δ + absoluteLogHeight c₀) / (m : ℝ) ≤
          (absoluteLogHeight δ + absoluteLogHeight c₀) / 3 :=
      div_le_div_of_nonneg_left
        (add_nonneg (absoluteLogHeight_nonneg δ) (absoluteLogHeight_nonneg c₀))
        (by norm_num) hm_ge3
    linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hd12 : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr h12
  have hY_eq : Y = ((X - α₂ * Y) - (X - α₁ * Y)) / (α₁ - α₂) := by
    field_simp [hd12]; ring
  have hX_eq : X = (α₁ * (X - α₂ * Y) - α₂ * (X - α₁ * Y)) / (α₁ - α₂) := by
    field_simp [hd12]; ring
  have hα12_le : absoluteLogHeight α₁ + absoluteLogHeight α₂ ≤ H_R := by
    have := h3_le_HR hα₁_R hα₂_R hα₃_R h12 h23 h13.symm
    linarith [absoluteLogHeight_nonneg α₃]
  have hs12 := absoluteLogHeight_sub_le α₁ α₂
  have hY_bound :
      absoluteLogHeight Y ≤
        8 + 8 * H_R + absoluteLogHeight c₀ + absoluteLogHeight δ + 2 * D_fac * E_star := by
    have h1 :
        absoluteLogHeight Y ≤
          absoluteLogHeight ((X - α₂ * Y) - (X - α₁ * Y)) + absoluteLogHeight (α₁ - α₂) := by
      conv_lhs => rw [hY_eq]
      exact absoluteLogHeight_div_le _ _
    have h2 := absoluteLogHeight_sub_le (X - α₂ * Y) (X - α₁ * Y)
    linarith [h1, h2, hs12, hL1_h, hL2_h, hα12_le, hHR_nn, hlog2_le1,
      absoluteLogHeight_nonneg c₀, absoluteLogHeight_nonneg δ]
  have hX_bound :
      absoluteLogHeight X ≤
        8 + 8 * H_R + absoluteLogHeight c₀ + absoluteLogHeight δ + 2 * D_fac * E_star := by
    have h1 :
        absoluteLogHeight X ≤
          absoluteLogHeight (α₁ * (X - α₂ * Y) - α₂ * (X - α₁ * Y)) +
            absoluteLogHeight (α₁ - α₂) := by
      conv_lhs => rw [hX_eq]
      exact absoluteLogHeight_div_le _ _
    have h2 := absoluteLogHeight_sub_le (α₁ * (X - α₂ * Y)) (α₂ * (X - α₁ * Y))
    have hm1 := absoluteLogHeight_mul_le α₁ (X - α₂ * Y)
    have hm2 := absoluteLogHeight_mul_le α₂ (X - α₁ * Y)
    linarith [h1, h2, hm1, hm2, hs12, hL1_h, hL2_h, hα12_le, hHR_nn, hlog2_le1,
      absoluteLogHeight_nonneg c₀, absoluteLogHeight_nonneg δ]
  exact max_le hX_bound hY_bound


/-- **General Thue–Mahler Equation Sub-Exponential Height Bound (`F_hom(X, Y) = δ ≠ 0`)**:
For every algebraic number field `K` and every separable polynomial `F : K[X]` with
`3 ≤ F.natDegree`, there exist positive constants `C₀, C₁ > 0` (depending only on `K` and `F`,
completely independent of `S`, `δ`, `X`, and `Y`) such that for every finite set of places
`S : Finset (FinitePlace K)`, every nonzero `δ ∈ K`, and every `S`-integral solution
`(X, Y) ∈ K × K` to `homogenizeEval F X Y = δ`,
`max (absoluteLogHeight X) (absoluteLogHeight Y) ≤ C₀ * (1 + absoluteLogHeight δ) * exp (C₁ * subexpPsi W_δ)`
where `W_δ = max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16`.

Lowers the dependence on `siegelLogConductor S` from exponential to sub-exponential compared with
Győry–Le Fourn (*Acta Arithmetica* 214, 2024, Theorem D, p. 318), while placing
`2 * absoluteLogHeight δ` inside `subexpPsi` alongside a `(1 + absoluteLogHeight δ)` prefactor (for
pure `S`-unit right-hand sides with no `δ`-height term, see
`thue_mahler_projective_sunit_subexponential_bound`). -/
theorem thue_mahler_subexponential_bound
    {K : Type*} [Field K] [NumberField K]
    (F : K[X]) (hsep : F.Separable) (hdeg : 3 ≤ F.natDegree) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K} (_hδ0 : δ ≠ 0) (X Y : K),
        IsSIntegral S X →
        IsSIntegral S Y →
        homogenizeEval F X Y = δ →
        let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
        max (absoluteLogHeight X) (absoluteLogHeight Y) ≤
          C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
  let L := F.SplittingField
  have : CharZero L := charZero_of_ringHom (algebraMap K L)
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := {}
  have hF0 : F ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  let φ : K →+* L := algebraMap K L
  let F_L : L[X] := F.map φ
  have hdeg_L : F_L.natDegree = F.natDegree := F.natDegree_map_eq_of_injective φ.injective
  have hFL0 : F_L ≠ 0 := by
    intro h; have := congrArg Polynomial.natDegree h
    rw [hdeg_L, Polynomial.natDegree_zero] at this; omega
  have hsp : F_L.Splits := Polynomial.SplittingField.splits F
  have hsep_L : F_L.Separable := hsep.map
  have hnodup : F_L.roots.Nodup := Polynomial.nodup_roots hsep_L
  let R : Finset L := F_L.roots.toFinset
  have hcard_R : R.card = F.natDegree := by
    rw [multiset_toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hcard3 : 3 ≤ R.card := by omega
  let S_F : Finset (FinitePlace K) := polyCoeffBadPlaces F
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_L : ℝ := (Module.finrank ℚ L : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnL_pos : 0 < n_L := finrank_rat_cast_pos L
  let A_aff : ℝ := 2 * n_K + 1
  let B_F : ℝ := n_K * siegelLogConductor S_F
  have hAaff_nn : 0 ≤ A_aff := by dsimp only [A_aff]; linarith
  have hBF_nn : 0 ≤ B_F := mul_nonneg hnK_pos.le (siegelLogConductor_nonneg S_F)
  let M_aff : ℝ := (A_aff + B_F + 1) * (2 * (A_aff + B_F + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hAaff_nn, hBF_nn]
  let C_L : ℝ := uniformAbcConst (Module.finrank ℚ L)
  have hCL_pos : 0 < C_L := uniformAbcConst_pos (Module.finrank ℚ L)
  let H_R : ℝ := ∑ a ∈ R, absoluteLogHeight a
  have hHR_nn : 0 ≤ H_R := Finset.sum_nonneg fun a _ => absoluteLogHeight_nonneg a
  let D_fac : ℝ := |(NumberField.discr L : ℝ)| ^ (C_L / n_L)
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDfac_pos : 0 < D_fac := Real.rpow_pos_of_pos (zero_lt_one.trans_le hdiscr_ge1) _
  let H_c0 : ℝ := absoluteLogHeight F_L.leadingCoeff
  have hHc0_nn : 0 ≤ H_c0 := absoluteLogHeight_nonneg _
  let C₀ : ℝ := 2 * n_L * (8 + 8 * H_R + H_c0 + 2 * n_K + 2 * D_fac)
  let C₁ : ℝ := C_L * ((20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1)) * M_aff
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]; nlinarith only [hnL_pos, hHR_nn, hHc0_nn, hnK_pos, hDfac_pos]
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    have h20 : 0 < (20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1) := by nlinarith only [hHR_nn]
    exact mul_pos (mul_pos hCL_pos h20) hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S {δ} hδ0 X Y hX_int hY_int heq => ?_⟩
  intro W_δ
  let S' : Finset (FinitePlace K) := S ∪ S_F
  let S_L : Finset (FinitePlace L) := liftFinitePlaceSet L S'
  have hsub_S : S ⊆ S' := Finset.subset_union_left
  have hsub_SF : S_F ⊆ S' := Finset.subset_union_right
  have hlc_L : IsSUnit S_L F_L.leadingCoeff := by
    have hlc_eq : F_L.leadingCoeff = φ F.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective φ.injective F
    rw [hlc_eq]
    exact ((isSUnit_leadingCoeff_polyCoeffBadPlaces hF0).mono hsub_SF).baseChange L
  have hcoeff_L : ∀ i < F_L.natDegree, IsSIntegral S_L (F_L.coeff i) := by
    intro i _
    rw [Polynomial.coeff_map]
    exact ((isSIntegral_coeff_polyCoeffBadPlaces F i).mono hsub_SF).baseChange L
  have hR_int : ∀ a ∈ R, IsSIntegral S_L a := by
    intro a ha
    have ha_root : F_L.eval a = 0 :=
      (Polynomial.mem_roots hFL0).mp (Multiset.mem_toFinset.mp ha)
    exact isSIntegral_root_of_leadingCoeff_unit (by omega) hlc_L hcoeff_L ha_root
  let X_L : L := φ X
  let Y_L : L := φ Y
  let δ_L : L := φ δ
  have hδL0 : δ_L ≠ 0 := (map_ne_zero φ).mpr hδ0
  have hXL_int : IsSIntegral S_L X_L := (hX_int.mono hsub_S).baseChange L
  have hYL_int : IsSIntegral S_L Y_L := (hY_int.mono hsub_S).baseChange L
  have heq_L : F_L.leadingCoeff * (∏ a ∈ R, (X_L - a * Y_L)) = δ_L := by
    have h1 : φ (homogenizeEval F X Y) = δ_L := congrArg φ heq
    rw [map_homogenizeEval φ F X Y,
      homogenizeEval_eq_leadingCoeff_mul_prod_roots hFL0 hsp hsep_L X_L Y_L] at h1
    exact h1
  have hsplit := split_thue_mahler_field_uniform_subexponential
    (Module.finrank ℚ L) le_rfl R hcard3 S_L hR_int hlc_L hδL0 hXL_int hYL_int heq_L
  dsimp only at hsplit
  have hδL_h : absoluteLogHeight δ_L ≤ 2 * n_K * absoluteLogHeight δ :=
    absoluteLogHeight_baseChange_le δ
  have hcond_L :
      siegelLogConductor S_L + 2 * absoluteLogHeight δ_L ≤
        A_aff * (siegelLogConductor S + 2 * absoluteLogHeight δ) + B_F := by
    have h1 := siegelLogConductor_liftFinitePlaceSet_le L S'
    have h2 := siegelLogConductor_union_le S S_F
    have hm := mul_le_mul_of_nonneg_left h2 hnK_pos.le
    have hS_nn := siegelLogConductor_nonneg S
    have hδ_nn := absoluteLogHeight_nonneg δ
    dsimp only [A_aff, B_F, n_K] at *
    nlinarith only [h1, hm, hδL_h, hS_nn, hδ_nn, hnK_pos]
  have hpsi_L :
      subexpPsi (max (siegelLogConductor S_L + 2 * absoluteLogHeight δ_L) 16) ≤
        M_aff * subexpPsi W_δ :=
    subexpPsi_affine_le hAaff_nn hBF_nn hcond_L
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W_δ) := by
    have hpsi_ge2 : 2 ≤ subexpPsi W_δ := two_le_subexpPsi (le_max_right _ _)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have hexp_L_le :
      Real.exp (C_L * ((20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1)) *
          subexpPsi (max (siegelLogConductor S_L + 2 * absoluteLogHeight δ_L) 16)) ≤
        Real.exp (C₁ * subexpPsi W_δ) := by
    apply Real.exp_le_exp.mpr
    have hcoef_pos : 0 ≤ C_L * ((20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1)) := by
      have h20 : 0 ≤ (20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1) := by nlinarith only [hHR_nn]
      exact mul_nonneg hCL_pos.le h20
    have hm := mul_le_mul_of_nonneg_left hpsi_L hcoef_pos
    dsimp only [C₁]
    linarith
  have hδ_nn := absoluteLogHeight_nonneg δ
  have h1_δ_ge1 : 1 ≤ 1 + absoluteLogHeight δ := by linarith
  have hmax_L :
      max (absoluteLogHeight X_L) (absoluteLogHeight Y_L) ≤
        (8 + 8 * H_R + H_c0 + 2 * n_K + 2 * D_fac) *
          (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
    have hlin :
        8 + 8 * H_R + H_c0 + absoluteLogHeight δ_L ≤
          (8 + 8 * H_R + H_c0 + 2 * n_K) * (1 + absoluteLogHeight δ) := by
      nlinarith only [hδL_h, hHR_nn, hHc0_nn, hnK_pos, hδ_nn]
    have hterm1 :
        8 + 8 * H_R + H_c0 + absoluteLogHeight δ_L ≤
          ((8 + 8 * H_R + H_c0 + 2 * n_K) * (1 + absoluteLogHeight δ)) *
            Real.exp (C₁ * subexpPsi W_δ) :=
      hlin.trans (le_mul_of_one_le_right (by positivity) hexp_ge1)
    have hterm2 :
        2 * D_fac *
            Real.exp (C_L * ((20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1)) *
              subexpPsi (max (siegelLogConductor S_L + 2 * absoluteLogHeight δ_L) 16)) ≤
          (2 * D_fac * (1 + absoluteLogHeight δ)) * Real.exp (C₁ * subexpPsi W_δ) := by
      have ha :
          2 * D_fac *
              Real.exp (C_L * ((20 + 16 * H_R) * (2 * (20 + 16 * H_R) + 1)) *
                subexpPsi (max (siegelLogConductor S_L + 2 * absoluteLogHeight δ_L) 16)) ≤
            2 * D_fac * Real.exp (C₁ * subexpPsi W_δ) :=
        mul_le_mul_of_nonneg_left hexp_L_le (by positivity)
      have hb :
          2 * D_fac * Real.exp (C₁ * subexpPsi W_δ) ≤
            (2 * D_fac * (1 + absoluteLogHeight δ)) * Real.exp (C₁ * subexpPsi W_δ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1_δ_ge1)
          (Real.exp_pos _).le
      exact ha.trans hb
    calc
      max (absoluteLogHeight X_L) (absoluteLogHeight Y_L)
        ≤ ((8 + 8 * H_R + H_c0 + 2 * n_K) * (1 + absoluteLogHeight δ)) *
              Real.exp (C₁ * subexpPsi W_δ) +
            (2 * D_fac * (1 + absoluteLogHeight δ)) * Real.exp (C₁ * subexpPsi W_δ) := by
          dsimp only [H_c0, D_fac] at *
          linarith [hsplit, hterm1, hterm2]
      _ = (8 + 8 * H_R + H_c0 + 2 * n_K + 2 * D_fac) *
            (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by ring
  have hX_le :
      absoluteLogHeight X ≤
        C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
    calc
      absoluteLogHeight X
        ≤ 2 * n_L * absoluteLogHeight X_L := absoluteLogHeight_le_baseChange X
      _ ≤ 2 * n_L * max (absoluteLogHeight X_L) (absoluteLogHeight Y_L) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ 2 * n_L * ((8 + 8 * H_R + H_c0 + 2 * n_K + 2 * D_fac) *
            (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ)) :=
          mul_le_mul_of_nonneg_left hmax_L (by positivity)
      _ = C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
          dsimp only [C₀]; ring
  have hY_le :
      absoluteLogHeight Y ≤
        C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
    calc
      absoluteLogHeight Y
        ≤ 2 * n_L * absoluteLogHeight Y_L := absoluteLogHeight_le_baseChange Y
      _ ≤ 2 * n_L * max (absoluteLogHeight X_L) (absoluteLogHeight Y_L) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ ≤ 2 * n_L * ((8 + 8 * H_R + H_c0 + 2 * n_K + 2 * D_fac) *
            (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ)) :=
          mul_le_mul_of_nonneg_left hmax_L (by positivity)
      _ = C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
          dsimp only [C₀]; ring
  exact max_le hX_le hY_le

/-- **Projective `S`-Unit Thue–Mahler Equation Sub-Exponential Bound (`F_hom(X, Y) ∈ 𝓞_{K, S}ˣ`)**:
For every `S`-integral solution `(X, Y)` (`Y ≠ 0`) to `IsSUnit S (homogenizeEval F X Y)`, the
projective ratio `X / Y` is bounded sub-exponentially in `siegelLogConductor S` alone (invariant
under arbitrary `S`-unit scaling `(u X, u Y)` with `u ∈ 𝓞_{K, S}ˣ`, with zero dependence on the
height of the `S`-unit RHS). -/
theorem thue_mahler_projective_sunit_subexponential_bound
    {K : Type*} [Field K] [NumberField K]
    (F : K[X]) (hsep : F.Separable) (hdeg : 3 ≤ F.natDegree) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (X Y : K),
        Y ≠ 0 →
        IsSIntegral S X →
        IsSIntegral S Y →
        IsSUnit S (homogenizeEval F X Y) →
        let W₀ := max (siegelLogConductor S) 16
        absoluteLogHeight (X / Y) ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let L := F.SplittingField
  have : CharZero L := charZero_of_ringHom (algebraMap K L)
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := {}
  have hF0 : F ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  let φ : K →+* L := algebraMap K L
  let F_L : L[X] := F.map φ
  have hdeg_L : F_L.natDegree = F.natDegree := F.natDegree_map_eq_of_injective φ.injective
  have hFL0 : F_L ≠ 0 := by
    intro h; have := congrArg Polynomial.natDegree h
    rw [hdeg_L, Polynomial.natDegree_zero] at this; omega
  have hsp : F_L.Splits := Polynomial.SplittingField.splits F
  have hsep_L : F_L.Separable := hsep.map
  have hnodup : F_L.roots.Nodup := Polynomial.nodup_roots hsep_L
  let R : Finset L := F_L.roots.toFinset
  have hcard_R : R.card = F.natDegree := by
    rw [multiset_toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hcard3 : 3 ≤ R.card := by omega
  obtain ⟨T, hTR, hT_card⟩ := Finset.le_card_iff_exists_subset_card.mp hcard3
  obtain ⟨α₁, α₂, α₃, h12, h13, h23, hT_eq⟩ := Finset.card_eq_three.mp hT_card
  have hα₁_R : α₁ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₂_R : α₂ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₃_R : α₃ ∈ R := hTR (by rw [hT_eq]; simp)
  let S_F : Finset (FinitePlace K) := polyCoeffBadPlaces F
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_L : ℝ := (Module.finrank ℚ L : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnL_pos : 0 < n_L := finrank_rat_cast_pos L
  let B_F : ℝ := n_K * siegelLogConductor S_F
  have hBF_nn : 0 ≤ B_F := mul_nonneg hnK_pos.le (siegelLogConductor_nonneg S_F)
  let M_aff : ℝ := (n_K + B_F + 1) * (2 * (n_K + B_F + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hnK_pos, hBF_nn]
  let C_L : ℝ := uniformAbcConst (Module.finrank ℚ L)
  have hCL_pos : 0 < C_L := uniformAbcConst_pos (Module.finrank ℚ L)
  let H_α : ℝ := absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight α₃
  have hHα_nn : 0 ≤ H_α := by
    dsimp only [H_α]
    linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂,
      absoluteLogHeight_nonneg α₃]
  let D_fac : ℝ := |(NumberField.discr L : ℝ)| ^ (C_L / n_L)
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDfac_pos : 0 < D_fac := Real.rpow_pos_of_pos (zero_lt_one.trans_le hdiscr_ge1) _
  let C₀ : ℝ := 2 * n_L * (5 + 4 * H_α + D_fac)
  let C₁ : ℝ := C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) * M_aff
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; nlinarith only [hnL_pos, hHα_nn, hDfac_pos]
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    have h20 : 0 < (20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1) := by nlinarith only [hHα_nn]
    exact mul_pos (mul_pos hCL_pos h20) hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S X Y hY0 hX_int hY_int hF_unit => ?_⟩
  intro W₀
  let S' : Finset (FinitePlace K) := S ∪ S_F
  let S_L : Finset (FinitePlace L) := liftFinitePlaceSet L S'
  have hsub_S : S ⊆ S' := Finset.subset_union_left
  have hsub_SF : S_F ⊆ S' := Finset.subset_union_right
  have hlc_L : IsSUnit S_L F_L.leadingCoeff := by
    have hlc_eq : F_L.leadingCoeff = φ F.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective φ.injective F
    rw [hlc_eq]
    exact ((isSUnit_leadingCoeff_polyCoeffBadPlaces hF0).mono hsub_SF).baseChange L
  have hcoeff_L : ∀ i < F_L.natDegree, IsSIntegral S_L (F_L.coeff i) := by
    intro i _
    rw [Polynomial.coeff_map]
    exact ((isSIntegral_coeff_polyCoeffBadPlaces F i).mono hsub_SF).baseChange L
  have hR_int : ∀ a ∈ R, IsSIntegral S_L a := by
    intro a ha
    have ha_root : F_L.eval a = 0 :=
      (Polynomial.mem_roots hFL0).mp (Multiset.mem_toFinset.mp ha)
    exact isSIntegral_root_of_leadingCoeff_unit (by omega) hlc_L hcoeff_L ha_root
  let X_L : L := φ X
  let Y_L : L := φ Y
  have hYL0 : Y_L ≠ 0 := (map_ne_zero φ).mpr hY0
  have hXL_int : IsSIntegral S_L X_L := (hX_int.mono hsub_S).baseChange L
  have hYL_int : IsSIntegral S_L Y_L := (hY_int.mono hsub_S).baseChange L
  have hprod_unit : IsSUnit S_L (∏ a ∈ R, (X_L - a * Y_L)) := by
    have hFL_unit : IsSUnit S_L (φ (homogenizeEval F X Y)) := (hF_unit.mono hsub_S).baseChange L
    rw [map_homogenizeEval φ F X Y,
      homogenizeEval_eq_leadingCoeff_mul_prod_roots hFL0 hsp hsep_L X_L Y_L] at hFL_unit
    have hdiv := hFL_unit.div hlc_L
    have hrw : F_L.leadingCoeff * (∏ a ∈ R, (X_L - a * Y_L)) / F_L.leadingCoeff =
        ∏ a ∈ R, (X_L - a * Y_L) := mul_div_cancel_left₀ _ hlc_L.1
    rwa [hrw] at hdiv
  have hL_unit : ∀ a ∈ R, IsSUnit S_L (X_L - a * Y_L) :=
    IsSUnit.of_finset_prod_isSUnit
      (fun a ha => hXL_int.sub ((hR_int a ha).mul hYL_int)) hprod_unit
  let z_L : L := X_L / Y_L
  have hz_ne : ∀ a ∈ R, z_L - a ≠ 0 := by
    intro a ha h0
    apply (hL_unit a ha).1
    have : z_L = a := sub_eq_zero.mp h0
    dsimp only [z_L] at this
    rw [div_eq_iff hYL0] at this
    rw [this, sub_self]
  have hz_sub : ∀ a : L, z_L - a = (X_L - a * Y_L) * Y_L⁻¹ := by
    intro a
    dsimp only [z_L]
    rw [sub_mul, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hYL0, mul_one]
  have hrat13 : (z_L - α₁) / (z_L - α₃) = (X_L - α₁ * Y_L) / (X_L - α₃ * Y_L) := by
    rw [hz_sub α₁, hz_sub α₃, mul_div_mul_right _ _ (inv_ne_zero hYL0)]
  have hrat23 : (z_L - α₂) / (z_L - α₃) = (X_L - α₂ * Y_L) / (X_L - α₃ * Y_L) := by
    rw [hz_sub α₂, hz_sub α₃, mul_div_mul_right _ _ (inv_ne_zero hYL0)]
  have hu13 : IsSUnit S_L ((z_L - α₁) / (z_L - α₃)) := by
    rw [hrat13]; exact (hL_unit α₁ hα₁_R).div (hL_unit α₃ hα₃_R)
  have hu23 : IsSUnit S_L ((z_L - α₂) / (z_L - α₃)) := by
    rw [hrat23]; exact (hL_unit α₂ hα₂_R).div (hL_unit α₃ hα₃_R)
  have hcr := cross_ratio_three_punctures_height_bound (Module.finrank ℚ L) le_rfl
    h12 h23 h13.symm S_L (x := z_L)
    (fun h => hz_ne α₁ hα₁_R (by rw [h, sub_self]))
    (fun h => hz_ne α₂ hα₂_R (by rw [h, sub_self]))
    (fun h => hz_ne α₃ hα₃_R (by rw [h, sub_self]))
    hu13 hu23
  dsimp only at hcr
  have hcond_L : siegelLogConductor S_L ≤ n_K * siegelLogConductor S + B_F := by
    have h1 := siegelLogConductor_liftFinitePlaceSet_le L S'
    have h2 := siegelLogConductor_union_le S S_F
    have hm := mul_le_mul_of_nonneg_left h2 hnK_pos.le
    dsimp only [B_F, n_K] at *
    linarith
  have hpsi_L : subexpPsi (max (siegelLogConductor S_L) 16) ≤ M_aff * subexpPsi W₀ :=
    subexpPsi_affine_le hnK_pos.le hBF_nn hcond_L
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi_ge2 : 2 ≤ subexpPsi W₀ := two_le_subexpPsi (le_max_right _ _)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have hexp_L_le :
      Real.exp (C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) *
          subexpPsi (max (siegelLogConductor S_L) 16)) ≤
        Real.exp (C₁ * subexpPsi W₀) := by
    apply Real.exp_le_exp.mpr
    have hcoef_pos : 0 ≤ C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) := by
      have h20 : 0 ≤ (20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1) := by nlinarith only [hHα_nn]
      exact mul_nonneg hCL_pos.le h20
    have hm := mul_le_mul_of_nonneg_left hpsi_L hcoef_pos
    dsimp only [C₁]
    linarith
  have hzL_le :
      absoluteLogHeight z_L ≤ (5 + 4 * H_α + D_fac) * Real.exp (C₁ * subexpPsi W₀) := by
    have ha : 5 + 4 * H_α ≤ (5 + 4 * H_α) * Real.exp (C₁ * subexpPsi W₀) :=
      le_mul_of_one_le_right (by linarith) hexp_ge1
    have hb :
        D_fac * Real.exp (C_L * ((20 + 16 * H_α) * (2 * (20 + 16 * H_α) + 1)) *
            subexpPsi (max (siegelLogConductor S_L) 16)) ≤
          D_fac * Real.exp (C₁ * subexpPsi W₀) :=
      mul_le_mul_of_nonneg_left hexp_L_le hDfac_pos.le
    linarith [hcr, ha, hb]
  have hz_map : φ (X / Y) = z_L := map_div₀ φ X Y
  calc
    absoluteLogHeight (X / Y)
      ≤ 2 * n_L * absoluteLogHeight (φ (X / Y)) := absoluteLogHeight_le_baseChange (X / Y)
    _ = 2 * n_L * absoluteLogHeight z_L := by rw [hz_map]
    _ ≤ 2 * n_L * ((5 + 4 * H_α + D_fac) * Real.exp (C₁ * subexpPsi W₀)) :=
        mul_le_mul_of_nonneg_left hzL_le (by positivity)
    _ = C₀ * Real.exp (C₁ * subexpPsi W₀) := by dsimp only [C₀]; ring


/-! ## Section 4: Monic Polynomials of Prescribed Nonzero Discriminant (`3 ≤ deg P`)

Improves Győry–Le Fourn (*Acta Arithmetica* 214, 2024, Theorem 3.1, p. 320) from exponential
dependence on `siegelLogConductor S` to sub-exponential `exp (C * subexpPsi W)` with explicit
polynomial dependence on `|discr L|` across all splitting fields `[L : ℚ] ≤ d_max`. -/

/-- Exact root-difference product formula for the discriminant of a monic separable polynomial
splitting over `L`:
`∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) = (-1) ^ (m * (m - 1) / 2) * algebraMap K L P.discr`. -/
lemma prod_root_diffs_eq_sign_mul_discr
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {P : K[X]} (hmon : P.Monic) (hsep : P.Separable) (hdeg1 : 1 ≤ P.natDegree)
    (hsp : (P.map (algebraMap K L)).Splits) :
    let φ := algebraMap K L
    let P_L := P.map φ
    let R := P_L.roots.toFinset
    let m := P.natDegree
    (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
      (-1 : L) ^ (m * (m - 1) / 2) * φ P.discr := by
  intro φ P_L R m
  have hdeg_pos : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg1
  have hres_K := Polynomial.resultant_deriv hdeg_pos
  change Polynomial.resultant P P.derivative m (m - 1) =
    (-1 : K) ^ (m * (m - 1) / 2) * P.leadingCoeff * P.discr at hres_K
  rw [hmon.leadingCoeff, mul_one] at hres_K
  have hmap_res :
      Polynomial.resultant P_L P_L.derivative m (m - 1) =
        (-1 : L) ^ (m * (m - 1) / 2) * φ P.discr := by
    have hderiv_map : P_L.derivative = P.derivative.map φ := Polynomial.derivative_map P φ
    dsimp only [P_L] at hderiv_map ⊢
    rw [hderiv_map, Polynomial.resultant_map_map, hres_K, map_mul, map_pow, map_neg, map_one]
  have hm_L : P_L.natDegree = m := P.natDegree_map_eq_of_injective φ.injective
  have hmon_L : P_L.Monic := hmon.map φ
  have hnodup : P_L.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hderiv_deg : P_L.derivative.natDegree ≤ m - 1 := by
    have h := Polynomial.natDegree_derivative_le P_L
    omega
  have hres_L := Polynomial.resultant_eq_prod_eval P_L P_L.derivative (m - 1) hderiv_deg hsp
  rw [hm_L, hmon_L.leadingCoeff, one_pow, one_mul,
    multiset_map_prod_eq_finset_prod hnodup] at hres_L
  have hinner :
      (∏ α ∈ R, P_L.derivative.eval α) = ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) := by
    refine Finset.prod_congr rfl fun α hα => ?_
    have hα_mem : α ∈ P_L.roots := Multiset.mem_toFinset.mp hα
    rw [hsp.eval_root_derivative hmon_L hα_mem,
      multiset_map_prod_eq_finset_prod (hnodup.erase α),
      multiset_erase_toFinset_of_nodup hnodup α]
  rw [← hinner, ← hres_L, hmap_res]

/-- **Field-Uniform Monic Polynomial Discriminant Sub-Exponential Root-Difference &
Trace-Centered Height Theorem**:
For every degree bound `d_max : ℕ`, every number field `K` and extension `L` with
`[L : ℚ] ≤ d_max`, every finite set of places `S : Finset (FinitePlace K)`, and every monic
separable polynomial `P : K[X]` of degree `m = P.natDegree ≥ 3` that splits over `L`, has
`S`-integral coefficients (`∀ i, IsSIntegral S (P.coeff i)`), and has nonzero discriminant
`P.discr ≠ 0`:
1. Every pair of roots `α, β ∈ (P.map (algebraMap K L)).roots.toFinset` satisfies
   `absoluteLogHeight (α - β) ≤ 2 * [K : ℚ] * absoluteLogHeight P.discr + 2 * |discr L|^{C / [L : ℚ]} * exp (C * subexpPsi W_L)`.
2. Every root `α ∈ R` satisfies the trace-centered shifted height bound
   `absoluteLogHeight (α - (1 / m) * ∑ β ∈ R, β) ≤ 2 * log m + m * (2 * [K : ℚ] * absoluteLogHeight P.discr + 2 * |discr L|^{C / [L : ℚ]} * exp (C * subexpPsi W_L))`,
where `C = uniformAbcConst d_max` and
`W_L = max ([K : ℚ] * (siegelLogConductor S + 2 * absoluteLogHeight P.discr)) 16`
(and if `IsSUnit S P.discr`, `W_L` reduces directly to `max ([K : ℚ] * siegelLogConductor S) 16`
with **zero** `absoluteLogHeight P.discr` inside `subexpPsi`). -/
theorem monic_polynomial_discriminant_field_uniform_in_splitting_field (d_max : ℕ)
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (hdeg_L : Module.finrank ℚ L ≤ d_max)
    (S : Finset (FinitePlace K))
    {P : K[X]} (hmon : P.Monic) (hsep : P.Separable) (hdeg3 : 3 ≤ P.natDegree)
    (hcoeff : ∀ i : ℕ, IsSIntegral S (P.coeff i))
    (hdiscr0 : P.discr ≠ 0)
    (hsp : (P.map (algebraMap K L)).Splits) :
    let φ := algebraMap K L
    let R := (P.map φ).roots.toFinset
    let m := P.natDegree
    let C := uniformAbcConst d_max
    let W_L := max ((Module.finrank ℚ K : ℝ) *
      (siegelLogConductor S + 2 * absoluteLogHeight P.discr)) 16
    let B_diff :=
      2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr +
        2 * |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
          Real.exp (C * subexpPsi W_L)
    (∀ α ∈ R, ∀ β ∈ R, absoluteLogHeight (α - β) ≤ B_diff) ∧
    (∀ α ∈ R,
      absoluteLogHeight (α - (1 / (m : L)) * (∑ β ∈ R, β)) ≤
        2 * Real.log (m : ℝ) + (m : ℝ) * B_diff) := by
  intro φ R m C W_L B_diff
  let P_L : L[X] := P.map φ
  have hm_L : P_L.natDegree = m := P.natDegree_map_eq_of_injective φ.injective
  have hmon_L : P_L.Monic := hmon.map φ
  have hPL0 : P_L ≠ 0 := hmon_L.ne_zero
  have hnodup : P_L.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_R : R.card = m := by
    dsimp only [R, P_L, m]
    rw [multiset_toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hm_L]
  let S_δ : Finset (FinitePlace K) := S ∪ sUnitSupport P.discr hdiscr0
  let S_L : Finset (FinitePlace L) := liftFinitePlaceSet L S_δ
  have hsub_S : S ⊆ S_δ := Finset.subset_union_left
  have hsub_δ : sUnitSupport P.discr hdiscr0 ⊆ S_δ := Finset.subset_union_right
  have hnK_pos : 0 < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  have hcond_SL :
      siegelLogConductor S_L ≤
        (Module.finrank ℚ K : ℝ) * (siegelLogConductor S + 2 * absoluteLogHeight P.discr) := by
    have h1 := siegelLogConductor_liftFinitePlaceSet_le L S_δ
    have h2 := (siegelLogConductor_union_le S _).trans
      (add_le_add_right (siegelLogConductor_sUnitSupport_le hdiscr0) _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hnK_pos.le)
  have hpsi_SL : subexpPsi (max (siegelLogConductor S_L) 16) ≤ subexpPsi W_L :=
    subexpPsi_mono (le_max_right _ _) (max_le_max_right 16 hcond_SL)
  -- Every root `α ∈ R` is `S_L`-integral
  have hlc_unit : IsSUnit S_L P_L.leadingCoeff := by
    rw [hmon_L.leadingCoeff]; exact IsSUnit.one S_L
  have hcoeff_L : ∀ i < P_L.natDegree, IsSIntegral S_L (P_L.coeff i) := by
    intro i _
    rw [Polynomial.coeff_map]
    exact ((hcoeff i).mono hsub_S).baseChange L
  have hR_int : ∀ α ∈ R, IsSIntegral S_L α := by
    intro α hα
    have hroot : P_L.eval α = 0 :=
      (Polynomial.mem_roots hPL0).mp (Multiset.mem_toFinset.mp hα)
    exact isSIntegral_root_of_leadingCoeff_unit (by omega) hlc_unit hcoeff_L hroot
  -- Product of all pairwise differences equals `(-1)^{...} * φ P.discr`, which is an `S_L`-unit
  have hprod_discr := prod_root_diffs_eq_sign_mul_discr hmon hsep (by omega) hsp
  dsimp only at hprod_discr
  have hsign_discr_unit :
      IsSUnit S_L ((-1 : L) ^ (m * (m - 1) / 2) * φ P.discr) :=
    (((IsSUnit.one S_L).neg).pow _).mul
      (((isSUnit_sUnitSupport hdiscr0).mono hsub_δ).baseChange L)
  have hdiff_unit : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → IsSUnit S_L (α - β) := by
    have houter_int : ∀ x ∈ R, IsSIntegral S_L (∏ y ∈ R.erase x, (x - y)) :=
      fun x hx => IsSIntegral.finset_prod (R.erase x) fun y hy =>
        (hR_int x hx).sub (hR_int y (Finset.mem_of_mem_erase hy))
    have houter_unit : IsSUnit S_L (∏ x ∈ R, ∏ y ∈ R.erase x, (x - y)) := by
      change IsSUnit S_L (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β))
      rw [hprod_discr]
      exact hsign_discr_unit
    have hper_x := IsSUnit.of_finset_prod_isSUnit houter_int houter_unit
    intro α hα β hβ hne
    have hβ_er : β ∈ R.erase α := Finset.mem_erase.mpr ⟨hne.symm, hβ⟩
    exact IsSUnit.of_finset_prod_isSUnit
      (fun y hy => (hR_int α hα).sub (hR_int y (Finset.mem_of_mem_erase hy)))
      (hper_x α hα) β hβ_er
  -- Bound any 3-root ratio `(a - c) / (a - b)` for pairwise distinct `a, b, c ∈ R`
  let B_ratio : ℝ :=
    |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
      Real.exp (C * subexpPsi W_L)
  have hdiscrL_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hBratio_nn : 0 ≤ B_ratio :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hdiscrL_ge1) _) (Real.exp_pos _).le
  have hC_pos : 0 < C := uniformAbcConst_pos d_max
  have h3ratio :
      ∀ {a b c : L}, a ∈ R → b ∈ R → c ∈ R → a ≠ b → a ≠ c → b ≠ c →
        absoluteLogHeight ((a - c) / (a - b)) ≤ B_ratio := by
    intro a b c ha hb hc hab hac hbc
    let u : L := (a - c) / (a - b)
    have hu_unit : IsSUnit S_L u := (hdiff_unit a ha c hc hac).div (hdiff_unit a ha b hb hab)
    have h1_sub_u : 1 - u = (c - b) / (a - b) := by
      dsimp only [u]
      field_simp [sub_ne_zero.mpr hab]
      ring
    have h1u_unit : IsSUnit S_L (1 - u) := by
      rw [h1_sub_u]
      exact (hdiff_unit c hc b hb hbc.symm).div (hdiff_unit a ha b hb hab)
    have hu0 : u ≠ 0 := hu_unit.1
    have hu1 : u ≠ 1 := fun h => h1u_unit.1 (by rw [h, sub_self])
    have hrad : logarithmicRadical u ≤ siegelLogConductor S_L :=
      logarithmicRadical_le_siegelLogConductor hu0 hu1 hu_unit h1u_unit
    have hpsi_u : subexpPsi (max (logarithmicRadical u) 16) ≤ subexpPsi W_L :=
      (subexpPsi_mono (le_max_right _ _) (max_le_max_right 16 hrad)).trans hpsi_SL
    have habc := uniform_number_field_abc_discriminant_polynomial d_max hdeg_L hu0 hu1
    dsimp only at habc
    have hexp_le :
        Real.exp (C * (max (logarithmicRadical u) 16 *
            Real.log (Real.log (max (logarithmicRadical u) 16)) /
            Real.log (max (logarithmicRadical u) 16))) ≤
          Real.exp (C * subexpPsi W_L) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hpsi_u hC_pos.le
    exact habc.trans (mul_le_mul_of_nonneg_left hexp_le
      (Real.rpow_nonneg (zero_le_one.trans hdiscrL_ge1) _))
  -- Prove Part 1: `∀ α ∈ R, ∀ β ∈ R, absoluteLogHeight (α - β) ≤ B_diff`
  have hpart1 : ∀ α ∈ R, ∀ β ∈ R, absoluteLogHeight (α - β) ≤ B_diff := by
    intro α hα β hβ
    by_cases hab : α = β
    · subst hab
      rw [sub_self, absoluteLogHeight_zero]
      dsimp only [B_diff]
      have hdiscr_nn := absoluteLogHeight_nonneg P.discr
      have : 0 ≤ (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr :=
        mul_nonneg hnK_pos.le hdiscr_nn
      linarith [hBratio_nn, this]
    · -- Bound `absoluteLogHeight ((α - β) / (x - y)) ≤ 2 * B_ratio` for all `x ∈ R`, `y ∈ R.erase x`
      have hpair_ratio :
          ∀ x ∈ R, ∀ y ∈ R.erase x,
            absoluteLogHeight ((α - β) / (x - y)) ≤ 2 * B_ratio := by
        intro x hx y hy_er
        have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1
        have hy : y ∈ R := (Finset.mem_erase.mp hy_er).2
        have hxy : x ≠ y := hyx.symm
        have hinv_eq :
            absoluteLogHeight ((α - β) / (x - y)) = absoluteLogHeight ((x - y) / (α - β)) := by
          rw [← absoluteLogHeight_inv ((x - y) / (α - β)), inv_div]
        rw [hinv_eq]
        by_cases hxa : x = α
        · rw [hxa]
          by_cases hyb : y = β
          · rw [hyb, div_self (sub_ne_zero.mpr hab), absoluteLogHeight_one]
            linarith
          · have := h3ratio hα hβ hy hab (hxa ▸ hxy) (Ne.symm hyb)
            linarith
        · by_cases hxb : x = β
          · rw [hxb]
            by_cases hya : y = α
            · rw [hya]
              have hneg : (β - α) / (α - β) = -1 := by
                rw [div_eq_iff (sub_ne_zero.mpr hab)]; ring
              rw [hneg, absoluteLogHeight_neg, absoluteLogHeight_one]
              linarith
            · have hneg : (β - y) / (α - β) = -((β - y) / (β - α)) := by
                rw [div_eq_iff (sub_ne_zero.mpr hab)]
                have hba : -((β - y) / (β - α)) * (α - β) = ((β - y) / (β - α)) * (β - α) := by ring
                rw [hba, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hab))]
              rw [hneg, absoluteLogHeight_neg]
              have := h3ratio hβ hα hy (Ne.symm hab) (hxb ▸ hxy) (Ne.symm hya)
              linarith
          · by_cases hya : y = α
            · rw [hya]
              have hneg : (x - α) / (α - β) = -((α - x) / (α - β)) := by
                rw [div_eq_iff (sub_ne_zero.mpr hab), neg_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hab)]
                ring
              rw [hneg, absoluteLogHeight_neg]
              have := h3ratio hα hβ hx hab (Ne.symm hxa) (Ne.symm hxb)
              linarith
            · -- `x ∉ {α, β}` and `y ≠ α`, so `x, α, y` are pairwise distinct!
              have hsplit_xy :
                  (x - y) / (α - β) = ((x - y) / (x - α)) * (-((α - x) / (α - β))) := by
                field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hxa]; ring
              rw [hsplit_xy]
              have hm_le := absoluteLogHeight_mul_le ((x - y) / (x - α)) (-((α - x) / (α - β)))
              rw [absoluteLogHeight_neg] at hm_le
              have hr1 := h3ratio hx hα hy hxa hxy (Ne.symm hya)
              have hr2 := h3ratio hα hβ hx hab (Ne.symm hxa) (Ne.symm hxb)
              linarith
      -- Multiply over all `(x, y)` with `x ∈ R`, `y ∈ R.erase x` (`m * (m - 1)` pairs)
      let N_pairs : ℕ := (m - 1) * m
      have hN_nat_pos : 0 < N_pairs := Nat.mul_pos (by omega) (by omega)
      have hN_pos : (0 : ℝ) < (N_pairs : ℝ) := Nat.cast_pos.mpr hN_nat_pos
      have hN_ge1 : (1 : ℝ) ≤ (N_pairs : ℝ) := Nat.one_le_cast.mpr hN_nat_pos
      have hpow_eq :
          (α - β) ^ N_pairs =
            ((-1 : L) ^ (m * (m - 1) / 2) * φ P.discr) *
              (∏ x ∈ R, ∏ y ∈ R.erase x, ((α - β) / (x - y))) := by
        rw [← hprod_discr, ← Finset.prod_mul_distrib]
        have h1 :
            (∏ x ∈ R, (∏ y ∈ R.erase x, (x - y)) * (∏ y ∈ R.erase x, ((α - β) / (x - y)))) =
              ∏ x ∈ R, (α - β) ^ (m - 1) := by
          refine Finset.prod_congr rfl fun x hx => ?_
          rw [← Finset.prod_mul_distrib]
          have hcard_er : (R.erase x).card = m - 1 := by
            rw [Finset.card_erase_of_mem hx, hcard_R]
          have hinner :
              (∏ y ∈ R.erase x, (x - y) * ((α - β) / (x - y))) =
                ∏ _y ∈ R.erase x, (α - β) := by
            refine Finset.prod_congr rfl fun y hy => ?_
            exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
          rw [hinner, Finset.prod_const, hcard_er]
        rw [h1, Finset.prod_const, hcard_R, ← pow_mul]
      have hp := absoluteLogHeight_pow (α - β) N_pairs
      rw [hpow_eq] at hp
      have hmul := absoluteLogHeight_mul_le
        ((-1 : L) ^ (m * (m - 1) / 2) * φ P.discr)
        (∏ x ∈ R, ∏ y ∈ R.erase x, ((α - β) / (x - y)))
      have hsign_h :
          absoluteLogHeight ((-1 : L) ^ (m * (m - 1) / 2) * φ P.discr) ≤
            2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr := by
        have h1 := absoluteLogHeight_mul_le ((-1 : L) ^ (m * (m - 1) / 2)) (φ P.discr)
        rw [absoluteLogHeight_pow, absoluteLogHeight_neg, absoluteLogHeight_one,
          mul_zero, zero_add] at h1
        exact h1.trans (absoluteLogHeight_baseChange_le P.discr)
      have hprod_h :
          absoluteLogHeight (∏ x ∈ R, ∏ y ∈ R.erase x, ((α - β) / (x - y))) ≤
            (N_pairs : ℝ) * (2 * B_ratio) := by
        have houter := absoluteLogHeight_finset_prod_le R
          (fun x => ∏ y ∈ R.erase x, ((α - β) / (x - y)))
        have hper_x :
            ∀ x ∈ R,
              absoluteLogHeight (∏ y ∈ R.erase x, ((α - β) / (x - y))) ≤
                ((m - 1 : ℕ) : ℝ) * (2 * B_ratio) := by
          intro x hx
          have hi := (absoluteLogHeight_finset_prod_le (R.erase x)
            (fun y => (α - β) / (x - y))).trans (Finset.sum_le_sum (hpair_ratio x hx))
          rw [Finset.sum_const, Finset.card_erase_of_mem hx, hcard_R, nsmul_eq_mul] at hi
          exact hi
        have hsum_le := houter.trans (Finset.sum_le_sum hper_x)
        rw [Finset.sum_const, hcard_R, nsmul_eq_mul] at hsum_le
        have hrw : (m : ℝ) * (((m - 1 : ℕ) : ℝ) * (2 * B_ratio)) =
            (N_pairs : ℝ) * (2 * B_ratio) := by
          dsimp only [N_pairs]; push_cast; ring
        rwa [hrw] at hsum_le
      have hdiv_N :
          absoluteLogHeight (α - β) ≤
            (2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr) / (N_pairs : ℝ) +
              2 * B_ratio := by
        have hineq :
            absoluteLogHeight (α - β) * (N_pairs : ℝ) ≤
              2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr +
                (N_pairs : ℝ) * (2 * B_ratio) := by
          linarith [hp, hmul, hsign_h, hprod_h]
        have hd := (le_div_iff₀ hN_pos).mpr hineq
        rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne'] at hd
        exact hd
      have hdiscr_div :
          (2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr) / (N_pairs : ℝ) ≤
            2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr :=
        div_le_self (mul_nonneg (by positivity) (absoluteLogHeight_nonneg P.discr)) hN_ge1
      dsimp only [B_diff, B_ratio] at *
      linarith
  -- Prove Part 2: trace-centered shifted root `α - (1 / m) * ∑ β ∈ R, β`
  refine ⟨hpart1, fun α hα => ?_⟩
  have hm_ne : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift_eq :
      α - (1 / (m : L)) * (∑ β ∈ R, β) = (∑ β ∈ R, (α - β)) / (m : L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_R, nsmul_eq_mul]
    field_simp [hm_ne]
  rw [hshift_eq]
  have h1 := absoluteLogHeight_div_le (∑ β ∈ R, (α - β)) (m : L)
  have h2 := absoluteLogHeight_finset_sum_le R (fun β => α - β)
  rw [hcard_R] at h2
  have h3 : ∑ β ∈ R, absoluteLogHeight (α - β) ≤ (m : ℝ) * B_diff := by
    have hs := Finset.sum_le_sum (fun β hβ => hpart1 α hα β hβ)
    rw [Finset.sum_const, hcard_R, nsmul_eq_mul] at hs
    exact hs
  have h4 := absoluteLogHeight_natCast_le (K := L) m
  linarith

/-- **Splitting-Field Corollary for Arbitrary Monic Separable Polynomials of Degree `≥ 3`**:
Instantiating `monic_polynomial_discriminant_field_uniform_in_splitting_field` with
`L := P.SplittingField` yields explicit sub-exponential bounds in `siegelLogConductor S` on all
root differences and trace-centered shifted roots of any monic separable polynomial `P : K[X]`
(`3 ≤ P.natDegree`) with `S`-integral coefficients and `P.discr ≠ 0`. -/
theorem monic_polynomial_discriminant_subexponential_bound
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K))
    {P : K[X]} (hmon : P.Monic) (hsep : P.Separable) (hdeg3 : 3 ≤ P.natDegree)
    (hcoeff : ∀ i : ℕ, IsSIntegral S (P.coeff i))
    (hdiscr0 : P.discr ≠ 0) :
    letI : CharZero P.SplittingField := charZero_of_ringHom (algebraMap K P.SplittingField)
    letI : IsScalarTower ℚ K P.SplittingField :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ P.SplittingField := Module.Finite.trans K P.SplittingField
    letI : NumberField P.SplittingField := {}
    let φ := algebraMap K P.SplittingField
    let R := (P.map φ).roots.toFinset
    let m := P.natDegree
    let C := uniformAbcConst (Module.finrank ℚ P.SplittingField)
    let W_L := max ((Module.finrank ℚ K : ℝ) *
      (siegelLogConductor S + 2 * absoluteLogHeight P.discr)) 16
    let B_diff :=
      2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr +
        2 * |(NumberField.discr P.SplittingField : ℝ)| ^
            (C / (Module.finrank ℚ P.SplittingField : ℝ)) *
          Real.exp (C * subexpPsi W_L)
    (∀ α ∈ R, ∀ β ∈ R, absoluteLogHeight (α - β) ≤ B_diff) ∧
    (∀ α ∈ R,
      absoluteLogHeight (α - (1 / (m : P.SplittingField)) * (∑ β ∈ R, β)) ≤
        2 * Real.log (m : ℝ) + (m : ℝ) * B_diff) := by
  have : CharZero P.SplittingField := charZero_of_ringHom (algebraMap K P.SplittingField)
  have : IsScalarTower ℚ K P.SplittingField :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ P.SplittingField := Module.Finite.trans K P.SplittingField
  have : NumberField P.SplittingField := {}
  exact monic_polynomial_discriminant_field_uniform_in_splitting_field
    (Module.finrank ℚ P.SplittingField) le_rfl S hmon hsep hdeg3 hcoeff hdiscr0
    (Polynomial.SplittingField.splits P)

end TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

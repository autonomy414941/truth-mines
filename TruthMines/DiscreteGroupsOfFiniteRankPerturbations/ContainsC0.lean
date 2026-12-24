module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Subspaces isomorphic to `c₀`

If the finite subsums of a sequence in a Banach space are bounded and the terms stay away from zero,
then the space contains a subspace isomorphic to `c₀` (Bessaga and Pełczyński). Rosenthal's lemma on
matrices with bounded rows yields a subsequence that is almost biorthogonal to norming functionals,
and this subsequence is equivalent to the unit vector basis of `c₀`.
-/

@[expose] public section

open Filter Set
open scoped Topology ZeroAtInfty

namespace TruthMines.DiscreteGroupsOfFiniteRankPerturbations

/-- The normed space `X` contains a subspace isomorphic to `c₀`. -/
def ContainsC0 (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ Y : Submodule 𝕜 X, Nonempty (C₀(ℕ, 𝕜) ≃L[𝕜] Y)

/-- **Rosenthal's lemma.** A nonnegative matrix with bounded row sums has an infinite principal
submatrix whose row sums outside the diagonal are small. -/
theorem exists_injective_sum_le {ε : ℝ} (j : ℕ) (a : ℕ → ℕ → ℝ)
    (h : ∀ k, ∀ A : Finset ℕ, k ∉ A → ∑ m ∈ A, a k m ≤ ε * (j + 1)) :
    ∃ ψ : ℕ → ℕ, Function.Injective ψ ∧
      ∀ k, ∀ A : Finset ℕ, k ∉ A → ∑ m ∈ A, a (ψ k) (ψ m) ≤ ε := by
  induction j generalizing a with
  | zero => exact ⟨id, Function.injective_id, fun k A hk => by simpa using h k A hk⟩
  | succ j ih =>
    by_cases hp : ∃ p : ℕ, ∀ q, ∀ A : Finset ℕ, q ∉ A →
        ∑ m ∈ A, a (Nat.pair p q) (Nat.pair p m) ≤ ε
    · obtain ⟨p, hp⟩ := hp
      exact ⟨Nat.pair p, fun q q' h => (Nat.pair_eq_pair.mp h).2, hp⟩
    · push Not at hp
      choose q B hqB hB using hp
      let χ : ℕ → ℕ := fun p => Nat.pair p (q p)
      have hχ : Function.Injective χ := fun p p' h => (Nat.pair_eq_pair.mp h).1
      obtain ⟨ψ, hψ, hψ'⟩ := ih (fun k m => a (χ k) (χ m)) (fun k A hk => by
        have h1 : Disjoint (A.image χ) ((B k).image (Nat.pair k)) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, hbm⟩ := Finset.mem_image.mp hy
          have h2 : k = m := (Nat.pair_eq_pair.mp hbm).1
          exact hk (h2 ▸ hm)
        have h2 : χ k ∉ A.image χ ∪ (B k).image (Nat.pair k) := by
          intro hx
          rcases Finset.mem_union.mp hx with hx | hx
          · obtain ⟨m, hm, hmk⟩ := Finset.mem_image.mp hx
            exact hk (hχ hmk ▸ hm)
          · obtain ⟨b, hb, hbk⟩ := Finset.mem_image.mp hx
            have h3 : b = q k := (Nat.pair_eq_pair.mp hbk).2
            exact hqB k (h3 ▸ hb)
        have h3 := h (χ k) _ h2
        rw [Finset.sum_union h1, Finset.sum_image hχ.injOn,
          Finset.sum_image fun _ _ _ _ h => (Nat.pair_eq_pair.mp h).2] at h3
        have h4 : ε < ∑ m ∈ B k, a (χ k) (Nat.pair k m) := hB k
        push_cast at h3
        linarith)
      exact ⟨χ ∘ ψ, hχ.comp hψ, hψ'⟩

theorem sum_abs_le_of_abs_sum_le {ι : Type*} (A : Finset ι) (u : ι → ℝ) {C : ℝ}
    (h : ∀ B : Finset ι, |∑ i ∈ B, u i| ≤ C) : ∑ i ∈ A, |u i| ≤ 2 * C := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 ≤ u i)]
  have h1 : ∑ i ∈ A with 0 ≤ u i, |u i| ≤ C := by
    rw [Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2]
    exact (le_abs_self _).trans (h _)
  have h2 : ∑ i ∈ A with ¬ 0 ≤ u i, |u i| ≤ C := by
    rw [Finset.sum_congr rfl fun i hi => abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2),
      Finset.sum_neg_distrib]
    exact (neg_le_abs _).trans (h _)
  linarith

theorem norm_le_abs_re_add_abs_im {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg z) (by positivity) two_ne_zero).mp ?_
  rw [RCLike.norm_sq_eq_def, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (RCLike.re z)) (abs_nonneg (RCLike.im z))]

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If the finite subsums of `x` are bounded, then so are the sums of `‖f (x n)‖` for each bounded
functional `f`. -/
theorem sum_norm_apply_le {x : ℕ → X} {C : ℝ} (hC : ∀ A : Finset ℕ, ‖∑ n ∈ A, x n‖ ≤ C)
    (f : StrongDual 𝕜 X) (A : Finset ℕ) : ∑ n ∈ A, ‖f (x n)‖ ≤ 4 * (‖f‖ * C) := by
  have h0 : ∀ B : Finset ℕ, ‖∑ n ∈ B, f (x n)‖ ≤ ‖f‖ * C := by
    intro B
    rw [← map_sum]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC B) (norm_nonneg f))
  have h1 : ∑ n ∈ A, |RCLike.re (f (x n))| ≤ 2 * (‖f‖ * C) :=
    sum_abs_le_of_abs_sum_le A _ fun B => by
      rw [← map_sum]
      exact (RCLike.abs_re_le_norm _).trans (h0 B)
  have h2 : ∑ n ∈ A, |RCLike.im (f (x n))| ≤ 2 * (‖f‖ * C) :=
    sum_abs_le_of_abs_sum_le A _ fun B => by
      rw [← map_sum]
      exact (RCLike.abs_im_le_norm _).trans (h0 B)
  calc ∑ n ∈ A, ‖f (x n)‖ ≤ ∑ n ∈ A, (|RCLike.re (f (x n))| + |RCLike.im (f (x n))|) :=
        Finset.sum_le_sum fun n _ => norm_le_abs_re_add_abs_im _
    _ ≤ 4 * (‖f‖ * C) := by rw [Finset.sum_add_distrib]; linarith

theorem sum_norm_apply_le_of_norm_le_one {x : ℕ → X} {C : ℝ}
    (hC : ∀ A : Finset ℕ, ‖∑ n ∈ A, x n‖ ≤ C) {f : StrongDual 𝕜 X} (hf : ‖f‖ ≤ 1)
    (A : Finset ℕ) : ∑ n ∈ A, ‖f (x n)‖ ≤ 4 * C := by
  have h1 := sum_norm_apply_le hC f A
  have h2 : 0 ≤ C := by simpa using hC ∅
  have h3 := mul_le_mul_of_nonneg_right hf h2
  linarith

/-- If the finite subsums of `x` are bounded, then so are the finite sums with bounded
coefficients. -/
theorem norm_sum_smul_le {x : ℕ → X} {C : ℝ} (hC : ∀ A : Finset ℕ, ‖∑ n ∈ A, x n‖ ≤ C)
    (A : Finset ℕ) {c : ℕ → 𝕜} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ n ∈ A, ‖c n‖ ≤ M) :
    ‖∑ n ∈ A, c n • x n‖ ≤ 4 * C * M := by
  obtain ⟨f, hf, hfv⟩ := exists_dual_vector'' 𝕜 (∑ n ∈ A, c n • x n)
  calc ‖∑ n ∈ A, c n • x n‖ = ‖f (∑ n ∈ A, c n • x n)‖ := by
        rw [hfv, RCLike.norm_ofReal, abs_norm]
    _ = ‖∑ n ∈ A, c n * f (x n)‖ := by simp [map_sum]
    _ ≤ ∑ n ∈ A, M * ‖f (x n)‖ := norm_sum_le_of_le _ fun n hn => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hc n hn) (norm_nonneg _)
    _ = M * ∑ n ∈ A, ‖f (x n)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (4 * C) := mul_le_mul_of_nonneg_left (sum_norm_apply_le_of_norm_le_one hC hf A) hM
    _ = 4 * C * M := by ring

/-- **Bessaga–Pełczyński.** A Banach space contains a subspace isomorphic to `c₀` if it has a
sequence with bounded finite subsums whose terms stay away from zero. -/
theorem containsC0_of_norm_sum_le [CompleteSpace X] {x : ℕ → X} {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ A : Finset ℕ, ‖∑ n ∈ A, x n‖ ≤ C) (hx : ∀ n, δ ≤ ‖x n‖) : ContainsC0 𝕜 X := by
  classical
  choose f hf hfx using fun n => exists_dual_vector'' 𝕜 (x n)
  obtain ⟨j, hj⟩ := exists_nat_ge (4 * C / (δ / 2))
  have hrow : ∀ k, ∀ A : Finset ℕ, k ∉ A → ∑ m ∈ A, ‖f k (x m)‖ ≤ δ / 2 * (j + 1) := by
    intro k A _
    refine (sum_norm_apply_le_of_norm_le_one hC (hf k) A).trans ?_
    rw [div_le_iff₀ (half_pos hδ)] at hj
    linarith
  obtain ⟨ψ, hψ, hψ'⟩ := exists_injective_sum_le j (fun k m => ‖f k (x m)‖) hrow
  let y : ℕ → X := fun k => x (ψ k)
  have hy : ∀ A : Finset ℕ, ‖∑ n ∈ A, y n‖ ≤ C := fun A => by
    have h1 := hC (A.map ⟨ψ, hψ⟩)
    rwa [Finset.sum_map] at h1
  have hC0 : 0 ≤ C := by simpa using hC ∅
  have hsum : ∀ a : C₀(ℕ, 𝕜), Summable fun n => a n • y n := by
    intro a
    refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
    have h1 : Tendsto (fun n => a n) cofinite (𝓝 0) := by
      rw [← cocompact_eq_cofinite]
      exact a.zero_at_infty'
    have hη : 0 < ε / (4 * C + 1) := by positivity
    have h2 : ∀ᶠ n in cofinite, ‖a n‖ < ε / (4 * C + 1) := by
      have h3 := h1.eventually (Metric.ball_mem_nhds 0 hη)
      simpa using h3
    refine ⟨h2.toFinset, fun t ht => ?_⟩
    have h3 : ∀ n ∈ t, ‖a n‖ ≤ ε / (4 * C + 1) := by
      intro n hn
      by_contra! h4
      exact Finset.disjoint_left.mp ht hn (h2.mem_toFinset.mpr (not_lt.mpr h4.le))
    refine (norm_sum_smul_le hy t hη.le h3).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have ha : ∀ (a : C₀(ℕ, 𝕜)) n, ‖a n‖ ≤ ‖a‖ := fun a n => a.toBCF.norm_coe_le_norm n
  let T : C₀(ℕ, 𝕜) →ₗ[𝕜] X :=
    { toFun := fun a => ∑' n, a n • y n
      map_add' := fun a b => by
        rw [← (hsum a).tsum_add (hsum b)]
        exact tsum_congr fun n => add_smul _ _ _
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← (hsum a).tsum_const_smul c]
        exact tsum_congr fun n => mul_smul _ _ _ }
  have hT : ∀ a, HasSum (fun n => a n • y n) (T a) := fun a => (hsum a).hasSum
  have hup : ∀ a, ‖T a‖ ≤ 4 * C * ‖a‖ := fun a =>
    le_of_tendsto (hT a).norm (Eventually.of_forall fun A =>
      norm_sum_smul_le hy A (norm_nonneg a) fun n _ => ha a n)
  have hlow : ∀ a k, δ * ‖a k‖ ≤ ‖T a‖ + δ / 2 * ‖a‖ := by
    intro a k
    refine ge_of_tendsto ((hT a).norm.add_const (δ / 2 * ‖a‖)) ?_
    filter_upwards [eventually_ge_atTop {k}] with A hA
    have hkA : k ∈ A := hA (Finset.mem_singleton_self k)
    have h1 : f (ψ k) (∑ n ∈ A, a n • y n) =
        a k * (‖y k‖ : 𝕜) + ∑ n ∈ A.erase k, a n * f (ψ k) (y n) := by
      rw [map_sum, ← Finset.add_sum_erase A _ hkA]
      simp only [map_smul, smul_eq_mul]
      rw [← hfx (ψ k)]
    have h2 : ‖∑ n ∈ A.erase k, a n * f (ψ k) (y n)‖ ≤ δ / 2 * ‖a‖ := by
      calc ‖∑ n ∈ A.erase k, a n * f (ψ k) (y n)‖
          ≤ ∑ n ∈ A.erase k, ‖a‖ * ‖f (ψ k) (y n)‖ := norm_sum_le_of_le _ fun n _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (ha a n) (norm_nonneg _)
        _ = ‖a‖ * ∑ n ∈ A.erase k, ‖f (ψ k) (y n)‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖a‖ * (δ / 2) :=
            mul_le_mul_of_nonneg_left (hψ' k _ (Finset.notMem_erase k A)) (norm_nonneg a)
        _ = δ / 2 * ‖a‖ := mul_comm _ _
    have h3 : ‖f (ψ k) (∑ n ∈ A, a n • y n)‖ ≤ ‖∑ n ∈ A, a n • y n‖ := by
      simpa using (f (ψ k)).le_of_opNorm_le (hf (ψ k)) (∑ n ∈ A, a n • y n)
    have h4 : δ * ‖a k‖ ≤ ‖a k * (‖y k‖ : 𝕜)‖ := by
      rw [norm_mul, RCLike.norm_ofReal, abs_norm, mul_comm]
      exact mul_le_mul_of_nonneg_left (hx (ψ k)) (norm_nonneg _)
    have h5 : ‖a k * (‖y k‖ : 𝕜)‖ ≤ ‖f (ψ k) (∑ n ∈ A, a n • y n)‖ +
        ‖∑ n ∈ A.erase k, a n * f (ψ k) (y n)‖ := by
      have h6 : a k * (‖y k‖ : 𝕜) = f (ψ k) (∑ n ∈ A, a n • y n) -
          ∑ n ∈ A.erase k, a n * f (ψ k) (y n) := by rw [h1]; ring
      rw [h6]
      exact norm_sub_le _ _
    linarith
  have hlow' : ∀ a, δ / 2 * ‖a‖ ≤ ‖T a‖ := by
    intro a
    have h1 : ‖a‖ ≤ (‖T a‖ + δ / 2 * ‖a‖) / δ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k => ?_
      rw [le_div_iff₀ hδ, mul_comm, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact hlow a k
    rw [le_div_iff₀ hδ] at h1
    linarith
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun a h => ?_
    have h1 := hlow' a
    rw [h, norm_zero] at h1
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 (half_pos hδ))
  refine ⟨T.range, ⟨(LinearEquiv.ofInjective T hinj).toContinuousLinearEquivOfBounds (4 * C)
    (δ / 2)⁻¹ (fun a => hup a) fun z => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (LinearEquiv.ofInjective T hinj).surjective z
  rw [LinearEquiv.symm_apply_apply, le_inv_mul_iff₀ (half_pos hδ)]
  exact hlow' a

/-- The unit vectors of `c₀`. -/
def unitVector (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : C₀(ℕ, 𝕜) where
  toFun := Pi.single n 1
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(finite_singleton n).compl_mem_cofinite] with m hm
    exact (Pi.single_eq_of_ne (M := fun _ : ℕ => 𝕜) hm 1).symm

/-- A subspace isomorphic to `c₀` provides vectors `w n`, equivalent to the unit vectors of `c₀`,
together with uniformly bounded biorthogonal functionals on the whole space. -/
theorem ContainsC0.exists_biorthogonal (h : ContainsC0 𝕜 X) :
    ∃ (w : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (K : ℝ),
      (∀ m n, f m (w n) = if m = n then 1 else 0) ∧ (∀ m, ‖f m‖ ≤ K) ∧
      ∀ (A : Finset ℕ) (c : ℕ → 𝕜) (M : ℝ), 0 ≤ M → (∀ n ∈ A, ‖c n‖ ≤ M) →
        ‖∑ n ∈ A, c n • w n‖ ≤ K * M := by
  classical
  obtain ⟨Y, ⟨e⟩⟩ := h
  let J : C₀(ℕ, 𝕜) →L[𝕜] X := Y.subtypeL.comp (e : C₀(ℕ, 𝕜) →L[𝕜] Y)
  let ev : ℕ → C₀(ℕ, 𝕜) →L[𝕜] 𝕜 := fun m =>
    LinearMap.mkContinuous ⟨⟨fun a => a m, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun a => by
      rw [one_mul]
      exact a.toBCF.norm_coe_le_norm m
  have hev : ∀ m, ‖ev m‖ ≤ 1 := fun m => LinearMap.mkContinuous_norm_le _ zero_le_one _
  let q : ℕ → StrongDual 𝕜 Y := fun m => (ev m).comp (e.symm : Y →L[𝕜] C₀(ℕ, 𝕜))
  have hq : ∀ m, ‖q m‖ ≤ ‖(e.symm : Y →L[𝕜] C₀(ℕ, 𝕜))‖ := fun m => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) (hev m)
  choose f hf hfq using fun m => exists_extension_norm_eq Y (q m)
  have hJ : 0 ≤ ‖J‖ := J.opNorm_nonneg
  have he : 0 ≤ ‖(e.symm : Y →L[𝕜] C₀(ℕ, 𝕜))‖ := ContinuousLinearMap.opNorm_nonneg _
  refine ⟨fun n => J (unitVector 𝕜 n), f, ‖J‖ + ‖(e.symm : Y →L[𝕜] C₀(ℕ, 𝕜))‖, fun m n => ?_,
    fun m => ?_, fun A c M hM hc => ?_⟩
  · have h1 : f m (J (unitVector 𝕜 n)) = q m (e (unitVector 𝕜 n)) := hf m _
    have h2 : q m (e (unitVector 𝕜 n)) = (unitVector 𝕜 n) m := by
      change (e.symm (e (unitVector 𝕜 n))) m = _
      rw [e.symm_apply_apply]
    rw [h1, h2]
    exact Pi.single_apply n (1 : 𝕜) m
  · rw [hfq]
    exact (hq m).trans (le_add_of_nonneg_left hJ)
  · have h1 : ∑ n ∈ A, c n • J (unitVector 𝕜 n) = J (∑ n ∈ A, c n • unitVector 𝕜 n) := by
      simp [map_sum]
    have h2 : ‖∑ n ∈ A, c n • unitVector 𝕜 n‖ ≤ M := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le hM).mpr fun k => ?_
      have h3 : (∑ n ∈ A, c n • unitVector 𝕜 n) k = if k ∈ A then c k else 0 := by
        change ev k (∑ n ∈ A, c n • unitVector 𝕜 n) = _
        rw [map_sum]
        have h4 : ∀ n, ev k (c n • unitVector 𝕜 n) = if k = n then c n else 0 := fun n => by
          rw [map_smul]
          change c n • (Pi.single n (1 : 𝕜) : ℕ → 𝕜) k = _
          rw [Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_congr rfl fun n _ => h4 n, Finset.sum_ite_eq]
      change ‖(∑ n ∈ A, c n • unitVector 𝕜 n) k‖ ≤ M
      rw [h3]
      split_ifs with hk
      · exact hc k hk
      · rwa [norm_zero]
    rw [h1]
    refine (J.le_opNorm _).trans ?_
    calc ‖J‖ * ‖∑ n ∈ A, c n • unitVector 𝕜 n‖ ≤ ‖J‖ * M := mul_le_mul_of_nonneg_left h2 hJ
      _ ≤ (‖J‖ + ‖(e.symm : Y →L[𝕜] C₀(ℕ, 𝕜))‖) * M :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) hM

end TruthMines.DiscreteGroupsOfFiniteRankPerturbations

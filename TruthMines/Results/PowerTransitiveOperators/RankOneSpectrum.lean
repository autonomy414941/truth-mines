module

public import TruthMines.Core.OperatorTheory.Resolvent
public import TruthMines.Results.PowerTransitiveOperators.AlternatingTower
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Point Spectrum of Rank-One Perturbations of Super-Quasinilpotent Transitive Operators

This module resolves **Adi Tcaciuc's 2019 Question 1** (*J. Math. Anal. Appl.* **477** (2019),
187–195) in the negative on `ℓ²(ℕ, ℂ)` — simultaneously across **all positive powers** `T ^ m`
(`m ≥ 1`) of a single bounded linear contraction `T : ℓ2 →L[ℂ] ℓ2` — and answers the open problem
posed in Section 6 of **J. Bračič, R. Drnovšek, M. Kandić, V. Müller, and A. Peperko** (2026).

## Mathematical Architecture

Let `H` be an infinite-dimensional complex Hilbert space and `A : H →L[ℂ] H` be a bounded linear
operator with no non-trivial closed invariant subspaces (`Lat(A) = {⊥, ⊤}`) satisfying the
super-quasinilpotent factorial decay condition `IsSuperQuasinilpotent A`
(`∀ C > 0, ∃ M > 0, ∀ n, ‖A ^ n‖ ≤ M * (C ^ n / n!)`).

1. **Coordinate-Free Rank-One Characterization (`IsRankOne`)**:
   Every bounded operator `F : H →L[ℂ] H` of rank `1` (`Module.finrank ℂ (range F) = 1`,
   equivalently `F ≠ 0`, `FiniteDimensional ℂ (range F)`, and `finrank ℂ (range F) ≤ 1`) admits a
   canonical representation `F = rankOneOp x ξ` (`v ↦ ⟪ξ, v⟫_ℂ • x`) with `x ≠ 0` and `ξ ≠ 0`.
2. **Entire Neumann Resolvent & Entire Weak-Resolvent Function**:
   The series `S(z) = ∑' n : ℕ, z ^ n • A ^ n` converges in operator norm for every `z ∈ ℂ` to a
   two-sided inverse of `1 - z • A`, yielding `spectrum ℂ A = {0}` and `spectralRadius ℂ A = 0`.
   Consequently `φ(z) := z * ⟪ξ, (Ring.inverse (1 - z • A)) x⟫_ℂ` is an entire function of
   exponential type zero (`∀ ε > 0, ∃ C ≥ 1, ∀ z, ‖φ z‖ ≤ C * Real.exp (ε * ‖z‖)`).
3. **Non-Polynomiality from Transitivity**:
   Because `H` is infinite-dimensional, `x ≠ 0`, `ξ ≠ 0`, and `Lat(A) = {⊥, ⊤}`, infinitely many
   Taylor coefficients `⟪ξ, (A ^ n) x⟫_ℂ` are non-zero (`∀ N, ∃ n ≥ N, ⟪ξ, (A ^ n) x⟫_ℂ ≠ 0`).
4. **Zero-Set Infinitude for Exponential Type Zero Entire Functions**:
   Any entire function `f : ℂ → ℂ` of exponential type zero with `f 0 ≠ 0` and only finitely many
   zeros factors via `dslope` as `f z = P.eval z * h z` (`P.Monic`, `h` entire and zero-free).
   Constructing a global logarithmic primitive `g` (`h z = h 0 * exp (g z)`, `g 0 = 0`) via
   Morera's theorem on `ℂ`, bounding `‖h‖` on large disks via the maximum modulus principle, and
   applying the Borel–Carathéodory theorem forces `g ≡ 0`, making `f` a polynomial.
5. **Infinitely Many Non-Zero Eigenvalues & Trivial Spectral-Radius Stability Set**:
   For every `α ∈ ℂ \ {0}` and every rank-one `F = rankOneOp x ξ`, `φ(z) = α⁻¹` has infinitely
   many roots `z ≠ 0`, each producing an explicit non-zero eigenvector `v(z) = z • (S(z) x)` with
   `(A + α • F) (v(z)) = z⁻¹ • v(z)`. Thus `{μ ∈ σ_p(A + α • F) | μ ≠ 0}` is infinite,
   `0 < spectralRadius ℂ (A + α • F)`, and `{α : ℂ | spectralRadius ℂ (A + α • F) ≤
   spectralRadius ℂ A} = {0}`.
-/

open Polynomial Module Filter Topology Metric Set
open scoped InnerProductSpace ENNReal NNReal
open TruthMines.Core
open TruthMines.Core.OperatorTheory

noncomputable section

@[expose] public section

namespace TruthMines.Results.PowerTransitiveOperators

/-! ## Section 1: Coordinate-free rank-one operators on complex Hilbert spaces -/

section RankOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bounded rank-one operator `v ↦ ⟪ξ, v⟫_ℂ • x` on a complex inner product space `H`. -/
def rankOneOp (x ξ : H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟪ξ, v⟫_ℂ • x
      map_add' := fun u v => by rw [inner_add_right, add_smul]
      map_smul' := fun c v => by rw [inner_smul_right, RingHom.id_apply, mul_smul] }
    (‖ξ‖ * ‖x‖)
    fun v => by
      change ‖⟪ξ, v⟫_ℂ • x‖ ≤ ‖ξ‖ * ‖x‖ * ‖v‖
      rw [norm_smul]
      calc ‖⟪ξ, v⟫_ℂ‖ * ‖x‖
          ≤ (‖ξ‖ * ‖v‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm ξ v) (norm_nonneg x)
        _ = ‖ξ‖ * ‖x‖ * ‖v‖ := by ring

@[simp]
theorem rankOneOp_apply (x ξ v : H) : rankOneOp x ξ v = ⟪ξ, v⟫_ℂ • x := rfl

/-- Bounded linear functional `v ↦ ⟪ξ, v⟫_ℂ`. -/
def innerRightCLM (ξ : H) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟪ξ, v⟫_ℂ
      map_add' := fun u v => inner_add_right ξ u v
      map_smul' := fun c v => by simp [inner_smul_right] }
    ‖ξ‖
    fun v => norm_inner_le_norm ξ v

@[simp]
theorem innerRightCLM_apply (ξ v : H) : innerRightCLM ξ v = ⟪ξ, v⟫_ℂ := rfl

/-- A bounded linear operator `F : H →L[ℂ] H` is a (non-zero) rank-one operator if its range is
one-dimensional over `ℂ`. Note that `Module.finrank ℂ W = 1` automatically forces
`FiniteDimensional ℂ W` (since infinite-dimensional modules have `finrank = 0 ≠ 1`). -/
def IsRankOne (F : H →L[ℂ] H) : Prop :=
  Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1

/-- `IsRankOne F` is equivalent to `F ≠ 0` together with finite-dimensionality of `range F` and
`finrank ℂ (range F) ≤ 1`. -/
theorem isRankOne_iff_ne_zero_and_finrank_le_one (F : H →L[ℂ] H) :
    IsRankOne F ↔
      F ≠ 0 ∧ FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
        Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ 1 := by
  unfold IsRankOne
  constructor
  · intro h1
    have hfd : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
      FiniteDimensional.of_finrank_pos (by omega)
    have hne : F ≠ 0 := by
      rintro rfl
      have hbot : LinearMap.range (0 : H →L[ℂ] H).toLinearMap = ⊥ := LinearMap.range_zero
      rw [hbot, finrank_bot] at h1
      omega
    exact ⟨hne, hfd, by omega⟩
  · rintro ⟨hne, hfd, hle⟩
    have hex : ∃ v₀ : H, F v₀ ≠ 0 := by
      by_contra h
      exact hne (ContinuousLinearMap.ext fun v => not_ne_iff.mp fun hfv => h ⟨v, hfv⟩)
    obtain ⟨v₀, hv₀⟩ := hex
    let w₀ : LinearMap.range F.toLinearMap := ⟨F v₀, v₀, rfl⟩
    have hw₀ : w₀ ≠ 0 := fun h => hv₀ (congrArg Subtype.val h)
    have hpos : 1 ≤ Module.finrank ℂ (LinearMap.range F.toLinearMap) := by
      rw [← finrank_span_singleton (K := ℂ) hw₀]
      exact Submodule.finrank_le _
    omega

/-- Coordinate-free representation of bounded rank-one operators on a Hilbert space:
`IsRankOne F` holds if and only if `F = rankOneOp x ξ` for some `x ≠ 0` and `ξ ≠ 0`. -/
theorem isRankOne_iff_exists_rankOneOp [CompleteSpace H] (F : H →L[ℂ] H) :
    IsRankOne F ↔ ∃ x ξ : H, x ≠ 0 ∧ ξ ≠ 0 ∧ F = rankOneOp x ξ := by
  constructor
  · intro hF
    obtain ⟨hne, hfd, _⟩ := (isRankOne_iff_ne_zero_and_finrank_le_one F).mp hF
    have hex : ∃ v₀ : H, F v₀ ≠ 0 := by
      by_contra h
      exact hne (ContinuousLinearMap.ext fun v => not_ne_iff.mp fun hfv => h ⟨v, hfv⟩)
    obtain ⟨v₀, hv₀⟩ := hex
    set x : H := F v₀
    have hx : x ≠ 0 := hv₀
    let W := LinearMap.range F.toLinearMap
    let w₀ : W := ⟨x, v₀, rfl⟩
    have hw₀ : w₀ ≠ 0 := fun h => hx (congrArg Subtype.val h)
    have hspan_top : Submodule.span ℂ ({w₀} : Set W) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hw₀]
      exact hF.symm
    set ξ : H := (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) • (ContinuousLinearMap.adjoint F x)
    have hFeq : F = rankOneOp x ξ := by
      ext v
      have hv_mem : (⟨F v, v, rfl⟩ : W) ∈ Submodule.span ℂ ({w₀} : Set W) := by
        rw [hspan_top]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
      have hFv : F v = c • x := (congrArg Subtype.val hc).symm
      have hinner : ⟪ξ, v⟫_ℂ = c := by
        have hnx0 : (‖x‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
        have hnxC : (((‖x‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hnx0
        calc ⟪ξ, v⟫_ℂ
            = starRingEnd ℂ (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) *
                ⟪ContinuousLinearMap.adjoint F x, v⟫_ℂ := inner_smul_left _ _ _
          _ = (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪x, F v⟫_ℂ := by
                rw [Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]
          _ = (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) * (c * ⟪x, x⟫_ℂ) := by
                rw [hFv, inner_smul_right]
          _ = c * ((((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) * (((‖x‖ ^ 2 : ℝ) : ℂ))) := by
                have hxx : ⟪x, x⟫_ℂ = (((‖x‖ ^ 2 : ℝ) : ℂ)) := by
                  simp [inner_self_eq_norm_sq_to_K]
                rw [hxx]
                ring
          _ = c := by
                rw [← Complex.ofReal_mul, inv_mul_cancel₀ hnx0, Complex.ofReal_one, mul_one]
      rw [rankOneOp_apply, hinner, hFv]
    have hξ : ξ ≠ 0 := by
      intro h0
      have : F v₀ = 0 := by rw [hFeq, rankOneOp_apply, h0, inner_zero_left, zero_smul]
      exact hx this
    exact ⟨x, ξ, hx, hξ, hFeq⟩
  · rintro ⟨x, ξ, hx, hξ, rfl⟩
    unfold IsRankOne
    have hrange : LinearMap.range (rankOneOp x ξ).toLinearMap = Submodule.span ℂ ({x} : Set H) := by
      apply le_antisymm
      · rintro y ⟨v, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨⟪ξ, v⟫_ℂ, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        have hξ0 : ⟪ξ, ξ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ
        refine ⟨(⟪ξ, ξ⟫_ℂ)⁻¹ • ξ, ?_⟩
        change ⟪ξ, (⟪ξ, ξ⟫_ℂ)⁻¹ • ξ⟫_ℂ • x = x
        rw [inner_smul_right, inv_mul_cancel₀ hξ0, one_smul]
    rw [hrange, finrank_span_singleton hx]

end RankOne

/-! ## Section 2: Entire Neumann resolvent and entire weak-resolvent function -/

section NeumannAndWeakResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- Provide the `NormedSpace ℂ H` instance directly for Lean's unifier on operator algebras.
noncomputable local instance : NormedSpace ℂ H := InnerProductSpace.toNormedSpace

private def evalCLM (x : H) : (H →L[ℂ] H) →L[ℂ] H :=
  ContinuousLinearMap.apply ℂ H x

omit [CompleteSpace H] in
@[simp]
private theorem evalCLM_apply (x : H) (B : H →L[ℂ] H) : evalCLM x B = B x := rfl

private theorem real_exp_eq_tsum_pow_div_factorial (t : ℝ) :
    Real.exp t = ∑' n : ℕ, t ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Entire Neumann series `∑' n : ℕ, z ^ n • A ^ n` for a super-quasinilpotent operator `A`. -/
def neumannSeries (A : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  ∑' n : ℕ, z ^ n • A ^ n

theorem summable_neumannSeries_and_norm_le {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ,
      Summable (fun n : ℕ => z ^ n • A ^ n) ∧
        ‖neumannSeries A z‖ ≤ M * Real.exp (ε * ‖z‖) := by
  obtain ⟨M, hM0, hM⟩ := hA ε hε
  refine ⟨M, hM0, fun z => ?_⟩
  have hdom : Summable (fun n : ℕ => M * ((ε * ‖z‖) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (ε * ‖z‖)).mul_left M
  have hterm : ∀ n : ℕ, ‖z ^ n • A ^ n‖ ≤ M * ((ε * ‖z‖) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [norm_smul, norm_pow]
    calc ‖z‖ ^ n * ‖A ^ n‖
        ≤ ‖z‖ ^ n * (M * (ε ^ n / (n.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (hM n) (pow_nonneg (norm_nonneg z) n)
      _ = M * ((ε * ‖z‖) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]
          ring
  have hsum_norm : Summable (fun n : ℕ => ‖z ^ n • A ^ n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
  have hsum : Summable (fun n : ℕ => z ^ n • A ^ n) := .of_norm hsum_norm
  refine ⟨hsum, ?_⟩
  unfold neumannSeries
  calc ‖∑' n : ℕ, z ^ n • A ^ n‖
      ≤ ∑' n : ℕ, ‖z ^ n • A ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, M * ((ε * ‖z‖) ^ n / (n.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum hterm hdom
    _ = M * Real.exp (ε * ‖z‖) := by
        rw [tsum_mul_left, real_exp_eq_tsum_pow_div_factorial]

theorem summable_neumannSeries {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A) (z : ℂ) :
    Summable (fun n : ℕ => z ^ n • A ^ n) := by
  obtain ⟨_, _, h⟩ := summable_neumannSeries_and_norm_le hA one_pos
  exact (h z).1

theorem one_sub_smul_mul_neumannSeries {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A) (z : ℂ) :
    (1 - z • A) * neumannSeries A z = 1 := by
  have hs := summable_neumannSeries hA z
  have hmul : (z • A) * neumannSeries A z = ∑' n : ℕ, z ^ (n + 1) • A ^ (n + 1) := by
    unfold neumannSeries
    rw [← hs.tsum_mul_left (z • A)]
    congr 1
    ext n
    rw [smul_mul_smul_comm, ← pow_succ', ← pow_succ']
  have hsplit : neumannSeries A z = 1 + ∑' n : ℕ, z ^ (n + 1) • A ^ (n + 1) := by
    unfold neumannSeries
    rw [hs.tsum_eq_zero_add]
    simp
  rw [sub_mul, one_mul, hmul, hsplit]
  abel

theorem neumannSeries_mul_one_sub_smul {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A) (z : ℂ) :
    neumannSeries A z * (1 - z • A) = 1 := by
  have hs := summable_neumannSeries hA z
  have hmul : neumannSeries A z * (z • A) = ∑' n : ℕ, z ^ (n + 1) • A ^ (n + 1) := by
    unfold neumannSeries
    rw [← hs.tsum_mul_right (z • A)]
    congr 1
    ext n
    rw [smul_mul_smul_comm, ← pow_succ, ← pow_succ]
  have hsplit : neumannSeries A z = 1 + ∑' n : ℕ, z ^ (n + 1) • A ^ (n + 1) := by
    unfold neumannSeries
    rw [hs.tsum_eq_zero_add]
    simp
  rw [mul_sub, mul_one, hmul, hsplit]
  abel

theorem isUnit_one_sub_smul_of_superQuasinilpotent {A : H →L[ℂ] H}
    (hA : IsSuperQuasinilpotent A) (z : ℂ) :
    IsUnit (1 - z • A) :=
  ⟨⟨1 - z • A, neumannSeries A z, one_sub_smul_mul_neumannSeries hA z,
    neumannSeries_mul_one_sub_smul hA z⟩, rfl⟩

theorem ringInverse_one_sub_smul_eq_neumannSeries {A : H →L[ℂ] H}
    (hA : IsSuperQuasinilpotent A) (z : ℂ) :
    Ring.inverse (1 - z • A) = neumannSeries A z :=
  ringInverse_eq_of_mul_eq_one
    (one_sub_smul_mul_neumannSeries hA z)
    (neumannSeries_mul_one_sub_smul hA z)

omit [CompleteSpace H] in
private theorem nontrivial_of_not_finiteDimensional (hinf : ¬ FiniteDimensional ℂ H) :
    Nontrivial H := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hinf inferInstance

/-- Every super-quasinilpotent operator on an infinite-dimensional Hilbert space has
`spectrum ℂ A = {0}` and `spectralRadius ℂ A = 0`. -/
theorem spectrum_and_spectralRadius_of_superQuasinilpotent
    (hinf : ¬ FiniteDimensional ℂ H) {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A) :
    spectrum ℂ A = {0} ∧ spectralRadius ℂ A = 0 := by
  have _ : Nontrivial H := nontrivial_of_not_finiteDimensional hinf
  have hsub : spectrum ℂ A ⊆ {0} := by
    intro μ hμ
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hw : μ⁻¹ ≠ 0 := inv_ne_zero hne
    have hu := isUnit_one_sub_smul_of_superQuasinilpotent hA μ⁻¹
    rw [isUnit_one_sub_smul_iff hw, inv_inv] at hu
    exact hμ hu
  have hzero : (0 : ℂ) ∈ spectrum ℂ A := by
    by_contra h0
    have hu0 : IsUnit (algebraMap ℂ (H →L[ℂ] H) 0 - A) := by
      rwa [spectrum.mem_iff, not_not] at h0
    rw [map_zero, zero_sub, IsUnit.neg_iff] at hu0
    obtain ⟨u, hu⟩ := hu0
    let B : H →L[ℂ] H := ↑u⁻¹
    have hBA : B * A = 1 := by rw [← hu]; exact u.inv_mul
    have hpow_one : ∀ n : ℕ, B ^ n * A ^ n = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc B ^ (n + 1) * A ^ (n + 1)
            = B ^ n * (B * (A * A ^ n)) := by rw [pow_succ, pow_succ', mul_assoc]
          _ = B ^ n * ((B * A) * A ^ n) := by rw [mul_assoc B A (A ^ n)]
          _ = B ^ n * A ^ n := by rw [hBA, one_mul]
          _ = 1 := ih
    let C : ℝ := (‖B‖ + 1)⁻¹
    have hC0 : 0 < C := inv_pos.mpr (by positivity)
    obtain ⟨M, hM0, hM⟩ := hA C hC0
    obtain ⟨N, hN⟩ := exists_nat_gt M
    let n : ℕ := N + 1
    have hn1 : 1 ≤ n := by omega
    have hBC_le : ‖B‖ * C ≤ 1 := by
      dsimp only [C]
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      linarith
    have h1_norm : ‖(1 : H →L[ℂ] H)‖ = 1 := norm_one
    have hle : (1 : ℝ) ≤ M * (1 / (n.factorial : ℝ)) := by
      calc (1 : ℝ)
          = ‖(1 : H →L[ℂ] H)‖ := h1_norm.symm
        _ = ‖B ^ n * A ^ n‖ := by rw [hpow_one n]
        _ ≤ ‖B ^ n‖ * ‖A ^ n‖ := norm_mul_le _ _
        _ ≤ ‖B‖ ^ n * (M * (C ^ n / (n.factorial : ℝ))) :=
            mul_le_mul (norm_pow_le' B (by omega)) (hM n) (norm_nonneg _) (by positivity)
        _ = M * ((‖B‖ * C) ^ n / (n.factorial : ℝ)) := by
            rw [mul_pow]; ring
        _ ≤ M * (1 / (n.factorial : ℝ)) := by
            gcongr
            exact pow_le_one₀ (by positivity) hBC_le
    have hfac_ge : (n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial n
    have hMn : M < (n.factorial : ℝ) := by
      have : (N : ℝ) < (n : ℝ) := by
        dsimp only [n]; push_cast; linarith
      linarith
    have hlt : M * (1 / (n.factorial : ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one (by exact_mod_cast Nat.factorial_pos n)]
      exact hMn
    linarith
  have hspec : spectrum ℂ A = {0} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hzero)
  refine ⟨hspec, ?_⟩
  rw [_root_.spectralRadius_eq_of_unital, hspec]
  simp

/-- The weak-resolvent function `φ(z) := z * ⟪ξ, (Ring.inverse (1 - z • A)) x⟫_ℂ`. -/
def weakResolvent (A : H →L[ℂ] H) (x ξ : H) (z : ℂ) : ℂ :=
  z * ⟪ξ, (Ring.inverse (1 - z • A)) x⟫_ℂ

omit [CompleteSpace H] in
@[simp]
theorem weakResolvent_zero (A : H →L[ℂ] H) (x ξ : H) : weakResolvent A x ξ 0 = 0 := by
  simp [weakResolvent]

theorem differentiable_weakResolvent {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A) (x ξ : H) :
    Differentiable ℂ (weakResolvent A x ξ) := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Ring.inverse (1 - w • A)) z :=
    differentiableAt_ringInverse_one_sub_smul A (isUnit_one_sub_smul_of_superQuasinilpotent hA z)
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerRightCLM ξ).comp (evalCLM x)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => L (Ring.inverse (1 - w • A))) z :=
    L.differentiableAt.comp z h1
  exact differentiableAt_id.mul h2

theorem weakResolvent_eq_tsum {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A) (x ξ : H) (z : ℂ) :
    weakResolvent A x ξ z = ∑' n : ℕ, ⟪ξ, (A ^ n) x⟫_ℂ * z ^ (n + 1) := by
  unfold weakResolvent
  rw [ringInverse_one_sub_smul_eq_neumannSeries hA z]
  have hs := summable_neumannSeries hA z
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerRightCLM ξ).comp (evalCLM x)
  have hL : ⟪ξ, (neumannSeries A z) x⟫_ℂ = L (neumannSeries A z) := rfl
  rw [hL, neumannSeries, L.map_tsum hs, ← tsum_mul_left]
  congr 1
  ext n
  change z * L (z ^ n • A ^ n) = ⟪ξ, (A ^ n) x⟫_ℂ * z ^ (n + 1)
  rw [map_smul, smul_eq_mul]
  change z * (z ^ n * ⟪ξ, (A ^ n) x⟫_ℂ) = ⟪ξ, (A ^ n) x⟫_ℂ * z ^ (n + 1)
  rw [pow_succ']
  ring

theorem weakResolvent_exponential_type_zero {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A)
    (x ξ : H) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ,
      ‖weakResolvent A x ξ z‖ ≤ C * Real.exp (ε * ‖z‖) := by
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := summable_neumannSeries_and_norm_le hA (half_pos hε)
  let C : ℝ := max 1 ((2 / ε) * ‖ξ‖ * ‖x‖ * M)
  refine ⟨C, le_max_left _ _, fun z => ?_⟩
  unfold weakResolvent
  rw [ringInverse_one_sub_smul_eq_neumannSeries hA z, norm_mul]
  have hinner : ‖⟪ξ, (neumannSeries A z) x⟫_ℂ‖ ≤ ‖ξ‖ * ‖x‖ * (M * Real.exp ((ε / 2) * ‖z‖)) := by
    calc ‖⟪ξ, (neumannSeries A z) x⟫_ℂ‖
        ≤ ‖ξ‖ * ‖(neumannSeries A z) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖neumannSeries A z‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((neumannSeries A z).le_opNorm x) (norm_nonneg ξ)
      _ = ‖ξ‖ * ‖x‖ * ‖neumannSeries A z‖ := by ring
      _ ≤ ‖ξ‖ * ‖x‖ * (M * Real.exp ((ε / 2) * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hM z).2 (by positivity)
  have hz_exp : ‖z‖ ≤ (2 / ε) * Real.exp ((ε / 2) * ‖z‖) := by
    have h1 : (ε / 2) * ‖z‖ ≤ Real.exp ((ε / 2) * ‖z‖) :=
      (by linarith : (ε / 2) * ‖z‖ ≤ (ε / 2) * ‖z‖ + 1).trans (Real.add_one_le_exp _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / ε)
    have h3 : (2 / ε) * ((ε / 2) * ‖z‖) = ‖z‖ := by field_simp [hε.ne']
    rwa [h3] at h2
  calc ‖z‖ * ‖⟪ξ, (neumannSeries A z) x⟫_ℂ‖
      ≤ ((2 / ε) * Real.exp ((ε / 2) * ‖z‖)) *
          (‖ξ‖ * ‖x‖ * (M * Real.exp ((ε / 2) * ‖z‖))) :=
        mul_le_mul hz_exp hinner (norm_nonneg _) (by positivity)
    _ = ((2 / ε) * ‖ξ‖ * ‖x‖ * M) *
          (Real.exp ((ε / 2) * ‖z‖) * Real.exp ((ε / 2) * ‖z‖)) := by ring
    _ = ((2 / ε) * ‖ξ‖ * ‖x‖ * M) * Real.exp (ε * ‖z‖) := by
        rw [← Real.exp_add]
        congr 2
        ring
    _ ≤ C * Real.exp (ε * ‖z‖) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- If `weakResolvent A x ξ` agrees everywhere with a polynomial `Q`, then all Taylor coefficients
`⟪ξ, (A ^ n) x⟫_ℂ` beyond `Q.natDegree` vanish. -/
theorem coeff_eq_zero_of_weakResolvent_eq_poly {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A)
    (x ξ : H) (Q : ℂ[X]) (hQ : ∀ z : ℂ, weakResolvent A x ξ z = Q.eval z) :
    ∀ n : ℕ, Q.natDegree ≤ n → ⟪ξ, (A ^ n) x⟫_ℂ = 0 := by
  classical
  have hQ0 : Q.coeff 0 = 0 := by
    have h := hQ 0
    rw [weakResolvent_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact h.symm
  let c : ℕ → ℂ := fun k => ⟪ξ, (A ^ k) x⟫_ℂ
  let q : ℕ → ℂ := fun k => Q.coeff (k + 1)
  let d : ℕ → ℂ := fun k => c k - q k
  have hc_sum : Summable (fun k : ℕ => ‖c k‖) := by
    obtain ⟨M, hM0, hM⟩ := hA 1 one_pos
    refine .of_norm_bounded
      ((Real.summable_pow_div_factorial 1).mul_left (‖ξ‖ * ‖x‖ * M)) fun k => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖⟪ξ, (A ^ k) x⟫_ℂ‖
        ≤ ‖ξ‖ * ‖(A ^ k) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖A ^ k‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((A ^ k).le_opNorm x) (norm_nonneg ξ)
      _ = ‖ξ‖ * ‖x‖ * ‖A ^ k‖ := by ring
      _ ≤ ‖ξ‖ * ‖x‖ * (M * ((1 : ℝ) ^ k / (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (hM k) (by positivity)
      _ = (‖ξ‖ * ‖x‖ * M) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by ring
  have hq_vanish : ∀ k : ℕ, Q.natDegree ≤ k → q k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hq_sum : Summable (fun k : ℕ => ‖q k‖) :=
    summable_of_ne_finset_zero (s := Finset.range Q.natDegree) fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      simp [hq_vanish k hk]
  have hd_sum : Summable (fun k : ℕ => ‖d k‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sub_le (c k) (q k)) (hc_sum.add hq_sum)
  have htsum_zero : ∀ z : ℂ, ‖z‖ ≤ 1 → (∑' k : ℕ, d k * z ^ (k + 1)) = 0 := by
    intro z hz1
    have hcz : Summable (fun k : ℕ => c k * z ^ (k + 1)) := by
      refine .of_norm_bounded hc_sum fun k => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)
    have hqz : Summable (fun k : ℕ => q k * z ^ (k + 1)) :=
      summable_of_ne_finset_zero (s := Finset.range Q.natDegree) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        simp [hq_vanish k hk]
    have hq_tsum : (∑' k : ℕ, q k * z ^ (k + 1)) = Q.eval z := by
      rw [tsum_eq_sum (s := Finset.range Q.natDegree) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk; simp [hq_vanish k hk]]
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      simp [q, hQ0]
    have hsub_eq : (fun k : ℕ => d k * z ^ (k + 1)) =
        fun k : ℕ => c k * z ^ (k + 1) - q k * z ^ (k + 1) := by
      ext k; dsimp only [d]; ring
    rw [hsub_eq, hcz.tsum_sub hqz, ← weakResolvent_eq_tsum hA x ξ z, hq_tsum, hQ z, sub_self]
  intro n hn
  have hdn : d n = c n := by
    dsimp only [d]; rw [hq_vanish n hn, sub_zero]
  change c n = 0
  rw [← hdn]
  by_contra hne
  have hex : ∃ k : ℕ, d k ≠ 0 := ⟨n, hne⟩
  obtain ⟨m₀, hm₀_ne, hm₀_min⟩ : ∃ m₀ : ℕ, d m₀ ≠ 0 ∧ ∀ k < m₀, d k = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_ne_iff.mp (Nat.find_min hex hk)⟩
  have hB_sum : Summable (fun j : ℕ => ‖d (j + 1 + m₀)‖) := by
    have := (summable_nat_add_iff (m₀ + 1)).mpr hd_sum
    refine this.congr fun j => ?_
    congr 2; omega
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = ∑' j : ℕ, ‖d (j + 1 + m₀)‖ := ⟨_, rfl⟩
  have hB_nonneg : 0 ≤ B := hB_eq ▸ tsum_nonneg fun _ => norm_nonneg _
  have hdm_pos : 0 < ‖d m₀‖ := norm_pos_iff.mpr hm₀_ne
  obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, t = min 1 (‖d m₀‖ / (2 * (B + 1))) := ⟨_, rfl⟩
  have ht_pos : 0 < t := ht_eq ▸ lt_min one_pos (by positivity)
  have ht_le_one : t ≤ 1 := ht_eq ▸ min_le_left _ _
  have ht_le2 : t ≤ ‖d m₀‖ / (2 * (B + 1)) := ht_eq ▸ min_le_right _ _
  obtain ⟨z, hz_eq⟩ : ∃ z : ℂ, z = (t : ℂ) := ⟨_, rfl⟩
  have hz_norm : ‖z‖ = t := by rw [hz_eq]; simp [Real.norm_of_nonneg ht_pos.le]
  have hz_le_one : ‖z‖ ≤ 1 := hz_norm.le.trans ht_le_one
  have hz_ne : z ≠ 0 := hz_eq ▸ Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hdz_sum : Summable (fun k : ℕ => d k * z ^ (k + 1)) := by
    refine .of_norm_bounded hd_sum fun k => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz_le_one)
  have hshift_sum : Summable (fun j : ℕ => d (j + m₀) * z ^ (j + m₀ + 1)) :=
    (summable_nat_add_iff m₀).mpr hdz_sum
  have htail_sum_norm : Summable (fun j : ℕ => ‖d (j + 1 + m₀) * z ^ j‖) := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hB_sum
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz_le_one)
  have h0_eq := htsum_zero z hz_le_one
  rw [← hdz_sum.sum_add_tsum_nat_add m₀] at h0_eq
  have hpref : (∑ k ∈ Finset.range m₀, d k * z ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hm₀_min k (Finset.mem_range.mp hk), zero_mul]
  rw [hpref, zero_add, hshift_sum.tsum_eq_zero_add] at h0_eq
  simp only [zero_add] at h0_eq
  have hfactor : (∑' j : ℕ, d (j + 1 + m₀) * z ^ (j + 1 + m₀ + 1)) =
      z ^ (m₀ + 2) * ∑' j : ℕ, d (j + 1 + m₀) * z ^ j := by
    rw [← tsum_mul_left]
    congr 1
    ext j
    have hexp : j + 1 + m₀ + 1 = (m₀ + 2) + j := by omega
    rw [hexp, pow_add]
    ring
  rw [hfactor] at h0_eq
  have hpow_fac : d m₀ * z ^ (m₀ + 1) + z ^ (m₀ + 2) * (∑' j : ℕ, d (j + 1 + m₀) * z ^ j) =
      z ^ (m₀ + 1) * (d m₀ + z * ∑' j : ℕ, d (j + 1 + m₀) * z ^ j) := by
    have : m₀ + 2 = (m₀ + 1) + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [hpow_fac] at h0_eq
  have hinner_zero : d m₀ + z * (∑' j : ℕ, d (j + 1 + m₀) * z ^ j) = 0 :=
    (mul_eq_zero.mp h0_eq).resolve_left (pow_ne_zero _ hz_ne)
  have hdm_eq : d m₀ = -(z * ∑' j : ℕ, d (j + 1 + m₀) * z ^ j) :=
    eq_neg_of_add_eq_zero_left hinner_zero
  have htail_norm : ‖∑' j : ℕ, d (j + 1 + m₀) * z ^ j‖ ≤ B := by
    calc ‖∑' j : ℕ, d (j + 1 + m₀) * z ^ j‖
        ≤ ∑' j : ℕ, ‖d (j + 1 + m₀) * z ^ j‖ := norm_tsum_le_tsum_norm htail_sum_norm
      _ ≤ ∑' j : ℕ, ‖d (j + 1 + m₀)‖ := by
          refine htail_sum_norm.tsum_le_tsum (fun j => ?_) hB_sum
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz_le_one)
      _ = B := hB_eq.symm
  have hbound : ‖d m₀‖ ≤ t * B := by
    calc ‖d m₀‖
        = ‖z‖ * ‖∑' j : ℕ, d (j + 1 + m₀) * z ^ j‖ := by rw [hdm_eq, norm_neg, norm_mul]
      _ = t * ‖∑' j : ℕ, d (j + 1 + m₀) * z ^ j‖ := by rw [hz_norm]
      _ ≤ t * B := mul_le_mul_of_nonneg_left htail_norm ht_pos.le
  have hstrict : t * B < ‖d m₀‖ := by
    calc t * B
        ≤ (‖d m₀‖ / (2 * (B + 1))) * B := mul_le_mul_of_nonneg_right ht_le2 hB_nonneg
      _ < (‖d m₀‖ / (2 * (B + 1))) * (2 * (B + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          linarith
      _ = ‖d m₀‖ := div_mul_cancel₀ _ (by positivity)
  linarith

end NeumannAndWeakResolvent

/-! ## Section 3: Infinitely many non-zero orbit inner products from transitivity -/

section OrbitNonvanishing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable local instance : NormedSpace ℂ H := InnerProductSpace.toNormedSpace

omit [CompleteSpace H] in
/-- On an infinite-dimensional Hilbert space `H`, if `A` has no non-trivial closed invariant
subspaces, then for any non-zero `x, ξ ∈ H`, infinitely many matrix coefficients `⟪ξ, (A ^ n) x⟫_ℂ`
are non-zero. -/
theorem frequently_inner_pow_ne_zero (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H}
    (hlat : ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ v ∈ M, A v ∈ M) → M = ⊥ ∨ M = ⊤)
    {x ξ : H} (hx : x ≠ 0) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ⟪ξ, (A ^ n) x⟫_ℂ ≠ 0 := by
  classical
  by_contra h_none
  have h : ∀ n : ℕ, N ≤ n → ⟪ξ, (A ^ n) x⟫_ℂ = 0 := fun n hn =>
    not_ne_iff.mp fun hne => h_none ⟨n, hn, hne⟩
  let S_tail : Set H := Set.range (fun k : ℕ => (A ^ (N + k)) x)
  let M_span : Submodule ℂ H := Submodule.span ℂ S_tail
  let M_tail : Submodule ℂ H := M_span.topologicalClosure
  have hM_closed : IsClosed (M_tail : Set H) := M_span.isClosed_topologicalClosure
  have hspan_inv : ∀ v ∈ M_span, A v ∈ M_tail := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      apply M_span.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨k + 1, ?_⟩
      dsimp only
      rw [Nat.add_succ, pow_succ', mul_apply_eq_comp]
    · rw [map_zero]; exact M_tail.zero_mem
    · intro u w _ _ hu hw; rw [map_add]; exact M_tail.add_mem hu hw
    · intro c u _ hu; rw [map_smul]; exact M_tail.smul_mem c hu
  have hM_inv : ∀ v ∈ M_tail, A v ∈ M_tail := by
    have hsub : (M_tail : Set H) ⊆ {v : H | A v ∈ M_tail} :=
      closure_minimal (fun v hv => hspan_inv v hv) (hM_closed.preimage A.continuous)
    exact fun v hv => hsub hv
  have hM_orth : ∀ v ∈ M_tail, ⟪ξ, v⟫_ℂ = 0 := by
    have hspan_orth : (M_span : Set H) ⊆ {v : H | ⟪ξ, v⟫_ℂ = 0} := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨k, rfl⟩
        exact h (N + k) (Nat.le_add_right N k)
      · exact inner_zero_right ξ
      · intro u w _ _ hu hw
        change ⟪ξ, u + w⟫_ℂ = 0
        rw [inner_add_right, hu, hw, add_zero]
      · intro c u _ hu
        change ⟪ξ, c • u⟫_ℂ = 0
        rw [inner_smul_right, hu, mul_zero]
    have hker_closed : IsClosed {v : H | ⟪ξ, v⟫_ℂ = 0} :=
      isClosed_singleton.preimage (innerRightCLM ξ).continuous
    exact fun v hv => closure_minimal hspan_orth hker_closed hv
  have hM_ne_top : M_tail ≠ ⊤ := by
    intro htop
    have hξ_mem : ξ ∈ M_tail := by rw [htop]; trivial
    exact hξ (inner_self_eq_zero.mp (hM_orth ξ hξ_mem))
  have hM_bot : M_tail = ⊥ := (hlat M_tail hM_closed hM_inv).resolve_right hM_ne_top
  have hAN_zero : (A ^ N) x = 0 := by
    have hmem : (A ^ N) x ∈ M_tail := by
      apply M_span.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨0, ?_⟩
      simp
    rwa [hM_bot, Submodule.mem_bot] at hmem
  have hN_pos : 1 ≤ N := by
    by_contra hN0
    have : N = 0 := by omega
    rw [this, pow_zero, one_apply_eq_self] at hAN_zero
    exact hx hAN_zero
  let G : Finset H := (Finset.range N).image (fun j : ℕ => (A ^ j) x)
  let M_fin : Submodule ℂ H := Submodule.span ℂ (G : Set H)
  have hfd_fin : FiniteDimensional ℂ M_fin :=
    FiniteDimensional.span_of_finite ℂ G.finite_toSet
  have hfin_closed : IsClosed (M_fin : Set H) := M_fin.closed_of_finiteDimensional
  have hfin_inv : ∀ v ∈ M_fin, A v ∈ M_fin := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      rw [Finset.mem_range] at hj
      have hpow : A ((A ^ j) x) = (A ^ (j + 1)) x := by rw [pow_succ', mul_apply_eq_comp]
      rw [hpow]
      by_cases hj1 : j + 1 < N
      · apply Submodule.subset_span
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨j + 1, Finset.mem_range.mpr hj1, rfl⟩
      · have hjeq : j + 1 = N := by omega
        rw [hjeq, hAN_zero]
        exact M_fin.zero_mem
    · rw [map_zero]; exact M_fin.zero_mem
    · intro u w _ _ hu hw; rw [map_add]; exact M_fin.add_mem hu hw
    · intro c u _ hu; rw [map_smul]; exact M_fin.smul_mem c hu
  have hfin_ne_bot : M_fin ≠ ⊥ := by
    intro hbot
    have hx_mem : x ∈ M_fin := by
      apply Submodule.subset_span
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    rw [hbot, Submodule.mem_bot] at hx_mem
    exact hx hx_mem
  have hfin_top : M_fin = ⊤ := (hlat M_fin hfin_closed hfin_inv).resolve_left hfin_ne_bot
  have hfd_top : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := hfin_top ▸ hfd_fin
  have hfd_H : FiniteDimensional ℂ H :=
    Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H)
  exact hinf hfd_H

end OrbitNonvanishing

/-! ## Section 4: Zero-set infinitude for exponential type zero entire functions -/

section EntireZeroType

private theorem analyticAt_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    AnalyticAt ℂ f c :=
  Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (eventually_nhdsWithin_of_eventually_nhds (Eventually.of_forall hf))
    (hf c).continuousAt

private theorem differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) := by
  rw [← differentiableOn_univ] at hf ⊢
  exact (Complex.differentiableOn_dslope univ_mem).mpr hf

/-- Strong induction on total vanishing multiplicity over a finite superset `s` of zeros:
every non-identically-zero entire function `f` whose zeros all lie in `s` factors as
`f z = P.eval z * h z` where `P` is monic and `h` is entire and nowhere vanishing. -/
private theorem factor_finite_zeros_aux (s : Finset ℂ) :
    ∀ (M : ℕ) (f : ℂ → ℂ),
      Differentiable ℂ f →
      (∃ z₀ : ℂ, f z₀ ≠ 0) →
      (∀ z : ℂ, f z = 0 → z ∈ s) →
      (∑ w ∈ s, analyticOrderNatAt f w) = M →
      ∃ (P : ℂ[X]) (h : ℂ → ℂ),
        P.Monic ∧ Differentiable ℂ h ∧ (∀ z : ℂ, h z ≠ 0) ∧
          ∀ z : ℂ, f z = P.eval z * h z := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro f hf hne_zero hzeros hsum
    by_cases hno_zero : ∀ z : ℂ, f z ≠ 0
    · refine ⟨1, f, monic_one, hf, hno_zero, fun z => ?_⟩
      simp
    · have hex_zero : ∃ c : ℂ, f c = 0 := by
        by_contra h
        exact hno_zero fun z hfz => h ⟨z, hfz⟩
      obtain ⟨c, hfc⟩ := hex_zero
      have hc_mem : c ∈ s := hzeros c hfc
      let f₁ : ℂ → ℂ := dslope f c
      have hf₁ : Differentiable ℂ f₁ := differentiable_dslope_entire hf c
      have hfac : ∀ z : ℂ, f z = (z - c) * f₁ z := fun z => by
        have h := sub_smul_dslope f c z
        rw [hfc, sub_zero, smul_eq_mul] at h
        exact h.symm
      have hf₁_ne : ∃ z₁ : ℂ, f₁ z₁ ≠ 0 := by
        obtain ⟨z₀, hz₀⟩ := hne_zero
        refine ⟨z₀, fun h0 => hz₀ ?_⟩
        rw [hfac z₀, h0, mul_zero]
      have hf₁_zeros : ∀ z : ℂ, f₁ z = 0 → z ∈ s := by
        intro z hz
        by_cases hzc : z = c
        · rwa [hzc]
        · apply hzeros z
          rw [hfac z, hz, mul_zero]
      have hf₁_not_zero : f₁ ≠ 0 := by
        obtain ⟨z₁, hz₁⟩ := hf₁_ne
        intro h0
        exact hz₁ (congrFun h0 z₁)
      have hf₁_ord_ne_top : ∀ w : ℂ, analyticOrderAt f₁ w ≠ ⊤ := fun w => by
        rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w (analyticAt_of_entire hf₁)]
        exact hf₁_not_zero
      have hf_eq_mul : f = (fun z : ℂ => z - c) * f₁ := funext hfac
      have hlin_an : ∀ w : ℂ, AnalyticAt ℂ (fun z : ℂ => z - c) w :=
        fun w => analyticAt_id.fun_sub analyticAt_const
      have hord_c : analyticOrderNatAt f c = 1 + analyticOrderNatAt f₁ c := by
        have hlin_c : analyticOrderAt (fun z : ℂ => z - c) c = 1 :=
          analyticOrderAt_id_sub_const_self
        rw [hf_eq_mul, analyticOrderNatAt_mul
          (hlin_an c) (analyticAt_of_entire hf₁ c)
          (by rw [hlin_c]; exact ENat.one_ne_top) (hf₁_ord_ne_top c)]
        simp [analyticOrderNatAt, hlin_c]
      have hord_ne : ∀ w : ℂ, w ≠ c → analyticOrderNatAt f w = analyticOrderNatAt f₁ w := by
        intro w hwc
        have hlin_w : analyticOrderAt (fun z : ℂ => z - c) w = 0 :=
          analyticOrderAt_id_sub_const_of_ne hwc
        rw [hf_eq_mul, analyticOrderNatAt_mul
          (hlin_an w) (analyticAt_of_entire hf₁ w)
          (by rw [hlin_w]; exact ENat.zero_ne_top) (hf₁_ord_ne_top w)]
        simp [analyticOrderNatAt, hlin_w]
      have hsum_lt : (∑ w ∈ s, analyticOrderNatAt f₁ w) < M := by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun w _ => ?_) ⟨c, hc_mem, by omega⟩
        by_cases hwc : w = c
        · subst hwc; omega
        · rw [hord_ne w hwc]
      obtain ⟨P₁, h, hP₁, hh, hh_ne, hf₁_eq⟩ :=
        ih (∑ w ∈ s, analyticOrderNatAt f₁ w) hsum_lt f₁ hf₁ hf₁_ne hf₁_zeros rfl
      refine ⟨(X - C c) * P₁, h, (monic_X_sub_C c).mul hP₁, hh, hh_ne, fun z => ?_⟩
      rw [hfac z, hf₁_eq z, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_assoc]

/-- Global logarithmic primitive of a zero-free entire function `h : ℂ → ℂ`:
there exists an entire function `g` with `g 0 = 0` and `∀ z, h z = h 0 * Complex.exp (g z)`. -/
private theorem exists_global_log_of_entire_ne_zero {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hne : ∀ z : ℂ, h z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧
      ∀ z : ℂ, h z = h 0 * Complex.exp (g z) := by
  have hderiv_diff : Differentiable ℂ (deriv h) :=
    differentiableOn_univ.mp (hh.differentiableOn.deriv isOpen_univ)
  have hquot_diff : Differentiable ℂ (fun z : ℂ => deriv h z / h z) :=
    hderiv_diff.div hh hne
  obtain ⟨g, hg0, hg_deriv⟩ :=
    (Differentiable.isExactOn_univ hquot_diff).with_val_at 0 0
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z trivial).differentiableAt
  let k : ℂ → ℂ := fun z => h z * Complex.exp (-g z)
  have hk_deriv : ∀ z : ℂ, HasDerivAt k 0 z := by
    intro z
    have hd1 : HasDerivAt h (deriv h z) z := (hh z).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ => Complex.exp (-g w))
        (Complex.exp (-g z) * -(deriv h z / h z)) z :=
      ((hg_deriv z trivial).neg).cexp
    have hprod := hd1.mul hd2
    have hzero : deriv h z * Complex.exp (-g z) +
        h z * (Complex.exp (-g z) * -(deriv h z / h z)) = 0 := by
      have hhz : h z ≠ 0 := hne z
      field_simp [hhz]
      ring
    rwa [hzero] at hprod
  have hk_diff : Differentiable ℂ k := fun z => (hk_deriv z).differentiableAt
  have hk_const : ∀ z : ℂ, k z = k 0 := fun z =>
    is_const_of_deriv_eq_zero hk_diff (fun w => (hk_deriv w).deriv) z 0
  refine ⟨g, hg_diff, hg0, fun z => ?_⟩
  have hkz := hk_const z
  dsimp only [k] at hkz
  rw [hg0, neg_zero, Complex.exp_zero, mul_one] at hkz
  calc h z
      = (h z * Complex.exp (-g z)) * Complex.exp (g z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = h 0 * Complex.exp (g z) := by rw [hkz]

/-- Every monic polynomial `P : ℂ[X]` satisfies `1 ≤ ‖P.eval u‖` for all sufficiently large `‖u‖`. -/
private theorem exists_radius_one_le_eval_of_monic {P : ℂ[X]} (hP : P.Monic) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ u : ℂ, R₀ ≤ ‖u‖ → 1 ≤ ‖P.eval u‖ := by
  by_cases hd0 : P.natDegree = 0
  · refine ⟨1, le_rfl, fun u _ => ?_⟩
    rw [Polynomial.eq_one_of_monic_natDegree_zero hP hd0]
    simp
  · have hd1 : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hd0
    let S : ℝ := ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    let R₀ : ℝ := S + 2
    refine ⟨R₀, by linarith, fun u hu => ?_⟩
    have hu1 : 1 ≤ ‖u‖ := by linarith
    have heval : P.eval u = u ^ P.natDegree +
        ∑ i ∈ Finset.range P.natDegree, P.coeff i * u ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul,
        add_comm]
    have hlow : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * u ^ i‖ ≤
        S * ‖u‖ ^ (P.natDegree - 1) := by
      calc ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * u ^ i‖
          ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i * u ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ * ‖u‖ ^ (P.natDegree - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hu1 (by omega)) (norm_nonneg _)
        _ = S * ‖u‖ ^ (P.natDegree - 1) := by rw [← Finset.sum_mul]
    have hupow1 : 1 ≤ ‖u‖ ^ (P.natDegree - 1) := one_le_pow₀ hu1
    have hS_lt : S * ‖u‖ ^ (P.natDegree - 1) + 1 ≤ ‖u‖ ^ P.natDegree := by
      have hdeg : P.natDegree = (P.natDegree - 1) + 1 := by omega
      have hpow_split : ‖u‖ ^ P.natDegree = ‖u‖ * ‖u‖ ^ (P.natDegree - 1) := by
        conv_lhs => rw [hdeg, pow_succ']
      rw [hpow_split]
      have hSu : (S + 1) * ‖u‖ ^ (P.natDegree - 1) ≤ ‖u‖ * ‖u‖ ^ (P.natDegree - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have htri := norm_sub_norm_le (u ^ P.natDegree)
      (-(∑ i ∈ Finset.range P.natDegree, P.coeff i * u ^ i))
    rw [sub_neg_eq_add, norm_neg, norm_pow] at htri
    rw [heval]
    linarith

/-- **Hadamard-type theorem for exponential type zero entire functions**:
If `f : ℂ → ℂ` is entire of exponential type zero (`∀ ε > 0, ∃ C ≥ 1, ∀ z, ‖f z‖ ≤ C exp(ε ‖z‖)`),
not identically zero, and has only finitely many zeros in `ℂ`, then `f` is a polynomial. -/
theorem exists_poly_of_entire_exp_type_zero_finite_zeros {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    (htype : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (ε * ‖z‖))
    (hfin : ({z : ℂ | f z = 0}).Finite) :
    ∃ P : ℂ[X], ∀ z : ℂ, f z = P.eval z := by
  classical
  let s : Finset ℂ := hfin.toFinset
  have hzeros : ∀ z : ℂ, f z = 0 → z ∈ s := fun z hz => hfin.mem_toFinset.mpr hz
  obtain ⟨P, h, hP, hh, hh_ne, hfac⟩ :=
    factor_finite_zeros_aux s (∑ w ∈ s, analyticOrderNatAt f w) f hf hne hzeros rfl
  obtain ⟨g, hg_diff, hg0, hlog⟩ := exists_global_log_of_entire_ne_zero hh hh_ne
  obtain ⟨R₀, hR₀1, hP_ge⟩ := exists_radius_one_le_eval_of_monic hP
  have hh0_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr (hh_ne 0)
  have hg_zero : ∀ z : ℂ, g z = 0 := by
    intro z
    have hnorm_bound : ∀ δ : ℝ, 0 < δ → ‖g z‖ ≤ 4 * δ * ‖z‖ := by
      intro δ hδ
      obtain ⟨C, hC1, hCf⟩ := htype (δ / 2) (half_pos hδ)
      let R : ℝ := max (max R₀ (2 * ‖z‖ + 1)) ((2 * C) / (δ * ‖h 0‖))
      have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hR_ge_z : 2 * ‖z‖ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      have hR_ge_C : (2 * C) / (δ * ‖h 0‖) ≤ R := le_max_right _ _
      have hR_pos : 0 < R := by linarith [norm_nonneg z]
      have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [norm_nonneg z]
      have hfrontier : ∀ u ∈ frontier (Metric.ball (0 : ℂ) R),
          ‖h u‖ ≤ C * Real.exp ((δ / 2) * R) := by
        intro u hu
        have hu_norm : ‖u‖ = R := by
          have hs := frontier_ball_subset_sphere hu
          simpa using hs
        have hPu : 1 ≤ ‖P.eval u‖ := hP_ge u (hu_norm.symm ▸ hR_ge_R₀)
        calc ‖h u‖
            ≤ ‖P.eval u‖ * ‖h u‖ := le_mul_of_one_le_left (norm_nonneg _) hPu
          _ = ‖f u‖ := by rw [← norm_mul, ← hfac u]
          _ ≤ C * Real.exp ((δ / 2) * ‖u‖) := hCf u
          _ = C * Real.exp ((δ / 2) * R) := by rw [hu_norm]
      have hball_h : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖h w‖ ≤ C * Real.exp ((δ / 2) * R) :=
        fun w hw => Complex.norm_le_of_forall_mem_frontier_norm_le
          Metric.isBounded_ball hh.diffContOnCl hfrontier (subset_closure hw)
      have hC_exp : C / ‖h 0‖ ≤ Real.exp ((δ / 2) * R) := by
        have h1 : C / ‖h 0‖ ≤ (δ / 2) * R := by
          rw [div_le_iff₀ hh0_pos]
          have h2 := mul_le_mul_of_nonneg_right hR_ge_C (by positivity : 0 ≤ δ * ‖h 0‖)
          rw [div_mul_cancel₀ _ (by positivity)] at h2
          linarith
        exact h1.trans ((by linarith : (δ / 2) * R ≤ (δ / 2) * R + 1).trans
          (Real.add_one_le_exp _))
      have hmaps_g : Set.MapsTo g (Metric.ball (0 : ℂ) R) {ζ : ℂ | ζ.re ≤ δ * R} := by
        intro w hw
        change (g w).re ≤ δ * R
        have hhw := hball_h w hw
        rw [hlog w, norm_mul, Complex.norm_exp] at hhw
        have hexp_le : Real.exp (g w).re ≤ Real.exp (δ * R) := by
          calc Real.exp (g w).re
              ≤ (C * Real.exp ((δ / 2) * R)) / ‖h 0‖ := by
                  rw [le_div_iff₀ hh0_pos]; linarith
            _ = (C / ‖h 0‖) * Real.exp ((δ / 2) * R) := by ring
            _ ≤ Real.exp ((δ / 2) * R) * Real.exp ((δ / 2) * R) :=
                  mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le
            _ = Real.exp (δ * R) := by
                  rw [← Real.exp_add]; congr 1; ring
        exact Real.exp_le_exp.mp hexp_le
      have hbc := Complex.borelCaratheodory_zero (mul_pos hδ hR_pos)
        hg_diff.differentiableOn hmaps_g hR_pos hz_ball hg0
      have hR_sub : R / 2 ≤ R - ‖z‖ := by linarith
      calc ‖g z‖
          ≤ 2 * (δ * R) * ‖z‖ / (R - ‖z‖) := hbc
        _ ≤ 2 * (δ * R) * ‖z‖ / (R / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hR_sub
        _ = 4 * δ * ‖z‖ := by field_simp [hR_pos.ne']; ring
    by_contra hgz_ne
    have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr hgz_ne
    have hz_ne : z ≠ 0 := fun h0 => hgz_ne (h0 ▸ hg0)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let δ : ℝ := ‖g z‖ / (8 * ‖z‖)
    have hδ_pos : 0 < δ := by positivity
    have hb := hnorm_bound δ hδ_pos
    have hcalc : 4 * δ * ‖z‖ = ‖g z‖ / 2 := by
      dsimp only [δ]
      field_simp [hz_pos.ne']
      ring
    linarith
  refine ⟨P * C (h 0), fun z => ?_⟩
  rw [hfac z, hlog z, hg_zero z, Complex.exp_zero, mul_one, Polynomial.eval_mul,
    Polynomial.eval_C]

end EntireZeroType

/-! ## Section 5: Infinitely many non-zero eigenvalues and trivial spectral-radius stability set -/

section RankOnePerturbationSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable local instance : NormedSpace ℂ H := InnerProductSpace.toNormedSpace

/-- The set of non-zero complex eigenvalues (point spectrum excluding `0`) of `B : H →L[ℂ] H`. -/
def nonZeroPointSpectrum (B : H →L[ℂ] H) : Set ℂ :=
  {μ : ℂ | μ ≠ 0 ∧ ∃ v : H, v ≠ 0 ∧ B v = μ • v}

omit [CompleteSpace H] in
theorem nonZeroPointSpectrum_subset_spectrum_diff_zero (B : H →L[ℂ] H) :
    nonZeroPointSpectrum B ⊆ spectrum ℂ B \ {0} := by
  rintro μ ⟨hμ0, v, hv, heig⟩
  exact ⟨mem_spectrum_of_eigenvector B hv heig, Set.mem_singleton_iff.not.mpr hμ0⟩

/-- The spectral-radius stability set `K(A, F) := {α : ℂ | spectralRadius ℂ (A + α • F) ≤
spectralRadius ℂ A}` studied by Bračič–Drnovšek–Kandić–Müller–Peperko (2026) and Tcaciuc (2019). -/
def spectralRadiusStabilitySet (A F : H →L[ℂ] H) : Set ℂ :=
  {α : ℂ | spectralRadius ℂ (A + α • F) ≤ spectralRadius ℂ A}

/-- **Abstract Rank-One Perturbation Theorem for Super-Quasinilpotent Transitive Operators**:
Let `H` be an infinite-dimensional complex Hilbert space and `A : H →L[ℂ] H` be a bounded linear
operator satisfying `IsSuperQuasinilpotent A` and having no non-trivial closed invariant subspaces.
Then for **every** rank-one operator `F : H →L[ℂ] H` (`IsRankOne F`) and **every** `α ≠ 0`:
1. `nonZeroPointSpectrum (A + α • F)` is infinite (so `A + α • F` has infinitely many distinct
   non-zero eigenvalues, and `spectrum ℂ (A + α • F) \ {0}` is infinite);
2. `0 < spectralRadius ℂ (A + α • F)` (whereas `spectralRadius ℂ A = 0`);
3. `spectralRadiusStabilitySet A F = {0}`. -/
theorem infinite_nonZeroPointSpectrum_of_superQuasinilpotent_transitive
    (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSuperQuasinilpotent A)
    (hlat : ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ v ∈ M, A v ∈ M) → M = ⊥ ∨ M = ⊤)
    {F : H →L[ℂ] H} (hF : IsRankOne F) :
    (∀ α : ℂ, α ≠ 0 → (nonZeroPointSpectrum (A + α • F)).Infinite) ∧
      (∀ α : ℂ, α ≠ 0 → 0 < spectralRadius ℂ (A + α • F)) ∧
      spectralRadiusStabilitySet A F = {0} := by
  obtain ⟨_, hradA⟩ := spectrum_and_spectralRadius_of_superQuasinilpotent hinf hA
  obtain ⟨x, ξ, hx, hξ, rfl⟩ := (isRankOne_iff_exists_rankOneOp F).mp hF
  have hinf_eig : ∀ α : ℂ, α ≠ 0 → (nonZeroPointSpectrum (A + α • rankOneOp x ξ)).Infinite := by
    intro α hα
    let φ : ℂ → ℂ := weakResolvent A x ξ
    let f : ℂ → ℂ := fun z => α⁻¹ - φ z
    have hf_diff : Differentiable ℂ f :=
      (differentiable_const α⁻¹).sub (differentiable_weakResolvent hA x ξ)
    have hf0 : f 0 ≠ 0 := by
      dsimp only [f, φ]
      rw [weakResolvent_zero, sub_zero]
      exact inv_ne_zero hα
    have hf_type : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ,
        ‖f z‖ ≤ C * Real.exp (ε * ‖z‖) := by
      intro ε hε
      obtain ⟨C₀, hC₀1, hC₀⟩ := weakResolvent_exponential_type_zero hA x ξ ε hε
      refine ⟨‖α⁻¹‖ + C₀, by linarith [norm_nonneg α⁻¹], fun z => ?_⟩
      have hexp1 : 1 ≤ Real.exp (ε * ‖z‖) :=
        Real.one_le_exp (mul_nonneg hε.le (norm_nonneg z))
      calc ‖α⁻¹ - φ z‖
          ≤ ‖α⁻¹‖ + ‖φ z‖ := norm_sub_le _ _
        _ ≤ ‖α⁻¹‖ * Real.exp (ε * ‖z‖) + C₀ * Real.exp (ε * ‖z‖) :=
            add_le_add (le_mul_of_one_le_right (norm_nonneg _) hexp1) (hC₀ z)
        _ = (‖α⁻¹‖ + C₀) * Real.exp (ε * ‖z‖) := by ring
    have hZ_inf : ({z : ℂ | f z = 0}).Infinite := by
      intro hZ_fin
      obtain ⟨P, hP⟩ :=
        exists_poly_of_entire_exp_type_zero_finite_zeros hf_diff ⟨0, hf0⟩ hf_type hZ_fin
      let Q : ℂ[X] := C (α⁻¹) - P
      have hQ : ∀ z : ℂ, weakResolvent A x ξ z = Q.eval z := by
        intro z
        have hz := hP z
        dsimp only [f, φ] at hz
        rw [Polynomial.eval_sub, Polynomial.eval_C, ← hz]
        ring
      have hvan := coeff_eq_zero_of_weakResolvent_eq_poly hA x ξ Q hQ
      obtain ⟨n, hn_ge, hn_ne⟩ := frequently_inner_pow_ne_zero hinf hlat hx hξ Q.natDegree
      exact hn_ne (hvan n hn_ge)
    have himg_sub : (Inv.inv '' {z : ℂ | f z = 0}) ⊆
        nonZeroPointSpectrum (A + α • rankOneOp x ξ) := by
      rintro _ ⟨z, hz_mem, rfl⟩
      have hfz0 : α⁻¹ - weakResolvent A x ξ z = 0 := hz_mem
      have hφz : weakResolvent A x ξ z = α⁻¹ := (sub_eq_zero.mp hfz0).symm
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, weakResolvent_zero] at hφz
        exact inv_ne_zero hα hφz.symm
      let Sz : H →L[ℂ] H := neumannSeries A z
      let v : H := z • (Sz x)
      have h1sub : (1 - z • A) (Sz x) = x := by
        have h := congrArg (fun L : H →L[ℂ] H => L x) (one_sub_smul_mul_neumannSeries hA z)
        simpa [Sz, mul_apply_eq_comp, one_apply_eq_self] using h
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hzv : (1 - z • A) v = z • x := by
          dsimp only [v]
          rw [map_smul, h1sub]
        rw [hv0, map_zero] at hzv
        exact smul_ne_zero hz0 hx hzv.symm
      have hinner_v : ⟪ξ, v⟫_ℂ = α⁻¹ := by
        dsimp only [v, Sz]
        rw [inner_smul_right, ← ringInverse_one_sub_smul_eq_neumannSeries hA z]
        exact hφz
      have hAv : A v = z⁻¹ • v - x := by
        have hsub_x : Sz x - z • A (Sz x) = x := by
          simpa [sub_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp] using h1sub
        have hzA : z • A (Sz x) = Sz x - x := by
          calc z • A (Sz x) = Sz x - (Sz x - z • A (Sz x)) := by abel
            _ = Sz x - x := by rw [hsub_x]
        have hSz_eq : Sz x = z⁻¹ • v := by
          dsimp only [v]
          rw [inv_smul_smul₀ hz0]
        calc A v = z • A (Sz x) := map_smul A z (Sz x)
          _ = Sz x - x := hzA
          _ = z⁻¹ • v - x := by rw [hSz_eq]
      have hFv : (α • rankOneOp x ξ) v = x := by
        rw [smul_apply, rankOneOp_apply, hinner_v, smul_smul, mul_inv_cancel₀ hα, one_smul]
      refine ⟨inv_ne_zero hz0, v, hv_ne, ?_⟩
      rw [add_apply, hAv, hFv, sub_add_cancel]
    have himg_inf : (Inv.inv '' {z : ℂ | f z = 0}).Infinite :=
      hZ_inf.image fun z _ w _ h => inv_inj.mp h
    exact himg_inf.mono himg_sub
  have hpos_rad : ∀ α : ℂ, α ≠ 0 → 0 < spectralRadius ℂ (A + α • rankOneOp x ξ) := by
    intro α hα
    obtain ⟨μ, hμ⟩ := (hinf_eig α hα).nonempty
    have hmem := (nonZeroPointSpectrum_subset_spectrum_diff_zero (A + α • rankOneOp x ξ) hμ).1
    have hμ0 : μ ≠ 0 := hμ.1
    rw [_root_.spectralRadius_eq_of_unital]
    have hpos : (0 : ℝ≥0∞) < (‖μ‖₊ : ℝ≥0∞) := by
      exact_mod_cast nnnorm_pos.mpr hμ0
    exact hpos.trans_le (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A + α • rankOneOp x ξ)) =>
      (‖k‖₊ : ℝ≥0∞)) μ hmem)
  refine ⟨hinf_eig, hpos_rad, ?_⟩
  apply Set.Subset.antisymm
  · intro α hα_mem
    rw [Set.mem_singleton_iff]
    by_contra hα0
    change spectralRadius ℂ (A + α • rankOneOp x ξ) ≤ spectralRadius ℂ A at hα_mem
    rw [hradA] at hα_mem
    exact (not_lt_of_ge hα_mem) (hpos_rad α hα0)
  · rw [Set.singleton_subset_iff]
    change spectralRadius ℂ (A + (0 : ℂ) • rankOneOp x ξ) ≤ spectralRadius ℂ A
    simp

end RankOnePerturbationSpectrum

end TruthMines.Results.PowerTransitiveOperators

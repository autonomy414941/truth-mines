module

public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Basic properties of `banachMazurDist`, `orbitGap`, `orbitDefect`, and exact `d_BM(ℓ_p^n, ℓ_2^n)`
-/

open scoped ENNReal InnerProductSpace RealInnerProductSpace BigOperators

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

/-! ### Basic properties of `banachMazurDist`, `orbitGap`, `orbitDefect` -/

lemma banachMazurDist_bddBelow {𝕂 : Type*} [RCLike 𝕂] (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕂 Y] :
    BddBelow { d : ℝ | ∃ T : X ≃L[𝕂] Y, d = ‖(T : X →L[𝕂] Y)‖ * ‖(T.symm : Y →L[𝕂] X)‖ } := by
  refine ⟨0, ?_⟩
  rintro d ⟨T, rfl⟩
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma banachMazurDist_le {𝕂 : Type*} [RCLike 𝕂] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕂 Y]
    (T : X ≃L[𝕂] Y) :
    banachMazurDist 𝕂 X Y ≤ ‖(T : X →L[𝕂] Y)‖ * ‖(T.symm : Y →L[𝕂] X)‖ :=
  csInf_le (banachMazurDist_bddBelow X Y) ⟨T, rfl⟩

lemma le_banachMazurDist {𝕂 : Type*} [RCLike 𝕂] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕂 Y]
    (hne : Nonempty (X ≃L[𝕂] Y)) {c : ℝ}
    (hc : ∀ T : X ≃L[𝕂] Y, c ≤ ‖(T : X →L[𝕂] Y)‖ * ‖(T.symm : Y →L[𝕂] X)‖) :
    c ≤ banachMazurDist 𝕂 X Y := by
  obtain ⟨T₀⟩ := hne
  refine le_csInf ⟨_, T₀, rfl⟩ ?_
  rintro d ⟨T, rfl⟩
  exact hc T

lemma orbitGap_bddBelow {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] (x y : X) :
    BddBelow { r : ℝ | ∃ U : X ≃ₗᵢ[𝕂] X, r = ‖U x - y‖ } := by
  refine ⟨0, ?_⟩
  rintro r ⟨U, rfl⟩
  exact norm_nonneg _

lemma orbitGap_nonneg {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] (x y : X) :
    0 ≤ orbitGap 𝕂 x y :=
  Real.sInf_nonneg (by rintro r ⟨U, rfl⟩; exact norm_nonneg _)

lemma orbitGap_le {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] {x y : X} (U : X ≃ₗᵢ[𝕂] X) :
    orbitGap 𝕂 x y ≤ ‖U x - y‖ :=
  csInf_le (orbitGap_bddBelow x y) ⟨U, rfl⟩

lemma orbitGap_le_two_of_mem_sphere {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    {x y : X} (hx : x ∈ Metric.sphere (0 : X) 1) (hy : y ∈ Metric.sphere (0 : X) 1) :
    orbitGap 𝕂 x y ≤ 2 := by
  have hx' : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have hy' : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  calc orbitGap 𝕂 x y ≤ ‖LinearIsometryEquiv.refl 𝕂 X x - y‖ :=
        orbitGap_le (LinearIsometryEquiv.refl 𝕂 X)
    _ = ‖x - y‖ := rfl
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ = 2 := by rw [hx', hy']; norm_num

lemma orbitDefect_bddAbove {𝕂 : Type*} [RCLike 𝕂] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] :
    BddAbove { r : ℝ | ∃ x ∈ Metric.sphere (0 : X) 1, ∃ y ∈ Metric.sphere (0 : X) 1,
      r = orbitGap 𝕂 x y } := by
  refine ⟨2, ?_⟩
  rintro r ⟨x, hx, y, hy, rfl⟩
  exact orbitGap_le_two_of_mem_sphere hx hy

lemma orbitGap_le_orbitDefect {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    {x y : X} (hx : x ∈ Metric.sphere (0 : X) 1) (hy : y ∈ Metric.sphere (0 : X) 1) :
    orbitGap 𝕂 x y ≤ orbitDefect 𝕂 X :=
  le_csSup (orbitDefect_bddAbove X) ⟨x, hx, y, hy, rfl⟩

lemma orbitDefect_le {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ x ∈ Metric.sphere (0 : X) 1, ∀ y ∈ Metric.sphere (0 : X) 1,
      orbitGap 𝕂 x y ≤ c) :
    orbitDefect 𝕂 X ≤ c :=
  Real.sSup_le (by rintro r ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy) hc0

lemma orbitDefect_nonneg {𝕂 : Type*} [RCLike 𝕂] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] :
    0 ≤ orbitDefect 𝕂 X :=
  Real.sSup_nonneg (by rintro r ⟨x, _, y, _, rfl⟩; exact orbitGap_nonneg x y)

lemma exists_mem_sphere_of_nontrivial {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] [Nontrivial X] :
    ∃ x : X, x ∈ Metric.sphere (0 : X) 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨((‖v‖⁻¹ : ℝ) : 𝕂) • v, ?_⟩
  simp only [Metric.mem_sphere, dist_zero_right, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

/-! ### Exact Banach–Mazur distance `d_BM(ℓ_p^n, ℓ_2^n)` -/

section BanachMazurLp

variable {𝕂 : Type*} [RCLike 𝕂]

private def lpToEuclid (𝕂 : Type*) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    LpSpace 𝕂 p n ≃L[𝕂] EuclideanSpace 𝕂 (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (WithLp.ofLp x)
      invFun := fun x => WithLp.toLp p (WithLp.ofLp x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Coordinate sign flip on `ℓ_p^n`, a linear isometry for every `1 ≤ p ≤ ∞`. -/
private def lpSignMap (𝕂 : Type*) [RCLike 𝕂] (p : ℝ≥0∞) (n : ℕ) (ε : Fin n → Bool) :
    LpSpace 𝕂 p n →ₗ[𝕂] LpSpace 𝕂 p n where
  toFun x := WithLp.toLp p (fun i => (if ε i then (1 : 𝕂) else (-1 : 𝕂)) * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

private lemma norm_lpSignMap {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {n : ℕ}
    (ε : Fin n → Bool) (x : LpSpace 𝕂 p n) :
    ‖lpSignMap 𝕂 p n ε x‖ = ‖x‖ := by
  by_cases htop : p = ∞
  · subst htop
    simp only [PiLp.norm_eq_ciSup, lpSignMap, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; ext i
    by_cases hε : ε i <;> simp [hε]
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (by intro h0; have := hp.out; rw [h0] at this; norm_num at this) htop
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lpSignMap, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hε : ε i <;> simp [hε]

/-- Cyclic coordinate shift on `ℓ_p^n` for `n ≥ 1`, a linear isometry. -/
private def lpShiftMap (𝕂 : Type*) [RCLike 𝕂] (p : ℝ≥0∞) (n : ℕ) [NeZero n] (k : Fin n) :
    LpSpace 𝕂 p n →ₗ[𝕂] LpSpace 𝕂 p n where
  toFun x := WithLp.toLp p (fun i => x (i + k))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

private lemma norm_lpShiftMap {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {n : ℕ} [NeZero n]
    (k : Fin n) (x : LpSpace 𝕂 p n) :
    ‖lpShiftMap 𝕂 p n k x‖ = ‖x‖ := by
  let e : Fin n ≃ Fin n := Equiv.addRight k
  by_cases htop : p = ∞
  · subst htop
    simp only [PiLp.norm_eq_ciSup, lpShiftMap, LinearMap.coe_mk, AddHom.coe_mk]
    exact e.iSup_comp (g := fun i => ‖x i‖)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (by intro h0; have := hp.out; rw [h0] at this; norm_num at this) htop
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    congr 1
    exact Fintype.sum_equiv e (fun i => ‖x (i + k)‖ ^ p.toReal) (fun j => ‖x j‖ ^ p.toReal)
      (fun _ => rfl)

/-- Sign-sum orthogonality: for `i ≠ j`, `∑_{ε : Fin n → Bool} s_i(ε) s_j(ε) = 0`. -/
private lemma sum_bool_sign_mul_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ ε : Fin n → Bool,
      ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε => Function.update ε i (!ε i)
      invFun := fun ε => Function.update ε i (!ε i)
      left_inv := fun ε => by
        ext k; by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ε => by
        ext k; by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  have h1 :
      ∑ ε : Fin n → Bool,
        ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) =
      ∑ ε : Fin n → Bool,
        -((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) := by
    conv_lhs => rw [← Fintype.sum_equiv flip _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have hj : flip ε j = ε j := by simp [flip, hij.symm]
    have hi : flip ε i = !ε i := by simp [flip]
    rw [hi, hj]
    cases ε i <;> cases ε j <;> norm_num
  rw [Finset.sum_neg_distrib] at h1
  linarith

/-- Averaging `‖T (signMap ε y)‖_2^2` over all sign choices eliminates cross terms. -/
private lemma sum_signMap_norm_sq {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (T : LpSpace 𝕂 p n →L[𝕂] EuclideanSpace 𝕂 (Fin n)) (y : LpSpace 𝕂 p n) :
    ∑ ε : Fin n → Bool, ‖T (lpSignMap 𝕂 p n ε y)‖ ^ 2 =
      (2 : ℝ) ^ n * ∑ i : Fin n, ‖y i‖ ^ 2 * ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2 := by
  let u : Fin n → EuclideanSpace 𝕂 (Fin n) :=
    fun i => y i • T (WithLp.toLp p (Pi.single i (1 : 𝕂)))
  have hT : ∀ ε : Fin n → Bool,
      T (lpSignMap 𝕂 p n ε y) =
        ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • u i := by
    intro ε
    have hy : lpSignMap 𝕂 p n ε y =
        ∑ i : Fin n, ((if ε i then (1 : 𝕂) else -1) * y i) •
          WithLp.toLp p (Pi.single i (1 : 𝕂)) := by
      ext j
      change (if ε j then (1 : 𝕂) else -1) * y j =
        (WithLp.ofLp (∑ i : Fin n, ((if ε i then (1 : 𝕂) else -1) * y i) • (WithLp.toLp p (Pi.single i (1 : 𝕂)) : LpSpace 𝕂 p n))) j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · cases ε j <;> simp
      · intro i _ hij; cases ε i <;> simp [hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul]
    cases ε i <;> simp [u]
  have hnorm : ∀ ε : Fin n → Bool,
      ‖T (lpSignMap 𝕂 p n ε y)‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) *
            RCLike.re ⟪u i, u j⟫_𝕂 := by
    intro ε
    rw [hT ε, ← inner_self_eq_norm_sq (𝕜 := 𝕂), sum_inner]
    simp_rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsm : ⟪(if ε i then (1 : ℝ) else -1) • u i, (if ε j then (1 : ℝ) else -1) • u j⟫_𝕂 =
        (((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) : ℝ) : 𝕂) *
          ⟪u i, u j⟫_𝕂 := by
      cases ε i <;> cases ε j <;> simp
    rw [hsm, RCLike.re_ofReal_mul]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  have hinner_comm : ∀ i : Fin n,
      ∑ ε : Fin n → Bool, ∑ j : Fin n,
        ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) *
          RCLike.re ⟪u i, u j⟫_𝕂 =
      (2 : ℝ) ^ n * (‖y i‖ ^ 2 * ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2) := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hdiag : ∀ ε : Fin n → Bool,
          ((if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1)) *
            RCLike.re ⟪u i, u i⟫_𝕂 =
          ‖y i‖ ^ 2 * ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2 := by
        intro ε
        have hsq : (if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1) = 1 := by
          cases ε i <;> norm_num
        rw [hsq, one_mul, inner_self_eq_norm_sq, norm_smul, mul_pow]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    · intro j _ hji
      rw [← Finset.sum_mul, sum_bool_sign_mul_eq_zero hji.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hinner_comm, ← Finset.mul_sum]

/-- Norm comparison for `2 ≤ p < ∞`: `‖x‖_2 ≤ n^(1/2 - 1/p) ‖x‖_p`. -/
lemma lp_norm_two_le_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (hp2 : 2 ≤ p) (hptop : p ≠ ∞) (x : Fin n → 𝕂) :
    ‖WithLp.toLp 2 x‖ ≤ (n : ℝ) ^ (1 / 2 - 1 / p.toReal) * ‖WithLp.toLp p x‖ := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp2; norm_num at hp2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_ge2 : 2 ≤ p.toReal := by
    have := ENNReal.toReal_mono hptop hp2; simpa using this
  rcases eq_or_lt_of_le hp_ge2 with h2 | hlt2
  · have hp_eq : p = 2 := by
      rw [← ENNReal.ofReal_toReal hptop, ← h2]; norm_num
    subst hp_eq
    have hexp : (1 / 2 - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 0 := by norm_num
    rw [hexp, Real.rpow_zero, one_mul]
  · have hq_gt1 : 1 < p.toReal / 2 := by linarith
    have hconj : Real.HolderConjugate (p.toReal / 2) (p.toReal / (p.toReal - 2)) :=
      Real.holderConjugate_iff.mpr ⟨hq_gt1, by field_simp [hp_pos.ne', (sub_pos.mpr hlt2).ne']; ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i : Fin n => ‖x i‖ ^ 2) (fun _ : Fin n => (1 : ℝ)) hconj
    have hsum_left : ∑ i : Fin n, ‖x i‖ ^ 2 ≤
        (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (2 / p.toReal) * (n : ℝ) ^ (1 - 2 / p.toReal) := by
      have h1 : ∀ i : Fin n, |‖x i‖ ^ 2| ^ (p.toReal / 2) = ‖x i‖ ^ p.toReal := fun i => by
        rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have h2 : ∑ i : Fin n, |(1 : ℝ)| ^ (p.toReal / (p.toReal - 2)) = (n : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have he1 : 1 / (p.toReal / 2) = 2 / p.toReal := by field_simp [hp_pos.ne']
      have he2 : 1 / (p.toReal / (p.toReal - 2)) = 1 - 2 / p.toReal := by
        field_simp [hp_pos.ne', (sub_pos.mpr hlt2).ne']
      simpa only [mul_one, h1, h2, he1, he2] using hholder
    have hnorm2_sq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hS : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ (2 : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
      norm_num
    have hnormp_sq : ‖WithLp.toLp p x‖ ^ 2 = (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (2 / p.toReal) := by
      rw [PiLp.norm_eq_sum hp_pos]
      have hS : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ p.toReal := Finset.sum_nonneg fun _ _ => by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
      congr 1; push_cast; ring
    have hrhs_sq : ((n : ℝ) ^ (1 / 2 - 1 / p.toReal) * ‖WithLp.toLp p x‖) ^ 2 =
        (n : ℝ) ^ (1 - 2 / p.toReal) * (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (2 / p.toReal) := by
      rw [mul_pow, hnormp_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 2; push_cast; ring
    have hsq_le : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ((n : ℝ) ^ (1 / 2 - 1 / p.toReal) * ‖WithLp.toLp p x‖) ^ 2 := by
      rw [hnorm2_sq, hrhs_sq, mul_comm]; exact hsum_left
    nlinarith [norm_nonneg (WithLp.toLp 2 x),
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 2 - 1 / p.toReal))
        (norm_nonneg (WithLp.toLp p x))]

/-- Norm comparison for `2 ≤ p < ∞`: `‖x‖_p ≤ ‖x‖_2`. -/
lemma lp_norm_le_two_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (hp2 : 2 ≤ p) (hptop : p ≠ ∞) (x : Fin n → 𝕂) :
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp 2 x‖ := by
  by_cases hx : ‖WithLp.toLp 2 x‖ = 0
  · have hzero : x = 0 := by
      have h1 : WithLp.toLp 2 x = 0 := norm_eq_zero.mp hx
      ext i; exact congrArg (fun v : EuclideanSpace 𝕂 (Fin n) => v i) h1
    subst hzero; simp
  · have h2pos : 0 < ‖WithLp.toLp 2 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hp0 : p ≠ 0 := by intro h; rw [h] at hp2; norm_num at hp2
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hp_ge2 : 2 ≤ p.toReal := by
      have := ENNReal.toReal_mono hptop hp2; simpa using this
    have hterm : ∀ i : Fin n, ‖x i‖ ^ p.toReal ≤ ‖WithLp.toLp 2 x‖ ^ (p.toReal - 2) * ‖x i‖ ^ 2 := by
      intro i
      have hi : ‖x i‖ ≤ ‖WithLp.toLp 2 x‖ := PiLp.norm_apply_le (WithLp.toLp 2 x) i
      have hpow : ‖x i‖ ^ (p.toReal - 2) ≤ ‖WithLp.toLp 2 x‖ ^ (p.toReal - 2) :=
        Real.rpow_le_rpow (norm_nonneg _) hi (by linarith)
      by_cases hxi : ‖x i‖ = 0
      · rw [hxi, Real.zero_rpow hp_pos.ne']; positivity
      · have hxi_pos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
        have hsplit : ‖x i‖ ^ p.toReal = ‖x i‖ ^ (p.toReal - 2) * ‖x i‖ ^ 2 := by
          rw [← Real.rpow_natCast ‖x i‖ 2, ← Real.rpow_add hxi_pos]; congr 1; push_cast; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hsum : ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤ ‖WithLp.toLp 2 x‖ ^ p.toReal := by
      have h1 : ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤
          ‖WithLp.toLp 2 x‖ ^ (p.toReal - 2) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hterm i
      have h2 : ∑ i : Fin n, ‖x i‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
        rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hS : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ (2 : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        simp only [ENNReal.toReal_ofNat]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
        norm_num
      rw [h2, ← Real.rpow_natCast ‖WithLp.toLp 2 x‖ 2, ← Real.rpow_add h2pos] at h1
      simpa [sub_add_cancel] using h1
    rw [PiLp.norm_eq_sum hp_pos]
    calc (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (‖WithLp.toLp 2 x‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum (by positivity)
      _ = ‖WithLp.toLp 2 x‖ := by
          rw [← Real.rpow_mul h2pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Norm comparison for `1 ≤ p ≤ 2`: `‖x‖_2 ≤ ‖x‖_p`. -/
lemma lp_norm_two_le_of_le_two {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {n : ℕ}
    (hp2 : p ≤ 2) (x : Fin n → 𝕂) :
    ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp p x‖ := by
  have hp1 : 1 ≤ p := hp.out
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp1; norm_num at hp1
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_le2 : p.toReal ≤ 2 := by
    have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hp2; simpa using this
  by_cases hx : ‖WithLp.toLp p x‖ = 0
  · have hzero : x = 0 := by
      have h1 : WithLp.toLp p x = 0 := norm_eq_zero.mp hx
      ext i; exact congrArg (fun v : LpSpace 𝕂 p n => v i) h1
    subst hzero; simp
  · have hpnorm_pos : 0 < ‖WithLp.toLp p x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hterm : ∀ i : Fin n, ‖x i‖ ^ 2 ≤ ‖WithLp.toLp p x‖ ^ (2 - p.toReal) * ‖x i‖ ^ p.toReal := by
      intro i
      have hi : ‖x i‖ ≤ ‖WithLp.toLp p x‖ := PiLp.norm_apply_le (WithLp.toLp p x) i
      have hpow : ‖x i‖ ^ (2 - p.toReal) ≤ ‖WithLp.toLp p x‖ ^ (2 - p.toReal) :=
        Real.rpow_le_rpow (norm_nonneg _) hi (by linarith)
      by_cases hxi : ‖x i‖ = 0
      · rw [hxi, zero_pow two_ne_zero]; exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg le_rfl _)
      · have hxi_pos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
        have hsplit : ‖x i‖ ^ 2 = ‖x i‖ ^ (2 - p.toReal) * ‖x i‖ ^ p.toReal := by
          rw [← Real.rpow_natCast ‖x i‖ 2, ← Real.rpow_add hxi_pos]; congr 1; push_cast; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) _)
    have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ‖WithLp.toLp p x‖ ^ 2 := by
      have h1 : ∑ i : Fin n, ‖x i‖ ^ 2 ≤
          ‖WithLp.toLp p x‖ ^ (2 - p.toReal) * ∑ i : Fin n, ‖x i‖ ^ p.toReal := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hterm i
      have h2 : ∑ i : Fin n, ‖x i‖ ^ p.toReal = ‖WithLp.toLp p x‖ ^ p.toReal := by
        rw [PiLp.norm_eq_sum hp_pos]
        have hS : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ p.toReal := Finset.sum_nonneg fun _ _ => by positivity
        rw [← Real.rpow_mul hS, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [h2, ← Real.rpow_add hpnorm_pos, sub_add_cancel, Real.rpow_ofNat] at h1
      exact h1
    have hnorm2_sq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hS : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ (2 : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 x), hpnorm_pos]

/-- Norm comparison for `1 ≤ p ≤ 2`: `‖x‖_p ≤ n^(1/p - 1/2) ‖x‖_2`. -/
lemma lp_norm_le_two_mul_of_le_two {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {n : ℕ}
    (hp2 : p ≤ 2) (x : Fin n → 𝕂) :
    ‖WithLp.toLp p x‖ ≤ (n : ℝ) ^ (1 / p.toReal - 1 / 2) * ‖WithLp.toLp 2 x‖ := by
  have hp1 : 1 ≤ p := hp.out
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp1; norm_num at hp1
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_le2 : p.toReal ≤ 2 := by
    have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hp2; simpa using this
  rcases eq_or_lt_of_le hp_le2 with h2 | hlt2
  · have hp_eq : p = 2 := by
      rw [← ENNReal.ofReal_toReal hptop, h2]; norm_num
    subst hp_eq
    have hexp : (1 / (2 : ℝ≥0∞).toReal - 1 / 2 : ℝ) = 0 := by norm_num
    rw [hexp, Real.rpow_zero, one_mul]
  · have hq_gt1 : 1 < 2 / p.toReal := (one_lt_div hp_pos).mpr hlt2
    have hconj : Real.HolderConjugate (2 / p.toReal) (2 / (2 - p.toReal)) :=
      Real.holderConjugate_iff.mpr ⟨hq_gt1, by field_simp [hp_pos.ne', (sub_pos.mpr hlt2).ne']; ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i : Fin n => ‖x i‖ ^ p.toReal) (fun _ : Fin n => (1 : ℝ)) hconj
    have hsum_left : ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤
        (∑ i : Fin n, ‖x i‖ ^ 2) ^ (p.toReal / 2) * (n : ℝ) ^ (1 - p.toReal / 2) := by
      have h1 : ∀ i : Fin n, |‖x i‖ ^ p.toReal| ^ (2 / p.toReal) = ‖x i‖ ^ 2 := fun i => by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_ofNat]
      have h2 : ∑ i : Fin n, |(1 : ℝ)| ^ (2 / (2 - p.toReal)) = (n : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have he1 : 1 / (2 / p.toReal) = p.toReal / 2 := by field_simp [hp_pos.ne']
      have he2 : 1 / (2 / (2 - p.toReal)) = 1 - p.toReal / 2 := by
        field_simp [(sub_pos.mpr hlt2).ne']
      simpa only [mul_one, h1, h2, he1, he2] using hholder
    rw [PiLp.norm_eq_sum hp_pos]
    have hS2 : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSp : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ p.toReal := Finset.sum_nonneg fun _ _ => by positivity
    have hnorm2 : ‖WithLp.toLp 2 x‖ = (∑ i : Fin n, ‖x i‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    calc (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
        ≤ ((∑ i : Fin n, ‖x i‖ ^ 2) ^ (p.toReal / 2) * (n : ℝ) ^ (1 - p.toReal / 2)) ^
            (1 / p.toReal) :=
          Real.rpow_le_rpow hSp hsum_left (by positivity)
      _ = ((∑ i : Fin n, ‖x i‖ ^ 2) ^ (p.toReal / 2)) ^ (1 / p.toReal) *
            ((n : ℝ) ^ (1 - p.toReal / 2)) ^ (1 / p.toReal) :=
          Real.mul_rpow (Real.rpow_nonneg hS2 _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (n : ℝ) ^ (1 / p.toReal - 1 / 2) * ‖WithLp.toLp 2 x‖ := by
          rw [← Real.rpow_mul hS2, ← Real.rpow_mul (Nat.cast_nonneg n), hnorm2, mul_comm]
          congr 2
          · field_simp [hp_pos.ne']
          · field_simp [hp_pos.ne']

/-- Exact Banach–Mazur distance `d_BM(ℓ_p^n, ℓ_2^n) = n^(|1 - 2/p|/2)` (`1 ≤ p < ∞`)
and `√n` (`p = ∞`) over `𝕂 ∈ {ℝ, ℂ}`. -/
theorem banachMazurDist_lpSpace_eq {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {n : ℕ} (hn : 1 ≤ n) :
    banachMazurDist 𝕂 (LpSpace 𝕂 p n) (EuclideanSpace 𝕂 (Fin n)) =
      (n : ℝ) ^ (lpExponentGap p / 2) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_antisymm
  · -- Upper bound via the identity map `lpIdEquiv`
    let I : LpSpace 𝕂 p n ≃L[𝕂] EuclideanSpace 𝕂 (Fin n) := lpToEuclid 𝕂 p n
    have hbm : banachMazurDist 𝕂 (LpSpace 𝕂 p n) (EuclideanSpace 𝕂 (Fin n)) ≤
        ‖I.toContinuousLinearMap‖ * ‖I.symm.toContinuousLinearMap‖ := banachMazurDist_le I
    by_cases htop : p = ∞
    · subst htop
      have hI1 : ‖I.toContinuousLinearMap‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        have hsq : ‖I x‖ ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
          have hnorm2 : ‖I x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
            rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
            have hS : 0 ≤ ∑ i : Fin n, ‖(I x) i‖ ^ (2 : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
            simp only [ENNReal.toReal_ofNat]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
            norm_num; rfl
          rw [hnorm2]
          calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 :=
                Finset.sum_le_sum fun i _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
            _ = (n : ℝ) * ‖x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        have hrhs : ((n : ℝ) ^ ((1 : ℝ) / 2) * ‖x‖) ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
        change ‖I x‖ ≤ _
        nlinarith [norm_nonneg (I x), mul_nonneg (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 2)) (norm_nonneg x)]
      have hI2 : ‖I.symm.toContinuousLinearMap‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul, PiLp.norm_eq_ciSup]
        exact ciSup_le fun i => PiLp.norm_apply_le x i
      calc banachMazurDist 𝕂 (LpSpace 𝕂 ∞ n) (EuclideanSpace 𝕂 (Fin n))
          ≤ ‖I.toContinuousLinearMap‖ * ‖I.symm.toContinuousLinearMap‖ := hbm
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * 1 :=
            mul_le_mul hI1 hI2 (norm_nonneg _) (by positivity)
        _ = (n : ℝ) ^ (lpExponentGap ∞ / 2) := by simp [lpExponentGap]
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (by intro h0; have := hp.out; rw [h0] at this; norm_num at this) htop
      rcases le_total p 2 with hp2 | hp2
      · have hp_le2 : p.toReal ≤ 2 := by
          have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hp2; simpa using this
        have hI1 : ‖I.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            rw [one_mul]; exact lp_norm_two_le_of_le_two hp2 (WithLp.ofLp x)
        have hI2 : ‖I.symm.toContinuousLinearMap‖ ≤
            (n : ℝ) ^ (1 / p.toReal - 1 / 2) :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
            lp_norm_le_two_mul_of_le_two hp2 (WithLp.ofLp x)
        have hexp : lpExponentGap p / 2 = 1 / p.toReal - 1 / 2 := by
          have hneg : 1 - 2 / p.toReal ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hp_pos]; linarith
          simp only [lpExponentGap, htop, ↓reduceIte, abs_of_nonpos hneg]; ring
        calc banachMazurDist 𝕂 (LpSpace 𝕂 p n) (EuclideanSpace 𝕂 (Fin n))
            ≤ ‖I.toContinuousLinearMap‖ * ‖I.symm.toContinuousLinearMap‖ := hbm
          _ ≤ 1 * (n : ℝ) ^ (1 / p.toReal - 1 / 2) := mul_le_mul hI1 hI2 (norm_nonneg _) zero_le_one
          _ = (n : ℝ) ^ (lpExponentGap p / 2) := by rw [one_mul, hexp]
      · have hp_ge2 : 2 ≤ p.toReal := by
          have := ENNReal.toReal_mono htop hp2; simpa using this
        have hI1 : ‖I.toContinuousLinearMap‖ ≤
            (n : ℝ) ^ (1 / 2 - 1 / p.toReal) :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
            lp_norm_two_le_of_two_le hp2 htop (WithLp.ofLp x)
        have hI2 : ‖I.symm.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            rw [one_mul]; exact lp_norm_le_two_of_two_le hp2 htop (WithLp.ofLp x)
        have hexp : lpExponentGap p / 2 = 1 / 2 - 1 / p.toReal := by
          have hpos : 0 ≤ 1 - 2 / p.toReal := by rw [sub_nonneg, div_le_one hp_pos]; exact hp_ge2
          simp only [lpExponentGap, htop, ↓reduceIte, abs_of_nonneg hpos]; ring
        calc banachMazurDist 𝕂 (LpSpace 𝕂 p n) (EuclideanSpace 𝕂 (Fin n))
            ≤ ‖I.toContinuousLinearMap‖ * ‖I.symm.toContinuousLinearMap‖ := hbm
          _ ≤ (n : ℝ) ^ (1 / 2 - 1 / p.toReal) * 1 :=
              mul_le_mul hI1 hI2 (norm_nonneg _) (by positivity)
          _ = (n : ℝ) ^ (lpExponentGap p / 2) := by rw [mul_one, hexp]
  · -- Lower bound by averaging over coordinate signs and cyclic shifts
    have hne : Nonempty (LpSpace 𝕂 p n ≃L[𝕂] EuclideanSpace 𝕂 (Fin n)) := ⟨lpToEuclid 𝕂 p n⟩
    refine le_banachMazurDist hne fun T => ?_
    set A : ℝ := ‖T.toContinuousLinearMap‖
    set B : ℝ := ‖T.symm.toContinuousLinearMap‖
    set c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2
    have havg : ∀ y : LpSpace 𝕂 p n,
        ∑ k : Fin n, ∑ ε : Fin n → Bool, ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖ ^ 2 =
          (2 : ℝ) ^ n * (n : ℝ) * (c * ∑ j : Fin n, ‖y j‖ ^ 2) := by
      intro y
      simp_rw [show ∀ z, T z = T.toContinuousLinearMap z from fun _ => rfl,
        sum_signMap_norm_sq T.toContinuousLinearMap]
      rw [← Finset.mul_sum]
      have hshift_sum :
          ∑ k : Fin n, ∑ i : Fin n,
            ‖(lpShiftMap 𝕂 p n k y) i‖ ^ 2 * ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2 =
          (∑ i : Fin n, ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2) *
            (∑ j : Fin n, ‖y j‖ ^ 2) := by
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin n,
            ∑ k : Fin n, ‖y (i + k)‖ ^ 2 * ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2 =
              ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2 * ∑ j : Fin n, ‖y j‖ ^ 2 := by
          intro i
          rw [← Finset.sum_mul, mul_comm]
          congr 1
          exact Fintype.sum_equiv (Equiv.addLeft i)
            (fun k => ‖y (i + k)‖ ^ 2) (fun j => ‖y j‖ ^ 2) (fun _ => rfl)
        simp_rw [lpShiftMap, LinearMap.coe_mk, AddHom.coe_mk, hinner, ← Finset.sum_mul]
      change (2 : ℝ) ^ n * ∑ k : Fin n, ∑ i : Fin n, ‖(lpShiftMap 𝕂 p n k y) i‖ ^ 2 * ‖T (WithLp.toLp p (Pi.single i (1 : 𝕂)))‖ ^ 2 = _
      rw [hshift_sum]
      dsimp only [c]
      field_simp [hn_pos.ne']
    have hlow : ∀ y : LpSpace 𝕂 p n, ‖y‖ ^ 2 ≤ B ^ 2 * (c * ∑ j : Fin n, ‖y j‖ ^ 2) := by
      intro y
      have hterm : ∀ (k : Fin n) (ε : Fin n → Bool),
          ‖y‖ ^ 2 ≤ B ^ 2 * ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖ ^ 2 := by
        intro k ε
        have h1 : ‖y‖ ≤ B * ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖ := by
          calc ‖y‖ = ‖lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y)‖ := by
                rw [norm_lpSignMap, norm_lpShiftMap]
            _ = ‖T.symm (T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y)))‖ := by simp
            _ ≤ B * ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖ :=
                T.symm.toContinuousLinearMap.le_opNorm _
        have h2 := pow_le_pow_left₀ (norm_nonneg y) h1 2
        linarith [show (B * ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖) ^ 2 =
          B ^ 2 * ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖ ^ 2 by ring]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
        Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) => hterm k ε
      simp_rw [← Finset.mul_sum] at hsum
      rw [havg y] at hsum
      have hlhs : ∑ _k : Fin n, ∑ _ε : Fin n → Bool, ‖y‖ ^ 2 = (2 : ℝ) ^ n * (n : ℝ) * ‖y‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hlhs] at hsum
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (n : ℝ) := by positivity
      exact le_of_mul_le_mul_left (by linarith) hpos
    have hhigh : ∀ y : LpSpace 𝕂 p n, c * ∑ j : Fin n, ‖y j‖ ^ 2 ≤ A ^ 2 * ‖y‖ ^ 2 := by
      intro y
      have hterm : ∀ (k : Fin n) (ε : Fin n → Bool),
          ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖ ^ 2 ≤ A ^ 2 * ‖y‖ ^ 2 := by
        intro k ε
        have h1 : ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖ ≤ A * ‖y‖ := by
          calc ‖T (lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y))‖
              ≤ A * ‖lpSignMap 𝕂 p n ε (lpShiftMap 𝕂 p n k y)‖ :=
                T.toContinuousLinearMap.le_opNorm _
            _ = A * ‖y‖ := by rw [norm_lpSignMap, norm_lpShiftMap]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [show (A * ‖y‖) ^ 2 = A ^ 2 * ‖y‖ ^ 2 by ring]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
        Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) => hterm k ε
      rw [havg y] at hsum
      have hrhs : ∑ _k : Fin n, ∑ _ε : Fin n → Bool, A ^ 2 * ‖y‖ ^ 2 =
          (2 : ℝ) ^ n * (n : ℝ) * (A ^ 2 * ‖y‖ ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hrhs] at hsum
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (n : ℝ) := by positivity
      exact le_of_mul_le_mul_left hsum hpos
    let i0 : Fin n := ⟨0, by omega⟩
    let e0 : LpSpace 𝕂 p n := WithLp.toLp p (Pi.single i0 (1 : 𝕂))
    let ones : LpSpace 𝕂 p n := WithLp.toLp p (fun _ => (1 : 𝕂))
    have he0_l2 : ∑ j : Fin n, ‖e0 j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [e0]
      · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have he0_lp : ‖e0‖ = 1 := by
      by_cases htop : p = ∞
      · subst htop
        rw [PiLp.norm_eq_ciSup]
        apply le_antisymm
        · exact ciSup_le fun j => by
            by_cases hj : j = i0 <;> simp [e0, hj]
        · exact le_ciSup_of_le (Set.finite_range _).bddAbove i0 (by simp [e0])
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (by intro h0; have := hp.out; rw [h0] at this; norm_num at this) htop
        rw [PiLp.norm_eq_sum hp_pos, Finset.sum_eq_single i0]
        · simp [e0]
        · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj, Real.zero_rpow hp_pos.ne']
        · intro h; exact absurd (Finset.mem_univ i0) h
    have hones_l2 : ∑ j : Fin n, ‖ones j‖ ^ 2 = n := by simp [ones]
    have h1_le : 1 ≤ B ^ 2 * c := by
      have := hlow e0; rwa [he0_lp, he0_l2, one_pow, mul_one] at this
    have hc_le : c ≤ A ^ 2 := by
      have := hhigh e0; rwa [he0_lp, he0_l2, one_pow, mul_one, mul_one] at this
    have hones_low : ‖ones‖ ^ 2 ≤ B ^ 2 * (c * n) := by
      simpa [hones_l2] using hlow ones
    have hones_high : c * n ≤ A ^ 2 * ‖ones‖ ^ 2 := by
      simpa [hones_l2] using hhigh ones
    have hAB_nn : 0 ≤ A * B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq_bound : ((n : ℝ) ^ (lpExponentGap p / 2)) ^ 2 ≤ (A * B) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hexp : lpExponentGap p / 2 * (2 : ℕ) = lpExponentGap p := by push_cast; ring
      rw [hexp]
      by_cases htop : p = ∞
      · subst htop
        have hones_inf : ‖ones‖ = 1 := by
          rw [PiLp.norm_eq_ciSup]
          have : Nonempty (Fin n) := ⟨i0⟩
          simp [ones]
        simp only [lpExponentGap, ↓reduceIte, Real.rpow_one]
        rw [hones_inf, one_pow, mul_one] at hones_high
        have hmul : (n : ℝ) ≤ (B ^ 2 * c) * (n : ℝ) := by
          calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
            _ ≤ (B ^ 2 * c) * (n : ℝ) := mul_le_mul_of_nonneg_right h1_le hn_pos.le
        calc (n : ℝ) ≤ B ^ 2 * (c * n) := by linarith
          _ ≤ B ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hones_high (sq_nonneg B)
          _ = (A * B) ^ 2 := by ring
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (by intro h0; have := hp.out; rw [h0] at this; norm_num at this) htop
        have hones_lp : ‖ones‖ ^ 2 = (n : ℝ) ^ (2 / p.toReal) := by
          rw [PiLp.norm_eq_sum hp_pos]
          simp only [ones, norm_one, Real.one_rpow, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 1; push_cast; ring
        rcases le_total p 2 with hp2 | hp2
        · have hp_le2 : p.toReal ≤ 2 := by
            have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hp2; simpa using this
          have hneg : 1 - 2 / p.toReal ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hp_pos]; linarith
          simp only [lpExponentGap, htop, ↓reduceIte, abs_of_nonpos hneg]
          have hbound : (n : ℝ) ^ (2 / p.toReal) ≤ (A * B) ^ 2 * (n : ℝ) := by
            calc (n : ℝ) ^ (2 / p.toReal) = ‖ones‖ ^ 2 := hones_lp.symm
              _ ≤ B ^ 2 * (c * n) := hones_low
              _ ≤ B ^ 2 * (A ^ 2 * n) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le hn_pos.le)
                    (sq_nonneg B)
              _ = (A * B) ^ 2 * (n : ℝ) := by ring
          have hmul : (n : ℝ) ^ (-(1 - 2 / p.toReal)) * (n : ℝ) = (n : ℝ) ^ (2 / p.toReal) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          exact le_of_mul_le_mul_right (by linarith) hn_pos
        · have hp_ge2 : 2 ≤ p.toReal := by
            have := ENNReal.toReal_mono htop hp2; simpa using this
          have hpos : 0 ≤ 1 - 2 / p.toReal := by rw [sub_nonneg, div_le_one hp_pos]; exact hp_ge2
          simp only [lpExponentGap, htop, ↓reduceIte, abs_of_nonneg hpos]
          have hbound : (n : ℝ) ≤ (A * B) ^ 2 * (n : ℝ) ^ (2 / p.toReal) := by
            calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
              _ ≤ (B ^ 2 * c) * (n : ℝ) := mul_le_mul_of_nonneg_right h1_le hn_pos.le
              _ = B ^ 2 * (c * n) := by ring
              _ ≤ B ^ 2 * (A ^ 2 * ‖ones‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hones_high (sq_nonneg B)
              _ = (A * B) ^ 2 * (n : ℝ) ^ (2 / p.toReal) := by rw [hones_lp]; ring
          have hmul : (n : ℝ) ^ (1 - 2 / p.toReal) * (n : ℝ) ^ (2 / p.toReal) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; simp
          have hnp_pos : (0 : ℝ) < (n : ℝ) ^ (2 / p.toReal) := Real.rpow_pos_of_pos hn_pos _
          exact le_of_mul_le_mul_right (by linarith) hnp_pos
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (lpExponentGap p / 2), hAB_nn]

end BanachMazurLp

end TruthMines.Results.FiniteDimensionalRotationStability

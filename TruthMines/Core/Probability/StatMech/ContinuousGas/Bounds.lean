module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.GroupTheory.Perm.Fin
public import TruthMines.Core.Probability.StatMech.ContinuousGas.ClusterCoefficients

/-!
# Bounds for the coefficients of the correlation functions

* `IsStableFactor.exists_perm_cons`: by stability, among finitely many particles there is one whose
  Boltzmann factors with the others have a product of at most `b ^ 2`.
* `treeNumber_succ`: the numbers `n (n + k) ^ (k - 1) / k!` satisfy the recursion which the
  Kirkwood–Salsburg equations give for upper bounds of the coefficients.
* `tsum_treeNumber_le`: their generating function at `t` is at most `e ^ n` if `e t ≤ 1`.
* `abs_clusterCoeff_le_of_isFiniteMeasure`: in a finite volume, the coefficient of order `k` for `n`
  particles is at most `C ^ k (b ^ 2) ^ (n + k - 1) n (n + k) ^ (k - 1) / k!`.

The Kirkwood–Salsburg equations single out one particle. In a finite volume the coefficients do not
depend on the order of the particles, so we may single out a particle as in the first item. This
works for signed coefficients and uses no graphs or trees.

References: O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math.
Phys. 4 (1963) 1312–1320; D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25
(1963) 109–120; D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapter 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset MeasureTheory
open scoped Nat

/-- The numbers `n (n + k) ^ (k - 1) / k!`, with the value `1` for `k = 0`. -/
noncomputable def treeNumber (n k : ℕ) : ℝ :=
  if k = 0 then 1 else n * ((n : ℝ) + k) ^ (k - 1) / k !

theorem treeNumber_zero_right (n : ℕ) : treeNumber n 0 = 1 := by simp [treeNumber]

theorem treeNumber_zero_succ (k : ℕ) : treeNumber 0 (k + 1) = 0 := by simp [treeNumber]

theorem treeNumber_nonneg (n k : ℕ) : 0 ≤ treeNumber n k := by
  rw [treeNumber]
  split_ifs
  · exact zero_le_one
  · positivity

theorem treeNumber_one (k : ℕ) : treeNumber 1 k = ((k : ℝ) + 1) ^ (k - 1) / k ! := by
  rcases k with _ | k <;> simp [treeNumber, add_comm]

theorem treeNumber_eq_div {n k : ℕ} (h : 0 < n + k) :
    treeNumber n k = n * ((n : ℝ) + k) ^ k / (k ! * ((n : ℝ) + k)) := by
  have h₁ : (0 : ℝ) < n + k := by exact_mod_cast h
  rcases k with _ | k
  · have h₂ : (n : ℝ) ≠ 0 := by simpa using h₁.ne'
    simp [treeNumber, h₂]
  · rw [treeNumber, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, pow_succ]
    field_simp

/-- The recursion of the Kirkwood–Salsburg equations for the numbers `treeNumber n k`. -/
theorem treeNumber_succ (n k : ℕ) :
    treeNumber (n + 1) k = ∑ p ∈ antidiagonal k, (p.1 ! : ℝ)⁻¹ * treeNumber (n + p.1) p.2 := by
  rcases k with _ | k
  · simp [treeNumber]
  set N : ℝ := n + (k + 1 : ℕ) with hN
  have hN₀ : 0 < N := by rw [hN]; positivity
  have h₁ : ∀ p ∈ antidiagonal (k + 1), (p.1 ! : ℝ)⁻¹ * treeNumber (n + p.1) p.2 =
      ((k + 1)! * N)⁻¹ * (((k + 1).choose p.1 : ℝ) * ((n : ℝ) + p.1) * N ^ p.2) := by
    rintro ⟨i, j⟩ hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    have h₂ : ((n + i : ℕ) : ℝ) + j = N := by
      rw [hN, ← hp]
      push_cast
      ring
    rw [treeNumber_eq_div (by omega), h₂, ← hp, Nat.cast_add_choose ℝ]
    push_cast
    field_simp
  have h₂ : ∑ p ∈ antidiagonal (k + 1), ((k + 1).choose p.1 : ℝ) * N ^ p.2 =
      (N + 1) ^ (k + 1) := by
    rw [add_comm N 1, (Commute.all 1 N).add_pow']
    exact sum_congr rfl fun p _ ↦ by simp
  have h₃ : ∑ p ∈ antidiagonal (k + 1), ((k + 1).choose p.1 : ℝ) * p.1 * N ^ p.2 =
      (k + 1) * (N + 1) ^ k := by
    rw [Nat.sum_antidiagonal_succ, add_comm N 1, (Commute.all 1 N).add_pow', mul_sum]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine sum_congr rfl fun p _ ↦ ?_
    have := Nat.add_one_mul_choose_eq k p.1
    have h₄ : ((k : ℝ) + 1) * (k.choose p.1) = (k + 1).choose (p.1 + 1) * (p.1 + 1 : ℕ) := by
      exact_mod_cast this
    rw [← h₄]
    simp
    ring
  rw [sum_congr rfl h₁, ← mul_sum]
  have h₄ : ∑ p ∈ antidiagonal (k + 1), ((k + 1).choose p.1 : ℝ) * ((n : ℝ) + p.1) * N ^ p.2 =
      n * (N + 1) ^ (k + 1) + (k + 1) * (N + 1) ^ k := by
    rw [← h₂, ← h₃, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [h₄, treeNumber, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  have h₅ : ((n + 1 : ℕ) : ℝ) + (k + 1 : ℕ) = N + 1 := by
    rw [hN]
    push_cast
    ring
  have h₆ : (k : ℝ) + 1 = N - n := by
    rw [hN]
    push_cast
    ring
  rw [h₅, h₆]
  push_cast
  field_simp
  ring

/-- Sums over the triangle of the pairs `(m, j)` with `m + j ≤ K`. -/
theorem sum_range_sum_antidiagonal (K : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ range (K + 1), ∑ p ∈ antidiagonal k, f p.1 p.2 =
      ∑ m ∈ range (K + 1), ∑ j ∈ range (K - m + 1), f m j := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun a ↦ ⟨a.2.1, a.2.2⟩) (fun a ↦ ⟨a.1 + a.2, (a.1, a.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by omega, by omega⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨a, b, c⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨a, b⟩ -
    rfl
  · rintro ⟨a, b, c⟩ -
    rfl

theorem sum_treeNumber_mul_pow_le {t : ℝ} (ht₀ : 0 ≤ t) (ht : Real.exp 1 * t ≤ 1) (K n : ℕ) :
    ∑ k ∈ range (K + 1), treeNumber n k * t ^ k ≤ Real.exp 1 ^ n := by
  induction K using Nat.strong_induction_on generalizing n with | _ K ihK
  induction n with
  | zero =>
    rw [sum_range_succ', sum_eq_zero fun k _ ↦ by rw [treeNumber_zero_succ, zero_mul]]
    simp [treeNumber_zero_right]
  | succ n ihn =>
    have h₁ (k : ℕ) : treeNumber (n + 1) k * t ^ k =
        ∑ p ∈ antidiagonal k, (p.1 ! : ℝ)⁻¹ * t ^ p.1 * (treeNumber (n + p.1) p.2 * t ^ p.2) := by
      rw [treeNumber_succ, sum_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
      ring
    have h₂ : ∀ m ∈ range (K + 1), ∑ j ∈ range (K - m + 1),
        (m ! : ℝ)⁻¹ * t ^ m * (treeNumber (n + m) j * t ^ j) ≤
          Real.exp 1 ^ n * (1 ^ m / m !) := by
      intro m _
      rw [← mul_sum]
      have h₃ : ∑ j ∈ range (K - m + 1), treeNumber (n + m) j * t ^ j ≤
          Real.exp 1 ^ (n + m) := by
        rcases m with _ | m
        · exact ihn
        · rcases K with _ | K
          · simpa [treeNumber_zero_right] using
              one_le_pow₀ (n := n + (m + 1)) (Real.one_le_exp zero_le_one)
          · exact ihK _ (by omega) _
      calc (m ! : ℝ)⁻¹ * t ^ m * ∑ j ∈ range (K - m + 1), treeNumber (n + m) j * t ^ j
          ≤ (m ! : ℝ)⁻¹ * t ^ m * Real.exp 1 ^ (n + m) :=
            mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = Real.exp 1 ^ n * ((Real.exp 1 * t) ^ m / m !) := by
            rw [pow_add, mul_pow]
            ring
        _ ≤ Real.exp 1 ^ n * (1 ^ m / m !) := by
            gcongr
    simp only [h₁]
    rw [sum_range_sum_antidiagonal K fun m j ↦
      (m ! : ℝ)⁻¹ * t ^ m * (treeNumber (n + m) j * t ^ j)]
    refine (sum_le_sum h₂).trans ?_
    rw [← mul_sum, pow_succ]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg zero_le_one _) (by positivity)

theorem summable_treeNumber {t : ℝ} (ht₀ : 0 ≤ t) (ht : Real.exp 1 * t ≤ 1) (n : ℕ) :
    Summable fun k ↦ treeNumber n k * t ^ k :=
  summable_of_sum_range_le (fun k ↦ mul_nonneg (treeNumber_nonneg n k) (pow_nonneg ht₀ k))
    fun K ↦ (sum_le_sum_of_subset_of_nonneg (range_mono K.le_succ) fun k _ _ ↦
      mul_nonneg (treeNumber_nonneg n k) (pow_nonneg ht₀ k)).trans
        (sum_treeNumber_mul_pow_le ht₀ ht K n)

theorem tsum_treeNumber_le {t : ℝ} (ht₀ : 0 ≤ t) (ht : Real.exp 1 * t ≤ 1) (n : ℕ) :
    ∑' k, treeNumber n k * t ^ k ≤ Real.exp 1 ^ n :=
  Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (treeNumber_nonneg n k) (pow_nonneg ht₀ k))
    fun K ↦ (sum_le_sum_of_subset_of_nonneg (range_mono K.le_succ) fun k _ _ ↦
      mul_nonneg (treeNumber_nonneg n k) (pow_nonneg ht₀ k)).trans
        (sum_treeNumber_mul_pow_le ht₀ ht K n)

variable {X : Type*}

theorem ofFn_perm_cons_succAbove {n : ℕ} (v : Fin (n + 1) → X) (i : Fin (n + 1)) :
    (List.ofFn v).Perm (v i :: List.ofFn fun j ↦ v (i.succAbove j)) := by
  have h : List.ofFn (v ∘ i.cycleRange.symm) = v i :: List.ofFn fun j ↦ v (i.succAbove j) := by
    rw [List.ofFn_succ]
    simp [Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
  rw [← h]
  exact (Equiv.Perm.ofFn_comp_perm _ _).symm

variable [MeasurableSpace X] {g : X → X → ℝ} {b C : ℝ}

/-- Among finitely many points there is one whose interaction with all others is bounded below:
the product of its factors `g` is at most `b ^ 2`. -/
theorem IsStableFactor.exists_perm_cons (hg : IsStableFactor g b) {L : List X} (hL : L ≠ []) :
    ∃ x L', L.Perm (x :: L') ∧ (L'.map (g x)).prod ≤ b ^ 2 := by
  obtain ⟨n, v, rfl⟩ : ∃ n, ∃ v : Fin (n + 1) → X, L = List.ofFn v := by
    obtain ⟨y, M, rfl⟩ := List.exists_cons_of_ne_nil hL
    exact ⟨M.length, (y :: M).get, (List.ofFn_get _).symm⟩
  by_contra! h
  have hb : 0 < b := by
    have : Nonempty X := ⟨v 0⟩
    exact zero_lt_one.trans_le hg.one_le
  have h₁ (i : Fin (n + 1)) : b ^ 2 < ∏ j, g (v i) (v (i.succAbove j)) := by
    simpa [List.map_ofFn, List.prod_ofFn] using h _ _ (ofFn_perm_cons_succAbove v i)
  have h₂ (i : Fin (n + 1)) : ∏ j, g (v i) (v (i.succAbove j)) =
      (∏ j ∈ Ioi i, g (v i) (v j)) * ∏ j ∈ Iio i, g (v i) (v j) := by
    rw [← prod_union (disjoint_left.2 fun j hj hj' ↦
      lt_asymm (mem_Ioi.1 hj) (mem_Iio.1 hj'))]
    have : Ioi i ∪ Iio i = univ.map i.succAboveEmb := by
      ext j
      simp only [mem_union, mem_Ioi, mem_Iio, mem_map, mem_univ, true_and, Fin.coe_succAboveEmb,
        Fin.exists_succAbove_eq_iff]
      exact lt_or_lt_iff_ne.trans ne_comm
    rw [this, prod_map]
    rfl
  have h₃ : ∏ i, ∏ j ∈ Iio i, g (v i) (v j) = ∏ i, ∏ j ∈ Ioi i, g (v i) (v j) := by
    rw [prod_comm' (t' := univ) (s' := fun j ↦ Ioi j) (by simp)]
    exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ hg.symm _ _
  have h₄ : ∏ _i : Fin (n + 1), b ^ 2 < ∏ i, ∏ j, g (v i) (v (i.succAbove j)) :=
    prod_lt_prod_of_nonempty₀ (fun _ _ ↦ pow_pos hb 2) (fun i _ ↦ h₁ i) univ_nonempty
  have h₅ := hg.weight_le (List.ofFn v)
  rw [pairWeight_ofFn, List.length_ofFn] at h₅
  have h₆ : 0 ≤ ∏ i, ∏ j ∈ Ioi i, g (v i) (v j) :=
    prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hg.nonneg _ _
  simp only [h₂, prod_mul_distrib, h₃, prod_const, card_univ, Fintype.card_fin] at h₄
  have h₇ := mul_le_mul h₅ h₅ h₆ (by positivity)
  rw [← pow_mul, mul_comm 2, pow_mul, sq] at h₄
  exact absurd h₄ (not_lt.2 h₇)

theorem IsStableFactor.prod_nonneg (hg : IsStableFactor g b) (x : X) (L : List X) :
    0 ≤ (L.map (g x)).prod := List.prod_nonneg fun a ha ↦ by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
  exact hg.nonneg x y

/-- One step of the recursion for the bounds. -/
theorem abs_clusterCoeff_cons_le (hg : IsStableFactor g b) {μ : Measure X} [SigmaFinite μ]
    (hμ : IsRegularFactor g μ C) {k n D : ℕ} {x : X} {L : List X} (hL : L.length = n)
    (h : ∀ m : Fin (k + 1), ∀ L' : List X, L'.length = n + m →
      |clusterCoeff g μ (k - m) L'| ≤
        C ^ (k - m : ℕ) * treeNumber (n + m) (k - m) * (b ^ 2) ^ D) :
    |clusterCoeff g μ k (x :: L)| ≤
      (L.map (g x)).prod * (C ^ k * treeNumber (n + 1) k * (b ^ 2) ^ D) := by
  have : Nonempty X := ⟨x⟩
  have hC := hμ.nonneg
  rw [clusterCoeff_cons, abs_mul, abs_of_nonneg (hg.prod_nonneg x L)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (hg.prod_nonneg x L)
  rw [treeNumber_succ, ← sum_fin_eq_sum_antidiagonal k fun m j ↦
    (m ! : ℝ)⁻¹ * treeNumber (n + m) j, mul_sum, sum_mul]
  refine sum_le_sum fun m _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℕ)! : ℝ)⁻¹)]
  have h₁ := hμ.abs_integral_le x (m := m)
    (F := fun u ↦ clusterCoeff g μ (k - m) (L ++ List.ofFn u))
    (mul_nonneg (mul_nonneg (pow_nonneg hC _) (treeNumber_nonneg _ _)) (by positivity))
    fun u ↦ h m _ (by simp [hL])
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  have h₂ : C ^ k = C ^ (m : ℕ) * C ^ (k - m : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h₂]
  ring

/-- The bound of Penrose and Ruelle for the coefficients in a finite volume. -/
theorem abs_clusterCoeff_le_of_isFiniteMeasure (hg : IsStableFactor g b) {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : IsRegularFactor g μ C) (k : ℕ) (L : List X) :
    |clusterCoeff g μ k L| ≤
      C ^ k * treeNumber L.length k * (b ^ 2) ^ (L.length + k - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, L.length = n := ⟨_, rfl⟩
  rw [hn]
  induction k using Nat.strong_induction_on generalizing n L with | _ k ihk
  induction n generalizing L with
  | zero =>
    rw [List.length_eq_zero_iff.1 hn, clusterCoeff_nil]
    rcases k with _ | k <;> simp [treeNumber]
  | succ n ihn =>
    obtain ⟨x, L', hp, hx⟩ := hg.exists_perm_cons (L := L) (by rintro rfl; simp at hn)
    have hL' : L'.length = n := by simpa [hn] using hp.length_eq.symm
    have : Nonempty X := ⟨x⟩
    have hb := hg.one_le
    have hC := hμ.nonneg
    rw [clusterCoeff_perm_of_isFiniteMeasure hg hμ k hp]
    have h₁ := abs_clusterCoeff_cons_le hg hμ (x := x) hL' (D := n + k - 1)
        fun (m : Fin (k + 1)) L'' hL'' ↦ by
      have h₂ : n + k - 1 = (n + m) + (k - m) - 1 := by have := m.is_lt; omega
      rw [h₂]
      obtain ⟨_ | m, hm⟩ := m
      · exact ihn L'' hL''
      · exact ihk (k - (m + 1)) (by omega) L'' _ hL''
    refine h₁.trans ?_
    have h₃ : 0 ≤ C ^ k * treeNumber (n + 1) k :=
      mul_nonneg (pow_nonneg hC _) (treeNumber_nonneg _ _)
    rcases n with _ | n
    · rw [List.length_eq_zero_iff.1 hL']
      simp only [List.map_nil, List.prod_nil, one_mul]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hb) (by omega)) h₃
    · calc (L'.map (g x)).prod * (C ^ k * treeNumber (n + 1 + 1) k * (b ^ 2) ^ (n + 1 + k - 1))
          ≤ b ^ 2 * (C ^ k * treeNumber (n + 1 + 1) k * (b ^ 2) ^ (n + 1 + k - 1)) :=
            mul_le_mul_of_nonneg_right hx (mul_nonneg h₃ (by positivity))
        _ = C ^ k * treeNumber (n + 1 + 1) k * (b ^ 2) ^ (n + 1 + 1 + k - 1) := by
            rw [show n + 1 + 1 + k - 1 = (n + 1 + k - 1) + 1 by omega, pow_succ]
            ring

end TruthMines.Core.Probability.StatMech.ContinuousGas

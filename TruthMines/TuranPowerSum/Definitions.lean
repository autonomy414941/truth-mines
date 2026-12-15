module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Turán's Pure Power-Sum Minimax Constants (`R_n` and `C_42`)

Canonical definitions and normalization reductions for Turán's pure power-sum problem
(Turán 1953/1984; Erdős Problem #519; `teorth/optimizationproblems` Constant `42a`).

For an integer `n ≥ 1` and a complex tuple `z : Fin n → ℂ` normalized by `max_i ‖z i‖ = 1`:
* `powerSum z k = ∑ i : Fin n, z i ^ k` is the `k`-th pure power sum,
* `maxPowerSum hn z = max_{1 ≤ k ≤ n} ‖powerSum z k‖`,
* `turanR n hn = inf_{max_i ‖z i‖ = 1} maxPowerSum hn z` is the `n`-th Turán minimax constant `R_n`,
* `turanC42 = limsup_{n → ∞} R_n` is Turán's asymptotic pure power-sum constant `C_42`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

open scoped BigOperators

/-- The `k`-th pure power sum `∑_{i=0}^{n-1} z_i^k` of a complex `n`-tuple. -/
def powerSum {n : ℕ} (z : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, z i ^ k

/-- The maximum modulus `max_{1 ≤ k ≤ n} ‖∑_i z_i^k‖` for `n ≥ 1`. -/
noncomputable def maxPowerSum {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : ℝ :=
  (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩ (fun k => ‖powerSum z k‖)

/-- The maximum coordinate modulus `max_{i : Fin n} ‖z_i‖` for `n ≥ 1`. -/
noncomputable def maxCoordNorm {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖)

/-- The `n`-th Turán pure power-sum minimax constant
`R_n = inf_{max_i ‖z_i‖ = 1} max_{1 ≤ k ≤ n} ‖∑_i z_i^k‖`. -/
noncomputable def turanR (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  sInf {M : ℝ | ∃ z : Fin n → ℂ, maxCoordNorm hn z = 1 ∧ M = maxPowerSum hn z}

/-- Turán's asymptotic pure power-sum constant `C_42 = limsup_{n → ∞} R_n` (Erdős Problem #519). -/
noncomputable def turanC42 : ℝ :=
  Filter.limsup (fun n : ℕ => if h : 1 ≤ n then turanR n h else 0) Filter.atTop

/-! ### Basic Bounds and Rotational/Permutation Normalization -/

theorem maxPowerSum_nonneg {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    0 ≤ maxPowerSum hn z := by
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
  exact (norm_nonneg (powerSum z 1)).trans (Finset.le_sup' (fun k => ‖powerSum z k‖) h1)

theorem norm_powerSum_le_maxPowerSum {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ‖powerSum z k‖ ≤ maxPowerSum hn z :=
  Finset.le_sup' (fun m => ‖powerSum z m‖) (Finset.mem_Icc.2 ⟨hk1, hkn⟩)

theorem turanR_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {M : ℝ | ∃ z : Fin n → ℂ, maxCoordNorm hn z = 1 ∧ M = maxPowerSum hn z}.Nonempty := by
  refine ⟨maxPowerSum hn (fun _ => 1), fun _ => 1, ?_, rfl⟩
  unfold maxCoordNorm
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun _ _ => by simp
  · simpa using Finset.le_sup' (fun _ : Fin n => ‖(1 : ℂ)‖) (Finset.mem_univ ⟨0, hn⟩)

theorem turanR_set_bddBelow {n : ℕ} (hn : 1 ≤ n) :
    BddBelow {M : ℝ | ∃ z : Fin n → ℂ, maxCoordNorm hn z = 1 ∧ M = maxPowerSum hn z} := by
  refine ⟨0, ?_⟩
  rintro M ⟨z, -, rfl⟩
  exact maxPowerSum_nonneg hn z

/-- Evaluating at `(1, 0, …, 0)` gives the trivial universal upper bound `R_n ≤ 1`. -/
theorem turanR_le_one {n : ℕ} (hn : 1 ≤ n) : turanR n hn ≤ 1 := by
  let z₀ : Fin n → ℂ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  have hz₀_norm : maxCoordNorm hn z₀ = 1 := by
    unfold maxCoordNorm
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      dsimp [z₀]; split_ifs <;> simp
    · have h0 := Finset.le_sup' (fun i : Fin n => ‖z₀ i‖) (Finset.mem_univ ⟨0, hn⟩)
      simpa [z₀] using h0
  have hz₀_ps : ∀ k : ℕ, 1 ≤ k → powerSum z₀ k = 1 := by
    intro k hk
    unfold powerSum
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [z₀]
    · intro i _ hi
      simp [z₀, hi, zero_pow (Nat.ne_of_gt hk)]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hmax : maxPowerSum hn z₀ = 1 := by
    unfold maxPowerSum
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k hk => ?_
      rw [hz₀_ps k (Finset.mem_Icc.1 hk).1]; simp
    · have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
      have hle := Finset.le_sup' (fun k => ‖powerSum z₀ k‖) h1
      rw [hz₀_ps 1 le_rfl] at hle; simpa using hle
  exact (csInf_le (turanR_set_bddBelow hn) ⟨z₀, hz₀_norm, rfl⟩).trans_eq hmax

/-- Permuting and dividing by a unit-modulus attaining coordinate normalizes any tuple with
`max_i ‖z_i‖ = 1` to one with `w_0 = 1`, `∀ i, ‖w_i‖ ≤ 1`, and identical power-sum moduli. -/
theorem exists_normalized_tuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : maxCoordNorm hn z = 1) :
    ∃ w : Fin n → ℂ, w ⟨0, hn⟩ = 1 ∧ (∀ i : Fin n, ‖w i‖ ≤ 1) ∧
      maxPowerSum hn w = maxPowerSum hn z := by
  have hex : ∃ i₀ ∈ (Finset.univ : Finset (Fin n)),
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖) = ‖z i₀‖ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖)
  rcases hex with ⟨i₀, -, hi₀⟩
  have hnorm_i₀ : ‖z i₀‖ = 1 := hi₀.symm.trans hz
  have hne : z i₀ ≠ 0 := fun h0 => by simp [h0] at hnorm_i₀
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i₀
  let w : Fin n → ℂ := fun i => z (σ i) / z i₀
  refine ⟨w, ?_, ?_, ?_⟩
  · dsimp [w, σ]
    simp [div_self hne]
  · intro i
    dsimp [w]
    rw [norm_div, hnorm_i₀, div_one]
    have hle : ‖z (σ i)‖ ≤ maxCoordNorm hn z :=
      Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ (σ i))
    exact hle.trans_eq hz
  · unfold maxPowerSum
    congr 1
    ext k
    dsimp [powerSum, w]
    have hsum : ∑ i : Fin n, (z (σ i) / z i₀) ^ k = (∑ i : Fin n, z (σ i) ^ k) / (z i₀ ^ k) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [div_pow, div_eq_mul_inv]
    rw [hsum, Equiv.sum_comp σ (fun j => z j ^ k), norm_div, norm_pow, hnorm_i₀, one_pow, div_one]

/-- Criterion reducing a uniform lower bound `c ≤ turanR n hn` to strict exceedance on
normalized complex tuples with `z_0 = 1` and `∀ i, ‖z_i‖ ≤ 1`. -/
theorem le_turanR_of_normalized_strict {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hstrict : ∀ z : Fin n → ℂ, z ⟨0, hn⟩ = 1 → (∀ i : Fin n, ‖z i‖ ≤ 1) →
      c < maxPowerSum hn z) :
    c ≤ turanR n hn := by
  refine le_csInf (turanR_set_nonempty hn) ?_
  rintro M ⟨z, hz, rfl⟩
  rcases exists_normalized_tuple hn z hz with ⟨w, hw0, hwb, hwm⟩
  rw [← hwm]
  exact (hstrict w hw0 hwb).le

/-- Any uniform lower bound `c ≤ R_n` (`∀ n ≥ 1`) transfers to `c ≤ C_42 = limsup_{n → ∞} R_n`. -/
theorem le_turanC42_of_forall_le_turanR {c : ℝ}
    (hc : ∀ (n : ℕ) (hn : 1 ≤ n), c ≤ turanR n hn) :
    c ≤ turanC42 := by
  unfold turanC42
  refine Filter.le_limsup_of_frequently_le ?_ ?_
  · refine (Filter.eventually_ge_atTop 1).frequently.mono ?_
    intro n hn
    simp only [hn, ↓reduceDIte]
    exact hc n hn
  · refine ⟨1, Filter.eventually_map.2 ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [hn, ↓reduceDIte]
    exact turanR_le_one hn

end TruthMines.TuranPowerSum

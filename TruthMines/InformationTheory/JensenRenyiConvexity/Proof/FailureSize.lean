module

public import TruthMines.InformationTheory.JensenRenyiConvexity.Statement
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.Basic
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.JointConvexity
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.DefectBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The size of the failure of joint convexity: Theorem 2

For classical distributions on an alphabet with `d = Fintype.card ι ≥ 2` symbols:

* `maxConvexityDefect_bounds_of_lt_one`, `maxJensenRenyi_bounds_of_lt_one`: for `0 < α < 1`,
  `L_{1-α}(d - 1) ≤ D_α(d) ≤ log 2 + L_{1-α}(d)` and
  `log 2 + L_{1-α}(d - 1) ≤ M_α(d) ≤ log 2 + L_{1-α}(d)`;
* `maxConvexityDefect_bounds_of_one_lt`: for `α > 1`,
  `L_{α-1}(⌊d / 2⌋) ≤ D_α(d) ≤ ½ log d + α log 2 / (α - 1)`;
* `exists_abs_maxConvexityDefect_sub_le`: `D_α(d) = ½ log d + O_α(1)` for every fixed `α > 0`,
  `α ≠ 1`.

The lower bounds are the explicit mixtures of the source: below one, the `d - 1` pairs
`(e_a, e_j)` with equal weights; above one, the pairs `(e_{a₁}, U₂)` and `(U₁, e_{a₂})` on two
disjoint blocks of `⌊d / 2⌋` symbols.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.InformationTheory.JensenRenyiConvexity

open Real Finset

variable {ι : Type*} [Fintype ι]

/-! ### Finite mixtures -/

lemma sum_smul_mem_probVec {κ : Type*} [Fintype κ] {w : κ → ℝ} {P : κ → ι → ℝ}
    (hw : w ∈ ProbVec κ) (hP : ∀ k, P k ∈ ProbVec ι) : ∑ k, w k • P k ∈ ProbVec ι := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) ((hP k).1 i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, ∑ k, w k * P k i = ∑ k, ∑ i, w k * P k i := Finset.sum_comm
      _ = ∑ k, w k :=
        Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, (hP k).2, mul_one]
      _ = 1 := hw.2

/-- A mixture indexed by any finite type gives a defect in `convexityDefects`. -/
lemma mem_convexityDefects {α : ℝ} {κ : Type*} [Fintype κ] {w : κ → ℝ} {P Q : κ → ι → ℝ}
    (hw : w ∈ ProbVec κ) (hP : ∀ k, P k ∈ ProbVec ι) (hQ : ∀ k, Q k ∈ ProbVec ι) :
    jensenRenyi α (∑ k, w k • P k) (∑ k, w k • Q k) - ∑ k, w k * jensenRenyi α (P k) (Q k) ∈
      convexityDefects α ι := by
  set e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, w ∘ e, P ∘ e, Q ∘ e, ⟨fun k => hw.1 _, ?_⟩, fun k => hP _,
    fun k => hQ _, ?_⟩
  · exact (Equiv.sum_comp e w).trans hw.2
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp e (fun k => w k • P k), Equiv.sum_comp e (fun k => w k • Q k),
      Equiv.sum_comp e (fun k => w k * jensenRenyi α (P k) (Q k))]

/-- Two probability vectors with disjoint supports and equal power sums have value `log 2`. -/
lemma jensenRenyi_of_disjoint {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {p q : ι → ℝ}
    (hp : p ∈ ProbVec ι) (hq : q ∈ ProbVec ι) (hpq : ∀ i, p i = 0 ∨ q i = 0)
    (heq : ∑ i, p i ^ α = ∑ i, q i ^ α) : jensenRenyi α p q = log 2 := by
  have hu := powerSum_pos hp α
  have hc : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  rw [jensenRenyi, renyiEntropy_of_ne_one hα1, renyiEntropy_of_ne_one hα1,
    renyiEntropy_of_ne_one hα1, powerSum_midpoint α hp.1 hq.1, powerSum_add_of_disjoint hα0 hpq,
    ← heq, log_div (by positivity) (by positivity), log_rpow two_pos,
    show ∑ i, p i ^ α + ∑ i, p i ^ α = 2 * ∑ i, p i ^ α by ring, log_mul two_ne_zero hu.ne']
  field_simp
  ring

/-! ### Below order one -/

section BelowOne

variable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
include hα0 hα1

lemma convexityDefect_le_of_lt_one {x : ℝ} (hx : x ∈ convexityDefects α ι) :
    x ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι) := by
  obtain ⟨n, w, P, Q, hw, hP, hQ, rfl⟩ := hx
  have h1 := jensenRenyi_le_of_lt_one hα0 hα1 (sum_smul_mem_probVec hw hP)
    (sum_smul_mem_probVec hw hQ)
  have h2 : 0 ≤ ∑ k, w k * jensenRenyi α (P k) (Q k) :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (hw.1 k) (jensenRenyi_nonneg_of_lt_one hα0 hα1 (hP k) (hQ k))
  linarith

lemma jensenRenyiValue_le_of_lt_one {x : ℝ} (hx : x ∈ jensenRenyiValues α ι) :
    x ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hx
  exact jensenRenyi_le_of_lt_one hα0 hα1 hp hq

/-- The equal-weight average of the `d - 1` pairs `(e_a, e_j)`, `j ≠ a`, has defect
`L_{1-α}(d - 1)`, and its averaged pair `(e_a, U)` has value `log 2 + L_{1-α}(d - 1)`. -/
lemma lower_witnesses_of_lt_one (hd : 2 ≤ Fintype.card ι) :
    logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ∈ convexityDefects α ι ∧
      log 2 + logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ∈ jensenRenyiValues α ι := by
  classical
  obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set S := (Finset.univ : Finset ι).erase a with hSdef
  have hScard : S.card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hSpos : 0 < S.card := by omega
  have hS : S.Nonempty := Finset.card_pos.mp hSpos
  have hScardR : (S.card : ℝ) = Fintype.card ι - 1 := by
    rw [hScard, Nat.cast_sub (by omega), Nat.cast_one]
  have hpu : jensenRenyi α (uniformOn {a}) (uniformOn S) =
      log 2 + logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) := by
    rw [jensenRenyi_point_uniform hα0 hα1.ne (Finset.notMem_erase a _) hS, logCoshGap, hScardR]
  refine ⟨?_, ⟨_, _, uniformOn_mem (Finset.singleton_nonempty a), uniformOn_mem hS, hpu.symm⟩⟩
  let w : S → ℝ := fun _ => (S.card : ℝ)⁻¹
  have hw : w ∈ ProbVec S := by
    have hc : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
  have hmem := mem_convexityDefects (α := α) hw
    (fun _ => uniformOn_mem (Finset.singleton_nonempty a))
    (fun j : S => uniformOn_mem (Finset.singleton_nonempty (j : ι)))
  have hsumP : ∑ j : S, w j • uniformOn {a} = uniformOn {a} := by
    rw [← Finset.sum_smul, hw.2, one_smul]
  have hsumQ : ∑ j : S, w j • uniformOn {(j : ι)} = uniformOn S := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, w, uniformOn, Finset.mem_singleton,
      Finset.card_singleton, Nat.cast_one, inv_one, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_coe_sort S (fun j : ι => if i = j then (S.card : ℝ)⁻¹ else 0),
      Finset.sum_ite_eq]
  have hsumJ : ∑ j : S, w j * jensenRenyi α (uniformOn {a}) (uniformOn {(j : ι)}) = log 2 := by
    have hJ : ∀ j : S, jensenRenyi α (uniformOn {a}) (uniformOn {(j : ι)}) = log 2 :=
      fun j => jensenRenyi_point_point hα0 hα1.ne (Finset.ne_of_mem_erase j.2).symm
    simp only [hJ, ← Finset.sum_mul, hw.2, one_mul]
  rw [hsumP, hsumQ, hpu, hsumJ] at hmem
  convert hmem using 1
  ring

/-- **Theorem 2, below order one, the defect.** -/
theorem maxConvexityDefect_bounds_of_lt_one (hd : 2 ≤ Fintype.card ι) :
    logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ≤ maxConvexityDefect α ι ∧
      maxConvexityDefect α ι ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι) := by
  have h1 := (lower_witnesses_of_lt_one hα0 hα1 hd).1
  exact ⟨le_csSup ⟨_, fun x hx => convexityDefect_le_of_lt_one hα0 hα1 hx⟩ h1,
    csSup_le ⟨_, h1⟩ fun x hx => convexityDefect_le_of_lt_one hα0 hα1 hx⟩

/-- **Theorem 2, below order one, the maximum value.** -/
theorem maxJensenRenyi_bounds_of_lt_one (hd : 2 ≤ Fintype.card ι) :
    log 2 + logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ≤ maxJensenRenyi α ι ∧
      maxJensenRenyi α ι ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι) := by
  have h1 := (lower_witnesses_of_lt_one hα0 hα1 hd).2
  exact ⟨le_csSup ⟨_, fun x hx => jensenRenyiValue_le_of_lt_one hα0 hα1 hx⟩ h1,
    csSup_le ⟨_, h1⟩ fun x hx => jensenRenyiValue_le_of_lt_one hα0 hα1 hx⟩

end BelowOne

/-! ### Above order one -/

/-- The power sum of the half-and-half mixture of a point mass `e_a` and the uniform distribution
on a finset `S ∋ a`. -/
lemma powerSum_half_point_half_uniform [DecidableEq ι] {α : ℝ} (hα : α ≠ 0) {a : ι}
    {S : Finset ι} (ha : a ∈ S) :
    ∑ i, (1 / 2 * uniformOn {a} i + 1 / 2 * uniformOn S i) ^ α =
      (1 / 2 + 1 / 2 * (S.card : ℝ)⁻¹) ^ α + ((S.card : ℝ) - 1) * (1 / 2 * (S.card : ℝ)⁻¹) ^ α := by
  have hpt : ∀ i, (1 / 2 * uniformOn {a} i + 1 / 2 * uniformOn S i) ^ α =
      (if i = a then (1 / 2 + 1 / 2 * (S.card : ℝ)⁻¹) ^ α else 0) +
        (if i ∈ S.erase a then (1 / 2 * (S.card : ℝ)⁻¹) ^ α else 0) := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [uniformOn, ha]
    · by_cases hiS : i ∈ S
      · simp [uniformOn, hia, hiS]
      · simp [uniformOn, hia, hiS, zero_rpow hα]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sum_ite_mem_const]
  rw [Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), Nat.cast_one]

section AboveOne

variable {α : ℝ} (hα1 : 1 < α)
include hα1

lemma convexityDefect_le_of_one_lt {x : ℝ} (hx : x ∈ convexityDefects α ι) :
    x ≤ log (Fintype.card ι) / 2 + α * log 2 / (α - 1) := by
  obtain ⟨n, w, P, Q, hw, hP, hQ, rfl⟩ := hx
  have h1 := jensenRenyi_le_of_one_lt hα1 (sum_smul_mem_probVec hw hP)
    (sum_smul_mem_probVec hw hQ)
  have h2 : -(log (Fintype.card ι) / 2) ≤ ∑ k, w k * jensenRenyi α (P k) (Q k) := by
    calc -(log (Fintype.card ι) / 2) = ∑ k, w k * -(log (Fintype.card ι) / 2) := by
          rw [← Finset.sum_mul, hw.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (neg_half_log_card_le_jensenRenyi hα1 (hP k) (hQ k))
            (hw.1 k)
  linarith

/-- The equal-weight average of `(e_{a₁}, U₂)` and `(U₁, e_{a₂})`, for uniform distributions
`U₁, U₂` on disjoint blocks of `⌊d / 2⌋` symbols containing `a₁, a₂`, has defect
`L_{α-1}(⌊d / 2⌋)`. -/
lemma lower_witness_of_one_lt (hd : 2 ≤ Fintype.card ι) :
    logCoshGap (α - 1) ((Fintype.card ι / 2 : ℕ) : ℝ) ∈ convexityDefects α ι := by
  classical
  have hα0 : 0 < α := by linarith
  set m := Fintype.card ι / 2 with hm
  obtain ⟨S1, -, hS1⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := m)
    (by rw [card_univ]; omega)
  obtain ⟨S2, hS2sub, hS2⟩ := Finset.exists_subset_card_eq (s := univ \ S1) (n := m)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ S1), card_univ, hS1]; omega)
  obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (show 0 < S1.card by omega)
  obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (show 0 < S2.card by omega)
  have hdisj : ∀ i, i ∈ S2 → i ∉ S1 := fun i hi => (Finset.mem_sdiff.mp (hS2sub hi)).2
  have hS1n : S1.Nonempty := ⟨a1, ha1⟩
  have hS2n : S2.Nonempty := ⟨a2, ha2⟩
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : Fin 2 → ι → ℝ := ![uniformOn {a1}, uniformOn S1]
  let Q : Fin 2 → ι → ℝ := ![uniformOn S2, uniformOn {a2}]
  have hw : w ∈ ProbVec (Fin 2) :=
    ⟨fun k => by fin_cases k <;> norm_num [w], by norm_num [w, Fin.sum_univ_two]⟩
  have hP : ∀ k, P k ∈ ProbVec ι := Fin.forall_fin_two.mpr
    ⟨uniformOn_mem (Finset.singleton_nonempty a1), uniformOn_mem hS1n⟩
  have hQ : ∀ k, Q k ∈ ProbVec ι := Fin.forall_fin_two.mpr
    ⟨uniformOn_mem hS2n, uniformOn_mem (Finset.singleton_nonempty a2)⟩
  have hmem := mem_convexityDefects (α := α) hw hP hQ
  have hA : ∑ k, w k • P k = fun i => 1 / 2 * uniformOn {a1} i + 1 / 2 * uniformOn S1 i := by
    funext i
    simp [w, P, Fin.sum_univ_two]
  have hB : ∑ k, w k • Q k = fun i => 1 / 2 * uniformOn {a2} i + 1 / 2 * uniformOn S2 i := by
    funext i
    simp [w, Q, Fin.sum_univ_two]
    ring
  have hAmem := hA ▸ sum_smul_mem_probVec hw hP
  have hBmem := hB ▸ sum_smul_mem_probVec hw hQ
  have hAB : jensenRenyi α (fun i => 1 / 2 * uniformOn {a1} i + 1 / 2 * uniformOn S1 i)
      (fun i => 1 / 2 * uniformOn {a2} i + 1 / 2 * uniformOn S2 i) = log 2 := by
    refine jensenRenyi_of_disjoint hα0.ne' hα1.ne' hAmem hBmem (fun i => ?_) ?_
    · by_cases hi : i ∈ S1
      · right
        have h2 : i ∉ S2 := fun h => hdisj i h hi
        have h3 : i ≠ a2 := fun h => h2 (h ▸ ha2)
        simp [uniformOn, h2, h3]
      · left
        have h3 : i ≠ a1 := fun h => hi (h ▸ ha1)
        simp [uniformOn, hi, h3]
    · rw [powerSum_half_point_half_uniform hα0.ne' ha1,
        powerSum_half_point_half_uniform hα0.ne' ha2, hS1, hS2]
  have hval : ∀ {b : ι} {T : Finset ι}, b ∉ T → T.Nonempty → T.card = m →
      jensenRenyi α (uniformOn {b}) (uniformOn T) = log 2 - logCoshGap (α - 1) m := by
    intro b T hb hT hTc
    rw [jensenRenyi_point_uniform hα0 hα1.ne' hb hT, hTc, show 1 - α = -(α - 1) by ring,
      logCoshGap_neg]
    ring
  have hv1 := hval (fun h => hdisj a1 h ha1) hS2n hS2
  have hv2 := hval (hdisj a2 ha2) hS1n hS1
  rw [jensenRenyi_comm] at hv2
  have hsumJ : ∑ k, w k * jensenRenyi α (P k) (Q k) = log 2 - logCoshGap (α - 1) m := by
    simp only [Fin.sum_univ_two, w, P, Q, Matrix.cons_val_zero, Matrix.cons_val_one, hv1, hv2]
    ring
  rw [hA, hB, hAB, hsumJ] at hmem
  convert hmem using 1
  ring

/-- **Theorem 2, above order one.** -/
theorem maxConvexityDefect_bounds_of_one_lt (hd : 2 ≤ Fintype.card ι) :
    logCoshGap (α - 1) ((Fintype.card ι / 2 : ℕ) : ℝ) ≤ maxConvexityDefect α ι ∧
      maxConvexityDefect α ι ≤ log (Fintype.card ι) / 2 + α * log 2 / (α - 1) := by
  have h1 := lower_witness_of_one_lt hα1 hd
  exact ⟨le_csSup ⟨_, fun x hx => convexityDefect_le_of_one_lt hα1 hx⟩ h1,
    csSup_le ⟨_, h1⟩ fun x hx => convexityDefect_le_of_one_lt hα1 hx⟩

end AboveOne

/-- **Theorem 2, asymptotics.** For every fixed order `α > 0`, `α ≠ 1`, the largest
joint-convexity defect is `½ log d + O_α(1)`, uniformly over all alphabets with `d ≥ 2`. -/
theorem exists_abs_maxConvexityDefect_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ∃ C : ℝ, ∀ (κ : Type*) [Fintype κ], 2 ≤ Fintype.card κ →
      |maxConvexityDefect α κ - log (Fintype.card κ) / 2| ≤ C := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  rcases lt_or_gt_of_ne hα1 with h | h
  · have hb : 0 < 1 - α := by linarith
    refine ⟨log 2 + log 2 / (1 - α), fun κ _ hd => ?_⟩
    obtain ⟨hlo, hhi⟩ := maxConvexityDefect_bounds_of_lt_one (ι := κ) hα0 h hd
    have hdR : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < Fintype.card κ := by linarith
    have hup := (logCoshGap_bounds hb (show (1 : ℝ) ≤ Fintype.card κ by linarith)).2
    have hdown := (logCoshGap_bounds hb (show (1 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 by linarith)).1
    have hlog : log (Fintype.card κ) - log 2 ≤ log ((Fintype.card κ : ℝ) - 1) := by
      rw [← log_div hd0.ne' two_ne_zero]
      exact log_le_log (by positivity) (by linarith)
    have hq : 0 ≤ log 2 / (1 - α) := div_nonneg hl2.le hb.le
    rw [abs_le]
    constructor <;> linarith
  · have hb : 0 < α - 1 := by linarith
    refine ⟨log 3 + α * log 2 / (α - 1) + log 2 / (α - 1), fun κ _ hd => ?_⟩
    obtain ⟨hlo, hhi⟩ := maxConvexityDefect_bounds_of_one_lt (ι := κ) h hd
    have hm1 : 1 ≤ Fintype.card κ / 2 := by omega
    have hm1R : (1 : ℝ) ≤ ((Fintype.card κ / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
    have h3m : (Fintype.card κ : ℝ) ≤ 3 * ((Fintype.card κ / 2 : ℕ) : ℝ) := by
      have : Fintype.card κ ≤ 3 * (Fintype.card κ / 2) := by omega
      exact_mod_cast this
    have hd0 : (0 : ℝ) < Fintype.card κ := by
      have : 0 < Fintype.card κ := by omega
      exact_mod_cast this
    have hdown := (logCoshGap_bounds hb hm1R).1
    have hlog : log (Fintype.card κ) ≤ log 3 + log ((Fintype.card κ / 2 : ℕ) : ℝ) := by
      rw [← log_mul (by norm_num) (by linarith)]
      exact log_le_log hd0 h3m
    have hq1 : 0 ≤ log 2 / (α - 1) := div_nonneg hl2.le hb.le
    have hq2 : 0 ≤ α * log 2 / (α - 1) := div_nonneg (mul_nonneg hα0.le hl2.le) hb.le
    have hl3 : 0 ≤ log 3 := log_nonneg (by norm_num)
    rw [abs_le]
    constructor <;> linarith

end TruthMines.InformationTheory.JensenRenyiConvexity

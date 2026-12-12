import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases

/-!
# Artin's Constant, Power Correction, and Stevenhagen Entanglement Classification

Pure-kernel analysis of the Euler product and correction factors appearing in Artin's
primitive root conjecture (`ArtinPrimitiveRootsConjecture`):
1. Uniform positive lower bound (`7/20 < artinPartialProduct S ≤ 1`) for every finite set `S`
   of primes via elementary telescoping `∑_{k=M+1}^{M+n} 1/(k(k-1)) = 1/M - 1/(M+n)`,
   plus the explicit upper bound `artinPartialProduct S ≤ 19/48 < 2/5` whenever `{2, 3, 5} ⊆ S`.
2. Exact vanishing / positivity dichotomy for `powCorrectionFactor m`: strictly positive when
   `Odd m`, and `0` whenever `m ≠ 0` and `Even m`.
3. Exact sign and positivity classification for Stevenhagen's `entanglementFactor b0 m`:
   strictly positive (`≥ 2/3`) whenever `b0` is squarefree, `Odd b0`, and `3 < b0`
   (including all squarefree `b0 > 1` with `b0 ≡ 1 [MOD 4]`).
-/

namespace TruthMines.ArtinPrimitiveRootsConjecture

/-- Local Euler factor `1 - 1 / (q * (q - 1))` of Artin's constant at a prime `q`. -/
noncomputable def artinLocalFactor (q : ℕ) : ℝ :=
  1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))

/-- Finite partial product of Artin's constant over a finite set `S` of primes. -/
noncomputable def artinPartialProduct (S : Finset ℕ) : ℝ :=
  ∏ q ∈ S, artinLocalFactor q

/-- Power correction factor `∏_{p ∣ m} p(p - 2) / (p^2 - p - 1)` for `a = b ^ m`. -/
noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) ^ 2 - (p : ℝ) - 1)

/-- Stevenhagen's entanglement correction factor for squarefree `b0` and exponent `m`. -/
noncomputable def entanglementFactor (b0 m : ℕ) : ℝ :=
  1 - (∏ p ∈ (b0.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
    (∏ p ∈ b0.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))

lemma artinLocalFactor_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    0 < artinLocalFactor q ∧ artinLocalFactor q ≤ 1 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (2 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  have hinv_pos : 0 < 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by positivity
  have hinv_le : 1 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  simp only [artinLocalFactor]
  constructor <;> linarith

lemma artinPartialProduct_pos_and_le_one (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q) :
    0 < artinPartialProduct S ∧ artinPartialProduct S ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [artinPartialProduct]
  | insert a s ha ih =>
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a s)
    have hs2 : ∀ q ∈ s, 2 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hfa := artinLocalFactor_pos_of_two_le ha2
    have hih := ih hs2
    simp only [artinPartialProduct, Finset.prod_insert ha]
    constructor
    · exact mul_pos hfa.1 hih.1
    · calc
        artinLocalFactor a * ∏ x ∈ s, artinLocalFactor x
            ≤ 1 * ∏ x ∈ s, artinLocalFactor x :=
          mul_le_mul_of_nonneg_right hfa.2 (le_of_lt hih.1)
        _ = ∏ x ∈ s, artinLocalFactor x := one_mul _
        _ ≤ 1 := hih.2

lemma artinPartialProduct_antitone {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ q ∈ T, 2 ≤ q) :
    artinPartialProduct T ≤ artinPartialProduct S := by
  classical
  have hsplit : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hST).symm
  have hdisj : Disjoint S (T \ S) := disjoint_sdiff_self_right
  have hdiff_le : artinPartialProduct (T \ S) ≤ 1 :=
    (artinPartialProduct_pos_and_le_one (T \ S) fun q hq => hT q (Finset.mem_sdiff.mp hq).1).2
  have hS_pos : 0 ≤ artinPartialProduct S :=
    le_of_lt (artinPartialProduct_pos_and_le_one S fun q hq => hT q (hST hq)).1
  calc
    artinPartialProduct T = artinPartialProduct (S ∪ (T \ S)) := by rw [← hsplit]
    _ = artinPartialProduct S * artinPartialProduct (T \ S) := by
      simp only [artinPartialProduct, Finset.prod_union hdisj]
    _ ≤ artinPartialProduct S * 1 := mul_le_mul_of_nonneg_left hdiff_le hS_pos
    _ = artinPartialProduct S := mul_one _

lemma one_sub_sum_le_prod_one_sub {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 - f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hs_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hfs i hi).1
    have h1a : 0 ≤ 1 - f a := by linarith [hfa.2]
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih h1a
    have hexpand : 1 - (f a + ∑ i ∈ s, f i) ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by
      nlinarith [hfa.1, hs_nonneg]
    linarith

lemma sum_Ico_inv_mul_pred {M k : ℕ} (hM : 1 ≤ M) :
    ∑ q ∈ Finset.Ico (M + 1) (M + 1 + k), (1 / ((q : ℝ) * ((q : ℝ) - 1))) =
      1 / (M : ℝ) - 1 / ((M + k : ℕ) : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hle : M + 1 ≤ M + 1 + k := by omega
    rw [show M + 1 + (k + 1) = (M + 1 + k) + 1 by omega, Finset.sum_Ico_succ_top hle, ih]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hMk_pos : (0 : ℝ) < (M : ℝ) + (k : ℝ) := by positivity
    have hMks_pos : (0 : ℝ) < (M : ℝ) + (k : ℝ) + 1 := by positivity
    have h1 : ((M + 1 + k : ℕ) : ℝ) = (M : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have h2 : ((M + k : ℕ) : ℝ) = (M : ℝ) + (k : ℝ) := by push_cast; ring
    have h3 : ((M + (k + 1) : ℕ) : ℝ) = (M : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have hsub : ((M : ℝ) + (k : ℝ) + 1) - 1 = (M : ℝ) + (k : ℝ) := by ring
    rw [h1, h2, h3, hsub]
    field_simp
    ring

lemma sum_inv_mul_pred_le_of_gt {S : Finset ℕ} {M : ℕ} (hM : 1 ≤ M)
    (hS : ∀ q ∈ S, M < q) :
    ∑ q ∈ S, (1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / (M : ℝ) := by
  let k : ℕ := S.sup id + 1
  have hsub : S ⊆ Finset.Ico (M + 1) (M + 1 + k) := by
    intro q hq
    rw [Finset.mem_Ico]
    have hq_le : q ≤ S.sup id := Finset.le_sup (f := id) hq
    exact ⟨hS q hq, by omega⟩
  have hnonneg : ∀ q ∈ Finset.Ico (M + 1) (M + 1 + k),
      (0 : ℝ) ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq2 : (2 : ℝ) ≤ q := by
      have : 2 ≤ q := by omega
      exact_mod_cast this
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  have hle_ico := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hnonneg q hq
  rw [sum_Ico_inv_mul_pred hM] at hle_ico
  have hMk_pos : (0 : ℝ) < (M + k : ℕ) := by
    have : 0 < M + k := by omega
    exact_mod_cast this
  linarith [one_div_pos.mpr hMk_pos]

/-- Uniform lower bound for every finite partial product of Artin's constant:
for every finite set `S` of primes, `7 / 20 < artinPartialProduct S ≤ 1`. -/
theorem artinPartialProduct_uniform_lower_bound (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) :
    (7 : ℝ) / 20 < artinPartialProduct S ∧ artinPartialProduct S ≤ 1 := by
  classical
  have hS2 : ∀ q ∈ S, 2 ≤ q := fun q hq => (hS q hq).two_le
  refine ⟨?_, (artinPartialProduct_pos_and_le_one S hS2).2⟩
  let S_low := S.filter (· ≤ 13)
  let S_high := S.filter (13 < ·)
  have hsplit : S = S_low ∪ S_high := by
    ext q
    simp only [S_low, S_high, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      rcases le_or_gt q 13 with hle | hgt
      · exact Or.inl ⟨hq, hle⟩
      · exact Or.inr ⟨hq, hgt⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint S_low S_high := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S_low, S_high, Finset.mem_filter] at h1 h2
    omega
  have hprod_split : artinPartialProduct S =
      artinPartialProduct S_low * artinPartialProduct S_high := by
    conv_lhs => rw [hsplit]
    simp only [artinPartialProduct, Finset.prod_union hdisj]
  let P_thirteen : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hlow_sub : S_low ⊆ P_thirteen := by
    intro q hq
    simp only [S_low, Finset.mem_filter] at hq
    have hqp : q.Prime := hS q hq.1
    have hq13 : q ≤ 13 := hq.2
    interval_cases q <;> first | exact absurd hqp (by decide) | simp [P_thirteen]
  have hP2 : ∀ q ∈ P_thirteen, 2 ≤ q := by
    intro q hq
    simp only [P_thirteen, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hlow_ge : artinPartialProduct P_thirteen ≤ artinPartialProduct S_low :=
    artinPartialProduct_antitone hlow_sub hP2
  have hhigh_ge : 1 - 1 / (13 : ℝ) ≤ artinPartialProduct S_high := by
    have hf : ∀ q ∈ S_high,
        0 ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) ∧ 1 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 := by
      intro q hq
      have hq2 : 2 ≤ q := hS2 q (Finset.mem_filter.mp hq).1
      have hfa := artinLocalFactor_pos_of_two_le hq2
      simp only [artinLocalFactor] at hfa
      constructor <;> linarith
    have h1 := one_sub_sum_le_prod_one_sub S_high (fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))) hf
    have h2 := sum_inv_mul_pred_le_of_gt (S := S_high) (M := 13) (by omega)
      (fun q hq => (Finset.mem_filter.mp hq).2)
    simp only [artinPartialProduct, artinLocalFactor]
    linarith
  have hP_val : (7 : ℝ) / 20 < artinPartialProduct P_thirteen * (1 - 1 / (13 : ℝ)) := by
    simp only [P_thirteen, artinPartialProduct, artinLocalFactor]
    norm_num
  have hhigh_pos : 0 < (1 : ℝ) - 1 / (13 : ℝ) := by norm_num
  have hmul_le : artinPartialProduct P_thirteen * (1 - 1 / (13 : ℝ)) ≤
      artinPartialProduct S_low * artinPartialProduct S_high :=
    mul_le_mul hlow_ge hhigh_ge (le_of_lt hhigh_pos)
      (le_of_lt (artinPartialProduct_pos_and_le_one S_low (fun q hq => hS2 q (Finset.mem_filter.mp hq).1)).1)
  linarith

/-- Explicit upper bound `artinPartialProduct S ≤ 19 / 48 < 2 / 5` whenever `{2, 3, 5} ⊆ S`. -/
theorem artinPartialProduct_le_nineteen_div_forty_eight {S : Finset ℕ}
    (hS : ∀ q ∈ S, 2 ≤ q) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h5 : 5 ∈ S) :
    artinPartialProduct S ≤ 19 / 48 := by
  have hsub : ({2, 3, 5} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hanti := artinPartialProduct_antitone hsub hS
  have hval : artinPartialProduct {2, 3, 5} = 19 / 48 := by
    simp only [artinPartialProduct, artinLocalFactor]
    norm_num
  linarith

/-- `powCorrectionFactor m` is strictly positive whenever `m` is odd. -/
theorem powCorrectionFactor_pos_of_odd {m : ℕ} (hm : Odd m) :
    0 < powCorrectionFactor m := by
  classical
  refine Finset.prod_pos fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hp_dvd) hm
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hnum : 0 < (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
  have hden : 0 < (p : ℝ) ^ 2 - (p : ℝ) - 1 := by nlinarith
  exact div_pos hnum hden

/-- `powCorrectionFactor m = 0` whenever `m ≠ 0` is even. -/
theorem powCorrectionFactor_eq_zero_of_even {m : ℕ} (hm0 : m ≠ 0) (hm : Even m) :
    powCorrectionFactor m = 0 := by
  have h2_mem : 2 ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, even_iff_two_dvd.mp hm, hm0⟩
  simp only [powCorrectionFactor]
  refine Finset.prod_eq_zero h2_mem ?_
  norm_num

lemma entanglement_prime_bound_gcd {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    |1 / (2 - (p : ℝ))| ≤ (if 5 ≤ p then (1 : ℝ) / 3 else 1) ∧
      1 / (2 - (p : ℝ)) < 0 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hneg : 2 - (p : ℝ) < 0 := by linarith
  have hdiv_neg : 1 / (2 - (p : ℝ)) < 0 := div_neg_of_pos_of_neg one_pos hneg
  refine ⟨?_, hdiv_neg⟩
  rw [abs_of_neg hdiv_neg, ← div_neg, neg_sub]
  split_ifs with h5
  · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [div_le_one (by linarith)]
    linarith

lemma entanglement_prime_bound_sdiff {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)| ≤ (1 : ℝ) / 5 ∧
      1 / (1 + (p : ℝ) - (p : ℝ) ^ 2) < 0 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hneg : 1 + (p : ℝ) - (p : ℝ) ^ 2 ≤ -5 := by nlinarith
  have hdiv_neg : 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2) < 0 :=
    div_neg_of_pos_of_neg one_pos (by linarith)
  refine ⟨?_, hdiv_neg⟩
  rw [abs_of_neg hdiv_neg, ← div_neg,
    show -(1 + (p : ℝ) - (p : ℝ) ^ 2) = (p : ℝ) ^ 2 - (p : ℝ) - 1 by ring]
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma prod_abs_le_one_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) :
    ∏ i ∈ s, |f i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_le : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hs_le : ∏ i ∈ s, |f i| ≤ 1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs_nn : 0 ≤ ∏ i ∈ s, |f i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    calc
      |f a| * ∏ i ∈ s, |f i| ≤ 1 * ∏ i ∈ s, |f i| := mul_le_mul_of_nonneg_right ha_le hs_nn
      _ = ∏ i ∈ s, |f i| := one_mul _
      _ ≤ 1 := hs_le

/-- Exact positivity and lower bound `2/3 ≤ entanglementFactor b0 m` for every odd squarefree
`b0 > 3` (which includes all squarefree `b0 > 1` with `b0 ≡ 1 [MOD 4]`). -/
theorem entanglementFactor_ge_two_thirds_of_odd_squarefree {b0 m : ℕ}
    (hb0_sf : Squarefree b0) (hb0_odd : Odd b0) (hb0_gt3 : 3 < b0) :
    (2 : ℝ) / 3 ≤ entanglementFactor b0 m := by
  classical
  have hb0_pos : 0 < b0 := by omega
  have hb0_odd_fn : ∀ p ∈ b0.primeFactors, p ≠ 2 := by
    intro p hp h2
    subst h2
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)) hb0_odd
  have hexists_ge5 : ∃ p ∈ b0.primeFactors, 5 ≤ p := by
    by_contra hno
    push Not at hno
    have hsub : b0.primeFactors ⊆ {3} := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 := hb0_odd_fn p hp
      have hp_lt5 := hno p hp
      have hp_ge2 := hp_prime.two_le
      have hp_ne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_prime (by decide)
      have hp3 : p = 3 := by omega
      simp [hp3]
    have hprod_eq : ∏ p ∈ b0.primeFactors, p = b0 := Nat.prod_primeFactors_of_squarefree hb0_sf
    have hle3 : b0 ≤ 3 := by
      rw [← hprod_eq]
      by_cases h3 : 3 ∈ b0.primeFactors
      · have heq : b0.primeFactors = {3} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h3)
        rw [heq, Finset.prod_singleton]
      · have heq : b0.primeFactors = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          exact h3 (by have := hsub hp; simp only [Finset.mem_singleton] at this; rwa [← this])
        rw [heq, Finset.prod_empty]
        omega
    omega
  rcases hexists_ge5 with ⟨p0, hp0_mem, hp0_ge5⟩
  have hgcd_sub : (b0.gcd m).primeFactors ⊆ b0.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 (Nat.gcd_dvd_left b0 m), Nat.ne_zero_of_lt hb0_pos⟩
  have hle_gcd : ∀ p ∈ (b0.gcd m).primeFactors, |1 / (2 - (p : ℝ))| ≤ 1 := by
    intro p hp
    have hp_mem := hgcd_sub hp
    have hbd := (entanglement_prime_bound_gcd (Nat.prime_of_mem_primeFactors hp_mem) (hb0_odd_fn p hp_mem)).1
    split_ifs at hbd <;> linarith
  have hle_sdiff : ∀ p ∈ b0.primeFactors \ m.primeFactors,
      |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)| ≤ 1 := by
    intro p hp
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hbd := (entanglement_prime_bound_sdiff (Nat.prime_of_mem_primeFactors hp_mem) (hb0_odd_fn p hp_mem)).1
    linarith
  have hprod_abs :
      |(∏ p ∈ (b0.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
        (∏ p ∈ b0.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))| ≤ 1 / 3 := by
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    by_cases hp0_in_m : p0 ∈ m.primeFactors
    · have hp0_gcd : p0 ∈ (b0.gcd m).primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.prime_of_mem_primeFactors hp0_mem,
          Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp0_mem) (Nat.dvd_of_mem_primeFactors hp0_in_m),
          Nat.gcd_ne_zero_left (Nat.ne_zero_of_lt hb0_pos)⟩
      have hp0_bd : |1 / (2 - (p0 : ℝ))| ≤ 1 / 3 := by
        have hbd := (entanglement_prime_bound_gcd (Nat.prime_of_mem_primeFactors hp0_mem) (hb0_odd_fn p0 hp0_mem)).1
        simpa [hp0_ge5] using hbd
      have hprod1_le : ∏ p ∈ (b0.gcd m).primeFactors, |1 / (2 - (p : ℝ))| ≤ 1 / 3 := by
        rw [← Finset.mul_prod_erase _ _ hp0_gcd]
        have hrest_le : ∏ p ∈ (b0.gcd m).primeFactors.erase p0, |1 / (2 - (p : ℝ))| ≤ 1 :=
          prod_abs_le_one_of_le_one _ _ fun p hp => hle_gcd p (Finset.mem_of_mem_erase hp)
        calc
          |1 / (2 - (p0 : ℝ))| * ∏ p ∈ (b0.gcd m).primeFactors.erase p0, |1 / (2 - (p : ℝ))|
              ≤ (1 / 3) * 1 := mul_le_mul hp0_bd hrest_le (Finset.prod_nonneg fun p _ => abs_nonneg _) (by norm_num)
          _ = 1 / 3 := mul_one _
      have hprod2_le : ∏ p ∈ b0.primeFactors \ m.primeFactors, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)| ≤ 1 :=
        prod_abs_le_one_of_le_one _ _ hle_sdiff
      calc
        (∏ p ∈ (b0.gcd m).primeFactors, |1 / (2 - (p : ℝ))|) *
            (∏ p ∈ b0.primeFactors \ m.primeFactors, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)|)
            ≤ (1 / 3) * 1 := mul_le_mul hprod1_le hprod2_le (Finset.prod_nonneg fun p _ => abs_nonneg _) (by norm_num)
        _ = 1 / 3 := mul_one _
    · have hp0_sdiff : p0 ∈ b0.primeFactors \ m.primeFactors := Finset.mem_sdiff.mpr ⟨hp0_mem, hp0_in_m⟩
      have hp0_bd : |1 / (1 + (p0 : ℝ) - (p0 : ℝ) ^ 2)| ≤ 1 / 5 :=
        (entanglement_prime_bound_sdiff (Nat.prime_of_mem_primeFactors hp0_mem) (hb0_odd_fn p0 hp0_mem)).1
      have hprod1_le : ∏ p ∈ (b0.gcd m).primeFactors, |1 / (2 - (p : ℝ))| ≤ 1 :=
        prod_abs_le_one_of_le_one _ _ hle_gcd
      have hprod2_le : ∏ p ∈ b0.primeFactors \ m.primeFactors, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)| ≤ 1 / 5 := by
        rw [← Finset.mul_prod_erase _ _ hp0_sdiff]
        have hrest_le : ∏ p ∈ (b0.primeFactors \ m.primeFactors).erase p0, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)| ≤ 1 :=
          prod_abs_le_one_of_le_one _ _ fun p hp => hle_sdiff p (Finset.mem_of_mem_erase hp)
        calc
          |1 / (1 + (p0 : ℝ) - (p0 : ℝ) ^ 2)| *
              ∏ p ∈ (b0.primeFactors \ m.primeFactors).erase p0, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)|
              ≤ (1 / 5) * 1 := mul_le_mul hp0_bd hrest_le (Finset.prod_nonneg fun p _ => abs_nonneg _) (by norm_num)
          _ = 1 / 5 := mul_one _
      calc
        (∏ p ∈ (b0.gcd m).primeFactors, |1 / (2 - (p : ℝ))|) *
            (∏ p ∈ b0.primeFactors \ m.primeFactors, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)|)
            ≤ 1 * (1 / 5) := mul_le_mul hprod1_le hprod2_le (Finset.prod_nonneg fun p _ => abs_nonneg _) (by norm_num)
        _ ≤ 1 / 3 := by norm_num
  have hle_abs := le_abs_self
    ((∏ p ∈ (b0.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
      (∏ p ∈ b0.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)))
  simp only [entanglementFactor]
  change (2 : ℝ) / 3 ≤ 1 - (∏ p ∈ (b0.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
    (∏ p ∈ b0.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))
  linarith

end TruthMines.ArtinPrimitiveRootsConjecture

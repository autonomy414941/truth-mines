module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.TwinPrimeParityBarrier.ExplicitRosserIwaniecWeightsAndDiscreteBuchstabBridge

/-!
# Iwaniec Well-Factorable Geometric-Slab Sieve Weights, Unconditional Selberg Switched-Triprime Main-Term Discharge at `twinPrimeConstantC2`, and Quotient-Normalized Shifted-Prime Variance

This module advances the twin-prime parity-barrier campaign by discharging the switched triprime
sieve main-term bound (`E_switch_main` / `hoW_switch_main`) **100% unconditionally** at the explicit
Hardy–Littlewood twin-prime constant `twinPrimeConstantC2 = ∏_{p ≥ 3} (1 - 1 / (p - 1)^2)`,
replacing plain recursive Rosser weights with Iwaniec's well-factorable geometric-slab linear-sieve
weights matching Pascadi (`arXiv:2505.00653`, Section 5) and Lichtman (`arXiv:2109.02851`,
Equations (5.10)–(5.12)), and verifying the local quotient singular-series normalization on
`bilinearR12PrimeFiber`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open Filter Topology
open scoped BigOperators Classical

private lemma ite_true' {α : Sort*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

private lemma ite_false' {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun h' => absurd h' h

/-! ### Part 1: Explicit Hardy–Littlewood Twin-Prime Constant `twinPrimeConstantC2`, Finite Selberg
Dirichlet Kernel `(1 * w)(n) = 1_{2∤n, μ²(n)=1} n / oddPhiTwo n`, and Unconditional Asymptotic
`G(R) / log R → 1 / (2 * twinPrimeConstantC2)` -/

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have hale : f a ≤ g a := hle a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have htle : ∀ i ∈ t, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale (ih ht0 htle) (Finset.prod_nonneg ht0) (ha0.trans hale)

private lemma finset_prod_le_prod_of_subset_real {ι : Type*} {s t : Finset ι} (hsub : s ⊆ t)
    {f : ι → ℝ} (h0 : ∀ i ∈ t, 0 ≤ f i) (hle1 : ∀ i ∈ t, i ∉ s → f i ≤ 1) :
    (∏ i ∈ t, f i) ≤ ∏ i ∈ s, f i := by
  rw [← Finset.prod_sdiff hsub]
  have hsd_le1 : (∏ i ∈ t \ s, f i) ≤ 1 := by
    calc (∏ i ∈ t \ s, f i)
        ≤ ∏ _i ∈ t \ s, (1 : ℝ) :=
          finset_prod_le_prod_real (t \ s)
            (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
            (fun i hi => hle1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
      _ = 1 := Finset.prod_const_one
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (hsub hi)
  calc (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i)
      ≤ 1 * (∏ i ∈ s, f i) := mul_le_mul_of_nonneg_right hsd_le1 hs_nn
    _ = ∏ i ∈ s, f i := one_mul _

/-- Partial Euler product `∏_{3 ≤ p < P, p prime} (1 - 1 / (p - 1)^2)` of the Hardy–Littlewood
twin-prime constant `C₂ ≈ 0.6601618`. -/
noncomputable def partialTwinPrimeConstantC2 (P : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))

theorem partialTwinPrimeConstantC2_antitone : Antitone partialTwinPrimeConstantC2 := by
  intro P₁ P₂ hle
  unfold partialTwinPrimeConstantC2
  have hsub : (Finset.Ico 3 P₁).filter Nat.Prime ⊆ (Finset.Ico 3 P₂).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hle)
  have hfac_nn : ∀ p ∈ (Finset.Ico 3 P₂).filter Nat.Prime,
      0 ≤ 1 - 1 / (((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hpm1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hfac_le1 : ∀ p ∈ (Finset.Ico 3 P₂).filter Nat.Prime,
      p ∉ (Finset.Ico 3 P₁).filter Nat.Prime →
      1 - 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 := by
    intro p _ _
    have hnn : 0 ≤ 1 / (((p : ℝ) - 1) ^ 2) := by positivity
    linarith
  exact finset_prod_le_prod_of_subset_real hsub hfac_nn hfac_le1

private lemma prod_Icc_four_one_sub_inv_sq_eq (K : ℕ) :
    (∏ m ∈ Finset.Icc 4 (4 + K), (1 - 1 / ((m : ℝ) ^ 2))) =
      (3 / 4 : ℝ) * (((4 + K + 1 : ℕ) : ℝ) / ((4 + K : ℕ) : ℝ)) := by
  induction K with
  | zero =>
    norm_num
  | succ k ih =>
    have hsplit : Finset.Icc 4 (4 + (k + 1)) = insert (4 + k + 1) (Finset.Icc 4 (4 + k)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert (by simp), ih]
    set L : ℝ := ((4 + k : ℕ) : ℝ)
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hL1_pos : 0 < L + 1 := by linarith
    have hc1 : ((4 + k + 1 : ℕ) : ℝ) = L + 1 := by dsimp [L]; push_cast; ring
    have hc2 : ((4 + (k + 1) + 1 : ℕ) : ℝ) = L + 2 := by dsimp [L]; push_cast; ring
    have hc3 : ((4 + (k + 1) : ℕ) : ℝ) = L + 1 := by dsimp [L]; push_cast; ring
    rw [hc1, hc2, hc3]
    field_simp [hL_pos.ne', hL1_pos.ne']
    ring

/-- Unconditional uniform lower bound `9 / 16 ≤ partialTwinPrimeConstantC2 P` for all `P : ℕ`
(splitting off `p = 3` and telescoping `∏_{4 ≤ m ≤ P} (1 - 1/m^2) = (3/4)(P + 1)/P ≥ 3/4`). -/
theorem nine_div_sixteen_le_partialTwinPrimeConstantC2 (P : ℕ) :
    (9 / 16 : ℝ) ≤ partialTwinPrimeConstantC2 P := by
  by_cases hP4 : P ≤ 4
  · interval_cases P
    · unfold partialTwinPrimeConstantC2; simp; norm_num
    · unfold partialTwinPrimeConstantC2; simp; norm_num
    · unfold partialTwinPrimeConstantC2; simp; norm_num
    · unfold partialTwinPrimeConstantC2; simp; norm_num
    · have hset : (Finset.Ico 3 4).filter Nat.Prime = {3} := by decide
      unfold partialTwinPrimeConstantC2
      rw [hset, Finset.prod_singleton]
      norm_num
  · have hP4' : 4 < P := not_le.mp hP4
    have hsplit :
        (Finset.Ico 3 P).filter Nat.Prime =
          insert 3 ((Finset.Ico 5 P).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h3, hP⟩, hp⟩
        rcases eq_or_lt_of_le h3 with rfl | hgt
        · left; rfl
        · by_cases h4 : p = 4
          · subst h4; exact absurd hp (by decide)
          · right; exact ⟨⟨by omega, hP⟩, hp⟩
      · rintro (rfl | ⟨⟨h5, hP⟩, hp⟩)
        · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_three⟩
        · exact ⟨⟨by omega, hP⟩, hp⟩
    unfold partialTwinPrimeConstantC2
    rw [hsplit, Finset.prod_insert (by simp)]
    have hp3_val : (1 - 1 / (((3 : ℕ) : ℝ) - 1) ^ 2) = (3 / 4 : ℝ) := by norm_num
    rw [hp3_val]
    -- Map `p ∈ (Ico 5 P).filter Prime` to `m = p - 1 ∈ Icc 4 (4 + (P - 4))`:
    let img := ((Finset.Ico 5 P).filter Nat.Prime).image (fun p => p - 1)
    have himg_eq :
        (∏ p ∈ (Finset.Ico 5 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) =
          ∏ m ∈ img, (1 - 1 / ((m : ℝ) ^ 2)) := by
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hp5 : 5 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have h1 : 5 ≤ p₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₁).1).1
        have h2 : 5 ≤ p₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₂).1).1
        omega
    rw [himg_eq]
    have hsub : img ⊆ Finset.Icc 4 (4 + (P - 4)) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1 with ⟨hp5, hpP⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hprod_ge :
        (∏ m ∈ Finset.Icc 4 (4 + (P - 4)), (1 - 1 / ((m : ℝ) ^ 2))) ≤
          ∏ m ∈ img, (1 - 1 / ((m : ℝ) ^ 2)) := by
      refine finset_prod_le_prod_of_subset_real hsub (fun m hm => ?_) (fun m _ _ => ?_)
      · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hdiv : 1 / ((m : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      · have hnn : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
        linarith
    have htele := prod_Icc_four_one_sub_inv_sq_eq (P - 4)
    have hratio_ge1 : (1 : ℝ) ≤ (((4 + (P - 4) + 1 : ℕ) : ℝ) / ((4 + (P - 4) : ℕ) : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast (Nat.le_succ (4 + (P - 4)))
    have h34_le : (3 / 4 : ℝ) ≤ ∏ m ∈ img, (1 - 1 / ((m : ℝ) ^ 2)) := by
      calc (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) * (((4 + (P - 4) + 1 : ℕ) : ℝ) / ((4 + (P - 4) : ℕ) : ℝ)) :=
            le_mul_of_one_le_right (by norm_num) hratio_ge1
        _ = ∏ m ∈ Finset.Icc 4 (4 + (P - 4)), (1 - 1 / ((m : ℝ) ^ 2)) := htele.symm
        _ ≤ ∏ m ∈ img, (1 - 1 / ((m : ℝ) ^ 2)) := hprod_ge
    nlinarith only [h34_le]

theorem partialTwinPrimeConstantC2_le_three_div_four {P : ℕ} (hP : 4 ≤ P) :
    partialTwinPrimeConstantC2 P ≤ 3 / 4 := by
  calc partialTwinPrimeConstantC2 P
      ≤ partialTwinPrimeConstantC2 4 := partialTwinPrimeConstantC2_antitone hP
    _ = 3 / 4 := by
        have hset : (Finset.Ico 3 4).filter Nat.Prime = {3} := by decide
        unfold partialTwinPrimeConstantC2
        rw [hset, Finset.prod_singleton]
        norm_num

/-- **Explicit Hardy–Littlewood Twin-Prime Constant `C₂ = ∏_{p ≥ 3} (1 - 1 / (p - 1)^2)`**
(`≈ 0.6601618`), defined as the infimum of its antitone partial Euler products. -/
noncomputable def twinPrimeConstantC2 : ℝ :=
  ⨅ P : ℕ, partialTwinPrimeConstantC2 P

theorem bddBelow_range_partialTwinPrimeConstantC2 :
    BddBelow (Set.range partialTwinPrimeConstantC2) :=
  ⟨9 / 16, by rintro _ ⟨P, rfl⟩; exact nine_div_sixteen_le_partialTwinPrimeConstantC2 P⟩

theorem nine_div_sixteen_le_twinPrimeConstantC2 :
    (9 / 16 : ℝ) ≤ twinPrimeConstantC2 :=
  le_ciInf nine_div_sixteen_le_partialTwinPrimeConstantC2

theorem twinPrimeConstantC2_le_three_div_four :
    twinPrimeConstantC2 ≤ 3 / 4 := by
  calc twinPrimeConstantC2
      ≤ partialTwinPrimeConstantC2 4 :=
        ciInf_le bddBelow_range_partialTwinPrimeConstantC2 4
    _ ≤ 3 / 4 := partialTwinPrimeConstantC2_le_three_div_four le_rfl

theorem twinPrimeConstantC2_pos : 0 < twinPrimeConstantC2 :=
  lt_of_lt_of_le (by norm_num) nine_div_sixteen_le_twinPrimeConstantC2

theorem tendsto_partialTwinPrimeConstantC2 :
    Tendsto partialTwinPrimeConstantC2 atTop (nhds twinPrimeConstantC2) :=
  tendsto_atTop_ciInf partialTwinPrimeConstantC2_antitone
    bddBelow_range_partialTwinPrimeConstantC2

/-- **Exact Euler–Mertens Totient-Product Identity**:
For every prime cutoff `P ≥ 3`, the linear-sieve totient product
`∏_{3 ≤ p < P, p prime} (1 - 1 / φ(p))` factors identically into `2 * partialTwinPrimeConstantC2 P`
times Mertens' prime product `∏_{2 ≤ p < P, p prime} (1 - 1 / p)`. -/
theorem prod_oddPrimes_one_sub_inv_totient_eq {P : ℕ} (hP : 3 ≤ P) :
    (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, (1 - 1 / (Nat.totient p : ℝ))) =
      2 * partialTwinPrimeConstantC2 P *
        (∏ p ∈ (Finset.Ico 2 P).filter Nat.Prime, (1 - 1 / (p : ℝ))) := by
  have hsplit2 :
      (Finset.Ico 2 P).filter Nat.Prime =
        insert 2 ((Finset.Ico 3 P).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h2, hlt⟩, hp⟩
      rcases eq_or_lt_of_le h2 with rfl | hgt
      · left; rfl
      · right; exact ⟨⟨hgt, hlt⟩, hp⟩
    · rintro (rfl | ⟨⟨h3, hlt⟩, hp⟩)
      · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hlt⟩, hp⟩
  rw [hsplit2, Finset.prod_insert (by simp)]
  have hp2 : (1 - 1 / ((2 : ℕ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hp2]
  unfold partialTwinPrimeConstantC2
  have hmul_cancel :
      2 * (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        ((1 / 2 : ℝ) * ∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, (1 - 1 / (p : ℝ))) := by ring
  rw [hmul_cancel, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hIco, hprime⟩
  have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hIco).1
  have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hprime, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [htot]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  field_simp [hp_pos.ne', hpm1_pos.ne']
  ring

/-- Prime-power local factor `w(p^e)` (`w(1) = 1`, `w(p) = 2/(p-2)`, `w(p^2) = -p/(p-2)`, `w(p^e)=0`
for `e ≥ 3`) of the finite Selberg Dirichlet kernel. -/
noncomputable def twinPrimeSelbergPrimePower (p e : ℕ) : ℝ :=
  if e = 0 then 1
  else if e = 1 then 2 / ((p : ℝ) - 2)
  else if e = 2 then -(p : ℝ) / ((p : ℝ) - 2)
  else 0

/-- **Finite Selberg Dirichlet Kernel `w(d)`** on odd cubefree integers, satisfying
`(1 * w)(n) = 1_{Squarefree n} * n / oddPhiTwo n` for every odd `n ≥ 1`. -/
noncomputable def twinPrimeSelbergKernel (d : ℕ) : ℝ :=
  if d = 0 ∨ d % 2 = 0 then 0
  else ∏ p ∈ d.primeFactors, twinPrimeSelbergPrimePower p (d.factorization p)

theorem twinPrimeSelbergKernel_one : twinPrimeSelbergKernel 1 = 1 := by
  unfold twinPrimeSelbergKernel
  simp

theorem twinPrimeSelbergKernel_even {d : ℕ} (heven : d % 2 = 0) :
    twinPrimeSelbergKernel d = 0 := by
  unfold twinPrimeSelbergKernel
  simp [heven]

theorem twinPrimeSelbergKernel_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    twinPrimeSelbergKernel (a * b) = twinPrimeSelbergKernel a * twinPrimeSelbergKernel b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [twinPrimeSelbergKernel]
  by_cases hb0 : b = 0
  · subst hb0; simp [twinPrimeSelbergKernel]
  by_cases ha_ev : a % 2 = 0
  · have hab_ev : (a * b) % 2 = 0 := by rw [Nat.mul_mod, ha_ev]; simp
    rw [twinPrimeSelbergKernel_even hab_ev, twinPrimeSelbergKernel_even ha_ev, zero_mul]
  by_cases hb_ev : b % 2 = 0
  · have hab_ev : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hb_ev]; simp
    rw [twinPrimeSelbergKernel_even hab_ev, twinPrimeSelbergKernel_even hb_ev, mul_zero]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hab_odd : (a * b) % 2 ≠ 0 := by
    have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    rw [Nat.mul_mod, ha1, hb1]; norm_num
  unfold twinPrimeSelbergKernel
  rw [ite_false' (by tauto), ite_false' (by tauto), ite_false' (by tauto)]
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpb : p ∉ b.primeFactors :=
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hfb0 : b.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
        hpb (Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hb0⟩)
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfb0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpa : p ∉ a.primeFactors :=
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hfa0 : a.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
        hpa (Nat.mem_primeFactors.mpr ⟨hpp, hdvd, ha0⟩)
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfa0, zero_add]

theorem twinPrimeSelbergKernel_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    twinPrimeSelbergKernel (p ^ k) = twinPrimeSelbergPrimePower p k := by
  cases k with
  | zero =>
    rw [pow_zero, twinPrimeSelbergKernel_one]
    simp [twinPrimeSelbergPrimePower]
  | succ m =>
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hpk_odd : (p ^ (m + 1)) % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd]; simp
    have hpk_ne0 : p ^ (m + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpf_pow : (p ^ (m + 1)).primeFactors = {p} := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqdvd, _⟩
        exact (hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqdvd) |>.symm
      · intro hqp
        rw [hqp]
        exact ⟨hp, dvd_pow_self p (Nat.succ_ne_zero m), hpk_ne0⟩
    unfold twinPrimeSelbergKernel
    rw [ite_false' (by omega), hpf_pow, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

private lemma divisors_mul_eq_image (a b : ℕ) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun xy => xy.1 * xy.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hdvd, hab0⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    let x := Nat.gcd d a
    have hx_pos : 0 < x := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
    let y := d / x
    have hxy : x * y = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
    have hxa : x ∣ a := Nat.gcd_dvd_right d a
    have hyb : y ∣ b := by
      have hcop_ya : Nat.Coprime y (a / x) := by
        dsimp [y, x]
        exact Nat.coprime_div_gcd_div_gcd hx_pos
      have hdvd_mul : x * y ∣ (x * (a / x)) * b := by
        rw [hxy, Nat.mul_div_cancel' hxa]; exact hdvd
      rw [mul_assoc] at hdvd_mul
      exact hcop_ya.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hx_pos).mp hdvd_mul)
    exact ⟨(x, y), ⟨⟨hxa, ha0⟩, ⟨hyb, hb0⟩⟩, hxy⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨hxa, ha0⟩, ⟨hyb, hb0⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul hxa hyb, mul_ne_zero ha0 hb0⟩

private lemma injOn_mul_divisors_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Set.InjOn (fun xy : ℕ × ℕ => xy.1 * xy.2)
      (((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  dsimp only at heq
  rw [Finset.mem_coe] at h₁ h₂
  rcases Finset.mem_product.mp h₁ with ⟨hx₁, hy₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨hx₂, hy₂⟩
  have hx₁a := (Nat.mem_divisors.mp hx₁).1
  have hy₁b := (Nat.mem_divisors.mp hy₁).1
  have hx₂a := (Nat.mem_divisors.mp hx₂).1
  have hy₂b := (Nat.mem_divisors.mp hy₂).1
  have hx12 : x₁ ∣ x₂ :=
    ((hcop.coprime_dvd_left hx₁a).coprime_dvd_right hy₂b).dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩
  have hx21 : x₂ ∣ x₁ :=
    ((hcop.coprime_dvd_left hx₂a).coprime_dvd_right hy₁b).dvd_of_dvd_mul_right ⟨y₂, heq⟩
  have hxeq : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
  subst hxeq
  have hx_pos : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁a (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hx₁).2)
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hx_pos heq)

/-- **Exact Finite Dirichlet Convolution Identity `(1 * w)(n) = 1_{Squarefree n} * n / oddPhiTwo n`**
for every odd integer `n ≥ 1`. -/
theorem sum_divisors_twinPrimeSelbergKernel_odd {n : ℕ} (hodd : n % 2 = 1) :
    (∑ d ∈ n.divisors, twinPrimeSelbergKernel d) =
      if Squarefree n then (n : ℝ) / (oddPhiTwo n : ℝ) else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn1 : 1 ≤ n := by omega
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      have h1 : oddPhiTwo 1 = 1 := by unfold oddPhiTwo; simp
      simp [twinPrimeSelbergKernel_one, h1]
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime hn_eq1
      set p := n.minFac
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp3 : 3 ≤ p := by
        rcases hp.eq_two_or_odd with h2 | hp_odd
        · exfalso
          have : 2 ∣ n := h2 ▸ hp_dvd
          omega
        · have := hp.two_le; omega
      set k := n.factorization p
      have hk_pos : 1 ≤ k :=
        hp.factorization_pos_of_dvd (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hn_fac : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime (p ^ k) m :=
        (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega : 1 < p) (by omega : k ≠ 0)
        exact Nat.div_lt_self (by omega) hpk_gt1
      have hm_odd : m % 2 = 1 := by
        have : (p ^ k * m) % 2 = 1 := by rw [hn_fac]; exact hodd
        rw [Nat.mul_mod] at this
        by_cases hm2 : m % 2 = 0
        · rw [hm2, mul_zero] at this; norm_num at this
        · omega
      -- Factor divisor sum across `n = p^k * m`:
      have hdiv_mul :
          (∑ d ∈ n.divisors, twinPrimeSelbergKernel d) =
            (∑ a ∈ (p ^ k).divisors, twinPrimeSelbergKernel a) *
              (∑ b ∈ m.divisors, twinPrimeSelbergKernel b) := by
        rw [← hn_fac, divisors_mul_eq_image (p ^ k) m,
          Finset.sum_image (injOn_mul_divisors_of_coprime hcop),
          Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun ab hab => ?_
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact twinPrimeSelbergKernel_mul_of_coprime
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha) |>.coprime_dvd_right
            (Nat.dvd_of_mem_divisors hb))
      rw [hdiv_mul, ih m hm_lt hm_odd]
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      dsimp
      have hpow_sum :
          (∑ j ∈ Finset.range (k + 1), twinPrimeSelbergKernel (p ^ j)) =
            ∑ j ∈ Finset.range (k + 1), twinPrimeSelbergPrimePower p j := by
        refine Finset.sum_congr rfl fun j _ => twinPrimeSelbergKernel_prime_pow hp hp3
      rw [hpow_sum]
      by_cases hk1 : k = 1
      · rw [hk1]
        have hp_sum :
            (∑ j ∈ Finset.range 2, twinPrimeSelbergPrimePower p j) =
              (p : ℝ) / ((p - 2 : ℕ) : ℝ) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          unfold twinPrimeSelbergPrimePower
          simp only [↓reduceIte, one_ne_zero]
          rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
          have hpm2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
            linarith
          field_simp [hpm2_pos.ne']
          ring
        rw [hp_sum]
        have hcop_pm : Nat.Coprime p m := by simpa [hk1] using hcop
        have hsq_iff : Squarefree n ↔ Squarefree m := by
          rw [← hn_fac, hk1, pow_one, Nat.squarefree_mul hcop_pm]
          exact ⟨fun h => h.2, fun h => ⟨hp.squarefree, h⟩⟩
        by_cases hsqm : Squarefree m
        · rw [ite_true' (hsq_iff.mpr hsqm), ite_true' hsqm]
          have hphi_p : oddPhiTwo p = p - 2 := by
            unfold oddPhiTwo
            have hpf : p.primeFactors.filter (fun q => 3 ≤ q) = {p} := by
              rw [hp.primeFactors, Finset.filter_singleton, ite_true' hp3]
            rw [hpf, Finset.prod_singleton]
          have hphi_n : oddPhiTwo n = (p - 2) * oddPhiTwo m := by
            rw [← hn_fac, hk1, pow_one, oddPhiTwo_mul_of_coprime hcop_pm, hphi_p]
          have hn_cast : (n : ℝ) = (p : ℝ) * (m : ℝ) := by
            have : n = p * m := by simpa [hk1] using hn_fac.symm
            exact_mod_cast this
          rw [hn_cast, hphi_n, Nat.cast_mul]
          ring
        · rw [ite_false' (fun h => hsqm (hsq_iff.mp h)), ite_false' hsqm, mul_zero]
      · have hk2 : 2 ≤ k := by omega
        have hp_sum0 : (∑ j ∈ Finset.range (k + 1), twinPrimeSelbergPrimePower p j) = 0 := by
          have hsplit3 :
              (∑ j ∈ Finset.range (k + 1), twinPrimeSelbergPrimePower p j) =
                (∑ j ∈ Finset.range 3, twinPrimeSelbergPrimePower p j) +
                  ∑ j ∈ Finset.Ico 3 (k + 1), twinPrimeSelbergPrimePower p j := by
            rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ k + 1)]
          rw [hsplit3]
          have htail0 : (∑ j ∈ Finset.Ico 3 (k + 1), twinPrimeSelbergPrimePower p j) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
            unfold twinPrimeSelbergPrimePower
            rw [ite_false' (by omega), ite_false' (by omega), ite_false' (by omega)]
          have hhead0 : (∑ j ∈ Finset.range 3, twinPrimeSelbergPrimePower p j) = 0 := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_zero, zero_add]
            unfold twinPrimeSelbergPrimePower
            simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
              (by decide : (2 : ℕ) ≠ 1)]
            have hpm2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
              have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
              linarith
            field_simp [hpm2_pos.ne']
            ring
          rw [hhead0, htail0, add_zero]
        rw [hp_sum0, zero_mul]
        have hnot_sq : ¬ Squarefree n := by
          intro hsq
          have hdvd2 : p * p ∣ n := by
            have : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p hk2
            simpa [sq] using this.trans hpk_dvd
          exact hp.not_isUnit (hsq p hdvd2)
        rw [ite_false' hnot_sq]

private lemma sum_divisors_prod_sq_multiplicative
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b) :
    (∑ d ∈ (∏ p ∈ S, p ^ 2).divisors, f d) =
      ∏ p ∈ S, (1 + f p + f (p ^ 2)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [hf1]
  | @insert q T hqT ih =>
    have hq : Nat.Prime q := hS q (Finset.mem_insert_self q T)
    have hT : ∀ p ∈ T, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (q ^ 2) (∏ p ∈ T, p ^ 2) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : Nat.Prime p := hT p hp
      have hne : q ≠ p := fun heq => hqT (heq ▸ hp)
      exact ((hq.coprime_iff_not_dvd.mpr fun hdvd =>
        hne ((hp_pr.dvd_iff_eq hq.ne_one).mp hdvd).symm).pow_left 2).pow_right 2
    rw [Finset.prod_insert hqT, Finset.prod_insert hqT, ← ih hT]
    rw [divisors_mul_eq_image (q ^ 2) (∏ p ∈ T, p ^ 2),
      Finset.sum_image (injOn_mul_divisors_of_coprime hcop)]
    have hmul_eq :
        (∑ ab ∈ (q ^ 2).divisors ×ˢ (∏ p ∈ T, p ^ 2).divisors, f (ab.1 * ab.2)) =
          (∑ a ∈ (q ^ 2).divisors, f a) * (∑ b ∈ (∏ p ∈ T, p ^ 2).divisors, f b) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun ab hab => ?_
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      exact hfmul ab.1 ab.2
        ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hb))
    rw [hmul_eq]
    congr 1
    rw [Nat.divisors_prime_pow hq, Finset.sum_map]
    dsimp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one, hf1]

private lemma mem_divisors_prod_sq_of_selbergKernel_ne_zero
    {R d : ℕ} (hd : d ∈ Finset.Icc 1 R) (hne : twinPrimeSelbergKernel d ≠ 0) :
    d ∈ (∏ p ∈ (Finset.Ico 3 (R + 1)).filter Nat.Prime, p ^ 2).divisors := by
  rcases Finset.mem_Icc.mp hd with ⟨hd1, hdR⟩
  have hd_ne0 : d ≠ 0 := by omega
  have hd_odd : d % 2 = 1 := by
    by_contra hnot
    have hev : d % 2 = 0 := by omega
    exact hne (twinPrimeSelbergKernel_even hev)
  let S := (Finset.Ico 3 (R + 1)).filter Nat.Prime
  have hprod_ne0 : (∏ p ∈ S, p ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact pow_ne_zero 2 (Finset.mem_filter.mp hp).2.ne_zero
  rw [Nat.mem_divisors]
  refine ⟨?_, hprod_ne0⟩
  rw [← Nat.factorization_le_iff_dvd hd_ne0 hprod_ne0]
  intro p
  by_cases hp_in : p ∈ d.primeFactors
  · have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp_in).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp_in).2.1
    have hp3 : 3 ≤ p := by
      rcases hpp.eq_two_or_odd with rfl | _
      · exfalso; omega
      · have := hpp.two_le; omega
    have hp_le : p ≤ R := (Nat.le_of_dvd (by omega) hp_dvd).trans hdR
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3, by omega⟩, hpp⟩
    have hfac_le2 : d.factorization p ≤ 2 := by
      by_contra hgt2
      have hge3 : 3 ≤ d.factorization p := by omega
      have hzero_fac : twinPrimeSelbergPrimePower p (d.factorization p) = 0 := by
        unfold twinPrimeSelbergPrimePower
        rw [ite_false' (by omega), ite_false' (by omega), ite_false' (by omega)]
      have hker0 : twinPrimeSelbergKernel d = 0 := by
        unfold twinPrimeSelbergKernel
        rw [ite_false' (by omega)]
        exact Finset.prod_eq_zero hp_in hzero_fac
      exact hne hker0
    have hprod_split :
        (∏ q ∈ S, q ^ 2) = p ^ 2 * ∏ q ∈ S.erase p, q ^ 2 :=
      (Finset.mul_prod_erase S (fun q => q ^ 2) hpS).symm
    have h2_le : 2 ≤ (∏ q ∈ S, q ^ 2).factorization p := by
      rw [hprod_split,
        Nat.factorization_mul (pow_ne_zero 2 hpp.ne_zero)
          (Finset.prod_ne_zero_iff.mpr fun q hq =>
            pow_ne_zero 2 (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.ne_zero),
        Finsupp.add_apply, hpp.factorization_pow, Finsupp.single_eq_same]
      omega
    exact hfac_le2.trans h2_le
  · have hfd0 : d.factorization p = 0 := by
      rw [Nat.mem_primeFactors] at hp_in
      by_cases hpp : Nat.Prime p
      · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd => hp_in ⟨hpp, hdvd, hd_ne0⟩
      · exact Nat.factorization_eq_zero_of_not_prime d hpp
    rw [hfd0]
    exact Nat.zero_le _

private lemma sum_divisors_prod_sq_abs_selbergKernel_div_rpow_le (P : ℕ) :
    (∑ d ∈ (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, p ^ 2).divisors,
      |twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ)) ≤ Real.exp 18 := by
  let S := (Finset.Ico 3 P).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hmult := sum_divisors_prod_sq_multiplicative hS
    (f := fun d => |twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ))
    (by simp [twinPrimeSelbergKernel_one])
    (fun a b hcop => by
      rw [twinPrimeSelbergKernel_mul_of_coprime hcop, abs_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      ring)
  rw [hmult]
  by_cases hP3 : P ≤ 3
  · have hempty : S = ∅ := by
      dsimp [S]
      rw [Finset.Ico_eq_empty (by omega)]
      simp
    rw [hempty, Finset.prod_empty]
    have : (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    rw [this]
    exact Real.exp_le_exp.mpr (by norm_num)
  · have hP3' : 3 < P := not_le.mp hP3
    have hprod_le :
        (∏ p ∈ S,
          (1 + |twinPrimeSelbergKernel p| / (p : ℝ) ^ (3 / 4 : ℝ) +
            |twinPrimeSelbergKernel (p ^ 2)| / ((p ^ 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))) ≤
        ∏ p ∈ S, Real.exp (9 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
      refine finset_prod_le_prod_real S (fun p _ => by
        have h1 : 0 ≤ |twinPrimeSelbergKernel p| / (p : ℝ) ^ (3 / 4 : ℝ) := by positivity
        have h2 : 0 ≤ |twinPrimeSelbergKernel (p ^ 2)| / ((p ^ 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
          positivity
        linarith) fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hIco, hprime⟩
      have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hIco).1
      have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hpm2_ge : (1 / 3 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 2 := by linarith
      have hpm2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hk1 : twinPrimeSelbergKernel p = 2 / ((p : ℝ) - 2) := by
        simpa [twinPrimeSelbergPrimePower] using
          twinPrimeSelbergKernel_prime_pow (k := 1) hprime hp3
      have hk2 : twinPrimeSelbergKernel (p ^ 2) = -(p : ℝ) / ((p : ℝ) - 2) := by
        simpa [twinPrimeSelbergPrimePower] using
          twinPrimeSelbergKernel_prime_pow (k := 2) hprime hp3
      rw [hk1, hk2, abs_of_pos (div_pos two_pos hpm2_pos),
        show -(p : ℝ) / ((p : ℝ) - 2) = -((p : ℝ) / ((p : ℝ) - 2)) by ring,
        abs_neg, abs_of_pos (div_pos hp_pos hpm2_pos)]
      have hrp_sq : ((p ^ 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
        rw [show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
          Real.rpow_add hp_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hrp_sq]
      have hrp_ge : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have ht1 :
          (2 / ((p : ℝ) - 2)) / (p : ℝ) ^ (3 / 4 : ℝ) ≤
            6 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        have h1 : (2 / ((p : ℝ) - 2)) / (p : ℝ) ^ (3 / 4 : ℝ) ≤
            (2 / ((p : ℝ) - 2)) / Real.sqrt (p : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hp_pos) hrp_ge
        have h2 : 2 / ((p : ℝ) - 2) ≤ 6 / (p : ℝ) := by
          rw [div_le_div_iff₀ hpm2_pos hp_pos]
          linarith
        calc (2 / ((p : ℝ) - 2)) / (p : ℝ) ^ (3 / 4 : ℝ)
            ≤ (2 / ((p : ℝ) - 2)) / Real.sqrt (p : ℝ) := h1
          _ ≤ (6 / (p : ℝ)) / Real.sqrt (p : ℝ) :=
              div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)
          _ = 6 / ((p : ℝ) * Real.sqrt (p : ℝ)) := div_div _ _ _
      have ht2 :
          ((p : ℝ) / ((p : ℝ) - 2)) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
            3 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hpm2_pos]
        linarith
      have hsum9 :
          (2 / ((p : ℝ) - 2)) / (p : ℝ) ^ (3 / 4 : ℝ) +
            ((p : ℝ) / ((p : ℝ) - 2)) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
          9 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        have h63 : 6 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 3 / ((p : ℝ) * Real.sqrt (p : ℝ)) =
            9 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        linarith only [ht1, ht2, h63]
      calc 1 + (2 / ((p : ℝ) - 2)) / (p : ℝ) ^ (3 / 4 : ℝ) +
              ((p : ℝ) / ((p : ℝ) - 2)) / ((p : ℝ) * Real.sqrt (p : ℝ))
          ≤ 1 + 9 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by linarith only [hsum9]
        _ ≤ Real.exp (9 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
            linarith [Real.add_one_le_exp (9 / ((p : ℝ) * Real.sqrt (p : ℝ)))]
    rw [← Real.exp_sum] at hprod_le
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    have hsub_sum :
        (∑ p ∈ S, 9 / ((p : ℝ) * Real.sqrt (p : ℝ))) ≤
          ∑ n ∈ Finset.Ico 3 P, 9 / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hpt_tele : ∀ n ∈ Finset.Ico 3 P,
        9 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          18 * (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (((n : ℕ) : ℝ))) := by
      intro n hn
      have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hnm1_cast]
      have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hsq_nm1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hsq_le : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdiff_id :
          (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
        have : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) =
            Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n : ℝ) - 1) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        ring
      have hden_le :
          Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤
          2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have h1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤
            Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_le hsq_n.le
        have h2 : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by
          linarith
        calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))
            ≤ (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 2 * ((Real.sqrt (n : ℝ) ^ 2) * Real.sqrt (n : ℝ)) := by ring
          _ = 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by rw [Real.sq_sqrt (by linarith)]
      have hsub_frac :
          1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ) =
            1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
        have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) := by positivity
        field_simp [hsq_nm1.ne', hsq_n.ne', hsum_pos.ne']
        linarith only [hdiff_id]
      rw [hsub_frac]
      have hpos_den : 0 < Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) := by positivity
      have hdiv_ge :
          1 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
            1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) :=
        div_le_div_of_nonneg_left zero_le_one hpos_den hden_le
      have h9 : 9 / ((n : ℝ) * Real.sqrt (n : ℝ)) =
          18 * (1 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) := by ring
      rw [h9]
      exact mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
    -- Telescope `∑_{n ∈ Ico 3 P} (f (n - 1) - f n)` by induction:
    have htele_sum : ∀ M : ℕ, 3 ≤ M →
        (∑ n ∈ Finset.Ico 3 M,
          (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (((n : ℕ) : ℝ)))) =
        1 / Real.sqrt 2 - 1 / Real.sqrt (((M - 1 : ℕ) : ℝ)) := by
      intro M hM
      obtain ⟨K, rfl⟩ : ∃ K, M = 3 + K := ⟨M - 3, by omega⟩
      induction K with
      | zero => simp
      | succ k ih =>
        rw [show 3 + (k + 1) = (3 + k) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : 3 ≤ 3 + k), ih (by omega)]
        have h1 : ((3 + k - 1 : ℕ) : ℝ) = ((3 + k - 1 : ℕ) : ℝ) := rfl
        have h2 : (((3 + k) + 1 - 1 : ℕ) : ℝ) = ((3 + k : ℕ) : ℝ) := by norm_num
        rw [h2]
        ring
    calc (∑ p ∈ S, 9 / ((p : ℝ) * Real.sqrt (p : ℝ)))
        ≤ ∑ n ∈ Finset.Ico 3 P, 9 / ((n : ℝ) * Real.sqrt (n : ℝ)) := hsub_sum
      _ ≤ ∑ n ∈ Finset.Ico 3 P,
            18 * (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (((n : ℕ) : ℝ))) :=
          Finset.sum_le_sum hpt_tele
      _ = 18 * (1 / Real.sqrt 2 - 1 / Real.sqrt (((P - 1 : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum, htele_sum P (by omega)]
      _ ≤ 18 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hnn : 0 ≤ 1 / Real.sqrt (((P - 1 : ℕ) : ℝ)) := by positivity
          have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have h12 : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hsq2_ge1 (by positivity)
          linarith
      _ = 18 := by ring

/-- Uniform `d^{-3/4}` absolute-convergence bound for `twinPrimeSelbergKernel` across all `R`. -/
theorem sum_Icc_abs_twinPrimeSelbergKernel_div_rpow_le (R : ℕ) :
    (∑ d ∈ Finset.Icc 1 R, |twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ)) ≤
      Real.exp 18 := by
  let D_set := (∏ p ∈ (Finset.Ico 3 (R + 1)).filter Nat.Prime, p ^ 2).divisors
  have hfilt :
      (∑ d ∈ Finset.Icc 1 R, |twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 R).filter (fun d => twinPrimeSelbergKernel d ≠ 0),
          |twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
    have h0 : twinPrimeSelbergKernel d = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hd, hne⟩)
    simp [h0]
  rw [hfilt]
  have hsub : (Finset.Icc 1 R).filter (fun d => twinPrimeSelbergKernel d ≠ 0) ⊆ D_set := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hIcc, hne⟩
    exact mem_divisors_prod_sq_of_selbergKernel_ne_zero hIcc hne
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (sum_divisors_prod_sq_abs_selbergKernel_div_rpow_le (R + 1))

/-- Quantitative `O(R^{-1/4})` convergence of `∑_{1 ≤ d ≤ R} w(d) / d` to
`1 / partialTwinPrimeConstantC2 (R + 1)`. -/
theorem abs_sum_Icc_twinPrimeSelbergKernel_div_self_sub_inv_partialC2_le
    {R : ℕ} (hR : 1 ≤ R) :
    |(∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ)) -
        1 / partialTwinPrimeConstantC2 (R + 1)| ≤
      Real.exp 18 / (R : ℝ) ^ (1 / 4 : ℝ) := by
  let S := (Finset.Ico 3 (R + 1)).filter Nat.Prime
  let D_set := (∏ p ∈ S, p ^ 2).divisors
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hD_sum :
      (∑ d ∈ D_set, twinPrimeSelbergKernel d / (d : ℝ)) =
        1 / partialTwinPrimeConstantC2 (R + 1) := by
    rw [sum_divisors_prod_sq_multiplicative hS
      (f := fun d => twinPrimeSelbergKernel d / (d : ℝ))
      (by simp [twinPrimeSelbergKernel_one])
      (fun a b hcop => by
        rw [twinPrimeSelbergKernel_mul_of_coprime hcop, Nat.cast_mul]
        ring)]
    unfold partialTwinPrimeConstantC2
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hIco, hprime⟩
    have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hIco).1
    have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpm2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hk1 : twinPrimeSelbergKernel p = 2 / ((p : ℝ) - 2) := by
      simpa [twinPrimeSelbergPrimePower] using
        twinPrimeSelbergKernel_prime_pow (k := 1) hprime hp3
    have hk2 : twinPrimeSelbergKernel (p ^ 2) = -(p : ℝ) / ((p : ℝ) - 2) := by
      simpa [twinPrimeSelbergPrimePower] using
        twinPrimeSelbergKernel_prime_pow (k := 2) hprime hp3
    rw [hk1, hk2, Nat.cast_pow]
    have hden_ne : (1 - 1 / ((p : ℝ) - 1) ^ 2) ≠ 0 := by
      have hlt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
        rw [div_lt_one (by nlinarith)]; nlinarith
      linarith
    symm
    rw [inv_eq_iff_eq_inv]
    symm
    rw [inv_eq_of_mul_eq_one_right]
    field_simp [hp_pos.ne', hpm1_pos.ne', hpm2_pos.ne', hden_ne]
    ring
  rw [← hD_sum]
  let F_R := (Finset.Icc 1 R).filter (fun d => twinPrimeSelbergKernel d ≠ 0)
  have hF_sum :
      (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ)) =
        ∑ d ∈ F_R, twinPrimeSelbergKernel d / (d : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
    have h0 : twinPrimeSelbergKernel d = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hd, hne⟩)
    simp [h0]
  have hsub : F_R ⊆ D_set := fun d hd =>
    mem_divisors_prod_sq_of_selbergKernel_ne_zero
      (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  rw [hF_sum, ← Finset.sum_sdiff hsub]
  have hcancel :
      (∑ x ∈ F_R, twinPrimeSelbergKernel x / (x : ℝ)) -
        ((∑ x ∈ D_set \ F_R, twinPrimeSelbergKernel x / (x : ℝ)) +
          ∑ x ∈ F_R, twinPrimeSelbergKernel x / (x : ℝ)) =
      -(∑ x ∈ D_set \ F_R, twinPrimeSelbergKernel x / (x : ℝ)) := by ring
  rw [hcancel, abs_neg]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  calc |∑ d ∈ D_set \ F_R, twinPrimeSelbergKernel d / (d : ℝ)|
      ≤ ∑ d ∈ D_set \ F_R, |twinPrimeSelbergKernel d / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D_set \ F_R,
          ((1 / (R : ℝ) ^ (1 / 4 : ℝ)) *
            (|twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rcases Finset.mem_sdiff.mp hd with ⟨hd_div, hd_not⟩
        by_cases hker0 : twinPrimeSelbergKernel d = 0
        · simp [hker0]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 =>
            hker0 (by simp [h0, twinPrimeSelbergKernel])
          have hd_gt_R : R < d := by
            by_contra hle
            exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩, hker0⟩)
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          rw [abs_div, abs_of_pos hd_pos]
          have hd_split : (d : ℝ) = (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hd_pos]; norm_num
          have hr14_le : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hd_gt_R.le) (by norm_num)
          have hr14_pos : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
          have hd34_pos : 0 < (d : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
          have hrew_d : |twinPrimeSelbergKernel d| / (d : ℝ) =
              (1 / (d : ℝ) ^ (1 / 4 : ℝ)) *
                (|twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ)) := by
            conv_lhs => rw [hd_split]
            ring
          rw [hrew_d]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one hr14_pos hr14_le)
            (div_nonneg (abs_nonneg _) hd34_pos.le)
    _ = (1 / (R : ℝ) ^ (1 / 4 : ℝ)) *
          ∑ d ∈ D_set \ F_R, |twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (R : ℝ) ^ (1 / 4 : ℝ)) * Real.exp 18 := by
        have hr14_pos : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hr14_pos.le)
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun d _ _ =>
          div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)).trans
          (sum_divisors_prod_sq_abs_selbergKernel_div_rpow_le (R + 1))
    _ = Real.exp 18 / (R : ℝ) ^ (1 / 4 : ℝ) := by ring

theorem tendsto_sum_Icc_twinPrimeSelbergKernel_div_self :
    Tendsto (fun R : ℕ => ∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ))
      atTop (nhds (1 / twinPrimeConstantC2)) := by
  have ht_inv : Tendsto (fun R : ℕ => 1 / partialTwinPrimeConstantC2 (R + 1))
      atTop (nhds (1 / twinPrimeConstantC2)) :=
    (tendsto_const_nhds.div tendsto_partialTwinPrimeConstantC2 twinPrimeConstantC2_pos.ne').comp
      (tendsto_add_atTop_nat 1)
  have ht_err : Tendsto (fun R : ℕ => Real.exp 18 / (R : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop] at ht_inv ht_err ⊢
  intro ε hε
  rcases ht_inv (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases ht_err (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max 1 (max N₁ N₂), fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRN₁ : N₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRN₂ : N₂ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hb := abs_sum_Icc_twinPrimeSelbergKernel_div_self_sub_inv_partialC2_le hR1
  have h1 := hN₁ R hRN₁
  have h2 := hN₂ R hRN₂
  rw [Real.dist_eq] at h1 h2 ⊢
  have hr14_nn : 0 ≤ Real.exp 18 / (R : ℝ) ^ (1 / 4 : ℝ) :=
    div_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg R) _)
  rw [sub_zero, abs_of_nonneg hr14_nn] at h2
  calc |(∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ)) - 1 / twinPrimeConstantC2|
      ≤ |(∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ)) -
            1 / partialTwinPrimeConstantC2 (R + 1)| +
          |1 / partialTwinPrimeConstantC2 (R + 1) - 1 / twinPrimeConstantC2| :=
        abs_sub_le _ _ _
    _ < Real.exp 18 / (R : ℝ) ^ (1 / 4 : ℝ) + ε / 2 := add_lt_add_of_le_of_lt hb h1
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h2 le_rfl
    _ = ε := add_halves ε

/-- Odd harmonic sum `∑_{1 ≤ m ≤ X, m odd} 1 / m`. -/
noncomputable def oddHarmonicSum (X : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % 2 = 1), (1 : ℝ) / (m : ℝ)

/-- Elementary logarithmic bounds `(1 / 2) * log X ≤ oddHarmonicSum X ≤ (1 / 2) * log X + 1`
for every `X ≥ 1`. -/
theorem oddHarmonicSum_bounds {X : ℕ} (hX : 1 ≤ X) :
    (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ oddHarmonicSum X ∧
      oddHarmonicSum X ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) + 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (Finset.Icc 1 X).filter (fun m => m % 2 = 1) =
      (Finset.range (K + 1)).image (fun k => 2 * k + 1) ∧ 2 * K + 1 ≤ X ∧ X ≤ 2 * K + 2 := by
    refine ⟨(X - 1) / 2, ?_, by omega, by omega⟩
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hm1, hmX⟩, hmod⟩
      refine ⟨(m - 1) / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rcases hK with ⟨hset, hK_lo, hK_hi⟩
  unfold oddHarmonicSum
  rw [hset, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
  -- Prove by induction on `K`:
  have hind : ∀ M : ℕ,
      (1 / 2 : ℝ) * Real.log (((2 * M + 3 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.range (M + 1), (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ)) ∧
      (∑ k ∈ Finset.range (M + 1), (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ))) ≤
        1 + (1 / 2 : ℝ) * Real.log (((2 * M + 1 : ℕ) : ℝ)) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, Nat.cast_one,
        div_one, Real.log_one, mul_zero, add_zero, le_refl, and_true]
      have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
        have h := Real.add_one_le_exp (2 : ℝ)
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith
        exact hexp2
      norm_num
      linarith
    | succ m ih =>
      rw [Finset.sum_range_succ]
      set a : ℝ := ((2 * (m + 1) + 1 : ℕ) : ℝ)
      have ha_eq : a = ((2 * m + 3 : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
      have ha_pos : 0 < a := by dsimp [a]; positivity
      have ham2_eq : ((2 * m + 1 : ℕ) : ℝ) = a - 2 := by dsimp [a]; push_cast; ring
      have hap2_eq : ((2 * (m + 1) + 3 : ℕ) : ℝ) = a + 2 := by dsimp [a]; push_cast; ring
      have ham2_pos : 0 < a - 2 := by rw [← ham2_eq]; positivity
      have hap2_pos : 0 < a + 2 := by linarith
      -- Lower step: `(1/2) * (log (a + 2) - log a) ≤ 1 / a` via `log ((a + 2)/a) ≤ 2 / a`
      have hlo_step : (1 / 2 : ℝ) * (Real.log (a + 2) - Real.log a) ≤ 1 / a := by
        rw [← Real.log_div hap2_pos.ne' ha_pos.ne']
        have h1 : Real.log ((a + 2) / a) ≤ (a + 2) / a - 1 := by
          rw [Real.log_le_iff_le_exp (div_pos hap2_pos ha_pos)]
          have h := Real.add_one_le_exp ((a + 2) / a - 1)
          linarith
        have h2 : (a + 2) / a - 1 = 2 / a := by field_simp [ha_pos.ne']; ring
        rw [h2] at h1
        have h3 : (1 / 2 : ℝ) * (2 / a) = 1 / a := by ring
        linarith
      -- Upper step: `1 / a ≤ (1/2) * (log a - log (a - 2))` via `log ((a - 2)/a) ≤ -2 / a`
      have hhi_step : 1 / a ≤ (1 / 2 : ℝ) * (Real.log a - Real.log (a - 2)) := by
        have h1 : Real.log ((a - 2) / a) ≤ (a - 2) / a - 1 := by
          rw [Real.log_le_iff_le_exp (div_pos ham2_pos ha_pos)]
          have h := Real.add_one_le_exp ((a - 2) / a - 1)
          linarith
        have h2 : (a - 2) / a - 1 = -(2 / a) := by field_simp [ha_pos.ne']; ring
        rw [h2, Real.log_div ham2_pos.ne' ha_pos.ne'] at h1
        have h3 : (1 / 2 : ℝ) * (2 / a) = 1 / a := by ring
        linarith
      constructor
      · rw [hap2_eq]
        rw [← ha_eq] at ih
        linarith only [ih.1, hlo_step]
      · rw [ham2_eq] at ih
        linarith only [ih.2, hhi_step]
  rcases hind K with ⟨hlo_K, hhi_K⟩
  have hlog_lo : Real.log (X : ℝ) ≤ Real.log (((2 * K + 3 : ℕ) : ℝ)) :=
    Real.log_le_log (Nat.cast_pos.mpr hX) (by exact_mod_cast (by omega : X ≤ 2 * K + 3))
  have hlog_hi : Real.log (((2 * K + 1 : ℕ) : ℝ)) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hK_lo)
  exact ⟨by linarith, by linarith⟩

/-- Odd squarefree integers up to `R` (the support of Selberg's switched sieve coordinates `ξ_d`). -/
def selbergOddSqfreeUpto (R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => d % 2 = 1 ∧ Squarefree d)

/-- **Selberg's Denominator `G(R) = ∑_{1 ≤ n ≤ R, 2 ∤ n, Squarefree n} 1 / oddPhiTwo n`**. -/
noncomputable def selbergOddPhiTwoSum (R : ℕ) : ℝ :=
  ∑ n ∈ selbergOddSqfreeUpto R, (1 : ℝ) / (oddPhiTwo n : ℝ)

theorem selbergOddPhiTwoSum_pos {R : ℕ} (hR : 1 ≤ R) : 0 < selbergOddPhiTwoSum R := by
  unfold selbergOddPhiTwoSum
  have h1_mem : 1 ∈ selbergOddSqfreeUpto R :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, by norm_num, squarefree_one⟩
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have h1_val : (1 : ℝ) / (oddPhiTwo 1 : ℝ) = 1 := by
    have : oddPhiTwo 1 = 1 := by unfold oddPhiTwo; simp
    simp [this]
  rw [h1_val]
  have hrest : 0 ≤ ∑ x ∈ (selbergOddSqfreeUpto R).erase 1, (1 : ℝ) / (oddPhiTwo x : ℝ) :=
    Finset.sum_nonneg fun x _ => by
      have hpos := oddPhiTwo_pos x
      positivity
  linarith

/-- Exact hyperbola rearrangement `G(R) = ∑_{1 ≤ d ≤ R} (w(d) / d) * oddHarmonicSum (R / d)`. -/
theorem selbergOddPhiTwoSum_eq_sum_kernel_mul_oddHarmonic (R : ℕ) :
    selbergOddPhiTwoSum R =
      ∑ d ∈ Finset.Icc 1 R, (twinPrimeSelbergKernel d / (d : ℝ)) * oddHarmonicSum (R / d) := by
  let Odd_R := (Finset.Icc 1 R).filter (fun n => n % 2 = 1)
  have hstep1 :
      selbergOddPhiTwoSum R =
        ∑ n ∈ Odd_R, (1 / (n : ℝ)) * ∑ d ∈ n.divisors, twinPrimeSelbergKernel d := by
    unfold selbergOddPhiTwoSum selbergOddSqfreeUpto
    have h1 :
        (∑ n ∈ Odd_R, (1 / (n : ℝ)) * ∑ d ∈ n.divisors, twinPrimeSelbergKernel d) =
          ∑ n ∈ Odd_R, if Squarefree n then (1 : ℝ) / (oddPhiTwo n : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hIcc, hodd⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hIcc).1
      rw [sum_divisors_twinPrimeSelbergKernel_odd hodd]
      split_ifs with hsq
      · field_simp [hn_pos.ne']
      · simp
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext n
    simp only [Odd_R, Finset.mem_filter]
    exact and_assoc.symm
  rw [hstep1]
  -- Swap `n ∈ Odd_R` and `d ∈ n.divisors` (`n = d * m` with `d ∈ Icc 1 R`, `m ∈ Odd_{R/d}`):
  have hswap :
      (∑ n ∈ Odd_R, (1 / (n : ℝ)) * ∑ d ∈ n.divisors, twinPrimeSelbergKernel d) =
        ∑ d ∈ Finset.Icc 1 R,
          ∑ n ∈ Odd_R.filter (fun n => d ∣ n),
            (1 / (n : ℝ)) * twinPrimeSelbergKernel d := by
    have h2 : ∀ n ∈ Odd_R,
        (1 / (n : ℝ)) * (∑ d ∈ n.divisors, twinPrimeSelbergKernel d) =
          ∑ d ∈ Finset.Icc 1 R,
            if d ∣ n then (1 / (n : ℝ)) * twinPrimeSelbergKernel d else 0 := by
      intro n hn
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨hn1, hnR⟩
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdn, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1, (Nat.le_of_dvd hn1 hdn).trans hnR⟩, hdn⟩
      · rintro ⟨_, hdn⟩
        exact ⟨hdn, by omega⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  rcases Finset.mem_Icc.mp hd with ⟨hd1, hdR⟩
  by_cases hd_ev : d % 2 = 0
  · rw [twinPrimeSelbergKernel_even hd_ev]
    simp
  · have hd_odd : d % 2 = 1 := by omega
    have hbij :
        Odd_R.filter (fun n => d ∣ n) =
          ((Finset.Icc 1 (R / d)).filter (fun m => m % 2 = 1)).image (fun m => d * m) := by
      ext n
      simp only [Odd_R, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hn1, hnR⟩, hn_odd⟩, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this; simp at hn1
        have hm_le : m ≤ R / d := (Nat.le_div_iff_mul_le hd1).mpr (by linarith)
        have hm_odd : m % 2 = 1 := by
          rw [Nat.mul_mod] at hn_odd
          by_cases hm2 : m % 2 = 0
          · rw [hm2, mul_zero] at hn_odd; norm_num at hn_odd
          · omega
        exact ⟨m, ⟨⟨hm1, hm_le⟩, hm_odd⟩, rfl⟩
      · rintro ⟨m, ⟨⟨hm1, hm_le⟩, hm_odd⟩, rfl⟩
        have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm1
        have hdmR : d * m ≤ R := by
          have := Nat.mul_le_mul_left d hm_le
          exact this.trans (Nat.mul_div_le R d)
        have hdm_odd : (d * m) % 2 = 1 := by
          rw [Nat.mul_mod, hd_odd, hm_odd]
        exact ⟨⟨⟨hdm1, hdmR⟩, hdm_odd⟩, dvd_mul_right d m⟩
    have hinj_dm : Set.InjOn (fun m : ℕ => d * m)
        ((((Finset.Icc 1 (R / d)).filter (fun m => m % 2 = 1)) : Finset ℕ) : Set ℕ) :=
      fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd1 h
    rw [hbij, Finset.sum_image hinj_dm]
    unfold oddHarmonicSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul]
    ring

/-- **100% Unconditional Elementary Asymptotic `G(R) / log R → 1 / (2 * twinPrimeConstantC2)`**
(proved without Mertens' third theorem or Euler's constant `γ`). -/
theorem tendsto_selbergOddPhiTwoSum_div_log :
    Tendsto (fun R : ℕ => selbergOddPhiTwoSum R / Real.log (R : ℝ))
      atTop (nhds (1 / (2 * twinPrimeConstantC2))) := by
  -- Bound `|G(R) - (1 / 2) * log R * ∑_{d ≤ R} w(d)/d| ≤ 4 * exp 18` for all `R ≥ 2`:
  have hrem_le : ∀ R : ℕ, 2 ≤ R →
      |selbergOddPhiTwoSum R -
          ((1 / 2 : ℝ) * Real.log (R : ℝ)) *
            (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ))| ≤
        4 * Real.exp 18 := by
    intro R hR2
    rw [selbergOddPhiTwoSum_eq_sum_kernel_mul_oddHarmonic, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 R,
            ((twinPrimeSelbergKernel d / (d : ℝ)) * oddHarmonicSum (R / d) -
              ((1 / 2 : ℝ) * Real.log (R : ℝ)) * (twinPrimeSelbergKernel d / (d : ℝ)))|
        ≤ ∑ d ∈ Finset.Icc 1 R,
            |(twinPrimeSelbergKernel d / (d : ℝ)) *
              (oddHarmonicSum (R / d) - (1 / 2 : ℝ) * Real.log (R : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          exact le_of_eq (by congr 1; ring)
      _ ≤ ∑ d ∈ Finset.Icc 1 R,
            4 * (|twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdR⟩
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
          have hq1 : 1 ≤ R / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdR)
          have hq_pos : (0 : ℝ) < ((R / d : ℕ) : ℝ) := Nat.cast_pos.mpr hq1
          rcases oddHarmonicSum_bounds hq1 with ⟨hh_lo, hh_hi⟩
          -- Compare `log (R / d : ℕ)` with `log R - log d`:
          have hq_hi : ((R / d : ℕ) : ℝ) ≤ (R : ℝ) / (d : ℝ) :=
            Nat.cast_div_le
          have hq_lo : (R : ℝ) / (2 * (d : ℝ)) ≤ ((R / d : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hdiv_lt : R < ((R / d) + 1) * d := by
              have := Nat.lt_div_mul_add hd1 (a := R)
              linarith
            have h2q : (R / d) + 1 ≤ 2 * (R / d) := by omega
            have hR_le : R ≤ (2 * (R / d)) * d :=
              hdiv_lt.le.trans (Nat.mul_le_mul_right d h2q)
            have hcast : (R : ℝ) ≤ ((2 * (R / d) * d : ℕ) : ℝ) := Nat.cast_le.mpr hR_le
            push_cast at hcast
            linarith
          have hlog_q_hi : Real.log ((R / d : ℕ) : ℝ) ≤ Real.log (R : ℝ) - Real.log (d : ℝ) := by
            calc Real.log ((R / d : ℕ) : ℝ)
                ≤ Real.log ((R : ℝ) / (d : ℝ)) := Real.log_le_log hq_pos hq_hi
              _ = Real.log (R : ℝ) - Real.log (d : ℝ) := Real.log_div hR_pos.ne' hd_pos.ne'
          have hlog_q_lo :
              Real.log (R : ℝ) - Real.log (d : ℝ) - Real.log 2 ≤
                Real.log ((R / d : ℕ) : ℝ) := by
            calc Real.log (R : ℝ) - Real.log (d : ℝ) - Real.log 2
                = Real.log ((R : ℝ) / (2 * (d : ℝ))) := by
                  rw [Real.log_div hR_pos.ne' (by positivity),
                    Real.log_mul (by norm_num) hd_pos.ne']
                  ring
              _ ≤ Real.log ((R / d : ℕ) : ℝ) := Real.log_le_log (by positivity) hq_lo
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            linarith [Real.add_one_le_exp (1 : ℝ)]
          have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hd1)
          have hlogd_le_rpow : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
            have h := Real.log_le_rpow_div hd_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
            linarith
          have hd14_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
            Real.one_le_rpow (Nat.one_le_cast.mpr hd1) (by norm_num)
          have habs_diff :
              |oddHarmonicSum (R / d) - (1 / 2 : ℝ) * Real.log (R : ℝ)| ≤
                4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
            rw [abs_le]
            constructor
            · linarith only [hh_lo, hlog_q_lo, hlog2_le1, hlogd_le_rpow, hd14_ge1]
            · linarith only [hh_hi, hlog_q_hi, hlogd_nn, hd14_ge1]
          rw [abs_mul, abs_div, abs_of_pos hd_pos]
          calc (|twinPrimeSelbergKernel d| / (d : ℝ)) *
                  |oddHarmonicSum (R / d) - (1 / 2 : ℝ) * Real.log (R : ℝ)|
              ≤ (|twinPrimeSelbergKernel d| / (d : ℝ)) * (4 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left habs_diff (by positivity)
            _ = 4 * (|twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ)) := by
                have hsp : (d : ℝ) = (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) := by
                  rw [← Real.rpow_add hd_pos]; norm_num
                have hd14_ne : (d : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
                have hrew : (|twinPrimeSelbergKernel d| /
                    ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ))) *
                    (4 * (d : ℝ) ^ (1 / 4 : ℝ)) =
                    4 * (|twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ)) := by
                  field_simp [hd14_ne, (Real.rpow_pos_of_pos hd_pos (3 / 4 : ℝ)).ne']
                exact (congrArg (fun u => (|twinPrimeSelbergKernel d| / u) *
                  (4 * (d : ℝ) ^ (1 / 4 : ℝ))) hsp).trans hrew
      _ = 4 * ∑ d ∈ Finset.Icc 1 R, |twinPrimeSelbergKernel d| / (d : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * Real.exp 18 :=
          mul_le_mul_of_nonneg_left (sum_Icc_abs_twinPrimeSelbergKernel_div_rpow_le R) (by norm_num)
  -- Divide by `log R`:
  have ht_main :
      Tendsto (fun R : ℕ =>
        (1 / 2 : ℝ) * (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ)))
        atTop (nhds (1 / (2 * twinPrimeConstantC2))) := by
    have h := tendsto_sum_Icc_twinPrimeSelbergKernel_div_self.const_mul (1 / 2 : ℝ)
    have hlim : (1 / 2 : ℝ) * (1 / twinPrimeConstantC2) = 1 / (2 * twinPrimeConstantC2) := by ring
    rwa [hlim] at h
  have ht_rem :
      Tendsto (fun R : ℕ => (4 * Real.exp 18) / Real.log (R : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop] at ht_main ht_rem ⊢
  intro ε hε
  rcases ht_main (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases ht_rem (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max 3 (max N₁ N₂), fun R hR => ?_⟩
  have hR3 : 3 ≤ R := (le_max_left _ _).trans hR
  have hRN₁ : N₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRN₂ : N₂ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hlogR_pos : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hb_raw := div_le_div_of_nonneg_right (hrem_le R (by omega)) hlogR_pos.le
  have hdiv_eq :
      (selbergOddPhiTwoSum R -
        ((1 / 2 : ℝ) * Real.log (R : ℝ)) *
          (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ))) / Real.log (R : ℝ) =
      selbergOddPhiTwoSum R / Real.log (R : ℝ) -
        (1 / 2 : ℝ) * (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ)) := by
    field_simp [hlogR_pos.ne']
  have hb :
      |selbergOddPhiTwoSum R / Real.log (R : ℝ) -
        (1 / 2 : ℝ) * (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ))| ≤
      (4 * Real.exp 18) / Real.log (R : ℝ) := by
    rw [← hdiv_eq, abs_div, abs_of_pos hlogR_pos]
    exact hb_raw
  have h1 := hN₁ R hRN₁
  have h2 := hN₂ R hRN₂
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [sub_zero, abs_of_nonneg (div_nonneg (by positivity) hlogR_pos.le)] at h2
  calc |selbergOddPhiTwoSum R / Real.log (R : ℝ) - 1 / (2 * twinPrimeConstantC2)|
      ≤ |selbergOddPhiTwoSum R / Real.log (R : ℝ) -
            (1 / 2 : ℝ) * (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ))| +
          |(1 / 2 : ℝ) * (∑ d ∈ Finset.Icc 1 R, twinPrimeSelbergKernel d / (d : ℝ)) -
            1 / (2 * twinPrimeConstantC2)| := abs_sub_le _ _ _
    _ < (4 * Real.exp 18) / Real.log (R : ℝ) + ε / 2 := add_lt_add_of_le_of_lt hb h1
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h2 le_rfl
    _ = ε := add_halves ε

/-! ### Part 2: Explicit Selberg Switched Triprime Sieve (`R_sw = ⌊N^{2425/10000}⌋₊`), Exact
Main-Term Identity `∑ λ^{Sel}_d / φ(d) = 1 / G(R_sw)`, and Cauchy–Schwarz Convolution Transfer -/

/-- For every odd squarefree integer `d`, `φ(d) = ∑_{r ∣ d} oddPhiTwo r` and
`φ(d) / oddPhiTwo d = ∑_{e ∣ d} 1 / oddPhiTwo e`. -/
theorem totient_and_div_oddPhiTwo_eq_sum_divisors {d : ℕ} (hodd : d % 2 = 1) (hsq : Squarefree d) :
    (Nat.totient d : ℝ) = (∑ r ∈ d.divisors, (oddPhiTwo r : ℝ)) ∧
      (Nat.totient d : ℝ) / (oddPhiTwo d : ℝ) =
        ∑ e ∈ d.divisors, (1 : ℝ) / (oddPhiTwo e : ℝ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have h1 : oddPhiTwo 1 = 1 := by unfold oddPhiTwo; simp
      simp [h1]
    · have hd_pos : 1 ≤ d := by omega
      have hp : Nat.Prime d.minFac := Nat.minFac_prime hd1
      set p := d.minFac
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      have hp3 : 3 ≤ p := by
        rcases hp.eq_two_or_odd with h2 | _
        · exfalso; have : 2 ∣ d := h2 ▸ hp_dvd; omega
        · have := hp.two_le; omega
      set m := d / p
      have hdm : p * m = d := Nat.mul_div_cancel' hp_dvd
      have hnot_pm : ¬ p ∣ m := by
        rintro ⟨k, hk⟩
        have hdvd2 : p * p ∣ d := ⟨k, by rw [← hdm, hk]; ring⟩
        exact hp.not_isUnit (hsq p hdvd2)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
      have hm_lt : m < d := Nat.div_lt_self hd_pos hp.one_lt
      have hm_odd : m % 2 = 1 := by
        have : (p * m) % 2 = 1 := hdm ▸ hodd
        rw [Nat.mul_mod] at this
        by_cases hm2 : m % 2 = 0
        · rw [hm2, mul_zero] at this; norm_num at this
        · omega
      have hm_sq : Squarefree m := ((Nat.squarefree_mul hcop).mp (hdm ▸ hsq)).2
      rcases ih m hm_lt hm_odd hm_sq with ⟨ih_tot, ih_div⟩
      have hphi_p : oddPhiTwo p = p - 2 := by
        unfold oddPhiTwo
        have hpf : p.primeFactors.filter (fun q => 3 ≤ q) = {p} := by
          rw [hp.primeFactors, Finset.filter_singleton, ite_true' hp3]
        rw [hpf, Finset.prod_singleton]
      have hphi_1 : oddPhiTwo 1 = 1 := by unfold oddPhiTwo; simp
      have htot_d : (Nat.totient d : ℝ) = ((p : ℝ) - 1) * (Nat.totient m : ℝ) := by
        rw [← hdm, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hoddPhi_d : (oddPhiTwo d : ℝ) = ((p : ℝ) - 2) * (oddPhiTwo m : ℝ) := by
        rw [← hdm, oddPhiTwo_mul_of_coprime hcop, hphi_p, Nat.cast_mul,
          Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
      have hdiv_p : p.divisors = {1, p} := hp.divisors
      have h1_ne_p : (1 : ℕ) ≠ p := hp.one_lt.ne
      constructor
      · have htot_eq : (Nat.totient (p * m) : ℝ) = ((p : ℝ) - 1) * (Nat.totient m : ℝ) := by
          rw [hdm]; exact htot_d
        rw [← hdm, htot_eq, divisors_mul_eq_image p m,
          Finset.sum_image (injOn_mul_divisors_of_coprime hcop)]
        have hfac :
            (∑ ab ∈ p.divisors ×ˢ m.divisors, (oddPhiTwo (ab.1 * ab.2) : ℝ)) =
              (∑ a ∈ p.divisors, (oddPhiTwo a : ℝ)) * (∑ b ∈ m.divisors, (oddPhiTwo b : ℝ)) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun ab hab => ?_
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          rw [oddPhiTwo_mul_of_coprime
            ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
              (Nat.dvd_of_mem_divisors hb)), Nat.cast_mul]
        rw [hfac, ← ih_tot, hdiv_p, Finset.sum_pair h1_ne_p, hphi_1, hphi_p,
          Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
        ring
      · have htot_eq : (Nat.totient (p * m) : ℝ) = ((p : ℝ) - 1) * (Nat.totient m : ℝ) := by
          rw [hdm]; exact htot_d
        have hodd_eq : (oddPhiTwo (p * m) : ℝ) = ((p : ℝ) - 2) * (oddPhiTwo m : ℝ) := by
          rw [hdm]; exact hoddPhi_d
        rw [← hdm, htot_eq, hodd_eq, divisors_mul_eq_image p m,
          Finset.sum_image (injOn_mul_divisors_of_coprime hcop)]
        have hfac :
            (∑ ab ∈ p.divisors ×ˢ m.divisors, (1 : ℝ) / (oddPhiTwo (ab.1 * ab.2) : ℝ)) =
              (∑ a ∈ p.divisors, (1 : ℝ) / (oddPhiTwo a : ℝ)) *
                (∑ b ∈ m.divisors, (1 : ℝ) / (oddPhiTwo b : ℝ)) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun ab hab => ?_
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          rw [oddPhiTwo_mul_of_coprime
            ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
              (Nat.dvd_of_mem_divisors hb)), Nat.cast_mul]
          ring
        rw [hfac, ← ih_div, hdiv_p, Finset.sum_pair h1_ne_p, hphi_1, hphi_p,
          Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
        have hpm2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          linarith
        have hodd_m_pos : (0 : ℝ) < (oddPhiTwo m : ℝ) := Nat.cast_pos.mpr (oddPhiTwo_pos m)
        field_simp [hpm2_pos.ne', hodd_m_pos.ne']
        ring

/-- Squarefree parity sign `(-1)^ω(d)` on `ℕ`. -/
def sqfreeSign (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

theorem sqfreeSign_one : sqfreeSign 1 = 1 := by
  unfold sqfreeSign; simp

theorem abs_sqfreeSign (d : ℕ) : |sqfreeSign d| = 1 := by
  unfold sqfreeSign; simp

theorem sqfreeSign_sq (d : ℕ) : (sqfreeSign d) ^ 2 = 1 := by
  rw [← sq_abs, abs_sqfreeSign, one_pow]

private lemma sqfreeSign_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    sqfreeSign (a * b) = sqfreeSign a * sqfreeSign b := by
  have _ := ha; have _ := hb
  unfold sqfreeSign
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
    pow_add]

private lemma sum_divisors_sqfreeSign_of_squarefree {q : ℕ} (hq1 : 1 ≤ q) (hsq : Squarefree q) :
    (∑ e ∈ q.divisors, sqfreeSign e) = if q = 1 then 1 else 0 := by
  induction q using Nat.strong_induction_on with
  | h q _ih =>
    by_cases h1 : q = 1
    · subst h1; simp [sqfreeSign_one]
    · rw [ite_false' h1]
      have hp : Nat.Prime q.minFac := Nat.minFac_prime h1
      set p := q.minFac
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      set m := q / p
      have hpm : p * m = q := Nat.mul_div_cancel' hp_dvd
      have hnot_pm : ¬ p ∣ m := by
        rintro ⟨k, hk⟩
        exact hp.not_isUnit (hsq p ⟨k, by rw [← hpm, hk]; ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
      have hq0 : q ≠ 0 := by omega
      have hm0 : m ≠ 0 := right_ne_zero_of_mul (hpm.symm ▸ hq0)
      rw [← hpm, divisors_mul_eq_image p m,
        Finset.sum_image (injOn_mul_divisors_of_coprime hcop)]
      have hfac :
          (∑ ab ∈ p.divisors ×ˢ m.divisors, sqfreeSign (ab.1 * ab.2)) =
            (∑ a ∈ p.divisors, sqfreeSign a) * (∑ b ∈ m.divisors, sqfreeSign b) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun ab hab => ?_
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        have ha0 : ab.1 ≠ 0 :=
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha) hp.pos).ne'
        have hb0 : ab.2 ≠ 0 :=
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hb) (Nat.pos_of_ne_zero hm0)).ne'
        exact sqfreeSign_mul_of_coprime ha0 hb0
          ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors hb))
      rw [hfac, hp.divisors, Finset.sum_pair hp.one_lt.ne, sqfreeSign_one]
      have hsp : sqfreeSign p = -1 := by
        unfold sqfreeSign; rw [hp.primeFactors, Finset.card_singleton, pow_one]
      rw [hsp]
      ring

/-- **Selberg's Optimal Switched Coordinate `ξ_d`** on `selbergOddSqfreeUpto R`. -/
noncomputable def selbergTriprimeXi (R d : ℕ) : ℝ :=
  if d ∈ selbergOddSqfreeUpto R then
    (sqfreeSign d * (Nat.totient d : ℝ) / selbergOddPhiTwoSum R) *
      ∑ r ∈ (selbergOddSqfreeUpto R).filter (fun r => d ∣ r),
        (1 : ℝ) / (oddPhiTwo r : ℝ)
  else 0

theorem selbergTriprimeXi_one {R : ℕ} (hR : 1 ≤ R) :
    selbergTriprimeXi R 1 = 1 := by
  have h1_mem : 1 ∈ selbergOddSqfreeUpto R :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, by norm_num, squarefree_one⟩
  unfold selbergTriprimeXi
  rw [ite_true' h1_mem, sqfreeSign_one, Nat.totient_one, Nat.cast_one, mul_one]
  have hfilt : (selbergOddSqfreeUpto R).filter (fun r => 1 ∣ r) = selbergOddSqfreeUpto R := by
    ext r; simp
  rw [hfilt]
  have hG_pos : 0 < selbergOddPhiTwoSum R := selbergOddPhiTwoSum_pos hR
  change (1 / selbergOddPhiTwoSum R) * selbergOddPhiTwoSum R = 1
  field_simp [hG_pos.ne']

/-- **Uniform `1`-Boundedness `|selbergTriprimeXi R d| ≤ 1`** for all `R ≥ 1` and all `d : ℕ`
(proved via the injective divisor-quotient map `(e, m) ↦ e * m ∈ selbergOddSqfreeUpto R`). -/
theorem abs_selbergTriprimeXi_le_one {R : ℕ} (hR : 1 ≤ R) (d : ℕ) :
    |selbergTriprimeXi R d| ≤ 1 := by
  by_cases hd : d ∈ selbergOddSqfreeUpto R
  · unfold selbergTriprimeXi
    rw [ite_true' hd]
    rcases Finset.mem_filter.mp hd with ⟨hd_icc, hd_odd, hd_sq⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdR⟩
    have hG_pos : 0 < selbergOddPhiTwoSum R := selbergOddPhiTwoSum_pos hR
    have hsum_nn : 0 ≤ ∑ r ∈ (selbergOddSqfreeUpto R).filter (fun r => d ∣ r),
        (1 : ℝ) / (oddPhiTwo r : ℝ) :=
      Finset.sum_nonneg fun r _ => by have := oddPhiTwo_pos r; positivity
    rw [abs_mul, abs_div, abs_mul, abs_sqfreeSign, one_mul,
      abs_of_nonneg (Nat.cast_nonneg d.totient), abs_of_pos hG_pos, abs_of_nonneg hsum_nn,
      div_mul_eq_mul_div, div_le_one hG_pos]
    -- Factor `r = d * m` with `m ∈ M_set`:
    let M_set := (selbergOddSqfreeUpto (R / d)).filter (fun m => Nat.Coprime d m)
    have hbij_r :
        (selbergOddSqfreeUpto R).filter (fun r => d ∣ r) = M_set.image (fun m => d * m) := by
      ext r
      simp only [M_set, selbergOddSqfreeUpto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hr1, hrR⟩, hr_odd, hr_sq⟩, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0; have : m = 0 := by omega
          subst this; simp at hr1
        have hm_le : m ≤ R / d := (Nat.le_div_iff_mul_le hd1).mpr (by linarith)
        have hm_odd : m % 2 = 1 := by
          rw [Nat.mul_mod] at hr_odd
          by_cases hm2 : m % 2 = 0
          · rw [hm2, mul_zero] at hr_odd; norm_num at hr_odd
          · omega
        have hcop_dm : Nat.Coprime d m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          let p := (Nat.gcd d m).minFac
          have hpr : Nat.Prime p := Nat.minFac_prime hne
          have hpd : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d m)
          have hpm : p ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d m)
          rcases hpd with ⟨a, ha⟩
          rcases hpm with ⟨b, hb⟩
          exact hpr.not_isUnit (hr_sq p ⟨a * b, by rw [ha, hb]; ring⟩)
        have hm_sq : Squarefree m := ((Nat.squarefree_mul hcop_dm).mp hr_sq).2
        exact ⟨m, ⟨⟨⟨hm1, hm_le⟩, hm_odd, hm_sq⟩, hcop_dm⟩, rfl⟩
      · rintro ⟨m, ⟨⟨⟨hm1, hm_le⟩, hm_odd, hm_sq⟩, hcop_dm⟩, rfl⟩
        have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm1
        have hdmR : d * m ≤ R := (Nat.mul_le_mul_left d hm_le).trans (Nat.mul_div_le R d)
        have hdm_odd : (d * m) % 2 = 1 := by rw [Nat.mul_mod, hd_odd, hm_odd]
        have hdm_sq : Squarefree (d * m) := (Nat.squarefree_mul hcop_dm).mpr ⟨hd_sq, hm_sq⟩
        exact ⟨⟨⟨hdm1, hdmR⟩, hdm_odd, hdm_sq⟩, dvd_mul_right d m⟩
    have hinj_dm : Set.InjOn (fun m : ℕ => d * m) ((M_set : Finset ℕ) : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd1 h
    rw [hbij_r, Finset.sum_image hinj_dm]
    have hpull_d :
        (∑ m ∈ M_set, (1 : ℝ) / (oddPhiTwo (d * m) : ℝ)) =
          ((1 : ℝ) / (oddPhiTwo d : ℝ)) * ∑ m ∈ M_set, (1 : ℝ) / (oddPhiTwo m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hcop := (Finset.mem_filter.mp hm).2
      rw [oddPhiTwo_mul_of_coprime hcop, Nat.cast_mul]
      ring
    rw [hpull_d, ← mul_assoc,
      show (Nat.totient d : ℝ) * ((1 : ℝ) / (oddPhiTwo d : ℝ)) =
        (Nat.totient d : ℝ) / (oddPhiTwo d : ℝ) by ring,
      (totient_and_div_oddPhiTwo_eq_sum_divisors hd_odd hd_sq).2]
    have hprod_sum :
        (∑ e ∈ d.divisors, (1 : ℝ) / (oddPhiTwo e : ℝ)) *
          (∑ m ∈ M_set, (1 : ℝ) / (oddPhiTwo m : ℝ)) =
        ∑ em ∈ d.divisors ×ˢ M_set, (1 : ℝ) / (oddPhiTwo (em.1 * em.2) : ℝ) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun em hem => ?_
      rcases Finset.mem_product.mp hem with ⟨he, hm⟩
      have hcop_em : Nat.Coprime em.1 em.2 :=
        ((Finset.mem_filter.mp hm).2).coprime_dvd_left (Nat.dvd_of_mem_divisors he)
      rw [oddPhiTwo_mul_of_coprime hcop_em, Nat.cast_mul]
      ring
    rw [hprod_sum]
    have hinj_em : Set.InjOn (fun em : ℕ × ℕ => em.1 * em.2)
        (((d.divisors ×ˢ M_set : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
      rintro ⟨e₁, m₁⟩ h₁ ⟨e₂, m₂⟩ h₂ heq
      dsimp only at heq
      rw [Finset.mem_coe] at h₁ h₂
      rcases Finset.mem_product.mp h₁ with ⟨he₁, hm₁⟩
      rcases Finset.mem_product.mp h₂ with ⟨he₂, hm₂⟩
      have he₁d := (Nat.mem_divisors.mp he₁).1
      have he₂d := (Nat.mem_divisors.mp he₂).1
      have hc₁ : Nat.Coprime e₁ m₂ := ((Finset.mem_filter.mp hm₂).2).coprime_dvd_left he₁d
      have hc₂ : Nat.Coprime e₂ m₁ := ((Finset.mem_filter.mp hm₁).2).coprime_dvd_left he₂d
      have he_eq : e₁ = e₂ := Nat.dvd_antisymm
        (hc₁.dvd_of_dvd_mul_right ⟨m₁, heq.symm⟩)
        (hc₂.dvd_of_dvd_mul_right ⟨m₂, heq⟩)
      subst he_eq
      have he_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he₁d hd1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left he_pos heq)
    have himg_em :
        (∑ n ∈ (d.divisors ×ˢ M_set).image (fun em => em.1 * em.2),
          (1 : ℝ) / (oddPhiTwo n : ℝ)) =
        ∑ em ∈ d.divisors ×ˢ M_set, (1 : ℝ) / (oddPhiTwo (em.1 * em.2) : ℝ) :=
      Finset.sum_image hinj_em
    rw [← himg_em]
    have hsub_em : (d.divisors ×ˢ M_set).image (fun em => em.1 * em.2) ⊆
        selbergOddSqfreeUpto R := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨⟨e, m⟩, hem, rfl⟩
      rcases Finset.mem_product.mp hem with ⟨he_div, hm_M⟩
      have hed : e ∣ d := (Nat.mem_divisors.mp he_div).1
      rcases Finset.mem_filter.mp hm_M with ⟨hm_S, hcop_dm⟩
      rcases Finset.mem_filter.mp hm_S with ⟨hm_icc, hm_odd, hm_sq⟩
      rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hm_le⟩
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hed hd1
      have hem1 : 1 ≤ e * m := Nat.mul_pos he1 hm1
      have hemR : e * m ≤ R :=
        (Nat.mul_le_mul (Nat.le_of_dvd hd1 hed) hm_le).trans (Nat.mul_div_le R d)
      have he_odd : e % 2 = 1 := by
        rcases hed with ⟨k, hk⟩
        have : (e * k) % 2 = 1 := hk ▸ hd_odd
        rw [Nat.mul_mod] at this
        by_cases he2 : e % 2 = 0
        · rw [he2, zero_mul] at this; norm_num at this
        · omega
      have hem_odd : (e * m) % 2 = 1 := by rw [Nat.mul_mod, he_odd, hm_odd]
      have he_sq : Squarefree e := hd_sq.squarefree_of_dvd hed
      have hcop_em : Nat.Coprime e m := hcop_dm.coprime_dvd_left hed
      have hem_sq : Squarefree (e * m) := (Nat.squarefree_mul hcop_em).mpr ⟨he_sq, hm_sq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hem1, hemR⟩, hem_odd, hem_sq⟩
    unfold selbergOddPhiTwoSum
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_em fun x _ _ => by
      have := oddPhiTwo_pos x; positivity
  · unfold selbergTriprimeXi
    rw [ite_false' hd, abs_zero]
    exact zero_le_one

/-- **Exact Möbius Diagonalization Identity for `selbergTriprimeXi`**:
For every `r₀ ∈ selbergOddSqfreeUpto R` (`1 ≤ R`),
`∑_{d ∈ selbergOddSqfreeUpto R, r₀ ∣ d} ξ_d / φ(d) = sqfreeSign r₀ / (oddPhiTwo r₀ * G(R))`. -/
theorem sum_selbergTriprimeXi_div_totient_of_dvd {R r₀ : ℕ} (hR : 1 ≤ R)
    (hr₀ : r₀ ∈ selbergOddSqfreeUpto R) :
    (∑ d ∈ (selbergOddSqfreeUpto R).filter (fun d => r₀ ∣ d),
      selbergTriprimeXi R d / (Nat.totient d : ℝ)) =
      sqfreeSign r₀ / ((oddPhiTwo r₀ : ℝ) * selbergOddPhiTwoSum R) := by
  have hG_pos : 0 < selbergOddPhiTwoSum R := selbergOddPhiTwoSum_pos hR
  rcases Finset.mem_filter.mp hr₀ with ⟨hr₀_icc, hr₀_odd, hr₀_sq⟩
  have hr₀1 : 1 ≤ r₀ := (Finset.mem_Icc.mp hr₀_icc).1
  have hpt : ∀ d ∈ (selbergOddSqfreeUpto R).filter (fun d => r₀ ∣ d),
      selbergTriprimeXi R d / (Nat.totient d : ℝ) =
        (1 / selbergOddPhiTwoSum R) *
          ∑ r ∈ selbergOddSqfreeUpto R,
            if d ∣ r then sqfreeSign d / (oddPhiTwo r : ℝ) else 0 := by
    intro d hd
    have hd_S : d ∈ selbergOddSqfreeUpto R := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_S).1).1
    have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    unfold selbergTriprimeXi
    rw [ite_true' hd_S]
    have hcancel :
        ((sqfreeSign d * (Nat.totient d : ℝ) / selbergOddPhiTwoSum R) *
          ∑ r ∈ (selbergOddSqfreeUpto R).filter (fun r => d ∣ r), (1 : ℝ) / (oddPhiTwo r : ℝ)) /
          (Nat.totient d : ℝ) =
        (1 / selbergOddPhiTwoSum R) *
          (sqfreeSign d *
            ∑ r ∈ (selbergOddSqfreeUpto R).filter (fun r => d ∣ r), (1 : ℝ) / (oddPhiTwo r : ℝ)) := by
      field_simp [hG_pos.ne', htot_pos.ne']
    rw [hcancel, Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
  -- Now evaluate inner sum over `d` for each `r ∈ selbergOddSqfreeUpto R`:
  have hinner : ∀ r ∈ selbergOddSqfreeUpto R,
      (∑ d ∈ (selbergOddSqfreeUpto R).filter (fun d => r₀ ∣ d),
        if d ∣ r then sqfreeSign d / (oddPhiTwo r : ℝ) else 0) =
      if r = r₀ then sqfreeSign r₀ / (oddPhiTwo r₀ : ℝ) else 0 := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_icc, hr_odd, hr_sq⟩
    rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrR⟩
    by_cases hr₀r : r₀ ∣ r
    · obtain ⟨q, hq_eq⟩ := hr₀r
      have hq1 : 1 ≤ q := by
        by_contra h0; have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq_eq; omega
      have hcop_rq : Nat.Coprime r₀ q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hpr : Nat.Prime (Nat.gcd r₀ q).minFac := Nat.minFac_prime hne
        set p := (Nat.gcd r₀ q).minFac
        have h1 : p ∣ r₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left r₀ q)
        have h2 : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right r₀ q)
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact hpr.not_isUnit (hr_sq p ⟨a * b, by rw [hq_eq, ha, hb]; ring⟩)
      have hq_sq : Squarefree q := ((Nat.squarefree_mul hcop_rq).mp (hq_eq ▸ hr_sq)).2
      rw [hq_eq, ← Finset.sum_filter]
      have hbij_d :
          ((selbergOddSqfreeUpto R).filter (fun d => r₀ ∣ d)).filter (fun d => d ∣ r₀ * q) =
            q.divisors.image (fun e => r₀ * e) := by
        ext d
        simp only [selbergOddSqfreeUpto, Finset.mem_filter, Finset.mem_Icc,
          Nat.mem_divisors, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, ⟨e, rfl⟩⟩, hdvd⟩
          exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left hr₀1).mp hdvd, by omega⟩, rfl⟩
        · rintro ⟨e, ⟨heq, _⟩, rfl⟩
          have her : r₀ * e ∣ r₀ * q := Nat.mul_dvd_mul_left r₀ heq
          have hre1 : 1 ≤ r₀ * e := Nat.mul_pos hr₀1 (Nat.pos_of_dvd_of_pos heq hq1)
          have hreR : r₀ * e ≤ R := (Nat.le_of_dvd (hq_eq ▸ hr1) her).trans (hq_eq ▸ hrR)
          have hre_odd : (r₀ * e) % 2 = 1 := by
            rcases her with ⟨k, hk⟩
            have : ((r₀ * e) * k) % 2 = 1 := hk ▸ (hq_eq ▸ hr_odd)
            rw [Nat.mul_mod] at this
            by_cases h2 : (r₀ * e) % 2 = 0
            · rw [h2, zero_mul] at this; norm_num at this
            · omega
          have hre_sq : Squarefree (r₀ * e) := (hq_eq ▸ hr_sq).squarefree_of_dvd her
          exact ⟨⟨⟨⟨hre1, hreR⟩, hre_odd, hre_sq⟩, dvd_mul_right r₀ e⟩, her⟩
      have hinj_re : Set.InjOn (fun e : ℕ => r₀ * e) ((q.divisors : Finset ℕ) : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr₀1 h
      rw [hbij_d, Finset.sum_image hinj_re]
      have hpull :
          (∑ e ∈ q.divisors, sqfreeSign (r₀ * e) / (oddPhiTwo (r₀ * q) : ℝ)) =
            (sqfreeSign r₀ / (oddPhiTwo (r₀ * q) : ℝ)) * ∑ e ∈ q.divisors, sqfreeSign e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have he0 : e ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hq1).ne'
        rw [sqfreeSign_mul_of_coprime (by omega) he0
          (hcop_rq.coprime_dvd_right (Nat.dvd_of_mem_divisors he))]
        ring
      rw [hpull, sum_divisors_sqfreeSign_of_squarefree hq1 hq_sq]
      by_cases hq_eq1 : q = 1
      · rw [hq_eq1]; simp
      · have hne : r₀ * q ≠ r₀ := by
          intro heq
          have : r₀ * q = r₀ * 1 := by simpa using heq
          exact hq_eq1 (Nat.eq_of_mul_eq_mul_left hr₀1 this)
        rw [ite_false' hq_eq1, ite_false' hne, mul_zero]
    · have hne : r ≠ r₀ := fun heq => hr₀r (heq ▸ dvd_rfl)
      rw [ite_false' hne]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hr₀d : r₀ ∣ d := (Finset.mem_filter.mp hd).2
      have hnot_dr : ¬ (d ∣ r) := fun hdr => hr₀r (hr₀d.trans hdr)
      rw [ite_false' hnot_dr]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (selbergOddSqfreeUpto R) r₀,
    ite_true' hr₀]
  ring

/-- **Selberg's Upper-Bound Switched Sieve Weight `λ^{Sel}_d = ∑_{lcm(d₁, d₂) = d} ξ_{d₁} ξ_{d₂}`**. -/
noncomputable def selbergTriprimeLambda (R d : ℕ) : ℝ :=
  ∑ d₁ ∈ (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ d),
    ∑ d₂ ∈ (selbergOddSqfreeUpto R).filter (fun d₂ => Nat.lcm d₁ d₂ = d),
      selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂

theorem selbergTriprimeLambda_support_props {R d : ℕ} (hne : selbergTriprimeLambda R d ≠ 0) :
    1 ≤ d ∧ d ≤ R ^ 2 ∧ d % 2 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ d → p ≤ R) := by
  unfold selbergTriprimeLambda at hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨d₁, hd₁_mem, hne₂⟩
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne₂ with ⟨d₂, hd₂_mem, _⟩
  rcases Finset.mem_filter.mp (Finset.mem_filter.mp hd₁_mem).1 with ⟨hd₁_icc, hd₁_odd, _⟩
  rcases Finset.mem_filter.mp (Finset.mem_filter.mp hd₂_mem).1 with ⟨hd₂_icc, hd₂_odd, _⟩
  have hlcm : Nat.lcm d₁ d₂ = d := (Finset.mem_filter.mp hd₂_mem).2
  rcases Finset.mem_Icc.mp hd₁_icc with ⟨hd₁_1, hd₁_R⟩
  rcases Finset.mem_Icc.mp hd₂_icc with ⟨hd₂_1, hd₂_R⟩
  have hd_dvd : d ∣ d₁ * d₂ := hlcm ▸ Nat.lcm_dvd_mul d₁ d₂
  have hmul1 : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁_1 hd₂_1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hmul1
  have hd_le : d ≤ R ^ 2 := by
    calc d ≤ d₁ * d₂ := Nat.le_of_dvd hmul1 hd_dvd
      _ ≤ R * R := Nat.mul_le_mul hd₁_R hd₂_R
      _ = R ^ 2 := (sq R).symm
  have hd_odd : d % 2 = 1 := by
    rcases hd_dvd with ⟨k, hk⟩
    have hmul_odd : (d₁ * d₂) % 2 = 1 := by rw [Nat.mul_mod, hd₁_odd, hd₂_odd]
    have : (d * k) % 2 = 1 := hk ▸ hmul_odd
    rw [Nat.mul_mod] at this
    by_cases hd2 : d % 2 = 0
    · rw [hd2, zero_mul] at this; norm_num at this
    · omega
  refine ⟨hd1, hd_le, hd_odd, fun p hp hpd => ?_⟩
  rcases hp.dvd_mul.mp (hpd.trans hd_dvd) with hp1 | hp2
  · exact (Nat.le_of_dvd hd₁_1 hp1).trans hd₁_R
  · exact (Nat.le_of_dvd hd₂_1 hp2).trans hd₂_R

/-- Divisor-square bound `|selbergTriprimeLambda R d| ≤ τ(d)^2` for all `R ≥ 1` and `d : ℕ`. -/
theorem abs_selbergTriprimeLambda_le_divisors_card_sq {R : ℕ} (hR : 1 ≤ R) (d : ℕ) :
    |selbergTriprimeLambda R d| ≤ (d.divisors.card : ℝ) ^ 2 := by
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : selbergTriprimeLambda R 0 = 0 := by
      by_contra hne
      have := (selbergTriprimeLambda_support_props hne).1
      omega
    simp [h0]
  · unfold selbergTriprimeLambda
    calc |∑ d₁ ∈ (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ d),
            ∑ d₂ ∈ (selbergOddSqfreeUpto R).filter (fun d₂ => Nat.lcm d₁ d₂ = d),
              selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂|
        ≤ ∑ d₁ ∈ (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ d),
            ∑ d₂ ∈ (selbergOddSqfreeUpto R).filter (fun d₂ => Nat.lcm d₁ d₂ = d),
              |selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _d₁ ∈ (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ d),
            ∑ _d₂ ∈ (selbergOddSqfreeUpto R).filter (fun d₂ => Nat.lcm _d₁ d₂ = d), (1 : ℝ) := by
          refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
          rw [abs_mul]
          calc |selbergTriprimeXi R d₁| * |selbergTriprimeXi R d₂|
              ≤ 1 * 1 := mul_le_mul (abs_selbergTriprimeXi_le_one hR d₁)
                (abs_selbergTriprimeXi_le_one hR d₂) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ ≤ ∑ _d₁ ∈ d.divisors, ∑ _d₂ ∈ d.divisors, (1 : ℝ) := by
          have hsub1 : (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ d) ⊆ d.divisors := by
            intro d₁ hd₁
            exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd₁).2, hd0⟩
          refine (Finset.sum_le_sum fun d₁ _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => zero_le_one)
          have hsub2 : (selbergOddSqfreeUpto R).filter (fun d₂ => Nat.lcm d₁ d₂ = d) ⊆
              d.divisors := by
            intro d₂ hd₂
            have hlcm : Nat.lcm d₁ d₂ = d := (Finset.mem_filter.mp hd₂).2
            exact Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right d₁ d₂, hd0⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => zero_le_one
      _ = (d.divisors.card : ℝ) ^ 2 := by
          simp [sq]

/-- Exact quadratic divisor-sum identity `∑_{d ≤ D_sw, d ∣ n} λ^{Sel}_d = (∑_{d₁ ∈ S_R, d₁ ∣ n} ξ_{d₁})^2`. -/
theorem sum_Icc_selbergTriprimeLambda_eq_sq {R D_sw n : ℕ}
    (hD : R ^ 2 ≤ D_sw) (_hn : 1 ≤ n) :
    (∑ d ∈ Finset.Icc 1 D_sw, if d ∣ n then selbergTriprimeLambda R d else 0) =
      (∑ d₁ ∈ (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ n),
        selbergTriprimeXi R d₁) ^ 2 := by
  let S := (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ n)
  rw [sq, Finset.sum_mul_sum]
  -- Partition `S ×ˢ S` by `d = Nat.lcm d₁ d₂ ∈ Finset.Icc 1 D_sw`:
  have hlcm_mem : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      Nat.lcm d₁ d₂ ∈ Finset.Icc 1 D_sw ∧ Nat.lcm d₁ d₂ ∣ n := by
    intro d₁ hd₁ d₂ hd₂
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).1 with ⟨h1_1, h1_R⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).1 with ⟨h2_1, h2_R⟩
    have hlcm_dvd_mul : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd_mul d₁ d₂
    have hmul_pos : 1 ≤ d₁ * d₂ := Nat.mul_pos h1_1 h2_1
    have hlcm1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_dvd_of_pos hlcm_dvd_mul hmul_pos
    have hlcm_le : Nat.lcm d₁ d₂ ≤ D_sw :=
      (Nat.le_of_dvd hmul_pos hlcm_dvd_mul).trans ((Nat.mul_le_mul h1_R h2_R).trans (by simpa [sq] using hD))
    exact ⟨Finset.mem_Icc.mpr ⟨hlcm1, hlcm_le⟩,
      Nat.lcm_dvd (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2⟩
  symm
  calc (∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂)
      = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          ∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => d ∣ n),
            if Nat.lcm d₁ d₂ = d then selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ else 0 := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
        rw [Finset.sum_ite_eq]
        rcases hlcm_mem d₁ hd₁ d₂ hd₂ with ⟨hm1, hm2⟩
        rw [ite_true' (Finset.mem_filter.mpr ⟨hm1, hm2⟩)]
    _ = ∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => d ∣ n),
          ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.lcm d₁ d₂ = d then selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ else 0 := by
        trans (∑ d₁ ∈ S, ∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => d ∣ n), ∑ d₂ ∈ S,
          if Nat.lcm d₁ d₂ = d then selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ else 0)
        · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => d ∣ n), selbergTriprimeLambda R d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdn : d ∣ n := (Finset.mem_filter.mp hd).2
        unfold selbergTriprimeLambda
        have hS1 : S.filter (fun d₁ => d₁ ∣ d) =
            (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ d) := by
          ext d₁
          simp only [S, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hdn⟩, h.2⟩⟩
        rw [← hS1]
        symm
        calc (∑ d₁ ∈ S.filter (fun d₁ => d₁ ∣ d),
                ∑ d₂ ∈ (selbergOddSqfreeUpto R).filter (fun d₂ => Nat.lcm d₁ d₂ = d),
                  selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂)
            = ∑ d₁ ∈ S.filter (fun d₁ => d₁ ∣ d),
                ∑ d₂ ∈ S, if Nat.lcm d₁ d₂ = d then
                  selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ else 0 := by
              refine Finset.sum_congr rfl fun d₁ _ => ?_
              rw [← Finset.sum_filter]
              congr 1
              ext d₂
              simp only [S, Finset.mem_filter]
              constructor
              · rintro ⟨h2, hlcm⟩
                exact ⟨⟨h2, hlcm ▸ (Nat.dvd_lcm_right d₁ d₂) |>.trans hdn⟩, hlcm⟩
              · rintro ⟨⟨h2, _⟩, hlcm⟩
                exact ⟨h2, hlcm⟩
          _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
                if Nat.lcm d₁ d₂ = d then
                  selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ else 0 := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun d₁ hd₁ hnot => ?_
              have hnot_dvd : ¬ (d₁ ∣ d) := fun h => hnot (Finset.mem_filter.mpr ⟨hd₁, h⟩)
              refine Finset.sum_eq_zero fun d₂ _ => ?_
              have hne_lcm : Nat.lcm d₁ d₂ ≠ d := fun hlcm =>
                hnot_dvd (hlcm ▸ Nat.dvd_lcm_left d₁ d₂)
              rw [ite_false' hne_lcm]
    _ = ∑ d ∈ Finset.Icc 1 D_sw, if d ∣ n then selbergTriprimeLambda R d else 0 := by
        rw [Finset.sum_filter]

theorem sum_Icc_selbergTriprimeLambda_nonneg {R D_sw : ℕ} (hD : R ^ 2 ≤ D_sw) :
    ∀ n : ℕ, 1 ≤ n →
      0 ≤ ∑ d ∈ Finset.Icc 1 D_sw, if d ∣ n then selbergTriprimeLambda R d else 0 := by
  intro n hn
  rw [sum_Icc_selbergTriprimeLambda_eq_sq hD hn]
  exact sq_nonneg _

theorem sum_Icc_selbergTriprimeLambda_ge_one_of_prime_gt {R D_sw : ℕ}
    (hR : 1 ≤ R) (hD : R ^ 2 ≤ D_sw) :
    ∀ p : ℕ, Nat.Prime p → R < p →
      1 ≤ ∑ d ∈ Finset.Icc 1 D_sw, if d ∣ p then selbergTriprimeLambda R d else 0 := by
  intro p hp hRp
  rw [sum_Icc_selbergTriprimeLambda_eq_sq hD hp.pos]
  have hset : (selbergOddSqfreeUpto R).filter (fun d₁ => d₁ ∣ p) = {1} := by
    ext d₁
    simp only [selbergOddSqfreeUpto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hd₁R⟩, _⟩, hdp⟩
      rcases hp.eq_one_or_self_of_dvd d₁ hdp with rfl | rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨⟨⟨le_rfl, hR⟩, by norm_num, squarefree_one⟩, one_dvd p⟩
  rw [hset, Finset.sum_singleton, selbergTriprimeXi_one hR, one_pow]

/-- **Exact Selberg Main-Term Identity `∑_{1 ≤ d ≤ D_sw} λ^{Sel}_d / φ(d) = 1 / G(R)`**
whenever `1 ≤ R` and `R^2 ≤ D_sw`. -/
theorem sum_Icc_selbergTriprimeLambda_div_totient_eq {R D_sw : ℕ}
    (hR : 1 ≤ R) (hD : R ^ 2 ≤ D_sw) :
    (∑ d ∈ Finset.Icc 1 D_sw, selbergTriprimeLambda R d / (Nat.totient d : ℝ)) =
      1 / selbergOddPhiTwoSum R := by
  let S := selbergOddSqfreeUpto R
  have hG_pos : 0 < selbergOddPhiTwoSum R := selbergOddPhiTwoSum_pos hR
  -- Regroup `∑_{d ≤ D_sw} λ^{Sel}_d / φ(d)` into `∑_{d₁ ∈ S} ∑_{d₂ ∈ S} ξ_{d₁} ξ_{d₂} / φ(lcm d₁ d₂)`:
  have hregroup :
      (∑ d ∈ Finset.Icc 1 D_sw, selbergTriprimeLambda R d / (Nat.totient d : ℝ)) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) /
            (Nat.totient (Nat.lcm d₁ d₂) : ℝ) := by
    symm
    calc (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) /
              (Nat.totient (Nat.lcm d₁ d₂) : ℝ))
        = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            ∑ d ∈ Finset.Icc 1 D_sw,
              if Nat.lcm d₁ d₂ = d then
                (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) / (Nat.totient d : ℝ)
              else 0 := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1 with ⟨h1_1, h1_R⟩
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1 with ⟨h2_1, h2_R⟩
          have hdvd_mul := Nat.lcm_dvd_mul d₁ d₂
          have hmul_pos := Nat.mul_pos h1_1 h2_1
          have hlcm_mem : Nat.lcm d₁ d₂ ∈ Finset.Icc 1 D_sw :=
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd_mul hmul_pos,
              (Nat.le_of_dvd hmul_pos hdvd_mul).trans
                ((Nat.mul_le_mul h1_R h2_R).trans (by simpa [sq] using hD))⟩
          rw [Finset.sum_ite_eq, ite_true' hlcm_mem]
      _ = ∑ d ∈ Finset.Icc 1 D_sw,
            ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if Nat.lcm d₁ d₂ = d then
                (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) / (Nat.totient d : ℝ)
              else 0 := by
          trans (∑ d₁ ∈ S, ∑ d ∈ Finset.Icc 1 D_sw, ∑ d₂ ∈ S,
            if Nat.lcm d₁ d₂ = d then
              (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) / (Nat.totient d : ℝ)
            else 0)
          · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 D_sw, selbergTriprimeLambda R d / (Nat.totient d : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold selbergTriprimeLambda
          rw [Finset.sum_div]
          symm
          calc (∑ d₁ ∈ S.filter (fun d₁ => d₁ ∣ d),
                  (∑ d₂ ∈ S.filter (fun d₂ => Nat.lcm d₁ d₂ = d),
                    selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) / (Nat.totient d : ℝ))
              = ∑ d₁ ∈ S.filter (fun d₁ => d₁ ∣ d),
                  ∑ d₂ ∈ S,
                    if Nat.lcm d₁ d₂ = d then
                      (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) / (Nat.totient d : ℝ)
                    else 0 := by
                refine Finset.sum_congr rfl fun d₁ _ => ?_
                rw [Finset.sum_div, ← Finset.sum_filter]
            _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
                  if Nat.lcm d₁ d₂ = d then
                    (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) / (Nat.totient d : ℝ)
                  else 0 := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun d₁ hd₁ hnot => ?_
                have hnot_dvd : ¬ (d₁ ∣ d) := fun h => hnot (Finset.mem_filter.mpr ⟨hd₁, h⟩)
                refine Finset.sum_eq_zero fun d₂ _ => ?_
                have hne : Nat.lcm d₁ d₂ ≠ d := fun hlcm =>
                  hnot_dvd (hlcm ▸ Nat.dvd_lcm_left d₁ d₂)
                rw [ite_false' hne]
  rw [hregroup]
  -- Expand `1 / φ(lcm d₁ d₂) = φ(gcd d₁ d₂) / (φ(d₁) * φ(d₂))` and `φ(gcd) = ∑_{r₀ ∣ gcd} oddPhiTwo r₀`:
  have hpt_lcm : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) /
        (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
      ∑ r₀ ∈ S,
        if r₀ ∣ d₁ ∧ r₀ ∣ d₂ then
          (oddPhiTwo r₀ : ℝ) *
            (selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) *
            (selbergTriprimeXi R d₂ / (Nat.totient d₂ : ℝ))
        else 0 := by
    intro d₁ hd₁ d₂ hd₂
    rcases Finset.mem_filter.mp hd₁ with ⟨hd₁_icc, hd₁_odd, hd₁_sq⟩
    rcases Finset.mem_filter.mp hd₂ with ⟨hd₂_icc, _, _⟩
    rcases Finset.mem_Icc.mp hd₁_icc with ⟨hd₁_1, hd₁_R⟩
    rcases Finset.mem_Icc.mp hd₂_icc with ⟨hd₂_1, _⟩
    set g := Nat.gcd d₁ d₂
    have hg_d₁ : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_d₁ hd₁_1
    have hg_odd : g % 2 = 1 := by
      rcases hg_d₁ with ⟨k, hk⟩
      have : (g * k) % 2 = 1 := hk ▸ hd₁_odd
      rw [Nat.mul_mod] at this
      by_cases hg2 : g % 2 = 0
      · rw [hg2, zero_mul] at this; norm_num at this
      · omega
    have hg_sq : Squarefree g := hd₁_sq.squarefree_of_dvd hg_d₁
    have htot_id : (Nat.totient g : ℝ) * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
        (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) := by
      set a := d₁ / g
      have hga : g * a = d₁ := Nat.mul_div_cancel' hg_d₁
      have hcop_ga : Nat.Coprime g a := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd g a).minFac
        have hpr : Nat.Prime p := Nat.minFac_prime hne
        have hpg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g a)
        have hpa : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g a)
        rcases hpg with ⟨u, hu⟩
        rcases hpa with ⟨v, hv⟩
        have hd₁_eq : d₁ = p * p * (u * v) := by
          calc d₁ = g * a := hga.symm
            _ = (p * u) * (p * v) := congrArg₂ (· * ·) hu hv
            _ = p * p * (u * v) := by ring
        exact hpr.not_isUnit (hd₁_sq p ⟨u * v, hd₁_eq⟩)
      have hcop_ad₂ : Nat.Coprime a d₂ := by
        have hcop_ab : Nat.Coprime a (d₂ / g) := Nat.coprime_div_gcd_div_gcd hg1
        have hd₂_eq : g * (d₂ / g) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
        rw [← hd₂_eq]
        exact hcop_ga.symm.mul_right hcop_ab
      have hlcm_eq : Nat.lcm d₁ d₂ = a * d₂ := by
        apply Nat.eq_of_mul_eq_mul_left hg1
        rw [Nat.gcd_mul_lcm d₁ d₂, ← mul_assoc, hga]
      have hnat_id : Nat.totient g * Nat.totient (Nat.lcm d₁ d₂) =
          Nat.totient d₁ * Nat.totient d₂ := by
        rw [hlcm_eq, Nat.totient_mul hcop_ad₂, ← mul_assoc, ← Nat.totient_mul hcop_ga, hga]
      exact_mod_cast hnat_id
    have htot1_pos : (0 : ℝ) < (Nat.totient d₁ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd₁_1)
    have htot2_pos : (0 : ℝ) < (Nat.totient d₂ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd₂_1)
    have hlcm1 : 1 ≤ Nat.lcm d₁ d₂ :=
      Nat.pos_of_dvd_of_pos (Nat.lcm_dvd_mul d₁ d₂) (Nat.mul_pos hd₁_1 hd₂_1)
    have htot_lcm_pos : (0 : ℝ) < (Nat.totient (Nat.lcm d₁ d₂) : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hlcm1)
    have hfrac :
        (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) /
          (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
        (Nat.totient g : ℝ) *
          (selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) *
          (selbergTriprimeXi R d₂ / (Nat.totient d₂ : ℝ)) := by
      field_simp [htot1_pos.ne', htot2_pos.ne', htot_lcm_pos.ne']
      calc selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ * (Nat.totient d₁ : ℝ) *
              (Nat.totient d₂ : ℝ)
          = selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ *
              ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ)) := by ring
        _ = selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ *
              ((Nat.totient g : ℝ) * (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) := by rw [← htot_id]
        _ = selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂ *
              (Nat.totient (Nat.lcm d₁ d₂) : ℝ) * (Nat.totient g : ℝ) := by ring
    rw [hfrac, (totient_and_div_oddPhiTwo_eq_sum_divisors hg_odd hg_sq).1]
    have hdiv_g : g.divisors = S.filter (fun r₀ => r₀ ∣ d₁ ∧ r₀ ∣ d₂) := by
      ext r₀
      simp only [S, selbergOddSqfreeUpto, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hrg, _⟩
        have hrd₁ : r₀ ∣ d₁ := hrg.trans hg_d₁
        have hrd₂ : r₀ ∣ d₂ := hrg.trans (Nat.gcd_dvd_right d₁ d₂)
        have hr1 : 1 ≤ r₀ := Nat.pos_of_dvd_of_pos hrd₁ hd₁_1
        have hrR : r₀ ≤ R := (Nat.le_of_dvd hd₁_1 hrd₁).trans hd₁_R
        have hr_odd : r₀ % 2 = 1 := by
          rcases hrg with ⟨k, hk⟩
          have : (r₀ * k) % 2 = 1 := hk ▸ hg_odd
          rw [Nat.mul_mod] at this
          by_cases hr2 : r₀ % 2 = 0
          · rw [hr2, zero_mul] at this; norm_num at this
          · omega
        exact ⟨⟨⟨hr1, hrR⟩, hr_odd, hg_sq.squarefree_of_dvd hrg⟩, hrd₁, hrd₂⟩
      · rintro ⟨_, hrd₁, hrd₂⟩
        exact ⟨Nat.dvd_gcd hrd₁ hrd₂, by omega⟩
    rw [hdiv_g, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
  have hsum_lcm :
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) /
          (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) =
      ∑ r₀ ∈ S,
        (oddPhiTwo r₀ : ℝ) *
          (∑ d₁ ∈ S.filter (fun d₁ => r₀ ∣ d₁),
            selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) ^ 2 := by
    calc (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (selbergTriprimeXi R d₁ * selbergTriprimeXi R d₂) /
              (Nat.totient (Nat.lcm d₁ d₂) : ℝ))
        = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ r₀ ∈ S,
            if r₀ ∣ d₁ ∧ r₀ ∣ d₂ then
              (oddPhiTwo r₀ : ℝ) *
                (selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) *
                (selbergTriprimeXi R d₂ / (Nat.totient d₂ : ℝ))
            else 0 :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
            hpt_lcm d₁ hd₁ d₂ hd₂
      _ = ∑ r₀ ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if r₀ ∣ d₁ ∧ r₀ ∣ d₂ then
              (oddPhiTwo r₀ : ℝ) *
                (selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) *
                (selbergTriprimeXi R d₂ / (Nat.totient d₂ : ℝ))
            else 0 := by
          trans (∑ d₁ ∈ S, ∑ r₀ ∈ S, ∑ d₂ ∈ S,
            if r₀ ∣ d₁ ∧ r₀ ∣ d₂ then
              (oddPhiTwo r₀ : ℝ) *
                (selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) *
                (selbergTriprimeXi R d₂ / (Nat.totient d₂ : ℝ))
            else 0)
          · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ r₀ ∈ S,
            (oddPhiTwo r₀ : ℝ) *
              (∑ d₁ ∈ S.filter (fun d₁ => r₀ ∣ d₁),
                selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun r₀ _ => ?_
          rw [sq, Finset.sum_mul_sum]
          simp_rw [Finset.sum_filter]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          by_cases h1 : r₀ ∣ d₁
          · rw [ite_true' h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h2 : r₀ ∣ d₂
            · rw [ite_true' ⟨h1, h2⟩, ite_true' h2]; ring
            · rw [ite_false' (fun h => h2 h.2), ite_false' h2, mul_zero]
          · rw [ite_false' h1, mul_zero]
            refine Finset.sum_eq_zero fun d₂ _ => ?_
            rw [ite_false' (fun h => h1 h.1)]
  rw [hsum_lcm]
  have hdiag :
      (∑ r₀ ∈ S,
        (oddPhiTwo r₀ : ℝ) *
          (∑ d₁ ∈ S.filter (fun d₁ => r₀ ∣ d₁),
            selbergTriprimeXi R d₁ / (Nat.totient d₁ : ℝ)) ^ 2) =
      (1 / (selbergOddPhiTwoSum R) ^ 2) *
        ∑ r₀ ∈ S, (1 : ℝ) / (oddPhiTwo r₀ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
    rw [sum_selbergTriprimeXi_div_totient_of_dvd hR hr₀, div_pow, sqfreeSign_sq]
    have hphi_pos : (0 : ℝ) < (oddPhiTwo r₀ : ℝ) := Nat.cast_pos.mpr (oddPhiTwo_pos r₀)
    field_simp [hphi_pos.ne', hG_pos.ne']
  rw [hdiag]
  change (1 / (selbergOddPhiTwoSum R) ^ 2) * selbergOddPhiTwoSum R = 1 / selbergOddPhiTwoSum R
  field_simp [hG_pos.ne']

/-- **Universal Harmonic Divisor-Power Bound `∑_{1 ≤ d ≤ Q} τ(d)^k / d ≤ (1 + log Q)^(2^k)`**
for all `k : ℕ` and `Q ≥ 1` (with leading constant `1`). -/
theorem sum_Icc_divisors_card_pow_div_self_le (k : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ k) / (d : ℝ)) ≤
      (1 + Real.log (Q : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_div]
    -- Standard harmonic bound `∑_{1 ≤ d ≤ Q} 1 / d ≤ 1 + log Q` by induction on `Q`:
    obtain ⟨M, rfl⟩ : ∃ M, Q = 1 + M := ⟨Q - 1, by omega⟩
    induction M with
    | zero => simp
    | succ m ihm =>
      have hsplit : Finset.Icc 1 (1 + (m + 1)) =
          insert (1 + (m + 1)) (Finset.Icc 1 (1 + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm_step : ((1 + (m + 1) : ℕ) : ℝ)⁻¹ ≤
          Real.log (((1 + (m + 1) : ℕ) : ℝ)) - Real.log (((1 + m : ℕ) : ℝ)) := by
        set a : ℝ := ((1 + m : ℕ) : ℝ)
        have ha_pos : 0 < a := by dsimp [a]; positivity
        have ha1_eq : ((1 + (m + 1) : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
        rw [ha1_eq]
        have ha1_pos : 0 < a + 1 := by linarith
        have h1 : Real.log (a / (a + 1)) ≤ a / (a + 1) - 1 := by
          rw [Real.log_le_iff_le_exp (div_pos ha_pos ha1_pos)]
          linarith [Real.add_one_le_exp (a / (a + 1) - 1)]
        have h2 : a / (a + 1) - 1 = -((a + 1)⁻¹) := by
          field_simp [ha1_pos.ne']; ring
        rw [h2, Real.log_div ha_pos.ne' ha1_pos.ne'] at h1
        linarith
      linarith [ihm (by omega)]
  | succ k ih =>
    have htau_mul : ∀ a m : ℕ, (a * m).divisors.card ≤ a.divisors.card * m.divisors.card := by
      intro a m
      rw [divisors_mul_eq_image a m]
      exact Finset.card_image_le.trans (by simp [Finset.card_product])
    calc (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ (k + 1)) / (d : ℝ))
        = ∑ d ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.Icc 1 Q).filter (fun a => a ∣ d),
              ((d.divisors.card : ℝ) ^ k) / (d : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdQ⟩
          have hdiv_eq : (Finset.Icc 1 Q).filter (fun a => a ∣ d) = d.divisors := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨fun h => ⟨h.2, by omega⟩,
              fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hd1, (Nat.le_of_dvd hd1 h.1).trans hdQ⟩, h.1⟩⟩
          rw [hdiv_eq, Finset.sum_const, nsmul_eq_mul, pow_succ']
          ring
      _ = ∑ a ∈ Finset.Icc 1 Q,
            ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => a ∣ d),
              ((d.divisors.card : ℝ) ^ k) / (d : ℝ) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
      _ ≤ ∑ a ∈ Finset.Icc 1 Q,
            (((a.divisors.card : ℝ) ^ k) / (a : ℝ)) *
              ∑ m ∈ Finset.Icc 1 Q, ((m.divisors.card : ℝ) ^ k) / (m : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
          have hbij :
              (Finset.Icc 1 Q).filter (fun d => a ∣ d) =
                (Finset.Icc 1 (Q / a)).image (fun m => a * m) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
            constructor
            · rintro ⟨⟨hd1, hdQ⟩, ⟨m, rfl⟩⟩
              have hm1 : 1 ≤ m := by
                by_contra h0; have : m = 0 := by omega
                subst this; simp at hd1
              exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le ha1).mpr (by linarith)⟩, rfl⟩
            · rintro ⟨m, ⟨hm1, hmle⟩, rfl⟩
              exact ⟨⟨Nat.mul_pos ha1 hm1,
                (Nat.mul_le_mul_left a hmle).trans (Nat.mul_div_le Q a)⟩, dvd_mul_right a m⟩
          have hinj : Set.InjOn (fun m : ℕ => a * m) ((Finset.Icc 1 (Q / a) : Finset ℕ) : Set ℕ) :=
            fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha1 h
          rw [hbij, Finset.sum_image hinj, Finset.mul_sum]
          have hsub : Finset.Icc 1 (Q / a) ⊆ Finset.Icc 1 Q :=
            Finset.Icc_subset_Icc_right (Nat.div_le_self Q a)
          refine (Finset.sum_le_sum fun m hm => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hcard_le : (((a * m).divisors.card : ℝ) ^ k) ≤
              ((a.divisors.card : ℝ) ^ k) * ((m.divisors.card : ℝ) ^ k) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast htau_mul a m) k
          have ham_pos : (0 : ℝ) < ((a * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha1 hm1)
          calc (((a * m).divisors.card : ℝ) ^ k) / ((a * m : ℕ) : ℝ)
              ≤ (((a.divisors.card : ℝ) ^ k) * ((m.divisors.card : ℝ) ^ k)) /
                  ((a * m : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hcard_le ham_pos.le
            _ = (((a.divisors.card : ℝ) ^ k) / (a : ℝ)) *
                  (((m.divisors.card : ℝ) ^ k) / (m : ℝ)) := by
                rw [Nat.cast_mul]; ring
      _ = (∑ a ∈ Finset.Icc 1 Q, ((a.divisors.card : ℝ) ^ k) / (a : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul, sq]
      _ ≤ ((1 + Real.log (Q : ℝ)) ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ih 2
      _ = (1 + Real.log (Q : ℝ)) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]

/-! ## Part 2B: Cauchy–Schwarz Transfer of `MotohashiPrimeBoundedConvolutionBV 116`, Unconditional
`WeakPNT` Ordered-Triprime Asymptotic Upper Bound, and Complete Discharge of `E_switch_main = 0`
at `C₂ = twinPrimeConstantC2` -/

/-- Whenever `1 ≤ z`, `1 ≤ d`, and every prime factor of `d` is strictly below `z`, the short-prime
`1 / φ(d)` main term on box `b` equals `(1 / φ(d)) * (triprimeShortPrimeBoxTriples z N b).card`. -/
theorem triprimeShortPrimeMainTerm_eq_inv_totient_mul_card
    {z N b d : ℕ} (hz : 1 ≤ z) (_hd1 : 1 ≤ d)
    (hsm : ∀ p : ℕ, Nat.Prime p → p ∣ d → p < z) :
    triprimeShortPrimeMainTerm z N b d =
      (1 / (Nat.totient d : ℝ)) * ((triprimeShortPrimeBoxTriples z N b).card : ℝ) := by
  by_cases hlt : triQ₂ N b < z
  · rw [triprimeShortPrimeMainTerm_eq_zero_of_lt hz hlt d,
      triprimeShortPrimeBoxTriples_eq_empty_of_lt hz hlt]
    simp
  · have hz_le_Q₂ : z ≤ triQ₂ N b := not_lt.mp hlt
    have hq_filt :
        (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
          (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d) =
        (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter Nat.Prime := by
      refine Finset.filter_congr fun q₁ hq₁ => ?_
      have hlo : z - 1 < q₁ :=
        lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hq₁).1
      have hzq₁ : z ≤ q₁ := by omega
      refine ⟨fun h => h.1, fun hpr => ⟨hpr, ?_⟩⟩
      exact hpr.coprime_iff_not_dvd.mpr fun hdvd => Nat.not_lt.mpr hzq₁ (hsm q₁ hpr hdvd)
    have hm_sum :
        (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
          triprimeUpperSemiprimeCoeff N b m₂₃) =
        ∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
          triprimeUpperSemiprimeCoeff N b m₂₃ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m₂₃ hm₂₃ hnot => ?_
      have hncop : ¬ Nat.Coprime m₂₃ d := fun hc => hnot (Finset.mem_filter.mpr ⟨hm₂₃, hc⟩)
      unfold triprimeUpperSemiprimeCoeff
      dsimp only
      suffices hemp :
          (((Finset.Icc 2 (N + 2)).filter Nat.Prime ×ˢ
              (Finset.Icc 2 (N + 2)).filter Nat.Prime).filter
            (fun pq => triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m₂₃)) = ∅ by
        simp [hemp]
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨q₂, q₃⟩ hpq ⟨hQ₂_le, hq₂₃, hmul⟩
      rcases Finset.mem_product.mp hpq with ⟨hq₂_f, hq₃_f⟩
      have hq₂_pr : Nat.Prime q₂ := (Finset.mem_filter.mp hq₂_f).2
      have hq₃_pr : Nat.Prime q₃ := (Finset.mem_filter.mp hq₃_f).2
      have hcop₂ : Nat.Coprime q₂ d :=
        hq₂_pr.coprime_iff_not_dvd.mpr fun hd =>
          Nat.not_lt.mpr (hz_le_Q₂.trans hQ₂_le) (hsm q₂ hq₂_pr hd)
      have hcop₃ : Nat.Coprime q₃ d :=
        hq₃_pr.coprime_iff_not_dvd.mpr fun hd =>
          Nat.not_lt.mpr ((hz_le_Q₂.trans hQ₂_le).trans hq₂₃) (hsm q₃ hq₃_pr hd)
      exact hncop (hmul ▸ hcop₂.mul_left hcop₃)
    have hcard_eq :
        ((triprimeShortPrimeBoxTriples z N b).card : ℝ) =
          (∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
            triprimeUpperSemiprimeCoeff N b m₂₃) *
          ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
            Nat.Prime).card : ℕ) : ℝ) := by
      have h1 := triprimeShortPrimeBoxTriples_dvd_card_eq_decoupledBilinear z N b 1
      simp only [one_dvd, and_true, Finset.filter_true] at h1
      rw [h1, ← Finset.sum_mul]
    unfold triprimeShortPrimeMainTerm
    rw [hq_filt, hm_sum, hcard_eq, mul_assoc]

/-- **Exact Closed-Form Identity for the Selberg Switched Triprime Main Term**:
Whenever `1 ≤ R < z` and `R ^ 2 ≤ D_sw`, summing `selbergTriprimeLambda R d` against
`triprimeShortPrimeMainTerm z N b d` across `d ∈ [1, D_sw]` and `b ∈ S_box` yields
`(1 / selbergOddPhiTwoSum R) * ∑ b ∈ S_box, (triprimeShortPrimeBoxTriples z N b).card`. -/
theorem sum_selbergTriprimeLambda_mul_shortPrimeMainTerm_eq
    {z N R D_sw : ℕ} (hR : 1 ≤ R) (hRz : R < z) (hD : R ^ 2 ≤ D_sw)
    (S_box : Finset ℕ) :
    (∑ d ∈ Finset.Icc 1 D_sw,
      selbergTriprimeLambda R d *
        ∑ b ∈ S_box, triprimeShortPrimeMainTerm z N b d) =
      (1 / selbergOddPhiTwoSum R) *
        ∑ b ∈ S_box, ((triprimeShortPrimeBoxTriples z N b).card : ℝ) := by
  have hz1 : 1 ≤ z := by omega
  have hcongr :
      (∑ d ∈ Finset.Icc 1 D_sw,
        selbergTriprimeLambda R d *
          ∑ b ∈ S_box, triprimeShortPrimeMainTerm z N b d) =
      ∑ d ∈ Finset.Icc 1 D_sw,
        (selbergTriprimeLambda R d / (Nat.totient d : ℝ)) *
          ∑ b ∈ S_box, ((triprimeShortPrimeBoxTriples z N b).card : ℝ) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h0 : selbergTriprimeLambda R d = 0
    · simp [h0]
    · rcases selbergTriprimeLambda_support_props h0 with ⟨hd1, _, _, hsmR⟩
      have hsm_z : ∀ p : ℕ, Nat.Prime p → p ∣ d → p < z :=
        fun p hp hpd => lt_of_le_of_lt (hsmR p hp hpd) hRz
      have hb_sum :
          (∑ b ∈ S_box, triprimeShortPrimeMainTerm z N b d) =
            (1 / (Nat.totient d : ℝ)) *
              ∑ b ∈ S_box, ((triprimeShortPrimeBoxTriples z N b).card : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ =>
          triprimeShortPrimeMainTerm_eq_inv_totient_mul_card hz1 hd1 hsm_z
      rw [hb_sum]; ring
  rw [hcongr, ← Finset.sum_mul, sum_Icc_selbergTriprimeLambda_div_totient_eq hR hD]

private lemma mem_triprimeShortPrimeBoxTriples_basic
    {z N b : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ triprimeShortPrimeBoxTriples z N b) :
    Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      1 ≤ t.1 * t.2.1 * t.2.2 ∧
      t.1 * t.2.1 * t.2.2 ≤ triQ₂ N b * triL₂ N b ∧
      t.1 ∈ Finset.Ioc (triQ₁ N b) (triQ₂ N b) ∧
      t.2.1 * t.2.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) := by
  unfold triprimeShortPrimeBoxTriples at ht
  rcases Finset.mem_image.mp ht with ⟨⟨q₁, ⟨q₂, q₃⟩⟩, hprod, rfl⟩
  rcases Finset.mem_product.mp hprod with ⟨hq₁_f, hpq_f⟩
  rcases Finset.mem_filter.mp hq₁_f with ⟨hq₁_ioc, hq₁_pr⟩
  rcases Finset.mem_Ioc.mp hq₁_ioc with ⟨hq₁_lo, hq₁_hi⟩
  rcases Finset.mem_filter.mp hpq_f with ⟨hpq_prod, hm_ioc, hQ₂_le_q₂, hq₂₃⟩
  rcases Finset.mem_product.mp hpq_prod with ⟨hq₂_f, hq₃_f⟩
  have hq₂_pr : Nat.Prime q₂ := (Finset.mem_filter.mp hq₂_f).2
  have hq₃_pr : Nat.Prime q₃ := (Finset.mem_filter.mp hq₃_f).2
  have hQ₁_lt : triQ₁ N b < q₁ := lt_of_le_of_lt (le_max_right _ _) hq₁_lo
  have hm_hi : q₂ * q₃ ≤ triL₂ N b := (Finset.mem_Ioc.mp hm_ioc).2
  have hpos : 1 ≤ q₁ * q₂ * q₃ :=
    Nat.mul_pos (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos) hq₃_pr.pos
  have hprod_hi : q₁ * q₂ * q₃ ≤ triQ₂ N b * triL₂ N b := by
    calc q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
      _ ≤ triQ₂ N b * triL₂ N b := Nat.mul_le_mul hq₁_hi hm_hi
  exact ⟨hq₁_pr, hq₂_pr, hq₃_pr, hq₁_hi.trans hQ₂_le_q₂, hq₂₃, hpos, hprod_hi,
    Finset.mem_Ioc.mpr ⟨hQ₁_lt, hq₁_hi⟩, hm_ioc⟩

/-- **Pointwise Divisor-Majorized Trivial Bound on `triprimeShortPrimeDiscrepancy`**:
For every `1 ≤ d ≤ triQ₂ N b * triL₂ N b`,
`|triprimeShortPrimeDiscrepancy z N b d| ≤ 4 * τ(d) * (triQ₂ N b * triL₂ N b) / d`. -/
theorem abs_triprimeShortPrimeDiscrepancy_le_four_mul_divisors_card
    {z N b d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ triQ₂ N b * triL₂ N b) :
    |triprimeShortPrimeDiscrepancy z N b d| ≤
      4 * (d.divisors.card : ℝ) * ((triQ₂ N b * triL₂ N b : ℕ) : ℝ) / (d : ℝ) := by
  let X_b : ℕ := triQ₂ N b * triL₂ N b
  let A_set := (triprimeShortPrimeBoxTriples z N b).filter
    (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))
  have hA_eq :
      (∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
        triprimeUpperSemiprimeCoeff N b m₂₃ *
          ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
            (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * m₂₃ - 2))).card : ℕ) : ℝ)) =
      (A_set.card : ℝ) :=
    (triprimeShortPrimeBoxTriples_dvd_card_eq_decoupledBilinear z N b d).symm
  -- `prodMap` is injective on `A_set` into `(Icc 1 X_b).filter (fun n => d ∣ (n - 2))`:
  let prodMap : ℕ × ℕ × ℕ → ℕ := fun t => t.1 * t.2.1 * t.2.2
  have hinj : Set.InjOn prodMap (A_set : Set (ℕ × ℕ × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases mem_triprimeShortPrimeBoxTriples_basic (Finset.mem_filter.mp ht₁).1 with
      ⟨hq₁, hq₂, hq₃, hq₁₂, hq₂₃, _, _, _, _⟩
    rcases mem_triprimeShortPrimeBoxTriples_basic (Finset.mem_filter.mp ht₂).1 with
      ⟨hp₁, hp₂, hp₃, hp₁₂, hp₂₃, _, _, _, _⟩
    rcases ordered_triprime_unique hq₁ hq₂ hq₃ hq₁₂ hq₂₃ hp₁ hp₂ hp₃ hp₁₂ hp₂₃ heq with
      ⟨h1, h2, h3⟩
    rcases t₁ with ⟨a₁, a₂, a₃⟩; rcases t₂ with ⟨c₁, c₂, c₃⟩
    dsimp at h1 h2 h3; subst h1 h2 h3; rfl
  let I_d := (Finset.Icc 1 X_b).filter (fun n => d ∣ (n - 2))
  have himg : A_set.image prodMap ⊆ I_d := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    rcases Finset.mem_filter.mp ht with ⟨ht_box, hdvd⟩
    rcases mem_triprimeShortPrimeBoxTriples_basic ht_box with ⟨_, _, _, _, _, hpos, hle, _, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hdvd⟩
  have hId_le : I_d.card ≤ 2 + X_b / d := by
    let I_lo := Finset.Icc 1 2
    let I_hi := (Finset.Icc 3 X_b).filter (fun n => d ∣ (n - 2))
    have hsub_u : I_d ⊆ I_lo ∪ I_hi := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_icc, hdvd⟩
      rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnX⟩
      by_cases hle2 : n ≤ 2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hn1, hle2⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hnX⟩, hdvd⟩))
    have hhi_le : I_hi.card ≤ X_b / d := by
      let qMap : ℕ → ℕ := fun n => (n - 2) / d
      have hq_inj : Set.InjOn qMap (I_hi : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hq
        rcases Finset.mem_filter.mp hn₁ with ⟨h1_icc, hd₁⟩
        rcases Finset.mem_filter.mp hn₂ with ⟨h2_icc, hd₂⟩
        have hn₁_3 : 3 ≤ n₁ := (Finset.mem_Icc.mp h1_icc).1
        have hn₂_3 : 3 ≤ n₂ := (Finset.mem_Icc.mp h2_icc).1
        have heq₁ : d * ((n₁ - 2) / d) = n₁ - 2 := Nat.mul_div_cancel' hd₁
        have heq₂ : d * ((n₂ - 2) / d) = n₂ - 2 := Nat.mul_div_cancel' hd₂
        have : n₁ - 2 = n₂ - 2 := by dsimp [qMap] at hq; rw [← heq₁, hq, heq₂]
        omega
      have hq_img : I_hi.image qMap ⊆ Finset.Icc 1 (X_b / d) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hn_icc, hdvd⟩
        rcases Finset.mem_Icc.mp hn_icc with ⟨hn3, hnX⟩
        have hpos_sub : 1 ≤ n - 2 := by omega
        have hd_le : d ≤ n - 2 := Nat.le_of_dvd hpos_sub hdvd
        exact Finset.mem_Icc.mpr
          ⟨(Nat.le_div_iff_mul_le hd1).mpr (by linarith),
           Nat.div_le_div_right (by omega : n - 2 ≤ X_b)⟩
      calc I_hi.card = (I_hi.image qMap).card := (Finset.card_image_of_injOn hq_inj).symm
        _ ≤ (Finset.Icc 1 (X_b / d)).card := Finset.card_le_card hq_img
        _ = X_b / d := by simp
    have hlo_card : I_lo.card = 2 := by decide
    calc I_d.card ≤ (I_lo ∪ I_hi).card := Finset.card_le_card hsub_u
      _ ≤ I_lo.card + I_hi.card := Finset.card_union_le _ _
      _ ≤ 2 + X_b / d := by omega
  have htau1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    have : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hA_le : (A_set.card : ℝ) ≤ 3 * (d.divisors.card : ℝ) * (X_b : ℝ) / (d : ℝ) := by
    have hcard_nat : A_set.card ≤ 2 + X_b / d := by
      calc A_set.card = (A_set.image prodMap).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ I_d.card := Finset.card_le_card himg
        _ ≤ 2 + X_b / d := hId_le
    have hdiv_le : ((X_b / d : ℕ) : ℝ) ≤ (X_b : ℝ) / (d : ℝ) := Nat.cast_div_le
    have h2_le : (2 : ℝ) ≤ 2 * ((X_b : ℝ) / (d : ℝ)) := by
      have hd_le_X : (d : ℝ) ≤ (X_b : ℝ) := Nat.cast_le.mpr hdX
      have : (1 : ℝ) ≤ (X_b : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hd_le_X
      linarith
    have hcard_r : (A_set.card : ℝ) ≤ 2 + ((X_b / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    have h3 : (A_set.card : ℝ) ≤ 3 * (X_b : ℝ) / (d : ℝ) := by
      rw [mul_div_assoc]; linarith
    calc (A_set.card : ℝ) ≤ 3 * (X_b : ℝ) / (d : ℝ) := h3
      _ = (3 * 1) * ((X_b : ℝ) / (d : ℝ)) := by ring
      _ ≤ (3 * (d.divisors.card : ℝ)) * ((X_b : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 3 * (d.divisors.card : ℝ) * (X_b : ℝ) / (d : ℝ) := by ring
  -- Bound `B = triprimeShortPrimeMainTerm z N b d ≤ τ(d) * X_b / d`:
  have hB_nn : 0 ≤ triprimeShortPrimeMainTerm z N b d := by
    unfold triprimeShortPrimeMainTerm
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun m _ => (triprimeUpperSemiprimeCoeff_bounds N b m).1
  have hB_le : triprimeShortPrimeMainTerm z N b d ≤
      (d.divisors.card : ℝ) * (X_b : ℝ) / (d : ℝ) := by
    unfold triprimeShortPrimeMainTerm
    have hm_le :
        (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
          triprimeUpperSemiprimeCoeff N b m₂₃) ≤ (triL₂ N b : ℝ) := by
      have h1 :
          (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
            triprimeUpperSemiprimeCoeff N b m₂₃) ≤
          ∑ _m₂₃ ∈ Finset.Ioc 0 (triL₂ N b), (1 : ℝ) := by
        have hsub_m :
            (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d) ⊆
              Finset.Ioc 0 (triL₂ N b) :=
          (Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
        refine (Finset.sum_le_sum fun m _ =>
          (triprimeUpperSemiprimeCoeff_bounds N b m).2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => zero_le_one)
      simpa using h1
    have hq_le :
        ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
          (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d)).card : ℕ) : ℝ) ≤ (triQ₂ N b : ℝ) := by
      have hsub_q :
          (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
            (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d) ⊆ Finset.Ioc 0 (triQ₂ N b) :=
        (Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
      have hcard := Finset.card_le_card hsub_q
      rw [Nat.card_Ioc, Nat.sub_zero] at hcard
      exact_mod_cast hcard
    have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    have hself_le : (d : ℝ) ≤ (d.divisors.card : ℝ) * (Nat.totient d : ℝ) := by
      exact_mod_cast self_le_card_divisors_mul_totient hd1
    have hinv_tot : 1 / (Nat.totient d : ℝ) ≤ (d.divisors.card : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ htot_pos hd_pos, one_mul]
      exact hself_le
    have hhm_nn : 0 ≤ ∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter
        (fun m => Nat.Coprime m d), triprimeUpperSemiprimeCoeff N b m₂₃ :=
      Finset.sum_nonneg fun m _ => (triprimeUpperSemiprimeCoeff_bounds N b m).1
    have hprod_le :
        (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
          triprimeUpperSemiprimeCoeff N b m₂₃) *
        ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
          (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d)).card : ℕ) : ℝ) ≤
        (X_b : ℝ) := by
      calc _ ≤ (triL₂ N b : ℝ) * (triQ₂ N b : ℝ) :=
            mul_le_mul hm_le hq_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (X_b : ℝ) := by dsimp [X_b]; push_cast; ring
    calc (1 / (Nat.totient d : ℝ)) * _ * _
        = (1 / (Nat.totient d : ℝ)) * (_ * _) := mul_assoc _ _ _
      _ ≤ ((d.divisors.card : ℝ) / (d : ℝ)) * (X_b : ℝ) :=
          mul_le_mul hinv_tot hprod_le (mul_nonneg hhm_nn (Nat.cast_nonneg _)) (by positivity)
      _ = (d.divisors.card : ℝ) * (X_b : ℝ) / (d : ℝ) := by ring
  unfold triprimeShortPrimeDiscrepancy
  rw [hA_eq]
  have hA_nn : (0 : ℝ) ≤ (A_set.card : ℝ) := Nat.cast_nonneg _
  have habs_le : |(A_set.card : ℝ) - triprimeShortPrimeMainTerm z N b d| ≤
      (A_set.card : ℝ) + triprimeShortPrimeMainTerm z N b d := by
    rw [abs_le]
    constructor <;> linarith
  calc |(A_set.card : ℝ) - triprimeShortPrimeMainTerm z N b d|
      ≤ (A_set.card : ℝ) + triprimeShortPrimeMainTerm z N b d := habs_le
    _ ≤ 3 * (d.divisors.card : ℝ) * (X_b : ℝ) / (d : ℝ) +
          (d.divisors.card : ℝ) * (X_b : ℝ) / (d : ℝ) := add_le_add hA_le hB_le
    _ = 4 * (d.divisors.card : ℝ) * (X_b : ℝ) / (d : ℝ) := by ring

/-- **Cauchy–Schwarz Transfer from `MotohashiPrimeBoundedConvolutionBV 116 C_conv` to Selberg's
Switched Weights `selbergTriprimeLambda` (`|λ_d| ≤ τ(d)^2`)**:
Bounds the `selbergTriprimeLambda`-weighted short-prime discrepancy on every top-band box `b` by
`maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b`. -/
theorem eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiConvolutionBV
    {C_conv : ℝ} (hCconv : 0 ≤ C_conv)
    (hmoto : MotohashiPrimeBoundedConvolutionBV 116 C_conv) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
      let D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
      ∀ b ∈ triprimeTopBandBoxes z z N,
        (∑ d ∈ Finset.Icc 1 D_sw,
          |selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d|) ≤
          maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b := by
  have hev_top := eventually_triprimeTopBandBoxes_localScale_maynardII_doubleFactorable
    (θ_switch := 54 / 100) (ε_loc := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr7 : Tendsto (fun N : ℕ => (N : ℝ) ^ (7 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16, hev_top,
    hr27.eventually_ge_atTop 8, hr7.eventually_ge_atTop 8]
    with N hN16 htop hr27_8 hr7_8
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
  set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : 1 ≤ R_sw :=
    Nat.le_floor (by
      exact_mod_cast Real.one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
        (by norm_num : (0 : ℝ) ≤ 2425 / 10000))
  have hD1 : 1 ≤ D_sw :=
    Nat.le_floor (by
      exact_mod_cast Real.one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
        (by norm_num : (0 : ℝ) ≤ 485 / 1000))
  intro b hb
  rcases htop b hb with ⟨hxb_lo, hxb_hi, hν_lo, hν_hi, _, _⟩
  set X_nat : ℕ := triQ₂ N b * triL₂ N b
  set x_b : ℝ := (X_nat : ℝ)
  have hxb_gt1 : (1 : ℝ) < x_b := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
    exact lt_of_le_of_lt h1 hxb_lo
  have hxb_pos : (0 : ℝ) < x_b := by linarith only [hxb_gt1]
  have hX2 : 2 ≤ X_nat := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hr99_ge : (2 : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) := by
      calc (2 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
            have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
        _ ≤ (N : ℝ) ^ (99 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2r : (2 : ℝ) < (X_nat : ℝ) := lt_of_le_of_lt hr99_ge hxb_lo
    exact_mod_cast h2r.le
  have hlogxb_pos : 0 < Real.log x_b := Real.log_pos hxb_gt1
  have hz_le_Q₂ : z ≤ triQ₂ N b := (Finset.mem_filter.mp hb).2.1
  have hz8 : 8 ≤ z := Nat.le_floor hr27_8
  have hQ₂_pos : (0 : ℝ) < (triQ₂ N b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₂_exp : (triQ₂ N b : ℝ) = x_b ^ (Real.log (triQ₂ N b : ℝ) / Real.log x_b) := by
    rw [Real.rpow_def_of_pos hxb_pos, mul_div_cancel₀ _ hlogxb_pos.ne', Real.exp_log hQ₂_pos]
  have hQ₂_lo : x_b ^ (1 / 4 : ℝ) ≤ (triQ₂ N b : ℝ) := by
    rw [hQ₂_exp]; exact Real.rpow_le_rpow_of_exponent_le hxb_gt1.le (by linarith only [hν_lo])
  have hQ₂_hi : (triQ₂ N b : ℝ) ≤ x_b ^ (3 / 4 : ℝ) := by
    rw [hQ₂_exp]; exact Real.rpow_le_rpow_of_exponent_le hxb_gt1.le (by linarith only [hν_hi])
  have hxb_mul : (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) = x_b := by
    dsimp [x_b, X_nat]; push_cast; rfl
  have hL₂_lo : x_b ^ (1 / 4 : ℝ) ≤ (triL₂ N b : ℝ) := by
    have hsp : x_b = x_b ^ (3 / 4 : ℝ) * x_b ^ (1 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one x_b]
      rw [← Real.rpow_add hxb_pos]; congr 1; norm_num
    have hmul_le : (triQ₂ N b : ℝ) * x_b ^ (1 / 4 : ℝ) ≤ (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) := by
      calc (triQ₂ N b : ℝ) * x_b ^ (1 / 4 : ℝ)
          ≤ x_b ^ (3 / 4 : ℝ) * x_b ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hQ₂_hi (Real.rpow_nonneg hxb_pos.le (1 / 4 : ℝ))
        _ = x_b := hsp.symm
        _ = (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) := hxb_mul.symm
    exact le_of_mul_le_mul_left hmul_le hQ₂_pos
  have hL₂_hi : (triL₂ N b : ℝ) ≤ x_b ^ (3 / 4 : ℝ) := by
    have hsp : x_b = x_b ^ (1 / 4 : ℝ) * x_b ^ (3 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one x_b]
      rw [← Real.rpow_add hxb_pos]; congr 1; norm_num
    have hmul_le : (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) ≤ (triQ₂ N b : ℝ) * x_b ^ (3 / 4 : ℝ) := by
      calc (triQ₂ N b : ℝ) * (triL₂ N b : ℝ)
          = x_b := hxb_mul
        _ = x_b ^ (1 / 4 : ℝ) * x_b ^ (3 / 4 : ℝ) := hsp
        _ ≤ (triQ₂ N b : ℝ) * x_b ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hQ₂_lo (Real.rpow_nonneg hxb_pos.le (3 / 4 : ℝ))
    exact le_of_mul_le_mul_left hmul_le hQ₂_pos
  have hQlo_lo : x_b ^ (1 / 5 : ℝ) ≤ (triprimeShortPrimeLo z N b : ℝ) := by
    have hzm1_le : ((z - 1 : ℕ) : ℝ) ≤ (triprimeShortPrimeLo z N b : ℝ) :=
      Nat.cast_le.mpr (le_max_left _ _)
    have hzm1_ge : (1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hz1 : 1 ≤ z := by omega
      have hcast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
        rw [Nat.cast_sub hz1, Nat.cast_one]
      rw [hcast]; dsimp [z] at hfl ⊢; linarith only [hfl, hr27_8]
    have hxb_2N : x_b ≤ 2 * (N : ℝ) := by
      have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith only [hxb_hi, h16]
    have hxb15_le : x_b ^ (1 / 5 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 5 : ℝ) := by
      calc x_b ^ (1 / 5 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow hxb_pos.le hxb_2N (by norm_num)
        _ = (2 : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
            Real.mul_rpow (by norm_num) hN_pos.le
        _ ≤ 2 * (N : ℝ) ^ (1 / 5 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
            calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hsp27 : (N : ℝ) ^ (27 / 100 : ℝ) = (N : ℝ) ^ (7 / 100 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hgap : 2 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) := by
      rw [hsp27]; nlinarith [hr7_8, Real.rpow_nonneg hN_pos.le (1 / 5 : ℝ)]
    exact ((hxb15_le.trans hgap).trans hzm1_ge).trans hzm1_le
  have hDmax_le : (D_sw : ℝ) ≤ x_b ^ (49 / 100 : ℝ) :=
    triprimeTopBandBoxes_localScale_subBV49 (by omega : 1 ≤ N)
      (le_refl (485 / 1000 : ℝ)) hb le_rfl
  have hD_le_xb : (D_sw : ℝ) ≤ x_b := by
    calc (D_sw : ℝ) ≤ x_b ^ (49 / 100 : ℝ) := hDmax_le
      _ ≤ x_b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxb_gt1.le (by norm_num)
      _ = x_b := Real.rpow_one x_b
  have hD_le_Xnat : D_sw ≤ X_nat := Nat.cast_le.mp hD_le_xb
  have hβ_bounds : ∀ m ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
      0 ≤ triprimeUpperSemiprimeCoeff N b m ∧ triprimeUpperSemiprimeCoeff N b m ≤ 1 :=
    fun m _ => triprimeUpperSemiprimeCoeff_bounds N b m
  have hmoto_b :
      (∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => d % 2 = 1),
        |triprimeShortPrimeDiscrepancy z N b d|) ≤
        C_conv * (x_b / (1 + Real.log x_b) ^ 116) := by
    have happ := hmoto
      (triprimeShortPrimeLo z N b) (triQ₂ N b) (triL₁ N b) (triL₂ N b)
      D_sw (triprimeUpperSemiprimeCoeff N b)
      hX2 hQlo_lo hQ₂_lo hQ₂_hi hL₂_lo hL₂_hi hβ_bounds hDmax_le
    simpa only [triprimeShortPrimeDiscrepancy_eq_primeBoundedConvDiscrepancy] using happ
  -- Restrict `d ∈ Icc 1 D_sw` to odd `d` and apply `|selbergTriprimeLambda R_sw d| ≤ τ(d)^2`:
  let S_odd := (Finset.Icc 1 D_sw).filter (fun d => d % 2 = 1)
  have hodd_restrict :
      (∑ d ∈ Finset.Icc 1 D_sw,
        |selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d|) ≤
      ∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d| := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D_sw) (fun d => d % 2 = 1)]
    have heven :
        (∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => ¬ d % 2 = 1),
          |selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d|) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hnot_odd : ¬ d % 2 = 1 := (Finset.mem_filter.mp hd).2
      have hlam0 : selbergTriprimeLambda R_sw d = 0 := by
        by_contra hne
        exact hnot_odd (selbergTriprimeLambda_support_props hne).2.2.1
      simp [hlam0]
    rw [heven, add_zero]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_selbergTriprimeLambda_le_divisors_card_sq hR1 d) (abs_nonneg _)
  -- Cauchy–Schwarz on `S_odd`:
  have hcs_sq :
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d|) ^ 2 ≤
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|) *
      (∑ d ∈ S_odd, |triprimeShortPrimeDiscrepancy z N b d|) := by
    have hrw :
        (∑ d ∈ S_odd,
          ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d|) =
        ∑ d ∈ S_odd,
          (((d.divisors.card : ℝ) ^ 2) * Real.sqrt |triprimeShortPrimeDiscrepancy z N b d|) *
            Real.sqrt |triprimeShortPrimeDiscrepancy z N b d| := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    rw [hrw]
    refine (Finset.sum_mul_sq_le_sq_mul_sq S_odd _ _).trans ?_
    apply le_of_eq
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul]
    · refine Finset.sum_congr rfl fun d _ => ?_
      exact Real.sq_sqrt (abs_nonneg _)
  have htriv_sum :
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|) ≤
      4 * x_b * (1 + Real.log x_b) ^ 32 := by
    have hpt :
        ∀ d ∈ S_odd,
          ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d| ≤
          4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) := by
      intro d hd
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdD⟩
      have h1 := abs_triprimeShortPrimeDiscrepancy_le_four_mul_divisors_card
        (z := z) (N := N) (b := b) hd1 (hdD.trans hD_le_Xnat)
      calc ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|
          ≤ ((d.divisors.card : ℝ) ^ 4) *
              (4 * (d.divisors.card : ℝ) * x_b / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg _) 4)
        _ = 4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) := by ring
    have hlogD_le : 1 + Real.log (D_sw : ℝ) ≤ 1 + Real.log x_b := by
      have hD_pos : (0 : ℝ) < (D_sw : ℝ) := Nat.cast_pos.mpr hD1
      linarith [Real.log_le_log hD_pos hD_le_xb]
    have hlogD_nn : 0 ≤ 1 + Real.log (D_sw : ℝ) := by
      have : (1 : ℝ) ≤ (D_sw : ℝ) := Nat.one_le_cast.mpr hD1
      linarith [Real.log_nonneg this]
    have h4xb_nn : 0 ≤ 4 * x_b := mul_nonneg (by norm_num) hxb_pos.le
    calc (∑ d ∈ S_odd,
            ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|)
        ≤ ∑ d ∈ S_odd, 4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ d ∈ Finset.Icc 1 D_sw, 4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun d _ _ => mul_nonneg h4xb_nn (div_nonneg (Nat.cast_nonneg _ |> fun h => pow_nonneg h 5) (Nat.cast_nonneg _))
      _ = 4 * x_b * ∑ d ∈ Finset.Icc 1 D_sw, ((d.divisors.card : ℝ) ^ 5) / (d : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * x_b * (1 + Real.log (D_sw : ℝ)) ^ (2 ^ 5) :=
          mul_le_mul_of_nonneg_left (sum_Icc_divisors_card_pow_div_self_le 5 hD1) h4xb_nn
      _ ≤ 4 * x_b * (1 + Real.log x_b) ^ 32 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlogD_nn hlogD_le 32) h4xb_nn
  have h1L_pos : 0 < 1 + Real.log x_b := by linarith
  have hsq_bound :
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d|) ^ 2 ≤
      (maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b) ^ 2 := by
    have hprod_le :
        (∑ d ∈ S_odd,
          ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|) *
        (∑ d ∈ S_odd, |triprimeShortPrimeDiscrepancy z N b d|) ≤
        (4 * x_b * (1 + Real.log x_b) ^ 32) *
          (C_conv * (x_b / (1 + Real.log x_b) ^ 116)) :=
      mul_le_mul htriv_sum hmoto_b
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hxb_pos.le) (pow_nonneg h1L_pos.le 32))
    have htarget_eq :
        (4 * x_b * (1 + Real.log x_b) ^ 32) *
          (C_conv * (x_b / (1 + Real.log x_b) ^ 116)) =
        (maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b) ^ 2 := by
      unfold maynardIIBoxPolylogBound
      change (4 * x_b * (1 + Real.log x_b) ^ 32) *
          (C_conv * (x_b / (1 + Real.log x_b) ^ 116)) =
        (2 * Real.sqrt C_conv * (x_b / (1 + Real.log x_b) ^ 42)) ^ 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hCconv]
      field_simp [h1L_pos.ne']
      ring
    exact hcs_sq.trans (hprod_le.trans_eq htarget_eq)
  have htarget_nn : 0 ≤ maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b := by
    unfold maynardIIBoxPolylogBound
    change 0 ≤ (2 * Real.sqrt C_conv) * (x_b / (1 + Real.log x_b) ^ 42)
    exact mul_nonneg (by positivity) (div_nonneg hxb_pos.le (pow_nonneg h1L_pos.le 42))
  have hcs_le :
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d|) ≤
      maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b :=
    (abs_le_of_sq_le_sq' hsq_bound htarget_nn).2
  exact hodd_restrict.trans hcs_le

/-- **Pairwise Disjointness & Containment of `triprimeShortPrimeBoxTriples` Inside
`orderedTriprimeTriples`**:
Once `fineSubdivExp N ≤ triQCutoffExp N`, the sum of `(triprimeShortPrimeBoxTriples z N b).card`
across `b ∈ triprimeTopBandBoxes z D N` (`1 ≤ z`) never exceeds `(orderedTriprimeTriples z D N).card`. -/
theorem sum_triprimeTopBandBoxes_card_le_orderedTriprimeTriples
    {z D N : ℕ} (hz : 1 ≤ z) (hr_le_Q : fineSubdivExp N ≤ triQCutoffExp N) :
    (∑ b ∈ triprimeTopBandBoxes z D N, (triprimeShortPrimeBoxTriples z N b).card) ≤
      (orderedTriprimeTriples z D N).card := by
  have hQ_le_L : triQCutoffExp N ≤ triLCutoffExp N := by
    unfold triQCutoffExp triLCutoffExp; omega
  have hr_le_L : fineSubdivExp N ≤ triLCutoffExp N := hr_le_Q.trans hQ_le_L
  have hunpack : ∀ b ∈ triprimeTopBandBoxes z D N,
      ∃ ℓ_l i_l ℓ_q i_q : ℕ,
        b = encodeBoxIdx ℓ_l i_l ℓ_q i_q ∧
        triLCutoffExp N ≤ ℓ_l ∧ i_l < 2 ^ fineSubdivExp N ∧
        triQCutoffExp N ≤ ℓ_q ∧ i_q < 2 ^ fineSubdivExp N ∧
        D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) ∧
        triL₂ N b * triQ₂ N b ≤ N + 2 := by
    intro b hb
    have hb_dec : b ∈ triprimeDecoupledBoxes D N :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    unfold triprimeDecoupledBoxes at hb_dec
    rcases Finset.mem_filter.mp hb_dec with ⟨hb_img, hlo_D, hhi_N⟩
    rcases Finset.mem_image.mp hb_img with ⟨⟨⟨ℓ_l, i_l⟩, ⟨ℓ_q, i_q⟩⟩, hmem, hbeq⟩
    rcases Finset.mem_product.mp hmem with ⟨hl_p, hq_p⟩
    rcases Finset.mem_product.mp hl_p with ⟨hℓ_l, hi_l⟩
    rcases Finset.mem_product.mp hq_p with ⟨hℓ_q, hi_q⟩
    refine ⟨ℓ_l, i_l, ℓ_q, i_q, hbeq.symm,
      (Finset.mem_Icc.mp hℓ_l).1, ?_,
      (Finset.mem_Icc.mp hℓ_q).1, ?_, hlo_D, hhi_N⟩
    · simpa [fineSubdivStep] using Finset.mem_range.mp hi_l
    · simpa [fineSubdivStep] using Finset.mem_range.mp hi_q
  have hdisj :
      ((triprimeTopBandBoxes z D N : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (triprimeShortPrimeBoxTriples z N) := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint (triprimeShortPrimeBoxTriples z N b₁) (triprimeShortPrimeBoxTriples z N b₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases hunpack b₁ hb₁ with ⟨ℓ_l₁, i_l₁, ℓ_q₁, i_q₁, heq₁, hℓl₁, hil₁, hℓq₁, hiq₁, _, _⟩
    rcases hunpack b₂ hb₂ with ⟨ℓ_l₂, i_l₂, ℓ_q₂, i_q₂, heq₂, hℓl₂, hil₂, hℓq₂, hiq₂, _, _⟩
    rcases mem_triprimeShortPrimeBoxTriples_basic ht₁ with ⟨_, _, _, _, _, _, _, hq₁, hl₁⟩
    rcases mem_triprimeShortPrimeBoxTriples_basic ht₂ with ⟨_, _, _, _, _, _, _, hq₂, hl₂⟩
    have hq_rec₁ : ℓ_q₁ = Nat.log 2 (t.1 - 1) ∧
        i_q₁ = ((t.1 - 1) - 2 ^ ℓ_q₁) / 2 ^ (ℓ_q₁ - fineSubdivExp N) := by
      rw [heq₁] at hq₁
      unfold triQ₁ triQ₂ at hq₁
      simp only [decodeBoxIdx_encodeBoxIdx] at hq₁
      exact eq_log_and_div_of_mem_dyadSub (hr_le_Q.trans hℓq₁) hiq₁ hq₁
    have hq_rec₂ : ℓ_q₂ = Nat.log 2 (t.1 - 1) ∧
        i_q₂ = ((t.1 - 1) - 2 ^ ℓ_q₂) / 2 ^ (ℓ_q₂ - fineSubdivExp N) := by
      rw [heq₂] at hq₂
      unfold triQ₁ triQ₂ at hq₂
      simp only [decodeBoxIdx_encodeBoxIdx] at hq₂
      exact eq_log_and_div_of_mem_dyadSub (hr_le_Q.trans hℓq₂) hiq₂ hq₂
    have hl_rec₁ : ℓ_l₁ = Nat.log 2 (t.2.1 * t.2.2 - 1) ∧
        i_l₁ = ((t.2.1 * t.2.2 - 1) - 2 ^ ℓ_l₁) / 2 ^ (ℓ_l₁ - fineSubdivExp N) := by
      rw [heq₁] at hl₁
      unfold triL₁ triL₂ at hl₁
      simp only [decodeBoxIdx_encodeBoxIdx] at hl₁
      exact eq_log_and_div_of_mem_dyadSub (hr_le_L.trans hℓl₁) hil₁ hl₁
    have hl_rec₂ : ℓ_l₂ = Nat.log 2 (t.2.1 * t.2.2 - 1) ∧
        i_l₂ = ((t.2.1 * t.2.2 - 1) - 2 ^ ℓ_l₂) / 2 ^ (ℓ_l₂ - fineSubdivExp N) := by
      rw [heq₂] at hl₂
      unfold triL₁ triL₂ at hl₂
      simp only [decodeBoxIdx_encodeBoxIdx] at hl₂
      exact eq_log_and_div_of_mem_dyadSub (hr_le_L.trans hℓl₂) hil₂ hl₂
    have hℓq : ℓ_q₁ = ℓ_q₂ := hq_rec₁.1.trans hq_rec₂.1.symm
    have hℓl : ℓ_l₁ = ℓ_l₂ := hl_rec₁.1.trans hl_rec₂.1.symm
    subst hℓq hℓl
    have hiq : i_q₁ = i_q₂ := hq_rec₁.2.trans hq_rec₂.2.symm
    have hil : i_l₁ = i_l₂ := hl_rec₁.2.trans hl_rec₂.2.symm
    subst hiq hil
    exact hne (heq₁.trans heq₂.symm)
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card ?_
  intro t ht
  rcases Finset.mem_biUnion.mp ht with ⟨b, hb, htb⟩
  rcases hunpack b hb with ⟨_, _, _, _, _, _, _, _, _, hlo_D, hhi_N⟩
  rcases mem_triprimeShortPrimeBoxTriples_basic htb with
    ⟨hq₁_pr, hq₂_pr, hq₃_pr, hq₁₂, hq₂₃, _, hprod_hi, hq_ioc, hl_ioc⟩
  unfold triprimeShortPrimeBoxTriples at htb
  rcases Finset.mem_image.mp htb with ⟨⟨q₁, ⟨q₂, q₃⟩⟩, hprod_mem, heq_t⟩
  have hzq₁ : z ≤ t.1 := by
    have hlo_q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod_mem).1).1).1
    have hz_lo : z - 1 < q₁ := lt_of_le_of_lt (le_max_left _ _) hlo_q
    have h1 : t.1 = q₁ := by rw [← heq_t]
    omega
  have hprod_lo : D + 2 < t.1 * t.2.1 * t.2.2 := by
    have h1 : triQ₁ N b + 1 ≤ t.1 := (Finset.mem_Ioc.mp hq_ioc).1
    have h2 : triL₁ N b + 1 ≤ t.2.1 * t.2.2 := (Finset.mem_Ioc.mp hl_ioc).1
    calc D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) := hlo_D
      _ ≤ (t.2.1 * t.2.2) * t.1 := Nat.mul_le_mul h2 h1
      _ = t.1 * t.2.1 * t.2.2 := by ring
  have hprod_le : t.1 * t.2.1 * t.2.2 ≤ N + 2 :=
    hprod_hi.trans (by rw [mul_comm]; exact hhi_N)
  rcases t with ⟨a₁, a₂, a₃⟩
  dsimp at hq₁_pr hq₂_pr hq₃_pr hq₁₂ hq₂₃ hzq₁ hprod_lo hprod_le
  simp only [orderedTriprimeTriples, orderedTriprimeBasePairs, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨(a₁, a₂), ?_, a₃, ⟨⟨hq₂₃, ?_⟩, hq₃_pr, hprod_lo⟩, rfl⟩
  · have ha₁_le : a₁ ≤ N + 2 := by
      have : 1 ≤ a₂ * a₃ := Nat.mul_pos hq₂_pr.pos hq₃_pr.pos
      have : a₁ * 1 ≤ a₁ * (a₂ * a₃) := Nat.mul_le_mul_left a₁ this
      rw [← mul_assoc] at this; omega
    have ha₂_le : a₂ ≤ N + 2 := by
      have : 1 ≤ a₁ * a₃ := Nat.mul_pos hq₁_pr.pos hq₃_pr.pos
      have : 1 * a₂ ≤ (a₁ * a₃) * a₂ := Nat.mul_le_mul_right a₂ this
      have hrew : (a₁ * a₃) * a₂ = a₁ * a₂ * a₃ := by ring
      rw [hrew] at this; omega
    have hsq : a₁ * a₂ * a₂ ≤ N + 2 :=
      (Nat.mul_le_mul_left (a₁ * a₂) hq₂₃).trans hprod_le
    exact ⟨⟨⟨hzq₁, ha₁_le⟩, ⟨hzq₁.trans hq₁₂, ha₂_le⟩⟩, hq₁_pr, hq₂_pr, hq₁₂, hsq⟩
  · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)).mpr
      (by rw [mul_comm]; exact hprod_le)

/-- Helper 1 for the unconditional `WeakPNT` ordered-triprime bound: on `[u, (1 - u) / 2]`
(`1 / 4 ≤ u < 1 / 3`), subdividing into `K = M + 1` equal steps `w = ((1 - 3 * u) / 2) / K` bounds
the discrete log-sum by `12 * w + log(1 / u - 2) / (1 - u)`. -/
private lemma triprimeInnerIntegral_bound
    {u : ℝ} (hu_lo : 1 / 4 ≤ u) (hu_hi : u < 1 / 3) (M : ℕ) :
    let K : ℕ := M + 1
    let w : ℝ := ((1 - 3 * u) / 2) / (K : ℝ)
    let b : ℕ → ℝ := fun j => u + (j : ℝ) * w
    0 < w ∧
      (∑ j ∈ Finset.range K, Real.log (b (j + 1) / b j) / (1 - u - b j)) ≤
        12 * w + Real.log (1 / u - 2) / (1 - u) := by
  intro K w b
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hw_pos : 0 < w := by dsimp [w]; exact div_pos (by linarith) hK_pos
  refine ⟨hw_pos, ?_⟩
  let f : ℝ → ℝ := fun v => 1 / (v * (1 - u - v))
  let F : ℝ → ℝ := fun v => (1 / (1 - u)) * (Real.log v - Real.log (1 - u - v))
  have h1u_pos : 0 < 1 - u := by linarith
  have hb_bounds : ∀ j ≤ K, u ≤ b j ∧ b j ≤ (1 - u) / 2 := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj
    constructor
    · dsimp [b]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · have hKw : (K : ℝ) * w = (1 - 3 * u) / 2 := by
        dsimp [w]; exact mul_div_cancel₀ _ hK_pos.ne'
      calc b j = u + (j : ℝ) * w := rfl
        _ ≤ u + (K : ℝ) * w := by nlinarith
        _ = (1 - u) / 2 := by rw [hKw]; ring
  -- Step 1: `Real.log (b (j + 1) / b j) / (1 - u - b j) ≤ w * f (b j)`:
  have hstep1 :
      (∑ j ∈ Finset.range K, Real.log (b (j + 1) / b j) / (1 - u - b j)) ≤
        ∑ j ∈ Finset.range K, w * f (b j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < K := Finset.mem_range.mp hj
    rcases hb_bounds j (le_of_lt hj_lt) with ⟨hbj_lo, hbj_hi⟩
    have hbj_pos : 0 < b j := by linarith
    have hden_pos : 0 < 1 - u - b j := by linarith
    have hbj1 : b (j + 1) = b j + w := by dsimp [b]; push_cast; ring
    have hlog_le : Real.log (b (j + 1) / b j) ≤ w / b j := by
      have hrat_pos : 0 < b (j + 1) / b j := by rw [hbj1]; positivity
      have h1 : Real.log (b (j + 1) / b j) ≤ b (j + 1) / b j - 1 := by
        rw [Real.log_le_iff_le_exp hrat_pos]
        linarith [Real.add_one_le_exp (b (j + 1) / b j - 1)]
      have h2 : b (j + 1) / b j - 1 = w / b j := by
        rw [hbj1]; field_simp [hbj_pos.ne']; ring
      linarith
    calc Real.log (b (j + 1) / b j) / (1 - u - b j)
        ≤ (w / b j) / (1 - u - b j) := div_le_div_of_nonneg_right hlog_le hden_pos.le
      _ = w * f (b j) := by dsimp [f]; rw [div_div]; ring
  -- Step 2: Antitonicity of `f` on `(0, (1 - u) / 2]` and MVT against `F`:
  have hf_anti : ∀ {v₁ v₂ : ℝ}, 0 < v₁ → v₁ ≤ v₂ → v₂ ≤ (1 - u) / 2 → f v₂ ≤ f v₁ := by
    intro v₁ v₂ hv₁ hv₁₂ hv₂
    dsimp [f]
    have hd₁ : 0 < v₁ * (1 - u - v₁) := mul_pos hv₁ (by linarith)
    refine one_div_le_one_div_of_le hd₁ ?_
    have hdiff : v₂ * (1 - u - v₂) - v₁ * (1 - u - v₁) = (v₂ - v₁) * (1 - u - v₁ - v₂) := by ring
    have : 0 ≤ (v₂ - v₁) * (1 - u - v₁ - v₂) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hmvt_j : ∀ j < K,
      w * f (b (j + 1)) ≤ F (b (j + 1)) - F (b j) ∧ 0 ≤ F (b (j + 1)) - F (b j) := by
    intro j hj
    rcases hb_bounds j (le_of_lt hj) with ⟨hbj_lo, _⟩
    rcases hb_bounds (j + 1) hj with ⟨hbj1_lo, hbj1_hi⟩
    have hbj1_eq : b (j + 1) = b j + w := by dsimp [b]; push_cast; ring
    have hlt_b : b j < b (j + 1) := by linarith
    have hderiv : ∀ x ∈ Set.Icc (b j) (b (j + 1)), HasDerivAt F (f x) x := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have h1ux_pos : 0 < 1 - u - x := by linarith [hx.2]
      have hd1 : HasDerivAt Real.log (1 / x) x := (hasDerivAt_id' x).log hx_pos.ne'
      have hlin : HasDerivAt (fun t : ℝ => 1 - u - t) (0 - 1) x :=
        (hasDerivAt_const x (1 - u)).sub (hasDerivAt_id' x)
      have hd2 := hlin.log h1ux_pos.ne'
      convert (hd1.sub hd2).const_mul (1 / (1 - u)) using 1
      dsimp [f]
      field_simp [h1u_pos.ne', hx_pos.ne', h1ux_pos.ne']
      ring
    have hcont : ContinuousOn F (Set.Icc (b j) (b (j + 1))) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope F _ hlt_b hcont
        (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨c, hc, hslope⟩
    have hsub_w : b (j + 1) - b j = w := by linarith
    rw [hsub_w] at hslope
    have hfc_ge : f (b (j + 1)) ≤ f c :=
      hf_anti (by linarith [hc.1]) hc.2.le hbj1_hi
    have hfb1_nn : 0 ≤ f (b (j + 1)) := by
      dsimp [f]; exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    have h1 : w * f (b (j + 1)) ≤ F (b (j + 1)) - F (b j) := by
      have := (le_div_iff₀ hw_pos).mp (hfc_ge.trans_eq hslope)
      linarith
    exact ⟨h1, le_trans (mul_nonneg hw_pos.le hfb1_nn) h1⟩
  -- Step 3: Split off `j = 0` and telescope `F`:
  have hsplit :
      (∑ j ∈ Finset.range K, w * f (b j)) =
        (∑ j ∈ Finset.range M, w * f (b (j + 1))) + w * f (b 0) :=
    Finset.sum_range_succ' (fun j => w * f (b j)) M
  have htel :
      (∑ j ∈ Finset.range M, w * f (b (j + 1))) ≤ F (b K) - F (b 0) := by
    have hle1 :
        (∑ j ∈ Finset.range M, w * f (b (j + 1))) ≤
          ∑ j ∈ Finset.range M, (F (b (j + 1)) - F (b j)) :=
      Finset.sum_le_sum fun j hj => (hmvt_j j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).1
    have hle2 :
        (∑ j ∈ Finset.range M, (F (b (j + 1)) - F (b j))) ≤
          ∑ j ∈ Finset.range K, (F (b (j + 1)) - F (b j)) := by
      dsimp [K]
      rw [Finset.sum_range_succ]
      linarith [(hmvt_j M (Nat.lt_succ_self M)).2]
    exact (hle1.trans hle2).trans_eq (Finset.sum_range_sub (fun j => F (b j)) K)
  have hFK : F (b K) = 0 := by
    have hbK : b K = (1 - u) / 2 := by
      dsimp [b, w]
      rw [mul_div_cancel₀ _ hK_pos.ne']; ring
    dsimp [F]; rw [hbK, show 1 - u - (1 - u) / 2 = (1 - u) / 2 by ring, sub_self, mul_zero]
  have hF0 : -F (b 0) = Real.log (1 / u - 2) / (1 - u) := by
    have hb0 : b 0 = u := by dsimp [b]; simp
    have hu_pos : 0 < u := by linarith
    have h12u_pos : 0 < 1 - 2 * u := by linarith
    have hrat_eq : (1 - 2 * u) / u = 1 / u - 2 := by field_simp [hu_pos.ne']
    dsimp [F]
    rw [hb0, show 1 - u - u = 1 - 2 * u by ring]
    have hlog_div : Real.log (1 - 2 * u) - Real.log u = Real.log (1 / u - 2) := by
      rw [← hrat_eq, Real.log_div h12u_pos.ne' hu_pos.ne']
    calc -((1 / (1 - u)) * (Real.log u - Real.log (1 - 2 * u)))
        = (1 / (1 - u)) * (Real.log (1 - 2 * u) - Real.log u) := by ring
      _ = Real.log (1 / u - 2) / (1 - u) := by rw [hlog_div]; ring
  have hf0_le : f (b 0) ≤ 12 := by
    have hb0 : b 0 = u := by dsimp [b]; simp
    dsimp [f]; rw [hb0]
    have hden_ge : (1 / 12 : ℝ) ≤ u * (1 - u - u) := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hw0_le : w * f (b 0) ≤ 12 * w := by nlinarith
  calc (∑ j ∈ Finset.range K, Real.log (b (j + 1) / b j) / (1 - u - b j))
      ≤ ∑ j ∈ Finset.range K, w * f (b j) := hstep1
    _ = (∑ j ∈ Finset.range M, w * f (b (j + 1))) + w * f (b 0) := hsplit
    _ ≤ (F (b K) - F (b 0)) + 12 * w := add_le_add htel hw0_le
    _ = 12 * w + Real.log (1 / u - 2) / (1 - u) := by rw [hFK, zero_sub, hF0]; ring

/-- Helper 2 for the unconditional `WeakPNT` ordered-triprime bound: on `[27 / 100, 1 / 3]`,
subdividing into `K = M + 1` equal steps `h = (1 / 3 - 27 / 100) / K` bounds the outer Riemann sum
by `6 * h + (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))`. -/
private lemma triprimeOuterIntegral_bound (M : ℕ) :
    let K : ℕ := M + 1
    let h : ℝ := ((1 / 3 : ℝ) - 27 / 100) / (K : ℝ)
    let a : ℕ → ℝ := fun i => 27 / 100 + (i : ℝ) * h
    (∑ i ∈ Finset.range K, h * (Real.log (1 / a i - 2) / (a i * (1 - a i)))) ≤
      6 * h + (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
  intro K h a
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hh_pos : 0 < h := by dsimp [h]; exact div_pos (by norm_num) hK_pos
  let g : ℝ → ℝ := fun u => Real.log (1 / u - 2) / (u * (1 - u))
  have ha_bounds : ∀ i ≤ K, 27 / 100 ≤ a i ∧ a i ≤ 1 / 3 := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hi
    constructor
    · dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    · have hKh : (K : ℝ) * h = (1 / 3 : ℝ) - 27 / 100 := by
        dsimp [h]; exact mul_div_cancel₀ _ hK_pos.ne'
      calc a i = 27 / 100 + (i : ℝ) * h := rfl
        _ ≤ 27 / 100 + (K : ℝ) * h := by nlinarith
        _ = 1 / 3 := by rw [hKh]; ring
  have hg_anti : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ ≤ u₂ → u₂ ≤ 1 / 3 → g u₂ ≤ g u₁ := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    dsimp [g]
    have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁ hu₁₂
    have h1_le : 1 ≤ 1 / u₂ - 2 := by rw [le_sub_iff_add_le, le_div_iff₀ hu₂_pos]; linarith
    have hnum_le : Real.log (1 / u₂ - 2) ≤ Real.log (1 / u₁ - 2) := by
      refine Real.log_le_log (by linarith) ?_
      linarith [one_div_le_one_div_of_le hu₁ hu₁₂]
    have hnum_nn : 0 ≤ Real.log (1 / u₂ - 2) := Real.log_nonneg h1_le
    have hden₁_pos : 0 < u₁ * (1 - u₁) := mul_pos hu₁ (by linarith)
    have hden_le : u₁ * (1 - u₁) ≤ u₂ * (1 - u₂) := by
      have : u₂ * (1 - u₂) - u₁ * (1 - u₁) = (u₂ - u₁) * (1 - u₁ - u₂) := by ring
      have : 0 ≤ (u₂ - u₁) * (1 - u₁ - u₂) := mul_nonneg (by linarith) (by linarith)
      linarith
    calc Real.log (1 / u₂ - 2) / (u₂ * (1 - u₂))
        ≤ Real.log (1 / u₂ - 2) / (u₁ * (1 - u₁)) :=
          div_le_div_of_nonneg_left hnum_nn hden₁_pos hden_le
      _ ≤ Real.log (1 / u₁ - 2) / (u₁ * (1 - u₁)) :=
          div_le_div_of_nonneg_right hnum_le hden₁_pos.le
  have hmvt_i : ∀ i < K,
      h * g (a (i + 1)) ≤ triprimeSimpsonAntideriv (a (i + 1)) - triprimeSimpsonAntideriv (a i) ∧
      0 ≤ triprimeSimpsonAntideriv (a (i + 1)) - triprimeSimpsonAntideriv (a i) := by
    intro i hi
    rcases ha_bounds i (le_of_lt hi) with ⟨hai_lo, _⟩
    rcases ha_bounds (i + 1) hi with ⟨hai1_lo, hai1_hi⟩
    have hai1_eq : a (i + 1) = a i + h := by dsimp [a]; push_cast; ring
    have hlt_a : a i < a (i + 1) := by linarith
    have hcont : ContinuousOn triprimeSimpsonAntideriv (Set.Icc (a i) (a (i + 1))) :=
      fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1])
        (hx.2.trans hai1_hi)).1.continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope triprimeSimpsonAntideriv _ hlt_a hcont
        (fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1])
          (hx.2.le.trans hai1_hi)).1) with ⟨c, hc, hslope⟩
    have hsub_h : a (i + 1) - a i = h := by linarith
    rw [hsub_h] at hslope
    have hc_pos : 0 < c := by linarith [hc.1]
    have hc_hi : c ≤ 1 / 3 := hc.2.le.trans hai1_hi
    have hgc_le_der : g c ≤ (triprimeSimpsonAntideriv (a (i + 1)) - triprimeSimpsonAntideriv (a i)) / h := by
      rw [← hslope]
      exact (triprimeIntegrand_le_deriv_simpson hc_pos hc_hi).2
    have hga1_le : g (a (i + 1)) ≤ g c := hg_anti hc_pos hc.2.le hai1_hi
    have hga1_nn : 0 ≤ g (a (i + 1)) := by
      dsimp [g]
      refine div_nonneg (Real.log_nonneg ?_) (mul_nonneg (by linarith) (by linarith))
      rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith
    have h1 : h * g (a (i + 1)) ≤
        triprimeSimpsonAntideriv (a (i + 1)) - triprimeSimpsonAntideriv (a i) := by
      have := (le_div_iff₀ hh_pos).mp (hga1_le.trans hgc_le_der)
      linarith
    exact ⟨h1, le_trans (mul_nonneg hh_pos.le hga1_nn) h1⟩
  have hsplit :
      (∑ i ∈ Finset.range K, h * g (a i)) =
        (∑ i ∈ Finset.range M, h * g (a (i + 1))) + h * g (a 0) :=
    Finset.sum_range_succ' (fun i => h * g (a i)) M
  have htel :
      (∑ i ∈ Finset.range M, h * g (a (i + 1))) ≤
        triprimeSimpsonAntideriv (a K) - triprimeSimpsonAntideriv (a 0) := by
    have hle1 :
        (∑ i ∈ Finset.range M, h * g (a (i + 1))) ≤
          ∑ i ∈ Finset.range M,
            (triprimeSimpsonAntideriv (a (i + 1)) - triprimeSimpsonAntideriv (a i)) :=
      Finset.sum_le_sum fun i hi => (hmvt_i i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
    have hle2 :
        (∑ i ∈ Finset.range M,
          (triprimeSimpsonAntideriv (a (i + 1)) - triprimeSimpsonAntideriv (a i))) ≤
        ∑ i ∈ Finset.range K,
          (triprimeSimpsonAntideriv (a (i + 1)) - triprimeSimpsonAntideriv (a i)) := by
      dsimp [K]
      rw [Finset.sum_range_succ]
      linarith [(hmvt_i M (Nat.lt_succ_self M)).2]
    exact (hle1.trans hle2).trans_eq
      (Finset.sum_range_sub (fun i => triprimeSimpsonAntideriv (a i)) K)
  have ha0 : a 0 = 27 / 100 := by dsimp [a]; simp
  have haK : a K = 1 / 3 := by
    dsimp [a, h]; rw [mul_div_cancel₀ _ hK_pos.ne']; ring
  have hg0_le : g (a 0) ≤ 6 := by
    rw [ha0]; dsimp [g]
    have hlog_le1 : Real.log (1 / (27 / 100 : ℝ) - 2) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hden_ge : (1 / 6 : ℝ) ≤ (27 / 100 : ℝ) * (1 - 27 / 100) := by norm_num
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hh0_le : h * g (a 0) ≤ 6 * h := by nlinarith
  calc (∑ i ∈ Finset.range K, h * g (a i))
      = (∑ i ∈ Finset.range M, h * g (a (i + 1))) + h * g (a 0) := hsplit
    _ ≤ (triprimeSimpsonAntideriv (a K) - triprimeSimpsonAntideriv (a 0)) + 6 * h :=
          add_le_add htel hh0_le
    _ = 6 * h + (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
          rw [haK, ha0]; ring

/-- Uniform cell bound for `(q₁, q₂) ∈ orderedTriprimeBasePairs z N` with
`q₁ ∈ (⌊N^{u₀}⌋₊, ⌊N^{u₁}⌋₊]` and `q₂ ∈ (⌊N^{v₀}⌋₊, ⌊N^{v₁}⌋₊]`. -/
private lemma eventually_triprimeCell_sum_le
    {u₀ u₁ v₀ v₁ η : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u₁)
    (hv₀ : 0 < v₀) (hv : v₀ ≤ v₁) (hsum : u₁ + v₁ ≤ 3 / 4) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let Q₁ := (Finset.Ioc ⌊(N : ℝ) ^ u₀⌋₊ ⌊(N : ℝ) ^ u₁⌋₊).filter Nat.Prime
      let Q₂ := (Finset.Ioc ⌊(N : ℝ) ^ v₀⌋₊ ⌊(N : ℝ) ^ v₁⌋₊).filter Nat.Prime
      (∑ pq ∈ (orderedTriprimeBasePairs z N).filter (fun pq => pq.1 ∈ Q₁ ∧ pq.2 ∈ Q₂),
        ((((N + 2) / (pq.1 * pq.2)).primeCounting : ℝ))) ≤
      ((1 + η) * (Real.log (u₁ / u₀) * Real.log (v₁ / v₀) / (1 - u₁ - v₁)) + η) *
        ((N : ℝ) / Real.log (N : ℝ)) := by
  have h1_sub_pos : 0 < 1 - u₁ - v₁ := by linarith
  -- Choose a tiny `δ > 0` so `(1 + δ)^3 / (1 - δ) ≤ 1 + η`:
  let δ : ℝ := min (1 / 16) (η / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_leη : δ ≤ η / 16 := min_le_right _ _
  have hpi_ev : ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      (m.primeCounting : ℝ) ≤ (1 + δ) * ((m : ℝ) / Real.log (m : ℝ)) := by
    rcases Filter.eventually_atTop.mp
      ((tendsto_primeCounting_mul_log_div.eventually
        (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))).and
        (Filter.eventually_ge_atTop 3)) with ⟨M₀, hM₀⟩
    refine ⟨M₀, fun m hm => ?_⟩
    rcases hM₀ m hm with ⟨hlt, hm3⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos] at hlt
    rw [mul_div_assoc', le_div_iff₀ hlogm_pos]
    linarith
  rcases hpi_ev with ⟨M₀, hM₀_bound⟩
  let L_lim : ℝ := Real.log (u₁ / u₀) * Real.log (v₁ / v₀)
  have hL_nn : 0 ≤ L_lim :=
    mul_nonneg
      (Real.log_nonneg ((one_le_div hu₀).mpr hu))
      (Real.log_nonneg ((one_le_div hv₀).mpr hv))
  have hprod_tend :
      Tendsto
        (fun N : ℕ =>
          (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ u₀⌋₊ ⌊(N : ℝ) ^ u₁⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) *
          (∑ q ∈ (Finset.Ioc ⌊(N : ℝ) ^ v₀⌋₊ ⌊(N : ℝ) ^ v₁⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)))
        atTop (𝓝 L_lim) :=
    (tendsto_sum_prime_inv_rpow hu₀ hu).mul (tendsto_sum_prime_inv_rpow hv₀ hv)
  let ε_p : ℝ := (η / 2) * (1 - u₁ - v₁) / (1 + η)
  have hεp_pos : 0 < ε_p := by dsimp [ε_p]; positivity
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr14 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (max 16 (⌈2 / δ⌉₊ + 1)),
    hr27.eventually_ge_atTop ((max M₀ 4 : ℕ) : ℝ),
    hr14.eventually_ge_atTop 4,
    hlog_inf.eventually_ge_atTop (4 * Real.log 2 / (δ * (1 - u₁ - v₁))),
    hprod_tend.eventually (gt_mem_nhds (by linarith : L_lim < L_lim + ε_p))]
    with N hN_ge hr27_M hr14_4 hlog_big hprod_lt
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set Q₁ := (Finset.Ioc ⌊(N : ℝ) ^ u₀⌋₊ ⌊(N : ℝ) ^ u₁⌋₊).filter Nat.Prime
  set Q₂ := (Finset.Ioc ⌊(N : ℝ) ^ v₀⌋₊ ⌊(N : ℝ) ^ v₁⌋₊).filter Nat.Prime
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) := by
    have h1 : (⌈2 / δ⌉₊ : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hN_ge)
    have h2 : 2 / δ ≤ (N : ℝ) := le_trans (Nat.le_ceil _) h1.le
    have h3 : (2 : ℝ) ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h2
    push_cast; linarith
  have hz_M₀ : max M₀ 4 ≤ z := Nat.le_floor hr27_M
  -- Bound each `(q₁, q₂)` term:
  have hpt :
      ∀ pq ∈ (orderedTriprimeBasePairs z N).filter (fun pq => pq.1 ∈ Q₁ ∧ pq.2 ∈ Q₂),
        ((((N + 2) / (pq.1 * pq.2)).primeCounting : ℝ)) ≤
        ((1 + δ) ^ 2 / ((1 - δ) * (1 - u₁ - v₁))) *
          ((N : ℝ) / Real.log (N : ℝ)) *
          (((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ))) := by
    rintro ⟨q₁, q₂⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpq_base, hq₁_Q, hq₂_Q⟩
    simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hpq_base
    rcases hpq_base with ⟨⟨⟨hzq₁, _⟩, ⟨hzq₂, _⟩⟩, hq₁_pr, hq₂_pr, _, hsq⟩
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_pr.pos
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_pr.pos
    have hq12_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) := mul_pos hq₁_pos hq₂_pos
    let m : ℕ := (N + 2) / (q₁ * q₂)
    have hm_ge_z : z ≤ m := by
      have : q₁ * q₂ * z ≤ N + 2 :=
        (Nat.mul_le_mul_left (q₁ * q₂) hzq₂).trans hsq
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)).mpr
        (by rw [mul_comm]; exact this)
    have hm_M₀ : M₀ ≤ m := (le_max_left M₀ 4).trans (hz_M₀.trans hm_ge_z)
    have hm4 : 4 ≤ m := (le_max_right M₀ 4).trans (hz_M₀.trans hm_ge_z)
    have hpi_m : (m.primeCounting : ℝ) ≤ (1 + δ) * ((m : ℝ) / Real.log (m : ℝ)) :=
      hM₀_bound m hm_M₀
    have hm_hi : (m : ℝ) ≤ (1 + δ) * (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      have hdiv_le : (m : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / (((q₁ * q₂ : ℕ) : ℝ)) := Nat.cast_div_le
      rw [Nat.cast_mul] at hdiv_le
      exact hdiv_le.trans (div_le_div_of_nonneg_right hN2_le hq12_pos.le)
    -- Lower bound on `Real.log (m : ℝ)`:
    have hq₁_hi : (q₁ : ℝ) ≤ (N : ℝ) ^ u₁ :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁_Q).1).2).trans
        (Nat.floor_le (by positivity))
    have hq₂_hi : (q₂ : ℝ) ≤ (N : ℝ) ^ v₁ :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂_Q).1).2).trans
        (Nat.floor_le (by positivity))
    have hprod_hi : (q₁ : ℝ) * (q₂ : ℝ) ≤ (N : ℝ) ^ (u₁ + v₁) := by
      calc (q₁ : ℝ) * (q₂ : ℝ) ≤ (N : ℝ) ^ u₁ * (N : ℝ) ^ v₁ :=
            mul_le_mul hq₁_hi hq₂_hi (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (u₁ + v₁) := (Real.rpow_add hN_pos u₁ v₁).symm
    have hm_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 - u₁ - v₁) ≤ (m : ℝ) := by
      have hquot_ge : (N : ℝ) ^ (1 - u₁ - v₁) ≤ ((N + 2 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        rw [le_div_iff₀ hq12_pos]
        calc (N : ℝ) ^ (1 - u₁ - v₁) * ((q₁ : ℝ) * (q₂ : ℝ))
            ≤ (N : ℝ) ^ (1 - u₁ - v₁) * (N : ℝ) ^ (u₁ + v₁) :=
              mul_le_mul_of_nonneg_left hprod_hi (by positivity)
          _ = (N : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 1; ring
          _ = (N : ℝ) := Real.rpow_one (N : ℝ)
          _ ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hsub1 : ((N + 2 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) - 1 < (m : ℝ) := by
        have hlt_mul : (N + 2) < (q₁ * q₂) * (m + 1) :=
          Nat.lt_mul_div_succ (N + 2) (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)
        have hlt_r : ((N + 2 : ℕ) : ℝ) < ((m : ℝ) + 1) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
          have : (N + 2) < (m + 1) * (q₁ * q₂) := by rw [mul_comm]; exact hlt_mul
          exact_mod_cast this
        rw [sub_lt_iff_lt_add]
        exact (div_lt_iff₀ hq12_pos).mpr hlt_r
      have hr_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 - u₁ - v₁) := by
        calc (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hr14_4
          _ ≤ (N : ℝ) ^ (1 - u₁ - v₁) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      linarith
    have hlogm_ge : (1 - δ) * (1 - u₁ - v₁) * Real.log (N : ℝ) ≤ Real.log (m : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hm_lo
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
      have h2 : Real.log 2 ≤ δ * (1 - u₁ - v₁) * Real.log (N : ℝ) := by
        have := (div_le_iff₀ (mul_pos hδ_pos h1_sub_pos)).mp hlog_big
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      linarith
    have hden_m_pos : 0 < (1 - δ) * (1 - u₁ - v₁) * Real.log (N : ℝ) :=
      mul_pos (mul_pos (by linarith) h1_sub_pos) hlogN_pos
    have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hden_m_pos hlogm_ge
    calc (m.primeCounting : ℝ)
        ≤ (1 + δ) * ((m : ℝ) / Real.log (m : ℝ)) := hpi_m
      _ ≤ (1 + δ) * (((1 + δ) * (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) /
            ((1 - δ) * (1 - u₁ - v₁) * Real.log (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div₀ (by positivity) hm_hi hden_m_pos hlogm_ge
      _ = ((1 + δ) ^ 2 / ((1 - δ) * (1 - u₁ - v₁))) *
            ((N : ℝ) / Real.log (N : ℝ)) *
            (((1 : ℝ) / (q₁ : ℝ)) * ((1 : ℝ) / (q₂ : ℝ))) := by
          field_simp [hden_m_pos.ne', hlogN_pos.ne', hq₁_pos.ne', hq₂_pos.ne']
  -- Sum over `pq` and compare with `Q₁ ×ˢ Q₂`:
  have hsub_prod :
      (orderedTriprimeBasePairs z N).filter (fun pq => pq.1 ∈ Q₁ ∧ pq.2 ∈ Q₂) ⊆ Q₁ ×ˢ Q₂ := by
    rintro ⟨q₁, q₂⟩ hpq
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hpq).2
  have hmult_le : (1 + δ) ^ 2 / (1 - δ) ≤ 1 + η := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hδ_pos, hδ_le16, hδ_leη]
  calc (∑ pq ∈ (orderedTriprimeBasePairs z N).filter (fun pq => pq.1 ∈ Q₁ ∧ pq.2 ∈ Q₂),
          ((((N + 2) / (pq.1 * pq.2)).primeCounting : ℝ)))
      ≤ ∑ pq ∈ (orderedTriprimeBasePairs z N).filter (fun pq => pq.1 ∈ Q₁ ∧ pq.2 ∈ Q₂),
          ((1 + δ) ^ 2 / ((1 - δ) * (1 - u₁ - v₁))) *
            ((N : ℝ) / Real.log (N : ℝ)) *
            (((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ))) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ pq ∈ Q₁ ×ˢ Q₂,
          ((1 + δ) ^ 2 / ((1 - δ) * (1 - u₁ - v₁))) *
            ((N : ℝ) / Real.log (N : ℝ)) *
            (((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun _ _ _ => by
          have : 0 < 1 - δ := by linarith
          positivity
    _ = (((1 + δ) ^ 2 / (1 - δ)) / (1 - u₁ - v₁)) *
          ((N : ℝ) / Real.log (N : ℝ)) *
          ((∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Q₂, (1 : ℝ) / (q : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_product]
        congr 1
        · rw [div_div]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
    _ ≤ ((1 + η) / (1 - u₁ - v₁)) *
          ((N : ℝ) / Real.log (N : ℝ)) * (L_lim + ε_p) := by
        have h1_nn : 0 ≤ (∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Q₂, (1 : ℝ) / (q : ℝ)) :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
            (Finset.sum_nonneg fun _ _ => by positivity)
        have hc_le : ((1 + δ) ^ 2 / (1 - δ)) / (1 - u₁ - v₁) ≤ (1 + η) / (1 - u₁ - v₁) :=
          div_le_div_of_nonneg_right hmult_le h1_sub_pos.le
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hc_le (by positivity))
          hprod_lt.le h1_nn (by positivity)
    _ ≤ ((1 + η) * (L_lim / (1 - u₁ - v₁)) + η) * ((N : ℝ) / Real.log (N : ℝ)) := by
        have hexp_eq :
            ((1 + η) / (1 - u₁ - v₁)) * (L_lim + ε_p) =
              (1 + η) * (L_lim / (1 - u₁ - v₁)) + η / 2 := by
          dsimp [ε_p]
          have h1η_ne : 1 + η ≠ 0 := by linarith
          field_simp [h1_sub_pos.ne', h1η_ne]
        have hrew :
            ((1 + η) / (1 - u₁ - v₁)) * ((N : ℝ) / Real.log (N : ℝ)) * (L_lim + ε_p) =
              (((1 + η) / (1 - u₁ - v₁)) * (L_lim + ε_p)) * ((N : ℝ) / Real.log (N : ℝ)) := by
          ring
        rw [hrew, hexp_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Coverage helper: every `(q₁, q₂) ∈ orderedTriprimeBasePairs ⌊N^{27/100}⌋₊ N` belongs to one
of the 4 exponent-cell families (`left`, `right`, `cap`, or `grid`). -/
private lemma orderedTriprimeBasePairs_mem_cells
    {N M : ℕ} (hN16 : 16 ≤ N)
    (h : ℝ) (hh_pos : 0 < h) (hh_le_1000 : h ≤ 1 / 1000)
    (hKh_eq : ((M + 1 : ℕ) : ℝ) * h = (1 / 3 : ℝ) - 27 / 100)
    (hNh_4 : 4 < (N : ℝ) ^ h)
    (hN15_4 : 4 < (N : ℝ) ^ (15 / 1000 : ℝ))
    (hN14_4 : 4 < (N : ℝ) ^ (1 / 4 : ℝ))
    {q₁ q₂ : ℕ}
    (hpq : (q₁, q₂) ∈ orderedTriprimeBasePairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N) :
    let K : ℕ := M + 1
    let a : ℕ → ℝ := fun i => 27 / 100 + (i : ℝ) * h
    let w_fn : ℕ → ℝ := fun i => ((1 - 3 * a i) / 2) / (K : ℝ)
    let b_fn : ℕ → ℕ → ℝ := fun i j => a i + (j : ℝ) * w_fn i
    (q₁ ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊).filter Nat.Prime ∧
      q₂ ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ ⌊(N : ℝ) ^ (38 / 100 : ℝ)⌋₊).filter Nat.Prime) ∨
    (q₁ ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(N : ℝ) ^ (1 / 3 + h)⌋₊).filter Nat.Prime ∧
      q₂ ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(N : ℝ) ^ (1 / 3 + h)⌋₊).filter Nat.Prime) ∨
    (∃ i ∈ Finset.range K,
      q₁ ∈ (Finset.Ioc ⌊(N : ℝ) ^ (a i)⌋₊ ⌊(N : ℝ) ^ (a (i + 1))⌋₊).filter Nat.Prime ∧
      q₂ ∈ (Finset.Ioc ⌊(N : ℝ) ^ ((1 - a i) / 2)⌋₊
        ⌊(N : ℝ) ^ ((1 - a i) / 2 + h)⌋₊).filter Nat.Prime) ∨
    (∃ ij ∈ Finset.range K ×ˢ Finset.range K,
      q₁ ∈ (Finset.Ioc ⌊(N : ℝ) ^ (a ij.1)⌋₊ ⌊(N : ℝ) ^ (a (ij.1 + 1))⌋₊).filter Nat.Prime ∧
      q₂ ∈ (Finset.Ioc ⌊(N : ℝ) ^ (b_fn ij.1 ij.2)⌋₊
        ⌊(N : ℝ) ^ (b_fn ij.1 (ij.2 + 1))⌋₊).filter Nat.Prime) := by
  intro K a w_fn b_fn
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hpq
  rcases hpq with ⟨⟨⟨hzq₁, _⟩, _⟩, hq₁_pr, hq₂_pr, hq₁₂, hsq⟩
  have hprod_r : (q₁ : ℝ) * (q₂ : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
    have h16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have h1 : ((q₁ * q₂ * q₂ : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hsq
    push_cast at h1
    have h2 : (q₁ : ℝ) * (q₂ : ℝ) ^ 2 = (q₁ : ℝ) * (q₂ : ℝ) * (q₂ : ℝ) := by ring
    linarith
  -- Helper: `(q₂ : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ α` and `0 < β` with `2 * β = α + 2 * δ` and `4 < N^δ`
  -- implies `q₂ ≤ ⌊N^β⌋₊`:
  have hrpow_sq_le_floor : ∀ {q : ℕ} (α β δ : ℝ),
      1 / 4 ≤ β → 4 < (N : ℝ) ^ δ → β * 2 = α + δ * 2 →
      (q : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ α → q ≤ ⌊(N : ℝ) ^ β⌋₊ := by
    intro q α β δ hβ_lo hNδ heq_exp hq_sq
    have hβ_4 : (4 : ℝ) ≤ (N : ℝ) ^ β :=
      le_trans hN14_4.le (Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ_lo)
    have hhalf : (1 / 2 : ℝ) * (N : ℝ) ^ β ≤ (N : ℝ) ^ β - 1 := by linarith
    have hpow2 : ((1 / 2 : ℝ) * (N : ℝ) ^ β) ^ 2 =
        (1 / 4 : ℝ) * (N : ℝ) ^ α * ((N : ℝ) ^ δ) ^ (2 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ β) 2,
        ← Real.rpow_natCast ((N : ℝ) ^ δ) 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
      have hexp_cast : β * ((2 : ℕ) : ℝ) = α + δ * ((2 : ℕ) : ℝ) := by
        push_cast; exact heq_exp
      have : (N : ℝ) ^ (β * (2 : ℕ)) = (N : ℝ) ^ α * (N : ℝ) ^ (δ * (2 : ℕ)) := by
        rw [← Real.rpow_add hN_pos, hexp_cast]
      rw [this]; ring
    have hrα_pos : (0 : ℝ) < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
    have hδ_sq16 : (16 : ℝ) < ((N : ℝ) ^ δ) ^ (2 : ℕ) := by nlinarith [hNδ]
    have hlt_sq : 4 * (N : ℝ) ^ α < ((N : ℝ) ^ β - 1) ^ 2 := by
      have h1 : 4 * (N : ℝ) ^ α < (1 / 4 : ℝ) * (N : ℝ) ^ α * ((N : ℝ) ^ δ) ^ (2 : ℕ) := by
        have := mul_lt_mul_of_pos_left hδ_sq16 (show (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ α by positivity)
        linarith
      calc 4 * (N : ℝ) ^ α < (1 / 4 : ℝ) * (N : ℝ) ^ α * ((N : ℝ) ^ δ) ^ (2 : ℕ) := h1
        _ = ((1 / 2 : ℝ) * (N : ℝ) ^ β) ^ 2 := hpow2.symm
        _ ≤ ((N : ℝ) ^ β - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
    have hfl : (N : ℝ) ^ β - 1 < ((⌊(N : ℝ) ^ β⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor _
    by_contra hnot; push Not at hnot
    have hgt : ((⌊(N : ℝ) ^ β⌋₊ : ℕ) : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hnot
    have : ((N : ℝ) ^ β - 1) ^ 2 < (q : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (hfl.trans hgt) (by linarith) (by decide)
    linarith
  have hIoc_cover : ∀ (A : ℕ → ℕ) (n x : ℕ), A 0 < x → x ≤ A n →
      ∃ k ∈ Finset.range n, A k < x ∧ x ≤ A (k + 1) := by
    intro A n
    induction n with
    | zero => intros _ h1 h2; omega
    | succ m ih =>
      intro x h0 h1
      by_cases hle : x ≤ A m
      · rcases ih x h0 hle with ⟨k, hk, hlo, hhi⟩
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hlo, hhi⟩
      · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), not_le.mp hle, h1⟩
  have hq₁_gt_lo : ⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ < q₁ := by
    have hsp : (N : ℝ) ^ (27 / 100 : ℝ) = (N : ℝ) ^ (27 / 100 - h) * (N : ℝ) ^ h := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (27 / 100 - h) := Real.one_le_rpow hN_ge1 (by linarith)
    have hfl1 : ((⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (27 / 100 - h) :=
      Nat.floor_le (by positivity)
    have hfl2 : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
    have hlt_z : ⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ < z := by
      exact_mod_cast (by rw [hsp] at hfl2; nlinarith : ((⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ : ℕ) : ℝ) < (z : ℝ))
    exact lt_of_lt_of_le hlt_z hzq₁
  have hq₁_le_hi : q₁ ≤ ⌊(N : ℝ) ^ (1 / 3 + h)⌋₊ := by
    have hq_sq : (q₁ : ℝ) ^ 2 ≤ (q₂ : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hq₁₂) 2
    have hcube : (q₁ : ℝ) ^ 3 ≤ 2 * (N : ℝ) := by
      have : (q₁ : ℝ) ^ 3 = (q₁ : ℝ) * (q₁ : ℝ) ^ 2 := by ring
      nlinarith [Nat.cast_nonneg (α := ℝ) q₁]
    have h13_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 + h) :=
      le_trans hN14_4.le (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
    have hhalf : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3 + h) ≤ (N : ℝ) ^ (1 / 3 + h) - 1 := by linarith
    have hpow3 : ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3 + h)) ^ 3 =
        (1 / 8 : ℝ) * (N : ℝ) * ((N : ℝ) ^ h) ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 + h)) 3,
        ← Real.rpow_natCast ((N : ℝ) ^ h) 3,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
      have : (N : ℝ) ^ ((1 / 3 + h) * (3 : ℕ)) =
          (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (h * (3 : ℕ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
      rw [this, Real.rpow_one]; ring
    have hh_cube16 : (16 : ℝ) < ((N : ℝ) ^ h) ^ (3 : ℕ) := by
      have : (16 : ℝ) < ((N : ℝ) ^ h) ^ (2 : ℕ) := by nlinarith [hNh_4]
      nlinarith [hNh_4]
    have hr3 : 2 * (N : ℝ) < ((N : ℝ) ^ (1 / 3 + h) - 1) ^ 3 := by
      have h1 : 2 * (N : ℝ) < (1 / 8 : ℝ) * (N : ℝ) * ((N : ℝ) ^ h) ^ (3 : ℕ) := by
        have := mul_lt_mul_of_pos_left hh_cube16 (show (0 : ℝ) < (1 / 8 : ℝ) * (N : ℝ) by positivity)
        linarith
      calc 2 * (N : ℝ) < (1 / 8 : ℝ) * (N : ℝ) * ((N : ℝ) ^ h) ^ (3 : ℕ) := h1
        _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3 + h)) ^ 3 := hpow3.symm
        _ ≤ ((N : ℝ) ^ (1 / 3 + h) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hhalf 3
    have hfl : (N : ℝ) ^ (1 / 3 + h) - 1 < ((⌊(N : ℝ) ^ (1 / 3 + h)⌋₊ : ℕ) : ℝ) :=
      Nat.sub_one_lt_floor _
    by_contra hnot; push Not at hnot
    have hgt : ((⌊(N : ℝ) ^ (1 / 3 + h)⌋₊ : ℕ) : ℝ) < (q₁ : ℝ) := Nat.cast_lt.mpr hnot
    have : ((N : ℝ) ^ (1 / 3 + h) - 1) ^ 3 < (q₁ : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (hfl.trans hgt) (by linarith) (by decide)
    linarith
  -- Helper: `⌊N^γ⌋₊ ≤ q₁` (`1 / 4 ≤ γ`) implies `(q₂ : ℝ)^2 ≤ 4 * N^{1 - γ}`:
  have hq₂_sq_of_lo : ∀ (γ : ℝ), 1 / 4 ≤ γ → ⌊(N : ℝ) ^ γ⌋₊ ≤ q₁ →
      (q₂ : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ (1 - γ) := by
    intro γ hγ hle_q₁
    have hγ_4 : (4 : ℝ) ≤ (N : ℝ) ^ γ :=
      le_trans hN14_4.le (Real.rpow_le_rpow_of_exponent_le hN_ge1 hγ)
    have hfl : (N : ℝ) ^ γ - 1 < ((⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor _
    have hq₁_r : (1 / 2 : ℝ) * (N : ℝ) ^ γ ≤ (q₁ : ℝ) := by
      have : ((⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ) ≤ (q₁ : ℝ) := Nat.cast_le.mpr hle_q₁
      linarith
    have hsp : (N : ℝ) ^ γ * (N : ℝ) ^ (1 - γ) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
    have hmul : ((1 / 2 : ℝ) * (N : ℝ) ^ γ) * (q₂ : ℝ) ^ 2 ≤
        (N : ℝ) ^ γ * (2 * (N : ℝ) ^ (1 - γ)) := by
      calc ((1 / 2 : ℝ) * (N : ℝ) ^ γ) * (q₂ : ℝ) ^ 2
          ≤ (q₁ : ℝ) * (q₂ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hq₁_r (sq_nonneg _)
        _ ≤ 2 * (N : ℝ) := hprod_r
        _ = 2 * ((N : ℝ) ^ γ * (N : ℝ) ^ (1 - γ)) := by rw [hsp]
        _ = (N : ℝ) ^ γ * (2 * (N : ℝ) ^ (1 - γ)) := by ring
    have hrγ_pos : (0 : ℝ) < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hN_pos γ
    nlinarith
  by_cases hq₁_le0 : q₁ ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  · left
    have hq₂_le38 : q₂ ≤ ⌊(N : ℝ) ^ (38 / 100 : ℝ)⌋₊ := by
      have hsq73 : (q₂ : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ (73 / 100 : ℝ) := by
        simpa only [show (1 : ℝ) - 27 / 100 = 73 / 100 by norm_num] using
          hq₂_sq_of_lo (27 / 100) (by norm_num) hzq₁
      exact hrpow_sq_le_floor (73 / 100) (38 / 100) (15 / 1000) (by norm_num) hN15_4 (by norm_num) hsq73
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₁_gt_lo, hq₁_le0⟩, hq₁_pr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hq₁_gt_lo hq₁₂, hq₂_le38⟩, hq₂_pr⟩⟩
  · by_cases hq₁_gt3 : ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ < q₁
    · right; left
      have hq₂_le_hi : q₂ ≤ ⌊(N : ℝ) ^ (1 / 3 + h)⌋₊ := by
        have hsq23 : (q₂ : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ (2 / 3 : ℝ) := by
          simpa only [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using
            hq₂_sq_of_lo (1 / 3) (by norm_num) (le_of_lt hq₁_gt3)
        exact hrpow_sq_le_floor (2 / 3) (1 / 3 + h) h (by linarith) hNh_4 (by ring) hsq23
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₁_gt3, hq₁_le_hi⟩, hq₁_pr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hq₁_gt3 hq₁₂, hq₂_le_hi⟩, hq₂_pr⟩⟩
    · have ha0_eq : a 0 = 27 / 100 := by dsimp [a]; simp
      have haK_eq : a K = 1 / 3 := by dsimp [a]; rw [hKh_eq]; ring
      have hq₁_gt0 : ⌊(N : ℝ) ^ (a 0)⌋₊ < q₁ := by rw [ha0_eq]; exact not_le.mp hq₁_le0
      have hq₁_leK : q₁ ≤ ⌊(N : ℝ) ^ (a K)⌋₊ := by rw [haK_eq]; exact not_lt.mp hq₁_gt3
      rcases hIoc_cover (fun i => ⌊(N : ℝ) ^ (a i)⌋₊) K q₁ hq₁_gt0 hq₁_leK with
        ⟨i, hi, hq₁_lo_i, hq₁_hi_i⟩
      have hi_lt : i < K := Finset.mem_range.mp hi
      have hai_lo : 27 / 100 ≤ a i := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
      have hai_hi : a i ≤ 1 / 3 := by
        have hi_le : (i : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_of_lt hi_lt)
        calc a i = 27 / 100 + (i : ℝ) * h := rfl
          _ ≤ 27 / 100 + (K : ℝ) * h := by nlinarith
          _ = 1 / 3 := by rw [hKh_eq]; ring
      have hq₂_le_top : q₂ ≤ ⌊(N : ℝ) ^ ((1 - a i) / 2 + h)⌋₊ :=
        hrpow_sq_le_floor (1 - a i) ((1 - a i) / 2 + h) h (by linarith) hNh_4 (by ring)
          (hq₂_sq_of_lo (a i) (by linarith) (le_of_lt hq₁_lo_i))
      by_cases hq₂_gt_mid : ⌊(N : ℝ) ^ ((1 - a i) / 2)⌋₊ < q₂
      · right; right; left
        exact ⟨i, hi,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₁_lo_i, hq₁_hi_i⟩, hq₁_pr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₂_gt_mid, hq₂_le_top⟩, hq₂_pr⟩⟩
      · right; right; right
        have hb0_eq : b_fn i 0 = a i := by dsimp [b_fn]; simp
        have hbK_eq : b_fn i K = (1 - a i) / 2 := by
          dsimp [b_fn, w_fn]; rw [mul_div_cancel₀ _ hK_pos.ne']; ring
        have hq₂_gt_b0 : ⌊(N : ℝ) ^ (b_fn i 0)⌋₊ < q₂ := by
          rw [hb0_eq]; exact lt_of_lt_of_le hq₁_lo_i hq₁₂
        have hq₂_le_bK : q₂ ≤ ⌊(N : ℝ) ^ (b_fn i K)⌋₊ := by
          rw [hbK_eq]; exact not_lt.mp hq₂_gt_mid
        rcases hIoc_cover (fun j => ⌊(N : ℝ) ^ (b_fn i j)⌋₊) K q₂ hq₂_gt_b0 hq₂_le_bK with
          ⟨j, hj, hq₂_lo_j, hq₂_hi_j⟩
        exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₁_lo_i, hq₁_hi_i⟩, hq₁_pr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₂_lo_j, hq₂_hi_j⟩, hq₂_pr⟩⟩

/-- Pure real-algebra grid bound combining the left/right boundary slabs, top caps, and interior
2D grid coefficients below `I_s + ε`. -/
private lemma triprimeGridAlgebra_bound
    {ε ε₁ : ℝ} {M : ℕ}
    (hε : 0 < ε) (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1) (hε₁_le : ε₁ ≤ ε / 4)
    (hM100 : 100 ≤ M) (hM_ceil : ⌈400 / ε₁⌉₊ ≤ M) :
    let K : ℕ := M + 1
    let h : ℝ := ((1 / 3 : ℝ) - 27 / 100) / (K : ℝ)
    let a : ℕ → ℝ := fun i => 27 / 100 + (i : ℝ) * h
    let w_fn : ℕ → ℝ := fun i => ((1 - 3 * a i) / 2) / (K : ℝ)
    let b_fn : ℕ → ℕ → ℝ := fun i j => a i + (j : ℝ) * w_fn i
    let η : ℝ := ε₁ / ((K : ℝ) ^ 2 + (K : ℝ) + 4)
    let I_s : ℝ := triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)
    Real.log ((27 / 100 : ℝ) / (27 / 100 - h)) *
      Real.log ((38 / 100 : ℝ) / (27 / 100 - h)) / (1 - 27 / 100 - 38 / 100) ≤ 16 * h ∧
    Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) *
      Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) / (1 - (1 / 3 + h) - (1 / 3 + h)) ≤ 36 * h ∧
    (∑ i ∈ Finset.range K,
      Real.log (a (i + 1) / a i) *
        Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) /
        (1 - a (i + 1) - ((1 - a i) / 2 + h))) ≤ 4 * h ∧
    (∑ ij ∈ Finset.range K ×ˢ Finset.range K,
      Real.log (a (ij.1 + 1) / a ij.1) *
        Real.log (b_fn ij.1 (ij.2 + 1) / b_fn ij.1 ij.2) /
        (1 - a (ij.1 + 1) - b_fn ij.1 (ij.2 + 1))) ≤
      (1 + 10 * h) * (80 * h + I_s) ∧
    ((1 + η) * (16 * h) + η) + ((1 + η) * (36 * h) + η) +
      ((1 + η) * (4 * h) + (K : ℝ) * η) +
      ((1 + η) * ((1 + 10 * h) * (80 * h + I_s)) + (K : ℝ) ^ 2 * η) ≤ I_s + ε := by
  intro K h a w_fn b_fn η I_s
  have hK_ge101 : 101 ≤ K := by dsimp [K]; omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hh_pos : 0 < h := div_pos (by norm_num) hK_pos
  have hh_le_1000 : h ≤ 1 / 1000 := by
    dsimp [h]; rw [div_le_iff₀ hK_pos]
    have : (101 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_ge101
    linarith
  have h200h_le : 200 * h ≤ ε₁ := by
    dsimp [h]
    have hK_ge_c : 400 / ε₁ ≤ (K : ℝ) := by
      have : ⌈400 / ε₁⌉₊ ≤ K := by dsimp [K]; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr this)
    rw [mul_div_assoc', div_le_iff₀ hK_pos]
    have h1 : 400 ≤ (K : ℝ) * ε₁ := (div_le_iff₀ hε₁_pos).mp hK_ge_c
    linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ ε₁ / 4 := by
    dsimp [η]
    refine div_le_div_of_nonneg_left hε₁_pos.le (by norm_num) ?_
    nlinarith [hK_pos]
  have ha_bounds : ∀ i ≤ K, 27 / 100 ≤ a i ∧ a i ≤ 1 / 3 := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hi
    constructor
    · dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    · have hKh : (K : ℝ) * h = (1 / 3 : ℝ) - 27 / 100 := mul_div_cancel₀ _ hK_pos.ne'
      calc a i = 27 / 100 + (i : ℝ) * h := rfl
        _ ≤ 27 / 100 + (K : ℝ) * h := by nlinarith
        _ = 1 / 3 := by rw [hKh]; ring
  have hlog_div_le : ∀ {x y : ℝ}, 0 < x → x ≤ y → Real.log (y / x) ≤ (y - x) / x := by
    intro x y hx hxy
    have hpos : 0 < y / x := div_pos (lt_of_lt_of_le hx hxy) hx
    have h1 : Real.log (y / x) ≤ y / x - 1 := by
      rw [Real.log_le_iff_le_exp hpos]
      linarith [Real.add_one_le_exp (y / x - 1)]
    have h2 : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
    linarith
  have hcoef_left :
      Real.log ((27 / 100 : ℝ) / (27 / 100 - h)) *
        Real.log ((38 / 100 : ℝ) / (27 / 100 - h)) / (1 - 27 / 100 - 38 / 100) ≤ 16 * h := by
    have hl1 : Real.log ((27 / 100 : ℝ) / (27 / 100 - h)) ≤ 4 * h := by
      calc Real.log ((27 / 100 : ℝ) / (27 / 100 - h))
          ≤ ((27 / 100 : ℝ) - (27 / 100 - h)) / (27 / 100 - h) :=
            hlog_div_le (by linarith) (by linarith)
        _ = h / (27 / 100 - h) := by ring
        _ ≤ h / (1 / 4 : ℝ) := div_le_div_of_nonneg_left hh_pos.le (by norm_num) (by linarith)
        _ = 4 * h := by ring
    have hl2 : Real.log ((38 / 100 : ℝ) / (27 / 100 - h)) ≤ 1 := by
      calc Real.log ((38 / 100 : ℝ) / (27 / 100 - h))
          ≤ ((38 / 100 : ℝ) - (27 / 100 - h)) / (27 / 100 - h) :=
            hlog_div_le (by linarith) (by linarith)
        _ ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hl2_nn : 0 ≤ Real.log ((38 / 100 : ℝ) / (27 / 100 - h)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    have hprod_l : Real.log ((27 / 100 : ℝ) / (27 / 100 - h)) *
        Real.log ((38 / 100 : ℝ) / (27 / 100 - h)) ≤ 4 * h := by
      nlinarith only [hl1, hl2, hl2_nn, hh_pos]
    calc _ ≤ (4 * h) / (1 - 27 / 100 - 38 / 100) :=
          div_le_div_of_nonneg_right hprod_l (by norm_num)
      _ = (400 / 35 : ℝ) * h := by ring
      _ ≤ 16 * h := by linarith only [hh_pos]
  have hcoef_right :
      Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) *
        Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) / (1 - (1 / 3 + h) - (1 / 3 + h)) ≤ 36 * h := by
    have hr1 : Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) ≤ 3 * h := by
      calc Real.log ((1 / 3 + h) / (1 / 3 : ℝ))
          ≤ ((1 / 3 + h) - (1 / 3 : ℝ)) / (1 / 3 : ℝ) :=
            hlog_div_le (by norm_num) (by linarith only [hh_pos])
        _ = 3 * h := by ring
    have hr1_nn : 0 ≤ Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) :=
      Real.log_nonneg ((one_le_div (by norm_num)).mpr (by linarith only [hh_pos]))
    have hprod_r : Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) *
        Real.log ((1 / 3 + h) / (1 / 3 : ℝ)) ≤ 9 * h := by
      nlinarith only [hr1, hr1_nn, hh_pos, hh_le_1000]
    have hden_ge : (1 / 4 : ℝ) ≤ 1 - (1 / 3 + h) - (1 / 3 + h) := by linarith only [hh_le_1000]
    calc _ ≤ (9 * h) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hprod_r (by norm_num) hden_ge
      _ = 36 * h := by ring
  have hcoef_caps :
      (∑ i ∈ Finset.range K,
        Real.log (a (i + 1) / a i) *
          Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) /
          (1 - a (i + 1) - ((1 - a i) / 2 + h))) ≤ 4 * h := by
    have hpt_c : ∀ i ∈ Finset.range K,
        Real.log (a (i + 1) / a i) *
          Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) /
          (1 - a (i + 1) - ((1 - a i) / 2 + h)) ≤ 48 * h ^ 2 := by
      intro i hi
      have hi_lt : i < K := Finset.mem_range.mp hi
      rcases ha_bounds i (le_of_lt hi_lt) with ⟨hai_lo, hai_hi⟩
      rcases ha_bounds (i + 1) hi_lt with ⟨_, hai1_hi⟩
      have hai1_eq : a (i + 1) = a i + h := by dsimp [a]; push_cast; ring
      have hc1 : Real.log (a (i + 1) / a i) ≤ 4 * h := by
        calc Real.log (a (i + 1) / a i) ≤ (a (i + 1) - a i) / a i :=
              hlog_div_le (by linarith only [hai_lo]) (by linarith only [hai1_eq, hh_pos])
          _ = h / a i := by rw [hai1_eq]; ring
          _ ≤ h / (1 / 4 : ℝ) := div_le_div_of_nonneg_left hh_pos.le (by norm_num) (by linarith only [hai_lo])
          _ = 4 * h := by ring
      have hc2 : Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) ≤ 3 * h := by
        calc Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2))
            ≤ (((1 - a i) / 2 + h) - (1 - a i) / 2) / ((1 - a i) / 2) :=
              hlog_div_le (by linarith only [hai_hi]) (by linarith only [hh_pos])
          _ = h / ((1 - a i) / 2) := by ring
          _ ≤ h / (1 / 3 : ℝ) := div_le_div_of_nonneg_left hh_pos.le (by norm_num) (by linarith only [hai_hi])
          _ = 3 * h := by ring
      have hc2_nn : 0 ≤ Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) :=
        Real.log_nonneg ((one_le_div (by linarith only [hai_hi])).mpr (by linarith only [hh_pos]))
      have hden_ge : (1 / 4 : ℝ) ≤ 1 - a (i + 1) - ((1 - a i) / 2 + h) := by
        linarith only [hai_lo, hai1_hi, hai1_eq, hh_le_1000]
      have hprod_c : Real.log (a (i + 1) / a i) *
          Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) ≤ (4 * h) * (3 * h) := by
        nlinarith only [hc1, hc2, hc2_nn, hh_pos]
      calc _ ≤ ((4 * h) * (3 * h)) / (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity) hprod_c (by norm_num) hden_ge
        _ = 48 * h ^ 2 := by ring
    have hKh : (K : ℝ) * h = 19 / 300 := by
      have : (K : ℝ) * h = (1 / 3 : ℝ) - 27 / 100 := mul_div_cancel₀ _ hK_pos.ne'
      linarith
    calc (∑ i ∈ Finset.range K, _) ≤ ∑ _i ∈ Finset.range K, 48 * h ^ 2 := Finset.sum_le_sum hpt_c
      _ = (K : ℝ) * (48 * h ^ 2) := by simp
      _ = 48 * ((K : ℝ) * h) * h := by ring
      _ = (48 * (19 / 300 : ℝ)) * h := by rw [hKh]
      _ ≤ 4 * h := by linarith only [hh_pos]
  have hcoef_grid :
      (∑ ij ∈ Finset.range K ×ˢ Finset.range K,
        Real.log (a (ij.1 + 1) / a ij.1) *
          Real.log (b_fn ij.1 (ij.2 + 1) / b_fn ij.1 ij.2) /
          (1 - a (ij.1 + 1) - b_fn ij.1 (ij.2 + 1))) ≤
      (1 + 10 * h) * (80 * h + I_s) := by
    rw [Finset.sum_product]
    have hinner_i : ∀ i ∈ Finset.range K,
        (∑ j ∈ Finset.range K,
          Real.log (a (i + 1) / a i) *
            Real.log (b_fn i (j + 1) / b_fn i j) /
            (1 - a (i + 1) - b_fn i (j + 1))) ≤
        (1 + 10 * h) *
          (72 * h ^ 2 + h * (Real.log (1 / a i - 2) / (a i * (1 - a i)))) := by
      intro i hi
      have hi_lt : i < K := Finset.mem_range.mp hi
      rcases ha_bounds i (le_of_lt hi_lt) with ⟨hai_lo, _⟩
      rcases ha_bounds (i + 1) hi_lt with ⟨_, hai1_hi⟩
      have hai1_eq : a (i + 1) = a i + h := by dsimp [a]; push_cast; ring
      have hai_lt3 : a i < 1 / 3 := by linarith only [hai1_hi, hai1_eq, hh_pos]
      have hw_le : w_fn i ≤ (3 / 2 : ℝ) * h := by
        dsimp [w_fn, h]
        rw [div_le_iff₀ hK_pos]
        have hKh : (K : ℝ) * (((1 / 3 : ℝ) - 27 / 100) / (K : ℝ)) = 19 / 300 := by
          rw [mul_div_cancel₀ _ hK_pos.ne']; norm_num
        linarith only [hai_lo, hKh]
      have hlog_ai : Real.log (a (i + 1) / a i) ≤ h / a i := by
        calc Real.log (a (i + 1) / a i) ≤ (a (i + 1) - a i) / a i :=
              hlog_div_le (by linarith only [hai_lo]) (by linarith only [hai1_eq, hh_pos])
          _ = h / a i := by rw [hai1_eq]; ring
      have hlog_ai_nn : 0 ≤ Real.log (a (i + 1) / a i) :=
        Real.log_nonneg ((one_le_div (by linarith only [hai_lo])).mpr (by linarith only [hai1_eq, hh_pos]))
      have hpt_j : ∀ j ∈ Finset.range K,
          Real.log (a (i + 1) / a i) *
            Real.log (b_fn i (j + 1) / b_fn i j) /
            (1 - a (i + 1) - b_fn i (j + 1)) ≤
          (1 + 10 * h) * (h / a i) *
            (Real.log (b_fn i (j + 1) / b_fn i j) / (1 - a i - b_fn i j)) := by
        intro j hj
        have hj_lt : j < K := Finset.mem_range.mp hj
        have hw_pos : 0 < w_fn i := div_pos (by linarith only [hai_lt3]) hK_pos
        have hbj_lo : a i ≤ b_fn i j := by dsimp [b_fn]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hbj1_eq : b_fn i (j + 1) = b_fn i j + w_fn i := by dsimp [b_fn]; push_cast; ring
        have hbj1_hi : b_fn i (j + 1) ≤ (1 - a i) / 2 := by
          have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj_lt
          have hKw : (K : ℝ) * w_fn i = (1 - 3 * a i) / 2 := mul_div_cancel₀ _ hK_pos.ne'
          calc b_fn i (j + 1) = a i + ((j + 1 : ℕ) : ℝ) * w_fn i := rfl
            _ ≤ a i + (K : ℝ) * w_fn i := by nlinarith only [hj1_le, hw_pos]
            _ = (1 - a i) / 2 := by rw [hKw]; ring
        have hbj_hi : b_fn i j ≤ (1 - a i) / 2 := by linarith only [hbj1_eq, hw_pos, hbj1_hi]
        have hden0_ge : 1 / 3 ≤ 1 - a i - b_fn i j := by linarith only [hai_lt3, hbj_hi]
        have hden1_ge : (1 - 9 * h) * (1 - a i - b_fn i j) ≤ 1 - a (i + 1) - b_fn i (j + 1) := by
          rw [hai1_eq, hbj1_eq]
          have hhw : h + w_fn i ≤ 3 * h := by linarith only [hw_le, hh_pos]
          have h39 : 3 * h ≤ 9 * h * (1 - a i - b_fn i j) := by
            nlinarith only [hh_pos, hden0_ge]
          linarith only [hhw, h39]
        have h19_le : 1 / (1 - 9 * h) ≤ 1 + 10 * h := by
          rw [div_le_iff₀ (by linarith only [hh_le_1000])]
          nlinarith only [hh_pos, hh_le_1000]
        have hlog_bj_nn : 0 ≤ Real.log (b_fn i (j + 1) / b_fn i j) :=
          Real.log_nonneg ((one_le_div (by linarith only [hai_lo, hbj_lo])).mpr
            (by linarith only [hbj1_eq, hw_pos]))
        have hden_pos1 : 0 < (1 - 9 * h) * (1 - a i - b_fn i j) :=
          mul_pos (by linarith only [hh_le_1000]) (by linarith only [hden0_ge])
        calc Real.log (a (i + 1) / a i) *
              Real.log (b_fn i (j + 1) / b_fn i j) /
              (1 - a (i + 1) - b_fn i (j + 1))
            ≤ ((h / a i) * Real.log (b_fn i (j + 1) / b_fn i j)) /
                ((1 - 9 * h) * (1 - a i - b_fn i j)) :=
              div_le_div₀ (mul_nonneg (div_nonneg hh_pos.le (by linarith only [hai_lo])) hlog_bj_nn)
                (mul_le_mul_of_nonneg_right hlog_ai hlog_bj_nn) hden_pos1 hden1_ge
          _ = (1 / (1 - 9 * h)) * (h / a i) *
                (Real.log (b_fn i (j + 1) / b_fn i j) / (1 - a i - b_fn i j)) := by
              rw [← div_div]; ring
          _ ≤ (1 + 10 * h) * (h / a i) *
                (Real.log (b_fn i (j + 1) / b_fn i j) / (1 - a i - b_fn i j)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h19_le (div_nonneg hh_pos.le (by linarith only [hai_lo])))
                (div_nonneg hlog_bj_nn (by linarith only [hden0_ge]))
      have hin := (triprimeInnerIntegral_bound (u := a i) (by linarith only [hai_lo]) hai_lt3 M).2
      have hhai_le4 : h / a i ≤ 4 * h := by
        calc h / a i ≤ h / (1 / 4 : ℝ) :=
              div_le_div_of_nonneg_left hh_pos.le (by norm_num) (by linarith only [hai_lo])
          _ = 4 * h := by ring
      have h10h_nn : 0 ≤ 1 + 10 * h := by linarith only [hh_pos]
      have hhai_nn : 0 ≤ h / a i := div_nonneg hh_pos.le (by linarith only [hai_lo])
      have hw_pos : 0 < w_fn i := div_pos (by linarith only [hai_lt3]) hK_pos
      calc (∑ j ∈ Finset.range K, _)
          ≤ ∑ j ∈ Finset.range K,
              (1 + 10 * h) * (h / a i) *
                (Real.log (b_fn i (j + 1) / b_fn i j) / (1 - a i - b_fn i j)) :=
            Finset.sum_le_sum hpt_j
        _ = (1 + 10 * h) * (h / a i) *
              ∑ j ∈ Finset.range K,
                Real.log (b_fn i (j + 1) / b_fn i j) / (1 - a i - b_fn i j) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 + 10 * h) * (h / a i) *
              (12 * w_fn i + Real.log (1 / a i - 2) / (1 - a i)) :=
            mul_le_mul_of_nonneg_left hin (mul_nonneg h10h_nn hhai_nn)
        _ = (1 + 10 * h) *
              ((h / a i) * (12 * w_fn i) +
                h * (Real.log (1 / a i - 2) / (a i * (1 - a i)))) := by
            have hai_ne : a i ≠ 0 := by linarith only [hai_lo]
            have h1ai_ne : 1 - a i ≠ 0 := by linarith only [hai_lt3]
            field_simp [hai_ne, h1ai_ne]
        _ ≤ (1 + 10 * h) *
              (72 * h ^ 2 + h * (Real.log (1 / a i - 2) / (a i * (1 - a i)))) := by
            refine mul_le_mul_of_nonneg_left ?_ h10h_nn
            have hmw : (h / a i) * (12 * w_fn i) ≤ (4 * h) * (12 * ((3 / 2 : ℝ) * h)) :=
              mul_le_mul hhai_le4 (by linarith only [hw_le]) (by linarith only [hw_pos]) (by linarith only [hh_pos])
            linarith only [hmw]
    have hout := triprimeOuterIntegral_bound M
    dsimp only at hout
    have hKh : (K : ℝ) * h = 19 / 300 := by
      have : (K : ℝ) * h = (1 / 3 : ℝ) - 27 / 100 := mul_div_cancel₀ _ hK_pos.ne'
      linarith
    have h10h_nn : 0 ≤ 1 + 10 * h := by linarith only [hh_pos]
    calc (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, _)
        ≤ ∑ i ∈ Finset.range K,
            (1 + 10 * h) *
              (72 * h ^ 2 + h * (Real.log (1 / a i - 2) / (a i * (1 - a i)))) :=
          Finset.sum_le_sum hinner_i
      _ = (1 + 10 * h) *
            ((K : ℝ) * (72 * h ^ 2) +
              ∑ i ∈ Finset.range K, h * (Real.log (1 / a i - 2) / (a i * (1 - a i)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ (1 + 10 * h) *
            (72 * ((K : ℝ) * h) * h + (6 * h + I_s)) := by
          refine mul_le_mul_of_nonneg_left ?_ h10h_nn
          have heq72 : (K : ℝ) * (72 * h ^ 2) = 72 * ((K : ℝ) * h) * h := by ring
          exact add_le_add heq72.le hout
      _ ≤ (1 + 10 * h) * (80 * h + I_s) := by
          refine mul_le_mul_of_nonneg_left ?_ h10h_nn
          rw [hKh]; linarith only [hh_pos]
  have hIs_le1 : I_s ≤ 1 := by dsimp [I_s]; linarith [triprimeSimpsonDiff_27_100_le]
  have hη_tot : ((K : ℝ) ^ 2 + (K : ℝ) + 2) * η ≤ ε₁ := by
    have hden_pos : 0 < (K : ℝ) ^ 2 + (K : ℝ) + 4 := by positivity
    calc ((K : ℝ) ^ 2 + (K : ℝ) + 2) * η
        ≤ ((K : ℝ) ^ 2 + (K : ℝ) + 4) * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      _ = ε₁ := mul_div_cancel₀ _ hden_pos.ne'
  have hcoef_total :
      ((1 + η) * (16 * h) + η) + ((1 + η) * (36 * h) + η) +
        ((1 + η) * (4 * h) + (K : ℝ) * η) +
        ((1 + η) * ((1 + 10 * h) * (80 * h + I_s)) + (K : ℝ) ^ 2 * η) ≤
      I_s + ε := by
    have hη_le1 : η ≤ 1 := by linarith only [hη_le, hε₁_le1]
    have hgrid_exp : (1 + 10 * h) * (80 * h + I_s) ≤ I_s + 100 * h := by
      nlinarith only [hh_pos, hh_le_1000, hIs_le1]
    have hsum_h :
        (1 + η) * (16 * h + 36 * h + 4 * h + (I_s + 100 * h)) ≤
          I_s + 2 * ε₁ + η := by
      nlinarith only [hh_pos, h200h_le, hη_le1, hIs_le1, hη_pos]
    have hcomb : ((1 + η) * (16 * h) + η) + ((1 + η) * (36 * h) + η) +
        ((1 + η) * (4 * h) + (K : ℝ) * η) +
        ((1 + η) * ((1 + 10 * h) * (80 * h + I_s)) + (K : ℝ) ^ 2 * η) ≤
        (1 + η) * (16 * h + 36 * h + 4 * h + (I_s + 100 * h)) +
          ((K : ℝ) ^ 2 + (K : ℝ) + 2) * η := by
      nlinarith only [hgrid_exp, hη_pos]
    linarith only [hcomb, hsum_h, hη_tot, hη_le, hε₁_le, hε]
  exact ⟨hcoef_left, hcoef_right, hcoef_caps, hcoef_grid, hcoef_total⟩

/-- **Unconditional `WeakPNT` Asymptotic Upper Bound on `(orderedTriprimeTriples z z N).card`**:
For every `ε > 0`, eventually for all `N` (with `z = ⌊N^{27/100}⌋₊`),
`((orderedTriprimeTriples z z N).card : ℝ) ≤ (triprimeSimpsonAntideriv (1/3) - triprimeSimpsonAntideriv (27/100) + ε) * (N / log N)`. -/
theorem eventually_orderedTriprimeTriples_card_le
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      ((orderedTriprimeTriples z z N).card : ℝ) ≤
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100) + ε) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
  obtain ⟨ε₁, hε₁_pos, hε₁_le1, hε₁_le⟩ :
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ε₁ ≤ ε / 4 :=
    ⟨min 1 (ε / 4), lt_min zero_lt_one (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M, hM100, hM_ceil⟩ :
      ∃ M : ℕ, 100 ≤ M ∧ ⌈400 / ε₁⌉₊ ≤ M :=
    ⟨max 100 ⌈400 / ε₁⌉₊, le_max_left _ _, le_max_right _ _⟩
  let K : ℕ := M + 1
  have hK_ge101 : 101 ≤ K := by dsimp [K]; omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  let h : ℝ := ((1 / 3 : ℝ) - 27 / 100) / (K : ℝ)
  have hh_pos : 0 < h := div_pos (by norm_num) hK_pos
  have hh_le_1000 : h ≤ 1 / 1000 := by
    dsimp [h]
    rw [div_le_iff₀ hK_pos]
    have h101 : (101 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_ge101
    linarith only [h101]
  let a : ℕ → ℝ := fun i => 27 / 100 + (i : ℝ) * h
  let w_fn : ℕ → ℝ := fun i => ((1 - 3 * a i) / 2) / (K : ℝ)
  let b_fn : ℕ → ℕ → ℝ := fun i j => a i + (j : ℝ) * w_fn i
  let η : ℝ := ε₁ / ((K : ℝ) ^ 2 + (K : ℝ) + 4)
  let I_s : ℝ := triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have ha_bounds : ∀ i ≤ K, 27 / 100 ≤ a i ∧ a i ≤ 1 / 3 := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hi
    constructor
    · dsimp [a]; nlinarith only [hh_pos, Nat.cast_nonneg (α := ℝ) i]
    · have hKh : (K : ℝ) * h = (1 / 3 : ℝ) - 27 / 100 := mul_div_cancel₀ _ hK_pos.ne'
      calc a i = 27 / 100 + (i : ℝ) * h := rfl
        _ ≤ 27 / 100 + (K : ℝ) * h := by nlinarith only [hh_pos, hi_le]
        _ = 1 / 3 := by rw [hKh]; ring
  rcases triprimeGridAlgebra_bound hε hε₁_pos hε₁_le1 hε₁_le hM100 hM_ceil with
    ⟨hcoef_left, hcoef_right, hcoef_caps, hcoef_grid, hcoef_total⟩
  -- Eventual cell bounds via finite conjunctions:
  have hev_left := eventually_triprimeCell_sum_le
    (u₀ := 27 / 100 - h) (u₁ := 27 / 100) (v₀ := 27 / 100 - h) (v₁ := 38 / 100) (η := η)
    (by linarith only [hh_le_1000]) (by linarith only [hh_pos])
    (by linarith only [hh_le_1000]) (by linarith only [hh_pos]) (by norm_num) hη_pos
  have hev_right := eventually_triprimeCell_sum_le
    (u₀ := 1 / 3) (u₁ := 1 / 3 + h) (v₀ := 1 / 3) (v₁ := 1 / 3 + h) (η := η)
    (by norm_num) (by linarith only [hh_pos]) (by norm_num) (by linarith only [hh_pos])
    (by linarith only [hh_le_1000]) hη_pos
  have hev_caps : ∀ᶠ N : ℕ in atTop,
      ∀ i ∈ Finset.range K,
        let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        let Q₁ := (Finset.Ioc ⌊(N : ℝ) ^ (a i)⌋₊ ⌊(N : ℝ) ^ (a (i + 1))⌋₊).filter Nat.Prime
        let Q₂ := (Finset.Ioc ⌊(N : ℝ) ^ ((1 - a i) / 2)⌋₊
          ⌊(N : ℝ) ^ ((1 - a i) / 2 + h)⌋₊).filter Nat.Prime
        (∑ pq ∈ (orderedTriprimeBasePairs z N).filter (fun pq => pq.1 ∈ Q₁ ∧ pq.2 ∈ Q₂),
          ((((N + 2) / (pq.1 * pq.2)).primeCounting : ℝ))) ≤
        ((1 + η) * (Real.log (a (i + 1) / a i) *
            Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) /
            (1 - a (i + 1) - ((1 - a i) / 2 + h))) + η) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
    rw [ Filter.eventually_all_finset ]
    intro i hi
    have hi_lt : i < K := Finset.mem_range.mp hi
    rcases ha_bounds i (le_of_lt hi_lt) with ⟨hai_lo, hai_hi⟩
    rcases ha_bounds (i + 1) hi_lt with ⟨_, hai1_hi⟩
    have hai1_eq : a (i + 1) = a i + h := by dsimp [a]; push_cast; ring
    exact eventually_triprimeCell_sum_le
      (by linarith only [hai_lo]) (by linarith only [hai1_eq, hh_pos])
      (by linarith only [hai_hi]) (by linarith only [hh_pos])
      (by linarith only [hai1_eq, hai_hi, hh_le_1000]) hη_pos
  have hev_grid : ∀ᶠ N : ℕ in atTop,
      ∀ ij ∈ Finset.range K ×ˢ Finset.range K,
        let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        let i := ij.1; let j := ij.2
        let Q₁ := (Finset.Ioc ⌊(N : ℝ) ^ (a i)⌋₊ ⌊(N : ℝ) ^ (a (i + 1))⌋₊).filter Nat.Prime
        let Q₂ := (Finset.Ioc ⌊(N : ℝ) ^ (b_fn i j)⌋₊ ⌊(N : ℝ) ^ (b_fn i (j + 1))⌋₊).filter Nat.Prime
        (∑ pq ∈ (orderedTriprimeBasePairs z N).filter (fun pq => pq.1 ∈ Q₁ ∧ pq.2 ∈ Q₂),
          ((((N + 2) / (pq.1 * pq.2)).primeCounting : ℝ))) ≤
        ((1 + η) * (Real.log (a (i + 1) / a i) *
            Real.log (b_fn i (j + 1) / b_fn i j) /
            (1 - a (i + 1) - b_fn i (j + 1))) + η) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
    rw [ Filter.eventually_all_finset ]
    rintro ⟨i, j⟩ hij
    dsimp only
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    have hi_lt : i < K := Finset.mem_range.mp hi
    have hj_lt : j < K := Finset.mem_range.mp hj
    rcases ha_bounds i (le_of_lt hi_lt) with ⟨hai_lo, hai_hi⟩
    rcases ha_bounds (i + 1) hi_lt with ⟨_, hai1_hi⟩
    have hai1_eq : a (i + 1) = a i + h := by dsimp [a]; push_cast; ring
    have hai_lt3 : a i < 1 / 3 := by linarith only [hai1_eq, hai1_hi, hh_pos]
    have hw_pos : 0 < w_fn i := div_pos (by linarith only [hai_lt3]) hK_pos
    have hbj_lo : a i ≤ b_fn i j := by
      dsimp [b_fn]; nlinarith only [hw_pos, Nat.cast_nonneg (α := ℝ) j]
    have hbj1_eq : b_fn i (j + 1) = b_fn i j + w_fn i := by dsimp [b_fn]; push_cast; ring
    have hbj1_hi : b_fn i (j + 1) ≤ (1 - a i) / 2 := by
      have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj_lt
      have hKw : (K : ℝ) * w_fn i = (1 - 3 * a i) / 2 := mul_div_cancel₀ _ hK_pos.ne'
      calc b_fn i (j + 1) = a i + ((j + 1 : ℕ) : ℝ) * w_fn i := rfl
        _ ≤ a i + (K : ℝ) * w_fn i := by nlinarith only [hw_pos, hj1_le]
        _ = (1 - a i) / 2 := by rw [hKw]; ring
    exact eventually_triprimeCell_sum_le
      (by linarith only [hai_lo]) (by linarith only [hai1_eq, hh_pos])
      (by linarith only [hai_lo, hbj_lo]) (by linarith only [hbj1_eq, hw_pos])
      (by linarith only [hai1_eq, hbj1_hi, hai_hi, hh_le_1000]) hη_pos
  -- Eventual rpow separation inequalities guaranteeing 100% coverage of `orderedTriprimeBasePairs z N`:
  have hr_h : Tendsto (fun N : ℕ => (N : ℝ) ^ h) atTop atTop :=
    (tendsto_rpow_atTop hh_pos).comp tendsto_natCast_atTop_atTop
  have hr_15 : Tendsto (fun N : ℕ => (N : ℝ) ^ (15 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 15 / 1000)).comp tendsto_natCast_atTop_atTop
  have hr_14 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16, hev_left, hev_right, hev_caps, hev_grid,
    hr_h.eventually_gt_atTop 4, hr_15.eventually_gt_atTop 4, hr_14.eventually_gt_atTop 4]
    with N hN16 hleft hright hcaps hgrid hNh_4 hN15_4 hN14_4
  dsimp only at hleft hright hcaps hgrid ⊢
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  -- Step 1: Fiberwise `primeCounting` bound `(orderedTriprimeTriples z z N).card ≤ ∑_{pq} π((N + 2)/(pq.1 * pq.2))`:
  have hcard_le_sum :
      ((orderedTriprimeTriples z z N).card : ℝ) ≤
        ∑ pq ∈ orderedTriprimeBasePairs z N,
          ((((N + 2) / (pq.1 * pq.2)).primeCounting : ℝ)) := by
    unfold orderedTriprimeTriples
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun pq _ => ?_
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    refine Nat.cast_le.mpr (Finset.card_le_card fun q₃ hq₃ => ?_)
    rcases Finset.mem_filter.mp hq₃ with ⟨hq₃_icc, hq₃_pr, _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq₃_icc).2), hq₃_pr⟩
  -- Step 2: Every `pq ∈ orderedTriprimeBasePairs z N` lies in at least one of the 4 cell families!
  let C_left := (orderedTriprimeBasePairs z N).filter (fun pq =>
    pq.1 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊).filter Nat.Prime ∧
    pq.2 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 - h)⌋₊ ⌊(N : ℝ) ^ (38 / 100 : ℝ)⌋₊).filter Nat.Prime)
  let C_right := (orderedTriprimeBasePairs z N).filter (fun pq =>
    pq.1 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(N : ℝ) ^ (1 / 3 + h)⌋₊).filter Nat.Prime ∧
    pq.2 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(N : ℝ) ^ (1 / 3 + h)⌋₊).filter Nat.Prime)
  let C_cap (i : ℕ) := (orderedTriprimeBasePairs z N).filter (fun pq =>
    pq.1 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (a i)⌋₊ ⌊(N : ℝ) ^ (a (i + 1))⌋₊).filter Nat.Prime ∧
    pq.2 ∈ (Finset.Ioc ⌊(N : ℝ) ^ ((1 - a i) / 2)⌋₊
      ⌊(N : ℝ) ^ ((1 - a i) / 2 + h)⌋₊).filter Nat.Prime)
  let C_grid (ij : ℕ × ℕ) := (orderedTriprimeBasePairs z N).filter (fun pq =>
    pq.1 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (a ij.1)⌋₊ ⌊(N : ℝ) ^ (a (ij.1 + 1))⌋₊).filter Nat.Prime ∧
    pq.2 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (b_fn ij.1 ij.2)⌋₊
      ⌊(N : ℝ) ^ (b_fn ij.1 (ij.2 + 1))⌋₊).filter Nat.Prime)
  have hcover_all :
      orderedTriprimeBasePairs z N ⊆
        C_left ∪ C_right ∪ (Finset.range K).biUnion C_cap ∪
          (Finset.range K ×ˢ Finset.range K).biUnion C_grid := by
    rintro ⟨q₁, q₂⟩ hpq
    have hKh_eq : ((M + 1 : ℕ) : ℝ) * h = (1 / 3 : ℝ) - 27 / 100 :=
      mul_div_cancel₀ _ hK_pos.ne'
    rcases orderedTriprimeBasePairs_mem_cells hN16 h hh_pos hh_le_1000 hKh_eq
      hNh_4 hN15_4 hN14_4 hpq with h1 | h2 | ⟨i, hi, h3⟩ | ⟨ij, hij, h4⟩
    · simp only [Finset.mem_union]; left; left; left
      exact Finset.mem_filter.mpr ⟨hpq, h1⟩
    · simp only [Finset.mem_union]; left; left; right
      exact Finset.mem_filter.mpr ⟨hpq, h2⟩
    · simp only [Finset.mem_union]; left; right
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hpq, h3⟩⟩
    · simp only [Finset.mem_union]; right
      exact Finset.mem_biUnion.mpr ⟨ij, hij, Finset.mem_filter.mpr ⟨hpq, h4⟩⟩
  -- Step 3: Sum nonnegatively across the union and combine the 4 cell families!
  let f_pq : ℕ × ℕ → ℝ := fun pq => ((((N + 2) / (pq.1 * pq.2)).primeCounting : ℝ))
  have hf_nn : ∀ pq, 0 ≤ f_pq pq := fun _ => Nat.cast_nonneg _
  have hsum_union_le : ∀ (A B : Finset (ℕ × ℕ)),
      (∑ pq ∈ A ∪ B, f_pq pq) ≤ (∑ pq ∈ A, f_pq pq) + (∑ pq ∈ B, f_pq pq) := by
    intro A B
    have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f_pq)
    have hint_nn : 0 ≤ ∑ pq ∈ A ∩ B, f_pq pq := Finset.sum_nonneg fun _ _ => hf_nn _
    linarith only [hu, hint_nn]
  have hsum_biU_le : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (C : ι → Finset (ℕ × ℕ)),
      (∑ pq ∈ S.biUnion C, f_pq pq) ≤ ∑ idx ∈ S, ∑ pq ∈ C idx, f_pq pq := by
    intro ι _ S C
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hx]
      exact (hsum_union_le (C x) (T.biUnion C)).trans (add_le_add le_rfl ih)
  have htot_sum :
      (∑ pq ∈ orderedTriprimeBasePairs z N, f_pq pq) ≤
        (∑ pq ∈ C_left, f_pq pq) + (∑ pq ∈ C_right, f_pq pq) +
        (∑ i ∈ Finset.range K, ∑ pq ∈ C_cap i, f_pq pq) +
        (∑ ij ∈ Finset.range K ×ˢ Finset.range K, ∑ pq ∈ C_grid ij, f_pq pq) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover_all (fun x _ _ => hf_nn x)
    have h2 := hsum_union_le (C_left ∪ C_right ∪ (Finset.range K).biUnion C_cap)
      ((Finset.range K ×ˢ Finset.range K).biUnion C_grid)
    have h3 := hsum_union_le (C_left ∪ C_right) ((Finset.range K).biUnion C_cap)
    have h4 := hsum_union_le C_left C_right
    have h5 := hsum_biU_le (Finset.range K) C_cap
    have h6 := hsum_biU_le (Finset.range K ×ˢ Finset.range K) C_grid
    linarith only [h1, h2, h3, h4, h5, h6]
  -- Assemble all 4 families:
  let W_N : ℝ := (N : ℝ) / Real.log (N : ℝ)
  have hWN_nn : 0 ≤ W_N := div_nonneg hN_pos.le hlogN_pos.le
  have h1η_nn : 0 ≤ 1 + η := by linarith only [hη_pos]
  have hcaps_sum :
      (∑ i ∈ Finset.range K, ∑ pq ∈ C_cap i, f_pq pq) ≤
        ((1 + η) * (4 * h) + (K : ℝ) * η) * W_N := by
    calc (∑ i ∈ Finset.range K, ∑ pq ∈ C_cap i, f_pq pq)
        ≤ ∑ i ∈ Finset.range K,
            ((1 + η) * (Real.log (a (i + 1) / a i) *
              Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) /
              (1 - a (i + 1) - ((1 - a i) / 2 + h))) + η) * W_N :=
          Finset.sum_le_sum hcaps
      _ = ((1 + η) *
            (∑ i ∈ Finset.range K,
              Real.log (a (i + 1) / a i) *
                Real.log (((1 - a i) / 2 + h) / ((1 - a i) / 2)) /
                (1 - a (i + 1) - ((1 - a i) / 2 + h))) + (K : ℝ) * η) * W_N := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((1 + η) * (4 * h) + (K : ℝ) * η) * W_N :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hcoef_caps h1η_nn) le_rfl) hWN_nn
  have hgrid_sum :
      (∑ ij ∈ Finset.range K ×ˢ Finset.range K, ∑ pq ∈ C_grid ij, f_pq pq) ≤
        ((1 + η) * ((1 + 10 * h) * (80 * h + I_s)) + (K : ℝ) ^ 2 * η) * W_N := by
    calc (∑ ij ∈ Finset.range K ×ˢ Finset.range K, ∑ pq ∈ C_grid ij, f_pq pq)
        ≤ ∑ ij ∈ Finset.range K ×ˢ Finset.range K,
            ((1 + η) * (Real.log (a (ij.1 + 1) / a ij.1) *
              Real.log (b_fn ij.1 (ij.2 + 1) / b_fn ij.1 ij.2) /
              (1 - a (ij.1 + 1) - b_fn ij.1 (ij.2 + 1))) + η) * W_N :=
          Finset.sum_le_sum hgrid
      _ = ((1 + η) *
            (∑ ij ∈ Finset.range K ×ˢ Finset.range K,
              Real.log (a (ij.1 + 1) / a ij.1) *
                Real.log (b_fn ij.1 (ij.2 + 1) / b_fn ij.1 ij.2) /
                (1 - a (ij.1 + 1) - b_fn ij.1 (ij.2 + 1))) + (K : ℝ) ^ 2 * η) * W_N := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ((1 + η) * ((1 + 10 * h) * (80 * h + I_s)) + (K : ℝ) ^ 2 * η) * W_N :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hcoef_grid h1η_nn) le_rfl) hWN_nn
  have hleft_b : (∑ pq ∈ C_left, f_pq pq) ≤ ((1 + η) * (16 * h) + η) * W_N :=
    hleft.trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hcoef_left h1η_nn) le_rfl) hWN_nn)
  have hright_b : (∑ pq ∈ C_right, f_pq pq) ≤ ((1 + η) * (36 * h) + η) * W_N :=
    hright.trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hcoef_right h1η_nn) le_rfl) hWN_nn)
  calc ((orderedTriprimeTriples z z N).card : ℝ)
      ≤ ∑ pq ∈ orderedTriprimeBasePairs z N, f_pq pq := hcard_le_sum
    _ ≤ (∑ pq ∈ C_left, f_pq pq) + (∑ pq ∈ C_right, f_pq pq) +
          (∑ i ∈ Finset.range K, ∑ pq ∈ C_cap i, f_pq pq) +
          (∑ ij ∈ Finset.range K ×ˢ Finset.range K, ∑ pq ∈ C_grid ij, f_pq pq) := htot_sum
    _ ≤ (((1 + η) * (16 * h) + η) + ((1 + η) * (36 * h) + η) +
          ((1 + η) * (4 * h) + (K : ℝ) * η) +
          ((1 + η) * ((1 + 10 * h) * (80 * h + I_s)) + (K : ℝ) ^ 2 * η)) * W_N := by
        have hadd4 :
            (∑ pq ∈ C_left, f_pq pq) + (∑ pq ∈ C_right, f_pq pq) +
              (∑ i ∈ Finset.range K, ∑ pq ∈ C_cap i, f_pq pq) +
              (∑ ij ∈ Finset.range K ×ˢ Finset.range K, ∑ pq ∈ C_grid ij, f_pq pq) ≤
            ((1 + η) * (16 * h) + η) * W_N + ((1 + η) * (36 * h) + η) * W_N +
              ((1 + η) * (4 * h) + (K : ℝ) * η) * W_N +
              ((1 + η) * ((1 + 10 * h) * (80 * h + I_s)) + (K : ℝ) ^ 2 * η) * W_N :=
          add_le_add (add_le_add (add_le_add hleft_b hright_b) hcaps_sum) hgrid_sum
        exact hadd4.trans_eq (by ring)
    _ ≤ (I_s + ε) * W_N := mul_le_mul_of_nonneg_right hcoef_total hWN_nn

/-- **100% Unconditional Discharge of the Switched Triprime Main Term at `C₂ = twinPrimeConstantC2`
(`E_switch_main = 0` Identically!)**:
Combines `sum_selbergTriprimeLambda_mul_shortPrimeMainTerm_eq`,
`tendsto_selbergOddPhiTwoSum_div_log` (`G(R) / log R → 1 / (2 * twinPrimeConstantC2)`),
`sum_triprimeTopBandBoxes_card_le_orderedTriprimeTriples`, and
`eventually_orderedTriprimeTriples_card_le` at `R_sw = ⌊N^{2425/10000}⌋₊` (`R_sw^2 ≤ D_sw = ⌊N^{485/1000}⌋₊`,
giving `(2 / 0.485) < (2 / 0.484)` strict margin!) to prove eventually for **all** `N`:
`∑_{d ≤ D_sw} λ^{Sel}_d * ∑_{b ∈ TopBand} triprimeShortPrimeMainTerm z N b d ≤ (2 / (484 / 1000)) * (G_simp(1/3) - G_simp(27/100)) * twinSieveScale twinPrimeConstantC2 N`. -/
theorem eventually_selbergTriprimeMainTerm_le_at_twinPrimeConstantC2 :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
      let D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
      (∑ d ∈ Finset.Icc 1 D_sw,
        selbergTriprimeLambda R_sw d *
          ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeMainTerm z N b d) ≤
        (2 / (484 / 1000 : ℝ)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale twinPrimeConstantC2 N := by
  let I_s : ℝ := triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)
  -- Strict positivity `I_s ≥ 1 / 100 > 0` via MVT on `[27/100, 30/100]`:
  have hIs_ge : (1 / 100 : ℝ) ≤ I_s := by
    have hsplit : I_s =
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (30 / 100)) +
        (triprimeSimpsonAntideriv (30 / 100) - triprimeSimpsonAntideriv (27 / 100)) := by ring
    rcases exists_hasDerivAt_eq_slope triprimeSimpsonAntideriv _
      (by norm_num : (30 / 100 : ℝ) < 1 / 3)
      (fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1]) hx.2).1.continuousAt.continuousWithinAt)
      (fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1]) hx.2.le).1) with
      ⟨c₁, hc₁, hsl₁⟩
    have hnn₁ : 0 ≤ triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (30 / 100) := by
      have hc₁_pos : 0 < c₁ := by linarith [hc₁.1]
      have hl : 0 ≤ Real.log (1 / c₁ - 2) / (c₁ * (1 - c₁)) := by
        refine div_nonneg (Real.log_nonneg ?_) (mul_nonneg hc₁_pos.le (by linarith [hc₁.2]))
        rw [le_sub_iff_add_le, le_div_iff₀ hc₁_pos]; linarith [hc₁.2]
      have hd : 0 ≤ (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (30 / 100)) /
          (1 / 3 - 30 / 100) := by
        rw [← hsl₁]; exact hl.trans (triprimeIntegrand_le_deriv_simpson hc₁_pos hc₁.2.le).2
      exact ((div_nonneg_iff.mp hd).resolve_right (fun h => by linarith [h.2])).1
    rcases exists_hasDerivAt_eq_slope triprimeSimpsonAntideriv _
      (by norm_num : (27 / 100 : ℝ) < 30 / 100)
      (fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1])
        (hx.2.trans (by norm_num))).1.continuousAt.continuousWithinAt)
      (fun x hx => (triprimeIntegrand_le_deriv_simpson (by linarith [hx.1])
        (hx.2.le.trans (by norm_num))).1) with ⟨c₂, hc₂, hsl₂⟩
    have hlo₂ : (1 / 100 : ℝ) ≤
        triprimeSimpsonAntideriv (30 / 100) - triprimeSimpsonAntideriv (27 / 100) := by
      have hc₂_pos : 0 < c₂ := by linarith [hc₂.1]
      have hc₂_hi : c₂ ≤ 30 / 100 := hc₂.2.le
      -- For `c₂ ≤ 30 / 100`, `1 / c₂ - 2 ≥ 10 / 3 - 2 = 4 / 3`, and `log(4/3) ≥ 1 - 3/4 = 1/4`:
      have hlog_ge : (1 / 4 : ℝ) ≤ Real.log (1 / c₂ - 2) := by
        have h43 : (4 / 3 : ℝ) ≤ 1 / c₂ - 2 := by
          rw [le_sub_iff_add_le, le_div_iff₀ hc₂_pos]; linarith
        have hl43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
          have h1 := Real.add_one_le_exp (-Real.log (4 / 3 : ℝ))
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at h1
          norm_num at h1; linarith
        exact hl43.trans (Real.log_le_log (by norm_num) h43)
      have hden_le : c₂ * (1 - c₂) ≤ 1 / 4 := by nlinarith
      have hg_ge : (1 : ℝ) ≤ Real.log (1 / c₂ - 2) / (c₂ * (1 - c₂)) := by
        rw [one_le_div (mul_pos hc₂_pos (by linarith))]; linarith
      have hder_ge : (1 : ℝ) ≤
          (triprimeSimpsonAntideriv (30 / 100) - triprimeSimpsonAntideriv (27 / 100)) /
            (30 / 100 - 27 / 100) := by
        rw [← hsl₂]
        exact hg_ge.trans (triprimeIntegrand_le_deriv_simpson hc₂_pos
          (hc₂_hi.trans (by norm_num))).2
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 30 / 100 - 27 / 100)).mp hder_ge
      linarith
    linarith
  have hC₂_pos : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  -- Asymptotic limit `selbergOddPhiTwoSum ⌊N^{2425/10000}⌋₊ / Real.log N → (485 / 1000) / (4 * twinPrimeConstantC2)`:
  let Rfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
  have hR_top : Tendsto Rfn atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2425 / 10000)).comp tendsto_natCast_atTop_atTop)
  have hG_div_logN :
      Tendsto (fun N : ℕ => selbergOddPhiTwoSum (Rfn N) / Real.log (N : ℝ))
        atTop (𝓝 ((2425 / 10000 : ℝ) * (1 / (2 * twinPrimeConstantC2)))) := by
    have h1 := tendsto_selbergOddPhiTwoSum_div_log.comp hR_top
    have h2 := tendsto_log_floor_rpow_div_log (by norm_num : (0 : ℝ) < 2425 / 10000)
    have hmul := h2.mul h1
    refine hmul.congr' ?_
    filter_upwards [hR_top.eventually_ge_atTop 3] with N hR3
    have hgt1 : 1 < Rfn N := by omega
    have hlogR_ne : Real.log ((Rfn N : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hgt1)).ne'
    dsimp only [Function.comp_apply, Rfn] at hlogR_ne ⊢
    field_simp [hlogR_ne]
  -- Pick `R_lim := (4845 / 10000) / (4 * twinPrimeConstantC2) < (2425 / 10000) / (2 * twinPrimeConstantC2)`:
  let g_lo : ℝ := (4845 / 10000 : ℝ) / (4 * twinPrimeConstantC2)
  have hg_lo_pos : 0 < g_lo := by dsimp [g_lo]; positivity
  have hg_lt_lim : g_lo < (2425 / 10000 : ℝ) * (1 / (2 * twinPrimeConstantC2)) := by
    dsimp [g_lo]
    rw [show (2425 / 10000 : ℝ) * (1 / (2 * twinPrimeConstantC2)) =
        (4850 / 10000 : ℝ) / (4 * twinPrimeConstantC2) by ring]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  -- Pick `ε_tri := (1 / 2000) * I_s > 0` so `(2 / 0.4845) * (I_s + ε_tri) < (2 / 0.484) * I_s`:
  let ε_tri : ℝ := (1 / 2000 : ℝ) * I_s
  have hε_tri_pos : 0 < ε_tri := by dsimp [ε_tri]; positivity
  -- Eventual `fineSubdivExp N ≤ triQCutoffExp N` and `R_sw < z`:
  have hlog2_top : Tendsto (fun N : ℕ => Nat.log 2 N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨2 ^ b, fun _ hn => Nat.le_log_of_pow_le (by norm_num) hn⟩
  have hev_subdiv : ∀ᶠ N : ℕ in atTop, fineSubdivExp N ≤ triQCutoffExp N := by
    have hpow14 : ∀ u : ℕ, 14 ≤ u → 1800 * u + 52 ≤ 26 * 2 ^ u := by
      intro u hu
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
      induction m with
      | zero => decide
      | succ m ih =>
        have hadd : 14 + (m + 1) = (14 + m) + 1 := by omega
        rw [hadd, Nat.pow_succ]
        omega
    filter_upwards [hlog2_top.eventually_ge_atTop 20000] with N hL
    unfold fineSubdivExp fineSubdivUnitExp triQCutoffExp
    have hu_ge : 14 ≤ Nat.log 2 (Nat.log 2 N + 2) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 14 ≤ Nat.log 2 N + 2)
    have h1 := hpow14 (Nat.log 2 (Nat.log 2 N + 2)) hu_ge
    have h2 : 2 ^ Nat.log 2 (Nat.log 2 N + 2) ≤ Nat.log 2 N + 2 :=
      Nat.pow_log_le_self 2 (by omega : Nat.log 2 N + 2 ≠ 0)
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr (by omega)
  have hr_gap : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16,
    hR_top.eventually_ge_atTop 2,
    hr_gap.eventually_gt_atTop 4,
    hev_subdiv,
    hG_div_logN.eventually (lt_mem_nhds hg_lt_lim),
    eventually_orderedTriprimeTriples_card_le hε_tri_pos]
    with N hN16 hR2 hgap4 hsubdiv hG_gt htri_le
  dsimp only [Rfn] at hR2 hG_gt htri_le ⊢
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
  set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hR1 : 1 ≤ R_sw := by omega
  have hRz : R_sw < z := by
    have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
    have hflz : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
    have hsp : (N : ℝ) ^ (27 / 100 : ℝ) =
        (N : ℝ) ^ (2425 / 10000 : ℝ) * (N : ℝ) ^ (275 / 10000 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hr1 : (1 : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ N)) (by norm_num)
    have hlt_r : (R_sw : ℝ) < (z : ℝ) := by rw [hsp] at hflz; nlinarith
    exact_mod_cast hlt_r
  have hRD : R_sw ^ 2 ≤ D_sw := by
    refine Nat.le_floor ?_
    have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
    calc ((R_sw ^ 2 : ℕ) : ℝ) = (R_sw : ℝ) ^ 2 := by push_cast; ring
      _ ≤ ((N : ℝ) ^ (2425 / 10000 : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hflR 2
      _ = (N : ℝ) ^ (485 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
  rw [sum_selbergTriprimeLambda_mul_shortPrimeMainTerm_eq hR1 hRz hRD (triprimeTopBandBoxes z z N)]
  have hbox_le :
      (∑ b ∈ triprimeTopBandBoxes z z N, ((triprimeShortPrimeBoxTriples z N b).card : ℝ)) ≤
        ((orderedTriprimeTriples z z N).card : ℝ) := by
    exact_mod_cast sum_triprimeTopBandBoxes_card_le_orderedTriprimeTriples (by omega : 1 ≤ z) hsubdiv
  have hG_lo : g_lo * Real.log (N : ℝ) < selbergOddPhiTwoSum R_sw :=
    (lt_div_iff₀ hlogN_pos).mp hG_gt
  have hinv_G : 1 / selbergOddPhiTwoSum R_sw ≤ 1 / (g_lo * Real.log (N : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hg_lo_pos hlogN_pos) hG_lo.le
  calc (1 / selbergOddPhiTwoSum R_sw) *
          ∑ b ∈ triprimeTopBandBoxes z z N, ((triprimeShortPrimeBoxTriples z N b).card : ℝ)
      ≤ (1 / (g_lo * Real.log (N : ℝ))) * ((orderedTriprimeTriples z z N).card : ℝ) :=
        mul_le_mul hinv_G hbox_le
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ ≤ (1 / (g_lo * Real.log (N : ℝ))) * ((I_s + ε_tri) * ((N : ℝ) / Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left htri_le (by positivity)
    _ = ((2 / (4845 / 10000 : ℝ)) * (I_s + ε_tri)) * twinSieveScale twinPrimeConstantC2 N := by
        unfold twinSieveScale
        dsimp [g_lo]
        field_simp [hC₂_pos.ne', hlogN_pos.ne']
        ring
    _ ≤ (2 / (484 / 1000 : ℝ)) * I_s * twinSieveScale twinPrimeConstantC2 N := by
        refine mul_le_mul_of_nonneg_right ?_ (by unfold twinSieveScale; positivity)
        dsimp [ε_tri]
        linarith [hIs_ge]


/-! ### Part 3: Iwaniec Well-Factorable Geometric-Slab Linear-Sieve Weights (`InGeomEndpointRosser`,
`iwaniecPureGeomWeight`, `iwaniecBaseLowerWeight`, `iwaniecCollarProductWeight`) & Exact Separation
of the `< G_0` Sub-BV Pre-Sieve from Pascadi's Geometric Boxes -/

/-- **Iwaniec–Pascadi Exact Geometric Slab Endpoint Sequence**
`G(m) = ⌊N^{ε_P^2 (1 + ε_P^9)^m}⌋₊ + 1` (`arXiv:2505.00653`, Section 5, p. 23 & Theorem 5.4, p. 28).
Starts at `G(0) = ⌊N^{ε_P^2}⌋₊ + 1` (strictly `> 3` eventually) and aligns identically with
`pascadiGeomCollarPartition ε_P m₀ N j = iwaniecGeomSlabEndpoint ε_P N (m₀ + j)`. -/
noncomputable def iwaniecGeomSlabEndpoint (ε_P : ℝ) (N m : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (pascadiTheorem54Exp ε_P m)⌋₊ + 1

theorem pascadiGeomCollarPartition_eq_iwaniecGeomSlabEndpoint
    (ε_P : ℝ) (m₀ N j : ℕ) :
    pascadiGeomCollarPartition ε_P m₀ N j = iwaniecGeomSlabEndpoint ε_P N (m₀ + j) := rfl

/-- **Iwaniec–Lichtman Tiny Pre-Sieve Level** `D_pre = ⌊N^{ε_P / 2}⌋₊` (`≪ N^{1/10000}` for
`ε_P ≤ 1/5000`, yet `≫ (G 0)^2 ≈ N^{2 ε_P^2}`). -/
noncomputable def iwaniecPreSieveLevel (ε_P : ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (ε_P / 2)⌋₊

/-- Upper endpoint `G(m + 1)` of the unique geometric slab `[G(m), G(m + 1))` (`m < M`) containing `p`
(returning `0` outside `[G(0), G(M))`). -/
def geomSlabUpper (G : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, p => if G m ≤ p ∧ p < G (m + 1) then G (m + 1) else geomSlabUpper G m p

private lemma mono_of_step_mono {G : ℕ → ℕ} {M : ℕ}
    (hmono : ∀ m < M, G m ≤ G (m + 1)) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ M → G a ≤ G b := by
  intro a b hab hbM
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hmono b (by omega))

private lemma exists_slab_of_mem_Ico {G : ℕ → ℕ} {M p : ℕ}
    (hmono : ∀ m < M, G m ≤ G (m + 1)) (hlo : G 0 ≤ p) (hhi : p < G M) :
    ∃ m < M, G m ≤ p ∧ p < G (m + 1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hp : p < G M
    · rcases ih (fun m hm => hmono m (by omega)) hp with ⟨m, hm, h1, h2⟩
      exact ⟨m, by omega, h1, h2⟩
    · exact ⟨M, Nat.lt_succ_self M, by omega, hhi⟩

theorem geomSlabUpper_eq_of_mem_slab {G : ℕ → ℕ} {M m p : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1))
    (hm : m < M) (hlo : G m ≤ p) (hhi : p < G (m + 1)) :
    geomSlabUpper G M p = G (m + 1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    unfold geomSlabUpper
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
    · exact ite_true' ⟨hlo, hhi⟩
    · have hGM_gt : p < G M :=
        lt_of_lt_of_le hhi (mono_of_step_mono hmono hlt (by omega))
      rw [ite_false' (fun h => Nat.not_lt.mpr h.1 hGM_gt)]
      exact ih (fun k hk => hmono k (by omega)) hlt

theorem gt_and_le_geomSlabUpper {G : ℕ → ℕ} {M p : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1)) (hlo : G 0 ≤ p) (hhi : p < G M) :
    p < geomSlabUpper G M p ∧ geomSlabUpper G M p ≤ G M := by
  rcases exists_slab_of_mem_Ico hmono hlo hhi with ⟨m, hm, hm_lo, hm_hi⟩
  rw [geomSlabUpper_eq_of_mem_slab hmono hm hm_lo hm_hi]
  exact ⟨hm_hi, mono_of_step_mono hmono hm le_rfl⟩

theorem geomSlabUpper_mono {G : ℕ → ℕ} {M q p : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1))
    (hq0 : G 0 ≤ q) (hqp : q ≤ p) (hpM : p < G M) :
    geomSlabUpper G M q ≤ geomSlabUpper G M p := by
  have hqM : q < G M := lt_of_le_of_lt hqp hpM
  rcases exists_slab_of_mem_Ico hmono hq0 hqM with ⟨mq, hmq, hmq_lo, hmq_hi⟩
  rcases exists_slab_of_mem_Ico hmono (hq0.trans hqp) hpM with ⟨mp, hmp, hmp_lo, hmp_hi⟩
  rw [geomSlabUpper_eq_of_mem_slab hmono hmq hmq_lo hmq_hi,
    geomSlabUpper_eq_of_mem_slab hmono hmp hmp_lo hmp_hi]
  have hle_idx : mq ≤ mp := by
    by_contra hnot
    have hgt : mp + 1 ≤ mq := by omega
    have hG_le : G (mp + 1) ≤ G mq := mono_of_step_mono hmono hgt (by omega)
    omega
  exact mono_of_step_mono hmono (Nat.add_le_add_right hle_idx 1) (by omega)

/-- **Pure Geometric-Slab Well-Factorable Linear-Sieve Support (`InGeomEndpointRosser`,
Pascadi `arXiv:2505.00653`, Section 5, p. 23)**:
Replaces each prime divisor `p_i` in Rosser's stopping condition and level division by the upper
endpoint `geomSlabUpper G M p_i = G(m_i + 1)` of its geometric slab `[G(m_i), G(m_i + 1))`,
restricting prime factors strictly to `[G(0), G(M))`. -/
inductive InGeomEndpointRosser : Bool → (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop
  | one (b : Bool) (G : ℕ → ℕ) (M D : ℕ) : InGeomEndpointRosser b G M D 1
  | mul_prime (b : Bool) (G : ℕ → ℕ) (M D p₁ c : ℕ) :
      Nat.Prime p₁ →
      G 0 ≤ p₁ → p₁ < G M →
      (b = true → (geomSlabUpper G M p₁) ^ 3 ≤ D) →
      (∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁) →
      InGeomEndpointRosser (!b) G M (D / geomSlabUpper G M p₁) c →
      InGeomEndpointRosser b G M D (p₁ * c)

theorem inGeomEndpointRosser_pos_sqfree_and_band {b : Bool} {G : ℕ → ℕ} {M D d : ℕ}
    (h : InGeomEndpointRosser b G M D d) :
    1 ≤ d ∧ Squarefree d ∧ ∀ q : ℕ, Nat.Prime q → q ∣ d → G 0 ≤ q ∧ q < G M := by
  induction h with
  | one =>
    refine ⟨le_rfl, squarefree_one, fun q hq hq1 => ?_⟩
    exact absurd (Nat.le_of_dvd zero_lt_one hq1) (not_le_of_gt hq.one_lt)
  | @mul_prime _ _ _ _ p₁ c hp₁ hlo hhi _ hsm _ ih =>
    rcases ih with ⟨hc1, hcsq, hc_band⟩
    have hcop : Nat.Coprime p₁ c :=
      hp₁.coprime_iff_not_dvd.mpr fun hdvd => Nat.lt_irrefl p₁ (hsm p₁ hp₁ hdvd)
    refine ⟨Nat.mul_pos hp₁.pos hc1, (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hcsq⟩, ?_⟩
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with hqp | hqc
    · have hqe : q = p₁ := ((Nat.Prime.dvd_iff_eq hp₁ hq.ne_one).mp hqp).symm
      subst hqe; exact ⟨hlo, hhi⟩
    · exact hc_band q hq hqc

theorem inGeomEndpointRosser_mul_prime_iff (b : Bool) (G : ℕ → ℕ) (M D : ℕ)
    {p₁ c : ℕ} (hp₁ : Nat.Prime p₁) (hc1 : 1 ≤ c)
    (hsm : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁) :
    InGeomEndpointRosser b G M D (p₁ * c) ↔
      G 0 ≤ p₁ ∧ p₁ < G M ∧
      (b = true → (geomSlabUpper G M p₁) ^ 3 ≤ D) ∧
      InGeomEndpointRosser (!b) G M (D / geomSlabUpper G M p₁) c := by
  constructor
  · intro h
    generalize heq : p₁ * c = d at h
    cases h with
    | one =>
      exfalso
      have : 2 ≤ p₁ * c := by nlinarith [hp₁.two_le]
      omega
    | @mul_prime _ _ _ _ p₁' c' hp₁' hlo' hhi' hstop' hsm' hc' =>
      have hc'1 : 1 ≤ c' := (inGeomEndpointRosser_pos_sqfree_and_band hc').1
      have hp_eq : p₁' = p₁ := by
        have hdvd1 : p₁' ∣ p₁ * c := ⟨c', heq⟩
        have hdvd2 : p₁ ∣ p₁' * c' := ⟨c, heq.symm⟩
        rcases hp₁'.dvd_mul.mp hdvd1 with h1 | h2
        · exact ((Nat.Prime.dvd_iff_eq hp₁ hp₁'.ne_one).mp h1).symm
        · have hlt1 : p₁' < p₁ := hsm p₁' hp₁' h2
          rcases hp₁.dvd_mul.mp hdvd2 with h3 | h4
          · exact (Nat.Prime.dvd_iff_eq hp₁' hp₁.ne_one).mp h3
          · exfalso; have := hsm' p₁ hp₁ h4; omega
      subst hp_eq
      have hc_eq : c' = c := Nat.eq_of_mul_eq_mul_left hp₁'.pos heq.symm
      subst hc_eq
      exact ⟨hlo', hhi', hstop', hc'⟩
  · rintro ⟨hlo, hhi, hstop, hc⟩
    exact InGeomEndpointRosser.mul_prime b G M D p₁ c hp₁ hlo hhi hstop hsm hc

/-- **Pure Geometric-Slab Linear-Sieve Weight `iwaniecPureGeomWeight` (`\tilde\lambda^\pm` on `[G_0, G_M)`)**:
Supported purely on odd squarefree integers whose prime factors all lie in `[G 0, G M)`. -/
noncomputable def iwaniecPureGeomWeight (b : Bool) (G : ℕ → ℕ) (M D d : ℕ) : ℝ :=
  if d % 2 = 1 ∧ InGeomEndpointRosser b G M D d then (liouvilleSign d : ℝ) else 0

theorem iwaniecPureGeomWeight_eq_zero_of_prime_dvd_lt
    (b : Bool) (G : ℕ → ℕ) (M D : ℕ) {q d : ℕ}
    (hq : Nat.Prime q) (hdvd : q ∣ d) (hlt : q < G 0) :
    iwaniecPureGeomWeight b G M D d = 0 := by
  unfold iwaniecPureGeomWeight
  refine ite_false' ?_
  rintro ⟨_, hgeom⟩
  have hge := ((inGeomEndpointRosser_pos_sqfree_and_band hgeom).2.2 q hq hdvd).1
  omega

/-- **Exact Vanishing at `d = 3` (Addressing Early Draft Feedback #23, Risk 1)**:
Whenever `3 < G 0` (which holds eventually for `G = iwaniecGeomSlabEndpoint ε_P N` since
`G 0 = ⌊N^{ε_P^2}⌋₊ + 1 → ∞`), `iwaniecPureGeomWeight b G M D 3 = 0` identically. -/
theorem iwaniecPureGeomWeight_at_three_eq_zero
    (b : Bool) {G : ℕ → ℕ} (M D : ℕ) (hG0 : 3 < G 0) :
    iwaniecPureGeomWeight b G M D 3 = 0 :=
  iwaniecPureGeomWeight_eq_zero_of_prime_dvd_lt b G M D Nat.prime_three dvd_rfl hG0

private lemma odd_and_prime_dvd_mem_of_list_primes
    {ps : List ℕ} (hps : ∀ p ∈ ps, Nat.Prime p ∧ 3 ≤ p) :
    1 ≤ ps.prod ∧ ps.prod % 2 = 1 ∧
      (liouvilleSign ps.prod : ℝ) = (-1 : ℝ) ^ ps.length ∧
      ∀ r : ℕ, Nat.Prime r → r ∣ ps.prod → r ∈ ps := by
  induction ps with
  | nil =>
    refine ⟨le_rfl, by norm_num, by simp [liouvilleSign, bigOmega], fun r hr hd => ?_⟩
    exact absurd (Nat.le_of_dvd zero_lt_one hd) (not_le_of_gt hr.one_lt)
  | cons p ps ih =>
    rcases hps p List.mem_cons_self with ⟨hp_pr, hp3⟩
    rcases ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) with
      ⟨hprod1, hodd_ps, hliouv_ps, hdvd_ps⟩
    have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
    refine ⟨Nat.mul_pos hp_pr.pos hprod1, ?_, ?_, ?_⟩
    · simp only [List.prod_cons]; rw [Nat.mul_mod, hp_odd, hodd_ps]
    · simp only [List.prod_cons, List.length_cons, pow_succ']
      rw [liouvilleSign_prime_mul hp_pr (by omega : ps.prod ≠ 0)]
      push_cast; rw [hliouv_ps]; ring
    · intro r hr hrd
      simp only [List.prod_cons] at hrd
      rcases hr.dvd_mul.mp hrd with hrp | hrps
      · have hre : r = p := ((Nat.Prime.dvd_iff_eq hp_pr hr.ne_one).mp hrp).symm
        subst hre; exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (hdvd_ps r hr hrps)

/-- **Exact Geometric-Slab Box Invariance of `InGeomEndpointRosser` and `iwaniecPureGeomWeight`
(Pascadi `arXiv:2505.00653`, Section 5, p. 23)**:
Any two strictly decreasing odd-prime factorizations `p₁ > ⋯ > p_r` and `q₁ > ⋯ > q_r` whose
factors lie in the **same geometric slabs** (`geomSlabUpper G M p_i = geomSlabUpper G M q_i`) have
identical `InGeomEndpointRosser` membership and identical `iwaniecPureGeomWeight`. -/
theorem inGeomEndpointRosser_iff_and_weight_eq_of_same_slabs
    (G : ℕ → ℕ) (M : ℕ) {ps qs : List ℕ}
    (hps_ord : ps.Pairwise (· > ·)) (hqs_ord : qs.Pairwise (· > ·))
    (hps_pr : ∀ p ∈ ps, Nat.Prime p ∧ 3 ≤ p)
    (hqs_pr : ∀ q ∈ qs, Nat.Prime q ∧ 3 ≤ q)
    (hslab : List.Forall₂
      (fun p q => G 0 ≤ p ∧ p < G M ∧ G 0 ≤ q ∧ q < G M ∧
        geomSlabUpper G M p = geomSlabUpper G M q) ps qs) :
    ∀ (b : Bool) (D : ℕ),
      (InGeomEndpointRosser b G M D ps.prod ↔ InGeomEndpointRosser b G M D qs.prod) ∧
      iwaniecPureGeomWeight b G M D ps.prod = iwaniecPureGeomWeight b G M D qs.prod := by
  induction hslab with
  | nil =>
    intro b D
    exact ⟨Iff.rfl, rfl⟩
  | @cons p q ps' qs' hpq htail ih =>
    rcases hpq with ⟨hplo, hphi, hqlo, hqhi, hup_eq⟩
    rcases List.pairwise_cons.mp hps_ord with ⟨hp_gt, hps'_ord⟩
    rcases List.pairwise_cons.mp hqs_ord with ⟨hq_gt, hqs'_ord⟩
    rcases hps_pr p List.mem_cons_self with ⟨hp_pr, _⟩
    rcases hqs_pr q List.mem_cons_self with ⟨hq_pr, _⟩
    have hps'_pr : ∀ x ∈ ps', Nat.Prime x ∧ 3 ≤ x :=
      fun x hx => hps_pr x (List.mem_cons_of_mem p hx)
    have hqs'_pr : ∀ y ∈ qs', Nat.Prime y ∧ 3 ≤ y :=
      fun y hy => hqs_pr y (List.mem_cons_of_mem q hy)
    rcases odd_and_prime_dvd_mem_of_list_primes hps'_pr with ⟨hp_c1, _, _, hp_cdvd⟩
    rcases odd_and_prime_dvd_mem_of_list_primes hqs'_pr with ⟨hq_c1, _, _, hq_cdvd⟩
    rcases odd_and_prime_dvd_mem_of_list_primes (ps := p :: ps') hps_pr with
      ⟨_, hp_odd, hp_liouv, _⟩
    rcases odd_and_prime_dvd_mem_of_list_primes (ps := q :: qs') hqs_pr with
      ⟨_, hq_odd, hq_liouv, _⟩
    have hsm_p : ∀ r : ℕ, Nat.Prime r → r ∣ ps'.prod → r < p :=
      fun r hr hrd => hp_gt r (hp_cdvd r hr hrd)
    have hsm_q : ∀ r : ℕ, Nat.Prime r → r ∣ qs'.prod → r < q :=
      fun r hr hrd => hq_gt r (hq_cdvd r hr hrd)
    have hlen_eq : (p :: ps').length = (q :: qs').length := congrArg (· + 1) htail.length_eq
    intro b D
    have hiff : InGeomEndpointRosser b G M D (p * ps'.prod) ↔
        InGeomEndpointRosser b G M D (q * qs'.prod) := by
      rw [inGeomEndpointRosser_mul_prime_iff b G M D hp_pr hp_c1 hsm_p,
        inGeomEndpointRosser_mul_prime_iff b G M D hq_pr hq_c1 hsm_q, hup_eq]
      have hrec := (ih hps'_ord hqs'_ord hps'_pr hqs'_pr (!b) (D / geomSlabUpper G M q)).1
      exact ⟨fun ⟨_, _, hst, hc⟩ => ⟨hqlo, hqhi, hst, hrec.mp hc⟩,
        fun ⟨_, _, hst, hc⟩ => ⟨hplo, hphi, hst, hrec.mpr hc⟩⟩
    refine ⟨hiff, ?_⟩
    unfold iwaniecPureGeomWeight
    rw [List.prod_cons] at hp_odd hq_odd hp_liouv hq_liouv
    rw [List.prod_cons, List.prod_cons]
    by_cases hmem : InGeomEndpointRosser b G M D (p * ps'.prod)
    · rw [ite_true' (And.intro hp_odd hmem), ite_true' (And.intro hq_odd (hiff.mp hmem)),
        hp_liouv, hq_liouv, hlen_eq]
    · have h1 : ¬ (p * ps'.prod % 2 = 1 ∧ InGeomEndpointRosser b G M D (p * ps'.prod)) :=
        fun h => hmem h.2
      have h2 : ¬ (q * qs'.prod % 2 = 1 ∧ InGeomEndpointRosser b G M D (q * qs'.prod)) :=
        fun h => hmem (hiff.mpr h.2)
      rw [ite_false' h1, ite_false' h2]

/-- **Exact `InPascadiDWellNat` Containment of `InGeomEndpointRosser`**:
Because dividing by the geometric slab upper endpoint `G(m + 1) > p₁` shrinks the residual level
monotonically (`D / G(m + 1) ≤ D / p₁`), every `d ∈ InGeomEndpointRosser b G M D` lies in
`InPascadiDWellNat D` (`1 ≤ D`). -/
theorem inPascadiDWellNat_of_inGeomEndpointRosser
    {b : Bool} {G : ℕ → ℕ} {M D d : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1))
    (h : InGeomEndpointRosser b G M D d) (hD : 1 ≤ D)
    (hlow : b = false → ∀ q : ℕ, Nat.Prime q → q ∣ d → (geomSlabUpper G M q) ^ 2 ≤ D) :
    InPascadiDWellNat D d := by
  induction h with
  | one => exact inPascadiDWellNat_one hD
  | @mul_prime b' G' M' D' p₁ c hp₁ hlo hhi hstop hsm hc ih =>
    rcases inGeomEndpointRosser_pos_sqfree_and_band hc with ⟨hc1, _, hc_band⟩
    set hi := geomSlabUpper G' M' p₁
    have hp_lt_hi : p₁ < hi := (gt_and_le_geomSlabUpper hmono hlo hhi).1
    have hhi_ge3 : 3 ≤ hi := by have := hp₁.two_le; omega
    cases b' with
    | false =>
      have hhi_sq : hi ^ 2 ≤ D' := hlow rfl p₁ hp₁ (dvd_mul_right p₁ c)
      have hp₁_sq : p₁ ^ 2 ≤ D' := (Nat.pow_le_pow_left hp_lt_hi.le 2).trans hhi_sq
      have hdiv_pos : 1 ≤ D' / hi := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < hi)]; nlinarith
      have hwc_hi : InPascadiDWellNat (D' / hi) c :=
        ih hmono hdiv_pos (fun htf => by simp at htf)
      have hwc : InPascadiDWellNat (D' / p₁) c :=
        hwc_hi.mono (Nat.div_le_div_left hp_lt_hi.le hp₁.pos)
      exact (inPascadiDWellNat_mul_prime_iff hp₁ hc1 hsm).mpr ⟨hp₁_sq, hwc⟩
    | true =>
      have hhi_cube : hi ^ 3 ≤ D' := hstop rfl
      have hhi_sq : hi ^ 2 ≤ D' := by nlinarith
      have hp₁_sq : p₁ ^ 2 ≤ D' := (Nat.pow_le_pow_left hp_lt_hi.le 2).trans hhi_sq
      have hhi_sq_div : hi ^ 2 ≤ D' / hi := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < hi)]
        calc hi ^ 2 * hi = hi ^ 3 := by ring
          _ ≤ D' := hhi_cube
      have hdiv_pos : 1 ≤ D' / hi := by nlinarith
      have hwc_hi : InPascadiDWellNat (D' / hi) c := by
        refine ih hmono hdiv_pos (fun _ q hq hqc => ?_)
        have hq0 : G' 0 ≤ q := (hc_band q hq hqc).1
        have hqp : q ≤ p₁ := (hsm q hq hqc).le
        have hup_le : geomSlabUpper G' M' q ≤ hi := geomSlabUpper_mono hmono hq0 hqp hhi
        exact (Nat.pow_le_pow_left hup_le 2).trans hhi_sq_div
      have hwc : InPascadiDWellNat (D' / p₁) c :=
        hwc_hi.mono (Nat.div_le_div_left hp_lt_hi.le hp₁.pos)
      exact (inPascadiDWellNat_mul_prime_iff hp₁ hc1 hsm).mpr ⟨hp₁_sq, hwc⟩

/-- Odd squarefree divisors of `k` whose prime factors all lie in `[G₀, P)`. -/
noncomputable def roughBandOddSqfreeDivisors (G₀ P k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun e => e % 2 = 1 ∧ Squarefree e ∧
    ∀ q : ℕ, Nat.Prime q → q ∣ e → G₀ ≤ q ∧ q < P)

/-- Absence of odd prime factors of `k` in `[G₀, P)`. -/
def IsBandRough (G₀ P k : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ≠ 2 → G₀ ≤ q → q < P → ¬ q ∣ k

/-- Divisor sum of `λ(e) = μ(e)` over `roughBandOddSqfreeDivisors (G 0) P k` restricted to
`InGeomEndpointRosser b G M D`. -/
noncomputable def geomRosserBandDivisorSum (b : Bool) (G : ℕ → ℕ) (M P D k : ℕ) : ℝ :=
  ∑ e ∈ roughBandOddSqfreeDivisors (G 0) P k,
    if InGeomEndpointRosser b G M D e then (liouvilleSign e : ℝ) else 0

/-- **Fundamental Combinatorial Sieve Minorant & Majorant Theorem for `InGeomEndpointRosser` on
`[G 0, P)` (`P ≤ G M`)**:
For every integer `k ≥ 1`, every prime cutoff `P ≤ G M`, and every level `D`:
- If `IsBandRough (G 0) P k`, both upper and lower geometric-slab divisor sums equal `1`;
- For all `k ≥ 1`, `0 ≤ geomRosserBandDivisorSum true G M P D k` and
  `geomRosserBandDivisorSum false G M P D k ≤ (if IsBandRough (G 0) P k then 1 else 0)`. -/
theorem geomRosserBandDivisorSum_eq_and_bounds {k : ℕ} (hk : 1 ≤ k) (G : ℕ → ℕ) (M : ℕ) :
    ∀ P ≤ G M, ∀ D : ℕ,
      (IsBandRough (G 0) P k →
        geomRosserBandDivisorSum true G M P D k = 1 ∧
          geomRosserBandDivisorSum false G M P D k = 1) ∧
      0 ≤ geomRosserBandDivisorSum true G M P D k ∧
      geomRosserBandDivisorSum false G M P D k ≤ (if IsBandRough (G 0) P k then 1 else 0) := by
  intro P
  induction P with
  | zero =>
    intro _ D
    have hset : roughBandOddSqfreeDivisors (G 0) 0 k = {1} := by
      ext e
      unfold roughBandOddSqfreeDivisors
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hek, _⟩, _, _, hsm⟩
        by_contra hne
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hek hk
        have hmin : Nat.Prime e.minFac := Nat.minFac_prime hne
        exact Nat.not_lt_zero _ (hsm e.minFac hmin (Nat.minFac_dvd e)).2
      · rintro rfl
        exact ⟨⟨one_dvd k, by omega⟩, by norm_num, squarefree_one, fun p hp hp1 =>
          absurd (Nat.le_of_dvd zero_lt_one hp1) (not_le_of_gt hp.one_lt)⟩
    have hrough : IsBandRough (G 0) 0 k := fun _ _ _ _ hlt => by omega
    have hU : geomRosserBandDivisorSum true G M 0 D k = 1 := by
      unfold geomRosserBandDivisorSum
      rw [hset, Finset.sum_singleton, ite_true' (InGeomEndpointRosser.one true G M D)]
      simp [liouvilleSign, bigOmega]
    have hL : geomRosserBandDivisorSum false G M 0 D k = 1 := by
      unfold geomRosserBandDivisorSum
      rw [hset, Finset.sum_singleton, ite_true' (InGeomEndpointRosser.one false G M D)]
      simp [liouvilleSign, bigOmega]
    exact ⟨fun _ => ⟨hU, hL⟩, by rw [hU]; norm_num, by rw [hL, ite_true' hrough]⟩
  | succ P ih =>
    intro hP_le D
    have hP_lt : P < G M := Nat.lt_of_succ_le hP_le
    have ihP := ih (le_of_lt hP_lt)
    by_cases hP : Nat.Prime P ∧ P % 2 = 1 ∧ G 0 ≤ P ∧ P ∣ k
    · rcases hP with ⟨hP_pr, hP_odd, hP_ge0, hP_dvd⟩
      have hP_ne2 : P ≠ 2 := by omega
      have hnot_rough : ¬ IsBandRough (G 0) (P + 1) k := fun hr =>
        hr P hP_pr hP_ne2 hP_ge0 (Nat.lt_succ_self P) hP_dvd
      have hsplit : ∀ b D',
          geomRosserBandDivisorSum b G M (P + 1) D' k =
            geomRosserBandDivisorSum b G M P D' k -
              (if b = true → (geomSlabUpper G M P) ^ 3 ≤ D' then
                geomRosserBandDivisorSum (!b) G M P (D' / geomSlabUpper G M P) k
              else 0) := by
        intro b D'
        unfold geomRosserBandDivisorSum
        rw [← Finset.sum_filter_add_sum_filter_not
          (roughBandOddSqfreeDivisors (G 0) (P + 1) k) (fun e => P ∣ e)]
        have hnot_dvd_eq :
            (roughBandOddSqfreeDivisors (G 0) (P + 1) k).filter (fun e => ¬ P ∣ e) =
              roughBandOddSqfreeDivisors (G 0) P k := by
          ext e
          unfold roughBandOddSqfreeDivisors
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨⟨hek, hk0⟩, hodd, hsq, hsm⟩, hnd⟩
            refine ⟨⟨hek, hk0⟩, hodd, hsq, fun q hq hqe => ?_⟩
            rcases hsm q hq hqe with ⟨h1, h2⟩
            have hne : q ≠ P := fun heq => hnd (heq ▸ hqe)
            exact ⟨h1, by omega⟩
          · rintro ⟨⟨hek, hk0⟩, hodd, hsq, hsm⟩
            refine ⟨⟨⟨hek, hk0⟩, hodd, hsq, fun q hq hqe =>
              ⟨(hsm q hq hqe).1, Nat.lt_succ_of_lt (hsm q hq hqe).2⟩⟩, ?_⟩
            intro hPe
            exact Nat.lt_irrefl P (hsm P hP_pr hPe).2
        have hdvd_sum :
            (∑ e ∈ (roughBandOddSqfreeDivisors (G 0) (P + 1) k).filter (fun e => P ∣ e),
              if InGeomEndpointRosser b G M D' e then (liouvilleSign e : ℝ) else 0) =
            -(if b = true → (geomSlabUpper G M P) ^ 3 ≤ D' then
                ∑ c ∈ roughBandOddSqfreeDivisors (G 0) P k,
                  if InGeomEndpointRosser (!b) G M (D' / geomSlabUpper G M P) c then
                    (liouvilleSign c : ℝ)
                  else 0
              else 0) := by
          have hbij :
              (∑ e ∈ (roughBandOddSqfreeDivisors (G 0) (P + 1) k).filter (fun e => P ∣ e),
                if InGeomEndpointRosser b G M D' e then (liouvilleSign e : ℝ) else 0) =
              ∑ c ∈ roughBandOddSqfreeDivisors (G 0) P k,
                if InGeomEndpointRosser b G M D' (P * c) then (liouvilleSign (P * c) : ℝ) else 0 := by
            refine Finset.sum_bij (fun e _ => e / P) ?_ ?_ ?_ ?_
            · intro e he
              rcases Finset.mem_filter.mp he with ⟨he_band, hPe⟩
              unfold roughBandOddSqfreeDivisors at he_band ⊢
              rcases Finset.mem_filter.mp he_band with ⟨hdiv_e, he_odd, he_sq, he_sm⟩
              rcases Nat.mem_divisors.mp hdiv_e with ⟨hek, hk0⟩
              have he_eq : P * (e / P) = e := Nat.mul_div_cancel' hPe
              have hc_dvd_e : e / P ∣ e := ⟨P, by rw [mul_comm, he_eq]⟩
              have hc_dvd_k : e / P ∣ k := dvd_trans hc_dvd_e hek
              have hc_odd : (e / P) % 2 = 1 := by
                by_contra hce
                have h2 : (e / P) % 2 = 0 := by omega
                have : e % 2 = 0 := by rw [← he_eq, Nat.mul_mod, h2]; simp
                omega
              have hc_sq : Squarefree (e / P) := Squarefree.squarefree_of_dvd hc_dvd_e he_sq
              refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hc_dvd_k, hk0⟩, hc_odd, hc_sq, ?_⟩
              intro q hq hqc
              rcases he_sm q hq (dvd_trans hqc hc_dvd_e) with ⟨hq0, hq_lt⟩
              have hne : q ≠ P := by
                intro hqP
                have hP2 : P * P ∣ e := by rw [hqP] at hqc; rw [← he_eq]; exact mul_dvd_mul_left P hqc
                exact hP_pr.ne_one (Nat.isUnit_iff.mp (he_sq P hP2))
              exact ⟨hq0, by omega⟩
            · intro e₁ he₁ e₂ he₂ hdiv_eq
              have hPe₁ := (Finset.mem_filter.mp he₁).2
              have hPe₂ := (Finset.mem_filter.mp he₂).2
              rw [← Nat.mul_div_cancel' hPe₁, ← Nat.mul_div_cancel' hPe₂, hdiv_eq]
            · intro c hc
              unfold roughBandOddSqfreeDivisors at hc
              rcases Finset.mem_filter.mp hc with ⟨hdiv_c, hc_odd, hc_sq, hc_sm⟩
              rcases Nat.mem_divisors.mp hdiv_c with ⟨hck, hk0⟩
              refine ⟨P * c, ?_, Nat.mul_div_cancel_left c hP_pr.pos⟩
              refine Finset.mem_filter.mpr ⟨?_, dvd_mul_right P c⟩
              unfold roughBandOddSqfreeDivisors
              have hcop_Pc : Nat.Coprime P c :=
                hP_pr.coprime_iff_not_dvd.mpr fun hPc => Nat.lt_irrefl P (hc_sm P hP_pr hPc).2
              have hP_not_c : ¬ P ∣ c :=
                fun hPc => Nat.lt_irrefl P (hc_sm P hP_pr hPc).2
              have hPc_dvd_k : P * c ∣ k := hcop_Pc.mul_dvd_of_dvd_of_dvd hP_dvd hck
              have _ := hP_not_c
              refine Finset.mem_filter.mpr
                ⟨Nat.mem_divisors.mpr ⟨hPc_dvd_k, hk0⟩,
                  by rw [Nat.mul_mod, hP_odd, hc_odd],
                  (Nat.squarefree_mul hcop_Pc).mpr ⟨hP_pr.squarefree, hc_sq⟩, ?_⟩
              intro q hq hqPc
              rcases hq.dvd_mul.mp hqPc with hqP | hqc
              · have hqe : q = P := ((Nat.Prime.dvd_iff_eq hP_pr hq.ne_one).mp hqP).symm
                rw [hqe]; exact ⟨hP_ge0, Nat.lt_succ_self P⟩
              · exact ⟨(hc_sm q hq hqc).1, Nat.lt_succ_of_lt (hc_sm q hq hqc).2⟩
            · intro e he
              rw [Nat.mul_div_cancel' (Finset.mem_filter.mp he).2]
          rw [hbij]
          by_cases hstop : b = true → (geomSlabUpper G M P) ^ 3 ≤ D'
          · rw [ite_true' hstop, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c hc => ?_
            unfold roughBandOddSqfreeDivisors at hc
            rcases Finset.mem_filter.mp hc with ⟨hdiv_c, _, _, hc_sm⟩
            have hck : c ∣ k := (Nat.mem_divisors.mp hdiv_c).1
            have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hck hk
            have hiff_Pc := inGeomEndpointRosser_mul_prime_iff b G M D' hP_pr hc1
              (fun q hq hqc => (hc_sm q hq hqc).2)
            rw [liouvilleSign_prime_mul hP_pr (by omega : c ≠ 0)]
            by_cases hrc : InGeomEndpointRosser (!b) G M (D' / geomSlabUpper G M P) c
            · rw [ite_true' (hiff_Pc.mpr ⟨hP_ge0, hP_lt, hstop, hrc⟩), ite_true' hrc]
              push_cast; ring
            · rw [ite_false' (fun h => hrc (hiff_Pc.mp h).2.2.2), ite_false' hrc, neg_zero]
          · rw [ite_false' hstop, neg_zero]
            refine Finset.sum_eq_zero fun c hc => ?_
            unfold roughBandOddSqfreeDivisors at hc
            rcases Finset.mem_filter.mp hc with ⟨hdiv_c, _, _, hc_sm⟩
            have hck : c ∣ k := (Nat.mem_divisors.mp hdiv_c).1
            have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hck hk
            have hiff_Pc := inGeomEndpointRosser_mul_prime_iff b G M D' hP_pr hc1
              (fun q hq hqc => (hc_sm q hq hqc).2)
            exact ite_false' (fun h => hstop (hiff_Pc.mp h).2.2.1)
        rw [hnot_dvd_eq, hdvd_sum]; ring
      rcases ihP D with ⟨hrough_D, hU_D, hL_D⟩
      rcases ihP (D / geomSlabUpper G M P) with ⟨hrough_div, hU_div, hL_div⟩
      refine ⟨fun hr => absurd hr hnot_rough, ?_, ?_⟩
      · have hspT : geomRosserBandDivisorSum true G M (P + 1) D k =
            geomRosserBandDivisorSum true G M P D k -
              (if true = true → (geomSlabUpper G M P) ^ 3 ≤ D then
                geomRosserBandDivisorSum false G M P (D / geomSlabUpper G M P) k
              else 0) := hsplit true D
        rw [hspT]
        by_cases hst : (true = true → (geomSlabUpper G M P) ^ 3 ≤ D)
        · rw [ite_true' hst]
          by_cases hrP : IsBandRough (G 0) P k
          · rw [(hrough_D hrP).1, (hrough_div hrP).2]; norm_num
          · rw [ite_false' hrP] at hL_div
            linarith only [hU_D, hL_div]
        · rw [ite_false' hst, sub_zero]; exact hU_D
      · have hspF : geomRosserBandDivisorSum false G M (P + 1) D k =
            geomRosserBandDivisorSum false G M P D k -
              (if false = true → (geomSlabUpper G M P) ^ 3 ≤ D then
                geomRosserBandDivisorSum true G M P (D / geomSlabUpper G M P) k
              else 0) := hsplit false D
        rw [hspF, ite_false' hnot_rough]
        have hst_f : (false = true → (geomSlabUpper G M P) ^ 3 ≤ D) := fun h => by cases h
        rw [ite_true' hst_f]
        by_cases hrP : IsBandRough (G 0) P k
        · rw [(hrough_D hrP).2, (hrough_div hrP).1]; norm_num
        · rw [ite_false' hrP] at hL_D
          linarith only [hL_D, hU_div]
    · have hsame_set :
          roughBandOddSqfreeDivisors (G 0) (P + 1) k = roughBandOddSqfreeDivisors (G 0) P k := by
        ext e
        unfold roughBandOddSqfreeDivisors
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hek, hk0⟩, hodd, hsq, hsm⟩
          refine ⟨⟨hek, hk0⟩, hodd, hsq, fun q hq hqe => ?_⟩
          rcases hsm q hq hqe with ⟨hq0, hq_lt⟩
          have hne : q ≠ P := by
            intro hqP
            have hq_odd : P % 2 = 1 := by
              rw [← hqP]
              by_contra hqe2
              have h2 : q % 2 = 0 := by omega
              rcases hqe with ⟨m, hm⟩
              rw [hm, Nat.mul_mod, h2] at hodd; simp at hodd
            rw [hqP] at hq hq0 hqe
            exact hP ⟨hq, hq_odd, hq0, dvd_trans hqe hek⟩
          exact ⟨hq0, by omega⟩
        · rintro ⟨⟨hek, hk0⟩, hodd, hsq, hsm⟩
          exact ⟨⟨hek, hk0⟩, hodd, hsq, fun q hq hqe =>
            ⟨(hsm q hq hqe).1, Nat.lt_succ_of_lt (hsm q hq hqe).2⟩⟩
      have hsame_sum : ∀ b,
          geomRosserBandDivisorSum b G M (P + 1) D k = geomRosserBandDivisorSum b G M P D k := by
        intro b; unfold geomRosserBandDivisorSum; rw [hsame_set]
      have hrough_iff : IsBandRough (G 0) (P + 1) k ↔ IsBandRough (G 0) P k := by
        constructor
        · intro hr q hq hq2 hq0 hql
          exact hr q hq hq2 hq0 (Nat.lt_succ_of_lt hql)
        · intro hr q hq hq2 hq0 hql hqk
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hql) with rfl | hlt
          · have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
            exact hP ⟨hq, hq_odd, hq0, hqk⟩
          · exact hr q hq hq2 hq0 hlt hqk
      rcases ihP D with ⟨hrough_D, hU_D, hL_D⟩
      rw [hsame_sum true, hsame_sum false]
      refine ⟨fun hr => hrough_D (hrough_iff.mp hr), hU_D, ?_⟩
      by_cases hr : IsBandRough (G 0) (P + 1) k
      · rw [ite_true' hr]; rw [ite_true' (hrough_iff.mp hr)] at hL_D; exact hL_D
      · rw [ite_false' hr]
        rw [ite_false' (fun h => hr (hrough_iff.mpr h))] at hL_D
        exact hL_D

/-- **Multiplicative Closure of `InPascadiDWellNat` Across `< G₀`-Smooth × `G₀`-Rough Factors**:
If `d_sm ∈ InPascadiDWellNat D_sm` has all prime factors `< G₀` and `d_rg ∈ InPascadiDWellNat D_rg`
has all prime factors `≥ G₀` (`1 ≤ D_sm`, `1 ≤ D_rg`), then
`d_sm * d_rg ∈ InPascadiDWellNat (D_sm * D_rg)`. -/
theorem inPascadiDWellNat_mul_of_smooth_rough
    {G₀ D_sm D_rg d_sm d_rg : ℕ}
    (hD_sm : 1 ≤ D_sm) (hD_rg : 1 ≤ D_rg)
    (hsm : ∀ q : ℕ, Nat.Prime q → q ∣ d_sm → q < G₀)
    (hrg : ∀ q : ℕ, Nat.Prime q → q ∣ d_rg → G₀ ≤ q)
    (hw_sm : InPascadiDWellNat D_sm d_sm)
    (hw_rg : InPascadiDWellNat D_rg d_rg) :
    InPascadiDWellNat (D_sm * D_rg) (d_sm * d_rg) := by
  have hdrg_le : d_rg ≤ D_rg := hw_rg.le hD_rg
  rcases hw_sm with ⟨hsm1, hsm_sq, hsm_cond⟩
  rcases hw_rg with ⟨hrg1, hrg_sq, hrg_cond⟩
  have hcop : Nat.Coprime d_sm d_rg := by
    refine Nat.coprime_of_dvd' fun q hq hq_sm hq_rg => ?_
    have h1 := hsm q hq hq_sm
    have h2 := hrg q hq hq_rg
    omega
  have hpf_union : (d_sm * d_rg).primeFactors = d_sm.primeFactors ∪ d_rg.primeFactors :=
    Nat.Coprime.primeFactors_mul hcop
  have hdisj : Disjoint d_sm.primeFactors d_rg.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop
  refine ⟨Nat.mul_pos hsm1 hrg1, (Nat.squarefree_mul hcop).mpr ⟨hsm_sq, hrg_sq⟩, ?_⟩
  intro p hp
  rw [hpf_union] at hp ⊢
  rcases Finset.mem_union.mp hp with hp_sm | hp_rg
  · rcases Nat.mem_primeFactors.mp hp_sm with ⟨hp_pr, hp_dvd, _⟩
    have hp_lt : p < G₀ := hsm p hp_pr hp_dvd
    have hfilt_eq :
        (d_sm.primeFactors ∪ d_rg.primeFactors).filter (fun q => p < q) =
          (d_sm.primeFactors.filter (fun q => p < q)) ∪ d_rg.primeFactors := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hq_sm | hq_rg, hpq⟩
        · exact Or.inl ⟨hq_sm, hpq⟩
        · exact Or.inr hq_rg
      · rintro (⟨hq_sm, hpq⟩ | hq_rg)
        · exact ⟨Or.inl hq_sm, hpq⟩
        · rcases Nat.mem_primeFactors.mp hq_rg with ⟨hq_pr, hq_dvd, _⟩
          exact ⟨Or.inr hq_rg, lt_of_lt_of_le hp_lt (hrg q hq_pr hq_dvd)⟩
    have hdisj_filt :
        Disjoint (d_sm.primeFactors.filter (fun q => p < q)) d_rg.primeFactors :=
      Disjoint.mono_left (Finset.filter_subset _ _) hdisj
    rw [hfilt_eq, Finset.prod_union hdisj_filt, Nat.prod_primeFactors_of_squarefree hrg_sq]
    calc ((∏ q ∈ d_sm.primeFactors.filter (fun q => p < q), q) * d_rg) * p ^ 2
        = ((∏ q ∈ d_sm.primeFactors.filter (fun q => p < q), q) * p ^ 2) * d_rg := by ring
      _ ≤ D_sm * D_rg := Nat.mul_le_mul (hsm_cond p hp_sm) hdrg_le
  · rcases Nat.mem_primeFactors.mp hp_rg with ⟨hp_pr, hp_dvd, _⟩
    have hp_ge : G₀ ≤ p := hrg p hp_pr hp_dvd
    have hfilt_eq :
        (d_sm.primeFactors ∪ d_rg.primeFactors).filter (fun q => p < q) =
          d_rg.primeFactors.filter (fun q => p < q) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hq_sm | hq_rg, hpq⟩
        · exfalso
          rcases Nat.mem_primeFactors.mp hq_sm with ⟨hq_pr, hq_dvd, _⟩
          have := hsm q hq_pr hq_dvd; omega
        · exact ⟨hq_rg, hpq⟩
      · rintro ⟨hq_rg, hpq⟩
        exact ⟨Or.inr hq_rg, hpq⟩
    rw [hfilt_eq]
    calc (∏ q ∈ d_rg.primeFactors.filter (fun q => p < q), q) * p ^ 2
        ≤ D_rg := hrg_cond p hp_rg
      _ = 1 * D_rg := (one_mul D_rg).symm
      _ ≤ D_sm * D_rg := Nat.mul_le_mul_right D_rg hD_sm

private lemma smoothPart_roughPart_props (G₀ : ℕ) {d : ℕ} (hd1 : 1 ≤ d) :
    1 ≤ smoothPart G₀ d ∧ 1 ≤ roughPart G₀ d ∧
    smoothPart G₀ d ∣ d ∧ roughPart G₀ d ∣ d ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ smoothPart G₀ d → q < G₀) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ roughPart G₀ d → G₀ ≤ q) := by
  have hd0 : d ≠ 0 := by omega
  have hmul : smoothPart G₀ d * roughPart G₀ d = d := smoothPart_mul_roughPart G₀ hd0
  have hsm_dvd : smoothPart G₀ d ∣ d := ⟨roughPart G₀ d, hmul.symm⟩
  have hrg_dvd : roughPart G₀ d ∣ d := ⟨smoothPart G₀ d, by rw [mul_comm, hmul]⟩
  have hsm1 : 1 ≤ smoothPart G₀ d := Nat.pos_of_dvd_of_pos hsm_dvd hd1
  have hrg1 : 1 ≤ roughPart G₀ d := Nat.pos_of_dvd_of_pos hrg_dvd hd1
  have hlist_dvd : ∀ {L : List ℕ} {q : ℕ},
      (∀ p ∈ L, Nat.Prime p) → Nat.Prime q → q ∣ L.prod → q ∈ L := by
    intro L q
    induction L with
    | nil =>
      intro _ hq hd
      exact absurd (Nat.le_of_dvd zero_lt_one hd) (not_le_of_gt hq.one_lt)
    | cons p L ih =>
      intro hall hq hd
      simp only [List.prod_cons] at hd
      have hp_pr : Nat.Prime p := hall p List.mem_cons_self
      rcases hq.dvd_mul.mp hd with hqp | hqL
      · have hqe : q = p := ((Nat.Prime.dvd_iff_eq hp_pr hq.ne_one).mp hqp).symm
        subst hqe; exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (ih (fun x hx => hall x (List.mem_cons_of_mem p hx)) hq hqL)
  refine ⟨hsm1, hrg1, hsm_dvd, hrg_dvd, ?_, ?_⟩
  · intro q hq hqd
    unfold smoothPart at hqd
    have hmem := hlist_dvd
      (fun p hp => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1) hq hqd
    simpa using (List.mem_filter.mp hmem).2
  · intro q hq hqd
    unfold roughPart at hqd
    have hmem := hlist_dvd
      (fun p hp => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1) hq hqd
    simpa using (List.mem_filter.mp hmem).2

private lemma smoothPart_and_roughPart_of_mul_smooth_rough
    (G₀ : ℕ) {d_sm d_rg : ℕ} (hsm1 : 1 ≤ d_sm) (hrg1 : 1 ≤ d_rg)
    (hsm : ∀ q : ℕ, Nat.Prime q → q ∣ d_sm → q < G₀)
    (hrg : ∀ q : ℕ, Nat.Prime q → q ∣ d_rg → G₀ ≤ q) :
    smoothPart G₀ (d_sm * d_rg) = d_sm ∧ roughPart G₀ (d_sm * d_rg) = d_rg := by
  have hmul_pos : 1 ≤ d_sm * d_rg := Nat.mul_pos hsm1 hrg1
  rcases smoothPart_roughPart_props G₀ hmul_pos with ⟨_, _, _, _, ha_sm, hb_rg⟩
  have hprod_eq : smoothPart G₀ (d_sm * d_rg) * roughPart G₀ (d_sm * d_rg) = d_sm * d_rg :=
    smoothPart_mul_roughPart G₀ (by omega)
  have hcop_a_drg : Nat.Coprime (smoothPart G₀ (d_sm * d_rg)) d_rg :=
    Nat.coprime_of_dvd' fun q hq h1 h2 => by
      have := ha_sm q hq h1; have := hrg q hq h2; omega
  have hcop_dsm_b : Nat.Coprime d_sm (roughPart G₀ (d_sm * d_rg)) :=
    Nat.coprime_of_dvd' fun q hq h1 h2 => by
      have := hsm q hq h1; have := hb_rg q hq h2; omega
  have ha_dvd : smoothPart G₀ (d_sm * d_rg) ∣ d_sm :=
    hcop_a_drg.dvd_of_dvd_mul_right ⟨roughPart G₀ (d_sm * d_rg), hprod_eq.symm⟩
  have hdsm_dvd : d_sm ∣ smoothPart G₀ (d_sm * d_rg) :=
    hcop_dsm_b.dvd_of_dvd_mul_right ⟨d_rg, hprod_eq⟩
  have ha_eq : smoothPart G₀ (d_sm * d_rg) = d_sm := Nat.dvd_antisymm ha_dvd hdsm_dvd
  rw [ha_eq] at hprod_eq
  exact ⟨ha_eq, Nat.eq_of_mul_eq_mul_left hsm1 hprod_eq⟩

/-- **Iwaniec–Lichtman (`arXiv:2109.02851`, Eq. (5.10)–(5.12)) & Pascadi (`arXiv:2505.00653`,
Theorem 5.4, p. 28) Parity-Coupled Well-Factorable Base Lower-Bound Sieve Weight (`\tilde\lambda^-`)**:
Factors `d = smoothPart (G 0) d * roughPart (G 0) d` at `G 0 = ⌊N^{ε_P^2}⌋₊ + 1`, applying
Pascadi's pure geometric-slab recursion `InGeomEndpointRosser false G M (D₀ / D_pre)` on
`[G 0, P₀)` and toggling the `< G 0` pre-sieve `InRosserSieve _ D_pre` by the parity of
`bigOmega (roughPart (G 0) d)`. -/
noncomputable def iwaniecBaseLowerWeight
    (G : ℕ → ℕ) (M P₀ D_pre D₀ d : ℕ) : ℝ :=
  let d_sm := smoothPart (G 0) d
  let d_rg := roughPart (G 0) d
  if d % 2 = 1 ∧ Squarefree d ∧ (∀ q : ℕ, Nat.Prime q → q ∣ d → q < P₀) ∧
      InGeomEndpointRosser false G M (D₀ / D_pre) d_rg ∧
      InRosserSieve (decide (bigOmega d_rg % 2 = 1)) D_pre d_sm then
    (liouvilleSign d : ℝ)
  else 0

/-- **Iwaniec–Lichtman & Pascadi Parity-Coupled Well-Factorable Collar Product Sieve Weight
(`\tilde\lambda^+_j(p₁ * c)`)**:
Evaluated on `d = p₁ * c` (`p₁ = maxPrimeFac d ∈ [P_lo, P_hi)`, `c = d / p₁` `< P_lo`-smooth),
applying `InGeomEndpointRosser true G M ((D_j / D_pre) / p₁)` to `roughPart (G 0) c` and
`InRosserSieve (!decide (bigOmega (roughPart (G 0) c) % 2 = 1)) D_pre` to `smoothPart (G 0) c`. -/
noncomputable def iwaniecCollarProductWeight
    (G : ℕ → ℕ) (M P_lo P_hi D_pre D_j d : ℕ) : ℝ :=
  let p₁ := maxPrimeFac d
  let c := d / p₁
  let c_sm := smoothPart (G 0) c
  let c_rg := roughPart (G 0) c
  if 2 ≤ d ∧ d % 2 = 1 ∧ Squarefree d ∧ P_lo ≤ p₁ ∧ p₁ < P_hi ∧
      p₁ ^ 2 ≤ D_j / D_pre ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ c → q < P_lo) ∧
      InGeomEndpointRosser true G M ((D_j / D_pre) / p₁) c_rg ∧
      InRosserSieve (!decide (bigOmega c_rg % 2 = 1)) D_pre c_sm then
    (liouvilleSign c : ℝ)
  else 0

theorem inPascadiDWellNat_of_iwaniecBaseLowerWeight_support
    {G : ℕ → ℕ} {M m₀ D_pre D₀ d : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1)) (hm₀_le : m₀ ≤ M)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hD_geom : 1 ≤ D₀ / D_pre) (hP0_sq : (G m₀) ^ 2 ≤ D₀ / D_pre)
    (hd1 : 1 ≤ d)
    (hsm_P0 : ∀ q : ℕ, Nat.Prime q → q ∣ d → q < G m₀)
    (hgeom : InGeomEndpointRosser false G M (D₀ / D_pre) (roughPart (G 0) d))
    (hros : InRosserSieve (decide (bigOmega (roughPart (G 0) d) % 2 = 1)) D_pre
      (smoothPart (G 0) d)) :
    InPascadiDWellNat D₀ d := by
  rcases smoothPart_roughPart_props (G 0) hd1 with ⟨_, _, _, hrg_dvd, hd_sm, hd_rg⟩
  have hmul : smoothPart (G 0) d * roughPart (G 0) d = d :=
    smoothPart_mul_roughPart (G 0) (by omega)
  have hw_sm : InPascadiDWellNat D_pre (smoothPart (G 0) d) :=
    inPascadiDWellNat_of_inRosserSieve hros hD_pre fun _ q hq hqd =>
      (Nat.pow_le_pow_left (hd_sm q hq hqd).le 2).trans hG0_sq
  have hw_rg : InPascadiDWellNat (D₀ / D_pre) (roughPart (G 0) d) := by
    refine inPascadiDWellNat_of_inGeomEndpointRosser hmono hgeom hD_geom fun _ q hq hqd => ?_
    have hq_lt_Gm0 : q < G m₀ := hsm_P0 q hq (dvd_trans hqd hrg_dvd)
    have hq_ge_G0 : G 0 ≤ q := hd_rg q hq hqd
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      subst hm0; omega
    rcases exists_slab_of_mem_Ico (fun k hk => hmono k (lt_of_lt_of_le hk hm₀_le)) hq_ge_G0 hq_lt_Gm0
      with ⟨m, hm, hm_lo, hm_hi⟩
    rw [geomSlabUpper_eq_of_mem_slab hmono (lt_of_lt_of_le hm hm₀_le) hm_lo hm_hi]
    have hGm1_le : G (m + 1) ≤ G m₀ := mono_of_step_mono hmono hm hm₀_le
    exact (Nat.pow_le_pow_left hGm1_le 2).trans hP0_sq
  have hw_prod := inPascadiDWellNat_mul_of_smooth_rough hD_pre hD_geom hd_sm hd_rg hw_sm hw_rg
  rw [hmul] at hw_prod
  exact hw_prod.mono (Nat.mul_div_le D₀ D_pre)

theorem iwaniecBaseLowerWeight_eq_zero_of_not_inPascadiDWellNat
    {G : ℕ → ℕ} {M m₀ D_pre D₀ d : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1)) (hm₀_le : m₀ ≤ M)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hD_geom : 1 ≤ D₀ / D_pre) (hP0_sq : (G m₀) ^ 2 ≤ D₀ / D_pre)
    (hnot : ¬ InPascadiDWellNat D₀ d) :
    iwaniecBaseLowerWeight G M (G m₀) D_pre D₀ d = 0 := by
  unfold iwaniecBaseLowerWeight
  dsimp only
  refine ite_false' ?_
  rintro ⟨hd_odd, _, hsm, hgeom, hros⟩
  have hd1 : 1 ≤ d := by omega
  exact hnot (inPascadiDWellNat_of_iwaniecBaseLowerWeight_support
    hmono hm₀_le hD_pre hG0_sq hD_geom hP0_sq hd1 hsm hgeom hros)

theorem inPascadiDWellNat_of_iwaniecCollar_mul_prime
    {G : ℕ → ℕ} {M P_lo D_pre D_j p₁ c : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1))
    (hG0_le_Plo : G 0 ≤ P_lo)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hp₁ : Nat.Prime p₁) (hPlo : P_lo ≤ p₁)
    (hp₁_sq : p₁ ^ 2 ≤ D_j / D_pre)
    (hc1 : 1 ≤ c)
    (hsm_c : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < P_lo)
    (hgeom : InGeomEndpointRosser true G M ((D_j / D_pre) / p₁) (roughPart (G 0) c))
    (hros : InRosserSieve (!decide (bigOmega (roughPart (G 0) c) % 2 = 1)) D_pre
      (smoothPart (G 0) c)) :
    InPascadiDWellNat D_j (p₁ * c) := by
  rcases smoothPart_roughPart_props (G 0) hc1 with ⟨_, hrg1, _, hrg_dvd, hc_sm, hc_rg⟩
  have hmul_c : smoothPart (G 0) c * roughPart (G 0) c = c :=
    smoothPart_mul_roughPart (G 0) (by omega)
  have hw_sm : InPascadiDWellNat D_pre (smoothPart (G 0) c) :=
    inPascadiDWellNat_of_inRosserSieve hros hD_pre fun _ q hq hqd =>
      (Nat.pow_le_pow_left (hc_sm q hq hqd).le 2).trans hG0_sq
  have hdiv_pos : 1 ≤ (D_j / D_pre) / p₁ := by
    rw [Nat.le_div_iff_mul_le hp₁.pos]; nlinarith [hp₁.two_le]
  have hw_rg : InPascadiDWellNat ((D_j / D_pre) / p₁) (roughPart (G 0) c) :=
    inPascadiDWellNat_of_inGeomEndpointRosser hmono hgeom hdiv_pos (fun htf => by cases htf)
  have hrg_lt_p₁ : ∀ q : ℕ, Nat.Prime q → q ∣ roughPart (G 0) c → q < p₁ :=
    fun q hq hqd => lt_of_lt_of_le (hsm_c q hq (dvd_trans hqd hrg_dvd)) hPlo
  have hw_p1_rg : InPascadiDWellNat (D_j / D_pre) (p₁ * roughPart (G 0) c) :=
    (inPascadiDWellNat_mul_prime_iff hp₁ hrg1 hrg_lt_p₁).mpr ⟨hp₁_sq, hw_rg⟩
  have hD_geom_pos : 1 ≤ D_j / D_pre := by nlinarith [hp₁.two_le]
  have hp1_rg_ge_G0 : ∀ q : ℕ, Nat.Prime q → q ∣ p₁ * roughPart (G 0) c → G 0 ≤ q := by
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with hqp | hqrg
    · have hqe : q = p₁ := ((Nat.Prime.dvd_iff_eq hp₁ hq.ne_one).mp hqp).symm
      subst hqe; exact hG0_le_Plo.trans hPlo
    · exact hc_rg q hq hqrg
  have hw_prod := inPascadiDWellNat_mul_of_smooth_rough
    hD_pre hD_geom_pos hc_sm hp1_rg_ge_G0 hw_sm hw_p1_rg
  have harrange : smoothPart (G 0) c * (p₁ * roughPart (G 0) c) = p₁ * c := by
    calc smoothPart (G 0) c * (p₁ * roughPart (G 0) c)
        = p₁ * (smoothPart (G 0) c * roughPart (G 0) c) := by ring
      _ = p₁ * c := by rw [hmul_c]
  rw [harrange] at hw_prod
  exact hw_prod.mono (Nat.mul_div_le D_j D_pre)

theorem iwaniecCollarProductWeight_eq_zero_of_not_inPascadiDWellNat
    {G : ℕ → ℕ} {M P_lo P_hi D_pre D_j d : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1))
    (hG0_le_Plo : G 0 ≤ P_lo)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hnot : ¬ InPascadiDWellNat D_j d) :
    iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j d = 0 := by
  unfold iwaniecCollarProductWeight
  dsimp only
  refine ite_false' ?_
  rintro ⟨hd2, hd_odd, _, hPlo, _, hp₁_sq, hsm_c, hgeom, hros⟩
  rcases maxPrimeFac_prime_and_dvd hd2 with ⟨hp₁_pr, hp₁_dvd⟩
  have hd_eq : maxPrimeFac d * (d / maxPrimeFac d) = d := Nat.mul_div_cancel' hp₁_dvd
  have hc1 : 1 ≤ d / maxPrimeFac d := by
    have : 0 < maxPrimeFac d * (d / maxPrimeFac d) := by rw [hd_eq]; omega
    exact Nat.pos_of_mul_pos_left this
  have hwell := inPascadiDWellNat_of_iwaniecCollar_mul_prime
    hmono hG0_le_Plo hD_pre hG0_sq hp₁_pr hPlo hp₁_sq hc1 hsm_c hgeom hros
  rw [hd_eq] at hwell
  exact hnot hwell

/-- Parity-coupled smooth × rough divisor sum over `smoothOddSqfreeDivisors P k` (Iwaniec–Lichtman
`arXiv:2109.02851`, Eq. (5.10)–(5.12)). -/
noncomputable def iwaniecParityCoupledDivisorSum
    (b_top : Bool) (G : ℕ → ℕ) (M P D_pre D_geom k : ℕ) : ℝ :=
  ∑ e ∈ smoothOddSqfreeDivisors P k,
    if InGeomEndpointRosser b_top G M D_geom (roughPart (G 0) e) ∧
        InRosserSieve ((if b_top then !decide (bigOmega (roughPart (G 0) e) % 2 = 1) else decide (bigOmega (roughPart (G 0) e) % 2 = 1)))
          D_pre (smoothPart (G 0) e) then
      (liouvilleSign e : ℝ)
    else 0

private lemma liouvilleSign_eq_of_bigOmega_mod_two (n : ℕ) :
    (liouvilleSign n : ℝ) = if bigOmega n % 2 = 1 then -1 else 1 := by
  unfold liouvilleSign
  push_cast
  rcases Nat.mod_two_eq_zero_or_one (bigOmega n) with h0 | h1
  · rw [ite_false' (by omega)]
    rcases Nat.even_iff.mpr h0 with ⟨m, hm⟩
    rw [hm, ← two_mul, pow_mul]
    norm_num
  · rw [ite_true' h1]
    rcases Nat.odd_iff.mpr h1 with ⟨m, hm⟩
    rw [hm, pow_succ, pow_mul]
    norm_num

/-- **Iwaniec–Lichtman Parity-Coupled Smooth × Rough Convolution Lemma
(`arXiv:2109.02851`, Proposition 5.4 / Eq. (5.12))**:
Convolving `< G 0`-smooth Rosser weights (with upper/lower polarity toggled by
`bigOmega (roughPart (G 0) e) % 2`) against `InGeomEndpointRosser` on `[G 0, P)` (`G 0 ≤ P ≤ G M`)
preserves **exact combinatorial sieve majorant and minorant inequalities** on `IsOddRough P k`. -/
theorem iwaniecParityCoupledDivisorSum_eq_and_bounds
    {k : ℕ} (hk : 1 ≤ k) {G : ℕ → ℕ} {M P : ℕ}
    (hG0_le_P : G 0 ≤ P) (hP_le_GM : P ≤ G M) (D_pre D_geom : ℕ) :
    (IsOddRough P k →
      iwaniecParityCoupledDivisorSum true G M P D_pre D_geom k = 1 ∧
        iwaniecParityCoupledDivisorSum false G M P D_pre D_geom k = 1) ∧
    0 ≤ iwaniecParityCoupledDivisorSum true G M P D_pre D_geom k ∧
    iwaniecParityCoupledDivisorSum false G M P D_pre D_geom k ≤
      (if IsOddRough P k then 1 else 0) := by
  -- Step 1: Factor `smoothOddSqfreeDivisors P k` bijectively into
  -- `roughBandOddSqfreeDivisors (G 0) P k ×ˢ smoothOddSqfreeDivisors (G 0) k`:
  have hfact : ∀ b_top : Bool,
      iwaniecParityCoupledDivisorSum b_top G M P D_pre D_geom k =
        ∑ e_rg ∈ roughBandOddSqfreeDivisors (G 0) P k,
          if InGeomEndpointRosser b_top G M D_geom e_rg then
            (liouvilleSign e_rg : ℝ) *
              rosserSmoothDivisorSum
                ((if b_top then !decide (bigOmega e_rg % 2 = 1) else decide (bigOmega e_rg % 2 = 1))) (G 0) D_pre k
          else 0 := by
    intro b_top
    unfold iwaniecParityCoupledDivisorSum rosserSmoothDivisorSum
    have hbij :
        (∑ e ∈ smoothOddSqfreeDivisors P k,
          if InGeomEndpointRosser b_top G M D_geom (roughPart (G 0) e) ∧
              InRosserSieve ((if b_top then !decide (bigOmega (roughPart (G 0) e) % 2 = 1) else decide (bigOmega (roughPart (G 0) e) % 2 = 1)))
                D_pre (smoothPart (G 0) e) then
            (liouvilleSign e : ℝ)
          else 0) =
        ∑ p ∈ roughBandOddSqfreeDivisors (G 0) P k ×ˢ smoothOddSqfreeDivisors (G 0) k,
          if InGeomEndpointRosser b_top G M D_geom p.1 ∧
              InRosserSieve ((if b_top then !decide (bigOmega p.1 % 2 = 1) else decide (bigOmega p.1 % 2 = 1))) D_pre p.2 then
            (liouvilleSign p.1 : ℝ) * (liouvilleSign p.2 : ℝ)
          else 0 := by
      refine Finset.sum_bij (fun e _ => (roughPart (G 0) e, smoothPart (G 0) e)) ?_ ?_ ?_ ?_
      · intro e he
        unfold smoothOddSqfreeDivisors at he
        rcases Finset.mem_filter.mp he with ⟨hdiv_e, he_odd, he_sq, he_smP⟩
        rcases Nat.mem_divisors.mp hdiv_e with ⟨hek, hk0⟩
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hek hk
        rcases smoothPart_roughPart_props (G 0) he1 with
          ⟨hsm1, hrg1, hsm_dvd, hrg_dvd, hsm_lt, hrg_ge⟩
        have hmul_eq : smoothPart (G 0) e * roughPart (G 0) e = e :=
          smoothPart_mul_roughPart (G 0) (by omega)
        have hsm_odd : (smoothPart (G 0) e) % 2 = 1 := by
          by_contra h0; have h2 : (smoothPart (G 0) e) % 2 = 0 := by omega
          have : e % 2 = 0 := by rw [← hmul_eq, Nat.mul_mod, h2]; simp
          omega
        have hrg_odd : (roughPart (G 0) e) % 2 = 1 := by
          by_contra h0; have h2 : (roughPart (G 0) e) % 2 = 0 := by omega
          have : e % 2 = 0 := by rw [← hmul_eq, Nat.mul_mod, h2]; simp
          omega
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · unfold roughBandOddSqfreeDivisors
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans hrg_dvd hek, hk0⟩, hrg_odd,
              Squarefree.squarefree_of_dvd hrg_dvd he_sq,
              fun q hq hqd => ⟨hrg_ge q hq hqd, he_smP q hq (dvd_trans hqd hrg_dvd)⟩⟩
        · unfold smoothOddSqfreeDivisors
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans hsm_dvd hek, hk0⟩, hsm_odd,
              Squarefree.squarefree_of_dvd hsm_dvd he_sq, hsm_lt⟩
      · intro e₁ he₁ e₂ he₂ hp_eq
        rcases Prod.mk.inj hp_eq with ⟨hrg_eq, hsm_eq⟩
        have he₁_1 : 1 ≤ e₁ := Nat.pos_of_dvd_of_pos
          (Nat.mem_divisors.mp (Finset.mem_filter.mp he₁).1).1 hk
        have he₂_1 : 1 ≤ e₂ := Nat.pos_of_dvd_of_pos
          (Nat.mem_divisors.mp (Finset.mem_filter.mp he₂).1).1 hk
        rw [← smoothPart_mul_roughPart (G 0) (by omega : e₁ ≠ 0),
          ← smoothPart_mul_roughPart (G 0) (by omega : e₂ ≠ 0), hrg_eq, hsm_eq]
      · rintro ⟨e_rg, e_sm⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hrg_mem, hsm_mem⟩
        unfold roughBandOddSqfreeDivisors at hrg_mem
        unfold smoothOddSqfreeDivisors at hsm_mem
        rcases Finset.mem_filter.mp hrg_mem with ⟨hdiv_rg, hrg_odd, hrg_sq, hrg_band⟩
        rcases Nat.mem_divisors.mp hdiv_rg with ⟨hrg_k, hk0⟩
        rcases Finset.mem_filter.mp hsm_mem with ⟨hdiv_sm, hsm_odd, hsm_sq, hsm_lt⟩
        have hsm_k : e_sm ∣ k := (Nat.mem_divisors.mp hdiv_sm).1
        have hrg1 : 1 ≤ e_rg := Nat.pos_of_dvd_of_pos hrg_k hk
        have hsm1 : 1 ≤ e_sm := Nat.pos_of_dvd_of_pos hsm_k hk
        have hcop : Nat.Coprime e_sm e_rg :=
          Nat.coprime_of_dvd' fun q hq h1 h2 => by
            have := hsm_lt q hq h1; have := (hrg_band q hq h2).1; omega
        rcases smoothPart_and_roughPart_of_mul_smooth_rough (G 0) hsm1 hrg1 hsm_lt
          (fun q hq hqd => (hrg_band q hq hqd).1) with ⟨hsm_eq, hrg_eq⟩
        refine ⟨e_sm * e_rg, ?_, Prod.ext hrg_eq hsm_eq⟩
        unfold smoothOddSqfreeDivisors
        refine Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd hsm_k hrg_k, hk0⟩,
            by rw [Nat.mul_mod, hsm_odd, hrg_odd],
            (Nat.squarefree_mul hcop).mpr ⟨hsm_sq, hrg_sq⟩, ?_⟩
        intro q hq hqd
        rcases hq.dvd_mul.mp hqd with h1 | h2
        · exact lt_of_lt_of_le (hsm_lt q hq h1) hG0_le_P
        · exact (hrg_band q hq h2).2
      · intro e he
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos
          (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1 hk
        rcases smoothPart_roughPart_props (G 0) he1 with ⟨hsm1, hrg1, _, _, _, _⟩
        have hmul_eq : smoothPart (G 0) e * roughPart (G 0) e = e :=
          smoothPart_mul_roughPart (G 0) (by omega)
        have hliouv : (liouvilleSign e : ℝ) =
            (liouvilleSign (roughPart (G 0) e) : ℝ) * (liouvilleSign (smoothPart (G 0) e) : ℝ) := by
          conv_lhs => rw [← hmul_eq]
          rw [liouvilleSign_mul (by omega) (by omega)]
          push_cast; ring
        rw [hliouv]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun e_rg _ => ?_
    by_cases hgeom : InGeomEndpointRosser b_top G M D_geom e_rg
    · rw [ite_true' hgeom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_sm _ => ?_
      by_cases hros : InRosserSieve ((if b_top then !decide (bigOmega e_rg % 2 = 1) else decide (bigOmega e_rg % 2 = 1))) D_pre e_sm
      · rw [ite_true' ⟨hgeom, hros⟩, ite_true' hros]
      · rw [ite_false' (fun h => hros h.2), ite_false' hros, mul_zero]
    · rw [ite_false' hgeom]
      exact Finset.sum_eq_zero fun e_sm _ => ite_false' (fun h => hgeom h.1)
  -- Step 2: Equivalence `IsOddRough P k ↔ IsOddRough (G 0) k ∧ IsBandRough (G 0) P k`:
  have hrough_iff : IsOddRough P k ↔ IsOddRough (G 0) k ∧ IsBandRough (G 0) P k := by
    constructor
    · intro hP
      refine ⟨fun q hq hq2 hqk => hG0_le_P.trans (hP q hq hq2 hqk), ?_⟩
      intro q hq hq2 _ hqlt hqk
      exact Nat.not_lt.mpr (hP q hq hq2 hqk) hqlt
    · rintro ⟨hG0, hband⟩ q hq hq2 hqk
      by_contra hnot
      have hltP : q < P := by omega
      have hge0 : G 0 ≤ q := hG0 q hq hq2 hqk
      exact hband q hq hq2 hge0 hltP hqk
  rcases rosserSmoothDivisorSum_eq_and_bounds hk (G 0) D_pre with ⟨hsm_eq1, hsm_U, hsm_L⟩
  rcases geomRosserBandDivisorSum_eq_and_bounds hk G M P hP_le_GM D_geom with
    ⟨hrg_eq1, hrg_U, hrg_L⟩
  -- Step 3: Case-split on `IsOddRough (G 0) k`!
  by_cases hG0 : IsOddRough (G 0) k
  · rcases hsm_eq1 hG0 with ⟨hsm_T, hsm_F⟩
    have hsm_any : ∀ b : Bool, rosserSmoothDivisorSum b (G 0) D_pre k = 1 := by
      intro b; cases b <;> [exact hsm_F; exact hsm_T]
    have hcollapse : ∀ b_top : Bool,
        iwaniecParityCoupledDivisorSum b_top G M P D_pre D_geom k =
          geomRosserBandDivisorSum b_top G M P D_geom k := by
      intro b_top
      rw [hfact b_top]
      unfold geomRosserBandDivisorSum
      refine Finset.sum_congr rfl fun e_rg _ => ?_
      rw [hsm_any, mul_one]
    rw [hcollapse true, hcollapse false]
    refine ⟨fun hP => hrg_eq1 (hrough_iff.mp hP).2, hrg_U, ?_⟩
    by_cases hP : IsOddRough P k
    · rw [ite_true' hP]; rw [ite_true' (hrough_iff.mp hP).2] at hrg_L; exact hrg_L
    · rw [ite_false' hP]
      have hnb : ¬ IsBandRough (G 0) P k := fun hb => hP (hrough_iff.mpr ⟨hG0, hb⟩)
      rw [ite_false' hnb] at hrg_L; exact hrg_L
  · have hnot_P : ¬ IsOddRough P k := fun hP => hG0 (hrough_iff.mp hP).1
    rw [ite_false' hG0] at hsm_L
    refine ⟨fun hP => absurd hP hnot_P, ?_, ?_⟩
    · rw [hfact true]
      refine Finset.sum_nonneg fun e_rg _ => ?_
      by_cases hgeom : InGeomEndpointRosser true G M D_geom e_rg
      · rw [ite_true' hgeom, liouvilleSign_eq_of_bigOmega_mod_two e_rg]
        by_cases hmod : bigOmega e_rg % 2 = 1
        · simp only [hmod, ↓reduceIte, decide_true, Bool.not_true]
          linarith only [hsm_L]
        · simp only [hmod, ↓reduceIte, decide_false, Bool.not_false]
          linarith only [hsm_U]
      · rw [ite_false' hgeom]
    · rw [ite_false' hnot_P, hfact false]
      refine Finset.sum_nonpos fun e_rg _ => ?_
      by_cases hgeom : InGeomEndpointRosser false G M D_geom e_rg
      · rw [ite_true' hgeom, liouvilleSign_eq_of_bigOmega_mod_two e_rg]
        by_cases hmod : bigOmega e_rg % 2 = 1
        · simp only [Bool.false_eq_true, hmod, ↓reduceIte, decide_true]
          linarith only [hsm_U]
        · simp only [Bool.false_eq_true, hmod, ↓reduceIte, decide_false]
          linarith only [hsm_L]
      · rw [ite_false' hgeom]

theorem sum_pascadiBaseSupport_iwaniecBaseLowerWeight_le_isRough
    {G : ℕ → ℕ} {M m₀ D_pre D₀ D N p : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1)) (hm₀_le : m₀ ≤ M)
    (hD2 : 2 ≤ D) (hD₀ : 1 ≤ D₀)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hD_geom : 1 ≤ D₀ / D_pre) (hP0_sq : (G m₀) ^ 2 ≤ D₀ / D_pre)
    (hp : p ∈ (Finset.Ioc D N).filter Nat.Prime) :
    (∑ d ∈ pascadiBaseSupport D₀,
      if d ∣ (p + 2) then iwaniecBaseLowerWeight G M (G m₀) D_pre D₀ d else 0) ≤
      if IsRough (G m₀) (p + 2) then (1 : ℝ) else 0 := by
  rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr⟩
  have hp_gt2 : 2 < p := lt_of_le_of_lt hD2 (Finset.mem_Ioc.mp hp_ioc).1
  have hp2_odd : (p + 2) % 2 = 1 := by
    rcases hp_pr.eq_two_or_odd with rfl | ho <;> omega
  have heq :
      (∑ d ∈ pascadiBaseSupport D₀,
        if d ∣ (p + 2) then iwaniecBaseLowerWeight G M (G m₀) D_pre D₀ d else 0) =
        iwaniecParityCoupledDivisorSum false G M (G m₀) D_pre (D₀ / D_pre) (p + 2) := by
    unfold iwaniecParityCoupledDivisorSum iwaniecBaseLowerWeight
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp_rw [← ite_and]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    unfold pascadiBaseSupport smoothOddSqfreeDivisors
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hd_odd, _⟩, hdp, _, hsq, hsm, hgeom, hros⟩
      exact ⟨⟨⟨hdp, by omega⟩, hd_odd, hsq, hsm⟩, hgeom, hros⟩
    · rintro ⟨⟨⟨hdp, _⟩, hd_odd, hsq, hsm⟩, hgeom, hros⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdp (by omega)
      have hwell : InPascadiDWellNat D₀ d :=
        inPascadiDWellNat_of_iwaniecBaseLowerWeight_support
          hmono hm₀_le hD_pre hG0_sq hD_geom hP0_sq hd1 hsm hgeom hros
      exact ⟨⟨⟨hwell.1, hwell.le hD₀⟩, hd_odd, hwell⟩, hdp, hd_odd, hsq, hsm, hgeom, hros⟩
  rw [heq]
  have hG0_le : G 0 ≤ G m₀ := mono_of_step_mono hmono (Nat.zero_le m₀) hm₀_le
  have hGm0_le : G m₀ ≤ G M := mono_of_step_mono hmono hm₀_le le_rfl
  have hbnd := (iwaniecParityCoupledDivisorSum_eq_and_bounds (k := p + 2) (by omega)
    hG0_le hGm0_le D_pre (D₀ / D_pre)).2.2
  have hiff := isOddRough_iff_isRough_of_odd (z := G m₀) hp2_odd
  by_cases hr : IsRough (G m₀) (p + 2)
  · rw [ite_true' hr]; rw [ite_true' (hiff.mpr hr)] at hbnd; exact hbnd
  · rw [ite_false' hr]; rw [ite_false' (fun h => hr (hiff.mp h))] at hbnd; exact hbnd

private lemma iwaniecCollarProductWeight_eval_mul_prime
    {G : ℕ → ℕ} {M P_lo P_hi D_pre D_j p₁ c : ℕ} (hPlo3 : 3 ≤ P_lo)
    (hp₁ : Nat.Prime p₁) (hPlo : P_lo ≤ p₁) (hPhi : p₁ < P_hi)
    (hp₁_odd : p₁ % 2 = 1) (hp₁_sq : p₁ ^ 2 ≤ D_j / D_pre)
    (hc1 : 1 ≤ c) (hc_odd : c % 2 = 1) (hc_sq : Squarefree c) :
    iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j (p₁ * c) =
      if (∀ q : ℕ, Nat.Prime q → q ∣ c → q < P_lo) ∧
          InGeomEndpointRosser true G M ((D_j / D_pre) / p₁) (roughPart (G 0) c) ∧
          InRosserSieve (!decide (bigOmega (roughPart (G 0) c) % 2 = 1)) D_pre
            (smoothPart (G 0) c) then
        (liouvilleSign c : ℝ)
      else 0 := by
  by_cases hsm : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < P_lo
  · have hmp_lt : maxPrimeFac c < p₁ := by
      have hle : maxPrimeFac c ≤ P_lo - 1 :=
        (maxPrimeFac_le_iff hc1).mpr fun q hq hqd => by have := hsm q hq hqd; omega
      omega
    have hmul_comm : p₁ * c = c * p₁ := mul_comm p₁ c
    rcases maxPrimeFac_mul_prime_of_lt hc1 hp₁ hmp_lt with ⟨hmax_eq, hdiv_eq⟩
    rw [← hmul_comm] at hmax_eq hdiv_eq
    have hdiv_eq' : (p₁ * c) / p₁ = c := by rwa [hmax_eq] at hdiv_eq
    have hcop : Nat.Coprime p₁ c :=
      hp₁.coprime_iff_not_dvd.mpr fun hd =>
        Nat.lt_irrefl p₁ (lt_of_lt_of_le (hsm p₁ hp₁ hd) hPlo)
    have hsq_mul : Squarefree (p₁ * c) := (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hc_sq⟩
    have hodd_mul : (p₁ * c) % 2 = 1 := by rw [Nat.mul_mod, hp₁_odd, hc_odd]
    have hd2 : 2 ≤ p₁ * c := by nlinarith [hp₁.two_le]
    unfold iwaniecCollarProductWeight
    dsimp only
    rw [hmax_eq, hdiv_eq']
    by_cases hcond : InGeomEndpointRosser true G M ((D_j / D_pre) / p₁) (roughPart (G 0) c) ∧
        InRosserSieve (!decide (bigOmega (roughPart (G 0) c) % 2 = 1)) D_pre (smoothPart (G 0) c)
    · rw [ite_true' ⟨hd2, hodd_mul, hsq_mul, hPlo, hPhi, hp₁_sq, hsm, hcond.1, hcond.2⟩,
        ite_true' ⟨hsm, hcond.1, hcond.2⟩]
    · rw [ite_false' (fun h => hcond ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩),
        ite_false' (fun h => hcond h.2)]
  · rw [ite_false' (fun h => hsm h.1)]
    unfold iwaniecCollarProductWeight
    dsimp only
    refine ite_false' ?_
    rintro ⟨_, _, _, _, _, _, hsm', _, _⟩
    have hd1 : 1 ≤ p₁ * c := Nat.mul_pos hp₁.pos hc1
    have hd2 : 2 ≤ p₁ * c := by nlinarith [hp₁.two_le]
    have hp_le_max : p₁ ≤ maxPrimeFac (p₁ * c) :=
      le_maxPrimeFac_of_prime_dvd hd1 hp₁ (dvd_mul_right p₁ c)
    rcases eq_or_lt_of_le hp_le_max with heq_m | hlt_m
    · rw [← heq_m, Nat.mul_div_cancel_left c hp₁.pos] at hsm'
      exact hsm hsm'
    · rcases maxPrimeFac_prime_and_dvd hd2 with ⟨hm_pr, hm_dvd⟩
      have hmul_eq : maxPrimeFac (p₁ * c) * ((p₁ * c) / maxPrimeFac (p₁ * c)) = p₁ * c :=
        Nat.mul_div_cancel' hm_dvd
      have hp_dvd_mul : p₁ ∣ maxPrimeFac (p₁ * c) * ((p₁ * c) / maxPrimeFac (p₁ * c)) := by
        rw [hmul_eq]; exact dvd_mul_right p₁ c
      rcases hp₁.dvd_mul.mp hp_dvd_mul with hpm | hpc'
      · have := (Nat.Prime.dvd_iff_eq hm_pr hp₁.ne_one).mp hpm; omega
      · exact Nat.not_lt.mpr hPlo (hsm' p₁ hp₁ hpc')

private lemma sum_pascadiQuotientSupport_iwaniecCollarProductWeight_eq
    {G : ℕ → ℕ} {M P_lo P_hi D_pre D_j p₁ k : ℕ}
    (hmono : ∀ m < M, G m ≤ G (m + 1))
    (hG0_le_Plo : G 0 ≤ P_lo)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hPlo3 : 3 ≤ P_lo)
    (hp₁_mem : p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime)
    (hp₁_sq : p₁ ^ 2 ≤ D_j / D_pre) (hk1 : 1 ≤ k) (hp₁_dvd : p₁ ∣ k) :
    (∑ c ∈ pascadiQuotientSupport D_j p₁,
      if p₁ * c ∣ k then iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j (p₁ * c) else 0) =
    iwaniecParityCoupledDivisorSum true G M P_lo D_pre ((D_j / D_pre) / p₁) (k / p₁) := by
  rcases Finset.mem_filter.mp hp₁_mem with ⟨hp₁_ico, hp₁_pr⟩
  rcases Finset.mem_Ico.mp hp₁_ico with ⟨hPlo, hPhi⟩
  have hp₁_odd : p₁ % 2 = 1 := by
    rcases hp₁_pr.eq_two_or_odd with rfl | ho <;> omega
  let m := k / p₁
  have hk_eq : p₁ * m = k := Nat.mul_div_cancel' hp₁_dvd
  have hm1 : 1 ≤ m := by
    have : 0 < p₁ * m := by rw [hk_eq]; omega
    exact Nat.pos_of_mul_pos_left this
  have hlhs_rw :
      (∑ c ∈ pascadiQuotientSupport D_j p₁,
        if p₁ * c ∣ k then iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j (p₁ * c) else 0) =
      ∑ c ∈ pascadiQuotientSupport D_j p₁,
        if c ∣ m ∧ (∀ q : ℕ, Nat.Prime q → q ∣ c → q < P_lo) ∧
            InGeomEndpointRosser true G M ((D_j / D_pre) / p₁) (roughPart (G 0) c) ∧
            InRosserSieve (!decide (bigOmega (roughPart (G 0) c) % 2 = 1)) D_pre
              (smoothPart (G 0) c) then
          (liouvilleSign c : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun c hc => ?_
    unfold pascadiQuotientSupport at hc
    rcases Finset.mem_filter.mp hc with ⟨hc_icc, hc_odd, hc_sq, _, _⟩
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_icc).1
    rw [iwaniecCollarProductWeight_eval_mul_prime hPlo3 hp₁_pr hPlo hPhi hp₁_odd hp₁_sq
      hc1 hc_odd hc_sq]
    have hdvd_iff : p₁ * c ∣ k ↔ c ∣ m := by
      rw [← hk_eq]; exact mul_dvd_mul_iff_left hp₁_pr.ne_zero
    simp only [hdvd_iff, ← ite_and]
  rw [hlhs_rw]
  unfold iwaniecParityCoupledDivisorSum
  simp only [↓reduceIte]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext c
  unfold pascadiQuotientSupport smoothOddSqfreeDivisors
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hc_odd, hc_sq, _, _⟩, hcm, hsm, hgeom, hros⟩
    exact ⟨⟨⟨hcm, by omega⟩, hc_odd, hc_sq, hsm⟩, hgeom, hros⟩
  · rintro ⟨⟨⟨hcm, _⟩, hc_odd, hc_sq, hsm⟩, hgeom, hros⟩
    have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hcm hm1
    have hsm_p₁ : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁ :=
      fun q hq hqd => lt_of_lt_of_le (hsm q hq hqd) hPlo
    have hwell_mul : InPascadiDWellNat D_j (p₁ * c) :=
      inPascadiDWellNat_of_iwaniecCollar_mul_prime
        hmono hG0_le_Plo hD_pre hG0_sq hp₁_pr hPlo hp₁_sq hc1 hsm hgeom hros
    have hp₁_sq_Dj : p₁ ^ 2 ≤ D_j := by
      calc p₁ ^ 2 ≤ D_j / D_pre := hp₁_sq
        _ ≤ D_j := Nat.div_le_self D_j D_pre
    have hdiv_pos : 1 ≤ D_j / p₁ := by
      rw [Nat.le_div_iff_mul_le hp₁_pr.pos]; nlinarith [hp₁_pr.two_le]
    have hwc : InPascadiDWellNat (D_j / p₁) c :=
      ((inPascadiDWellNat_mul_prime_iff hp₁_pr hc1 hsm_p₁).mp hwell_mul).2
    exact ⟨⟨⟨hwc.1, hwc.le hdiv_pos⟩, hc_odd, hc_sq, hsm_p₁, hwell_mul⟩, hcm, hsm, hgeom, hros⟩

theorem sum_pascadiQuotientSupport_iwaniecCollarProductWeight_nonneg
    {G : ℕ → ℕ} {M P_lo P_hi D_pre D_j D N p₁ p : ℕ}
    (hmono : ∀ m < M, G m ≤ G (m + 1))
    (hG0_le_Plo : G 0 ≤ P_lo) (hPlo_le_GM : P_lo ≤ G M)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hPlo3 : 3 ≤ P_lo)
    (hp₁_mem : p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime)
    (hp₁_sq : p₁ ^ 2 ≤ D_j / D_pre)
    (_hp : p ∈ (Finset.Ioc D N).filter Nat.Prime) :
    (0 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport D_j p₁,
      if p₁ * c ∣ (p + 2) then iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j (p₁ * c) else 0 := by
  by_cases hdvd : p₁ ∣ (p + 2)
  · rw [sum_pascadiQuotientSupport_iwaniecCollarProductWeight_eq
      hmono hG0_le_Plo hD_pre hG0_sq hPlo3 hp₁_mem hp₁_sq (by omega : 1 ≤ p + 2) hdvd]
    have hm1 : 1 ≤ (p + 2) / p₁ := by
      have hp₁_pr : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁_mem).2
      have hk_eq : p₁ * ((p + 2) / p₁) = p + 2 := Nat.mul_div_cancel' hdvd
      have : 0 < p₁ * ((p + 2) / p₁) := by rw [hk_eq]; omega
      exact Nat.pos_of_mul_pos_left this
    exact (iwaniecParityCoupledDivisorSum_eq_and_bounds hm1 hG0_le_Plo hPlo_le_GM
      D_pre ((D_j / D_pre) / p₁)).2.1
  · have hzero :
        (∑ c ∈ pascadiQuotientSupport D_j p₁,
          if p₁ * c ∣ (p + 2) then
            iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j (p₁ * c)
          else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => ite_false' fun hmul =>
        hdvd (dvd_trans (dvd_mul_right p₁ c) hmul)
    rw [hzero]

theorem sum_pascadiQuotientSupport_iwaniecCollarProductWeight_ge_one
    {G : ℕ → ℕ} {M P_lo P_hi D_pre D_j D N p₁ p : ℕ}
    (hmono : ∀ m < M, G m ≤ G (m + 1))
    (hG0_le_Plo : G 0 ≤ P_lo) (hPlo_le_GM : P_lo ≤ G M)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hPlo3 : 3 ≤ P_lo)
    (hp₁_mem : p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime)
    (hp₁_sq : p₁ ^ 2 ≤ D_j / D_pre)
    (hp : p ∈ siftedTwinPrimeCollarSlice p₁ D N) :
    (1 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport D_j p₁,
      if p₁ * c ∣ (p + 2) then iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j (p₁ * c) else 0 := by
  unfold siftedTwinPrimeCollarSlice at hp
  rcases Finset.mem_filter.mp hp with ⟨_, _, hmin_eq⟩
  have hdvd : p₁ ∣ (p + 2) := hmin_eq ▸ Nat.minFac_dvd (p + 2)
  rw [sum_pascadiQuotientSupport_iwaniecCollarProductWeight_eq
    hmono hG0_le_Plo hD_pre hG0_sq hPlo3 hp₁_mem hp₁_sq (by omega : 1 ≤ p + 2) hdvd]
  have hPlo : P_lo ≤ p₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₁_mem).1).1
  have hk_eq : p₁ * ((p + 2) / p₁) = p + 2 := Nat.mul_div_cancel' hdvd
  have hm1 : 1 ≤ (p + 2) / p₁ := by
    have : 0 < p₁ * ((p + 2) / p₁) := by rw [hk_eq]; omega
    exact Nat.pos_of_mul_pos_left this
  have hrough_m : IsOddRough P_lo ((p + 2) / p₁) := by
    intro q hq _ hqm
    have hqp2 : q ∣ (p + 2) := by
      rw [← hk_eq]; exact dvd_mul_of_dvd_right hqm p₁
    have hmin_le : (p + 2).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqp2
    omega
  rw [((iwaniecParityCoupledDivisorSum_eq_and_bounds hm1 hG0_le_Plo hPlo_le_GM
    D_pre ((D_j / D_pre) / p₁)).1 hrough_m).1]

/-- **Unconditional Combinatorial Sieve Minorant on `siftedTwinCandidates z D N` Using
Iwaniec–Lichtman & Pascadi Well-Factorable Geometric-Slab Weights**:
Replaces plain recursive Rosser weights (`rosserBaseLowerWeight`, `rosserCollarProductWeight`)
with `iwaniecBaseLowerWeight` and `iwaniecCollarProductWeight` on Pascadi's exact geometric
partition `P j = G (m₀ + j)`. -/
theorem siftedTwinCandidates_ge_of_pascadiGeom_iwaniecWeights
    {m₀ K_geom z D N D_pre D₀ : ℕ} (G : ℕ → ℕ)
    (hG_mono : ∀ m < m₀ + K_geom, G m ≤ G (m + 1))
    (hD2 : 2 ≤ D) (hD₀ : 1 ≤ D₀)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hD_geom : 1 ≤ D₀ / D_pre) (hP0_sq : (G m₀) ^ 2 ≤ D₀ / D_pre)
    (hP0_3 : 3 ≤ G m₀) (hz_le_PK : z ≤ G (m₀ + K_geom))
    (D_col : ℕ → ℕ)
    (hcol_sq : ∀ j ∈ Finset.range K_geom,
      ∀ p₁ ∈ (Finset.Ico (G (m₀ + j)) (G (m₀ + (j + 1)))).filter Nat.Prime,
        p₁ ^ 2 ≤ D_col j / D_pre) :
    let M_top := m₀ + K_geom
    let P := fun j => G (m₀ + j)
    let lamMinus := iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀
    let lamProd := fun j => iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
    ((∑ d ∈ pascadiBaseSupport D₀, lamMinus d * pascadiTotientMainTerm D N d) -
      ∑ j ∈ Finset.range K_geom,
        ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) * pascadiTotientMainTerm D N (p₁ * c)) -
    (|pascadiBaseSignedDiscrepancy D₀ D N lamMinus| +
      ∑ j ∈ Finset.range K_geom,
        |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j)|) ≤
      ((siftedTwinCandidates z D N).card : ℝ) := by
  intro M_top P lamMinus lamProd
  have hP0_eq : P 0 = G m₀ := rfl
  have hP_mono : ∀ j < K_geom, P j ≤ P (j + 1) :=
    fun j hj => hG_mono (m₀ + j) (by omega)
  have hP_ge3 : ∀ j ≤ K_geom, 3 ≤ P j := by
    intro j hj
    have h1 : G m₀ ≤ G (m₀ + j) := mono_of_step_mono hG_mono (by omega) (by omega)
    exact hP0_3.trans h1
  let P_win := (Finset.Ioc D N).filter Nat.Prime
  have hcand_mono :
      ((siftedTwinCandidates (P K_geom) D N).card : ℝ) ≤
        ((siftedTwinCandidates z D N).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    unfold siftedTwinCandidates at hp ⊢
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hrough⟩
    exact Finset.mem_filter.mpr ⟨hp_ioc, hp_pr, fun q hq hqd =>
      hz_le_PK.trans (hrough q hq hqd)⟩
  have hbuch :
      ((siftedTwinCandidates (P K_geom) D N).card : ℝ) +
        ∑ j ∈ Finset.range K_geom,
          ((siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card : ℝ) =
      ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
    exact_mod_cast siftedTwinCandidates_card_eq_base_sub_intervals
      P (by rw [hP0_eq]; omega) rfl hP_mono D N
  have hbase_filt : ∀ d : ℕ,
      P_win.filter (fun p => d ∣ (p + 2)) =
        (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2)) := by
    intro d; ext p; simp only [P_win, Finset.mem_filter]; tauto
  have hbase_le :
      (∑ d ∈ pascadiBaseSupport D₀,
        lamMinus d *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ)) ≤
      ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
    have h1 : (∑ d ∈ pascadiBaseSupport D₀,
        lamMinus d * (((P_win.filter (fun p => d ∣ (p + 2))).card : ℝ))) =
        ∑ p ∈ P_win, ∑ d ∈ pascadiBaseSupport D₀, if d ∣ (p + 2) then lamMinus d else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter]; simp [mul_comm]
    have h2 : (∑ p ∈ P_win, if IsRough (P 0) (p + 2) then (1 : ℝ) else 0) =
        ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hset : P_win.filter (fun p => IsRough (P 0) (p + 2)) =
          siftedTwinCandidates (P 0) D N := by
        ext p; simp only [P_win, siftedTwinCandidates, Finset.mem_filter]; tauto
      rw [hset]; simp
    simp_rw [← hbase_filt]
    rw [h1, ← h2]
    refine Finset.sum_le_sum fun p hp => ?_
    dsimp [lamMinus]
    rw [hP0_eq]
    exact sum_pascadiBaseSupport_iwaniecBaseLowerWeight_le_isRough
      hG_mono (by dsimp [M_top]; omega) hD2 hD₀ hD_pre hG0_sq hD_geom hP0_sq hp
  have hbase_split :
      (∑ d ∈ pascadiBaseSupport D₀,
        lamMinus d *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ)) =
      (∑ d ∈ pascadiBaseSupport D₀, lamMinus d * pascadiTotientMainTerm D N d) +
        pascadiBaseSignedDiscrepancy D₀ D N lamMinus := by
    unfold pascadiBaseSignedDiscrepancy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_; ring
  have hint_le : ∀ j ∈ Finset.range K_geom,
      ((siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card : ℝ) ≤
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) * pascadiTotientMainTerm D N (p₁ * c)) +
        |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j)| := by
    intro j hj
    have hj_lt : j < K_geom := Finset.mem_range.mp hj
    have hPj3 : 3 ≤ P j := hP_ge3 j hj_lt.le
    have hG0_Pj : G 0 ≤ P j := mono_of_step_mono hG_mono (Nat.zero_le _) (by omega)
    have hPj_GM : P j ≤ G M_top := mono_of_step_mono hG_mono (by dsimp [M_top]; omega) le_rfl
    have hslice_eq :
        ((siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card : ℝ) =
          ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
            ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) := by
      exact_mod_cast siftedTwinPrimeIntervalSlice_card (P j) (P (j + 1)) D N
    have hcol_le : ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) ≤
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) := by
      intro p₁ hp₁
      have hsub : siftedTwinPrimeCollarSlice p₁ D N ⊆ P_win := by
        intro p hp
        unfold siftedTwinPrimeCollarSlice at hp
        rcases Finset.mem_filter.mp hp with ⟨hioc, hpr, _⟩
        exact Finset.mem_filter.mpr ⟨hioc, hpr⟩
      have hswap :
          (∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ)) =
          ∑ p ∈ P_win, ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0 := by
        simp_rw [← hbase_filt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter]; simp [mul_comm]
      rw [hswap]
      calc ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ)
          = ∑ _p ∈ siftedTwinPrimeCollarSlice p₁ D N, (1 : ℝ) := by simp
        _ ≤ ∑ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0 :=
            Finset.sum_le_sum fun p hp =>
              sum_pascadiQuotientSupport_iwaniecCollarProductWeight_ge_one
                hG_mono hG0_Pj hPj_GM hD_pre hG0_sq hPj3 hp₁ (hcol_sq j hj p₁ hp₁) hp
        _ ≤ ∑ p ∈ P_win,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              sum_pascadiQuotientSupport_iwaniecCollarProductWeight_nonneg
                hG_mono hG0_Pj hPj_GM hD_pre hG0_sq hPj3 hp₁ (hcol_sq j hj p₁ hp₁) hp
    have hsum_col := Finset.sum_le_sum hcol_le
    rw [← hslice_eq] at hsum_col
    have hsplit :
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ)) =
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) * pascadiTotientMainTerm D N (p₁ * c)) +
        pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j) := by
      unfold pascadiProductSignedIntervalDiscrepancy
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_; ring
    have habs := le_abs_self (pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j))
    linarith only [hsum_col, hsplit, habs]
  have hsum_int := Finset.sum_le_sum hint_le
  rw [Finset.sum_add_distrib] at hsum_int
  have habs_base := neg_abs_le (pascadiBaseSignedDiscrepancy D₀ D N lamMinus)
  linarith only [hcand_mono, hbuch, hbase_le, hbase_split, hsum_int, habs_base]

/-- Eventual level validity for `iwaniecGeomSlabEndpoint`, `iwaniecPreSieveLevel`,
`pascadiBaseLevel`, and `pascadiGeomCollarLevel` on Pascadi's geometric mesh. -/
theorem eventually_iwaniecGeomSlab_and_preSieve_levels_valid
    {ε_P : ℝ} {m₀ K_geom : ℕ}
    (hK : 1 ≤ K_geom) (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hm₀_lo : (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀)
    (hm₀_hi : pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9))
    (hK_lo : (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom))
    (hK_hi : pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let G := iwaniecGeomSlabEndpoint ε_P N
      let D_pre := iwaniecPreSieveLevel ε_P N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiGeomCollarLevel ε_P m₀ N
      3 < G 0 ∧
      (∀ m < m₀ + K_geom, G m ≤ G (m + 1)) ∧
      1 ≤ D_pre ∧
      (G 0) ^ 2 ≤ D_pre ∧
      3 ≤ G m₀ ∧
      z ≤ G (m₀ + K_geom) ∧
      1 ≤ D₀ ∧
      1 ≤ D₀ / D_pre ∧
      (G m₀) ^ 2 ≤ D₀ / D_pre ∧
      ∀ j ∈ Finset.range K_geom,
        1 ≤ D_col j ∧
        ∀ p₁ ∈ (Finset.Ico (G (m₀ + j)) (G (m₀ + (j + 1)))).filter Nat.Prime,
          p₁ ^ 2 ≤ D_col j / D_pre := by
  have hr_e2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε_P ^ 2)) atTop atTop :=
    (tendsto_rpow_atTop (pow_pos hεP_pos 2)).comp tendsto_natCast_atTop_atTop
  have hr_gap_pre : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε_P / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hr_gap_2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16,
    eventually_pascadiGeomCollarPartition_and_levels_valid
      hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi,
    hr_e2.eventually_ge_atTop 4,
    hr_gap_pre.eventually_ge_atTop 8,
    hr_gap_2.eventually_ge_atTop 32]
    with N hN16 ⟨hP0_3, hz_le_PK, _, hD0_1, _, hcol_lvl⟩ hNe2_4 hNpre_8 hNgap_32
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  set G := iwaniecGeomSlabEndpoint ε_P N
  set D_pre := iwaniecPreSieveLevel ε_P N
  set D₀ := pascadiBaseLevel ε_P N
  set D_col := pascadiGeomCollarLevel ε_P m₀ N
  have hε9_hi : ε_P ^ 9 ≤ (1 / 5000 : ℝ) := by
    calc ε_P ^ 9 ≤ (1 / 5000 : ℝ) ^ 9 := pow_le_pow_left₀ hεP_pos.le hεP_hi 9
      _ ≤ 1 / 5000 := by norm_num
  have hTK_271 : pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (271 / 1000 : ℝ) := by
    linarith only [hK_hi, hε9_hi]
  have hexp_mono : ∀ {a b : ℕ}, a ≤ b → pascadiTheorem54Exp ε_P a ≤ pascadiTheorem54Exp ε_P b := by
    intro a b hab
    unfold pascadiTheorem54Exp
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [pow_pos hεP_pos 9]) hab) (sq_nonneg _)
  have hG0_gt3 : 3 < G 0 := by
    dsimp [G, iwaniecGeomSlabEndpoint]
    have ht0 : pascadiTheorem54Exp ε_P 0 = ε_P ^ 2 := by unfold pascadiTheorem54Exp; simp
    rw [ht0]
    have : 4 ≤ ⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ := Nat.le_floor hNe2_4
    omega
  have hG_mono : ∀ m < m₀ + K_geom, G m ≤ G (m + 1) := by
    intro m _
    dsimp [G, iwaniecGeomSlabEndpoint]
    exact Nat.add_le_add_right
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r (hexp_mono (Nat.le_succ m)))) 1
  have hDpre_1 : 1 ≤ D_pre := by
    dsimp [D_pre, iwaniecPreSieveLevel]
    exact Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by positivity))
  have hDpre_hi : (D_pre : ℝ) ≤ (N : ℝ) ^ (ε_P / 2) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hG0_sq_pre : (G 0) ^ 2 ≤ D_pre := by
    dsimp [G, D_pre, iwaniecGeomSlabEndpoint, iwaniecPreSieveLevel]
    have ht0 : pascadiTheorem54Exp ε_P 0 = ε_P ^ 2 := by unfold pascadiTheorem54Exp; simp
    rw [ht0]
    have h1 : (((⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ + 1 : ℕ) : ℝ)) ≤ 2 * (N : ℝ) ^ (ε_P ^ 2) := by
      have hf : (⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ : ℝ) ≤ (N : ℝ) ^ (ε_P ^ 2) := Nat.floor_le (by positivity)
      have ho : (1 : ℝ) ≤ (N : ℝ) ^ (ε_P ^ 2) := Real.one_le_rpow hN1_r (sq_nonneg _)
      push_cast; linarith only [hf, ho]
    have hsq : ((((⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ + 1) ^ 2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (ε_P / 2) := by
      rw [Nat.cast_pow]
      have hs1 : (((⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ (2 * ε_P ^ 2) := by
        calc (((⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ + 1 : ℕ) : ℝ)) ^ 2
            ≤ (2 * (N : ℝ) ^ (ε_P ^ 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = 4 * ((N : ℝ) ^ (ε_P ^ 2)) ^ (2 : ℕ) := by ring
          _ = 4 * (N : ℝ) ^ (2 * ε_P ^ 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 2; ring
      have hexp_le : 2 * ε_P ^ 2 ≤ ε_P / 4 := by nlinarith only [hεP_pos, hεP_hi]
      have hs2 : 4 * (N : ℝ) ^ (2 * ε_P ^ 2) ≤ (N : ℝ) ^ (ε_P / 2) := by
        calc 4 * (N : ℝ) ^ (2 * ε_P ^ 2)
            ≤ (N : ℝ) ^ (ε_P / 4) * (N : ℝ) ^ (ε_P / 4) :=
              mul_le_mul (by linarith only [hNpre_8])
                (Real.rpow_le_rpow_of_exponent_le hN1_r hexp_le)
                (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (ε_P / 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      exact hs1.trans hs2
    exact Nat.le_floor hsq
  have hGm0_3 : 3 ≤ G m₀ := by
    have : pascadiGeomCollarPartition ε_P m₀ N 0 = G m₀ := by
      rw [pascadiGeomCollarPartition_eq_iwaniecGeomSlabEndpoint, Nat.add_zero]
    rwa [← this]
  have h47 : pascadiWellExp (1 / 7) = 4 / 7 := by
    unfold pascadiWellExp; rw [min_eq_left (by norm_num)]; norm_num
  have hGm0_sq_D0 : (G m₀) ^ 2 ≤ D₀ / D_pre := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D_pre)]
    have hT0_le : pascadiTheorem54Exp ε_P m₀ ≤ (271 / 1000 : ℝ) :=
      (hexp_mono (Nat.le_add_right m₀ K_geom)).trans hTK_271
    have hGm0_r : (G m₀ : ℝ) ≤ 2 * (N : ℝ) ^ (271 / 1000 : ℝ) := by
      dsimp [G, iwaniecGeomSlabEndpoint]
      have hf : (⌊(N : ℝ) ^ (pascadiTheorem54Exp ε_P m₀)⌋₊ : ℝ) ≤ (N : ℝ) ^ (271 / 1000 : ℝ) :=
        (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN1_r hT0_le)
      have ho : (1 : ℝ) ≤ (N : ℝ) ^ (271 / 1000 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
      push_cast; linarith only [hf, ho]
    have hprod_r : (((G m₀) ^ 2 * D_pre : ℕ) : ℝ) + 1 ≤ (N : ℝ) ^ ((4 / 7 : ℝ) - ε_P) := by
      push_cast
      have hsq : (G m₀ : ℝ) ^ 2 * (D_pre : ℝ) ≤
          4 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
        calc (G m₀ : ℝ) ^ 2 * (D_pre : ℝ)
            ≤ (2 * (N : ℝ) ^ (271 / 1000 : ℝ)) ^ 2 * (N : ℝ) ^ (ε_P / 2) :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hGm0_r 2) hDpre_hi
                (Nat.cast_nonneg _) (by positivity)
          _ = 4 * (((N : ℝ) ^ (271 / 1000 : ℝ)) ^ (2 : ℕ) * (N : ℝ) ^ (ε_P / 2)) := by ring
          _ = 4 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
              congr 2; ring
      have ho : (1 : ℝ) ≤ (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) :=
        Real.one_le_rpow hN1_r (by positivity)
      have hsum5 : (G m₀ : ℝ) ^ 2 * (D_pre : ℝ) + 1 ≤
          8 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by linarith only [hsq, ho]
      have hgap : 8 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) ≤
          (N : ℝ) ^ ((562 / 1000 : ℝ) + ε_P / 2) := by
        have hsp : (N : ℝ) ^ ((562 / 1000 : ℝ) + ε_P / 2) =
            (N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        rw [hsp]
        exact mul_le_mul_of_nonneg_right (by linarith only [hNgap_32]) (Real.rpow_nonneg hN_pos.le _)
      have hexp_le : (562 / 1000 : ℝ) + ε_P / 2 ≤ (4 / 7 : ℝ) - ε_P := by
        linarith only [hεP_hi]
      exact (hsum5.trans hgap).trans (Real.rpow_le_rpow_of_exponent_le hN1_r hexp_le)
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((4 / 7 : ℝ) - ε_P))
    have hD0_eq : D₀ = ⌊(N : ℝ) ^ ((4 / 7 : ℝ) - ε_P)⌋₊ := by
      dsimp [D₀]; unfold pascadiBaseLevel; rw [h47]
    rw [hD0_eq]
    have hlt_r : (((G m₀) ^ 2 * D_pre : ℕ) : ℝ) < (⌊(N : ℝ) ^ ((4 / 7 : ℝ) - ε_P)⌋₊ : ℝ) + 1 := by
      linarith only [hprod_r, hfl]
    have hle_fl : (G m₀) ^ 2 * D_pre < ⌊(N : ℝ) ^ ((4 / 7 : ℝ) - ε_P)⌋₊ + 1 := by
      exact_mod_cast hlt_r
    omega
  have hD0_div_1 : 1 ≤ D₀ / D_pre := by
    have : 9 ≤ (G m₀) ^ 2 := by nlinarith only [hGm0_3]
    omega
  refine ⟨hG0_gt3, hG_mono, hDpre_1, hG0_sq_pre, hGm0_3, hz_le_PK, hD0_1, hD0_div_1,
    hGm0_sq_D0, fun j hj => ?_⟩
  refine ⟨(hcol_lvl j hj).1, fun p₁ hp₁ => ?_⟩
  rw [Nat.le_div_iff_mul_le (by omega : 0 < D_pre)]
  have hj_lt : j < K_geom := Finset.mem_range.mp hj
  have hTj_lo : (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + j) :=
    hm₀_lo.trans (hexp_mono (Nat.le_add_right m₀ j))
  have hTj1_hi : pascadiTheorem54Exp ε_P (m₀ + (j + 1)) ≤ (271 / 1000 : ℝ) :=
    (hexp_mono (by omega : m₀ + (j + 1) ≤ m₀ + K_geom)).trans hTK_271
  have hTj_hi : pascadiTheorem54Exp ε_P (m₀ + j) ≤ (271 / 1000 : ℝ) :=
    (hexp_mono (by omega)).trans hTj1_hi
  have hwell_lo : (4 / 7 : ℝ) ≤ pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) := by
    unfold pascadiWellExp; rw [le_min_iff]
    exact ⟨by linarith only [hTj_lo], by linarith only [hTj_hi]⟩
  have hp₁_hi : (p₁ : ℝ) ≤ (N : ℝ) ^ (271 / 1000 : ℝ) := by
    have hmem := (Finset.mem_filter.mp hp₁).1
    have hlt_fl : p₁ ≤ ⌊(N : ℝ) ^ (pascadiTheorem54Exp ε_P (m₀ + (j + 1)))⌋₊ := by
      dsimp [G, iwaniecGeomSlabEndpoint] at hmem
      have h2 := (Finset.mem_Ico.mp hmem).2; omega
    exact ((Nat.cast_le.mpr hlt_fl).trans (Nat.floor_le (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le hN1_r hTj1_hi)
  have hprod_r : ((p₁ ^ 2 * D_pre : ℕ) : ℝ) + 1 ≤
      (N : ℝ) ^ (pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) - ε_P) := by
    push_cast
    have hsq : (p₁ : ℝ) ^ 2 * (D_pre : ℝ) ≤ (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
      calc (p₁ : ℝ) ^ 2 * (D_pre : ℝ)
          ≤ ((N : ℝ) ^ (271 / 1000 : ℝ)) ^ (2 : ℕ) * (N : ℝ) ^ (ε_P / 2) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hp₁_hi 2) hDpre_hi
              (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
            congr 1; ring
    have ho : (1 : ℝ) ≤ (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) :=
      Real.one_le_rpow hN1_r (by positivity)
    have hgap : 2 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) ≤
        (N : ℝ) ^ ((562 / 1000 : ℝ) + ε_P / 2) := by
      have hsp : (N : ℝ) ^ ((562 / 1000 : ℝ) + ε_P / 2) =
          (N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [hsp]
      exact mul_le_mul_of_nonneg_right (by linarith only [hNgap_32]) (Real.rpow_nonneg hN_pos.le _)
    have hexp_le : (562 / 1000 : ℝ) + ε_P / 2 ≤
        pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) - ε_P := by
      linarith only [hwell_lo, hεP_hi]
    exact ((by linarith only [hsq, ho] : (p₁ : ℝ) ^ 2 * (D_pre : ℝ) + 1 ≤
      2 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2)).trans hgap).trans
      (Real.rpow_le_rpow_of_exponent_le hN1_r hexp_le)
  have hfl := Nat.lt_floor_add_one
    ((N : ℝ) ^ (pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) - ε_P))
  have hlt_r : ((p₁ ^ 2 * D_pre : ℕ) : ℝ) < (D_col j : ℝ) + 1 := by
    dsimp [D_col, pascadiGeomCollarLevel]
    linarith only [hprod_r, hfl]
  have hle_fl : p₁ ^ 2 * D_pre < D_col j + 1 := by exact_mod_cast hlt_r
  omega

/-- **`r = 0` (`< G 0`-Smooth Pre-Sieve, `d ≤ D_pre = ⌊N^{ε_P / 2}⌋₊`) vs. `r ≥ 1` (Geometric-Slab
`roughPart (G 0) d > 1`) Decomposition of `pascadiBaseSignedDiscrepancy`**:
Splits `pascadiBaseSignedDiscrepancy` under `iwaniecBaseLowerWeight` into:
1. The `< G 0`-smooth pre-sieve sum (`roughPart (G 0) d = 1`, supported strictly on `d ≤ D_pre`,
   which holds `d = 3` and lies deep inside classical `< 1/2` prime Bombieri–Vinogradov), and
2. The `r ≥ 1` geometric-slab sum (`1 < roughPart (G 0) d`, where every contributing modulus has
   at least one prime factor `≥ G 0 > N^{ε_P^2}` and vanishes identically at `d = 3`). -/
theorem pascadiBaseSignedDiscrepancy_iwaniec_eq_preSieve_add_roughGeom
    {G : ℕ → ℕ} {M P₀ D_pre D₀ D N : ℕ} (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre) :
    let lam := iwaniecBaseLowerWeight G M P₀ D_pre D₀
    let δ := fun d : ℕ =>
      (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) -
        pascadiTotientMainTerm D N d
    pascadiBaseSignedDiscrepancy D₀ D N lam =
      (∑ d ∈ (pascadiBaseSupport D₀).filter (fun d => roughPart (G 0) d = 1 ∧ d ≤ D_pre),
        lam d * δ d) +
      (∑ d ∈ (pascadiBaseSupport D₀).filter (fun d => 1 < roughPart (G 0) d),
        lam d * δ d) := by
  intro lam δ
  unfold pascadiBaseSignedDiscrepancy
  change (∑ d ∈ pascadiBaseSupport D₀, lam d * δ d) = _
  rw [← Finset.sum_filter_add_sum_filter_not (pascadiBaseSupport D₀)
    (fun d => roughPart (G 0) d = 1)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not
      ((pascadiBaseSupport D₀).filter (fun d => roughPart (G 0) d = 1)) (fun d => d ≤ D_pre)]
    have hzero :
        (∑ d ∈ ((pascadiBaseSupport D₀).filter (fun d => roughPart (G 0) d = 1)).filter
          (fun d => ¬ d ≤ D_pre), lam d * δ d) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rcases Finset.mem_filter.mp hd with ⟨hd1_mem, hnot_le⟩
      rcases Finset.mem_filter.mp hd1_mem with ⟨hd_base, hrg_eq1⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_base).1).1
      have hd_sm_eq : smoothPart (G 0) d = d := by
        have hmul := smoothPart_mul_roughPart (G 0) (by omega : d ≠ 0)
        rw [hrg_eq1, mul_one] at hmul; exact hmul
      have hlam0 : lam d = 0 := by
        dsimp [lam]; unfold iwaniecBaseLowerWeight; dsimp only
        refine ite_false' ?_
        rintro ⟨_, _, _, _, hros⟩
        rcases smoothPart_roughPart_props (G 0) hd1 with ⟨_, _, _, _, hsm_lt, _⟩
        have hw_sm : InPascadiDWellNat D_pre (smoothPart (G 0) d) :=
          inPascadiDWellNat_of_inRosserSieve hros hD_pre fun _ q hq hqd =>
            (Nat.pow_le_pow_left (hsm_lt q hq hqd).le 2).trans hG0_sq
        rw [hd_sm_eq] at hw_sm
        exact hnot_le (hw_sm.le hD_pre)
      rw [hlam0, zero_mul]
    rw [hzero, add_zero, Finset.filter_filter]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hdb, hne1⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdb).1).1
      have hrg1 : 1 ≤ roughPart (G 0) d := (smoothPart_roughPart_props (G 0) hd1).2.1
      exact ⟨hdb, by omega⟩
    · rintro ⟨hdb, hgt1⟩
      exact ⟨hdb, by omega⟩


/-! ### Part 4: Local Quotient Singular-Series Normalization (`oddSingularSeries (M * r) =
oddSingularSeries M * (r - 1) / (r - 2)`) & Full Nonnegative Shifted-Prime Mean-Square Variances -/

/-- **Exact Local Singular-Series Factorization on `bilinearR12PrimeFiber z D N M`
(Addressing Early Draft Feedback #23, Risk 3 & Suggestion 3)**:
Because every `r ∈ bilinearR12PrimeFiber z D N M` is a prime strictly greater than
`max (z - 1) (maxPrimeFac M)` (hence `r ≥ z ≥ 3` and `Nat.Coprime M r`), the local odd twin-prime
singular-series factor factors cleanly as
`oddSingularSeries (M * r) = oddSingularSeries M * ((r - 1) / (r - 2))`. -/
theorem oddSingularSeries_mul_prime_of_mem_bilinearR12PrimeFiber
    {z D N M r : ℕ} (hz3 : 3 ≤ z) (hM1 : 1 ≤ M)
    (hr : r ∈ bilinearR12PrimeFiber z D N M) :
    oddSingularSeries (M * r) =
      oddSingularSeries M * (((r - 1 : ℕ) : ℝ) / ((r - 2 : ℕ) : ℝ)) := by
  unfold bilinearR12PrimeFiber at hr
  rcases Finset.mem_filter.mp hr with ⟨hr_ioc, hr_pr, _, _⟩
  have hgt : max (z - 1) (maxPrimeFac M) < r := (Finset.mem_Ioc.mp hr_ioc).1
  have hzr : z ≤ r := by
    have : z - 1 < r := lt_of_le_of_lt (le_max_left _ _) hgt
    omega
  have hr3 : 3 ≤ r := hz3.trans hzr
  have hmpr_lt : maxPrimeFac M < r := lt_of_le_of_lt (le_max_right _ _) hgt
  have hnot_dvd : ¬ r ∣ M := fun hdvd =>
    Nat.not_lt.mpr (le_maxPrimeFac_of_prime_dvd hM1 hr_pr hdvd) hmpr_lt
  have hcop : Nat.Coprime M r := (hr_pr.coprime_iff_not_dvd.mpr hnot_dvd).symm
  unfold oddSingularSeries
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.filter_union]
  have hdisj : Disjoint
      (M.primeFactors.filter (fun p => 3 ≤ p))
      (r.primeFactors.filter (fun p => 3 ≤ p)) :=
    Finset.disjoint_filter_filter (Nat.Coprime.disjoint_primeFactors hcop)
  rw [Finset.prod_union hdisj, hr_pr.primeFactors, Finset.filter_singleton,
    ite_true' hr3, Finset.prod_singleton]

/-- Pure quotient-normalized local Hardy–Littlewood weight `2 * C₂ * 𝔖_odd(M) / log(n - 2)`
depending only on the fixed outer quotient `M` (dropping the `1 + 1 / (r - 2)` factor). -/
noncomputable def quotientLocalTwinWeight (C₂ : ℝ) (M n : ℕ) : ℝ :=
  if n ≤ 3 then 0 else 2 * C₂ * oddSingularSeries M / Real.log ((n - 2 : ℕ) : ℝ)

/-- Inner rough-prime discrepancy `B_quot(M)` centered by the pure `M`-dependent singular-series
factor `oddSingularSeries M`. -/
noncomputable def quotientNormalizedInnerPrimeDiscrepancy (C₂ : ℝ) (z D N M : ℕ) : ℝ :=
  ∑ r ∈ bilinearR12PrimeFiber z D N M,
    ((if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) - quotientLocalTwinWeight C₂ M (M * r))

/-- Outer Regime-II `R_1 + R_2` bilinear discrepancy centered by `quotientLocalTwinWeight`. -/
noncomputable def quotientNormalizedCenteredBilinearR12Discrepancy
    (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  -∑ M ∈ bilinearR12QuotientSupport z E₀ N,
    (oddHyperbolaRegimeII z E₀ M : ℝ) * quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M

/-- **Exact `O(N / (M * z * log D))` Fiber Shift Between `oddSingularSeries (M * r)` and Pure
Quotient `oddSingularSeries M` Normalization**:
Because `(r - 1) / (r - 2) - 1 = 1 / (r - 2) ≤ 1 / (z - 2)` for every `r ≥ z ≥ 3`, replacing
`localTwinWeight C₂ (M * r)` by `quotientLocalTwinWeight C₂ M (M * r)` shifts `B(M)` by at most
`((N + 2) / M) * (2 * C₂ * oddSingularSeries M / ((z - 2) * log D))`. -/
theorem abs_bilinearR12InnerPrimeDiscrepancy_sub_quotientNormalized_le
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {z D N M : ℕ}
    (hz3 : 3 ≤ z) (hD2 : 2 ≤ D) (hM1 : 1 ≤ M) :
    |bilinearR12InnerPrimeDiscrepancy C₂ z D N M -
        quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M| ≤
      (((N + 2) / M : ℕ) : ℝ) *
        (2 * C₂ * oddSingularSeries M / ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ))) := by
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hz2_pos : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hoss_nn : 0 ≤ oddSingularSeries M := by
    rw [oddSingularSeries_eq_sum_oddSqfreeDivisors hM1]
    exact Finset.sum_nonneg fun a _ => by have := oddPhiTwo_pos a; positivity
  unfold bilinearR12InnerPrimeDiscrepancy quotientNormalizedInnerPrimeDiscrepancy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ r ∈ bilinearR12PrimeFiber z D N M,
      |((if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) - localTwinWeight C₂ (M * r)) -
          ((if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) -
            quotientLocalTwinWeight C₂ M (M * r))| ≤
        2 * C₂ * oddSingularSeries M / ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ)) := by
    intro r hr
    have hoss_mul := oddSingularSeries_mul_prime_of_mem_bilinearR12PrimeFiber hz3 hM1 hr
    unfold bilinearR12PrimeFiber at hr
    rcases Finset.mem_filter.mp hr with ⟨hr_ioc, _, hD_lt, _⟩
    have hgt : max (z - 1) (maxPrimeFac M) < r := (Finset.mem_Ioc.mp hr_ioc).1
    have hzr : z ≤ r := by
      have : z - 1 < r := lt_of_le_of_lt (le_max_left _ _) hgt
      omega
    have hr3 : 3 ≤ r := hz3.trans hzr
    have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hz2_le_r2 : ((z - 2 : ℕ) : ℝ) ≤ ((r - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hlog_ge : Real.log (D : ℝ) ≤ Real.log ((M * r - 2 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    have hlogMr_pos : 0 < Real.log ((M * r - 2 : ℕ) : ℝ) := lt_of_lt_of_le hlogD_pos hlog_ge
    have hsub_eq :
        ((if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) - localTwinWeight C₂ (M * r)) -
          ((if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) -
            quotientLocalTwinWeight C₂ M (M * r)) =
        -(2 * C₂ * oddSingularSeries M /
          ((((r - 2 : ℕ) : ℝ)) * Real.log ((M * r - 2 : ℕ) : ℝ))) := by
      unfold localTwinWeight quotientLocalTwinWeight
      rw [ite_false' (by omega : ¬ M * r ≤ 3), ite_false' (by omega : ¬ M * r ≤ 3), hoss_mul]
      have hrm1 : ((r - 1 : ℕ) : ℝ) = ((r - 2 : ℕ) : ℝ) + 1 := by
        have : r - 1 = (r - 2) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hrm1]
      field_simp [hr2_pos.ne', hlogMr_pos.ne']
      ring
    rw [hsub_eq, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity) le_rfl (mul_pos hz2_pos hlogD_pos)
      (mul_le_mul hz2_le_r2 hlog_ge hlogD_pos.le hr2_pos.le)
  have hcard_le :
      ((bilinearR12PrimeFiber z D N M).card : ℝ) ≤ (((N + 2) / M : ℕ) : ℝ) := by
    have hsub : bilinearR12PrimeFiber z D N M ⊆ Finset.Icc 1 ((N + 2) / M) := by
      intro r hr
      unfold bilinearR12PrimeFiber at hr
      rcases Finset.mem_filter.mp hr with ⟨hr_ioc, hr_pr, _, _⟩
      exact Finset.mem_Icc.mpr ⟨hr_pr.pos, (Finset.mem_Ioc.mp hr_ioc).2⟩
    calc ((bilinearR12PrimeFiber z D N M).card : ℝ)
        ≤ ((Finset.Icc 1 ((N + 2) / M)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ (((N + 2) / M : ℕ) : ℝ) := by simp
  calc (∑ r ∈ bilinearR12PrimeFiber z D N M, _)
      ≤ ∑ _r ∈ bilinearR12PrimeFiber z D N M,
          (2 * C₂ * oddSingularSeries M / ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = ((bilinearR12PrimeFiber z D N M).card : ℝ) *
          (2 * C₂ * oddSingularSeries M / ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((N + 2) / M : ℕ) : ℝ) *
          (2 * C₂ * oddSingularSeries M / ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)

/-- **100% Unconditional `O(N^{73/100} (log N)^8) = o(twinSieveScale C₂ N)` Negligibility of the
Global `oddSingularSeries (M * r)` vs. `oddSingularSeries M` Shift**:
Summing over `M ∈ bilinearR12QuotientSupport z E₀ N` yields polynomial `N^{-27/100}` power saving
below `twinSieveScale C₂ N`. -/
theorem eventually_abs_centeredBilinearR12_sub_quotientNormalized_lt_twinSieveScale
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      |centeredBilinearR12Discrepancy C₂ z E₀ z N -
          quotientNormalizedCenteredBilinearR12Discrepancy C₂ z E₀ z N| <
        ε₀ * twinSieveScale C₂ N := by
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr100 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have hr7 : Tendsto (fun N : ℕ => (N : ℝ) ^ (7 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16,
    hr27.eventually_ge_atTop 16,
    hlog_top.eventually_ge_atTop 20,
    hr100.eventually_ge_atTop 200,
    hr7.eventually_gt_atTop (100000 / ε₀ + 1)]
    with N hN16 hr27_16 hlog20 hr100_200 hr7_big
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz16 : 16 ≤ z := Nat.le_floor hr27_16
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog20]
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hz2_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ ((z - 2 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
    have hcast : ((z - 2 : ℕ) : ℝ) = (z : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hcast]; dsimp [z] at hfl ⊢; linarith only [hfl, hr27_16]
  have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    push_cast; linarith only [this]
  have h1logN2_le : 1 + Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hl : Real.log ((N + 2 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (N : ℝ) := by
      calc Real.log ((N + 2 : ℕ) : ℝ)
          ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hN2_le
        _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
    linarith only [hl, hlog2_le1, hlog20]
  have hdiff_eq :
      centeredBilinearR12Discrepancy C₂ z E₀ z N -
        quotientNormalizedCenteredBilinearR12Discrepancy C₂ z E₀ z N =
      -∑ M ∈ bilinearR12QuotientSupport z E₀ N,
        (oddHyperbolaRegimeII z E₀ M : ℝ) *
          (bilinearR12InnerPrimeDiscrepancy C₂ z z N M -
            quotientNormalizedInnerPrimeDiscrepancy C₂ z z N M) := by
    have hraw :
        centeredBilinearR12Discrepancy C₂ z E₀ z N =
          -∑ M ∈ bilinearR12QuotientSupport z E₀ N,
            (oddHyperbolaRegimeII z E₀ M : ℝ) * bilinearR12InnerPrimeDiscrepancy C₂ z z N M := rfl
    rw [hraw]; unfold quotientNormalizedCenteredBilinearR12Discrepancy
    have hneg : ∀ a b : ℝ, -a - -b = -(a - b) := fun a b => by ring
    rw [hneg, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun M _ => ?_; ring
  rw [hdiff_eq, abs_neg]
  have hQ_ge1 : 1 ≤ (N + 2) / z := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < z), one_mul]
    have hfl : (z : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hr_le : (N : ℝ) ^ (27 / 100 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (27 / 100 : ℝ)
          ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have : z ≤ N := by exact_mod_cast hfl.trans hr_le
    omega
  have hpt_M : ∀ M ∈ bilinearR12QuotientSupport z E₀ N,
      |(oddHyperbolaRegimeII z E₀ M : ℝ) *
          (bilinearR12InnerPrimeDiscrepancy C₂ z z N M -
            quotientNormalizedInnerPrimeDiscrepancy C₂ z z N M)| ≤
        ((M.divisors.card : ℝ) ^ 2 / (M : ℝ)) *
          (((N + 2 : ℕ) : ℝ) *
            (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 /
              ((((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ)))) := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hM_ioc, hM_odd, _⟩
    rcases Finset.mem_Ioc.mp hM_ioc with ⟨hM_gt, hM_le_Q⟩
    have hM1 : 1 ≤ M := by omega
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have habs_a : |(oddHyperbolaRegimeII z E₀ M : ℝ)| ≤ (M.divisors.card : ℝ) ^ 2 := by
      have h1 := abs_oddHyperbolaRegimeII_le_divisors_card_smoothPart (z := z) (E₀ := E₀) hM_odd hE1
      have hdvd : smoothPart z M ∣ M := ⟨roughPart z M, (smoothPart_mul_roughPart z (by omega)).symm⟩
      have h2 : ((smoothPart z M).divisors.card : ℝ) ≤ (M.divisors.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd))
      have h3 : (1 : ℝ) ≤ (M.divisors.card : ℝ) :=
        Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
      have h4 : (M.divisors.card : ℝ) ≤ (M.divisors.card : ℝ) ^ 2 := by nlinarith only [h3]
      exact (h1.trans h2).trans h4
    have habs_B := abs_bilinearR12InnerPrimeDiscrepancy_sub_quotientNormalized_le
      (N := N) hC₂.le (by omega : 3 ≤ z) (by omega : 2 ≤ z) hM1
    have hdiv_le : (((N + 2) / M : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / (M : ℝ) :=
      Nat.cast_div_le
    have hM_le_N2 : M ≤ N + 2 :=
      hM_le_Q.trans (Nat.div_le_self (N + 2) z)
    have hoss_le : oddSingularSeries M ≤ 4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 := by
      calc oddSingularSeries M
          ≤ 4 * (1 + Real.log (M : ℝ)) ^ 4 :=
            oddSingularSeries_le_four_mul_one_add_log_pow_four hM1
        _ ≤ 4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 4) (by norm_num)
            · exact add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hM1))
            · exact add_le_add_right
                (Real.log_le_log hM_pos_r (Nat.cast_le.mpr hM_le_N2)) 1
    rw [abs_mul]
    calc |(oddHyperbolaRegimeII z E₀ M : ℝ)| *
            |bilinearR12InnerPrimeDiscrepancy C₂ z z N M -
              quotientNormalizedInnerPrimeDiscrepancy C₂ z z N M|
        ≤ ((M.divisors.card : ℝ) ^ 2) *
            ((((N + 2 : ℕ) : ℝ) / (M : ℝ)) *
              (2 * C₂ * (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4) /
                ((((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ)))) := by
          refine mul_le_mul habs_a ?_ (abs_nonneg _) (sq_nonneg _)
          calc |bilinearR12InnerPrimeDiscrepancy C₂ z z N M -
                  quotientNormalizedInnerPrimeDiscrepancy C₂ z z N M|
              ≤ (((N + 2) / M : ℕ) : ℝ) *
                  (2 * C₂ * oddSingularSeries M /
                    ((((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ))) := habs_B
            _ ≤ (((N + 2 : ℕ) : ℝ) / (M : ℝ)) *
                  (2 * C₂ * (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4) /
                    ((((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ))) := by
                refine mul_le_mul hdiv_le ?_ ?_ (by positivity)
                · exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hoss_le (by positivity)) (by positivity)
                · have hoss_nn : 0 ≤ oddSingularSeries M := by
                    rw [oddSingularSeries_eq_sum_oddSqfreeDivisors hM1]
                    exact Finset.sum_nonneg fun a _ => by have := oddPhiTwo_pos a; positivity
                  positivity
      _ = ((M.divisors.card : ℝ) ^ 2 / (M : ℝ)) *
            (((N + 2 : ℕ) : ℝ) *
              (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 /
                ((((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ)))) := by ring
  have hsub_Icc : bilinearR12QuotientSupport z E₀ N ⊆ Finset.Icc 1 ((N + 2) / z) := by
    intro M hM
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1 with ⟨hgt, hle⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hsum_div :
      (∑ M ∈ bilinearR12QuotientSupport z E₀ N, (M.divisors.card : ℝ) ^ 2 / (M : ℝ)) ≤
        16 * (Real.log (N : ℝ)) ^ 4 := by
    have h1 : (∑ M ∈ bilinearR12QuotientSupport z E₀ N, (M.divisors.card : ℝ) ^ 2 / (M : ℝ)) ≤
        ∑ M ∈ Finset.Icc 1 ((N + 2) / z), (M.divisors.card : ℝ) ^ 2 / (M : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc
        (fun M _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg M.divisors.card) 2) (Nat.cast_nonneg M))
    have h2 := sum_Icc_divisors_card_pow_div_self_le 2 hQ_ge1
    have hQ_le : (((N + 2) / z : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.div_le_self _ _)
    have hlog_Q : 1 + Real.log (((N + 2) / z : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      calc 1 + Real.log (((N + 2) / z : ℕ) : ℝ)
          ≤ 1 + Real.log ((N + 2 : ℕ) : ℝ) :=
            add_le_add_right
              (Real.log_le_log (Nat.cast_pos.mpr hQ_ge1) hQ_le) 1
        _ ≤ 2 * Real.log (N : ℝ) := h1logN2_le
    calc (∑ M ∈ bilinearR12QuotientSupport z E₀ N, (M.divisors.card : ℝ) ^ 2 / (M : ℝ))
        ≤ (1 + Real.log (((N + 2) / z : ℕ) : ℝ)) ^ (2 ^ 2) := h1.trans h2
      _ ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
          pow_le_pow_left₀
            (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hQ_ge1))) hlog_Q 4
      _ = 16 * (Real.log (N : ℝ)) ^ 4 := by ring
  have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
    have h3 : Real.exp 1 ≤ (z : ℝ) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
      have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        nlinarith
      have he4 : Real.exp 1 ≤ 4 := by
        have h1 : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
        rw [h1, Real.exp_add]
        have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
        nlinarith
      have hz16r : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz16
      linarith only [he4, hz16r]
    rwa [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))]
  have hlog_r2 : Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 / 100 : ℝ) := by
    have h1 := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 100)
    have h2 : 100 * (N : ℝ) ^ (1 / 100 : ℝ) ≤
        (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hr100_200]) (Real.rpow_nonneg hN_pos.le _)
    have h3 : (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) = (N : ℝ) ^ (2 / 100 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    linarith only [h1, h2, h3]
  have hlog10 : (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) ^ (20 / 100 : ℝ) := by
    calc (Real.log (N : ℝ)) ^ 10
        ≤ ((N : ℝ) ^ (2 / 100 : ℝ)) ^ 10 := pow_le_pow_left₀ hlogN_pos.le hlog_r2 10
      _ = (N : ℝ) ^ (20 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
  have htot_le :
      |∑ M ∈ bilinearR12QuotientSupport z E₀ N,
        (oddHyperbolaRegimeII z E₀ M : ℝ) *
          (bilinearR12InnerPrimeDiscrepancy C₂ z z N M -
            quotientNormalizedInnerPrimeDiscrepancy C₂ z z N M)| ≤
        8192 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hpt_M).trans ?_
    rw [← Finset.sum_mul]
    have hrhs_le :
        ((N + 2 : ℕ) : ℝ) *
          (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 /
            ((((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ))) ≤
        512 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
      have hp4 : (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 ≤ 16 * (Real.log (N : ℝ)) ^ 4 := by
        calc (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4
            ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
              pow_le_pow_left₀
                (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))))
                h1logN2_le 4
          _ = 16 * (Real.log (N : ℝ)) ^ 4 := by ring
      have hden_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤
          (((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ) := by
        calc (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)
            = ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ) :=
              mul_le_mul hz2_lo hlogz_ge1 zero_le_one (Nat.cast_nonneg _)
      have hN_sp : (N : ℝ) = (N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (73 / 100 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc ((N + 2 : ℕ) : ℝ) *
              (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 /
                ((((z - 2 : ℕ) : ℝ)) * Real.log (z : ℝ)))
          ≤ (2 * (N : ℝ)) *
              ((8 * C₂ * (16 * (Real.log (N : ℝ)) ^ 4)) /
                ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ))) := by
            refine mul_le_mul hN2_le ?_ (by positivity) (by positivity)
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hp4 (by positivity)) (by positivity) hden_ge
        _ = 512 * C₂ * ((N : ℝ) / (N : ℝ) ^ (27 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 4 := by
            field_simp [hN_pos.ne']
            ring
        _ = 512 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
            conv_lhs => enter [1, 2, 1]; rw [hN_sp]
            rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hN_pos _).ne']
    calc (∑ M ∈ bilinearR12QuotientSupport z E₀ N, (M.divisors.card : ℝ) ^ 2 / (M : ℝ)) * _
        ≤ (16 * (Real.log (N : ℝ)) ^ 4) *
            (512 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 4) :=
          mul_le_mul hsum_div hrhs_le (by positivity) (by positivity)
      _ = 8192 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 8 := by ring
  refine lt_of_le_of_lt htot_le ?_
  unfold twinSieveScale
  have heq_rhs : ε₀ * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
      (2 * C₂ * ε₀ * (N : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by ring
  rw [heq_rhs, lt_div_iff₀ (pow_pos hlogN_pos 2)]
  have hsp1 : (N : ℝ) = (N : ℝ) ^ (93 / 100 : ℝ) * (N : ℝ) ^ (7 / 100 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hsp93 : (N : ℝ) ^ (73 / 100 : ℝ) * (N : ℝ) ^ (20 / 100 : ℝ) =
      (N : ℝ) ^ (93 / 100 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hK_lt : 8192 < 2 * ε₀ * (N : ℝ) ^ (7 / 100 : ℝ) := by
    have hk : 4096 / ε₀ < (N : ℝ) ^ (7 / 100 : ℝ) := by
      have : 4096 / ε₀ ≤ 100000 / ε₀ := div_le_div_of_nonneg_right (by norm_num) hε₀.le
      linarith only [this, hr7_big]
    have hmul := (div_lt_iff₀ hε₀).mp hk
    linarith only [hmul]
  calc (8192 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 8) * (Real.log (N : ℝ)) ^ 2
      = (8192 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 10 := by ring
    _ ≤ (8192 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ)) * (N : ℝ) ^ (20 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog10 (by positivity)
    _ = C₂ * (N : ℝ) ^ (93 / 100 : ℝ) * 8192 := by
        calc (8192 * C₂ * (N : ℝ) ^ (73 / 100 : ℝ)) * (N : ℝ) ^ (20 / 100 : ℝ)
            = C₂ * ((N : ℝ) ^ (73 / 100 : ℝ) * (N : ℝ) ^ (20 / 100 : ℝ)) * 8192 := by ring
          _ = C₂ * (N : ℝ) ^ (93 / 100 : ℝ) * 8192 := by rw [hsp93]
    _ < C₂ * (N : ℝ) ^ (93 / 100 : ℝ) * (2 * ε₀ * (N : ℝ) ^ (7 / 100 : ℝ)) :=
        mul_lt_mul_of_pos_left hK_lt (by positivity)
    _ = 2 * C₂ * ε₀ * (N : ℝ) := by
        conv_rhs => rw [hsp1]
        ring

/-- **Full Nonnegative Dyadic Shifted-Prime Mean-Square Variance
(Addressing Early Draft Feedback #23, Risk 4 & Suggestion 4)**:
`∑_{M ∈ Block_k} B(M)^2 ≥ 0`, replacing the signed off-diagonal covariance `OffDiag` so the
prime-pair dispersion hypothesis is manifestly nonnegative and expresses smallness of the full
centered prime-pair mean-square error. -/
noncomputable def bilinearR12DyadicPrimeVariance (C₂ : ℝ) (z E₀ D N k : ℕ) : ℝ :=
  ∑ M ∈ bilinearR12DyadicQuotientBlock z E₀ N k,
    (bilinearR12InnerPrimeDiscrepancy C₂ z D N M) ^ 2

theorem bilinearR12DyadicPrimeVariance_nonneg (C₂ : ℝ) (z E₀ D N k : ℕ) :
    0 ≤ bilinearR12DyadicPrimeVariance C₂ z E₀ D N k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem bilinearR12DyadicPrimeVariance_eq_diag_add_offDiag
    (C₂ : ℝ) (z E₀ D N k : ℕ) :
    bilinearR12DyadicPrimeVariance C₂ z E₀ D N k =
      bilinearR12DyadicPrimeDiagVariance C₂ z E₀ D N k +
        bilinearR12DyadicPrimeOffDiagCovariance C₂ z E₀ D N k := by
  unfold bilinearR12DyadicPrimeVariance bilinearR12DyadicPrimeDiagVariance
    bilinearR12DyadicPrimeOffDiagCovariance bilinearR12InnerPrimeDiscrepancy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  let S := bilinearR12PrimeFiber z D N M
  let δ : ℕ → ℝ := fun r =>
    (if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) - localTwinWeight C₂ (M * r)
  change (∑ r ∈ S, δ r) ^ 2 =
    (∑ r ∈ S, δ r ^ 2) + ∑ r₁ ∈ S, ∑ r₂ ∈ S.erase r₁, δ r₁ * δ r₂
  rw [sq (∑ r ∈ S, δ r), Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun r₂ => δ r₁ * δ r₂) hr₁, sq]

theorem bilinearR12DyadicPrimeOffDiag_le_variance
    (C₂ : ℝ) (z E₀ D N k : ℕ) :
    bilinearR12DyadicPrimeOffDiagCovariance C₂ z E₀ D N k ≤
      bilinearR12DyadicPrimeVariance C₂ z E₀ D N k := by
  rw [bilinearR12DyadicPrimeVariance_eq_diag_add_offDiag]
  have hd_nn : 0 ≤ bilinearR12DyadicPrimeDiagVariance C₂ z E₀ D N k :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hd_nn]

theorem weightedBilinearR12PrimeOffDiag_le_variance
    (C₂ : ℝ) (z E₀ D N : ℕ) :
    weightedBilinearR12PrimeOffDiagCovariance C₂ z E₀ D N ≤
      weightedBilinearR12PrimeVariance C₂ z E₀ D N := by
  rw [weightedBilinearR12PrimeVariance_eq_diag_add_offDiag]
  have hd_nn : 0 ≤ weightedBilinearR12PrimeDiagVariance C₂ z E₀ D N :=
    Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hd_nn]

/-- **Per-Block Mean-Square Shift Bound Between `oddSingularSeries (M * r)` and Pure Quotient
`oddSingularSeries M` Normalization (Even at `M ≈ E₀ ≈ N^{39/200}`)**:
On every dyadic block `M ∈ (L_k, 2 L_k]` (`L_k = 2^k E₀ ≥ 1`), the mean-square difference
`∑_{M ∈ Block_k} (B(M) - B_quot(M))^2` is bounded by `O(N^2 (log N)^8 / (L_k * z^2))`
(`= O(N^{1.46} (log N)^8 / L_k)`, `N^{-0.54}` below `N^2 / (L_k * (1 + log N)^11)`). -/
theorem sum_dyadicBlock_innerPrimeDiscrepancy_sub_quotientNormalized_sq_le
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {z E₀ D N k : ℕ}
    (hz3 : 3 ≤ z) (hD2 : 2 ≤ D) (hE₀ : 1 ≤ E₀) :
    (∑ M ∈ bilinearR12DyadicQuotientBlock z E₀ N k,
      (bilinearR12InnerPrimeDiscrepancy C₂ z D N M -
        quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M) ^ 2) ≤
      ((((2 ^ k * E₀ : ℕ) : ℝ))⁻¹) *
        ((128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
          ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (D : ℝ)) ^ 2)) := by
  let L : ℕ := 2 ^ k * E₀
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.one_le_pow k 2 (by norm_num)) hE₀
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hz2_pos : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let K_num : ℝ :=
    (64 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
      ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (D : ℝ)) ^ 2)
  have hpt : ∀ M ∈ bilinearR12DyadicQuotientBlock z E₀ N k,
      (bilinearR12InnerPrimeDiscrepancy C₂ z D N M -
        quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M) ^ 2 ≤
      K_num / (L : ℝ) ^ 2 := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hM_supp, hL_lt, _⟩
    have hM1 : 1 ≤ M := by omega
    have hL_le_M : (L : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt hL_lt)
    have hM_le_N2 : M ≤ N + 2 :=
      ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hM_supp).1).2).trans (Nat.div_le_self _ _)
    have habs := abs_bilinearR12InnerPrimeDiscrepancy_sub_quotientNormalized_le
      (N := N) hC₂ hz3 hD2 hM1
    have hdiv_le : (((N + 2) / M : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / (L : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL_pos_r hL_le_M)
    have hoss_le : oddSingularSeries M ≤ 4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 := by
      calc oddSingularSeries M
          ≤ 4 * (1 + Real.log (M : ℝ)) ^ 4 :=
            oddSingularSeries_le_four_mul_one_add_log_pow_four hM1
        _ ≤ 4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 4) (by norm_num)
            · exact add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hM1))
            · exact add_le_add_right
                (Real.log_le_log (Nat.cast_pos.mpr hM1) (Nat.cast_le.mpr hM_le_N2)) 1
    have hoss_nn : 0 ≤ oddSingularSeries M := by
      rw [oddSingularSeries_eq_sum_oddSqfreeDivisors hM1]
      exact Finset.sum_nonneg fun a _ => by have := oddPhiTwo_pos a; positivity
    have h1 : |bilinearR12InnerPrimeDiscrepancy C₂ z D N M -
        quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M| ≤
        (((N + 2 : ℕ) : ℝ) / (L : ℝ)) *
          (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 /
            ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ))) := by
      refine habs.trans ?_
      calc (((N + 2) / M : ℕ) : ℝ) *
              (2 * C₂ * oddSingularSeries M / ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ)))
          ≤ (((N + 2 : ℕ) : ℝ) / (L : ℝ)) *
              (2 * C₂ * (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4) /
                ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ))) := by
            refine mul_le_mul hdiv_le ?_ (by positivity) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hoss_le (by positivity)) (by positivity)
        _ = (((N + 2 : ℕ) : ℝ) / (L : ℝ)) *
              (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 /
                ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ))) := by ring
    rw [← sq_abs]
    calc |bilinearR12InnerPrimeDiscrepancy C₂ z D N M -
            quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M| ^ 2
        ≤ ((((N + 2 : ℕ) : ℝ) / (L : ℝ)) *
            (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 /
              ((((z - 2 : ℕ) : ℝ)) * Real.log (D : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = K_num / (L : ℝ) ^ 2 := by
          dsimp [K_num]
          field_simp [hL_pos_r.ne', hz2_pos.ne', hlogD_pos.ne']
          ring
  have hcard_le : ((bilinearR12DyadicQuotientBlock z E₀ N k).card : ℝ) ≤ 2 * (L : ℝ) := by
    have hsub : bilinearR12DyadicQuotientBlock z E₀ N k ⊆ Finset.Icc 1 (2 * L) := by
      intro M hM
      rcases (Finset.mem_filter.mp hM).2 with ⟨hlo, hhi⟩
      have h2L : 2 ^ (k + 1) * E₀ = 2 * L := by dsimp [L]; rw [pow_succ]; ring
      rw [h2L] at hhi
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    calc ((bilinearR12DyadicQuotientBlock z E₀ N k).card : ℝ)
        ≤ ((Finset.Icc 1 (2 * L)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ 2 * (L : ℝ) := by simp
  calc (∑ M ∈ bilinearR12DyadicQuotientBlock z E₀ N k, _)
      ≤ ∑ _M ∈ bilinearR12DyadicQuotientBlock z E₀ N k, (K_num / (L : ℝ) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = ((bilinearR12DyadicQuotientBlock z E₀ N k).card : ℝ) * (K_num / (L : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (L : ℝ)) * (K_num / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_le (by dsimp [K_num]; positivity)
    _ = ((L : ℝ)⁻¹) * (2 * K_num) := by field_simp [hL_pos_r.ne']
    _ = ((((2 ^ k * E₀ : ℕ) : ℝ))⁻¹) *
          ((128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
            ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (D : ℝ)) ^ 2)) := by
        dsimp [L, K_num]; ring

/-- Direct discharge of `centeredBilinearR12Discrepancy` from the full nonnegative dyadic
shifted-prime variance `bilinearR12DyadicPrimeVariance`. -/
theorem eventually_abs_centeredBilinearR12Discrepancy_lt_of_dyadicPrimeVariance
    {C₂ C_var ε₀ : ℝ} (hC₂ : 0 < C₂) (hCvar : 0 ≤ C_var) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
        bilinearR12DyadicPrimeVariance C₂ z E₀ z N k ≤
          C_var * (N : ℝ) ^ 2 /
            ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) →
      |centeredBilinearR12Discrepancy C₂ z E₀ z N| < ε₀ * twinSieveScale C₂ N := by
  filter_upwards [eventually_abs_centeredBilinearR12Discrepancy_lt_of_dyadicPrimeOffDiagCovariance
    hC₂ hCvar hε₀] with N himp
  dsimp only at himp ⊢
  intro hvar
  exact himp fun k hk => (bilinearR12DyadicPrimeOffDiag_le_variance C₂ _ _ _ N k).trans (hvar k hk)

/-- Direct discharge of `centeredBilinearR12Discrepancy` from the full nonnegative `M`-weighted
shifted-prime variance `weightedBilinearR12PrimeVariance`. -/
theorem eventually_abs_centeredBilinearR12Discrepancy_lt_of_polylog_weightedPrimeVariance
    {C₂ C_var ε₀ : ℝ} (hC₂ : 0 < C₂) (hCvar : 0 ≤ C_var) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      weightedBilinearR12PrimeVariance C₂ z E₀ z N ≤
        C_var * (N : ℝ) ^ 2 / (1 + Real.log (N : ℝ)) ^ 9 →
      |centeredBilinearR12Discrepancy C₂ z E₀ z N| < ε₀ * twinSieveScale C₂ N := by
  filter_upwards [eventually_abs_centeredBilinearR12Discrepancy_lt_of_polylog_weightedPrimeOffDiagCovariance
    hC₂ hCvar hε₀] with N himp
  dsimp only at himp ⊢
  intro hvar
  exact himp ((weightedBilinearR12PrimeOffDiag_le_variance C₂ _ _ _ N).trans hvar)

/-! ### Part 5: Upgraded `TwinPrimeConjecture` Master Theorems at Explicit `C₂ = twinPrimeConstantC2`
with 100% Unconditional Switched-Triprime Main-Term Discharge (`E_switch_main = 0` Identically),
Iwaniec–Lichtman Well-Factorable Geometric-Slab Sieve Weights, and Nonnegative Prime-Pair Variance -/

/-- **Upgraded Primary `TwinPrimeConjecture` Master Theorem (Explicit `C₂ = twinPrimeConstantC2`,
Zero Switched-Triprime Main-Term Hypothesis, Iwaniec Well-Factorable Weights, Nonnegative Dyadic
Shifted-Prime Variance)**:
Compared to `twinPrimeConjecture_at_39_200_of_pascadiGeomRosser_motohashiConvBV_and_dyadicCorrelations`,
this theorem:
1. Pins `C₂` explicitly to `twinPrimeConstantC2 = ⨅ P, ∏_{3 ≤ p < P} (1 - 1 / (p - 1)^2)`;
2. **Completely eliminates `E_switch_main`, `hoW_switch_main`, and the switched-triprime main-term
   inequality from `hfreq`**, discharging `(siftedTriprimeShifts z z N).card` unconditionally via
   Selberg's `1 / G(R_sw)` switched weights (`R_sw = ⌊N^{2425/10000}⌋₊`), our unconditional
   `G(R) / log R → 1 / (2 * twinPrimeConstantC2)` theorem, `WeakPNT` + Simpson antiderivative
   bounding on `orderedTriprimeTriples`, and `MotohashiPrimeBoundedConvolutionBV 116 C_conv`;
3. Replaces plain recursive Rosser weights with Iwaniec–Lichtman & Pascadi parity-coupled
   well-factorable geometric-slab sieve weights (`iwaniecBaseLowerWeight`,
   `iwaniecCollarProductWeight`); and
4. States the prime-pair dispersion hypothesis directly on the manifestly nonnegative full
   mean-square variance `bilinearR12DyadicPrimeVariance twinPrimeConstantC2`. -/
theorem twinPrimeConjecture_at_39_200_of_iwaniecWellFactorable_motohashiConvBV116_and_dyadicPrimeVariance
    {C_BV C_ms C_var C_conv ε_P : ℝ} {m₀ K_geom : ℕ}
    (hK : 1 ≤ K_geom)
    (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCvar : 0 ≤ C_var) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hm₀_lo : (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀)
    (hm₀_hi : pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9))
    (hK_lo : (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom))
    (hK_hi : pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9))
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (E_iwaniec_main : ℕ → ℝ)
    (hoW_iwaniec_main :
      Tendsto (fun N : ℕ => |E_iwaniec_main N| / twinSieveScale twinPrimeConstantC2 N)
        atTop (nhds 0))
    (hoW_iwaniec_disc :
      Tendsto (fun N : ℕ =>
        let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        let G := iwaniecGeomSlabEndpoint ε_P N
        let M_top := m₀ + K_geom
        let P := fun j => G (m₀ + j)
        let D_pre := iwaniecPreSieveLevel ε_P N
        let D₀ := pascadiBaseLevel ε_P N
        let D_col := pascadiGeomCollarLevel ε_P m₀ N
        (|pascadiBaseSignedDiscrepancy D₀ z N
            (iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀)| +
          ∑ j ∈ Finset.range K_geom,
            |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
              (iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j))|) /
          twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0))
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let G := iwaniecGeomSlabEndpoint ε_P N
      let M_top := m₀ + K_geom
      let P := fun j => G (m₀ + j)
      let D_pre := iwaniecPreSieveLevel ε_P N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiGeomCollarLevel ε_P m₀ N
      (pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom *
          twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_geom,
            ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j) (p₁ * c) *
                  pascadiTotientMainTerm z N (p₁ * c)) ∧
      weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
        bilinearR12DyadicPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
          C_var * (N : ℝ) ^ 2 /
            ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
      -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) :
    TwinPrimeConjecture := by
  have hC₂ : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr_gap_R : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  have hdisc_ge := pascadiBuchstabDensity_sub_eighteen_epsP_le_geomDiscreteBuchstabDensity
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hnet_pos := pascadiSubBV484QuarterRoughNetBudget_with_liouvilleGain_gt_pos
    (θ_switch := (485 / 1000 : ℝ)) (ε := (1 / 1000 : ℝ)) (ε_P := ε_P)
    (by norm_num) (by norm_num) (by norm_num) hεP_pos.le hεP_hi
  have hev1 := hoW_iwaniec_main.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev2 := hoW_iwaniec_disc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 10 / 1000) (C₂ := twinPrimeConstantC2)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev_all : ∀ᶠ N : ℕ in atTop,
      (let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let G := iwaniecGeomSlabEndpoint ε_P N
      let M_top := m₀ + K_geom
      let P := fun j => G (m₀ + j)
      let D_pre := iwaniecPreSieveLevel ε_P N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiGeomCollarLevel ε_P m₀ N
      (pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom *
          twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_geom,
            ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j) (p₁ * c) *
                  pascadiTotientMainTerm z N (p₁ * c)) ∧
      weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
        bilinearR12DyadicPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
          C_var * (N : ℝ) ^ 2 /
            ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
      -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) →
      (10 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          ((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            liouvilleSign (p + 2) : ℤ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      eventually_iwaniecGeomSlab_and_preSieve_levels_valid
        hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi,
      (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
      hr_gap_R.eventually_ge_atTop 4,
      eventually_selbergTriprimeMainTerm_le_at_twinPrimeConstantC2,
      eventually_triprimeShortPrimeUncovered_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
      eventually_triprimeSubTopBoxes_triples_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn,
      eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiConvolutionBV
        hCconv hmoto116,
      eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
        (C₂ := twinPrimeConstantC2) (C_M2 := 2 * Real.sqrt C_conv) (ε₀ := (1 / 2000 : ℝ))
        1 (by norm_num : 41 ≤ 42) hC₂ (by positivity) (by norm_num),
      eventually_abs_centeredBilinearR12Discrepancy_lt_of_dyadicPrimeVariance
        (C₂ := twinPrimeConstantC2) (C_var := C_var) (ε₀ := (1 / 4000 : ℝ)) hC₂ hCvar (by norm_num),
      eventually_sum_siftedTwinCandidates_liouville_le_neg_82_div_1000_of_centeredBilinearR12_le
        hC₂ hCBV hCms M_BV hM_nn hM_ap hbv49,
      hev1, hev2]
      with N hN16
        ⟨_, hG_mono, hDpre_1, hG0_sq, hGm0_3, hz_le_PK, hD0_1, hD0_div_1, hGm0_sq, hcol_lvl⟩
        hz3 hr_gap_4 hsw_main htri_unc htri_sub hbv_pr hbv_boxes hdyad_imp hliouv_imp ho1 ho2
        ⟨hiw_main, hw2sq, hvarN, hregI0_lo⟩
    dsimp only at ho1 ho2 hsw_main hbv_pr hdyad_imp hliouv_imp hiw_main hw2sq hvarN hregI0_lo ⊢
    set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    set G := iwaniecGeomSlabEndpoint ε_P N
    set D_pre := iwaniecPreSieveLevel ε_P N
    set D₀ := pascadiBaseLevel ε_P N
    set D_col := pascadiGeomCollarLevel ε_P m₀ N
    set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
    set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
      unfold twinSieveScale; positivity
    have hW_nn : 0 ≤ twinSieveScale twinPrimeConstantC2 N := hW_pos.le
    have hcol_sq : ∀ j ∈ Finset.range K_geom,
        ∀ p₁ ∈ (Finset.Ico (G (m₀ + j)) (G (m₀ + (j + 1)))).filter Nat.Prime,
          p₁ ^ 2 ≤ D_col j / D_pre :=
      fun j hj p₁ hp₁ => (hcol_lvl j hj).2 p₁ hp₁
    have hsieve := siftedTwinCandidates_ge_of_pascadiGeom_iwaniecWeights
      (D := z) (N := N) G hG_mono (by omega : 2 ≤ z) hD0_1 hDpre_1 hG0_sq hD0_div_1
      hGm0_sq hGm0_3 hz_le_PK D_col hcol_sq
    have hR1 : 1 ≤ R_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 2425 / 10000))
    have hDs1 : 1 ≤ D_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 485 / 1000))
    have hRD : R_sw ^ 2 ≤ D_sw := by
      refine Nat.le_floor ?_
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      calc ((R_sw ^ 2 : ℕ) : ℝ) = (R_sw : ℝ) ^ 2 := by push_cast; ring
        _ ≤ ((N : ℝ) ^ (2425 / 10000 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hflR 2
        _ = (N : ℝ) ^ (485 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hRz : R_sw < z := by
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      have hflz := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hsp : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) :=
        Real.one_le_rpow hN1_r (by norm_num)
      have hgap : (R_sw : ℝ) + 2 ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
        rw [hsp]
        have hmul4 : 4 * (N : ℝ) ^ (2425 / 10000 : ℝ) ≤
            (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hr_gap_4 (Real.rpow_nonneg hN_pos.le _)
        linarith only [hflR, hr_ge1, hmul4]
      have hlt_r : (R_sw : ℝ) < (z : ℝ) := by dsimp [z] at hflz ⊢; linarith only [hgap, hflz]
      exact_mod_cast hlt_r
    have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
      (z := z) (D := z) (N := N) (by omega : 1 ≤ z) hDs1
      (selbergTriprimeLambda R_sw)
      (sum_Icc_selbergTriprimeLambda_nonneg hRD)
      (fun p hp hzp =>
        sum_Icc_selbergTriprimeLambda_ge_one_of_prime_gt hR1 hRD p hp (lt_trans hRz hzp))
    have hsw_rem :
        |(∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d *
              ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeDiscrepancy z N b d)| ≤
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbox_le : ∀ b ∈ triprimeTopBandBoxes z z N,
          |∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d| ≤
          maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b :=
        fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans (hbv_pr b hb)
      refine (Finset.sum_le_sum hbox_le).trans ?_
      push_cast at hbv_boxes
      linarith only [hbv_boxes]
    have hT_hi :
        ((siftedTriprimeShifts z z N).card : ℝ) ≤
          (2 / (484 / 1000 : ℝ)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale twinPrimeConstantC2 N +
          (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      have hrem1 := (le_abs_self _).trans hsw_rem
      dsimp [Dfn, z] at htri_sub ⊢
      linarith only [hT_dec, htri_unc, htri_sub, hsw_main, hrem1]
    have hbilin_hi :
        centeredBilinearR12Discrepancy twinPrimeConstantC2 z (R_scale (39 / 200) N) z N ≤
          (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans (hdyad_imp hvarN).le
    have hliouv := hliouv_imp ⟨hw2sq, hbilin_hi, hregI0_lo⟩
    have hb1 : E_iwaniec_main N ≤ (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans ((div_lt_iff₀ hW_pos).mp ho1).le
    have hb2 := ((div_lt_iff₀ hW_pos).mp ho2).le
    have hdisc_strong :
        (pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ)) *
          twinSieveScale twinPrimeConstantC2 N ≤
        pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom *
          twinSieveScale twinPrimeConstantC2 N := by
      have : pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ) ≤
          pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom := by linarith only [hdisc_ge]
      exact mul_le_mul_of_nonneg_right this hW_nn
    have hnet_w :
        (15 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N <
          ((pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ)) + (82 / 1000 : ℝ) -
            (4 / ((485 / 1000 : ℝ) - (1 / 1000 : ℝ))) *
              (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
            twinSieveScale twinPrimeConstantC2 N :=
      mul_lt_mul_of_pos_right hnet_pos hW_pos
    have h484_eq :
        (4 / ((485 / 1000 : ℝ) - (1 / 1000 : ℝ))) = 2 * (2 / (484 / 1000 : ℝ)) := by norm_num
    rw [h484_eq] at hnet_w
    -- Note: With `E_switch_main = 0` identically, we even save `2 * (1 / 2000) * W = (1 / 1000) * W`!
    linarith only [hsieve, hiw_main, hdisc_strong, hT_hi, hliouv, hb1, hb2, hnet_w, hW_nn]
  exact (hfreq.and_eventually hev_all).mono fun _ ⟨hN, hi⟩ => hi hN

/-- **Companion Upgraded `TwinPrimeConjecture` Master Theorem (`M`-Weighted Single-Sum Polylog
Shifted-Prime Variance `weightedBilinearR12PrimeVariance ≤ C_var * N^2 / (1 + log N)^9`)**:
Replaces the per-block dyadic variance hypothesis by the single global manifestly nonnegative
`M`-weighted variance `weightedBilinearR12PrimeVariance twinPrimeConstantC2 z E₀ z N ≤
C_var * N^2 / (1 + log N)^9`, again at explicit `C₂ = twinPrimeConstantC2` with **zero**
switched-triprime main-term hypothesis and Iwaniec well-factorable sieve weights. -/
theorem twinPrimeConjecture_at_39_200_of_iwaniecWellFactorable_motohashiConvBV116_and_weightedPrimeVariance
    {C_BV C_ms C_var C_conv ε_P : ℝ} {m₀ K_geom : ℕ}
    (hK : 1 ≤ K_geom)
    (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCvar : 0 ≤ C_var) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hm₀_lo : (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀)
    (hm₀_hi : pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9))
    (hK_lo : (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom))
    (hK_hi : pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9))
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (E_iwaniec_main : ℕ → ℝ)
    (hoW_iwaniec_main :
      Tendsto (fun N : ℕ => |E_iwaniec_main N| / twinSieveScale twinPrimeConstantC2 N)
        atTop (nhds 0))
    (hoW_iwaniec_disc :
      Tendsto (fun N : ℕ =>
        let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        let G := iwaniecGeomSlabEndpoint ε_P N
        let M_top := m₀ + K_geom
        let P := fun j => G (m₀ + j)
        let D_pre := iwaniecPreSieveLevel ε_P N
        let D₀ := pascadiBaseLevel ε_P N
        let D_col := pascadiGeomCollarLevel ε_P m₀ N
        (|pascadiBaseSignedDiscrepancy D₀ z N
            (iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀)| +
          ∑ j ∈ Finset.range K_geom,
            |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
              (iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j))|) /
          twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0))
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let G := iwaniecGeomSlabEndpoint ε_P N
      let M_top := m₀ + K_geom
      let P := fun j => G (m₀ + j)
      let D_pre := iwaniecPreSieveLevel ε_P N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiGeomCollarLevel ε_P m₀ N
      (pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom *
          twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_geom,
            ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j) (p₁ * c) *
                  pascadiTotientMainTerm z N (p₁ * c)) ∧
      weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      weightedBilinearR12PrimeVariance twinPrimeConstantC2 z E₀ z N ≤
        C_var * (N : ℝ) ^ 2 / (1 + Real.log (N : ℝ)) ^ 9 ∧
      -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) :
    TwinPrimeConjecture := by
  have hC₂ : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr_gap_R : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  have hdisc_ge := pascadiBuchstabDensity_sub_eighteen_epsP_le_geomDiscreteBuchstabDensity
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hnet_pos := pascadiSubBV484QuarterRoughNetBudget_with_liouvilleGain_gt_pos
    (θ_switch := (485 / 1000 : ℝ)) (ε := (1 / 1000 : ℝ)) (ε_P := ε_P)
    (by norm_num) (by norm_num) (by norm_num) hεP_pos.le hεP_hi
  have hev1 := hoW_iwaniec_main.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev2 := hoW_iwaniec_disc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 10 / 1000) (C₂ := twinPrimeConstantC2)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev_all : ∀ᶠ N : ℕ in atTop,
      (let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let G := iwaniecGeomSlabEndpoint ε_P N
      let M_top := m₀ + K_geom
      let P := fun j => G (m₀ + j)
      let D_pre := iwaniecPreSieveLevel ε_P N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiGeomCollarLevel ε_P m₀ N
      (pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom *
          twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_geom,
            ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j) (p₁ * c) *
                  pascadiTotientMainTerm z N (p₁ * c)) ∧
      weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      weightedBilinearR12PrimeVariance twinPrimeConstantC2 z E₀ z N ≤
        C_var * (N : ℝ) ^ 2 / (1 + Real.log (N : ℝ)) ^ 9 ∧
      -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) →
      (10 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          ((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            liouvilleSign (p + 2) : ℤ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      eventually_iwaniecGeomSlab_and_preSieve_levels_valid
        hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi,
      (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
      hr_gap_R.eventually_ge_atTop 4,
      eventually_selbergTriprimeMainTerm_le_at_twinPrimeConstantC2,
      eventually_triprimeShortPrimeUncovered_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
      eventually_triprimeSubTopBoxes_triples_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn,
      eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiConvolutionBV
        hCconv hmoto116,
      eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
        (C₂ := twinPrimeConstantC2) (C_M2 := 2 * Real.sqrt C_conv) (ε₀ := (1 / 2000 : ℝ))
        1 (by norm_num : 41 ≤ 42) hC₂ (by positivity) (by norm_num),
      eventually_abs_centeredBilinearR12Discrepancy_lt_of_polylog_weightedPrimeVariance
        (C₂ := twinPrimeConstantC2) (C_var := C_var) (ε₀ := (1 / 4000 : ℝ)) hC₂ hCvar (by norm_num),
      eventually_sum_siftedTwinCandidates_liouville_le_neg_82_div_1000_of_centeredBilinearR12_le
        hC₂ hCBV hCms M_BV hM_nn hM_ap hbv49,
      hev1, hev2]
      with N hN16
        ⟨_, hG_mono, hDpre_1, hG0_sq, hGm0_3, hz_le_PK, hD0_1, hD0_div_1, hGm0_sq, hcol_lvl⟩
        hz3 hr_gap_4 hsw_main htri_unc htri_sub hbv_pr hbv_boxes hpoly_imp hliouv_imp ho1 ho2
        ⟨hiw_main, hw2sq, hvarN, hregI0_lo⟩
    dsimp only at ho1 ho2 hsw_main hbv_pr hpoly_imp hliouv_imp hiw_main hw2sq hvarN hregI0_lo ⊢
    set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    set G := iwaniecGeomSlabEndpoint ε_P N
    set D_pre := iwaniecPreSieveLevel ε_P N
    set D₀ := pascadiBaseLevel ε_P N
    set D_col := pascadiGeomCollarLevel ε_P m₀ N
    set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
    set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
      unfold twinSieveScale; positivity
    have hW_nn : 0 ≤ twinSieveScale twinPrimeConstantC2 N := hW_pos.le
    have hcol_sq : ∀ j ∈ Finset.range K_geom,
        ∀ p₁ ∈ (Finset.Ico (G (m₀ + j)) (G (m₀ + (j + 1)))).filter Nat.Prime,
          p₁ ^ 2 ≤ D_col j / D_pre :=
      fun j hj p₁ hp₁ => (hcol_lvl j hj).2 p₁ hp₁
    have hsieve := siftedTwinCandidates_ge_of_pascadiGeom_iwaniecWeights
      (D := z) (N := N) G hG_mono (by omega : 2 ≤ z) hD0_1 hDpre_1 hG0_sq hD0_div_1
      hGm0_sq hGm0_3 hz_le_PK D_col hcol_sq
    have hR1 : 1 ≤ R_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 2425 / 10000))
    have hDs1 : 1 ≤ D_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 485 / 1000))
    have hRD : R_sw ^ 2 ≤ D_sw := by
      refine Nat.le_floor ?_
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      calc ((R_sw ^ 2 : ℕ) : ℝ) = (R_sw : ℝ) ^ 2 := by push_cast; ring
        _ ≤ ((N : ℝ) ^ (2425 / 10000 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hflR 2
        _ = (N : ℝ) ^ (485 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hRz : R_sw < z := by
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      have hflz := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hsp : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) :=
        Real.one_le_rpow hN1_r (by norm_num)
      have hgap : (R_sw : ℝ) + 2 ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
        rw [hsp]
        have hmul4 : 4 * (N : ℝ) ^ (2425 / 10000 : ℝ) ≤
            (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hr_gap_4 (Real.rpow_nonneg hN_pos.le _)
        linarith only [hflR, hr_ge1, hmul4]
      have hlt_r : (R_sw : ℝ) < (z : ℝ) := by dsimp [z] at hflz ⊢; linarith only [hgap, hflz]
      exact_mod_cast hlt_r
    have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
      (z := z) (D := z) (N := N) (by omega : 1 ≤ z) hDs1
      (selbergTriprimeLambda R_sw)
      (sum_Icc_selbergTriprimeLambda_nonneg hRD)
      (fun p hp hzp =>
        sum_Icc_selbergTriprimeLambda_ge_one_of_prime_gt hR1 hRD p hp (lt_trans hRz hzp))
    have hsw_rem :
        |(∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d *
              ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeDiscrepancy z N b d)| ≤
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbox_le : ∀ b ∈ triprimeTopBandBoxes z z N,
          |∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d| ≤
          maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b :=
        fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans (hbv_pr b hb)
      refine (Finset.sum_le_sum hbox_le).trans ?_
      push_cast at hbv_boxes
      linarith only [hbv_boxes]
    have hT_hi :
        ((siftedTriprimeShifts z z N).card : ℝ) ≤
          (2 / (484 / 1000 : ℝ)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale twinPrimeConstantC2 N +
          (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      have hrem1 := (le_abs_self _).trans hsw_rem
      dsimp [Dfn, z] at htri_sub ⊢
      linarith only [hT_dec, htri_unc, htri_sub, hsw_main, hrem1]
    have hbilin_hi :
        centeredBilinearR12Discrepancy twinPrimeConstantC2 z (R_scale (39 / 200) N) z N ≤
          (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans (hpoly_imp hvarN).le
    have hliouv := hliouv_imp ⟨hw2sq, hbilin_hi, hregI0_lo⟩
    have hb1 : E_iwaniec_main N ≤ (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans ((div_lt_iff₀ hW_pos).mp ho1).le
    have hb2 := ((div_lt_iff₀ hW_pos).mp ho2).le
    have hdisc_strong :
        (pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ)) *
          twinSieveScale twinPrimeConstantC2 N ≤
        pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom *
          twinSieveScale twinPrimeConstantC2 N := by
      have : pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ) ≤
          pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom := by linarith only [hdisc_ge]
      exact mul_le_mul_of_nonneg_right this hW_nn
    have hnet_w :
        (15 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N <
          ((pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ)) + (82 / 1000 : ℝ) -
            (4 / ((485 / 1000 : ℝ) - (1 / 1000 : ℝ))) *
              (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
            twinSieveScale twinPrimeConstantC2 N :=
      mul_lt_mul_of_pos_right hnet_pos hW_pos
    have h484_eq :
        (4 / ((485 / 1000 : ℝ) - (1 / 1000 : ℝ))) = 2 * (2 / (484 / 1000 : ℝ)) := by norm_num
    rw [h484_eq] at hnet_w
    linarith only [hsieve, hiw_main, hdisc_strong, hT_hi, hliouv, hb1, hb2, hnet_w, hW_nn]
  exact (hfreq.and_eventually hev_all).mono fun _ ⟨hN, hi⟩ => hi hN

/-- **Fixed-`ε_P` Discretization-Sound Primary `TwinPrimeConjecture` Master Theorem (`O(ε_P)`
Main-Term Loss Absorbed, Automatic `(ε_P, m₀, K_geom)` Selection)**:
At any fixed `ε_P > 0`, Iwaniec–Lichtman's parity-coupled geometric-slab weights
(`iwaniecBaseLowerWeight`, `iwaniecCollarProductWeight`) incur an `O(ε_P) * W` main-term
discretization shift relative to `pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom * W` (from
dividing `D₀` and `D_col j` by `D_pre = ⌊N^{ε_P / 2}⌋₊`, rounding inner primes to `G(m + 1)`, and
truncating `< G(0)` primes at ratio `1 / (2 ε_P)`), which is constant in `N` rather than `o_N(W)`.
Given **any** fixed discretization loss constant `C_main ≥ 0`, this theorem automatically selects
`ε_P = min (1 / 5000) (10 / (1000 * (C_main + 1)))` and `(m₀, K_geom)` via
`exists_pascadiTheorem54_geometric_collar_indices`, absorbs `C_main * ε_P * W ≤ (10 / 1000) * W`
inside the `(12 / 1000) * W` net surplus (retaining `c₀ = 2 / 1000 > 0`), and requires only a
genuinely `o_N(W)` remainder `E_iwaniec_main` at that fixed `ε_P`. -/
theorem twinPrimeConjecture_at_39_200_of_iwaniecWellFactorable_epsPLoss_motohashiConvBV116_and_dyadicPrimeVariance
    {C_main C_BV C_ms C_var C_conv : ℝ}
    (hCmain : 0 ≤ C_main) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms)
    (hCvar : 0 ≤ C_var) (hCconv : 0 ≤ C_conv)
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (hregime : ∀ (ε_P : ℝ) (m₀ K_geom : ℕ),
      0 < ε_P → ε_P ≤ 1 / 5000 →
      1 ≤ m₀ → 1 ≤ K_geom →
      (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
      pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
      (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
      pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
      ∃ E_iwaniec_main : ℕ → ℝ,
        Tendsto (fun N : ℕ => |E_iwaniec_main N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (nhds 0) ∧
        Tendsto (fun N : ℕ =>
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let P := fun j => G (m₀ + j)
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D₀ := pascadiBaseLevel ε_P N
          let D_col := pascadiGeomCollarLevel ε_P m₀ N
          (|pascadiBaseSignedDiscrepancy D₀ z N
              (iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀)| +
            ∑ j ∈ Finset.range K_geom,
              |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
                (iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j))|) /
            twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0) ∧
        ∃ᶠ N : ℕ in Filter.atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let E₀ := R_scale (39 / 200) N
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let P := fun j => G (m₀ + j)
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D₀ := pascadiBaseLevel ε_P N
          let D_col := pascadiGeomCollarLevel ε_P m₀ N
          ((pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom - C_main * ε_P) *
              twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
            ((∑ d ∈ pascadiBaseSupport D₀,
                iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
              ∑ j ∈ Finset.range K_geom,
                ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
                  ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                    iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
                      (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
          weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
            C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
          (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
            bilinearR12DyadicPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
              C_var * (N : ℝ) ^ 2 /
                ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
          -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
            centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) :
    TwinPrimeConjecture := by
  let ε_P : ℝ := min (1 / 5000 : ℝ) (10 / (1000 * (C_main + 1)))
  have hεP_pos : 0 < ε_P := lt_min (by norm_num) (by positivity)
  have hεP_hi : ε_P ≤ 1 / 5000 := min_le_left _ _
  have hCmain_eps : C_main * ε_P ≤ 10 / 1000 := by
    have hle : ε_P ≤ 10 / (1000 * (C_main + 1)) := min_le_right _ _
    have hden_pos : 0 < 1000 * (C_main + 1) := by positivity
    calc C_main * ε_P
        ≤ C_main * (10 / (1000 * (C_main + 1))) := mul_le_mul_of_nonneg_left hle hCmain
      _ ≤ (C_main + 1) * (10 / (1000 * (C_main + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCmain]) (by positivity)
      _ = 10 / 1000 := by field_simp [hden_pos.ne']
  rcases exists_pascadiTheorem54_geometric_collar_indices hεP_pos
    (hεP_hi.trans (by norm_num : (1 / 5000 : ℝ) ≤ 1 / 100)) with
    ⟨m₀, K_geom, hm₀_pos, hK, hm₀_lo, hm₀_hi, hK_lo, hK_hi⟩
  rcases hregime ε_P m₀ K_geom hεP_pos hεP_hi hm₀_pos hK hm₀_lo hm₀_hi hK_lo hK_hi with
    ⟨E_iwaniec_main, hoW_iwaniec_main, hoW_iwaniec_disc, hfreq⟩
  have hC₂ : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr_gap_R : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  have hdisc_ge := pascadiBuchstabDensity_sub_eighteen_epsP_le_geomDiscreteBuchstabDensity
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hnet_pos := pascadiSubBV484QuarterRoughNetBudget_with_liouvilleGain_gt_pos
    (θ_switch := (485 / 1000 : ℝ)) (ε := (1 / 1000 : ℝ)) (ε_P := ε_P)
    (by norm_num) (by norm_num) (by norm_num) hεP_pos.le hεP_hi
  have hev1 := hoW_iwaniec_main.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev2 := hoW_iwaniec_disc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := twinPrimeConstantC2)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev_all : ∀ᶠ N : ℕ in atTop,
      (let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let G := iwaniecGeomSlabEndpoint ε_P N
      let M_top := m₀ + K_geom
      let P := fun j => G (m₀ + j)
      let D_pre := iwaniecPreSieveLevel ε_P N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiGeomCollarLevel ε_P m₀ N
      ((pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom - C_main * ε_P) *
          twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_geom,
            ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j) (p₁ * c) *
                  pascadiTotientMainTerm z N (p₁ * c)) ∧
      weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
        bilinearR12DyadicPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
          C_var * (N : ℝ) ^ 2 /
            ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
      -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) →
      (2 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          ((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            liouvilleSign (p + 2) : ℤ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      eventually_iwaniecGeomSlab_and_preSieve_levels_valid
        hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi,
      (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
      hr_gap_R.eventually_ge_atTop 4,
      eventually_selbergTriprimeMainTerm_le_at_twinPrimeConstantC2,
      eventually_triprimeShortPrimeUncovered_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
      eventually_triprimeSubTopBoxes_triples_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn,
      eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiConvolutionBV
        hCconv hmoto116,
      eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
        (C₂ := twinPrimeConstantC2) (C_M2 := 2 * Real.sqrt C_conv) (ε₀ := (1 / 2000 : ℝ))
        1 (by norm_num : 41 ≤ 42) hC₂ (by positivity) (by norm_num),
      eventually_abs_centeredBilinearR12Discrepancy_lt_of_dyadicPrimeVariance
        (C₂ := twinPrimeConstantC2) (C_var := C_var) (ε₀ := (1 / 4000 : ℝ)) hC₂ hCvar (by norm_num),
      eventually_sum_siftedTwinCandidates_liouville_le_neg_82_div_1000_of_centeredBilinearR12_le
        hC₂ hCBV hCms M_BV hM_nn hM_ap hbv49,
      hev1, hev2]
      with N hN16
        ⟨_, hG_mono, hDpre_1, hG0_sq, hGm0_3, hz_le_PK, hD0_1, hD0_div_1, hGm0_sq, hcol_lvl⟩
        hz3 hr_gap_4 hsw_main htri_unc htri_sub hbv_pr hbv_boxes hdyad_imp hliouv_imp ho1 ho2
        ⟨hiw_main, hw2sq, hvarN, hregI0_lo⟩
    dsimp only at ho1 ho2 hsw_main hbv_pr hdyad_imp hliouv_imp hiw_main hw2sq hvarN hregI0_lo ⊢
    set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    set G := iwaniecGeomSlabEndpoint ε_P N
    set D_pre := iwaniecPreSieveLevel ε_P N
    set D₀ := pascadiBaseLevel ε_P N
    set D_col := pascadiGeomCollarLevel ε_P m₀ N
    set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
    set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
      unfold twinSieveScale; positivity
    have hW_nn : 0 ≤ twinSieveScale twinPrimeConstantC2 N := hW_pos.le
    have hcol_sq : ∀ j ∈ Finset.range K_geom,
        ∀ p₁ ∈ (Finset.Ico (G (m₀ + j)) (G (m₀ + (j + 1)))).filter Nat.Prime,
          p₁ ^ 2 ≤ D_col j / D_pre :=
      fun j hj p₁ hp₁ => (hcol_lvl j hj).2 p₁ hp₁
    have hsieve := siftedTwinCandidates_ge_of_pascadiGeom_iwaniecWeights
      (D := z) (N := N) G hG_mono (by omega : 2 ≤ z) hD0_1 hDpre_1 hG0_sq hD0_div_1
      hGm0_sq hGm0_3 hz_le_PK D_col hcol_sq
    have hR1 : 1 ≤ R_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 2425 / 10000))
    have hDs1 : 1 ≤ D_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 485 / 1000))
    have hRD : R_sw ^ 2 ≤ D_sw := by
      refine Nat.le_floor ?_
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      calc ((R_sw ^ 2 : ℕ) : ℝ) = (R_sw : ℝ) ^ 2 := by push_cast; ring
        _ ≤ ((N : ℝ) ^ (2425 / 10000 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hflR 2
        _ = (N : ℝ) ^ (485 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hRz : R_sw < z := by
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      have hflz := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hsp : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) :=
        Real.one_le_rpow hN1_r (by norm_num)
      have hgap : (R_sw : ℝ) + 2 ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
        rw [hsp]
        have hmul4 : 4 * (N : ℝ) ^ (2425 / 10000 : ℝ) ≤
            (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hr_gap_4 (Real.rpow_nonneg hN_pos.le _)
        linarith only [hflR, hr_ge1, hmul4]
      have hlt_r : (R_sw : ℝ) < (z : ℝ) := by dsimp [z] at hflz ⊢; linarith only [hgap, hflz]
      exact_mod_cast hlt_r
    have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
      (z := z) (D := z) (N := N) (by omega : 1 ≤ z) hDs1
      (selbergTriprimeLambda R_sw)
      (sum_Icc_selbergTriprimeLambda_nonneg hRD)
      (fun p hp hzp =>
        sum_Icc_selbergTriprimeLambda_ge_one_of_prime_gt hR1 hRD p hp (lt_trans hRz hzp))
    have hsw_rem :
        |(∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d *
              ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeDiscrepancy z N b d)| ≤
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbox_le : ∀ b ∈ triprimeTopBandBoxes z z N,
          |∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d| ≤
          maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b :=
        fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans (hbv_pr b hb)
      refine (Finset.sum_le_sum hbox_le).trans ?_
      push_cast at hbv_boxes
      linarith only [hbv_boxes]
    have hT_hi :
        ((siftedTriprimeShifts z z N).card : ℝ) ≤
          (2 / (484 / 1000 : ℝ)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale twinPrimeConstantC2 N +
          (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      have hrem1 := (le_abs_self _).trans hsw_rem
      dsimp [Dfn, z] at htri_sub ⊢
      linarith only [hT_dec, htri_unc, htri_sub, hsw_main, hrem1]
    have hbilin_hi :
        centeredBilinearR12Discrepancy twinPrimeConstantC2 z (R_scale (39 / 200) N) z N ≤
          (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans (hdyad_imp hvarN).le
    have hliouv := hliouv_imp ⟨hw2sq, hbilin_hi, hregI0_lo⟩
    have hb1 : E_iwaniec_main N ≤ (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans ((div_lt_iff₀ hW_pos).mp ho1).le
    have hb2 := ((div_lt_iff₀ hW_pos).mp ho2).le
    have hdisc_strong :
        (pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ) - 10 / 1000) *
          twinSieveScale twinPrimeConstantC2 N ≤
        (pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom - C_main * ε_P) *
          twinSieveScale twinPrimeConstantC2 N := by
      have : pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ) - 10 / 1000 ≤
          pascadiGeomDiscreteBuchstabDensity ε_P m₀ K_geom - C_main * ε_P := by
        linarith only [hdisc_ge, hCmain_eps]
      exact mul_le_mul_of_nonneg_right this hW_nn
    have hnet_w :
        (15 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N <
          ((pascadiBuchstabDensity (27 / 100 : ℝ) - 18 * ε_P - 4 * (1 / 1000 : ℝ)) + (82 / 1000 : ℝ) -
            (4 / ((485 / 1000 : ℝ) - (1 / 1000 : ℝ))) *
              (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
            twinSieveScale twinPrimeConstantC2 N :=
      mul_lt_mul_of_pos_right hnet_pos hW_pos
    have h484_eq :
        (4 / ((485 / 1000 : ℝ) - (1 / 1000 : ℝ))) = 2 * (2 / (484 / 1000 : ℝ)) := by norm_num
    rw [h484_eq] at hnet_w
    linarith only [hsieve, hiw_main, hdisc_strong, hT_hi, hliouv, hb1, hb2, hnet_w, hW_nn]
  exact (hfreq.and_eventually hev_all).mono fun _ ⟨hN, hi⟩ => hi hN

end TruthMines.TwinPrimeParityBarrier

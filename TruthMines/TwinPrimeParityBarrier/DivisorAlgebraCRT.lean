module

public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.TwinPrimeParityBarrier.LorentzProbedOneHitSieve

/-!
# Divisor-Sum Polynomial Ring Closure and Unconditional CRT Evaluation of Depth-2 Lorentz Probes

Evaluating recursive Lorentz probe trees `singleProbeTree m V` on genuine prime-blind divisor sums
`F(n) = tupleDivisorSum h 𝒟_F lam_F n`, `U(n) = tupleDivisorSum h 𝒟_U lam_U n`, and
`V(n) = tupleDivisorSum h 𝒟_V lam_V n` requires multiplying and taking linear combinations of
`tupleDivisorSum`s while tracking:
1. the exact coordinatewise-LCM divisor support (`lcmMulSupport`),
2. the product coordinate cap (`R_F * R_V^2` at depth `m = 2`, corresponding to total degree `6` in
   the squared cost `((1 + V^2) F - 2 V R)^2 + 2 (V F - V^2 R)^2 + (V^2 F)^2`), and
3. the explicit `ℓ¹` CRT progression remainder bound on `wheelWindow W b₀ N`.

This module establishes that `tupleDivisorSum` is closed under constants, linear combinations, and
pointwise products, and evaluates both Depth-1 (`singleProbeTree 1 V`) and Depth-2
(`singleProbeTree 2 V`) Lorentz costs unconditionally via `ordinaryBilinearForm`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Trivial Constant, Linear Combinations, and Coordinatewise-LCM Product Algebra -/

/-- Trivial all-ones divisor tuple `(1, 1, ..., 1)`. -/
def constTuple (k : ℕ) : Fin k → ℕ := fun _ => 1

lemma tupleDivisorSum_singleton_constTuple {k : ℕ} (h : Fin k → ℕ) (c : ℝ) (n : ℕ) :
    tupleDivisorSum h {constTuple k} (fun _ => c) n = c := by
  unfold tupleDivisorSum constTuple
  simp

/-- Coordinatewise least common multiple `(lcm (d₁ i) (d₂ i))_{i : Fin k}`. -/
def lcmTuple {k : ℕ} (d₁ d₂ : Fin k → ℕ) : Fin k → ℕ :=
  fun i => Nat.lcm (d₁ i) (d₂ i)

/-- Divisor-tuple support of the product of two `tupleDivisorSum`s. -/
def lcmMulSupport {k : ℕ} (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) : Finset (Fin k → ℕ) :=
  (𝒟₁ ×ˢ 𝒟₂).image (fun p => lcmTuple p.1 p.2)

/-- Aggregated coefficient at coordinatewise-LCM tuple `m` in the product of two divisor sums. -/
def lcmMulCoeff {k : ℕ} (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ))
    (lam₁ lam₂ : (Fin k → ℕ) → ℝ) (m : Fin k → ℕ) : ℝ :=
  ∑ p ∈ (𝒟₁ ×ˢ 𝒟₂).filter (fun p => lcmTuple p.1 p.2 = m), lam₁ p.1 * lam₂ p.2

/-- **Exact Multiplicative Closure of `tupleDivisorSum`**:
Pointwise for every `n : ℕ`, the product of two `tupleDivisorSum`s is an exact `tupleDivisorSum`
supported on `lcmMulSupport 𝒟₁ 𝒟₂` with coefficients `lcmMulCoeff`. -/
theorem tupleDivisorSum_mul_eq {k : ℕ} (h : Fin k → ℕ)
    (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) (lam₁ lam₂ : (Fin k → ℕ) → ℝ) (n : ℕ) :
    tupleDivisorSum h 𝒟₁ lam₁ n * tupleDivisorSum h 𝒟₂ lam₂ n =
      tupleDivisorSum h (lcmMulSupport 𝒟₁ 𝒟₂) (lcmMulCoeff 𝒟₁ 𝒟₂ lam₁ lam₂) n := by
  have hrhs : tupleDivisorSum h (lcmMulSupport 𝒟₁ 𝒟₂) (lcmMulCoeff 𝒟₁ 𝒟₂ lam₁ lam₂) n =
      ∑ p ∈ 𝒟₁ ×ˢ 𝒟₂,
        if (∀ i : Fin k, (lcmTuple p.1 p.2) i ∣ (n + h i)) then lam₁ p.1 * lam₂ p.2 else 0 := by
    unfold tupleDivisorSum lcmMulCoeff
    calc
      (∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂,
          if (∀ i, m i ∣ (n + h i)) then
            ∑ p ∈ (𝒟₁ ×ˢ 𝒟₂).filter (fun p => lcmTuple p.1 p.2 = m), lam₁ p.1 * lam₂ p.2
          else 0)
          = ∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂, ∑ p ∈ 𝒟₁ ×ˢ 𝒟₂,
              if lcmTuple p.1 p.2 = m then
                (if (∀ i, (lcmTuple p.1 p.2) i ∣ (n + h i)) then lam₁ p.1 * lam₂ p.2 else 0)
              else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_filter]
            by_cases hm : ∀ i, m i ∣ (n + h i)
            · rw [(ite_eq_left_of_eq_true _ _ (eq_true hm))]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : lcmTuple p.1 p.2 = m
              · subst hp; simp [hm]
              · simp [hp]
            · rw [(ite_eq_right_of_eq_false _ _ (eq_false hm))]
              symm
              refine Finset.sum_eq_zero fun p _ => ?_
              by_cases hp : lcmTuple p.1 p.2 = m
              · subst hp; simp [hm]
              · simp [hp]
      _ = ∑ p ∈ 𝒟₁ ×ˢ 𝒟₂, ∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂,
            if lcmTuple p.1 p.2 = m then
              (if (∀ i, (lcmTuple p.1 p.2) i ∣ (n + h i)) then lam₁ p.1 * lam₂ p.2 else 0)
            else 0 := Finset.sum_comm
      _ = ∑ p ∈ 𝒟₁ ×ˢ 𝒟₂,
            if (∀ i : Fin k, (lcmTuple p.1 p.2) i ∣ (n + h i)) then lam₁ p.1 * lam₂ p.2 else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hmem : lcmTuple p.1 p.2 ∈ lcmMulSupport 𝒟₁ 𝒟₂ :=
              Finset.mem_image_of_mem _ hp
            rw [Finset.sum_ite_eq, (ite_eq_left_of_eq_true _ _ (eq_true hmem))]
  rw [hrhs, Finset.sum_product]
  unfold tupleDivisorSum lcmTuple
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  by_cases h1 : ∀ i, d₁ i ∣ (n + h i)
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true h1))]
    by_cases h2 : ∀ i, d₂ i ∣ (n + h i)
    · have hl : ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i) := fun i => Nat.lcm_dvd (h1 i) (h2 i)
      rw [(ite_eq_left_of_eq_true _ _ (eq_true h2)), (ite_eq_left_of_eq_true _ _ (eq_true hl))]
    · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) := fun hl =>
        h2 fun i => dvd_trans (Nat.dvd_lcm_right _ _) (hl i)
      rw [(ite_eq_right_of_eq_false _ _ (eq_false h2)),
        (ite_eq_right_of_eq_false _ _ (eq_false hnl)), mul_zero]
  · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) := fun hl =>
      h1 fun i => dvd_trans (Nat.dvd_lcm_left _ _) (hl i)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false h1)),
      (ite_eq_right_of_eq_false _ _ (eq_false hnl)), zero_mul]

/-- `ℓ¹` submultiplicativity of `lcmMulCoeff`. -/
theorem sum_abs_lcmMulCoeff_le {k : ℕ} (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ))
    (lam₁ lam₂ : (Fin k → ℕ) → ℝ) :
    (∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂, |lcmMulCoeff 𝒟₁ 𝒟₂ lam₁ lam₂ m|) ≤
      (∑ d₁ ∈ 𝒟₁, |lam₁ d₁|) * (∑ d₂ ∈ 𝒟₂, |lam₂ d₂|) := by
  calc
    (∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂, |lcmMulCoeff 𝒟₁ 𝒟₂ lam₁ lam₂ m|)
        ≤ ∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂,
            ∑ p ∈ (𝒟₁ ×ˢ 𝒟₂).filter (fun p => lcmTuple p.1 p.2 = m),
              |lam₁ p.1| * |lam₂ p.2| := by
          refine Finset.sum_le_sum fun m _ => ?_
          unfold lcmMulCoeff
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [abs_mul]
    _ = ∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂, ∑ p ∈ 𝒟₁ ×ˢ 𝒟₂,
          if lcmTuple p.1 p.2 = m then |lam₁ p.1| * |lam₂ p.2| else 0 := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_filter _ _
    _ = ∑ p ∈ 𝒟₁ ×ˢ 𝒟₂, ∑ m ∈ lcmMulSupport 𝒟₁ 𝒟₂,
          if lcmTuple p.1 p.2 = m then |lam₁ p.1| * |lam₂ p.2| else 0 := Finset.sum_comm
    _ = ∑ p ∈ 𝒟₁ ×ˢ 𝒟₂, |lam₁ p.1| * |lam₂ p.2| := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmem : lcmTuple p.1 p.2 ∈ lcmMulSupport 𝒟₁ 𝒟₂ := Finset.mem_image_of_mem _ hp
          rw [Finset.sum_ite_eq, (ite_eq_left_of_eq_true _ _ (eq_true hmem))]
    _ = (∑ d₁ ∈ 𝒟₁, |lam₁ d₁|) * (∑ d₂ ∈ 𝒟₂, |lam₂ d₂|) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          dsimp
          exact (Finset.mul_sum _ _ _).symm

lemma lcmMulSupport_pos {k : ℕ} {𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)}
    (h1 : ∀ d ∈ 𝒟₁, ∀ i : Fin k, 1 ≤ d i) (h2 : ∀ d ∈ 𝒟₂, ∀ i : Fin k, 1 ≤ d i) :
    ∀ m ∈ lcmMulSupport 𝒟₁ 𝒟₂, ∀ i : Fin k, 1 ≤ m i := by
  intro m hm i
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  have ha := h1 p.1 hp1 i
  have hb := h2 p.2 hp2 i
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

lemma lcmMulSupport_coprime {k W : ℕ} {𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)}
    (h1 : ∀ d ∈ 𝒟₁, ∀ i : Fin k, Nat.Coprime W (d i))
    (h2 : ∀ d ∈ 𝒟₂, ∀ i : Fin k, Nat.Coprime W (d i)) :
    ∀ m ∈ lcmMulSupport 𝒟₁ 𝒟₂, ∀ i : Fin k, Nat.Coprime W (m i) := by
  intro m hm i
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  exact ((h1 p.1 hp1 i).mul_right (h2 p.2 hp2 i)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)

lemma lcmMulSupport_coord_le_mul {k R₁ R₂ : ℕ} {𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)}
    (h1 : ∀ d ∈ 𝒟₁, ∀ i : Fin k, d i ≤ R₁) (h2 : ∀ d ∈ 𝒟₂, ∀ i : Fin k, d i ≤ R₂) :
    ∀ m ∈ lcmMulSupport 𝒟₁ 𝒟₂, ∀ i : Fin k, m i ≤ R₁ * R₂ := by
  intro m hm i
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  dsimp [lcmTuple]
  by_cases h0 : p.1 i * p.2 i = 0
  · rcases Nat.mul_eq_zero.mp h0 with ha | hb
    · simp [ha]
    · simp [hb]
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.lcm_dvd_mul _ _)).trans
      (Nat.mul_le_mul (h1 p.1 hp1 i) (h2 p.2 hp2 i))

/-- Support of a linear combination `a * A₁ + b * A₂` of two `tupleDivisorSum`s. -/
def linCombSupport {k : ℕ} (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) : Finset (Fin k → ℕ) :=
  𝒟₁ ∪ 𝒟₂

/-- Coefficient function of `a * tupleDivisorSum h 𝒟₁ lam₁ + b * tupleDivisorSum h 𝒟₂ lam₂`. -/
def linCombCoeff {k : ℕ} (a b : ℝ) (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ))
    (lam₁ lam₂ : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  (if d ∈ 𝒟₁ then a * lam₁ d else 0) + (if d ∈ 𝒟₂ then b * lam₂ d else 0)

theorem tupleDivisorSum_linComb_eq {k : ℕ} (a b : ℝ) (h : Fin k → ℕ)
    (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) (lam₁ lam₂ : (Fin k → ℕ) → ℝ) (n : ℕ) :
    a * tupleDivisorSum h 𝒟₁ lam₁ n + b * tupleDivisorSum h 𝒟₂ lam₂ n =
      tupleDivisorSum h (linCombSupport 𝒟₁ 𝒟₂) (linCombCoeff a b 𝒟₁ 𝒟₂ lam₁ lam₂) n := by
  unfold tupleDivisorSum linCombSupport linCombCoeff
  have hterm : ∀ d : Fin k → ℕ,
      (if (∀ i, d i ∣ (n + h i)) then
        (if d ∈ 𝒟₁ then a * lam₁ d else 0) + (if d ∈ 𝒟₂ then b * lam₂ d else 0)
      else 0) =
      (if d ∈ 𝒟₁ then if (∀ i, d i ∣ (n + h i)) then a * lam₁ d else 0 else 0) +
      (if d ∈ 𝒟₂ then if (∀ i, d i ∣ (n + h i)) then b * lam₂ d else 0 else 0) := by
    intro d
    by_cases hdvd : ∀ i, d i ∣ (n + h i) <;> by_cases hd1 : d ∈ 𝒟₁ <;> by_cases hd2 : d ∈ 𝒟₂ <;>
      simp [hdvd, hd1, hd2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hsub : (𝒟₁ ∪ 𝒟₂).filter (fun d => d ∈ 𝒟₁) = 𝒟₁ := by
      ext d; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hsub]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hdvd : ∀ i, d i ∣ (n + h i) <;> simp [hdvd]
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hsub : (𝒟₁ ∪ 𝒟₂).filter (fun d => d ∈ 𝒟₂) = 𝒟₂ := by
      ext d; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hsub]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hdvd : ∀ i, d i ∣ (n + h i) <;> simp [hdvd]

theorem sum_abs_linCombCoeff_le {k : ℕ} (a b : ℝ) (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ))
    (lam₁ lam₂ : (Fin k → ℕ) → ℝ) :
    (∑ d ∈ linCombSupport 𝒟₁ 𝒟₂, |linCombCoeff a b 𝒟₁ 𝒟₂ lam₁ lam₂ d|) ≤
      |a| * (∑ d ∈ 𝒟₁, |lam₁ d|) + |b| * (∑ d ∈ 𝒟₂, |lam₂ d|) := by
  unfold linCombSupport linCombCoeff
  calc
    (∑ d ∈ 𝒟₁ ∪ 𝒟₂, |(if d ∈ 𝒟₁ then a * lam₁ d else 0) + (if d ∈ 𝒟₂ then b * lam₂ d else 0)|)
        ≤ ∑ d ∈ 𝒟₁ ∪ 𝒟₂,
            (|if d ∈ 𝒟₁ then a * lam₁ d else 0| + |if d ∈ 𝒟₂ then b * lam₂ d else 0|) :=
          Finset.sum_le_sum fun d _ => abs_add_le _ _
    _ = (∑ d ∈ 𝒟₁ ∪ 𝒟₂, if d ∈ 𝒟₁ then |a| * |lam₁ d| else 0) +
          (∑ d ∈ 𝒟₁ ∪ 𝒟₂, if d ∈ 𝒟₂ then |b| * |lam₂ d| else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hd1 : d ∈ 𝒟₁ <;> simp [hd1, abs_mul]
          · refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hd2 : d ∈ 𝒟₂ <;> simp [hd2, abs_mul]
    _ = |a| * (∑ d ∈ 𝒟₁, |lam₁ d|) + |b| * (∑ d ∈ 𝒟₂, |lam₂ d|) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          have h1 : (𝒟₁ ∪ 𝒟₂).filter (fun d => d ∈ 𝒟₁) = 𝒟₁ := by
            ext d; simp only [Finset.mem_filter, Finset.mem_union]; tauto
          have h2 : (𝒟₁ ∪ 𝒟₂).filter (fun d => d ∈ 𝒟₂) = 𝒟₂ := by
            ext d; simp only [Finset.mem_filter, Finset.mem_union]; tauto
          rw [h1, h2, ← Finset.mul_sum, ← Finset.mul_sum]

lemma linCombSupport_pos {k : ℕ} {𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)}
    (h1 : ∀ d ∈ 𝒟₁, ∀ i : Fin k, 1 ≤ d i) (h2 : ∀ d ∈ 𝒟₂, ∀ i : Fin k, 1 ≤ d i) :
    ∀ d ∈ linCombSupport 𝒟₁ 𝒟₂, ∀ i : Fin k, 1 ≤ d i := by
  intro d hd i
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · exact h1 d hd1 i
  · exact h2 d hd2 i

lemma linCombSupport_coprime {k W : ℕ} {𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)}
    (h1 : ∀ d ∈ 𝒟₁, ∀ i : Fin k, Nat.Coprime W (d i))
    (h2 : ∀ d ∈ 𝒟₂, ∀ i : Fin k, Nat.Coprime W (d i)) :
    ∀ d ∈ linCombSupport 𝒟₁ 𝒟₂, ∀ i : Fin k, Nat.Coprime W (d i) := by
  intro d hd i
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · exact h1 d hd1 i
  · exact h2 d hd2 i

lemma linCombSupport_coord_le_max {k R₁ R₂ : ℕ} {𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)}
    (h1 : ∀ d ∈ 𝒟₁, ∀ i : Fin k, d i ≤ R₁) (h2 : ∀ d ∈ 𝒟₂, ∀ i : Fin k, d i ≤ R₂) :
    ∀ d ∈ linCombSupport 𝒟₁ 𝒟₂, ∀ i : Fin k, d i ≤ max R₁ R₂ := by
  intro d hd i
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · exact (h1 d hd1 i).trans (le_max_left _ _)
  · exact (h2 d hd2 i).trans (le_max_right _ _)

/-! ### Part 2: Exact Depth-2 `singleProbeTree 2 V` CRT Form & Explicit Degree-6 Error Bound -/

/-- Bundles a prime-blind divisor-sum representation `(𝒟, lam)` for polynomial probe composition. -/
structure DivisorExpr (k : ℕ) where
  supp : Finset (Fin k → ℕ)
  coeff : (Fin k → ℕ) → ℝ

namespace DivisorExpr

def eval {k : ℕ} (h : Fin k → ℕ) (E : DivisorExpr k) (n : ℕ) : ℝ :=
  tupleDivisorSum h E.supp E.coeff n

def l1Norm {k : ℕ} (E : DivisorExpr k) : ℝ :=
  ∑ d ∈ E.supp, |E.coeff d|

def const {k : ℕ} (c : ℝ) : DivisorExpr k :=
  ⟨{constTuple k}, fun _ => c⟩

def mul {k : ℕ} (E₁ E₂ : DivisorExpr k) : DivisorExpr k :=
  ⟨lcmMulSupport E₁.supp E₂.supp, lcmMulCoeff E₁.supp E₂.supp E₁.coeff E₂.coeff⟩

def linComb {k : ℕ} (a b : ℝ) (E₁ E₂ : DivisorExpr k) : DivisorExpr k :=
  ⟨linCombSupport E₁.supp E₂.supp, linCombCoeff a b E₁.supp E₂.supp E₁.coeff E₂.coeff⟩

lemma eval_const {k : ℕ} (h : Fin k → ℕ) (c : ℝ) (n : ℕ) :
    (const c).eval h n = c :=
  tupleDivisorSum_singleton_constTuple h c n

lemma eval_mul {k : ℕ} (h : Fin k → ℕ) (E₁ E₂ : DivisorExpr k) (n : ℕ) :
    (mul E₁ E₂).eval h n = E₁.eval h n * E₂.eval h n :=
  (tupleDivisorSum_mul_eq h E₁.supp E₂.supp E₁.coeff E₂.coeff n).symm

lemma eval_linComb {k : ℕ} (a b : ℝ) (h : Fin k → ℕ) (E₁ E₂ : DivisorExpr k) (n : ℕ) :
    (linComb a b E₁ E₂).eval h n = a * E₁.eval h n + b * E₂.eval h n :=
  (tupleDivisorSum_linComb_eq a b h E₁.supp E₂.supp E₁.coeff E₂.coeff n).symm

lemma l1Norm_nonneg {k : ℕ} (E : DivisorExpr k) : 0 ≤ E.l1Norm :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Norm_const {k : ℕ} (c : ℝ) : (const (k := k) c).l1Norm = |c| := by
  unfold l1Norm const
  simp

lemma l1Norm_mul_le {k : ℕ} (E₁ E₂ : DivisorExpr k) :
    (mul E₁ E₂).l1Norm ≤ E₁.l1Norm * E₂.l1Norm :=
  sum_abs_lcmMulCoeff_le E₁.supp E₂.supp E₁.coeff E₂.coeff

lemma l1Norm_linComb_le {k : ℕ} (a b : ℝ) (E₁ E₂ : DivisorExpr k) :
    (linComb a b E₁ E₂).l1Norm ≤ |a| * E₁.l1Norm + |b| * E₂.l1Norm :=
  sum_abs_linCombCoeff_le a b E₁.supp E₂.supp E₁.coeff E₂.coeff

def WellFormed {k : ℕ} (W R : ℕ) (E : DivisorExpr k) : Prop :=
  (∀ d ∈ E.supp, ∀ i : Fin k, 1 ≤ d i) ∧
  (∀ d ∈ E.supp, ∀ i : Fin k, Nat.Coprime W (d i)) ∧
  (∀ d ∈ E.supp, ∀ i : Fin k, d i ≤ R)

lemma wellFormed_const {k : ℕ} (W : ℕ) (c : ℝ) :
    WellFormed W 1 (const (k := k) c) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro d hd i; simp only [const, Finset.mem_singleton] at hd; subst hd; simp [constTuple])

lemma wellFormed_mul {k W R₁ R₂ : ℕ} {E₁ E₂ : DivisorExpr k}
    (h1 : WellFormed W R₁ E₁) (h2 : WellFormed W R₂ E₂) :
    WellFormed W (R₁ * R₂) (mul E₁ E₂) :=
  ⟨lcmMulSupport_pos h1.1 h2.1, lcmMulSupport_coprime h1.2.1 h2.2.1,
    lcmMulSupport_coord_le_mul h1.2.2 h2.2.2⟩

lemma wellFormed_linComb {k W R₁ R₂ : ℕ} (a b : ℝ) {E₁ E₂ : DivisorExpr k}
    (h1 : WellFormed W R₁ E₁) (h2 : WellFormed W R₂ E₂) :
    WellFormed W (max R₁ R₂) (linComb a b E₁ E₂) :=
  ⟨linCombSupport_pos h1.1 h2.1, linCombSupport_coprime h1.2.1 h2.2.1,
    linCombSupport_coord_le_max h1.2.2 h2.2.2⟩

lemma wellFormed_mono {k W R₁ R₂ : ℕ} {E : DivisorExpr k}
    (hwf : WellFormed W R₁ E) (hle : R₁ ≤ R₂) : WellFormed W R₂ E :=
  ⟨hwf.1, hwf.2.1, fun d hd i => (hwf.2.2 d hd i).trans hle⟩

/-- `tupleLcm (constTuple k) = 1` for every tuple dimension `k`. -/
lemma tupleLcm_constTuple (k : ℕ) : tupleLcm (constTuple k) = 1 :=
  Nat.dvd_one.mp (tupleLcm_dvd (constTuple k) fun _ => dvd_refl 1)

/-- Dimension-free submultiplicativity of `tupleLcm` under coordinatewise `lcmTuple`:
`tupleLcm (lcmTuple d₁ d₂) ∣ tupleLcm d₁ * tupleLcm d₂` (no `^ k` blowup). -/
lemma tupleLcm_lcmTuple_dvd_mul {k : ℕ} (d₁ d₂ : Fin k → ℕ) :
    tupleLcm (lcmTuple d₁ d₂) ∣ tupleLcm d₁ * tupleLcm d₂ :=
  tupleLcm_dvd (lcmTuple d₁ d₂) fun i =>
    dvd_trans (Nat.lcm_dvd_mul (d₁ i) (d₂ i))
      (Nat.mul_dvd_mul (dvd_tupleLcm d₁ i) (dvd_tupleLcm d₂ i))

/-- Dimension-free `tupleLcm` product bound: `tupleLcm (lcmTuple d₁ d₂) ≤ tupleLcm d₁ * tupleLcm d₂`. -/
lemma tupleLcm_lcmTuple_le_mul {k : ℕ} {d₁ d₂ : Fin k → ℕ}
    (h1 : ∀ i : Fin k, 1 ≤ d₁ i) (h2 : ∀ i : Fin k, 1 ≤ d₂ i) :
    tupleLcm (lcmTuple d₁ d₂) ≤ tupleLcm d₁ * tupleLcm d₂ :=
  Nat.le_of_dvd (Nat.mul_pos (tupleLcm_pos d₁ h1) (tupleLcm_pos d₂ h2))
    (tupleLcm_lcmTuple_dvd_mul d₁ d₂)

/-- **Total-Modulus Well-Formedness (`tupleLcm d ≤ L`)**:
Tracks the *combined* CRT modulus `tupleLcm d = lcm_i (d i) ≤ L` (matching Selberg/Maynard–Tao
product-level budgets `∏_i d_i ≤ N^Y` without `L^k` coordinate-product inflation). -/
def TotalModulusWellFormed {k : ℕ} (W L : ℕ) (E : DivisorExpr k) : Prop :=
  (∀ d ∈ E.supp, ∀ i : Fin k, 1 ≤ d i) ∧
  (∀ d ∈ E.supp, ∀ i : Fin k, Nat.Coprime W (d i)) ∧
  (∀ d ∈ E.supp, tupleLcm d ≤ L)

lemma TotalModulusWellFormed.toWellFormed {k W L : ℕ} {E : DivisorExpr k}
    (hwf : TotalModulusWellFormed W L E) : WellFormed W L E :=
  ⟨hwf.1, hwf.2.1, fun d hd i =>
    (Nat.le_of_dvd (tupleLcm_pos d (hwf.1 d hd)) (dvd_tupleLcm d i)).trans (hwf.2.2 d hd)⟩

lemma totalModulusWellFormed_const {k : ℕ} (W : ℕ) (c : ℝ) :
    TotalModulusWellFormed W 1 (const (k := k) c) := by
  refine ⟨(wellFormed_const W c).1, (wellFormed_const W c).2.1, ?_⟩
  intro d hd
  simp only [const, Finset.mem_singleton] at hd
  subst hd
  rw [tupleLcm_constTuple]

lemma totalModulusWellFormed_mul {k W L₁ L₂ : ℕ} {E₁ E₂ : DivisorExpr k}
    (h1 : TotalModulusWellFormed W L₁ E₁) (h2 : TotalModulusWellFormed W L₂ E₂) :
    TotalModulusWellFormed W (L₁ * L₂) (mul E₁ E₂) := by
  refine ⟨lcmMulSupport_pos h1.1 h2.1, lcmMulSupport_coprime h1.2.1 h2.2.1, ?_⟩
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  exact (tupleLcm_lcmTuple_le_mul (h1.1 p.1 hp1) (h2.1 p.2 hp2)).trans
    (Nat.mul_le_mul (h1.2.2 p.1 hp1) (h2.2.2 p.2 hp2))

lemma totalModulusWellFormed_linComb {k W L₁ L₂ : ℕ} (a b : ℝ) {E₁ E₂ : DivisorExpr k}
    (h1 : TotalModulusWellFormed W L₁ E₁) (h2 : TotalModulusWellFormed W L₂ E₂) :
    TotalModulusWellFormed W (max L₁ L₂) (linComb a b E₁ E₂) := by
  refine ⟨linCombSupport_pos h1.1 h2.1, linCombSupport_coprime h1.2.1 h2.2.1, ?_⟩
  intro d hd
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · exact (h1.2.2 d hd1).trans (le_max_left _ _)
  · exact (h2.2.2 d hd2).trans (le_max_right _ _)

lemma totalModulusWellFormed_mono {k W L₁ L₂ : ℕ} {E : DivisorExpr k}
    (hwf : TotalModulusWellFormed W L₁ E) (hle : L₁ ≤ L₂) : TotalModulusWellFormed W L₂ E :=
  ⟨hwf.1, hwf.2.1, fun d hd => (hwf.2.2 d hd).trans hle⟩

/-- Combined CRT progression modulus bound `W * tupleLcm (lcmTuple d₁ d₂) ≤ W * (L ^ 2)` for every
pair `d₁, d₂ ∈ E.supp` in a `TotalModulusWellFormed W L E` expression. -/
lemma combinedModulus_le_of_totalModulusWellFormed {k W L : ℕ} {E : DivisorExpr k}
    (hwf : TotalModulusWellFormed W L E) {d₁ d₂ : Fin k → ℕ}
    (hd₁ : d₁ ∈ E.supp) (hd₂ : d₂ ∈ E.supp) :
    W * tupleLcm (lcmTuple d₁ d₂) ≤ W * (L ^ 2) := by
  rw [sq]
  exact Nat.mul_le_mul_left W
    ((tupleLcm_lcmTuple_le_mul (hwf.1 d₁ hd₁) (hwf.1 d₂ hd₂)).trans
      (Nat.mul_le_mul (hwf.2.2 d₁ hd₁) (hwf.2.2 d₂ hd₂)))

/-- Squared ordinary CRT bilinear form `ordinaryBilinearForm W b₀ h E.supp E.supp E.coeff E.coeff`. -/
noncomputable def ordinarySqForm {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ) (E : DivisorExpr k) : ℝ :=
  ordinaryBilinearForm W b₀ h E.supp E.supp E.coeff E.coeff

lemma abs_sum_wheelWindow_sq_sub_ordinarySqForm_le {k W R : ℕ} (hW : 1 ≤ W)
    (b₀ N : ℕ) (h : Fin k → ℕ) {E : DivisorExpr k} (hwf : WellFormed W R E) :
    |(∑ n ∈ wheelWindow W b₀ N, (E.eval h n) ^ 2) - (N : ℝ) * E.ordinarySqForm W b₀ h| ≤
      E.l1Norm ^ 2 := by
  simpa only [sq, eval, ordinarySqForm, l1Norm] using
    abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le
      hW b₀ N h E.supp E.supp E.coeff E.coeff hwf.1 hwf.1 hwf.2.1 hwf.2.1

end DivisorExpr

/-- The three `DivisorExpr` branches `A₁ = (1 + V^2) F - 2 V R`, `A₂ = V F - V^2 R`, `A₃ = V^2 F`
whose weighted sum of squares `A₁^2 + 2 A₂^2 + A₃^2` equals `lorentzTreeCost (singleProbeTree 2 V) F R`. -/
def depthTwoBranch1 {k : ℕ} (EF EU EV : DivisorExpr k) : DivisorExpr k :=
  let ER := DivisorExpr.linComb 1 (-1) EF EU
  let EV2 := DivisorExpr.mul EV EV
  DivisorExpr.linComb 1 (-2)
    (DivisorExpr.mul (DivisorExpr.linComb 1 1 (DivisorExpr.const 1) EV2) EF)
    (DivisorExpr.mul EV ER)

def depthTwoBranch2 {k : ℕ} (EF EU EV : DivisorExpr k) : DivisorExpr k :=
  let ER := DivisorExpr.linComb 1 (-1) EF EU
  let EV2 := DivisorExpr.mul EV EV
  DivisorExpr.linComb 1 (-1) (DivisorExpr.mul EV EF) (DivisorExpr.mul EV2 ER)

def depthTwoBranch3 {k : ℕ} (EF EV : DivisorExpr k) : DivisorExpr k :=
  DivisorExpr.mul (DivisorExpr.mul EV EV) EF

/-- **Prime-Free Ordinary CRT Form of Depth-2 `singleProbeTree 2 V`**:
Evaluates the asymptotic main coefficient of `lorentzTreeCost (singleProbeTree 2 V) F (F - U)` on
`wheelWindow W b₀ N` directly via `ordinaryBilinearForm` (independent of `N` and prime locations). -/
noncomputable def depthTwoOrdinaryLorentzForm {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ)
    (EF EU EV : DivisorExpr k) : ℝ :=
  (depthTwoBranch1 EF EU EV).ordinarySqForm W b₀ h +
    2 * (depthTwoBranch2 EF EU EV).ordinarySqForm W b₀ h +
    (depthTwoBranch3 EF EV).ordinarySqForm W b₀ h

/-- **Unconditional CRT Evaluation of Concrete Depth-2 Lorentz Probe Trees**:
For any prime-blind divisor sums `EF`, `EU` (coordinate cap `≤ R_F`) and short divisor probe `EV`
(coordinate cap `≤ R_V`, `1 ≤ R_V`), each branch of `singleProbeTree 2 V` has coordinate cap
`≤ R_F * R_V^2` (total squared product degree `6`) and the finite sum over `wheelWindow W b₀ N`
equals `N * depthTwoOrdinaryLorentzForm` within an explicit closed-form `ℓ¹` CRT remainder. -/
theorem abs_sum_wheelWindow_depthTwoLorentz_sub_main_le
    {k W R_F R_V : ℕ} (hW : 1 ≤ W) (hRF : 1 ≤ R_F) (hRV : 1 ≤ R_V)
    (b₀ N : ℕ) (h : Fin k → ℕ) (EF EU EV : DivisorExpr k)
    (hwF : DivisorExpr.WellFormed W R_F EF)
    (hwU : DivisorExpr.WellFormed W R_F EU)
    (hwV : DivisorExpr.WellFormed W R_V EV) :
    (DivisorExpr.WellFormed W (R_F * R_V ^ 2) (depthTwoBranch1 EF EU EV) ∧
      DivisorExpr.WellFormed W (R_F * R_V ^ 2) (depthTwoBranch2 EF EU EV) ∧
      DivisorExpr.WellFormed W (R_F * R_V ^ 2) (depthTwoBranch3 EF EV)) ∧
    |(∑ n ∈ wheelWindow W b₀ N,
        lorentzTreeCost (singleProbeTree 2 (EV.eval h n))
          (EF.eval h n) (EF.eval h n - EU.eval h n)) -
      (N : ℝ) * depthTwoOrdinaryLorentzForm W b₀ h EF EU EV| ≤
      ((1 + EV.l1Norm ^ 2) * EF.l1Norm + 2 * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 +
        2 * (EV.l1Norm * EF.l1Norm + EV.l1Norm ^ 2 * (EF.l1Norm + EU.l1Norm)) ^ 2 +
        (EV.l1Norm ^ 2 * EF.l1Norm) ^ 2 := by
  have hRV2 : 1 ≤ R_V ^ 2 := by rw [sq]; exact Nat.mul_pos hRV hRV
  have hRV_le_RV2 : R_V ≤ R_V ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right R_V hRV
  have hwR : DivisorExpr.WellFormed W R_F (DivisorExpr.linComb 1 (-1) EF EU) := by
    simpa [max_self] using DivisorExpr.wellFormed_linComb 1 (-1) hwF hwU
  have hwV2 : DivisorExpr.WellFormed W (R_V ^ 2) (DivisorExpr.mul EV EV) := by
    simpa [sq] using DivisorExpr.wellFormed_mul hwV hwV
  have hw1pV2 : DivisorExpr.WellFormed W (R_V ^ 2)
      (DivisorExpr.linComb 1 1 (DivisorExpr.const 1) (DivisorExpr.mul EV EV)) := by
    simpa [max_eq_right hRV2] using
      DivisorExpr.wellFormed_linComb 1 1 (DivisorExpr.wellFormed_const W 1) hwV2
  have hwB1 : DivisorExpr.WellFormed W (R_F * R_V ^ 2) (depthTwoBranch1 EF EU EV) := by
    unfold depthTwoBranch1
    have hL : DivisorExpr.WellFormed W (R_F * R_V ^ 2)
        (DivisorExpr.mul (DivisorExpr.linComb 1 1 (DivisorExpr.const 1) (DivisorExpr.mul EV EV)) EF) := by
      simpa [Nat.mul_comm] using DivisorExpr.wellFormed_mul hw1pV2 hwF
    have hR : DivisorExpr.WellFormed W (R_F * R_V ^ 2)
        (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)) :=
      DivisorExpr.wellFormed_mono
        (by simpa [Nat.mul_comm] using DivisorExpr.wellFormed_mul hwV hwR)
        (Nat.mul_le_mul_left R_F hRV_le_RV2)
    simpa [max_self] using DivisorExpr.wellFormed_linComb 1 (-2) hL hR
  have hwB2 : DivisorExpr.WellFormed W (R_F * R_V ^ 2) (depthTwoBranch2 EF EU EV) := by
    unfold depthTwoBranch2
    have hL : DivisorExpr.WellFormed W (R_F * R_V ^ 2) (DivisorExpr.mul EV EF) :=
      DivisorExpr.wellFormed_mono
        (by simpa [Nat.mul_comm] using DivisorExpr.wellFormed_mul hwV hwF)
        (Nat.mul_le_mul_left R_F hRV_le_RV2)
    have hR : DivisorExpr.WellFormed W (R_F * R_V ^ 2)
        (DivisorExpr.mul (DivisorExpr.mul EV EV) (DivisorExpr.linComb 1 (-1) EF EU)) := by
      simpa [Nat.mul_comm] using DivisorExpr.wellFormed_mul hwV2 hwR
    simpa [max_self] using DivisorExpr.wellFormed_linComb 1 (-1) hL hR
  have hwB3 : DivisorExpr.WellFormed W (R_F * R_V ^ 2) (depthTwoBranch3 EF EV) := by
    unfold depthTwoBranch3
    simpa [Nat.mul_comm] using DivisorExpr.wellFormed_mul hwV2 hwF
  have _ := hRF
  refine ⟨⟨hwB1, hwB2, hwB3⟩, ?_⟩
  have hpt : ∀ n : ℕ,
      lorentzTreeCost (singleProbeTree 2 (EV.eval h n))
        (EF.eval h n) (EF.eval h n - EU.eval h n) =
      ((depthTwoBranch1 EF EU EV).eval h n) ^ 2 +
        2 * ((depthTwoBranch2 EF EU EV).eval h n) ^ 2 +
        ((depthTwoBranch3 EF EV).eval h n) ^ 2 := by
    intro n
    rw [lorentzTreeCost_singleProbe_two_eq]
    simp only [depthTwoBranch1, depthTwoBranch2, depthTwoBranch3,
      DivisorExpr.eval_linComb, DivisorExpr.eval_mul, DivisorExpr.eval_const]
    ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold depthTwoOrdinaryLorentzForm
  have he1 := DivisorExpr.abs_sum_wheelWindow_sq_sub_ordinarySqForm_le hW b₀ N h hwB1
  have he2 := DivisorExpr.abs_sum_wheelWindow_sq_sub_ordinarySqForm_le hW b₀ N h hwB2
  have he3 := DivisorExpr.abs_sum_wheelWindow_sq_sub_ordinarySqForm_le hW b₀ N h hwB3
  have hl1_R : (DivisorExpr.linComb 1 (-1) EF EU).l1Norm ≤ EF.l1Norm + EU.l1Norm := by
    have := DivisorExpr.l1Norm_linComb_le 1 (-1) EF EU
    norm_num at this; exact this
  have hl1_V2 : (DivisorExpr.mul EV EV).l1Norm ≤ EV.l1Norm ^ 2 := by
    simpa [sq] using DivisorExpr.l1Norm_mul_le EV EV
  have hl1_1pV2 : (DivisorExpr.linComb 1 1 (DivisorExpr.const 1) (DivisorExpr.mul EV EV)).l1Norm ≤
      1 + EV.l1Norm ^ 2 := by
    have h1 := DivisorExpr.l1Norm_linComb_le 1 1 (DivisorExpr.const (k := k) 1) (DivisorExpr.mul EV EV)
    rw [DivisorExpr.l1Norm_const] at h1
    norm_num at h1
    linarith
  have hl1_B1 : (depthTwoBranch1 EF EU EV).l1Norm ≤
      (1 + EV.l1Norm ^ 2) * EF.l1Norm + 2 * EV.l1Norm * (EF.l1Norm + EU.l1Norm) := by
    unfold depthTwoBranch1
    have h1 := DivisorExpr.l1Norm_linComb_le 1 (-2)
      (DivisorExpr.mul (DivisorExpr.linComb 1 1 (DivisorExpr.const 1) (DivisorExpr.mul EV EV)) EF)
      (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU))
    have hm1 := (DivisorExpr.l1Norm_mul_le _ EF).trans
      (mul_le_mul_of_nonneg_right hl1_1pV2 EF.l1Norm_nonneg)
    have hm2 := (DivisorExpr.l1Norm_mul_le EV _).trans
      (mul_le_mul_of_nonneg_left hl1_R EV.l1Norm_nonneg)
    norm_num at h1
    linarith
  have hl1_B2 : (depthTwoBranch2 EF EU EV).l1Norm ≤
      EV.l1Norm * EF.l1Norm + EV.l1Norm ^ 2 * (EF.l1Norm + EU.l1Norm) := by
    unfold depthTwoBranch2
    have h1 := DivisorExpr.l1Norm_linComb_le 1 (-1)
      (DivisorExpr.mul EV EF)
      (DivisorExpr.mul (DivisorExpr.mul EV EV) (DivisorExpr.linComb 1 (-1) EF EU))
    have hm1 := DivisorExpr.l1Norm_mul_le EV EF
    have hm2 := (DivisorExpr.l1Norm_mul_le (DivisorExpr.mul EV EV) _).trans
      (mul_le_mul hl1_V2 hl1_R (DivisorExpr.l1Norm_nonneg _) (sq_nonneg _))
    norm_num at h1
    linarith
  have hl1_B3 : (depthTwoBranch3 EF EV).l1Norm ≤ EV.l1Norm ^ 2 * EF.l1Norm := by
    unfold depthTwoBranch3
    exact (DivisorExpr.l1Norm_mul_le _ EF).trans
      (mul_le_mul_of_nonneg_right hl1_V2 EF.l1Norm_nonneg)
  have hsq1 : (depthTwoBranch1 EF EU EV).l1Norm ^ 2 ≤
      ((1 + EV.l1Norm ^ 2) * EF.l1Norm + 2 * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 :=
    pow_le_pow_left₀ (DivisorExpr.l1Norm_nonneg _) hl1_B1 2
  have hsq2 : (depthTwoBranch2 EF EU EV).l1Norm ^ 2 ≤
      (EV.l1Norm * EF.l1Norm + EV.l1Norm ^ 2 * (EF.l1Norm + EU.l1Norm)) ^ 2 :=
    pow_le_pow_left₀ (DivisorExpr.l1Norm_nonneg _) hl1_B2 2
  have hsq3 : (depthTwoBranch3 EF EV).l1Norm ^ 2 ≤ (EV.l1Norm ^ 2 * EF.l1Norm) ^ 2 :=
    pow_le_pow_left₀ (DivisorExpr.l1Norm_nonneg _) hl1_B3 2
  have hsplit : ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch1 EF EU EV).eval h x ^ 2) +
        2 * (∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch2 EF EU EV).eval h x ^ 2) +
        (∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch3 EF EV).eval h x ^ 2)) -
      (N : ℝ) * ((depthTwoBranch1 EF EU EV).ordinarySqForm W b₀ h +
        2 * (depthTwoBranch2 EF EU EV).ordinarySqForm W b₀ h +
        (depthTwoBranch3 EF EV).ordinarySqForm W b₀ h) =
      ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch1 EF EU EV).eval h x ^ 2) -
          (N : ℝ) * (depthTwoBranch1 EF EU EV).ordinarySqForm W b₀ h) +
        2 * ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch2 EF EU EV).eval h x ^ 2) -
          (N : ℝ) * (depthTwoBranch2 EF EU EV).ordinarySqForm W b₀ h) +
        ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch3 EF EV).eval h x ^ 2) -
          (N : ℝ) * (depthTwoBranch3 EF EV).ordinarySqForm W b₀ h) := by ring
  rw [hsplit]
  have htri1 := abs_add_le
    (((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch1 EF EU EV).eval h x ^ 2) -
        (N : ℝ) * (depthTwoBranch1 EF EU EV).ordinarySqForm W b₀ h) +
      2 * ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch2 EF EU EV).eval h x ^ 2) -
        (N : ℝ) * (depthTwoBranch2 EF EU EV).ordinarySqForm W b₀ h))
    ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch3 EF EV).eval h x ^ 2) -
      (N : ℝ) * (depthTwoBranch3 EF EV).ordinarySqForm W b₀ h)
  have htri2 := abs_add_le
    ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch1 EF EU EV).eval h x ^ 2) -
      (N : ℝ) * (depthTwoBranch1 EF EU EV).ordinarySqForm W b₀ h)
    (2 * ((∑ x ∈ wheelWindow W b₀ N, (depthTwoBranch2 EF EU EV).eval h x ^ 2) -
      (N : ℝ) * (depthTwoBranch2 EF EU EV).ordinarySqForm W b₀ h))
  rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at htri2
  linarith

/-- **Dimension-Free Total-Modulus Cap for Depth-2 Lorentz Probe Branches**:
When `EF` and `EU` have total `tupleLcm ≤ L_F` and `EV` has total `tupleLcm ≤ L_V` (`1 ≤ L_V`),
every divisor tuple in `depthTwoBranch1`, `depthTwoBranch2`, and `depthTwoBranch3` has total
`tupleLcm ≤ L_F * L_V^2` (eliminating `k`-fold coordinate-cap exponentiation `(R_F * R_V^2)^k`). -/
theorem totalModulusWellFormed_depthTwoBranches
    {k W L_F L_V : ℕ} (hLV : 1 ≤ L_V) (EF EU EV : DivisorExpr k)
    (hwF : DivisorExpr.TotalModulusWellFormed W L_F EF)
    (hwU : DivisorExpr.TotalModulusWellFormed W L_F EU)
    (hwV : DivisorExpr.TotalModulusWellFormed W L_V EV) :
    DivisorExpr.TotalModulusWellFormed W (L_F * L_V ^ 2) (depthTwoBranch1 EF EU EV) ∧
      DivisorExpr.TotalModulusWellFormed W (L_F * L_V ^ 2) (depthTwoBranch2 EF EU EV) ∧
      DivisorExpr.TotalModulusWellFormed W (L_F * L_V ^ 2) (depthTwoBranch3 EF EV) := by
  have hLV2 : 1 ≤ L_V ^ 2 := by rw [sq]; exact Nat.mul_pos hLV hLV
  have hLV_le_LV2 : L_V ≤ L_V ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right L_V hLV
  have hwR : DivisorExpr.TotalModulusWellFormed W L_F (DivisorExpr.linComb 1 (-1) EF EU) := by
    simpa [max_self] using DivisorExpr.totalModulusWellFormed_linComb 1 (-1) hwF hwU
  have hwV2 : DivisorExpr.TotalModulusWellFormed W (L_V ^ 2) (DivisorExpr.mul EV EV) := by
    simpa [sq] using DivisorExpr.totalModulusWellFormed_mul hwV hwV
  have hw1pV2 : DivisorExpr.TotalModulusWellFormed W (L_V ^ 2)
      (DivisorExpr.linComb 1 1 (DivisorExpr.const 1) (DivisorExpr.mul EV EV)) := by
    simpa [max_eq_right hLV2] using
      DivisorExpr.totalModulusWellFormed_linComb 1 1
        (DivisorExpr.totalModulusWellFormed_const W 1) hwV2
  refine ⟨?_, ?_, ?_⟩
  · unfold depthTwoBranch1
    have hL : DivisorExpr.TotalModulusWellFormed W (L_F * L_V ^ 2)
        (DivisorExpr.mul (DivisorExpr.linComb 1 1 (DivisorExpr.const 1) (DivisorExpr.mul EV EV)) EF) := by
      simpa [Nat.mul_comm] using DivisorExpr.totalModulusWellFormed_mul hw1pV2 hwF
    have hR : DivisorExpr.TotalModulusWellFormed W (L_F * L_V ^ 2)
        (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)) :=
      DivisorExpr.totalModulusWellFormed_mono
        (by simpa [Nat.mul_comm] using DivisorExpr.totalModulusWellFormed_mul hwV hwR)
        (Nat.mul_le_mul_left L_F hLV_le_LV2)
    simpa [max_self] using DivisorExpr.totalModulusWellFormed_linComb 1 (-2) hL hR
  · unfold depthTwoBranch2
    have hL : DivisorExpr.TotalModulusWellFormed W (L_F * L_V ^ 2) (DivisorExpr.mul EV EF) :=
      DivisorExpr.totalModulusWellFormed_mono
        (by simpa [Nat.mul_comm] using DivisorExpr.totalModulusWellFormed_mul hwV hwF)
        (Nat.mul_le_mul_left L_F hLV_le_LV2)
    have hR : DivisorExpr.TotalModulusWellFormed W (L_F * L_V ^ 2)
        (DivisorExpr.mul (DivisorExpr.mul EV EV) (DivisorExpr.linComb 1 (-1) EF EU)) := by
      simpa [Nat.mul_comm] using DivisorExpr.totalModulusWellFormed_mul hwV2 hwR
    simpa [max_self] using DivisorExpr.totalModulusWellFormed_linComb 1 (-1) hL hR
  · unfold depthTwoBranch3
    simpa [Nat.mul_comm] using DivisorExpr.totalModulusWellFormed_mul hwV2 hwF

/-- Archimedean slope-uniqueness lemma: if `|(N : ℝ) * a - (N : ℝ) * b| ≤ C` holds for every
`N : ℕ`, then `a = b`. -/
lemma eq_of_forall_nat_mul_abs_sub_le {a b C : ℝ}
    (h : ∀ N : ℕ, |(N : ℝ) * a - (N : ℝ) * b| ≤ C) : a = b := by
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let N : ℕ := ⌊max 0 C / |a - b|⌋₊ + 1
  have hN : max 0 C / |a - b| < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hmul : max 0 C < (N : ℝ) * |a - b| := (div_lt_iff₀ hpos).mp hN
  have hN_abs : |(N : ℝ) * a - (N : ℝ) * b| = (N : ℝ) * |a - b| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  have hle := h N
  rw [hN_abs] at hle
  linarith [le_max_right (0 : ℝ) C]

end TruthMines.TwinPrimeParityBarrier

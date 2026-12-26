module

public import TruthMines.Results.HybridDensity.Statement
public import TruthMines.Results.HybridDensity.Weight

/-! # The weighted prime-power mass on logarithmic intervals -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Finset

variable {d : ℕ} {F : Family d} {A h R : ℝ}

theorem mass_nonneg (F : Family d) (p k : ℕ) : 0 ≤ mass F p k := by
  unfold mass
  positivity

theorem log_prime_pow_pos {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    0 < Real.log ((p : ℝ) ^ k) :=
  Real.log_pos (one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by omega))

theorem PrimeBound.single (hF : PrimeBound F A) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    mass F p k ≤ A := by
  have hl := log_prime_pow_pos hp hk
  have hs := hF _ hl {(p,k)} (by simp [hp,hk])
  simpa only [sum_singleton, mul_le_mul_iff_left₀ hl] using hs

def weightedMass (F : Family d) (h : ℝ) (i : ℕ × ℕ) : ℝ :=
  mass F i.1 i.2 * localWeight h i.1

theorem weightedMass_nonneg (F : Family d) (hh : 0 < h) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ weightedMass F h (p,k) :=
  mul_nonneg (mass_nonneg _ _ _) (localWeight_pos hh hp).le

theorem PrimeBound.dyadic (hF : PrimeBound F A) (hA : 0 ≤ A) (hh : 0 < h) (n : ℕ)
    (hR : 0 < R) (hn : h * R ≤ 2 ^ n) (S : Finset (ℕ × ℕ))
    (hS : ∀ i ∈ S, i.1.Prime ∧ 1 ≤ i.2 ∧ Real.log ((i.1 : ℝ) ^ i.2) ≤ R) :
    (∑ i ∈ S, weightedMass F h i) ≤ A * (1 + 2 * n) := by
  induction n generalizing R S with
  | zero =>
    have he := hF R hR S hS
    rw [pow_zero] at hn
    calc
      _ ≤ h * ∑ i ∈ S, mass F i.1 i.2 * Real.log ((i.1 : ℝ) ^ i.2) := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hp,hk,_⟩ := hS i hi
        rw [weightedMass, mul_left_comm h]
        apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _ _)
        refine (localWeight_le h _).trans ?_
        rw [Real.log_pow]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hp.pos))
            (by exact_mod_cast hk)) hh.le
      _ ≤ h * (A * R) := by gcongr
      _ ≤ _ := by push_cast; nlinarith [mul_le_mul_of_nonneg_left hn hA]
  | succ n ih =>
    let P := fun i : ℕ × ℕ => Real.log ((i.1 : ℝ) ^ i.2) ≤ R/2
    have hn' : h * (R/2) ≤ 2 ^ n := by rw [pow_succ] at hn; linarith
    have hl := ih (half_pos hR) hn' (S.filter P) (by
      intro i hi
      obtain ⟨hm,hd⟩ := mem_filter.mp hi
      exact ⟨(hS i hm).1,(hS i hm).2.1,hd⟩)
    let U := S.filter (fun i => ¬ P i)
    have he := hF _ hR U (fun i hi => hS i (mem_filter.mp hi).1)
    have hu : (∑ i ∈ U, weightedMass F h i) ≤ 2 * A := by
      apply le_of_mul_le_mul_right _ (half_pos hR)
      rw [sum_mul]
      calc
        _ ≤ ∑ i ∈ U, mass F i.1 i.2 * Real.log ((i.1 : ℝ) ^ i.2) := by
          refine sum_le_sum fun i hi => ?_
          have hm : R/2 ≤ Real.log ((i.1 : ℝ) ^ i.2) := le_of_not_ge (mem_filter.mp hi).2
          rw [weightedMass, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (half_pos hR).le (localWeight_le_one h i.1)).trans hm)
              (mass_nonneg _ _ _)
        _ ≤ A * R := he
        _ = _ := by ring
    rw [← sum_filter_add_sum_filter_not S P]
    refine (add_le_add hl hu).trans ?_
    push_cast
    exact le_of_eq (by ring)

end TruthMines.Results.HybridDensity.LogFree

module

public import TruthMines.Results.LocalCurvatureSpectrum.Statement
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public noncomputable section

namespace TruthMines.Results.LocalCurvatureSpectrum

open Finset

/-- Complete homogeneous coefficients of a finite sequence of real
rates, expressed by their exact geometric convolution. -/
def homogeneous : List ℝ → ℕ → ℝ
  | [] => fun i => if i=0 then 1 else 0
  | r::rs => fun i => ∑ j∈range (i+1), r^j*homogeneous rs (i-j)

@[simp] theorem homogeneous_zero (rs : List ℝ) : homogeneous rs 0=1 := by
  induction rs with
  | nil => simp [homogeneous]
  | cons r rs ih => simp [homogeneous,ih]

theorem homogeneous_nonneg (rs : List ℝ) (hr : ∀ r∈rs, 1 ≤ r) (i : ℕ) :
    0 ≤ homogeneous rs i := by
  induction rs generalizing i with
  | nil => by_cases hi : i=0 <;> simp [homogeneous,hi]
  | cons r rs ih =>
    rw [homogeneous]
    apply sum_nonneg
    intro j _
    exact mul_nonneg (pow_nonneg (by linarith [hr r List.mem_cons_self]) _)
      (ih (fun t ht => hr t (List.mem_cons_of_mem _ ht)) (i-j))

/-- Strip one geometric convolution at consecutive coefficient indices. -/
theorem homogeneous_succ (r : ℝ) (rs : List ℝ) (i : ℕ) :
    homogeneous (r::rs) (i+1)=r*homogeneous (r::rs) i+homogeneous rs (i+1) := by
  change (∑ j∈range (i+1+1), r^j*homogeneous rs (i+1-j)) =
    r*(∑ j∈range (i+1), r^j*homogeneous rs (i-j))+homogeneous rs (i+1)
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero,one_mul,Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ,Nat.add_sub_add_right]
  ring

theorem homogeneous_single (r : ℝ) (i : ℕ) : homogeneous [r] i=r^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [homogeneous_succ,ih]
    change r*r^i+(if i+1=0 then 1 else 0)=_
    rw [if_neg (by omega),add_zero,pow_succ]
    ring

theorem homogeneous_pos (rs : List ℝ) (hr : ∀ r∈rs, 1 ≤ r) (hn : rs≠[]) (i : ℕ) :
    0 < homogeneous rs i := by
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one (hr r List.mem_cons_self)
  have hrs : ∀ t∈rs,1 ≤ t := fun t ht => hr t (List.mem_cons_of_mem _ ht)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [homogeneous_succ]
    exact add_pos_of_pos_of_nonneg (mul_pos hr' ih) (homogeneous_nonneg rs hrs _)

theorem homogeneous_mono (rs : List ℝ) (hr : ∀ r∈rs, 1 ≤ r) (hn : rs≠[]) :
    Monotone (homogeneous rs) := by
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil hn
  refine monotone_nat_of_le_succ fun i => ?_
  rw [homogeneous_succ]
  have h1 := mul_le_mul_of_nonneg_right (hr r List.mem_cons_self)
    (homogeneous_nonneg (r::rs) hr i)
  have h2 := homogeneous_nonneg rs (fun t ht => hr t (List.mem_cons_of_mem _ ht)) (i+1)
  simpa only [one_mul] using h1.trans (le_add_of_nonneg_right h2)

/-- Increase any one exponent of a homogeneous monomial, and count
possible predecessors. This inequality is independent of the maximum
rate. A direct double induction needs no multi-index enumeration. -/
theorem homogeneous_count (rs : List ℝ) (hr : ∀ r∈rs, 1 ≤ r) (i : ℕ) :
    (rs.length:ℝ)*homogeneous rs i ≤ ((i+1:ℕ):ℝ)*homogeneous rs (i+1) := by
  induction rs generalizing i with
  | nil =>
    simp [homogeneous]
  | cons r rs ih =>
    have hR : 1 ≤ r := hr r List.mem_cons_self
    have hR0 : 0 ≤ r := by linarith
    have hrs : ∀ t∈rs,1 ≤ t := fun t ht => hr t (List.mem_cons_of_mem _ ht)
    induction i with
    | zero =>
      have h := ih hrs 0
      simp only [homogeneous_zero,Nat.zero_add,Nat.cast_one,mul_one,one_mul] at h
      simp only [List.length_cons,Nat.cast_succ,homogeneous_zero,Nat.zero_add,
        Nat.cast_zero,zero_add,Nat.cast_one,mul_one,one_mul]
      rw [homogeneous_succ,homogeneous_zero,mul_one]
      linarith
    | succ i hi =>
      have htail := ih hrs (i+1)
      have hprev := mul_le_mul_of_nonneg_left hi hR0
      have hmono : homogeneous rs (i+1) ≤ r*homogeneous (r::rs) (i+1) := by
        have h₁ : homogeneous rs (i+1) ≤ homogeneous (r::rs) (i+1) := by
          rw [homogeneous_succ]
          exact le_add_of_nonneg_left
            (mul_nonneg hR0 (homogeneous_nonneg (r::rs) hr _))
        exact h₁.trans (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hR (homogeneous_nonneg (r::rs) hr (i+1)))
      simp only [List.length_cons,Nat.cast_succ,Nat.cast_add,Nat.cast_one] at hi hprev htail ⊢
      have he₁ := homogeneous_succ r rs i
      have he₂ := homogeneous_succ r rs (i+1)
      calc
        _ = r*((↑rs.length+1)*homogeneous (r::rs) i) +
            ↑rs.length*homogeneous rs (i+1)+homogeneous rs (i+1) := by
          rw [he₁]; ring
        _ ≤ r*((↑i+1)*homogeneous (r::rs) (i+1)) +
            (↑i+1+1)*homogeneous rs (i+1+1)+r*homogeneous (r::rs) (i+1) := by
          exact add_le_add (add_le_add hprev htail) hmono
        _ = _ := by rw [he₂]; ring

end TruthMines.Results.LocalCurvatureSpectrum

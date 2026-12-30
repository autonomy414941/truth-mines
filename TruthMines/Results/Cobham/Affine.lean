module

public import TruthMines.Results.Cobham.Statement
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.ShiftSpace

/-!
# Affine codings of finite words

Letter a acts by z ↦ t(a) + r(a) z. Concatenation is composition,
and the two coefficients have logarithmic height linear in the length.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham.Affine

open Core.NumberTheory Arith Filter Finset

variable {A K : Type} [Field K] (r t : A → K)

/-- Linear coefficient of a composition. -/
def factor (l : List A) : K := (l.map r).prod

/-- Constant coefficient of a composition. -/
def value : List A → K
  | [] => 0
  | a :: l => t a + r a * value l

theorem value_append (l l' : List A) :
    value r t (l ++ l') = value r t l + factor r l * value r t l' := by
  induction l with
  | nil => simp [value,factor]
  | cons a l ih =>
    rw [List.cons_append,value,value,ih]
    simp only [factor,List.map_cons,List.prod_cons]
    ring

/-- Term of the infinite affine coding at index i. -/
theorem value_prefix (l : List A) (u v : ℕ → K)
    (hu : ∀ i (h : i < l.length), r l[i] = u i)
    (hv : ∀ i (h : i < l.length), t l[i] = v i) :
    value r t l = ∑ i ∈ range l.length, term u v i := by
  induction l generalizing u v with
  | nil => simp [value]
  | cons a l ih =>
    have h₀ : r a = u 0 := hu 0 (by simp)
    have h₁ : t a = v 0 := hv 0 (by simp)
    rw [value,ih (fun i => u (i+1)) (fun i => v (i+1))
      (fun i h => hu (i+1) (by simpa)) (fun i h => hv (i+1) (by simpa))]
    rw [h₀,h₁,List.length_cons,sum_range_succ',add_comm]
    congr 1
    · rw [mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold term
      rw [prod_range_succ']
      ring
    · simp [term]

variable [Fintype A] [NumberField K]

theorem height_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List A,
    height (value r t l) ≤ C*l.length ∧ height (factor r l) ≤ C*l.length := by
  let c (a : A) := Real.log 2 + (height (t a) + height (r a))
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc (a : A) : 0 ≤ c a := add_nonneg hl (add_nonneg (height_nonneg _) (height_nonneg _))
  let C := ∑ a, c a
  refine ⟨C,sum_nonneg (fun a _ => hc a),fun l => ?_⟩
  induction l with
  | nil => simp [value,factor,height_zero,height_one]
  | cons a l ih =>
    have ha : Real.log 2 + (height (t a) + height (r a)) ≤ C :=
      single_le_sum (f := c) (fun a _ => hc a) (mem_univ _)
    rw [List.length_cons,Nat.cast_succ,value]
    constructor
    · apply (height_add_le ..).trans
      linarith only [ha,ih.1,height_mul_le (r a) (value r t l)]
    · have he : factor r (a :: l) = r a * factor r l := rfl
      rw [he]
      apply (height_mul_le ..).trans
      linarith only [ha,ih.2,hl,height_nonneg (t a)]

omit [Fintype A] in
theorem factor_ne_zero (hr : ∀ a, r a ≠ 0) (l : List A) : factor r l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons a l ih => exact mul_ne_zero (hr a) ih

theorem supported (hr : ∀ a, r a ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ∀ l : List A, v.abv (factor r l) = 1 := by
  filter_upwards [eventually_all.mpr fun a => Place.eventually_one (hr a)] with v hv l
  induction l with
  | nil => simp [factor]
  | cons a l ih =>
    change v.abv (r a * factor r l) = 1
    rw [map_mul,hv,ih,one_mul]

end TruthMines.Cobham.Affine

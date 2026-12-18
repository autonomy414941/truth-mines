module

public import TruthMines.VariableTrace.Selection

/-!
# Support geometry from the number of nondeterministic coordinates
-/

@[expose] public section

namespace TruthMines.VariableTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace PopulationTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

open scoped Classical

variable {P Q : Population n}

def marginal (P : Population n) (i : ℕ) := ∑ x ∈ words 2 n, P.mass x * digit x i

/-- Coordinates with neither outcome forced. Dependence is unrestricted. -/
def randomSites (n : ℕ) (s : ℕ → ℝ) :=
  (range n).filter fun i => 0 < s i ∧ s i < 1

def Few (P : Population n) (k : ℕ) := (randomSites n (marginal P)).card ≤ k

lemma digit_unit (x : Bits) (i : ℕ) : 0 ≤ digit x i ∧ digit x i ≤ 1 := by
  rcases digit_cases x i with he|he <;> simp [he]

lemma different (hx : x ∈ words 2 n) (hy : y ∈ words 2 n)
    (hx' : 0 < P.mass x) (hy' : 0 < P.mass y) (ha : digit x i = 1) (hb : digit y i = 0) :
    i ∈ randomSites n (marginal P) := by
  have hi : i < n := by
    by_contra! h
    have hc : x.length ≤ i := ((mem_words _ _).mp hx).le.trans h
    simp [digit,List.getElem?_eq_none hc] at ha
  refine mem_filter.mpr ⟨mem_range.mpr hi,?_,?_⟩
  · have hh := single_le_sum (s := words 2 n) (f := fun u => P.mass u * digit u i)
      (fun u _ => mul_nonneg (P.nonneg _) (digit_unit u i).1) hx
    rw [ha,mul_one] at hh
    exact hx'.trans_le hh
  have hh := single_le_sum (s := words 2 n) (f := fun u => P.mass u - P.mass u * digit u i)
    (fun u _ => sub_nonneg.mpr (mul_le_of_le_one_right (P.nonneg _) (digit_unit u i).2)) hy
  rw [hb,mul_zero,sub_zero,sum_sub_distrib,P.normalized] at hh
  exact sub_pos.mp (hy'.trans_le hh)

lemma support_face (hp : Few P k) :
    ∃ (I : Finset ℕ) (r : Bits), I ⊆ range n ∧ I.card ≤ k ∧ r ∈ words 2 n ∧
      ∀ x ∈ words 2 n, 0 < P.mass x → x ∈ face n I r := by
  obtain ⟨r,hr,hr'⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ words 2 n, P.mass x ≠ 0
    by rw [P.normalized]; norm_num)
  have hr'' := lt_of_le_of_ne (P.nonneg r) (Ne.symm hr')
  refine ⟨randomSites n (marginal P),r,filter_subset _ _,hp,hr,fun x hx hx' =>
    mem_filter.mpr ⟨hx,fun i hi => ?_⟩⟩
  rcases digit_cases x i with ha|ha <;> rcases digit_cases r i with hb|hb
  · exact ha.trans hb.symm
  · exact (hi (different hr hx hr'' hx' hb ha)).elim
  · exact (hi (different hx hr hx' hr'' ha hb)).elim
  exact ha.trans hb.symm

lemma few_sparse (hp : Few P k) : Sparse P (2^k) := by
  obtain ⟨I,r,_,hi,_,hs⟩ := support_face hp
  have hc := varies_card (filter_subset _ (words 2 n)) (face_varies n I r)
  apply le_trans _ (hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  exact card_le_card fun x hx => hs x (mem_filter.mp hx).1 (mem_filter.mp hx).2

def error (n : ℕ) (s t : ℕ → ℝ) := ∑ i ∈ range n, |s i - t i|

lemma error_le (P Q : Population n) : error n (marginal P) (marginal Q) ≤ 2*n*tv P Q := by
  trans ∑ _ ∈ range n, 2 * tv P Q
  · refine sum_le_sum fun i _ => ?_
    rw [marginal,marginal,← sum_sub_distrib,tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [← sub_mul,abs_mul,abs_of_nonneg (digit_unit x i).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (digit_unit x i).2
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end

end TruthMines.VariableTrace

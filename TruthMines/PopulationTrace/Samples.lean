module

public import TruthMines.PopulationTrace.Budget

/-!
# Empirical tables from independent traces and unrestricted fitting
-/

@[expose] public section

namespace TruthMines.PopulationTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

variable {P : Population n}

def empirical (n k m : ℕ) (u : List Bits) : Table n k :=
  fun q => total (feature q.val) u / (m:ℝ)

lemma table_tail (p : Parameter) (P : Population n) (k : ℕ) (hm : 0 < m)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 2) :
    prob (sample (channel p P) m) (fun u => ¬ Fits p P k δ (empirical n k m u)) ≤
      (queries n k).card * (2*exp (-(δ^2)*m/8)) := by
  let C := channel p P
  have hh := prob_union (sample C m) (queries n k)
    (fun q u => δ*m ≤ |total (feature q) u - m*C.E (feature q)|)
    (fun q _ => sample_tail C (feature_bounded q) hδ hδ' m)
  refine (prob_mono ?_).trans hh
  intro u _ hn
  by_contra! hu
  apply hn
  intro q
  rw [empirical,div_sub' (by positivity : (m:ℝ) ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < (m:ℝ)),div_le_iff₀ (by positivity)]
  simpa [C,mul_comm] using (hu q.val q.property).le

/-- A decoder may choose any feasible population, without any support constraint. -/
def Consistent (p : Parameter) (δ : ℝ) (D : Table n k → Population n) :=
  ∀ A, (∃ Q : Population n, Fits p Q k δ A) → Fits p (D A) k δ A

lemma consistent_exists (p : Parameter) (δ : ℝ) (n k : ℕ) :
    ∃ D : Table n k → Population n, Consistent p δ D := by
  classical
  refine ⟨fun A => if h : ∃ Q : Population n, Fits p Q k δ A then h.choose else default,
    fun A h => ?_⟩
  dsimp only
  rw [dite_eq_left h]
  exact h.choose_spec

lemma sample_budget (h : Plan p n R M S) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (61*expense M S)/ε^2 ∧
      (queries n (R*M)).card * (2*exp (-((ε*exp (-(20*expense M S)))^2)*m/8)) ≤
        exp (-(n:ℝ)) := by
  let A := expense M S
  let m := ⌈exp (60*A)/ε^2⌉₊
  have ha : S ≤ A := Budget.scale_le h
  have ha' : 1 ≤ A := h.one.trans ha
  have hu : 1 ≤ exp (60*A)/ε^2 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ hε.le hε').trans (one_le_exp_iff.mpr (by linarith))
  have hm : exp (60*A)/ε^2 ≤ m := Nat.le_ceil _
  have hm' : 0 < (m:ℝ) := zero_lt_one.trans_le (hu.trans hm)
  refine ⟨m,by exact_mod_cast hm',?_,?_⟩
  · have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp (60*A)/ε^2)
    refine hh.le.trans ?_
    have hb : 2*exp (60*A) ≤ exp (61*A) := times_exp (by linarith)
    exact (by rw [mul_div_assoc]; linarith : exp (60*A)/ε^2+1 ≤ 2*exp (60*A)/ε^2).trans
      (div_le_div_of_nonneg_right hb (sq_nonneg _))
  have he : exp (20*A) ≤ (ε*exp (-(20*A)))^2*m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    rw [mul_pow,← mul_div_assoc,show exp (-(20*A))^2 = exp (-(20*A) + -(20*A))
      by rw [exp_add,sq],mul_assoc,← exp_add,show -(20*A) + -(20*A) + 60*A = 20*A by ring]
    exact le_of_eq (by field_simp)
  have hn : (n:ℝ) ≤ exp A := by rw [← h.scale]; exact exp_le_exp.mpr ha
  have hb : 64*exp A ≤ exp (20*A) := times_exp (by linarith [h.large])
  have ht := Budget.table h
  change ((queries n (R*M)).card:ℝ) + 1 ≤ exp (5*A) at ht
  refine le_trans (mul_le_mul_of_nonneg_right
    (by linarith : ((queries n (R*M)).card:ℝ) ≤ exp (5*A)) (by positivity)) ?_
  rw [mul_left_comm,← exp_add]
  apply times_exp
  change 2 ≤ -(n:ℝ) - (5*A + -((ε*exp (-(20*A)))^2)*m/8) + 1
  linarith only [hn,he,hb,add_one_le_exp A,ha']

end

end TruthMines.PopulationTrace

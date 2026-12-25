module

public import TruthMines.Results.UserGap.Cube

/-!
# Walsh characters and the two constant columns
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

variable {h : ℕ}

def chi (v x : Word h) : ℝ := ∏ i, if v i then spin (x i) else 1

theorem chi_comm (v x : Word h) : chi v x = chi x v := by
  refine prod_congr rfl fun i _ ↦ ?_
  cases v i <;> cases x i <;> rfl

theorem chi_swap (v x y : Word h) : chi v (swap x y) = chi v x * chi v y := by
  unfold chi
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [spin_swap]; cases v i <;> simp

theorem chi_flat (v : Word h) : chi v (flat h false) = 1 := by
  simp [chi,flat,spin]

theorem chi_ones (v : Word h) : chi v (flat h true) = (-1:ℝ)^(count v).val := by
  have he := term_count v (-1) 1
  simpa [term,chi,flat,spin] using he.symm

theorem chi_cases (v x : Word h) : chi v x = 1 ∨ chi v x = -1 := by
  have he : swap x x = flat h false := by funext i; simp [swap,flat]
  have hs : chi v x ^ 2 = 1 := by rw [sq,← chi_swap,he,chi_flat]
  exact sq_eq_one_iff.mp hs

theorem chi_cons {n : ℕ} (a b : Bool) (x y : Word n) :
    chi (Fin.cons a x) (Fin.cons b y) = (if a then spin b else 1) * chi x y := by
  simp [chi, Fin.prod_univ_succ]

theorem count_cons {n : ℕ} (a : Bool) (x : Word n) :
    (count (Fin.cons a x)).val = a.toNat + (count x).val := by
  rw [count_sum, count_sum,Fin.sum_univ_succ]
  simp

theorem chi_uniform (v : Word h) :
    (U h).mean (chi v) = if v = flat h false then 1 else 0 := by
  rw [uniform]
  simp_rw [chi_comm v]
  unfold chi
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then spin (v i) else 1)]
  by_cases hv : v = flat h false
  · subst v
    norm_num [flat,spin,Fintype.sum_bool,prod_const]
  rw [ite_eq_right hv]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hb : v i = true := by simpa [flat] using hi
  rw [prod_eq_zero (mem_univ i) (by norm_num [Fintype.sum_bool, hb, spin]), mul_zero]

theorem chi_flip_test (x : Word h) :
    (U h).mean (fun v ↦ (1+chi v (flat h true))*chi v x) = flag x := by
  have he : swap (flat h true) x = flat h false ↔ x = flat h true := by
    constructor
    · intro he
      rw [← swap_self (flat h true) x,he]
      funext i
      simp [flat,swap]
    · rintro rfl
      funext i
      simp [flat,swap]
  simp only [add_mul,one_mul,← chi_swap,Law.add]
  simp_rw [chi_comm _ x, chi_comm _ (swap (flat h true) x)]
  rw [chi_uniform,chi_uniform]
  simp only [he,flag]

end TruthMines.Results.UserGap

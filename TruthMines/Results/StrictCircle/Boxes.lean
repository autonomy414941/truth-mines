module

public import TruthMines.Core.Combinatorics.PentagonKernel
public import TruthMines.Results.StrictCircle.Pull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At parameter 1/2 a row averages over binary boxes. Preimages
of each box belong to a single input copy and use at most two
letters in each position. Positive semidefinite order then controls
the whole interval from 1/2 to β. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel TruthMines.Results.FractionalSpectrum Matrix
namespace TruthMines.Results.StrictCircle

variable {n : ℕ} {I : Type}

theorem close_size {s : Finset Site} (h : ∀ a ∈ s, ∀ b ∈ s, Close a b) : #s ≤ 2 := by
  by_contra! p
  obtain ⟨i,hi,j,hj,k,hk,a,b,c⟩ := two_lt_card.mp p
  exact no_triangle i j k ((h i hi j hj).resolve_left a)
    ((h j hj k hk).resolve_left c) ((h k hk i hi).resolve_left b.symm)

private def seat (a b : Site) (t : Bool) : Prop := b = a ∨ b = if t then a+1 else a+4

private theorem seat_close : ∀ a b c t, seat a b t → seat a c t → Close b c := by
  unfold seat
  decide

private theorem seat_kernel (a b : Site) :
    kernel 1 (1/2) (a,0) (b,0) = Finset.expect univ (fun t => flag (seat a b t)) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  fin_cases a <;> fin_cases b <;>
    norm_num [kernel_eq,near_iff_add,flag,seat,Fin.reduceFinMk]

namespace Block

variable [Fintype I] (B : Block I n)

omit [Fintype I] in
theorem projection_size {s : Finset I} (h : ∀ x ∈ s, ∀ y ∈ s, linked (B.dst x) (B.dst y))
    (i : Fin n) : #(s.image fun x => B.src x i) ≤ 2 := by
  apply close_size
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact (B.ordinary (h x hx y hy)).2 i

private def box (x : I) (t : (Fin n → Bool)) : Finset I :=
  univ.filter fun y => ∀ i, seat (B.dst x i) (B.dst y i) (t i)

private theorem box_size (x : I) (t : (Fin n → Bool)) : #(B.box x t) ≤ 2^n := by
  have h (y) (hy : y ∈ B.box x t) (z) (hz : z ∈ B.box x t) : linked (B.dst y) (B.dst z) :=
    fun i => seat_close _ _ _ _ ((mem_filter.mp hy).2 i) ((mem_filter.mp hz).2 i)
  have hx : x ∈ B.box x t := mem_filter.mpr ⟨mem_univ _,fun _ => Or.inl rfl⟩
  have e := B.inject_neighbors x (s := B.box x t) fun _ hy => (B.ordinary (h x hx _ hy)).1
  refine (size_product e).trans ?_
  rw [show (2:ℕ)^n = ∏ _i : Fin n, (2:ℕ) by simp]
  exact prod_le_prod fun i _ => B.projection_size h i

private theorem half_entry (x y : I) : B.K (1/2) x y = Finset.expect univ (fun t => bit (B.box x t) y) := by
  rw [K_entry]
  simp_rw [seat_kernel]
  rw [← av_word_prod]
  apply Finset.expect_congr rfl
  intro t _
  rw [prod_flag]
  simp [bit,box,flag]

theorem half_bound (x : I) : ∑ y, B.K (1/2) x y ≤ (2:ℝ)^n := by
  simp_rw [B.half_entry]
  rw [← Finset.expect_sum_comm _ _ (fun t y => bit (B.box x t) y)]
  apply Finset.expect_le Finset.univ_nonempty
  intro t _
  simp only [bit, ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast B.box_size x t

theorem K_upper {z : ℝ} (hz : 1/2 ≤ z) (hz' : z ≤ beta) :
    total (B.K z) ≤ Fintype.card I * rowWeight z ^ n := by
  have h := (tensor_order (d := 1) (by decide) hz hz' n).submatrix B.label
  have p := total_le (A := (2 : ℝ)^n • B.K z) (B := rowWeight z ^ n • B.K (1/2)) h
  simp only [total,Matrix.smul_apply,smul_eq_mul,← mul_sum] at p
  have q : total (B.K (1/2)) ≤ Fintype.card I * (2 : ℝ)^n := by
    simpa only [total,card_univ,nsmul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun x _ => B.half_bound x)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ)^n)).mp
  have hr := rowWeight_pos (by linarith : 0 ≤ z)
  refine p.trans ((mul_le_mul_of_nonneg_left q (pow_nonneg hr.le _)).trans (le_of_eq ?_))
  ring

end Block

end TruthMines.Results.StrictCircle

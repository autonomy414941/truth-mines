module

public import TruthMines.Results.AngularLehmer.Binomial

/-!
# An unbounded supply of distinct integral exponents
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

private structure Record (U V : Series) (e : ℕ → ℤ) (b : ℕ) : Prop where
  realized : Realized V
  zero : ZeroBelow (b+1) V
  last : ∀ i > b, e i = 0
  rel : ∀ i > 0, coeff i U = sums e i + coeff i V

variable {U V : Series} {e : ℕ → ℤ} {b n : ℕ} {a : ℤ}

private def update (e : ℕ → ℤ) (n : ℕ) (a : ℤ) (i : ℕ) :=
  e i + if i = n then a else 0

private theorem update_sums (i : ℕ) (hi : 0 < i) :
    sums (update e n a) i = sums e i + coeff i (C (a:ℂ) * pulse n) := by
  simp only [sums,update,Int.cast_add,apply_ite Int.cast,Int.cast_zero,mul_add,mul_ite,
    mul_zero,sum_add_distrib,sum_ite_eq',coeff_C_mul,pulse_coeff,Nat.mem_divisors,ne_eq,hi.ne',not_false_eq_true,hi,
    and_true,true_and, mul_comm (a:ℂ) (n:ℂ)]

private theorem update_cost (h : Record U V e b) (hn : b < n) :
    cost (update e n a) (n-1) = cost e b ∧
    cost e b + (a:ℝ)^2 = cost (update e n a) n := by
  have he : cost (update e n a) (n-1) = cost e b := by
    have sub : Icc 1 b ⊆ Icc 1 (n-1) := Icc_subset_Icc le_rfl (by omega)
    rw [cost,cost,mass,mass,← sum_subset sub (f := fun i => digits (update e n a) i ^ 2)
      (by
        intro i hi hh
        simp only [mem_Icc] at hi hh
        simp [digits,update,h.last i (by omega),show i ≠ n by omega])]
    exact sum_congr rfl fun i hi => by
      simp [digits,update,((mem_Icc.mp hi).2.trans_lt hn).ne]
  refine ⟨he,?_⟩
  have eq : Icc 1 n = insert n (Icc 1 (n-1)) := by ext i; simp only [mem_Icc,mem_insert]; omega
  rw [← he,cost,cost,mass,mass,eq,sum_insert (by simp only [mem_Icc]; omega),add_comm]
  simp [digits,update,h.last n hn]

private theorem Record.step (h : Record U V e b) :
    ∃ n e' V', 0 < n ∧ Record U V' e' n ∧ cost e' (n-1) = cost e b ∧
      cost e b + 1 ≤ cost e' n := by
  obtain ⟨n,a,hn,ha,hz,hv⟩ := h.realized.first
  have hb : b < n := by
    by_contra! hle
    rw [h.zero n (by omega)] at hv
    exact (mul_ne_zero (show (a:ℂ) ≠ 0 by exact_mod_cast ha)
      (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')) hv.symm
  obtain ⟨h₁,h₂⟩ := update_cost (a := a) h hb
  refine ⟨n,update e n a,V - C (a:ℂ) * pulse n,hn,⟨h.realized.subtract hn a,?_,?_,?_⟩,h₁,?_⟩
  · intro j hj
    rw [map_sub,coeff_C_mul,pulse_coeff]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hlt
    · simp [hn,hv]
    · have he : ¬ (0 < j ∧ n ∣ j) := fun he => hlt.not_ge (Nat.le_of_dvd he.1 he.2)
      simp [hz j hlt,he]
  · intro i hi; simp [update,h.last i (hb.trans hi),hi.ne']
  · intro i hi
    rw [h.rel i hi,update_sums i hi,map_sub]; ring
  · rw [← h₂,← sq_abs (a:ℝ)]
    exact add_le_add_right (one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)) _

private theorem reach {T : ℝ} (r : ℕ) (h : Record U V e b)
    (lo : cost e b ≤ T) (hi : T < cost e b + r) :
    ∃ n e', 0 < n ∧ fits U e' n ∧ cost e' (n-1) ≤ T ∧ T < cost e' n := by
  induction r generalizing b e V with
  | zero => simp [lo.not_gt] at hi
  | succ r ih =>
    obtain ⟨n,e',V',hn,g,he,le⟩ := h.step
    rcases lt_or_ge T (cost e' n) with done|lt
    · refine ⟨n,e',hn,?_,he.le.trans lo,done⟩
      intro i hi
      rw [g.rel i (mem_Icc.mp hi).1,g.zero i (Nat.lt_succ_of_le (mem_Icc.mp hi).2),add_zero]
    · apply ih g lt
      push_cast at hi
      linarith

theorem Realized.crosses (h : Realized U) : Crosses U := by
  intro T ht
  obtain ⟨r,hr⟩ := exists_nat_gt T
  have hz : constantCoeff U = 0 := by
    obtain ⟨p,q,u,v,hp,hq,_,rfl⟩ := h
    rw [map_sub,hp.zero,hq.zero,sub_self]
  have init : Record U U (fun _ => 0) 0 :=
    ⟨h,by simpa [ZeroBelow] using hz,fun _ _ => rfl,by simp [sums]⟩
  apply reach r init
  · simp [cost,mass]; linarith
  · simpa [cost,mass] using hr

end TruthMines.Results.AngularLehmer

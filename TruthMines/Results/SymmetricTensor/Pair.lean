module

public import TruthMines.Results.SymmetricTensor.Characters
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! # Upper bounds for products of two even characters -/

noncomputable section

namespace TruthMines.Results.SymmetricTensor

open Finset

variable {ι : Type} {a : ι → ℝ} {m : ℕ} {ε : ℝ} {E : (ι → ℝ) →ₗ[ℝ] ℝ}

@[expose] public def Upper (E : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℕ) (a : ι → ℝ) (ε : ℝ) :=
  ∀ k ≤ 2*m+10, E (U a k) ≤ (if k=0 then 1 else 0) + ε

@[expose] public def Positive (E : (ι → ℝ) →ₗ[ℝ] ℝ) :=
  ∀ X : ι → ℝ, (∀ j, 0 ≤ X j) → 0 ≤ E X

private lemma interval_cap {k d : ℕ} :
    ∑ j ∈ range (k+1), ((if d+j=0 then (1:ℝ) else 0) + ε) =
      (if d=0 then 1 else 0) + (k+1:ℝ)*ε := by
  rw [sum_add_distrib, sum_range_succ', sum_const, card_range, nsmul_eq_mul]
  simp

public lemma P_bound (h : Upper E m a ε) :
    E (P m a) ≤ 1 + (m+1:ℝ)*ε := by
  rw [square_trace,map_sum]
  have hh := interval_cap (ε := ε) (k := m) (d := 0)
  simp only [zero_add,ite_true] at hh
  exact (sum_le_sum (fun i hi => h i (by rw [mem_range] at hi; omega))).trans_eq hh

private lemma at_gap (h : Upper E m a ε) (i d : ℕ) (hmax : 2*i+d ≤ 2*m+10) :
    E (U a i * U a (i+d)) ≤ (if d=0 then 1 else 0) + (2*i+1:ℝ)*ε := by
  rw [even_product,map_sum]
  have hh := interval_cap (ε := ε) (k := 2*i) (d := d)
  push_cast at hh
  refine le_trans ?_ hh.le
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  exact h _ (by omega)

public lemma product_bound (h : Upper E m a ε) (hε : 0 ≤ ε)
    (i j : ℕ) (hmax : i+j ≤ 2*m+10) :
    E (U a i * U a j) ≤ (if j=i then 1 else 0) + (2*i+1:ℝ)*ε := by
  rcases le_total i j with hij|hji
  · have h' := at_gap h i (j-i) (by omega)
    rw [Nat.add_sub_of_le hij,if_congr (show (j-i=0) ↔ j=i by omega) rfl rfl] at h'
    exact h'
  have h' := at_gap h j (i-j) (by omega)
  have he : (i-j=0) ↔ j=i := by omega
  rw [Nat.add_sub_of_le hji, mul_comm,if_congr he rfl rfl] at h'
  refine h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hε))
  gcongr

/-- Subtract the two endpoint deficits from an ordinary product bound
when the whole interval contains the indices m+1 and m+2. -/
public lemma covered (h : Upper E m a ε) {i d : ℕ} (hd : d ≤ m+1)
    (hlo : m+2 ≤ 2*i+d) (hmax : 2*i+d ≤ 2*m+10) (hε : 0 ≤ ε) :
    E (U a i * U a (i+d)) ≤ (if d=0 then 1 else 0) + (2*i+1:ℝ)*ε +
      (E (U a (m+1)) + E (U a (m+2))) := by
  let cost := fun j : ℕ => (if d+j=0 then (1:ℝ) else 0)+ε - E (U a (d+j))
  let k := m+1-d
  have hk : d+k=m+1 := by unfold k; omega
  have hk' : d+(k+1)=m+2 := by omega
  have sub : ({k,k+1} : Finset ℕ) ⊆ range (2*i+1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rw [mem_range]
    omega
  have hp : ∑ j ∈ ({k,k+1} : Finset ℕ), cost j ≤ ∑ j ∈ range (2*i+1), cost j := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro j hj _
    rw [mem_range] at hj
    exact sub_nonneg.mpr (h _ (by omega))
  rw [sum_pair (by omega : k ≠ k+1)] at hp
  unfold cost at hp
  rw [sum_sub_distrib,interval_cap,hk,hk',ite_eq_right (by omega : m+1 ≠ 0),
    ite_eq_right (by omega : m+2 ≠ 0)] at hp
  push_cast at hp
  rw [even_product,map_sum]
  linarith only [hp,hε]

public lemma pair_mean (h : Upper E m a ε) (hε : 0 ≤ ε)
    (i : ℕ) (hi : i ≤ 4) :
    E (P m a * U a i) ≤ 1 + 9*((m+1:ℝ)*ε) := by
  rw [mul_comm,square_trace,mul_sum,map_sum]
  have hu : (∑ j ∈ range (m+1), E (U a i * U a j)) ≤
      ∑ j ∈ range (m+1), ((if j=i then 1 else 0)+(2*i+1:ℝ)*ε) := by
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact product_bound h hε _ _ (by omega)
  refine hu.trans ?_
  rw [sum_add_distrib,sum_ite_eq' _ _ (fun _ => (1:ℝ)),sum_const,card_range,nsmul_eq_mul]
  push_cast
  have hi' : (i:ℝ) ≤ 4 := by exact_mod_cast hi
  have hp := mul_le_mul_of_nonneg_right (show (2*i+1:ℝ) ≤ 9 by linarith)
    (show 0 ≤ (m+1:ℝ)*ε by positivity)
  split <;> linarith only [hp]

end TruthMines.Results.SymmetricTensor

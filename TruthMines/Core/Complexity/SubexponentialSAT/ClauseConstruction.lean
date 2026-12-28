module

public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseEncoding
public import Mathlib.Data.List.Sort

/-! Positional clause construction by an increasing scan of the
literal universe, keeping only actual members. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset

def clauseMember {m : ℕ} (c : Finset (Fin m)) (i : ℕ) : Bool :=
  if h : i<m then decide ((⟨i,h⟩ : Fin m) ∈ c) else false

def scanDigits (p : ℕ → Bool) (n : ℕ) : List ℕ :=
  ((List.range n).filter p).map (·+1)

@[simp] theorem scanDigits_zero (p : ℕ → Bool) : scanDigits p 0=[] := rfl

theorem scanDigits_succ (p : ℕ → Bool) (n : ℕ) :
    scanDigits p (n+1) = scanDigits p n ++ (if p n then [n+1] else []) := by
  rw [scanDigits,List.range_succ,List.filter_append,List.map_append]
  cases h : p n <;> simp [h,scanDigits]

theorem scanDigits_sorted (p : ℕ → Bool) (n : ℕ) :
    (scanDigits p n).SortedLT := by
  apply List.Pairwise.sortedLT
  rw [scanDigits,List.pairwise_map]
  exact ((List.pairwise_lt_range (n := n)).sublist List.filter_sublist).imp
    (fun h => by omega)

theorem scanDigits_mem (p : ℕ → Bool) (n x : ℕ) :
    x ∈ scanDigits p n ↔ ∃ i<n, p i = true ∧ x=i+1 := by
  unfold scanDigits
  simp only [List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨i,⟨hi,hp⟩,rfl⟩
    exact ⟨i,hi,hp,rfl⟩
  · rintro ⟨i,hi,hp,rfl⟩
    exact ⟨i,⟨hi,hp⟩,rfl⟩

theorem scanDigits_clause {m : ℕ} (c : Finset (Fin m)) :
    scanDigits (clauseMember c) m=(c.sort (·≤·)).map (fun i => i.val+1) := by
  apply List.SortedLT.eq_of_mem_iff (scanDigits_sorted _ _)
  · apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    exact c.sortedLT_sort.pairwise.imp (fun h => by omega)
  · intro x
    rw [scanDigits_mem,List.mem_map]
    constructor
    · rintro ⟨i,hi,hp,rfl⟩
      have he : (⟨i,hi⟩ : Fin m) ∈ c := by simpa [clauseMember,hi] using hp
      exact ⟨⟨i,hi⟩,by simpa using he,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      have hi' : i ∈ c := by simpa using hi
      exact ⟨i.val,i.isLt,by simp [clauseMember,i.isLt,hi'],rfl⟩

@[simp] theorem scanDigits_clause_length {m : ℕ} (c : Finset (Fin m)) :
    (scanDigits (clauseMember c) m).length=c.card := by
  rw [scanDigits_clause,List.length_map,length_sort]

theorem scanDigits_length_mono (p : ℕ → Bool) : Monotone fun n => (scanDigits p n).length :=
  monotone_nat_of_le_succ (fun n => by rw [scanDigits_succ,List.length_append]; omega)

theorem positionalValue_append (b : ℕ) (xs ys : List ℕ) :
    positionalValue b (xs++ys)=positionalValue b xs+b^xs.length*positionalValue b ys := by
  induction xs with
  | nil => simp [positionalValue]
  | cons x xs ih =>
    simp only [List.cons_append,positionalValue,List.length_cons,ih,pow_succ]
    ring

@[simp] theorem positionalValue_zeros (b n : ℕ) :
    positionalValue b (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,positionalValue,ih]

theorem positionalValue_scan_succ (b : ℕ) (p : ℕ → Bool) (n : ℕ) :
    positionalValue b (scanDigits p (n+1))=positionalValue b (scanDigits p n)+
      (if p n then (n+1)*b^(scanDigits p n).length else 0) := by
  rw [scanDigits_succ,positionalValue_append]
  cases h : p n <;> simp [positionalValue,mul_comm]

theorem clauseCode_scan {m k : ℕ} (c : Finset (Fin m)) :
    clauseCode k c=positionalValue (clauseBase m) (scanDigits (clauseMember c) m) := by
  rw [clauseCode,clauseDigits,positionalValue_append,positionalValue_zeros,mul_zero,add_zero,scanDigits_clause]

theorem scanDigits_value_bound {m k n : ℕ} (c : Finset (Fin m)) (hc : c.card≤k) (hn : n≤m) :
    positionalValue (clauseBase m) (scanDigits (clauseMember c) n)<(clauseBase m)^k := by
  have hl := (scanDigits_length_mono (clauseMember c) hn).trans_eq (scanDigits_clause_length c)
  have hle := hl.trans hc
  have hh := positionalValue_lt (clauseBase m) (by simp [clauseBase])
    (scanDigits (clauseMember c) n) (fun x hx => by
      obtain ⟨i,hi,_,rfl⟩ := (scanDigits_mem _ _ _).mp hx
      unfold clauseBase; omega)
  exact hh.trans_le (Nat.pow_le_pow_right (by simp [clauseBase]) hle)

end TruthMines.Core.Complexity.SubexponentialSAT

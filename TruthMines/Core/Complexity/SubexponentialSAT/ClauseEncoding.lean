module

public import TruthMines.Core.Complexity.Sparsification.Candidates
public import Mathlib.Data.Finset.Sort

/-! Polynomial-size indexed representation of all width-at-most-k
clauses on a finite signed-literal universe. The base-b positional
codes are bounded by b^k; for fixed k this is polynomial in the number
of variables. Canonicalization eliminates duplicate literals and
clauses without enumerating all subsets of the variable universe. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification

/-- LSB-first positional value. -/
def positionalValue (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a+b*positionalValue b as

/-- Exactly k digits, padded by zeros when the quotient is exhausted. -/
def positionalDigits (b : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,x => x%b :: positionalDigits b k (x/b)

@[simp] theorem positionalDigits_length (b k x : ℕ) :
    (positionalDigits b k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [positionalDigits,ih]

theorem positionalValue_lt (b : ℕ) (_hb : 0 < b) (xs : List ℕ)
    (h : ∀ a ∈ xs, a < b) :
    positionalValue b xs < b^xs.length := by
  induction xs with
  | nil => simp [positionalValue]
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hm := Nat.mul_le_mul_left b (show positionalValue b as+1 ≤ b^as.length by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    simp only [positionalValue,List.length_cons,pow_succ',Nat.add_comm a]
    omega

theorem positionalDigits_value (b : ℕ) (hb : 0 < b) (xs : List ℕ)
    (h : ∀ a ∈ xs, a < b) :
    positionalDigits b xs.length (positionalValue b xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,positionalDigits,positionalValue]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt ha,zero_add,hh]

theorem positionalValue_digits (b : ℕ) (hb : 0 < b) (k x : ℕ) (hx : x < b^k) :
    positionalValue b (positionalDigits b k x) = x := by
  induction k generalizing x with
  | zero => simp at hx; simp [positionalDigits,positionalValue,show x=0 by omega]
  | succ k ih =>
    have hq : x/b < b^k := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hx)
    simp only [positionalDigits,positionalValue,ih _ hq]
    exact Nat.mod_add_div x b

/-- A code uses digits 1,...,m for actual signed literals and zero
for padding. The base m+2 is at least two even on the empty universe. -/
def clauseBase (m : ℕ) : ℕ := m+2

def clauseDigits {m : ℕ} (k : ℕ) (c : Finset (Fin m)) : List ℕ :=
  (c.sort (· ≤ ·)).map (fun x => x.val+1) ++ List.replicate (k-c.card) 0

def clauseCode {m : ℕ} (k : ℕ) (c : Finset (Fin m)) : ℕ :=
  positionalValue (clauseBase m) (clauseDigits k c)

def decodeClause (m k z : ℕ) : Finset (Fin m) :=
  univ.filter fun i : Fin m => i.val+1 ∈ positionalDigits (clauseBase m) k z

@[simp] theorem clauseDigits_length {m k : ℕ} {c : Finset (Fin m)} (hc : c.card ≤ k) :
    (clauseDigits k c).length = k := by
  simp [clauseDigits]; omega

theorem clauseDigits_bound {m k : ℕ} (c : Finset (Fin m)) :
    ∀ d ∈ clauseDigits k c, d < clauseBase m := by
  intro d hd
  simp only [clauseDigits,List.mem_append,List.mem_map] at hd
  rcases hd with ⟨i,_,rfl⟩|hd
  · unfold clauseBase
    have := i.isLt
    omega
  · have he : d=0 := List.eq_of_mem_replicate hd
    simp [he,clauseBase]

theorem clauseCode_bound {m k : ℕ} {c : Finset (Fin m)} (hc : c.card ≤ k) :
    clauseCode k c < (clauseBase m)^k := by
  have h := positionalValue_lt (clauseBase m) (by simp [clauseBase]) (clauseDigits k c)
    (clauseDigits_bound c)
  simpa [clauseCode,clauseDigits_length hc] using h

theorem decodeClause_clauseCode {m k : ℕ} {c : Finset (Fin m)} (hc : c.card ≤ k) :
    decodeClause m k (clauseCode k c) = c := by
  have hd := positionalDigits_value (clauseBase m) (by simp [clauseBase]) (clauseDigits k c)
    (clauseDigits_bound c)
  rw [clauseDigits_length hc] at hd
  apply Finset.ext
  intro i
  rw [decodeClause,Finset.mem_filter]
  rw [clauseCode,hd]
  simp only [Finset.mem_univ,true_and,clauseDigits,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨j,hj,he⟩|he)
    · have hji : j=i := Fin.ext (by omega)
      simpa [hji] using hj
    · have hz := List.eq_of_mem_replicate he
      omega
  · intro hi
    exact Or.inl ⟨i,by simpa using hi,rfl⟩

theorem clauseCode_injective_on {m k : ℕ} {c d : Finset (Fin m)}
    (hc : c.card ≤ k) (hd : d.card ≤ k) (h : clauseCode k c = clauseCode k d) : c=d := by
  rw [← decodeClause_clauseCode hc,← decodeClause_clauseCode hd,h]

/-- Every candidate code decodes to a genuine clause of width at most
k, even if its digits are not canonical (duplicates are ignored). -/
theorem decodeClause_width (m k z : ℕ) : (decodeClause m k z).card ≤ k := by
  have hi : Function.Injective (fun i : Fin m => i.val+1) := by
    intro i j h
    change i.val+1 = j.val+1 at h
    exact Fin.ext (by omega)
  have hsub : (decodeClause m k z).image (fun i => i.val+1) ⊆
      (positionalDigits (clauseBase m) k z).toFinset := by
    rintro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (mem_filter.mp hi').2
  rw [← card_image_of_injective _ hi]
  exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans_eq (positionalDigits_length _ _ _))

/-- The canonical family-code support has no duplicate clause code,
and its complete universe is polynomial for every fixed width. -/
theorem familyCode_card {m k : ℕ} (F : ClauseFamily (Fin m)) (h : ∀ c ∈ F, c.card ≤ k) :
    (F.image (clauseCode k)).card = F.card ∧
      F.image (clauseCode k) ⊆ range ((clauseBase m)^k) := by
  constructor
  · apply card_image_of_injOn
    intro c hc d hd he
    exact clauseCode_injective_on (h c hc) (h d hd) he
  · rintro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (clauseCode_bound (h c hc))

end TruthMines.Core.Complexity.SubexponentialSAT

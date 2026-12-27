module

public import TruthMines.Results.AngularFrobenius.Relation

/-! # Rectangular spaces for the elimination argument -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Finset Module

namespace Elim

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {b : ℕ}

def term (x u : A) (y : Fin b → A) (q r : ℕ)
    (i : Fin (r+1) × Fin (r+1) × (Fin b → Fin (q+1))) : A :=
  x ^ i.1.val * u ^ i.2.1.val * ∏ j, y j ^ (i.2.2 j).val

def block (x u : A) (y : Fin b → A) (q r : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (Set.range (term x u y q r))

variable {x u : A} {y : Fin b → A} {q r s t : ℕ}

theorem belongs (x u : A) (y : Fin b → A) (q : ℕ)
    {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (v : Fin b → Fin (q+1)) :
    x^i * u^j * (∏ k, y k ^ (v k).val) ∈ block x u y q r :=
  Submodule.subset_span ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩, v), rfl⟩

theorem basis_test {z : A}
    (h : ∀ i j : ℕ, i ≤ r → j ≤ r → ∀ v : Fin b → Fin (q+1),
      z * (x^i * u^j * ∏ k, y k ^ (v k).val) ∈ block x u y q s)
    {a : A} (ha : a ∈ block x u y q r) : z * a ∈ block x u y q s := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨i,j,v⟩,rfl⟩ := ha
    exact h i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) v
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem one_mem (x u : A) (y : Fin b → A) (q r : ℕ) : 1 ∈ block x u y q r := by
  simpa using belongs x u y q (Nat.zero_le r) (Nat.zero_le r) (fun _ => 0)

def Step (x u : A) (y : Fin b → A) (q k : ℕ) (z : A) : Prop :=
  ∀ r : ℕ, ∀ a ∈ block x u y q r, z * a ∈ block x u y q (r+k)

namespace Step

variable {z z' : A}

theorem grow (h : Step x u y q s z) (hle : s ≤ t) : Step x u y q t z := by
  intro r a ha
  rw [← one_mul (z*a)]
  apply basis_test _ (h r a ha)
  intro i j hi hj v
  rw [one_mul]
  exact belongs x u y q (by omega) (by omega) v

theorem one (x u : A) (y : Fin b → A) (q : ℕ) : Step x u y q 0 1 := by
  intro r a ha
  simpa using ha

theorem X (x u : A) (y : Fin b → A) (q : ℕ) : Step x u y q 1 x := by
  intro r a ha
  apply basis_test _ ha
  intro i j hi hj v
  rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  exact belongs _ _ _ _ (by omega) (by omega) _

theorem U (x u : A) (y : Fin b → A) (q : ℕ) : Step x u y q 1 u := by
  intro r a ha
  apply basis_test _ ha
  intro i j hi hj v
  rw [← mul_assoc, mul_left_comm u, ← pow_succ']
  exact belongs _ _ _ _ (by omega) (by omega) _

theorem smul (h : Step x u y q s z) (c : ℂ) : Step x u y q s (c • z) := by
  intro r a ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (h r a ha)

theorem mul (h : Step x u y q s z) (k : Step x u y q t z') :
    Step x u y q (s+t) (z*z') := by
  intro r a ha
  rw [mul_comm z, mul_assoc, ← add_assoc]
  exact k _ _ (h r a ha)

theorem pow (h : Step x u y q s z) (n : ℕ) : Step x u y q (n*s) (z^n) := by
  induction n with
  | zero => simpa using one x u y q
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

theorem sum {ι : Type} (I : Finset ι) {f : ι → A}
    (h : ∀ i ∈ I, Step x u y q s (f i)) : Step x u y q s (∑ i ∈ I, f i) := by
  intro r a ha
  rw [Finset.sum_mul]
  exact Submodule.sum_mem _ fun i hi => h i hi _ _ ha

theorem prod {ι : Type} (I : Finset ι) {f : ι → A} {g : ι → ℕ}
    (h : ∀ i, Step x u y q (g i) (f i)) :
    Step x u y q (∑ i ∈ I, g i) (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using one x u y q
  | insert i I hi ih => rw [prod_insert hi, sum_insert hi]; exact (h i).mul ih

end Step

end Elim

end TruthMines.Results.AngularFrobenius

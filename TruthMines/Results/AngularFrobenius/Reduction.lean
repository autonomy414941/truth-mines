module

public import TruthMines.Results.AngularFrobenius.Blocks

/-! # Multiplication in the bounded family of monomials -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Finset Module

namespace Elim

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {b : ℕ} {x u z : A} {y : Fin b → A} {q m : ℕ}

def lower (x z : A) (m q : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {a | ∃ i ≤ m, ∃ j ≤ q, a = x^i * z^j}

theorem lower_mem {i j : ℕ} (hi : i ≤ m) (hj : j ≤ q) :
    x^i * z^j ∈ lower x z m q :=
  Submodule.subset_span ⟨i, hi, j, hj, rfl⟩

omit [Algebra ℂ A] in
private theorem replaced (y : Fin b → A) (v : Fin b → Fin (q+1)) (l : Fin b)
    (j : Fin (q+1)) :
    (∏ k, y k ^ (Function.update v l j k).val) =
      y l ^ j.val * ∏ k ∈ univ.erase l, y k ^ (v k).val := by
  rw [← mul_prod_erase univ _ (mem_univ l), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (mem_erase.mp hk).1]

theorem multiplier (l : Fin b) (a : A)
    (h : ∀ n ≤ q, a * y l ^ n ∈ lower x (y l) m q) :
    Step x u y q m a := by
  intro r z hz
  apply basis_test _ hz
  intro i j hi hj v
  let w := ∏ k ∈ univ.erase l, y k ^ (v k).val
  rw [← mul_prod_erase univ _ (mem_univ l)]
  change a * (x ^ i * u ^ j * (y l ^ (v l).val * w)) ∈ _
  rw [show a * (x ^ i * u ^ j * (y l ^ (v l).val * w)) =
    a * y l ^ (v l).val * (x^i * u^j) * w by ring]
  have h0 := h (v l).val (Nat.le_of_lt_succ (v l).isLt)
  generalize a * y l ^ (v l).val = e at h0 ⊢
  induction h0 using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, hs, t, ht, rfl⟩ := ha
    have hb := belongs x u y q (show i+s ≤ r+m by omega) (show j ≤ r+m by omega)
      (Function.update v l ⟨t, Nat.lt_succ_of_le ht⟩)
    rw [replaced, pow_add] at hb
    convert hb using 1
    change x^s * y l^t * (x^i * u^j) * w = x^i * x^s * u^j * (y l^t * w)
    ring
  | zero => simp
  | add a a' _ _ ha ha' =>
    rw [add_mul, add_mul]
    exact Submodule.add_mem _ ha ha'
  | smul c a _ ha =>
    rw [smul_mul_assoc, smul_mul_assoc]
    exact Submodule.smul_mem _ _ ha

end Elim

end TruthMines.Results.AngularFrobenius

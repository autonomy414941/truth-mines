module

public import TruthMines.Results.JacobianElliptic.Functions

/-!
# Comparison of two orders by a common dominant summand
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {L R : Plane K → ℤ} {c d m n : ℤ}

/-- When both orders prefer the same term, their values on a sum come
from a single summand. An earlier weight may still decide which one. -/
structure Compatible (P : MvPolynomial (Fin 2) K) (L R : Plane K → ℤ) : Prop where
  left : ∀ {x y}, x≠0 → y≠0 → L (x*y)=L x+L y
  right : ∀ {x y}, x≠0 → y≠0 → R (x*y)=R x+R y
  base : ∀ {x}, x∈ground P → x≠0 → L x=0 ∧ R x=0
  pick : ∀ {x y}, x≠0 → y≠0 → L x<L y → R x<R y →
    (L (x+y)=L x ∧ R (x+y)=R x) ∨ (L (x+y)=L y ∧ R (x+y)=R y)

def Values (L R : Plane K → ℤ) (c d : ℤ) (x : Plane K) (n : ℤ) : Prop :=
  L x=n*c ∧ R x=n*d

namespace Compatible

theorem choose (w : Compatible P L R) (hc : 0<c) (hd : 0<d)
    (hx : x≠0) (hy : y≠0) (hu : Values L R c d x m) (hv : Values L R c d y n)
    (hne : m≠n) : Values L R c d (x+y) m ∨ Values L R c d (x+y) n := by
  have step {p q : Plane K} {i j : ℤ} (hp : p≠0) (hq : q≠0)
      (h₁ : Values L R c d p i) (h₂ : Values L R c d q j) (h : i<j) :
      Values L R c d (p+q) i ∨ Values L R c d (p+q) j := by
    rcases w.pick hp hq (by rw [h₁.1,h₂.1];exact mul_lt_mul_of_pos_right h hc)
        (by rw [h₁.2,h₂.2];exact mul_lt_mul_of_pos_right h hd) with h'|h'
    · exact .inl ⟨h'.1.trans h₁.1,h'.2.trans h₁.2⟩
    exact .inr ⟨h'.1.trans h₂.1,h'.2.trans h₂.2⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact step hx hy hu hv h
  rw [add_comm]
  exact (step hy hx hv hu h).symm

theorem choose_sum (w : Compatible P L R) (hc : 0<c) (hd : 0<d)
    {s : Finset ℕ} {f : ℕ → Plane K}
    (h : ∀ i∈s, f i≠0 → Values L R c d (f i) (2*i))
    (hn : ∑ i ∈ s, f i≠0) : ∃ i∈s, Values L R c d (∑ j ∈ s, f j) (2*i) := by
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hn ⊢
    by_cases he : ∑ j ∈ s, f j=0
    · rw [he,add_zero] at hn ⊢
      exact ⟨i,Finset.mem_insert_self _ _,h i (Finset.mem_insert_self _ _) hn⟩
    obtain ⟨j,hj,hv⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) he
    by_cases hu : f i=0
    · rw [hu,zero_add]
      exact ⟨j,Finset.mem_insert_of_mem hj,hv⟩
    have h' := h i (Finset.mem_insert_self _ _) hu
    have hne : i≠j := fun e => hi (e.symm ▸ hj)
    rcases w.choose hc hd hu he h' hv (by omega) with h₁|h₁
    · exact ⟨i,Finset.mem_insert_self _ _,h₁⟩
    exact ⟨j,Finset.mem_insert_of_mem hj,h₁⟩

end Compatible

end
end TruthMines.JacobianElliptic

import TruthMines.CubicSurfaces.Selection
import TruthMines.CubicSurfaces.Labels

/-! # Integer scales in the successive restrictions -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

def budget : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * budget n + 4

def stock (l n : ℕ) := (n+4)*(l+2)

lemma budget_pos (n : ℕ) : 1 ≤ budget n := by
  cases n <;> simp [budget]

lemma stock_step (l n : ℕ) : stock l (n+1) = l+2 + stock l n := by
  unfold stock
  ring

lemma stock_min (l n : ℕ) : 4*(l+2) ≤ stock l n :=
  Nat.mul_le_mul_right _ (by omega : 4 ≤ n+4)

variable {α : Type} {s : Finset α} {π : α → Plane} {d X l n C : ℕ} {u : α → Label}

structure Good (X C : ℕ) (u : α → Label) (s : Finset α) : Prop where
  safe : ∀ x ∈ s, (u x).guard ≠ 0 ∧ (u x).guard.natAbs ≤ X^C
  sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    (u x).det (u y) ≠ 0 ∧ ((u x).det (u y)).natAbs ≤ X^C

lemma Good.mono (h : Good X C u s) {v : Finset α} (hv : v ⊆ s) : Good X C u v :=
  ⟨fun x hx => h.safe x (hv hx),fun x hx y hy => h.sep x (hv hx) y (hv hy)⟩

lemma sieve_step (hu : Good X C u s) (hπ : Set.InjOn π s)
    (hl : budget (n+1) ≤ l) (hC : 64*(C+1) ≤ X) (hd : 2*(2*d+1)^2 ≤ X)
    (hsize : X ^ stock l (n+1) ≤ #s)
    (hs : Sparse π d s (X ^ budget (n+1)))
    (t : Finset ℕ) (ht : #t = X^l)
    (ht' : ∀ p ∈ t, p.Prime ∧ X^l < p ∧ p ≤ X^(l+1)) :
    ∃ (q : ℕ × ℕ), q.1 ∈ t ∧
      X ^ stock l n ≤ #{x ∈ s | (u x).admits q} ∧
      Sparse π d (s.filter fun x => (u x).admits q) (X ^ budget n) := by
  have hx : 1 < X := by omega
  have hx0 : 0 < X := by omega
  have he := budget_pos (n+1)
  have he' : X ≤ X^l := le_self_pow₀ hx.le (by omega)
  have hm := stock_min l (n+1)
  have hb : budget (n+1) = 2 * budget n + 4 := rfl
  have hh : 2*(X^(l+2)*X^budget n)^2*(2*d+1)^2 ≤ #s := by
    refine le_trans ?_ hsize
    rw [← pow_add, ← pow_mul, mul_right_comm]
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [← pow_succ']
    apply Nat.pow_le_pow_right hx0
    omega
  have hk : X^budget (n+1) * X^l ≤ #s := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right hx0 (by omega : budget (n+1) + l ≤ stock l (n+1))).trans hsize
  have hg : 32 * X^(l+1) * (C+1) * (X ^ budget n)^2 < X^l*X^budget (n+1) := by
    rw [hb, pow_succ X l, pow_add X (2 * budget n), mul_comm 2 (budget n), pow_mul X (budget n)]
    have h : 32*(C+1) < X^3 := lt_of_lt_of_le (by omega : 32*(C+1) < X)
      (le_self_pow₀ hx.le (by decide))
    convert Nat.mul_lt_mul_of_pos_right h (show 0 < X^l * X * (X^budget n)^2 by positivity)
      using 1 <;> ring
  have hg' (p) (hp : p ∈ t) : p.Prime ∧ X ≤ p ∧ p ≤ X^(l+1) :=
    ⟨(ht' p hp).1, he'.trans (ht' p hp).2.1.le, (ht' p hp).2.2⟩
  have hm' : 2*C ≤ #t := by omega
  let r (x : α) (q : ℕ × ℕ) := (u x).admits q
  let b := t ×ˢ range (X^(l+1))
  have hcard : #b ≤ X^l*X^(l+1) := by simp [b,ht]
  have hfour : 4*X^(l+1) ≤ X^(l+2) := by
    rw [pow_succ' X (l+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨q,hq,hq',hr⟩ := select_class r hcard
    (fun x hx' => ht ▸ Label.classes_ge hx hg' hm' (hu.safe x hx').1 (hu.safe x hx').2)
    hfour (by positivity) (by positivity)
    (fun x _ => (Label.classes_le _ _ _).trans ht.le)
    (fun x hx' y hy he => Label.common_classes hx hg' (hu.sep x hx' y hy he).1
      (hu.sep x hx' y hy he).2) hπ hh (lt_of_lt_of_le (by positivity) hsize) hk hs hg
  rw [stock_step,pow_add] at hsize
  exact ⟨q,(mem_product.mp hq).1,le_of_mul_le_mul_left (hsize.trans hq') (by positivity),hr⟩

end CubicSurfaces

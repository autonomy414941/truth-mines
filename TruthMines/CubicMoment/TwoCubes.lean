import TruthMines.CubicMoment.Triples
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Bounding fibers with one coordinate fixed -/

open Finset
open scoped Classical
noncomputable section
namespace CubicMoment

lemma cube_divisor (a b : ℕ) : a+b ∣ a^3+b^3 := by
  have he : (a:ℤ)+b ∣ (a:ℤ)^3+b^3 :=
    ⟨(a:ℤ)^2-a*b+b^2,by ring⟩
  exact_mod_cast he

lemma unordered {a b c d : ℕ} (ha : 0 < a) (hs : a+b = c+d) (h : a^3+b^3 = c^3+d^3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs' : (a:ℤ)+b = c+d := by exact_mod_cast hs
  have hh : (a:ℤ)^3+b^3 = c^3+d^3 := by exact_mod_cast h
  have ht : 3*((a:ℤ)+b)*((a:ℤ)-c)*((a:ℤ)-d) = 0 := by
    linear_combination hh - ((b:ℤ)^2+b*(c+d-a)+(c+d-a)^2-3*((a:ℤ)-c)*((a:ℤ)-d))*hs'
  have hn : (a:ℤ)+b ≠ 0 := by positivity
  rcases mul_eq_zero.mp ht with hv|hv
  · have := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (mul_ne_zero (by decide) hn))
    have hac : a = c := by exact_mod_cast this
    exact Or.inl ⟨hac,by omega⟩
  · have had : a = d := by exact_mod_cast sub_eq_zero.mp hv
    exact Or.inr ⟨had,by omega⟩

lemma pair_fiber {n B : ℕ} {s : Finset Triple} {e : Equiv.Perm J}
    (hs : ∀ x ∈ s, Box B x)
    (h : ∀ x ∈ s, x (e 1) ^ 3 + x (e 2) ^ 3 = n)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x (e 0) = y (e 0)) :
    #s ≤ #n.divisors * 2 := by
  let f (x : Triple) := (x (e 1)+x (e 2),decide (x (e 1) ≤ x (e 2)))
  have he : #(n.divisors ×ˢ (univ : Finset Bool)) = #n.divisors * 2 := by simp
  rw [← he]
  apply card_le_card_of_injOn f
  · intro x hx
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ?_,mem_univ _⟩
    rw [← h x hx]
    have hp := (hs x hx (e 1)).1
    exact ⟨cube_divisor _ _,by dsimp; positivity⟩
  · intro x hx y hy he
    obtain ⟨a,b⟩ := Prod.mk.inj he
    have hu := unordered (hs x hx (e 1)).1 a ((h x hx).trans (h y hy).symm)
    have hle : x (e 1) ≤ x (e 2) ↔ y (e 1) ≤ y (e 2) := by simpa using b
    have hv : x (e 1) = y (e 1) ∧ x (e 2) = y (e 2) := by omega
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    fin_cases i
    · exact hc _ hx _ hy
    · exact hv.1
    · exact hv.2

end CubicMoment

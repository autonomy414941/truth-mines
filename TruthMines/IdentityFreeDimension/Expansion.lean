import TruthMines.IdentityFreeDimension.Algebra
import TruthMines.IdentityFreeDimension.Labellings
import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Multiset

/-!
# Evaluation at a generic point

A point of `W k R` with coordinates `c (a, j)` expands a tree into a sum over the labellings of
its leaves.  Over an infinite field, an identity of `W k K` therefore kills every coefficient of
the resulting polynomial in the coordinates.
-/

namespace TruthMines.IdentityFreeDimension

open Finset

variable {X : Type*} [DecidableEq X]

/-- The point of `W k R` whose `j`-th coordinate at the variable `a` is `c (a, j)`. -/
def pt {R : Type*} (k : ℕ) (c : X × ℕ → R) (a : X) : W k R := fun j => c (a, (j : ℕ))

/-- Evaluating a tree at a point expands into a sum over the labellings of its leaves. -/
theorem lift_pt_apply {R : Type*} [CommRing R] {k : ℕ} (c : X × ℕ → R) (w : FreeMagma X)
    (ρ : Fin k) :
    (FreeMagma.lift (pt k c) w) ρ
      = ∑ t ∈ lab (range k) w,
          ((leaves t).map c).prod * ((wc (range k) (tmap Prod.snd t) ρ : ℤ) : R) := by
  induction w using FreeMagma.rec generalizing ρ with
  | of a =>
    show c (a, (ρ : ℕ)) = _
    simp only [lab]
    rw [Finset.sum_image (fun l₁ _ l₂ _ h => by
      injection h with h
      exact (Prod.mk.inj h).2)]
    simp only [leaves, tmap, wc, Multiset.map_singleton, Multiset.prod_singleton]
    rw [Finset.sum_eq_single (ρ : ℕ)]
    · simp
    · intro l _ hl
      simp [hl]
    · intro h
      exact absurd (Finset.mem_range.mpr ρ.isLt) h
  | mul x y ihx ihy =>
    show (FreeMagma.lift (pt k c) x * FreeMagma.lift (pt k c) y) ρ = _
    rw [W.mul_apply]
    simp only [lab]
    rw [Finset.sum_image (by
      rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      injection h with h1 h2
      simp only at h1 h2
      rw [h1, h2]), Finset.sum_product]
    simp only [leaves, tmap, wc, Multiset.map_add, Multiset.prod_add]
    let g : ℕ → R := fun l => if (ρ : ℕ) ≤ l then
      ∑ u ∈ lab (range k) x, ∑ v ∈ lab (range k) y,
        ((leaves u).map c).prod * ((leaves v).map c).prod
          * (((wc (range k) (tmap Prod.snd u) l : ℤ) : R)
            * ((wc (range k) (tmap Prod.snd v) l : ℤ) : R)) else 0
    have h1 : ∀ l : Fin k,
        (if ρ ≤ l then FreeMagma.lift (pt k c) x l * FreeMagma.lift (pt k c) y l else 0)
          = g (l : ℕ) := by
      intro l
      simp only [g, Fin.le_def]
      by_cases hl : (ρ : ℕ) ≤ (l : ℕ)
      · simp only [hl, ↓reduceIte]
        rw [ihx, ihy, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      · simp only [hl, ↓reduceIte]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Fin.sum_univ_eq_sum_range g k]
    simp only [g]
    rw [← Finset.sum_filter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    push_cast
    rfl

omit [DecidableEq X] in
private theorem lift_eq_sum' {R A : Type*} [CommRing R] [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : X → A)
    (f : FreeNonUnitalNonAssocAlgebra R X) :
    FreeNonUnitalNonAssocAlgebra.lift R x f
      = ∑ w ∈ f.coeff.support, f.coeff w • FreeMagma.lift x w := rfl

private theorem toFinsupp_prod_pow {σ M : Type*} [DecidableEq σ] [CommMonoid M]
    (s : Multiset σ) (c : σ → M) :
    (Multiset.toFinsupp s).prod (fun a e => c a ^ e) = (s.map c).prod := by
  rw [Finset.prod_multiset_map_count, Finsupp.prod, Multiset.toFinsupp_support]
  exact Finset.prod_congr rfl fun a _ => by rw [Multiset.toFinsupp_apply]

/-- Over an infinite field, an identity of `W k K` kills the coefficient of every monomial in the
coordinates of a generic point. -/
theorem coeff_sum_eq_zero {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 0 < k)
    (f : FreeNonUnitalNonAssocAlgebra K X)
    (hW : ∀ x : X → W k K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0)
    (m : Multiset (X × ℕ)) :
    ∑ w ∈ f.coeff.support, f.coeff w *
      ∑ t ∈ lab (range k) w with leaves t = m,
        ((wc (range k) (tmap Prod.snd t) 0 : ℤ) : K) = 0 := by
  let P : MvPolynomial (X × ℕ) K := ∑ w ∈ f.coeff.support, ∑ t ∈ lab (range k) w,
    MvPolynomial.monomial (Multiset.toFinsupp (leaves t))
      (f.coeff w * ((wc (range k) (tmap Prod.snd t) 0 : ℤ) : K))
  have hP0 : P = 0 := by
    apply MvPolynomial.funext
    intro c
    rw [map_zero]
    have h0 : (FreeNonUnitalNonAssocAlgebra.lift K (pt k c) f) (⟨0, hk⟩ : Fin k) = 0 := by
      rw [hW]
      rfl
    rw [lift_eq_sum', W.sum_apply] at h0
    rw [← h0]
    simp only [P, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [W.smul_apply, lift_pt_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.eval_monomial, toFinsupp_prod_pow]
    show _ = _ * (_ * ((wc (range k) (tmap Prod.snd t) 0 : ℤ) : K))
    ring
  have hc : P.coeff (Multiset.toFinsupp m) = 0 := by
    rw [hP0]
    rfl
  rw [← hc]
  simp only [P, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MvPolynomial.coeff_monomial]
  by_cases h : leaves t = m
  · simp [h]
  · have h' : Multiset.toFinsupp (leaves t) ≠ Multiset.toFinsupp m :=
      fun e => h (Multiset.toFinsupp.injective e)
    simp [h, h']

end TruthMines.IdentityFreeDimension

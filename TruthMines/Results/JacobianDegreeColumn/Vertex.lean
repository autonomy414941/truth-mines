module

public import TruthMines.Results.JacobianDegreeColumn.Central
public import TruthMines.Results.JacobianDegreeColumn.Slope


/-!
# Moving from a common endpoint to the next face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d I : ℤ} {m n b : ℕ} {P Q : LaurentPolyY K}

theorem Pair.origin (h : Pair m n P Q) :
    ∃ p ∈ P.coeff.support, ∃ q ∈ Q.coeff.support, p.1 + q.1 = 1 ∧ p.2 + q.2 = 1 := by
  obtain ⟨a,ha,he⟩ := h.unit
  have h₀ : (0,0) ∈ (laurentBracket P Q).coeff.support := by
    rw [he,Finsupp.mem_support_iff,C_eq_monom,coeff_monom_same]
    exact ha
  obtain ⟨p,hp,q,hq,hy,hxy,-⟩ := exists_pair_of_mem_support_laurentBracket h₀
  rw [Prod.mk.injEq] at hxy
  exact ⟨p,hp,q,hq,by omega,by omega⟩

structure Vertex (r s I : ℤ) (b m n : ℕ) (P Q : LaurentPolyY K) : Prop where
  pair : Pair m n P Q
  hr : 0 < r
  p : Bottom r s (m*I) (m*b) P
  q : Bottom r s (n*I) (n*b) Q

structure Edge (r s d : ℤ) (b m n : ℕ) (P Q : LaurentPolyY K) : Prop where
  pair : Pair m n P Q
  hr : 0 < r
  hg : r.gcd s = 1
  v : Visible r s d b m n P Q
  low : Below r s (m*d) (m*b) P ∨ Below r s (n*d) (n*b) Q

theorem scaled (l b : ℕ) (r s I : ℤ) :
    r*(l*I)+s*(↑(l*b : ℕ) : ℤ) = l*(r*I+s*b) := by
  push_cast
  ring

theorem Vertex.next {r₀ s₀ : ℤ} (h : Vertex r₀ s₀ I b m n P Q) (hb : 0 < b) :
    ∃ r s, r₀*s < s₀*r ∧ Edge r s (r*I+s*b) b m n P Q := by
  let A := slopes P (m*I) (m*b)
  let D := slopes Q (n*I) (n*b)
  have hn : (A ∪ D).Nonempty := by
    obtain ⟨p,hp,q,_,_,hy⟩ := h.pair.origin
    have ht := Nat.mul_le_mul h.pair.idx.lower hb
    obtain ⟨q,hq⟩ := has_slope hp (show p.2 < m*b by omega) (m*I)
    exact ⟨q,Finset.mem_union_left D hq⟩
  let x := (A ∪ D).max' hn
  let r : ℤ := x.den
  let s := x.num
  have hr : 0 < r := by unfold r; exact_mod_cast x.den_pos
  have hg : r.gcd s = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact x.reduced.symm
  have hx : (s : ℚ)/r = x := by simpa only [r,s,Int.cast_natCast] using x.num_div_den
  have hm : (s : ℚ)/r ∈ A ∪ D := hx.symm ▸ Finset.max'_mem _ hn
  have hmax (q : ℚ) (hq : q ∈ A ∪ D) : q ≤ (s : ℚ)/r := by
    rw [hx]
    exact Finset.le_max' _ _ hq
  have ht : r₀*s < s₀*r := by
    have hh : (s : ℚ)/r < (s₀ : ℚ)/r₀ :=
      (Finset.mem_union.mp hm).elim (h.p.before h.hr) (h.q.before h.hr)
    rw [div_lt_div_iff₀ (by exact_mod_cast hr) (by exact_mod_cast h.hr),mul_comm] at hh
    exact_mod_cast hh
  have hp := h.p.supports h.hr hr ht fun q hq => hmax q (Finset.mem_union_left D hq)
  have hq := h.q.supports h.hr hr ht fun q hq => hmax q (Finset.mem_union_right A hq)
  have hp₀ := h.p.bound
  rw [scaled] at hp hq hp₀
  refine ⟨r,s,ht,h.pair,hr,hg,visible_right hr rfl ht hp₀ hp hq h.p.tip h.q.tip,?_⟩
  rcases Finset.mem_union.mp hm with H|H
  · left
    rw [← scaled]
    exact reaches hr H
  right
  rw [← scaled]
  exact reaches hr H

end
end TruthMines.JacobianDegreeColumn

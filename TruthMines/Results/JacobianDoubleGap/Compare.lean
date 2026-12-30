module

public import TruthMines.Results.JacobianDoubleGap.Pivot

/-!
# Comparing a local quotient with the polynomial part at the root
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

/-- The two cuts need only separate polynomial exponents from terms
below the denominator at the common supporting point. -/
structure Cuts (r s u v a b l w o : ℤ) : Prop where
  high : ∀ p, w < weight r s p → o < weight u v p+b
  low : ∀ q, o < weight u v q → (q.2:ℤ)<l → w+a < weight r s q

theorem compare_local (hr : 0<r) (hu : 0<u) (hs : u*s<r*v)
    (h : Cuts r s u v a b l w o) (ht : Pivot r s u v a b l T)
    (he : R=S+E*T) (hb : Above r s u v (w+a) o S)
    (hl : Witness u v (2*o) l R) :
    Bound r s w E ∧ Bound u v o R := by
  have same {p : ℤ × ℕ} (hw : w+a < weight r s p) (ho : o < weight u v p) :
      p ∈ R.coeff.support ↔ p ∈ (E*T).coeff.support := by
    have hz : S.coeff p=0 := by
      by_contra hn
      exact ho.not_ge (hb p (Finsupp.mem_support_iff.mpr hn) hw)
    rw [he,Finsupp.mem_support_iff,coeff_add,hz,zero_add,Finsupp.mem_support_iff]
  have lift_low {p : ℤ × ℕ} (hp : p ∈ R.coeff.support) (ho : o < weight u v p) :
      ∃ f ∈ E.coeff.support, w < weight r s f ∧ weight u v p < weight u v f+b := by
    obtain ⟨q,hq,hpq,hq'⟩ := hl p hp (by omega)
    have hi : o < weight u v q := by omega
    have hw := h.low q hi hq'
    obtain ⟨f,hf,g,hg,rfl,_⟩ := exists_add_of_mem_support_mul ((same hw hi).mp hq)
    rw [weight_add] at hw hpq
    rw [Prod.snd_add,Nat.cast_add] at hq'
    have ht' := ht.lim _ hg
    have ho' : weight u v g < b := (ht.prev _ hg).lt_of_ne fun hh => by
      have hz := weights r s u v g
      rw [hh] at hz
      have hx := mul_lt_mul_of_pos_left (by omega : (g.2:ℤ)<l) (sub_pos.mpr hs)
      linarith only [hz,hx,ht.eq,mul_le_mul_of_nonneg_left ht' hu.le]
    exact ⟨f,hf,by omega,by omega⟩
  have hE : Bound r s w E := by
    by_contra hn
    obtain ⟨q,hq,hw,ho,_⟩ := ht.hit
    obtain ⟨p,hp,hp',hi⟩ := high_peak (u:=u) (v:=v) hn
    have h₁ := peak_mul hs hr (hw.symm ▸ ht.lim) (ho.symm ▸ ht.prev) hq hp hp' hi
    have hw' : w+a < weight r s (p+q) := by rw [weight_add,hw]; omega
    have ho' : o < weight u v (p+q) := by rw [weight_add,ho];exact h.high _ hp'
    have h₂ := (same hw' ho').mpr h₁
    obtain ⟨f,hf,hf',hbad⟩ := lift_low h₂ ho'
    rw [weight_add,ho] at hbad
    have := (hi f hf hf').1
    omega
  refine ⟨hE,?_⟩
  intro p hp
  by_contra! hn
  obtain ⟨f,hf,hf',_⟩ := lift_low hp hn
  exact hf'.not_ge (hE f hf)

end
end TruthMines.JacobianDoubleGap

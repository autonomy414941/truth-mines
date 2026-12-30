module

public import TruthMines.Results.JacobianConsecutive.Threshold


/-!
# Comparison with one quotient chosen before branching
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L k : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}

variable {I : ℤ} {H E R S : LaurentPolyY K}

private theorem agree_at {p : ℤ × ℕ}
    (h : Window m r s u v d D L)
    (he : R = S + E * pderivY P) (hs : Above r s u v (-s) (L+D-v) S)
    (hp : -s < weight r s p) (ho : limit m u v D < 2*weight u v p) :
    p ∈ R.coeff.support ↔ p ∈ (E*pderivY P).coeff.support := by
  have hz : S.coeff p = 0 := by
    by_contra hn
    have := hs p (Finsupp.mem_support_iff.mpr hn) hp
    linarith [h.cutoff]
  rw [he,Finsupp.mem_support_iff,coeff_add,hz,zero_add,Finsupp.mem_support_iff]

theorem Pole.local_to_global (h : Pole m r s u v d D L I a P Q)
    (he : R = S + E * pderivY P) (hs : Above r s u v (-s) (L+D-v) S)
    (hl : Low m 1 u v D R) : Bound r s (-(m*d)) E ∧ Tight m u v D R := by
  have ht := dy_limit h.hp
  have ht' := dy_limit h.hp'
  have lift_low {p : ℤ × ℕ} (hp : p ∈ R.coeff.support)
      (ho : limit m u v D < 2*weight u v p) :
      ∃ f ∈ E.coeff.support, -(m*d) < weight r s f ∧
        weight u v p < weight u v f+(m*D-v) := by
    obtain ⟨q,hq,hpq,hq'⟩ := hl p hp ho
    rw [mul_one] at hq'
    have hi : limit m u v D < 2*weight u v q := by omega
    have hw := h.toWindow.low_point hi hq'
    have hm := (agree_at h.toWindow he hs hw hi).mp hq
    obtain ⟨f,hf,g,hg,hfg,-⟩ := exists_add_of_mem_support_mul hm
    subst q
    rw [weight_add] at hw hpq
    rw [Prod.snd_add] at hq'
    have ho' : weight u v g < m*D-v := (ht' _ hg).lt_of_ne fun hh => by
      have := h.toWindow.at_incoming (ht g hg) hh
      omega
    have := ht g hg
    exact ⟨f,hf,by omega,by omega⟩
  have hb : Bound r s (-(m*d)) E := by
    by_contra hn
    obtain ⟨q,hq,hw,ho⟩ := h.point
    obtain ⟨p,hp,hp',hi⟩ := high_peak (u:=u) (v:=v) hn
    have h₁ := peak_mul h.hs h.hr (hw.symm ▸ ht) (ho.symm ▸ ht') hq hp hp' hi
    have hw' : -s < weight r s (p+q) := by rw [weight_add,hw]; omega
    have ho' := h.toWindow.high_point hp' ho
    have h₂ := (agree_at h.toWindow he hs hw' ho').mpr h₁
    obtain ⟨f,hf,hf',hbad⟩ := lift_low h₂ ho'
    rw [weight_add,ho] at hbad
    have := (hi f hf hf').1
    omega
  refine ⟨hb,?_⟩
  intro p hp
  by_contra! hn
  obtain ⟨f,hf,hf',_⟩ := lift_low hp hn
  exact hf'.not_ge (hb f hf)

theorem Pole.bound_work [CharZero K] (h : Pole m r s u v d D L I a P Q)
    (j : Jet m r s u v d D L 1 a P Q Z) (hl : Low m 1 u v D (defect P Q H)) :
    Tight m u v D (defect P Q H) ∧ Bound r s 0 (work m a P Q H) := by
  obtain ⟨W,hw,_,hs,hv⟩ := h.finish j
  have he : defect P Q H = defect P Q W + (W-H)*pderivY P := by unfold defect; ring
  obtain ⟨hb,hgood⟩ := h.local_to_global he hv hl
  exact ⟨hgood,work_transfer h.hp hw h.hd.le hs (by rw [← neg_sub]; exact limit_neg hb)⟩

end
end TruthMines.JacobianConsecutive

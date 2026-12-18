module

public import TruthMines.Fili.Heights
public import TruthMines.TotallyPadic.Lower

/-!
# The small member has a place of valuation one

Every member of the last fiber has positive height and expands at
infinity. Some finite place must contract it. The equation forces
that place to lie over p and the valuation to be exactly one.
-/

@[expose] public noncomputable section

namespace TruthMines.Fili

open Core.NumberTheory.Arith Emb TotallyPadic Real Polynomial
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {b x : A}

private lemma Annulus.nontorsion (hp : 7 ≤ p.val) (hb : Annulus p b)
    (hx : x ∈ lastFiber p b) : Nontorsion x := by
  obtain ⟨v,hv⟩ := Emb.base_surjective (L := A) none
  have he := hb.expanding hp hx hv
  constructor
  · intro h
    rw [h,map_zero] at he
    linarith
  · intro j hj h
    have H := one_lt_pow₀ he hj.ne'
    rw [← map_pow, h, map_one] at H
    exact lt_irrefl _ H

private lemma Annulus.contracts (hp : 7 ≤ p.val) (hb : Annulus p b)
    (hx : x ∈ lastFiber p b) : ∃ v : Emb A, v.base ≠ none ∧ v.abv x < 1 := by
  by_contra! h
  have h1 (v : Emb A) : 1 ≤ v.abv x := by
    by_cases hv : v.base = none
    · exact (hb.expanding hp hx hv).le
    · exact h v hv
  have h0 : height x = 0 := by
    rw [← mean_local, show localHeight x = (fun v : Emb A ↦ log (v.abv x)) from
      funext (fun v ↦ local_high (h1 v)), product_formula]
  have h2 := relative_lower p (power_notMem p (hb.nontorsion hp hx))
  let a : totallyPadic p := ⟨x,hb.split_last hx⟩
  have hd : relativeDegree p x = 1 := by
    change (minpoly (totallyPadic p) (algebraMap (totallyPadic p) A a)).natDegree = 1
    rw [minpoly.eq_X_sub_C, natDegree_X_sub_C]
  rw [h0, mul_zero, add_zero, hd, Nat.cast_one, one_mul] at h2
  exact (log_lt_log (by norm_num) (by exact_mod_cast (show 2 < p.val by omega))).not_ge h2

private lemma contraction_abv (hb : Annulus p b) (hx : x ∈ lastFiber p b)
    {v : Emb A} (hv : v.base ≠ none) (hl : v.abv x < 1) (hx0 : x ≠ 0) :
    v.abv x = v.abv (p.val : A) := by
  have he := last_iff.mp hx
  have hlt := pow_lt_self_of_lt_one₀ (v.abv.pos hx0) hl p.property.one_lt
  have h := v.isNonarchimedean hv (x^p.val) (-x)
  rw [he, add_right_comm, add_neg_cancel, zero_add, map_mul, hb.finite v hv,
    mul_one, v.abv.map_neg, ← he, map_pow, max_eq_right hlt.le] at h
  apply le_antisymm _ h
  have H := v.isNonarchimedean hv (x^p.val) (-(p.val*b))
  rw [he, add_neg_cancel_right, v.abv.map_neg, map_mul, hb.finite v hv,
    mul_one, ← he, map_pow] at H
  exact (le_max_iff.mp H).resolve_left hlt.not_ge

private lemma abv_other {q : Nat.Primes} (σ : A →+* PadicAlgCl q.val) (h : q ≠ p) :
    ‖σ (p.val : A)‖ = 1 := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[q.val] (PadicAlgCl q.val)), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff, Nat.coprime_primes q.property p.property]
  exact fun he ↦ h (Subtype.ext he)

theorem Annulus.uniformizer (hp : 7 ≤ p.val) (hb : Annulus p b)
    (hx : x ∈ lastFiber p b) :
    ∃ σ : A →+* PadicAlgCl p.val, ‖σ x‖ = (p.val : ℝ)⁻¹ := by
  obtain ⟨⟨_|q,σ⟩,hv,hl⟩ := hb.contracts hp hx
  · exact (hv rfl).elim
  have hh : ‖σ x‖ = ‖σ (p.val : A)‖ :=
    contraction_abv hb hx hv hl (hb.nontorsion hp hx).1
  have hqp : q = p := by
    by_contra h
    rw [abv_other σ h] at hh
    exact hl.ne hh
  subst q
  exact ⟨σ,by rw [hh, map_natCast, norm_prime, one_div]⟩

end TruthMines.Fili

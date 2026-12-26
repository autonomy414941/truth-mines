module

public import TruthMines.Results.Fili.Annulus
public import TruthMines.Results.TotallyPadic.Branches

/-!
# The last fiber consists of expanding algebraic integers

Take all p preimages of an annulus unit under (X^p - X)/p. At infinity
the input has modulus at least 1/3, so every preimage has modulus > 1.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Fili

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic TotallyPadic Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {b x : A}

def lastFiber (p : Nat.Primes) (b : A) := (fiberPoly p.val b).roots.toFinset

lemma last_iff : x ∈ lastFiber p b ↔ x^p.val = x + p.val*b := by
  rw [lastFiber, Multiset.mem_toFinset, mem_roots (fiber_ne _)]
  simp [IsRoot, fiberPoly, sub_eq_zero]

theorem Annulus.card_last (hb : Annulus p b) : #(lastFiber p b) = p.val := by
  let σ : A →+* PadicAlgCl p.val :=
    (IsAlgClosed.lift (R := ℚ) (S := A) (M := PadicAlgCl p.val)).toRingHom
  obtain ⟨a,ha⟩ := hb.at_prime σ
  choose t ht ht' using lift_residue a
  have H (r : ZMod p.val) :
      ∃ x ∈ lastFiber p b, σ x = includeInt p.val (t r) := by
    have hh := congrArg (includeInt p.val) (ht r)
    rw [map_pow, map_add, map_mul, map_natCast, ha] at hh
    obtain ⟨z,hz,he⟩ := lift_branch σ _ hh
    exact ⟨z,last_iff.mpr hz,he⟩
  choose f hf hf' using H
  have hi : Function.Injective f := by
    intro i j he
    have h := (hf' i).symm.trans ((congrArg σ he).trans (hf' j))
    have hij := PadicInt.coe_inj.mp ((algebraMap ℚ_[p.val] (PadicAlgCl p.val)).injective
      (show algebraMap ℚ_[p.val] (PadicAlgCl p.val) (t i : ℚ_[p.val]) =
        algebraMap ℚ_[p.val] (PadicAlgCl p.val) (t j : ℚ_[p.val]) from h))
    exact (ht' i).symm.trans ((congrArg _ hij).trans (ht' j))
  refine le_antisymm ((Multiset.toFinset_card_le _).trans
    ((card_roots' (fiberPoly p.val b)).trans_eq (fiber_degree _))) ?_
  simpa only [card_univ, ZMod.card] using
    (Finset.card_le_card_of_injOn (s := univ) (t := lastFiber p b) f
      (fun r _ ↦ hf r) hi.injOn)

theorem Annulus.product (hb : Annulus p b) :
    ∏ x ∈ lastFiber p b, -x = -(p.val * b) := by
  let P := fiberPoly p.val b
  have hs := IsAlgClosed.splits P
  have hm : P.Monic := by
    apply monic_X_pow_sub
    rw [degree_X_add_C]
    exact_mod_cast p.property.one_lt
  have hn : P.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, ← hs.natDegree_eq_card_roots]
    exact hb.card_last.trans (fiber_degree _).symm
  have he := hs.eval_eq_prod_roots 0
  rw [hm.leadingCoeff, one_mul] at he
  simp only [zero_sub] at he
  change (Multiset.map _ P.roots.toFinset.val).prod = _
  rw [Multiset.toFinset_val, hn.dedup, ← he]
  simp [P, fiberPoly, p.property.ne_zero]

lemma Annulus.split_last (hb : Annulus p b) (hx : x ∈ lastFiber p b) :
    x ∈ totallyPadic p := by
  apply mem_totallyPadic.mpr
  intro σ
  obtain ⟨a,ha⟩ := hb.at_prime σ
  have hh := congrArg σ (last_iff.mp hx)
  rw [map_pow, map_add, map_mul, map_natCast, ← ha] at hh
  obtain ⟨u,hu⟩ := split_fiber a hh
  exact ⟨u,hu⟩

lemma Annulus.integral_last (hb : Annulus p b) (hx : x ∈ lastFiber p b) :
    IsIntegral ℤ x := by
  apply (Emb.isIntegral_iff x).mpr
  intro v hv
  by_contra! h
  have he := v.isNonarchimedean hv x (p.val*b)
  rw [← last_iff.mp hx, map_pow, map_mul, hb.finite v hv, mul_one] at he
  have hl := pow_lt_pow_right₀ h p.property.one_lt
  rw [pow_one] at hl
  exact hl.not_ge (he.trans (max_le le_rfl ((abv_prime_le p hv).trans h.le)))

lemma Annulus.expanding (hp : 7 ≤ p.val) (hb : Annulus p b) (hx : x ∈ lastFiber p b)
    {v : Emb A} (hv : v.base = none) : 1 < v.abv x := by
  by_contra! h
  have H := v.abv.add_le (x^p.val) (-x)
  rw [last_iff.mp hx, add_right_comm, add_neg_cancel, zero_add, map_mul,
      abv_prime p hv, v.abv.map_neg, ← last_iff.mp hx, map_pow] at H
  have hh := pow_le_one₀ (v.abv.nonneg x) h (n := p.val)
  have he : (7:ℝ) ≤ p.val := by exact_mod_cast hp
  linarith [(hb.complex v hv).2, mul_le_mul_of_nonneg_right he (v.abv.nonneg b)]

end TruthMines.Results.Fili

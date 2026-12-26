module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.ThickRoots

/-!
# Resolving small discrepancies in split fibres

Work modulo p² after zooming in on one residue class. Roots inside
the class give monic linear factors. Those outside give affine factors
whose slopes are multiples of p, so their product is still affine.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.ThickRoots

open Finset Polynomial

variable {p h m : ℕ} [Fact p.Prime] {ι : Type*}

private lemma common_power (s : Finset ι) (x : ι → ZMod (p^2)) (c : ZMod (p^2))
    (he : ∀ i ∈ s, red p (x i) = red p c) :
    (X - C c)^(s.card - 1) ∣ ∏ i ∈ s, (X - C (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let U := X - C c
    let P := ∏ j ∈ s, (X - C (x j))
    have hj (j) (hj : j ∈ s) := he j (mem_insert_of_mem hj)
    have h₀ : (P - U^s.card).map (red p) = 0 := by
      rw [Polynomial.map_sub, sub_eq_zero, Polynomial.map_pow, ← prod_const,
        show P = _ from rfl, Polynomial.map_prod]
      refine prod_congr rfl fun j ht => ?_
      simp only [U, Polynomial.map_sub, map_X, map_C, hj j ht]
    have h₁ : ((X - C (x i)) - U) * (P - U^s.card) = 0 := by
      apply mul_zero_of_map _ h₀
      simp only [U, Polynomial.map_sub, map_X, map_C, he i (mem_insert_self _ _), sub_self]
    have h₂ : U^s.card ∣ U * P := by
      exact (pow_dvd_pow U (by omega : s.card ≤ (s.card - 1) + 1)).trans
        (by rw [pow_succ' U]; exact mul_dvd_mul_left _ (ih hj))
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel, prod_insert hi]
    change U ^ s.card ∣ (X - C (x i)) * P
    have e : (X - C (x i)) * P = U * P + ((X - C (x i)) - U) * U^s.card := by
      rw [← sub_eq_zero]
      convert h₁ using 1
      ring
    rw [e]
    exact dvd_add h₂ (dvd_mul_left _ _)

/-- Data of the reduction modulo p² of a normalized split polynomial. -/
structure Fibre (p : ℕ) (ι : Type*) where
  inside : Finset ι
  roots : ι → ZMod (p^2)
  outside : (ZMod (p^2))[X]
  u : ZMod (p^2)
  nz : red p u ≠ 0
  reduction : outside.map (red p) = C (red p u)
  size : outside.natDegree ≤ 1

namespace Fibre

variable (A : Fibre p ι)

noncomputable def poly : (ZMod (p^2))[X] :=
  A.outside * ∏ i ∈ A.inside, (X - C (A.roots i))

def mult (t : ZMod p) : ℕ := #{i ∈ A.inside | red p (A.roots i) = t}

private noncomputable def base (h : ℕ) : (ZMod (p^2))[X] :=
  ∏ t : ZMod p, (X - C (t.val : ZMod (p^2))) ^ (A.mult t / h)

lemma reduce_poly : A.poly.map (red p) =
    C (red p A.u) * ∏ i ∈ A.inside, (X - C (red p (A.roots i))) := by
  simp only [poly, Polynomial.map_mul, A.reduction, Polynomial.map_prod, Polynomial.map_sub,
    map_X, map_C]

private lemma nonzero : A.poly.map (red p) ≠ 0 := by
  rw [reduce_poly]
  exact mul_ne_zero (C_ne_zero.mpr A.nz) (prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)

private lemma degree : (A.poly.map (red p)).natDegree = A.inside.card := by
  rw [reduce_poly, natDegree_C_mul A.nz, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private lemma root_count (t : ZMod p) : rootMultiplicity t (A.poly.map (red p)) = A.mult t := by
  classical
  have hn := A.nonzero
  rw [reduce_poly] at hn ⊢
  rw [rootMultiplicity_mul hn, rootMultiplicity_C, zero_add, mult, card_filter]
  generalize A.inside = s
  clear hn
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, rootMultiplicity_mul (mul_ne_zero
      (X_sub_C_ne_zero _) (prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, ih]
    simp only [eq_comm (a := t)]

private lemma lift (hd : ∀ t, h ∣ A.mult t) :
    Lift h A.poly (A.base h) A.u ∧ A.inside.card = h * (A.base h).natDegree := by
  let : Fact (1 < p^2) := ⟨Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt⟩
  have hm : (A.base h).Monic :=
    monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  have hr : A.poly.map (red p) = C (red p A.u) * ((A.base h).map (red p))^h := by
    rw [reduce_poly, base, Polynomial.map_prod, ← prod_pow, ← prod_fiberwise A.inside
      (fun i => red p (A.roots i)) (fun i => X - C (red p (A.roots i)))]
    congr 1
    refine prod_congr rfl fun t _ => ?_
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, map_natCast,
      ZMod.natCast_zmod_val, ← pow_mul, Nat.div_mul_cancel (hd t), mult, ← prod_const]
    refine prod_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  have hcard := A.degree.symm
  rw [hr, natDegree_C_mul A.nz, (hm.map _).natDegree_pow, hm.natDegree_map] at hcard
  refine ⟨⟨hm, A.nz, hr, ?_, ?_⟩, hcard⟩
  · apply dvd_mul_of_dvd_right
    rw [base, ← prod_pow, ← prod_fiberwise A.inside (fun i => red p (A.roots i))
      (fun i => X - C (A.roots i))]
    refine prod_dvd_prod_of_dvd _ _ fun t _ => ?_
    have ht := common_power (A.inside.filter fun i => red p (A.roots i) = t) A.roots
      (t.val : ZMod (p^2)) (fun i hi => by
        rw [map_natCast, ZMod.natCast_zmod_val, (mem_filter.mp hi).2])
    rw [← pow_mul]
    refine (pow_dvd_pow _ ?_).trans ht
    change A.mult t / h * (h - 1) ≤ A.mult t - 1
    rw [Nat.mul_sub, Nat.div_mul_cancel (hd t), mul_one]
    have := Nat.div_mul_cancel (hd t)
    by_cases hz : A.mult t / h = 0
    · rw [hz, zero_mul] at this
      omega
    exact Nat.sub_le_sub_left (Nat.pos_of_ne_zero hz) _
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, hcard]
    have := A.size
    omega

/-- Each residual class retains all but at most one copy of any lift
of that root modulo p². -/
lemma retained (c : ZMod (p^2)) :
    (X - C c)^(A.mult (red p c) - 1) ∣ A.poly := by
  apply dvd_mul_of_dvd_right
  rw [← prod_filter_mul_prod_filter_not A.inside (fun i => red p (A.roots i) = red p c)]
  apply dvd_mul_of_dvd_left
  exact common_power _ _ c fun i hi => (mem_filter.mp hi).2

lemma sum_mult : ∑ t, A.mult t = A.inside.card := by
  simpa [mult] using (sum_fiberwise A.inside (fun i => red p (A.roots i)) (fun _ => 1 : ι → ℕ))

/-- After reduction, either the polynomials agree or the residual root
sets are disjoint. -/
lemma equal_or_disjoint (B : Fibre p ι) {z : ZMod (p^2)} (he : A.poly - B.poly = C z) :
    (∀ t, A.mult t = B.mult t) ∨
      red p z ≠ 0 ∧ ∀ t, A.mult t = 0 ∨ B.mult t = 0 := by
  have h := congrArg (Polynomial.map (red p)) he
  rw [Polynomial.map_sub, Polynomial.map_C] at h
  by_cases hz : red p z = 0
  · rw [hz, map_zero, sub_eq_zero] at h
    left
    intro t
    rw [← root_count, h, root_count]
  · refine Or.inr ⟨hz, ?_⟩
    intro r
    by_contra! hne
    have ha := (rootMultiplicity_pos A.nonzero (x := r)).mp
      (by rw [root_count]; exact Nat.pos_of_ne_zero hne.1)
    have hb := (rootMultiplicity_pos B.nonzero (x := r)).mp
      (by rw [root_count]; exact Nat.pos_of_ne_zero hne.2)
    apply hz
    rw [← eval_C (x := r) (a := red p z), ← h, eval_sub, ha, hb, sub_self]

/-- Equality of the residual multiplicities follows from mere congruence
modulo a p-power at least five. -/
theorem equal_mult (B : Fibre p ι) (hsize : A.inside.card = B.inside.card)
    {z : ZMod (p^2)} (he : A.poly - B.poly = C z) (hh : 5 ≤ p^m)
    (hg : ∀ t, (↑(p^m : ℕ) : ℤ) ∣ (A.mult t : ℤ) - B.mult t) (t : ZMod p) :
    A.mult t = B.mult t := by
  obtain heq | ⟨hz, hdis⟩ := A.equal_or_disjoint B he
  · exact heq t
  have hdiv (r : ZMod p) : p^m ∣ A.mult r ∧ p^m ∣ B.mult r := by
    have hd := hg r
    rcases hdis r with hr | hr
    · simp [hr] at hd ⊢
      exact_mod_cast hd
    · simp [hr] at hd ⊢
      exact_mod_cast hd
  obtain ⟨hA, ha⟩ := A.lift fun r => (hdiv r).1
  obtain ⟨hB, hb⟩ := B.lift fun r => (hdiv r).2
  by_cases hempty : B.inside.card = 0
  · simp [mult, card_eq_zero.mp (hsize.trans hempty), card_eq_zero.mp hempty]
  have hpos : 0 < (B.base (p^m)).natDegree := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hb
    exact hempty hb
  have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p^m)
    (ha.symm.trans (hsize.trans hb))
  exact (incompatible hA hB he hz hh hpos heq).elim

end Fibre

end TruthMines.Results.ProuhetTarryEscottDivisibility.ThickRoots

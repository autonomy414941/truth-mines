module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic.Ring

/-!
# An obstruction to lifting two split fibres modulo a prime square

Suppose two polynomials over ℤ/p² differ by a constant nonzero modulo p.
Their reductions cannot both be scalar multiples of h-th powers of positive
degree, for a p-power h ≥ 5, if each polynomial retains at least h−1 copies
of the corresponding monic factor and grows by at most one degree on lifting.

The lost copy accounts for the first-order perturbation of a repeated
linear factor. The extra degree allows factors from outside the residue
class under consideration.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.ThickRoots

open Finset Polynomial

variable {p m : ℕ}

/-- The residue homomorphism at a prime square. -/
def red (p : ℕ) : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) _

variable [Fact p.Prime]

lemma mul_zero_of_red {x y : ZMod (p^2)} (hx : red p x = 0) (hy : red p y = 0) :
    x * y = 0 := by
  have hd (a : ZMod (p^2)) (ha : red p a = 0) : p ∣ a.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (red p), ZMod.natCast_zmod_val, ha]
  have h : p^2 ∣ x.val * y.val :=
    (dvd_of_eq (sq p)).trans (mul_dvd_mul (hd x hx) (hd y hy))
  simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h

lemma unit_of_red {x : ZMod (p^2)} (hx : red p x ≠ 0) : IsUnit x := by
  have h : ¬ p ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (red p), ZMod.natCast_zmod_val]
    exact hx
  simpa using (ZMod.isUnit_iff_coprime x.val (p^2)).mpr
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).pow_left 2).symm

lemma mul_zero_of_map {P Q : (ZMod (p^2))[X]}
    (hP : P.map (red p) = 0) (hQ : Q.map (red p) = 0) : P * Q = 0 := by
  ext i
  rw [coeff_zero, coeff_mul]
  apply sum_eq_zero
  intro j _
  apply mul_zero_of_red
  · rw [← coeff_map, hP, coeff_zero]
  · rw [← coeff_map, hQ, coeff_zero]

private lemma pow_eq_of_map {P Q : (ZMod (p^2))[X]} (h : P.map (red p) = Q.map (red p))
    (hm : m ≠ 0) : P^(p^m) = Q^(p^m) := by
  rw [← sub_eq_zero, ← geom_sum₂_mul]
  apply mul_zero_of_map _ (by rw [Polynomial.map_sub, h, sub_self])
  rw [Polynomial.map_sum]
  have e : (∑ i ∈ range (p^m), (P^i * Q^(p^m - 1 - i)).map (red p)) =
      ∑ _i ∈ range (p^m), (Q.map (red p))^(p^m - 1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, h, ← pow_add,
      Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))]
  rw [e, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hm,
    zero_mul]

omit [Fact p.Prime] in
/-- At least one interior coefficient survives after truncating at degree h−1. -/
private lemma interior_choose (hp : p.Prime) (hh : 5 ≤ p^m) :
    ∃ j : ℕ, 3 ≤ j ∧ j < p^m - 1 ∧ ¬ p^2 ∣ (p^m + 1).choose j := by
  have hm : m ≠ 0 := by rintro rfl; simp at hh
  have hj : ∃ j : ℕ, 3 ≤ j ∧ j < p^m - 1 ∧ j.factorization p = m - 1 := by
    cases m with
    | zero => contradiction
    | succ m =>
      by_cases h : 3 ≤ p^m
      · refine ⟨p^m, h, ?_, by rw [Nat.factorization_pow_self hp]; rfl⟩
        rw [pow_succ]
        have := Nat.mul_le_mul_left (p^m) hp.two_le
        omega
      have he : m = 0 := by
        by_contra hn
        have hle : p ≤ p^m := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p hn)
        rw [pow_succ] at hh
        have ht := Nat.mul_le_mul (show p^m ≤ 2 by omega) (show p ≤ 2 by omega)
        omega
      subst m
      rw [pow_one] at hh
      refine ⟨3, le_rfl, by rw [pow_one]; omega, Nat.factorization_eq_zero_of_lt (by omega)⟩
  obtain ⟨j, hj, hj', hv⟩ := hj
  refine ⟨j, hj, hj', fun hd => ?_⟩
  have hc : Nat.Coprime p (p^m+1) := by
    rw [hp.coprime_iff_not_dvd, Nat.dvd_add_right (dvd_pow_self p hm)]
    exact hp.not_dvd_one
  have ht := dvd_mul_of_dvd_left hd (p^m + 1 - j)
  rw [← Nat.choose_mul_succ_eq] at ht
  have hd' := (hc.pow_left 2).dvd_of_dvd_mul_right ht
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega : j ≤ p^m)).ne',
    Nat.factorization_choose_prime_pow hp (by omega) (by omega), hv] at hd'
  omega

/-- The reduction of the translated (h+1)-st power modulo V^(h−1)
has degree at least 3 deg V. -/
private lemma high_degree {u c : ZMod (p^2)} (hu : IsUnit u) (hc : IsUnit c)
    {V L : (ZMod (p^2))[X]} (hv : V.Monic) (hd : 0 < V.natDegree)
    (hh : 5 ≤ p^m) (hl : L.natDegree ≤ V.natDegree + 1)
    (he : V^(p^m - 1) ∣ C u * (V + C c)^(p^m + 1) - L) : False := by
  let : Fact (1 < p^2) := ⟨Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt⟩
  let P := C u * (X + C c)^(p^m + 1)
  let T := P %ₘ (X ^ (p^m - 1))
  have hr : X^(p^m - 1) ∣ T - P := dvd_modByMonic_sub _ _
  obtain ⟨j, hj, hj', hjp⟩ := interior_choose (Fact.out : p.Prime) hh
  have hn : T.coeff j ≠ 0 := by
    have e := X_pow_dvd_iff.mp hr j hj'
    rw [coeff_sub, sub_eq_zero] at e
    rw [e, coeff_C_mul, coeff_X_add_C_pow, Ne, hu.mul_right_eq_zero,
      (hc.pow _).mul_right_eq_zero, ZMod.natCast_eq_zero_iff]
    exact hjp
  have hlo : 3 ≤ T.natDegree := hj.trans (le_natDegree_of_ne_zero hn)
  have hhi : T.natDegree < p^m - 1 := by
    have hne : (X : (ZMod (p^2))[X]) ^ (p^m - 1) ≠ 1 := by
      intro hx
      have := congrArg natDegree hx
      rw [natDegree_X_pow, natDegree_one] at this
      omega
    simpa only [natDegree_X_pow] using natDegree_modByMonic_lt P (monic_X_pow _) hne
  have he' : V^(p^m - 1) ∣ T.comp V - L := by
    obtain ⟨B, hB⟩ := hr
    have hx := congrArg (fun f => f.comp V) hB
    simp only [P, sub_comp, pow_comp, add_comp, X_comp, C_comp, mul_comp] at hx
    rw [← sub_add_sub_cancel _ (C u * (V + C c)^(p^m + 1)) _, hx]
    exact dvd_add (dvd_mul_right _ _) he
  have ht : T ≠ 0 := by rintro hz; simp [hz] at hn
  have heq : (T.comp V).natDegree = T.natDegree * V.natDegree :=
    natDegree_comp_eq_of_mul_ne_zero (by simp [hv.leadingCoeff, ht])
  have hlt : L.natDegree < (T.comp V).natDegree := by
    rw [heq]
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right V.natDegree hlo)
  have hne : T.comp V - L ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz] at hlt
    exact hlt.false
  have := (hv.pow _).natDegree_le_of_dvd hne he'
  rw [hv.natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt hlt, heq] at this
  exact (Nat.mul_lt_mul_of_pos_right hhi hd).not_ge this

/-- Shape of a split fibre whose residual root multiplicities are all
divisible by h. Here P reduces to a nonzero scalar times U^h. -/
structure Lift (h : ℕ) (P U : (ZMod (p^2))[X]) (u : ZMod (p^2)) : Prop where
  monic : U.Monic
  nz : red p u ≠ 0
  reduction : P.map (red p) = C (red p u) * (U.map (red p))^h
  retained : U^(h-1) ∣ P
  size : P.natDegree ≤ h * U.natDegree + 1

variable {P Q U V : (ZMod (p^2))[X]} {u v z : ZMod (p^2)}

private lemma Lift.expansion (hP : Lift (p^m) P U u) :
    ∃ L, L.map (red p) = 0 ∧ L.natDegree ≤ U.natDegree + 1 ∧
      P = C u * U^(p^m) + U^(p^m - 1) * L := by
  let : Fact (1 < p^2) := ⟨Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt⟩
  have hh : 0 < p^m := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨D, hD⟩ := hP.retained
  have hn : D.natDegree ≤ U.natDegree + 1 := by
    by_cases hz : D = 0
    · simp [hz]
    have h := hP.size
    rw [hD, (hP.monic.pow _).natDegree_mul' hz, hP.monic.natDegree_pow,
      Nat.sub_mul, one_mul] at h
    omega
  have hi : U^(p^m) = U^(p^m - 1) * U := by
    rw [← pow_succ, Nat.sub_add_cancel hh]
  refine ⟨D - C u * U, ?_, (natDegree_sub_le _ _).trans (max_le hn
    ((natDegree_C_mul_le _ _).trans (Nat.le_succ _))), ?_⟩
  · have h := hP.reduction
    rw [hD, Polynomial.map_mul, Polynomial.map_pow, ← Nat.sub_add_cancel hh,
      pow_succ (U.map (red p)) (p^m - 1), mul_left_comm (C _)] at h
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, sub_eq_zero]
    apply mul_left_cancel₀ (pow_ne_zero (p^m - 1) ((hP.monic.map (red p)).ne_zero))
    simpa only [Nat.sub_add_cancel hh] using h
  · rw [hD, hi]
    ring

private lemma Lift.translation (hP : Lift (p^m) P U u) (hQ : Lift (p^m) Q V v)
    (he : P - Q = C z) (hz : red p z ≠ 0)
    (hd : 0 < V.natDegree) (hd' : U.natDegree = V.natDegree) :
    ∃ c : ZMod (p^2), IsUnit c ∧ U.map (red p) = (V + C c).map (red p) := by
  have h := congrArg (Polynomial.map (red p)) he
  rw [Polynomial.map_sub, hP.reduction, hQ.reduction, Polynomial.map_C] at h
  have hu : red p u = red p v := by
    have hh : 0 < p^m * V.natDegree := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hd
    have ha := ((hP.monic.map (red p)).pow (p^m)).coeff_natDegree
    have hb := ((hQ.monic.map (red p)).pow (p^m)).coeff_natDegree
    rw [(hP.monic.map (red p)).natDegree_pow, hP.monic.natDegree_map, hd'] at ha
    rw [(hQ.monic.map (red p)).natDegree_pow, hQ.monic.natDegree_map] at hb
    have ht := congrArg (fun f => f.coeff (p^m * V.natDegree)) h
    simpa only [coeff_sub, coeff_C_mul, ha, hb, mul_one, coeff_C, ite_eq_right hh.ne',
      sub_eq_zero] using ht
  rw [← hu, ← mul_sub, ← sub_pow_char_pow] at h
  have hdeg := congrArg natDegree h
  rw [natDegree_C_mul hP.nz, natDegree_pow, natDegree_C, Nat.mul_eq_zero] at hdeg
  obtain ⟨c, hc⟩ := ZMod.castHom_surjective (dvd_pow_self p (by decide : 2 ≠ 0))
    ((U.map (red p) - V.map (red p)).coeff 0)
  change red p c = _ at hc
  have hdiff := eq_C_of_natDegree_eq_zero
    (hdeg.resolve_left (pow_pos (Fact.out : p.Prime).pos m).ne')
  rw [← hc] at hdiff
  refine ⟨c, unit_of_red ?_, ?_⟩
  · intro hn
    rw [hdiff, hn, map_zero, zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne', mul_zero] at h
    exact (C_ne_zero.mpr hz) h.symm
  · rw [Polynomial.map_add, Polynomial.map_C, add_comm, ← hdiff, sub_add_cancel]

/-- Two such lifts of equal positive residual degree cannot have a
constant difference which is a unit. -/
theorem incompatible (hP : Lift (p^m) P U u) (hQ : Lift (p^m) Q V v)
    (he : P - Q = C z) (hz : red p z ≠ 0) (hh : 5 ≤ p^m)
    (hd : 0 < V.natDegree) (hd' : U.natDegree = V.natDegree) : False := by
  obtain ⟨c, hc, hW⟩ := hP.translation hQ he hz hd hd'
  obtain ⟨L, hl, hld, hp⟩ := hP.expansion
  let W := V + C c
  have hm : m ≠ 0 := by rintro rfl; simp at hh
  have hw : U^(p^m) = W^(p^m) := pow_eq_of_map hW hm
  have h₁ : U^(p^m - 1) * L = W^(p^m - 1) * L := by
    rw [← sub_eq_zero, ← sub_mul]
    exact mul_zero_of_map (by rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_pow,
      hW, sub_self]) hl
  have h₂ : W^(p^m) * L = (V^(p^m) + C (c^(p^m))) * L := by
    rw [← sub_eq_zero, ← sub_mul]
    apply mul_zero_of_map _ hl
    simp only [W, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
      add_pow_char_pow, map_pow, sub_self]
  have hprod : P * W = C u * W^(p^m + 1) + (V^(p^m) + C (c^(p^m))) * L := by
    rw [hp, hw, h₁, add_mul, mul_assoc (C u), ← pow_succ, mul_right_comm _ L W,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p^m), h₂]
  apply high_degree (unit_of_red hP.nz) hc hQ.monic hd hh
    (L := C z * W - C (c^(p^m)) * L)
  · rw [hd'] at hld
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by rw [show W = V + C c from rfl, natDegree_add_C]; omega))
      ((natDegree_C_mul_le _ _).trans hld))
  · change _ ∣ C u * W^(p^m + 1) - _
    have ht : C u * W^(p^m + 1) - (C z * W - C (c^(p^m)) * L) =
        Q * W - V^(p^m) * L := by
      rw [← he, sub_mul, hprod]
      ring
    rw [ht]
    exact dvd_sub (dvd_mul_of_dvd_left hQ.retained _)
      (dvd_mul_of_dvd_left (pow_dvd_pow V (Nat.sub_le _ _)) _)

end TruthMines.Results.ProuhetTarryEscottDivisibility.ThickRoots

module

public import TruthMines.ProuhetTarryEscottDivisibility.SplitFibres

/-!
# Exact lifting of residue counts for ideal Prouhet–Tarry–Escott pairs

The ring can be ℤ or the p-adic integers. The argument uses a homomorphism
to ℤ/p² whose reduction modulo p has kernel (p). At a centre r, substitute
r + p^s X and divide every linear factor by its common p-power. The two
total exponents coincide because of the earlier residue counts.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

open Finset Polynomial ThickRoots
open scoped Classical

variable {p s m n : ℕ} {R : Type*} [CommRing R]

/-- Number of entries in one residue class modulo p^s. -/
noncomputable def residueCount (a : Fin n → R) (p s : ℕ) (r : R) : ℕ :=
  #{i | (p : R)^s ∣ a i - r}

private noncomputable def depth (p s : ℕ) (x : R) : ℕ :=
  ∑ j ∈ range s, if (p : R)^(j+1) ∣ x then 1 else 0

private lemma extract_factor (x : R) (p s : ℕ) :
    ∃ α β : R, (p : R)^s = (p : R)^(depth p s x) * α ∧
      x = (p : R)^(depth p s x) * β ∧
      ((p : R)^s ∣ x → α = 1) ∧ (¬ (p : R)^s ∣ x → (p : R) ∣ α ∧ ¬ (p : R) ∣ β) := by
  induction s with
  | zero => exact ⟨1, x, by simp [depth]⟩
  | succ s ih =>
    obtain ⟨α, β, ha, hb, hi, ho⟩ := ih
    have e : depth p (s+1) x = depth p s x + if (p : R)^(s+1) ∣ x then 1 else 0 :=
      sum_range_succ _ _
    rw [e]
    by_cases h : (p : R)^(s+1) ∣ x
    · have h' := (pow_dvd_pow (p : R) (Nat.le_succ s)).trans h
      rw [hi h', mul_one] at ha
      let y := h.choose
      have hy : x = (p : R)^(s+1) * y := h.choose_spec
      refine ⟨1, y, ?_, ?_, fun _ => rfl, fun hn => (hn h).elim⟩
      · rw [ite_eq_left h, mul_one, pow_succ, ha, pow_succ]
      · simp only [ite_eq_left h]
        exact hy.trans (by rw [pow_succ, ha, pow_succ])
    · refine ⟨α * p, β, ?_, ?_, fun h' => (h h').elim, fun _ => ⟨dvd_mul_left _ _, ?_⟩⟩
      · rw [ite_eq_right h, add_zero, pow_succ, ha, mul_assoc]
      · simpa only [ite_eq_right h, add_zero] using hb
      by_cases h' : (p : R)^s ∣ x
      · rw [hi h', mul_one] at ha
        intro hd
        apply h
        rw [pow_succ, ha]
        exact (mul_dvd_mul_left _ hd).trans (dvd_of_eq hb.symm)
      · exact (ho h').2

private lemma depth_sum (a : Fin n → R) (p s : ℕ) (r : R) :
    (∑ i, depth p s (a i - r)) = ∑ j ∈ range s, residueCount a p (j+1) r := by
  simp only [depth, residueCount, card_filter]
  rw [sum_comm]

variable [Fact p.Prime]

private lemma outside_product {ι : Type*} (T : Finset ι) (α β : ι → ZMod (p^2))
    (h : ∀ i ∈ T, red p (α i) = 0 ∧ red p (β i) ≠ 0) :
    ∃ u v : ZMod (p^2), red p u ≠ 0 ∧ red p v = 0 ∧
      (∏ i ∈ T, (C (α i) * X - C (β i))) = C u + C v * X := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨u, v, hu, hv, he⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨ha, hb⟩ := h i (mem_insert_self _ _)
    refine ⟨-β i * u, α i * u - β i * v, by simp [hb, hu], by simp [ha, hv], ?_⟩
    rw [prod_insert hi, he]
    have hz : C (α i) * C v = (0 : (ZMod (p^2))[X]) := by
      rw [← map_mul, mul_zero_of_red ha hv, map_zero]
    rw [map_mul, map_neg, map_sub, map_mul, map_mul]
    rw [← sub_eq_zero]
    convert congrArg (· * X^2) hz using 1 <;> ring

variable [IsDomain R] [CharZero R] (σ : R →+* ZMod (p^2))

/- The only possible nonconstant outside factors modulo 4 come from
the other child of the same parent. Each contributes the same factor
1 + 2X up to a unit, and two copies cancel. -/
private lemma binary_outside (σ : R →+* ZMod (2^2))
    (hσ : ∀ x : R, red 2 (σ x) = 0 ↔ (2 : R) ∣ x)
    (a : Fin n → R) (j : ℕ) (r : R) (α β : Fin n → R)
    (hα : ∀ i, (2 : R)^(j+1) = (2 : R)^(depth 2 (j+1) (a i - r)) * α i)
    (hβ : ∀ i, a i - r = (2 : R)^(depth 2 (j+1) (a i - r)) * β i)
    (ho : ∀ i, ¬ (2 : R)^(j+1) ∣ a i - r → ¬ (2 : R) ∣ β i)
    (hc : 2 ∣ residueCount a 2 (j+1) (r + 2^j)) :
    (∏ i ∈ univ.filter (fun i => ¬ (2 : R)^(j+1) ∣ a i - r),
      (C (σ (α i)) * X - C (σ (β i)))).natDegree = 0 := by
  let T := univ.filter fun i => ¬ (2 : R)^(j+1) ∣ a i - r
  let S (i) := (2 : R)^(j+1) ∣ a i - (r + 2^j)
  have hn : (2 : R)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcard : 2 ∣ (T.filter S).card := by
    have he : T.filter S = univ.filter S := by
      rw [show T = _ from rfl, filter_filter]
      refine filter_congr fun i _ => and_iff_right_of_imp ?_
      intro hi hh
      unfold S at hi
      rw [sub_add_eq_sub_sub] at hi
      have hd := (dvd_sub_right hh).mp hi
      rw [pow_succ] at hd
      have hb : (2 : R) ∣ 1 := (mul_dvd_mul_iff_left hn).mp (by rwa [mul_one])
      have hz := (hσ _).mpr hb
      simp at hz
    rw [he]
    simpa [S, residueCount] using hc
  let U : (ZMod (2^2))[X] := 1 + C 2 * X
  have hU : U^2 = 1 := by
    have hz : C (2 : ZMod (2^2)) * C 2 = 0 := by
      rw [← map_mul, show (2 : ZMod (2^2)) * 2 = 0 by decide, map_zero]
    have hz' : C (2 : ZMod (2^2)) + C 2 = 0 := by
      rw [← map_add, show (2 : ZMod (2^2)) + 2 = 0 by decide, map_zero]
    rw [show U = _ from rfl, add_sq, one_pow, mul_pow, sq (C _), hz, zero_mul,
      mul_one, ← mul_assoc, two_mul, hz', zero_mul, add_zero, add_zero]
  have hf (i) (hi : i ∈ T) : C (σ (α i)) * X - C (σ (β i)) =
      C (-σ (β i)) * (if S i then U else 1) := by
    have hi' := (mem_filter.mp hi).2
    have hb := ho i hi'
    let d := depth 2 (j+1) (a i - r)
    have hd : d < j+1 := by
      by_contra! h
      apply hi'
      rw [hβ i]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
    by_cases hj : d = j
    · have h₁ := hα i
      have h₂ := hβ i
      rw [show depth 2 (j+1) (a i - r) = j from hj, pow_succ] at h₁
      rw [show depth 2 (j+1) (a i - r) = j from hj] at h₂
      have ha := (mul_left_cancel₀ hn h₁).symm
      have hu : red 2 (σ (β i)) ≠ 0 := mt (hσ _).mp hb
      have hu' : red 2 (σ (β i)) = 1 :=
        (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
      have hs : S i := by
        unfold S
        rw [sub_add_eq_sub_sub, h₂, ← mul_sub_one, pow_succ, mul_dvd_mul_iff_left hn,
          ← hσ, map_sub, map_one, map_sub, map_one, hu', sub_self]
      have hv : -σ (β i) * 2 = 2 :=
        (show ∀ z : ZMod (2^2), red 2 z = 1 → -z * 2 = 2 by decide +kernel) _ hu'
      rw [ha, map_ofNat, ite_eq_left hs, show U = _ from rfl, mul_add, mul_one, ← mul_assoc,
        ← map_mul, hv, map_neg, sub_eq_add_neg, add_comm]
    · have hlt : d+2 ≤ j+1 := by omega
      have hdv : (2 : R)^2 ∣ α i := by
        apply (mul_dvd_mul_iff_left (pow_ne_zero d (by norm_num : (2 : R) ≠ 0))).mp
        rw [← pow_add, ← hα i]
        exact pow_dvd_pow _ hlt
      have hz := map_dvd σ hdv
      rw [map_pow, map_ofNat, show (2 : ZMod (2^2))^2 = 0 by decide, zero_dvd_iff] at hz
      have hs : ¬ S i := by
        intro hs
        unfold S at hs
        rw [sub_add_eq_sub_sub] at hs
        have hdi := (dvd_sub_left (dvd_refl _)).mp
          ((pow_dvd_pow (2 : R) (Nat.le_succ j)).trans hs)
        apply hb
        have he : (2 : R)^(d+1) ∣ a i - r := (pow_dvd_pow _ (by omega : d+1 ≤ j)).trans hdi
        rw [hβ i, pow_succ] at he
        exact (mul_dvd_mul_iff_left (pow_ne_zero d (by norm_num : (2 : R) ≠ 0))).mp he
      simp [hz, hs]
  change (∏ i ∈ T, (C (σ (α i)) * X - C (σ (β i)))).natDegree = 0
  obtain ⟨l, hl⟩ := hcard
  rw [prod_congr rfl hf, prod_mul_distrib, ← prod_filter, prod_const, hl, pow_mul,
    hU, one_pow, mul_one, ← map_prod, natDegree_C]

private lemma normalize (hσ : ∀ x : R, red p (σ x) = 0 ↔ (p : R) ∣ x)
    (a : Fin n → R) (s : ℕ) (r : R) :
    ∃ (A : Fibre p (Fin n)) (P : R[X]),
      (∏ i, (X - C (a i))).comp (C r + C ((p : R)^s) * X) =
        C ((p : R)^(∑ j ∈ range s, residueCount a p (j+1) r)) * P ∧
      P.map σ = A.poly ∧ A.inside.card = residueCount a p s r ∧
      (∀ t : ZMod p, A.mult t = residueCount a p (s+1) (r + (p : R)^s * t.val)) ∧
      (p = 2 → (∀ j, s = j+1 → 2 ∣ residueCount a p s (r + (p : R)^j)) →
        A.outside.natDegree = 0) := by
  let : Fact (1 < p^2) := ⟨Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt⟩
  choose α β hα hβ hi ho using fun i => extract_factor (a i - r) p s
  let S := univ.filter fun i => (p : R)^s ∣ a i - r
  let T := univ.filter fun i => ¬ (p : R)^s ∣ a i - r
  let g (i : Fin n) : R[X] := C (α i) * X - C (β i)
  let E := ∏ i ∈ T, (C (σ (α i)) * X - C (σ (β i)))
  obtain ⟨u, v, hu, hv, he⟩ := outside_product T (fun i => σ (α i)) (fun i => σ (β i))
    (fun i ht => by
      rw [hσ, Ne, hσ]
      exact ho i (mem_filter.mp ht).2)
  change E = C u + C v * X at he
  let A : Fibre p (Fin n) := {
    inside := S
    roots := fun i => σ (β i)
    outside := E
    u := u
    nz := hu
    reduction := by
      rw [he, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, hv, map_zero, zero_mul,
        add_zero]
    size := by
      rw [he]
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp))) }
  refine ⟨A, ∏ i, g i, ?_, ?_, rfl, ?_, ?_⟩
  · rw [Polynomial.prod_comp, ← depth_sum, ← prod_pow_eq_pow_sum, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hf := congrArg (C : R →+* R[X]) (hβ i)
    rw [map_sub, map_mul, sub_eq_iff_eq_add] at hf
    rw [sub_comp, X_comp, C_comp, hα i, map_mul, hf]
    unfold g
    ring
  · rw [Polynomial.map_prod, ← prod_filter_mul_prod_filter_not univ
      (fun i => (p : R)^s ∣ a i - r), mul_comm]
    unfold Fibre.poly
    refine congrArg₂ (· * ·) ?_ ?_
    · simp only [A, E, T, g, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X]
    · refine prod_congr rfl fun i ht => ?_
      simp only [A, g, hi i (mem_filter.mp ht).2, map_one, one_mul, Polynomial.map_sub,
        map_X, map_C]
  · intro t
    change #{i ∈ S | red p (σ (β i)) = t} = _
    rw [show S = _ from rfl, filter_filter, residueCount]
    congr 1
    refine filter_congr fun i _ => ?_
    rw [sub_add_eq_sub_sub]
    by_cases h : (p : R)^s ∣ a i - r
    · have hq := hα i
      rw [hi i h, mul_one] at hq
      have hy : a i - r = (p : R)^s * β i := (hβ i).trans (by rw [← hq])
      have hn : (p : R)^s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [and_iff_right h, hy, ← mul_sub, pow_succ (p : R), mul_dvd_mul_iff_left hn,
        ← hσ, map_sub, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
    · exact iff_of_false (fun hx => h hx.1) (fun hd =>
        h ((dvd_sub_left (dvd_mul_right _ _)).mp
          ((pow_dvd_pow _ (Nat.le_succ s)).trans hd)))
  · intro hp hc
    subst p
    cases s with
    | zero => simp [A, E, T]
    | succ j =>
      have h := binary_outside σ (by simpa using hσ) a j r α β
        (by simpa using hα) (by simpa using hβ) (by
          simpa using fun i hi' => (ho i hi').2) (by simpa using hc j rfl)
      simpa [A, E, T] using h

/-- Two lists matching at earlier levels yield normalized split fibres
of the same size, still differing only by a constant. -/
theorem normalized_pair (hσ : ∀ x : R, red p (σ x) = 0 ↔ (p : R) ∣ x)
    {a b : Fin n → R} {c : R}
    (he : (∏ i, (X - C (a i))) - (∏ i, (X - C (b i))) = C c)
    (hb : ∀ j ≤ s, ∀ r, residueCount a p j r = residueCount b p j r)
    (r : R) :
    ∃ (A B : Fibre p (Fin n)) (z : ZMod (p^2)), A.poly - B.poly = C z ∧
      A.inside.card = B.inside.card ∧ A.inside.card = residueCount a p s r ∧
      (∀ t : ZMod p, A.mult t = residueCount a p (s+1) (r + (p : R)^s * t.val)) ∧
      (∀ t : ZMod p, B.mult t = residueCount b p (s+1) (r + (p : R)^s * t.val)) ∧
      (p = 2 → (∀ j, s = j+1 → 2 ∣ residueCount a p s (r + (p : R)^j)) →
        A.outside.natDegree = 0) := by
  obtain ⟨A, P, ha, ha', hca, hma, h0a⟩ := normalize σ hσ a s r
  obtain ⟨B, Q, hq, hq', hcb, hmb, -⟩ := normalize σ hσ b s r
  have hsum : (∑ j ∈ range s, residueCount a p (j+1) r) =
      ∑ j ∈ range s, residueCount b p (j+1) r :=
    sum_congr rfl fun j hj => hb _ (mem_range.mp hj) _
  have ht := congrArg (fun f => f.comp (C r + C ((p : R)^s) * X)) he
  rw [sub_comp, C_comp, ha, hq, hsum, ← mul_sub] at ht
  let D := (p : R)^(∑ j ∈ range s, residueCount b p (j+1) r)
  change C D * (P-Q) = C c at ht
  have h0 := congrArg (Polynomial.eval 0) ht
  rw [eval_mul, eval_C, eval_C] at h0
  have hd : D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpq : P-Q = C ((P-Q).eval 0) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd)
    rw [ht, ← map_mul, h0]
  have ht' := congrArg (Polynomial.map σ) hpq
  rw [Polynomial.map_sub, ha', hq', map_C] at ht'
  exact ⟨A, B, _, ht', hca.trans ((hb s le_rfl r).trans hcb.symm), hca, hma, hmb, h0a⟩

/-- For split monic polynomials differing by a constant, exact agreement
through level s and congruence modulo p^m at level s+1 imply exact
agreement there, provided p^m ≥ 5. -/
theorem lift_residue_counts (hσ : ∀ x : R, red p (σ x) = 0 ↔ (p : R) ∣ x)
    {a b : Fin n → R} {c : R}
    (he : (∏ i, (X - C (a i))) - (∏ i, (X - C (b i))) = C c)
    (hb : ∀ j ≤ s, ∀ r, residueCount a p j r = residueCount b p j r)
    (hh : 5 ≤ p^m)
    (hg : ∀ r : R, (↑(p^m : ℕ) : ℤ) ∣
      (residueCount a p (s+1) r : ℤ) - residueCount b p (s+1) r)
    (r : R) : residueCount a p (s+1) r = residueCount b p (s+1) r := by
  obtain ⟨A, B, z, ht', hsize, _, hma, hmb, _⟩ := normalized_pair σ hσ he hb r
  have hh' := A.equal_mult B hsize ht' hh
    (fun t => by rw [hma, hmb]; exact hg _) 0
  simpa [hma, hmb] using hh'

end TruthMines.ProuhetTarryEscottDivisibility

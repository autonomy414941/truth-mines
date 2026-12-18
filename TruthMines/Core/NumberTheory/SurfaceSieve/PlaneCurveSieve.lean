module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Planar Bézout bounds, second-moment curve packing, and multi-prime modular sieving

Surface-agnostic planar sieve infrastructure over `ℚ²` shared between `CubicSurfaces`
and `DelPezzoDegreeTwo`:

* **Coprime polynomial power relations and rational plane Bézout**: `relation_of_powers`,
  finite monomial grids and plane Lagrange interpolation (`Plane`, `Curve`, `Grid`, `powerIndex`,
  `grid_covers`, `grid_ext`, `card_bound`, `separator`, `interpolate`), and uniform rational
  intersection cardinality bound `plane_bezout` (`#s ≤ (2 * d + 1)²`).
* **Incidence moments and set packing**: `second_moment`, `diagonal_sum`,
  `packing`, and large-class energy bounds (`large`, `large_mass`, `large_energy`,
  `collisions`).
* **Curve non-concentration and class selection**: `locus`, `Sparse`, `traces`, `rich`,
  `rich_mass`, `rich_energy`, `rich_witness`, and `select_class`.
* **Chebyshev prime supply, modular labels, and multi-prime iteration**: `large_divisors`,
  `prime_supply`, `fresh_primes`, `Label`, `budget`, `stock`, `Good`, `sieve_step`, `Close`,
  `iterate_sieve`, and dyadic exponent scaling (`choose_sieve_scale`, `dyadic_chart_bound`).
-/

@[expose] public noncomputable section

open Finset Filter MvPolynomial
open scoped Classical

namespace TruthMines.Core.NumberTheory.SurfaceSieve

/-! ## Linear independence along powers of two coprime elements -/

private lemma first_term {R : Type} [CommRing R] {n : ℕ} (a : R) (f : Fin n → R)
    (i : Fin n) (h : ∀ j < i, f j = 0) :
    ∃ b, ∑ j, a ^ (j : Fin n).val * f j = a ^ i.val * (f i + a * b) := by
  refine ⟨∑ j ∈ univ.erase i, a ^ (j.val - (i.val + 1)) * f j, ?_⟩
  rw [← add_sum_erase _ _ (mem_univ i), mul_add, add_right_inj, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with l | g
  · simp [h j l]
  · have le : i.val + 1 ≤ j.val := g
    simp only [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le le]

lemma relation_of_powers {R : Type} [CommRing R] [IsDomain R] {p q : R} {n : ℕ}
    (hp : Prime p) (hq : ¬ p ∣ q)
    (f : Fin n → Fin n → R) (s : Fin n → Fin n → Prop)
    (hf : ∀ i j, ¬ s i j → f i j = 0)
    (hs : ∑ i, p ^ i.val * ∑ j, q ^ j.val * f i j = 0)
    (hex : ∃ i j, s i j) :
    ∃ i j a b, s i j ∧ f i j + q * a = p * b := by
  obtain ⟨i, hi, hmin⟩ := (univ.filter (fun i => ∃ j, s i j)).exists_min_image id
    (by simpa [filter_nonempty_iff] using hex)
  obtain ⟨j, hj, hjmin⟩ := (univ.filter (s i)).exists_min_image id
    (by simpa [filter_nonempty_iff] using (mem_filter.mp hi).2)
  obtain ⟨c, hc⟩ := first_term p (fun k => ∑ l, q ^ l.val * f k l) i (by
    intro k hk
    refine sum_eq_zero fun l _ => ?_
    have hn : ¬ s k l := fun h =>
      (not_le_of_gt hk) (hmin k (mem_filter.mpr ⟨mem_univ _, l, h⟩))
    rw [hf _ _ hn, mul_zero])
  obtain ⟨a, ha⟩ := first_term q (f i) j (by
    intro l hl
    exact hf _ _ fun h => (not_le_of_gt hl) (hjmin l (mem_filter.mpr ⟨mem_univ _, h⟩)))
  rw [hc, ha] at hs
  have hd : p ∣ q ^ j.val * (f i j + q * a) := by
    refine ⟨-c, ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hp.ne_zero))
  obtain ⟨b, hb⟩ := (hp.dvd_or_dvd hd).resolve_left (fun h => hq (hp.dvd_of_dvd_pow h))
  exact ⟨i, j, a, b, (mem_filter.mp hj).2, hb⟩

/-! ## Finite coefficient grids, plane interpolation, and uniform plane Bézout -/

abbrev Plane := Fin 2 → ℚ
abbrev Curve := MvPolynomial (Fin 2) ℚ
abbrev Grid (d : ℕ) := Fin 2 → Fin (d + 1)

def powerIndex {d : ℕ} (a : Grid d) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

lemma grid_covers {d : ℕ} {p : Curve} (hd : p.totalDegree ≤ d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
    ∃ a : Grid d, powerIndex a = m := by
  have hb (i : Fin 2) : m i ≤ d :=
    (degreeOf_le_iff.mp (degreeOf_le_totalDegree p i) m hm).trans hd
  exact ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hb i)⟩, Finsupp.ext fun _ => rfl⟩

lemma grid_ext {d : ℕ} {p : Curve} (hd : p.totalDegree ≤ d)
    (hz : ∀ a : Grid d, p.coeff (powerIndex a) = 0) : p = 0 := by
  apply MvPolynomial.ext
  intro m
  change p.coeff m = 0
  by_cases hm : m ∈ p.support
  · obtain ⟨a, rfl⟩ := grid_covers hd hm
    exact hz a
  exact notMem_support_iff.mp hm

lemma card_bound {ι : Type} [Fintype ι] {f : ι → Curve}
    (hi : LinearIndependent ℚ f) {d : ℕ} (hd : ∀ i, (f i).totalDegree ≤ d) :
    Fintype.card ι ≤ (d + 1) ^ 2 := by
  have h : LinearIndependent ℚ (fun i (a : Grid d) => (f i).coeff (powerIndex a)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hi g ?_
    apply grid_ext (d := d)
    · apply totalDegree_finsetSum_le
      intro i _
      rw [smul_eq_C_mul]
      exact (totalDegree_mul _ _).trans (by simpa using hd i)
    intro a
    simpa only [coeff_sum, coeff_smul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
      congrFun hg a
  simpa [Module.finrank_pi, Grid, Fintype.card_fun] using h.fintype_card_le_finrank

private def sepLine (x y : Plane) (i : Fin 2) : Curve :=
  C ((x i - y i)⁻¹) * (X i - C (y i))

lemma separator (x y : Plane) (h : x ≠ y) :
    ∃ p : Curve, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨sepLine x y i, ?_, ?_, ?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    simpa using totalDegree_sub_C_le (X i : Curve) (y i)
  · simp [sepLine, inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  · simp [sepLine]

lemma interpolate (s : Finset Plane) (x : s) :
    ∃ p : Curve, p.totalDegree ≤ #s ∧ ∀ y : s, eval y.val p = if y = x then 1 else 0 := by
  let t := s.erase x.val
  have hf (y : t) := separator x y (Ne.symm (mem_erase.mp y.property).1)
  choose f hd hx hy using hf
  refine ⟨∏ y : t, f y, (totalDegree_finsetProd _ _).trans ?_, fun y => ?_⟩
  · calc
      _ ≤ ∑ _ : t, 1 := sum_le_sum fun y _ => hd y
      _ ≤ #s := by simp [t]
  · rw [map_prod]
    by_cases h : y = x
    · simp [h, hx]
    · have hyt : y.val ∈ t := mem_erase.mpr ⟨fun e => h (Subtype.ext e), y.property⟩
      rw [ite_eq_right h]
      apply Finset.prod_eq_zero (mem_univ (⟨y.val, hyt⟩ : t))
      exact hy ⟨y.val, hyt⟩

private lemma bezout_independent {p q : Curve} {s : Finset Plane} (hp : Prime p) (hq : ¬ p ∣ q)
    (hs : ∀ x ∈ s, eval x p = 0 ∧ eval x q = 0)
    {u : s → Curve} (hu : ∀ x y, eval y.val (u x) = if y = x then 1 else 0)
    (n : ℕ) :
    LinearIndependent ℚ (fun t : Fin n × Fin n × s =>
      p ^ t.1.val * (q ^ t.2.1.val * u t.2.2)) := by
  refine Fintype.linearIndependent_iff.mpr fun g he t => ?_
  by_contra ht
  let f (i j : Fin n) : Curve := ∑ x, C (g (i, j, x)) * u x
  have he' : ∑ i, p ^ i.val * ∑ j, q ^ j.val * f i j = 0 := by
    simp only [Fintype.sum_prod_type, smul_eq_C_mul] at he
    simpa only [f, mul_sum, mul_left_comm, mul_assoc, mul_comm] using he
  obtain ⟨i, j, a, b, ⟨x, hx⟩, h⟩ :=
    relation_of_powers hp hq f (fun i j => ∃ x, g (i, j, x) ≠ 0)
      (by
        intro i j hij
        push Not at hij
        simp [f, hij]) he' ⟨t.1, t.2.1, t.2.2, ht⟩
  obtain ⟨h1, h2⟩ := hs x.val x.property
  apply hx
  simpa [f, h1, h2, hu] using congrArg (eval x.val) h

/-- Two curves of total degree at most `d`, the first prime and not dividing the second,
have at most `(2 * d + 1)²` common rational points. -/
theorem plane_bezout {p q : Curve} (hp : Prime p) (hq : ¬ p ∣ q)
    {d : ℕ} (hpd : p.totalDegree ≤ d) (hqd : q.totalDegree ≤ d)
    (s : Finset Plane) (hs : ∀ x ∈ s, eval x p = 0 ∧ eval x q = 0) :
    #s ≤ (2 * d + 1) ^ 2 := by
  choose u hd hu using interpolate s
  let n := #s + 1
  have h := bezout_independent hp hq hs hu n
  have hc := card_bound h (d := n * (2 * d) + #s) (by
    rintro ⟨i, j, x⟩
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_pow _ _)
      ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pow _ _) (hd x)))).trans ?_)
    rw [show n * (2 * d) = n * d + n * d by ring, add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul i.isLt.le hpd)
      (Nat.add_le_add_right (Nat.mul_le_mul j.isLt.le hqd) _))
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
  rw [← mul_assoc, ← sq, show n * (2 * d) + #s + 1 = n * (2 * d + 1) by dsimp [n]; ring,
    mul_pow] at hc
  exact le_of_mul_le_mul_left hc (pow_pos (Nat.succ_pos _) _)

/-! ## Incidence moments, set packing, and large residue-class energy -/

lemma second_moment {α β : Type} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] :
    ∑ y ∈ t, (#{x ∈ s | r x y}) ^ 2 =
      ∑ x ∈ s, ∑ z ∈ s, #{y ∈ t | r x y ∧ r z y} := by
  calc
    _ = ∑ y ∈ t, ∑ x ∈ s, ∑ z ∈ s, if r x y ∧ r z y then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun y _ => ?_
      have h (x z : α) : (if r x y ∧ r z y then (1 : ℕ) else 0) =
          (if r x y then 1 else 0) * (if r z y then 1 else 0) := by
        split_ifs <;> simp_all
      simp only [h, ← mul_sum, ← sum_mul, sum_boole, Nat.cast_id, sq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id]

lemma diagonal_sum {α : Type} (s : Finset α) (w : α → α → ℕ) (g : α → ℕ) {c : ℕ}
    (h : ∀ x ∈ s, w x x ≤ g x)
    (h' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w x y ≤ c) :
    ∑ x ∈ s, ∑ y ∈ s, w x y ≤ ∑ x ∈ s, g x + (#s) ^ 2 * c := by
  have he : (#s) ^ 2 * c = ∑ _ ∈ s, ∑ _ ∈ s, c := by simp [sq, mul_assoc]
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ y ∈ s, ((if x = y then g x else 0) + c) := by
      apply sum_le_sum
      intro y hy
      by_cases e : x = y
      · subst y
        simpa using (h x hx).trans (Nat.le_add_right (g x) c)
      simpa [e] using h' x hx y hy e
    _ = _ := by simp [sum_add_distrib, hx]

private lemma packing_aux {a n t b l : ℕ}
    (h : a ^ 2 ≤ n * (a + t ^ 2 * b)) (ht : n * t ≤ a * l)
    (hn : 0 < n) (hb : 2 * l ^ 2 * b ≤ n) : a ≤ 2 * n := by
  have h1 : 2 * n * (t ^ 2 * b) ≤ a ^ 2 := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = 2 * (n * t) ^ 2 * b := by ring
      _ ≤ 2 * (a * l) ^ 2 * b := by gcongr
      _ = a ^ 2 * (2 * l ^ 2 * b) := by ring
      _ ≤ a ^ 2 * n := Nat.mul_le_mul_left _ hb
      _ = n * a ^ 2 := mul_comm _ _
  by_contra! h2
  have hu := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < a)
  nlinarith only [h1, h, hu]

lemma packing {α : Type} [DecidableEq α] (s : Finset α) (t : Finset (Finset α)) {b l : ℕ}
    (hn : 0 < #s) (hb : 2 * l ^ 2 * b ≤ #s)
    (hs : ∀ u ∈ t, u ⊆ s)
    (hl : ∀ u ∈ t, #s ≤ #u * l)
    (h : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → #(u ∩ v) ≤ b) :
    ∑ u ∈ t, #u ≤ 2 * #s := by
  have hf (u v : Finset α) (hu : u ∈ t) :
      s.filter (fun x => x ∈ u ∧ x ∈ v) = u ∩ v := by
    ext x
    simp only [mem_inter, mem_filter]
    exact and_iff_right_of_imp fun e => hs u hu e.1
  have he : (∑ x ∈ s, #{u ∈ t | x ∈ u}) = ∑ u ∈ t, #{x ∈ s | x ∈ u} := by
    simpa only [bipartiteAbove, bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := t) (t := s) (fun u x => x ∈ u)).symm
  have he' : (∑ x ∈ s, #{u ∈ t | x ∈ u}) = ∑ u ∈ t, #u := by
    rw [he]
    refine sum_congr rfl fun u hu => ?_
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hs u hu)]
  apply packing_aux (l := l) (t := #t) (b := b) _ _ hn hb
  · rw [← he']
    refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
    rw [second_moment t s (fun u x => x ∈ u), he']
    apply diagonal_sum
    · intro u hu
      rw [hf u u hu, inter_self]
    · intro u hu v hv e
      rw [hf u v hu]
      exact h u hu v hv e
  · rw [sum_mul]
    simpa [mul_comm] using sum_le_sum hl

def large {α β : Type} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] (L : ℕ) :=
  t.filter (fun y => #s ≤ L * #{x ∈ s | r x y})

lemma large_mass {α β : Type} {s : Finset α} {t : Finset β} {P Q L : ℕ}
    (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (ht : #t ≤ P * Q) (hs : ∀ x ∈ s, P ≤ 2 * #{y ∈ t | r x y})
    (hl : 4 * Q ≤ L) (hq : 0 < Q) :
    P * #s ≤ 4 * ∑ y ∈ large s t r L, #{x ∈ s | r x y} := by
  let f (y : β) := #{x ∈ s | r x y}
  let l := large s t r L
  have he : P * #s ≤ 2 * ∑ y ∈ t, f y := by
    have hsum : ∑ y ∈ t, f y = ∑ x ∈ s, #{y ∈ t | r x y} := by
      simpa only [f, bipartiteAbove, bipartiteBelow] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := t) r).symm
    rw [hsum, mul_sum]
    simpa [mul_comm] using sum_le_sum hs
  have hlt : l ⊆ t := filter_subset _ _
  have low : 4 * (∑ y ∈ t \ l, f y) ≤ P * #s := by
    apply le_of_mul_le_mul_left _ hq
    calc
      _ = ∑ y ∈ t \ l, 4 * Q * f y := by rw [← mul_assoc, mul_comm Q, mul_sum]
      _ ≤ ∑ _ ∈ t \ l, #s := by
        refine sum_le_sum fun y hy => ?_
        have hh := mem_sdiff.mp hy
        have hn : ¬ #s ≤ L * f y := fun h => hh.2 (mem_filter.mpr ⟨hh.1, h⟩)
        exact (Nat.mul_le_mul_right _ hl).trans (lt_of_not_ge hn).le
      _ ≤ Q * (P * #s) := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
        rw [← mul_assoc, mul_comm Q]
        exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans ht)
  rw [← sum_sdiff hlt] at he
  change _ ≤ 4 * ∑ y ∈ l, f y
  omega

lemma large_energy {α β : Type} {s : Finset α} {t : Finset β} {P Q L : ℕ}
    (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (ht : #t ≤ P * Q) (hs : ∀ x ∈ s, P ≤ 2 * #{y ∈ t | r x y})
    (hl : 4 * Q ≤ L) (hq : 0 < Q) (hp : 0 < P) :
    P * (#s) ^ 2 ≤ 16 * Q * ∑ y ∈ large s t r L, (#{x ∈ s | r x y}) ^ 2 := by
  have he := large_mass r ht hs hl hq
  have hc := sq_sum_le_card_mul_sum_sq (s := large s t r L) (f := fun y => #{x ∈ s | r x y})
  have hs' : #(large s t r L) ≤ P * Q := (card_le_card (filter_subset _ _)).trans ht
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (P * #s) ^ 2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left he 2
    _ = 16 * (∑ y ∈ large s t r L, #{x ∈ s | r x y}) ^ 2 := by rw [mul_pow]; rfl
    _ ≤ 16 * (P * Q * ∑ y ∈ large s t r L, (#{x ∈ s | r x y}) ^ 2) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hs'))
    _ = _ := by ring

lemma collisions {α β : Type} {s : Finset α} {t : Finset β} {P C : ℕ}
    (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (hd : ∀ x ∈ s, #{y ∈ t | r x y} ≤ P)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → #{y ∈ t | r x y ∧ r z y} ≤ C)
    (u : Finset α) (hu : u ⊆ s) :
    ∑ y ∈ t, (#{x ∈ u | r x y}) ^ 2 ≤ #u * P + (#u) ^ 2 * C := by
  rw [second_moment]
  have h := diagonal_sum u (fun x z => #{y ∈ t | r x y ∧ r z y}) (fun _ => P)
    (fun x hx => by simpa using hd x (hu hx)) (fun x hx z hz => hc x (hu hx) z (hu hz))
  simpa using h

/-! ## Nonconcentration on plane curves and second-moment class selection -/

def locus {α : Type} (π : α → Plane) (s : Finset α) (p : Curve) :=
  s.filter fun x => eval (π x) p = 0

def Sparse {α : Type} (π : α → Plane) (d : ℕ) (s : Finset α) (k : ℕ) : Prop :=
  ∀ p : Curve, Prime p → p.totalDegree ≤ d → k * #(locus π s p) ≤ #s

def traces {α : Type} (π : α → Plane) (d : ℕ) (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter fun u => ∃ p : Curve, Prime p ∧ p.totalDegree ≤ d ∧ u = locus π s p

lemma locus_sub {α : Type} (π : α → Plane) (s : Finset α) (p : Curve) :
    locus π s p ⊆ s :=
  filter_subset _ _

lemma trace_mem {α : Type} {π : α → Plane} {d : ℕ} {s u : Finset α}
    (hu : u ∈ traces π d s) :
    u ⊆ s ∧ ∃ p : Curve, Prime p ∧ p.totalDegree ≤ d ∧ u = locus π s p :=
  ⟨mem_powerset.mp (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩

lemma locus_mem {α : Type} (π : α → Plane) {d : ℕ} (s : Finset α)
    {p : Curve} (hp : Prime p) (hd : p.totalDegree ≤ d) :
    locus π s p ∈ traces π d s :=
  mem_filter.mpr ⟨mem_powerset.mpr (locus_sub π s p), p, hp, hd, rfl⟩

lemma trace_size {α : Type} {π : α → Plane} {d k : ℕ} {s u : Finset α}
    (h : Sparse π d s k) (hu : u ∈ traces π d s) :
    k * #u ≤ #s := by
  obtain ⟨_, p, hp, hd, rfl⟩ := trace_mem hu
  exact h p hp hd

lemma trace_overlap {α : Type} [DecidableEq α] {π : α → Plane} {d : ℕ} {s u v : Finset α}
    (inj : Set.InjOn π s) (hu : u ∈ traces π d s) (hv : v ∈ traces π d s)
    (hne : u ≠ v) : #(u ∩ v) ≤ (2 * d + 1) ^ 2 := by
  obtain ⟨hs, p, hp, hpd, rfl⟩ := trace_mem hu
  obtain ⟨_, q, hq, hqd, rfl⟩ := trace_mem hv
  have hn : ¬ p ∣ q := by
    intro he
    have ha := (hp.irreducible.dvd_irreducible_iff_associated hq.irreducible).mp he
    apply hne
    ext x
    simp only [locus, mem_filter]
    exact and_congr_right fun _ => (ha.map (eval (π x))).eq_zero_iff
  rw [← card_image_of_injOn (f := π) (inj.mono (show ↑(locus π s p ∩ locus π s q) ⊆
    (s : Set α) from fun _ hx => hs (mem_inter.mp hx).1))]
  apply plane_bezout hp hn hpd hqd
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  simp only [mem_inter, locus, mem_filter] at hx
  exact ⟨hx.1.2, hx.2.2⟩

lemma pos_degree {p : Curve} (hp : Prime p) : 1 ≤ p.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by omega : p.totalDegree ≤ 0))
  have hz : p.coeff 0 ≠ 0 := fun h => hp.ne_zero (he.trans (by rw [h, map_zero]))
  exact hp.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hz).map C)

lemma Sparse.count {α : Type} {π : α → Plane} {d k : ℕ} {s : Finset α}
    (h : Sparse π d s k) (p : Curve) (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    k * #(locus π s p) ≤ p.totalDegree * #s := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ p hunit =>
    have hz : locus π s p = ∅ :=
      filter_eq_empty_iff.mpr fun x _ => (hunit.map (eval (π x))).ne_zero
    simp [hz]
  | h₃ a p ha hpr ih =>
    rw [totalDegree_mul_of_isDomain hpr.ne_zero ha] at hd ⊢
    have he : locus π s (p * a) ⊆ locus π s p ∪ locus π s a := by
      intro x hx
      simp only [locus, mem_filter, map_mul, mul_eq_zero] at hx
      simp only [locus, mem_union, mem_filter, hx.1, true_and]
      exact hx.2
    have hl := (card_le_card he).trans (card_union_le _ _)
    refine (Nat.mul_le_mul_left k hl).trans ?_
    rw [mul_add, add_mul]
    exact Nat.add_le_add ((h p hpr (by omega)).trans (Nat.le_mul_of_pos_left #s (pos_degree hpr)))
      (ih ha (by omega))

lemma Sparse.avoid {α : Type} {π : α → Plane} {d k : ℕ} {s : Finset α}
    (h : Sparse π d s k) (hk : d < k) (hs : 0 < #s)
    (p : Curve) (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    ∃ x ∈ s, eval (π x) p ≠ 0 := by
  by_contra! he
  have hc := h.count p hp hd
  rw [show locus π s p = s from filter_true_of_mem he] at hc
  exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right (hd.trans_lt hk) hs)

def rich {α : Type} (π : α → Plane) (d : ℕ) (s : Finset α) (l : ℕ) :=
  (traces π d s).filter fun u => #s ≤ #u * l

lemma rich_mass {α : Type} [DecidableEq α] {π : α → Plane} {d l : ℕ} {s : Finset α}
    (inj : Set.InjOn π s) (h : 2 * l ^ 2 * (2 * d + 1) ^ 2 ≤ #s)
    (hs : 0 < #s) : ∑ u ∈ rich π d s l, #u ≤ 2 * #s := by
  refine packing _ _ hs h (fun u hu => (trace_mem (mem_filter.mp hu).1).1)
    (fun u hu => (mem_filter.mp hu).2) (fun u hu v hv =>
      trace_overlap inj (mem_filter.mp hu).1 (mem_filter.mp hv).1)

lemma rich_energy {α β : Type} [DecidableEq α] {s : Finset α} {t : Finset β}
    {π : α → Plane} {d k l C P : ℕ}
    (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (hd : ∀ x ∈ s, #{y ∈ t | r x y} ≤ P)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → #{y ∈ t | r x y ∧ r z y} ≤ C)
    (hinj : Set.InjOn π s) (h : 2 * l ^ 2 * (2 * d + 1) ^ 2 ≤ #s) (hs : 0 < #s)
    (hk : k * P ≤ #s) (ha : Sparse π d s k) :
    k * (∑ y ∈ t, ∑ u ∈ rich π d s l, (#{x ∈ u | r x y}) ^ 2) ≤ 2 * (C + 1) * (#s) ^ 2 := by
  rw [sum_comm]
  calc
    _ ≤ (C + 1) * #s * ∑ u ∈ rich π d s l, #u := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro u hu
      have hm := (mem_filter.mp hu).1
      refine (Nat.mul_le_mul_left _ (collisions r hd hc u (trace_mem hm).1)).trans ?_
      calc
        _ = k * P * #u + k * #u * (C * #u) := by ring
        _ ≤ #s * #u + #s * (C * #u) := Nat.add_le_add (Nat.mul_le_mul_right _ hk)
          (Nat.mul_le_mul_right _ (trace_size ha hm))
        _ = _ := by ring
    _ ≤ (C + 1) * #s * (2 * #s) := Nat.mul_le_mul_left _ (rich_mass hinj h hs)
    _ = _ := by ring

lemma rich_witness {α β : Type} {s : Finset α} {t : Finset β} {π : α → Plane} {d l a : ℕ}
    (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    {y : β} (hy : y ∈ large s t r l)
    (hb : ¬ Sparse π d (s.filter fun x => r x y) a) :
    (#{x ∈ s | r x y}) ^ 2 ≤
      a ^ 2 * ∑ u ∈ rich π d s (l * a), (#{x ∈ u | r x y}) ^ 2 := by
  unfold Sparse at hb
  push Not at hb
  obtain ⟨p, hp, hpd, hbad⟩ := hb
  have he : locus π (s.filter fun x => r x y) p = (locus π s p).filter fun x => r x y := by
    ext x
    simp [locus, and_assoc, and_comm]
  rw [he] at hbad
  have hm : locus π s p ∈ rich π d s (l * a) := by
    apply mem_filter.mpr
    refine ⟨locus_mem _ _ hp hpd, (mem_filter.mp hy).2.trans ?_⟩
    refine (Nat.mul_le_mul_left l hbad.le).trans ?_
    rw [← mul_assoc, mul_comm (l * a)]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  refine (Nat.pow_le_pow_left hbad.le 2).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  exact single_le_sum (f := fun u => (#{x ∈ u | r x y}) ^ 2) (fun _ _ => Nat.zero_le _) hm

theorem select_class {α β : Type} [DecidableEq α] {s : Finset α} {t : Finset β}
    {π : α → Plane} (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    {C P Q L d k a : ℕ} (ht : #t ≤ P * Q) (hs : ∀ x ∈ s, P ≤ 2 * #{y ∈ t | r x y})
    (hl : 4 * Q ≤ L) (hq : 0 < Q) (hp : 0 < P)
    (hd : ∀ x ∈ s, #{y ∈ t | r x y} ≤ P)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → #{y ∈ t | r x y ∧ r z y} ≤ C)
    (hinj : Set.InjOn π s) (h : 2 * (L * a) ^ 2 * (2 * d + 1) ^ 2 ≤ #s) (hn : 0 < #s)
    (hk : k * P ≤ #s) (ha : Sparse π d s k)
    (hsave : 32 * Q * (C + 1) * a ^ 2 < P * k) :
    ∃ y ∈ t, #s ≤ L * #{x ∈ s | r x y} ∧ Sparse π d (s.filter fun x => r x y) a := by
  by_contra hb
  have hw (y) (hy : y ∈ large s t r L) :
      (#{x ∈ s | r x y}) ^ 2 ≤
        a ^ 2 * ∑ u ∈ rich π d s (L * a), (#{x ∈ u | r x y}) ^ 2 := by
    obtain ⟨hy', hy''⟩ := mem_filter.mp hy
    exact rich_witness r hy (fun hh => hb ⟨y, hy', hy'', hh⟩)
  let E (y : β) := ∑ u ∈ rich π d s (L * a), (#{x ∈ u | r x y}) ^ 2
  have he : ∑ y ∈ large s t r L, (#{x ∈ s | r x y}) ^ 2 ≤ a ^ 2 * ∑ y ∈ t, E y := by
    refine (sum_le_sum hw).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  apply (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hsave (pow_pos hn 2)))
  calc
    _ = k * (P * (#s) ^ 2) := by ring
    _ ≤ k * (16 * Q * (a ^ 2 * ∑ y ∈ t, E y)) := Nat.mul_le_mul_left _
      ((large_energy r ht hs hl hq hp).trans (Nat.mul_le_mul_left _ he))
    _ = 16 * Q * a ^ 2 * (k * ∑ y ∈ t, E y) := by ring
    _ ≤ 16 * Q * a ^ 2 * (2 * (C + 1) * (#s) ^ 2) :=
      Nat.mul_le_mul_left _ (rich_energy r hd hc hinj h hn hk ha)
    _ = _ := by ring

/-! ## Chebyshev prime supply, modular labels, and multi-prime iteration -/

lemma large_divisors {X k : ℕ} (hX : 1 < X) {z : ℤ} (hz : z ≠ 0)
    (hb : z.natAbs ≤ X ^ k) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ X ≤ p ∧ (p : ℤ) ∣ z) : #s ≤ k := by
  have hn := Int.natAbs_ne_zero.mpr hz
  have hs' : s ⊆ z.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hl, _, hd⟩ := hs p hp
    exact hl.mem_primeFactors (Int.natCast_dvd.mp hd) hn
  apply (Nat.pow_le_pow_iff_right hX).mp
  calc
    _ = ∏ _ ∈ s, X := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p hp => (hs p hp).2.1)
    _ ≤ z.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((prod_dvd_prod_of_subset _ _ (fun p => p) hs').trans (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := hb

lemma prime_supply (l : ℕ) :
    ∀ᶠ X : ℕ in atTop, 4 * X ^ l ≤ (X ^ (l + 1)).primeCounting := by
  open Real in
  have ho := (isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show 0 < log 2 / (6 * ((l : ℝ) + 1)) by have := log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  filter_upwards [ho, eventually_ge_atTop 2] with X hc hX
  have hx : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 1 < (X : ℝ) := by linarith
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_pos (log_pos hx'),
    abs_of_pos (show (0 : ℝ) < X by linarith)] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hc
  have hn : 2 ≤ (X : ℝ) ^ (l + 1) := hx.trans (le_self_pow₀ hx'.le (Nat.succ_ne_zero _))
  have hl : log ((X : ℝ) ^ (l + 1) + 1) ≤ 2 * log ((X : ℝ) ^ (l + 1)) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow]
    exact log_le_log (by positivity) (by nlinarith only [hn])
  have he : 4 * (X : ℝ) ^ l ≤ ((X : ℝ) ^ (l + 1) * log 2 - log ((X : ℝ) ^ (l + 1) + 1)) /
      log ((X : ℝ) ^ (l + 1)) := by
    rw [le_div_iff₀ (log_pos (by linarith))]
    have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (X : ℝ) ^ l by positivity)
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := l) hx'.le)
      (show 0 ≤ log ((X : ℝ) ^ (l + 1)) by exact log_nonneg (by linarith))
    rw [log_pow] at hl h2 ⊢
    push_cast at hl h2 ⊢
    rw [pow_succ] at hl ⊢
    linarith only [h1, h2, hl]
  have hp := Chebyshev.pi_ge (X ^ (l + 1))
  rw [Nat.cast_pow] at hp
  exact_mod_cast he.trans hp

lemma fresh_primes {X l : ℕ} (hh : 4 * X ^ l ≤ (X ^ (l + 1)).primeCounting)
    (s : Finset ℕ) (hs : #s ≤ X ^ l) :
    ∃ t : Finset ℕ, #t = X ^ l ∧ ∀ p ∈ t, p.Prime ∧ X ^ l < p ∧ p ≤ X ^ (l + 1) ∧ p ∉ s := by
  let r := (X ^ (l + 1)).primesLE
  let v := range (X ^ l + 1) ∪ s
  have hr : 4 * X ^ l ≤ #r := by rwa [show #r = _ from Nat.primesLE_card_eq_primeCounting _]
  have hv : #v ≤ X ^ l + 1 + X ^ l := (card_union_le _ _).trans (by rw [card_range]; omega)
  have hc : X ^ l ≤ #(r \ v) := by
    have := card_le_card_sdiff_add_card (s := r) (t := v)
    omega
  obtain ⟨t, ht, he⟩ := exists_subset_card_eq hc
  refine ⟨t, he, fun p hp => ?_⟩
  have e := ht hp
  simp only [r, v, Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_union, mem_range, not_or,
    not_lt] at e
  exact ⟨e.1.2, e.2.1, e.1.1, e.2.2⟩

/-- A rational label `u / w` together with a guard factor `v` kept invertible in chosen classes. -/
structure Label where
  u : ℤ
  w : ℤ
  v : ℤ

namespace Label

def det (a b : Label) : ℤ := a.u * b.w - b.u * a.w

def guard (a : Label) : ℤ := a.w * a.v

def residue (a : Label) (p : ℕ) := ((a.u : ZMod p) * (a.w : ZMod p)⁻¹).val

def admits (a : Label) (q : ℕ × ℕ) := ¬ (q.1 : ℤ) ∣ a.guard ∧ a.residue q.1 = q.2

lemma admits_det {a b : Label} {p i : ℕ} (hp : p.Prime)
    (ha : a.admits (p, i)) (hb : b.admits (p, i)) :
    (p : ℤ) ∣ a.det b := by
  have : Fact p.Prime := ⟨hp⟩
  have hw {c : Label} (hc : c.admits (p, i)) : (c.w : ZMod p) ≠ 0 :=
    fun h => hc.1 (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) _)
  have e : a.residue p = b.residue p := ha.2.trans hb.2.symm
  have h := congrArg (fun x : ℕ => (x : ZMod p)) e
  simp only [residue, ZMod.natCast_zmod_val, ← div_eq_mul_inv] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, det, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    sub_eq_zero]
  exact (div_eq_div_iff (hw ha) (hw hb)).mp h

lemma same_index {a : Label} {q r : ℕ × ℕ} (hq : a.admits q) (hr : a.admits r)
    (e : q.1 = r.1) : q = r :=
  Prod.ext e (hq.2.symm.trans ((congrArg (residue a) e).trans hr.2))

lemma classes_le (a : Label) (t : Finset ℕ) (Q : ℕ) :
    #{q ∈ t ×ˢ range Q | a.admits q} ≤ #t := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  exact fun _ h _ h' => same_index (mem_filter.mp h).2 (mem_filter.mp h').2

lemma classes_ge {a : Label} {X k Q : ℕ} {t : Finset ℕ}
    (hX : 1 < X) (ht : ∀ p ∈ t, p.Prime ∧ X ≤ p ∧ p ≤ Q)
    (hm : 2 * k ≤ #t) (ha : a.guard ≠ 0) (hd : a.guard.natAbs ≤ X ^ k) :
    #t ≤ 2 * #{q ∈ t ×ˢ range Q | a.admits q} := by
  let s := t.filter (fun p : ℕ => (p : ℤ) ∣ a.guard)
  have hs : #s ≤ k := by
    apply large_divisors hX ha hd
    intro p hp
    obtain ⟨hpt, hg⟩ := mem_filter.mp hp
    exact ⟨(ht p hpt).1, (ht p hpt).2.1, hg⟩
  have hi : #(t \ s) ≤ #{q ∈ t ×ˢ range Q | a.admits q} := by
    refine card_le_card_of_injOn (fun p => (p, a.residue p)) ?_
      (fun _ _ _ _ e => congrArg Prod.fst e)
    intro p h
    obtain ⟨hpt, hps⟩ := mem_sdiff.mp h
    obtain ⟨hp, _, hq⟩ := ht p hpt
    have : NeZero p := ⟨hp.ne_zero⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hpt, mem_range.mpr
      ((ZMod.val_lt _).trans_le hq)⟩, fun e => hps (mem_filter.mpr ⟨hpt, e⟩), rfl⟩
  have : #t ≤ #(t \ s) + #s := card_le_card_sdiff_add_card
  omega

lemma common_classes {a b : Label} {X k Q : ℕ} {t : Finset ℕ}
    (hX : 1 < X) (ht : ∀ p ∈ t, p.Prime ∧ X ≤ p ∧ p ≤ Q)
    (ha : a.det b ≠ 0) (hd : (a.det b).natAbs ≤ X ^ k) :
    #{q ∈ t ×ˢ range Q | a.admits q ∧ b.admits q} ≤ k := by
  let s := t.filter fun p : ℕ => (p : ℤ) ∣ a.det b
  have hs : #s ≤ k := by
    apply large_divisors hX ha hd
    intro p hp
    obtain ⟨hpt, hg⟩ := mem_filter.mp hp
    exact ⟨(ht p hpt).1, (ht p hpt).2.1, hg⟩
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) hs
  · rintro ⟨p, i⟩ h
    obtain ⟨hbi, h1, h2⟩ := mem_filter.mp h
    have hpt := (mem_product.mp hbi).1
    exact mem_filter.mpr ⟨hpt, admits_det (ht p hpt).1 h1 h2⟩
  · exact fun _ h _ h' => same_index (mem_filter.mp h).2.1 (mem_filter.mp h').2.1

end Label

def budget : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * budget n + 4

def stock (l n : ℕ) := (n + 4) * (l + 2)

lemma budget_pos (n : ℕ) : 1 ≤ budget n := by
  cases n <;> simp [budget]

lemma stock_step (l n : ℕ) : stock l (n + 1) = l + 2 + stock l n := by
  unfold stock
  ring

lemma stock_min (l n : ℕ) : 4 * (l + 2) ≤ stock l n :=
  Nat.mul_le_mul_right _ (by omega : 4 ≤ n + 4)

structure Good {α : Type} (X C : ℕ) (u : α → Label) (s : Finset α) : Prop where
  safe : ∀ x ∈ s, (u x).guard ≠ 0 ∧ (u x).guard.natAbs ≤ X ^ C
  sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    (u x).det (u y) ≠ 0 ∧ ((u x).det (u y)).natAbs ≤ X ^ C

lemma Good.mono {α : Type} {X C : ℕ} {u : α → Label} {s v : Finset α}
    (h : Good X C u s) (hv : v ⊆ s) : Good X C u v :=
  ⟨fun x hx => h.safe x (hv hx), fun x hx y hy => h.sep x (hv hx) y (hv hy)⟩

lemma sieve_step {α : Type} [DecidableEq α] {s : Finset α} {π : α → Plane}
    {d X l n C : ℕ} {u : α → Label}
    (hu : Good X C u s) (hπ : Set.InjOn π s)
    (hl : budget (n + 1) ≤ l) (hC : 64 * (C + 1) ≤ X) (hd : 2 * (2 * d + 1) ^ 2 ≤ X)
    (hsize : X ^ stock l (n + 1) ≤ #s)
    (hs : Sparse π d s (X ^ budget (n + 1)))
    (t : Finset ℕ) (ht : #t = X ^ l)
    (ht' : ∀ p ∈ t, p.Prime ∧ X ^ l < p ∧ p ≤ X ^ (l + 1)) :
    ∃ (q : ℕ × ℕ), q.1 ∈ t ∧
      X ^ stock l n ≤ #{x ∈ s | (u x).admits q} ∧
      Sparse π d (s.filter fun x => (u x).admits q) (X ^ budget n) := by
  have hx : 1 < X := by omega
  have hx0 : 0 < X := by omega
  have he := budget_pos (n + 1)
  have he' : X ≤ X ^ l := le_self_pow₀ hx.le (by omega)
  have hm := stock_min l (n + 1)
  have hb : budget (n + 1) = 2 * budget n + 4 := rfl
  have hh : 2 * (X ^ (l + 2) * X ^ budget n) ^ 2 * (2 * d + 1) ^ 2 ≤ #s := by
    refine le_trans ?_ hsize
    rw [← pow_add, ← pow_mul, mul_right_comm]
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [← pow_succ']
    apply Nat.pow_le_pow_right hx0
    omega
  have hk : X ^ budget (n + 1) * X ^ l ≤ #s := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right hx0 (by omega : budget (n + 1) + l ≤ stock l (n + 1))).trans hsize
  have hg : 32 * X ^ (l + 1) * (C + 1) * (X ^ budget n) ^ 2 < X ^ l * X ^ budget (n + 1) := by
    rw [hb, pow_succ X l, pow_add X (2 * budget n), mul_comm 2 (budget n), pow_mul X (budget n)]
    have h : 32 * (C + 1) < X ^ 3 := lt_of_lt_of_le (by omega : 32 * (C + 1) < X)
      (le_self_pow₀ hx.le (by decide))
    convert Nat.mul_lt_mul_of_pos_right h (show 0 < X ^ l * X * (X ^ budget n) ^ 2 by positivity)
      using 1 <;> ring
  have hg' (p) (hp : p ∈ t) : p.Prime ∧ X ≤ p ∧ p ≤ X ^ (l + 1) :=
    ⟨(ht' p hp).1, he'.trans (ht' p hp).2.1.le, (ht' p hp).2.2⟩
  have hm' : 2 * C ≤ #t := by omega
  let r (x : α) (q : ℕ × ℕ) := (u x).admits q
  let b := t ×ˢ range (X ^ (l + 1))
  have hcard : #b ≤ X ^ l * X ^ (l + 1) := by simp [b, ht]
  have hfour : 4 * X ^ (l + 1) ≤ X ^ (l + 2) := by
    rw [pow_succ' X (l + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨q, hq, hq', hr⟩ := select_class r hcard
    (fun x hx' => ht ▸ Label.classes_ge hx hg' hm' (hu.safe x hx').1 (hu.safe x hx').2)
    hfour (by positivity) (by positivity)
    (fun x _ => (Label.classes_le _ _ _).trans ht.le)
    (fun x hx' y hy he => Label.common_classes hx hg' (hu.sep x hx' y hy he).1
      (hu.sep x hx' y hy he).2) hπ hh (lt_of_lt_of_le (by positivity) hsize) hk hs hg
  rw [stock_step, pow_add] at hsize
  exact ⟨q, (mem_product.mp hq).1, le_of_mul_le_mul_left (hsize.trans hq') (by positivity), hr⟩

def Close {α : Type} (X l : ℕ) (u : α → Label) (s : Finset α) (t : Finset ℕ) :=
  ∀ p ∈ t, p.Prime ∧ X ^ l < p ∧ p ≤ X ^ (l + 1) ∧
    ∀ x ∈ s, ¬ (p : ℤ) ∣ (u x).guard ∧ ∀ y ∈ s, (p : ℤ) ∣ (u x).det (u y)

theorem iterate_sieve {α : Type} [DecidableEq α] {s : Finset α} {π : α → Plane}
    {d X l n C : ℕ} {u : α → Label}
    (hu : Good X C u s) (hπ : Set.InjOn π s)
    (hl : budget n ≤ l) (hC : 64 * (C + 1) ≤ X) (hd : 2 * (2 * d + 1) ^ 2 ≤ X)
    (hsize : X ^ stock l n ≤ #s)
    (hs : Sparse π d s (X ^ budget n))
    (hpr : 4 * X ^ l ≤ (X ^ (l + 1)).primeCounting)
    (b : Finset ℕ) (hb : #b + n ≤ X ^ l) :
    ∃ (v : Finset α) (t : Finset ℕ), v ⊆ s ∧ 0 < #v ∧ Sparse π d v X ∧
      #t = n ∧ (∀ p ∈ t, p ∉ b) ∧ Close X l u v t := by
  induction n generalizing s b with
  | zero =>
    have hx : 0 < X := by omega
    exact ⟨s, ∅, Subset.rfl, lt_of_lt_of_le (by positivity) hsize, by simpa [budget] using hs,
      rfl, by simp, by simp [Close]⟩
  | succ n ih =>
    obtain ⟨t, ht, ht'⟩ := fresh_primes hpr b (by omega)
    obtain ⟨⟨p, i⟩, hp, hq, hr⟩ := sieve_step hu hπ hl hC hd hsize hs t ht
      (fun p h => ⟨(ht' p h).1, (ht' p h).2.1, (ht' p h).2.2.1⟩)
    let w := s.filter fun x => (u x).admits (p, i)
    have hw : w ⊆ s := filter_subset _ _
    have hl' : budget n ≤ l := by simp only [budget] at hl; omega
    have hb' : #(insert p b) + n ≤ X ^ l := by
      have := card_insert_le p b
      omega
    obtain ⟨v, z, hv, hv', hs', hz, hz', hc⟩ := ih (hu.mono hw) (hπ.mono hw) hl'
      hq hr (insert p b) hb'
    have hpn : p ∉ z := fun h => hz' p h (mem_insert_self _ _)
    refine ⟨v, insert p z, hv.trans hw, hv', hs', by rw [card_insert_of_notMem hpn, hz], ?_, ?_⟩
    · intro q h
      rcases mem_insert.mp h with rfl | e
      · exact (ht' _ hp).2.2.2
      · exact fun h => hz' _ e (mem_insert_of_mem h)
    intro q h
    rcases mem_insert.mp h with rfl | e
    · obtain ⟨hp', hp₁, hp₂, _⟩ := ht' _ hp
      refine ⟨hp', hp₁, hp₂, fun x hx => ?_⟩
      have he := (mem_filter.mp (hv hx)).2
      exact ⟨he.1, fun y hy => Label.admits_det hp' he (mem_filter.mp (hv hy)).2⟩
    exact hc q e

/-! ## Dyadic exponent scale selection and `B^{1 + ε}` chart conversion -/

section RealScaling
open Real

lemma choose_sieve_scale {pad : ℕ} (hpad : 4 ≤ pad) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r * (budget (r + 1) + r + pad) ∧
      (↑(stock (budget (r + 1) + r + pad) (r + 1)) : ℝ) ≤
        (1 + ε) * ↑(r * (budget (r + 1) + r + pad)) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (7 / ε)
  have he := (div_lt_iff₀ hε).mp hr
  have hp : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r from (by positivity : (0 : ℝ) < 7 / ε).trans hr)
  let w := budget (r + 1) + r + pad
  have hb := budget_pos (r + 1)
  have hw : r + 5 ≤ w := by dsimp [w]; omega
  refine ⟨r, Nat.mul_pos hp (by omega), ?_⟩
  change (↑(stock w (r + 1)) : ℝ) ≤ (1 + ε) * ↑(r * w)
  have hw' : (r : ℝ) + 5 ≤ w := by exact_mod_cast hw
  unfold stock
  push_cast
  linarith only [hw', mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) w)]

lemma dyadic_chart_bound {α : Type} {mult K l n : ℕ} (hmult : 0 < mult) {ε : ℝ}
    (P : ℕ → Finset α → Prop)
    (hmono : ∀ {B₁ B₂ : ℕ}, B₁ ≤ B₂ → ∀ {s : Finset α}, P B₁ s → P B₂ s)
    (hf : ∀ᶠ X : ℕ in atTop, ∀ s : Finset α, P (X ^ K) s → #s < mult * X ^ stock l n)
    (hk : 0 < K) (he : (stock l n : ℝ) ≤ (1 + ε) * K) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset α, P B s →
      (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1 hf
  refine ⟨(mult : ℝ) * ((X₀ : ℝ) + 2) ^ stock l n, by positivity, ?_⟩
  intro B hB s hs
  let R := (B : ℝ) ^ ((K : ℝ)⁻¹)
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hr : 1 ≤ R := one_le_rpow hb (by positivity)
  let X := X₀ + ⌈R⌉₊
  have hb' : B ≤ X ^ K := by
    have hX : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ R) hX K
    rw [show R ^ K = B from rpow_inv_natCast_pow (Nat.cast_nonneg _) hk.ne',
      ← Nat.cast_pow] at hu
    exact_mod_cast hu
  have hX : (X : ℝ) ≤ ((X₀ : ℝ) + 2) * R := by
    unfold X
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X₀)]
  have hh : (#s : ℝ) ≤ (mult : ℝ) * (X : ℝ) ^ stock l n := by
    exact_mod_cast (h₀ X (Nat.le_add_right _ _) s (hmono hb' hs)).le
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _)
    (Nat.cast_nonneg _)).trans ?_)
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold R
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le hb
    ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by rwa [mul_comm (K : ℝ)]))

end RealScaling

end TruthMines.Core.NumberTheory.SurfaceSieve

end

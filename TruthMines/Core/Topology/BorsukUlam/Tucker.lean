/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Tucker's Lemma via Reflected Kuhn Triangulation

Proves Tucker's combinatorial lemma in arbitrary dimension `n : ℕ` by a constructive
parity/involution argument (Freund–Todd 1981) on the reflected Kuhn triangulation of the
cubical grid `{-m, …, m}^n`:

* `ReflectedSimplex n m`: A `k`-dimensional simplex (`0 ≤ k ≤ n`) in the orthant-reflected
  Kuhn triangulation of `{-(m + 1), …, m + 1}^n`, encoded by a base grid point
  `a : Fin n → Fin (m + 1)` and a duplicate-free list `steps : List (Bool × Fin n)` of signed
  coordinate directions.
* `tucker_reflectedSimplex`: Any labeling `ℓ : (Fin n → ℤ) → Bool × Fin n` antipodal on the
  boundary `max_i |v i| = m + 1` admits a reflected simplex containing two vertices with
  opposite labels.
* `tucker_grid` and `tucker_grid_int`: Cubical-grid forms of Tucker's lemma (Matoušek 2003,
  Theorem 2.3.1) for arbitrary resolution `m > 0`, giving two grid points `u, v ∈ {-m, …, m}^n`
  with `|u i - v i| ≤ 1` and `0 ≤ u i * v i` for all `i` carrying opposite labels.
* `tucker_octahedral`: Octahedral Tucker's lemma on `{-1, 0, 1}^{n + 1} \ {0}` with labels in
  `{±1, …, ±n}` (Matoušek 2003, §2.3), producing comparable nonzero sign vectors `u ≼ v` with
  opposite labels.

## References

* R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial lemma*,
  Journal of Combinatorial Theory, Series A **30** (1981), 321–325.
* J. Matoušek, *Using the Borsuk–Ulam Theorem: Lectures on Topological Methods in Combinatorics
  and Geometry*, Springer Universitext (2003), Section 2.3, Theorem 2.3.1.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Topology.BorsukUlam

/-- Negation of a signed coordinate label in `Bool × Fin n` (representing `{±1, …, ±n}`). -/
def negLabel {n : ℕ} (l : Bool × Fin n) : Bool × Fin n := (!l.1, l.2)

@[simp] lemma negLabel_negLabel {n : ℕ} (l : Bool × Fin n) : negLabel (negLabel l) = l := by
  cases l with | mk b i => simp [negLabel]

lemma negLabel_involutive {n : ℕ} : Function.Involutive (@negLabel n) := negLabel_negLabel

lemma negLabel_ne {n : ℕ} (l : Bool × Fin n) : negLabel l ≠ l := by
  cases l with | mk b i => simp [negLabel]

/-- Convert a Boolean sign to `±1 : ℤ`. -/
def signInt (b : Bool) : ℤ := if b then 1 else -1

@[simp] lemma signInt_not (b : Bool) : signInt (!b) = -signInt b := by
  cases b <;> rfl

@[simp] lemma abs_signInt (b : Bool) : |signInt b| = 1 := by
  cases b <;> decide

lemma signInt_mul_self (b : Bool) : signInt b * signInt b = 1 := by
  cases b <;> decide

/-! ### 1. Reflected Kuhn Simplices -/

/-- A `k`-dimensional simplex (`0 ≤ k ≤ n`) in the orthant-reflected Kuhn triangulation of the
cubical grid `{-(m + 1), …, m + 1}^n`. The simplex lies in the orthant determined by the signs
in `steps`, with base coordinates `a` (zero outside the support of `steps`) and step ordering
given by `steps`. -/
@[ext]
structure ReflectedSimplex (n m : ℕ) where
  /-- Non-negative base grid coordinates, vanishing outside the axes of `steps`. -/
  a : Fin n → Fin (m + 1)
  /-- Ordered list of distinct signed coordinate directions `(sign, axis)`. -/
  steps : List (Bool × Fin n)
  /-- The coordinate axes appearing in `steps` are pairwise distinct. -/
  axes_nodup : (steps.map Prod.snd).Nodup
  /-- Base coordinates vanish on axes not in `steps`. -/
  a_eq_zero : ∀ i : Fin n, i ∉ steps.map Prod.snd → (a i : ℕ) = 0

namespace ReflectedSimplex

variable {n m : ℕ}

lemma steps_nodup (σ : ReflectedSimplex n m) : σ.steps.Nodup :=
  List.Nodup.of_map Prod.snd σ.axes_nodup

lemma steps_length_le (σ : ReflectedSimplex n m) : σ.steps.length ≤ n := by
  have h := σ.axes_nodup.length_le_card
  simpa using h

/-- The `r`-th vertex (`0 ≤ r ≤ σ.steps.length`) of the reflected Kuhn simplex `σ` in `ℤ^n`. -/
def vertex (σ : ReflectedSimplex n m) (r : Fin (σ.steps.length + 1)) (i : Fin n) : ℤ :=
  ((σ.steps.take r.val).map fun p =>
      if p.2 = i then signInt p.1 * ((σ.a i : ℤ) + 1) else 0).sum +
  ((σ.steps.drop r.val).map fun p =>
      if p.2 = i then signInt p.1 * (σ.a i : ℤ) else 0).sum

/-- Signed support of `σ`, viewed as a `Finset` of labels `(sign, axis)`. -/
def signedSupport (σ : ReflectedSimplex n m) : Finset (Bool × Fin n) :=
  σ.steps.toFinset

lemma card_signedSupport (σ : ReflectedSimplex n m) :
    σ.signedSupport.card = σ.steps.length :=
  List.toFinset_card_of_nodup σ.steps_nodup

lemma mem_signedSupport {σ : ReflectedSimplex n m} {l : Bool × Fin n} :
    l ∈ σ.signedSupport ↔ l ∈ σ.steps :=
  List.mem_toFinset

private lemma map_ite_sum_eq_zero {L : List (Bool × Fin n)} {i : Fin n}
    {f : Bool × Fin n → ℤ} (h : i ∉ L.map Prod.snd) :
    (L.map fun p => if p.2 = i then f p else 0).sum = 0 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : p.2 ≠ i := Ne.symm h.1
    simp only [List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]
    exact ih h.2

private lemma map_ite_sum_of_nodup {L : List (Bool × Fin n)} {i : Fin n}
    {f : Bool × Fin n → ℤ} (hnodup : (L.map Prod.snd).Nodup)
    {b : Bool} (hmem : (b, i) ∈ L) :
    (L.map fun p => if p.2 = i then f p else 0).sum = f (b, i) := by
  induction L with
  | nil => cases hmem
  | cons p L ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
      rw [map_ite_sum_eq_zero hnodup.1, add_zero]
    · have hp_ne : p.2 ≠ i := fun h => hnodup.1 (h ▸ List.mem_map_of_mem hmem')
      simp only [List.map_cons, List.sum_cons, hp_ne, ↓reduceIte, zero_add]
      exact ih hnodup.2 hmem'

lemma vertex_eq_zero_of_not_mem (σ : ReflectedSimplex n m) (r : Fin (σ.steps.length + 1))
    {i : Fin n} (hi : i ∉ σ.steps.map Prod.snd) : σ.vertex r i = 0 := by
  unfold vertex
  have h1 : i ∉ (σ.steps.take r.val).map Prod.snd := fun h => by
    rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
    exact hi (List.mem_map_of_mem (List.mem_of_mem_take hp))
  have h2 : i ∉ (σ.steps.drop r.val).map Prod.snd := fun h => by
    rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
    exact hi (List.mem_map_of_mem (List.mem_of_mem_drop hp))
  rw [map_ite_sum_eq_zero h1, map_ite_sum_eq_zero h2, add_zero]

lemma vertex_eq_of_getElem (σ : ReflectedSimplex n m) (r : Fin (σ.steps.length + 1))
    {t : ℕ} (ht : t < σ.steps.length) :
    σ.vertex r (σ.steps[t]).2 =
      signInt (σ.steps[t]).1 * ((σ.a (σ.steps[t]).2 : ℤ) + if t < r.val then 1 else 0) := by
  set p := σ.steps[t]
  have hnodup_split : ((σ.steps.take r.val).map Prod.snd ++
      (σ.steps.drop r.val).map Prod.snd).Nodup := by
    rw [← List.map_append, List.take_append_drop]
    exact σ.axes_nodup
  have hnodup_take : ((σ.steps.take r.val).map Prod.snd).Nodup :=
    (List.nodup_append.mp hnodup_split).1
  have hnodup_drop : ((σ.steps.drop r.val).map Prod.snd).Nodup :=
    (List.nodup_append.mp hnodup_split).2.1
  have hdisj := (List.nodup_append.mp hnodup_split).2.2
  unfold vertex
  by_cases htr : t < r.val
  · have hmem_take : p ∈ σ.steps.take r.val := by
      have hlen : t < (σ.steps.take r.val).length := by simp [ht, htr]
      have heq : (σ.steps.take r.val)[t] = p := List.getElem_take
      rw [← heq]
      exact List.getElem_mem hlen
    have hnot_drop : p.2 ∉ (σ.steps.drop r.val).map Prod.snd := fun h =>
      hdisj p.2 (List.mem_map_of_mem hmem_take) p.2 h rfl
    have hpair : (p.1, p.2) ∈ σ.steps.take r.val := hmem_take
    rw [map_ite_sum_of_nodup hnodup_take hpair, map_ite_sum_eq_zero hnot_drop, add_zero]
    simp [htr]
  · have hmem_drop : p ∈ σ.steps.drop r.val := by
      have hlen : t - r.val < (σ.steps.drop r.val).length := by simp; omega
      have heq : (σ.steps.drop r.val)[t - r.val] = p := by
        rw [List.getElem_drop]
        congr 1; omega
      rw [← heq]
      exact List.getElem_mem hlen
    have hnot_take : p.2 ∉ (σ.steps.take r.val).map Prod.snd := fun h =>
      hdisj p.2 h p.2 (List.mem_map_of_mem hmem_drop) rfl
    have hpair : (p.1, p.2) ∈ σ.steps.drop r.val := hmem_drop
    rw [map_ite_sum_eq_zero hnot_take, map_ite_sum_of_nodup hnodup_drop hpair, zero_add]
    simp [htr]

lemma abs_vertex_le (σ : ReflectedSimplex n m) (r : Fin (σ.steps.length + 1)) (i : Fin n) :
    |σ.vertex r i| ≤ (m + 1 : ℕ) := by
  by_cases hi : i ∈ σ.steps.map Prod.snd
  · rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    rcases List.getElem_of_mem hp with ⟨t, ht, hpt⟩
    have hval := σ.vertex_eq_of_getElem r ht
    rw [hpt] at hval
    rw [hval, abs_mul, abs_signInt, one_mul]
    have ha : (σ.a p.2 : ℕ) ≤ m := Nat.le_of_lt_succ (σ.a p.2).isLt
    split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> omega
  · rw [σ.vertex_eq_zero_of_not_mem r hi, abs_zero]
    positivity

lemma abs_vertex_sub_le_one (σ : ReflectedSimplex n m)
    (r₁ r₂ : Fin (σ.steps.length + 1)) (i : Fin n) :
    |σ.vertex r₁ i - σ.vertex r₂ i| ≤ 1 := by
  by_cases hi : i ∈ σ.steps.map Prod.snd
  · rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    rcases List.getElem_of_mem hp with ⟨t, ht, hpt⟩
    have h1 := σ.vertex_eq_of_getElem r₁ ht
    have h2 := σ.vertex_eq_of_getElem r₂ ht
    rw [hpt] at h1 h2
    rw [h1, h2, ← mul_sub, abs_mul, abs_signInt, one_mul]
    split_ifs <;> norm_num
  · rw [σ.vertex_eq_zero_of_not_mem r₁ hi, σ.vertex_eq_zero_of_not_mem r₂ hi, sub_self, abs_zero]
    norm_num

lemma vertex_mul_nonneg (σ : ReflectedSimplex n m)
    (r₁ r₂ : Fin (σ.steps.length + 1)) (i : Fin n) :
    0 ≤ σ.vertex r₁ i * σ.vertex r₂ i := by
  by_cases hi : i ∈ σ.steps.map Prod.snd
  · rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    rcases List.getElem_of_mem hp with ⟨t, ht, hpt⟩
    have h1 := σ.vertex_eq_of_getElem r₁ ht
    have h2 := σ.vertex_eq_of_getElem r₂ ht
    rw [hpt] at h1 h2
    rw [h1, h2]
    have hmul : signInt p.1 * ((σ.a p.2 : ℤ) + if t < r₁.val then 1 else 0) *
        (signInt p.1 * ((σ.a p.2 : ℤ) + if t < r₂.val then 1 else 0)) =
        (signInt p.1 * signInt p.1) *
          (((σ.a p.2 : ℤ) + if t < r₁.val then 1 else 0) *
           ((σ.a p.2 : ℤ) + if t < r₂.val then 1 else 0)) := by ring
    rw [hmul, signInt_mul_self, one_mul]
    apply mul_nonneg <;> split_ifs <;> positivity
  · rw [σ.vertex_eq_zero_of_not_mem r₁ hi, zero_mul]

lemma vertex_le_zero_or_eq_of_zero {n : ℕ} (σ : ReflectedSimplex n 0)
    {r₁ r₂ : Fin (σ.steps.length + 1)} (h : r₁.val ≤ r₂.val) (i : Fin n) :
    σ.vertex r₁ i = 0 ∨ σ.vertex r₁ i = σ.vertex r₂ i := by
  by_cases hi : i ∈ σ.steps.map Prod.snd
  · rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    rcases List.getElem_of_mem hp with ⟨t, ht, hpt⟩
    have h1 := σ.vertex_eq_of_getElem r₁ ht
    have h2 := σ.vertex_eq_of_getElem r₂ ht
    rw [hpt] at h1 h2
    have ha0 : (σ.a p.2 : ℤ) = 0 := by
      have : (σ.a p.2 : ℕ) = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (σ.a p.2).isLt)
      exact_mod_cast this
    rw [h1, h2, ha0]
    by_cases htr : t < r₁.val
    · right
      have htr2 : t < r₂.val := lt_of_lt_of_le htr h
      simp [htr, htr2]
    · left
      simp [htr]
  · left; exact σ.vertex_eq_zero_of_not_mem r₁ hi

private instance : DecidableEq (ReflectedSimplex n m) := fun σ₁ σ₂ =>
  if h : σ₁.a = σ₂.a ∧ σ₁.steps = σ₂.steps then
    isTrue (ReflectedSimplex.ext h.1 h.2)
  else
    isFalse fun heq => h ⟨congrArg ReflectedSimplex.a heq, congrArg ReflectedSimplex.steps heq⟩

private def toCode (σ : ReflectedSimplex n m) :
    (Fin n → Fin (m + 1)) × (Σ k : Fin (n + 1), Fin k.val → Bool × Fin n) :=
  (σ.a, ⟨⟨σ.steps.length, Nat.lt_succ_of_le σ.steps_length_le⟩,
    fun t => σ.steps[t.val]'t.isLt⟩)

private lemma toCode_injective : Function.Injective (@toCode n m) := by
  intro σ₁ σ₂ h
  have ha : σ₁.a = σ₂.a := congrArg Prod.fst h
  have hs_sig : (toCode σ₁).2 = (toCode σ₂).2 := congrArg Prod.snd h
  have hs : σ₁.steps = σ₂.steps := by
    have hofFn : List.ofFn (toCode σ₁).2.2 = List.ofFn (toCode σ₂).2.2 :=
      congrArg (fun p : Σ k : Fin (n + 1), Fin k.val → Bool × Fin n => List.ofFn p.2) hs_sig
    simpa [toCode, List.ofFn_getElem] using hofFn
  exact ReflectedSimplex.ext ha hs

private noncomputable instance : Fintype (ReflectedSimplex n m) :=
  Fintype.ofInjective toCode toCode_injective

end ReflectedSimplex

/-! ### 2. Combinatorial Door-Counting and Involution Proof of Tucker's Lemma -/

section Proof

variable {n m : ℕ}

/-- A fixed-point-free involution on a finite set implies its cardinality is even. -/
private lemma even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hne : ∀ x ∈ s, f x ≠ x)
    (hinv : ∀ x ∈ s, f (f x) = x) :
    Even s.card := by
  have hsum : (∑ _x ∈ s, (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun x _ => f x) ?_ ?_ hmem hinv
    · intro x _
      decide
    · intro x hx _
      exact hne x hx
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hdvd : (2 : ℕ) ∣ s.card := (ZMod.natCast_eq_zero_iff s.card 2).mp hsum
  exact even_iff_two_dvd.mpr hdvd

/-- A sum of even natural numbers over a finset is even. -/
private lemma even_sum_nat {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Counting doors on a single simplex: given `S` of cardinality `k ≥ 1` and `g : Fin (k + 1) → α`
with `S ⊆ Finset.univ.image g`, the number of `r` with `S ⊆ (univ.erase r).image g` plus `1` if
`∃ r, g r ∉ S` (else `0`) is always `2`. -/
private lemma door_count_of_covering {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (S : Finset α) (hScard : S.card = k) (g : Fin (k + 1) → α)
    (hcov : S ⊆ Finset.univ.image g) :
    (Finset.univ.filter (fun r : Fin (k + 1) =>
        S ⊆ (Finset.univ.erase r).image g)).card +
      (if ∃ r : Fin (k + 1), g r ∉ S then 1 else 0) = 2 := by
  classical
  set D := Finset.univ.filter (fun r : Fin (k + 1) => S ⊆ (Finset.univ.erase r).image g)
  by_cases hex : ∃ r₀ : Fin (k + 1), g r₀ ∉ S
  · rcases hex with ⟨r₀, hr₀⟩
    have hex' : ∃ r : Fin (k + 1), g r ∉ S := ⟨r₀, hr₀⟩
    simp only [hex', ↓reduceIte]
    have hD_eq : D = {r₀} := by
      ext r
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hne
        have hsub : S ⊆ ((Finset.univ.erase r).erase r₀).image g := by
          intro y hy
          rcases Finset.mem_image.mp (hr hy) with ⟨j, hj, rfl⟩
          refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨?_, hj⟩, rfl⟩
          rintro rfl
          exact hr₀ hy
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hr₀_mem : r₀ ∈ Finset.univ.erase r :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
        have hcard_er : ((Finset.univ.erase r).erase r₀).card = k - 1 := by
          rw [Finset.card_erase_of_mem hr₀_mem, Finset.card_erase_of_mem (Finset.mem_univ r),
            Finset.card_univ, Fintype.card_fin]
          omega
        omega
      · rintro rfl
        intro y hy
        rcases Finset.mem_image.mp (hcov hy) with ⟨j, _, rfl⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
        rintro rfl
        exact hr₀ hy
    rw [hD_eq, Finset.card_singleton]
  · simp only [hex, ↓reduceIte, add_zero]
    push Not at hex
    have hnotinj : ¬ Function.Injective g := by
      intro hinj
      have hcard : (Finset.univ.image g).card = k + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image g ⊆ S := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
        exact hex r
      have hle := Finset.card_le_card hsub
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨r₁, r₂, hgeq, hrne⟩
    have hcov_r₁ : S ⊆ (Finset.univ.erase r₁).image g := by
      intro y hy
      rcases Finset.mem_image.mp (hcov hy) with ⟨j, _, rfl⟩
      by_cases hj : j = r₁
      · subst hj
        exact Finset.mem_image.mpr
          ⟨r₂, Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ _⟩, hgeq.symm⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
    have himg_eq : (Finset.univ.erase r₁).image g = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hex j
      · exact Finset.card_le_card hcov_r₁
    have hinj_er : Set.InjOn g (Finset.univ.erase r₁ : Set (Fin (k + 1))) := by
      apply Finset.injOn_of_card_image_eq
      rw [himg_eq, hScard, Finset.card_erase_of_mem (Finset.mem_univ r₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hD_eq : D = {r₁, r₂} := by
      ext r
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hne
        push Not at hne
        rcases Finset.mem_image.mp (hr (hex r)) with ⟨j, hj_er, hgj⟩
        have hj_ne_r : j ≠ r := (Finset.mem_erase.mp hj_er).1
        have hr_in : r ∈ (Finset.univ.erase r₁ : Set (Fin (k + 1))) := by
          simp [hne.1]
        by_cases hj1 : j = r₁
        · rw [hj1] at hgj
          have hr₂_in : r₂ ∈ (Finset.univ.erase r₁ : Set (Fin (k + 1))) := by
            simp [hrne.symm]
          have := hinj_er hr₂_in hr_in (hgeq.symm.trans hgj)
          exact hne.2 this.symm
        · have hj_in : j ∈ (Finset.univ.erase r₁ : Set (Fin (k + 1))) := by
            simp [hj1]
          exact hj_ne_r (hinj_er hj_in hr_in hgj)
      · rintro (hr | hr)
        · rw [hr]; exact hcov_r₁
        · rw [hr]
          intro y hy
          rcases Finset.mem_image.mp (hcov hy) with ⟨j, _, rfl⟩
          by_cases hj : j = r₂
          · subst hj
            exact Finset.mem_image.mpr
              ⟨r₁, Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ _⟩, hgeq⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
    rw [hD_eq, Finset.card_pair hrne]

/-- Swap two adjacent elements at positions `r - 1` and `r` in a list. -/
private def swapAdj {α : Type*} (L : List α) (r : ℕ) (hr0 : 0 < r) (hr : r < L.length) : List α :=
  L.take (r - 1) ++ [L[r]'hr, L[r - 1]'(by omega)] ++ L.drop (r + 1)

private lemma swapAdj_length {α : Type*} (L : List α) (r : ℕ) (hr0 : 0 < r) (hr : r < L.length) :
    (swapAdj L r hr0 hr).length = L.length := by
  unfold swapAdj
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  omega

private lemma list_split_two {α : Type*} (L : List α) (r : ℕ) (hr0 : 0 < r) (hr : r < L.length) :
    L = L.take (r - 1) ++ [L[r - 1]'(by omega), L[r]'hr] ++ L.drop (r + 1) := by
  have h1 : L.take (r + 1) = L.take r ++ [L[r]'hr] := List.take_succ_eq_append_getElem hr
  have h2 : L.take r = L.take (r - 1) ++ [L[r - 1]'(by omega)] := by
    have hlt : r - 1 < L.length := by omega
    have hstep := List.take_succ_eq_append_getElem (l := L) (i := r - 1) hlt
    have heq : r - 1 + 1 = r := by omega
    rw [heq] at hstep
    exact hstep
  have h3 : L = L.take (r + 1) ++ L.drop (r + 1) := (List.take_append_drop (r + 1) L).symm
  conv_lhs => rw [h3, h1, h2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma swapAdj_perm {α : Type*} (L : List α) (r : ℕ) (hr0 : 0 < r) (hr : r < L.length) :
    (swapAdj L r hr0 hr).Perm L := by
  have hsplit := list_split_two L r hr0 hr
  refine List.Perm.trans ?_ (List.Perm.of_eq hsplit.symm)
  unfold swapAdj
  apply List.Perm.append_right
  apply List.Perm.append_left
  exact List.Perm.swap _ _ []

private lemma swapAdj_take_of_lt {α : Type*} (L : List α) (r j : ℕ) (hr0 : 0 < r)
    (hr : r < L.length) (hj : j < r) :
    (swapAdj L r hr0 hr).take j = L.take j := by
  have hlen : (L.take (r - 1)).length = r - 1 := by simp; omega
  have h1 : (swapAdj L r hr0 hr).take j = (L.take (r - 1)).take j := by
    unfold swapAdj
    rw [List.append_assoc, List.take_append_of_le_length (by omega)]
  have h2 : L.take j = (L.take (r - 1)).take j := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [h1, h2]

private lemma swapAdj_drop_perm_of_lt {α : Type*} (L : List α) (r j : ℕ) (hr0 : 0 < r)
    (hr : r < L.length) (hj : j < r) :
    ((swapAdj L r hr0 hr).drop j).Perm (L.drop j) := by
  have h1 : ((swapAdj L r hr0 hr).take j ++ (swapAdj L r hr0 hr).drop j).Perm
      (L.take j ++ L.drop j) := by
    rw [List.take_append_drop, List.take_append_drop]
    exact swapAdj_perm L r hr0 hr
  rw [swapAdj_take_of_lt L r j hr0 hr hj] at h1
  exact (List.perm_append_left_iff _).mp h1

private lemma swapAdj_drop_of_gt {α : Type*} (L : List α) (r j : ℕ) (hr0 : 0 < r)
    (hr : r < L.length) (hj : r < j) :
    (swapAdj L r hr0 hr).drop j = L.drop j := by
  have hlen1 : (L.take (r - 1) ++ [L[r]'hr, L[r - 1]'(by omega)]).length = r + 1 := by
    simp; omega
  have h1 : (swapAdj L r hr0 hr).drop j = (L.drop (r + 1)).drop (j - (r + 1)) := by
    unfold swapAdj
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen1]
  have h2 : L.drop j = (L.drop (r + 1)).drop (j - (r + 1)) := by
    rw [List.drop_drop]
    congr 1; omega
  rw [h1, h2]

private lemma swapAdj_take_perm_of_gt {α : Type*} (L : List α) (r j : ℕ) (hr0 : 0 < r)
    (hr : r < L.length) (hj : r < j) :
    ((swapAdj L r hr0 hr).take j).Perm (L.take j) := by
  have h1 : ((swapAdj L r hr0 hr).take j ++ (swapAdj L r hr0 hr).drop j).Perm
      (L.take j ++ L.drop j) := by
    rw [List.take_append_drop, List.take_append_drop]
    exact swapAdj_perm L r hr0 hr
  rw [swapAdj_drop_of_gt L r j hr0 hr hj] at h1
  exact (List.perm_append_right_iff _).mp h1

private lemma swapAdj_swapAdj {α : Type*} (L : List α) (r : ℕ) (hr0 : 0 < r) (hr : r < L.length) :
    swapAdj (swapAdj L r hr0 hr) r hr0 (by rw [swapAdj_length]; exact hr) = L := by
  set L' := swapAdj L r hr0 hr
  have hlen : (L.take (r - 1)).length = r - 1 := by simp; omega
  have htake : L'.take (r - 1) = L.take (r - 1) :=
    swapAdj_take_of_lt L r (r - 1) hr0 hr (by omega)
  have hdrop : L'.drop (r + 1) = L.drop (r + 1) :=
    swapAdj_drop_of_gt L r (r + 1) hr0 hr (by omega)
  have hget1 : L'[r - 1]'(by rw [swapAdj_length]; omega) = L[r]'hr := by
    simp only [L', swapAdj, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  have hget2 : L'[r]'(by rw [swapAdj_length]; exact hr) = L[r - 1]'(by omega) := by
    simp only [L', swapAdj, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hidx : r - (L.take (r - 1)).length = 1 := by omega
    simp only [hidx, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero]
  change L'.take (r - 1) ++ [L'[r]'(by rw [swapAdj_length]; exact hr),
      L'[r - 1]'(by rw [swapAdj_length]; omega)] ++ L'.drop (r + 1) = L
  rw [htake, hdrop, hget1, hget2]
  exact (list_split_two L r hr0 hr).symm

private lemma swapAdj_ne_of_nodup {α : Type*} {L : List α} (hnod : L.Nodup)
    (r : ℕ) (hr0 : 0 < r) (hr : r < L.length) :
    swapAdj L r hr0 hr ≠ L := by
  intro heq
  have hget : (swapAdj L r hr0 hr)[r - 1]'(by rw [swapAdj_length]; omega) =
      L[r - 1]'(by omega) := by
    simp [heq]
  have hlen : (L.take (r - 1)).length = r - 1 := by simp; omega
  have hget' : (swapAdj L r hr0 hr)[r - 1]'(by rw [swapAdj_length]; omega) = L[r]'hr := by
    simp only [swapAdj, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  rw [hget'] at hget
  have hidx := (List.Nodup.getElem_inj_iff hnod).mp hget
  omega

private lemma tail_append_head_perm {α : Type*} (L : List α) (h : 0 < L.length) :
    (L.tail ++ [L[0]'h]).Perm L := by
  cases L with
  | nil => simp at h
  | cons p rest =>
    simp only [List.tail_cons, List.getElem_cons_zero]
    exact List.perm_append_singleton p rest

private lemma cons_tail_eq {α : Type*} (L : List α) (h : 0 < L.length) :
    L[0]'h :: L.tail = L := by
  cases L with
  | nil => simp at h
  | cons p rest => rfl

/-- Swap step operation on a reflected simplex at interior index `0 < r < σ.steps.length`. -/
private def swapSimplex (σ : ReflectedSimplex n m) (r : ℕ)
    (hr0 : 0 < r) (hr : r < σ.steps.length) : ReflectedSimplex n m where
  a := σ.a
  steps := swapAdj σ.steps r hr0 hr
  axes_nodup := ((swapAdj_perm σ.steps r hr0 hr).map Prod.snd).nodup_iff.mpr σ.axes_nodup
  a_eq_zero := fun i hi => σ.a_eq_zero i fun hmem =>
    hi (((swapAdj_perm σ.steps r hr0 hr).map Prod.snd).mem_iff.mpr hmem)

private lemma swapSimplex_vertex (σ : ReflectedSimplex n m) (r : ℕ)
    (hr0 : 0 < r) (hr : r < σ.steps.length)
    (j : Fin (σ.steps.length + 1)) (hjr : j.val ≠ r) :
    (swapSimplex σ r hr0 hr).vertex ⟨j.val, by simp [swapSimplex, swapAdj_length]; exact Nat.le_of_lt_succ j.isLt⟩ =
      σ.vertex j := by
  ext i
  unfold ReflectedSimplex.vertex swapSimplex
  dsimp only
  rcases lt_or_gt_of_ne hjr with hlt | hgt
  · rw [swapAdj_take_of_lt σ.steps r j.val hr0 hr hlt]
    congr 1
    exact ((swapAdj_drop_perm_of_lt σ.steps r j.val hr0 hr hlt).map _).sum_eq
  · rw [swapAdj_drop_of_gt σ.steps r j.val hr0 hr hgt]
    congr 1
    exact ((swapAdj_take_perm_of_gt σ.steps r j.val hr0 hr hgt).map _).sum_eq

/-- Shift-up operation (`r = 0`, `a (steps[0].2) < m`): increment base coordinate and rotate left. -/
private def shiftUpSimplex (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m) : ReflectedSimplex n m where
  a := Function.update σ.a (σ.steps[0]'hpos).2 ⟨(σ.a (σ.steps[0]'hpos).2 : ℕ) + 1, by omega⟩
  steps := σ.steps.tail ++ [σ.steps[0]'hpos]
  axes_nodup := ((tail_append_head_perm σ.steps hpos).map Prod.snd).nodup_iff.mpr σ.axes_nodup
  a_eq_zero := by
    intro i hi
    have hi' : i ∉ σ.steps.map Prod.snd := fun h =>
      hi (((tail_append_head_perm σ.steps hpos).map Prod.snd).mem_iff.mpr h)
    have hne : i ≠ (σ.steps[0]'hpos).2 := fun h =>
      hi' (h ▸ List.mem_map_of_mem (List.getElem_mem hpos))
    simp [Function.update, hne, σ.a_eq_zero i hi']

private lemma shiftUpSimplex_length (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m) :
    (shiftUpSimplex σ hpos hlt).steps.length = σ.steps.length := by
  simp only [shiftUpSimplex, List.length_append, List.length_tail, List.length_singleton]
  omega

private lemma shiftUpSimplex_vertex (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m)
    (j : ℕ) (hj : j < σ.steps.length) :
    (shiftUpSimplex σ hpos hlt).vertex ⟨j, by rw [shiftUpSimplex_length]; omega⟩ =
      σ.vertex ⟨j + 1, by omega⟩ := by
  ext i
  set p := σ.steps[0]'hpos
  set rest := σ.steps.tail
  have hcons : p :: rest = σ.steps := cons_tail_eq σ.steps hpos
  have hj_le : j ≤ rest.length := by
    have : rest.length = σ.steps.length - 1 := List.length_tail
    omega
  have hnod : p.2 ∉ rest.map Prod.snd := by
    have h := σ.axes_nodup
    rw [← hcons, List.map_cons, List.nodup_cons] at h
    exact h.1
  unfold ReflectedSimplex.vertex shiftUpSimplex
  dsimp only
  change ((rest ++ [p]).take j |>.map fun q =>
        if q.2 = i then signInt q.1 * ((Function.update σ.a p.2 ⟨(σ.a p.2 : ℕ) + 1, by omega⟩ i : ℤ) + 1)
        else 0).sum +
      ((rest ++ [p]).drop j |>.map fun q =>
        if q.2 = i then signInt q.1 * (Function.update σ.a p.2 ⟨(σ.a p.2 : ℕ) + 1, by omega⟩ i : ℤ)
        else 0).sum =
    ((σ.steps.take (j + 1)).map fun q =>
        if q.2 = i then signInt q.1 * ((σ.a i : ℤ) + 1) else 0).sum +
    ((σ.steps.drop (j + 1)).map fun q =>
        if q.2 = i then signInt q.1 * (σ.a i : ℤ) else 0).sum
  conv_rhs => rw [← hcons]
  rw [List.take_append_of_le_length hj_le, List.drop_append_of_le_length hj_le]
  simp only [List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.sum_cons,
    List.map_append, List.sum_append]
  by_cases hi : p.2 = i
  · subst hi
    have h1 : p.2 ∉ (rest.take j).map Prod.snd := fun h => by
      rcases List.mem_map.mp h with ⟨q, hq, hq2⟩
      exact hnod (hq2 ▸ List.mem_map_of_mem (List.mem_of_mem_take hq))
    have h2 : p.2 ∉ (rest.drop j).map Prod.snd := fun h => by
      rcases List.mem_map.mp h with ⟨q, hq, hq2⟩
      exact hnod (hq2 ▸ List.mem_map_of_mem (List.mem_of_mem_drop hq))
    rw [ReflectedSimplex.map_ite_sum_eq_zero h1, ReflectedSimplex.map_ite_sum_eq_zero h2,
      ReflectedSimplex.map_ite_sum_eq_zero h1, ReflectedSimplex.map_ite_sum_eq_zero h2]
    simp only [↓reduceIte, Function.update_self, Nat.cast_add, Nat.cast_one, List.map_nil, List.sum_nil, zero_add, add_zero]
  · have hupd : Function.update σ.a p.2 ⟨(σ.a p.2 : ℕ) + 1, by omega⟩ i = σ.a i := by
      simp [Function.update, Ne.symm hi]
    simp only [hi, ↓reduceIte, hupd, List.map_nil, List.sum_nil, zero_add, add_zero]

/-- Shift-down operation (`r = k`, `0 < a (steps.getLast.2)`): decrement base coordinate and rotate right. -/
private def shiftDownSimplex (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ)) :
    ReflectedSimplex n m where
  a := Function.update σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2
    ⟨(σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ) - 1, by
      have := (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2).isLt; omega⟩
  steps := σ.steps.getLast (List.ne_nil_of_length_pos hpos) :: σ.steps.dropLast
  axes_nodup := by
    have hperm : (σ.steps.getLast (List.ne_nil_of_length_pos hpos) :: σ.steps.dropLast).Perm
        σ.steps := by
      have h := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
      exact (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq h)
    exact (hperm.map Prod.snd).nodup_iff.mpr σ.axes_nodup
  a_eq_zero := by
    intro i hi
    have hperm : (σ.steps.getLast (List.ne_nil_of_length_pos hpos) :: σ.steps.dropLast).Perm
        σ.steps := by
      have h := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
      exact (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq h)
    have hi' : i ∉ σ.steps.map Prod.snd := fun h => hi ((hperm.map Prod.snd).mem_iff.mpr h)
    have hne : i ≠ (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 := fun h =>
      hi' (h ▸ List.mem_map_of_mem (List.getLast_mem _))
    simp [Function.update, hne, σ.a_eq_zero i hi']

private lemma shiftDownSimplex_length (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ)) :
    (shiftDownSimplex σ hpos hgt).steps.length = σ.steps.length := by
  simp only [shiftDownSimplex, List.length_cons, List.length_dropLast]
  omega

private lemma shiftUp_shiftDown (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ)) :
    let σ' := shiftDownSimplex σ hpos hgt
    have hpos' : 0 < σ'.steps.length := by rw [shiftDownSimplex_length]; exact hpos
    have hlt' : (σ'.a (σ'.steps[0]'hpos').2 : ℕ) < m := by
      simp only [σ', shiftDownSimplex, List.getElem_cons_zero, Function.update_self]
      have := (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2).isLt
      omega
    shiftUpSimplex σ' hpos' hlt' = σ := by
  intro σ' hpos' hlt'
  refine ReflectedSimplex.ext ?_ ?_
  · funext i
    simp only [shiftUpSimplex, σ', shiftDownSimplex, List.getElem_cons_zero]
    by_cases hi : i = (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2
    · subst hi
      apply Fin.ext
      simp only [Function.update_self]
      omega
    · simp [Function.update, hi]
  · simp only [shiftUpSimplex, σ', shiftDownSimplex, List.tail_cons, List.getElem_cons_zero]
    exact List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)

private lemma shiftDown_shiftUp (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m) :
    let σ' := shiftUpSimplex σ hpos hlt
    have hpos' : 0 < σ'.steps.length := by rw [shiftUpSimplex_length]; exact hpos
    have hgt' : 0 < (σ'.a (σ'.steps.getLast (List.ne_nil_of_length_pos hpos')).2 : ℕ) := by
      simp only [σ', shiftUpSimplex, List.getLast_append_singleton, Function.update_self]
      omega
    shiftDownSimplex σ' hpos' hgt' = σ := by
  intro σ' hpos' hgt'
  refine ReflectedSimplex.ext ?_ ?_
  · funext i
    simp only [shiftDownSimplex, σ', shiftUpSimplex, List.getLast_append_singleton]
    by_cases hi : i = (σ.steps[0]'hpos).2
    · subst hi
      apply Fin.ext
      simp only [Function.update_self]
      omega
    · simp [Function.update, hi]
  · simp only [shiftDownSimplex, σ', shiftUpSimplex, List.getLast_append_singleton,
      List.dropLast_concat]
    exact cons_tail_eq σ.steps hpos

private lemma shiftDownSimplex_vertex (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ))
    (j : ℕ) (hj : j < σ.steps.length) :
    (shiftDownSimplex σ hpos hgt).vertex ⟨j + 1, by rw [shiftDownSimplex_length]; omega⟩ =
      σ.vertex ⟨j, by omega⟩ := by
  set σ' := shiftDownSimplex σ hpos hgt
  have hpos' : 0 < σ'.steps.length := by rw [shiftDownSimplex_length]; exact hpos
  have hlt' : (σ'.a (σ'.steps[0]'hpos').2 : ℕ) < m := by
    simp only [σ', shiftDownSimplex, List.getElem_cons_zero, Function.update_self]
    have := (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2).isLt
    omega
  have h := shiftUpSimplex_vertex σ' hpos' hlt' j (by rw [shiftDownSimplex_length]; exact hj)
  have hback : shiftUpSimplex σ' hpos' hlt' = σ := shiftUp_shiftDown σ hpos hgt
  rw [← h]
  have hEq : ∀ (τ₁ τ₂ : ReflectedSimplex n m) (hτ : τ₁ = τ₂) (k : ℕ)
      (hk₁ : k < τ₁.steps.length + 1) (hk₂ : k < τ₂.steps.length + 1),
      τ₁.vertex ⟨k, hk₁⟩ = τ₂.vertex ⟨k, hk₂⟩ := by
    rintro τ _ rfl k hk₁ hk₂; rfl
  exact hEq _ _ hback j _ _

/-- Antipodal flip operation (`r = 0`, `a (steps[0].2) = m`): negate all step signs. -/
private def flipSimplex (σ : ReflectedSimplex n m) : ReflectedSimplex n m where
  a := σ.a
  steps := σ.steps.map negLabel
  axes_nodup := by
    have heq : (σ.steps.map negLabel).map Prod.snd = σ.steps.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [heq]; exact σ.axes_nodup
  a_eq_zero := by
    have heq : (σ.steps.map negLabel).map Prod.snd = σ.steps.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [heq]; exact σ.a_eq_zero

private lemma flipSimplex_length (σ : ReflectedSimplex n m) :
    (flipSimplex σ).steps.length = σ.steps.length := by
  simp [flipSimplex]

private lemma flipSimplex_flipSimplex (σ : ReflectedSimplex n m) :
    flipSimplex (flipSimplex σ) = σ := by
  refine ReflectedSimplex.ext rfl ?_
  simp [flipSimplex, List.map_map, Function.comp_def]

private lemma flipSimplex_ne (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length) :
    flipSimplex σ ≠ σ := by
  intro h
  have hs : σ.steps.map negLabel = σ.steps := congrArg ReflectedSimplex.steps h
  have hget : (σ.steps.map negLabel)[0]'(by simpa using hpos) = σ.steps[0]'hpos := by
    simp [hs]
  rw [List.getElem_map] at hget
  exact negLabel_ne _ hget

private lemma flipSimplex_vertex (σ : ReflectedSimplex n m) (r : Fin (σ.steps.length + 1)) :
    (flipSimplex σ).vertex ⟨r.val, by rw [flipSimplex_length]; exact r.isLt⟩ = -σ.vertex r := by
  ext i
  unfold ReflectedSimplex.vertex flipSimplex
  simp only [Pi.neg_apply, ← List.map_take, ← List.map_drop, List.map_map]
  have h1 : ∀ (L : List (Bool × Fin n)) (c : ℤ),
      (L.map ((fun p => if p.2 = i then signInt p.1 * c else 0) ∘ negLabel)).sum =
      -(L.map fun p => if p.2 = i then signInt p.1 * c else 0).sum := by
    intro L c
    induction L with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, negLabel, signInt_not,
        neg_mul, ih]
      by_cases hp : p.2 = i
      · simp [hp]; ring
      · simp [hp]
  rw [h1, h1]
  ring

private lemma flipSimplex_signedSupport (σ : ReflectedSimplex n m) :
    (flipSimplex σ).signedSupport = σ.signedSupport.image negLabel := by
  ext l
  simp [ReflectedSimplex.signedSupport, flipSimplex]

/-- Drop-last operation (`r = k`, `a (steps.getLast.2) = 0`): reduce dimension by 1. -/
private def dropLastSimplex (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hzero : (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ) = 0) :
    ReflectedSimplex n m where
  a := σ.a
  steps := σ.steps.dropLast
  axes_nodup := by
    have h := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
    have hnod := σ.axes_nodup
    rw [← h, List.map_append] at hnod
    exact (List.nodup_append.mp hnod).1
  a_eq_zero := by
    intro i hi
    by_cases hi' : i ∈ σ.steps.map Prod.snd
    · have h := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
      rw [← h, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hi'
      rcases hi' with hmem | rfl
      · exact (hi hmem).elim
      · exact hzero
    · exact σ.a_eq_zero i hi'

private lemma dropLastSimplex_length (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hzero : (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ) = 0) :
    (dropLastSimplex σ hpos hzero).steps.length = σ.steps.length - 1 := by
  simp [dropLastSimplex]

private lemma dropLastSimplex_vertex (σ : ReflectedSimplex n m) (hpos : 0 < σ.steps.length)
    (hzero : (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ) = 0)
    (j : ℕ) (hj : j < σ.steps.length) :
    (dropLastSimplex σ hpos hzero).vertex ⟨j, by rw [dropLastSimplex_length]; omega⟩ =
      σ.vertex ⟨j, by omega⟩ := by
  ext i
  have hlen : σ.steps.dropLast.length = σ.steps.length - 1 := List.length_dropLast
  have hj_le : j ≤ σ.steps.dropLast.length := by omega
  have hsplit := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
  unfold ReflectedSimplex.vertex dropLastSimplex
  dsimp only
  conv_rhs => rw [← hsplit]
  rw [List.take_append_of_le_length hj_le, List.drop_append_of_le_length hj_le,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  by_cases hi : (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 = i
  · subst hi
    simp [hzero]
  · simp [hi]

/-- Append-step operation (Type B upward door): increase dimension by 1 along a fresh axis. -/
private def appendSimplex (σ : ReflectedSimplex n m) (c : Bool × Fin n)
    (hc : c.2 ∉ σ.steps.map Prod.snd) : ReflectedSimplex n m where
  a := σ.a
  steps := σ.steps ++ [c]
  axes_nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨σ.axes_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]
    rintro rfl
    exact hc hx
  a_eq_zero := fun i hi => σ.a_eq_zero i fun h => hi (by simp [h])

private lemma appendSimplex_length (σ : ReflectedSimplex n m) (c : Bool × Fin n)
    (hc : c.2 ∉ σ.steps.map Prod.snd) :
    (appendSimplex σ c hc).steps.length = σ.steps.length + 1 := by
  simp [appendSimplex]

private lemma appendSimplex_vertex (σ : ReflectedSimplex n m) (c : Bool × Fin n)
    (hc : c.2 ∉ σ.steps.map Prod.snd) (j : Fin (σ.steps.length + 1)) :
    (appendSimplex σ c hc).vertex ⟨j.val, by rw [appendSimplex_length]; omega⟩ =
      σ.vertex j := by
  ext i
  have hj_le : j.val ≤ σ.steps.length := Nat.le_of_lt_succ j.isLt
  have hzero : (σ.a c.2 : ℕ) = 0 := σ.a_eq_zero c.2 hc
  unfold ReflectedSimplex.vertex appendSimplex
  dsimp only
  rw [List.take_append_of_le_length hj_le, List.drop_append_of_le_length hj_le,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  by_cases hi : c.2 = i
  · subst hi; simp [hzero]
  · simp [hi]

/-- A simplex is valid for `ℓ` if its signed support is contained in the image of `ℓ` on its vertices. -/
private def IsValid (ℓ : (Fin n → ℤ) → Bool × Fin n) (σ : ReflectedSimplex n m) : Prop :=
  σ.signedSupport ⊆ Finset.univ.image (fun r => ℓ (σ.vertex r))

/-- Type of candidate doors `(σ, opt)` where `some r` is a facet door and `none` is an upward door. -/
private abbrev Door (n m : ℕ) : Type :=
  Σ σ : ReflectedSimplex n m, Option (Fin (σ.steps.length + 1))

private lemma door_ext {σ₁ σ₂ : ReflectedSimplex n m} (hσ : σ₁ = σ₂) :
    ∀ {o₁ : Option (Fin (σ₁.steps.length + 1))} {o₂ : Option (Fin (σ₂.steps.length + 1))},
      o₁.map Fin.val = o₂.map Fin.val → (⟨σ₁, o₁⟩ : Door n m) = ⟨σ₂, o₂⟩ := by
  subst hσ
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp_all [Fin.ext_iff]

private def IsDoor (ℓ : (Fin n → ℤ) → Bool × Fin n) (d : Door n m) : Prop :=
  IsValid ℓ d.1 ∧
    match d.2 with
    | some r => 0 < d.1.steps.length ∧
        d.1.signedSupport ⊆ (Finset.univ.erase r).image (fun j => ℓ (d.1.vertex j))
    | none => ∃ r : Fin (d.1.steps.length + 1), ℓ (d.1.vertex r) ∉ d.1.signedSupport

/-- If a valid simplex has an extra label outside its signed support and no complementary edge,
that extra label is unique and its axis does not lie in `σ.steps`. -/
private lemma existsUnique_extra_label {ℓ : (Fin n → ℤ) → Bool × Fin n}
    (hno : ∀ (σ : ReflectedSimplex n m) (r₁ r₂ : Fin (σ.steps.length + 1)),
      ℓ (σ.vertex r₁) ≠ negLabel (ℓ (σ.vertex r₂)))
    {σ : ReflectedSimplex n m} (hval : IsValid ℓ σ)
    (hex : ∃ r : Fin (σ.steps.length + 1), ℓ (σ.vertex r) ∉ σ.signedSupport) :
    ∃! c : Bool × Fin n,
      (∃ r : Fin (σ.steps.length + 1), ℓ (σ.vertex r) = c) ∧
      c ∉ σ.signedSupport ∧
      c.2 ∉ σ.steps.map Prod.snd := by
  classical
  rcases hex with ⟨r₀, hr₀⟩
  set c₀ := ℓ (σ.vertex r₀)
  have hc₀_axis : c₀.2 ∉ σ.steps.map Prod.snd := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨⟨b, j⟩, hp, hji⟩
    dsimp only at hji
    subst hji
    by_cases hb : b = c₀.1
    · subst hb
      exact hr₀ (ReflectedSimplex.mem_signedSupport.mpr hp)
    · have hneg : negLabel c₀ = (b, c₀.2) := by
        cases hc : c₀ with | mk b₀ j₀ =>
        simp only [hc] at hb ⊢
        simp only [negLabel, Prod.mk.injEq, and_true]
        cases b <;> cases b₀ <;> simp_all
      have hmem_supp : negLabel c₀ ∈ σ.signedSupport := by
        rw [hneg]; exact ReflectedSimplex.mem_signedSupport.mpr hp
      rcases Finset.mem_image.mp (hval hmem_supp) with ⟨r₁, _, hr₁⟩
      exact hno σ r₁ r₀ hr₁
  refine ⟨c₀, ⟨⟨r₀, rfl⟩, hr₀, hc₀_axis⟩, ?_⟩
  rintro c ⟨⟨r₁, hr₁⟩, hc_not, _⟩
  by_contra hne
  have hrne : r₁ ≠ r₀ := fun h => hne (by rw [← hr₁, h])
  have hsub : σ.signedSupport ⊆
      ((Finset.univ.erase r₀).erase r₁).image (fun r => ℓ (σ.vertex r)) := by
    intro y hy
    rcases Finset.mem_image.mp (hval hy) with ⟨j, _, rfl⟩
    refine Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, rfl⟩
    · rintro rfl; exact hc_not (hr₁ ▸ hy)
    · rintro rfl; exact hr₀ hy
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hr₁_mem : r₁ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ _⟩
  have hcard_er : ((Finset.univ.erase r₀).erase r₁).card + 1 = σ.steps.length := by
    rw [Finset.card_erase_of_mem hr₁_mem, Finset.card_erase_of_mem (Finset.mem_univ r₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [σ.card_signedSupport] at hle
  omega

/-- **Tucker's Combinatorial Lemma (Reflected-Kuhn Simplicial Form)** (Freund–Todd 1981;
Matoušek 2003, Theorem 2.3.1). Every labeling `ℓ : (Fin n → ℤ) → Bool × Fin n` antipodal on the
boundary `{v ∈ ℤ^n : max_i |v i| = m + 1}` of `{-(m + 1), …, m + 1}^n` admits a reflected Kuhn
simplex containing two vertices with opposite labels. -/
theorem tucker_reflectedSimplex {n m : ℕ}
    (ℓ : (Fin n → ℤ) → Bool × Fin n)
    (hanti : ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ (m + 1 : ℕ)) → (∃ i, |v i| = (m + 1 : ℕ)) →
      ℓ (-v) = negLabel (ℓ v)) :
    ∃ (σ : ReflectedSimplex n m) (r₁ r₂ : Fin (σ.steps.length + 1)),
      ℓ (σ.vertex r₁) = negLabel (ℓ (σ.vertex r₂)) := by
  classical
  by_contra hno
  push Not at hno
  -- Step 1: The set `D` of all active doors has odd cardinality.
  let D : Finset (Door n m) := Finset.univ.filter (IsDoor ℓ)
  have hD_odd : Odd D.card := by
    have hcard_eq : D.card = ∑ σ : ReflectedSimplex n m,
        (Finset.univ.filter (fun opt : Option (Fin (σ.steps.length + 1)) =>
          IsDoor ℓ ⟨σ, opt⟩)).card := by
      have : D = Finset.univ.sigma (fun σ : ReflectedSimplex n m =>
          Finset.univ.filter (fun opt : Option (Fin (σ.steps.length + 1)) =>
            IsDoor ℓ ⟨σ, opt⟩)) := by
        ext ⟨σ, opt⟩
        simp [D]
      rw [this, Finset.card_sigma]
    let σ₀ : ReflectedSimplex n m :=
      ⟨fun _ => 0, [], List.nodup_nil, fun _ _ => rfl⟩
    have hσ₀_unique : ∀ σ : ReflectedSimplex n m, σ.steps.length = 0 → σ = σ₀ := by
      intro σ hlen
      have hs : σ.steps = [] := List.eq_nil_of_length_eq_zero hlen
      refine ReflectedSimplex.ext ?_ hs
      funext i
      exact Fin.ext (σ.a_eq_zero i (by simp [hs]))
    have hcount_σ₀ : (Finset.univ.filter (fun opt : Option (Fin (σ₀.steps.length + 1)) =>
        IsDoor ℓ ⟨σ₀, opt⟩)).card = 1 := by
      have hset : Finset.univ.filter (fun opt : Option (Fin (σ₀.steps.length + 1)) =>
          IsDoor ℓ ⟨σ₀, opt⟩) = {none} := by
        ext opt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases opt with
        | none =>
          simp only [iff_true, IsDoor, IsValid, ReflectedSimplex.signedSupport, σ₀,
            List.toFinset_nil, Finset.empty_subset, true_and, Finset.notMem_empty, not_false_eq_true]
          exact ⟨⟨0, by simp⟩, trivial⟩
        | some r =>
          simp [IsDoor, σ₀]
      rw [hset, Finset.card_singleton]
    have hcount_other : ∀ σ : ReflectedSimplex n m, σ ≠ σ₀ →
        Even (Finset.univ.filter (fun opt : Option (Fin (σ.steps.length + 1)) =>
          IsDoor ℓ ⟨σ, opt⟩)).card := by
      intro σ hne
      have hpos : 0 < σ.steps.length := Nat.pos_of_ne_zero fun h0 => hne (hσ₀_unique σ h0)
      by_cases hval : IsValid ℓ σ
      · let F_some := Finset.univ.filter (fun r : Fin (σ.steps.length + 1) =>
          σ.signedSupport ⊆ (Finset.univ.erase r).image (fun j => ℓ (σ.vertex j)))
        have hsplit : (Finset.univ.filter (fun opt : Option (Fin (σ.steps.length + 1)) =>
            IsDoor ℓ ⟨σ, opt⟩)).card =
            F_some.card + (if ∃ r : Fin (σ.steps.length + 1),
              ℓ (σ.vertex r) ∉ σ.signedSupport then 1 else 0) := by
          set S_opt := Finset.univ.filter (fun opt : Option (Fin (σ.steps.length + 1)) =>
            IsDoor ℓ ⟨σ, opt⟩)
          have hdisj : Disjoint (F_some.image Option.some)
              (if ∃ r : Fin (σ.steps.length + 1), ℓ (σ.vertex r) ∉ σ.signedSupport
               then {none} else ∅) := by
            split_ifs <;> simp
          have hunion : S_opt = F_some.image Option.some ∪
              (if ∃ r : Fin (σ.steps.length + 1), ℓ (σ.vertex r) ∉ σ.signedSupport
               then {none} else ∅) := by
            ext opt
            cases opt with
            | none =>
              split_ifs with hex <;> simp [S_opt, IsDoor, hval, hex]
            | some r =>
              split_ifs with hex <;> simp [S_opt, F_some, IsDoor, hval, hpos]
          rw [hunion, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (Option.some_injective _)]
          split_ifs <;> simp
        rw [hsplit, door_count_of_covering hpos σ.signedSupport σ.card_signedSupport
          (fun r => ℓ (σ.vertex r)) hval]
        exact ⟨1, rfl⟩
      · have hemp : Finset.univ.filter (fun opt : Option (Fin (σ.steps.length + 1)) =>
            IsDoor ℓ ⟨σ, opt⟩) = ∅ := by
          ext opt; simp [IsDoor, hval]
        rw [hemp, Finset.card_empty]
        exact ⟨0, rfl⟩
    rw [hcard_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀), hcount_σ₀]
    have heven_rest : Even (∑ σ ∈ Finset.univ.erase σ₀,
        (Finset.univ.filter (fun opt : Option (Fin (σ.steps.length + 1)) =>
          IsDoor ℓ ⟨σ, opt⟩)).card) := by
      refine even_sum_nat _ _ fun σ hσ => hcount_other σ (Finset.mem_erase.mp hσ).1
    rcases heven_rest with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  -- Step 2: Construct the fixed-point-free involution `partner : Door n m → Door n m` on `D`.
  let partner : Door n m → Door n m := fun d =>
    if hd : IsDoor ℓ d then
      match d with
      | ⟨σ, none⟩ =>
        have hex : ∃ r : Fin (σ.steps.length + 1), ℓ (σ.vertex r) ∉ σ.signedSupport := hd.2
        have hu := existsUnique_extra_label hno hd.1 hex
        let c := Classical.choose hu.exists
        have hc : (∃ r, ℓ (σ.vertex r) = c) ∧ c ∉ σ.signedSupport ∧
            c.2 ∉ σ.steps.map Prod.snd := Classical.choose_spec hu.exists
        let σ' := appendSimplex σ c hc.2.2
        ⟨σ', some ⟨σ'.steps.length, Nat.lt_succ_self _⟩⟩
      | ⟨σ, some r⟩ =>
        have hpos : 0 < σ.steps.length := hd.2.1
        if hr0 : r.val = 0 then
          if hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m then
            let σ' := shiftUpSimplex σ hpos hlt
            ⟨σ', some ⟨σ'.steps.length, Nat.lt_succ_self _⟩⟩
          else
            let σ' := flipSimplex σ
            ⟨σ', some ⟨0, Nat.zero_lt_succ _⟩⟩
        else if hrk : r.val = σ.steps.length then
          if hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ) then
            let σ' := shiftDownSimplex σ hpos hgt
            ⟨σ', some ⟨0, Nat.zero_lt_succ _⟩⟩
          else
            let σ' := dropLastSimplex σ hpos (by omega)
            ⟨σ', none⟩
        else
          have h0 : 0 < r.val := Nat.pos_of_ne_zero hr0
          have hk : r.val < σ.steps.length := by have := r.isLt; omega
          let σ' := swapSimplex σ r.val h0 hk
          ⟨σ', some ⟨r.val, by simp [σ', swapSimplex, swapAdj_length]; omega⟩⟩
    else d
  -- Step 3: Verify `partner` maps `D` into `D`, has no fixed points on `D`, and is involutive on `D`.
  have hpartner_mem : ∀ d ∈ D, partner d ∈ D := by
    intro ⟨σ, opt⟩ hd_mem
    have hd : IsDoor ℓ ⟨σ, opt⟩ := (Finset.mem_filter.mp hd_mem).2
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    cases opt with
    | none =>
      simp only [partner, hd, ↓reduceDIte]
      have hex : ∃ r : Fin (σ.steps.length + 1), ℓ (σ.vertex r) ∉ σ.signedSupport := hd.2
      set hu := existsUnique_extra_label hno hd.1 hex
      set c := Classical.choose hu.exists
      have hc : (∃ r, ℓ (σ.vertex r) = c) ∧ c ∉ σ.signedSupport ∧
          c.2 ∉ σ.steps.map Prod.snd := Classical.choose_spec hu.exists
      set σ' := appendSimplex σ c hc.2.2
      have hpos' : 0 < σ'.steps.length := by rw [appendSimplex_length]; omega
      have hcov_facet : σ'.signedSupport ⊆
          (Finset.univ.erase ⟨σ'.steps.length, Nat.lt_succ_self _⟩).image
            (fun j => ℓ (σ'.vertex j)) := by
        intro l hl
        rw [ReflectedSimplex.mem_signedSupport] at hl
        simp only [σ', appendSimplex, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · rcases Finset.mem_image.mp (hd.1 (ReflectedSimplex.mem_signedSupport.mpr hl)) with
            ⟨j, _, hj⟩
          have hj_lt : j.val < σ.steps.length + 1 := j.isLt
          refine Finset.mem_image.mpr ⟨⟨j.val, by rw [appendSimplex_length]; omega⟩,
            Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro heq
            have : j.val = σ'.steps.length := congrArg Fin.val heq
            rw [appendSimplex_length] at this
            omega
          · rw [appendSimplex_vertex]; exact hj
        · rcases hc.1 with ⟨j, hj⟩
          have hj_lt : j.val < σ.steps.length + 1 := j.isLt
          refine Finset.mem_image.mpr ⟨⟨j.val, by rw [appendSimplex_length]; omega⟩,
            Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro heq
            have : j.val = σ'.steps.length := congrArg Fin.val heq
            rw [appendSimplex_length] at this
            omega
          · rw [appendSimplex_vertex]; exact hj
      exact ⟨hcov_facet.trans (Finset.image_subset_image (Finset.erase_subset _ _)),
        hpos', hcov_facet⟩
    | some r =>
      have hpos : 0 < σ.steps.length := hd.2.1
      have hfacet : σ.signedSupport ⊆
          (Finset.univ.erase r).image (fun j => ℓ (σ.vertex j)) := hd.2.2
      simp only [partner, hd, ↓reduceDIte]
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceDIte]
        by_cases hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m
        · simp only [hlt, ↓reduceDIte]
          set σ' := shiftUpSimplex σ hpos hlt
          have hpos' : 0 < σ'.steps.length := by rw [shiftUpSimplex_length]; exact hpos
          have hsupp : σ'.signedSupport = σ.signedSupport := by
            ext l
            simp only [ReflectedSimplex.mem_signedSupport, σ', shiftUpSimplex]
            exact (tail_append_head_perm σ.steps hpos).mem_iff
          have hcov_facet : σ'.signedSupport ⊆
              (Finset.univ.erase ⟨σ'.steps.length, Nat.lt_succ_self _⟩).image
                (fun j => ℓ (σ'.vertex j)) := by
            rw [hsupp]
            intro l hl
            rcases Finset.mem_image.mp (hfacet hl) with ⟨j, hj_er, hlj⟩
            have hj_ne : j ≠ r := (Finset.mem_erase.mp hj_er).1
            have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj_ne (Fin.ext (by omega))
            have hjm1 : j.val - 1 < σ.steps.length := by have := j.isLt; omega
            refine Finset.mem_image.mpr ⟨⟨j.val - 1, by rw [shiftUpSimplex_length]; omega⟩,
              Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro heq
              have : j.val - 1 = σ'.steps.length := congrArg Fin.val heq
              rw [shiftUpSimplex_length] at this
              omega
            · have hv := shiftUpSimplex_vertex σ hpos hlt (j.val - 1) hjm1
              have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (σ.steps.length + 1)) = j := by
                apply Fin.ext; dsimp only; omega
              rw [hv, hfin]; exact hlj
          exact ⟨hcov_facet.trans (Finset.image_subset_image (Finset.erase_subset _ _)),
            hpos', hcov_facet⟩
        · simp only [hlt, ↓reduceDIte]
          have ham : (σ.a (σ.steps[0]'hpos).2 : ℕ) = m := by
            have := (σ.a (σ.steps[0]'hpos).2).isLt; omega
          set σ' := flipSimplex σ
          have hpos' : 0 < σ'.steps.length := by rw [flipSimplex_length]; exact hpos
          have hcov_facet : σ'.signedSupport ⊆
              (Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩).image
                (fun j => ℓ (σ'.vertex j)) := by
            rw [flipSimplex_signedSupport]
            intro l hl
            rcases Finset.mem_image.mp hl with ⟨l₀, hl₀, rfl⟩
            rcases Finset.mem_image.mp (hfacet hl₀) with ⟨j, hj_er, hlj⟩
            have hj_ne : j ≠ r := (Finset.mem_erase.mp hj_er).1
            have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj_ne (Fin.ext (by omega))
            refine Finset.mem_image.mpr ⟨⟨j.val, by rw [flipSimplex_length]; exact j.isLt⟩,
              Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro heq; have : j.val = 0 := congrArg Fin.val heq; omega
            · rw [flipSimplex_vertex]
              have hbnd : ∃ i, |σ.vertex j i| = (m + 1 : ℕ) := by
                refine ⟨(σ.steps[0]'hpos).2, ?_⟩
                rw [σ.vertex_eq_of_getElem j hpos]
                simp only [hj_pos, ↓reduceIte, abs_mul, abs_signInt, one_mul, ham,
                  abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) + 1)]
                push_cast; ring
              rw [hanti (σ.vertex j) (σ.abs_vertex_le j) hbnd, hlj]
          exact ⟨hcov_facet.trans (Finset.image_subset_image (Finset.erase_subset _ _)),
            hpos', hcov_facet⟩
      · simp only [hr0, ↓reduceDIte]
        by_cases hrk : r.val = σ.steps.length
        · simp only [hrk, ↓reduceDIte]
          by_cases hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ)
          · simp only [hgt, ↓reduceDIte]
            set σ' := shiftDownSimplex σ hpos hgt
            have hpos' : 0 < σ'.steps.length := by rw [shiftDownSimplex_length]; exact hpos
            have hsupp : σ'.signedSupport = σ.signedSupport := by
              ext l
              simp only [ReflectedSimplex.mem_signedSupport, σ', shiftDownSimplex]
              have hsplit := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
              have hperm : (σ.steps.getLast (List.ne_nil_of_length_pos hpos) ::
                  σ.steps.dropLast).Perm σ.steps :=
                (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq hsplit)
              exact hperm.mem_iff
            have hcov_facet : σ'.signedSupport ⊆
                (Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩).image
                  (fun j => ℓ (σ'.vertex j)) := by
              rw [hsupp]
              intro l hl
              rcases Finset.mem_image.mp (hfacet hl) with ⟨j, hj_er, hlj⟩
              have hj_ne : j ≠ r := (Finset.mem_erase.mp hj_er).1
              have hj_lt : j.val < σ.steps.length := by
                have := j.isLt
                have hne' := Fin.val_ne_of_ne hj_ne
                omega
              refine Finset.mem_image.mpr ⟨⟨j.val + 1, by rw [shiftDownSimplex_length]; omega⟩,
                Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
              · intro heq; have : j.val + 1 = 0 := congrArg Fin.val heq; omega
              · rw [shiftDownSimplex_vertex σ hpos hgt j.val hj_lt]; exact hlj
            exact ⟨hcov_facet.trans (Finset.image_subset_image (Finset.erase_subset _ _)),
              hpos', hcov_facet⟩
          · simp only [hgt, ↓reduceDIte]
            have hzero : (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ) = 0 := by
              omega
            set σ' := dropLastSimplex σ hpos hzero
            set c := σ.steps.getLast (List.ne_nil_of_length_pos hpos)
            have hc_not : c ∉ σ'.signedSupport := by
              rw [ReflectedSimplex.mem_signedSupport]
              intro hmem
              have hsplit := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
              have hnod := σ.steps_nodup
              rw [← hsplit, List.nodup_append] at hnod
              exact hnod.2.2 c hmem c (List.mem_singleton_self c) rfl
            have hcov_all : σ.signedSupport ⊆ Finset.univ.image (fun j => ℓ (σ'.vertex j)) := by
              intro l hl
              rcases Finset.mem_image.mp (hfacet hl) with ⟨j, hj_er, hlj⟩
              have hj_ne : j ≠ r := (Finset.mem_erase.mp hj_er).1
              have hj_lt : j.val < σ.steps.length := by
                have := j.isLt
                have hne' := Fin.val_ne_of_ne hj_ne
                omega
              refine Finset.mem_image.mpr ⟨⟨j.val, by rw [dropLastSimplex_length]; omega⟩,
                Finset.mem_univ _, ?_⟩
              rw [dropLastSimplex_vertex σ hpos hzero j.val hj_lt]; exact hlj
            have hsub_supp : σ'.signedSupport ⊆ σ.signedSupport := by
              intro l hl
              rw [ReflectedSimplex.mem_signedSupport] at hl ⊢
              exact List.mem_of_mem_dropLast hl
            have hc_in : c ∈ σ.signedSupport :=
              ReflectedSimplex.mem_signedSupport.mpr (List.getLast_mem _)
            rcases Finset.mem_image.mp (hcov_all hc_in) with ⟨j₀, _, hj₀⟩
            exact ⟨hsub_supp.trans hcov_all, ⟨j₀, hj₀.symm ▸ hc_not⟩⟩
        · simp only [hrk, ↓reduceDIte]
          have h0 : 0 < r.val := Nat.pos_of_ne_zero hr0
          have hk : r.val < σ.steps.length := by have := r.isLt; omega
          set σ' := swapSimplex σ r.val h0 hk
          have hlen' : σ'.steps.length = σ.steps.length := swapAdj_length σ.steps r.val h0 hk
          have hpos' : 0 < σ'.steps.length := by rw [hlen']; exact hpos
          have hsupp : σ'.signedSupport = σ.signedSupport := by
            ext l
            simp only [ReflectedSimplex.mem_signedSupport, σ', swapSimplex]
            exact (swapAdj_perm σ.steps r.val h0 hk).mem_iff
          have hcov_facet : σ'.signedSupport ⊆
              (Finset.univ.erase ⟨r.val, by rw [hlen']; exact r.isLt⟩).image
                (fun j => ℓ (σ'.vertex j)) := by
            rw [hsupp]
            intro l hl
            rcases Finset.mem_image.mp (hfacet hl) with ⟨j, hj_er, hlj⟩
            have hj_ne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj_er).1 (Fin.ext h)
            refine Finset.mem_image.mpr
              ⟨⟨j.val, by rw [hlen']; exact j.isLt⟩,
                Finset.mem_erase.mpr ⟨fun heq => hj_ne (congrArg (Fin.val : Fin (σ'.steps.length + 1) → ℕ) heq), Finset.mem_univ _⟩,
                ?_⟩
            rw [swapSimplex_vertex σ r.val h0 hk j hj_ne]; exact hlj
          exact ⟨hcov_facet.trans (Finset.image_subset_image (Finset.erase_subset _ _)),
            hpos', hcov_facet⟩
  have hpartner_ne : ∀ d ∈ D, partner d ≠ d := by
    intro ⟨σ, opt⟩ hd_mem
    have hd : IsDoor ℓ ⟨σ, opt⟩ := (Finset.mem_filter.mp hd_mem).2
    cases opt with
    | none =>
      simp only [partner, hd, ↓reduceDIte]
      intro h
      have := congrArg (fun d : Door n m => d.2.isSome) h
      simp at this
    | some r =>
      have hpos : 0 < σ.steps.length := hd.2.1
      simp only [partner, hd, ↓reduceDIte]
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceDIte]
        by_cases hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m
        · simp only [hlt, ↓reduceDIte]
          intro h
          have hval : (shiftUpSimplex σ hpos hlt).steps.length = r.val := by
            have := congrArg (fun d : Door n m => d.2.map Fin.val) h
            simpa using this
          rw [shiftUpSimplex_length] at hval; omega
        · simp only [hlt, ↓reduceDIte]
          intro h
          exact flipSimplex_ne σ hpos (congrArg Sigma.fst h)
      · simp only [hr0, ↓reduceDIte]
        by_cases hrk : r.val = σ.steps.length
        · simp only [hrk, ↓reduceDIte]
          by_cases hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ)
          · simp only [hgt, ↓reduceDIte]
            intro h
            have hval : 0 = r.val := by
              have := congrArg (fun d : Door n m => d.2.map Fin.val) h
              simpa using this
            omega
          · simp only [hgt, ↓reduceDIte]
            intro h
            have := congrArg (fun d : Door n m => d.2.isSome) h
            simp at this
        · simp only [hrk, ↓reduceDIte]
          intro h
          have hk : r.val < σ.steps.length := by have := r.isLt; omega
          have hsteps : swapAdj σ.steps r.val (Nat.pos_of_ne_zero hr0) hk = σ.steps :=
            congrArg (fun d : Door n m => d.1.steps) h
          exact swapAdj_ne_of_nodup σ.steps_nodup r.val (Nat.pos_of_ne_zero hr0) hk hsteps
  have hpartner_inv : ∀ d ∈ D, partner (partner d) = d := by
    intro d hd_mem
    have hd' : IsDoor ℓ (partner d) := (Finset.mem_filter.mp (hpartner_mem d hd_mem)).2
    rcases d with ⟨σ, opt⟩
    have hd : IsDoor ℓ ⟨σ, opt⟩ := (Finset.mem_filter.mp hd_mem).2
    cases opt with
    | none =>
      have hex : ∃ r, ℓ (σ.vertex r) ∉ σ.signedSupport := hd.2
      set hu := existsUnique_extra_label hno hd.1 hex
      set c := Classical.choose hu.exists
      have hc : (∃ r, ℓ (σ.vertex r) = c) ∧ c ∉ σ.signedSupport ∧
          c.2 ∉ σ.steps.map Prod.snd := Classical.choose_spec hu.exists
      set σ' := appendSimplex σ c hc.2.2
      have h1 : partner ⟨σ, none⟩ = ⟨σ', some ⟨σ'.steps.length, Nat.lt_succ_self _⟩⟩ := by
        simp only [partner, hd, ↓reduceDIte]
        rfl
      rw [h1] at hd' ⊢
      have hpos' : 0 < σ'.steps.length := by rw [appendSimplex_length]; omega
      have hlast : σ'.steps.getLast (List.ne_nil_of_length_pos hpos') = c := by
        simp [σ', appendSimplex]
      have hzero' : ¬ 0 < (σ'.a (σ'.steps.getLast (List.ne_nil_of_length_pos hpos')).2 : ℕ) := by
        rw [hlast]
        have := σ.a_eq_zero c.2 hc.2.2
        simp [σ', appendSimplex, this]
      have hne0' : σ'.steps.length ≠ 0 := Nat.ne_of_gt hpos'
      simp only [partner, hd', ↓reduceDIte, hne0', hzero']
      have hback : dropLastSimplex σ' hpos' (by omega) = σ := by
        refine ReflectedSimplex.ext rfl ?_
        simp [dropLastSimplex, σ', appendSimplex]
      exact door_ext hback rfl
    | some r =>
      have hpos : 0 < σ.steps.length := hd.2.1
      by_cases hr0 : r.val = 0
      · by_cases hlt : (σ.a (σ.steps[0]'hpos).2 : ℕ) < m
        · set σ' := shiftUpSimplex σ hpos hlt
          have h1 : partner ⟨σ, some r⟩ =
              ⟨σ', some ⟨σ'.steps.length, Nat.lt_succ_self _⟩⟩ := by
            simp only [partner, hd, hr0, hlt, ↓reduceDIte]
            rfl
          rw [h1] at hd' ⊢
          have hpos' : 0 < σ'.steps.length := by rw [shiftUpSimplex_length]; exact hpos
          have hne0' : σ'.steps.length ≠ 0 := Nat.ne_of_gt hpos'
          have hgt' : 0 < (σ'.a (σ'.steps.getLast (List.ne_nil_of_length_pos hpos')).2 : ℕ) := by
            simp only [σ', shiftUpSimplex, List.getLast_append_singleton, Function.update_self]
            omega
          simp only [partner, hd', ↓reduceDIte, hne0', hgt']
          have hback : shiftDownSimplex σ' hpos' hgt' = σ := shiftDown_shiftUp σ hpos hlt
          exact door_ext hback (by simp [hr0])
        · set σ' := flipSimplex σ
          have h1 : partner ⟨σ, some r⟩ = ⟨σ', some ⟨0, Nat.zero_lt_succ _⟩⟩ := by
            simp only [partner, hd, hr0, hlt, ↓reduceDIte]
            rfl
          rw [h1] at hd' ⊢
          have hpos' : 0 < σ'.steps.length := by rw [flipSimplex_length]; exact hpos
          have hlt' : ¬ (σ'.a (σ'.steps[0]'hpos').2 : ℕ) < m := by
            simpa [σ', flipSimplex, negLabel] using hlt
          simp only [partner, hd', ↓reduceDIte, hlt']
          have hback : flipSimplex σ' = σ := flipSimplex_flipSimplex σ
          exact door_ext hback (by simp [hr0])
      · by_cases hrk : r.val = σ.steps.length
        · by_cases hgt : 0 < (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ)
          · set σ' := shiftDownSimplex σ hpos hgt
            have h1 : partner ⟨σ, some r⟩ = ⟨σ', some ⟨0, Nat.zero_lt_succ _⟩⟩ := by
              simp only [partner, hd, ↓reduceDIte]
              simp only [hr0, ↓reduceDIte]
              simp only [hrk, hgt, ↓reduceDIte]
              rfl
            rw [h1] at hd' ⊢
            have hpos' : 0 < σ'.steps.length := by rw [shiftDownSimplex_length]; exact hpos
            have hlt' : (σ'.a (σ'.steps[0]'hpos').2 : ℕ) < m := by
              simp only [σ', shiftDownSimplex, List.getElem_cons_zero, Function.update_self]
              have := (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2).isLt
              omega
            simp only [partner, hd', ↓reduceDIte, hlt']
            have hback : shiftUpSimplex σ' hpos' hlt' = σ := shiftUp_shiftDown σ hpos hgt
            exact door_ext hback (by simp [hback, hrk])
          · have hzero : (σ.a (σ.steps.getLast (List.ne_nil_of_length_pos hpos)).2 : ℕ) = 0 := by
              omega
            set σ' := dropLastSimplex σ hpos hzero
            have h1 : partner ⟨σ, some r⟩ = ⟨σ', none⟩ := by
              simp only [partner, hd, ↓reduceDIte]
              simp only [hr0, ↓reduceDIte]
              simp only [hrk, hgt, ↓reduceDIte]
              rfl
            rw [h1] at hd' ⊢
            have hex' : ∃ j, ℓ (σ'.vertex j) ∉ σ'.signedSupport := hd'.2
            set hu' := existsUnique_extra_label hno hd'.1 hex'
            set c' := Classical.choose hu'.exists
            have hc' : (∃ j, ℓ (σ'.vertex j) = c') ∧ c' ∉ σ'.signedSupport ∧
                c'.2 ∉ σ'.steps.map Prod.snd := Classical.choose_spec hu'.exists
            set c₀ := σ.steps.getLast (List.ne_nil_of_length_pos hpos)
            have hc₀_prop : (∃ j, ℓ (σ'.vertex j) = c₀) ∧ c₀ ∉ σ'.signedSupport ∧
                c₀.2 ∉ σ'.steps.map Prod.snd := by
              have hsplit := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
              have hnod_ax := σ.axes_nodup
              rw [← hsplit, List.map_append, List.map_singleton, List.nodup_append] at hnod_ax
              have hc₀_ax : c₀.2 ∉ σ'.steps.map Prod.snd := fun h =>
                hnod_ax.2.2 c₀.2 h c₀.2 (List.mem_singleton_self _) rfl
              have hc₀_not : c₀ ∉ σ'.signedSupport := by
                rw [ReflectedSimplex.mem_signedSupport]
                intro h; exact hc₀_ax (List.mem_map_of_mem h)
              have hc₀_mem : c₀ ∈ σ.signedSupport :=
                ReflectedSimplex.mem_signedSupport.mpr (List.getLast_mem _)
              rcases Finset.mem_image.mp (hd.2.2 hc₀_mem) with ⟨j, hj_er, hlj⟩
              have hj_ne : j ≠ r := (Finset.mem_erase.mp hj_er).1
              have hj_lt : j.val < σ.steps.length := by
                have hlt_j : j.val < σ.steps.length + 1 := j.isLt
                have hne_j : j.val ≠ r.val := Fin.val_ne_of_ne hj_ne
                omega
              refine ⟨⟨⟨j.val, by rw [dropLastSimplex_length]; omega⟩, ?_⟩, hc₀_not, hc₀_ax⟩
              rw [dropLastSimplex_vertex σ hpos hzero j.val hj_lt]; exact hlj
            have hc_eq : c' = c₀ := hu'.unique hc' hc₀_prop
            have hback : appendSimplex σ' c' hc'.2.2 = σ := by
              refine ReflectedSimplex.ext rfl ?_
              simp only [appendSimplex, σ', dropLastSimplex, hc_eq]
              exact List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
            have h2 : partner ⟨σ', none⟩ =
                ⟨appendSimplex σ' c' hc'.2.2,
                  some ⟨(appendSimplex σ' c' hc'.2.2).steps.length, Nat.lt_succ_self _⟩⟩ := by
              simp only [partner, hd', ↓reduceDIte]
              rfl
            rw [h2]
            exact door_ext hback (by simp [hback, hrk])
        · have h0 : 0 < r.val := Nat.pos_of_ne_zero hr0
          have hk : r.val < σ.steps.length := by have := r.isLt; omega
          set σ' := swapSimplex σ r.val h0 hk
          have hlen' : σ'.steps.length = σ.steps.length := swapAdj_length σ.steps r.val h0 hk
          have h1 : partner ⟨σ, some r⟩ = ⟨σ', some ⟨r.val, by rw [hlen']; exact r.isLt⟩⟩ := by
            simp only [partner, hd, hr0, hrk, ↓reduceDIte]
            rfl
          rw [h1] at hd' ⊢
          have hrk' : r.val ≠ σ'.steps.length := by rw [hlen']; exact hrk
          have h2 : partner ⟨σ', some ⟨r.val, by rw [hlen']; exact r.isLt⟩⟩ =
              ⟨swapSimplex σ' r.val h0 (by rw [hlen']; exact hk),
                some ⟨r.val, by simp [swapSimplex, swapAdj_length, hlen']; exact Nat.le_of_lt_succ r.isLt⟩⟩ := by
            simp only [partner, hd', hr0, hrk', ↓reduceDIte]
          rw [h2]
          have hback : swapSimplex σ' r.val h0 (by rw [hlen']; exact hk) = σ := by
            refine ReflectedSimplex.ext rfl ?_
            exact swapAdj_swapAdj σ.steps r.val h0 hk
          exact door_ext hback (by simp)
  -- Step 4: Contradiction between `Odd D.card` and `Even D.card`.
  have hD_even : Even D.card := even_card_of_involution D partner hpartner_mem hpartner_ne hpartner_inv
  exact (Nat.not_even_iff_odd.mpr hD_odd) hD_even

end Proof

/-! ### 3. Cubical Grid and Octahedral Corollaries -/

/-- **Tucker's Combinatorial Lemma (Cubical Grid Form)** (Matoušek 2003, Theorem 2.3.1).
For any dimension `n : ℕ`, grid radius `m > 0`, and labeling `ℓ : (Fin n → ℤ) → Bool × Fin n`
that is antipodal on the boundary `max_i |v i| = m` of `{-m, …, m}^n`, there exist two grid
points `u, v ∈ {-m, …, m}^n` in the same orthant (`0 ≤ u i * v i`) at `L^∞` distance at most `1`
(`|u i - v i| ≤ 1`) carrying opposite labels `ℓ u = negLabel (ℓ v)`. -/
theorem tucker_grid {n m : ℕ} (hm : 0 < m)
    (ℓ : (Fin n → ℤ) → Bool × Fin n)
    (hanti : ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ (m : ℤ)) → (∃ i, |v i| = (m : ℤ)) →
      ℓ (-v) = negLabel (ℓ v)) :
    ∃ u v : Fin n → ℤ,
      (∀ i, |u i| ≤ (m : ℤ)) ∧ (∀ i, |v i| ≤ (m : ℤ)) ∧
      (∀ i, |u i - v i| ≤ 1) ∧ (∀ i, 0 ≤ u i * v i) ∧
      ℓ u = negLabel (ℓ v) := by
  have hmeq : ((m - 1 + 1 : ℕ) : ℤ) = (m : ℤ) := by omega
  obtain ⟨σ, r₁, r₂, hlab⟩ := tucker_reflectedSimplex (m := m - 1) ℓ fun v hle hbnd =>
    hanti v (by simpa [hmeq] using hle) (by simpa [hmeq] using hbnd)
  refine ⟨σ.vertex r₁, σ.vertex r₂, ?_, ?_, σ.abs_vertex_sub_le_one r₁ r₂,
    σ.vertex_mul_nonneg r₁ r₂, hlab⟩
  · intro i; simpa [hmeq] using σ.abs_vertex_le r₁ i
  · intro i; simpa [hmeq] using σ.abs_vertex_le r₂ i

/-- **Tucker's Combinatorial Lemma (Integer-Label Form)** (Matoušek 2003, Theorem 2.3.1).
Given `ℓ : (Fin n → ℤ) → ℤ` taking values in `{±1, …, ±n}` on `{-m, …, m}^n` (`m > 0`) and
satisfying `ℓ (-v) = -ℓ v` on the boundary `max_i |v i| = m`, there exist `u, v ∈ {-m, …, m}^n`
with `|u i - v i| ≤ 1` for all `i` such that `ℓ u + ℓ v = 0`. -/
theorem tucker_grid_int {n m : ℕ} (hm : 0 < m)
    (ℓ : (Fin n → ℤ) → ℤ)
    (hrange : ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ (m : ℤ)) → 1 ≤ |ℓ v| ∧ |ℓ v| ≤ n)
    (hanti : ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ (m : ℤ)) → (∃ i, |v i| = (m : ℤ)) →
      ℓ (-v) = -ℓ v) :
    ∃ u v : Fin n → ℤ,
      (∀ i, |u i| ≤ (m : ℤ)) ∧ (∀ i, |v i| ≤ (m : ℤ)) ∧
      (∀ i, |u i - v i| ≤ 1) ∧ (∀ i, 0 ≤ u i * v i) ∧
      ℓ u + ℓ v = 0 := by
  by_cases hn : n = 0
  · subst hn
    have h0 := hrange 0 (fun i => Fin.elim0 i)
    omega
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let enc : (Fin n → ℤ) → Bool × Fin n := fun v =>
      if hv : ∀ i, |v i| ≤ (m : ℤ) then
        (decide (0 < ℓ v), ⟨(ℓ v).natAbs - 1, by
          have hr := hrange v hv
          have hle : (ℓ v).natAbs ≤ n :=
            Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hr.2)
          have hge : 1 ≤ (ℓ v).natAbs :=
            Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hr.1)
          omega⟩)
      else (true, ⟨0, hn_pos⟩)
    have henc_fst : ∀ v, (∀ i, |v i| ≤ (m : ℤ)) → (enc v).1 = decide (0 < ℓ v) := fun v hv => by
      simp [enc, hv]
    have henc_snd : ∀ v, (∀ i, |v i| ≤ (m : ℤ)) → ((enc v).2 : ℕ) = (ℓ v).natAbs - 1 := fun v hv => by
      simp [enc, hv]
    have henc_anti : ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ (m : ℤ)) → (∃ i, |v i| = (m : ℤ)) →
        enc (-v) = negLabel (enc v) := by
      intro v hle hbnd
      have hneg_le : ∀ i, |(-v) i| ≤ (m : ℤ) := fun i => by simpa using hle i
      have hne0 : ℓ v ≠ 0 := by
        have := (hrange v hle).1
        intro h0; rw [h0, abs_zero] at this; omega
      refine Prod.ext ?_ (Fin.ext ?_)
      · rw [henc_fst (-v) hneg_le, negLabel, henc_fst v hle, hanti v hle hbnd]
        by_cases hpos : 0 < ℓ v
        · rw [decide_eq_true hpos, decide_eq_false (by omega : ¬ (0 < -ℓ v))]; rfl
        · rw [decide_eq_false hpos, decide_eq_true (by omega : 0 < -ℓ v)]; rfl
      · rw [henc_snd (-v) hneg_le, negLabel, henc_snd v hle, hanti v hle hbnd, Int.natAbs_neg]
    obtain ⟨u, v, hu, hv, hdiff, horth, hlab⟩ := tucker_grid hm enc henc_anti
    refine ⟨u, v, hu, hv, hdiff, horth, ?_⟩
    have hsgn : decide (0 < ℓ u) = !decide (0 < ℓ v) := by
      have := congrArg Prod.fst hlab
      rwa [henc_fst u hu, negLabel, henc_fst v hv] at this
    have habs : (ℓ u).natAbs - 1 = (ℓ v).natAbs - 1 := by
      have := congrArg (fun p : Bool × Fin n => (p.2 : ℕ)) hlab
      rwa [henc_snd u hu, negLabel, henc_snd v hv] at this
    have hu1 : 1 ≤ (ℓ u).natAbs :=
      Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using (hrange u hu).1)
    have hv1 : 1 ≤ (ℓ v).natAbs :=
      Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using (hrange v hv).1)
    have hnat : (ℓ u).natAbs = (ℓ v).natAbs := by omega
    have habs_eq : |ℓ u| = |ℓ v| := by
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, hnat]
    rcases abs_eq_abs.mp habs_eq with heq | heq
    · rw [heq] at hsgn
      cases h : decide (0 < ℓ v) <;> simp [h] at hsgn
    · omega

/-- **Octahedral Tucker's Lemma** (Matoušek 2003, §2.3).
Let `ℓ : (Fin (n + 1) → ℤ) → Bool × Fin n` be an antipodal labeling of the nonzero sign vectors
`{-1, 0, 1}^{n + 1} \ {0}` (the vertices of the barycentric subdivision of the boundary of the
`(n + 1)`-dimensional cross-polytope). Then there exist two comparable nonzero sign vectors
`u ≼ v` (meaning `u i = 0 ∨ u i = v i` for all `i`) with opposite labels `ℓ u = negLabel (ℓ v)`. -/
theorem tucker_octahedral {n : ℕ}
    (ℓ : (Fin (n + 1) → ℤ) → Bool × Fin n)
    (hanti : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ 1) → v ≠ 0 →
      ℓ (-v) = negLabel (ℓ v)) :
    ∃ u v : Fin (n + 1) → ℤ,
      (∀ i, |u i| ≤ 1) ∧ (∀ i, |v i| ≤ 1) ∧ u ≠ 0 ∧ v ≠ 0 ∧
      (∀ i, u i = 0 ∨ u i = v i) ∧
      ℓ u = negLabel (ℓ v) := by
  let ℓ' : (Fin (n + 1) → ℤ) → Bool × Fin (n + 1) := fun v =>
    if v = 0 then (true, Fin.last n)
    else ((ℓ v).1, (ℓ v).2.castSucc)
  have hanti' : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ (0 + 1 : ℕ)) →
      (∃ i, |v i| = (0 + 1 : ℕ)) → ℓ' (-v) = negLabel (ℓ' v) := by
    intro v hle ⟨i₀, hi₀⟩
    have hv0 : v ≠ 0 := by
      intro h; subst h; simp at hi₀
    have hnv0 : -v ≠ 0 := neg_ne_zero.mpr hv0
    have hle1 : ∀ i, |v i| ≤ 1 := fun i => by simpa using hle i
    simp only [ℓ', hnv0, hv0, ↓reduceIte, hanti v hle1 hv0, negLabel]
  obtain ⟨σ, r₁, r₂, hlab⟩ := tucker_reflectedSimplex (m := 0) ℓ' hanti'
  have hr₁_ne0 : σ.vertex r₁ ≠ 0 := by
    intro h0
    rw [h0] at hlab
    simp only [ℓ', ↓reduceIte, negLabel] at hlab
    by_cases h2 : σ.vertex r₂ = 0
    · rw [h2] at hlab; simp at hlab
    · simp only [h2, ↓reduceIte, Prod.mk.injEq] at hlab
      exact Fin.castSucc_ne_last _ hlab.2.symm
  have hr₂_ne0 : σ.vertex r₂ ≠ 0 := by
    intro h0
    rw [h0] at hlab
    simp only [ℓ', ↓reduceIte, negLabel, hr₁_ne0, Prod.mk.injEq] at hlab
    exact Fin.castSucc_ne_last _ hlab.2
  have hlab_orig : ℓ (σ.vertex r₁) = negLabel (ℓ (σ.vertex r₂)) := by
    simp only [ℓ', hr₁_ne0, hr₂_ne0, ↓reduceIte, negLabel, Prod.mk.injEq] at hlab
    exact Prod.ext hlab.1 (Fin.castSucc_inj.mp hlab.2)
  rcases le_total r₁.val r₂.val with hle | hle
  · refine ⟨σ.vertex r₁, σ.vertex r₂,
      fun i => by simpa using σ.abs_vertex_le r₁ i,
      fun i => by simpa using σ.abs_vertex_le r₂ i,
      hr₁_ne0, hr₂_ne0, σ.vertex_le_zero_or_eq_of_zero hle, hlab_orig⟩
  · refine ⟨σ.vertex r₂, σ.vertex r₁,
      fun i => by simpa using σ.abs_vertex_le r₂ i,
      fun i => by simpa using σ.abs_vertex_le r₁ i,
      hr₂_ne0, hr₁_ne0, σ.vertex_le_zero_or_eq_of_zero hle, ?_⟩
    rw [hlab_orig, negLabel_negLabel]

end TruthMines.Core.Topology.BorsukUlam

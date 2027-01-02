module

public import TruthMines.Combinatorics.SpernerCapacity.Statement
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.SplitIfs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.WithBot
public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Positivity

/-! Original Triples.lean, retained in its own section. -/

@[expose] public noncomputable section

namespace TruthMines.Combinatorics.SpernerCapacity

/-! Work on the alternating path 1,...,2r before adjoining the apex.
Each odd letter sends an arc to its even neighbors. -/

def Arc (x y : ℕ) : Prop := x % 2 = 1 ∧ (x + 1 = y ∨ y + 1 = x)

instance (x y : ℕ) : Decidable (Arc x y) := by unfold Arc; infer_instance

abbrev Row := Fin 4 → Fin 3 → ℕ

def first : Row :=
  ![![5, 1, 3], ![6, 1, 3], ![1, 3, 4], ![3, 2, 1]]

def evenRow : Row :=
  ![![4, 2, 3], ![2, 3, 4], ![3, 4, 2], ![4, 4, 4]]

def oddRow : Row :=
  ![![5, 5, 5], ![4, 3, 5], ![5, 4, 3], ![3, 5, 4]]

def triple (x : ℕ) (u : Fin 4) (j : Fin 3) : ℕ :=
  if x = 1 then first u j
  else if x % 2 = 0 then evenRow u j + (x - 2)
  else oddRow u j + (x - 3)

private theorem row_bounds :
    (∀ i j, 1 ≤ first i j ∧ first i j ≤ 6) ∧
    (∀ i j, 2 ≤ evenRow i j ∧ evenRow i j ≤ 4) ∧
    (∀ i j, 3 ≤ oddRow i j ∧ oddRow i j ≤ 5) := by decide +kernel

theorem triple_bounds {r x : ℕ} (hr : 2 ≤ r) (hx : 1 ≤ x) (hx' : x ≤ 2 * r)
    (u : Fin 4) (j : Fin 3) : 1 ≤ triple x u j ∧ triple x u j ≤ 2 * (r + 1) := by
  have := row_bounds.1 u j
  have := row_bounds.2.1 u j
  have := row_bounds.2.2 u j
  unfold triple
  split_ifs <;> omega

theorem triple_exposed {r x : ℕ} (hr : 2 ≤ r) (he : x = 1 ∨ x = 2 * r)
    (u : Fin 4) : ∃ j, triple x u j = 1 ∨ triple x u j = 2 * (r + 1) := by
  rcases he with rfl | rfl
  · have hh : ∀ i, ∃ j, first i j = 1 := by decide +kernel
    obtain ⟨j, hj⟩ := hh u
    exact ⟨j, Or.inl (by simp [triple, hj])⟩
  · have hh : ∀ i, ∃ j, evenRow i j = 4 := by decide +kernel
    obtain ⟨j, hj⟩ := hh u
    refine ⟨j, Or.inr ?_⟩
    rw [triple, ite_eq_right (by omega), ite_eq_left (by omega), hj]
    omega

private theorem translate {x y s : ℕ} (h : Arc x y) (hs : s % 2 = 0) : Arc (x + s) (y + s) := by
  unfold Arc at *
  omega

private theorem row_order :
    (∀ i j, i < j → ∃ k, Arc (first i k) (first j k)) ∧
    (∀ i j, i < j → ∃ k, Arc (evenRow i k) (evenRow j k)) ∧
    (∀ i j, i < j → ∃ k, Arc (oddRow i k) (oddRow j k)) := by decide +kernel

theorem triple_order {x : ℕ} (hx : 1 ≤ x) {u v : Fin 4} (h : u < v) :
    ∃ j, Arc (triple x u j) (triple x v j) := by
  by_cases he : x = 1
  · simpa [triple, he] using row_order.1 u v h
  by_cases hp : x % 2 = 0
  · obtain ⟨j, hj⟩ := row_order.2.1 u v h
    exact ⟨j, by simp only [triple, he, hp, ↓reduceIte]; exact translate hj (by omega)⟩
  · obtain ⟨j, hj⟩ := row_order.2.2 u v h
    exact ⟨j, by simp only [triple, he, hp, ↓reduceIte]; exact translate hj (by omega)⟩

private theorem row_cross :
    (∀ i j, ∃ k, Arc (first i k) (evenRow j k)) ∧
    (∀ i j, ∃ k, Arc (oddRow i k) (evenRow j k)) ∧
    (∀ i j, ∃ k, Arc (oddRow i k) (evenRow j k + 2)) := by decide +kernel

/-- An old directed witness works for every pair of copy choices. -/
theorem triple_cross {x y : ℕ} (hy : 1 ≤ y) (h : Arc x y) (u v : Fin 4) :
    ∃ j, Arc (triple x u j) (triple y v j) := by
  unfold Arc at h
  have he : y % 2 = 0 := by omega
  by_cases h1 : x = 1
  · have hy' : y = 2 := by omega
    simpa [triple, h1, hy'] using row_cross.1 u v
  have h2 : y ≠ 1 := by omega
  have ho : x % 2 ≠ 0 := by omega
  simp only [triple, h1, h2, he, ho, ↓reduceIte]
  rcases h.2 with heq | heq
  · obtain ⟨j, hj⟩ := row_cross.2.2 u v
    refine ⟨j, ?_⟩
    rw [show y - 2 = 2 + (x - 3) by omega, ← Nat.add_assoc]
    exact translate hj (by omega)
  · obtain ⟨j, hj⟩ := row_cross.2.1 u v
    refine ⟨j, ?_⟩
    rw [show y - 2 = x - 3 by omega]
    exact translate hj (by omega)

end TruthMines.Combinatorics.SpernerCapacity

end

/-! Original Skeleton.lean, retained in its own section. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Combinatorics.SpernerCapacity

/-- A full ordered family on the path from 1 to 2r. Every word
must touch an endpoint so the apex can be placed first. -/
structure Skeleton (r d : ℕ) where
  I : Type
  [finite : Fintype I]
  [linear : LinearOrder I]
  count : Fintype.card I = 2 ^ d
  word : I → Fin d → ℕ
  bounds : ∀ i j, 1 ≤ word i j ∧ word i j ≤ 2 * r
  boundary : ∀ i, ∃ j, word i j = 1 ∨ word i j = 2 * r
  ordered : ∀ i i', i < i' → ∃ j, Arc (word i j) (word i' j)

attribute [instance] Skeleton.finite Skeleton.linear

def initial : Skeleton 2 2 where
  I := Fin 4
  count := by decide
  word := ![![3, 1], ![4, 3], ![1, 2], ![2, 4]]
  bounds := by decide +kernel
  boundary := by decide +kernel
  ordered := by decide +kernel

variable {r d : ℕ}

/-- Choose the four copies independently at every position. Order
words by the original index first, then lexicographically by the choices. -/
def expand (hr : 2 ≤ r) (S : Skeleton r d) : Skeleton (r + 1) (d * 3) where
  I := S.I ×ₗ Lex (Fin d → Fin 4)
  count := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_lex, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, S.count, ← mul_pow, Nat.mul_comm d, pow_mul]
    rfl
  word i j :=
    let t := finProdFinEquiv.symm j
    triple (S.word (ofLex i).1 t.1) ((ofLex i).2 t.1) t.2
  bounds i j := triple_bounds hr (S.bounds _ _).1 (S.bounds _ _).2 _ _
  boundary i := by
    obtain ⟨j, hj⟩ := S.boundary (ofLex i).1
    obtain ⟨k, hk⟩ := triple_exposed hr hj ((ofLex i).2 j)
    exact ⟨finProdFinEquiv (j, k), by simpa using hk⟩
  ordered i i' h := by
    rcases Prod.Lex.lt_iff.mp h with h | ⟨he, h⟩
    · obtain ⟨j, hj⟩ := S.ordered _ _ h
      obtain ⟨k, hk⟩ := triple_cross (S.bounds _ j).1 hj ((ofLex i).2 j) ((ofLex i').2 j)
      exact ⟨finProdFinEquiv (j, k), by simpa using hk⟩
    · obtain ⟨j, _, hj⟩ := h
      obtain ⟨k, hk⟩ := triple_order (S.bounds (ofLex i').1 j).1 hj
      exact ⟨finProdFinEquiv (j, k), by simpa [he] using hk⟩

theorem skeleton (s : ℕ) : Nonempty (Skeleton (s + 2) (2 * 3 ^ s)) := by
  induction s with
  | zero => simpa using (show Nonempty (Skeleton 2 2) from ⟨initial⟩)
  | succ s ih =>
    rw [pow_succ, ← mul_assoc]
    exact ⟨expand (by omega) ih.some⟩

end TruthMines.Combinatorics.SpernerCapacity

end

/-! Original Clique.lean, retained in its own section. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Combinatorics.SpernerCapacity

/-! Supermultiplicativity and bounds for the transitive clique number. -/

variable {V : Type} {D : V → V → Prop} {d e : ℕ}

theorem singleton_code [Nonempty V] (D : V → V → Prop) (d : ℕ) :
    TransitiveCode D d 1 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ => Classical.arbitrary V, by simp, ?_⟩
  intro i j h
  exact (h.ne (Subsingleton.elim _ _)).elim

theorem TransitiveCode.append {m n : ℕ} (a : TransitiveCode D d m) (b : TransitiveCode D e n) :
    TransitiveCode D (d + e) (m * n) := by
  obtain ⟨I, fI, lI, u, hu, ha⟩ := a
  obtain ⟨J, fJ, lJ, v, hv, hb⟩ := b
  refine ⟨I ×ₗ J, inferInstance, inferInstance, fun z =>
    Fin.addCases (u (ofLex z).1) (v (ofLex z).2), ?_, ?_⟩
  · rw [Fintype.card_lex, Fintype.card_prod, hu, hv]
  · intro i j h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨t, ht⟩ := ha _ _ h
      exact ⟨Fin.castAdd e t, by simpa using ht⟩
    · obtain ⟨t, ht⟩ := hb _ _ h
      exact ⟨Fin.natAdd d t, by simpa using ht⟩

variable [Fintype V]

private theorem bounded (hd : ∀ v, ¬ D v v) (d : ℕ) :
    ∀ n, TransitiveCode D d n → n ≤ Fintype.card V ^ d := by
  rintro n ⟨I, fI, lI, w, rfl, hw⟩
  have hn {i j : I} (h : i < j) : w i ≠ w j := by
    obtain ⟨t, ht⟩ := hw _ _ h
    intro he
    rw [he] at ht
    exact hd _ ht
  have hi : Function.Injective w := by
    intro i j he
    exact le_antisymm (le_of_not_gt (fun h => hn h he.symm))
      (le_of_not_gt (fun h => hn h he))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective w hi

theorem TransitiveCode.le {n : ℕ} (hc : TransitiveCode D d n) (hd : ∀ v, ¬ D v v) :
    n ≤ transitiveNumber D d :=
  le_csSup (s := {n | TransitiveCode D d n}) ⟨_, fun n h => bounded hd d n h⟩ hc

variable [Nonempty V]

theorem maximum (hd : ∀ v, ¬ D v v) (d : ℕ) :
    TransitiveCode D d (transitiveNumber D d) :=
  Nat.sSup_mem (s := {n | TransitiveCode D d n}) ⟨1, singleton_code D d⟩
    ⟨_, fun n h => bounded hd d n h⟩

theorem number_pos (hd : ∀ v, ¬ D v v) (d : ℕ) : 0 < transitiveNumber D d :=
  (singleton_code D d).le hd

theorem number_le (hd : ∀ v, ¬ D v v) (d : ℕ) :
    transitiveNumber D d ≤ Fintype.card V ^ d :=
  bounded hd d _ (maximum hd d)

theorem supermultiplicative (hd : ∀ v, ¬ D v v) (d e : ℕ) :
    transitiveNumber D d * transitiveNumber D e ≤ transitiveNumber D (d + e) :=
  ((maximum hd d).append (maximum hd e)).le hd

end TruthMines.Combinatorics.SpernerCapacity

end

/-! Original Cycle.lean, retained in its own section. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Combinatorics.SpernerCapacity

theorem loopless (r : ℕ) : ∀ x, ¬ mycielski r x x := by
  rintro (_ | ⟨u, i⟩) <;> simp [mycielski]

variable {r d : ℕ}

/-- Enumerate the path from one top vertex down to level zero,
across the bottom edge and back up to the other top vertex. -/
private def atPosition (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 2 * r) : Vertex r :=
  some (if x % 2 = 1 then 0 else 1,
    ⟨if x ≤ r then r - x else x - (r + 1), by split <;> omega⟩)

private theorem edge {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ 2 * r) (hy : 1 ≤ y ∧ y ≤ 2 * r)
    (h : Arc x y) : mycielski r (atPosition x hx) (atPosition y hy) := by
  unfold Arc at h
  have he : y % 2 ≠ 1 := by omega
  simp only [atPosition, mycielski, h.1, he, ↓reduceIte]
  refine ⟨by decide, ?_⟩
  split_ifs <;> omega

private theorem top {x : ℕ} (hx : 1 ≤ x ∧ x ≤ 2 * r) (h : x = 1 ∨ x = 2 * r) :
    mycielski r none (atPosition x hx) := by
  simp only [atPosition, mycielski]
  split_ifs <;> omega

theorem Skeleton.clique (S : Skeleton r d) : TransitiveCode (mycielski r) d (2 ^ d + 1) := by
  let f (i : S.I) (j : Fin d) : Vertex r := atPosition (S.word i j) (S.bounds i j)
  let w : WithBot S.I → Fin d → Vertex r :=
    WithBot.recBotCoe (fun _ => none) f
  let : Fintype (WithBot S.I) := inferInstanceAs (Fintype (Option S.I))
  refine ⟨WithBot S.I, inferInstance, inferInstance, w, ?_, ?_⟩
  · change Fintype.card (Option S.I) = _
    rw [Fintype.card_option, S.count]
  · intro i j h
    induction j using WithBot.recBotCoe with
    | bot => exact (not_lt_bot h).elim
    | coe j =>
      induction i using WithBot.recBotCoe with
      | bot =>
        obtain ⟨t, ht⟩ := S.boundary j
        exact ⟨t, top (S.bounds j t) ht⟩
      | coe i =>
        obtain ⟨t, ht⟩ := S.ordered i j (WithBot.coe_lt_coe.mp h)
        exact ⟨t, edge (S.bounds i t) (S.bounds j t) ht⟩

/-- At `r = s + 2` levels the length is `2 · 3^s`. -/
theorem finite_bound_aux (s : ℕ) :
    2 ^ (2 * 3 ^ s) + 1 ≤ transitiveNumber (mycielski (s + 2)) (2 * 3 ^ s) := by
  obtain ⟨S⟩ := skeleton s
  exact S.clique.le (loopless _)

end TruthMines.Combinatorics.SpernerCapacity

end

/-! Original Capacity.lean, retained in its own section. -/

@[expose] public noncomputable section

open Finset Filter Real
open scoped Topology Classical

namespace TruthMines.Combinatorics.SpernerCapacity

variable {V : Type} {D : V → V → Prop}

section
variable [Fintype V] [Nonempty V]

private def cost (D : V → V → Prop) (n : ℕ) := -Real.log (transitiveNumber D n)

private theorem fekete (hd : ∀ x, ¬ D x x) : Subadditive (cost D) := by
  intro m n
  have hm : 0 < (transitiveNumber D m : ℝ) := Nat.cast_pos.mpr (number_pos hd m)
  have hn : 0 < (transitiveNumber D n : ℝ) := Nat.cast_pos.mpr (number_pos hd n)
  unfold cost
  rw [← neg_add, neg_le_neg_iff, ← Real.log_mul hm.ne' hn.ne']
  exact Real.log_le_log (mul_pos hm hn) (by exact_mod_cast supermultiplicative hd m n)

private theorem bounded_below (hd : ∀ x, ¬ D x x) :
    BddBelow (Set.range fun n => cost D n / n) := by
  refine ⟨-Real.log (Fintype.card V), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.log_natCast_nonneg (Fintype.card V)
  · have hh : Real.log ↑(transitiveNumber D n) ≤ Real.log ((Fintype.card V : ℝ) ^ n) :=
      Real.log_le_log (Nat.cast_pos.mpr (number_pos hd n)) (by exact_mod_cast number_le hd n)
    rw [Real.log_pow] at hh
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), cost, neg_mul, neg_le_neg_iff, mul_comm]
    exact hh

private theorem rate_eq (hd : ∀ x, ¬ D x x) (n : ℕ) :
    rate D n = Real.exp (-(cost D n / n)) := by
  rw [rate, Real.rpow_def_of_pos (Nat.cast_pos.mpr (number_pos hd n)), cost,
    neg_div, neg_neg, div_eq_mul_inv]

private theorem converges (hd : ∀ x, ¬ D x x) :
    Tendsto (rate D) atTop (𝓝 (Real.exp (-(fekete hd).lim))) := by
  exact ((fekete hd).tendsto_lim (bounded_below hd)).neg.rexp.congr
    (fun n => (rate_eq hd n).symm)

theorem tendsto_capacity_aux (hd : ∀ x, ¬ D x x) :
    Tendsto (rate D) atTop (𝓝 (spernerCapacity D)) := by
  rw [spernerCapacity, (converges hd).limUnder_eq]
  exact converges hd

theorem rate_le_aux (hd : ∀ x, ¬ D x x) {d : ℕ} (h : 0 < d) :
    rate D d ≤ spernerCapacity D := by
  rw [spernerCapacity, (converges hd).limUnder_eq, rate_eq hd, Real.exp_le_exp, neg_le_neg_iff]
  exact (fekete hd).lim_le_div (bounded_below hd) h.ne'

end

theorem alternating_aux (r : ℕ) (hr : 2 ≤ r) : 2 < spernerCapacity (mycielski r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let d := 2 * 3 ^ s
  have hd : 0 < d := by unfold d; positivity
  have hl : (2 : ℝ) ^ d < transitiveNumber (mycielski (s + 2)) d := by
    exact_mod_cast (show 2 ^ d < transitiveNumber (mycielski (s + 2)) d from finite_bound_aux s)
  apply lt_of_lt_of_le _ (rate_le_aux (loopless _) hd)
  have h := Real.rpow_lt_rpow (by positivity) hl (show 0 < (d : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at h

end TruthMines.Combinatorics.SpernerCapacity

end

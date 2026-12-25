module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Deletion for the signed independence polynomial
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

/-- Closed neighborhoods in the graph recording which penalties may change together. -/
structure Zone (V : Type*) where
  near : V → Finset V
  self : ∀ x, x ∈ near x
  symm : ∀ {x y}, y ∈ near x → x ∈ near y

namespace Zone

variable (Z : Zone V) (p : V → ℚ) (W : Finset V)

def family : Finset (Finset V) :=
  W.powerset.filter fun S => ∀ x ∈ S, ∀ y ∈ S, y ∈ Z.near x → x = y

/-- Shearer's polynomial evaluated at the current penalties. -/
def poly : ℚ := ∑ S ∈ Z.family W, ∏ x ∈ S, -p x

def Safe : Prop := ∀ U, 0 < Z.poly p U

theorem mem_family {S : Finset V} :
    S ∈ Z.family W ↔ S ⊆ W ∧ ∀ x ∈ S, ∀ y ∈ S, y ∈ Z.near x → x = y := by
  simp only [family, mem_filter, mem_powerset]

theorem same {p' : V → ℚ} (eq : ∀ x ∈ W, p' x = p x) : Z.poly p' W = Z.poly p W := by
  apply sum_congr rfl
  intro S hs
  exact prod_congr rfl (fun x hx => congrArg Neg.neg (eq x (((Z.mem_family W).mp hs).1 hx)))

@[simp] theorem empty : Z.poly p ∅ = 1 := by
  have eq : Z.family ∅ = {∅} := by
    ext S
    simp only [mem_family, mem_singleton, subset_empty]
    exact ⟨And.left, by rintro rfl; simp⟩
  simp [poly, eq]

theorem deletion {x : V} (hx : x ∉ W) :
    Z.poly p (insert x W) = Z.poly p W - p x * Z.poly p (W \ Z.near x) := by
  let f (S : Finset V) := ∏ y ∈ S, -p y
  let T := Z.family (insert x W)
  have no : T.filter (fun S => x ∉ S) = Z.family W := by
    ext S
    simp only [T, mem_filter, mem_family]
    constructor
    · rintro ⟨⟨sub, h⟩, hn⟩
      exact ⟨fun y hy => (mem_insert.mp (sub hy)).resolve_left (fun e => hn (e ▸ hy)), h⟩
    · rintro ⟨sub, h⟩
      exact ⟨⟨sub.trans (subset_insert _ _), h⟩, fun h => hx (sub h)⟩
  have yes : ∑ S ∈ T with x ∈ S, f S = -p x * Z.poly p (W \ Z.near x) := by
    unfold poly
    rw [mul_sum]
    refine sum_bij' (fun S _ => S.erase x) (fun S _ => insert x S) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨hs, h⟩ := mem_filter.mp hs
      obtain ⟨sub, ind⟩ := (Z.mem_family _).mp hs
      refine (Z.mem_family _).mpr ⟨?_, fun y hy z hz => ind y (mem_of_mem_erase hy) z
        (mem_of_mem_erase hz)⟩
      intro y hy
      obtain ⟨ne, hy⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨(mem_insert.mp (sub hy)).resolve_left ne,
        fun e => ne (ind x h y hy e).symm⟩
    · intro S hs
      obtain ⟨sub, ind⟩ := (Z.mem_family _).mp hs
      refine mem_filter.mpr ⟨(Z.mem_family _).mpr
        ⟨insert_subset_insert x (sub.trans sdiff_subset), ?_⟩, mem_insert_self _ _⟩
      intro u hu v hv edge
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · rfl
      · exact False.elim ((mem_sdiff.mp (sub hv')).2 edge)
      · exact False.elim ((mem_sdiff.mp (sub hu')).2 (Z.symm edge))
      · exact ind _ hu' _ hv' edge
    · exact fun S hs => insert_erase (mem_filter.mp hs).2
    · exact fun S hs => erase_insert (fun h => hx
        (mem_sdiff.mp (((Z.mem_family _).mp hs).1 h)).1)
    · exact fun S hs => (mul_prod_erase _ (fun y => -p y) (mem_filter.mp hs).2).symm
  have both := sum_filter_add_sum_filter_not T (fun S => x ∈ S) f
  rw [yes, no] at both
  change (∑ S ∈ T, f S) = ∑ S ∈ Z.family W, f S - p x * Z.poly p (W \ Z.near x)
  rw [← both]
  ring

theorem Safe.lt_one {Z : Zone V} {p : V → ℚ} (good : Z.Safe p) (x : V) : p x < 1 := by
  have h := good (insert x ∅)
  rw [Z.deletion _ _ (notMem_empty _), empty, empty_sdiff, empty, mul_one] at h
  linarith

end Zone

end TruthMines.Results.LocalDegeneracy

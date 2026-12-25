module

public import TruthMines.Results.PermutationArrays.Quadratic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Separating differences by independent scalings

For each candidate row z and column i, there is a list of differences
to avoid. Choose one nonzero scalar per column, common to all rows.
For any particular comparison of nonzero differences at different columns,
at most a 1/(q-1) fraction of scalar vectors cause a collision.
-/

@[expose] public section

open Finset Function
open scoped Classical

namespace TruthMines.Results.PermutationArrays

variable {E I U Z Y : Type*} [Field E]

/-- Scaled differences in different columns can agree only at zero. -/
def DisjointDifferences (w : I → Eˣ) (d : I → U → E) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ u v, (w i).val * d i u = (w j).val * d j v → d i u = 0

variable [Fintype E] [Fintype I] [Fintype U]

/-- On the collision set, the scalar at i is recoverable from that at j.
Thus overwriting it with any unit gives an injective encoding. -/
private theorem collision_bound (i j : I) (a b : E) :
    Fintype.card Eˣ * #{w : I → Eˣ | i ≠ j ∧ a ≠ 0 ∧ (w i).val * a = (w j).val * b}
      ≤ Fintype.card (I → Eˣ) := by
  let C : Finset (I → Eˣ) := {w : I → Eˣ | i ≠ j ∧ a ≠ 0 ∧ (w i).val * a = (w j).val * b}
  let encode (z : Eˣ × C) := update z.2.val i z.1
  have inj : Injective encode := by
    rintro ⟨x, ⟨w, hw⟩⟩ ⟨x', ⟨w', hw'⟩⟩ eq
    obtain ⟨hne, ha, e⟩ := (mem_filter.mp hw).2
    have e' := (mem_filter.mp hw').2.2.2
    change update w i x = update w' i x' at eq
    have other (k : I) (hk : k ≠ i) : w k = w' k := by
      simpa only [update_of_ne hk] using congrFun eq k
    refine Prod.ext (by simpa only [update_self] using congrFun eq i) (Subtype.ext ?_)
    funext k
    by_cases h : k = i
    · subst k
      rw [other j hne.symm] at e
      exact Units.ext (mul_right_cancel₀ ha (e.trans e'.symm))
    exact other k h
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective encode inj

private theorem many_scalings (d : I → U → E)
    (room : 2 * (Fintype.card I * Fintype.card U) ^ 2 ≤ Fintype.card Eˣ) :
    Fintype.card (I → Eˣ) ≤ 2 * #{w : I → Eˣ | DisjointDifferences w d} := by
  let T := (I × U) × (I × U)
  let bad (t : T) : Finset (I → Eˣ) := {w : I → Eˣ | t.1.1 ≠ t.2.1 ∧ d t.1.1 t.1.2 ≠ 0 ∧
    (w t.1.1).val * d t.1.1 t.1.2 = (w t.2.1).val * d t.2.1 t.2.2}
  have sub : {w ∈ (univ : Finset (I → Eˣ)) | ¬ DisjointDifferences w d} ⊆ univ.biUnion bad := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold DisjointDifferences at h
    push Not at h
    obtain ⟨i, j, ne, u, v, eq, nz⟩ := h
    exact mem_biUnion.mpr ⟨((i,u),(j,v)), mem_univ _, mem_filter.mpr ⟨mem_univ _,ne,nz,eq⟩⟩
  have est : 2 * (∑ t, #(bad t)) ≤ Fintype.card (I → Eˣ) := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Eˣ))
    have cap : 2 * Fintype.card T ≤ Fintype.card Eˣ := by
      simpa only [T, Fintype.card_prod, sq] using room
    have each (t : T) : Fintype.card Eˣ * #(bad t) ≤ Fintype.card (I → Eˣ) :=
      collision_bound _ _ _ _
    have total := sum_le_sum (s := univ) (fun t _ => each t)
    rw [← mul_sum, sum_const, smul_eq_mul, card_univ] at total
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 total).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ cap)
  have := (card_le_card sub).trans card_biUnion_le
  have count := card_filter_add_card_filter_not (s := univ) (fun w => DisjointDifferences w d)
  rw [card_univ] at count
  omega

variable [Fintype Z] [Fintype Y] [Nonempty Y]

/-- Choose common scalars, then a common value of a second parameter.
The cardinality loss is at most twice the size of its range. -/
theorem exists_separated_fiber (d : Z → I → U → E) (f : (I → Eˣ) → Z → Y)
    (room : 2 * (Fintype.card I * Fintype.card U) ^ 2 ≤ Fintype.card Eˣ) :
    ∃ (w : I → Eˣ) (y : Y) (S : Finset Z),
      Fintype.card Z ≤ 2 * Fintype.card Y * S.card ∧
      ∀ z ∈ S, DisjointDifferences w (d z) ∧ f w z = y := by
  let good (w : I → Eˣ) : Finset Z := {z | DisjointDifferences w (d z)}
  obtain ⟨w, _, maxw⟩ := univ.exists_max_image (fun w => #(good w)) univ_nonempty
  have half : Fintype.card Z ≤ 2 * #(good w) := by
    have total := sum_le_sum (s := univ) (fun z _ => many_scalings (d z) room)
    rw [sum_const, smul_eq_mul, card_univ, ← mul_sum] at total
    have swap : (∑ z, #{u | DisjointDifferences u (d z)}) = ∑ u, #(good u) := by
      simp only [good, card_filter]
      rw [sum_comm]
    rw [swap] at total
    have upper := sum_le_sum maxw
    rw [sum_const, smul_eq_mul, card_univ] at upper
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → Eˣ))
    rw [mul_comm _ (Fintype.card Z), mul_left_comm]
    exact total.trans (Nat.mul_le_mul_left 2 upper)
  obtain ⟨y, _, maxy⟩ := univ.exists_max_image (fun y => #{z ∈ good w | f w z = y}) univ_nonempty
  have avg := sum_le_sum maxy
  rw [sum_card_fiberwise_eq_card_filter (good w) univ (f w), sum_const, smul_eq_mul, card_univ] at avg
  simp only [mem_univ, filter_true] at avg
  refine ⟨w, y, (good w).filter (fun z => f w z = y), ?_, fun z hz => ?_⟩
  · rw [mul_assoc]
    exact half.trans (Nat.mul_le_mul_left 2 avg)
  · exact ⟨(mem_filter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩

end TruthMines.Results.PermutationArrays

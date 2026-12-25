module

public import TruthMines.Results.PermutationArrays.Extension
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Affine contraction with prescribed replacement values

Start from the affine permutation taking 0 to u and v to 0. Deleting 0
leaves a hole at v, where we put u. A sufficient condition for distance
length minus one is that no original line passes through *any* replacement
point. This condition also allows extra permutations supported on points
avoided by all the original lines.
-/

@[expose] public section

open Function Fintype

namespace TruthMines.Results.PermutationArrays.Contraction

variable {K I J : Type*} [Field K]

/-- The original line, parametrized by its two intercepts. -/
def line (u : K) (v x : Kˣ) : K := u * (1 - x.val / v.val)

theorem line_eq_zero {u : K} (hu : u ≠ 0) (v x : Kˣ) :
    line u v x = 0 ↔ x = v := by
  rw [line, mul_eq_zero, or_iff_right hu, sub_eq_zero, eq_comm, div_eq_iff v.ne_zero, one_mul]
  exact ⟨Units.ext, fun h => congrArg Units.val h⟩

private theorem line_injective {u : K} (hu : u ≠ 0) (v : Kˣ) :
    Injective (line u v) := by
  intro x y he
  exact Units.ext ((div_left_inj' v.ne_zero).mp (sub_right_injective
    (mul_left_cancel₀ hu he)))

private theorem two_points {u t : K} (hu : u ≠ 0) {v w x y : Kˣ} (hne : x ≠ y)
    (hx : line u v x = line t w x) (hy : line u v y = line t w y) : u = t ∧ v = w := by
  have eq : (u - t) * (y.val - x.val) = 0 := by
    calc
      _ = (line u v x - line t w x) * y.val - (line u v y - line t w y) * x.val := by
        unfold line
        simp only [div_eq_mul_inv]
        ring
      _ = 0 := by rw [hx, hy, sub_self, sub_self, zero_mul, zero_mul, sub_self]
  have hut := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right
    (sub_ne_zero.mpr (fun e => hne (Units.ext e.symm))))
  subst t
  have hdiv : x.val / v.val = x.val / w.val :=
    sub_right_injective (mul_left_cancel₀ hu hx)
  rw [div_eq_div_iff v.ne_zero w.ne_zero] at hdiv
  exact ⟨rfl, Units.ext (mul_left_cancel₀ x.ne_zero hdiv.symm)⟩

open scoped Classical in
/-- Contract the zero position and zero symbol. -/
noncomputable def row {u : K} (hu : u ≠ 0) (v x : Kˣ) : Kˣ :=
  if h : x = v then Units.mk0 u hu
  else Units.mk0 (line u v x) (mt (line_eq_zero hu v x).mp h)

private theorem repaired {u : K} (hu : u ≠ 0) (v : Kˣ) : (row hu v v).val = u := by
  simp [row]

private theorem ordinary {u : K} (hu : u ≠ 0) {v x : Kˣ} (h : x ≠ v) :
    (row hu v x).val = line u v x := by simp [row, h]

theorem row_val {u : K} (hu : u ≠ 0) (v x : Kˣ) [DecidableEq K] :
    (row hu v x).val = u * (if x.val / v.val = 1 then 1 else 1 - x.val / v.val) := by
  simp only [div_eq_iff v.ne_zero, one_mul]
  split
  · have eq : x = v := Units.ext (by assumption)
    rw [eq, repaired, mul_one]
  · exact ordinary _ (fun h => ‹x.val ≠ v.val› (congrArg Units.val h))

private theorem row_injective {u : K} (hu : u ≠ 0) (v : Kˣ) : Injective (row hu v) := by
  have miss (x : Kˣ) : u ≠ line u v x := by
    intro he
    have eq : 1 = 1 - x.val / v.val := mul_left_cancel₀ hu ((mul_one _).trans he)
    exact div_ne_zero x.ne_zero v.ne_zero (by simpa using eq.symm)
  intro x y h
  have eq := congrArg Units.val h
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact hx.trans hy.symm
  · rw [hx, repaired, ordinary hu hy] at eq
    exact (miss y eq).elim
  · rw [hy, repaired, ordinary hu hx] at eq
    exact (miss x eq.symm).elim
  · rw [ordinary hu hx, ordinary hu hy] at eq
    exact line_injective hu v eq

/-- A family of lines whose replacement points avoid the whole family. -/
structure Scheme (K I : Type*) [Field K] where
  pos : I → Kˣ
  value : I → K
  nz : ∀ i, value i ≠ 0
  distinct : ∀ ⦃i j⦄, pos i = pos j → value i = value j → i = j
  avoids : ∀ i j, value i ≠ line (value j) (pos j) (pos i)

namespace Scheme

variable (S : Scheme K I)

private theorem apart {i j : I} (hne : i ≠ j) :
    AtMostOne (row (S.nz i) (S.pos i)) (row (S.nz j) (S.pos j)) := by
  have old {x : Kˣ} (h : row (S.nz i) (S.pos i) x = row (S.nz j) (S.pos j) x) :
      line (S.value i) (S.pos i) x = line (S.value j) (S.pos j) x := by
    have eq := congrArg Units.val h
    by_cases hv : x = S.pos i <;> by_cases hw : x = S.pos j
    · have hp := hv.symm.trans hw
      rw [hv, repaired, hp, repaired] at eq
      exact (hne (S.distinct hp eq)).elim
    · rw [ordinary _ hw, hv, repaired] at eq
      exact (S.avoids i j eq).elim
    · rw [ordinary _ hv, hw, repaired] at eq
      exact (S.avoids j i eq.symm).elim
    · rwa [ordinary _ hv, ordinary _ hw] at eq
  intro x y hx hy
  by_contra hxy
  obtain ⟨he, hp⟩ := two_points (S.nz i) hxy (old hx) (old hy)
  exact hne (S.distinct hp he)

/-- Adjoin a family of pointwise disjoint permutations. -/
theorem augment [Fintype K] [Fintype I] [Fintype J] (hk : 3 ≤ card K)
    (extra : J → Kˣ → K) (nz : ∀ j x, extra j x ≠ 0)
    (inj : ∀ j, Injective (extra j)) (disjoint : ∀ x, Injective (fun j => extra j x))
    (mixed : ∀ i j, AtMostOne (fun x => (row (S.nz i) (S.pos i) x).val) (extra j)) :
    HasArray (card K - 1) (card I + card J) := by
  classical
  let f (j : J) (x : Kˣ) := Units.mk0 (extra j x) (nz j x)
  have sep (i : I) (j : J) : AtMostOne (row (S.nz i) (S.pos i)) (f j) :=
    fun _ _ hx hy => mixed i j (congrArg Units.val hx) (congrArg Units.val hy)
  refine hasArray_of_rows (I := I ⊕ J) (card_units K) card_sum (by omega)
    (Sum.elim (fun i => row (S.nz i) (S.pos i)) f) ?_ ?_
  · rintro (i | j)
    · exact row_injective (S.nz i) (S.pos i)
    · exact fun _ _ eq => inj j (congrArg Units.val eq)
  · rintro (i | j) (k | l) ne
    · exact S.apart (fun e => ne (congrArg Sum.inl e))
    · exact sep i l
    · exact (sep k j).symm
    · intro x _ hx _
      exact (ne (congrArg Sum.inr (disjoint x (congrArg Units.val hx)))).elim

/-- A function missing the original line can agree only at the repair. -/
theorem mixed_miss (i : I) (f : Kˣ → K)
    (miss : ∀ x, f x ≠ line (S.value i) (S.pos i) x) :
    AtMostOne (fun x => (row (S.nz i) (S.pos i) x).val) f := by
  have only {x : Kˣ} (he : (row (S.nz i) (S.pos i) x).val = f x) :
      x = S.pos i := by
    by_contra ne
    exact miss x (he.symm.trans (ordinary _ ne))
  exact fun _ _ hx hy => (only hx).trans (only hy).symm

/-- If an extra row avoids the replacement point and all its intersections
with the original line lie on a line through the origin, it is admissible. -/
theorem mixed_linear (i : I) (m : K) (f : Kˣ → K) (h : S.value i ≠ f (S.pos i))
    (onLine : ∀ x, line (S.value i) (S.pos i) x = f x → f x = m * x.val) :
    AtMostOne (fun x => (row (S.nz i) (S.pos i) x).val) f := by
  have old {x : Kˣ} (he : (row (S.nz i) (S.pos i) x).val = f x) :
      line (S.value i) (S.pos i) x = m * x.val := by
    by_cases eq : x = S.pos i
    · rw [eq, repaired] at he
      exact (h he).elim
    · rw [ordinary _ eq] at he
      exact he.trans (onLine x he)
  intro x y hx hy
  have eq : S.value i * (x.val - y.val) = 0 := by
    calc
      _ = line (S.value i) (S.pos i) y * x.val - line (S.value i) (S.pos i) x * y.val := by
        unfold line
        simp only [div_eq_mul_inv]
        ring
      _ = 0 := by rw [old hx, old hy]; ring
  exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (S.nz i)))

/-- Add pointwise disjoint permutations missing every original line.
They may agree with a contracted row at its replacement point. -/
theorem complete [Fintype K] [Fintype I] [Fintype J] (hk : 3 ≤ card K)
    (extra : J → Kˣ → K) (nz : ∀ j x, extra j x ≠ 0)
    (inj : ∀ j, Injective (extra j)) (disjoint : ∀ x, Injective (fun j => extra j x))
    (miss : ∀ i j x, extra j x ≠ line (S.value i) (S.pos i) x) :
    HasArray (card K - 1) (card I + card J) := by
  exact S.augment hk extra nz inj disjoint (fun i j => S.mixed_miss i _ (miss i j))

include S in
theorem bound [Fintype K] [Fintype I] (hk : 3 ≤ card K) :
    HasArray (card K - 1) (card I) := by
  simpa using S.complete hk (fun e : Empty => e.elim) (fun e => e.elim)
    (fun e => e.elim) (fun _ e => e.elim) (fun _ e => e.elim)

end Scheme

end TruthMines.Results.PermutationArrays.Contraction

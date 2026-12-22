module

public import TruthMines.MetricVoting.GroupScores.BoxInterpolation
public import TruthMines.MetricVoting.GroupScores.LayoutDraw
import Mathlib.Tactic.Linarith

/-!
# The finite test for a box of group sizes

Each terminal box supplies affine weights and either a constant or a
one-coordinate affine bound on the extra charge. The box may be much
larger than a cell of the finest mesh. Only its corners are used for the
partition test, even when some of them have unsorted sizes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {ι : Type} {I : Finset ι} {f : Tables} {s : ι → ℝ} {M : Mesh}

/-- An affine function of the sizes in `I`. -/
structure Form (ι : Type) where
  base : ℝ
  slope : ι → ℝ

def Form.val (g : Form ι) (I : Finset ι) (s : ι → ℝ) :=
  g.base + ∑ j ∈ I, g.slope j * s j

theorem Form.mean (g : Form ι) (E : Mean) (v : Shift → ι → ℝ)
    (h : ∀ i ∈ I, E.avg (fun t => v t i) = s i) :
    E.avg (fun t => g.val I (v t)) = g.val I s := by
  simp only [val, E.add, E.const, E.sum, E.mulLeft]
  exact congrArg (g.base + ·) (sum_congr rfl fun i hi => congrArg (g.slope i * ·) (h i hi))

inductive Extra (ι : Type) where
  | flat (c : ℝ)
  | chord (i : ι) (c d : ℝ)

def Extra.val (s : ι → ℝ) : Extra ι → ℝ
  | .flat c => c
  | .chord i c d => c + d * s i

structure SizeBox (ι : Type) where
  b : Majorants
  lo : ι → ℝ
  w : ι → Form ι
  L : ι → ℝ
  fee : Extra ι

namespace SizeBox

variable (B : SizeBox ι)

def hi (i : ι) := B.lo i + B.b.m.step

def Contains (I : Finset ι) (s : ι → ℝ) : Prop :=
  ∀ i ∈ I, B.lo i ≤ s i ∧ s i ≤ B.hi i

def Corner (I : Finset ι) (s : ι → ℝ) : Prop :=
  ∀ i ∈ I, s i = B.lo i ∨ s i = B.hi i

/-- Only one-dimensional values at fine knots are used in a chord check. -/
def FeeTest (I : Finset ι) (f : Tables) (M : Mesh) : Prop :=
  match B.fee with
  | .flat c => (I.card < 3 ∧ f.h 0 ≤ c) ∨ f.h (1-mass B.lo I) ≤ c
  | .chord i c d => i ∈ I ∧
      ∀ x, M.knot x → B.lo i ≤ x → x ≤ B.hi i → f.h x ≤ c + d*x

def extra (I : Finset ι) (lead : ι → Prop) (s : ι → ℝ) : ℝ :=
  if ∃ i ∈ I, lead i then 0 else B.fee.val s

/-- The order and possible leader stay fixed throughout a draw. A marked
leader is allowed to have zero top length at a corner. -/
def CornerTests (I : Finset ι) (f : Tables) : Prop :=
  ∀ (key : ι → ℕ) (a : ι → Slot) (lead : ι → Prop), Set.InjOn key I →
    Layout I key a → B.Corner I (fun i => (a i).size) →
    (∀ i ∈ I, B.b.m.knot (a i).q ∧ B.b.m.knot (a i).z) →
    (∀ i ∈ I, ∀ j ∈ I, lead i → lead j → i = j) → (∀ i ∈ I, ¬lead i → (a i).z = 1) →
    let S := fun i => (a i).size;
    -f.J 1 + (∑ i ∈ I, B.b.corrected f (lead i) ((B.w i).val I S) (B.L i) (a i)) +
      B.extra I lead S < 0

structure Tests (I : Finset ι) (f : Tables) (M : Mesh) (X : ℝ → ℝ) : Prop where
  cover : B.b.Tests f X
  grid : ∀ i ∈ I, B.b.m.knot (B.lo i) ∧ M.knot (B.lo i) ∧ M.knot (B.hi i)
  weights : ∀ i ∈ I, ∀ S, B.Corner I S → 0 ≤ (B.w i).val I S ∧ (B.w i).val I S ≤ B.b.K
  range : ∀ i ∈ I, ∀ S T, B.Corner I S → B.Corner I T →
    (B.w i).val I S - (B.w i).val I T ≤ B.L i
  fee : B.FeeTest I f M
  corners : B.CornerTests I f

variable {B} {X : ℝ → ℝ}

theorem Tests.corner (h : B.Tests I f M X) (hs : B.Contains I s) {S : ι → ℝ}
    (hv : ∀ i ∈ I, B.b.m.near (s i) (S i)) : B.Corner I S := by
  intro i hi
  have ha := (h.grid i hi).1
  have hb : B.b.m.knot (B.hi i) := ha.next
  have hz := hv i hi
  rcases (hz.lower ha (hs i hi).1).eq_or_lt with he|hlt
  · exact .inl he.symm
  · exact .inr (le_antisymm (hz.upper hb (hs i hi).2) (ha.gap hz.1 hlt))

theorem Tests.weight (h : B.Tests I f M X) (hs : B.Contains I s) (i : ι) (hi : i ∈ I) :
    0 ≤ (B.w i).val I s ∧ (B.w i).val I s ≤ B.b.K := by
  obtain ⟨E,he⟩ := B.b.m.shifts (I.image s)
  let v (t : Shift) (j : ι) := B.b.m.rnd (s j) t
  have hc (t) : B.Corner I (v t) := h.corner hs fun j _ => by
    simpa only [B.b.m.rnd_zero, sub_zero, v] using B.b.m.near_diff (s j) 0 t
  rw [← (B.w i).mean E v (fun j hj => he _ (mem_image_of_mem s hj))]
  exact ⟨E.lower fun t => (h.weights i hi _ (hc t)).1, E.upper fun t => (h.weights i hi _ (hc t)).2⟩

/-- Dominating the extra charge including the case where a small group leads. -/
theorem Tests.extra (h : B.Tests I f M X) (hs : B.Contains I s) (hh : M.LinearOn f.h)
    (hm : Monotone f.h) (h0 : f.h 0 = 0) (ht : I.card < 3 → mass s I = 1)
    (lead : ι → Prop) (u : ℝ) (hu : 0 ≤ u) (hr : u ≤ 1 - mass s I)
    (hi : ∀ i ∈ I, u ≤ s i) (hl : ∀ i ∈ I, lead i → u = 0)
    (E : Mean) (v : Shift → ι → ℝ) (hv : ∀ i ∈ I, E.avg (fun t => v t i) = s i) :
    f.h u ≤ E.avg (fun t => B.extra I lead (v t)) := by
  have he := h.fee
  unfold SizeBox.extra
  by_cases hlead : ∃ i ∈ I, lead i
  · obtain ⟨i,him,hi'⟩ := hlead
    simp only [ite_eq_left (show ∃ j ∈ I, lead j from ⟨i,him,hi'⟩), E.const, hl i him hi', h0,
      le_refl]
  simp only [ite_eq_right hlead]
  unfold FeeTest at he
  cases hfee : B.fee with
  | flat c =>
    rw [hfee] at he
    simp only [Extra.val, E.const]
    rcases he with ⟨hc,he⟩ | he
    · rw [show u = 0 by linarith only [ht hc,hr,hu]]
      exact he
    · have hle : mass B.lo I ≤ mass s I := sum_le_sum fun i him => (hs i him).1
      exact (hm (show u ≤ 1 - mass B.lo I by linarith)).trans he
  | chord i c d =>
    rw [hfee] at he
    obtain ⟨him,htest⟩ := he
    simp only [Extra.val, E.add, E.const, E.mulLeft, hv i him]
    obtain ⟨A,_,hd⟩ := M.draw (s i)
    have hc := A.mono fun t => htest _ (hd.atShift t).1
      ((hd.atShift t).lower (h.grid i him).2.1 (hs i him).1)
      ((hd.atShift t).upper (h.grid i him).2.2 (hs i him).2)
    rw [hd.linear hh, A.add, A.const, A.mulLeft, hd.mean] at hc
    exact (hm (hi i him)).trans hc

end SizeBox
end TruthMines.MetricVoting.GroupScores

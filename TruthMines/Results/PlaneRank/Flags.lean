module

public import TruthMines.Results.PlaneRank.Plane
public import TruthMines.Results.PlaneRank.Blocks

/-!
# The flag block

The starting point is the Bruen–Ott bound and its refinement by de Caen
and Godsil. Here we retain all cross terms with the additional rows, so
the first pivot will contribute the entire classical term.
-/

@[expose] public section

open Matrix Finset Configuration Configuration.ProjectivePlane
open scoped Classical

noncomputable section

namespace TruthMines.Results.PlaneRank

abbrev Flag (P L : Type*) [Membership P L] := {a : P × L // a.1 ∈ a.2}

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]

theorem sum_flags {R : Type*} [AddCommMonoid R] (f : P × L → R) :
    ∑ a : Flag P L, f a.val = ∑ x, ∑ l, if x ∈ l then f (x,l) else 0 := by
  rw [← sum_subtype (univ.filter fun a : P × L => a.1 ∈ a.2) (by simp)]
  rw [sum_filter, Fintype.sum_prod_type]

variable [ProjectivePlane P L]

theorem card_flags :
    Fintype.card (Flag P L) = Fintype.card P * (order P L + 1) := by
  have hs (x : P) : (univ.filter fun l : L => x ∈ l).card = order P L + 1 := by
    rw [← lineCount_eq L x, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa [hs] using sum_flags (P := P) (L := L) (fun _ => (1 : ℕ))

variable (K : Type*) [Field K]

omit [Fintype P] [Fintype L] in
private theorem flag_entry (a b : Flag P L) :
    wires (outside K P L) Subtype.val Subtype.val a b +
      (1 : Matrix (Flag P L) (Flag P L) K) a b =
    ((if a.val.1 = b.val.1 then 1 else 0) + outside K P L a.val.1 b.val.2) +
      ((if a.val.2 = b.val.2 then 1 else 0) + outside K P L b.val.1 a.val.2 - 1) := by
  obtain ⟨⟨x,l⟩, hx⟩ := a
  obtain ⟨⟨y,m⟩, hy⟩ := b
  simp only [wires, of_apply, Matrix.one_apply, Subtype.ext_iff, Prod.mk.injEq]
  by_cases hp : x = y
  · subst y
    simp [outside, hx, hy]
  by_cases hl : l = m
  · subst m
    simp [outside, hp, hx, hy]
  by_cases h : x ∈ m
  · have hn : y ∉ l := fun h' => hl ((Configuration.Nondegenerate.eq_or_eq hx h' h hy).resolve_left hp)
    simp [outside, h, hn, hp, hl]
  · by_cases h' : y ∈ l <;> simp [outside, h, h', hp, hl]

/-- The error from the first negative identity is spanned by the point
and line stars, with one relation between the two constant sums. -/
theorem flag_rank :
    let a : Flag P L → P × L := Subtype.val
    (wires (outside K P L) a a + 1).rank + 1 ≤ Fintype.card P + Fintype.card L := by
  let X : Matrix (Flag P L) (P ⊕ L) K :=
    .of fun a i => (if Sum.inl a.val.1 = i then 1 else 0) +
      (if Sum.inr a.val.2 = i then 1 else 0)
  let Y : Matrix (P ⊕ L) (Flag P L) K := .of fun i b =>
    Sum.elim (fun x => (if x = b.val.1 then 1 else 0) + outside K P L x b.val.2)
      (fun l => (if l = b.val.2 then 1 else 0) + outside K P L b.val.1 l - 1) i
  let v : P ⊕ L → K := Sum.elim (fun _ => 1) (fun _ => -1)
  have he : wires (outside K P L) (Subtype.val : Flag P L → _) Subtype.val + 1 = X * Y := by
    ext a b
    rw [Matrix.add_apply, flag_entry]
    simp [mul_apply, X, add_mul, sum_add_distrib, ite_mul, Y]
  have hv : v ≠ 0 := by
    obtain ⟨x,-⟩ := exists_config (P := P) (L := L)
    intro h
    simpa [v] using congrFun h (Sum.inl x)
  have hz : X *ᵥ v = 0 := by
    ext a
    simp [mulVec, dotProduct, X, add_mul, sum_add_distrib, ite_mul, v]
  have hr := rank_defect X v hv hz
  rw [Fintype.card_sum] at hr
  dsimp only
  rw [he]
  exact (Nat.add_le_add_right (rank_mul_le_left _ _) 1).trans hr

end TruthMines.Results.PlaneRank

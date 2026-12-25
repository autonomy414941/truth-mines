module

public import TruthMines.Results.CirculantEvenCycles.PathColoring

/-!
# Copying a colouring across the components of a circulant

For `n = g * m` use coordinates `(x,i) ↦ g*x+i`, with `i < g`. The two
steps `g*a, g*b` leave the second coordinate unchanged. Using the same
colouring on all copies turns each support vertex into one aligned block
of length `g`. The alignment will matter when merging different factors.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CirculantEvenCycles

open SimpleGraph

variable {n g m : ℕ}

/-- The additive map taking one step in `ZMod m` to `g` steps in `ZMod n`. -/
def stride (h : g * m = n) : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨{
    toFun := fun z : ℤ => (g : ZMod n) * z
    map_zero' := by simp
    map_add' := by intros; simp [mul_add] }, by
      change (g : ZMod n) * ((m : ℤ) : ZMod n) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, h, ZMod.natCast_self]⟩

@[simp] theorem stride_natCast (h : g * m = n) (x : ℕ) :
    stride h x = ((g * x : ℕ) : ZMod n) := by
  rw [← Int.cast_natCast, stride, ZMod.lift_coe]
  change (g : ZMod n) * ((x : ℤ) : ZMod n) = _
  rw [Int.cast_natCast, Nat.cast_mul]

variable [NeZero n] [NeZero g] [NeZero m]

omit [NeZero n] [NeZero g] in
theorem stride_val (h : g * m = n) (x : ZMod m) :
    stride h x = ((g * x.val : ℕ) : ZMod n) := by
  rw [← stride_natCast h, ZMod.natCast_zmod_val]

/-- Consecutive blocks of size `g`, indexed cyclically modulo `m`. -/
def blocks (h : g * m = n) : ZMod m × Fin g ≃ ZMod n where
  toFun p := stride h p.1 + (p.2.val : ZMod n)
  invFun v := (↑(v.val / g), ⟨v.val % g, Nat.mod_lt _ (NeZero.pos _)⟩)
  left_inv := by
    rintro ⟨x, i⟩
    have hlt : g * x.val + i.val < n := calc
      _ < g * x.val + g := Nat.add_lt_add_left i.isLt _
      _ = g * (x.val + 1) := (Nat.mul_succ ..).symm
      _ ≤ g * m := Nat.mul_le_mul_left _ x.val_lt
      _ = n := h
    dsimp only
    rw [stride_val, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    apply Prod.ext
    · simp [Nat.mul_add_div (NeZero.pos g), Nat.div_eq_of_lt i.isLt]
    · apply Fin.ext
      simp [Nat.mod_eq_of_lt i.isLt]
  right_inv := by
    intro v
    dsimp only
    rw [stride_natCast, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]

theorem blocks_apply (h : g * m = n) (x : ZMod m) (i : Fin g) :
    blocks h (x,i) = stride h x + (i.val : ZMod n) := rfl

theorem blocks_shift (h : g * m = n) (x d : ZMod m) (i : Fin g) :
    blocks h (x,i) + stride h d = blocks h (x+d,i) := by
  rw [blocks_apply, blocks_apply, map_add, add_right_comm]

private theorem blocks_step (h : g * m = n) (x y : ZMod m) (i j : Fin g) (a : ℕ) :
    blocks h (y,j) - blocks h (x,i) = ((g * a : ℕ) : ZMod n) ↔
      y - x = (a : ZMod m) ∧ j = i := by
  rw [sub_eq_iff_eq_add', ← stride_natCast h, blocks_shift,
    (blocks h).injective.eq_iff, Prod.mk.injEq, sub_eq_iff_eq_add']

theorem blocks_adj (h : g * m = n) (x y : ZMod m) (i j : Fin g) (a b : ℕ) :
    (circulant4 n (g*a) (g*b)).Adj (blocks h (x,i)) (blocks h (y,j)) ↔
      (circulant4 m a b).Adj x y ∧ j = i := by
  simp only [circulant4, circulant4Z, circulantGraph, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, (blocks h).injective.eq_iff, Prod.mk.injEq, blocks_step h]
  by_cases e : j = i
  · subst j
    simp
  · simp [e, Ne.symm e]

/-- Pull a local colouring back along the first coordinate, controlling its support. -/
theorem copy_coloring {a b k : ℕ} (h : g * m = n)
    (F : Sym2 (ZMod m) → Fin (2*k)) (hf : IsKEcdColoring (circulant4 m a b) k F)
    (c : Fin k) :
    ∃ f : Sym2 (ZMod n) → Fin (2*k),
      IsKEcdColoring (circulant4 n (g*a) (g*b)) k f ∧
      ∀ v ∈ classSupport (circulant4 n (g*a) (g*b)) f c,
        ∃ x ∈ classSupport (circulant4 m a b) F c, ∃ i : Fin g, v = blocks h (x,i) := by
  classical
  let f : Sym2 (ZMod n) → Fin (2*k) := fun e => F (e.map (Prod.fst ∘ (blocks h).symm))
  have feq (x y : ZMod m) (i j : Fin g) :
      f s(blocks h (x,i), blocks h (y,j)) = F s(x,y) := by simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro v l
    obtain ⟨⟨x,i⟩, rfl⟩ := (blocks h).surjective v
    have transfer (t : ℕ)
        (hu : ∃! y, (circulant4 m a b).Adj x y ∧ (F s(x,y)).val = t) :
        ∃! w, (circulant4 n (g*a) (g*b)).Adj (blocks h (x,i)) w ∧
          (f s(blocks h (x,i),w)).val = t := by
      obtain ⟨y, ⟨hy, hcol⟩, huniq⟩ := hu
      refine ⟨blocks h (y,i), ⟨(blocks_adj ..).mpr ⟨hy, rfl⟩, by rw [feq, hcol]⟩, ?_⟩
      intro w hw
      obtain ⟨⟨z,j⟩, rfl⟩ := (blocks h).surjective w
      rw [blocks_adj, feq] at hw
      rw [huniq z ⟨hw.1.1, hw.2⟩, hw.1.2]
    rcases hf x l with hnone | ⟨he, ho⟩
    · left
      intro w hw
      obtain ⟨⟨y,j⟩, rfl⟩ := (blocks h).surjective w
      rw [feq]
      exact hnone y ((blocks_adj ..).mp hw).1
    · exact Or.inr ⟨transfer _ he, transfer _ ho⟩
  · intro v hv
    obtain ⟨⟨x,i⟩, rfl⟩ := (blocks h).surjective v
    simp only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨w, hw, hc⟩ := hv
    obtain ⟨⟨y,j⟩, rfl⟩ := (blocks h).surjective w
    rw [feq] at hc
    exact ⟨x, ⟨y, ((blocks_adj ..).mp hw).1, hc⟩,
      i, rfl⟩

end TruthMines.Results.CirculantEvenCycles

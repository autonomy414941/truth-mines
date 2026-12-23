/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleRoots

/-!
# Moving the inducing Borel through a simple intertwining integral

In the actual GL(n), this is an affine change of the simple-root coordinate.
Its slope is the ratio of the two diagonal entries, and the Borel factor on
the other side of the Weyl representative has the diagonals interchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix

noncomputable section

variable {F : Type*} [Field F] {n : ℕ} {i j : Fin n}

theorem upperTransvection_neg (h : i < j) (x : F) :
    (upperTransvection h (-x) : upperBorel (F := F) n) = (upperTransvection h x)⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  rfl

/-- The slope of the change of variable under left Borel multiplication. -/
def simpleCellSlope (b : upperBorel (F := F) n) (i j : Fin n) : Fˣ :=
  upperBorelDiagonal n b j / upperBorelDiagonal n b i

/-- The translation in the simple-root coordinate under left Borel multiplication. -/
def simpleCellOffset (b : upperBorel (F := F) n) (i j : Fin n) : F :=
  b.val.val i j / (upperBorelDiagonal n b i : F)

private theorem adjacent_conjugate_mem_borel (h : IsSimpleRoot i j)
    (b : upperBorel (F := F) n) (hb : b.val.val i j = 0) :
    weylRepresentative F (Equiv.swap i j) * b.val *
      (weylRepresentative F (Equiv.swap i j))⁻¹ ∈ upperBorel n := by
  apply mem_upperBorel_of_triangular
  intro a a' ha
  rw [weylRepresentative_conj_apply]
  let s := Equiv.swap i j
  change b.val.val (s a) (s a') = 0
  have hne : s a ≠ s a' := fun he => ha.ne' (s.injective he)
  rcases lt_or_gt_of_ne hne with hs | hs
  · rcases (swap_lt_iff h a a').mp hs with hc | hc
    · exact (ha.asymm hc.1).elim
    · have ha₁ : a = j := congrArg Prod.fst hc
      have ha₂ : a' = i := congrArg Prod.snd hc
      subst a
      subst a'
      simpa only [s, Equiv.swap_apply_right, Equiv.swap_apply_left] using hb
  · exact b.property.1 hs

private theorem upperTransvection_left_mul_entry (h : i < j)
    (b : upperBorel (F := F) n) (x : F) :
    (upperTransvection h x * b).val.val i j = b.val.val i j + x * b.val.val j j := by
  exact Matrix.transvection_mul_apply_same i j j x b.val.val

private theorem upperTransvection_right_mul_entry (h : i < j)
    (b : upperBorel (F := F) n) (y : F) :
    (b * upperTransvection h y).val.val i j = b.val.val i j + b.val.val i i * y := by
  change (b.val.val * Matrix.transvection i j y) i j = _
  rw [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
    Matrix.mul_single_apply_same]

theorem weyl_simpleCell_covariance (h : IsSimpleRoot i j)
    (b : upperBorel (F := F) n) (x : F) :
    let P := weylRepresentative F (Equiv.swap i j)
    let y := (simpleCellSlope b i j : F) * x + simpleCellOffset b i j
    ∃ c : upperBorel (F := F) n,
      upperBorelDiagonal n c = upperBorelDiagonal n b ∘ Equiv.swap i j ∧
      P * (upperTransvection h.lt x).val * b.val =
        c.val * (P * (upperTransvection h.lt y).val) := by
  dsimp only
  let y := (simpleCellSlope b i j : F) * x + simpleCellOffset b i j
  let d := upperTransvection h.lt x * b * upperTransvection h.lt (-y)
  let P := weylRepresentative F (Equiv.swap i j)
  have hd : d.val.val i j = 0 := by
    change (upperTransvection h.lt x * b * upperTransvection h.lt (-y)).val.val i j = 0
    rw [upperTransvection_right_mul_entry, upperTransvection_left_mul_entry]
    have hdiag : (upperTransvection h.lt x * b).val.val i i = b.val.val i i := by
      rw [← upperBorelDiagonal_val, map_mul, upperBorelDiagonal_upperTransvection,
        one_mul, upperBorelDiagonal_val]
    rw [hdiag]
    let a := upperBorelDiagonal n b i
    let a' := upperBorelDiagonal n b j
    change b.val.val i j + x * (a' : F) + (a : F) *
      (-(((a' / a : Fˣ) : F) * x + b.val.val i j / (a : F))) = 0
    rw [Units.val_div_eq_div_val]
    field_simp [a.ne_zero]
    ring
  let c : upperBorel (F := F) n := ⟨P * d.val * P⁻¹, adjacent_conjugate_mem_borel h d hd⟩
  refine ⟨c, ?_, ?_⟩
  · have hdiag : upperBorelDiagonal n d = upperBorelDiagonal n b := by
      simp [d, upperBorelDiagonal_upperTransvection]
    funext k
    apply Units.ext
    simp only [upperBorelDiagonal_val, Function.comp_apply]
    change (P * d.val * P⁻¹).val k k = b.val.val ((Equiv.swap i j) k) ((Equiv.swap i j) k)
    rw [weylRepresentative_conj_apply, Equiv.symm_swap, ← upperBorelDiagonal_val, hdiag,
      upperBorelDiagonal_val]
  · change P * (upperTransvection h.lt x).val * b.val =
      P * ((upperTransvection h.lt x).val * b.val * (upperTransvection h.lt (-y)).val) *
        P⁻¹ * (P * (upperTransvection h.lt y).val)
    rw [upperTransvection_neg]
    simp only [Subgroup.coe_inv]
    group

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining

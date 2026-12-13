-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the matrix coordinate and relation definitions directly.
module

public import TruthMines.Core.NumberTheory.Transcendence.Groups.Affine.Coordinates
public import TruthMines.Core.NumberTheory.Transcendence.Groups.Group.Relations
public import TruthMines.Core.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Coordinates of invertible matrices

Matrix entries together with inverse entries give regular coordinates
compatible with the field action.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type} [DecidableEq n] [Fintype n]

@[fun_prop]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    fun_prop
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    fun_prop

theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    fun_prop
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)

theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl

theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x

end TruthMines.Core.NumberTheory.Transcendence.Groups

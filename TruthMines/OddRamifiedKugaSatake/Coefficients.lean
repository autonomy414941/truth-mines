module

public import TruthMines.OddRamifiedKugaSatake.Expansion
public import Mathlib.Algebra.Module.Rat

/-!
# Rational coefficients of a bilinear expression under the twist

The same calculation applies to a pair of Clifford generators and
to the two vector variables in the standard Kuga–Satake tensor.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

variable {q : QuadraticForm ℚ V} {P H N : ℚ}

/-- The constant term in the real quadratic field. -/
def evenPart (P H : ℚ) (B : V →ₗ[ℚ] V →ₗ[ℚ] even q) (x y : V) : even q :=
  P • B x y + H • B (act V x) y + H • B x (act V y) + (P / 2) • B (act V x) (act V y)

/-- The coefficient of the positive square root of two. -/
def oddPart (N : ℚ) (B : V →ₗ[ℚ] V →ₗ[ℚ] even q) (x y : V) : even q :=
  N • B x y - (N / 2) • B (act V x) (act V y)

theorem oddPart_neg (B : V →ₗ[ℚ] V →ₗ[ℚ] even q) (x y : V) :
    oddPart (-N) B x y = -oddPart N B x y := by
  unfold oddPart
  module

omit [Module (E ℚ) V] [IsScalarTower ℚ (E ℚ) V] in
theorem rational_smul (t : ℚ) (x : even q) :
    realize q (t • x) = (t : ℝ) • realize q x := by
  rw [map_smul, Rat.cast_smul_eq_qsmul]

theorem expand_bilinear (w : Weights P H N)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] even q)
    (D : Space V →ₗ[ℝ] Space V →ₗ[ℝ] even (realForm q))
    (hd : ∀ x y : V, D (inc x) (inc y) = realize q (B x y)) (x y : V) :
    D (scale V w (inc x)) (scale V w (inc y)) =
      realize q (evenPart P H B x y) + s • realize q (oddPart N B x y) := by
  rw [scale_inc, scale_inc]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hd, smul_add,
    smul_smul, ← sq, w.aa, w.bb, w.ab, show w.b * w.a = (H : ℝ) by rw [mul_comm, w.ab]]
  unfold evenPart oddPart
  simp only [map_add, map_sub, rational_smul, Rat.cast_div, Rat.cast_ofNat]
  module

theorem expand_pair (w : Weights P H N) (v : Weights P H (-N))
    (q : QuadraticForm ℚ V) (x y : V) :
    Expansion q
      ((even.ι (realForm q)).bilin (scale V w (inc x)) (scale V w (inc y)))
      ((even.ι (realForm q)).bilin (scale V v (inc x)) (scale V v (inc y))) := by
  let B := (even.ι q).bilin
  let D := (even.ι (realForm q)).bilin
  have h (u t : V) : D (inc u) (inc t) = realize q (B u t) := (realize_pair q u t).symm
  refine ⟨evenPart P H B x y, oddPart N B x y, expand_bilinear w B D h x y, ?_⟩
  have he := expand_bilinear v B D h x y
  rw [oddPart_neg, map_neg, smul_neg, ← sub_eq_add_neg] at he
  exact he

end KS

end TruthMines.OddRamifiedKugaSatake

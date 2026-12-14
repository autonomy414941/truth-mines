import TruthMines.CubicSurfaces.Taylor
import Mathlib.Tactic.LinearCombination

/-! # Rank of two independent tangent equations -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

private lemma rank {R : Type} [Field R] (f h v u : Vec R)
    (hf : f 2 ≠ 0) (hh : h 2 = 0) (hi : h 0 ≠ 0 ∨ h 1 ≠ 0)
    (hv : v 3 = 0) (hu : u 3 = 0)
    (fv : ∑ i, v i * f i = 0) (fu : ∑ i, u i * f i = 0)
    (gv : ∑ i, v i * h i = 0) (gu : ∑ i, u i * h i = 0) (i j : Fin 4) :
    v i * u j - u i * v j = 0 := by
  simp only [Fin.sum_univ_four,hv,hu,hh,mul_zero,zero_mul,add_zero] at fv fu gv gu
  have a : v 0 * u 1 - u 0 * v 1 = 0 := by
    rcases hi with h0|h1
    · apply mul_left_cancel₀ h0
      linear_combination u 1 * gv - v 1 * gu
    · apply mul_left_cancel₀ h1
      linear_combination v 0 * gu - u 0 * gv
  have b : v 0 * u 2 - u 0 * v 2 = 0 := by
    apply mul_left_cancel₀ hf
    linear_combination v 0 * fu - u 0 * fv - f 1 * a
  have c : v 1 * u 2 - u 1 * v 2 = 0 := by
    apply mul_left_cancel₀ hf
    linear_combination v 1 * fu - u 1 * fv + f 0 * a
  rw [sub_eq_zero] at a b c ⊢
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, hv, hu, mul_zero, zero_mul] <;> first
    | exact mul_comm _ _
    | exact a
    | exact b
    | exact c
    | exact (mul_comm _ _).trans (a.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (b.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (c.symm.trans (mul_comm _ _))

variable {q : ℕ} [Fact q.Prime] {x y z v u : Point}

lemma wedge_mod {F H : Form} {n : ℕ} (h : F.IsHomogeneous 3) (g : H.IsHomogeneous n)
    (hx : eval x F = 0 ∧ eval x H = 0) (hy : eval y F = 0 ∧ eval y H = 0)
    (hz : eval z F = 0 ∧ eval z H = 0) (hw : (y 3 : ZMod q) ≠ 0)
    (hw' : (z 3 : ZMod q) ≠ 0) (hf : (part F 2 x : ZMod q) ≠ 0)
    (hh : pderiv 2 H = 0) (hi : (part H 0 x : ZMod q) ≠ 0 ∨ (part H 1 x : ZMod q) ≠ 0)
    (hv : ∀ i, x 3 * y i - y 3 * x i = q * v i)
    (hu : ∀ i, x 3 * z i - z 3 * x i = q * u i)
    (i j : Fin 4) : (q : ℤ) ∣ v i * u j - u i * v j := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have v3 : v 3 = 0 := (mul_eq_zero.mp ((hv 3).symm.trans (sub_eq_zero.mpr
    (mul_comm _ _)))).resolve_left hq
  have u3 : u 3 = 0 := (mul_eq_zero.mp ((hu 3).symm.trans (sub_eq_zero.mpr
    (mul_comm _ _)))).resolve_left hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  refine rank (fun i => (part F i x : ZMod q)) (fun i => (part H i x : ZMod q))
    (fun i => (v i : ZMod q)) (fun i => (u i : ZMod q)) hf
    (by simp [part,hh]) hi (by simp [v3]) (by simp [u3]) ?_ ?_ ?_ ?_ i j
  · simpa [jet] using jet_mod h hx.1 hy.1 hw hv
  · simpa [jet] using jet_mod h hx.1 hz.1 hw' hu
  · simpa [jet] using jet_mod g hx.2 hy.2 hw hv
  · simpa [jet] using jet_mod g hx.2 hz.2 hw' hu

end CubicSurfaces

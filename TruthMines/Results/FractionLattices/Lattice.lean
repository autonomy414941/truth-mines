module

public import TruthMines.Results.FractionLattices.Determinant
public import TruthMines.Results.FractionLattices.Sign
public import TruthMines.Results.FractionLattices.Minors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.FractionLattices
open Matrix

variable {t b a d p : ℕ}

theorem overR_adj (B : Matrix (Fin d) (Fin d) ℤ) :
    overR B.adjugate = (overR B).adjugate :=
  (Int.castRingHom ℝ).map_adjugate B

theorem overR_det (B : Matrix (Fin d) (Fin d) ℤ) :
    (overR B).det = (B.det : ℝ) := (Int.cast_det B).symm

theorem adj_inverse {B : Matrix (Fin d) (Fin d) ℤ} (h : B.det = p) (hp : 0 < p) :
    overR B.adjugate = (p : ℝ) • (overR B)⁻¹ := by
  rw [overR_adj, Matrix.inv_def, Ring.inverse_eq_inv, overR_det, h, Int.cast_natCast, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast hp.ne'), one_smul]

private theorem transfer {y v x z : ℝ} (hb : 0 < b) (hp : 0 < p)
    {r n : ℝ} (hr : 0 < r) (hn : 0 < n) (hy : y = r * x)
    (hv : v = r * b * (p * z)) (hne : v ≠ 0) (hs : 0 ≤ v * (n * y - v)) :
    z ≠ 0 ∧ 0 ≤ z * (x - b * (p : ℝ) / n * z) := by
  refine ⟨fun hz => hne (by simp [hv, hz]), ?_⟩
  apply nonneg_of_mul_nonneg_right _ (show 0 < r * b * (p : ℝ) * (r * n) by positivity)
  have he : n * (b * (p : ℝ) / n) = b * (p : ℝ) := mul_div_cancel₀ _ hn.ne'
  rw [hv, hy] at hs
  convert hs using 1
  linear_combination -(r ^ 2 * b * (p : ℝ) * z ^ 2) * he

theorem lattice_sign (ht : 0 < t) (hb : 0 < b) (a d : ℕ) :
    PreservesSign (overR (basis t b a d).adjugate -
      (b * (count t b a d : ℝ) / width t b a) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro z hz
  let B := basis t b a d
  let p := count t b a d
  let x := overR B.adjugate *ᵥ z
  let y := diagonal (fun i : Fin d => (b : ℝ) ^ i.val) *ᵥ x
  have hp : 0 < p := count_pos ht hb d
  have hz' : overR B *ᵥ x = (p : ℝ) • z := by
    unfold x
    rw [overR_adj, mulVec_mulVec, mul_adjugate, overR_det, det_basis ht hb, Int.cast_natCast,
      smul_mulVec, one_mulVec]
  have hv (i : Fin d) : (scaled t b a d *ᵥ y) i =
      (b : ℝ) ^ i.val * b * (p * z i) := by
    unfold y
    rw [mulVec_mulVec, ← scale, ← mulVec_mulVec, hz', mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  have hn : scaled t b a d *ᵥ y ≠ 0 := by
    intro he
    apply hz
    funext i
    have hh := hv i
    rw [he, Pi.zero_apply] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by positivity))).resolve_left
      (by positivity)
  obtain ⟨i, hi, hi'⟩ := scaled_sign ht hb y hn
  refine ⟨i, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact transfer hb hp (by positivity) (Nat.cast_pos.mpr (width_pos ht hb))
    (mulVec_diagonal _ x i) (hv i) hi hi'

/-- The perturbed principal-minor condition holds for all row quotients. -/
theorem lattice_p0 (ht : 0 < t) (hb : 0 < b) (a d : ℕ) :
    P0 (overR (basis t b a d).adjugate -
      (b * (count t b a d : ℝ) / width t b a) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  (lattice_sign ht hb a d).p0

private theorem abs_bound {x y q : ℝ} (hx : 1 ≤ |x|) (hq : 0 ≤ q)
    (h : 0 ≤ x * (y - q * x)) : q ≤ |y| := by
  have hy : q * |x| * |x| ≤ |x| * |y| := by
    rw [← abs_mul, mul_assoc, abs_mul_abs_self]
    exact le_trans (by linarith : q * (x * x) ≤ x * y) (le_abs_self _)
  rw [mul_comm |x|] at hy
  exact (le_mul_of_one_le_right hq hx).trans
    ((mul_le_mul_iff_left₀ (zero_lt_one.trans_le hx)).mp hy)

/-- Nonzero integer inputs have a large coordinate in their lattice image. -/
theorem minimum (ht : 0 < t) (hb : 0 < b) (a : ℕ) (z : Fin d → ℤ) (hz : z ≠ 0) :
    ∃ i, (b : ℤ) * count t b a d ≤ (width t b a : ℤ) *
      |((basis t b a d).adjugate *ᵥ z) i| := by
  let w (i : Fin d) := (z i : ℝ)
  have hw : w ≠ 0 := by
    intro he
    exact hz <| funext fun i => Int.cast_eq_zero.mp (congrFun he i)
  obtain ⟨i, hi, hs⟩ := lattice_sign ht hb a d w hw
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs
  have hi' : z i ≠ 0 := fun h => hi (by simp [w, h])
  have he : (overR (basis t b a d).adjugate *ᵥ w) i =
      (((basis t b a d).adjugate *ᵥ z) i : ℝ) := by
    simp [overR, w, mulVec, dotProduct]
  have hh : 1 ≤ |w i| := by unfold w; exact_mod_cast Int.one_le_abs hi'
  have ha := abs_bound hh (by positivity) hs
  rw [he, div_le_iff₀ (Nat.cast_pos.mpr (width_pos ht hb)), mul_comm _ (width t b a : ℝ)] at ha
  exact ⟨i, by exact_mod_cast ha⟩

end TruthMines.Results.FractionLattices

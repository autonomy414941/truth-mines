module

public import TruthMines.Results.ReciprocalRoth.Statement
import TruthMines.Results.ReciprocalRoth.Real

/-!
# Proofs for Reciprocal Progressions Over Finite Fields
-/

namespace TruthMines.Results.ReciprocalRoth

private theorem re_disc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (c : F) (f g : F → ℂ) (x : F) :
    (discrepancy c f g x).re =
      realDisc c (fun u => (f u).re) (fun u => (g u).re) x -
      realDisc c (fun u => (f u).im) (fun u => (g u).im) x := by
  simp only [discrepancy, realDisc, raw, Complex.sub_re, Complex.div_natCast_re,
    Complex.re_sum, Complex.mul_re, Complex.im_sum, Finset.sum_sub_distrib]
  ring

private theorem im_disc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (c : F) (f g : F → ℂ) (x : F) :
    (discrepancy c f g x).im =
      realDisc c (fun u => (f u).re) (fun u => (g u).im) x +
      realDisc c (fun u => (f u).im) (fun u => (g u).re) x := by
  simp only [discrepancy, realDisc, raw, Complex.sub_im, Complex.div_natCast_im,
    Complex.im_sum, Complex.mul_im, Complex.re_sum, Finset.sum_add_distrib]
  ring

private theorem total_energy {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ x, Complex.normSq (f x)) =
      energy (fun x => (f x).re) + energy (fun x => (f x).im) := by
  simp only [Complex.normSq_apply, Finset.sum_add_distrib, energy, sq]

public theorem reciprocal_roth.{u} : Claim.reciprocal_roth.{u} := by
  intro F _ _ _ c hc f g
  let fr := fun x => (f x).re
  let fi := fun x => (f x).im
  let gr := fun x => (g x).re
  let gi := fun x => (g x).im
  let a := fun x => (discrepancy c f g x).re
  let b := fun x => (discrepancy c f g x).im
  let E := (Fintype.card F : ℝ) ^ 2 *
    ((energy fr + energy fi) * (energy gr + energy gi)) ^ 3
  have hfr := energy_nonneg fr
  have hfi := energy_nonneg fi
  have hgr := energy_nonneg gr
  have hgi := energy_nonneg gi
  have hE : 0 ≤ E := by unfold E; positivity
  have bound (u v : F → ℝ) (hu : energy u ≤ energy fr + energy fi)
      (hv : energy v ≤ energy gr + energy gi) : energy (realDisc c u v) ^ 3 ≤ 832 * E := by
    refine le_trans (real_bound hc u v) ?_
    have := energy_nonneg v
    have := energy_nonneg u
    unfold E
    rw [← mul_assoc]
    gcongr
  have rr := bound fr gr (le_add_of_nonneg_right hfi) (le_add_of_nonneg_right hgi)
  have ii := bound fi gi (le_add_of_nonneg_left hfr) (le_add_of_nonneg_left hgr)
  have ri := bound fr gi (le_add_of_nonneg_right hfi) (le_add_of_nonneg_left hgr)
  have ir := bound fi gr (le_add_of_nonneg_left hfr) (le_add_of_nonneg_right hgi)
  have ha := energy_sum_cube (realDisc c fr gr) (realDisc c fi gi) a
    (fun x => Or.inr (re_disc c f g x))
  have hb := energy_sum_cube (realDisc c fr gi) (realDisc c fi gr) b
    (fun x => Or.inl (im_disc c f g x))
  rw [total_energy, total_energy f, total_energy g, mul_assoc]
  change (energy a + energy b) ^ 3 ≤ 10 ^ 6 * E
  have hsum := mul_nonneg (sq_nonneg (energy a - energy b))
    (add_nonneg (energy_nonneg a) (energy_nonneg b))
  linarith only [hsum, ha, hb, rr, ii, ri, ir, hE]

end TruthMines.Results.ReciprocalRoth

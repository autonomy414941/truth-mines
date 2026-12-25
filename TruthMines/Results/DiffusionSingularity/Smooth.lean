module

public import TruthMines.Results.DiffusionSingularity.Curve

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open scoped ContDiff

theorem lifted_smooth (p : Form) (n : ℕ) {t x : ℝ} (ht : t < finish) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => lifted p n q.1 q.2) (t,x) := by
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => remaining q.1) (t,x) :=
    contDiffAt_const.sub contDiffAt_fst
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => radius q.1 q.2) (t,x) :=
    hr.add (contDiffAt_const.sub contDiffAt_snd.cos)
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => power n q.1 q.2) (t,x) :=
    hd.rpow_const_of_ne (radius_pos x ht).ne'
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => p.val (point n q.1 q.2)) (t,x) := by
    induction p with
    | K _ => exact contDiffAt_const
    | A => exact contDiffAt_const (𝕜 := ℝ) (c := exponent n)
    | Z => exact hr.div hd (radius_pos x ht).ne'
    | V => exact hd
    | W => exact hw
    | plus _ _ hp hq => exact hp.add hq
    | minus _ _ hp hq => exact hp.sub hq
    | times _ _ hp hq => exact hp.mul hq
  exact (hw.inv (power_pos n x ht).ne').mul hv

theorem initial_smooth (p : Form) (n : ℕ) :
    ContDiff ℝ ∞ (lifted p n 0) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (lifted_smooth p n (x := x) finish_pos).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

end TruthMines.Results.DiffusionSingularity

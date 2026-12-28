module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicEndpoints
import Mathlib.Tactic

/-! Smooth dependence of the physical geodesic and its initial velocities
on the two endpoint fields, also on their coincidence locus. -/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : WithTop ℕ∞} {p : E}

theorem frame_smooth {X Y : E → ℝ} (hX : ContDiffAt ℝ n X p) (hY : ContDiffAt ℝ n Y p)
    (xp : 0<X p) :
    ContDiffAt ℝ n (fun z => kk (X z) (Y z)) p ∧
    ContDiffAt ℝ n (fun z => rr (X z) (Y z)) p ∧
    ContDiffAt ℝ n (fun z => bb (X z) (Y z)) p := by
  have c : ContDiffAt ℝ n (fun z => ch (X z) (Y z)) p :=
    ((contDiffAt_const.add (hX.pow 2)).add (hY.pow 2)).div (contDiffAt_const.mul hX) (by dsimp; positivity)
  obtain ⟨a,b⟩ := length_smooth (ch_ge_one xp (Y p))
  have lb := (b.of_le (show n≤⊤ from le_top)).comp p c
  exact ⟨(a.of_le (show n≤⊤ from le_top)).comp p c,
    lb.mul (c.sub (contDiffAt_const.div hX xp.ne')),lb.mul (hY.div hX xp.ne')⟩

theorem arc_smooth {u Y v Z t : E → ℝ} (hu : ContDiffAt ℝ n u p) (hy : ContDiffAt ℝ n Y p)
    (hv : ContDiffAt ℝ n v p) (hz : ContDiffAt ℝ n Z p) (ht : ContDiffAt ℝ n t p) :
    ContDiffAt ℝ n (fun q => arcU (u q) (Y q) (v q) (Z q) (t q)) p ∧
    ContDiffAt ℝ n (fun q => arcY (u q) (Y q) (v q) (Z q) (t q)) p := by
  let X := fun q => relX (u q) (v q); let W := fun q => relY (u q) (Y q) (Z q)
  have hX : ContDiffAt ℝ n X p := (hv.sub hu).exp
  have hW : ContDiffAt ℝ n W p := (hz.sub hy).div hu.exp (exp_pos _).ne'
  obtain ⟨k,r,b⟩ := frame_smooth hX hW (exp_pos _)
  have ev := (evenFlow_smooth.contDiffAt.of_le (show n≤⊤ from le_top)).comp p (k.prodMk ht)
  have od := (oddFlow_smooth.contDiffAt.of_le (show n≤⊤ from le_top)).comp p (k.prodMk ht)
  have d : ContDiffAt ℝ n (fun q => den (kk (X q) (W q)) (rr (X q) (W q)) (t q)) p :=
    ev.sub (r.mul od)
  have pos := den_positive (frame_energy (x:=X p) (exp_pos _) (W p)) (t p)
  exact ⟨hu.sub (d.log pos.ne'),hy.add (hu.exp.mul ((b.mul od).div d pos.ne'))⟩

theorem initial_smooth {u Y v Z : E → ℝ} (hu : ContDiffAt ℝ n u p) (hy : ContDiffAt ℝ n Y p)
    (hv : ContDiffAt ℝ n v p) (hz : ContDiffAt ℝ n Z p) :
    ContDiffAt ℝ n (fun q => deriv (arcU (u q) (Y q) (v q) (Z q)) 0) p ∧
    ContDiffAt ℝ n (fun q => deriv (arcY (u q) (Y q) (v q) (Z q)) 0) p := by
  let X := fun q => relX (u q) (v q); let W := fun q => relY (u q) (Y q) (Z q)
  have hX : ContDiffAt ℝ n X p := (hv.sub hu).exp
  have hW : ContDiffAt ℝ n W p := (hz.sub hy).div hu.exp (exp_pos _).ne'
  obtain ⟨_,r,b⟩ := frame_smooth hX hW (exp_pos _)
  simp_rw [(arc_initial _ _ _ _).1,(arc_initial _ _ _ _).2]
  exact ⟨r,hu.exp.mul b⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial

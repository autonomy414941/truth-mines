module

public import TruthMines.Results.OpenErnstMap.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Leading homogeneous term for a smooth perturbed planar CR system -/

def lin (a : ℂ) (w : Plane) : ℂ := w.2 - a * w.1

def cr (a : ℂ) (F : Plane → ℂ) (w : Plane) :=
  along ex F w + a * along ey F w

variable {n : ℕ} {a b : ℂ} {F G : Plane → ℂ} {w : Plane}

lemma lin_smooth (a : ℂ) : ContDiff ℝ ∞ (lin a) := by
  exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))

lemma cr_smooth (hs : DiscSmooth F) (a : ℂ) : DiscSmooth (cr a F) :=
  hs.mono fun _ hw => (along_smooth hw ex).add (contDiffAt_const.mul (along_smooth hw ey))

lemma cr_sub (hf : DifferentiableAt ℝ F w) (hg : DifferentiableAt ℝ G w) :
    cr a (fun z => F z - G z) w = cr a F w - cr a G w := by
  rw [cr,along_sub hf hg,along_sub hf hg,cr,cr]
  ring

lemma cr_commute (hs : ContDiffAt ℝ ∞ F w) (v : Plane) :
    cr a (along v F) w = along v (cr a F) w := by
  have h := ((along_smooth hs ex).differentiableAt (by simp)).hasFDerivAt.add
    (((along_smooth hs ey).differentiableAt (by simp)).hasFDerivAt.const_mul a)
  rw [cr,along_comm hs ex v,along_comm hs ey v]
  change _ = fderiv ℝ (along ex F + fun w => a * along ey F w) w v
  rw [h.fderiv]
  rfl

lemma lin_power (a b : ℂ) (n : ℕ) (w v : Plane) :
    along v (fun z => b * lin a z ^ (n+1)) w =
      b * ((n+1 : ℂ) * lin a w ^ n * lin a v) := by
  let g : Plane → ℂ := fun z => b * lin a z ^ (n+1)
  have hd : DifferentiableAt ℝ g w :=
    (contDiffAt_const.mul ((lin_smooth a).contDiffAt.pow _ ) :
      ContDiffAt ℝ ∞ g w).differentiableAt (by simp)
  have hp : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w
  have hq : HasDerivAt (fun t : ℝ => lin a (w + t • v)) (lin a v) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const (lin a v)).const_add (lin a w)
    simpa only [one_smul, show (fun t : ℝ => lin a (w + t • v)) =
      fun t : ℝ => lin a w + t • lin a v from by
        ext t : 1; simp [lin, Complex.real_smul]; ring] using h
  have hc : HasDerivAt (fun t : ℝ => g (w + t • v)) (along v g w) 0 := by
    have he : DifferentiableAt ℝ g (w + (0:ℝ) • v) := by simpa using hd
    simpa [along,Function.comp_def] using he.hasFDerivAt.comp_hasDerivAt 0 hp
  simpa using hc.unique ((hq.pow (n+1)).const_mul b)

lemma cr_power (a b : ℂ) (n : ℕ) (w : Plane) :
    cr a (fun z => b * lin a z ^ (n+1)) w = 0 := by
  rw [cr, lin_power, lin_power]
  simp [lin]
  ring

lemma cr_raise (hs : DiscSmooth F) (hz : F 0 = 0)
    (hy : Order n (along ey F)) (hc : Order n (cr a F)) : Order (n+1) F := by
  apply gradient_raise hs hz _ hy
  refine (hc.sub (order_mul_continuous_left (continuousAt_const (y := a)) hy)).congr' ?_ Filter.EventuallyEq.rfl
  exact Eventually.of_forall fun w => add_sub_cancel_right _ _

theorem leading (hs : DiscSmooth F) (hf : Order n F) (hc : Order n (cr a F)) :
    ∃ b : ℂ, Order (n+1) (fun w => F w - b * lin a w ^ n) := by
  induction n generalizing F with
  | zero =>
    refine ⟨F 0, ?_⟩
    simp only [pow_zero, mul_one]
    exact one_of_zero (hs.mono fun _ hw => hw.sub contDiffAt_const) (sub_self _)
  | succ n ih =>
    have hv : DiscSmooth (along ey F) := hs.mono fun _ hw => along_smooth hw ey
    have ht : Order n (cr a (along ey F)) := by
      refine (complex_diff (cr_smooth hs a) hc ey).congr' ?_ Filter.EventuallyEq.rfl
      exact hs.mono fun _ hw => (cr_commute hw ey).symm
    obtain ⟨b,hb⟩ := ih hv (complex_diff hs hf ey) ht
    let c := b / ((n:ℂ)+1)
    have hp : ContDiff ℝ ∞ (fun z => c * lin a z ^ (n+1)) :=
      contDiff_const.mul ((lin_smooth a).pow _)
    refine ⟨c, cr_raise (a := a) (hs.mono fun _ hw => hw.sub hp.contDiffAt) ?_ ?_ ?_⟩
    · simp [lin,order_eq_zero hf]
    · refine hb.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [hs] with w hw
      rw [along_sub (hw.differentiableAt (by simp)) (hp.differentiable (by simp) _),
        lin_power,show lin a ey = 1 by simp [lin], mul_one]
      have hne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      unfold c
      field_simp
    · refine hc.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [hs] with w hw
      rw [cr_sub (hw.differentiableAt (by simp)) (hp.differentiable (by simp) _),
        cr_power,sub_zero]

lemma leading_nonzero (hs : DiscSmooth F) (hf : Order n F) (hc : Order n (cr a F))
    (hn : ¬ Order (n+1) F) :
    ∃ b : ℂ, b ≠ 0 ∧ Order (n+1) (fun w => F w - b * lin a w ^ n) := by
  obtain ⟨b,hb⟩ := leading hs hf hc
  refine ⟨b,fun he => hn ?_,hb⟩
  simpa [he] using hb

end TruthMines.Results.OpenErnstMap
end

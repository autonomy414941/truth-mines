module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentBoundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A rectangular exhaustion with possibly different, nonzero traces on the
two vertical faces. Only the two normal components enter. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

/-- Extension of the face data to the nearer half of the collar. No value
of this auxiliary interpolation is used at the middle of the rectangle. -/
def sideValue (a b : ℝ) (L R : ℝ→ℝ) (p : ℝ×ℝ) : ℝ :=
  if p.1≤(a+b)/2 then L p.2 else R p.2

theorem rectFlux_tendsto_traces {a b c d C : ℝ} (hx : a<b) (hy : c<d) (hc : 0≤C)
    {J : Fin 2→(ℝ×ℝ)→ℝ} {L R : ℝ→ℝ}
    (hL : Continuous L) (hR : Continuous R)
    (hJ : ContinuousOn (J 0) (Ioo a b ×ˢ Ioo c d))
    (h0 : ∀p∈Ioo a b ×ˢ Ioo c d, |J 0 p-sideValue a b L R p|≤C*min (p.1-a) (b-p.1))
    (h1 : ∀p∈Ioo a b ×ˢ Ioo c d, |J 1 p|≤C*min (p.2-c) (d-p.2)) :
    Tendsto (shrunkRectBoundaryFlux a b c d (fun _ _ => 1) J) (𝓝[>] 0)
      (𝓝 (∫ y in c..d, R y-L y)) := by
  let T : Fin 2 → (ℝ×ℝ) → ℝ := fun i p =>
    if i=0 then J 0 p-sideValue a b L R p else J 1 p
  have z := FourCurrent.normal_collar_flux_tendsto (F:=T) hx hy hc
    (by simpa [T] using h0) (by simpa [T] using h1)
  let g := fun y => R y-L y
  have hg : Continuous g := hR.sub hL
  have lim : Tendsto (fun t : ℝ => ∫y in (c+t)..(d-t), g y) (𝓝[>] 0)
      (𝓝 (∫y in c..d, g y)) := by
    have Cts : Continuous (fun p : ℝ×ℝ => ∫y in p.1..p.2, g y) :=
      by
        let P := fun s : ℝ => ∫y in (0:ℝ)..s, g y
        have cp : Continuous P := intervalIntegral.continuous_primitive
          (fun x y => hg.intervalIntegrable x y) 0
        have e : (fun q : ℝ×ℝ => P q.2 - P q.1) = (fun q => ∫y in q.1..q.2, g y) :=
          funext fun q => intervalIntegral.integral_interval_sub_left
            (hg.intervalIntegrable 0 q.2) (hg.intervalIntegrable 0 q.1)
        exact e ▸ ((cp.comp continuous_snd).sub (cp.comp continuous_fst))
    have cp : Continuous (fun t : ℝ => (c+t,d-t)) :=
      (continuous_const.add continuous_id).prodMk (continuous_const.sub continuous_id)
    simpa only [Function.comp_def, add_zero, sub_zero] using ((Cts.comp cp).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have zl : Tendsto (fun t => shrunkRectBoundaryFlux a b c d (fun _ _ => 1) T t +
      ∫y in (c+t)..(d-t),g y) (𝓝[>] 0) (𝓝 (∫y in c..d, g y)) := by simpa using z.add lim
  apply zl.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show 0<(b-a)/2 by linarith)),
    nhdsWithin_le_nhds (gt_mem_nhds (show 0<(d-c)/2 by linarith))] with t ht tx ty
  change 0<t at ht
  change t<(b-a)/2 at tx
  change t<(d-c)/2 at ty
  have l : a+t≤(a+b)/2 := by linarith
  have r : ¬ b-t≤(a+b)/2 := by linarith
  have yy : c+t≤d-t := by linarith
  have cont (x : ℝ) (ix : x∈Ioo a b) :
      ContinuousOn (fun y => J 0 (x,y)) (uIcc (c+t) (d-t)) := by
    apply hJ.comp (continuous_const.prodMk continuous_id).continuousOn
    intro y iy; rw [uIcc_of_le yy] at iy
    change (x,y)∈Ioo a b ×ˢ Ioo c d
    exact ⟨ix,by constructor <;> linarith [iy.1,iy.2]⟩
  have f := ((cont (b-t) ⟨by linarith,by linarith⟩).sub
    (cont (a+t) ⟨by linarith,by linarith⟩)).intervalIntegrable (μ:=volume)
  change IntervalIntegrable (fun y => J 0 (b-t,y)-J 0 (a+t,y)) volume (c+t) (d-t) at f
  have e : (fun y => J 0 (b-t,y)-R y-(J 0 (a+t,y)-L y)) =
      (fun y => (J 0 (b-t,y)-J 0 (a+t,y))-g y) := by funext y; dsimp [g];ring
  simp only [shrunkRectBoundaryFlux,one_mul,T,ite_eq_left rfl,ite_eq_right (by decide : (1:Fin 2)≠0),sideValue,
    l,r,↓reduceIte]
  rw [e, intervalIntegral.integral_sub f (hg.intervalIntegrable _ _)]
  ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

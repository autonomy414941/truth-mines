module
public import TruthMines.Results.MyersPerryRigidity.GaugeContinuation
public import TruthMines.Core.Analysis.ParametricIntervalIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale the transverse affine parameter in a smooth product tube.
This is independent of any Killing property. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

/-- In the product tube P(x,t) has the same initial point as x
and affine parameter t·s(x). The open neighborhood of [0,1] is
allowed to depend on x, including near the outer edge. -/
structure NormalRays (V H : Set Vec5) (s : Scalar) (L : VecField5) where
  path : Vec5 × ℝ → Vec5
  initial : ∀ x ∈ V, path (x,0) ∈ H
  terminal : ∀ x ∈ V, path (x,1) = x
  smooth : ∀ x ∈ V, ∃ (W : Set Vec5) (ε : ℝ), IsOpen W ∧ x ∈ W ∧ 0 < ε ∧
    ContDiffOn ℝ ∞ path (W ×ˢ Ioo (0-ε) (1+ε)) ∧ MapsTo path (W ×ˢ Ioo (0-ε) (1+ε)) V
  velocity : ∀ x ∈ V, ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun u => path (x,u)) (s x • L (path (x,t))) t

namespace NormalRays

variable {V H : Set Vec5} {s u : Scalar} {L : VecField5}

/-- Input only the coordinate data produced by the geodesic ODE.
No isometric flow or spacetime extension on the other side is used. -/
theorem of_product (h : IsOpen V) (hs : ContDiffOn ℝ ∞ s V)
    {w : ℝ} (hsw : ∀ x ∈ V, |s x| < w)
    {base : VecField5} (hb : ContDiffOn ℝ ∞ base V) (hi : MapsTo base V H)
    {chart : ℝ × Vec5 → Vec5} (hc : ContDiffOn ℝ ∞ chart (Ioo (-w) w ×ˢ H))
    (hm : MapsTo chart (Ioo (-w) w ×ˢ H) V)
    (hinit : ∀ p ∈ H, chart (0,p) = p) (hinv : ∀ x ∈ V, chart (s x,base x) = x)
    (hd : ∀ p ∈ H, ∀ t ∈ Ioo (-w) w, HasDerivAt (fun t => chart (t,p)) (L (chart (t,p))) t) :
    Nonempty (NormalRays V H s L) := by
  let P := fun z : Vec5 × ℝ => chart (z.2*s z.1,base z.1)
  refine ⟨⟨P,?_,?_,?_,?_⟩⟩
  · intro x hx
    simpa only [P,zero_mul,hinit _ (hi hx)] using hi hx
  · intro x hx
    simpa only [P,one_mul] using hinv x hx
  · intro x hx
    obtain ⟨b,hb₀,hb₁⟩ := exists_between (hsw x hx)
    have hpos := (abs_nonneg _).trans_lt hb₀
    let W := {y | y ∈ V ∧ |s y| < b}
    let ε := w/b - 1
    have he : 0 < ε := sub_pos.mpr ((one_lt_div hpos).mpr hb₁)
    have ho : IsOpen W := by
      refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
      have hn := h.mem_nhds hy.1
      exact inter_mem hn ((hs.continuousOn.abs.continuousAt hn).preimage_mem_nhds
        (Iio_mem_nhds hy.2))
    let A := W ×ˢ Ioo (0-ε) (1+ε)
    have hf : MapsTo (@Prod.fst Vec5 ℝ) A V := fun _ hz => hz.1.1
    let G := fun z : Vec5 × ℝ => (z.2*s z.1,base z.1)
    have hg : ContDiffOn ℝ ∞ G A :=
      (contDiffOn_snd.mul (hs.comp contDiffOn_fst hf)).prodMk (hb.comp contDiffOn_fst hf)
    have hmem : MapsTo G A (Ioo (-w) w ×ˢ H) := by
      intro z hz
      refine ⟨abs_lt.mp ?_,hi (hf hz)⟩
      change |z.2 * s z.1| < w
      have ht : |z.2| < w/b := by
        have h₁ := hz.2.1
        have h₂ := hz.2.2
        dsimp only [ε] at h₁ h₂
        rw [abs_lt]
        constructor <;> linarith
      rw [abs_mul]
      calc
        _ ≤ |z.2| * b := mul_le_mul_of_nonneg_left hz.1.2.le (abs_nonneg _)
        _ < w/b * b := mul_lt_mul_of_pos_right ht hpos
        _ = w := div_mul_cancel₀ w hpos.ne'
    exact ⟨W,ε,ho,⟨hx,hb₀⟩,he,hc.comp hg hmem,hm.comp hmem⟩
  · intro x hx t ht
    have h₀ : |t * s x| < w := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hsw x hx)
    have hd' : HasDerivAt (fun a => a * s x) (s x) t := by
      simpa using (hasDerivAt_id' t).mul_const (s x)
    exact (hd _ (hi hx) _ (abs_lt.mp h₀)).scomp t hd'

variable {m : Sym2Field5}

theorem within (P : NormalRays V H s L) {x : Vec5} (hx : x ∈ V) :
    MapsTo (fun t => P.path (x,t)) (Icc (0:ℝ) 1) V := by
  obtain ⟨_,ε,_,hy,he,_,hm⟩ := P.smooth x hx
  intro t ht
  exact hm (show (x,t) ∈ _ from ⟨hy,by linarith [ht.1],by linarith [ht.2]⟩)

theorem continuous_path (P : NormalRays V H s L) {x : Vec5} (hx : x ∈ V) :
    ContinuousOn (fun t => P.path (x,t)) (Icc (0:ℝ) 1) :=
  fun t ht => (P.velocity x hx t ht).continuousAt.continuousWithinAt

theorem along_path (P : NormalRays V H s L) (h : Patch m V) (hu : ContDiffOn ℝ ∞ u V)
    {x : Vec5} (hx : x ∈ V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun a => u (P.path (x,a))) (s x * along L u (P.path (x,t))) t := by
  have hd := diff h (P.within hx ht) hu
  have he := hd.hasFDerivAt.comp_hasDerivAt t (P.velocity x hx t ht)
  rw [map_smul,smul_eq_mul,evaluate] at he
  exact he

def moment (P : NormalRays V H s L) (n : ℕ) (u : Scalar) (x : Vec5) : ℝ :=
  ∫ t in (0:ℝ)..1, (1-t)^n * u (P.path (x,t))

theorem smooth_moment (P : NormalRays V H s L) (n : ℕ) (hu : ContDiffOn ℝ ∞ u V) :
    ContDiffOn ℝ ∞ (P.moment n u) V := by
  intro x hx
  obtain ⟨W,ε,ho,hx',he,hp,hm⟩ := P.smooth x hx
  have hc : ContDiffOn ℝ ∞ (fun z : Vec5 × ℝ => (1-z.2)^n * u (P.path z))
      (W ×ˢ Ioo (0-ε) (1+ε)) :=
    ((contDiffOn_const.sub contDiffOn_snd).pow n).mul (hu.comp hp hm)
  exact ((TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim ho zero_le_one he hc).contDiffAt
    (ho.mem_nhds hx')).contDiffWithinAt

end NormalRays

end Multiplier

end TruthMines.Results.MyersPerryRigidity

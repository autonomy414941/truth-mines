module
public import TruthMines.Results.MyersPerryRigidity.FrameEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth propagation of isometry data to nearby points from arbitrary initial frames. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns
open Rigid TruthMines.Core.Analysis.ODE

abbrev Query := (Vec5 × Frame) × Vec5

def launch (d : ℝ) (q : Query) : Phase :=
  ((q.1.1,d⁻¹ • (q.2-q.1.1)),q.1.2)

theorem segment {x : Vec5} {U : Set Vec5} (ho : IsOpen U) (hx : x ∈ U)
    (δ : ℝ) (j : Frame) :
    ∀ᶠ q : Query in 𝓝 ((x,j),x), MapsTo
      (point q.1.1 ((launch (δ/2) q).1.2)) (Ioo (-δ) δ) U := by
  let p := fun z : ℝ × Query => point z.2.1.1 (launch (δ/2) z.2).1.2 z.1
  have hp : Continuous p := by unfold p point launch; fun_prop
  have hi : Icc (-δ) δ ×ˢ {((x,j),x)} ⊆ p ⁻¹' U := by
    rintro ⟨t,q⟩ ⟨_,(he : q = ((x,j),x))⟩
    subst q
    simpa [p,launch,point] using hx
  obtain ⟨I,V,_,hv,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (ho.preimage hp) hi
  filter_upwards [hv.mem_nhds (h₂ (mem_singleton _))] with q hq
  exact fun s hs => h₃ (show (s,q) ∈ I ×ˢ V from ⟨h₁ (Ioo_subset_Icc_self hs),hq⟩)

theorem model {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {j : Frame}
    (h : Patch m U) (hx : x ∈ U) (hj : j.1 ∈ U) :
    ∃ H : Query → Frame, ∀ᶠ q in 𝓝 ((x,j),x),
      ContDiffAt ℝ ∞ H q ∧ ∀ G, Preserves m U G → q.1.2 = jet G q.1.1 → H q = jet G q.2 := by
  have d := system h
  have hi : ((x,0),j) ∈ allowed U := ⟨hx,hj⟩
  obtain ⟨φ,δ,r,hδ,hr,_,hm,h₀,hd,_,_,hc⟩ :=
    exists_autonomous_smooth_flow (by simp) le_rfl d.ho d.hv hi
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  have ht : a ∈ Ioo (-δ) δ := ⟨by linarith,half_lt_self hδ⟩
  have hs : ContDiff ℝ ∞ (launch a) := by unfold launch; fun_prop
  have he : launch a ((x,j),x) = ((x,0),j) := by simp [launch]
  have hb : ContinuousAt (launch a) ((x,j),x) := hs.continuous.continuousAt
  have hp := hb (Metric.ball_mem_nhds _ hr)
  rw [he] at hp
  refine ⟨fun q => (φ a (launch a q)).2,?_⟩
  filter_upwards [hp,segment h.ho hx δ j] with q hq hseg
  have hq' : launch a q ∈ Metric.ball ((x,0),j) r := hq
  have H := hc.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
    (show (a,launch a q) ∈ Ioo (-δ) δ ×ˢ Metric.ball ((x,0),j) r from ⟨ht,hq'⟩))
  have hu : ContDiffAt ℝ ∞ (fun y => (a,launch a y)) q := contDiffAt_const.prodMk hs.contDiffAt
  have hc' := H.comp q hu
  refine ⟨hc'.snd,fun G hg hj' => ?_⟩
  let v := (launch a q).1.2
  have heq : point q.1.1 v a = q.2 := by
    change q.1.1 + a • (a⁻¹ • (q.2-q.1.1)) = q.2
    rw [smul_inv_smul₀ ha.ne',add_sub_cancel]
  have hf : Flow.solution (equation m) (allowed U) (fun t => φ t (launch a q)) (Ioo (-δ) δ) :=
    fun _ hs => ⟨hd hs hq',hm hs hq'⟩
  have hz : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hv := d.unique hz hf (jet_path h hg q.1.1 v hseg) (by
    rw [h₀ hq']
    simp only [v,launch,point,zero_smul,add_zero,hj']) ht
  rw [← heq]
  exact congrArg Prod.snd hv

end Returns

end TruthMines.Results.MyersPerryRigidity

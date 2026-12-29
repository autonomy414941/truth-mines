module
public import TruthMines.Results.MyersPerryRigidity.RadialLabels
public import TruthMines.Results.MyersPerryRigidity.FlowIsometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Solve the geodesic spray from radial initial velocities on a full band. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
namespace Congruence

def force (m : Sym2Field5) (x v : Vec5) : Vec5 :=
  coords.symm fun i => -∑ j, v j * (∑ k, christoffel5 m x i j k * v k)

def spray (m : Sym2Field5) (p : Vec5 × Vec5) := (p.2,force m p.1 p.2)

variable {m : Sym2Field5} {U : Set Vec5} {R a : ℝ}

theorem invariant_spray (h : Patch m U) (ht : TimeInvariant U m)
    (hs : ∀ t, MapsTo (translate t) U U) :
    Flow.Invariant (spray m) (U ×ˢ univ) := by
  refine ⟨⟨h.ho.prod isOpen_univ,contDiffOn_snd.prodMk ?_⟩,
    fun s _ hp => ⟨hs s hp.1,mem_univ _⟩,?_⟩
  · have hv (i : I) : ContDiffOn ℝ ∞ (fun p : Vec5 × Vec5 => p.2 i) (U ×ˢ univ) :=
      ((proj5CLM i).contDiff.comp contDiff_snd).contDiffOn
    apply coords.symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro i
    exact (ContDiffOn.sum (fun j _ => (hv j).mul (ContDiffOn.sum fun k _ =>
      ((contDiffOn_christoffel5 h.ho h.hg h.hd i j k).comp contDiffOn_fst
        (fun _ hp => hp.1)).mul (hv k)))).neg
  · intro p hp t
    simp only [spray,Flow.shiftPhase,force,ht.gamma h.ho _ hp.1 t]

structure Launch (m : Sym2Field5) (R : ℝ) where
  width : ℝ
  pos : 0 < width
  small : width < R
  path : ℝ × Vec5 → Vec5 × Vec5
  smooth : ContDiffOn ℝ ∞ path (Ioo (-width) width ×ˢ zone R width)
  starts : ∀ x ∈ zone R width, path (0,x) = (x,ray x)
  ode : ∀ x ∈ zone R width, ∀ s ∈ Ioo (-width) width,
    HasDerivAt (fun t => path (t,x)) (spray m (path (s,x))) s
  time : ∀ s x t, path (s,translate t x) = Flow.shiftPhase t (path (s,x))

theorem launch {g : MetricField} {G : Set E} (h : StationaryVacuum g G) (hR : 1 < R) :
    Nonempty (Launch (g ∘ coords) R) := by
  let J := fun x => (x,ray x)
  have hR₀ := zero_lt_one.trans hR
  have hr : Section.level R ⊆ Ref.domain :=
    fun _ hx => hR₀.trans_eq hx.2.symm
  have hin := invariant_spray (region_patch h) (TimeInvariant.metric h inter_subset_left)
    (translate_mem h)
  have hj : ContDiffOn ℝ ∞ J Ref.domain := contDiffOn_id.prodMk smooth_ray
  have hk := (Section.compact_level R).image_of_continuousOn (hj.continuousOn.mono hr)
  have hi : J '' Section.level R ⊆ region G ×ˢ (univ : Set Vec5) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨h.covers _ (hR.trans_eq hx.2.symm).le,hr hx⟩,mem_univ _⟩
  obtain ⟨a,W,ha,ho,hw,⟨D⟩⟩ := hin.near hk hi
  obtain ⟨b,hb,hv⟩ := Radial.contains
    (hj.continuousOn.isOpen_inter_preimage Ref.open_ref ho)
    (R := R) (fun x hx => ⟨hr hx,hw (mem_image_of_mem J hx)⟩)
  let c := min (min a b) (R/2)
  have hc : 0 < c := lt_min (lt_min ha hb) (half_pos hR₀)
  have hr' : c < R := (min_le_right _ _).trans_lt (half_lt_self hR₀)
  have ht : Ioo (-c) c ⊆ Ioo (-a) a := by
    have h₀ : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    exact Ioo_subset_Ioo (neg_le_neg h₀) h₀
  have hm : MapsTo J (zone R c) (Flow.resetPhase ⁻¹' W) := by
    intro x hx
    have he : Flow.resetPhase (J x) = J (zeroTime x) := by
      simp only [Flow.resetPhase,J,zeroTime,ray_shift]
    rw [mem_preimage,he]
    exact (hv x (Radial.sub ((min_le_left _ _).trans (min_le_right _ _)) hx)).2
  refine ⟨⟨c,hc,hr',fun q => D.flow q.1 (J q.2),?_,fun _ hx => D.initial _ (hm hx),
    fun _ hx s hs => (D.ode _ (hm hx) s (ht hs)).1,?_⟩⟩
  · exact D.smooth.comp (contDiffOn_fst.prodMk ((hj.mono (shrink hr')).comp contDiffOn_snd
      (fun _ hz => hz.2))) (fun _ hz => ⟨ht hz.1,hm hz.2⟩)
  · intro s x t
    have he : J (translate t x) = Flow.shiftPhase t (J x) := by simp [J,Flow.shiftPhase,ray_shift]
    simp only [he,D.equivariant]

end Congruence

end TruthMines.Results.MyersPerryRigidity

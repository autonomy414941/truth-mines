module
public import TruthMines.Results.MyersPerryRigidity.FlowDifferential
import Mathlib.Tactic.Linarith

/-! Uniform local trajectories on compact sets from the shared smooth
flow theorem. Only uniqueness on overlapping open intervals is needed. -/

@[expose] public noncomputable section
open TruthMines.Core.Analysis.ODE
open scoped ContDiff
open Set Filter Topology
namespace TruthMines.Results.MyersPerryRigidity.Flow

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : X → X} {U K : Set X} {x : X} {a b t t₀ : ℝ}

structure System (V : X → X) (U : Set X) : Prop where
  ho : IsOpen U
  hv : ContDiffOn ℝ ∞ V U

def solution (V : X → X) (U : Set X) (f : ℝ → X) (I : Set ℝ) :=
  ∀ s ∈ I, HasDerivAt f (V (f s)) s ∧ f s ∈ U

theorem System.unique (d : System V U) {f g : ℝ → X} (ht : t₀ ∈ Ioo a b)
    (hf : solution V U f (Ioo a b)) (hg : solution V U g (Ioo a b)) (he : f t₀ = g t₀) :
    EqOn f g (Ioo a b) := by
  have h : ContDiffOn ℝ 1 (V ∘ Prod.snd) ((univ : Set ℝ) ×ˢ U) :=
    (d.hv.of_le (by simp)).comp contDiffOn_snd (fun _ hx => hx.2)
  exact eqOn_of_hasDerivAt_Ioo (isOpen_univ.prod d.ho) h ht
    (fun s hs => ⟨(hf s hs).1,mem_univ _,(hf s hs).2⟩)
    (fun s hs => ⟨(hg s hs).1,mem_univ _,(hg s hs).2⟩) he

def reaches (V : X → X) (U : Set X) (x : X) (t : ℝ) (y : X) : Prop :=
  ∃ (r : ℝ) (f : ℝ → X), |t| < r ∧ solution V U f (Ioo (-r) r) ∧ f 0 = x ∧ f t = y

def run (V : X → X) (U : Set X) (t : ℝ) (x : X) : X := by
  classical
  exact if h : ∃ y, reaches V U x t y then h.choose else x

theorem System.value (d : System V U) {r : ℝ} {f : ℝ → X} (ht : t ∈ Ioo (-r) r)
    (hf : solution V U f (Ioo (-r) r)) (he : f 0 = x) : run V U t x = f t := by
  have hn : ∃ y, reaches V U x t y := ⟨_,r,f,abs_lt.mpr ht,hf,he,rfl⟩
  obtain ⟨s,g,hs,hg,hg₀,hgt⟩ := hn.choose_spec
  have hm : |t| < min r s := lt_min (abs_lt.mpr ht) hs
  have hp := (abs_nonneg _).trans_lt hm
  have hv : (0:ℝ) ∈ Ioo (-(min r s)) (min r s) := ⟨neg_lt_zero.mpr hp,hp⟩
  rw [run,dite_eq_left hn,← hgt]
  apply d.unique hv _ _ (hg₀.trans he.symm) (abs_lt.mp hm)
  · exact fun z hz => hg _ (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _))
      (min_le_right _ _) hz)
  · exact fun z hz => hf _ (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
      (min_le_left _ _) hz)

def good (V : X → X) (U : Set X) : Set (ℝ × X) :=
  {q | q.2 ∈ U ∧ run V U 0 q.2 = q.2 ∧ run V U q.1 q.2 ∈ U ∧
    HasDerivAt (fun t => run V U t q.2) (V (run V U q.1 q.2)) q.1 ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × X => run V U z.1 z.2) q}

variable [CompleteSpace X]

theorem System.local_box (d : System V U) (hx : x ∈ U) :
    (0,x) ∈ interior (good V U) := by
  obtain ⟨φ,r,ρ,hr,hρ,hi,hm,hz,hd,_,_,hs⟩ :=
    exists_autonomous_smooth_flow (by simp) le_rfl d.ho d.hv hx
  let B := Metric.ball x ρ
  let I := Ioo (-r) r
  have ho : IsOpen (I ×ˢ B) := isOpen_Ioo.prod Metric.isOpen_ball
  have he {t : ℝ} {y : X} (ht : t ∈ I) (hy : y ∈ B) :
      run V U t y = φ t y :=
    d.value (f := fun s => φ s y) ht (fun s h => ⟨hd h hy,hm h hy⟩) (hz hy)
  have h₀ : (0:ℝ) ∈ I := ⟨neg_lt_zero.mpr hr,hr⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ho.mem_nhds (show (0,x) ∈ I ×ˢ B from ⟨h₀,Metric.mem_ball_self hρ⟩)] with q hq
  refine ⟨hi hq.2,(he h₀ hq.2).trans (hz hq.2),(he hq.1 hq.2).symm ▸ hm hq.1 hq.2,?_,?_⟩
  · have hh := hd hq.1 hq.2
    rw [← he hq.1 hq.2] at hh
    exact hh.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hq.1] with t ht
      exact he ht hq.2)
  · exact (hs.contDiffAt (ho.mem_nhds hq)).congr_of_eventuallyEq (by
      filter_upwards [ho.mem_nhds hq] with z hz
      exact he hz.1 hz.2)

theorem System.uniform (d : System V U) (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ (δ : ℝ) (W : Set X), 0 < δ ∧ IsOpen W ∧ K ⊆ W ∧
      Ioo (-δ) δ ×ˢ W ⊆ good V U := by
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior (good V U) := by
    rintro ⟨_,y⟩ ⟨(rfl : _ = (0:ℝ)),hy⟩
    exact d.local_box (hi hy)
  obtain ⟨J,W,hJ,hW,hj,hw,h⟩ := generalized_tube_lemma isCompact_singleton hk
    isOpen_interior hsub
  obtain ⟨δ,hδ,ht⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hj (mem_singleton 0)))
  refine ⟨δ,W,hδ,hW,hw,fun q hq => interior_subset (h ⟨ht ?_,hq.2⟩)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact abs_lt.mpr hq.1

end TruthMines.Results.MyersPerryRigidity.Flow

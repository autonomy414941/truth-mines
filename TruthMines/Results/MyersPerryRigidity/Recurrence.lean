module
public import TruthMines.Results.MyersPerryRigidity.FrameBound
public import TruthMines.Results.MyersPerryRigidity.FrameAction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compactness of pairs of frames gives approximate returns on the time cover. -/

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

variable {D : Tube} {K : Set Vec5} {F G : ℕ → VecField5} {x : Vec5}

abbrev Data := Frame × Frame

def query (u : Data × Data) : Query :=
  ((u.1.1.1,u.1.2),u.2.1.1)

def combine (H : Query → Frame) (u : Data × Data) : Frame :=
  ((H (query u)).1,(H (query u)).2.comp u.2.1.2)

theorem recurrence (hk : IsCompact K) (hi : K ⊆ D.region) (hx : x ∈ K)
    (hf : ∀ n, Motion D (F n)) (hg : ∀ n, Motion D (G n))
    (hm : ∀ n, F n x ∈ K) (hinv : ∀ n, EqOn (G n ∘ F n) id D.region) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => jet (G (φ n) ∘ F (φ (n+1))) x) atTop (𝓝 (base x)) := by
  have hm' (n) : G n (F n x) ∈ K := by
    rw [show G n (F n x) = x from hinv n (hi hx)]
    exact hx
  obtain ⟨j,φ,hφ,h₁,h₂,hl⟩ := compact_samples hk hi hx hf hg hm hm'
  obtain ⟨H,hH⟩ := model D.regular h₁ (j := j.2) h₂
  have hc : ContinuousAt H (query (j,j)) := hH.self_of_nhds.1.continuousAt
  have hq : Continuous query := by unfold query; fun_prop
  have hc' : ContinuousAt (combine H) (j,j) := by
    have hd := hc.comp hq.continuousAt
    exact hd.fst.prodMk (hd.snd.clm_comp (by fun_prop))
  let a := fun n => sample (F (φ n)) (G (φ n)) x
  have hr (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
      Tendsto (fun n => jet (G (φ n) ∘ F (φ (ψ n))) x) atTop (𝓝 (combine H (j,j))) := by
    have ha : Tendsto (fun n => (a n,a (ψ n))) atTop (𝓝 (j,j)) :=
      hl.prodMk_nhds (hl.comp hψ)
    have hb := (hq.continuousAt.tendsto.comp ha).eventually hH
    apply (hc'.tendsto.comp ha).congr'
    filter_upwards [hb] with n hn
    have he : H (query (a n,a (ψ n))) = jet (G (φ n)) (F (φ (ψ n)) x) :=
      hn.2 _ (hg (φ n)).toPreserves rfl
    rw [Function.comp_apply,combine,he]
    exact move_comp ((hg _).diff ((hf _).maps (hi hx))) ((hf _).diff (hi hx))
  have he : Tendsto (fun n => jet (G (φ n) ∘ F (φ n)) x) atTop (𝓝 (base x)) := by
    apply (tendsto_const_nhds (x := base x)).congr'
    refine Eventually.of_forall fun n => ?_
    have hd := (hinv (φ n)).eventuallyEq_of_mem (D.open_region.mem_nhds (hi hx))
    exact (Prod.ext (hinv (φ n) (hi hx)) (hd.fderiv_eq.trans fderiv_id)).symm
  have hz : base x = combine H (j,j) := tendsto_nhds_unique he (hr id tendsto_id)
  rw [hz]
  exact ⟨φ,hφ,hr (fun n => n+1) (tendsto_add_atTop_nat 1)⟩

end Returns

end TruthMines.Results.MyersPerryRigidity

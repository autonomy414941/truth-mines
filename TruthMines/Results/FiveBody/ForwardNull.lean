module

public import TruthMines.Results.FiveBody.VisitScale

/-!
# The exceptional initial data for forward motion have measure zero

This completes the proof for arbitrary positive masses. All power scales
and costs are chosen inside the argument, independently of the trajectories.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {A B U E N G K F : ℝ}

section
variable [DecidableEq ι]

theorem coverage_eventually (hp : Parameters hm A B U)
    (hg : 2*(2*A+6) ≤ G) (hg' : A/2 ≤ G) (hn : MatchedCap hm B U G N)
    (hi : ImpactCap hm E G N K) (hf : DirectCap hm E U G N F)
    (hs : ∀ p, SlabCap hm p E U K F) :
    ∀ᶠ n in atTop, Pointwise hm A B U E N K ((scale n)^2000) ((scale n)^800)
      ((scale n)^1500) ((scale n)^7) (cost hm F ((scale n)^2000) n) := by
  filter_upwards [scale_top.eventually (visit_scale hp hn hi),
    scale_top.eventually (eventually_ge_atTop (2^30*F^100)),
    scale_top.eventually (eventually_gt_atTop (2*E))] with n hv hf' he
  have h : Large F (scale n) := ⟨by linarith [hf.fixed],hf'⟩
  have hh : scale n ≤ (scale n)^800 := by simpa using h.power (by decide : 1 ≤ 800)
  refine ⟨hv,he.trans_le hh,?_⟩
  intro T q u ht hz hst p t htime
  have s := hst.sample hp hz ht.2 (one_le_pow₀ h.base) htime
  exact ⟨s.slabs h (hs p),s.hard_covered h hn hf hg' hi.small N,
    s.triple_covered h hn hf hg hn.positive hi.triple hi.exclude⟩

end

/-- Among all collision-free initial positions and velocities of five
three-dimensional bodies of arbitrary prescribed positive masses, the
data admitting no global forward classical solution form a null set. -/
theorem five_body_forward (e : Fin 5 ≃ ι) (hm : ∀ i, 0 < M i) :
    volume (Failure M) = 0 := by
  classical
  obtain ⟨A,B,U,hp⟩ := parameters_exist hm
  apply global_of_pointwise e hp
  intro E _
  obtain ⟨G,N,K,F,hg,hg',hn,hi,hf,hs⟩ := impact_data hp E
  let v (n : ℕ) := (scale n)^2000
  have hv : ∀ n, 0 < v n := fun n => pow_pos (scale_pos n) _
  have ht : Tendsto v atTop atTop :=
    (tendsto_pow_atTop (by decide : 2000 ≠ 0)).comp scale_top
  refine ⟨N,K,v,fun n => cost hm F (v n) n,hv,ht,fun n => meas_cost hm F _ _,
    cost_decay hm (by linarith [hf.fixed]) hv,?_⟩
  filter_upwards [coverage_eventually hp hg hg' hn hi hf hs] with n hh
  exact ⟨_,_,_,hh⟩

end TruthMines.FiveBody

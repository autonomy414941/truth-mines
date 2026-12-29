module

public import TruthMines.Results.FiveBody.HardTripleCoverage

/-!
# Global Almost-Everywhere Motion of Five Bodies

Forward null exceptional set, velocity reversal, two-sided splicing, and the headline theorem `almost_everywhere_global`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## The exceptional initial data for forward motion have measure zero

This completes the proof for arbitrary positive masses. All power scales
and costs are chosen inside the argument, independently of the trajectories.
-/

section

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

end

/-!
## Forward existence for almost every state in both time directions

Initial collisions are proper linear subspaces. Velocity negation
preserves the full position-velocity volume.
-/

section

open scoped PhaseChange
set_option synthInstance.maxSize 1024

variable {ι : Type*} [Fintype ι] {M : ι → ℝ}

lemma initial_distinct (i j : ι) (hij : i ≠ j) :
    ∀ᵐ z : FullPhase ι, z.1 i ≠ z.1 j := by
  classical
  let L : Submodule ℝ (FullPhase ι) :=
    { carrier := {z | z.1 i = z.1 j}
      add_mem' := fun {x y} hx hy =>
        show x.1 i + y.1 i = x.1 j + y.1 j from congrArg₂ (· + ·) hx hy
      zero_mem' := rfl
      smul_mem' := fun c {x} hx =>
        show c • x.1 i = c • x.1 j from congrArg (c • ·) hx }
  have hn : L ≠ ⊤ := by
    obtain ⟨x,hx⟩ := exists_ne (0 : Space)
    let z : FullPhase ι := (fun a => if a = i then x else 0,0)
    intro he
    have hh : z ∈ L := by rw [he]; trivial
    change z.1 i = z.1 j at hh
    exact hx (by simpa [z,hij.symm] using hh)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume L hn

lemma initial_injective : ∀ᵐ z : FullPhase ι, Function.Injective z.1 := by
  have hh : ∀ᵐ z : FullPhase ι, ∀ i j, i ≠ j → z.1 i ≠ z.1 j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (initial_distinct i j hij).mono fun _ hz _ => hz
  filter_upwards [hh] with z hz
  exact fun i j he => Classical.byContradiction fun hn => hz i j hn he

lemma forward_ae (e : Fin 5 ≃ ι) (hm : ∀ i, 0 < M i) :
    ∀ᵐ z : FullPhase ι, Forward M z := by
  have hh : ∀ᵐ z : FullPhase ι, z ∉ Failure M := by
    rw [ae_iff]
    simp only [not_not,ofPred_mem_eq]
    exact five_body_forward e hm
  filter_upwards [hh,initial_injective] with z hz hi
  exact of_not_not fun hn => hz ⟨hi,hn⟩

lemma both_ae (e : Fin 5 ≃ ι) (hm : ∀ i, 0 < M i) :
    ∀ᵐ z : FullPhase ι, Forward M z ∧ Forward M (z.1,-z.2) := by
  have hh : MeasurePreserving (Prod.map (id : Config ι → Config ι) (Neg.neg : Config ι → Config ι))
      volume volume := (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have he := forward_ae e hm
  exact he.and (hh.quasiMeasurePreserving.ae he)

end

/-!
## Joining the future to the time-reversed past
-/

section

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {q u x y : ℝ → Config ι}

lemma Regular.reverse (h : Regular M q u (Ici 0)) :
    Regular M (fun t => q (-t)) (fun t => -u (-t)) (Iic 0) := by
  constructor
  · intro t ht
    have he := (h.position (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))).scomp t (hasDerivAt_id' t).neg
    simp only [neg_smul,one_smul] at he
    exact he
  · intro t ht
    have he := ((h.velocity (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))).scomp t (hasDerivAt_id' t).neg).neg
    simp only [neg_smul,one_smul,neg_neg] at he
    exact he
  · exact fun t ht => h.free (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))

lemma Regular.join_zero (h : Regular M q u (Iic 0)) (h' : Regular M x y (Ici 0))
    (he : (q 0,u 0) = (x 0,y 0)) :
    Regular M (splice 0 q x) (splice 0 u y) univ := by
  obtain ⟨hq,hu⟩ := Prod.mk.inj he
  have hr {f g : ℝ → Config ι} (hh : f 0 = g 0) {s : ℝ} (hs : 0 ≤ s) :
      splice 0 f g s = g s := by
    rcases hs.eq_or_lt with he|ht
    · subst s
      exact (ite_eq_left le_rfl).trans hh
    · exact ite_eq_right ht.not_ge
  constructor
  · intro s _
    apply splice_deriv hq
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.position s ht
    · intro ht
      rw [hr hu ht]
      exact h'.position s ht
  · intro s _
    apply splice_deriv hu
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.velocity s ht
    · intro ht
      rw [hr hq ht]
      exact h'.velocity s ht
  · intro s _
    rcases le_total s 0 with ht|ht
    · rw [splice,ite_eq_left ht]
      exact h.free s ht
    · rw [hr hq ht]
      exact h'.free s ht

theorem two_sided (e : Fin 5 ≃ ι) (hm : ∀ i, 0 < M i) :
    ∀ᵐ z : FullPhase ι, ∃ q u : ℝ → Config ι, (q 0,u 0) = z ∧ Regular M q u univ := by
  filter_upwards [both_ae e hm] with z hz
  obtain ⟨⟨x,y,hxy,hr⟩,q,u,hqu,hl⟩ := hz
  obtain ⟨hq,hu⟩ := Prod.mk.inj hqu
  have he : (q (-0),-u (-0)) = z := by simp [hq,hu]
  refine ⟨_,_,?_,hl.reverse.join_zero hr (he.trans hxy.symm)⟩
  simpa only [splice,ite_true,le_refl] using he

end

/-!
## Almost-everywhere global motion for five Newtonian bodies

For every choice of positive masses, for Lebesgue almost every initial
position and velocity in three dimensions, a collision-free classical
solution exists for all real times. The gravitational constant is one.
-/

/-- The five-body case of almost-sure global Newtonian motion (AIM 131).
The initial state is in the full 30-dimensional phase space. -/
theorem almost_everywhere_global (m : Fin 5 → ℝ) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : (Fin 5 → EuclideanSpace ℝ (Fin 3)) × (Fin 5 → EuclideanSpace ℝ (Fin 3)),
      ∃ q u : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3), (q 0, u 0) = z ∧
        ∀ t : ℝ, Function.Injective (q t) ∧ ∀ i,
          HasDerivAt (fun s => q s i) (u t i) t ∧
          HasDerivAt (fun s => u s i)
            (∑ j ∈ Finset.univ.erase i, (m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i)) t := by
  filter_upwards [two_sided (Equiv.refl (Fin 5)) hm] with z hz
  obtain ⟨q,u,h₀,h⟩ := hz
  refine ⟨q,u,h₀,fun t => ⟨h.free t (mem_univ t),fun i =>
    ⟨hasDerivAt_pi.mp (h.position t (mem_univ t)) i,?_⟩⟩⟩
  have he : force m (q t) i =
      ∑ j ∈ Finset.univ.erase i, (m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i) := by
    rw [force,field,Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp [grav,smul_smul,div_eq_mul_inv]
  rw [← he]
  exact hasDerivAt_pi.mp (h.velocity t (mem_univ t)) i

end TruthMines.FiveBody

module

public import TruthMines.Results.MomentSlicing.Truncation

/-!
# Extend compact dual potentials and control the truncation error
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} {L : ℝ}

lemma extend (hL : 0 < L) (p : Potentials (Disk d) (power 1)) :
    ∃ (a : Probe d) (c : ℝ), ∀ z : Disk d,
      L * p.left z ≤ a.f (L • z.val) + c ∧
        L * p.right z ≤ -(a.f (L • z.val) + c) := by
  let G (x : Space d) (z : Disk d) := dist x (L • z.val) - L * p.right z
  have he (x : Space d) : ∃ z, ∀ b, G x z ≤ G x b := by
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn (disk_nonempty d)
      (show Continuous (G x) by unfold G; fun_prop).continuousOn
    exact ⟨z,fun b => hz (mem_univ b)⟩
  choose z hz using he
  let F (x : Space d) := G x (z x)
  have hl (x y : Space d) : F x - F y ≤ dist x y := by
    refine (sub_le_sub (hz x (z y)) (le_refl (F y))).trans ?_
    unfold F
    simp only [G,sub_sub_sub_cancel_right]
    exact sub_le_iff_le_add.mpr (dist_triangle ..)
  let a : Probe d := {
    f := fun x => F x - F 0
    zero := sub_self _
    lip := fun x y => by
      rw [sub_sub_sub_cancel_right,abs_le]
      exact ⟨by linarith [hl y x,dist_comm x y],hl x y⟩ }
  refine ⟨a,F 0,fun b => ?_⟩
  simp only [a,sub_add_cancel]
  constructor
  · have h := p.feasible b (z (L • b.val))
    change _ ≤ dist _ _ ^ 1 at h
    rw [pow_one] at h
    unfold F G
    rw [le_sub_iff_add_le,← mul_add,dist_smul₀,Real.norm_of_nonneg hL.le]
    exact mul_le_mul_of_nonneg_left h hL.le
  · have e := hz (L • b.val) b
    unfold F
    simp only [G,dist_self,zero_sub] at e ⊢
    linarith

variable [NeZero d] (V : Submodule ℝ (Space d))

lemma clipped_error (hL : 0 < L) (a : Probe d) (g : Orth d) (x : Space d) :
    |a.f (L • (proj V g (clip L x)).val) - a.f (project V g x)| ≤ excess L x := by
  have he : L • (proj V g (clip L x)).val = project V g (L • (clip L x).val) := by
    simp only [proj,project,map_smul]
  rw [he,excess]
  split
  next h => rw [unclip h,sub_self,abs_zero]
  next h =>
    refine (a.lip ..).trans ((dist_le_norm_add_norm ..).trans ?_)
    refine (add_le_add (project_bound ..) (project_bound ..)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hL.le]
    linarith [mul_le_of_le_one_right hL.le (disk_bound (clip L x))]

variable {μ : Measure (Space d)} [IsProbabilityMeasure μ]

lemma clipped_mean (hμ : First μ) (hL : 0 < L) (a : Probe d) (g : Orth d) :
    |(∫ z, a.f (L • (proj V g z).val) ∂trunc μ L) - mean μ V a g| ≤ loss μ L := by
  have hc : Continuous (fun z => a.f (L • (proj V g z).val)) := by fun_prop
  have hi := ((integrable_map_measure hc.aestronglyMeasurable
    (clip_measurable L).aemeasurable).mp (compact_int (μ := trunc μ L) hc))
  change Integrable (fun x => a.f (L • (proj V g (clip L x)).val)) μ at hi
  rw [trunc_integral μ L hc,mean,← integral_sub hi (hμ.probe V a g)]
  exact (abs_integral_le_integral_abs ..).trans
    (integral_mono (hi.sub (hμ.probe V a g)).abs (first_excess_int hμ L) (clipped_error V hL a g))

variable {ν : Measure (Space d)} [IsProbabilityMeasure ν]

lemma trunc_projected (hμ : First μ) (hν : First ν) (hL : 0 < L) (g : Orth d) :
    L * projected (trunc μ L) (trunc ν L) V g ≤
      direction μ ν V g + (loss μ L + loss ν L) := by
  rw [← le_div_iff₀' hL]
  apply ciSup_le
  intro p
  rw [le_div_iff₀' hL]
  obtain ⟨a,c,ha⟩ := extend hL p
  let f (z : Disk d) := a.f (L • (proj V g z).val)
  have hc : Continuous f := by unfold f; fun_prop
  have h (z : Disk d) := ha (proj V g z)
  have hm := integral_mono (μ := trunc μ L)
    (compact_int (f := fun z => L * p.left (proj V g z)) (by fun_prop))
    (compact_int (f := fun z => f z + c) (by fun_prop)) (fun z => (h z).1)
  have hn := integral_mono (μ := trunc ν L)
    (compact_int (f := fun z => L * p.right (proj V g z)) (by fun_prop))
    (compact_int (f := fun z => -(f z + c)) (by fun_prop)) (fun z => (h z).2)
  rw [integral_neg] at hn
  rw [integral_const_mul,integral_add (compact_int hc) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hm hn
  have he : mean μ V a g - mean ν V a g ≤ direction μ ν V g :=
    le_ciSup (pair_bdd V hμ hν g) a
  unfold payoff
  unfold f at hm hn
  linarith [(abs_le.mp (clipped_mean V hμ hL a g)).2, (abs_le.mp (clipped_mean V hν hL a g)).1]

theorem trunc_sliced (hμ : First μ) (hν : First ν) (hL : 0 < L) :
    L * sliced (trunc μ L) (trunc ν L) V ≤ average μ ν V + (loss μ L + loss ν L) := by
  have he := integral_mono ((projected_int (trunc μ L) (trunc ν L) V).const_mul L)
    ((direction_int V hμ hν).add (integrable_const _)) (trunc_projected V hμ hν hL)
  simpa only [Pi.add_apply,integral_const_mul,integral_add (direction_int V hμ hν) (integrable_const _),
    integral_const,probReal_univ,one_smul] using! he

end TruthMines.MomentSlicing

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic.NormNum

/-!
# Smoothness of Nemytskii composition operators on path spaces

For a compact topological space `I`, real normed spaces `E` and `F`, and an open set `U ⊆ E`,
the composition operator `γ ↦ f ∘ γ` sends the open set `pathOpen I U ⊆ C(I, E)` into `C(I, F)`
and inherits `C^n` regularity for every `n ≤ ∞`. This file also bundles the continuous linear
operators used to formulate the rescaled Picard integral equation as an implicit equation on
`C([-1, 1], E)`.
-/

@[expose] public section

open Filter Set Metric
open scoped ContDiff Topology

noncomputable section

namespace TruthMines.Core.Analysis.ODE

set_option autoImplicit false

/-- The compact parameter interval `[-1, 1]` used for time-rescaled ODE trajectories. -/
abbrev UnitTime : Type := Set.Icc (-1 : ℝ) 1

/-- Paths in `C(I, E)` whose entire image lies in `U`. -/
def pathOpen (I : Type*) [TopologicalSpace I] {E : Type*} [NormedAddCommGroup E]
    (U : Set E) : Set C(I, E) :=
  {γ | ∀ s, γ s ∈ U}

/-- For compact `I` and open `U`, `pathOpen I U` is open in the sup-norm topology. -/
theorem isOpen_pathOpen {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E : Type*} [NormedAddCommGroup E] {U : Set E} (hU : IsOpen U) :
    IsOpen (pathOpen I U) := by
  rw [Metric.isOpen_iff]
  intro γ hγ
  have hcomp : IsCompact (Set.range γ) := isCompact_range γ.continuous
  have hsub : Set.range γ ⊆ U := by
    rintro _ ⟨s, rfl⟩
    exact hγ s
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, fun η hη s => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨γ s, ⟨s, rfl⟩, ?_⟩
  calc
    dist (η s) (γ s) ≤ dist η γ := ContinuousMap.dist_apply_le_dist s
    _ < δ := hη

/-- The Nemytskii (composition) operator `γ ↦ f ∘ γ` on `C(I, E)`. -/
def nemytskii {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (γ : C(I, E)) : C(I, F) :=
  open scoped Classical in
  if h : Continuous (f ∘ γ) then ⟨f ∘ γ, h⟩ else 0

@[simp]
theorem nemytskii_apply {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {U : Set E} {f : E → F} {γ : C(I, E)}
    (hf : ContinuousOn f U) (hγ : γ ∈ pathOpen I U) (s : I) :
    nemytskii f γ s = f (γ s) := by
  classical
  have hc : Continuous (f ∘ γ) := hf.comp_continuous γ.continuous hγ
  simp [nemytskii, hc]

/-- Continuity of the Nemytskii operator at any path with image in an open domain of continuity. -/
theorem continuousAt_nemytskii {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {U : Set E} {f : E → F} {γ₀ : C(I, E)}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hγ₀ : γ₀ ∈ pathOpen I U) :
    ContinuousAt (nemytskii f) γ₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases hI : Nonempty I
  · have hstep : ∀ s : I, ∃ r : ℝ, 0 < r ∧ ball (γ₀ s) (2 * r) ⊆ U ∧
        ∀ y ∈ ball (γ₀ s) (2 * r), dist (f y) (f (γ₀ s)) < ε / 4 := by
      intro s
      have hc : ContinuousAt f (γ₀ s) := hf.continuousAt (hU.mem_nhds (hγ₀ s))
      have h1 : U ∈ 𝓝 (γ₀ s) := hU.mem_nhds (hγ₀ s)
      have h2 : f ⁻¹' ball (f (γ₀ s)) (ε / 4) ∈ 𝓝 (γ₀ s) :=
        hc.preimage_mem_nhds (ball_mem_nhds _ (by linarith))
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem h1 h2)
      refine ⟨ρ / 2, by linarith, ?_, ?_⟩
      · intro y hy
        exact (hρsub (by simpa [two_mul] using hy)).1
      · intro y hy
        exact (hρsub (by simpa [two_mul] using hy)).2
    choose r hrpos hrU hrf using hstep
    have hcover : (Set.univ : Set I) ⊆ ⋃ s : I, γ₀ ⁻¹' ball (γ₀ s) (r s) := by
      intro s _
      exact mem_iUnion.mpr ⟨s, mem_ball_self (hrpos s)⟩
    have hopen_cov : ∀ s : I, IsOpen (γ₀ ⁻¹' ball (γ₀ s) (r s)) :=
      fun s => isOpen_ball.preimage γ₀.continuous
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen_cov hcover
    have ht_ne : t.Nonempty := by
      obtain ⟨s₀⟩ := hI
      have hs₀ := ht (mem_univ s₀)
      simp only [mem_iUnion] at hs₀
      obtain ⟨s, hs, _⟩ := hs₀
      exact ⟨s, hs⟩
    let δ : ℝ := t.inf' ht_ne r
    have hδpos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr (fun s _ => hrpos s)
    refine ⟨δ, hδpos, fun η hη => ?_⟩
    have hηU : η ∈ pathOpen I U := by
      intro s
      have hs := ht (mem_univ s)
      simp only [mem_iUnion, mem_preimage, mem_ball] at hs
      obtain ⟨i, hi, hdist0⟩ := hs
      apply hrU i
      rw [mem_ball]
      calc
        dist (η s) (γ₀ i) ≤ dist (η s) (γ₀ s) + dist (γ₀ s) (γ₀ i) := dist_triangle _ _ _
        _ < δ + r i := add_lt_add_of_le_of_lt ((ContinuousMap.dist_apply_le_dist s).trans_lt hη |>.le) hdist0
        _ ≤ r i + r i := by gcongr; exact Finset.inf'_le r hi
        _ = 2 * r i := by ring
    have hdist_le : dist (nemytskii f η) (nemytskii f γ₀) ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (by linarith)]
      intro s
      rw [nemytskii_apply hf hηU s, nemytskii_apply hf hγ₀ s]
      have hs := ht (mem_univ s)
      simp only [mem_iUnion, mem_preimage, mem_ball] at hs
      obtain ⟨i, hi, hdist0⟩ := hs
      have h1 : dist (f (γ₀ s)) (f (γ₀ i)) < ε / 4 :=
        hrf i (γ₀ s) (by rw [mem_ball]; linarith [hrpos i])
      have h2 : dist (f (η s)) (f (γ₀ i)) < ε / 4 := by
        apply hrf i (η s)
        rw [mem_ball]
        calc
          dist (η s) (γ₀ i) ≤ dist (η s) (γ₀ s) + dist (γ₀ s) (γ₀ i) := dist_triangle _ _ _
          _ < δ + r i := add_lt_add_of_le_of_lt ((ContinuousMap.dist_apply_le_dist s).trans_lt hη |>.le) hdist0
          _ ≤ r i + r i := by gcongr; exact Finset.inf'_le r hi
          _ = 2 * r i := by ring
      calc
        dist (f (η s)) (f (γ₀ s)) ≤ dist (f (η s)) (f (γ₀ i)) + dist (f (γ₀ i)) (f (γ₀ s)) :=
          dist_triangle _ _ _
        _ = dist (f (η s)) (f (γ₀ i)) + dist (f (γ₀ s)) (f (γ₀ i)) := by rw [dist_comm (f (γ₀ i))]
        _ ≤ ε / 4 + ε / 4 := by linarith
        _ = ε / 2 := by ring
    linarith
  · rw [not_nonempty_iff] at hI
    refine ⟨1, one_pos, fun η _ => ?_⟩
    have heq : nemytskii f η = nemytskii f γ₀ := by ext s; exact (IsEmpty.false s).elim
    simpa [heq] using hε

/-- Pointwise evaluation of a continuous family of linear maps on a continuous path. -/
def nemytskiiApplyInner {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : C(I, E →L[ℝ] F)) : C(I, E) →L[ℝ] C(I, F) :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        ⟨fun s => A s (h s),
          isBoundedBilinearMap_apply.continuous.comp (A.continuous.prodMk h.continuous)⟩
      map_add' := fun h₁ h₂ => by ext s; exact (A s).map_add (h₁ s) (h₂ s)
      map_smul' := fun c h => by ext s; exact (A s).map_smul c (h s) }
    ‖A‖
    (fun h =>
      (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr fun s =>
        calc
          ‖A s (h s)‖ ≤ ‖A s‖ * ‖h s‖ := ContinuousLinearMap.le_opNorm (A s) (h s)
          _ ≤ ‖A‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A s)
              (ContinuousMap.norm_coe_le_norm h s) (norm_nonneg (h s)) (norm_nonneg A))

def nemytskiiApplyCLM (I : Type*) [TopologicalSpace I] [CompactSpace I]
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(I, E →L[ℝ] F) →L[ℝ] (C(I, E) →L[ℝ] C(I, F)) :=
  { toFun := fun A => nemytskiiApplyInner A
    map_add' := fun _ _ => by ext h s; rfl
    map_smul' := fun _ _ => by ext h s; rfl
    cont := by
      have hL : LipschitzWith 1 (fun A : C(I, E →L[ℝ] F) => nemytskiiApplyInner A) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro A B
        rw [NNReal.coe_one, one_mul, dist_eq_norm, show dist A B = ‖A - B‖ from dist_eq_norm A B]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A - B)) fun h => ?_
        exact (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg (A - B)) (norm_nonneg h))).mpr fun s => by
          change ‖(A - B) s (h s)‖ ≤ ‖A - B‖ * ‖h‖
          calc
            ‖(A - B) s (h s)‖ ≤ ‖(A - B) s‖ * ‖h s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖A - B‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm (A - B) s)
                (ContinuousMap.norm_coe_le_norm h s) (norm_nonneg (h s)) (norm_nonneg (A - B))
      exact hL.continuous }

@[simp]
theorem nemytskiiApplyCLM_apply {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : C(I, E →L[ℝ] F)) (h : C(I, E)) (s : I) :
    nemytskiiApplyCLM I E F A h s = A s (h s) := rfl

/-- Fréchet derivative of the Nemytskii operator for a `C¹` map on an open set. -/
theorem hasFDerivAt_nemytskii {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {γ₀ : C(I, E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hγ₀ : γ₀ ∈ pathOpen I U) :
    HasFDerivAt (nemytskii f)
      (nemytskiiApplyCLM I E F (nemytskii (fderiv ℝ f) γ₀)) γ₀ := by
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hfd_cont : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp (isOpen_pathOpen hU) γ₀ hγ₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont_fd : ContinuousAt (nemytskii (fderiv ℝ f)) γ₀ :=
    continuousAt_nemytskii hU hfd_cont hγ₀
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_fd ε hε
  let δ : ℝ := min r δ₀
  have hδpos : 0 < δ := lt_min hrpos hδ₀pos
  filter_upwards [ball_mem_nhds (0 : C(I, E)) hδpos] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [mem_ball_zero_iff] using hh
  have hηU : γ₀ + h ∈ pathOpen I U :=
    hrsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh_norm.trans_le (min_le_left _ _))
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr fun s => ?_
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply,
    nemytskii_apply hf_cont hηU s, nemytskii_apply hf_cont hγ₀ s,
    nemytskiiApplyCLM_apply, nemytskii_apply hfd_cont hγ₀ s]
  let g : E → F := fun y => f y - fderiv ℝ f (γ₀ s) y
  have hg_sub : g (γ₀ s + h s) - g (γ₀ s) = f (γ₀ s + h s) - f (γ₀ s) - fderiv ℝ f (γ₀ s) (h s) := by
    simp [g, map_add]
    abel
  rw [← hg_sub]
  have hseg_mem : ∀ y ∈ segment ℝ (γ₀ s) (γ₀ s + h s), y ∈ U ∧ ‖fderiv ℝ f y - fderiv ℝ f (γ₀ s)‖ ≤ ε := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    have hcoeff : 0 ≤ b ∧ b ≤ 1 := ⟨hb, by linarith⟩
    have hy_eq : a • γ₀ s + b • (γ₀ s + h s) = γ₀ s + b • h s := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
    rw [hy_eq]
    have hnorm_bh : ‖b • h‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hcoeff.1]
      calc
        b * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact hcoeff.2
        _ = ‖h‖ := one_mul _
        _ < δ := hh_norm
    have hmemU : γ₀ + b • h ∈ pathOpen I U :=
      hrsub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hnorm_bh.trans_le (min_le_left _ _))
    refine ⟨by simpa using hmemU s, ?_⟩
    have hdist_fd : dist (nemytskii (fderiv ℝ f) (γ₀ + b • h)) (nemytskii (fderiv ℝ f) γ₀) < ε :=
      hδ₀ (by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hnorm_bh.trans_le (min_le_right _ _))
    have hle := (ContinuousMap.dist_apply_le_dist (f := nemytskii (fderiv ℝ f) (γ₀ + b • h))
      (g := nemytskii (fderiv ℝ f) γ₀) s).trans hdist_fd.le
    rw [nemytskii_apply hfd_cont hmemU s, nemytskii_apply hfd_cont hγ₀ s, dist_eq_norm] at hle
    simpa using hle
  have hbound : ∀ y ∈ segment ℝ (γ₀ s) (γ₀ s + h s),
      HasFDerivWithinAt g (fderiv ℝ f y - fderiv ℝ f (γ₀ s)) (segment ℝ (γ₀ s) (γ₀ s + h s)) y := by
    intro y hy
    have hfd_f : HasFDerivAt f (fderiv ℝ f y) y :=
      ((hf.contDiffAt (hU.mem_nhds (hseg_mem y hy).1)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hfd_f.sub (fderiv ℝ f (γ₀ s)).hasFDerivAt).hasFDerivWithinAt
  have hmv := (convex_segment (γ₀ s) (γ₀ s + h s)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hbound (fun y hy => (hseg_mem y hy).2) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  calc
    ‖g (γ₀ s + h s) - g (γ₀ s)‖ ≤ ε * ‖(γ₀ s + h s) - γ₀ s‖ := hmv
    _ = ε * ‖h s‖ := by rw [add_sub_cancel_left]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h s) hε.le

private theorem contDiffAt_nemytskii_nat.{uI, uE, uF}
    {I : Type uI} [TopologicalSpace I] [CompactSpace I]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {F : Type (max uE uF)} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {U : Set E} {f : E → F} {γ₀ : C(I, E)},
      IsOpen U → ContDiffOn ℝ k f U → γ₀ ∈ pathOpen I U →
      ContDiffAt ℝ k (nemytskii f) γ₀ := by
  induction k with
  | zero =>
    intro F _ _ U f γ₀ hU hf hγ₀
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨pathOpen I U, (isOpen_pathOpen hU).mem_nhds hγ₀, fun γ hγ => ?_⟩
    exact (continuousAt_nemytskii hU hf.continuousOn hγ).continuousWithinAt
  | succ k ih =>
    intro F _ _ U f γ₀ hU hf hγ₀
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun γ => nemytskiiApplyCLM I E F (nemytskii (fderiv ℝ f) γ), ?_, ?_⟩
    · refine ⟨pathOpen I U, (isOpen_pathOpen hU).mem_nhds hγ₀, fun γ hγ => ?_⟩
      exact hasFDerivAt_nemytskii hU (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))) hγ
    · have hf' : ContDiffOn ℝ k (fderiv ℝ f) U :=
        hf.fderiv_of_isOpen hU (by norm_cast)
      exact (nemytskiiApplyCLM I E F).contDiff.contDiffAt.comp γ₀ (ih hU hf' hγ₀)

private theorem contDiffAt_nemytskii_nat_any.{uI, uE, uF}
    {I : Type uI} [TopologicalSpace I] [CompactSpace I]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {U : Set E} {f : E → F} {γ₀ : C(I, E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hγ₀ : γ₀ ∈ pathOpen I U) :
    ContDiffAt ℝ k (nemytskii f) γ₀ := by
  let up : F →L[ℝ] ULift.{uE, uF} F :=
    { toFun := ULift.up
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_uliftUp }
  let down : ULift.{uE, uF} F →L[ℝ] F :=
    { toFun := ULift.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_uliftDown }
  let downPath : C(I, ULift.{uE, uF} F) →L[ℝ] C(I, F) :=
    LinearMap.mkContinuous
      { toFun := fun g => ⟨fun s => down (g s), down.continuous.comp g.continuous⟩
        map_add' := fun _ _ => by ext s; rfl
        map_smul' := fun _ _ => by ext s; rfl }
      1
      (fun g => by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun s =>
          ContinuousMap.norm_coe_le_norm g s)
  have hf_up : ContDiffOn ℝ k (up ∘ f) U := up.contDiff.comp_contDiffOn hf
  have hbase : ContDiffAt ℝ k (nemytskii (up ∘ f)) γ₀ :=
    contDiffAt_nemytskii_nat.{uI, uE, uF} k hU hf_up hγ₀
  have hcomp : ContDiffAt ℝ k (fun γ => downPath (nemytskii (up ∘ f) γ)) γ₀ :=
    downPath.contDiff.contDiffAt.comp γ₀ hbase
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_pathOpen hU).mem_nhds hγ₀] with γ hγ
  ext s
  change nemytskii f γ s = down (nemytskii (up ∘ f) γ s)
  rw [nemytskii_apply hf.continuousOn hγ s, nemytskii_apply hf_up.continuousOn hγ s]
  rfl

/-- The Nemytskii operator inherits `C^n` regularity for every `n ≤ ∞`. -/
theorem contDiffAt_nemytskii {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} (hn : n ≤ ∞) {U : Set E} {f : E → F} {γ₀ : C(I, E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hγ₀ : γ₀ ∈ pathOpen I U) :
    ContDiffAt ℝ n (nemytskii f) γ₀ := by
  cases n with
  | top => exact absurd hn (by simp)
  | coe m =>
    cases m with
    | top =>
      rw [contDiffAt_infty]
      intro k
      exact contDiffAt_nemytskii_nat_any hU (hf.of_le (by simp)) hγ₀
    | coe k =>
      exact contDiffAt_nemytskii_nat_any hU hf hγ₀

/-- Point evaluation `γ ↦ γ s` as a continuous linear map on `C(I, E)`. -/
def evalCLM (I : Type*) [TopologicalSpace I] [CompactSpace I]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : I) :
    C(I, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun γ => γ s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun γ => by simpa using ContinuousMap.norm_coe_le_norm γ s)

@[simp]
theorem evalCLM_apply {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : I) (γ : C(I, E)) :
    evalCLM I E s γ = γ s := rfl

/-- Constant path embedding `x ↦ (fun _ ↦ x)` as a continuous linear map into `C(I, E)`. -/
def constPathCLM (I : Type*) [TopologicalSpace I] [CompactSpace I]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const I x
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1
    (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr (fun _ => le_rfl))

@[simp]
theorem constPathCLM_apply {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (s : I) :
    constPathCLM I E x s = x := rfl

/-- Clamp a real number into `UnitTime = [-1, 1]`. -/
def clampUnit (τ : ℝ) : UnitTime :=
  Set.projIcc (-1 : ℝ) 1 (by norm_num) τ

@[simp]
theorem clampUnit_val_of_mem {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    (clampUnit τ : ℝ) = τ := by
  simp [clampUnit, Set.projIcc_of_mem _ hτ]

private theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_projIcc (h := by norm_num)

/-- Volterra integration `g ↦ (s ↦ ∫ τ in 0..s, g τ)` as a continuous linear map on `C([-1, 1], E)`. -/
def volterraCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
  LinearMap.mkContinuous
    { toFun := fun g =>
        ⟨fun s => ∫ τ in (0 : ℝ)..s.1, g (clampUnit τ), by
          have hcont : Continuous (fun τ : ℝ => g (clampUnit τ)) :=
            g.continuous.comp continuous_clampUnit
          have hprim : Continuous (fun t : ℝ => ∫ τ in (0 : ℝ)..t, g (clampUnit τ)) :=
            continuous_iff_continuousAt.mpr fun t =>
              (intervalIntegral.integral_hasDerivAt_right
                (hcont.intervalIntegrable 0 t)
                (hcont.stronglyMeasurableAtFilter _ _)
                hcont.continuousAt).continuousAt
          exact hprim.comp continuous_subtype_val⟩
      map_add' := fun g₁ g₂ => by
        ext s
        have h1 : Continuous (fun τ : ℝ => g₁ (clampUnit τ)) := g₁.continuous.comp continuous_clampUnit
        have h2 : Continuous (fun τ : ℝ => g₂ (clampUnit τ)) := g₂.continuous.comp continuous_clampUnit
        exact intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)
      map_smul' := fun c g => by
        ext s
        exact intervalIntegral.integral_smul c (fun τ => g (clampUnit τ)) }
    1
    (fun g => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun s => ?_
      have hbound : ∀ τ : ℝ, ‖g (clampUnit τ)‖ ≤ ‖g‖ :=
        fun τ => ContinuousMap.norm_coe_le_norm g (clampUnit τ)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s.1)
        (f := fun τ => g (clampUnit τ)) (C := ‖g‖) (fun τ _ => hbound τ)
      have hs : |s.1 - 0| ≤ 1 := by
        rw [sub_zero, abs_le]
        exact s.2
      calc
        ‖∫ τ in (0 : ℝ)..s.1, g (clampUnit τ)‖ ≤ ‖g‖ * |s.1 - 0| := hle
        _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg g)
        _ = ‖g‖ := mul_one _)

@[simp]
theorem volterraCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : C(UnitTime, E)) (s : UnitTime) :
    volterraCLM E g s = ∫ τ in (0 : ℝ)..s.1, g (clampUnit τ) := rfl

/-- The continuous linear embedding `(t₀, T, p, γ) ↦ (τ ↦ (t₀ + T * τ, γ τ, p))`
into `C([-1, 1], ℝ × E × P)`. -/
def affinePathCLM (E P : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (ℝ × ℝ × P × C(UnitTime, E)) →L[ℝ] C(UnitTime, ℝ × E × P) :=
  LinearMap.mkContinuous
    { toFun := fun q =>
        ⟨fun τ => (q.1 + q.2.1 * τ.1, q.2.2.2 τ, q.2.2.1),
          (continuous_const.add (continuous_const.mul continuous_subtype_val)).prodMk
            (q.2.2.2.continuous.prodMk continuous_const)⟩
      map_add' := fun q₁ q₂ => by
        ext τ
        · dsimp; ring
        · rfl
        · rfl
      map_smul' := fun c q => by
        ext τ
        · dsimp; ring
        · rfl
        · rfl }
    2
    (fun q => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg q))).mpr fun τ => ?_
      have h1 : ‖q.1‖ ≤ ‖q‖ := by simp [Prod.norm_def]
      have h2 : ‖q.2.1‖ ≤ ‖q‖ := (le_max_left _ _).trans (le_max_right ‖q.1‖ ‖q.2‖)
      have h3 : ‖q.2.2.1‖ ≤ ‖q‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right ‖q.1‖ ‖q.2‖))
      have h4 : ‖q.2.2.2‖ ≤ ‖q‖ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right ‖q.1‖ ‖q.2‖))
      have hτ : |τ.1| ≤ 1 := abs_le.mpr τ.2
      change max ‖q.1 + q.2.1 * τ.1‖ (max ‖q.2.2.2 τ‖ ‖q.2.2.1‖) ≤ 2 * ‖q‖
      refine max_le ?_ (max_le ?_ ?_)
      · calc
          ‖q.1 + q.2.1 * τ.1‖ ≤ ‖q.1‖ + ‖q.2.1 * τ.1‖ := norm_add_le _ _
          _ = ‖q.1‖ + ‖q.2.1‖ * |τ.1| := by simp [norm_mul, Real.norm_eq_abs]
          _ ≤ ‖q‖ + ‖q‖ * 1 := by gcongr
          _ = 2 * ‖q‖ := by ring
      · exact (ContinuousMap.norm_coe_le_norm q.2.2.2 τ).trans (h4.trans (by linarith [norm_nonneg q]))
      · exact h3.trans (by linarith [norm_nonneg q]))

@[simp]
theorem affinePathCLM_apply {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (q : ℝ × ℝ × P × C(UnitTime, E)) (τ : UnitTime) :
    affinePathCLM E P q τ = (q.1 + q.2.1 * τ.1, q.2.2.2 τ, q.2.2.1) := rfl

end TruthMines.Core.Analysis.ODE

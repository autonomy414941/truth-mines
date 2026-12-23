module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.Deriv.Support
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyMomentum
import Mathlib.Tactic.Abel

/-!
# Localizing the two genuine wave primitives in time

We extend a true primitive, not arbitrarily chosen point values of an L² function. A
second cutoff equals one on a neighborhood of the test support inside the slab.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact increments of a C¹ scalar weight times a Bochner primitive on a Hilbert space:
the coefficient can localize an arbitrary weak momentum without ever making it smooth. -/
theorem scalar_times_primitive_increment (F d : ℝ → H)
    (hi : ∀ a b : ℝ, IntervalIntegrable d volume a b)
    (hf : ∀ a b : ℝ, F b-F a = ∫ r in a..b, d r)
    (χ : ℝ → ℝ) (hc : ContDiff ℝ 1 χ) (a b : ℝ) :
    χ b • F b - χ a • F a = ∫ r in a..b, deriv χ r • F r + χ r • d r := by
  have rep : F = fun r => F a + ∫ z in a..r, d z := by
    funext r
    rw [←hf a r]
    abel
  have ac : AbsolutelyContinuousOnInterval F a b := by
    rw [rep]
    have c₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => F a) a b :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    exact c₀.add (bochner_primitive_ac (hi a b) left_mem_uIcc)
  have hd : ∀ᵐ r : ℝ, r ∈ uIcc a b → HasDerivAt F (d r) r := by
    filter_upwards [(hi a b).ae_hasDerivAt_integral] with r hr hrmem
    rw [rep]
    exact (hr hrmem a left_mem_uIcc).const_add (F a)
  have hx : IntervalIntegrable (fun r => deriv χ r • F r + χ r • d r) volume a b :=
    (((contDiff_one_iff_deriv.mp hc).2.continuousOn.smul ac.continuousOn).intervalIntegrable).add
      ((hi a b).continuousOn_smul hc.continuous.continuousOn)
  apply ext_inner_left ℝ
  intro z
  let L := innerSL ℝ z
  have acl : AbsolutelyContinuousOnInterval (fun r => L (F r)) a b :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval ac
  change L (χ b • F b - χ a • F a) = L (∫ r in a..b, deriv χ r • F r + χ r • d r)
  rw [←L.intervalIntegral_comp_comm hx,map_sub,map_smul,map_smul]
  change χ b * L (F b) - χ a * L (F a) = _
  rw [← hc.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub acl]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with r hr hrmem
  have hder : HasDerivAt (fun t => L (F t)) (L (d r)) r :=
    L.hasFDerivAt.comp_hasDerivAt r (hr (uIoc_subset_uIcc hrmem))
  rw [hder.deriv,map_add,map_smul,map_smul]
  rfl

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded-on-slab scalar cutoff, vanishing off the slab, produces a genuine whole-line
Bochner L² field. The source may be defined only up to slab-a.e. equality. -/
theorem slab_cutoff_memLp {s t : ℝ} (c : ℝ → ℝ) (hc : Continuous c)
    (hz : ∀ r ∉ Ioc s t, c r = 0) {x : ℝ → E} (hx : MemLp x 2 (slab s t)) :
    MemLp (fun r => c r • x r) 2 (volume : Measure ℝ) := by
  obtain ⟨C,hC⟩ := (isCompact_uIcc (a:=s) (b:=t)).exists_bound_of_continuousOn hc.continuousOn
  have hy : MemLp (fun r => c r • x r) 2 (slab s t) := by
    apply MemLp.of_le_mul (c:=C) hx (hc.aestronglyMeasurable.smul hx.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    change ‖c r • x r‖ ≤ C * ‖x r‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC r (Icc_subset_uIcc (Ioc_subset_Icc_self hr))) (norm_nonneg _)
  have h := (memLp_indicator_iff_restrict (μ:=(volume : Measure ℝ)) measurableSet_Ioc.nullMeasurableSet).mpr hy
  have whole : (Ioc s t).indicator (fun r => c r • x r) = fun r => c r • x r := by
    funext r
    by_cases hr : r ∈ Ioc s t
    · exact indicator_of_mem hr _
    · simp [indicator_of_notMem hr,hz r hr]
  rwa [whole] at h

/-- Exact two-sided increments after localizing only in time. No extension of the point
values of the original slab field is chosen: a true Bochner primitive is extended, then cut off. -/
theorem localized_pivot_increment {s t : ℝ} (J : E →L[ℝ] H)
    (x : ℝ → E) (d : ℝ → H) (b : H) (hd : MemLp d 2 (slab s t))
    (hf : (fun r => J (x r)) =ᵐ[slab s t] fun r => b + ∫ y in s..r, d y)
    (c : ℝ → ℝ) (hc : ContDiff ℝ 1 c)
    (hz : ∀ r ∉ Ioc s t, c r = 0 ∧ deriv c r = 0) (z : ℝ) :
    ∀ᵐ r : ℝ, J (c (r+z) • x (r+z) - c r • x r) =
      ∫ y in r..r+z, deriv c y • J (x y) + c y • d y := by
  let d₀ : ℝ → H := (Ioc s t).indicator d
  have dmem : MemLp d₀ 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hd
  have di (a v : ℝ) : IntervalIntegrable d₀ volume a v := by
    apply intervalIntegrable_iff.mpr
    exact ((dmem.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  let F (r : ℝ) : H := b + ∫ y in s..r, d₀ y
  have finc (a v : ℝ) : F v - F a = ∫ y in a..v, d₀ y := by
    simp only [F]
    rw [←intervalIntegral.integral_add_adjacent_intervals (di s a) (di a v)]
    abel
  have fs (r : ℝ) (hr : r ∈ Ioc s t) : F r = b + ∫ y in s..r, d y := by
    change b + (∫ y in s..r, d₀ y) = b + (∫ y in s..r, d y)
    apply congrArg (fun z : H => b+z)
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y hy
    have hy' : y ∈ Ioc s r := by simpa [uIoc_of_le hr.1.le] using hy
    exact indicator_of_mem (show y ∈ Ioc s t from ⟨hy'.1,hy'.2.trans hr.2⟩) d
  have orig : ∀ᵐ r : ℝ, r ∈ Ioc s t → J (x r) = b + ∫ y in s..r, d y :=
    (ae_restrict_iff' measurableSet_Ioc).mp hf
  have glued : ∀ᵐ r : ℝ,
      (c r • J (x r) = c r • F r) ∧
      (deriv c r • J (x r) + c r • d r = deriv c r • F r + c r • d₀ r) := by
    filter_upwards [orig] with r hr
    by_cases h : r ∈ Ioc s t
    · rw [fs r h,hr h]
      simp [d₀,indicator_of_mem h]
    · obtain ⟨h1,h2⟩ := hz r h
      simp [h1,h2]
  have shifted := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae glued
  filter_upwards [glued,shifted] with r hr hrz
  rw [map_sub,map_smul,map_smul,hr.1,hrz.1,scalar_times_primitive_increment F d₀ di finc c hc]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [glued] with y hy _
  exact hy.2.symm
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
open Function

/-- A second cutoff agrees identically with one in a neighborhood of the first one's
topological support and itself vanishes in a neighborhood of both endpoints. -/
theorem exists_slab_inner_cutoff {s t : ℝ} (η : ℝ → ℝ) (hη : tsupport η ⊆ Ioo s t) :
    ∃ c : ℝ → ℝ, ContDiff ℝ 1 c ∧ tsupport c ⊆ Ioo s t ∧
      ∀ r ∈ tsupport η, c =ᶠ[𝓝 r] (fun _ => 1) := by
  obtain ⟨U,u,kU,ut⟩ := normal_exists_closure_subset (s:=tsupport η) isClosed_closure isOpen_Ioo hη
  obtain ⟨W,w,uw,wt⟩ := normal_exists_closure_subset isClosed_closure isOpen_Ioo ut
  obtain ⟨c,hc,_,cs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n:=1) w isClosed_closure uw
  refine ⟨c,hc,?_,?_⟩
  · simpa [tsupport,cs] using wt
  · intro r hr
    filter_upwards [u.mem_nhds (kU hr)] with y hy
    exact (h1 y).mp (subset_closure hy)

theorem cutoff_and_deriv_zero {s t : ℝ} {c : ℝ → ℝ} (ht : tsupport c ⊆ Ioo s t)
    (r : ℝ) (hr : r ∉ Ioc s t) : c r = 0 ∧ deriv c r = 0 := by
  have nots : r ∉ tsupport c := fun h => hr (Ioo_subset_Ioc_self (ht h))
  exact ⟨notMem_support.mp (fun h => nots (subset_tsupport _ h)),
    notMem_support.mp (fun h => nots (support_deriv_subset h))⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Bounds
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import Mathlib.MeasureTheory.Constructions.Pi
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.DistributionGluing
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.Cutoffs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators SchwartzMap

open MeasureTheory VectorFourier
open scoped Topology ContDiff SchwartzMap FourierTransform InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

variable {d : ℕ}

private theorem phase_neg_integral (f : 𝓢(Eucl d,ℂ)) (w : Eucl d) :
    (∫ x, phase (-w) x * f x) = (𝓕 f) w := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [phase_apply, inner_neg_left, real_inner_comm w x, smul_eq_mul, mul_neg, neg_mul]

/-- Synthesize the cutoff distribution by summing its tested characters on
one fixed fundamental cell. This uses the actual Schwartz test identity,
not a pre-assumed Fourier transform density on a Fréchet space. -/
theorem compact_cutoff_series_representation (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (a f : 𝓢(Eucl d,ℂ))
    (hf : ∀ x : RVec d, ¬inOpen x → f (realPoint x) = 0)
    (ha : ∀ x : RVec d, ¬(∀ i, x i ∈ Set.Ioc (0:ℝ) (0+1)) → a (realPoint x) = 0)
    (hm : ∀ x : Eucl d, f x * a x = f x)
    (hA : Summable (fun j : KVec d => ‖T (maskedPhase a (latticePoint j))‖)) :
    T f = ∫ x, (∑' j : KVec d, T (maskedPhase a (latticePoint j)) *
      phase (-latticePoint j) x) * f x := by
  let c (j : KVec d) := T (maskedPhase a (latticePoint j))
  let u (j : KVec d) (x : Eucl d) := c j * phase (-latticePoint j) x
  let g (j : KVec d) (x : Eucl d) := u j x * f x
  have hu (j : KVec d) (x : Eucl d) : ‖u j x‖ = ‖c j‖ := by
    simp only [u,norm_mul,phase_norm,mul_one]
  have hg (j : KVec d) : Integrable (g j) := by
    apply ((f.integrable.norm).const_mul ‖c j‖).mono
    · have h : Continuous (g j) := (continuous_const.mul (phase_smooth _).continuous).mul f.continuous
      exact h.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [show ‖g j x‖ = ‖u j x‖ * ‖f x‖ from norm_mul _ _, hu]
        exact le_abs_self _
  have hsum : Summable (fun j : KVec d => ∫ x, ‖g j x‖) := by
    convert hA.mul_right (∫ x, ‖f x‖) using 1
    funext j
    rw [show (fun x => ‖g j x‖) = (fun x => ‖c j‖ * ‖f x‖) by
      funext x
      rw [show ‖g j x‖ = ‖u j x‖ * ‖f x‖ from norm_mul _ _, hu], integral_const_mul]
  have ht := hasSum_integral_of_summable_integral_norm hg hsum
  have hcoeff (j : KVec d) : (∫ x, g j x) = (𝓕 f) (latticePoint j) • c j := by
    have h : (fun x => g j x) = fun x => c j * (phase (-latticePoint j) x * f x) := by
      funext x
      exact mul_assoc _ _ _
    rw [h, integral_const_mul, phase_neg_integral, smul_eq_mul, mul_comm]
  simp_rw [hcoeff] at ht
  rw [← (T.hasSum (hasSum_masked_fourier f a hf ha hm)).tsum_eq]
  simp_rw [map_smul]
  change (∑' j : KVec d, (𝓕 f) (latticePoint j) • c j) =
    ∫ x, (∑' j : KVec d, u j x) * f x
  rw [ht.tsum_eq]
  apply integral_congr_ae
  filter_upwards [] with x
  exact tsum_mul_right

private theorem sampledPhase_derivative_le (c : ℂ) (w x : Eucl d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => c * phase (-w) y) x‖ ≤ ‖c‖ * (2*Real.pi*‖w‖)^k := by
  change ‖iteratedFDeriv ℝ k (c • phase (-w)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((phase_smooth (-w)).of_le (by simp)).contDiffAt,
    norm_smul]
  exact mul_le_mul_of_nonneg_left (by simpa only [norm_neg] using phase_derivative_le (-w) x k)
    (norm_nonneg c)

/-- Absolute moments of the tested characters yield the corresponding
smoothness and derivative bound on the same Fourier representative. -/
theorem compact_cutoff_series_smooth (c : KVec d → ℂ) (r : ℕ)
    (hs : ∀ k ≤ r, Summable (fun j => ‖c j‖ * (2*Real.pi*‖latticePoint j‖)^k)) :
    ContDiff ℝ r (fun x : Eucl d => ∑' j : KVec d, c j * phase (-latticePoint j) x) ∧
      ∀ (k : ℕ), k ≤ r → ∀ x : Eucl d,
        ‖iteratedFDeriv ℝ k (fun x : Eucl d => ∑' j : KVec d, c j * phase (-latticePoint j) x) x‖ ≤
          ∑' j : KVec d, ‖c j‖ * (2*Real.pi*‖latticePoint j‖)^k := by
  let u (j : KVec d) (x : Eucl d) := c j * phase (-latticePoint j) x
  let v (k : ℕ) (j : KVec d) := ‖c j‖ * (2*Real.pi*‖latticePoint j‖)^k
  have hd (j : KVec d) : ContDiff ℝ (r : ℕ∞) (u j) := by
    change ContDiff ℝ ((r : ℕ∞) : ℕ∞ω) (fun x => c j • phase (-latticePoint j) x)
    exact ContDiff.const_smul (c j) ((phase_smooth (-latticePoint j)).of_le (by simp))
  have hv (k : ℕ) (hk : (k : ℕ∞) ≤ (r : ℕ∞)) : Summable (v k) :=
    hs k (by exact_mod_cast hk)
  have hb (k : ℕ) (j : KVec d) (x : Eucl d) :
      ‖iteratedFDeriv ℝ k (u j) x‖ ≤ v k j :=
    sampledPhase_derivative_le (c j) (latticePoint j) x k
  have hh : ContDiff ℝ (r : ℕ∞) (fun x => ∑' j, u j x) :=
    contDiff_tsum hd hv (fun k j x _ => hb k j x)
  refine ⟨by simpa only [WithTop.coe_natCast] using hh, fun k hk x => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun x => ∑' j, u j x) x‖ ≤ ∑' j, v k j
  rw [iteratedFDeriv_tsum_apply hd hv (fun k j x _ => hb k j x) (by exact_mod_cast hk)]
  have hj := (hs k hk).of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hb k j x)
  exact (norm_tsum_le_tsum_norm hj).trans (hj.tsum_le_tsum (fun j => hb k j x) (hs k hk))


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open MeasureTheory Set Filter
open scoped Topology ContDiff SchwartzMap

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal NNReal

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AnalyticRepresentative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A genuine real Taylor series of the distribution representative,
not a declaration that it is analytic or a family of scalar restrictions. -/
theorem analyticOnNhd_of_local_jet_bound {f : E → G} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    (hD : ∀ k (x : E), x ∈ U → ‖iteratedFDeriv ℝ k f x‖ ≤ C*A^k*(k.factorial : ℝ)) :
    AnalyticOnNhd ℝ f U := by
  intro x hx
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU x hx
  let ρ : ℝ≥0 := ⟨min (ε/2) (1/(4*A)), le_min (by positivity) (by positivity)⟩
  have hρ : 0 < (ρ : ℝ) := lt_min (by positivity) (by positivity)
  have hρe : (ρ : ℝ) ≤ ε/2 := min_le_left _ _
  have hρA : (ρ : ℝ) ≤ 1/(4*A) := min_le_right _ _
  have hρA' : 2*A*(ρ : ℝ) ≤ 1/2 := by
    have he := (le_div_iff₀ (show 0 < 4*A by positivity)).mp hρA
    linarith
  let p : FormalMultilinearSeries ℝ E G := fun k => ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f x
  have hp (k : ℕ) : ‖p k‖ ≤ C*A^k := by
    have hpos : 0 < (k.factorial : ℝ) := by positivity
    change ‖((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hpos]
    exact hD k x hx
  have hpρ : (ρ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound C fun k => ?_
    calc
      _ ≤ (C*A^k)*(ρ : ℝ)^k := mul_le_mul_of_nonneg_right (hp k) (by positivity)
      _ = C*(A*(ρ : ℝ))^k := by rw [mul_pow,mul_assoc]
      _ ≤ C := by
        apply mul_le_of_le_one_right hC
        exact pow_le_one₀ (by positivity) (by nlinarith [hρA',mul_nonneg hA.le hρ.le])
  refine ⟨p,ρ,⟨hpρ,by exact_mod_cast hρ,?_⟩⟩
  intro y hy
  have hny : ‖y‖ < (ρ : ℝ) := by
    simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
  let u := 2*A*‖y‖
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp only [u]
    have he := mul_le_mul_of_nonneg_left hny.le (show 0 ≤ 2*A by positivity)
    linarith
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x+t•y ∈ U := by
    apply hεU
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (by linarith)
  have hJ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ k f (x+t•y) (fun _ => y)‖ ≤ C*A^k*(k.factorial : ℝ)*‖y‖^k := by
    refine ((iteratedFDeriv ℝ k f (x+t•y)).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hD k _ (hz t ht)) (by positivity)
  have hrem (n : ℕ) :
      ‖f (x+y) - ∑ k ∈ Finset.range (n+1), p k (fun _ => y)‖ ≤ C*u^(n+1) := by
    let Q := fun t : ℝ => (1-t)^n • iteratedFDeriv ℝ (n+1) f (x+t•y) (fun _ => y)
    rw [map_add_eq_sum_add_integral_iteratedFDeriv (n := n)
      (fun t ht => (hf.contDiffAt (hU.mem_nhds (hz t ht))).of_le (by simp))]
    simp only [p, smul_apply]
    change ‖(_ + (n.factorial : ℝ)⁻¹ • (∫ t in (0:ℝ)..1, Q t)) - _‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    let D := C*A^(n+1)*((n+1).factorial : ℝ)*‖y‖^(n+1)
    have hQ : ∀ t ∈ Icc (0:ℝ) 1, ‖Q t‖ ≤ D := by
      intro t ht
      dsimp only [Q]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by linarith [ht.2])
        (by linarith [ht.1]))).trans (hJ _ _ ht)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := Q) (a := (0:ℝ)) (b := 1) (C := D) (fun t ht => hQ t (by simpa only [uIcc_of_le zero_le_one] using (uIoc_subset_uIcc ht)))
    rw [sub_zero,abs_one,mul_one] at hi
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * D := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (n+1 : ℝ)*(C*(A*‖y‖)^(n+1)) := by
        dsimp only [D]
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
        field_simp
      _ ≤ (2:ℝ)^(n+1)*(C*(A*‖y‖)^(n+1)) := by
        have ht (j : ℕ) : (j:ℝ) ≤ (2:ℝ)^j := by
          exact_mod_cast j.lt_two_pow_self.le
        exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_succ] using ht (n+1)) (by positivity)
      _ = C*u^(n+1) := by dsimp only [u]; simp only [mul_pow]; ring
  have hyA : A*‖y‖ < 1 := by dsimp [u] at hu1; nlinarith [mul_nonneg hA.le (norm_nonneg y)]
  have habs : Summable (fun k => ‖p k (fun _ => y)‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hyA).mul_left C).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun k => ?_)
    calc
      _ ≤ ‖p k‖*‖y‖^k := by simpa using (p k).le_opNorm (fun _ => y)
      _ ≤ (C*A^k)*‖y‖^k := mul_le_mul_of_nonneg_right (hp k) (by positivity)
      _ = _ := by rw [mul_pow,mul_assoc]
  let S := fun n => ∑ k ∈ Finset.range (n+1), p k (fun _ => y)
  have hS₁ : Tendsto S atTop (𝓝 (∑' k, p k (fun _ => y))) :=
    ((hasSum_iff_tendsto_nat_of_summable_norm habs).mp habs.of_norm.hasSum).comp
      (tendsto_add_atTop_nat 1)
  have hS₂ : Tendsto S atTop (𝓝 (f (x+y))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C*u^(n+1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hu hu1).comp
        (tendsto_add_atTop_nat 1)).const_mul C
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
    rw [norm_sub_rev]
    exact hrem n
  rw [← tendsto_nhds_unique hS₁ hS₂]
  exact habs.of_norm.hasSum

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AnalyticRepresentative
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff

/-- Recover one genuine analytic representative from order-dependent
compact Fourier seeds. The local tests and the plateau never change,
so distributional uniqueness is applied before taking all derivatives. -/
theorem analytic_seed_of_moment_bounds {d : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    (hmom : ∀ q : ℕ, ∃ a : 𝓢(Eucl d,ℂ), tsupport (a : Eucl d → ℂ) ⊆ outerCube d ∧
      EqOn (a : Eucl d → ℂ) (fun _ => 1) (innerCube d) ∧
      (∀ k ≤ q, Summable (fun j : KVec d =>
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k)) ∧
      (∑' j : KVec d, ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^q) ≤
        C*A^q*(q.factorial : ℝ)) :
    ∃ g : Eucl d → ℂ, Continuous g ∧ AnalyticOnNhd ℝ g (innerCube d) ∧
      (∀ k (x : Eucl d), x ∈ innerCube d → ‖iteratedFDeriv ℝ k g x‖ ≤ C*A^k*(k.factorial : ℝ)) ∧
      ∀ f : 𝓢(Eucl d,ℂ), tsupport (f : Eucl d → ℂ) ⊆ innerCube d →
        T f = ∫ x, g x*f x := by
  classical
  choose a hS hplate hs hbound using hmom
  let c := fun (q : ℕ) (j : KVec d) => T (maskedPhase (a q) (latticePoint j))
  let G := fun (q : ℕ) (x : Eucl d) => ∑' j : KVec d, c q j * phase (-latticePoint j) x
  have hSm (q : ℕ) := compact_cutoff_series_smooth (c q) q (hs q)
  have hCt (q : ℕ) : Continuous (G q) := (hSm q).1.continuous
  have hRepr (q : ℕ) (f : 𝓢(Eucl d,ℂ)) (hf : tsupport (f : Eucl d → ℂ) ⊆ innerCube d) :
      T f = ∫ x, G q x*f x := by
    have hf' (x : RVec d) (hx : ¬ inOpen x) : f (realPoint x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro he
      apply hx
      have hi := outerCube_inside_unit d (a := realPoint x)
        (fun i => (hf he i).le.trans (by norm_num))
      change ∀ i, x i ∈ Ioo (0:ℝ) (0+1)
      simpa [realPoint] using hi
    have ha' (x : RVec d) (hx : ¬ (∀ i, x i ∈ Ioc (0:ℝ) (0+1))) :
        a q (realPoint x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro he
      apply hx
      intro i
      have hi := outerCube_inside_unit d (hS q he) i
      exact ⟨hi.1,hi.2.le.trans (by norm_num)⟩
    have hm' (x : Eucl d) : f x * a q x = f x := by
      by_cases hx : x ∈ tsupport (f : Eucl d → ℂ)
      · rw [hplate q (hf hx),mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    exact compact_cutoff_series_representation T (a q) f hf' ha' hm'
      (by simpa only [pow_zero,mul_one] using hs q 0 (Nat.zero_le q))
  have hEq (q : ℕ) : EqOn (G q) (G 0) (innerCube d) :=
    continuous_representatives_eqOn (innerCube_open d) (hCt q).continuousOn (hCt 0).continuousOn
      (fun f _ hf => (hRepr q f hf).symm.trans (hRepr 0 f hf))
  have hCd : ContDiffOn ℝ ∞ (G 0) (innerCube d) :=
    contDiffOn_infty.2 fun q => (hSm q).1.contDiffOn.congr (hEq q).symm
  have hJet (k : ℕ) (x : Eucl d) (hx : x ∈ innerCube d) :
      ‖iteratedFDeriv ℝ k (G 0) x‖ ≤ C*A^k*(k.factorial : ℝ) := by
    have hE : G k =ᶠ[𝓝 x] G 0 := (hEq k).eventuallyEq_of_mem ((innerCube_open d).mem_nhds hx)
    rw [← (hE.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
    exact ((hSm k).2 k le_rfl x).trans (hbound k)
  exact ⟨G 0,hCt 0,TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AnalyticRepresentative.analyticOnNhd_of_local_jet_bound
    (innerCube_open d) hCd hC hA hJet,hJet,hRepr 0⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.LeibnizCommutator

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The exact frequency extraction identity. Here D is the actual Schwartz
directional derivative, M a character multiplier, and D M - M D = a M. -/
theorem eigen_commutator_power (D M : A) (a : R) (h : D*M - M*D = a • M) (n : ℕ) :
    a^n • M = ∑ j ∈ Finset.range (n+1), ((-1:R)^j * (n.choose j : R)) •
      (D^(n-j) * M * D^j) := by
  classical
  let P := LinearMap.mulLeft R D
  let Q := LinearMap.mulRight R D
  let L : Module.End R A := -Q+P
  have hL : L M = a • M := by
    change -(M*D)+D*M = _
    rw [add_comm, ← sub_eq_add_neg]
    exact h
  have hen (k : ℕ) : (L^k) M = a^k • M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hL, smul_smul, pow_succ]
  rw [← hen n, show L = -Q+P from rfl,
    ((LinearMap.commute_mulLeft_right (R := R) D D).symm.neg_left).add_pow]
  simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let B := (-Q)^j * P^(n-j)
  change (B * (n.choose j : Module.End R A)) M = _
  have hh : B * (n.choose j : Module.End R A) = (n.choose j) • B := by
    rw [nsmul_eq_mul]
    exact (Nat.cast_commute (n.choose j) B).eq.symm
  have hE : ((n.choose j) • B) M = (n.choose j) • B M :=
    map_nsmul (LinearMap.applyₗ (R := R) (M₂ := A) M) (n.choose j) B
  rw [hh, hE]
  dsimp only [B]
  rw [← neg_one_smul R Q, smul_pow, smul_mul_assoc, LinearMap.smul_apply,
    Module.End.mul_apply]
  dsimp only [P,Q]
  rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm]


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.LeibnizCommutator

open LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

variable {d : ℕ}

def phaseArgument (w : Eucl d) : Eucl d →L[ℝ] ℂ :=
  (↑(2*Real.pi:ℝ)*Complex.I : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ w))

theorem phaseArgument_apply (w v : Eucl d) :
    phaseArgument w v = (↑(2*Real.pi*inner ℝ w v) * Complex.I : ℂ) := by
  change (↑(2*Real.pi:ℝ)*Complex.I : ℂ) * (↑(inner ℝ w v)) = _
  push_cast
  ring

private theorem phase_directional_deriv (w v x : Eucl d) :
    fderiv ℝ (phase w) x v = phaseArgument w v * phase w x := by
  have he : (fun x => Complex.exp (phaseArgument w x)) = phase w := by
    funext x
    rw [phase_apply, phaseArgument_apply]
  rw [← he, (phaseArgument w).hasFDerivAt.cexp.fderiv]
  change Complex.exp (phaseArgument w x) * phaseArgument w v =
    phaseArgument w v * Complex.exp (phaseArgument w x)
  exact mul_comm _ _

/-- The exact commutator on the actual Schwartz space. In conjunction with
commuting left and right multiplication, this extracts an arbitrary Fourier
frequency power using only pure-direction tested derivatives. -/
theorem maskedPhase_directional_commutator (w v : Eucl d) :
    let D := (lineDerivOpCLM ℂ 𝓢(Eucl d,ℂ) v).toLinearMap
    let M := (SchwartzMap.smulLeftCLM ℂ (phase w)).toLinearMap
    D*M - M*D = phaseArgument w v • M := by
  intro D M
  ext a x
  change (D (M a) - M (D a)) x = (phaseArgument w v • M a) x
  have ha (b : 𝓢(Eucl d,ℂ)) : D b x = fderiv ℝ (b : Eucl d → ℂ) x v :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  have hm (b : 𝓢(Eucl d,ℂ)) (y : Eucl d) : M b y = phase w y * b y :=
    maskedPhase_apply b w y
  rw [sub_apply, smul_apply, ha, hm, hm, ha]
  have hmul : (M a : Eucl d → ℂ) = phase w * a := funext (hm a)
  rw [hmul]
  have hφ : DifferentiableAt ℝ (phase w) x := ((phase_smooth w).differentiable (by simp)) x
  have hd := hφ.hasFDerivAt.mul (a.hasFDerivAt x)
  rw [hd.fderiv, add_apply, smul_apply,
    smul_apply, phase_directional_deriv]
  simp only [smul_eq_mul]
  ring

/-- Pure-direction extraction of a Fourier monomial from the actual compact
Schwartz mask. All terms keep the original support of the mask. -/
theorem maskedPhase_frequency_pow (a : 𝓢(Eucl d,ℂ)) (w v : Eucl d) (n : ℕ) :
    let D := (lineDerivOpCLM ℂ 𝓢(Eucl d,ℂ) v).toLinearMap
    (phaseArgument w v)^n • maskedPhase a w =
      ∑ j ∈ Finset.range (n+1), ((-1:ℂ)^j * (n.choose j : ℂ)) •
        (D^(n-j)) (maskedPhase ((D^j) a) w) := by
  intro D
  let M := (SchwartzMap.smulLeftCLM ℂ (phase w)).toLinearMap
  have h : D*M - M*D = phaseArgument w v • M := maskedPhase_directional_commutator w v
  have he := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.LeibnizCommutator.eigen_commutator_power D M (phaseArgument w v) h n
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    M, maskedPhase, ContinuousLinearMap.coe_coe] using
    congrArg (fun L : Module.End ℂ 𝓢(Eucl d,ℂ) => L a) he


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open Set LineDeriv
open scoped ContDiff Topology SchwartzMap BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

private theorem comp_mask_tsupport {d : ℕ} (g : 𝓢(Eucl d,ℂ)) (w : Eucl d) :
    tsupport (maskedPhase g w : Eucl d → ℂ) ⊆ tsupport (g : Eucl d → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  exact subset_tsupport g (fun he => hx (by simp only [maskedPhase_apply,he,mul_zero]))

private theorem phaseArgument_norm {d : ℕ} (w v : Eucl d) :
    ‖TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.phaseArgument w v‖ =
      2*Real.pi*|inner ℝ w v| := by
  rw [TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.phaseArgument_apply,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]

/-- This uses the true distribution Cauchy bound in one coordinate and
the exact frequency commutator. The factor linear in mask base in the
quantity raised to order s does not multiply the analytic-order exponent. -/
theorem localized_character_power {d N : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (K : Set (Eucl d)) (a : 𝓢(Eucl d,ℂ)) (w v : Eucl d)
    (hv : ‖v‖ ≤ 1) (s : ℕ) (R B A M : ℝ)
    (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hs : tsupport (a : Eucl d → ℂ) ⊆ K)
    (hS : ∀ x ∈ tsupport (a : Eucl d → ℂ), ‖x‖ ≤ R)
    (hD : ∀ k ≤ N+s, ∀ x, ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤ B^k)
    (hT : ∀ (g : 𝓢(Eucl d,ℂ)) (q : ℕ) (U : ℝ),
      tsupport (g : Eucl d → ℂ) ⊆ K →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) →
      ‖T (((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[q]) g)‖ ≤
        M*A^q*(q.factorial : ℝ)*U) :
    (2*Real.pi*|inner ℝ w v|)^N * ‖T (maskedPhase a w)‖ ≤
      (M*(R*(2*B)*((1+2*Real.pi)*(1+‖w‖)))^s) *
        ∑ j ∈ Finset.range (N+1), (N.choose j : ℝ) * ((N-j).factorial : ℝ) *
          A^(N-j) * B^j := by
  let D := (lineDerivOpCLM ℂ 𝓢(Eucl d,ℂ) v).toLinearMap
  let e := (1+2*Real.pi)*(1+‖w‖)
  let H := (R*(2*B)*e)^s
  have he : 1 ≤ e := by
    dsimp only [e]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_pos]) (by linarith [norm_nonneg w])
  have h2B : 1 ≤ 2*B := by linarith
  have hpow (g : 𝓢(Eucl d,ℂ)) (j : ℕ) :
      (D^j) g = ((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[j]) g := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']; rfl
  have hS' (j : ℕ) :
      tsupport (maskedPhase ((D^j) a) w : Eucl d → ℂ) ⊆ K := by
    apply (comp_mask_tsupport _ _).trans
    rw [hpow, ← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hs
  have hsemin (j : ℕ) (hj : j ≤ N) (k : ℕ) (hk : k ≤ s) (l : ℕ) (hl : l ≤ s) :
      SchwartzMap.seminorm ℂ k l (maskedPhase ((D^j) a) w) ≤ H * B^j := by
    rw [hpow]
    have hb := masked_direction_seminorm a R B (by linarith) hB hS hD w v hv j k l
      (by omega)
    apply hb.trans
    change e^l*(R^k*((2*B)^l*B^j)) ≤ _
    calc
      _ ≤ e^s*(R^s*((2*B)^s*B^j)) := by
        apply mul_le_mul (pow_le_pow_right₀ he hl) _ (by positivity) (by positivity)
        apply mul_le_mul (pow_le_pow_right₀ hR hk) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2B hl) (by positivity)
      _ = _ := by simp only [H, e, mul_pow]; ring
  have hterm (j : ℕ) (hj : j ≤ N) :
      ‖T ((D^(N-j)) (maskedPhase ((D^j) a) w))‖ ≤
        M*A^(N-j)*((N-j).factorial : ℝ)*(H*B^j) := by
    rw [hpow]
    exact hT _ _ _ (hS' j) (by dsimp [H,e]; positivity) (hsemin j hj)
  have hf := congrArg T (maskedPhase_frequency_pow a w v N)
  change T (_ • maskedPhase a w) = T (∑ j ∈ Finset.range (N+1),
    ((-1:ℂ)^j * (N.choose j : ℂ)) • (D^(N-j)) (maskedPhase ((D^j) a) w)) at hf
  simp only [map_smul,map_sum] at hf
  have hnorm : (2*Real.pi*|inner ℝ w v|)^N * ‖T (maskedPhase a w)‖ =
      ‖(TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.phaseArgument w v)^N •
        T (maskedPhase a w)‖ := by rw [norm_smul,norm_pow,phaseArgument_norm]
  rw [hnorm,hf]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [norm_smul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hterm j hj') (by positivity)).trans_eq (by
    change _ = (M*H)*_
    ring)


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff
open Set
open scoped BigOperators RealInnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.GridEstimate

private theorem one_le_intAbs_of_ne_zero (j : ℤ) (hj : j ≠ 0) : 1 ≤ |(j:ℝ)| := by
  by_cases hj' : 0 ≤ j
  · rw [abs_of_nonneg (by exact_mod_cast hj')]
    exact_mod_cast (show 1 ≤ j by omega)
  · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge hj'))]
    exact_mod_cast (show 1 ≤ -j by omega)

private theorem lattice_norm_le_of_max {d : ℕ} (j : KVec d) (i : Fin d)
    (hi : ∀ a, |(j a:ℝ)| ≤ |(j i:ℝ)|) :
    ‖latticePoint j‖ ≤ ((d:ℝ)+1) * |(j i:ℝ)| := by
  rw [PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  have h (a : Fin d) : ‖latticePoint j a‖ ≤ |(j i:ℝ)| := by
    change ‖(j a : ℝ)‖ ≤ _
    exact hi a
  calc
    _ ≤ ∑ _a : Fin d, |(j i:ℝ)|^2 := Finset.sum_le_sum
      (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2)
    _ = (d:ℝ)*|(j i:ℝ)|^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Any nonzero Fourier lattice character has an actual coordinate
on which its multiplier controls the full physical frequency. -/
theorem exists_dominant_lattice_coordinate {d : ℕ} (j : KVec d) (hj : j ≠ 0) :
    ∃ i : Fin d,
      1 + ‖latticePoint j‖ ≤ (((d:ℝ)+2)/(2*Real.pi)) *
        (2*Real.pi*|inner ℝ (latticePoint j) (EuclideanSpace.single i 1)|) := by
  classical
  have hn : ∃ i, j i ≠ 0 := by
    by_contra! h
    exact hj (funext h)
  obtain ⟨k,hk⟩ := hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun a => |(j a:ℝ)|) ⟨k,Finset.mem_univ k⟩
  have h₀ := (one_le_intAbs_of_ne_zero _ hk).trans (hi k (Finset.mem_univ k))
  refine ⟨i,?_⟩
  have hn₀ := lattice_norm_le_of_max j i (fun k => hi k (Finset.mem_univ k))
  have hE : inner ℝ (latticePoint j) (EuclideanSpace.single i 1) = j i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    norm_num
    rfl
  rw [hE]
  calc
    _ ≤ ((d:ℝ)+2)*|(j i:ℝ)| := by linarith
    _ = _ := by field_simp

private theorem factorial_shift (q t : ℕ) :
    ((q+t).factorial : ℝ) ≤ (q.factorial : ℝ)*((q:ℝ)+t+1)^t := by
  have h : (q+t).factorial ≤ q.factorial*(q+t+1)^t := calc
    _ = q.factorial*(q+1).ascFactorial t := (Nat.factorial_mul_ascFactorial q t).symm
    _ ≤ q.factorial*(q+t)^t := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add q t)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  exact_mod_cast h

/-- Taking finitely many extra derivatives for the fixed seminorm order
and lattice summability leaves a single Cauchy factorial. -/
theorem shifted_factorial_envelope (q t s : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ((q+t).factorial : ℝ)*((q:ℝ)+t+s+1)^s * L^(q+t) ≤
      (q.factorial : ℝ) * (((t:ℝ)+s+1)^(s+t)*L^t) * ((2:ℝ)^(s+t)*L)^q := by
  have hpow (k : ℕ) : (k:ℝ)+1 ≤ (2:ℝ)^k := by
    exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self
  let C := (t:ℝ)+s+1
  have hG : (q:ℝ)+t+s+1 ≤ C*(2:ℝ)^q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hpow q) (by positivity))
    dsimp only [C]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ q from by positivity) (show (0:ℝ) ≤ (t:ℝ)+s from by positivity)]
  have hr : (q:ℝ)+t+1 ≤ C*(2:ℝ)^q := by
    refine (show (q:ℝ)+t+1 ≤ (q:ℝ)+t+s+1 by linarith [show (0:ℝ) ≤ s from by positivity]).trans hG
  calc
    _ ≤ ((q.factorial : ℝ)*(C*(2:ℝ)^q)^t) * (C*(2:ℝ)^q)^s * L^(q+t) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hG s) (by positivity) (by positivity)
      exact (factorial_shift q t).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hr t) (by positivity))
    _ = _ := by
      change _ = (q.factorial : ℝ)*(C^(s+t)*L^t)*((2:ℝ)^(s+t)*L)^q
      rw [pow_add C, pow_add L, mul_pow ((2:ℝ)^(s+t)) L, mul_pow C, mul_pow C]
      have hr (a : ℕ) : ((2:ℝ)^q)^a = ((2:ℝ)^a)^q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hr t,hr s,pow_add (2:ℝ) s t,mul_pow ((2:ℝ)^s) ((2:ℝ)^t)]
      ring


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.GridEstimate
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantitativeSeed

/-- The cutoff Leibniz sum has just one factorial: derivative order on the
mask and Cauchy derivative order do not produce a second factorial. -/
theorem cauchy_cutoff_leibniz_bound {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (N s : ℕ) :
    (∑ j ∈ Finset.range (N+1),
      (N.choose j : ℝ) * ((N-j).factorial : ℝ) * A^(N-j) * (B*((N+s : ℕ):ℝ))^j) ≤
        (N.factorial : ℝ) * Real.exp (B*(s:ℝ)/A) * (A*Real.exp (B/A))^N := by
  let X := B*((N+s:ℕ):ℝ)/A
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have he (j : ℕ) (hj : j ≤ N) :
      (N.choose j : ℝ) * ((N-j).factorial : ℝ) * A^(N-j) * (B*((N+s : ℕ):ℝ))^j =
        ((N.factorial : ℝ)*A^N) * (X^j/(j.factorial:ℝ)) := by
    have hf : (N.choose j : ℝ) * ((N-j).factorial : ℝ) * (j.factorial:ℝ) =
        (N.factorial:ℝ) := by
      exact_mod_cast (by rw [Nat.mul_right_comm]; exact Nat.choose_mul_factorial_mul_factorial hj :
        N.choose j * (N-j).factorial * j.factorial = N.factorial)
    have hp : A^(N-j) * (B*((N+s : ℕ):ℝ))^j = A^N * X^j := by
      have hX' : B*((N+s : ℕ):ℝ) = A*X := by dsimp [X]; field_simp
      calc
        _ = A^(N-j) * (A*X)^j := by rw [hX']
        _ = A^((N-j)+j) * X^j := by rw [mul_pow, pow_add, mul_assoc]
        _ = _ := by rw [Nat.sub_add_cancel hj]
    rw [mul_assoc, hp, ← mul_div_assoc]
    have hj' : (j.factorial : ℝ) ≠ 0 := by positivity
    apply (eq_div_iff hj').2
    calc
      _ = ((N.choose j : ℝ) * ((N-j).factorial : ℝ) * (j.factorial:ℝ)) *
          (A^N * X^j) := by ring
      _ = _ := by rw [hf, mul_assoc]
  calc
    _ = ((N.factorial:ℝ)*A^N) * (∑ j ∈ Finset.range (N+1), X^j / (j.factorial:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact he j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)
    _ ≤ ((N.factorial:ℝ)*A^N) * Real.exp X :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hX _) (by positivity)
    _ = _ := by
      have h : X = B*(s:ℝ)/A+(N:ℝ)*(B/A) := by dsimp [X]; push_cast; ring
      rw [h, Real.exp_add, Real.exp_nat_mul, mul_pow]
      ring


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantitativeSeed
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed
open Set Filter MeasureTheory LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators RealInnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.GridEstimate TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantitativeSeed

/-- An actual moment envelope at cutoff order q+2s+2d, stable under
using a different quantitative cutoff for every q. -/
theorem cauchy_cell_moment_pointwise {d : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (q s : ℕ) (R A M : ℝ) (hR : 1 ≤ R) (hA : 0 < A) (hM : 0 ≤ M)
    (a : 𝓢(Eucl d,ℂ)) (K : Set (Eucl d))
    (hS : tsupport (a : Eucl d → ℂ) ⊆ K)
    (hRad : ∀ x ∈ tsupport (a : Eucl d → ℂ), ‖x‖ ≤ R)
    (hD : ∀ k ≤ q+s+2*d+s, ∀ x,
      ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤
        (10*((d:ℝ)+1)*((q:ℝ)+s+2*d+s+1))^k)
    (hT : ∀ (i : Fin d) (g : 𝓢(Eucl d,ℂ)) (r : ℕ) (U : ℝ),
      tsupport (g : Eucl d → ℂ) ⊆ K →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) →
      ‖T (((fun f : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} f)^[r]) g)‖ ≤
        M*A^r*(r.factorial : ℝ)*U)
    (hT₀ : ∀ (g : 𝓢(Eucl d,ℂ)) (U : ℝ), tsupport (g : Eucl d → ℂ) ⊆ K →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) → ‖T g‖ ≤ M*U)
    (j : KVec d) :
    let b := 10*((d:ℝ)+1)
    let aπ := 1+2*Real.pi
    let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
    let L := J * max 1 (A*Real.exp (b/A))
    let t := s+2*d
    let C := M * (R*(2*b)*aπ)^s * Real.exp (b*((s:ℝ)+1)/A)
    ‖T (maskedPhase a (latticePoint j))‖ * (aπ*(1+‖latticePoint j‖))^q ≤
      (C * (((t:ℝ)+s+1)^(s+t)*L^t)) * (aπ*((2:ℝ)^(s+t)*L))^q * (q.factorial : ℝ) *
        ∏ i, intWeight (j i) := by
  intro b aπ J L t C
  let N := q+t
  let B := b*(((N+s+1 : ℕ):ℝ))
  let w := latticePoint j
  let W := 1+‖w‖
  let z := ‖T (maskedPhase a w)‖
  have hz : 0 ≤ z := norm_nonneg _
  have hb : 1 ≤ b := by dsimp [b]; nlinarith [show (0:ℝ) ≤ d from by positivity]
  have haπ : 1 ≤ aπ := by dsimp [aπ]; linarith [Real.pi_pos]
  have hJ : 1 ≤ J := le_max_left _ _
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hJ (le_max_left _ _)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hb (by push_cast; linarith [show (0:ℝ) ≤ N from by positivity, show (0:ℝ) ≤ s from by positivity])
  have hW : 1 ≤ W := by dsimp [W]; linarith [norm_nonneg w]
  have hW' : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hDN : ∀ k ≤ N+s, ∀ x, ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤ B^k := by
    intro k hk x
    have hk' : k ≤ q+s+2*d+s := by dsimp only [N,t] at hk; omega
    convert hD k hk' x using 1
    dsimp only [B,N,t,b]; push_cast; ring
  let H := C * ((N:ℝ)+s+1)^s * (N.factorial:ℝ) * L^N
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hZ : z*W^N ≤ H*W^s := by
    by_cases hj : j = 0
    · have hw : w = 0 := by subst j; ext i; simp [w,latticePoint,realPoint]
      have hU : ‖T (maskedPhase a w)‖ ≤ M*(R*(2*B)*aπ)^s := by
        apply hT₀ _ _ ((comp_mask_tsupport _ _).trans hS) (by positivity)
        intro k hk l hl
        have hh := masked_direction_seminorm a R B (by positivity) hB hRad hDN w 0
          (by simp) 0 k l (by omega)
        rw [hw] at hh ⊢
        simp only [Function.iterate_zero,id_eq,norm_zero,add_zero,mul_one,pow_zero] at hh
        refine hh.trans ?_
        change aπ^l * (R^k * (2*B)^l) ≤ _
        calc
          _ ≤ aπ^s * (R^s*(2*B)^s) :=
            mul_le_mul (pow_le_pow_right₀ haπ hl)
              (mul_le_mul (pow_le_pow_right₀ hR hk) (pow_le_pow_right₀ (by linarith) hl)
                (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = _ := by simp only [mul_pow]; ring
      have hW0 : W = 1 := by simp [W,hw]
      rw [hW0,one_pow,one_pow,mul_one,mul_one]
      refine hU.trans ?_
      have hH' : H = M*(R*(2*B)*aπ)^s *
          (Real.exp (b*((s:ℝ)+1)/A)*(N.factorial:ℝ)*L^N) := by
        dsimp only [H,C,B]
        push_cast
        simp only [mul_pow]
        ring
      rw [hH']
      apply le_mul_of_one_le_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (by exact_mod_cast (Nat.factorial_pos N))) (one_le_pow₀ hL)
    · obtain ⟨i,hi⟩ := exists_dominant_lattice_coordinate j hj
      let v : Eucl d := EuclideanSpace.single i 1
      let Z := 2*Real.pi*|inner ℝ w v|
      have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
      have hv : ‖v‖ ≤ 1 := by simp [v,EuclideanSpace.single,PiLp.norm_single]
      have hWZ : W ≤ J*Z := hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ0)
      have hmode := localized_character_power T K a w v hv s R B A M hR hB hS hRad hDN (hT i)
      have hle := cauchy_cutoff_leibniz_bound hA (show 0 ≤ b by positivity) N (s+1)
      have hmode' : Z^N*z ≤ (M*(R*(2*B)*(aπ*W))^s) *
          ((N.factorial:ℝ)*Real.exp (b*((s:ℝ)+1)/A)*(A*Real.exp (b/A))^N) := by
        apply hmode.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [B, Nat.add_assoc,Nat.cast_succ] using hle
      calc
        _ ≤ z*(J*Z)^N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW'.le hWZ N) hz
        _ = J^N*(Z^N*z) := by rw [mul_pow]; ring
        _ ≤ J^N*((M*(R*(2*B)*(aπ*W))^s) *
            ((N.factorial:ℝ)*Real.exp (b*((s:ℝ)+1)/A)*(max 1 (A*Real.exp (b/A)))^N)) := by
          apply mul_le_mul_of_nonneg_left (hmode'.trans _) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity)
        _ = _ := by
          dsimp only [H,C,B,L]
          push_cast
          simp only [mul_pow]
          ring
  have hE : z*W^q ≤ H * (W⁻¹)^(2*d) := by
    have hp : 0 < W^(s+2*d) := pow_pos hW' _
    have hN : N = q+(s+2*d) := rfl
    rw [hN, pow_add] at hZ
    have hd : z*W^q ≤ (H*W^s)/(W^(s+2*d)) := by
      apply (le_div_iff₀ hp).2
      rwa [mul_assoc]
    refine hd.trans_eq ?_
    rw [pow_add,inv_pow]
    field_simp [hW'.ne']
  have hGW : (W⁻¹)^(2*d) ≤ ∏ i, intWeight (j i) :=
    inverse_norm_power_le_grid_weight j
  have hX := shifted_factorial_envelope q t s L (by positivity)
  calc
    _ = aπ^q*(z*W^q) := by rw [mul_pow]; ring
    _ ≤ aπ^q*(H * (∏ i, intWeight (j i))) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hGW hH)) (by positivity)
    _ ≤ _ := by
      have he : H ≤ C * ((q.factorial : ℝ)*(((t:ℝ)+s+1)^(s+t)*L^t)*((2:ℝ)^(s+t)*L)^q) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hX hC)
        dsimp only [H,N]
        push_cast
        apply le_of_eq
        ring
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
        (by apply Finset.prod_nonneg; intro i hi; exact TruthMines.Core.Analysis.integerFourierWeight_nonneg (j i)))
        (show 0 ≤ aπ^q from by positivity)).trans_eq
      rw [mul_pow]
      ring_nf


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed
open Set Filter MeasureTheory LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff

/-- Local analytic regularity of an actual tempered distribution from
the uniform pure-direction Cauchy estimate on compactly supported tests
in a fixed cell. -/
theorem analytic_cell_from_directional_bounds {d : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (s : ℕ) (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M)
    (hT : ∀ (i : Fin d) (g : 𝓢(Eucl d,ℂ)) (r : ℕ) (U : ℝ),
      tsupport (g : Eucl d → ℂ) ⊆ outerCube d →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) →
      ‖T (((fun f : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} f)^[r]) g)‖ ≤
        M*A^r*(r.factorial : ℝ)*U)
    (hT₀ : ∀ (g : 𝓢(Eucl d,ℂ)) (U : ℝ), tsupport (g : Eucl d → ℂ) ⊆ outerCube d →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) → ‖T g‖ ≤ M*U) :
    ∃ g : Eucl d → ℂ, Continuous g ∧ AnalyticOnNhd ℝ g (innerCube d) ∧
      ∀ f : 𝓢(Eucl d,ℂ), tsupport (f : Eucl d → ℂ) ⊆ innerCube d →
        T f = ∫ x, g x*f x := by
  classical
  obtain ⟨r,hr⟩ := (outerCube_compact d).isBounded.subset_closedBall (0:Eucl d)
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  let b := 10*((d:ℝ)+1)
  let aπ := 1+2*Real.pi
  let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
  let L := J * max 1 (A*Real.exp (b/A))
  let t := s+2*d
  let C := M * (R*(2*b)*aπ)^s * Real.exp (b*((s:ℝ)+1)/A)
  let C' := C * (((t:ℝ)+s+1)^(s+t)*L^t)
  let A' := aπ*((2:ℝ)^(s+t)*L)
  let Z := ∑' j : KVec d, ∏ i, intWeight (j i)
  have haπ : 1 ≤ aπ := by dsimp only [aπ]; linarith [Real.pi_pos]
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hC' : 0 ≤ C' := by dsimp only [C',C]; positivity
  have hZ : 0 ≤ Z := tsum_nonneg fun j => by
    apply Finset.prod_nonneg
    intro i _
    exact TruthMines.Core.Analysis.integerFourierWeight_nonneg (j i)
  have hMom (q : ℕ) : ∃ a : 𝓢(Eucl d,ℂ), tsupport (a : Eucl d → ℂ) ⊆ outerCube d ∧
      EqOn (a : Eucl d → ℂ) (fun _ => 1) (innerCube d) ∧
      (∀ k ≤ q, Summable (fun j : KVec d =>
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k)) ∧
      (∑' j : KVec d, ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^q) ≤
        (C'*Z)*A'^q*(q.factorial : ℝ) := by
    let N := q+s+2*d+s
    obtain ⟨a,haS,haP,haD⟩ := exists_cell_cutoff d N
    have hD (k : ℕ) (hk : k ≤ N) (x : Eucl d) :
        ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤
          (10*((d:ℝ)+1)*((q:ℝ)+s+2*d+s+1))^k := by
      apply (haD k hk x).trans
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [N]
      push_cast
      gcongr
      linarith
    have hB (j : KVec d) :
        ‖T (maskedPhase a (latticePoint j))‖ * (aπ*(1+‖latticePoint j‖))^q ≤
          C' * A'^q * (q.factorial : ℝ) * ∏ i, intWeight (j i) :=
      cauchy_cell_moment_pointwise T q s R A M hR hA hM a (outerCube d) haS
        (fun x hx => (by
          have he := hr (haS hx)
          simp only [Metric.mem_closedBall,dist_zero_right] at he
          exact he.trans (le_max_right _ _))) hD hT hT₀ j
    let f := fun j : KVec d => C' * A'^q * (q.factorial : ℝ) * ∏ i, intWeight (j i)
    have hf : Summable f := (TruthMines.Core.Analysis.summable_integerFourierWeight_prod (Fin d)).mul_left _
    have hq (k : ℕ) (hk : k ≤ q) (j : KVec d) :
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k ≤ f j := by
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hB j)
      have h₁ : 2*Real.pi*‖latticePoint j‖ ≤ aπ*(1+‖latticePoint j‖) := by
        dsimp only [aπ]
        nlinarith [Real.pi_pos,norm_nonneg (latticePoint j)]
      refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le haπ
        (by linarith [norm_nonneg (latticePoint j)])) hk
    have hsum (k : ℕ) (hk : k ≤ q) :
        Summable (fun j : KVec d => ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k) :=
      hf.of_nonneg_of_le (fun _ => by positivity) (hq k hk)
    refine ⟨a,haS,haP,hsum,?_⟩
    apply ((hsum q le_rfl).tsum_le_tsum (hq q le_rfl) hf).trans_eq
    dsimp only [f]
    rw [tsum_mul_left]
    change (C'*A'^q*(q.factorial:ℝ))*Z = _
    ring
  obtain ⟨g,hg,ha,_,hRepr⟩ := analytic_seed_of_moment_bounds T
    (show 0 ≤ C'*Z by positivity) hA' hMom
  exact ⟨g,hg,ha,hRepr⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed

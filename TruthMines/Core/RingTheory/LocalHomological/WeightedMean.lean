module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace TruthMines.Core.RingTheory.LocalHomological

open Filter Set
open scoped Topology

/-- The vector space of real sequences dominated by a specified positive
sequence. The use of domination, rather than an arbitrary unbounded
functional, ensures that all averages in fixed homological degrees exist. -/
def Controlled (b f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |f n| ≤ C * b n

namespace Controlled

variable {b f g : ℕ → ℝ}

theorem zero : Controlled b 0 := ⟨0, le_rfl, by simp⟩

theorem self (hb : ∀ n, 0 ≤ b n) : Controlled b b :=
  ⟨1, zero_le_one, by intro n; simp [abs_of_nonneg (hb n)]⟩

theorem add (hf : Controlled b f) (hg : Controlled b g) : Controlled b (f + g) := by
  obtain ⟨C, hC, hCf⟩ := hf
  obtain ⟨D, hD, hDg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun n => ?_⟩
  calc
    |(f + g) n| ≤ |f n| + |g n| := abs_add_le _ _
    _ ≤ C * b n + D * b n := add_le_add (hCf n) (hDg n)
    _ = (C + D) * b n := (add_mul ..).symm

theorem smul (hf : Controlled b f) (a : ℝ) : Controlled b (a • f) := by
  obtain ⟨C, hC, hCf⟩ := hf
  refine ⟨|a| * C, mul_nonneg (abs_nonneg _) hC, fun n => ?_⟩
  change |a * f n| ≤ |a| * C * b n
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCf n) (abs_nonneg _)

theorem abs (hf : Controlled b f) : Controlled b (fun n => |f n|) := by
  obtain ⟨C, hC, hCf⟩ := hf
  exact ⟨C, hC, fun n => by simpa using hCf n⟩

end Controlled

/-- A family of normalized, nonnegative summable averaging weights. The
one-step condition and boundary control used later are properties to be
proved for the concrete geometric weights. -/
structure WeightScheme (b : ℕ → ℝ) where
  weight : ℕ → ℕ → ℝ
  nonneg : ∀ j n, 0 ≤ weight j n
  summable : ∀ j, Summable (fun n => weight j n * b n)
  total : ∀ j, (∑' n, weight j n * b n) = 1

namespace WeightScheme

variable {b : ℕ → ℝ} (s : WeightScheme b)

/-- The finite or absolutely convergent weighted average at a chosen stage. -/
noncomputable def avg (j : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑' n, s.weight j n * f n

theorem summable_controlled {f : ℕ → ℝ} (hf : Controlled b f) (j : ℕ) :
    Summable (fun n => s.weight j n * f n) := by
  obtain ⟨C, hC, hCf⟩ := hf
  apply Summable.of_norm_bounded ((s.summable j).mul_left C)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.nonneg j n)]
  calc
    s.weight j n * |f n| ≤ s.weight j n * (C * b n) :=
      mul_le_mul_of_nonneg_left (hCf n) (s.nonneg j n)
    _ = C * (s.weight j n * b n) := by ring

theorem avg_add {f g : ℕ → ℝ} (hf : Controlled b f) (hg : Controlled b g) (j : ℕ) :
    s.avg j (f + g) = s.avg j f + s.avg j g := by
  simp only [avg, Pi.add_apply, mul_add]
  exact (s.summable_controlled hf j).tsum_add (s.summable_controlled hg j)

theorem avg_smul (f : ℕ → ℝ) (a : ℝ) (j : ℕ) :
    s.avg j (a • f) = a * s.avg j f := by
  simp only [avg, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (s.weight j _) a]
  exact tsum_mul_left

theorem avg_mono {f g : ℕ → ℝ} (hf : Controlled b f) (hg : Controlled b g)
    (hle : ∀ n, f n ≤ g n) (j : ℕ) : s.avg j f ≤ s.avg j g := by
  exact (s.summable_controlled hf j).tsum_mono (s.summable_controlled hg j)
    (fun n => mul_le_mul_of_nonneg_left (hle n) (s.nonneg j n))

theorem avg_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (j : ℕ) : 0 ≤ s.avg j f :=
  tsum_nonneg (fun n => mul_nonneg (s.nonneg j n) (hf n))

theorem avg_bound {f : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C * b n) (j : ℕ) : |s.avg j f| ≤ C := by
  have hs : Summable (fun n => ‖s.weight j n * f n‖) := by
    apply Summable.of_norm_bounded ((s.summable j).mul_left C)
    intro n
    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.nonneg j n)]
    calc
      s.weight j n * |f n| ≤ s.weight j n * (C * b n) :=
        mul_le_mul_of_nonneg_left (hf n) (s.nonneg j n)
      _ = C * (s.weight j n * b n) := by ring
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs).trans
  calc
    ∑' n, ‖s.weight j n * f n‖ ≤ ∑' n, C * (s.weight j n * b n) := by
      apply hs.tsum_mono ((s.summable j).mul_left C)
      intro n
      change ‖s.weight j n * f n‖ ≤ C * (s.weight j n * b n)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.nonneg j n)]
      calc
        s.weight j n * |f n| ≤ s.weight j n * (C * b n) :=
          mul_le_mul_of_nonneg_left (hf n) (s.nonneg j n)
        _ = C * (s.weight j n * b n) := by ring
    _ = C := by rw [tsum_mul_left, s.total, mul_one]

/-- All controlled sequences have an ultralimit, with one ultrafilter used
simultaneously for every sequence. -/
noncomputable def mean (U : Ultrafilter ℕ) (f : ℕ → ℝ) : ℝ :=
  limUnder (U : Filter ℕ) (fun j => s.avg j f)

theorem tendsto_mean (U : Ultrafilter ℕ) {f : ℕ → ℝ} (hf : Controlled b f) :
    Tendsto (fun j => s.avg j f) (U : Filter ℕ) (𝓝 (s.mean U f)) := by
  obtain ⟨C, hC, hCf⟩ := hf
  have hm : Icc (-C) C ∈ U.map (fun j => s.avg j f) := by
    rw [Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall (fun j => abs_le.mp (s.avg_bound hC hCf j))
  obtain ⟨x, hx, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (U.map (fun j => s.avg j f)) hm
  exact tendsto_nhds_limUnder ⟨x, hlim⟩

theorem mean_add (U : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Controlled b f) (hg : Controlled b g) :
    s.mean U (f + g) = s.mean U f + s.mean U g := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (s.tendsto_mean U (hf.add hg))
    ((s.tendsto_mean U hf).add (s.tendsto_mean U hg)) ?_
  exact Filter.Eventually.of_forall (s.avg_add hf hg)

theorem mean_smul (U : Ultrafilter ℕ) {f : ℕ → ℝ} (hf : Controlled b f) (a : ℝ) :
    s.mean U (a • f) = a * s.mean U f := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (s.tendsto_mean U (hf.smul a))
    ((s.tendsto_mean U hf).const_mul a) ?_
  exact Filter.Eventually.of_forall (fun j => s.avg_smul f a j)

theorem mean_mono (U : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Controlled b f) (hg : Controlled b g) (hle : ∀ n, f n ≤ g n) :
    s.mean U f ≤ s.mean U g :=
  le_of_tendsto_of_tendsto' (s.tendsto_mean U hf) (s.tendsto_mean U hg)
    (fun j => s.avg_mono hf hg hle j)

theorem mean_nonneg (U : Ultrafilter ℕ) {f : ℕ → ℝ}
    (hf : Controlled b f) (h : ∀ n, 0 ≤ f n) : 0 ≤ s.mean U f :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds
    (s.tendsto_mean U hf) (fun j => s.avg_nonneg h j)

theorem mean_self (U : Ultrafilter ℕ) (hb : ∀ n, 0 ≤ b n) : s.mean U b = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (s.tendsto_mean U (Controlled.self hb))
    tendsto_const_nhds ?_
  exact Filter.Eventually.of_forall s.total


/-- An estimate for one step of a geometric averaging window. -/
theorem avg_shift_error {f : ℕ → ℝ} (hf : Controlled b f)
    (hfs : Controlled b (fun n => f (n + 1))) (hb : ∀ n, 0 ≤ b n)
    {C r ε : ℝ} (hC : 0 ≤ C) (hCf : ∀ n, |f n| ≤ C * b n)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (j : ℕ)
    (hstep : ∀ n, |s.weight j n - r * s.weight j (n + 1)| ≤
      ε * s.weight j (n + 1)) :
    |s.avg j (fun n => f (n + 1)) - r * s.avg j f| ≤
      C * (ε + r * (s.weight j 0 * b 0)) := by
  have hs := s.summable_controlled hf j
  have hsa := s.summable_controlled hfs j
  have hsb : Summable (fun n => s.weight j (n+1) * f (n+1)) :=
    hs.comp_injective (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  have hsb' := hsb.mul_left r
  have hsplit : s.weight j 0 * f 0 + ∑' n, s.weight j (n+1) * f (n+1) =
      s.avg j f := by
    simpa [avg] using hs.sum_add_tsum_nat_add 1
  let e : ℕ → ℝ := fun n =>
    (s.weight j n - r * s.weight j (n+1)) * f (n+1)
  have he : Summable e := by
    convert hsa.sub hsb' using 1
    funext n
    simp [e]
    ring
  have heq : s.avg j (fun n => f (n+1)) - r*s.avg j f =
      (∑' n, e n) - r * (s.weight j 0 * f 0) := by
    have h : (∑' n, e n) =
        s.avg j (fun n => f (n+1)) - r * ∑' n, s.weight j (n+1) * f (n+1) := by
      rw [← tsum_mul_left]
      convert hsa.tsum_sub hsb' using 1
      · congr 1
        funext n
        simp [e]
        ring
      · rfl
    rw [h, ← hsplit]
    ring
  have hbshift : Summable (fun n => s.weight j (n+1) * b (n+1)) :=
    (s.summable j).comp_injective (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  have hble : (∑' n, s.weight j (n+1) * b (n+1)) ≤ 1 := by
    have h := (s.summable j).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, s.total] at h
    linarith [mul_nonneg (s.nonneg j 0) (hb 0)]
  have hpoint : ∀ n, ‖e n‖ ≤ (C*ε) * (s.weight j (n+1) * b (n+1)) := by
    intro n
    simp only [e, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (ε * s.weight j (n+1)) * (C * b (n+1)) :=
        mul_le_mul (hstep n) (hCf (n+1)) (abs_nonneg _)
          (mul_nonneg hε (s.nonneg j (n+1)))
      _ = _ := by ring
  have hesum : Summable (fun n => ‖e n‖) := by
    apply Summable.of_norm_bounded (hbshift.mul_left (C*ε))
    intro n
    rw [norm_norm]
    exact hpoint n
  have herr : |∑' n, e n| ≤ C*ε := by
    rw [← Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm hesum).trans
    calc
      _ ≤ ∑' n, (C*ε) * (s.weight j (n+1) * b (n+1)) :=
        hesum.tsum_mono (hbshift.mul_left _) hpoint
      _ = (C*ε) * (∑' n, s.weight j (n+1) * b (n+1)) := tsum_mul_left
      _ ≤ C*ε := by simpa using mul_le_mul_of_nonneg_left hble (mul_nonneg hC hε)
  rw [heq]
  apply (abs_sub_le (∑' n, e n) 0 (r * (s.weight j 0 * f 0))).trans
  simp only [sub_zero, zero_sub, abs_neg]
  have hbnd : |r * (s.weight j 0 * f 0)| ≤ r * (s.weight j 0 * (C * b 0)) := by
    rw [abs_mul, abs_of_nonneg hr, abs_mul, abs_of_nonneg (s.nonneg j 0)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hCf 0) (s.nonneg j 0)) hr
  calc
    _ ≤ C*ε + r*(s.weight j 0*(C*b 0)) := add_le_add herr hbnd
    _ = _ := by ring

theorem mean_shift (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {f : ℕ → ℝ} (hf : Controlled b f)
    (hfs : Controlled b (fun n => f (n+1))) (hb : ∀ n, 0 ≤ b n)
    {r : ℝ} (hr : 0 ≤ r) (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hboundary : Tendsto (fun j => s.weight j 0 * b 0) atTop (𝓝 0))
    (hstep : ∀ j n, |s.weight j n - r*s.weight j (n+1)| ≤
      ε j * s.weight j (n+1)) :
    s.mean U (fun n => f (n+1)) = r * s.mean U f := by
  obtain ⟨C, hC, hCf⟩ := hf
  have hlim := (((s.tendsto_mean U hfs).sub
    ((s.tendsto_mean U (show Controlled b f from ⟨C,hC,hCf⟩)).const_mul r))).abs
  have hlim' : Tendsto (fun j => C * (ε j + r*(s.weight j 0*b 0)))
      (U : Filter ℕ) (𝓝 0) := by
    simpa using ((hεlim.mono_left hU).add ((hboundary.mono_left hU).const_mul r)).const_mul C
  have hzero := le_of_tendsto_of_tendsto' hlim hlim' (fun j =>
    s.avg_shift_error ⟨C,hC,hCf⟩ hfs hb hC hCf hr (hε j) j (hstep j))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

end WeightScheme

end TruthMines.Core.RingTheory.LocalHomological

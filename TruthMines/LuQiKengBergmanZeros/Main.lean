import TruthMines.LuQiKengBergmanZeros.SignEstimate

/-!
# End-to-End Proof of Theorem 1.2(a) and Boas (2000) Problem 5

This module assembles the complete proof of Theorem 1.2(a) from
`papers/lu-qi-keng-bergman-kernel-zeros/main.tex`, resolving Problem 5 of
Boas (*J. Korean Math. Soc.* 37, 2000, no. 2, pp. 253–267, p. 265):

* `boasDomain_bergmanKernel_zero_family : BoasDomainZeroFamilyStatement`: for every
  `0 < e ≤ 2⁻¹ ^ 256`, the bounded open connected convex domain `D_e = boasDomain e ⊂ ℂ²`
  contains `(-1, 1) × {0}`, its Bergman kernel is real and strictly negative at
  `((1 - e^2, 0), (-(1 - e^2), 0))`, and by the intermediate value theorem there exists
  `x ∈ (0, 1 - e^2)` with `bergmanKernel (boasDomain e) (x, 0) (-x, 0) = 0`.
* `boas_problem_5 : BoasProblem5Statement`: there exists a bounded open connected convex domain
  `Ω ⊂ ℂ²` whose Bergman kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`.
-/

open MeasureTheory Complex Filter Topology
open scoped Real

namespace TruthMines.LuQiKengBergmanZeros

/-- **Theorem 1.2(a)**: for every `0 < e ≤ 2⁻²⁵⁶`, the bounded open connected convex domain
`D_e = boasDomain e ⊂ ℂ²` has a real strictly negative Bergman kernel at
`((1 - e^2, 0), (-(1 - e^2), 0))` and an interior Bergman kernel zero `((x, 0), (-x, 0))`
with `0 < x < 1 - e^2`. -/
theorem boasDomain_bergmanKernel_zero_family : BoasDomainZeroFamilyStatement := by
  intro e he0 he
  have he1 : e < 1 := lt_of_le_of_lt he (by norm_num)
  have hae : (3 / 4 : ℝ) * e < 1 := by linarith
  have hopen : IsOpen (boasDomain e) := isOpen_bergmanDomain (3 / 4) e
  have hbdd : Bornology.IsBounded (boasDomain e) := isBounded_bergmanDomain (3 / 4) e
  have hconv : Convex ℝ (boasDomain e) := convex_bergmanDomain he1.le
  have hconn : IsConnected (boasDomain e) := isConnected_bergmanDomain he1.le hae
  have haxis : ∀ x : ℝ, |x| < 1 → ((x : ℂ), (0 : ℂ)) ∈ boasDomain e :=
    fun x hx ↦ mem_bergmanDomain_real_axis hae hx
  have hconj : ∀ p ∈ boasDomain e, conjProd p ∈ boasDomain e :=
    fun ⟨z, w⟩ hp ↦ bergmanDomain_conj_inv hp
  let xe : ℝ := 1 - e ^ 2
  have hxe0 : 0 < xe := by simp only [xe]; nlinarith
  have hxe1 : xe < 1 := by simp only [xe]; nlinarith
  have hxe_abs : |xe| < 1 := by rwa [abs_of_pos hxe0]
  have hneg_xe_abs : |-xe| < 1 := by rwa [abs_neg]
  have hxe_mem : ((xe : ℂ), (0 : ℂ)) ∈ boasDomain e := haxis xe hxe_abs
  have hneg_xe_mem : ((-(xe : ℂ)), (0 : ℂ)) ∈ boasDomain e := by
    have := haxis (-xe) hneg_xe_abs
    simpa using this
  have hreal_im : ∀ x : ℝ, |x| < 1 →
      (bergmanKernel (boasDomain e) ((x : ℂ), (0 : ℂ)) ((-(x : ℂ)), (0 : ℂ))).im = 0 := by
    intro x hx
    have h1 : ((x : ℂ), ((0 : ℝ) : ℂ)) ∈ boasDomain e := by simpa using haxis x hx
    have h2 : (((-x : ℝ) : ℂ), ((0 : ℝ) : ℂ)) ∈ boasDomain e := by
      simpa using haxis (-x) (by rwa [abs_neg])
    have him := bergmanKernel_im_eq_zero_of_real hopen hconj h1 h2
    simpa using him
  -- Imaginary part at ((xe, 0), (-xe, 0)) is 0
  have him_xe : (bergmanKernel (boasDomain e) (((1 - e ^ 2 : ℝ) : ℂ), 0)
      ((-(1 - e ^ 2 : ℝ) : ℂ), 0)).im = 0 := by
    simpa [xe] using hreal_im xe hxe_abs
  -- Real part at ((xe, 0), (-xe, 0)) is strictly negative via Hartogs reduction + SignEstimate
  have hre_xe : (bergmanKernel (boasDomain e) (((1 - e ^ 2 : ℝ) : ℂ), 0)
      ((-(1 - e ^ 2 : ℝ) : ℂ), 0)).re < 0 := by
    have hxp : ((1 - e ^ 2 : ℝ) : ℂ) ∈ unitDisk := by
      rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact hxe_abs
    have hxq : (-((1 - e ^ 2 : ℝ) : ℂ)) ∈ unitDisk := by
      rw [unitDisk, Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact hxe_abs
    have hhartogs := bergmanKernel_bergmanDomain_eq_weightedKernel
      (a := 3 / 4) (e := e) (by norm_num) he0 he1 hxp hxq
    have hneg_cast : ((-(1 - e ^ 2 : ℝ) : ℂ)) = -((1 - e ^ 2 : ℝ) : ℂ) := by simp
    change (bergmanKernel (bergmanDomain (3 / 4) e) (((1 - e ^ 2 : ℝ) : ℂ), 0)
      ((-(1 - e ^ 2 : ℝ) : ℂ), 0)).re < 0
    rw [hneg_cast, hhartogs]
    have hdiv_re : (weightedKernel (fiberRadius (3 / 4) e) ((1 - e ^ 2 : ℝ) : ℂ)
        (-((1 - e ^ 2 : ℝ) : ℂ)) / (2 * (Real.pi : ℂ) ^ 2)).re =
        (weightedKernel (fiberRadius (3 / 4) e) ((1 - e ^ 2 : ℝ) : ℂ)
          (-((1 - e ^ 2 : ℝ) : ℂ))).re / (2 * Real.pi ^ 2) := by
      have hcast : (2 * (Real.pi : ℂ) ^ 2) = (((2 * Real.pi ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, Complex.div_ofReal_re]
    rw [hdiv_re]
    exact div_neg_of_neg_of_pos (weightedKernel_neg_three_quarters he0 he) (by positivity)
  -- Real part at ((0, 0), (0, 0)) is strictly positive
  have hre_zero : 0 < (bergmanKernel (boasDomain e) ((0 : ℂ), 0) ((0 : ℂ), 0)).re :=
    bergmanKernel_diag_re_pos hopen hbdd (zero_mem_bergmanDomain hae)
  -- Apply Intermediate Value Theorem to the real slice φ(x) = Re K_{D_e}((x, 0), (-x, 0)) on [0, xe]
  let φ : ℝ → ℝ := fun x ↦ (bergmanKernel (boasDomain e) ((x : ℂ), 0) ((-(x : ℂ)), 0)).re
  have hφ_cont : ContinuousOn φ (Set.Icc 0 xe) := by
    refine bergmanKernel_real_slice_continuousOn hopen (fun x hx ↦ ?_)
    have hx_abs : |x| < 1 := by
      rw [abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 hxe1
    refine ⟨haxis x hx_abs, ?_⟩
    simpa using haxis (-x) (by rwa [abs_neg])
  have hφ0 : 0 < φ 0 := by simpa [φ] using hre_zero
  have hφxe : φ xe < 0 := by simpa [φ, xe] using hre_xe
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (φ xe) (φ 0) := ⟨hφxe.le, hφ0.le⟩
  obtain ⟨x, ⟨hx0, hxxe⟩, hφx⟩ := intermediate_value_Icc' hxe0.le hφ_cont hzero_mem
  have hx_pos : 0 < x := by
    refine lt_of_le_of_ne hx0 ?_
    intro h0
    subst h0
    linarith
  have hx_lt : x < xe := by
    refine lt_of_le_of_ne hxxe ?_
    intro h1
    subst h1
    linarith
  have hzero_val : bergmanKernel (boasDomain e) ((x : ℂ), 0) ((-x : ℂ), 0) = 0 := by
    apply Complex.ext
    · simpa [φ] using hφx
    · have hx_abs : |x| < 1 := by rw [abs_of_pos hx_pos]; exact hx_lt.trans hxe1
      simpa using hreal_im x hx_abs
  exact ⟨hopen, hbdd, hconv, hconn, haxis, him_xe, hre_xe, ⟨x, hx_pos, hx_lt, hzero_val⟩⟩

/-- **Boas (2000) Problem 5**: there exists a bounded open connected convex domain `Ω ⊂ ℂ²`
whose Bergman kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`. -/
theorem boas_problem_5 : BoasProblem5Statement := by
  let e : ℝ := (2 : ℝ)⁻¹ ^ (256 : ℕ)
  obtain ⟨hopen, hbdd, hconv, hconn, haxis, _, _, x, hx0, hxlt, hzero⟩ :=
    boasDomain_bergmanKernel_zero_family e (by positivity) le_rfl
  have hx1 : x < 1 := lt_trans hxlt (by norm_num [e])
  have hζ : ((x : ℂ), (0 : ℂ)) ∈ boasDomain e := haxis x (by rw [abs_of_pos hx0]; exact hx1)
  have hη : ((-x : ℂ), (0 : ℂ)) ∈ boasDomain e := by
    have := haxis (-x) (by rw [abs_neg, abs_of_pos hx0]; exact hx1)
    simpa using this
  exact ⟨boasDomain e, hopen, hbdd, hconv, hconn, ((x : ℂ), 0), hζ, ((-x : ℂ), 0), hη, hzero⟩

end TruthMines.LuQiKengBergmanZeros

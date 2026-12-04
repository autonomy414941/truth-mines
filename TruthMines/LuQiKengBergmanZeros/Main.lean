import TruthMines.LuQiKengBergmanZeros.SignEstimate
import TruthMines.LuQiKengBergmanZeros.StronglyConvexSmoothing
import TruthMines.LuQiKengBergmanZeros.Ramadanov

/-!
# End-to-End Proof of Theorems 1.2(a) and 1.3 and Boas (2000) Problem 5

This module assembles the complete proofs of Theorem 1.2(a) and Theorem 1.3 (`thm:smooth`, for all
`0 < e ≤ 2⁻²⁵⁶`; the separate `e = 10⁻⁶` case depends on Theorem 1.2(b) and is not formalized here)
from `papers/lu-qi-keng-bergman-kernel-zeros/main.tex`, resolving Problem 5 of
Boas (*J. Korean Math. Soc.* 37, 2000, no. 2, pp. 253–267, p. 265) both for the explicit convex
Hartogs family `D_e` and for its real-analytic strongly convex smoothing `D_{e,t}`:

* `boasDomain_bergmanKernel_zero_family : BoasDomainZeroFamilyStatement`: for every
  `0 < e ≤ 2⁻¹ ^ 256`, the bounded open connected convex domain `D_e = boasDomain e ⊂ ℂ²`
  contains `(-1, 1) × {0}`, its Bergman kernel is real and strictly negative at
  `((1 - e^2, 0), (-(1 - e^2), 0))`, and by the intermediate value theorem there exists
  `x ∈ (0, 1 - e^2)` with `bergmanKernel (boasDomain e) (x, 0) (-x, 0) = 0`.
* `boas_problem_5 : BoasProblem5Statement`: there exists a bounded open connected convex domain
  `Ω ⊂ ℂ²` whose Bergman kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`.
* `boasSmoothDomain_bergmanKernel_zero_family : StronglyConvexRealAnalyticZeroFamilyStatement`:
  for every `0 < e ≤ 2⁻¹ ^ 256`, the smoothed family `D_{e,t} = {ρ_t < 1}` satisfies all parts
  (i)–(iv) of Theorem 1.3, including real analyticity, uniform real Hessian lower bound
  `∇² ρ_t ≥ 2 t I₄`, regular real-analytic boundary `∂ D_{e,t} = {ρ_t = 1}`, monotone exhaustion
  `D_{e,t} ↑ D_e`, and interior Bergman kernel zeros for every sufficiently small `t > 0` via
  Ramadanov's theorem.
* `strongly_convex_real_analytic_boas_problem_5 : StronglyConvexRealAnalyticBoasProblem5Statement`:
  there exists a bounded open connected strongly convex domain `Ω = {ρ < 1} ⊂ ℂ²` with globally
  real-analytic regular defining function `ρ` (`∇² ρ ≥ c I₄`, `c > 0`, `D ρ ≠ 0` on `∂ Ω = {ρ = 1}`)
  whose Bergman kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`.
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

/-! ### Theorem 1.3 (`thm:smooth`): Strongly Convex Domains with Real-Analytic Boundary -/

/-- Statement of **Theorem 1.3** (`thm:smooth`) from
`papers/lu-qi-keng-bergman-kernel-zeros/main.tex` for all `0 < e ≤ 2⁻²⁵⁶`:
for every such `e`, the smooth defining family `ρ_t = smoothDefining (3 / 4) e t` and domains
`D_{e,t} = boasSmoothDomain e t = {ρ_t < 1}` satisfy:
(i) real analyticity on `ℂ² ≃ ℝ⁴`, real Hessian lower bound `D² ρ_t(p)[v, v] ≥ 2 t (|v₁|² + |v₂|²)`,
    and conjugation symmetry `ρ_t(conj z, conj w) = ρ_t(z, w)` for all `t > 0`;
(ii) monotonicity in `t`, quantitative enclosure `ρ₀ ≤ ρ_t ≤ ρ₀ + t (R + 5 / 2)`, and pointwise
     convergence `ρ_t(p) → ρ₀(p)` as `t → 0⁺`;
(iii) for all `0 < t < (1 - (3 / 4) e) / 3`, `D_{e,t}` is a bounded open connected convex domain
      with regular real-analytic boundary `∂ D_{e,t} = {ρ_t = 1}` where `D ρ_t ≠ 0`, monotone
      nesting `D_{e,t} ⊆ D_{e,t'}` for `0 < t' ≤ t`, and exhaustion `⋃_{t > 0} D_{e,t} = D_e`;
(iv) there exists `0 < t₁ ≤ (1 - (3 / 4) e) / 3` such that for every `0 < t < t₁` there exists
     `0 < x < 1` with `(±x, 0) ∈ D_{e,t}` and `bergmanKernel (boasSmoothDomain e t) (x, 0) (-x, 0) = 0`. -/
def StronglyConvexRealAnalyticZeroFamilyStatement : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ (2 : ℝ)⁻¹ ^ (256 : ℕ) →
    (∀ t : ℝ, 0 < t →
      AnalyticOnNhd ℝ (smoothDefining (3 / 4) e t) Set.univ ∧
      (∀ p v : ℂ × ℂ,
        2 * t * euclidSq v ≤
          fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothDefining (3 / 4) e t) q v) p v) ∧
      (∀ p : ℂ × ℂ, smoothDefining (3 / 4) e t (conjProd p) = smoothDefining (3 / 4) e t p)) ∧
    (∀ t' t : ℝ, 0 ≤ t' → t' ≤ t →
      ∀ p : ℂ × ℂ, smoothDefining (3 / 4) e t' p ≤ smoothDefining (3 / 4) e t p) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℂ × ℂ,
      rawDefining (3 / 4) e p ≤ smoothDefining (3 / 4) e t p ∧
      smoothDefining (3 / 4) e t p ≤ rawDefining (3 / 4) e p + t * (euclidSq p + 5 / 2)) ∧
    (∀ p : ℂ × ℂ,
      Tendsto (fun t : ℝ ↦ smoothDefining (3 / 4) e t p) (𝓝[>] 0) (𝓝 (rawDefining (3 / 4) e p))) ∧
    (∀ t : ℝ, 0 < t → t < (1 - (3 / 4) * e) / 3 →
      IsOpen (boasSmoothDomain e t) ∧
      Bornology.IsBounded (boasSmoothDomain e t) ∧
      Convex ℝ (boasSmoothDomain e t) ∧
      IsConnected (boasSmoothDomain e t) ∧
      frontier (boasSmoothDomain e t) = {p : ℂ × ℂ | smoothDefining (3 / 4) e t p = 1} ∧
      (∀ p ∈ frontier (boasSmoothDomain e t), fderiv ℝ (smoothDefining (3 / 4) e t) p ≠ 0)) ∧
    (∀ t' t : ℝ, 0 < t' → t' ≤ t → boasSmoothDomain e t ⊆ boasSmoothDomain e t') ∧
    ((⋃ t : {t : ℝ // 0 < t}, boasSmoothDomain e t.1) = boasDomain e) ∧
    (∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ (1 - (3 / 4) * e) / 3 ∧
      ∀ t : ℝ, 0 < t → t < t₁ →
        ∃ x : ℝ, 0 < x ∧ x < 1 ∧
          ((x : ℂ), (0 : ℂ)) ∈ boasSmoothDomain e t ∧
          ((-x : ℂ), (0 : ℂ)) ∈ boasSmoothDomain e t ∧
          bergmanKernel (boasSmoothDomain e t) ((x : ℂ), 0) ((-x : ℂ), 0) = 0)

/-- Existential corollary of Theorem 1.3: there exists a bounded open connected convex domain
`Ω ⊂ ℂ²` defined as a sublevel set `Ω = {ρ < 1}` of a globally real-analytic function `ρ : ℂ² → ℝ`
with uniformly positive-definite real Hessian `D² ρ(p)[v, v] ≥ c (|v₁|² + |v₂|²)` (`c > 0`),
regular real-analytic boundary `∂ Ω = {ρ = 1}` (`D ρ ≠ 0` on `∂ Ω`), and interior points
`ζ, η ∈ Ω` with `bergmanKernel Ω ζ η = 0`. -/
def StronglyConvexRealAnalyticBoasProblem5Statement : Prop :=
  ∃ (Ω : Set (ℂ × ℂ)) (ρ : ℂ × ℂ → ℝ) (c : ℝ),
    0 < c ∧
    Ω = {p : ℂ × ℂ | ρ p < 1} ∧
    IsOpen Ω ∧
    Bornology.IsBounded Ω ∧
    Convex ℝ Ω ∧
    IsConnected Ω ∧
    AnalyticOnNhd ℝ ρ Set.univ ∧
    (∀ p v : ℂ × ℂ, c * euclidSq v ≤ fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ ρ q v) p v) ∧
    frontier Ω = {p : ℂ × ℂ | ρ p = 1} ∧
    (∀ p ∈ frontier Ω, fderiv ℝ ρ p ≠ 0) ∧
    ∃ ζ ∈ Ω, ∃ η ∈ Ω, bergmanKernel Ω ζ η = 0

/-- **Theorem 1.3 (`thm:smooth`)**: for every `0 < e ≤ 2⁻²⁵⁶`, the real-analytic strongly convex
smoothing `D_{e,t} = boasSmoothDomain e t` satisfies parts (i)–(iii) and has an interior Bergman
kernel zero `((x, 0), (-x, 0))` for every sufficiently small `t > 0` by Ramadanov's theorem and
the intermediate value theorem. -/
theorem boasSmoothDomain_bergmanKernel_zero_family :
    StronglyConvexRealAnalyticZeroFamilyStatement := by
  intro e he0 he
  have he1 : e < 1 := lt_of_le_of_lt he (by norm_num)
  have ha0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  -- Part (i)
  have hpart1 : ∀ t : ℝ, 0 < t →
      AnalyticOnNhd ℝ (smoothDefining (3 / 4) e t) Set.univ ∧
      (∀ p v : ℂ × ℂ,
        2 * t * euclidSq v ≤
          fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothDefining (3 / 4) e t) q v) p v) ∧
      (∀ p : ℂ × ℂ, smoothDefining (3 / 4) e t (conjProd p) = smoothDefining (3 / 4) e t p) :=
    fun t ht ↦ ⟨analyticOnNhd_smoothDefining ht, hessian_smoothDefining_ge he1.le ht,
      smoothDefining_conjProd (3 / 4) e t⟩
  -- Part (ii)
  have hpart2_mono : ∀ t' t : ℝ, 0 ≤ t' → t' ≤ t →
      ∀ p : ℂ × ℂ, smoothDefining (3 / 4) e t' p ≤ smoothDefining (3 / 4) e t p :=
    fun t' t ht' htt p ↦ smoothDefining_mono_t he1.le ht' htt p
  have hpart2_bounds : ∀ t : ℝ, 0 ≤ t → ∀ p : ℂ × ℂ,
      rawDefining (3 / 4) e p ≤ smoothDefining (3 / 4) e t p ∧
      smoothDefining (3 / 4) e t p ≤ rawDefining (3 / 4) e p + t * (euclidSq p + 5 / 2) :=
    fun t ht p ↦ ⟨rawDefining_le_smoothDefining he1.le ht p,
      smoothDefining_le_rawDefining_add he0.le he1.le ht p⟩
  have hpart2_tendsto : ∀ p : ℂ × ℂ,
      Tendsto (fun t : ℝ ↦ smoothDefining (3 / 4) e t p) (𝓝[>] 0) (𝓝 (rawDefining (3 / 4) e p)) := by
    intro p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h := fun t : ℝ ↦ rawDefining (3 / 4) e p + t * (euclidSq p + 5 / 2))
      tendsto_const_nhds ?_ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hmul : Tendsto (fun t : ℝ ↦ rawDefining (3 / 4) e p + t * (euclidSq p + 5 / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (rawDefining (3 / 4) e p + 0 * (euclidSq p + 5 / 2))) :=
        tendsto_const_nhds.add (h0.mul_const _)
      simpa using hmul
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact rawDefining_le_smoothDefining he1.le (le_of_lt ht) p
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact smoothDefining_le_rawDefining_add he0.le he1.le (le_of_lt ht) p
  -- Part (iii)
  have hpart3_geom : ∀ t : ℝ, 0 < t → t < (1 - (3 / 4) * e) / 3 →
      IsOpen (boasSmoothDomain e t) ∧
      Bornology.IsBounded (boasSmoothDomain e t) ∧
      Convex ℝ (boasSmoothDomain e t) ∧
      IsConnected (boasSmoothDomain e t) ∧
      frontier (boasSmoothDomain e t) = {p : ℂ × ℂ | smoothDefining (3 / 4) e t p = 1} ∧
      (∀ p ∈ frontier (boasSmoothDomain e t), fderiv ℝ (smoothDefining (3 / 4) e t) p ≠ 0) := by
    intro t ht0 ht
    refine ⟨isOpen_smoothDomain ht0, isBounded_smoothDomain he1.le ht0.le,
      convex_smoothDomain he1.le ht0.le, isConnected_smoothDomain ha0 he0.le he1.le ht0.le ht,
      frontier_smoothDomain_eq ha0 he0.le he1.le ht0 ht, ?_⟩
    intro p hp
    rw [boasSmoothDomain, frontier_smoothDomain_eq ha0 he0.le he1.le ht0 ht, Set.mem_ofPred_eq] at hp
    exact fderiv_smoothDefining_ne_zero_on_level ha0 he0.le he1.le ht0 ht hp
  have hpart3_anti : ∀ t' t : ℝ, 0 < t' → t' ≤ t → boasSmoothDomain e t ⊆ boasSmoothDomain e t' :=
    fun _ _ ht' htt ↦ smoothDomain_antitone he1.le ht'.le htt
  have hpart3_union : (⋃ t : {t : ℝ // 0 < t}, boasSmoothDomain e t.1) = boasDomain e :=
    iUnion_smoothDomain_eq he0.le he1.le
  -- Part (iv): Ramadanov convergence + intermediate value theorem on [0, 1 - e²]
  obtain ⟨_, _, _, _, haxis, _, hre_xe, _⟩ := boasDomain_bergmanKernel_zero_family e he0 he
  let xe : ℝ := 1 - e ^ 2
  have hxe0 : 0 < xe := by simp only [xe]; nlinarith
  have hxe1 : xe < 1 := by simp only [xe]; nlinarith
  have hxe_abs : |xe| < 1 := by rwa [abs_of_pos hxe0]
  let P : ℂ × ℂ := ((xe : ℂ), (0 : ℂ))
  let Q : ℂ × ℂ := ((-(xe : ℂ)), (0 : ℂ))
  have hP : P ∈ boasDomain e := haxis xe hxe_abs
  have hQ : Q ∈ boasDomain e := by
    have := haxis (-xe) (by rwa [abs_neg])
    simpa [Q] using this
  have hre_PQ : (bergmanKernel (boasDomain e) P Q).re < 0 := by
    simpa [P, Q, xe] using hre_xe
  obtain ⟨tP, htP, hmemP⟩ := eventually_mem_smoothDomain (a := 3 / 4) he0.le he1.le hP
  obtain ⟨tQ, htQ, hmemQ⟩ := eventually_mem_smoothDomain (a := 3 / 4) he0.le he1.le hQ
  have hram : Tendsto (fun t : ℝ ↦ bergmanKernel (boasSmoothDomain e t) P Q)
      (𝓝[>] 0) (𝓝 (bergmanKernel (boasDomain e) P Q)) :=
    ramadanov_tendsto_nhdsWithin_zero
      (fun t ht ↦ isOpen_smoothDomain ht)
      (fun _ _ ht' htt ↦ smoothDomain_antitone he1.le ht'.le htt)
      (fun t ht ↦ smoothDomain_subset_bergmanDomain he1.le ht.le)
      (fun p hp ↦ by
        obtain ⟨t₀, ht₀, hm⟩ := eventually_mem_smoothDomain he0.le he1.le hp
        exact ⟨t₀, ht₀, fun t ht0 htt ↦ hm t ht0.le htt⟩)
      hP hQ
  have hram_re : Tendsto (fun t : ℝ ↦ (bergmanKernel (boasSmoothDomain e t) P Q).re)
      (𝓝[>] 0) (𝓝 (bergmanKernel (boasDomain e) P Q).re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hram
  obtain ⟨t_neg, ht_neg, hneg⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp hram_re) (-(bergmanKernel (boasDomain e) P Q).re)
      (neg_pos.mpr hre_PQ)
  let t₁ : ℝ := min ((1 - (3 / 4) * e) / 3) (min tP (min tQ t_neg))
  have ht₁_pos : 0 < t₁ := lt_min (by linarith) (lt_min htP (lt_min htQ ht_neg))
  have ht₁_le : t₁ ≤ (1 - (3 / 4) * e) / 3 := min_le_left _ _
  have hpart4 : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ (1 - (3 / 4) * e) / 3 ∧
      ∀ t : ℝ, 0 < t → t < t₁ →
        ∃ x : ℝ, 0 < x ∧ x < 1 ∧
          ((x : ℂ), (0 : ℂ)) ∈ boasSmoothDomain e t ∧
          ((-x : ℂ), (0 : ℂ)) ∈ boasSmoothDomain e t ∧
          bergmanKernel (boasSmoothDomain e t) ((x : ℂ), 0) ((-x : ℂ), 0) = 0 := by
    refine ⟨t₁, ht₁_pos, ht₁_le, ?_⟩
    intro t ht0 htt₁
    have ht_bound : t < (1 - (3 / 4) * e) / 3 := lt_of_lt_of_le htt₁ ht₁_le
    have ht_P : t < tP := lt_of_lt_of_le htt₁ ((min_le_right _ _).trans (min_le_left _ _))
    have ht_Q : t < tQ := lt_of_lt_of_le htt₁
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ht_neg' : t < t_neg := lt_of_lt_of_le htt₁
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hopen_t : IsOpen (boasSmoothDomain e t) := isOpen_smoothDomain ht0
    have hbdd_t : Bornology.IsBounded (boasSmoothDomain e t) := isBounded_smoothDomain he1.le ht0.le
    have hconv_t : Convex ℝ (boasSmoothDomain e t) := convex_smoothDomain he1.le ht0.le
    have h0_mem : (0 : ℂ × ℂ) ∈ boasSmoothDomain e t :=
      zero_mem_smoothDomain ha0 he0.le he1.le ht0.le ht_bound
    have hP_mem : P ∈ boasSmoothDomain e t := hmemP t ht0.le ht_P
    have hQ_mem : Q ∈ boasSmoothDomain e t := hmemQ t ht0.le ht_Q
    have hseg : ∀ x ∈ Set.Icc (0 : ℝ) xe,
        ((x : ℂ), (0 : ℂ)) ∈ boasSmoothDomain e t ∧
        ((-(x : ℂ)), (0 : ℂ)) ∈ boasSmoothDomain e t := by
      intro x ⟨hx0, hxxe⟩
      let s : ℝ := x / xe
      have hs0 : 0 ≤ s := div_nonneg hx0 hxe0.le
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hxe0).mpr hxxe)
      have hsum : (1 - s) + s = 1 := by ring
      have h1 : (1 - s) • (0 : ℂ × ℂ) + s • P = ((x : ℂ), (0 : ℂ)) := by
        refine Prod.ext ?_ (by simp [P])
        simp only [Prod.smul_fst, smul_zero, zero_add, P, Complex.real_smul, s]
        exact_mod_cast div_mul_cancel₀ x hxe0.ne'
      have h2 : (1 - s) • (0 : ℂ × ℂ) + s • Q = ((-(x : ℂ)), (0 : ℂ)) := by
        refine Prod.ext ?_ (by simp [Q])
        simp only [Prod.smul_fst, smul_zero, zero_add, Q, Complex.real_smul, mul_neg, s]
        congr 1
        exact_mod_cast div_mul_cancel₀ x hxe0.ne'
      exact ⟨h1 ▸ hconv_t h0_mem hP_mem hs1 hs0 hsum,
             h2 ▸ hconv_t h0_mem hQ_mem hs1 hs0 hsum⟩
    let φ : ℝ → ℝ := fun x ↦
      (bergmanKernel (boasSmoothDomain e t) ((x : ℂ), (0 : ℂ)) ((-(x : ℂ)), (0 : ℂ))).re
    have hφ_cont : ContinuousOn φ (Set.Icc 0 xe) :=
      bergmanKernel_real_slice_continuousOn hopen_t hseg
    have hφ0 : 0 < φ 0 := by
      have h0_pos := bergmanKernel_diag_re_pos hopen_t hbdd_t h0_mem
      simpa [φ, Prod.zero_eq_mk] using h0_pos
    have hφxe : φ xe < 0 := by
      have hdist : dist t 0 < t_neg := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht_neg'
      have hclose := hneg ht0 hdist
      rw [Real.dist_eq, abs_lt] at hclose
      change (bergmanKernel (boasSmoothDomain e t) P Q).re < 0
      linarith
    obtain ⟨x, ⟨hx0, hxxe⟩, hφx⟩ :=
      intermediate_value_Icc' hxe0.le hφ_cont ⟨hφxe.le, hφ0.le⟩
    have hx_pos : 0 < x := by
      refine lt_of_le_of_ne hx0 ?_
      intro h0; subst h0; linarith
    have hx_lt_xe : x < xe := by
      refine lt_of_le_of_ne hxxe ?_
      intro h1; subst h1; linarith
    have hx_mem := hseg x ⟨hx0, hxxe⟩
    have hzero_val : bergmanKernel (boasSmoothDomain e t) ((x : ℂ), 0) ((-x : ℂ), 0) = 0 := by
      apply Complex.ext
      · simpa [φ] using hφx
      · have h1 : ((x : ℂ), ((0 : ℝ) : ℂ)) ∈ boasSmoothDomain e t := by simpa using hx_mem.1
        have h2 : (((-x : ℝ) : ℂ), ((0 : ℝ) : ℂ)) ∈ boasSmoothDomain e t := by simpa using hx_mem.2
        have him := bergmanKernel_im_eq_zero_of_real hopen_t
          (fun _ hp ↦ smoothDomain_conj_inv hp) h1 h2
        simpa using him
    exact ⟨x, hx_pos, hx_lt_xe.trans hxe1, hx_mem.1, by simpa using hx_mem.2, hzero_val⟩
  exact ⟨hpart1, hpart2_mono, hpart2_bounds, hpart2_tendsto,
    hpart3_geom, hpart3_anti, hpart3_union, hpart4⟩

/-- **Strongly Convex Real-Analytic Solution to Boas (2000) Problem 5**: there exists a bounded
open connected strongly convex domain `Ω = {ρ < 1} ⊂ ℂ²` with a globally real-analytic regular
defining function `ρ` (`∇² ρ ≥ c I₄`, `c > 0`, `∂ Ω = {ρ = 1}`, `D ρ ≠ 0` on `∂ Ω`) whose Bergman
kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`. -/
theorem strongly_convex_real_analytic_boas_problem_5 :
    StronglyConvexRealAnalyticBoasProblem5Statement := by
  let e : ℝ := (2 : ℝ)⁻¹ ^ (256 : ℕ)
  obtain ⟨hpart1, _, _, _, hpart3_geom, _, _, t₁, ht₁_pos, ht₁_le, hpart4⟩ :=
    boasSmoothDomain_bergmanKernel_zero_family e (by positivity) le_rfl
  let t : ℝ := t₁ / 2
  have ht_pos : 0 < t := half_pos ht₁_pos
  have ht_lt : t < t₁ := half_lt_self ht₁_pos
  have ht_bound : t < (1 - (3 / 4) * e) / 3 := lt_of_lt_of_le ht_lt ht₁_le
  obtain ⟨hanal, hhess, _⟩ := hpart1 t ht_pos
  obtain ⟨hopen, hbdd, hconv, hconn, hfront, hreg⟩ := hpart3_geom t ht_pos ht_bound
  obtain ⟨x, _, _, hζ, hη, hzero⟩ := hpart4 t ht_pos ht_lt
  exact ⟨boasSmoothDomain e t, smoothDefining (3 / 4) e t, 2 * t, by linarith, rfl,
    hopen, hbdd, hconv, hconn, hanal, hhess, hfront, hreg,
    ((x : ℂ), 0), hζ, ((-x : ℂ), 0), hη, hzero⟩

end TruthMines.LuQiKengBergmanZeros

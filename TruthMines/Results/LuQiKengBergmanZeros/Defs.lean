module

public import TruthMines.Results.LuQiKengBergmanZeros.CauchyPolydisc
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Bergman Space, Bergman Kernel, and the Boas Problem 5 Domain Family `D_{a,e}`

This module gives the core definitions and foundational statements for the formalization of
Theorem 1.2(a) from `papers/lu-qi-keng-bergman-kernel-zeros/main.tex` (resolving Boas 2000
Problem 5):

* `bergmanSubspace Ω`: the Bergman space $A^2(\Omega)$ of square-integrable holomorphic functions
  on $\Omega \subseteq \mathbb{C}^2$, defined directly as a submodule of
  `MeasureTheory.Lp ℂ 2 (volume.restrict Ω)` via Mathlib's `DifferentiableOn ℂ`.
* `bergmanSubspace_isClosed`: $A^2(\Omega)$ is a closed subspace of $L^2(\Omega)$, hence a
  complex Hilbert space.
* `bergmanEvalCLM`: bounded point evaluation $\mathrm{ev}_p : A^2(\Omega) \to_L \mathbb{C}$
  for every $p \in \Omega$.
* `bergmanKernelFun` and `bergmanKernel`: the Bergman reproducing kernel $K_\Omega(\zeta, \eta)$
  constructed via the Riesz representation theorem (`InnerProductSpace.toDual ℂ`), together with
  the reproducing property `bergmanKernel_reproducing` and uniqueness
  `bergmanKernel_unique_reproducing`.
* `bergmanDomain a e` and `boasDomain e`: the family of bounded open connected convex domains
  $D_{a,e} = \{(z, w) \in \mathbb{C}^2 : |z| + |w| < 1 \land (1 - e)|\operatorname{Im} z| + |w| < 1 - ae\}$
  and $D_e = D_{3/4, e}$, together with their basic geometric properties.
* `BoasDomainZeroFamilyStatement` and `BoasProblem5Statement`: the exact target statements proved in
  `Main.lean`.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real

namespace TruthMines.LuQiKengBergmanZeros

/-! ### The Bergman space `A²(Ω)` -/

lemma bergmanRepFun_zero {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) {p : ℂ × ℂ} (hp : p ∈ Ω) :
    bergmanRepFun (0 : bergmanSubspace Ω) p = 0 :=
  bergmanRepFun_eq_of_differentiableOn hΩ 0 (differentiableOn_const 0)
    (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)) hp

/-- Construct an element of `bergmanSubspace Ω` from an explicit holomorphic $L^2$ function. -/
noncomputable def toBergmanSubspace {Ω : Set (ℂ × ℂ)} (F : ℂ × ℂ → ℂ)
    (hF : DifferentiableOn ℂ F Ω) (hMem : MemLp F 2 (volume.restrict Ω)) :
    bergmanSubspace Ω :=
  ⟨hMem.toLp F, F, hF, hMem.coeFn_toLp⟩

lemma bergmanRepFun_toBergmanSubspace {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) (hMem : MemLp F 2 (volume.restrict Ω))
    {p : ℂ × ℂ} (hp : p ∈ Ω) :
    bergmanRepFun (toBergmanSubspace F hF hMem) p = F p :=
  bergmanRepFun_eq_of_differentiableOn hΩ (toBergmanSubspace F hF hMem) hF hMem.coeFn_toLp hp

@[simp]
lemma bergmanEvalCLM_apply {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {p : ℂ × ℂ} (hp : p ∈ Ω) (f : bergmanSubspace Ω) :
    bergmanEvalCLM Ω hΩ p hp f = bergmanRepFun f p := rfl

lemma inner_bergmanKernelFun {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {η : ℂ × ℂ} (hη : η ∈ Ω) (f : bergmanSubspace Ω) :
    inner ℂ (bergmanKernelFun Ω hΩ η hη) f = bergmanRepFun f η := by
  let _ : CompleteSpace (bergmanSubspace Ω) := (bergmanSubspace_isClosed hΩ).completeSpace_coe
  exact InnerProductSpace.toDual_symm_apply

lemma bergmanKernel_eq {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {ζ η : ℂ × ℂ} (hζ : ζ ∈ Ω) (hη : η ∈ Ω) :
    bergmanKernel Ω ζ η = bergmanRepFun (bergmanKernelFun Ω hΩ η hη) ζ := by
  classical
  simp [bergmanKernel, hΩ, hζ, hη]

lemma bergmanKernel_eq_inner {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {ζ η : ℂ × ℂ} (hζ : ζ ∈ Ω) (hη : η ∈ Ω) :
    bergmanKernel Ω ζ η = inner ℂ (bergmanKernelFun Ω hΩ ζ hζ) (bergmanKernelFun Ω hΩ η hη) := by
  rw [bergmanKernel_eq hΩ hζ hη, inner_bergmanKernelFun hΩ hζ]

lemma bergmanKernel_differentiableOn_left {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {η : ℂ × ℂ} (hη : η ∈ Ω) :
    DifferentiableOn ℂ (fun ζ ↦ bergmanKernel Ω ζ η) Ω := by
  refine (bergmanRepFun_differentiableOn (bergmanKernelFun Ω hΩ η hη)).congr ?_
  intro ζ hζ
  exact bergmanKernel_eq hΩ hζ hη

/-- Reproducing property of the Bergman kernel: for every `f ∈ A²(Ω)` and `η ∈ Ω`,
`F(η) = ∫_Ω conj(K_Ω(ζ, η)) * F(ζ) dV(ζ)`. -/
theorem bergmanKernel_reproducing {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {f : bergmanSubspace Ω} {η : ℂ × ℂ} (hη : η ∈ Ω) :
    bergmanRepFun f η =
      ∫ ζ in Ω, starRingEnd ℂ (bergmanKernel Ω ζ η) * bergmanRepFun f ζ := by
  rw [← inner_bergmanKernelFun hΩ hη f]
  change inner ℂ (bergmanKernelFun Ω hΩ η hη).1 f.1 = _
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    bergmanRepFun_ae_eq (bergmanKernelFun Ω hΩ η hη), bergmanRepFun_ae_eq f] with ζ hζ hK hf
  rw [hK, hf, bergmanKernel_eq hΩ hζ hη, RCLike.inner_apply']

/-- Reproducing property stated directly for an explicit holomorphic $L^2$ function `F`. -/
theorem bergmanKernel_reproducing_memLp {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) (hMem : MemLp F 2 (volume.restrict Ω))
    {η : ℂ × ℂ} (hη : η ∈ Ω) :
    F η = ∫ ζ in Ω, starRingEnd ℂ (bergmanKernel Ω ζ η) * F ζ := by
  let f : bergmanSubspace Ω := toBergmanSubspace F hF hMem
  have hrep := bergmanKernel_reproducing hΩ (f := f) hη
  rw [bergmanRepFun_toBergmanSubspace hΩ hF hMem hη] at hrep
  rw [hrep]
  refine MeasureTheory.setIntegral_congr_fun hΩ.measurableSet (fun ζ hζ ↦ ?_)
  rw [bergmanRepFun_toBergmanSubspace hΩ hF hMem hζ]

/-- Uniqueness of the Bergman reproducing kernel: any holomorphic $L^2$ function `K` reproducing
point evaluation at `η` on `A²(Ω)` agrees with `ζ ↦ bergmanKernel Ω ζ η` on `Ω`. -/
theorem bergmanKernel_unique_reproducing {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {η : ℂ × ℂ} (hη : η ∈ Ω) {K : ℂ × ℂ → ℂ}
    (hK_diff : DifferentiableOn ℂ K Ω) (hK_mem : MemLp K 2 (volume.restrict Ω))
    (hrep : ∀ f : bergmanSubspace Ω,
      bergmanRepFun f η = ∫ ζ in Ω, starRingEnd ℂ (K ζ) * bergmanRepFun f ζ)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ Ω) :
    K ζ = bergmanKernel Ω ζ η := by
  let k : bergmanSubspace Ω := toBergmanSubspace K hK_diff hK_mem
  have hk_inner : ∀ f : bergmanSubspace Ω, inner ℂ k f = inner ℂ (bergmanKernelFun Ω hΩ η hη) f := by
    intro f
    rw [inner_bergmanKernelFun hΩ hη f, hrep f]
    change inner ℂ k.1 f.1 = _
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet,
      bergmanRepFun_ae_eq k, bergmanRepFun_ae_eq f] with z hz hk hf
    rw [hk, hf, bergmanRepFun_toBergmanSubspace hΩ hK_diff hK_mem hz, RCLike.inner_apply']
  have hk_eq : k = bergmanKernelFun Ω hΩ η hη := by
    apply ext_inner_right ℂ
    exact hk_inner
  calc
    K ζ = bergmanRepFun k ζ := (bergmanRepFun_toBergmanSubspace hΩ hK_diff hK_mem hζ).symm
    _ = bergmanRepFun (bergmanKernelFun Ω hΩ η hη) ζ := by rw [hk_eq]
    _ = bergmanKernel Ω ζ η := (bergmanKernel_eq hΩ hζ hη).symm

lemma isOpen_bergmanDomain (a e : ℝ) : IsOpen (bergmanDomain a e) := by
  have h1 : IsOpen {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ < 1} :=
    isOpen_lt ((continuous_norm.comp continuous_fst).add (continuous_norm.comp continuous_snd))
      continuous_const
  have h2 : IsOpen {p : ℂ × ℂ | (1 - e) * |p.1.im| + ‖p.2‖ < 1 - a * e} :=
    isOpen_lt ((continuous_const.mul (continuous_abs.comp (Complex.continuous_im.comp continuous_fst))).add
      (continuous_norm.comp continuous_snd)) continuous_const
  exact h1.inter h2

lemma isBounded_bergmanDomain (a e : ℝ) : Bornology.IsBounded (bergmanDomain a e) := by
  refine Metric.isBounded_ball (x := (0 : ℂ × ℂ)) (r := 1) |>.subset ?_
  intro ⟨z, w⟩ ⟨h1, _⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  have hz : ‖z‖ < 1 := by linarith [norm_nonneg w]
  have hw : ‖w‖ < 1 := by linarith [norm_nonneg z]
  exact max_lt hz hw

lemma convex_bergmanDomain {a e : ℝ} (he : e ≤ 1) : Convex ℝ (bergmanDomain a e) := by
  intro p hp q hq t s ht hs hts
  have h1e : 0 ≤ 1 - e := by linarith
  have hnorm1 : ‖(t • p + s • q).1‖ + ‖(t • p + s • q).2‖ < 1 := by
    have ha : ‖t • p.1 + s • q.1‖ ≤ t * ‖p.1‖ + s * ‖q.1‖ := by
      calc ‖t • p.1 + s • q.1‖ ≤ ‖t • p.1‖ + ‖s • q.1‖ := norm_add_le _ _
        _ = t * ‖p.1‖ + s * ‖q.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht, abs_of_nonneg hs]
    have hb : ‖t • p.2 + s • q.2‖ ≤ t * ‖p.2‖ + s * ‖q.2‖ := by
      calc ‖t • p.2 + s • q.2‖ ≤ ‖t • p.2‖ + ‖s • q.2‖ := norm_add_le _ _
        _ = t * ‖p.2‖ + s * ‖q.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht, abs_of_nonneg hs]
    have hstrict : t * (‖p.1‖ + ‖p.2‖) + s * (‖q.1‖ + ‖q.2‖) < t * 1 + s * 1 := by
      by_cases ht0 : t = 0
      · subst ht0; simp at hts; subst hts; linarith [hq.1]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hlt1 : t * (‖p.1‖ + ‖p.2‖) < t * 1 := mul_lt_mul_of_pos_left hp.1 ht_pos
        have hle2 : s * (‖q.1‖ + ‖q.2‖) ≤ s * 1 := mul_le_mul_of_nonneg_left hq.1.le hs
        linarith
    have hsum : t * 1 + s * 1 = 1 := by linarith
    change ‖t • p.1 + s • q.1‖ + ‖t • p.2 + s • q.2‖ < 1
    linarith
  have hnorm2 : (1 - e) * |(t • p + s • q).1.im| + ‖(t • p + s • q).2‖ < 1 - a * e := by
    have him : |(t • p.1 + s • q.1).im| ≤ t * |p.1.im| + s * |q.1.im| := by
      have heq : (t • p.1 + s • q.1).im = t * p.1.im + s * q.1.im := by
        simp [Complex.real_smul]
      rw [heq]
      calc |t * p.1.im + s * q.1.im| ≤ |t * p.1.im| + |s * q.1.im| := abs_add_le _ _
        _ = t * |p.1.im| + s * |q.1.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hs]
    have hb : ‖t • p.2 + s • q.2‖ ≤ t * ‖p.2‖ + s * ‖q.2‖ := by
      calc ‖t • p.2 + s • q.2‖ ≤ ‖t • p.2‖ + ‖s • q.2‖ := norm_add_le _ _
        _ = t * ‖p.2‖ + s * ‖q.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht, abs_of_nonneg hs]
    have hmul : (1 - e) * |(t • p.1 + s • q.1).im| ≤
        t * ((1 - e) * |p.1.im|) + s * ((1 - e) * |q.1.im|) := by
      have := mul_le_mul_of_nonneg_left him h1e
      linarith
    have hstrict :
        t * ((1 - e) * |p.1.im| + ‖p.2‖) + s * ((1 - e) * |q.1.im| + ‖q.2‖) <
        t * (1 - a * e) + s * (1 - a * e) := by
      by_cases ht0 : t = 0
      · subst ht0; simp at hts; subst hts; linarith [hq.2]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hlt1 : t * ((1 - e) * |p.1.im| + ‖p.2‖) < t * (1 - a * e) :=
          mul_lt_mul_of_pos_left hp.2 ht_pos
        have hle2 : s * ((1 - e) * |q.1.im| + ‖q.2‖) ≤ s * (1 - a * e) :=
          mul_le_mul_of_nonneg_left hq.2.le hs
        linarith
    have hsum : t * (1 - a * e) + s * (1 - a * e) = 1 - a * e := by
      calc t * (1 - a * e) + s * (1 - a * e) = (t + s) * (1 - a * e) := by ring
        _ = 1 - a * e := by rw [hts, one_mul]
    change (1 - e) * |(t • p.1 + s • q.1).im| + ‖t • p.2 + s • q.2‖ < 1 - a * e
    linarith
  exact ⟨hnorm1, hnorm2⟩

lemma mem_bergmanDomain_real_axis {a e x : ℝ} (hae : a * e < 1) (hx : |x| < 1) :
    ((x : ℂ), (0 : ℂ)) ∈ bergmanDomain a e := by
  refine ⟨?_, ?_⟩
  · simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  · simp; linarith

lemma zero_mem_bergmanDomain {a e : ℝ} (hae : a * e < 1) :
    ((0 : ℂ), (0 : ℂ)) ∈ bergmanDomain a e := by
  simpa using mem_bergmanDomain_real_axis hae (by norm_num : |(0 : ℝ)| < 1)

lemma isConnected_bergmanDomain {a e : ℝ} (he : e ≤ 1) (hae : a * e < 1) :
    IsConnected (bergmanDomain a e) :=
  ⟨⟨(0, 0), zero_mem_bergmanDomain hae⟩, (convex_bergmanDomain he).isPreconnected⟩

lemma bergmanDomain_conj_inv {a e : ℝ} {z w : ℂ} (h : (z, w) ∈ bergmanDomain a e) :
    (starRingEnd ℂ z, starRingEnd ℂ w) ∈ bergmanDomain a e := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simpa [Complex.norm_conj] using h1
  · simpa [Complex.norm_conj, Complex.conj_im, abs_neg] using h2

end TruthMines.LuQiKengBergmanZeros

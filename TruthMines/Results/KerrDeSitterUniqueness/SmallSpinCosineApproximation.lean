/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Positive latitude derivatives can be approximated by finite cosine
polynomials with exactly the prescribed total integral. The zero mode
is corrected before constructing the harmonic strip extension. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real MeasureTheory Polynomial
open scoped Interval Polynomial BigOperators
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

def cosPoly (N:ℕ)(c:ℕ→ℝ)(y:ℝ):ℝ:=∑ n ∈ Finset.range N,c n*cos (n*y)
theorem cosPoly_cont (N:ℕ)(c:ℕ→ℝ):Continuous (cosPoly N c):=by
  unfold cosPoly
  exact continuous_finsetSum _ fun n _=>continuous_const.mul
    (continuous_cos.comp (continuous_const.mul continuous_id))

theorem cosine_approx {f:ℝ→ℝ}(hf:ContinuousOn f (Icc 0 π)){ε:ℝ}(he:0<ε):
    ∃ N:ℕ, 0<N ∧ ∃ c:ℕ→ℝ, ∀ y∈Icc 0 π, |cosPoly N c y-f y|<ε:=by
  let g:=fun z=>f (arccos z)
  have hg:ContinuousOn g (Icc (-1:ℝ) 1):=
    hf.comp continuous_arccos.continuousOn
      (fun z _=>⟨arccos_nonneg z,arccos_le_pi z⟩)
  obtain ⟨p,hp⟩:=exists_polynomial_near_of_continuousOn (-1) 1 g hg ε he
  let N:=p.natDegree+1
  have hmem : p ∈ degreeLT ℝ N := by
    rw [mem_degreeLT]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self p.natDegree)
  rw [← Sequence.span_degreeLT (Chebyshev.chebyshevTSequence ℝ) (by simp),
    show Set.Iio N=(↑(Finset.range N):Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c,hc⟩:=hmem
  refine ⟨N,by unfold N;omega,c,?_⟩
  intro y hy
  have h:=hp (cos y) (cos_mem_Icc y)
  have E0:g (cos y)=f y:=by unfold g;rw [arccos_cos hy.1 hy.2]
  rw [E0] at h
  have E: p.eval (cos y)=cosPoly N c y:=by
    rw [←hc,eval_finsetSum]
    simp [cosPoly,Chebyshev.chebyshevTSequence,Chebyshev.T_real_cos]
  rwa [E] at h

theorem integral_cosMode {n:ℕ}(hn:n≠0):
    (∫ y in (0:ℝ)..π,cos (n*y))=0:=by
  rw [intervalIntegral.integral_comp_mul_left _ (show (n:ℝ)≠0 by exact_mod_cast hn)]
  simp [integral_cos,sin_nat_mul_pi]

theorem integral_cosPoly {N:ℕ}(hN:0<N)(c:ℕ→ℝ):
    (∫ y in (0:ℝ)..π,cosPoly N c y)=π*c 0:=by
  unfold cosPoly
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_eq_single 0]
    · simp [mul_comm]
    · intro n hn h0
      rw [integral_cosMode h0,mul_zero]
    · simp [Finset.mem_range,hN]
  · intro n hn
    exact (continuous_const.mul (continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _

def normalizedCosPoly (N:ℕ)(c:ℕ→ℝ)(y:ℝ) : ℝ :=
  1+∑ n∈(Finset.range N).erase 0,c n*cos (n*y)

theorem normalizedCosPoly_eq {N:ℕ}(hN:0<N)(c:ℕ→ℝ)(y:ℝ):
    normalizedCosPoly N c y=cosPoly N c y+1-c 0:=by
  unfold normalizedCosPoly cosPoly
  have e:=Finset.sum_erase_add (s:=Finset.range N) (a:=0)
    (f:=fun n:ℕ=>c n*cos (n*y)) (Finset.mem_range.mpr hN)
  simp only [Nat.cast_zero,zero_mul,cos_zero,mul_one] at e
  linarith

theorem normalized_cosine_approx {f:ℝ→ℝ}(hf:ContinuousOn f (Icc 0 π))
    (hm:(∫ y in (0:ℝ)..π,f y)=π){ε:ℝ}(he:0<ε):
    ∃ N:ℕ,0<N ∧ ∃ c:ℕ→ℝ,∀ y∈Icc 0 π, |normalizedCosPoly N c y-f y|<ε:=by
  obtain ⟨N,hN,c,hc⟩:=cosine_approx hf (half_pos he)
  have hcont := cosPoly_cont N c
  have fI : IntervalIntegrable f volume 0 π := hf.intervalIntegrable_of_Icc pi_pos.le
  have pI : IntervalIntegrable (cosPoly N c) volume 0 π := hcont.intervalIntegrable 0 π
  have bd:∀ y∈Icc 0 π, -(ε/2)≤cosPoly N c y-f y ∧ cosPoly N c y-f y≤ε/2:=
    fun y hy=>⟨(abs_lt.mp (hc y hy)).1.le,(abs_lt.mp (hc y hy)).2.le⟩
  have L:=intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le
    (intervalIntegrable_const (c:= -(ε/2))) (pI.sub fI) (fun y hy=>(bd y hy).1)
  have R:=intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le
    (pI.sub fI) (intervalIntegrable_const (c:=ε/2)) (fun y hy=>(bd y hy).2)
  rw [intervalIntegral.integral_sub pI fI,integral_cosPoly hN,hm,
    intervalIntegral.integral_const,sub_zero] at L R
  simp only [smul_eq_mul] at L R
  have h0: |1-c 0|≤ε/2:=by
    rw [abs_le]
    constructor
    · by_contra! hn
      nlinarith [mul_pos pi_pos (sub_pos.mpr hn)]
    · by_contra! hn
      nlinarith [mul_pos pi_pos (sub_pos.mpr hn)]
  refine ⟨N,hN,c,fun y hy=>?_⟩
  rw [normalizedCosPoly_eq hN]
  calc
    _=|cosPoly N c y-f y+(1-c 0)|:=by congr 1;ring
    _≤|cosPoly N c y-f y|+|1-c 0|:=abs_add_le ..
    _<ε:=by linarith [hc y hy,h0]
end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

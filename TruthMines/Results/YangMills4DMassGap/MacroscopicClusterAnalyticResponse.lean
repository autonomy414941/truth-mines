/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.MacroscopicClusterResponse
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # The complex-neighborhood sufficient condition for the response

The actual weighted site bound holds on one fixed complex disk.
For each finite set of cluster labels, align the phases of their
derivatives at the center of the chosen Cauchy circle. The same
site bound controls this finite analytic sum, so Cauchy's estimate
bounds the finite absolute derivative sum. The nonnegative
finite-sum criterion then gives the full weighted derivative
bound, with factor 4/R on the entire physical interpolation.
This is the analytic form of the contour argument, not a sum of
independently maximized cluster weights.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter Finset MeasureTheory Complex
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.InterpolatedResponse

private def alignPhase (z:ℂ):ℂ:=if z=0 then 0 else star z/(‖z‖:ℂ)

private theorem norm_alignPhase_le (z:ℂ):‖alignPhase z‖≤1:=by
  unfold alignPhase
  by_cases h:z=0
  · simp [h]
  · rw [ite_eq_right h,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

private theorem alignPhase_mul (z:ℂ):alignPhase z*z=(‖z‖:ℂ):=by
  unfold alignPhase
  by_cases h:z=0
  · simp [h]
  · rw [ite_eq_right h,div_mul_eq_mul_div]
    have H:star z*z=(‖z‖:ℂ)^2:=by
      rw [←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq]
      exact Complex.normSq_eq_conj_mul_self.symm
    rw [H]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)]

/-- A single complex neighborhood bounds the sum of the norms of
all the weighted derivatives on its half disk. -/
theorem weighted_cauchy_derivative {J:Type*}
    (Φ:J→ℂ→ℂ)(w:J→ℝ)(hw:∀j,0≤w j){R M:ℝ}(hR:0<R)(_hM:0≤M)
    (hΦ:∀j,DifferentiableOn ℂ (Φ j) (ball 0 R))
    (hbound:∀z∈ball (0:ℂ) R,Summable (fun j=>w j*‖Φ j z‖)∧
      (∑' j,w j*‖Φ j z‖)≤M)
    {z:ℂ}(hz:‖z‖≤R/2):
    Summable (fun j=>w j*‖deriv (Φ j) z‖)∧(∑' j,w j*‖deriv (Φ j) z‖)≤4*M/R:=by
  classical
  have hz0:z∈ball (0:ℂ) R:=by
    rw [mem_ball,dist_zero_right]
    linarith only [hz,hR]
  have hsub:closedBall z (R/4)⊆ball (0:ℂ) R:=by
    intro u hu
    rw [mem_closedBall] at hu
    rw [mem_ball]
    have H:=dist_triangle u z 0
    simp only [dist_zero_right] at H ⊢
    linarith only [H,hu,hz,hR]
  have hfin(u:Finset J):∑ j∈u,w j*‖deriv (Φ j) z‖≤4*M/R:=by
    let α:=fun j=>(w j:ℂ)*alignPhase (deriv (Φ j) z)
    let G:=fun v:ℂ=>∑ j∈u,α j*Φ j v
    have hα(j:J):‖α j‖≤w j:=by
      unfold α
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw j)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_alignPhase_le _) (hw j)
    have hGdiff:DifferentiableOn ℂ G (ball 0 R):=
      DifferentiableOn.fun_sum fun j _=>(differentiableOn_const _).mul (hΦ j)
    have hGC:DiffContOnCl ℂ G (ball z (R/4)):=hGdiff.diffContOnCl_ball hsub
    have hGs(v:ℂ)(hv:v∈sphere z (R/4)):‖G v‖≤M:=by
      have hv':v∈ball (0:ℂ) R:=hsub (sphere_subset_closedBall hv)
      obtain ⟨hSv,hBv⟩:=hbound v hv'
      unfold G
      calc
        _≤∑ j∈u,‖α j*Φ j v‖:=norm_sum_le _ _
        _≤∑ j∈u,w j*‖Φ j v‖:=sum_le_sum fun j _=>by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hα j) (norm_nonneg _)
        _≤∑' j,w j*‖Φ j v‖:=hSv.sum_le_tsum u (fun j _=>mul_nonneg (hw j) (norm_nonneg _))
        _≤M:=hBv
    have HC:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0<R/4 by positivity) hGC hGs
    have HD:HasDerivAt G (∑ j∈u,α j*deriv (Φ j) z) z:=
      HasDerivAt.fun_sum fun j _=>((hΦ j).differentiableAt (isOpen_ball.mem_nhds hz0)).hasDerivAt.const_mul _
    have he:∑ j∈u,α j*deriv (Φ j) z=(∑ j∈u,w j*‖deriv (Φ j) z‖:ℝ):=by
      push_cast
      apply sum_congr rfl
      intro j _
      unfold α
      rw [mul_assoc,alignPhase_mul]
    rw [HD.deriv,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _=>mul_nonneg (hw j) (norm_nonneg _))] at HC
    exact HC.trans_eq (by ring)
  have hn:∀j,0≤w j*‖deriv (Φ j) z‖:=fun j=>mul_nonneg (hw j) (norm_nonneg _)
  exact ⟨summable_of_sum_le hn hfin,Real.tsum_le_of_sum_le hn hfin⟩

/-- A holomorphic block-cluster family on the common complex disk
together with the literal undifferentiated per-site weighted bound. -/
structure AnalyticBlockFamily (X J:Type*) [DecidableEq X] (R a M:ℝ) where
  sites : J→Finset X
  sites_nonempty : ∀ j,(sites j).Nonempty
  size : J→ℝ
  size_nonneg : ∀ j,0≤size j
  Φ : J→ℂ→ℂ
  analytic : ∀ j,DifferentiableOn ℂ (Φ j) (ball 0 R)
  envelope : ∀ x z,z∈ball (0:ℂ) R→
    let w:=fun j=>if x∈sites j then Real.exp (a*size j)*‖Φ j z‖ else 0
    Summable w∧(∑' j,w j)≤M

namespace AnalyticBlockFamily
variable {X J:Type*}[DecidableEq X]{R a M:ℝ}

theorem coordinate_mem (hR:0<R){θ t:ℝ}(hθ:0≤θ)(hθR:θ≤R/2)
    (ht:t∈Icc (0:ℝ) 1):
    ((t*θ:ℝ):ℂ)∈ball 0 R:=by
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 hθ)]
  have H:=mul_le_of_le_one_left hθ ht.2
  linarith only [H,hθR,hR]

variable [Fintype X]

theorem weight_abs_summable (A:AnalyticBlockFamily X J R a M)
    (ha:0≤a){z:ℂ}(hz:z∈ball 0 R):
    Summable (fun j=>|(A.Φ j z).re|):=by
  classical
  let f:=fun (x:X) (j:J)=>if x∈A.sites j then Real.exp (a*A.size j)*‖A.Φ j z‖ else 0
  have hf(x:X):Summable (f x):=(A.envelope x z hz).1
  have hg:Summable (fun j=>∑ x:X,f x j):=summable_sum (fun x (_:x∈(univ:Finset X))=>hf x)
  have hn(j:J)(x:X):0≤f x j:=by unfold f;split <;> positivity
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hg
  intro j
  obtain ⟨x,hx⟩:=A.sites_nonempty j
  have H:1≤Real.exp (a*A.size j):=Real.one_le_exp_iff.mpr (mul_nonneg ha (A.size_nonneg j))
  calc
    _≤‖A.Φ j z‖:=Complex.abs_re_le_norm _
    _≤Real.exp (a*A.size j)*‖A.Φ j z‖:=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right H (norm_nonneg _)
    _=f x j:=by simp [f,hx]
    _≤∑ y:X,f y j:=single_le_sum (fun y _=>hn j y) (mem_univ x)

/-- The actual real interpolation of the analytic cluster
family, with the complete weight summability derived from the
finite site space and (7.5). -/
def toPath (A:AnalyticBlockFamily X J R a M)(hR:0<R)(ha:0≤a)
    {θ:ℝ}(hθ:0≤θ)(hθR:θ≤R/2):BlockClusterPath X J where
  sites:=A.sites
  sites_nonempty:=A.sites_nonempty
  size:=A.size
  size_nonneg:=A.size_nonneg
  weight j t:=(A.Φ j ((t*θ:ℝ):ℂ)).re
  rate j t:=(deriv (A.Φ j) ((t*θ:ℝ):ℂ)).re*θ
  weight_hasDerivAt j t ht:=by
    have h:HasDerivAt (fun v:ℝ=>(A.Φ j (v:ℂ)).re)
        (deriv (A.Φ j) ((t*θ:ℝ):ℂ)).re (t*θ):=
      ((A.analytic j).differentiableAt (isOpen_ball.mem_nhds (coordinate_mem hR hθ hθR ht))).hasDerivAt.real_of_complex
    simpa only [Function.comp_def,id_eq,one_mul] using h.comp t ((hasDerivAt_id t).mul_const θ)
  weight_abs_summable t ht:=A.weight_abs_summable ha (coordinate_mem hR hθ hθR ht)

/-- Cauchy's formula yields the differentiated site envelope
(7.2) from the stronger complex-neighborhood hypothesis (7.5),
uniformly throughout the physical interpolation. -/
theorem toPath_differentiatedSiteBound (A:AnalyticBlockFamily X J R a M)
    (hR:0<R)(ha:0≤a)(hM:0≤M){θ:ℝ}(hθ:0≤θ)(hθR:θ≤R/2):
    (A.toPath hR ha hθ hθR).DifferentiatedSiteBound a ((4*M/R)*θ):=by
  intro x t ht
  let w:=fun j=>if x∈A.sites j then Real.exp (a*A.size j) else 0
  have hw(j:J):0≤w j:=by unfold w;split <;> positivity
  have hb(z:ℂ)(hz:z∈ball (0:ℂ) R):
      Summable (fun j=>w j*‖A.Φ j z‖)∧(∑' j,w j*‖A.Φ j z‖)≤M:=by
    have he:(fun j=>w j*‖A.Φ j z‖)=(fun j=>if x∈A.sites j then Real.exp (a*A.size j)*‖A.Φ j z‖ else 0):=by
      funext j
      by_cases hj:x∈A.sites j <;> simp [w,hj]
    rw [he]
    exact A.envelope x z hz
  let z:ℂ:=((t*θ:ℝ):ℂ)
  have hz:‖z‖≤R/2:=by
    dsimp [z]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 hθ)]
    exact (mul_le_of_le_one_left hθ ht.2).trans hθR
  obtain ⟨hSum,hS⟩:=weighted_cauchy_derivative A.Φ w hw hR hM A.analytic hb hz
  let P:=A.toPath hR ha hθ hθR
  have hdom:Summable (fun j=>w j*‖deriv (A.Φ j) z‖*θ):=hSum.mul_right θ
  have hpt(j:J):P.weightedSiteRate x a j t≤w j*‖deriv (A.Φ j) z‖*θ:=by
    by_cases hj:x∈A.sites j
    · have hj':x∈P.sites j:=hj
      unfold BlockClusterPath.weightedSiteRate
      rw [ite_eq_left hj']
      change |(deriv (A.Φ j) z).re*θ| * Real.exp (a*A.size j)≤w j*‖deriv (A.Φ j) z‖*θ
      rw [abs_mul,abs_of_nonneg hθ]
      have hwj:w j=Real.exp (a*A.size j):=by simp [w,hj]
      rw [hwj]
      calc
        _≤(‖deriv (A.Φ j) z‖*θ)*Real.exp (a*A.size j):=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) hθ) (Real.exp_pos _).le
        _=_:=by ring
    · have hj':x∉P.sites j:=hj
      unfold BlockClusterPath.weightedSiteRate
      rw [ite_eq_right hj']
      have hwj:w j=0:=by simp [w,hj]
      rw [hwj,zero_mul,zero_mul]
  have hn(j:J):0≤P.weightedSiteRate x a j t:=by unfold BlockClusterPath.weightedSiteRate;split <;> positivity
  have hi:=Summable.of_nonneg_of_le hn hpt hdom
  exact ⟨hi,(hi.tsum_le_tsum hpt hdom).trans (by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hS hθ)⟩

end AnalyticBlockFamily

end TruthMines.Results.YangMills4DMassGap.InterpolatedResponse

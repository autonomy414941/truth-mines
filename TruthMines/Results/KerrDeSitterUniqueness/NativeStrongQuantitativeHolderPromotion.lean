/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeLocalHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedDensityC1Holder
import Mathlib.Tactic

/-! Fixed-radius quantitative promotion from an actual strong
equation and genuine bounded Hölder representatives. The initial
C1 estimate is converted to the true iterated derivative norm. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem local_strong_poisson_weak_of_contDiff {n:ℕ}{U:Set (Euclidean n)}
    (u f:Euclidean n→ℝ)(hu:ContDiff ℝ 2 u)(hEq:∀x∈U,Δ u x=f x):
    ∀φ,IsSmoothTestOn U φ→(∫x,u x*Δ φ x)=∫x,f x*φ x:=by
  intro φ hφ
  apply (euclideanWeakSchauder_integral_green_second hu (hφ.1.of_le (by simp)) hφ.2.1).trans
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈U
  · rw [hEq x hx]
  · rw [hφ.eq_zero_of_notMem hx,mul_zero,mul_zero]

theorem euclidean_local_strong_poisson_schauder_of_representatives_quantitative {n m:ℕ}
    (hn:0<n){α:ℝ≥0}(hα:0<α)(hα₁:α<1){R:ℝ}(hR:0<R)(c:Euclidean n):
    ∃C≥0,∀(u f:Euclidean n→ℝ)
      (A:BoundedHolder (Euclidean n) ℝ (m+1) α)(F:BoundedHolder (Euclidean n) ℝ m α),
      ContDiff ℝ 2 u→EqOn (A:Euclidean n→ℝ) u (closedBall c (5*R/4))→
      EqOn (F:Euclidean n→ℝ) f (closedBall c (5*R/4))→
      (∀x∈ball c (2*R),Δ u x=f x)→
      ∃U:BoundedHolder (Euclidean n) ℝ (m+2) α,
        EqOn (U:Euclidean n→ℝ) u (ball c R)∧
        (∀x∈ball c R,Δ (U:Euclidean n→ℝ) x=f x)∧‖U‖≤C*(‖A‖+‖F‖):=by
  obtain ⟨C,hC,H⟩:=euclidean_local_weak_poisson_schauder_of_representatives_quantitative
    (m:=m) hn hα hα₁ hR c
  refine ⟨C,hC,?_⟩
  intro u f A F hu hA hF hEq
  exact H u f A F hA hF (local_strong_poisson_weak_of_contDiff u f hu hEq)

/-- True change of Hölder exponent on a ball of diameter at most
one. No far-distance information is added. -/
theorem holderOnWith_weaken_closedBall {n:ℕ}{F:Type*}[MetricSpace F]
    {c:Euclidean n}{r:ℝ}{α β H:ℝ≥0}
    (hr:r≤1/2)(hβα:β≤α){f:Euclidean n→F}
    (h:HolderOnWith H α f (closedBall c r)):
    HolderOnWith H β f (closedBall c r):=by
  apply holder_of_dist
  intro x hx y hy
  by_cases he:x=y
  · subst y;simp;positivity
  · exact (h.dist_le hx hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) (smallBall_diam_one hr hx hy)
        (by exact_mod_cast hβα)) H.coe_nonneg)

private theorem iteratedFDeriv_one_curry {n:ℕ}(u:Euclidean n→ℝ)(x:Euclidean n):
    iteratedFDeriv ℝ 1 u x=(continuousMultilinearCurryFin1 ℝ (Euclidean n) ℝ).symm (fderiv ℝ u x):=by
  ext w
  rw [iteratedFDeriv_one_apply,continuousMultilinearCurryFin1_symm_apply]

theorem holderOnWith_iteratedFDeriv_one {n:ℕ}{α H:ℝ≥0}{u:Euclidean n→ℝ}
    {s:Set (Euclidean n)}(h:HolderOnWith H α (fderiv ℝ u) s):
    HolderOnWith H α (iteratedFDeriv ℝ 1 u) s:=by
  apply holder_of_dist
  intro x hx y hy
  rw [iteratedFDeriv_one_curry,iteratedFDeriv_one_curry,LinearIsometryEquiv.dist_map]
  exact h.dist_le hx hy

theorem exists_local_C1_boundedHolder_representative_uniform {n:ℕ}{α H:ℝ≥0}
    (hα:α≤1){R B:ℝ}(hR:0<R)(c:Euclidean n)(hB:0≤B):
    ∃N≥0,∀u:Euclidean n→ℝ,ContDiffOn ℝ 1 u (ball c (2*R))→
      (∀x∈closedBall c (3*R/2),|u x|≤B∧‖fderiv ℝ u x‖≤B)→
      HolderOnWith H α (fderiv ℝ u) (closedBall c (3*R/2))→
      ∃A:BoundedHolder (Euclidean n) ℝ 1 α,
        EqOn (A:Euclidean n→ℝ) u (closedBall c (5*R/4))∧‖A‖≤N:=by
  obtain ⟨N,hN,HN⟩:=exists_local_boundedHolder_representative_uniform
    (k:=1) (H:=H) hα hR c hB
  refine ⟨N,hN,?_⟩
  intro u hu hb hh
  apply HN u hu _ (holderOnWith_iteratedFDeriv_one hh)
  intro j hj x hx
  have hj':j=0∨j=1:=by omega
  rcases hj' with rfl|rfl
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs];exact (hb x hx).1
  · rw [norm_iteratedFDeriv_one];exact (hb x hx).2

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end

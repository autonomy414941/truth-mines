/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSubcriticalArea
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskConformalExponentialTransfer
import Mathlib.Tactic

/-! # Open horizon conformal-exponential estimate

Combine the genuine open-horizon atom threshold with the bounded
Dirichlet energy exponential estimate. The input is the actual local
line trace, positive Laplacian source, and energy/L¹ bounds on the
same disk. No higher-dimensional Kato or radial lift regularity is
asserted by this lemma.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The true superharmonic horizon-line bound and the actual
Dirichlet energy of the second field give (5.6) on a common smaller
disk. The exponent is strictly greater than one in the true Lp norm
of exp(2(q-p)). -/
theorem horizon_conformal_exponential_uniform (p q : ℕ→Plane→ℝ) {R M A E P : ℝ}
    (hR : 0<R) (hE : 0≤E) (e : Plane) (he : ‖e‖=1)
    (hq : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)) ∧
      (∀x∈ball (0:Plane) (3*R),Δ (q n) x≤0) ∧
      (∫ x in ball (0:Plane) (3*R),|q n x|)≤M ∧
      IntegrableOn (fun t:ℝ=>Real.exp (q n (t • e))) (Ioo (-R) R) ∧
      (∫ t in Ioo (-R) R,Real.exp (q n (t • e)))≤A)
    (hp : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (p n) (ball 0 (4*R)) ∧
      IntegrableOn (fun x=>|p n x|) (ball 0 (3*R)) volume ∧
      (∫ x in ball (0:Plane) (3*R),|p n x|)≤P ∧
      IntegrableOn (gradSq (p n)) (ball 0 (3*R)) volume ∧
      (∫ x in ball (0:Plane) (3*R),gradSq (p n) x)≤E) :
    ∃ r∈Ioo (0:ℝ) R,∃ t>2,∃ C≥0,∀ᶠ n in atTop,
      MemLp (fun x=>Real.exp (2*(q n x-p n x))) (ENNReal.ofReal (t/2))
        (volume.restrict (ball 0 r)) ∧
      IntegrableOn (fun x=>Real.exp (t*(q n x-p n x))) (ball 0 r) volume ∧
      (∫ x in ball (0:Plane) r,Real.exp (t*(q n x-p n x)))≤C := by
  obtain ⟨r,hr,s,hs,B,hB⟩ := horizon_subcritical_area_uniform q hR e he hq
  let t := (2+s)/2
  have ht : 2<t := by dsimp [t]; linarith
  have hts : t<s := by dsimp [t]; linarith
  have hRS : 3*r<4*R := by linarith [hr.2]
  let Q := max B 0
  have hQ : 0≤Q := le_max_right _ _
  have hpS := hp.mono fun n hn=>hn.1
  have hqC : ∀ᶠ n in atTop,ContinuousOn (q n) (closedBall 0 r) :=
    hq.mono fun n hn=>hn.1.continuousOn.mono (closedBall_subset_ball (by linarith [hr.2]))
  have hgrad : ∀ᶠ n in atTop,diskDirichletEnergy (p n) 0 r≤E := by
    filter_upwards [hp] with n hn
    rw [diskDirichletEnergy_eq_gradSq]
    have H := setIntegral_mono_set hn.2.2.2.1
      (Eventually.of_forall (fun x=>show 0≤gradSq (p n) x by
        unfold gradSq; exact Finset.sum_nonneg fun _ _=>sq_nonneg _))
      (Eventually.of_forall (ball_subset_ball (show 3*r≤3*R by linarith [hr.2])))
    exact H.trans hn.2.2.2.2
  have hmass : ∀ᶠ n in atTop,(∫ x in ball (0:Plane) r,|p n x|)≤P := by
    filter_upwards [hp] with n hn
    have H := setIntegral_mono_set hn.2.1 (Eventually.of_forall fun x=>abs_nonneg (p n x))
      (Eventually.of_forall (ball_subset_ball (show r≤3*R by linarith [hr.2])))
    exact H.trans hn.2.2.1
  have hqbound : ∀ᶠ n in atTop,(∫ x in ball (0:Plane) r,Real.exp (s*q n x))≤Q :=
    hB.mono fun n hn=>hn.2.trans (le_max_left _ _)
  obtain ⟨C,hC,H⟩ := disk_conformal_exponential_uniform p q 0 hr.1 hRS hE ht hts hQ
    hpS hqC hgrad hmass hqbound
  exact ⟨r,hr,t,ht,C,hC,H⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end

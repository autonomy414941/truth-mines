/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Bounded
public import TruthMines.Core.Topology.BrouwerDegree.DivergenceSurjectivity
public import TruthMines.Core.Topology.BrouwerDegree.PiolaDivergence
public import TruthMines.Core.Topology.BrouwerDegree.RegularDegree
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import TruthMines.Core.Analysis.CompactTests

/-!
# Heinz Integral Invariance, Sard Integer-Valuedness, and Smooth Degree

This module completes the smooth (`C²`) Brouwer degree theory following Heinz (1959),
Fonseca–Gangbo (*Degree Theory in Analysis and Applications*, Ch. 1), Deimling (*Nonlinear
Functional Analysis*, Ch. 1), and Outerelo–Ruiz (*Mapping Degree Theory*, Ch. IV):

1. `heinzIntegral_zero_of_integral_zero` and `heinzIntegral_eq_of_tsupport_subset_ball`:
   combining the Piola identity, the divergence theorem, and ball divergence surjectivity, the
   Heinz integral `∫ x in Ω, ψ (f x) * det(Df(x))` depends only on `∫ ψ` whenever `tsupport ψ`
   lies in a ball disjoint from `f '' frontier Ω`.
2. `exists_regularValue_in_ball`: every nonempty open ball contains a regular value of `f` on `Ω`,
   derived directly from Mathlib's `n = m` Sard theorem
   `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`.
3. `smoothDegree`, `smoothDegree_eq_heinzIntegral`, `smoothDegree_eq_regularDegree`, and
   `smoothDegree_eq_of_ball_disjoint`: integer-valued smooth degree for ALL `y ∉ f '' frontier Ω`
   (including critical values), locally constant on `(f '' frontier Ω)ᶜ`.
4. `smoothDegree_homotopy` and `smoothDegree_linear_homotopy`: homotopy invariance for `C²`
   homotopies via dominated convergence and connectedness of `[0, 1]`.
-/

set_option autoImplicit false

open Bornology MeasureTheory Metric Set
open scoped Classical _root_.Topology

@[expose] public section

namespace TruthMines.Core.Topology.BrouwerDegree

/-- Helper: existence of a smooth normalized bump supported in `closedBall 0 (r / 2)`. -/
private lemma exists_smooth_normed_bump (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧
      tsupport ρ ⊆ Metric.closedBall 0 (r / 2) ∧
      ∫ z, ρ z = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]

/-- Helper: topological support of a right-translated function `z ↦ ρ (z - y)`. -/
private lemma tsupport_comp_sub_right {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    tsupport (fun z => ρ (z - y)) = (fun z => z - y) ⁻¹' tsupport ρ := by
  have h1 : Function.support (fun z => ρ (z - y)) =
      (Homeomorph.subRight y) ⁻¹' Function.support ρ := by
    ext z; simp [Homeomorph.subRight]
  rw [tsupport, h1, ← (Homeomorph.subRight y).preimage_closure]
  rfl

/-- Helper: `cofactorVector f v` is `C¹` at `x` whenever `f` is `C²` at `x` and `v` is `C¹`
at `f x`. -/
private lemma contDiffAt_cofactorVector {n : ℕ}
    {f v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hv : ContDiffAt ℝ 1 v (f x)) :
    ContDiffAt ℝ 1 (cofactorVector f v) x := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hjac : ∀ r k : Fin n, ContDiffAt ℝ 1 (fun z => jacobianMatrix f z r k) x := by
    intro r k
    exact (((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single k 1))).contDiff.contDiffAt).comp
      x hf'
  have hadj : ∀ j i : Fin n,
      ContDiffAt ℝ 1 (fun z => (jacobianMatrix f z).adjugate j i) x := by
    intro j i
    have hfun : (fun z => (jacobianMatrix f z).adjugate j i) =
        fun z => ((jacobianMatrix f z).updateRow i (Pi.single j 1)).det := by
      ext z; exact Matrix.adjugate_apply (jacobianMatrix f z) j i
    rw [hfun]
    have hdet : (fun z => ((jacobianMatrix f z).updateRow i (Pi.single j 1)).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n,
            ((jacobianMatrix f z).updateRow i (Pi.single j 1)) (σ r) r := by
      ext z; exact Matrix.det_apply' _
    rw [hdet]
    refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
    refine contDiffAt_prod fun r _ => ?_
    by_cases hri : σ r = i
    · have hconst : (fun z => ((jacobianMatrix f z).updateRow i (Pi.single j 1)) (σ r) r) =
          fun _ => Pi.single (M := fun _ => ℝ) j 1 r := by
        ext z; rw [hri, Matrix.updateRow_self]
      rw [hconst]
      exact contDiffAt_const
    · have hupd : (fun z => ((jacobianMatrix f z).updateRow i (Pi.single j 1)) (σ r) r) =
          fun z => jacobianMatrix f z (σ r) r := by
        ext z; exact congr_fun (Matrix.updateRow_ne hri) r
      rw [hupd]
      exact hjac (σ r) r
  have hvf : ∀ i : Fin n, ContDiffAt ℝ 1 (fun z => v (f z) i) x := by
    intro i
    have hv_comp : ContDiffAt ℝ 1 (fun z => v (f z)) x :=
      hv.comp x (hf.of_le (by norm_num))
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt).comp
      x hv_comp
  have hcoord : ContDiffAt ℝ 1
      (fun z (j : Fin n) => ∑ i : Fin n, (jacobianMatrix f z).adjugate j i * v (f z) i) x :=
    contDiffAt_pi.mpr fun j => ContDiffAt.sum fun i _ => (hadj j i).mul (hvf i)
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp x hcoord

/-- Helper: `x ↦ ψ (f x) * (fderiv ℝ f x).det` is integrable on `Ω` whenever `Ω` is bounded open,
`f ∈ C(closure Ω) ∩ C¹(Ω)`, and `ψ` is continuous with `tsupport ψ` compact and disjoint from
`f '' frontier Ω`. -/
private lemma integrableOn_heinz_integrand {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 1 f Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_disj : Disjoint (tsupport ψ) (f '' frontier Ω)) :
    IntegrableOn (fun x => ψ (f x) * (fderiv ℝ f x).det) Ω := by
  set A := closure Ω ∩ f ⁻¹' tsupport ψ
  have hA_comp : IsCompact A :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (hf_cont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_tsupport ψ))
      inter_subset_left
  have hA_sub_Ω : A ⊆ Ω := by
    intro x ⟨hxcl, hfx⟩
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hxcl, subset_closure hxΩ⟩
    exact Set.disjoint_left.mp hψ_disj hfx ⟨x, hfr, rfl⟩
  have hdet_cont : ContinuousOn (fun x => (fderiv ℝ f x).det) Ω := by
    have h1 : ContinuousOn (fderiv ℝ f) Ω := by
      have h2 := hf_diff.continuousOn_fderivWithin hΩ_open.uniqueDiffOn (by simp)
      exact h2.congr fun x hx => by rw [fderivWithin_of_isOpen hΩ_open hx]
    exact ContinuousLinearMap.continuous_det.comp_continuousOn h1
  have hg_cont_A : ContinuousOn (fun x => ψ (f x) * (fderiv ℝ f x).det) A :=
    (hψ_cont.comp_continuousOn (hf_cont.mono inter_subset_left)).mul (hdet_cont.mono hA_sub_Ω)
  have hint_A : IntegrableOn (fun x => ψ (f x) * (fderiv ℝ f x).det) A :=
    hg_cont_A.integrableOn_compact hA_comp
  have hzero_diff : ∀ x ∈ Ω \ A, ψ (f x) * (fderiv ℝ f x).det = 0 := by
    intro x ⟨hxΩ, hxA⟩
    have hfx_not : f x ∉ tsupport ψ := fun h => hxA ⟨subset_closure hxΩ, h⟩
    simp [image_eq_zero_of_notMem_tsupport hfx_not]
  rw [show Ω = A ∪ (Ω \ A) from (union_sdiff_cancel hA_sub_Ω).symm]
  refine hint_A.union ?_
  rw [IntegrableOn]
  have hae : (fun x => ψ (f x) * (fderiv ℝ f x).det) =ᵐ[volume.restrict (Ω \ A)] 0 := by
    change ∀ᵐ x ∂volume.restrict (Ω \ A), ψ (f x) * (fderiv ℝ f x).det = 0
    rw [ae_restrict_iff' (hΩ_open.measurableSet.diff hA_comp.isClosed.measurableSet)]
    exact Filter.Eventually.of_forall hzero_diff
  exact (integrable_zero _ _ _).congr hae.symm

/-- **Heinz Vanishing Lemma** (Fonseca–Gangbo Ch. 1; Deimling Ch. 1; Outerelo–Ruiz Ch. IV):
If `Ω ⊂ ℝⁿ` is bounded and open, `f ∈ C(closure Ω) ∩ C²(Ω)`, `Metric.ball c r` is disjoint from
`f '' frontier Ω`, and `φ` is smooth with `tsupport φ ⊆ Metric.ball c r` and `∫ z, φ z = 0`,
then `∫ x in Ω, φ (f x) * (fderiv ℝ f x).det = 0`. -/
theorem heinzIntegral_zero_of_integral_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    (hdisj : Disjoint (Metric.ball c r) (f '' frontier Ω))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : tsupport φ ⊆ Metric.ball c r)
    (hφ_int : ∫ z, φ z = 0) :
    ∫ x in Ω, φ (f x) * (fderiv ℝ f x).det = 0 := by
  obtain ⟨v, hv_cd, hv_supp, hv_div⟩ := exists_divergence_eq_on_ball hr hφ_cd hφ_supp hφ_int
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    if x ∈ Ω then cofactorVector f v x else 0
  set A := closure Ω ∩ f ⁻¹' tsupport v
  have hA_comp : IsCompact A :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (hf_cont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_tsupport v))
      inter_subset_left
  have hA_sub_Ω : A ⊆ Ω := by
    intro x ⟨hxcl, hfx⟩
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hxcl, subset_closure hxΩ⟩
    exact Set.disjoint_left.mp hdisj (hv_supp hfx) ⟨x, hfr, rfl⟩
  have hw_zero_outside_A : ∀ x ∉ A, w x = 0 := by
    intro x hxA
    by_cases hxΩ : x ∈ Ω
    · have hfx_not : f x ∉ tsupport v := fun h => hxA ⟨subset_closure hxΩ, h⟩
      have hv0 : v (f x) = 0 := image_eq_zero_of_notMem_tsupport hfx_not
      ext j
      simp [w, hxΩ, cofactorVector, hv0]
    · simp [w, hxΩ]
  have hw_cd : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · have hev : w =ᶠ[𝓝 x] cofactorVector f v := by
        filter_upwards [hΩ_open.mem_nhds hxΩ] with z hz
        simp [w, hz]
      have hf_at : ContDiffAt ℝ 2 f x := hf_diff.contDiffAt (hΩ_open.mem_nhds hxΩ)
      have hv_at : ContDiffAt ℝ 1 v (f x) := (hv_cd.of_le (by simp)).contDiffAt
      exact (contDiffAt_cofactorVector hf_at hv_at).congr_of_eventuallyEq hev
    · have hxA : x ∉ A := fun h => hxΩ (hA_sub_Ω h)
      have hev : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [hA_comp.isClosed.isOpen_compl.mem_nhds hxA] with z hz
        exact hw_zero_outside_A z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_supp : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hA_comp fun x hx => by
      by_contra hxA; exact hx (hw_zero_outside_A x hxA)
  have hdiv_w_in : ∀ x ∈ Ω, divergence w x = φ (f x) * (fderiv ℝ f x).det := by
    intro x hxΩ
    have hev : w =ᶠ[𝓝 x] cofactorVector f v := by
      filter_upwards [hΩ_open.mem_nhds hxΩ] with z hz
      simp [w, hz]
    rw [divergence_congr_of_eventuallyEq hev,
      piola_identity (hf_diff.contDiffAt (hΩ_open.mem_nhds hxΩ))
        ((hv_cd.of_le (by simp)).contDiffAt),
      hv_div (f x)]
  have hdiv_w_out : ∀ x ∉ Ω, divergence w x = 0 := by
    intro x hxΩ
    have hxA : x ∉ A := fun h => hxΩ (hA_sub_Ω h)
    have hev : w =ᶠ[𝓝 x] 0 := by
      filter_upwards [hA_comp.isClosed.isOpen_compl.mem_nhds hxA] with z hz
      exact hw_zero_outside_A z hz
    rw [divergence_congr_of_eventuallyEq hev, divergence_zero]
  have hφ : ∀ i : Fin n, TruthMines.Core.Analysis.IsC1TestOn Set.univ (fun z => w z i) := fun i =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw_cd,
      hw_supp.comp_left (g := fun u : EuclideanSpace ℝ (Fin n) => u.ofLp i) rfl, Set.subset_univ _⟩
  have hdiv_sum : (fun x => divergence w x) =
      fun x => ∑ i : Fin n, fderiv ℝ (fun z => w z i) x (EuclideanSpace.single i 1) := by
    ext x; exact divergence_eq_sum_fderiv_coord (hw_cd.differentiable one_ne_zero x)
  have hint_zero : ∫ x, divergence w x = 0 := by
    rw [hdiv_sum, integral_finsetSum Finset.univ fun i _ =>
      (hφ i).integrable_fderiv (EuclideanSpace.single i 1)]
    exact Finset.sum_eq_zero fun i _ =>
      (hφ i).integral_fderiv_eq_zero (EuclideanSpace.single i 1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_w_out] at hint_zero
  rw [← hint_zero]
  exact setIntegral_congr_fun hΩ_open.measurableSet fun x hx => (hdiv_w_in x hx).symm

/-- **Bump Independence & Local Constancy for the Heinz Integral**:
If `Metric.ball c r` is disjoint from `f '' frontier Ω` and `ψ₁, ψ₂` are smooth functions with
`tsupport ψ₁ ⊆ Metric.ball c r`, `tsupport ψ₂ ⊆ Metric.ball c r`, and `∫ z, ψ₁ z = ∫ z, ψ₂ z`,
then `∫ x in Ω, ψ₁ (f x) * (fderiv ℝ f x).det = ∫ x in Ω, ψ₂ (f x) * (fderiv ℝ f x).det`. -/
theorem heinzIntegral_eq_of_tsupport_subset_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    (hdisj : Disjoint (Metric.ball c r) (f '' frontier Ω))
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ₁_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (hψ₂_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₂)
    (hψ₁_supp : tsupport ψ₁ ⊆ Metric.ball c r) (hψ₂_supp : tsupport ψ₂ ⊆ Metric.ball c r)
    (hint_eq : ∫ z, ψ₁ z = ∫ z, ψ₂ z) :
    ∫ x in Ω, ψ₁ (f x) * (fderiv ℝ f x).det = ∫ x in Ω, ψ₂ (f x) * (fderiv ℝ f x).det := by
  have hcomp₁ : HasCompactSupport ψ₁ :=
    (isBounded_ball.subset hψ₁_supp).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport ψ₁) subset_closure
  have hcomp₂ : HasCompactSupport ψ₂ :=
    (isBounded_ball.subset hψ₂_supp).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport ψ₂) subset_closure
  have hφ_int : ∫ z, (ψ₁ z - ψ₂ z) = 0 := by
    rw [integral_sub (hψ₁_cd.continuous.integrable_of_hasCompactSupport hcomp₁)
      (hψ₂_cd.continuous.integrable_of_hasCompactSupport hcomp₂), hint_eq, sub_self]
  have hφ_supp : tsupport (fun z => ψ₁ z - ψ₂ z) ⊆ Metric.ball c r :=
    (tsupport_sub ψ₁ ψ₂).trans (union_subset hψ₁_supp hψ₂_supp)
  have hzero := heinzIntegral_zero_of_integral_zero hr hΩ_open hΩ_bdd hf_cont hf_diff hdisj
    (hψ₁_cd.sub hψ₂_cd) hφ_supp hφ_int
  have hdiff_eq : (fun x => (ψ₁ (f x) - ψ₂ (f x)) * (fderiv ℝ f x).det) =
      fun x => ψ₁ (f x) * (fderiv ℝ f x).det - ψ₂ (f x) * (fderiv ℝ f x).det := by
    ext x; ring
  rw [hdiff_eq] at hzero
  have hf_diff1 : ContDiffOn ℝ 1 f Ω := hf_diff.of_le (by norm_num)
  have hi₁ : IntegrableOn (fun x => ψ₁ (f x) * (fderiv ℝ f x).det) Ω :=
    integrableOn_heinz_integrand hΩ_open hΩ_bdd hf_cont hf_diff1 hψ₁_cd.continuous
      (hdisj.mono_left hψ₁_supp)
  have hi₂ : IntegrableOn (fun x => ψ₂ (f x) * (fderiv ℝ f x).det) Ω :=
    integrableOn_heinz_integrand hΩ_open hΩ_bdd hf_cont hf_diff1 hψ₂_cd.continuous
      (hdisj.mono_left hψ₂_supp)
  rw [integral_sub hi₁ hi₂] at hzero
  linarith

/-! ### Sard's Theorem and Integer-Valued Smooth Degree -/

/-- **Existence of Regular Values in Every Open Ball** (via Mathlib's `n = m` Sard theorem
`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`):
For any `C¹` map `f` on an open set `Ω ⊂ ℝⁿ`, every nonempty open ball `Metric.ball c r`
contains a regular value `y' ∈ Metric.ball c r` of `f` on `Ω`. -/
theorem exists_regularValue_in_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω)
    (hf_diff : ContDiffOn ℝ 1 f Ω)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ y' ∈ Metric.ball c r, IsRegularValue f Ω y' := by
  let crit : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | (fderiv ℝ f x).det = 0}
  have hcrit_meas : volume (f '' crit) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ f)
      (fun x hx => ?_) (fun x hx => hx.2)
    have hdiff : DifferentiableAt ℝ f x :=
      (hf_diff.contDiffAt (hΩ_open.mem_nhds hx.1)).differentiableAt one_ne_zero
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have hball_pos : 0 < volume (Metric.ball c r) := Metric.measure_ball_pos volume c hr
  have hne : (Metric.ball c r \ f '' crit).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hle : volume (Metric.ball c r) ≤ volume (f '' crit) := measure_mono hemp
    rw [hcrit_meas] at hle
    exact (not_le_of_gt hball_pos) hle
  obtain ⟨y', hy'_ball, hy'_not⟩ := hne
  refine ⟨y', hy'_ball, fun x hxΩ hfx hdet0 => hy'_not ⟨x, ⟨hxΩ, hdet0⟩, hfx⟩⟩

/-- Every `C²` map on a bounded open domain has an integer-valued Heinz integral at every
`y ∉ f '' frontier Ω` (including critical values), independent of the choice of smooth
normalized bump supported in any ball disjoint from `f '' frontier Ω`. -/
theorem exists_int_eq_heinzIntegral {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    {r : ℝ} (hr : 0 < r)
    (hdisj : Disjoint (Metric.ball y r) (f '' frontier Ω)) :
    ∃ d : ℤ, ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ →
      tsupport ρ ⊆ Metric.ball 0 r →
      ∫ z, ρ z = 1 →
      (d : ℝ) = heinzIntegral f Ω y ρ := by
  have hf_diff1 : ContDiffOn ℝ 1 f Ω := hf_diff.of_le (by norm_num)
  obtain ⟨y', hy'_ball, hy'_reg⟩ := exists_regularValue_in_ball hΩ_open hf_diff1 y hr
  have hy'_bdry : y' ∉ f '' frontier Ω := fun h => Set.disjoint_left.mp hdisj hy'_ball h
  obtain ⟨δ, hδ_pos, hδ_eq⟩ :=
    regularDegree_eq_heinzIntegral hΩ_open hΩ_bdd hf_cont hf_diff1 hy'_bdry hy'_reg
  have hmargin : 0 < r - dist y' y := sub_pos.mpr (mem_ball.mp hy'_ball)
  let δ' : ℝ := min δ (r - dist y' y)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hmargin
  obtain ⟨ρ', hρ'_cd, hρ'_tsupp, hρ'_int⟩ := exists_smooth_normed_bump n hδ'_pos
  have hρ'_supp : Function.support ρ' ⊆ Metric.ball 0 δ := by
    refine subset_closure.trans (hρ'_tsupp.trans (Metric.closedBall_subset_ball ?_))
    have h1 : δ' ≤ δ := min_le_left _ _
    linarith
  have hdeg_eq : (regularDegree f Ω y' : ℝ) = heinzIntegral f Ω y' ρ' :=
    hδ_eq ρ' hρ'_cd.continuous hρ'_supp hρ'_int
  refine ⟨regularDegree f Ω y', fun ρ hρ_cd hρ_supp hρ_int => ?_⟩
  rw [hdeg_eq, heinzIntegral, heinzIntegral]
  have hψ₁_supp : tsupport (fun z => ρ' (z - y')) ⊆ Metric.ball y r := by
    rw [tsupport_comp_sub_right]
    intro z hz
    have h1 : dist z y' ≤ δ' / 2 := by
      simpa [mem_closedBall, dist_eq_norm] using hρ'_tsupp hz
    have h2 : δ' ≤ r - dist y' y := min_le_right _ _
    rw [mem_ball]
    calc dist z y ≤ dist z y' + dist y' y := dist_triangle z y' y
      _ ≤ δ' / 2 + dist y' y := by linarith
      _ < r := by linarith
  have hψ₂_supp : tsupport (fun z => ρ (z - y)) ⊆ Metric.ball y r := by
    rw [tsupport_comp_sub_right]
    intro z hz
    have hmem : z - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := hρ_supp hz
    simpa [mem_ball, dist_eq_norm] using hmem
  have hint_eq : ∫ z, ρ' (z - y') = ∫ z, ρ (z - y) := by
    rw [integral_sub_right_eq_self ρ' y', integral_sub_right_eq_self ρ y, hρ'_int, hρ_int]
  exact heinzIntegral_eq_of_tsupport_subset_ball hr hΩ_open hΩ_bdd hf_cont hf_diff hdisj
    (hρ'_cd.comp (contDiff_id.sub contDiff_const))
    (hρ_cd.comp (contDiff_id.sub contDiff_const))
    hψ₁_supp hψ₂_supp hint_eq

/-- The smooth (`C²`) Brouwer degree `smoothDegree f Ω y : ℤ`, characterized as the unique integer
equal to the Heinz integral `heinzIntegral f Ω y ρ` for all smooth normalized bumps `ρ` supported
in a sufficiently small ball around `0`. -/
noncomputable def smoothDegree {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℤ :=
  if h : ∃ d : ℤ, ∃ r > 0, ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ →
      tsupport ρ ⊆ Metric.ball 0 r →
      ∫ z, ρ z = 1 →
      (d : ℝ) = heinzIntegral f Ω y ρ
  then h.choose
  else 0

/-- Uniqueness helper: if two integers `d₁, d₂` both equal `heinzIntegral f Ω y ρ` for all smooth
normalized bumps supported in balls of radii `r₁, r₂ > 0`, then `d₁ = d₂`. -/
private lemma eq_of_heinzIntegral_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    {d₁ d₂ : ℤ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : ∀ ρ, ContDiff ℝ (⊤ : ℕ∞) ρ → tsupport ρ ⊆ Metric.ball 0 r₁ → ∫ z, ρ z = 1 →
      (d₁ : ℝ) = heinzIntegral f Ω y ρ)
    (h₂ : ∀ ρ, ContDiff ℝ (⊤ : ℕ∞) ρ → tsupport ρ ⊆ Metric.ball 0 r₂ → ∫ z, ρ z = 1 →
      (d₂ : ℝ) = heinzIntegral f Ω y ρ) :
    d₁ = d₂ := by
  have hmin : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  obtain ⟨ρ, hρ_cd, hρ_tsupp, hρ_int⟩ := exists_smooth_normed_bump n hmin
  have hsupp₁ : tsupport ρ ⊆ Metric.ball 0 r₁ :=
    hρ_tsupp.trans (Metric.closedBall_subset_ball (by linarith [min_le_left r₁ r₂]))
  have hsupp₂ : tsupport ρ ⊆ Metric.ball 0 r₂ :=
    hρ_tsupp.trans (Metric.closedBall_subset_ball (by linarith [min_le_right r₁ r₂]))
  have heq : (d₁ : ℝ) = (d₂ : ℝ) := by
    rw [h₁ ρ hρ_cd hsupp₁ hρ_int, h₂ ρ hρ_cd hsupp₂ hρ_int]
  exact Int.cast_injective heq

/-- For any `C²` map on bounded open `Ω` and any ball `Metric.ball y r` disjoint from
`f '' frontier Ω`, `(smoothDegree f Ω y : ℝ) = heinzIntegral f Ω y ρ` for every smooth normalized
bump `ρ` with `tsupport ρ ⊆ Metric.ball 0 r`. -/
theorem smoothDegree_eq_heinzIntegral {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    {r : ℝ} (hr : 0 < r)
    (hdisj : Disjoint (Metric.ball y r) (f '' frontier Ω))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_supp : tsupport ρ ⊆ Metric.ball 0 r)
    (hρ_int : ∫ z, ρ z = 1) :
    (smoothDegree f Ω y : ℝ) = heinzIntegral f Ω y ρ := by
  obtain ⟨d, hd⟩ := exists_int_eq_heinzIntegral hΩ_open hΩ_bdd hf_cont hf_diff hr hdisj
  have hex : ∃ d' : ℤ, ∃ r' > 0, ∀ ρ' : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ' → tsupport ρ' ⊆ Metric.ball 0 r' → ∫ z, ρ' z = 1 →
      (d' : ℝ) = heinzIntegral f Ω y ρ' := ⟨d, r, hr, hd⟩
  have hdef : smoothDegree f Ω y = hex.choose := by simp [smoothDegree, hex]
  obtain ⟨r', hr', hr'_eq⟩ := hex.choose_spec
  have hdeq : hex.choose = d := eq_of_heinzIntegral_eq hr' hr hr'_eq hd
  rw [hdef, hdeq]
  exact hd ρ hρ_cd hρ_supp hρ_int

/-- At a regular value `y ∉ f '' frontier Ω`, `smoothDegree f Ω y = regularDegree f Ω y`. -/
theorem smoothDegree_eq_regularDegree {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    (hy_bdry : y ∉ f '' frontier Ω)
    (hy_reg : IsRegularValue f Ω y) :
    smoothDegree f Ω y = regularDegree f Ω y := by
  have hf_diff1 : ContDiffOn ℝ 1 f Ω := hf_diff.of_le (by norm_num)
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hf_fr_closed : IsClosed (f '' frontier Ω) :=
    (hfr_comp.image_of_continuousOn (hf_cont.mono frontier_subset_closure)).isClosed
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hf_fr_closed.isOpen_compl y hy_bdry
  have hdisj : Disjoint (Metric.ball y r) (f '' frontier Ω) :=
    Set.disjoint_left.mpr fun z hz => hr_sub hz
  obtain ⟨δ, hδ_pos, hδ_eq⟩ :=
    regularDegree_eq_heinzIntegral hΩ_open hΩ_bdd hf_cont hf_diff1 hy_bdry hy_reg
  have hmin : 0 < min r δ := lt_min hr_pos hδ_pos
  obtain ⟨ρ, hρ_cd, hρ_tsupp, hρ_int⟩ := exists_smooth_normed_bump n hmin
  have hsupp_r : tsupport ρ ⊆ Metric.ball 0 r :=
    hρ_tsupp.trans (Metric.closedBall_subset_ball (by linarith [min_le_left r δ]))
  have hsupp_δ : Function.support ρ ⊆ Metric.ball 0 δ :=
    subset_closure.trans (hρ_tsupp.trans (Metric.closedBall_subset_ball (by linarith [min_le_right r δ])))
  have heq : (smoothDegree f Ω y : ℝ) = (regularDegree f Ω y : ℝ) := by
    rw [smoothDegree_eq_heinzIntegral hΩ_open hΩ_bdd hf_cont hf_diff hr_pos hdisj
      hρ_cd hsupp_r hρ_int,
      hδ_eq ρ hρ_cd.continuous hsupp_δ hρ_int]
  exact Int.cast_injective heq

/-- **Local Constancy in `y` for Smooth Degree**:
If `Metric.ball c r` is disjoint from `f '' frontier Ω` and `y₁, y₂ ∈ Metric.ball c r`, then
`smoothDegree f Ω y₁ = smoothDegree f Ω y₂`. -/
theorem smoothDegree_eq_of_ball_disjoint {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {c y₁ y₂ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    (hdisj : Disjoint (Metric.ball c r) (f '' frontier Ω))
    (hy₁ : y₁ ∈ Metric.ball c r) (hy₂ : y₂ ∈ Metric.ball c r) :
    smoothDegree f Ω y₁ = smoothDegree f Ω y₂ := by
  let r₁ : ℝ := (r - dist y₁ c) / 2
  let r₂ : ℝ := (r - dist y₂ c) / 2
  have hr₁ : 0 < r₁ := half_pos (sub_pos.mpr (mem_ball.mp hy₁))
  have hr₂ : 0 < r₂ := half_pos (sub_pos.mpr (mem_ball.mp hy₂))
  have hsub₁ : Metric.ball y₁ r₁ ⊆ Metric.ball c r :=
    Metric.ball_subset_ball' (by dsimp [r₁]; linarith [mem_ball.mp hy₁])
  have hsub₂ : Metric.ball y₂ r₂ ⊆ Metric.ball c r :=
    Metric.ball_subset_ball' (by dsimp [r₂]; linarith [mem_ball.mp hy₂])
  obtain ⟨ρ₁, hρ₁_cd, hρ₁_tsupp, hρ₁_int⟩ := exists_smooth_normed_bump n hr₁
  obtain ⟨ρ₂, hρ₂_cd, hρ₂_tsupp, hρ₂_int⟩ := exists_smooth_normed_bump n hr₂
  have hρ₁_supp : tsupport ρ₁ ⊆ Metric.ball 0 r₁ :=
    hρ₁_tsupp.trans (Metric.closedBall_subset_ball (by linarith))
  have hρ₂_supp : tsupport ρ₂ ⊆ Metric.ball 0 r₂ :=
    hρ₂_tsupp.trans (Metric.closedBall_subset_ball (by linarith))
  have h1 := smoothDegree_eq_heinzIntegral hΩ_open hΩ_bdd hf_cont hf_diff hr₁
    (hdisj.mono_left hsub₁) hρ₁_cd hρ₁_supp hρ₁_int
  have h2 := smoothDegree_eq_heinzIntegral hΩ_open hΩ_bdd hf_cont hf_diff hr₂
    (hdisj.mono_left hsub₂) hρ₂_cd hρ₂_supp hρ₂_int
  have hψ₁_supp : tsupport (fun z => ρ₁ (z - y₁)) ⊆ Metric.ball c r := by
    rw [tsupport_comp_sub_right]
    intro z hz
    have hmem : z - y₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := hρ₁_supp hz
    exact hsub₁ (by simpa [mem_ball, dist_eq_norm] using hmem)
  have hψ₂_supp : tsupport (fun z => ρ₂ (z - y₂)) ⊆ Metric.ball c r := by
    rw [tsupport_comp_sub_right]
    intro z hz
    have hmem : z - y₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := hρ₂_supp hz
    exact hsub₂ (by simpa [mem_ball, dist_eq_norm] using hmem)
  have heq : (smoothDegree f Ω y₁ : ℝ) = (smoothDegree f Ω y₂ : ℝ) := by
    rw [h1, h2, heinzIntegral, heinzIntegral]
    exact heinzIntegral_eq_of_tsupport_subset_ball hr hΩ_open hΩ_bdd hf_cont hf_diff hdisj
      (hρ₁_cd.comp (contDiff_id.sub contDiff_const))
      (hρ₂_cd.comp (contDiff_id.sub contDiff_const))
      hψ₁_supp hψ₂_supp (by
        change ∫ z, ρ₁ (z - y₁) = ∫ z, ρ₂ (z - y₂)
        rw [integral_sub_right_eq_self ρ₁ y₁, integral_sub_right_eq_self ρ₂ y₂, hρ₁_int, hρ₂_int])
  exact Int.cast_injective heq

/-! ### Smooth Homotopy Invariance -/

/-- **Smooth Homotopy Invariance** (Fonseca–Gangbo Ch. 1; Deimling Ch. 1;
Outerelo–Ruiz Ch. IV):
If `H : ℝ × ℝⁿ → ℝⁿ` is continuous on `[0, 1] × closure Ω`, each slice `H (t, ·)` is `C²` on `Ω`,
the spatial derivative `(t, x) ↦ D_x H(t, x)` is continuous on `[0, 1] × Ω`, and
`y ∉ H(t, ·) '' frontier Ω` for all `t ∈ [0, 1]`, then
`smoothDegree (fun x => H (0, x)) Ω y = smoothDegree (fun x => H (1, x)) Ω y`. -/
theorem smoothDegree_homotopy {n : ℕ}
    {H : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_diff : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun x => H (t, x)) Ω)
    (hH_fderiv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun x => H (p.1, x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Ω))
    (hH_bdry : ∀ t ∈ Icc (0 : ℝ) 1, y ∉ (fun x => H (t, x)) '' frontier Ω) :
    smoothDegree (fun x => H (0, x)) Ω y = smoothDegree (fun x => H (1, x)) Ω y := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have himg_comp : IsCompact (H '' (Icc (0 : ℝ) 1 ×ˢ frontier Ω)) :=
    (isCompact_Icc.prod hfr_comp).image_of_continuousOn
      (hH_cont.mono (Set.prod_mono subset_rfl frontier_subset_closure))
  have hy_not : y ∉ H '' (Icc (0 : ℝ) 1 ×ˢ frontier Ω) := by
    rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, hEq⟩
    exact hH_bdry t ht ⟨x, hx, hEq⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp himg_comp.isClosed.isOpen_compl y hy_not
  have hdisj : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (Metric.ball y r) ((fun x => H (t, x)) '' frontier Ω) := by
    intro t ht
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hx, rfl⟩
    exact hr_sub hz ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  obtain ⟨ρ, hρ_cd, hρ_tsupp, hρ_int⟩ := exists_smooth_normed_bump n hr_pos
  have hρ_supp : tsupport ρ ⊆ Metric.ball 0 r :=
    hρ_tsupp.trans (Metric.closedBall_subset_ball (by linarith))
  let Φ : ℝ → ℝ := fun t => heinzIntegral (fun x => H (t, x)) Ω y ρ
  have hΦ_eq_deg : ∀ t ∈ Icc (0 : ℝ) 1, (smoothDegree (fun x => H (t, x)) Ω y : ℝ) = Φ t := by
    intro t ht
    have hslice_cont : ContinuousOn (fun x => H (t, x)) (closure Ω) :=
      hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx⟩)
    exact smoothDegree_eq_heinzIntegral hΩ_open hΩ_bdd hslice_cont (hH_diff t ht) hr_pos
      (hdisj t ht) hρ_cd hρ_supp hρ_int
  let A : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (Icc (0 : ℝ) 1 ×ˢ closure Ω) ∩ H ⁻¹' Metric.closedBall y (r / 2)
  have hA_comp : IsCompact A :=
    (isCompact_Icc.prod hΩ_bdd.isCompact_closure).of_isClosed_subset
      (hH_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_closure) isClosed_closedBall)
      inter_subset_left
  let K : Set (EuclideanSpace ℝ (Fin n)) := Prod.snd '' A
  have hK_comp : IsCompact K := hA_comp.image continuous_snd
  have hK_sub_Ω : K ⊆ Ω := by
    rintro x ⟨⟨t, x'⟩, ⟨⟨ht, hx'cl⟩, hball⟩, rfl⟩
    by_contra hxΩ
    have hfr : x' ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure]; exact ⟨hx'cl, subset_closure hxΩ⟩
    have hmem_ball : H (t, x') ∈ Metric.ball y r :=
      Metric.closedBall_subset_ball (by linarith) hball
    exact Set.disjoint_left.mp (hdisj t ht) hmem_ball ⟨x', hfr, rfl⟩
  let G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x =>
    ρ (H (t, x) - y) * (fderiv ℝ (fun z => H (t, z)) x).det
  have hΦ_eq_K : ∀ t ∈ Icc (0 : ℝ) 1, Φ t = ∫ x in K, G t x := by
    intro t ht
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ_open.measurableSet.nullMeasurableSet
      hK_sub_Ω (Filter.Eventually.of_forall fun x ⟨hxΩ, hxK⟩ => ?_)
    have hnot_cb : H (t, x) ∉ Metric.closedBall y (r / 2) := fun hmem =>
      hxK ⟨(t, x), ⟨⟨ht, subset_closure hxΩ⟩, hmem⟩, rfl⟩
    have hnot_tsupp : H (t, x) - y ∉ tsupport ρ := by
      intro hmem
      apply hnot_cb
      simpa [mem_closedBall, dist_eq_norm] using hρ_tsupp hmem
    simp [image_eq_zero_of_notMem_tsupport hnot_tsupp]
  have hG_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => G p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ K) := by
    have hsub_cl : Icc (0 : ℝ) 1 ×ˢ K ⊆ Icc (0 : ℝ) 1 ×ˢ closure Ω :=
      Set.prod_mono subset_rfl (hK_sub_Ω.trans subset_closure)
    have hsub_Ω : Icc (0 : ℝ) 1 ×ˢ K ⊆ Icc (0 : ℝ) 1 ×ˢ Ω :=
      Set.prod_mono subset_rfl hK_sub_Ω
    refine ContinuousOn.mul ?_
      (ContinuousLinearMap.continuous_det.comp_continuousOn (hH_fderiv_cont.mono hsub_Ω))
    exact hρ_cd.continuous.comp_continuousOn ((hH_cont.mono hsub_cl).sub continuousOn_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK_comp).exists_bound_of_continuousOn hG_cont
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) 1) := by
    have hK_cont : ContinuousOn (fun t => ∫ x in K, G t x) (Icc (0 : ℝ) 1) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => M)
        (μ := volume.restrict K) ?_ ?_ ?_ ?_
      · intro t ht
        have hslice : ContinuousOn (G t) K :=
          hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx⟩)
        exact hslice.aestronglyMeasurable hK_comp.isClosed.measurableSet
      · intro t ht
        rw [ae_restrict_iff' hK_comp.isClosed.measurableSet]
        exact Filter.Eventually.of_forall fun x hx => hM (t, x) ⟨ht, hx⟩
      · exact integrableOn_const (hs := hK_comp.measure_lt_top.ne)
      · rw [ae_restrict_iff' hK_comp.isClosed.measurableSet]
        exact Filter.Eventually.of_forall fun x hx =>
          hG_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hx⟩)
    exact hK_cont.congr hΦ_eq_K
  let d : ℝ → ℤ := fun t => smoothDegree (fun x => H (t, x)) Ω y
  have hloc_const : IsClopen {t : Icc (0 : ℝ) 1 | d t.1 = d 0} := by
    have hopen_eq : ∀ k : ℤ, IsOpen {t : Icc (0 : ℝ) 1 | d t.1 = k} := by
      intro k
      have heq : {t : Icc (0 : ℝ) 1 | d t.1 = k} =
          (fun t : Icc (0 : ℝ) 1 => Φ t.1) ⁻¹' Metric.ball (k : ℝ) (1 / 2) := by
        ext ⟨t, ht⟩
        simp only [mem_ofPred_eq, mem_preimage, mem_ball, Real.dist_eq, ← hΦ_eq_deg t ht]
        constructor
        · intro hk; dsimp only [d] at hk; rw [hk, sub_self, abs_zero]; norm_num
        · intro hlt
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(d t : ℝ) - (k : ℝ)| := by
            have hdiff : (d t - k : ℤ) ≠ 0 := sub_ne_zero.mpr hne
            have habs : (1 : ℤ) ≤ |d t - k| := Int.one_le_abs hdiff
            exact_mod_cast habs
          linarith
      rw [heq]
      exact isOpen_ball.preimage hΦ_cont.domRestrict
    refine ⟨?_, hopen_eq (d 0)⟩
    rw [← isOpen_compl_iff]
    have hcompl : ({t : Icc (0 : ℝ) 1 | d t.1 = d 0})ᶜ =
        ⋃ (k : ℤ) (_ : k ≠ d 0), {t : Icc (0 : ℝ) 1 | d t.1 = k} := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨d t.1, h, rfl⟩, fun ⟨_, hk, heq⟩ => heq ▸ hk⟩
    rw [hcompl]
    exact isOpen_iUnion fun k => isOpen_iUnion fun _ => hopen_eq k
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have hclopen_univ := hloc_const.eq_univ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, rfl⟩
  have h1_mem : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈
      {t : Icc (0 : ℝ) 1 | d t.1 = d 0} := by
    rw [hclopen_univ]; trivial
  exact h1_mem.symm

/-- **Linear Homotopy Invariance for `C²` Maps**:
If `f, g ∈ C(closure Ω) ∩ C²(Ω)` and `y ∉ ((1 - t) • f + t • g) '' frontier Ω` for all
`t ∈ [0, 1]`, then `smoothDegree f Ω y = smoothDegree g Ω y`. -/
theorem smoothDegree_linear_homotopy {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω) (hg_diff : ContDiffOn ℝ 2 g Ω)
    (hbdry : ∀ t ∈ Icc (0 : ℝ) 1,
      y ∉ (fun x => (1 - t) • f x + t • g x) '' frontier Ω) :
    smoothDegree f Ω y = smoothDegree g Ω y := by
  let H : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p => (1 - p.1) • f p.2 + p.1 • g p.2
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) := by
    refine ContinuousOn.add ?_ ?_
    · exact (continuousOn_const.sub continuousOn_fst).smul
        (hf_cont.comp continuousOn_snd fun _ hp => hp.2)
    · exact continuousOn_fst.smul (hg_cont.comp continuousOn_snd fun _ hp => hp.2)
  have hH_diff : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun x => H (t, x)) Ω := fun t _ =>
    (hf_diff.const_smul (1 - t)).add (hg_diff.const_smul t)
  have hH_fderiv : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ω,
      fderiv ℝ (fun x => H (p.1, x)) p.2 =
        (1 - p.1) • fderiv ℝ f p.2 + p.1 • fderiv ℝ g p.2 := by
    intro ⟨t, x⟩ ⟨_, hx⟩
    have hf_d : DifferentiableAt ℝ f x :=
      (hf_diff.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero
    have hg_d : DifferentiableAt ℝ g x :=
      (hg_diff.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero
    exact ((hf_d.hasFDerivAt.const_smul (1 - t)).add (hg_d.hasFDerivAt.const_smul t)).fderiv
  have hf'_cont : ContinuousOn (fderiv ℝ f) Ω := by
    have h2 := (hf_diff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousOn_fderivWithin
      hΩ_open.uniqueDiffOn (by simp)
    exact h2.congr fun x hx => by rw [fderivWithin_of_isOpen hΩ_open hx]
  have hg'_cont : ContinuousOn (fderiv ℝ g) Ω := by
    have h2 := (hg_diff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousOn_fderivWithin
      hΩ_open.uniqueDiffOn (by simp)
    exact h2.congr fun x hx => by rw [fderivWithin_of_isOpen hΩ_open hx]
  have hH_fderiv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun x => H (p.1, x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Ω) := by
    refine ContinuousOn.congr ?_ hH_fderiv
    refine ContinuousOn.add ?_ ?_
    · exact (continuousOn_const.sub continuousOn_fst).smul
        (hf'_cont.comp continuousOn_snd fun _ hp => hp.2)
    · exact continuousOn_fst.smul (hg'_cont.comp continuousOn_snd fun _ hp => hp.2)
  have hhom := smoothDegree_homotopy hΩ_open hΩ_bdd hH_cont hH_diff hH_fderiv_cont hbdry
  have h0 : (fun x => H (0, x)) = f := by ext x; simp [H]
  have h1 : (fun x => H (1, x)) = g := by ext x; simp [H]
  rwa [h0, h1] at hhom

end TruthMines.Core.Topology.BrouwerDegree

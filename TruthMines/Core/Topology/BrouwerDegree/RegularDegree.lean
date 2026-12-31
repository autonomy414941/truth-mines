/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Regular-Value Degree and Heinz Integral Representation

This module develops the first stage of analytic Brouwer degree theory on bounded open domains
`Ω ⊂ EuclideanSpace ℝ (Fin n)`, following Fonseca–Gangbo (*Degree Theory in Analysis and
Applications*, Ch. 1), Deimling (*Nonlinear Functional Analysis*, Ch. 1), and Outerelo–Ruiz
(*Mapping Degree Theory*, Ch. IV):

1. `detSign`: the sign (`-1`, `0`, or `1`) of the determinant of a continuous linear endomorphism.
2. `IsRegularValue`: `y` is a regular value of `f` on `Ω` if `det(Df(x)) ≠ 0` at every preimage
   `x ∈ Ω ∩ f⁻¹({y})`.
3. `finite_preimage_inter_of_isRegularValue`: for bounded open `Ω`, `f ∈ C(closure Ω) ∩ C¹(Ω)`,
   and a regular value `y ∉ f '' frontier Ω`, the preimage `Ω ∩ f⁻¹({y})` is finite.
4. `regularDegree`: the signed preimage count `∑ x ∈ Ω ∩ f⁻¹({y}), detSign (fderiv ℝ f x)`.
5. `regularDegree_eq_heinzIntegral`: Heinz's integral representation
   `(regularDegree f Ω y : ℝ) = ∫ x in Ω, ρ (f x - y) * (fderiv ℝ f x).det`
   for every continuous normalized bump `ρ` supported in a sufficiently small ball around `0`.
-/

set_option autoImplicit false

open Bornology MeasureTheory Metric Set
open scoped Classical _root_.Topology

@[expose] public section

namespace TruthMines.Core.Topology.BrouwerDegree

/-- Sign of the determinant of a continuous linear endomorphism on `EuclideanSpace ℝ (Fin n)`:
`1` if `det L > 0`, `-1` if `det L < 0`, and `0` if `det L = 0`. -/
noncomputable def detSign {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : ℤ :=
  if 0 < L.det then 1 else if L.det < 0 then -1 else 0

lemma detSign_of_pos {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : 0 < L.det) : detSign L = 1 := by
  simp [detSign, h]

lemma detSign_of_neg {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : L.det < 0) : detSign L = -1 := by
  simp [detSign, h, not_lt.mpr h.le]

lemma detSign_of_zero {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : L.det = 0) : detSign L = 0 := by
  simp [detSign, h]

lemma detSign_mul_abs_det {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (detSign L : ℝ) * |L.det| = L.det := by
  rcases lt_trichotomy L.det 0 with h | h | h
  · rw [detSign_of_neg h, abs_of_neg h]
    push_cast
    ring
  · rw [detSign_of_zero h, h]
    simp
  · rw [detSign_of_pos h, abs_of_pos h]
    simp

lemma detSign_id (n : ℕ) :
    detSign (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = 1 := by
  apply detSign_of_pos
  have h : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 := by
    change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1
    exact LinearMap.det_id
  linarith

/-- `y` is a regular value of `f` on `Ω` if the Jacobian determinant `(fderiv ℝ f x).det`
is nonzero at every point `x ∈ Ω` with `f x = y`. -/
def IsRegularValue {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ Ω, f x = y → (fderiv ℝ f x).det ≠ 0

/-- The regular-value Brouwer degree: signed count of preimages of `y` in `Ω`,
defined unconditionally via `finsum`. When `Ω ∩ f⁻¹({y})` is finite, it equals the
finite sum `∑ x ∈ (Ω ∩ f⁻¹({y})).toFinset, detSign (fderiv ℝ f x)`. -/
noncomputable def regularDegree {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℤ :=
  ∑ᶠ x ∈ Ω ∩ f ⁻¹' {y}, detSign (fderiv ℝ f x)

/-- The Heinz integral of `f` over `Ω` centered at `y` with kernel `ρ`. -/
noncomputable def heinzIntegral {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in Ω, ρ (f x - y) * (fderiv ℝ f x).det

/-- When `Ω ∩ f⁻¹({y})` is finite, `regularDegree` equals the finite sum over it. -/
theorem regularDegree_eq_sum {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hfin : (Ω ∩ f ⁻¹' {y}).Finite) :
    regularDegree f Ω y = ∑ x ∈ hfin.toFinset, detSign (fderiv ℝ f x) :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

/-- If `y ∉ f '' Ω`, then `regularDegree f Ω y = 0`. -/
theorem regularDegree_eq_zero_of_not_mem_image {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ f '' Ω) :
    regularDegree f Ω y = 0 := by
  have hempty : Ω ∩ f ⁻¹' {y} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hxΩ, hfx⟩
    exact hy ⟨x, hxΩ, hfx⟩
  simp [regularDegree, hempty]

/-- Regular degree of the identity map at a point inside `Ω` is `1`. -/
theorem regularDegree_id_of_mem {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Ω) :
    regularDegree id Ω y = 1 := by
  have hset : Ω ∩ id ⁻¹' {y} = {y} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, id_eq, mem_singleton_iff]
    exact ⟨fun h => h.2, by rintro rfl; exact ⟨hy, rfl⟩⟩
  rw [regularDegree, hset, finsum_mem_singleton, fderiv_id, detSign_id]

/-- Regular degree of the identity map at a point outside `Ω` is `0`. -/
theorem regularDegree_id_of_not_mem {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ Ω) :
    regularDegree id Ω y = 0 :=
  regularDegree_eq_zero_of_not_mem_image (by simpa using hy)

/-- A continuous linear endomorphism of `EuclideanSpace ℝ (Fin n)` with nonzero determinant
upgrades to a continuous linear equivalence. -/
private noncomputable def equivOfDetNeZero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : L.det ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.equivOfIsUnitDet (f := (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))
    (isUnit_iff_ne_zero.mpr hL)).toContinuousLinearEquiv

private lemma equivOfDetNeZero_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : L.det ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    equivOfDetNeZero L hL x = L x := by
  change (LinearMap.equivOfIsUnitDet (f := (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))
    (isUnit_iff_ne_zero.mpr hL)) x = (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) x
  exact LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hL) x

private lemma equivOfDetNeZero_toContinuousLinearMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : L.det ≠ 0) :
    ((equivOfDetNeZero L hL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] _) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = L := by
  ext x
  exact congr_fun (congr_arg WithLp.ofLp (equivOfDetNeZero_apply L hL x)) _

/-- Regular degree of an invertible continuous linear map `A` at `y ∈ A '' Ω` is `detSign A`. -/
theorem regularDegree_continuousLinearMap {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : A.det ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ A '' Ω) :
    regularDegree A Ω y = detSign A := by
  obtain ⟨x₀, hx₀Ω, rfl⟩ := hy
  have hbij : Function.Injective A := by
    intro u v huv
    have h1 : equivOfDetNeZero A hA u = equivOfDetNeZero A hA v := by
      rw [equivOfDetNeZero_apply, equivOfDetNeZero_apply, huv]
    exact (equivOfDetNeZero A hA).injective h1
  have hset : Ω ∩ A ⁻¹' {A x₀} = {x₀} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => hbij h.2, by rintro rfl; exact ⟨hx₀Ω, rfl⟩⟩
  rw [regularDegree, hset, finsum_mem_singleton, ContinuousLinearMap.fderiv]

/-- Local diffeomorphism around a regular point: if `f` is `C¹` on an open set `Ω` and
`det (fderiv ℝ f a) ≠ 0` at `a ∈ Ω`, there is an open neighborhood `U` of `a` with
`closure U ⊆ Ω`, `IsCompact (closure U)`, on which `f` is injective with open image `f '' U`,
and `(fderiv ℝ f x).det` has the same sign as `(fderiv ℝ f a).det` for all `x ∈ U`. -/
private lemma exists_local_diffeo_at {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (ha : a ∈ Ω)
    (hf : ContDiffOn ℝ 1 f Ω)
    (hdet : (fderiv ℝ f a).det ≠ 0) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ a ∈ U ∧ closure U ⊆ Ω ∧ IsCompact (closure U) ∧
      InjOn f U ∧ IsOpen (f '' U) ∧
      ∀ x ∈ U, detSign (fderiv ℝ f x) = detSign (fderiv ℝ f a) := by
  have hf_at : ContDiffAt ℝ 1 f a := hf.contDiffAt (hΩ.mem_nhds ha)
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f a) a :=
    hf_at.hasStrictFDerivAt one_ne_zero
  let eL := equivOfDetNeZero (fderiv ℝ f a) hdet
  have hstrict' : HasStrictFDerivAt f (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] _) a := by
    rwa [equivOfDetNeZero_toContinuousLinearMap]
  let φ := hstrict'.toOpenPartialHomeomorph f
  have ha_src : a ∈ φ.source := hstrict'.mem_toOpenPartialHomeomorph_source
  have hfderiv_cont : ContinuousOn (fun x => (fderiv ℝ f x).det) Ω := by
    have h1 : ContinuousOn (fderiv ℝ f) Ω := by
      have h2 := hf.continuousOn_fderivWithin hΩ.uniqueDiffOn (by simp)
      refine h2.congr fun x hx => ?_
      rw [fderivWithin_of_isOpen hΩ hx]
    exact ContinuousLinearMap.continuous_det.comp_continuousOn h1
  have hsign_nhds : {x | detSign (fderiv ℝ f x) = detSign (fderiv ℝ f a)} ∈ 𝓝 a := by
    have hcont_at : ContinuousAt (fun x => (fderiv ℝ f x).det) a :=
      hfderiv_cont.continuousAt (hΩ.mem_nhds ha)
    rcases lt_trichotomy (fderiv ℝ f a).det 0 with hneg | hzero | hpos
    · have hev : ∀ᶠ x in 𝓝 a, (fderiv ℝ f x).det < 0 := hcont_at.eventually (Iio_mem_nhds hneg)
      filter_upwards [hev] with x hx
      rw [detSign_of_neg hx, detSign_of_neg hneg]
    · exact absurd hzero hdet
    · have hev : ∀ᶠ x in 𝓝 a, 0 < (fderiv ℝ f x).det := hcont_at.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hev] with x hx
      rw [detSign_of_pos hx, detSign_of_pos hpos]
  have hcomb : Ω ∩ φ.source ∩ {x | detSign (fderiv ℝ f x) = detSign (fderiv ℝ f a)} ∈ 𝓝 a :=
    Filter.inter_mem (Filter.inter_mem (hΩ.mem_nhds ha) (φ.open_source.mem_nhds ha_src)) hsign_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hcomb
  let U := Metric.ball a (r / 2)
  have hU_open : IsOpen U := isOpen_ball
  have ha_U : a ∈ U := mem_ball_self (half_pos hr_pos)
  have hU_sub : U ⊆ Ω ∩ φ.source ∩ {x | detSign (fderiv ℝ f x) = detSign (fderiv ℝ f a)} :=
    (Metric.ball_subset_ball (by linarith)).trans hr_sub
  have hcl_sub : closure U ⊆ Ω := by
    calc closure U ⊆ Metric.closedBall a (r / 2) := closure_ball_subset_closedBall
      _ ⊆ Metric.ball a r := Metric.closedBall_subset_ball (by linarith)
      _ ⊆ Ω := fun x hx => (hr_sub hx).1.1
  have hcl_compact : IsCompact (closure U) := isBounded_ball.isCompact_closure
  have hinj : InjOn f U := by
    have hφ_eq : EqOn φ f φ.source := fun x _ => rfl
    refine (φ.injOn.mono (fun x hx => (hU_sub hx).1.2)).congr (fun x hx => hφ_eq (hU_sub hx).1.2)
  have himg_open : IsOpen (f '' U) := by
    have heq : f '' U = φ '' U := by
      ext z; simp [φ]
    rw [heq]
    exact φ.isOpen_image_of_subset_source hU_open (fun x hx => (hU_sub hx).1.2)
  exact ⟨U, hU_open, ha_U, hcl_sub, hcl_compact, hinj, himg_open, fun x hx => (hU_sub hx).2⟩

/-- Finiteness of the regular preimage: if `Ω` is bounded and open, `f` is continuous on
`closure Ω` and `C¹` on `Ω`, and `y ∉ f '' frontier Ω` is a regular value of `f` on `Ω`,
then `Ω ∩ f⁻¹({y})` is finite. -/
theorem finite_preimage_inter_of_isRegularValue {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 1 f Ω)
    (hy_bdry : y ∉ f '' frontier Ω)
    (hy_reg : IsRegularValue f Ω y) :
    (Ω ∩ f ⁻¹' {y}).Finite := by
  set S := Ω ∩ f ⁻¹' {y}
  have hS_eq : S = closure Ω ∩ f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨hxΩ, hfx⟩
      exact ⟨subset_closure hxΩ, hfx⟩
    · rintro ⟨hxcl, hfx⟩
      by_cases hxΩ : x ∈ Ω
      · exact ⟨hxΩ, hfx⟩
      · exfalso
        apply hy_bdry
        refine ⟨x, ?_, hfx⟩
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hxcl, subset_closure hxΩ⟩
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact hΩ_bdd.isCompact_closure.of_isClosed_subset
      (hf_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  have hisol : ∀ a : EuclideanSpace ℝ (Fin n),
      ∃ U : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ (a ∈ S → a ∈ U ∧ U ∩ S = {a}) := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨U, hU_open, ha_U, _, _, hinj, _, _⟩ :=
        exists_local_diffeo_at hΩ_open ha.1 hf_diff (hy_reg a ha.1 ha.2)
      refine ⟨U, hU_open, fun _ => ⟨ha_U, ?_⟩⟩
      ext x
      constructor
      · rintro ⟨hxU, hxS⟩
        exact hinj hxU ha_U (hxS.2.trans ha.2.symm)
      · rintro rfl
        exact ⟨ha_U, ha⟩
    · exact ⟨∅, isOpen_empty, fun h => absurd h ha⟩
  choose U hU_open hU_prop using hisol
  obtain ⟨t, ht_S, ht_fin, ht_cov⟩ := hS_compact.elim_finite_subcover_image
    (fun a _ => hU_open a) (fun a ha => mem_biUnion ha (hU_prop a ha).1)
  refine ht_fin.subset fun x hx => ?_
  have hx' := ht_cov hx
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨a, ha_t, hxUa⟩ := hx'
  have ha_S : a ∈ S := ht_S ha_t
  have hmem : x ∈ U a ∩ S := ⟨hxUa, hx⟩
  rw [(hU_prop a ha_S).2] at hmem
  rwa [mem_singleton_iff.mp hmem]

/-- **Heinz Integral Representation** (Fonseca–Gangbo Ch. 1; Deimling Ch. 1;
Outerelo–Ruiz Ch. IV §1): For bounded open `Ω ⊂ ℝⁿ`, `f ∈ C(closure Ω) ∩ C¹(Ω)`, and a
regular value `y ∉ f '' frontier Ω`, there exists `δ > 0` such that for every continuous
function `ρ : ℝⁿ → ℝ` with `Function.support ρ ⊆ ball 0 δ` and `∫ z, ρ z = 1`,
`(regularDegree f Ω y : ℝ) = ∫ x in Ω, ρ (f x - y) * (fderiv ℝ f x).det`. -/
theorem regularDegree_eq_heinzIntegral {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 1 f Ω)
    (hy_bdry : y ∉ f '' frontier Ω)
    (hy_reg : IsRegularValue f Ω y) :
    ∃ δ > 0, ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous ρ →
      Function.support ρ ⊆ Metric.ball 0 δ →
      ∫ z, ρ z = 1 →
      (regularDegree f Ω y : ℝ) = heinzIntegral f Ω y ρ := by
  set S := Ω ∩ f ⁻¹' {y}
  have hS_fin : S.Finite :=
    finite_preimage_inter_of_isRegularValue hΩ_open hΩ_bdd hf_cont hf_diff hy_bdry hy_reg
  let Sf : Finset (EuclideanSpace ℝ (Fin n)) := hS_fin.toFinset
  have hSf_mem : ∀ a, a ∈ Sf ↔ a ∈ S := fun a => hS_fin.mem_toFinset
  -- Choose pairwise-disjoint local diffeomorphism neighborhoods `W a` around each `a ∈ Sf`
  have hloc : ∀ a : EuclideanSpace ℝ (Fin n),
      ∃ W : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen W ∧ (a ∈ Sf →
          a ∈ W ∧ closure W ⊆ Ω ∧ IsCompact (closure W) ∧
          InjOn f W ∧ IsOpen (f '' W) ∧
          (∀ x ∈ W, detSign (fderiv ℝ f x) = detSign (fderiv ℝ f a)) ∧
          (∀ b ∈ Sf, b ≠ a → W ⊆ Metric.ball a (dist a b / 2))) := by
    intro a
    by_cases ha : a ∈ Sf
    · have haS : a ∈ S := (hSf_mem a).mp ha
      have hex_r : ∃ r > 0, ∀ b ∈ Sf, b ≠ a → r ≤ dist a b / 2 := by
        let T := Sf.erase a
        by_cases hT : T.Nonempty
        · let m := T.inf' hT (fun b => dist a b / 2)
          have hm_pos : 0 < m := by
            rw [Finset.lt_inf'_iff]
            intro b hb
            have hne : b ≠ a := (Finset.mem_erase.mp hb).1
            exact half_pos (dist_pos.mpr hne.symm)
          refine ⟨m, hm_pos, fun b hb hne => ?_⟩
          exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, hb⟩)
        · refine ⟨1, zero_lt_one, fun b hb hne => ?_⟩
          exact absurd ⟨b, Finset.mem_erase.mpr ⟨hne, hb⟩⟩ hT
      obtain ⟨r, hr_pos, hr_sep⟩ := hex_r
      have hΩ'_open : IsOpen (Ω ∩ Metric.ball a r) := hΩ_open.inter isOpen_ball
      have ha_Ω' : a ∈ Ω ∩ Metric.ball a r := ⟨haS.1, mem_ball_self hr_pos⟩
      obtain ⟨W, hW_open, ha_W, hclW, hcompW, hinjW, himgW, hsignW⟩ :=
        exists_local_diffeo_at hΩ'_open ha_Ω' (hf_diff.mono inter_subset_left) (hy_reg a haS.1 haS.2)
      refine ⟨W, hW_open, fun _ => ⟨ha_W, hclW.trans inter_subset_left, hcompW, hinjW, himgW,
        hsignW, fun b hb hne => ?_⟩⟩
      exact (subset_closure.trans (hclW.trans inter_subset_right)).trans
        (Metric.ball_subset_ball (hr_sep b hb hne))
    · exact ⟨∅, isOpen_empty, fun h => absurd h ha⟩
  choose W hW_open hW_prop using hloc
  -- `{W a}_{a ∈ Sf}` are pairwise disjoint
  have hW_disj : PairwiseDisjoint (Sf : Set (EuclideanSpace ℝ (Fin n))) W := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    have h1 : x ∈ Metric.ball a (dist a b / 2) := (hW_prop a ha).2.2.2.2.2.2 b hb hab.symm hxa
    have h2 : x ∈ Metric.ball b (dist b a / 2) := (hW_prop b hb).2.2.2.2.2.2 a ha hab hxb
    have hd1 : dist x a < dist a b / 2 := mem_ball.mp h1
    have hd2 : dist x b < dist b a / 2 := mem_ball.mp h2
    have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
    rw [dist_comm a x] at htri
    rw [dist_comm b a] at hd2
    linarith
  -- Compact complement `K := closure Ω \ ⋃ a ∈ Sf, W a` avoids `y` under `f`
  set U := ⋃ a ∈ Sf, W a
  have hU_sub_Ω : U ⊆ Ω := by
    intro x hx
    simp only [U, mem_iUnion] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    exact (hW_prop a ha).2.1 (subset_closure hxa)
  set K := closure Ω \ U
  have hU_open : IsOpen U := isOpen_biUnion fun a _ => hW_open a
  have hK_compact : IsCompact K := hΩ_bdd.isCompact_closure.diff hU_open
  have hy_not_fK : y ∉ f '' K := by
    rintro ⟨x, ⟨hxcl, hxU⟩, hfx⟩
    by_cases hxΩ : x ∈ Ω
    · have hxSf : x ∈ Sf := (hSf_mem x).mpr ⟨hxΩ, hfx⟩
      exact hxU (mem_biUnion hxSf (hW_prop x hxSf).1)
    · apply hy_bdry
      refine ⟨x, ?_, hfx⟩
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hxcl, subset_closure hxΩ⟩
  have hfK_closed : IsClosed (f '' K) :=
    (hK_compact.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    Metric.isOpen_iff.mp hfK_closed.isOpen_compl y hy_not_fK
  -- Positive radius `δ₂` so `ball y δ₂ ⊆ f '' W a` for every `a ∈ Sf`
  have hball_img : ∀ a : EuclideanSpace ℝ (Fin n),
      ∃ r > 0, a ∈ Sf → Metric.ball y r ⊆ f '' W a := by
    intro a
    by_cases ha : a ∈ Sf
    · have haS : a ∈ S := (hSf_mem a).mp ha
      have hy_img : y ∈ f '' W a := ⟨a, (hW_prop a ha).1, haS.2⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hW_prop a ha).2.2.2.2.1 y hy_img
      exact ⟨r, hr_pos, fun _ => hr_sub⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h ha⟩
  choose r_img hr_img_pos hr_img_sub using hball_img
  have hex_δ₂ : ∃ δ₂ > 0, ∀ a ∈ Sf, Metric.ball y δ₂ ⊆ f '' W a := by
    by_cases hSf_ne : Sf.Nonempty
    · let m := Sf.inf' hSf_ne r_img
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hSf_ne).mpr fun a _ => hr_img_pos a
      refine ⟨m, hm_pos, fun a ha => ?_⟩
      exact (Metric.ball_subset_ball (Finset.inf'_le r_img ha)).trans (hr_img_sub a ha)
    · refine ⟨1, zero_lt_one, fun a ha => ?_⟩
      exact absurd ⟨a, ha⟩ hSf_ne
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hex_δ₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ρ hρ_cont hρ_supp hρ_int => ?_⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ρ (f x - y) * (fderiv ℝ f x).det
  -- `g` vanishes on `Ω \ U`
  have hg_zero_diff : ∀ x ∈ Ω \ U, g x = 0 := by
    intro x ⟨hxΩ, hxU⟩
    have hxK : x ∈ K := ⟨subset_closure hxΩ, hxU⟩
    have hfx_not_ball : f x ∉ Metric.ball y δ₁ := fun h => hδ₁_sub h ⟨x, hxK, rfl⟩
    have hsub_not_ball : f x - y ∉ Metric.ball 0 (min δ₁ δ₂) := by
      intro hmem
      apply hfx_not_ball
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖f x - y‖ < min δ₁ δ₂ := by simpa [mem_ball, dist_eq_norm] using hmem
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hρ0 : ρ (f x - y) = 0 := by
      by_contra hne
      exact hsub_not_ball (hρ_supp hne)
    simp [g, hρ0]
  -- Continuity of `x ↦ (fderiv ℝ f x).det` on `Ω`
  have hdet_cont : ContinuousOn (fun x => (fderiv ℝ f x).det) Ω := by
    have h1 : ContinuousOn (fderiv ℝ f) Ω := by
      have h2 := hf_diff.continuousOn_fderivWithin hΩ_open.uniqueDiffOn (by simp)
      refine h2.congr fun x hx => ?_
      rw [fderivWithin_of_isOpen hΩ_open hx]
    exact ContinuousLinearMap.continuous_det.comp_continuousOn h1
  -- `g` is integrable on each `W a` (continuous on compact `closure (W a) ⊆ Ω`)
  have hg_int_W : ∀ a ∈ Sf, IntegrableOn g (W a) := by
    intro a ha
    have hcl_sub : closure (W a) ⊆ Ω := (hW_prop a ha).2.1
    have hcomp : IsCompact (closure (W a)) := (hW_prop a ha).2.2.1
    have hg_cont : ContinuousOn g (closure (W a)) := by
      refine ContinuousOn.mul ?_ (hdet_cont.mono hcl_sub)
      exact hρ_cont.comp_continuousOn
        ((hf_cont.mono (hcl_sub.trans subset_closure)).sub continuousOn_const)
    exact (hg_cont.integrableOn_compact hcomp).mono_set subset_closure
  -- Reduce the integral over `Ω` to the sum of integrals over `W a`
  have hint_eq_U : ∫ x in Ω, g x = ∫ x in U, g x :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hΩ_open.measurableSet.nullMeasurableSet hU_sub_Ω
      (Filter.Eventually.of_forall hg_zero_diff)
  have hint_U : ∫ x in U, g x = ∑ a ∈ Sf, ∫ x in W a, g x :=
    integral_biUnion_finset Sf (fun a _ => (hW_open a).measurableSet) hW_disj hg_int_W
  -- Evaluate each local integral via Mathlib's change of variables formula
  have hint_Wa : ∀ a ∈ Sf, ∫ x in W a, g x = (detSign (fderiv ℝ f a) : ℝ) := by
    intro a ha
    have hW_sub_Ω : W a ⊆ Ω := subset_closure.trans (hW_prop a ha).2.1
    have hsign := (hW_prop a ha).2.2.2.2.2.1
    have heq_on : EqOn g (fun x => (detSign (fderiv ℝ f a) : ℝ) *
        (|(fderiv ℝ f x).det| * ρ (f x - y))) (W a) := by
      intro x hx
      dsimp only [g]
      have hs : detSign (fderiv ℝ f x) = detSign (fderiv ℝ f a) := hsign x hx
      have hmul : (detSign (fderiv ℝ f a) : ℝ) * |(fderiv ℝ f x).det| = (fderiv ℝ f x).det := by
        rw [← hs, detSign_mul_abs_det]
      linarith [mul_comm (ρ (f x - y)) ((fderiv ℝ f x).det),
        mul_assoc (detSign (fderiv ℝ f a) : ℝ) |(fderiv ℝ f x).det| (ρ (f x - y)),
        congr_arg (· * ρ (f x - y)) hmul]
    rw [setIntegral_congr_fun (hW_open a).measurableSet heq_on, integral_const_mul]
    have hf_hasFDeriv : ∀ x ∈ W a, HasFDerivWithinAt f (fderiv ℝ f x) (W a) x := by
      intro x hx
      have hdiff : DifferentiableAt ℝ f x :=
        (hf_diff.contDiffAt (hΩ_open.mem_nhds (hW_sub_Ω hx))).differentiableAt one_ne_zero
      exact hdiff.hasFDerivAt.hasFDerivWithinAt
    have hcov : ∫ z in f '' W a, ρ (z - y) =
        ∫ x in W a, |(fderiv ℝ f x).det| • ρ (f x - y) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume (hW_open a).measurableSet
        hf_hasFDeriv (hW_prop a ha).2.2.2.1 (fun z => ρ (z - y))
    simp only [smul_eq_mul] at hcov
    rw [← hcov]
    have hcompl_zero : ∀ z ∉ f '' W a, ρ (z - y) = 0 := by
      intro z hz
      have hz_not_ball : z ∉ Metric.ball y (min δ₁ δ₂) := fun hmem =>
        hz (hδ₂_sub a ha (Metric.ball_subset_ball (min_le_right _ _) hmem))
      have hsub_not_ball : z - y ∉ Metric.ball 0 (min δ₁ δ₂) := by
        intro hmem
        apply hz_not_ball
        simpa [mem_ball, dist_eq_norm] using hmem
      by_contra hne
      exact hsub_not_ball (hρ_supp hne)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
      integral_sub_right_eq_self ρ y, hρ_int, mul_one]
  -- Combine everything
  rw [heinzIntegral, hint_eq_U, hint_U, Finset.sum_congr rfl hint_Wa,
    regularDegree_eq_sum hS_fin]
  push_cast
  rfl

end TruthMines.Core.Topology.BrouwerDegree

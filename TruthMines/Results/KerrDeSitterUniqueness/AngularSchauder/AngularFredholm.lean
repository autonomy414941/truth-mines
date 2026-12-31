/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularSolves
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-! # Classical weighted angular Schauder and Fredholm theorem

For every pair of nonnegative integer spherical weights and positive
axis scale, the true angular Laplacian shifted by nu has Fredholm
index zero on ordinary even periodic Hölder Banach spaces. A positive
shift gives an actual continuous linear isomorphism; zero shift has
exactly the constants as kernel and the weighted-mean-zero range.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

open Set Filter
open scoped NNReal Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

theorem angularMean_surj (hα : α≤1) (i j : ℕ) :
    Function.Surjective (angularMeanCLM (m:=m) (α:=α) i j) := by
  intro c
  refine ⟨c • angularOne m α hα,?_⟩
  rw [map_smul,angularMeanCLM_one,smul_eq_mul,mul_one]

theorem angularMean_coker_finrank_one (hα : α≤1) (i j : ℕ) :
    Module.finrank ℝ (EvenPeriodic2 m α ⧸ (angularMeanCLM i j).ker)=1 := by
  let e := (angularMeanCLM (m:=m) (α:=α) i j).toLinearMap.quotKerEquivOfSurjective
    (angularMean_surj hα i j)
  rw [e.finrank_eq]
  simp

theorem angularMean_coker_finite (hα : α≤1) (i j : ℕ) :
    ((angularMeanCLM (m:=m) (α:=α) i j).ker).CoFG := by
  let e := (angularMeanCLM (m:=m) (α:=α) i j).toLinearMap.quotKerEquivOfSurjective
    (angularMean_surj hα i j)
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- The exact range statement, for the zero and positive shifts. -/
theorem weightedAngular_range_iff (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k ν : ℝ} (hk : 0<k) (hν : 0≤ν) (f : EvenPeriodic2 m α) :
    f∈(weightedAngularOperator hα hα₁.le i j k ν).range ↔ (ν=0→angularMeanCLM i j f=0) := by
  constructor
  · rintro ⟨u,rfl⟩ h0
    subst ν
    change angularMeanCLM i j (weightedAngularOperator hα hα₁.le i j k 0 u)=0
    rw [show weightedAngularOperator hα hα₁.le i j k 0 u=weightedAngularLaplacian hα hα₁.le i j k u by
      simp [weightedAngularOperator]]
    exact weightedAngularLaplacian_mean_zero hα hα₁.le i j k u
  · intro hf
    obtain ⟨u,hu,_⟩ := exists_weightedAngular_solution hα hα₁ i j hk hν f hf
    exact ⟨u,hu⟩

/-- At positive shift the true weighted angular operator is an isomorphism
of the exact even periodic Hölder Banach spaces. -/
def weightedAngularEquiv_pos (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k ν : ℝ} (hk : 0<k) (hν : 0<ν) :
    EvenPeriodic2 (m+2) α ≃L[ℝ] EvenPeriodic2 m α := by
  let L := weightedAngularOperator (m:=m) hα hα₁.le i j k ν
  have hi : L.ker=⊥ := by
    apply (LinearMap.ker_eq_bot' (f:=L.toLinearMap)).2
    intro u hu
    change weightedAngularOperator hα hα₁.le i j k ν u=0 at hu
    exact weightedAngularOperator_ker_pos hα hα₁.le i j hk hν u hu
  have hs : L.range=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro f
    exact ((weightedAngular_range_iff hα hα₁ i j hk hν.le f).2 (fun h=>absurd h hν.ne'))
  exact ContinuousLinearEquiv.ofBijective L hi hs

theorem weightedAngularEquiv_pos_apply (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k ν : ℝ} (hk : 0<k) (hν : 0<ν) (u : EvenPeriodic2 (m+2) α) :
    weightedAngularEquiv_pos hα hα₁ i j hk hν u=weightedAngularOperator hα hα₁.le i j k ν u := rfl

theorem weightedAngular_range_zero (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k : ℝ} (hk : 0<k) :
    (weightedAngularOperator (m:=m) hα hα₁.le i j k 0).range=(angularMeanCLM i j).ker := by
  ext f
  exact (weightedAngular_range_iff hα hα₁ i j hk le_rfl f).trans
    ⟨fun h=>h rfl,fun h _=>h⟩

/-- The literal mean-zero restriction of the unshifted operator. -/
def weightedAngularMeanZeroCLM (hα : 0<α) (hα₁ : α≤1) (i j : ℕ) (k : ℝ) :
    AngularMeanZero (m+2) α i j →L[ℝ] AngularMeanZero m α i j :=
  (weightedAngularOperator hα hα₁ i j k 0).restrict (fun u hu=>by
    change angularMeanCLM i j (weightedAngularOperator hα hα₁ i j k 0 u)=0
    rw [show weightedAngularOperator hα hα₁ i j k 0 u=weightedAngularLaplacian hα hα₁ i j k u by
      simp [weightedAngularOperator]]
    exact weightedAngularLaplacian_mean_zero hα hα₁ i j k u)

theorem weightedAngularMeanZeroCLM_apply (hα : 0<α) (hα₁ : α≤1) (i j : ℕ) (k : ℝ)
    (u : AngularMeanZero (m+2) α i j) :
    (weightedAngularMeanZeroCLM hα hα₁ i j k u : EvenPeriodic2 m α)=
      weightedAngularOperator hα hα₁ i j k 0 u.val := rfl

instance angularMeanZero_complete (m : ℕ) (α : ℝ≥0) (i j : ℕ) :
    CompleteSpace (AngularMeanZero m α i j) :=
  (angularMeanCLM (m:=m) (α:=α) i j).isClosed_ker.completeSpace_coe

theorem weightedAngularMeanZero_ker (hα : 0<α) (hα₁ : α≤1) (i j : ℕ)
    {k : ℝ} (hk : 0<k) :
    (weightedAngularMeanZeroCLM (m:=m) hα hα₁ i j k).ker=⊥ := by
  apply (LinearMap.ker_eq_bot' (f:=(weightedAngularMeanZeroCLM (m:=m) hα hα₁ i j k).toLinearMap)).2
  intro u hu
  have hu' : weightedAngularMeanZeroCLM hα hα₁ i j k u=0 := hu
  have h : weightedAngularOperator hα hα₁ i j k 0 u.val=0 := by
    have e := congrArg (fun x : AngularMeanZero m α i j => x.val) hu'
    exact e
  have h0 := normalized_kernel_zero hα hα₁ i j hk le_rfl u.val h (fun _=>u.property)
  exact Subtype.ext h0

theorem weightedAngularMeanZero_range (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k : ℝ} (hk : 0<k) :
    (weightedAngularMeanZeroCLM (m:=m) hα hα₁.le i j k).range=⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro f
  change ∃ u : AngularMeanZero (m+2) α i j, weightedAngularMeanZeroCLM hα hα₁.le i j k u=f
  obtain ⟨u,hu,hm⟩ := exists_weightedAngular_solution hα hα₁ i j hk le_rfl f.val (fun _=>f.property)
  exact ⟨⟨u,hm rfl⟩,Subtype.ext hu⟩

private def closedSubmoduleEquiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : Submodule ℝ E) (B : Submodule ℝ F) (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set F))
    (L : A →L[ℝ] B) (hi : L.ker=⊥) (hs : L.range=⊤) : A ≃L[ℝ] B := by
  letI : CompleteSpace A := hA.completeSpace_coe
  letI : CompleteSpace B := hB.completeSpace_coe
  exact ContinuousLinearEquiv.ofBijective L hi hs

set_option backward.isDefEq.respectTransparency true in
/-- At zero shift the actual normalized spaces are isomorphic. -/
@[no_expose] def weightedAngularEquiv_zero (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k : ℝ} (hk : 0<k) :
    AngularMeanZero (m+2) α i j ≃L[ℝ] AngularMeanZero m α i j := by
  let A : Submodule ℝ (EvenPeriodic2 (m+2) α) := (angularMeanCLM i j).ker
  let B : Submodule ℝ (EvenPeriodic2 m α) := (angularMeanCLM i j).ker
  let L : A →L[ℝ] B := weightedAngularMeanZeroCLM (m:=m) hα hα₁.le i j k
  have hA : IsClosed (A : Set (EvenPeriodic2 (m+2) α)) := (angularMeanCLM i j).isClosed_ker
  have hB : IsClosed (B : Set (EvenPeriodic2 m α)) := (angularMeanCLM i j).isClosed_ker
  have hi : L.ker=⊥ := weightedAngularMeanZero_ker (m:=m) hα hα₁.le i j hk
  have hs : L.range=⊤ := weightedAngularMeanZero_range (m:=m) hα hα₁ i j hk
  change A ≃L[ℝ] B
  clear_value L
  clear_value A B
  exact closedSubmoduleEquiv A B hA hB L hi hs

theorem weightedAngularEquiv_zero_apply (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k : ℝ} (hk : 0<k) (u : AngularMeanZero (m+2) α i j) :
    weightedAngularEquiv_zero hα hα₁ i j hk u=weightedAngularMeanZeroCLM hα hα₁.le i j k u := by
  rfl

/-- Precisely the one-dimensional constant subspace is the zero-shift kernel. -/
theorem weightedAngular_ker_zero_eq (hα : 0<α) (hα₁ : α≤1) (i j : ℕ)
    {k : ℝ} (hk : 0<k) :
    (weightedAngularOperator (m:=m) hα hα₁ i j k 0).ker =
      (ℝ ∙ angularOne (m+2) α hα₁) := by
  ext u
  constructor
  · intro hu
    obtain ⟨c,hc⟩ := weightedAngularOperator_ker_zero hα hα₁ i j hk u hu
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,?_⟩
    apply EvenPeriodic2.ext
    intro z
    rw [EvenPeriodic2.smul_apply,angularOne_apply,mul_one,hc]
  · intro hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    change weightedAngularOperator hα hα₁ i j k 0 (c • angularOne (m+2) α hα₁)=0
    rw [map_smul,angularOperator_one_zero,smul_zero]

private theorem fredholm_of_bijective_restrict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : Submodule ℝ E) (B : Submodule ℝ F) (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set F))
    [A.CoFG] [B.CoFG] (L : E →L[ℝ] F) (hf : MapsTo L A B)
    (hi : (L.restrict hf).ker=⊥) (hs : (L.restrict hf).range=⊤) : L.IsFredholm := by
  let : CompleteSpace A := hA.completeSpace_coe
  let : CompleteSpace B := hB.completeSpace_coe
  let e := ContinuousLinearEquiv.ofBijective (L.restrict hf) hi hs
  have he : (e : A →L[ℝ] B)=L.restrict hf := ContinuousLinearEquiv.coe_ofBijective _ _ _
  exact (ContinuousLinearMap.isFredholm_restrict_iff hA hB hf).1 (he ▸ e.isFredholm)

/-- **Weighted angular Schauder--Fredholm theorem.** No smoothness
or compactness of an opaque operator is assumed; the actual CLM on
the full ordinary big-Hölder spaces is Fredholm of index zero. -/
theorem weightedAngular_isFredholm_index_zero (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k ν : ℝ} (hk : 0<k) (hν : 0≤ν) :
    (weightedAngularOperator (m:=m) hα hα₁.le i j k ν).IsFredholm ∧
      (weightedAngularOperator (m:=m) hα hα₁.le i j k ν).index=0 := by
  by_cases hz : ν=0
  · subst ν
    let L := weightedAngularOperator (m:=m) hα hα₁.le i j k 0
    let : (angularMeanCLM (m:=m+2) (α:=α) i j).ker.CoFG := angularMean_coker_finite hα₁.le i j
    let : (angularMeanCLM (m:=m) (α:=α) i j).ker.CoFG := angularMean_coker_finite hα₁.le i j
    let A : Submodule ℝ (EvenPeriodic2 (m+2) α) := (angularMeanCLM i j).ker
    let B : Submodule ℝ (EvenPeriodic2 m α) := (angularMeanCLM i j).ker
    have hA : IsClosed (A : Set (EvenPeriodic2 (m+2) α)) := (angularMeanCLM i j).isClosed_ker
    have hB : IsClosed (B : Set (EvenPeriodic2 m α)) := (angularMeanCLM i j).isClosed_ker
    have hm : MapsTo L A B := by
      intro u _
      change L u ∈ (angularMeanCLM i j).ker
      rw [← weightedAngular_range_zero hα hα₁ i j hk]
      exact ⟨u,rfl⟩
    have hki : (L.restrict hm).ker=⊥ := weightedAngularMeanZero_ker (m:=m) hα hα₁.le i j hk
    have hsu : (L.restrict hm).range=⊤ := weightedAngularMeanZero_range (m:=m) hα hα₁ i j hk
    have hf : L.IsFredholm := fredholm_of_bijective_restrict A B hA hB L hm hki hsu
    refine ⟨hf,?_⟩
    change L.toLinearMap.index=0
    have hone : angularOne (m+2) α hα₁.le≠0 := by
      intro h
      have hh := congrArg (fun v:EvenPeriodic2 (m+2) α=>v (0,0)) h
      change angularOne (m+2) α hα₁.le (0,0)=(0:EvenPeriodic2 (m+2) α) (0,0) at hh
      rw [angularOne_apply,show (0:EvenPeriodic2 (m+2) α) (0,0)=0 from rfl] at hh
      exact one_ne_zero hh
    have hK : Module.finrank ℝ L.ker=1 := by
      change Module.finrank ℝ (weightedAngularOperator (m:=m) hα hα₁.le i j k 0).ker=1
      rw [weightedAngular_ker_zero_eq hα hα₁.le i j hk,finrank_span_singleton hone]
    have hQ : Module.finrank ℝ (EvenPeriodic2 m α ⧸ L.range)=1 := by
      change Module.finrank ℝ (EvenPeriodic2 m α ⧸
        (weightedAngularOperator hα hα₁.le i j k 0).range)=1
      rw [weightedAngular_range_zero hα hα₁ i j hk]
      exact angularMean_coker_finrank_one hα₁.le i j
    rw [LinearMap.index_eq_finrank_sub]
    change ((Module.finrank ℝ L.ker : ℤ)-Module.finrank ℝ (EvenPeriodic2 m α ⧸ L.range))=0
    rw [hK,hQ]
    norm_num
  · have hp := lt_of_le_of_ne hν (Ne.symm hz)
    let e := weightedAngularEquiv_pos (m:=m) hα hα₁ i j hk hp
    have he : (e : EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α)=
      weightedAngularOperator hα hα₁.le i j k ν := ContinuousLinearMap.ext (weightedAngularEquiv_pos_apply hα hα₁ i j hk hp)
    rw [← he]
    exact ⟨e.isFredholm,LinearMap.index_of_bijective e.bijective⟩

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end

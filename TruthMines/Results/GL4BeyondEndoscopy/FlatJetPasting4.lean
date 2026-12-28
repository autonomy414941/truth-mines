-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Finite smooth pasting with coincident zero jets on a singular wall -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Asymptotics
open scoped Classical Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem hasFDerivAt_finitePasting_zero4 {ι : Type*} [Finite ι]
    (B : ι→E→F) (σ : E→ι) (x : E)
    (hB : ∀ i,HasFDerivAt (B i) (0 : E→L[ℝ]F) x) (hz : ∀ i,B i x=0) :
    HasFDerivAt (fun y=>B (σ y) y) (0 : E→L[ℝ]F) x := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [hz,ContinuousLinearMap.zero_apply,sub_zero]
  apply isLittleO_iff.mpr
  intro ε hε
  have h (i : ι) : ∀ᶠ y in 𝓝 x,‖B i y‖≤ε*‖y-x‖ := by
    have hI := (hasFDerivAt_iff_isLittleO.mp (hB i))
    simp only [hz,ContinuousLinearMap.zero_apply,sub_zero] at hI
    exact (isLittleO_iff.mp hI) hε
  filter_upwards [Filter.eventually_all.mpr h] with y hy
  exact hy (σ y)

/-- A finite smooth family may be pasted wherever its choice is locally
constant, allowing arbitrary switching at a wall on which all jets
coincide with zero. No regularity or measure-zero property of the wall
is required. -/
theorem contDiff_finiteFlatPasting4 {ι : Type*} [Finite ι] (B : ι→E→F) (σ : E→ι) (W : Set E)
    (hB : ∀ i,ContDiff ℝ (⊤:ℕ∞) (B i))
    (hσ : ∀ x∉W,σ =ᶠ[𝓝 x] fun _=>σ x)
    (hW : ∀ x∈W,∀ i n,iteratedFDeriv ℝ n (B i) x=0) :
    ContDiff ℝ (⊤:ℕ∞) (fun x=>B (σ x) x) ∧
    ∀ n x,iteratedFDeriv ℝ n (fun y=>B (σ y) y) x=iteratedFDeriv ℝ n (B (σ x)) x := by
  let f := fun x=>B (σ x) x
  let D (n : ℕ) : E→E [×n]→L[ℝ] F := fun x=>iteratedFDeriv ℝ n (B (σ x)) x
  have hDiff (n : ℕ) (x : E) : HasFDerivAt (D n)
      (fderiv ℝ (iteratedFDeriv ℝ n (B (σ x))) x) x := by
    by_cases hx : x∈W
    · have hZ (i : ι) : fderiv ℝ (iteratedFDeriv ℝ n (B i)) x=0 := by
        rw [fderiv_iteratedFDeriv,Function.comp_apply,hW x hx i (n+1)]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1)=>E) F).toLinearEquiv.map_zero
      rw [hZ]
      exact hasFDerivAt_finitePasting_zero4 (fun i=>iteratedFDeriv ℝ n (B i)) σ x
        (fun i=>hZ i ▸ ((hB i).differentiable_iteratedFDeriv (by exact_mod_cast (show (n:ℕ∞)<⊤ from ENat.natCast_lt_top _)) x).hasFDerivAt)
        (fun i=>hW x hx i n)
    · have he : D n =ᶠ[𝓝 x] iteratedFDeriv ℝ n (B (σ x)) := by
        filter_upwards [hσ x hx] with y hy
        simp only [D,hy]
      exact (((hB (σ x)).differentiable_iteratedFDeriv (by exact_mod_cast (show (n:ℕ∞)<⊤ from ENat.natCast_lt_top _)) x).hasFDerivAt).congr_of_eventuallyEq he
  have hEq (n : ℕ) : iteratedFDeriv ℝ n f=D n := by
    induction n with
    | zero =>
      funext x
      ext a
      simp [f,D]
    | succ n ih =>
      funext x
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,ih,(hDiff n x).fderiv]
      unfold D
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
  refine ⟨?_,fun n x=>congrFun (hEq n) x⟩
  apply contDiff_of_differentiable_iteratedFDeriv
  intro n _
  rw [hEq n]
  exact fun x=>(hDiff n x).differentiableAt

/-- A smooth function has uniformly bounded finite-order derivatives on
a true compact subset of its open smoothness domain. -/
theorem exists_compactJetBound4 (f : E→F) (U K : Set E) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K⊆U) (hf : ContDiffOn ℝ (⊤:ℕ∞) f U) (n : ℕ) :
    ∃ C : ℝ,1≤C ∧ ∀ (i : ℕ),i≤n→∀ x∈K,‖iteratedFDeriv ℝ i f x‖≤C := by
  have h (i : Fin (n+1)) : ∃ C : ℝ,0≤C ∧ ∀ x∈K,‖iteratedFDeriv ℝ i.val f x‖≤C := by
    have hC := hf.continuousOn_iteratedFDerivWithin (m:=i.val) (by exact_mod_cast (le_top : (i.val:ℕ∞)≤⊤)) hU.uniqueDiffOn
    have hEq : EqOn (iteratedFDerivWithin ℝ i.val f U) (iteratedFDeriv ℝ i.val f) U :=
      fun x hx=>iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast (le_top : (i.val:ℕ∞)≤⊤))) hx
    obtain ⟨C,hC'⟩ := hK.bddAbove_image ((hC.congr hEq.symm).mono hKU).norm
    exact ⟨max 0 C,le_max_left _ _,fun x hx=>(hC' ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  let B (i : Fin (n+1)) := (h i).choose
  have hB (i : Fin (n+1)) := (h i).choose_spec
  refine ⟨1+∑ i,B i,le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>(hB i).1),fun i hi x hx=>?_⟩
  let j : Fin (n+1) := ⟨i,by omega⟩
  apply ((hB j).2 x hx).trans
  exact (Finset.single_le_sum (f:=B) (fun k _=>(hB k).1) (Finset.mem_univ j)).trans (by linarith)

end TruthMines.Results.GL4BeyondEndoscopy

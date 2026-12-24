/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Residue
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Nonvanishing of the simple pole with the standard vector test -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.Global
theorem compactLocallyConstant_basicVec (n : ℕ) {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) :
    CompactLocallyConstant (Place.fin w) (basicVec (Fin n) w) := by
  have heq : basicVec (Fin n) w = fun x : FiniteVector (Fin n) w =>
      ∏ i : Fin n, (Place.fin w).basic (x i) := funext (basicVec_eq w)
  rw [heq]
  refine CompactLocallyConstant.product (Place.fin w) fun _ => ?_
  have hopen : IsOpen ((Place.fin w).subring : Set (Place.fin w).Completion) :=
    Place.isOpen_subring _
  have hcomp : IsCompact ((Place.fin w).subring : Set (Place.fin w).Completion) :=
    Place.isCompact_subring _ (Place.not_isInf_fin w)
  have hclosed : IsClosed ((Place.fin w).subring : Set (Place.fin w).Completion) :=
    hcomp.isClosed
  have hbas : (Place.fin w).basic =
      ((Place.fin w).subring : Set (Place.fin w).Completion).indicator (fun _ => (1 : ℂ)) := by
    funext x
    unfold Place.basic
    have hset : {a : (Place.fin w).Completion | ‖a‖ ≤ 1} = ((Place.fin w).subring : Set _) := by
      ext a
      exact (Place.mem_subring_fin w a).symm
    rw [hset]
  refine ⟨?_, ?_⟩
  · rw [hbas, IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ (Place.fin w).subring
    · filter_upwards [hopen.mem_nhds hx] with y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  · rw [hbas]
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
    by_contra hnot
    exact hx (Set.indicator_of_notMem hnot _)

/-- Canonical Schwartz–Bruhat witness `standardVectorTest n K : RestrictedTest (Fin n) K`
constructed as the global Fourier transform of a compactly supported smooth bump at `∞`
tensored with the standard integral lattice indicators at all finite places, guaranteeing
`vecFourier (Fin n) K (standardVectorTest n K).eval 0 = 1`. -/
def standardPreVectorTest (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    RestrictedTest (Fin n) K :=
  let b : ContDiffBump (0 : ArchVector (Fin n) K) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let hcs : HasCompactSupport (fun x : ArchVector (Fin n) K => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ArchVector (Fin n) K => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  { arch := hcs.toSchwartzMap hcd
    fin := fun w => basicVec (Fin n) w
    finite_test := fun w => compactLocallyConstant_basicVec n w
    standard := .of_forall fun _ => rfl }

def standardVectorTest (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    RestrictedTest (Fin n) K :=
  (standardPreVectorTest n K).hat

theorem standardVectorTest_mem_schwartzBruhat (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    (standardVectorTest n K).eval ∈ SchwartzBruhat (Fin n) K :=
  Submodule.subset_span ⟨standardVectorTest n K, rfl⟩

@[simp] theorem vecFourier_standardVectorTest_zero (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    vecFourier (Fin n) K (standardVectorTest n K).eval 0 = 1 := by
  let T₀ := standardPreVectorTest n K
  let b : ContDiffBump (0 : ArchVector (Fin n) K) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  unfold standardVectorTest
  change vecFourier (Fin n) K T₀.hat.eval 0 = 1
  rw [← T₀.hat.hat_eval, T₀.hat_hat_eval, neg_zero]
  simp only [RestrictedTest.eval, restrictedTensor, toLocal_apply, Pi.zero_apply]
  have hb0 : (T₀.arch (fun _ _ => 0) : ℂ) = 1 := by
    change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
  have hfin0 : ∀ w : FinPlace K, T₀.fin w (fun _ => 0) = 1 := by
    intro w
    change basicVec (Fin n) w (fun _ => 0) = 1
    have hmem : (fun _ : Fin n => (0 : (Place.fin w).Completion)) ∈
        integerVec (Fin n) K (Place.fin w) :=
      (integerVec (Fin n) K (Place.fin w)).zero_mem
    exact Set.indicator_of_mem hmem _
  simp [hfin0]
  exact hb0


/-- The all-rank Eisenstein continuation really has a simple pole: an explicit
Schwartz–Bruhat witness has the same nonzero residue at every adelic matrix. -/
theorem mirabolicEisenstein_standardTest_pole {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) (g : AdelicGL n K) :
    meromorphicOrderAt (mirabolicEisenstein (standardVectorTest n K).eval 1 g) 1 = (-1 : ℤ) :=
  (mirabolicEisenstein_meromorphicOrderAt_one hn (standardVectorTest_mem_schwartzBruhat n K)
    (by rw [vecFourier_standardVectorTest_zero]; exact one_ne_zero) g).2

/-- The rank-`n` residue in *the existing scalar Tate normalization*: subtract the scalar
Tate continuation of the standard rank-one theta test with coefficient `Φ̂(0)/n`; the
residue is zero. No independently scaled Haar measure or unspecified proportionality remains. -/
theorem mirabolicEisenstein_residue_eq_scalarTate {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    Tendsto (fun s : ℂ => (s - 1) * (mirabolicEisenstein Φ 1 g s -
        (vecFourier (Fin n) K Φ 0 / n) *
          Thesis.Tate.completed (mirabolicTheta (standardVectorTest 1 K).eval 1) 1 s))
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  have ht := standardVectorTest_mem_schwartzBruhat 1 K
  rw [← mirabolicEisenstein_rankOne_eq_tate ht]
  have hs := mirabolicEisenstein_residue_tendsto_at_one (by decide : 1 ≤ 1) ht 1
  simp only [vecFourier_standardVectorTest_zero, Nat.cast_one, div_one, mul_one] at hs
  have h := (mirabolicEisenstein_residue_tendsto_at_one hn hΦ g).sub
    (hs.const_mul (vecFourier (Fin n) K Φ 0 / n))
  push_cast at h
  convert h using 1
  · ext s
    ring
  · congr 1
    ring

end TruthMines.Core.NumberTheory.Automorphic.Global

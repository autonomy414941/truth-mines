/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TimeBoundaryUniqueness
public import TruthMines.Results.YangMills4DMassGap.Statement

/-! # Disjoint Minkowski test witnesses from actual analytic time slices.
The temporal displacement is the cumulative sum of successive time
gaps. Compact support ensures separated translates on a positive
orthant. The result supplies disjoint witnesses, not merely a nonzero
joint distribution. The existence of the analytic slices and
identification of a nonzero connected Minkowski distribution are
separate spectral and continuation inputs. -/

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped SchwartzMap Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Results.YangMills4DMassGap

noncomputable section

def successiveTimeOffset {n : ℕ} (s : Fin n→ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, if i.val<j.val then s i else 0

private theorem successiveTimeOffset_separation {n : ℕ} {s : Fin n→ℝ}
    {M : ℝ} (hM : 0≤M) (hs : ∀ i,M<s i)
    (i j : Fin (n+1)) (hij : i<j) :
    M<successiveTimeOffset s j-successiveTimeOffset s i := by
  let k : Fin n := ⟨i.val,by omega⟩
  have hk : k.val=i.val := rfl
  have hsum : successiveTimeOffset s i+s k ≤ successiveTimeOffset s j := by
    unfold successiveTimeOffset
    have hk_sum : (∑ l : Fin n, if l=k then s l else 0)=s k := by simp
    rw [← hk_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    by_cases he : l=k
    · subst l
      simp [hk,hij]
    · simp only [he,ite_false,add_zero]
      by_cases hli : l.val < i.val
      · have hlj : l.val < j.val := hli.trans hij
        simp [hli,hlj]
      · by_cases hlj : l.val < j.val
        · simpa [hli,hlj] using hM.trans (hs l).le
        · simp [hli,hlj]
  linarith [hs k]

def shiftedSingleTest (f : Test 1) (t : ℝ) : Test 1 :=
  f.compSubConstCLM ℂ (fun _=>timeVector t)

@[simp] theorem shiftedSingleTest_zero (f : Test 1) : shiftedSingleTest f 0=f := by
  have h0 : (fun _ : Fin 1=>timeVector 0) = 0 := by
    ext i j
    simp [timeVector,EuclideanSpace.single]
  simp [shiftedSingleTest,h0]

private theorem shiftedSingleTest_support_band (f : Test 1) (t B : ℝ)
    (hb : ∀ x∈tsupport (f : _→ℂ), |x 0 0|≤B) :
    tsupport (shiftedSingleTest f t : _→ℂ) ⊆ {x | |x 0 0-t|≤B} := by
  apply closure_minimal
  · intro x hx
    have h := hb (x-(fun _=>timeVector t)) (subset_tsupport _ (by
      simpa [shiftedSingleTest,SchwartzMap.compSubConstCLM_apply] using hx))
    simpa using h
  · exact isClosed_le (((PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) (0:Fin 4)).comp
      (continuous_apply (0:Fin 1))).sub continuous_const).abs continuous_const

private theorem finite_compact_time_bound {n : ℕ} (f : Fin (n+1)→Test 1)
    (hf : ∀ i,HasCompactSupport (f i : _→ℂ)) :
    ∃ B≥0,∀ i,∀ x∈tsupport (f i : _→ℂ), |x 0 0|≤B := by
  have h (i : Fin (n+1)) : ∃ B : ℝ,∀ x∈tsupport (f i : _→ℂ), |x 0 0|≤B := by
    have hc : Continuous (fun x : Fin 1→Euclidean4=>|x 0 0|) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) (0:Fin 4)).comp
        (continuous_apply (0:Fin 1))).abs
    obtain ⟨B,hB⟩ := (hf i).bddAbove_image hc.continuousOn
    exact ⟨B,fun x hx=>hB (mem_image_of_mem _ hx)⟩
  choose B hB using h
  refine ⟨∑ i,max 0 (B i),by positivity,fun i x hx=>?_⟩
  exact (hB i x hx).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun j _=>le_max_left _ _) (Finset.mem_univ i)))

def displacedTestTuple {n : ℕ} (f : Fin (n+1)→Test 1) (s : Fin n→ℝ) :
    Fin (n+1)→Test 1 := fun j=>shiftedSingleTest (f j) (successiveTimeOffset s j)

theorem displacedTestTuple_disjoint {n : ℕ}
    (f : Fin (n+1)→Test 1) {B : ℝ} (hB : 0≤B)
    (hb : ∀ i,∀ x∈tsupport (f i : _→ℂ), |x 0 0|≤B)
    (s : Fin n→ℝ) (hs : ∀ i,2*B+1<s i) :
    ∀ i j, i≠j→Disjoint (tsupport (displacedTestTuple f s i : _→ℂ))
      (tsupport (displacedTestTuple f s j : _→ℂ)) := by
  have h (i j : Fin (n+1)) (hij:i<j) :
      Disjoint (tsupport (displacedTestTuple f s i : _→ℂ))
        (tsupport (displacedTestTuple f s j : _→ℂ)) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have hi' := shiftedSingleTest_support_band (f i) (successiveTimeOffset s i) B (hb i) hi
    have hj' := shiftedSingleTest_support_band (f j) (successiveTimeOffset s j) B (hb j) hj
    have hh := successiveTimeOffset_separation (by linarith : 0≤2*B+1) hs i j hij
    change |x 0 0-successiveTimeOffset s i|≤B at hi'
    change |x 0 0-successiveTimeOffset s j|≤B at hj'
    linarith [(abs_le.mp hi').2,(abs_le.mp hj').1]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hh|hh
  · exact h i j hh
  · exact (h j i hh).symm

/-- The disjoint-support step applied to a genuine compact tuple and its
smeared cumulant. The separate holomorphic boundary functions are explicit. -/
theorem disjoint_test_nonzero_of_time_slices {n : ℕ}
    (C : (Fin (n+1)→Test 1)→ℂ)
    (f : Fin (n+1)→Test 1) (hf : ∀ i,HasCompactSupport (f i : _→ℂ))
    (hC : C f≠0)
    (hslice : ∀ s i,∃ g : ℂ→ℂ,ContinuousOn g closedUpperHalf ∧
      DifferentiableOn ℂ g upperHalf ∧
      ∀ t:ℝ,g t=C (displacedTestTuple f (Function.update s i t))) :
    ∃ g : Fin (n+1)→Test 1, (∀ i j,i≠j→Disjoint (tsupport (g i : _→ℂ))
      (tsupport (g j : _→ℂ))) ∧ C g≠0 := by
  by_contra! hn
  obtain ⟨B,hB,hb⟩ := finite_compact_time_bound f hf
  have hz := time_product_boundary_unique (fun s=>C (displacedTestTuple f s)) (2*B+1)
    hslice (fun s hs=>hn _ (displacedTestTuple_disjoint f hB hb s hs))
  apply hC
  convert hz (0:Fin n→ℝ) using 1
  congr 1
  funext i
  simp [displacedTestTuple,successiveTimeOffset]

/-- Both alternatives have the literal frozen disjoint-support predicate. -/
theorem notWickGaussianOffDiagonal_of_analytic_time_slices (F : Family Unit)
    (h : (∃ f : Fin 3→Test 1, (∀ i,HasCompactSupport (f i : _→ℂ)) ∧
       ursell3 F (f 0) (f 1) (f 2)≠0 ∧
       (∀ (s : Fin 2→ℝ) i,∃ g : ℂ→ℂ,ContinuousOn g closedUpperHalf ∧
         DifferentiableOn ℂ g upperHalf ∧ ∀ t:ℝ,
           g t=let v:=displacedTestTuple f (Function.update s i t)
             ursell3 F (v 0) (v 1) (v 2))) ∨
      (∃ f : Fin 4→Test 1, (∀ i,HasCompactSupport (f i : _→ℂ)) ∧
       ursell4 F (f 0) (f 1) (f 2) (f 3)≠0 ∧
       (∀ (s : Fin 3→ℝ) i,∃ g : ℂ→ℂ,ContinuousOn g closedUpperHalf ∧
         DifferentiableOn ℂ g upperHalf ∧ ∀ t:ℝ,
           g t=let v:=displacedTestTuple f (Function.update s i t)
             ursell4 F (v 0) (v 1) (v 2) (v 3)))) :
    NotWickGaussianOffDiagonal F := by
  rcases h with ⟨f,hf,hC,hs⟩|⟨f,hf,hC,hs⟩
  · exact Or.inl (disjoint_test_nonzero_of_time_slices
      (fun v=>ursell3 F (v 0) (v 1) (v 2)) f hf hC hs)
  · exact Or.inr (disjoint_test_nonzero_of_time_slices
      (fun v=>ursell4 F (v 0) (v 1) (v 2) (v 3)) f hf hC hs)

end
end TruthMines.Results.YangMills4DMassGap
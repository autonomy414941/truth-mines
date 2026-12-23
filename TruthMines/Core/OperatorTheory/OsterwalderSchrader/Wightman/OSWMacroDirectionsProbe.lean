module


public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWLightConePreCovarianceProbe
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Submodule WightmanLightConeProbe
open scoped BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWMacroDirections

abbrev Tuples (n : ℕ) := Fin n→Euclidean4

def timelikeFuture : Set Euclidean4 := {p | 0<p 0 ∧ 0 < intervalSquare p}

private theorem exists_timelike_difference (x : Euclidean4) :
    ∃ p q : Euclidean4, p∈timelikeFuture ∧ q∈timelikeFuture ∧ p-q=x := by
  let u := Real.sqrt (∑ i : Fin 3,x i.succ^2)
  let c := |x 0|+u+1
  let q := point c 0
  let p := x+q
  have hu : 0≤u := Real.sqrt_nonneg _
  have hu2 : u^2=∑ i : Fin 3,x i.succ^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hc : 0<c := by dsimp [c]; positivity
  have hpc : u < (x 0)+c := by dsimp [c]; linarith [neg_abs_le (x 0)]
  have hq : q∈timelikeFuture := by
    refine ⟨hc,?_⟩
    change 0 < c^2 - (∑ _ : Fin 3,(0:ℝ)^2)
    simp [pow_pos hc]
  have hp : p∈timelikeFuture := by
    constructor
    · exact hu.trans_lt hpc
    · unfold intervalSquare
      have he (i : Fin 3) : p i.succ=x i.succ := by
        change x i.succ+q i.succ=x i.succ
        simp [q,point]
      simp only [he]
      change 0<(x 0+c)^2-∑ i : Fin 3,x i.succ^2
      rw [←hu2]
      exact sub_pos.mpr ((sq_lt_sq₀ hu (hu.trans hpc.le)).2 hpc)
  exact ⟨p,q,hp,hq,add_sub_cancel_right _ _⟩

/-- A macro block consists of all remaining slots after a given cut.
The adjacent pair will occupy just one macro slot, so no such cut
separates its members. -/
def suffixVector {n : ℕ} (i : Fin n) (x : Euclidean4) : Tuples n :=
  fun j=>if i≤j then x else 0

def futureSuffixDirections (n : ℕ) : Set (Tuples n) :=
  {Y | ∃ (i : Fin n) (x : Euclidean4), x∈timelikeFuture ∧ Y=suffixVector i x}

private theorem arbitrary_suffix_mem_span {n : ℕ} (i : Fin n) (x : Euclidean4) :
    suffixVector i x∈span ℝ (futureSuffixDirections n) := by
  obtain ⟨p,q,hp,hq,e⟩ := exists_timelike_difference x
  have hP : suffixVector i p∈span ℝ (futureSuffixDirections n) :=
    subset_span ⟨i,p,hp,rfl⟩
  have hQ : suffixVector i q∈span ℝ (futureSuffixDirections n) :=
    subset_span ⟨i,q,hq,rfl⟩
  have he : suffixVector i x=suffixVector i p-suffixVector i q := by
    funext j
    by_cases hj : i≤j <;> simp [suffixVector,hj,e]
  rw [he]
  exact sub_mem hP hQ

private theorem single_mem_span_future_suffix {n : ℕ} (i : Fin n) (x : Euclidean4) :
    Pi.single i x∈span ℝ (futureSuffixDirections n) := by
  by_cases hi : i.val+1<n
  · let k : Fin n := ⟨i.val+1,hi⟩
    have e : Pi.single i x=suffixVector i x-suffixVector k x := by
      funext j
      rcases lt_trichotomy j i with hj|hj|hj
      · have hki : ¬ k ≤ j := by change ¬ ((i.val + 1) ≤ j.val); omega
        simp [Pi.single_apply,hj.ne, suffixVector,not_le_of_gt hj,hki]
      · subst j
        have hki : ¬ k ≤ i := by change ¬ ((i.val + 1) ≤ i.val); omega
        simp [suffixVector,hki]
      · have hki : k≤j := by change (i.val + 1) ≤ j.val; omega
        simp [Pi.single_apply,hj.ne', suffixVector,hj.le,hki]
    rw [e]
    exact sub_mem (arbitrary_suffix_mem_span i x) (arbitrary_suffix_mem_span k x)
  · have e : Pi.single i x=suffixVector i x := by
      funext j
      rcases lt_trichotomy j i with hj|hj|hj
      · simp [Pi.single_apply,hj.ne,suffixVector,not_le_of_gt hj]
      · subst j; simp [suffixVector]
      · have hV := j.isLt
        have hj' : i.val<j.val := hj
        omega
    rw [e]
    exact arbitrary_suffix_mem_span i x

/-- Future timelike suffix moves suffice for propagation in every
macro spacetime coordinate, including when spectator supports
overlap or their center points coincide. -/
theorem future_suffix_directions_span (n : ℕ) : span ℝ (futureSuffixDirections n)=⊤ := by
  apply eq_top_iff.mpr
  intro X _
  have e : X=∑ i : Fin n,Pi.single i (X i) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq']
  rw [e]
  exact (span ℝ (futureSuffixDirections n)).sum_mem (fun i _=>single_mem_span_future_suffix i (X i))

end OSWMacroDirections

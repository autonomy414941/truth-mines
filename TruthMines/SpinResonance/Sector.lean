module

public import TruthMines.SpinResonance.Bits

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {H : F →ₗ[ℝ] F}

/-- Simultaneous zero labels on s. We keep the unconstrained labels
available for a second, disjoint test. -/
structure Sector (b : J → Bit H) (s : Finset J) (Q : Bit H) : Prop where
  commute : ∀ i u, (b i).P (Q.P u) = Q.P ((b i).P u)
  kill : ∀ i ∈ s, ∀ u, Q.P ((b i).P u) = 0
  cost : ∀ u, ‖u‖^2 - ‖Q.P u‖^2 ≤ ∑ i ∈ s, ‖(b i).P u‖^2

variable {b : J → Bit H}

theorem Compatible.sector (hb : Compatible b) (s : Finset J) : ∃ Q, Sector b s Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Bit.trivial H, fun _ _ => rfl, by simp, by simp [Bit.trivial]⟩
  | @insert i s hi ih =>
    obtain ⟨Q,hQ⟩ := ih
    let R := (b i).complement
    have hc (v : F) : R.P (Q.P v) = Q.P (R.P v) := by
      simp [R, Bit.complement, hQ.commute]
    refine ⟨R.meet Q hc, ?_, ?_, ?_⟩
    · intro j u
      change (b j).P (Q.P u - (b i).P (Q.P u)) =
        Q.P ((b j).P u) - (b i).P (Q.P ((b j).P u))
      rw [map_sub, hb j i, hQ.commute]
    · intro j hj u
      change Q.P ((b j).P u) - (b i).P (Q.P ((b j).P u)) = 0
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← hQ.commute, Bit.twice, sub_self]
      · rw [hQ.kill j hj, map_zero, sub_zero]
    · intro u
      change ‖u‖^2 - ‖Q.P u - (b i).P (Q.P u)‖^2 ≤ _
      rw [Bit.distance, hQ.commute, Finset.sum_insert hi]
      linarith [hQ.cost u, pow_le_pow_left₀ (norm_nonneg _) (Q.contract ((b i).P u)) 2]

def excited (b : J → Bit H) : Set F := {u | ∃ i v, (b i).P v = u}

/-- Approximation by finitely many label ranges. This works even for
infinitely many conserved projections and need not give an eigenbasis. -/
theorem Detected.approx [CompleteSpace F] {x : F} (hx : Detected b x) :
    ∃ s : Finset J, ∀ Q : F →ₗ[ℝ] F, (∀ v, ‖Q v‖ ≤ ‖v‖) →
      (∀ i ∈ s, ∀ u, Q ((b i).P u) = 0) → ‖Q x‖ < 1/4 := by
  classical
  let V := Submodule.span ℝ (excited b)
  have hc : x ∈ V.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro u hu
    apply hx
    intro i
    have h := (Submodule.mem_orthogonal V u).mp hu ((b i).P u)
      (Submodule.subset_span (show (b i).P u ∈ excited b from ⟨i,u,rfl⟩))
    rw [Bit.self, Bit.diag] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have hm : x ∈ closure (V : Set F) := hc
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hm (1/4) (by norm_num)
  have hfin : ∃ s : Finset J, ∀ Q : F →ₗ[ℝ] F,
      (∀ i ∈ s, ∀ u, Q ((b i).P u) = 0) → Q y = 0 := by
    clear hxy
    change y ∈ Submodule.span ℝ (excited b) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,v,rfl⟩ := hy
      exact ⟨{i}, fun _ h => h i (by simp) v⟩
    | zero => exact ⟨∅, fun _ _ => map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨s,hs⟩ := hu
      obtain ⟨t,ht⟩ := hv
      refine ⟨s∪t, fun Q h => ?_⟩
      rw [map_add, hs Q (fun i hi => h i (Finset.mem_union_left _ hi)),
        ht Q (fun i hi => h i (Finset.mem_union_right _ hi)), zero_add]
    | smul a u _ hu =>
      obtain ⟨s,hs⟩ := hu
      exact ⟨s, fun Q h => by rw [map_smul, hs Q h, smul_zero]⟩
  obtain ⟨s,hs⟩ := hfin
  refine ⟨s, fun Q hc' h => ?_⟩
  rw [dist_eq_norm] at hxy
  have he := (hc' (x-y)).trans_lt hxy
  rwa [map_sub, hs Q h, sub_zero] at he

end TruthMines.SpinResonance

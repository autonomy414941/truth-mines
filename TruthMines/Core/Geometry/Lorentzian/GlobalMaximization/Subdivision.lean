module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.ColoredChains
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Exact subdivision subordinate to the finite normal cover

A compact parameter interval has a Lebesgue number for the pulled back
inner open cover. Cut into finitely many genuine restrictions. This is
not a numerical approximation: interval-integral additivity preserves
the exact proper time, and every block has both actual endpoints in its
closed vertex domain.
-/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ColoredChain
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
variable (C : ι → NormalCell D T) {K : Set M}
variable (cover : ∀ x ∈ K, ∃ i : ι, x ∈ (C i).inner)
include cover

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Cut one genuine causal piece into blocks with endpoints in single
closed vertex domains, preserving its proper time exactly. -/
theorem of_piece {p q : M} (c : SmoothCurvePiece I₀ p q) (hc : c.IsFutureCausal T)
    (inside : MapsTo c.curve (Icc c.start c.finish) K) :
    ∃ P : ColoredChain C K p q, P.length = c.properTime G := by
  let U (i : ι) := interior (c.curve ⁻¹' (C i).inner)
  have hcov : Icc c.start c.finish ⊆ ⋃ i, U i := by
    intro t ht
    obtain ⟨i,hi⟩ := cover _ (inside ht)
    have H := (c.smooth t ht).continuousAt.preimage_mem_nhds ((C i).isOpen_inner.mem_nhds hi)
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr H⟩
  obtain ⟨δ,δpos,leb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun i : ι => (show IsOpen (U i) from isOpen_interior)) hcov
  obtain ⟨n,hn⟩ := exists_nat_gt ((c.finish-c.start)/δ)
  have np : 0 < (n:ℝ) := (div_pos (sub_pos.mpr c.ordered) δpos).trans hn
  let d := (c.finish-c.start)/(n:ℝ)
  have dp : 0 < d := div_pos (sub_pos.mpr c.ordered) np
  have ds : d < δ := by
    exact (div_lt_iff₀ np).2 (by simpa only [mul_comm] using (div_lt_iff₀ δpos).1 hn)
  let τ (k : ℕ) := c.start+(k:ℝ)*d
  have tzero : τ 0 = c.start := by simp [τ]
  have tn : τ n = c.finish := by
    dsimp [τ,d]
    rw [mul_div_cancel₀ _ np.ne']
    ring
  have mono : StrictMono τ := by
    intro k l h
    have h' : (k:ℝ) < (l:ℝ) := by exact_mod_cast h
    change c.start+(k:ℝ)*d < c.start+(l:ℝ)*d
    linarith [mul_lt_mul_of_pos_right h' dp]
  have tm (k : ℕ) (hk : k ≤ n) : τ k ∈ Icc c.start c.finish := by
    constructor
    · rw [←tzero]
      exact mono.monotone (Nat.zero_le k)
    · rw [←tn]
      exact mono.monotone hk
  have step (k : ℕ) : dist (τ (k+1)) (τ k) < δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (mono (Nat.lt_succ_self k)))]
    have eq : τ (k+1)-τ k = d := by simp only [τ,Nat.cast_add,Nat.cast_one]; ring
    rwa [eq]
  have cum : ∀ k ≤ n,
      ∃ P : ColoredChain C K (c.curve (τ 0)) (c.curve (τ k)),
        P.length = ∫ t in (τ 0)..(τ k), c.properTimeSpeed G t := by
    intro k
    induction k with
    | zero =>
      intro hn
      exact ⟨.nil _ (inside (tm 0 hn)),by simp [length]⟩
    | succ k ih =>
      intro hk
      have h := Nat.le_of_succ_le hk
      obtain ⟨P,pl⟩ := ih h
      have kt := tm k h
      have kt' := tm (k+1) hk
      obtain ⟨i,hi⟩ := leb (τ k) kt
      have A : c.curve (τ k) ∈ (C i).inner :=
        interior_subset (s := c.curve ⁻¹' (C i).inner) (hi (Metric.mem_ball_self δpos))
      have B : c.curve (τ (k+1)) ∈ (C i).inner :=
        interior_subset (s := c.curve ⁻¹' (C i).inner) (hi (step k))
      have ord := mono (Nat.lt_succ_self k)
      let piece := c.restrict kt.1 kt'.2 ord
      let block : T.CausalChainWithin univ (c.curve (τ k)) (c.curve (τ (k+1))) :=
        .snoc (.nil _ (mem_univ _)) piece (hc.restrict kt.1 kt'.2 ord) (fun _ _ => mem_univ _)
      refine ⟨.snoc P i block ⟨inside kt,subset_closure A⟩ ⟨inside kt',subset_closure B⟩,?_⟩
      have bl : block.length = ∫ t in (τ k)..(τ (k+1)), c.properTimeSpeed G t := by
        simp only [block,TimeOrientation.CausalChainWithin.length,zero_add,piece]
        exact c.properTime_restrict_eq kt.1 kt'.2 ord
      simp only [length,pl,bl]
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (c.properTimeSpeed_continuousOn.mono (Icc_subset_Icc (tm 0 (Nat.zero_le n)).1 kt.2)).intervalIntegrable_of_Icc
          (mono.monotone (Nat.zero_le k))
      · exact (c.properTimeSpeed_continuousOn.mono (Icc_subset_Icc kt.1 kt'.2)).intervalIntegrable_of_Icc ord.le
  have H := cum n le_rfl
  rw [tzero,tn,c.start_eq,c.finish_eq] at H
  exact H

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Every native causal chain within the compact set is exactly represented
by a colored block chain. -/
theorem of_ambient_chain {p q : M} (P : T.CausalChainWithin univ p q)
    (inside : P.image ⊆ K) :
    ∃ Q : ColoredChain C K p q, Q.length = P.length := by
  induction P with
  | nil hp =>
    exact ⟨.nil p (inside (by simp [TimeOrientation.CausalChainWithin.image])),
      by simp only [length,TimeOrientation.CausalChainWithin.length]⟩
  | snoc prev c hc hi ih =>
    simp only [TimeOrientation.CausalChainWithin.image] at inside
    obtain ⟨Q,eq⟩ := ih (fun _ h => inside (Or.inl h))
    obtain ⟨B,eb⟩ := of_piece C cover c hc (fun t ht => inside (Or.inr ⟨t,ht,rfl⟩))
    exact ⟨Q.append B,by simp only [length_append,eq,eb,TimeOrientation.CausalChainWithin.length]⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ColoredChain

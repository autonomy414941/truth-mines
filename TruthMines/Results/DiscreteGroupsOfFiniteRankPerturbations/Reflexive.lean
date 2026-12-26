module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.ContainsC0

/-!
# Reflexive spaces do not contain `c₀`
-/

@[expose] public section

open Set

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A reflexive space contains no subspace isomorphic to `c₀`. -/
theorem not_containsC0_of_reflexive
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) : ¬ ContainsC0 𝕜 X := by
  intro h
  obtain ⟨w, f, K, hfw, hfK, hsum⟩ := h.exists_biorthogonal
  have hK : 0 ≤ K := (norm_nonneg _).trans (hfK 0)
  have hw : ∀ A : Finset ℕ, ‖∑ n ∈ A, w n‖ ≤ K := fun A => by
    simpa using hsum A (fun _ => 1) 1 zero_le_one fun _ _ => norm_one.le
  have hs : ∀ φ : StrongDual 𝕜 X, Summable fun n => ‖φ (w n)‖ := fun φ =>
    summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_apply_le hw φ)
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 X) := LinearMap.mkContinuous
    { toFun := fun φ => ∑' n, φ (w n)
      map_add' := fun φ ψ => (hs φ).of_norm.tsum_add (hs ψ).of_norm
      map_smul' := fun c φ => (hs φ).of_norm.tsum_const_smul c } (4 * K) fun φ => by
    change ‖∑' n, φ (w n)‖ ≤ 4 * K * ‖φ‖
    refine (norm_tsum_le_tsum_norm (hs φ)).trans ?_
    refine ((hs φ).tsum_le_of_sum_le (sum_norm_apply_le hw φ)).trans (le_of_eq ?_)
    ring
  obtain ⟨x, hx⟩ := hX Φ
  have hx' : ∀ φ : StrongDual 𝕜 X, φ x = ∑' n, φ (w n) := fun φ =>
    congrArg (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 X) => Ψ φ) hx
  have h1 : ∀ m, f m x = 1 := by
    intro m
    rw [hx', tsum_eq_single m fun n hn => by rw [hfw, ite_eq_right (Ne.symm hn)], hfw,
      ite_eq_left rfl]
  let S : Submodule 𝕜 X := (Submodule.span 𝕜 (range w)).topologicalClosure
  have hScl : IsClosed (S : Set X) := Submodule.isClosed_topologicalClosure _
  have h2 : x ∈ S := by
    by_contra hxS
    have h3 : ‖(S.mkQ x : X ⧸ S)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact fun h => hxS ((Submodule.Quotient.mk_eq_zero S).mp h)
    obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 (S.mkQ x) h3
    let φ : StrongDual 𝕜 X := g.comp S.mkQL
    have h4 : ∀ n, φ (w n) = 0 := fun n => by
      have h5 : S.mkQ (w n) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
      change g (S.mkQ (w n)) = 0
      rw [h5, map_zero]
    have h5 : φ x = 0 := by
      rw [hx', tsum_congr h4, tsum_zero]
    have h6 : (‖(S.mkQ x : X ⧸ S)‖ : 𝕜) = 0 := hg.symm.trans h5
    exact h3 (RCLike.ofReal_eq_zero.mp h6)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp h2 (1 / (K + 1)) (by positivity)
  have h3 : ∀ z ∈ Submodule.span 𝕜 (range w), ∃ N, ∀ m, N ≤ m → f m z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, rfl⟩ := hz
      exact ⟨n + 1, fun m hm => by rw [hfw, ite_eq_right (by omega)]⟩
    | zero => exact ⟨0, fun m _ => map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨M, hM⟩ := hb
      refine ⟨max N M, fun m hm => ?_⟩
      rw [map_add, hN m (le_of_max_le_left hm), hM m (le_of_max_le_right hm), add_zero]
    | smul c a _ ha =>
      obtain ⟨N, hN⟩ := ha
      exact ⟨N, fun m hm => by rw [map_smul, hN m hm, smul_zero]⟩
  obtain ⟨N, hN⟩ := h3 y hy
  have h4 : f N (x - y) = 1 := by rw [map_sub, h1, hN N le_rfl, sub_zero]
  have h5 := ContinuousLinearMap.le_of_opNorm_le _ (hfK N) (x - y)
  rw [h4, norm_one, ← dist_eq_norm] at h5
  rw [lt_div_iff₀ (by positivity)] at hxy
  nlinarith [dist_nonneg (x := x) (y := y)]

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

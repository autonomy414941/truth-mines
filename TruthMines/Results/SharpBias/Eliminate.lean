module

public import TruthMines.Results.SharpBias.Exact
public import Mathlib.RingTheory.Nullstellensatz

/-! A bilinear system with no nontrivial zero generates the entire
bidegree (1,k) when there are k first variables. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open MvPolynomial Finset Matrix
noncomputable section

variable {K σ : Type*} [Field K] [IsAlgClosed K] [DecidableEq σ] [Fintype σ]

theorem eliminate {s t : Finset σ} (hst : Disjoint s t)
    {k : ℕ} (hk : #s ≤ k + 1) {S : Finset (Poly σ K)}
    (hdeg : ∀ f ∈ S, IsWeightedHomogeneous (wt s t) f xy)
    (hz : ∀ x : σ → K, (∀ f ∈ S, aeval x f = 0) →
      ∀ i ∈ s, ∀ j ∈ t, x i * x j = 0)
    {p : Poly σ K} (hp : IsWeightedHomogeneous (wt s t) p (1,k+1))
    {A : Type*} [CommRing A] [Algebra K A] (φ : Poly σ K →ₐ[K] A) (U : Submodule K A)
    (hU : ∀ f ∈ S, ∀ q, IsWeightedHomogeneous (wt s t) q (0,k) →
      φ f * φ q ∈ U) : φ p ∈ U := by
  obtain ⟨ι, _, _, D, e, hD, he, hen, hc⟩ := folded S
  have hd : ComplexOn s t D := by
    refine ⟨hD, ?_, ?_⟩
    · intro i j
      rcases hen i j with h | h | h
      · rw [h]; exact isWeightedHomogeneous_zero _ _ _
      · exact hdeg _ h
      · simpa using (hdeg _ h).neg
    intro i hi j hj
    have hr : X i * X j ∈ (Ideal.span (↑S : Set (Poly σ K))).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), zeroLocus_span,
        mem_vanishingIdeal_iff]
      intro x hx
      simpa using hz x hx i hi j hj
    change ∃ n : ℕ, (X i * X j : Poly σ K)^n ∈ Ideal.span (↑S : Set (Poly σ K)) at hr
    obtain ⟨n, hn⟩ := hr
    refine ⟨n, contract_span (D := D) (S := ↑S) (p := (X i * X j)^n) ?_ hn⟩
    exact fun f hf => hc f hf
  let v : ι → Poly σ K := Pi.single e p
  have hv : Pure (wt s t) (1,k+1) v := by
    intro i
    by_cases h : i = e
    · simpa [v, h] using hp
    · simpa [v, h] using isWeightedHomogeneous_zero K (wt s t) (1,k+1)
  have hc' : D *ᵥ v = 0 := by
    have hcol : D.col e = 0 := funext he
    simp [v, mulVec_single, hcol]
  have hb := hd.exact hst (by decide : 0 < 1) hk hv hc'
  have heq : (1,k+1) = xy + (0,k) := by ext <;> simp [xy, add_comm]
  rw [heq] at hv
  obtain ⟨u, hu, huz⟩ := pure_preimage hd.deg hv hb
  have hsum : ∑ j, D e j * u j = p := by simpa [v, mulVec, dotProduct] using congrFun huz e
  rw [← hsum, map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_mul]
  rcases hen e j with h | h | h
  · simp [h]
  · exact hU _ h _ (hu j)
  · simpa using U.neg_mem (hU _ h _ (hu j))

end
end TruthMines.Results.SharpBias

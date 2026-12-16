import TruthMines.ExponentialRank.Exact
import Mathlib.RingTheory.Nullstellensatz

/-! A homogeneous system of degree d+1 on r variables with only the origin
as common zero generates all forms of degree above dr. -/

namespace TruthMines.ExponentialRank
open SharpBias MvPolynomial Finset Matrix
noncomputable section

variable {K P : Type*} [Field K] [DecidableEq P] [Fintype P]
abbrev homogeneous (p : Poly P K) (m : ℕ) :=
  IsWeightedHomogeneous (weight univ) p (m,0)

@[simp] theorem weight_univ (i : P) : weight univ i = dx := by simp [weight, wt, dx]

theorem eliminate [IsAlgClosed K] {d k : ℕ} (hk : d * Fintype.card P < d+1+k)
    {S : Finset (Poly P K)} (hdeg : ∀ f ∈ S, homogeneous f (d+1))
    (hz : ∀ x : P → K, (∀ f ∈ S, aeval x f = 0) → x = 0)
    {p : Poly P K} (hp : homogeneous p (d+1+k))
    {A : Type*} [CommRing A] [Algebra K A] (φ : Poly P K →ₐ[K] A) (U : Submodule K A)
    (hU : ∀ f ∈ S, ∀ q, homogeneous q k → φ f * φ q ∈ U) : φ p ∈ U := by
  obtain ⟨ι, _, _, D, e, hD, he, hen, hc⟩ := folded S
  have hd : System univ d D := by
    refine ⟨hD, ?_, ?_⟩
    · intro i j
      rcases hen i j with h | h | h
      · rw [h]; exact isWeightedHomogeneous_zero _ _ _
      · exact hdeg _ h
      · simpa using (hdeg _ h).neg
    intro i hi
    have hr : X i ∈ (Ideal.span (↑S : Set (Poly P K))).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), zeroLocus_span,
        mem_vanishingIdeal_iff]
      intro x hx
      simp [hz x hx]
    change ∃ n : ℕ, (X i : Poly P K)^n ∈ Ideal.span (↑S : Set (Poly P K)) at hr
    obtain ⟨n, hn⟩ := hr
    refine ⟨n, contract_span (D := D) (S := ↑S) (p := X i ^ n) ?_ hn⟩
    exact fun f hf => hc f hf
  let v : ι → Poly P K := Pi.single e p
  have hv : Pure (weight univ) (d+1+k,0) v := by
    intro i
    by_cases h : i = e
    · simpa [v, h] using hp
    · simpa [v, h] using isWeightedHomogeneous_zero K (weight (univ : Finset P)) (d+1+k,0)
  have hc' : D *ᵥ v = 0 := by
    have hcol : D.col e = 0 := funext he
    simp [v, mulVec_single, hcol]
  have hb := hd.exact (by simpa using hk) hv hc'
  have heq : ((d+1+k,0) : Deg) = (d+1,0) + (k,0) := by ext <;> simp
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
end TruthMines.ExponentialRank

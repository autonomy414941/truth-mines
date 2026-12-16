import TruthMines.ExponentialRank.Difference

/-! Above the Macaulay degree threshold every product can be rewritten
with at least one residual coordinate, preserving its total degree. -/

namespace TruthMines.ExponentialRank
open SharpBias Finset Submodule MvPolynomial
noncomputable section

variable {K A I S J P L O : Type*} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
variable [Fintype P] [DecidableEq P] [Fintype S] [Fintype J] [Fintype O]
variable {e : I ≃ P ⊕ L} {b : L → P → K} {x : I → A} {a : J → S → I} {T : O → J → K}

theorem reduce_power {m d : ℕ} (hs : Fintype.card S = d+1) (hp : 0 < Fintype.card P)
    (hm : d * Fintype.card P < m)
    (ht : ∀ u : P → K, (∀ o, value a (T o) (rise e b u) = 0) → u = 0)
    (hx : ∀ o, value a (T o) x = 0) :
    lin K x ^ m ≤ lin K (residual e b x) * lin K x ^ (m-1) := by
  classical
  have hd : d+1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_right d hp) hm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine (split_power e b x _).trans (sup_le le_rfl ?_)
  let u := headVec e x
  let R := (univ : Finset O).image fun o => sectionForm e b a (T o)
  have hg : ∀ f ∈ R, homogeneous f (d+1) := by
    intro f hf
    obtain ⟨o, _, rfl⟩ := mem_image.mp hf
    rw [← hs]
    exact section_degree _ _ _ _
  have hn : ∀ v : P → K, (∀ f ∈ R, aeval v f = 0) → v = 0 := by
    intro v hv
    apply ht
    intro o
    rw [← eval_section]
    exact hv _ (mem_image_of_mem _ (mem_univ o))
  let W := lin K (residual e b x) * lin K x ^ (d+1+k-1)
  have hh : ∀ f ∈ R, ∀ q : Poly P K, homogeneous q k → aeval u f * aeval u q ∈ W := by
    intro f hf q hq
    obtain ⟨o, _, rfl⟩ := mem_image.mp hf
    rw [eval_section]
    have h₁ := value_mem e b x a (T o) (hx o)
    rw [hs, Nat.add_sub_cancel] at h₁
    have h₂ : aeval u q ∈ lin K x ^ k := pow_le_pow_left' (head_le e x) _ (eval_mem hq u)
    unfold W
    rw [show d+1+k-1 = d+k by omega, pow_add, ← mul_assoc]
    exact mul_mem_mul h₁ h₂
  apply span_prod
  intro f
  simpa [u, W] using eliminate hm hg hn (prod_degree f) (aeval u) W hh

end
end TruthMines.ExponentialRank

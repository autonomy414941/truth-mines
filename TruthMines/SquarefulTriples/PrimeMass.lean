import TruthMines.SquarefulTriples.PrimeGap

/-!
# Size of the mass missing from a prime label
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Gap

open Form

variable {p : ℕ} {σ X B : ℝ}

@[simp] lemma label_weight (hp : 0 < p) : (label p hp).weight = p := by
  simp [weight,label]

lemma roots_pos (hp : 0 < p) : 1 ≤ (Nat.card (Roots (label p hp).cube) : ℝ) := by
  let s : Roots (label p hp).cube := ⟨1,0,0,by rw [one_pow,mul_one]; rfl,
    by exact @Subsingleton.elim (ZMod 1) _ _ _,
    by exact @Subsingleton.elim (ZMod 1) _ _ _⟩
  have : Nonempty (Roots (label p hp).cube) := ⟨s⟩
  exact_mod_cast Nat.card_pos

lemma mass (hp : p.Prime) (ho : p ≠ 2) :
    1/(2*π*√((p:ℝ)^3)) ≤ (label p hp.pos).coefficient := by
  have hf : (label p hp.pos).Reduced := ⟨hp.squarefree,squarefree_one,squarefree_one⟩
  have h : (label p hp.pos).Coprime := ⟨Nat.coprime_one_right _,Nat.coprime_one_right _,Nat.coprime_one_right _⟩
  have he : ¬2 ∣ p := fun hd => ho ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hj : (label p hp.pos).odds = {p} := by
    rw [odds,label_weight,hp.primeFactors,erase_eq_of_notMem (by simpa using Ne.symm ho)]
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  rw [coefficient_eq hf h,parityFactor,label_weight,ite_eq_right he,localProduct,hj,prod_singleton,mul_one]
  have hb : 1/2 ≤ (p:ℝ)/(p+1) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc
    _ = 1/2/(π*√((p:ℝ)^3)) := by ring
    _ ≤ _ := by
      gcongr
      exact hb.trans (le_mul_of_one_le_left (by positivity) (roots_pos hp.pos))

end SquarefulTriples.Gap

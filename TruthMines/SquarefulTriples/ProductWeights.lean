import TruthMines.SquarefulTriples.LocalWeights

/-!
# Products of the weights over the prime divisors of the modulus
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Hyperbola

variable {p d : ℕ} {r : ℝ} {a b : ℕ → ℝ}

def weight (a : ℕ → ℝ) (d : ℕ) := ∏ p ∈ d.primeFactors, a p

lemma weight_one (a : ℕ → ℝ) : weight a 1 = 1 := by simp [weight]

lemma weight_mul (a : ℕ → ℝ) (hp : p.Prime) (hd : 0 < d) (hc : p.Coprime d) :
    weight a (p*d) = a p * weight a d := by
  have hn : p ∉ d.primeFactors := fun h =>
    hp.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp h).2.1
  rw [weight,weight,Nat.primeFactors_mul hp.ne_zero hd.ne',hp.primeFactors,
    singleton_union,prod_insert hn]

lemma weight_pos (ha : ∀ p : ℕ, 0 < p → 0 < a p) (d : ℕ) : 0 < weight a d :=
  prod_pos fun _ hp => ha _ (Nat.mem_primeFactors.mp hp).1.pos

lemma weight_le (ha : ∀ p : ℕ, 0 < p → 0 < a p)
    (hb : ∀ p : ℕ, 0 < p → a p ≤ b p) (d : ℕ) : weight a d ≤ weight b d :=
  prod_le_prod₀ (fun _ hp => (ha _ (Nat.mem_primeFactors.mp hp).1.pos).le)
    fun _ hp => hb _ (Nat.mem_primeFactors.mp hp).1.pos

lemma main_pos (d : ℕ) : 0 < weight mainWeight d := weight_pos (fun _ h => mainWeight_pos h) d

lemma error_pos (d : ℕ) : 0 < weight errorWeight d :=
  weight_pos (fun _ h => errorWeight_pos h) d

lemma mass_pos (r : ℝ) (d : ℕ) : 0 < weight (localMass r) d :=
  weight_pos (fun _ h => localMass_pos h _) d

lemma mass_bound (hr : 1/3 ≤ r) (d : ℕ) : weight (localMass r) d ≤ weight mainWeight d :=
  weight_le (fun _ h => localMass_pos h _) (fun _ h => localMass_le h hr) d

lemma main_bound (d : ℕ) : weight mainWeight d ≤ weight errorWeight d :=
  weight_le (fun _ h => mainWeight_pos h) (fun _ h => mainWeight_le h) d

lemma induction_sqfree {P : ℕ → Prop} (h₁ : P 1)
    (h : ∀ p d : ℕ, p.Prime → p.Coprime d → Squarefree d → P d → P (p*d))
    (hd : Squarefree d) : P d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d = 1
    · exact he.symm ▸ h₁
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨hc,_,hk⟩ := Nat.squarefree_mul_iff.mp hd
    have hu : k < p*k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk.ne_zero) hp.one_lt
    exact h p k hp hc hk (ih k hu hk)

def firstCoeff (d : ℕ) := leading * weight (localMass (1/2)) d

def nextCoeff (d : ℕ) := second * weight (localMass (1/3)) d

def majorant := leading - second + cost + 1

lemma majorant_pos : 0 < majorant := by
  unfold majorant
  linarith [leading_pos,second_neg,cost_nonneg]

lemma coeffs_bound (d : ℕ) : |firstCoeff d| + |nextCoeff d| ≤ majorant * weight mainWeight d := by
  have ha := mul_le_mul_of_nonneg_left (mass_bound (by norm_num : (1:ℝ)/3 ≤ 1/2) d) leading_pos.le
  have hb := mul_le_mul_of_nonpos_left (mass_bound le_rfl d) second_neg.le
  have hc := mul_nonneg cost_nonneg (main_pos d).le
  rw [firstCoeff,nextCoeff,abs_of_pos (mul_pos leading_pos (mass_pos _ _)),
    abs_of_neg (mul_neg_of_neg_of_pos second_neg (mass_pos _ _)),majorant]
  linarith [main_pos d]

end SquarefulTriples.Hyperbola

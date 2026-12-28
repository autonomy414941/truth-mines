module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.PairWeights
public import TruthMines.Results.SquarefulTriples.SievePositivity

/-!
# The coprimality factors at two different exponents
-/

open Filter Finset Real Topology ArithmeticFunction

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def signedMass (r s : ℝ) (d : ℕ) :=
  (moebius d : ℝ) * weight (localMass r) d * weight (localMass s) d

def joint (r s : ℝ) (d : ℕ) := oddMu d * weight (localMass r) d * weight (localMass s) d

variable {r s : ℝ}

lemma signedMass_one (r s : ℝ) : signedMass r s 1 = 1 := by simp [signedMass,weight_one]

lemma signedMass_le (hr : 1/3 ≤ r) (hs : 1/3 ≤ s) (d : ℕ) : ‖signedMass r s d‖ ≤ pairWeight d := by
  by_cases hd : Squarefree d
  · rw [signedMass,norm_eq_abs,abs_mul,abs_mul,abs_of_pos (mass_pos r _),abs_of_pos (mass_pos s _),
      pairWeight,ite_eq_left hd]
    exact mul_le_mul ((mul_le_of_le_one_left (mass_pos _ _).le (mu_le d)).trans (mass_bound hr d))
      ((mass_bound hs d).trans (main_bound d)) (mass_pos _ _).le (main_pos _).le
  · simp [pairWeight,hd,signedMass,moebius_eq_zero_of_not_squarefree hd]

lemma signedMass_summable (hr : 1/3 ≤ r) (hs : 1/3 ≤ s) : Summable (signedMass r s) :=
  Summable.of_norm_bounded pairWeight_summable (signedMass_le hr hs)

lemma signedMass_step (hr : 1/3 ≤ r) (hs : 1/3 ≤ s) (p : ℕ) (hp : p.Prime) :
    ∃ b : ℝ, b < 1 ∧ ∀ n : ℕ,
      signedMass r s (p*n) = if p ∣ n then 0 else -b*signedMass r s n := by
  refine ⟨localMass r p * localMass s p,?_,?_⟩
  · exact (mul_le_of_le_one_right (localMass_pos hp.pos _).le
      (localMass_lt hp (by linarith : 0 < s)).le).trans_lt (localMass_lt hp (by linarith))
  intro n
  by_cases hd : p ∣ n
  · have hn : ¬Squarefree (p*n) := fun h =>
      hp.prime.not_isUnit (h p (mul_dvd_mul_left p hd))
    simp [hd,signedMass,moebius_eq_zero_of_not_squarefree hn]
  have hc := hp.coprime_iff_not_dvd.mpr hd
  have hn := Nat.pos_of_ne_zero (show n ≠ 0 from fun e => hd (by simp [e]))
  rw [ite_eq_right hd,signedMass,signedMass,
    isMultiplicative_moebius.map_mul_of_coprime hc,moebius_apply_prime hp,
    weight_mul _ hp hn hc,weight_mul _ hp hn hc]
  push_cast
  ring

lemma joint_eq (r s : ℝ) : joint r s = restricted (signedMass r s) 3 := by
  ext d
  have he : rough 3 d ↔ ¬ 2 ∣ d := by
    refine ⟨fun h => h 2 Nat.prime_two (by decide),?_⟩
    intro h q hq hq3
    have := hq.two_le
    obtain rfl : q = 2 := by omega
    exact h
  by_cases h : 2 ∣ d
  · have h' := mt he.mp (not_not.mpr h)
    simp [joint,oddMu,h,restricted,h']
  · simp [joint,oddMu,h,restricted,he.mpr h,signedMass]

lemma joint_summable (hr : 1/3 ≤ r) (hs : 1/3 ≤ s) : Summable (joint r s) := by
  rw [joint_eq]
  exact restricted_summable (signedMass_summable hr hs) _

lemma joint_pos (hr : 1/3 ≤ r) (hs : 1/3 ≤ s) : 0 < ∑' d, joint r s d := by
  rw [joint_eq]
  exact restricted_pos (signedMass_summable hr hs) (signedMass_one _ _) (signedMass_step hr hs) _

end SquarefulTriples.Hyperbola

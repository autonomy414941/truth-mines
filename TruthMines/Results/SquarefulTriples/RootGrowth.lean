module

public import TruthMines.Results.SquarefulTriples.LocalRoots

/-!
# Subpower growth of the number of roots

Every odd prime contributes at most two choices. We use four uniformly
to include the prime 2 without a separate factor in the estimates.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

variable {m p : ℕ} {n : ℤ}

lemma prime_power_roots (hp : p.Prime) (hn : ¬(p : ℤ) ∣ n) :
    (rootCount (p^3) n : ℝ) ≤ 4 := by
  by_cases ho : p = 2
  · subst p
    rw [rootCount_two hn]
    split <;> norm_num
  have : Fact p.Prime := ⟨hp⟩
  have he := legendreSym.eq_one_or_neg_one p ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hn)
  rw [rootCount_odd hp ho hn,legendre,dite_eq_left hp]
  rcases he with he | he <;> rw [he] <;> norm_num

lemma roots_bound (h : Squarefree m) (hc : n.natAbs.Coprime m) :
    (rootCount (m^3) n : ℝ) ≤ 4^(#m.primeFactors) := by
  rw [rootCount_squarefree h,Nat.cast_prod,← prod_const]
  apply prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact prime_power_roots hp fun ht =>
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natCast_dvd.mp ht,hd⟩ hc

lemma four_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (4:ℝ)^(#m.primeFactors) ≤ C * m^ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4))
  refine ⟨4^N,by positivity,?_⟩
  intro m hm
  let S := m.primeFactors
  have hcard : #(S.filter (· < N)) ≤ N := by
    simpa using card_le_card (show S.filter (· < N) ⊆ range N from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
  calc
    _ = ∏ _p ∈ S, (4:ℝ) := by rw [prod_const]
    _ ≤ ∏ p ∈ S, ((if p < N then 4 else 1)*(p:ℝ)^ε) := by
      apply prod_le_prod₀ (by intros; norm_num)
      intro p hp
      split
      · have ht : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
        exact le_mul_of_one_le_right (by norm_num) (one_le_rpow ht hε.le)
      next hn => rw [one_mul]; exact hN p (le_of_not_gt hn)
    _ = 4^(#(S.filter (· < N))) * ((∏ p ∈ S, p : ℕ) : ℝ)^ε := by
      rw [prod_mul_distrib,← prod_filter,prod_const,finsetProd_rpow S (fun p => (p:ℝ))
        (fun _ _ => by positivity),Nat.cast_prod]
    _ ≤ _ := by
      have hh := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
      gcongr
      norm_num

end SquarefulTriples

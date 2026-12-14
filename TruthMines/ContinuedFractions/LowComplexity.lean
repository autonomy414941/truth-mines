module

public import TruthMines.ContinuedFractions.Reading
public import TruthMines.MahlerPeriods.LinearComplexity

/-!
# Low word complexity gives simultaneous approximation actions

A linear bound at a single length per scale suffices. In the case
of a uniform linear bound the sampling may be prescribed in advance.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions

open Filter MahlerPeriods MahlerPeriods.Digits

variable {b K : ℕ} {d : ℕ → ℤ}

def Few (d : ℕ → ℤ) (K n : ℕ) : Prop :=
  words d (4*(3*window n)) ≤ K*(3*window n)

/-- Linear factor complexity of the sequence of partial quotients. -/
def LinearComplexity (d : ℕ → ℤ) : Prop :=
  (Set.range d).Finite ∧ ∃ K : ℕ, ∀ n : ℕ, 0 < n → words d n ≤ K*n

private theorem all_tables (hd : Alphabet d b) (K n : ℕ) :
    ∃ (J : Labels K b → Jump d (window n) (3*K+2)) (a : ℕ → ℕ),
      a 0 = 0 ∧ (Few d K n → ∀ i, ∃ t, (J t).Covers (a i) (a (i+1))) := by
  have hw : 2 ≤ window n := by unfold window; omega
  by_cases h : Few d K n
  · obtain ⟨J,a,ha,hh⟩ := exists_table hd hw h
    exact ⟨J,a,ha,fun _ => hh⟩
  obtain ⟨P, _⟩ := exists_run hd 0 hw
  exact ⟨fun _ => ⟨0, window n, le_rfl, by rw [Nat.add_mul]; omega, P⟩,
    fun _ => 0, rfl, fun hn => (h hn).elim⟩

theorem action_of_few [Sampling] (hd : Alphabet d b) (h : ∀ᶠ n in along, Few d K n) :
    HasAction (value d : ℂ) := by
  choose J a ha hs using all_tables hd K
  obtain ⟨x, hx⟩ := hd.exists_expansion
  rw [hx.value_eq hd]
  refine ⟨⊥, inferInstance, fun F _ => ?_⟩
  exact action_of_path hd hx (fun t n => J n t) a F (Eventually.of_forall ha) (h.mono hs)

theorem LinearComplexity.action [Sampling] (hc : LinearComplexity d) (hd : Alphabet d b) :
    HasAction (value d : ℂ) := by
  obtain ⟨_,k,hk⟩ := hc
  apply action_of_few (K := k*4) hd
  refine Eventually.of_forall fun n => ?_
  rw [Few, Nat.mul_assoc k]
  exact hk _ (by unfold window; omega)

theorem few_of_not_growth (hd : Alphabet d b)
    (h : ¬ Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop) :
    ∃ K, ∃ᶠ n in atTop, Few d K n := by
  rw [tendsto_atTop, not_forall] at h
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := exists_nat_gt C
  refine ⟨D*8, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n, hn, hh⟩ := frequently_atTop.mp (not_eventually.mp hC) (96*(N+1))
  have hn' : 0 < n := by omega
  have he : (words d n : ℝ) < D * (n : ℝ) :=
    (div_lt_iff₀ (by positivity)).mp ((lt_of_not_ge hh).trans hD)
  have he' : words d n ≤ D*n := by exact_mod_cast he.le
  refine ⟨n/96-1, by omega, ?_⟩
  rw [Few, Nat.mul_assoc D]
  apply (words_mono hd.finite (by unfold window; omega : 4*(3*window (n/96-1)) ≤ n)).trans
  exact he'.trans (Nat.mul_le_mul_left D (by unfold window; omega))

end TruthMines.ContinuedFractions

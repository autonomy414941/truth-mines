module

public import TruthMines.Results.SquarefulTriples.PrimeExclusion

/-!
# Positivity of every residual sieve

Only the coefficient at one survives exclusion of all primes. Hence
the sum is eventually positive. Each prime removed has a positive
factor, so positivity propagates all the way back.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {f : ℕ → ℝ} {k : ℕ}

lemma restricted_limit (hs : Summable f) (h₁ : f 1 = 1) :
    Tendsto (fun k => ∑' n, restricted f k n) atTop (𝓝 1) := by
  let g := fun n : ℕ => if n = 1 then (1:ℝ) else 0
  have he : ∑' n, g n = 1 := by simp [g]
  rw [← he]
  refine tendsto_tsum_of_dominated_convergence hs.norm ?_
    (Eventually.of_forall (fun k n => restricted_le f k n))
  intro n
  apply tendsto_const_nhds.congr'
  by_cases hn : n = 1
  · subst n
    exact Eventually.of_forall fun k => by
      have hr : rough k 1 := fun _ h _ => h.not_dvd_one
      simp [g,restricted,hr,h₁]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  filter_upwards [eventually_gt_atTop p] with k hk
  have h : ¬rough k n := fun h => h p hp hk hd
  simp [g,hn,restricted,h]

lemma restricted_pos (hs : Summable f) (h₁ : f 1 = 1)
    (hm : ∀ p : ℕ, p.Prime → ∃ b : ℝ, b < 1 ∧
      ∀ n : ℕ, f (p*n) = if p ∣ n then 0 else -b*f n) (k : ℕ) :
    0 < ∑' n, restricted f k n := by
  by_contra! h
  have hu : ∀ m ≥ k, ∑' n, restricted f m n ≤ 0 := by
    intro m hmk
    induction m, hmk using Nat.le_induction with
    | base => exact h
    | succ m _ ih =>
      by_cases hp : m.Prime
      · obtain ⟨b,hb,hr⟩ := hm m hp
        rw [remove_prime hs hp hr] at ih
        exact nonpos_of_mul_nonpos_right ih (sub_pos.mpr hb)
      · have he : restricted f (m+1) = restricted f m := by
          ext n
          have hr : rough (m+1) n ↔ rough m n := by
            refine ⟨fun h q hq hqm => h q hq (by omega),?_⟩
            intro h q hq hqm
            have hh : q ≠ m := fun e => hp (e ▸ hq)
            exact h _ hq (by omega)
          unfold restricted
          split <;> split <;> first | rfl | solve_by_elim [hr.mp,hr.mpr]
        rwa [he]
  have hv := (restricted_limit hs h₁).eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨m,hmk,hm⟩ := ((eventually_ge_atTop k).and hv).exists
  exact (hu m hmk).not_gt hm

end SquarefulTriples.Hyperbola

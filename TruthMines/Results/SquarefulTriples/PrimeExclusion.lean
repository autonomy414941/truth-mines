module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Removing a prime from a signed series

For squarefree-supported coefficients, a single local factor can be
removed from the series exactly. This also applies to signed weights.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def rough (k n : ℕ) := ∀ q : ℕ, q.Prime → q < k → ¬ q ∣ n

open scoped Classical in
def restricted (f : ℕ → ℝ) (k n : ℕ) := if rough k n then f n else 0

variable {f : ℕ → ℝ} {k n : ℕ}

lemma restricted_le (f : ℕ → ℝ) (k n : ℕ) : ‖restricted f k n‖ ≤ ‖f n‖ := by
  unfold restricted
  split
  · exact le_rfl
  · simp

lemma restricted_summable (hs : Summable f) (k : ℕ) : Summable (restricted f k) :=
  Summable.of_norm_bounded hs.norm (restricted_le f k)

lemma rough_next (hk : k.Prime) : rough (k+1) n ↔ rough k n ∧ ¬k ∣ n := by
  constructor
  · exact fun h => ⟨fun q hq hqk => h q hq (by omega),h k hk (by omega)⟩
  · rintro ⟨h,hn⟩ q hq hl
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|hl
    · exact he.symm ▸ hn
    · exact h _ hq hl

lemma rough_mul (hk : k.Prime) : rough k (k*n) ↔ rough k n := by
  constructor
  · exact fun h q hq hl hd => h q hq hl (dvd_mul_of_dvd_right hd _)
  · intro h q hq hl hd
    exact (hq.dvd_mul.mp hd).elim (fun hd' => hl.ne ((Nat.prime_dvd_prime_iff_eq hq hk).mp hd'))
      (h _ hq hl)

lemma remove_prime (hs : Summable f) (hk : k.Prime) {b : ℝ}
    (hm : ∀ n : ℕ, f (k*n) = if k ∣ n then 0 else -b*f n) :
    ∑' n, restricted f k n = (1-b) * ∑' n, restricted f (k+1) n := by
  classical
  let g := fun n => restricted f k n - restricted f (k+1) n
  have hh : Function.support g ⊆ Set.range (fun n => k*n) := by
    intro n hn
    by_contra ht
    have hu : ¬k ∣ n := fun ⟨u,hu⟩ => ht ⟨u,hu.symm⟩
    exact hn (by simp [g,restricted,rough_next hk,hu])
  have hg (n : ℕ) : g (k*n) = -b * restricted f (k+1) n := by
    simp only [g,restricted,rough_next hk,rough_mul hk,hm]
    by_cases h : k ∣ n <;> by_cases hr : rough k n <;> simp [h,hr]
  have hi : Function.Injective (fun n => k*n) := fun _ _ h => Nat.mul_left_cancel hk.pos h
  have he := hi.tsum_eq hh
  simp only [hg] at he
  rw [tsum_mul_left] at he
  unfold g at he
  rw [(restricted_summable hs k).tsum_sub (restricted_summable hs (k+1))] at he
  linarith

end SquarefulTriples.Hyperbola

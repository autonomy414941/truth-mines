import TruthMines.PolynomialPowerFree.Density

/-!
# Removing the finite sieve cutoff

For fixed N the sifted count eventually equals the true count.
The product converges independently of N and of any choice of
ordering of the primes.
-/

open Filter Polynomial Real Finset
open scoped Topology Classical

noncomputable section

namespace PolynomialPowerFree

def Free (k y : ℕ) : Prop := ∀ p : Nat.Primes, ¬p.val^k ∣ y

lemma free_two (y : ℕ) : Free 2 y ↔ Squarefree y := by
  rw [Nat.squarefree_iff_prime_squarefree]
  exact ⟨fun h p hp => by simpa [sq] using h ⟨p,hp⟩,
    fun h p => by simpa [sq] using h p.val p.property⟩

/-- Count on the half-open interval [0,N). -/
def count (F : ℤ[X]) (k N : ℕ) :=
  #((range N).filter (fun n => Free k (value F n)))

lemma survives_eventually (F : ℤ[X]) (k n : ℕ) :
    ∀ᶠ s in atTop, survives F k n s = if Free k (value F n) then 1 else 0 := by
  by_cases hn : Free k (value F n)
  · have hne : value F n ≠ 0 := by
      intro he
      exact hn ⟨2,Nat.prime_two⟩ (by rw [he]; exact dvd_zero _)
    apply Eventually.of_forall
    intro s
    rw [ite_eq_left hn, survives, ite_eq_right hne]
    exact prod_eq_one (fun p _ => by rw [congruence, ite_eq_right (hn p), sub_zero])
  · rw [ite_eq_right hn]
    unfold Free at hn
    push Not at hn
    obtain ⟨p,hp⟩ := hn
    filter_upwards [eventually_ge_atTop ({p} : Finset Nat.Primes)] with s hs
    rw [survives]
    split
    · rfl
    · exact prod_eq_zero (singleton_subset_iff.mp hs) (by rw [congruence, ite_eq_left hp, sub_self])

lemma sifted_limit (F : ℤ[X]) (k N : ℕ) :
    Tendsto (sifted F k N) atTop (𝓝 (count F k N : ℝ)) := by
  apply tendsto_const_nhds.congr'
  have hu : ∀ᶠ s in atTop, ∀ n ∈ range N,
      survives F k n s = if Free k (value F n) then 1 else 0 :=
    (eventually_all_finset _).mpr (fun i _ => survives_eventually F k i)
  filter_upwards [hu] with s h
  exact ((sum_congr rfl h).trans (sum_boole _ _)).symm

theorem error_le_total {F : ℤ[X]} {k N : ℕ} (h : Summable (frequency F k))
    (hs : Summable (discrepancy F k N)) :
    |(count F k N : ℝ) - N * density F k| ≤ ∑' m, discrepancy F k N m :=
  le_of_tendsto ((sifted_limit F k N).sub ((product_limit h).const_mul (N : ℝ))).abs
    (Eventually.of_forall (fun s => finite_sieve F k N s hs))

theorem count_of_distribution {F : ℤ[X]} {k : ℕ} {ε : ℝ} (h : Summable (frequency F k))
    (hu : Distribution F k 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(count F k N : ℝ) - N * density F k| ≤ C * (N : ℝ)^(1/(k : ℝ)+ε) := by
  obtain ⟨C,hC,hb⟩ := hu.unweighted
  exact ⟨C,hC,fun N hN => (error_le_total h (hb N hN).1).trans (hb N hN).2⟩

end PolynomialPowerFree

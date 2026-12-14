module

public import TruthMines.TwinPrimeParityBarrier.CriticalCollarParityElimination

/-!
# One-Quarter Roughness ($z^4$) Liouville–Triprime Identity in the $\theta > 1/2$ Regime

Under Bombieri–Vinogradov ($\theta = 1/2$), the linear-sieve positivity threshold $s = \theta / \beta > 2$
restricts the sifting cutoff $z = N^\beta$ to $\beta < 1/4$, allowing $\Omega(p + 2) \ge 4$. For a
fixed nonzero shift $a = -2$, however, Fouvry–Iwaniec, Bombieri–Friedlander–Iwaniec ($\theta = 4/7$),
Maynard ($\theta = 3/5$), and Pascadi (`arXiv:2505.00653`, $\theta = 5/8$) achieve unconditional
exponents of distribution $\theta > 1/2$, opening the **one-quarter roughness window**
$\beta \in (1/4, \theta / 2)$ (e.g. $\beta = 29/100 < 5/16$ at $\theta = 5/8$) where simultaneously:

1. $N + 2 < z^4$, so every $z$-rough shift $m = p + 2$ satisfies $\Omega(m) \in \{1, 2, 3\}$ with
   **zero** $\Omega \ge 4$ remainder (`quarterRough_partition_of_unity`), and
2. $s = \theta / \beta > 2$, so the sifted candidate count $|\mathcal{S}(z, D, N)|$ exceeds twice the
   Chen-switched triprime upper bound $2\,|\mathcal{S}_{\Omega=3}(z, D, N)|$ (at $\theta = 5/8$,
   $\beta = 0.29$: $2\log(\theta/\beta - 1) - \frac{4}{\theta}\int_{\beta \le t_1 \le t_2 \le 1-t_1-t_2}
   \frac{dt_1\,dt_2}{t_1 t_2 (1-t_1-t_2)} \approx +0.0421 > 0$).

This module proves the exact $z^4$-roughness Liouville identity
$$2\,\mathbf{1}_{\mathbb{P}}(m) + 2\,\mathbf{1}_{\Omega = 3}(m) = 1 - \lambda(m),$$
its exact window sum
$$2\,|\mathcal{T}(D, N)|
  = |\mathcal{S}(z, D, N)| - 2\,|\mathcal{S}_{\Omega = 3}(z, D, N)|
    - \sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2),$$
and the resulting reduction of `TwinPrimeConjecture` ($H_1 = 2$) to any partial cancellation of
$\sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2)$ below the strictly positive budget
$|\mathcal{S}(z, D, N)| - 2\,|\mathcal{S}_{\Omega = 3}(z, D, N)|$.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-- Integer-valued semiprime indicator `1_{Ω = 2}(m) ∈ {0, 1}`. -/
def semiprimeIndicator (m : ℕ) : ℤ :=
  if bigOmega m = 2 then 1 else 0

/-- Integer-valued triprime indicator `1_{Ω = 3}(m) ∈ {0, 1}`. -/
def triprimeIndicator (m : ℕ) : ℤ :=
  if bigOmega m = 3 then 1 else 0

/-- `z`-rough shifted-prime candidates `p ∈ (D, N]` whose shift `p + 2` is a triprime (`Ω(p + 2) = 3`). -/
noncomputable def siftedTriprimeShifts (z D N : ℕ) : Finset ℕ := by
  classical
  exact (siftedTwinCandidates z D N).filter (fun p => bigOmega (p + 2) = 3)

/-- **Exact One-Quarter Roughness Partition of Unity**:
Every `z`-rough integer `m ∈ [2, z^4)` has `Ω(m) ∈ {1, 2, 3}`, satisfying
`1_ℙ(m) + 1_{Ω=2}(m) + 1_{Ω=3}(m) = 1`. -/
theorem quarterRough_partition_of_unity {z m : ℕ} (hm : 2 ≤ m)
    (hrough : IsRough z m) (hlt : m < z ^ 4) :
    primeIndicator m + semiprimeIndicator m + triprimeIndicator m = 1 := by
  have hz : 2 ≤ z := by
    rcases z with _ | _ | z
    · simp at hlt
    · simp at hlt; omega
    · omega
  have hpos : 1 ≤ bigOmega m := bigOmega_pos_of_two_le hm
  have hle : bigOmega m ≤ 3 := bigOmega_le_of_isRough_lt_pow hz (by omega) hrough hlt
  unfold primeIndicator semiprimeIndicator triprimeIndicator
  simp only [natPrime_iff_bigOmega_eq_one hm]
  have hcases : bigOmega m = 1 ∨ bigOmega m = 2 ∨ bigOmega m = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · simp [h1]
  · simp [h2]
  · simp [h3]

/-- **Exact One-Quarter Roughness Liouville–Triprime Identity**:
For every `z`-rough integer `m ∈ [2, z^4)`,
`2 * 1_ℙ(m) + 2 * 1_{Ω=3}(m) = 1 - λ(m)`. -/
theorem two_mul_primeIndicator_add_two_mul_triprime_eq_one_sub_liouville {z m : ℕ} (hm : 2 ≤ m)
    (hrough : IsRough z m) (hlt : m < z ^ 4) :
    2 * primeIndicator m + 2 * triprimeIndicator m = 1 - liouvilleSign m := by
  have hz : 2 ≤ z := by
    rcases z with _ | _ | z
    · simp at hlt
    · simp at hlt; omega
    · omega
  have hpos : 1 ≤ bigOmega m := bigOmega_pos_of_two_le hm
  have hle : bigOmega m ≤ 3 := bigOmega_le_of_isRough_lt_pow hz (by omega) hrough hlt
  unfold primeIndicator triprimeIndicator liouvilleSign
  simp only [natPrime_iff_bigOmega_eq_one hm]
  have hcases : bigOmega m = 1 ∨ bigOmega m = 2 ∨ bigOmega m = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · simp [h1]
  · simp [h2]
  · simp [h3]

private lemma sum_primeIndicator_siftedTwinCandidates_eq {z D N : ℕ} (hzD : z ≤ D) :
    (∑ p ∈ siftedTwinCandidates z D N, primeIndicator (p + 2)) =
      ((twinPrimesInWindow D N).card : ℤ) := by
  classical
  have hfilter : (siftedTwinCandidates z D N).filter (fun p => Nat.Prime (p + 2)) =
      twinPrimesInWindow D N := by
    ext p
    simp only [Finset.mem_filter, siftedTwinCandidates, twinPrimesInWindow, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hIoc, hp, _⟩, hp2⟩
      exact ⟨hIoc, hp, hp2⟩
    · rintro ⟨⟨hDp, hpN⟩, hp, hp2⟩
      refine ⟨⟨⟨hDp, hpN⟩, hp, fun r hr hr_dvd => ?_⟩, hp2⟩
      rcases hp2.eq_one_or_self_of_dvd r hr_dvd with rfl | rfl
      · exact absurd rfl hr.ne_one
      · omega
  unfold primeIndicator
  rw [Finset.sum_boole, hfilter]

private lemma sum_triprimeIndicator_siftedTwinCandidates_eq (z D N : ℕ) :
    (∑ p ∈ siftedTwinCandidates z D N, triprimeIndicator (p + 2)) =
      ((siftedTriprimeShifts z D N).card : ℤ) := by
  classical
  unfold triprimeIndicator siftedTriprimeShifts
  rw [Finset.sum_boole]

/-- **Exact Window Sum Identity in the One-Quarter Roughness Regime (`N + 2 < z^4`)**:
For `2 ≤ z ≤ D` and `N + 2 < z^4`, twice the twin-prime count in `(D, N]` equals the sifted
candidate count minus twice the triprime shift count minus the shifted Liouville sum over
`siftedTwinCandidates z D N`. -/
theorem two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville
    {z D N : ℕ} (hzD : z ≤ D) (hN : N + 2 < z ^ 4) :
    2 * ((twinPrimesInWindow D N).card : ℤ) =
      ((siftedTwinCandidates z D N).card : ℤ) -
        2 * ((siftedTriprimeShifts z D N).card : ℤ) -
        ∑ p ∈ siftedTwinCandidates z D N, liouvilleSign (p + 2) := by
  have hpt : ∀ p ∈ siftedTwinCandidates z D N,
      2 * primeIndicator (p + 2) + 2 * triprimeIndicator (p + 2) = 1 - liouvilleSign (p + 2) := by
    intro p hp
    classical
    simp only [siftedTwinCandidates, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨_, hpN⟩, _, hrough⟩
    exact two_mul_primeIndicator_add_two_mul_triprime_eq_one_sub_liouville (by omega) hrough
      (by omega)
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_primeIndicator_siftedTwinCandidates_eq hzD,
    sum_triprimeIndicator_siftedTwinCandidates_eq,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- **One-Quarter Roughness Liouville-Defect Twin-Prime Theorem**:
Whenever arbitrarily large windows `(D, N]` (`D ≥ N₀`, `z ≤ D`, `N + 2 < z^4`) satisfy
`∑_{p ∈ S(z, D, N)} λ(p + 2) < |S(z, D, N)| - 2 |S_{Ω=3}(z, D, N)|`, `TwinPrimeConjecture`
(and `BoundedPrimeGapAtMost 1 2`) holds. -/
theorem twinPrimeConjecture_of_quarterRough_liouville_defect
    (hDefect : ∀ N₀ : ℕ, ∃ z D N : ℕ,
      N₀ ≤ D ∧ z ≤ D ∧ N + 2 < z ^ 4 ∧
      (∑ p ∈ siftedTwinCandidates z D N, liouvilleSign (p + 2)) <
        ((siftedTwinCandidates z D N).card : ℤ) -
          2 * ((siftedTriprimeShifts z D N).card : ℤ)) :
    TwinPrimeConjecture := by
  intro N₀
  rcases hDefect N₀ with ⟨z, D, N, hN₀D, hzD, hN, hlt⟩
  have hid := two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville hzD hN
  have hpos_int : (0 : ℤ) < 2 * ((twinPrimesInWindow D N).card : ℤ) := by linarith
  have hpos_nat : 0 < (twinPrimesInWindow D N).card := by omega
  rcases Finset.card_pos.mp hpos_nat with ⟨p, hp⟩
  classical
  simp only [twinPrimesInWindow, Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2⟩

end TruthMines.TwinPrimeParityBarrier

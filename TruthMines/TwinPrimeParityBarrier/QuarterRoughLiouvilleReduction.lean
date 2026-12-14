module

public import TruthMines.TwinPrimeParityBarrier.CriticalCollarParityElimination

/-!
# One-Quarter Roughness ($z^4$) Liouville–Triprime Identity in the $\theta > 1/2$ Regime

Under Bombieri–Vinogradov ($\theta = 1/2$), the linear-sieve positivity threshold $s = \theta / \beta > 2$
restricts the sifting cutoff $z = N^\beta$ to $\beta < 1/4$, allowing $\Omega(p + 2) \ge 4$. For a
fixed nonzero shift $a = -2$, however, Bombieri–Friedlander–Iwaniec ($\theta^- = 4/7$ on
$\mathcal{D}^-$), Maynard ($\theta = 3/5$), and Pascadi (`arXiv:2505.00653`, Theorem 5.4 variable
exponent $\vartheta(t_1) = \min((1+t_1)/2, (2-3t_1)/2) \in [1/2, 5/8]$ on well-factorable linear
sieve weights $\mathcal{D}_{\mathrm{well}}$, without requiring triply-well-factorable weights) open
the **one-quarter roughness window** $\beta \in (1/4, 2/7)$ (e.g. $\beta = 27/100$) where
simultaneously:

1. $N + 2 < z^4$, so every $z$-rough shift $m = p + 2$ satisfies $\Omega(m) \in \{1, 2, 3\}$ with
   **zero** $\Omega \ge 4$ remainder (`quarterRough_partition_of_unity`), and
2. The sifted candidate count $|\mathcal{S}(z, D, N)|$ exceeds twice the Chen-switched triprime
   upper bound $2\,|\mathcal{S}_{\Omega=3}(z, D, N)|$ (formalized and certified strictly positive in
   `TriprimeSwitchingBounds.lean`: at $\beta = 27/100$,
   $S_{\mathrm{Pascadi}}(27/100) = \frac{1}{2}\log\frac{65^4}{2^8 \cdot 3^9} \approx 0.63243$
   strictly exceeds $\frac{4}{\theta_{\mathrm{switch}}} I_3(27/100)$ even at BFI switching level
   $\theta_{\mathrm{switch}} = 4/7$, where $7 I_3(27/100) \approx 0.58379$, leaving $+0.04864 > 0$).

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

/-- **Single-Window One-Quarter Roughness Liouville-Defect Twin-Prime Existence**:
At any scale `(z, D, N)` (`z ≤ D`, `N + 2 < z^4`), if `∑_{p ∈ S(z, D, N)} λ(p + 2)` is strictly less
than `|S(z, D, N)| - 2 |S_{Ω=3}(z, D, N)|`, then `(D, N]` contains a twin prime `(p, p + 2)`. -/
theorem exists_twinPrime_inWindow_of_quarterRough_liouville_defect
    {z D N : ℕ} (hzD : z ≤ D) (hN : N + 2 < z ^ 4)
    (hlt : (∑ p ∈ siftedTwinCandidates z D N, liouvilleSign (p + 2)) <
      ((siftedTwinCandidates z D N).card : ℤ) -
        2 * ((siftedTriprimeShifts z D N).card : ℤ)) :
    ∃ p ∈ Finset.Ioc D N, Nat.Prime p ∧ Nat.Prime (p + 2) := by
  have hid := two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville hzD hN
  have hpos_int : (0 : ℤ) < 2 * ((twinPrimesInWindow D N).card : ℤ) := by linarith
  have hpos_nat : 0 < (twinPrimesInWindow D N).card := by omega
  rcases Finset.card_pos.mp hpos_nat with ⟨p, hp⟩
  classical
  simp only [twinPrimesInWindow, Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2.1, hp.2.2⟩

/-- For every fixed `β > 1 / 4`, `z(N) = ⌊N^β⌋₊` satisfies `N + 2 < z(N)^4` for all sufficiently
large `N`. -/
theorem eventually_add_two_lt_floor_rpow_pow_four {β : ℝ} (hβ : (1 : ℝ) / 4 < β) :
    ∀ᶠ N : ℕ in Filter.atTop, N + 2 < ⌊(N : ℝ) ^ β⌋₊ ^ 4 := by
  have hδ : 0 < 4 * β - 1 := by linarith
  have htend_δ : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (4 * β - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have htend_β : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend_δ.eventually_gt_atTop (48 : ℝ), htend_β.eventually_ge_atTop (2 : ℝ),
    Filter.eventually_ge_atTop (1 : ℕ)] with N hgt48 hge2 hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hfl_lt : (N : ℝ) ^ β - 1 < (⌊(N : ℝ) ^ β⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ β)
    linarith
  have hhalf_le : (N : ℝ) ^ β / 2 ≤ (⌊(N : ℝ) ^ β⌋₊ : ℝ) := by linarith
  have hpow4 : ((N : ℝ) ^ β / 2) ^ (4 : ℕ) ≤ (⌊(N : ℝ) ^ β⌋₊ : ℝ) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by linarith) hhalf_le 4
  have hmul : ((N : ℝ) ^ β / 2) ^ (4 : ℕ) = ((N : ℝ) ^ (4 * β - 1) * (N : ℝ)) / 16 := by
    rw [div_pow]
    congr 1
    · calc
        ((N : ℝ) ^ β) ^ (4 : ℕ) = (N : ℝ) ^ (β * (4 : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        _ = (N : ℝ) ^ ((4 * β - 1) + 1) := by congr 1; push_cast; ring
        _ = (N : ℝ) ^ (4 * β - 1) * (N : ℝ) := by rw [Real.rpow_add hN_pos, Real.rpow_one]
    · norm_num
  have h3N : ((N + 2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hlt_real : ((N + 2 : ℕ) : ℝ) < ((⌊(N : ℝ) ^ β⌋₊ ^ 4 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    nlinarith
  exact_mod_cast hlt_real

/-- **Macroscopic One-Quarter Roughness Liouville-Defect Twin-Prime Theorem**:
Fixing `β > 1 / 4`, `c₀ > 0`, and `C₂ > 0` upfront on macroscopic windows `(⌊N^β⌋₊, N]` with
canonical scale `twinSieveScale C₂ N = 2 C₂ N / (log N)^2`, if frequently (`∃ᶠ N in atTop`) the net
sifted budget `|S(⌊N^β⌋₊, ⌊N^β⌋₊, N)| - 2 |S_{Ω=3}(⌊N^β⌋₊, ⌊N^β⌋₊, N)|` exceeds the shifted
Liouville sum by `c₀ · twinSieveScale C₂ N`, then macroscopic windows contain arbitrarily many twin
primes and `TwinPrimeConjecture` holds. -/
theorem twinPrimeConjecture_of_macroScale_quarterRough_liouville
    {β c₀ C₂ : ℝ} (hβ : (1 : ℝ) / 4 < β) (hc₀ : 0 < c₀) (hC₂ : 0 < C₂)
    (hFreq : ∃ᶠ N : ℕ in Filter.atTop,
      c₀ * twinSieveScale C₂ N ≤
        (((siftedTwinCandidates ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ β⌋₊ N).card : ℝ) -
          2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ β⌋₊ N).card : ℝ)) -
          ((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ β⌋₊ N, liouvilleSign (p + 2) : ℤ) :
            ℝ)) :
    TwinPrimeConjecture := by
  intro N₀
  have htend_W : Filter.Tendsto (fun N : ℕ => c₀ * twinSieveScale C₂ N)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc₀ (tendsto_twinSieveScale_atTop hC₂)
  have htend_β : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hev := (eventually_add_two_lt_floor_rpow_pow_four hβ).and
    ((htend_W.eventually_gt_atTop (0 : ℝ)).and (htend_β.eventually_ge_atTop (N₀ : ℝ)))
  rcases (hFreq.and_eventually hev).exists with ⟨N, hmargin, hpow4, hWpos, hN₀⟩
  set z := ⌊(N : ℝ) ^ β⌋₊
  have hid := two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville (le_refl z) hpow4
  have hid_real : 2 * ((twinPrimesInWindow z N).card : ℝ) =
      (((siftedTwinCandidates z z N).card : ℝ) -
        2 * ((siftedTriprimeShifts z z N).card : ℝ)) -
        ((∑ p ∈ siftedTwinCandidates z z N, liouvilleSign (p + 2) : ℤ) : ℝ) := by
    exact_mod_cast hid
  have hcard_pos_real : (0 : ℝ) < ((twinPrimesInWindow z N).card : ℝ) := by linarith
  have hcard_pos : 0 < (twinPrimesInWindow z N).card := by exact_mod_cast hcard_pos_real
  rcases Finset.card_pos.mp hcard_pos with ⟨p, hp⟩
  have hz_ge : N₀ ≤ z := Nat.le_floor hN₀
  classical
  simp only [twinPrimesInWindow, Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2⟩

end TruthMines.TwinPrimeParityBarrier

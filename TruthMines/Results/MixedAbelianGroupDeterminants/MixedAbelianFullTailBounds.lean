module

public import TruthMines.Results.MixedAbelianGroupDeterminants.CyclicPowerExtensionTransfer
public import TruthMines.Results.MixedAbelianGroupDeterminants.FrobeniusGroupRingLinearization
public import TruthMines.Results.MixedAbelianGroupDeterminants.PrimeThreeAndZMod25Telescoping
public import TruthMines.Core.GroupTheory.AugmentationTransfer

/-!
# Sub-Mossinghoff–Pinner Full-Tail Group Determinant Bounds for Mixed Abelian `p`-Groups

Combining single-generator level-1 Frobenius group-ring linearization on `ℤ_{p^t} × ℤ_p`
(`FrobeniusGroupRingLinearization.lean`), two-level cyclotomic Fourier telescoping and level-2
Frobenius linearization (`LevelTwoCyclotomicTelescoping.lean`,
`PrimeThreeAndZMod25Telescoping.lean`), index-`p` cyclic-power extension transfer
(`CyclicPowerExtensionTransfer.lean`), and general-base elementary abelian transfer
(`Core.GroupTheory.AugmentationTransfer`), this module proves improved full-tail
integer group determinant bounds advancing Theorems 3.2(i) and 3.3 (Equations (14) and (22)) of
Michael J. Mossinghoff and Christopher Pinner, *The integer group determinants for `ℤ_p^n`*
(`arXiv:2609.21224v1`, September 2026):

1. **Rank-2 Mixed Groups `ℤ_{p^t} × ℤ_p` (improving Theorem 3.2(i)'s `p^{2 t p + 2} ℤ`)**:
   * For `p = 3` and all `t ≥ 3`: `3^{6 t - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3)`
     (`zmod_pow_prod_zmod_full_tail_three`, saving `3` powers of `3` over Theorem 3.2(i)'s
     `3^{6 t + 2} ℤ`, and settling `ZMod27ProdZ3FullTailImprovementQuestion` at `t = 3` via
     `zmod27_prod_zmod3_full_tail`: `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)`).
   * For `p = 5`: `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)` at `t = 2` via two-level cyclotomic telescoping
     (`zmod25_prod_zmod5_full_tail_sixteen`, saving `6` powers of `5` over Theorem 3.2(i)'s
     `5^{22} ℤ`, saving `3` powers of `5` over level-1 linearization's `5^{19} ℤ`, and settling
     `ZMod25ProdZ5FullTailImprovementQuestion`), together with `5^{10 t - 1} ℤ ⊆ S(ℤ_{5^t} × ℤ_5)`
     for all `t ≥ 2` (`zmod_pow_prod_zmod_full_tail_five`, saving `3` powers of `5` for every
     `t ≥ 3`, e.g. `5^{29} < 5^{32}` at `t = 3`, with augmentation-matched witness
     `exists_zmod_pow_prod_zmod_witness_five`).
   * For every prime `p ≥ 7` (both regular and irregular) and all `t ≥ 2`:
     `p^{2 t p - p + 5} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` (`zmod_pow_prod_zmod_full_tail_ge_7`), saving
     `p - 3 ≥ 4` powers of `p` (`7^{26} < 7^{30}`, `11^{38} < 11^{46}`, `37^{116} < 37^{150}` at
     irregular prime `p = 37`), together with an augmentation-matched witness
     (`exists_zmod_pow_prod_zmod_witness_ge_7`).
2. **Two-Factor Groups `ℤ_{p^t} × ℤ_{p^s}` (`p ≥ 5, 2 ≤ s ≤ t`, improving Theorem 3.3 /
   Equation (14)'s `p^{2 t p^s + 2 s} ℤ`)**:
   * For every prime `p ≥ 7` and all `2 ≤ s ≤ t`:
     `p^{p^{s - 1} (2 t p - p + 5) + 2 (p^{s - 1} - 1) / (p - 1)} ℤ ⊆ S(ℤ_{p^t} × ℤ_{p^s})`
     (`zmod_pow_prod_zmod_pow_full_tail_ge_7`), whose exponent lies below the single-point
     exponent `2 t p^s` by more than `p^{s - 1}` and below Equation (14)'s `2 t p^s + 2 s` by more
     than `p^{s - 1} + 2 s` (`twoFactorExponent_ge7_lt_mossinghoffPinner`; e.g., `7^{184} < 7^{200}`
     on `ℤ_{49}^2` and `11^{420} < 11^{488}` on `ℤ_{121}^2`).
   * For `p = 5` and all `t ≥ 2` (`s = 2 ≤ t`): `5^{50 t + 2} ℤ ⊆ S(ℤ_{5^t} × ℤ_{25})`
     (`zmod_pow_prod_zmod25_full_tail_five`), improving Equation (14)'s `5^{50 t + 4} ℤ` by `2`
     powers of `5` (`5^{102} < 5^{104}` on `ℤ_{25} × ℤ_{25}`).
3. **Higher-Rank Mixed Abelian `p`-Groups `ℤ_{p^t} × ℤ_p^{n - 1}` (`n ≥ 3, t ≥ 2, p ≥ 5`)**:
   * For all `p ≥ 7, t ≥ 2, n ≥ 3`:
     `p^{p^{n - 2} (2 t p - p + 5) + 2 (p^{n - 2} - 1) / (p - 1)} ℤ ⊆ S(ℤ_{p^t} × ℤ_p^{n - 1})`
     (`zmod_pow_prod_elemAbelian_full_tail_ge_7`), whose exponent is smaller than `2 t p^{n - 1}`
     by more than `p^{n - 2}` and therefore beats Equation (22)'s `2 t p^{n - 1} + e(ℤ_p^{n - 1})`
     for every `e(ℤ_p^{n - 1}) ≥ 0` (`mixedElemAbelianGe7Exponent_lt_eq22`).
   * For `p = 5, t ≥ 2, n ≥ 3`:
     `5^{10 t · 5^{n - 2} + 2 (5^{n - 2} - 1) / 4} ℤ ⊆ S(ℤ_{5^t} × ℤ_5^{n - 1})`
     (`zmod_pow_prod_elemAbelian_full_tail_five`), improving Equation (22) paired with Theorem 2.1's
     known floor `elemAbelian5FullTailFloor n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open scoped BigOperators
open TruthMines.Core.GroupTheory (det_circulant_comp_addEquiv full_tail_prod_elemAbelian_of_witness)
open Finset TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Rank-2 Mixed Abelian Groups `ℤ_{p^t} × ℤ_p` (`t ≥ 2, p ≥ 5`) — Improving Theorem 3.2(i) -/

/-- Full-tail bound for `ℤ_{5^t} × ℤ_5` (`t ≥ 2`): `5^{10 t - 1} ℤ ⊆ S(ℤ_{5^t} × ℤ_5)`, improving
Mossinghoff–Pinner Theorem 3.2(i)'s `5^{10 t + 2} ℤ` by `3` powers of `5` for every `t ≥ 2`. -/
theorem zmod_pow_prod_zmod_full_tail_five {t : ℕ} (ht : 2 ≤ t) (k : ℤ) :
    ((5 : ℤ) ^ (10 * t - 1) * k) ∈ groupDetSet (ZMod (5 ^ t) × ZMod 5) := by
  obtain ⟨v, _, hdet⟩ := exists_mixed_zmod5_vec ht k
  exact ⟨v, hdet⟩

/-- Augmentation-matched `5^{10 t}` witness on `ℤ_{5^t} × ℤ_5` (`∑ v = 5^{t + 1}`,
`groupDet v = 5^{10 t}`) for every `t ≥ 2`. -/
theorem exists_zmod_pow_prod_zmod_witness_five {t : ℕ} (ht : 2 ≤ t) :
    ∃ v : ZMod (5 ^ t) × ZMod 5 → ℤ,
      (∑ u : ZMod (5 ^ t) × ZMod 5, v u =
        (Fintype.card (ZMod (5 ^ t) × ZMod 5) : ℤ)) ∧
      groupDet v = (5 : ℤ) ^ (10 * t) := by
  obtain ⟨v, hsum, hdet⟩ := exists_mixed_zmod5_vec ht 5
  refine ⟨v, ?_, ?_⟩
  · rw [hsum, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow]
    norm_num
  · rw [hdet]
    conv_rhs => rw [show 10 * t = (10 * t - 1) + 1 by omega, pow_succ]

/-- Full-tail bound for `ℤ_{p^t} × ℤ_p` (`p ≥ 7, t ≥ 2`): for every prime `p ≥ 7` (both regular
and irregular) and every `t ≥ 2`, `p^{2 t p - p + 5} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)`, improving
Mossinghoff–Pinner Theorem 3.2(i)'s `p^{2 t p + 2} ℤ` by `p - 3 ≥ 4` powers of `p`. -/
theorem zmod_pow_prod_zmod_full_tail_ge_7 {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    {t : ℕ} (ht : 2 ≤ t) (m : ℤ) :
    ((p : ℤ) ^ (2 * t * p - p + 5) * m) ∈ groupDetSet (ZMod (p ^ t) × ZMod p) := by
  obtain ⟨v, _, hdet⟩ := exists_mixed_zmod_ge7_vec hp hp7 ht m
  exact ⟨v, hdet⟩

/-- Augmentation-matched `p^{2 t p - p + 5}` witness on `ℤ_{p^t} × ℤ_p` (`∑ v = p^{t + 1}`,
`groupDet v = p^{2 t p - p + 5}`) for every prime `p ≥ 7` and `t ≥ 2`. -/
theorem exists_zmod_pow_prod_zmod_witness_ge_7 {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    {t : ℕ} (ht : 2 ≤ t) :
    ∃ v : ZMod (p ^ t) × ZMod p → ℤ,
      (∑ u : ZMod (p ^ t) × ZMod p, v u =
        (Fintype.card (ZMod (p ^ t) × ZMod p) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ (2 * t * p - p + 5) := by
  obtain ⟨v, hsum, hdet⟩ := exists_mixed_zmod_ge7_vec hp hp7 ht 1
  refine ⟨v, ?_, by simpa using hdet⟩
  rw [hsum, mul_one, Fintype.card_prod, ZMod.card, ZMod.card, pow_succ,
    Nat.cast_mul, Nat.cast_pow]

/-- Exponent saving of `3` over Mossinghoff–Pinner Theorem 3.2(i) at `p = 5`. -/
theorem mixedRank2Exponent_five_lt_mossinghoffPinner {t : ℕ} (ht : 2 ≤ t) :
    (10 * t - 1) + 3 = 2 * t * 5 + 2 ∧ 10 * t - 1 < 2 * t * 5 + 2 := by
  omega

/-- Exponent saving of `p - 3 ≥ 4` over Mossinghoff–Pinner Theorem 3.2(i) for all `p ≥ 7`. -/
theorem mixedRank2Exponent_ge7_lt_mossinghoffPinner {p t : ℕ} (hp7 : 7 ≤ p) (ht : 2 ≤ t) :
    (2 * t * p - p + 5) + (p - 3) = 2 * t * p + 2 ∧
      4 ≤ p - 3 ∧
      2 * t * p - p + 5 < 2 * t * p + 2 := by
  have hp_le : p ≤ 2 * t * p := by
    calc
      p = 1 * p := (one_mul p).symm
      _ ≤ (2 * t) * p := Nat.mul_le_mul_right p (by omega)
  omega

/-! ## Two-Factor Groups `ℤ_{p^t} × ℤ_{p^s}` (`2 ≤ s ≤ t`) — Improving Theorem 3.3 / Eq. (14) -/

/-- Full-tail bound for `ℤ_{p^t} × ℤ_{p^s}` (`p ≥ 7, 2 ≤ s ≤ t`): every integer multiple of
`p^{p^{s - 1} (2 t p - p + 5) + 2 (p^{s - 1} - 1) / (p - 1)}` is realized as an integer group
determinant of `ℤ_{p^t} × ℤ_{p^s}`. (Because `ℤ_{p^t} × ℤ_{p^s} ≅ ℤ_{p^s} × ℤ_{p^t}`, ordering
exponents as `2 ≤ s ≤ t` matches the domain `t ≥ s` of Mossinghoff–Pinner Theorem 3.3 /
Equation (14).) -/
theorem zmod_pow_prod_zmod_pow_full_tail_ge_7 {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    {t s : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (k : ℤ) :
    ((p : ℤ) ^ higherRankTransferExponent p (2 * t * p - p + 5) (s - 1) * k) ∈
      groupDetSet (ZMod (p ^ t) × ZMod (p ^ s)) := by
  have ht : 2 ≤ t := le_trans hs hst
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_ge_7 hp hp7 ht
  exact full_tail_prod_zmod_pow_of_witness hp (by omega) v₁ hsum₁ hdet₁ hs k

/-- For every `p ≥ 7` and `2 ≤ s ≤ t`, our `ℤ_{p^t} × ℤ_{p^s}` full-tail exponent lies below
Mossinghoff–Pinner's single-point exponent `2 t p^s` by more than `p^{s - 1}`, and below Theorem
3.3 / Equation (14)'s full-tail exponent `2 t p^s + 2 s` by more than `p^{s - 1} + 2 s`. -/
theorem twoFactorExponent_ge7_lt_mossinghoffPinner {p t s : ℕ}
    (hp7 : 7 ≤ p) (hs : 2 ≤ s) (hst : s ≤ t) :
    higherRankTransferExponent p (2 * t * p - p + 5) (s - 1) + p ^ (s - 1) < 2 * t * p ^ s ∧
      higherRankTransferExponent p (2 * t * p - p + 5) (s - 1) < 2 * t * p ^ s + 2 * s := by
  have ht : 2 ≤ t := le_trans hs hst
  unfold higherRankTransferExponent TruthMines.Core.GroupTheory.augmentationTransferExponent
  have hpow_pos : 1 ≤ p ^ (s - 1) := Nat.one_le_pow (s - 1) p (by omega)
  set q := (p ^ (s - 1) - 1) / (p - 1)
  have h2q_lt : 2 * q < p ^ (s - 1) := by
    have h1 : 2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h2 : (p - 1) * q ≤ p ^ (s - 1) - 1 := Nat.mul_div_le (p ^ (s - 1) - 1) (p - 1)
    omega
  have hp_le : p ≤ 2 * t * p := by
    calc
      p = 1 * p := (one_mul p).symm
      _ ≤ (2 * t) * p := Nat.mul_le_mul_right p (by omega)
  have hbase_le : 2 * t * p - p + 5 ≤ 2 * t * p - 2 := by omega
  have hmul_le : p ^ (s - 1) * (2 * t * p - p + 5) + 2 * p ^ (s - 1) ≤ 2 * t * p ^ s := by
    have hstep := Nat.mul_le_mul_left (p ^ (s - 1)) hbase_le
    have hrhs : p ^ (s - 1) * (2 * t * p - 2) + 2 * p ^ (s - 1) = 2 * t * p ^ s := by
      have hps : p ^ s = p ^ (s - 1) * p := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      rw [hps]
      zify [show 2 ≤ 2 * t * p by omega]
      ring
    omega
  omega

/-- Auxiliary `p = 5` two-factor cyclic-power transfer, instantiated at `s = 2` for
`zmod_pow_prod_zmod25_full_tail_five`. -/
private theorem zmod_pow_prod_zmod_pow_full_tail_five {t s : ℕ} (ht : 2 ≤ t) (hs : 2 ≤ s) (k : ℤ) :
    ((5 : ℤ) ^ higherRankTransferExponent 5 (10 * t) (s - 1) * k) ∈
      groupDetSet (ZMod (5 ^ t) × ZMod (5 ^ s)) := by
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_five ht
  exact full_tail_prod_zmod_pow_of_witness hp5 (by decide) v₁ hsum₁ hdet₁ hs k

/-- Full-tail bound for `ℤ_{5^t} × ℤ_{25}` (`t ≥ 2`, so `s = 2 ≤ t`):
`5^{50 t + 2} ℤ ⊆ S(ℤ_{5^t} × ℤ_{25})`, improving Mossinghoff–Pinner Theorem 3.3 / Equation (14)'s
`5^{50 t + 4} ℤ` by `2` powers of `5` (in particular `5^{102} ℤ ⊆ S(ℤ_{25}^2)` versus `5^{104} ℤ`). -/
theorem zmod_pow_prod_zmod25_full_tail_five {t : ℕ} (ht : 2 ≤ t) (k : ℤ) :
    ((5 : ℤ) ^ (50 * t + 2) * k) ∈ groupDetSet (ZMod (5 ^ t) × ZMod 25) ∧
      50 * t + 2 < 2 * t * 5 ^ 2 + 2 * 2 := by
  refine ⟨?_, by omega⟩
  obtain ⟨w, hw⟩ := zmod_pow_prod_zmod_pow_full_tail_five ht (s := 2) le_rfl k
  let e := prodZModCongrAddEquiv (ZMod (5 ^ t)) (show 25 = 5 ^ 2 by decide)
  refine ⟨w ∘ e, ?_⟩
  rw [(show groupDet (w ∘ e) = groupDet w from det_circulant_comp_addEquiv e w), hw]
  have hexp : higherRankTransferExponent 5 (10 * t) (2 - 1) = 50 * t + 2 := by
    unfold higherRankTransferExponent TruthMines.Core.GroupTheory.augmentationTransferExponent
    omega
  rw [hexp]

/-! ## Higher-Rank Mixed Abelian `p`-Groups `ℤ_{p^t} × ℤ_p^{n - 1}` (`n ≥ 3, t ≥ 2, p ≥ 5`) -/

/-- Canonical additive equivalence splitting `ZMod (p ^ t) × C_p^{m + 1}` as
`(ZMod (p ^ t) × ZMod p) × C_p^m` (peeling the first elementary abelian coordinate). -/
def zmodPowProdElemAbelianSplitAddEquiv (p t m : ℕ) :
    ZMod (p ^ t) × ElemAbelianGroup p (m + 1) ≃+
      (ZMod (p ^ t) × ZMod p) × ElemAbelianGroup p m where
  toFun x := ((x.1, x.2 0), fun i => x.2 i.succ)
  invFun y := (y.1.1, Fin.cons y.1.2 y.2)
  left_inv x := by
    ext i
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) i
  right_inv y := by
    rcases y with ⟨⟨a, b⟩, f⟩
    ext
    · rfl
    · rfl
    · rfl
  map_add' x₁ x₂ := by
    ext
    · rfl
    · rfl
    · rfl

/-- Higher-rank mixed full-tail bound (`p ≥ 7, t ≥ 2, n ≥ 3`):
`p^{p^{n - 2} (2 t p - p + 5) + 2 (p^{n - 2} - 1) / (p - 1)} ℤ ⊆ S(ℤ_{p^t} × ℤ_p^{n - 1})`. -/
theorem zmod_pow_prod_elemAbelian_full_tail_ge_7 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp7 : 7 ≤ p) {t n : ℕ} (ht : 2 ≤ t) (hn : 3 ≤ n) (k : ℤ) :
    ((p : ℤ) ^ higherRankTransferExponent p (2 * t * p - p + 5) (n - 2) * k) ∈
      groupDetSet (ZMod (p ^ t) × ElemAbelianGroup p (n - 1)) := by
  obtain ⟨m, hm_eq⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  have hm_pos : 1 ≤ m := by omega
  have hm_n2 : n - 2 = m := by omega
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_ge_7 hp hp7 ht
  obtain ⟨w, hw⟩ :=
    full_tail_prod_elemAbelian_of_witness hp (by omega) v₁ hsum₁ hdet₁ hm_pos k
  change groupDet w = (p : ℤ) ^ higherRankTransferExponent p (2 * t * p - p + 5) m * k at hw
  rw [hm_n2, hm_eq]
  let e := zmodPowProdElemAbelianSplitAddEquiv p t m
  exact ⟨w ∘ e, by rw [(show groupDet (w ∘ e) = groupDet w from det_circulant_comp_addEquiv e w), hw]⟩

/-- For all `p ≥ 7, t ≥ 2, n ≥ 3`, our higher-rank mixed full-tail exponent on
`ℤ_{p^t} × ℤ_p^{n - 1}` is smaller than `2 t p^{n - 1}` by more than `p^{n - 2}`, and therefore
beats Equation (22)'s `2 t p^{n - 1} + e(ℤ_p^{n - 1})` for every `e_sub ≥ 0` (regardless of
whether `n - 1 ≤ t`, since `ℤ_{p^t} × ℤ_p^{n - 1}` has rank `n ≥ 3` and is not a two-factor group). -/
theorem mixedElemAbelianGe7Exponent_lt_eq22 {p t n : ℕ}
    (hp7 : 7 ≤ p) (ht : 2 ≤ t) (hn : 3 ≤ n) (e_sub : ℕ) :
    higherRankTransferExponent p (2 * t * p - p + 5) (n - 2) + p ^ (n - 2) <
      2 * t * p ^ (n - 1) + e_sub := by
  unfold higherRankTransferExponent TruthMines.Core.GroupTheory.augmentationTransferExponent
  have hpow_pos : 1 ≤ p ^ (n - 2) := Nat.one_le_pow (n - 2) p (by omega)
  set q := (p ^ (n - 2) - 1) / (p - 1)
  have h2q_lt : 2 * q < p ^ (n - 2) := by
    have h1 : 2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h2 : (p - 1) * q ≤ p ^ (n - 2) - 1 := Nat.mul_div_le (p ^ (n - 2) - 1) (p - 1)
    omega
  have hp_le : p ≤ 2 * t * p := by
    calc
      p = 1 * p := (one_mul p).symm
      _ ≤ (2 * t) * p := Nat.mul_le_mul_right p (by omega)
  have hbase_le : 2 * t * p - p + 5 ≤ 2 * t * p - 2 := by omega
  have hmul_le : p ^ (n - 2) * (2 * t * p - p + 5) + 2 * p ^ (n - 2) ≤ 2 * t * p ^ (n - 1) := by
    have hstep := Nat.mul_le_mul_left (p ^ (n - 2)) hbase_le
    have hrhs : p ^ (n - 2) * (2 * t * p - 2) + 2 * p ^ (n - 2) = 2 * t * p ^ (n - 1) := by
      have hps : p ^ (n - 1) = p ^ (n - 2) * p := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      rw [hps]
      zify [show 2 ≤ 2 * t * p by omega]
      ring
    omega
  omega

/-- Higher-rank mixed full-tail bound at `p = 5` (`t ≥ 2, n ≥ 3`):
`5^{10 t · 5^{n - 2} + 2 (5^{n - 2} - 1) / 4} ℤ ⊆ S(ℤ_{5^t} × ℤ_5^{n - 1})`. -/
theorem zmod_pow_prod_elemAbelian_full_tail_five {t n : ℕ}
    (ht : 2 ≤ t) (hn : 3 ≤ n) (k : ℤ) :
    ((5 : ℤ) ^ higherRankTransferExponent 5 (10 * t) (n - 2) * k) ∈
      groupDetSet (ZMod (5 ^ t) × ElemAbelianGroup 5 (n - 1)) := by
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨m, hm_eq⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  have hm_pos : 1 ≤ m := by omega
  have hm_n2 : n - 2 = m := by omega
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_five ht
  obtain ⟨w, hw⟩ :=
    full_tail_prod_elemAbelian_of_witness hp5 (by decide) v₁ hsum₁ hdet₁ hm_pos k
  change groupDet w = (5 : ℤ) ^ higherRankTransferExponent 5 (10 * t) m * k at hw
  rw [hm_n2, hm_eq]
  let e := zmodPowProdElemAbelianSplitAddEquiv 5 t m
  exact ⟨w ∘ e, by rw [(show groupDet (w ∘ e) = groupDet w from det_circulant_comp_addEquiv e w)]; simpa using hw⟩

/-- Known divisibility lower bound on `e(ℤ_5^{n - 1})` from Mossinghoff–Pinner Theorem 2.1:
* For `n = 3` (`ℤ_5^2`, rank `2`), Theorem 2.1(i) gives the exact full-tail exponent `5 + 3 = 8`.
* For `n ≥ 4` (`ℤ_5^{n - 1}`, rank `n - 1 ≥ 3`), Theorem 2.1(ii) gives the divisibility lower bound
  `5^{n - 2} + 2 · 5^{n - 3} + 3`. -/
def elemAbelian5FullTailFloor (n : ℕ) : ℕ :=
  if n = 3 then 8 else 5 ^ (n - 2) + 2 * 5 ^ (n - 3) + 3

private lemma four_dvd_five_pow_sub_one (m : ℕ) : 4 ∣ 5 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨k, hk⟩
    have hpos : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
    have hpow : 5 ^ m = 4 * k + 1 := by omega
    refine ⟨5 * k + 1, ?_⟩
    rw [pow_succ, hpow]
    omega

/-- At `n = 3` (`ℤ_{5^t} × ℤ_5^2`), Equation (22) with `e(ℤ_5^2) = 8` (Theorem 2.1(i)) gives
`50 t + 8`, while `zmod_pow_prod_elemAbelian_full_tail_five` achieves `50 t + 2`, an exponent
saving of `6` for every `t ≥ 2` (e.g., `102 < 108` at `t = 2`). -/
theorem mixedElemAbelian5Exponent_n3_lt_eq22 {t : ℕ} (_ht : 2 ≤ t) :
    higherRankTransferExponent 5 (10 * t) (3 - 2) + 6 =
      2 * t * 5 ^ (3 - 1) + elemAbelian5FullTailFloor 3 := by
  simp only [higherRankTransferExponent, TruthMines.Core.GroupTheory.augmentationTransferExponent, elemAbelian5FullTailFloor, ↓reduceIte]
  omega

/-- For `n ≥ 4` (`ℤ_{5^t} × ℤ_5^{n - 1}` of rank `≥ 4`), Equation (22) paired with Theorem 2.1(ii)'s
divisibility lower bound `e(ℤ_5^{n - 1}) ≥ 5^{n - 2} + 2 · 5^{n - 3} + 3` exceeds
`higherRankTransferExponent 5 (10 * t) (n - 2)` by `(5^{n - 2} + 1) / 2 + 2 · 5^{n - 3} + 3 ≥ 26`. -/
theorem mixedElemAbelian5Exponent_ge4_lt_eq22 {t n : ℕ} (_ht : 2 ≤ t) (hn : 4 ≤ n) :
    higherRankTransferExponent 5 (10 * t) (n - 2) +
        ((5 ^ (n - 2) + 1) / 2 + 2 * 5 ^ (n - 3) + 3) =
      2 * t * 5 ^ (n - 1) + elemAbelian5FullTailFloor n ∧
    26 ≤ (5 ^ (n - 2) + 1) / 2 + 2 * 5 ^ (n - 3) + 3 := by
  unfold higherRankTransferExponent TruthMines.Core.GroupTheory.augmentationTransferExponent elemAbelian5FullTailFloor
  have hn3 : n ≠ 3 := by omega
  simp only [hn3, ↓reduceIte]
  have h5_split : 5 ^ (n - 1) = 5 ^ (n - 2) * 5 := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  have h1 : 2 * t * 5 ^ (n - 1) = 5 ^ (n - 2) * (10 * t) := by
    rw [h5_split]; ring
  rcases four_dvd_five_pow_sub_one (n - 2) with ⟨k, hk⟩
  have hpow_ge25 : 25 ≤ 5 ^ (n - 2) := by
    calc 25 = 5 ^ 2 := by decide
      _ ≤ 5 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_ge5 : 5 ≤ 5 ^ (n - 3) := by
    calc 5 = 5 ^ 1 := by decide
      _ ≤ 5 ^ (n - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv4 : (5 ^ (n - 2) - 1) / (5 - 1) = k := by
    change (5 ^ (n - 2) - 1) / 4 = k
    rw [hk, Nat.mul_div_right k (by decide)]
  have hdiv2 : (5 ^ (n - 2) + 1) / 2 = 2 * k + 1 := by
    have h5p : 5 ^ (n - 2) + 1 = 2 * (2 * k + 1) := by omega
    rw [h5p, Nat.mul_div_right _ (by decide)]
  rw [hdiv4, hdiv2]
  omega

/-- Unified strict improvement of `zmod_pow_prod_elemAbelian_full_tail_five` over Mossinghoff–Pinner
Equation (22) paired with Theorem 2.1's floor `elemAbelian5FullTailFloor n` for all `t ≥ 2, n ≥ 3`
(saving `6` at `n = 3` and at least `26` for `n ≥ 4`). -/
theorem mixedElemAbelian5Exponent_lt_eq22 {t n : ℕ} (ht : 2 ≤ t) (hn : 3 ≤ n) :
    higherRankTransferExponent 5 (10 * t) (n - 2) + 6 ≤
      2 * t * 5 ^ (n - 1) + elemAbelian5FullTailFloor n ∧
    higherRankTransferExponent 5 (10 * t) (n - 2) <
      2 * t * 5 ^ (n - 1) + elemAbelian5FullTailFloor n := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have h := mixedElemAbelian5Exponent_n3_lt_eq22 ht
    omega
  · have h := mixedElemAbelian5Exponent_ge4_lt_eq22 (t := t) (n := n) ht (by omega)
    omega

/-! ## Level-2 Cyclotomic Telescoping Rank-2 Bounds for `ℤ_{3^t} × ℤ_3` (`t ≥ 3`) and `ℤ_{25} × ℤ_5` -/

private def zmodFirstCongrAddEquiv {m n : ℕ} (h : m = n) (H : Type*) [AddGroup H] :
    ZMod m × H ≃+ ZMod n × H :=
  h ▸ AddEquiv.refl (ZMod m × H)

/-- Full-tail bound for `ℤ_{3^t} × ℤ_3` (`t ≥ 3`): `3^{6 t - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3)`, improving
Mossinghoff–Pinner Theorem 3.2(i)'s `3^{6 t + 2} ℤ` (`arXiv:2609.21224v1`) by `3` powers of `3` for
every `t ≥ 3`. -/
theorem zmod_pow_prod_zmod_full_tail_three {t : ℕ} (ht : 3 ≤ t) (k : ℤ) :
    ((3 : ℤ) ^ (6 * t - 1) * k) ∈ groupDetSet (ZMod (3 ^ t) × ZMod 3) := by
  obtain ⟨v, _, hdet⟩ := exists_mixed_zmod3_vec ht k
  exact ⟨v, hdet⟩

/-- Order-`81` specialization (`t = 3`): `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)`, improving Mossinghoff–Pinner
Theorem 3.2(i)'s `3^{20} ℤ` by `3` powers of `3` and settling
`ZMod27ProdZ3FullTailImprovementQuestion`. -/
theorem zmod27_prod_zmod3_full_tail (k : ℤ) :
    ((3 : ℤ) ^ 17 * k) ∈ groupDetSet (ZMod 27 × ZMod 3) := by
  obtain ⟨w, hw⟩ := zmod_pow_prod_zmod_full_tail_three (t := 3) le_rfl k
  let e := zmodFirstCongrAddEquiv (show 27 = 3 ^ 3 by decide) (ZMod 3)
  exact ⟨w ∘ e, by rw [(show groupDet (w ∘ e) = groupDet w from det_circulant_comp_addEquiv e w), hw]⟩

/-- Two-level cyclotomic telescoping full-tail bound on `ℤ_{25} × ℤ_5`:
`5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)`, improving `zmod_pow_prod_zmod_full_tail_five` at `t = 2` (`5^{19} ℤ`)
by `3` powers of `5`, improving Mossinghoff–Pinner Theorem 3.2(i)'s `5^{22} ℤ`
(`arXiv:2609.21224v1`) by `6` powers of `5`, and settling
`ZMod25ProdZ5FullTailImprovementQuestion`. -/
theorem zmod25_prod_zmod5_full_tail_sixteen (k : ℤ) :
    ((5 : ℤ) ^ 16 * k) ∈ groupDetSet (ZMod 25 × ZMod 5) := by
  obtain ⟨v, _, hdet⟩ := exists_zmod25_prod_zmod5_telescoping_vec k
  exact ⟨v, hdet⟩

end TruthMines.MixedAbelianGroupDeterminants

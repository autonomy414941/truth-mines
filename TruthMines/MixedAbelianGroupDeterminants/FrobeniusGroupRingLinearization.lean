import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import TruthMines.MixedAbelianGroupDeterminants.MixedQuotientFourierReduction
import TruthMines.VandiverBernoulliGroupDeterminants.PanraksaRank2AdmissibleWitness

/-!
# Frobenius Group-Ring Linearization and Single-Generator Mixed Abelian Witnesses (`p ≥ 5`)

For every prime `p ≥ 5` and every exponent `t ≥ 2`, Michael J. Mossinghoff and Christopher Pinner
(*The integer group determinants for `ℤ_p^n`*, `arXiv:2609.21224v1`, September 2026, Theorem 3.2(i))
established the full-tail bound
`p^{2 t p + 2} ℤ ⊆ S_0(ℤ_{p^t} × ℤ_p)`
by perturbing `X - 1` only along the trivial character of `ℤ_{p^t}`.

This module eliminates up to `p - 3` powers of `p` across **all** primes `p ≥ 5` (both regular and
irregular, with **zero** Bernoulli irregularity penalty `r_p`) and all `t ≥ 2` by combining our
mixed-quotient reduction `groupDet_mixedPullbackVec_eq` with **Frobenius group-ring linearization**
of a **single** base circular unit `g₀ = (1 + X)^{p - 1} - (2^{p - 1} - 1)/p ∈ ℤ[ℤ_p]`:

1. **Exact First `p`-Adic Witt Layer via Lucas + Binomial Absorption**:
   The integer quotient `d₀ = (g₀^p - 1) / p` satisfies for every `1 ≤ r ≤ p - 1`
   `(d₀ r : ZMod p) = 2⁻¹ * (-1)^r * r⁻¹ - c₀`, yielding the three universal mod-`p` power-series
   moments
   `coeff 0 (cycSeries p d₀) = 0`, `coeff 1 (cycSeries p d₀) = 0`,
   `coeff 2 (cycSeries p d₀) = -(8 : ZMod p)⁻¹`.
2. **Frobenius `p^{t - 1}`-Power Linearization in `ℤ[ℤ_p]`**:
   For every `t ≥ 2` and `b ∈ ZMod p` with `e_b = (8 * b^3).val`, the unit power
   `w_{b, t} = (g₀^{e_b})^{p^{t - 1}}` has augmentation `1`, Galois-orbit norm `1`, and exact
   expansion `w_{b, t} = 1 + p^{t - 1} d_{b, t}` with `(d_{b, t} z : ZMod p) = 8 b^3 (d₀ z : ZMod p)`.
3. **Projective-Line Reconstruction Without Irregularity Penalty**:
   * For `p = 5` and all `t ≥ 2`, `g_inf(k) = -Y^{1 - k}` reconstructs `v_{t, k}` on
     `ℤ_{5^t} × ℤ_5` with `∑ v_{t, k} = 5^t * k` and `groupDet v_{t, k} = 5^{10 t - 1} * k` for
     every `k : ℤ` (`exists_mixed_zmod5_vec`), beating Theorem 3.2(i)'s `5^{10 t + 2}` by `3`
     powers of `5` and yielding an augmentation-matched `5^{10 t}` witness at `k = 5`.
   * For every prime `p ≥ 7` (both regular and irregular) and all `t ≥ 2`, the target logarithm
     `L = -3 * logTrunc p (expDivSeries p)` vanishes automatically at every irregular Bernoulli
     index `i ∈ bernoulliIrregularIndices p` (since `B_{2i} ≡ 0 (mod p)`), reconstructing `v_{t, m}`
     on `ℤ_{p^t} × ℤ_p` with `∑ v_{t, m} = p^{t + 1} * m` and
     `groupDet v_{t, m} = p^{2 t p - p + 5} * m` for every `m : ℤ` (`exists_mixed_zmod_ge7_vec`),
     beating Theorem 3.2(i)'s `p^{2 t p + 2}` by `p - 3 ≥ 4` powers of `p`.
-/

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open scoped BigOperators
open Finset Polynomial PowerSeries TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Commutative Group-Ring Wrapper `CycGroupRing p` and Frobenius Linearization -/

/-- Wrapper equipping `(ZMod p → ℤ)` with its `CommRing` structure under cyclic convolution
`cycMul` and identity `cycOne`. -/
structure CycGroupRing (p : ℕ) where
  fn : ZMod p → ℤ

namespace CycGroupRing

@[ext]
theorem ext {p : ℕ} {a b : CycGroupRing p} (h : ∀ z : ZMod p, a.fn z = b.fn z) : a = b := by
  cases a; cases b; simp only [mk.injEq]; funext z; exact h z

instance {p : ℕ} : Zero (CycGroupRing p) := ⟨⟨fun _ => 0⟩⟩
instance {p : ℕ} [NeZero p] : One (CycGroupRing p) := ⟨⟨cycOne⟩⟩
instance {p : ℕ} : Add (CycGroupRing p) := ⟨fun a b => ⟨fun z => a.fn z + b.fn z⟩⟩
instance {p : ℕ} : Neg (CycGroupRing p) := ⟨fun a => ⟨fun z => -a.fn z⟩⟩
instance {p : ℕ} : Sub (CycGroupRing p) := ⟨fun a b => ⟨fun z => a.fn z - b.fn z⟩⟩
instance {p : ℕ} [NeZero p] : Mul (CycGroupRing p) := ⟨fun a b => ⟨cycMul a.fn b.fn⟩⟩

@[simp] theorem zero_fn {p : ℕ} (z : ZMod p) : (0 : CycGroupRing p).fn z = 0 := rfl
@[simp] theorem one_fn {p : ℕ} [NeZero p] (z : ZMod p) :
    (1 : CycGroupRing p).fn z = cycOne z := rfl
@[simp] theorem add_fn {p : ℕ} (a b : CycGroupRing p) (z : ZMod p) :
    (a + b).fn z = a.fn z + b.fn z := rfl
@[simp] theorem neg_fn {p : ℕ} (a : CycGroupRing p) (z : ZMod p) :
    (-a).fn z = -a.fn z := rfl
@[simp] theorem sub_fn {p : ℕ} (a b : CycGroupRing p) (z : ZMod p) :
    (a - b).fn z = a.fn z - b.fn z := rfl
@[simp] theorem mul_fn {p : ℕ} [NeZero p] (a b : CycGroupRing p) (z : ZMod p) :
    (a * b).fn z = cycMul a.fn b.fn z := rfl

private theorem cycMul_comm {p : ℕ} [NeZero p] (u v : ZMod p → ℤ) :
    cycMul u v = cycMul v u := by
  funext t
  unfold cycMul
  refine Fintype.sum_equiv (Equiv.subLeft t)
    (fun x => u x * v (t - x)) (fun y => v y * u (t - y)) fun x => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

instance {p : ℕ} [NeZero p] : CommRing (CycGroupRing p) where
  add_assoc a b c := by ext z; simp [add_assoc]
  zero_add a := by ext z; simp
  add_zero a := by ext z; simp
  nsmul := nsmulRec
  sub_eq_add_neg a b := by ext z; simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext z; simp
  add_comm a b := by ext z; simp [add_comm]
  left_distrib a b c := by
    ext t
    simp only [mul_fn, add_fn, cycMul, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext t
    simp only [mul_fn, add_fn, cycMul, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext t; simp [cycMul]
  mul_zero a := by ext t; simp [cycMul]
  mul_assoc a b c := by
    ext t
    change cycMul (cycMul a.fn b.fn) c.fn t = cycMul a.fn (cycMul b.fn c.fn) t
    rw [cycMul_assoc]
  one_mul a := by
    ext t
    rw [mul_fn, show (1 : CycGroupRing p).fn = cycOne from rfl, cycMul_comm, cycMul_one]
  mul_one a := by
    ext t
    rw [mul_fn, show (1 : CycGroupRing p).fn = cycOne from rfl, cycMul_one]
  mul_comm a b := by
    ext t
    simp only [mul_fn, cycMul_comm]

@[simp]
theorem pow_fn {p : ℕ} [NeZero p] (a : CycGroupRing p) :
    ∀ m : ℕ, (a ^ m).fn = cycPow a.fn m
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ, cycPow]
    funext z
    rw [mul_fn, pow_fn a m]

@[simp]
theorem sum_fn {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → CycGroupRing p)
    (z : ZMod p) :
    (∑ i ∈ s, f i).fn z = ∑ i ∈ s, (f i).fn z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp]
theorem natCast_fn {p : ℕ} [NeZero p] :
    ∀ (n : ℕ) (z : ZMod p), ((n : CycGroupRing p)).fn z = (n : ℤ) * cycOne z
  | 0, _ => by simp
  | n + 1, z => by
    rw [Nat.cast_succ, add_fn, natCast_fn n z, one_fn, Nat.cast_succ]
    ring

@[simp]
theorem intCast_fn {p : ℕ} [NeZero p] (n : ℤ) (z : ZMod p) :
    ((n : CycGroupRing p)).fn z = n * cycOne z := by
  cases n with
  | ofNat k =>
    simp
  | negSucc k =>
    rw [Int.cast_negSucc, neg_fn, natCast_fn (k + 1) z, Int.negSucc_eq]
    push_cast
    ring

@[simp]
theorem intCast_mul_fn {p : ℕ} [NeZero p] (n : ℤ) (a : CycGroupRing p) (z : ZMod p) :
    (((n : CycGroupRing p)) * a).fn z = n * a.fn z := by
  rw [mul_fn]
  unfold cycMul
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp [intCast_fn, cycOne]
  · intro x _ hx0
    simp [intCast_fn, cycOne, hx0]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))

/-- Frobenius `p`-th power congruence step in `CycGroupRing p`: for any odd prime `p ≥ 3` and
`m ≥ 1`, `(1 + p^m * d)^p = 1 + p^{m + 1} * d'` with `d' ≡ d (mod p)` pointwise. -/
theorem frobenius_pow_step {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) (d : CycGroupRing p) :
    ∃ d' : CycGroupRing p,
      (1 + (((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ p =
        1 + (((p : ℤ) ^ (m + 1) : ℤ) : CycGroupRing p) * d' ∧
      ∀ z : ZMod p, (d'.fn z : ZMod p) = (d.fn z : ZMod p) := by
  have hexp : (1 + (((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ p =
      ∑ k ∈ Finset.range (p + 1),
        (((p.choose k : ℕ) : ℤ) : CycGroupRing p) *
          ((((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [one_pow, mul_one, mul_comm]
  have hsplit_range : Finset.range (p + 1) =
      insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit_range, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hexp
  have hk0 : (((p.choose 0 : ℕ) : ℤ) : CycGroupRing p) *
      ((((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ 0 = 1 := by simp
  have hk1 : (((p.choose 1 : ℕ) : ℤ) : CycGroupRing p) *
      ((((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ 1 =
      (((p : ℤ) ^ (m + 1) : ℤ) : CycGroupRing p) * d := by
    rw [Nat.choose_one_right, pow_one, ← mul_assoc, ← Int.cast_mul, pow_succ']
  have htail : ∀ k ∈ Finset.Ico 2 (p + 1), ∃ rk : CycGroupRing p,
      (((p.choose k : ℕ) : ℤ) : CycGroupRing p) *
        ((((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ k =
        (((p : ℤ) ^ (m + 2) : ℤ) : CycGroupRing p) * rk := by
    intro k hk
    have hk_in := Finset.mem_Ico.mp hk
    have hpow_term : ((((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ k =
        (((p : ℤ) ^ (m * k) : ℤ) : CycGroupRing p) * d ^ k := by
      rw [mul_pow, ← Int.cast_pow, ← pow_mul]
    rw [hpow_term]
    by_cases hkp : k = p
    · rw [hkp]
      have hge : m + 2 ≤ m * p := by
        have h1 : 2 ≤ (p - 1) * m := by
          calc
            2 = 2 * 1 := by ring
            _ ≤ (p - 1) * m := Nat.mul_le_mul (by omega) hm
        have h2 : m + (p - 1) * m = m * p := by
          calc
            m + (p - 1) * m = (1 + (p - 1)) * m := by ring
            _ = p * m := by rw [show 1 + (p - 1) = p by omega]
            _ = m * p := mul_comm p m
        omega
      refine ⟨(((p : ℤ) ^ (m * p - (m + 2)) : ℤ) : CycGroupRing p) * d ^ p, ?_⟩
      rw [Nat.choose_self, Nat.cast_one, Int.cast_one, one_mul, ← mul_assoc, ← Int.cast_mul,
        ← pow_add, Nat.add_sub_of_le hge]
    · have hk_lt : k < p := by omega
      obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp (by omega) hk_lt
      have hge : m + 2 ≤ 1 + m * k := by
        have h2m : 2 * m ≤ m * k := by
          rw [mul_comm 2 m]
          exact Nat.mul_le_mul_left m (by omega)
        omega
      refine ⟨((c : ℤ) : CycGroupRing p) *
        ((((p : ℤ) ^ (1 + m * k - (m + 2)) : ℤ) : CycGroupRing p) * d ^ k), ?_⟩
      have hcoeff : (((p.choose k : ℕ) : ℤ) * (p : ℤ) ^ (m * k)) =
          (p : ℤ) ^ (m + 2) * ((c : ℤ) * (p : ℤ) ^ (1 + m * k - (m + 2))) := by
        rw [hc, Nat.cast_mul]
        calc
          ((p : ℤ) * (c : ℤ)) * (p : ℤ) ^ (m * k)
            = ((p : ℤ) ^ 1 * (p : ℤ) ^ (m * k)) * (c : ℤ) := by rw [pow_one]; ring
          _ = (p : ℤ) ^ (1 + m * k) * (c : ℤ) := by rw [← pow_add]
          _ = ((p : ℤ) ^ (m + 2) * (p : ℤ) ^ (1 + m * k - (m + 2))) * (c : ℤ) := by
              rw [← pow_add, Nat.add_sub_of_le hge]
          _ = (p : ℤ) ^ (m + 2) * ((c : ℤ) * (p : ℤ) ^ (1 + m * k - (m + 2))) := by ring
      rw [← mul_assoc, ← Int.cast_mul, hcoeff, Int.cast_mul, Int.cast_mul]
      ring
  choose r_fn hr_fn using htail
  let R_sum : CycGroupRing p :=
    ∑ k ∈ Finset.Ico 2 (p + 1),
      if hk : k ∈ Finset.Ico 2 (p + 1) then r_fn k hk else 0
  have hsum_eq : (∑ k ∈ Finset.Ico 2 (p + 1),
      (((p.choose k : ℕ) : ℤ) : CycGroupRing p) *
        ((((p : ℤ) ^ m : ℤ) : CycGroupRing p) * d) ^ k) =
      (((p : ℤ) ^ (m + 2) : ℤ) : CycGroupRing p) * R_sum := by
    dsimp only [R_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hk, ↓reduceDIte]
    exact hr_fn k hk
  let d' : CycGroupRing p := d + ((p : ℤ) : CycGroupRing p) * R_sum
  refine ⟨d', ?_, ?_⟩
  · rw [hk0, hk1, hsum_eq] at hexp
    rw [hexp]
    dsimp only [d']
    have hp_split : (((p : ℤ) ^ (m + 2) : ℤ) : CycGroupRing p) =
        (((p : ℤ) ^ (m + 1) : ℤ) : CycGroupRing p) * ((p : ℤ) : CycGroupRing p) := by
      rw [← Int.cast_mul, pow_succ]
    rw [hp_split]
    ring
  · intro z
    dsimp only [d']
    rw [add_fn, intCast_mul_fn, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]

/-- Iterating `frobenius_pow_step` `s` times from `1 + p * d₀`. -/
theorem frobenius_pow_iter {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 3 ≤ p)
    (d₀ : CycGroupRing p) :
    ∀ s : ℕ, ∃ ds : CycGroupRing p,
      (1 + ((p : ℤ) : CycGroupRing p) * d₀) ^ (p ^ s) =
        1 + (((p : ℤ) ^ (s + 1) : ℤ) : CycGroupRing p) * ds ∧
      ∀ z : ZMod p, (ds.fn z : ZMod p) = (d₀.fn z : ZMod p)
  | 0 => ⟨d₀, by simp, fun _ => rfl⟩
  | s + 1 => by
    obtain ⟨ds, hds_eq, hds_mod⟩ := frobenius_pow_iter hp hp_odd d₀ s
    obtain ⟨ds', hds'_eq, hds'_mod⟩ := frobenius_pow_step hp hp_odd (Nat.succ_pos s) ds
    refine ⟨ds', ?_, fun z => (hds'_mod z).trans (hds_mod z)⟩
    rw [pow_succ, pow_mul, hds_eq, hds'_eq]

/-- Linearization of `(1 + p^{t - 1} * d)^e` for `t ≥ 2`. -/
theorem linearize_pow_exp {p : ℕ} [NeZero p] {t : ℕ} (ht : 2 ≤ t)
    (d : CycGroupRing p) :
    ∀ e : ℕ, ∃ de : CycGroupRing p,
      (1 + (((p : ℤ) ^ (t - 1) : ℤ) : CycGroupRing p) * d) ^ e =
        1 + (((p : ℤ) ^ (t - 1) : ℤ) : CycGroupRing p) * de ∧
      ∀ z : ZMod p, (de.fn z : ZMod p) = (e : ZMod p) * (d.fn z : ZMod p)
  | 0 => ⟨0, by simp, fun _ => by simp⟩
  | e + 1 => by
    obtain ⟨de, hde_eq, hde_mod⟩ := linearize_pow_exp ht d e
    let de' : CycGroupRing p :=
      de + d + (((p : ℤ) ^ (t - 1) : ℤ) : CycGroupRing p) * (de * d)
    refine ⟨de', ?_, ?_⟩
    · rw [pow_succ, hde_eq]
      dsimp only [de']
      ring
    · intro z
      have hpt1_mod : ((((p : ℤ) ^ (t - 1) : ℤ)) : ZMod p) = 0 := by
        rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_pow (by omega)]
      dsimp only [de']
      rw [add_fn, add_fn, intCast_mul_fn, Int.cast_add, Int.cast_add, Int.cast_mul,
        hpt1_mod, zero_mul, add_zero, hde_mod z, Nat.cast_succ]
      ring

end CycGroupRing

/-! ## Single-Generator Base Circular Unit `baseSlopeUnit p` and Mod-`p` Witt Moments -/

/-- Fermat quotient `(2^{p - 1} - 1) / p` in `ℤ`. -/
def fermatQuot2 (p : ℕ) : ℤ :=
  ((2 : ℤ) ^ (p - 1) - 1) / (p : ℤ)

/-- Single-generator base circular unit `g₀(z) = (1 + X)^{p - 1}(z) - (2^{p - 1} - 1)/p`
in `ℤ[ℤ_p]` with augmentation `1` and cyclotomic Galois-orbit norm `1`. -/
def baseSlopeUnit (p : ℕ) [NeZero p] : ZMod p → ℤ :=
  fun z => cycPow (cycUnitGen 2) (p - 1) z - fermatQuot2 p

private theorem mul_fermatQuot2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) * fermatQuot2 p = (2 : ℤ) ^ (p - 1) - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne
  have hcast0 : ((((2 : ℤ) ^ (p - 1) - 1 : ℤ)) : ZMod p) = 0 := by
    push_cast; rw [hflt, sub_self]
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast0)

private theorem cycUnitGen2_eq_one_add_delta1 {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) :
    ∀ z : ZMod p, cycUnitGen (p := p) 2 z = cycOne z + cycDelta 1 z := by
  intro z
  have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hv1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  unfold cycUnitGen cycOne cycDelta
  by_cases hz0 : z = 0
  · subst hz0; simp [h01]
  · by_cases hz1 : z = 1
    · subst hz1; simp [h01.symm, hv1]
    · have hval_ge2 : ¬ (z.val < 2) := by
        intro hlt
        have hcases : z.val = 0 ∨ z.val = 1 := by omega
        rcases hcases with hv | hv
        · exact hz0 ((ZMod.val_eq_zero z).mp hv)
        · exact hz1 (ZMod.val_injective p (hv.trans hv1.symm))
      simp [hz0, hz1, hval_ge2]

theorem cycAug_baseSlopeUnit {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    cycAug (baseSlopeUnit p) = 1 := by
  have haug_u2 : cycAug (cycUnitGen (p := p) 2) = 2 := by
    unfold cycAug
    simp_rw [cycUnitGen2_eq_one_add_delta1 hp5]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ z : ZMod p, cycOne z = 1 := cycAug_one
    have h2 : ∑ z : ZMod p, cycDelta (1 : ZMod p) z = 1 := by
      unfold cycDelta; simp
    omega
  unfold cycAug baseSlopeUnit
  rw [Finset.sum_sub_distrib, show (∑ z : ZMod p, cycPow (cycUnitGen 2) (p - 1) z) =
      cycAug (cycPow (cycUnitGen 2) (p - 1)) from rfl,
    cycAug_pow, haug_u2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_fermatQuot2 hp hp5]
  ring

theorem prod_cycEval_baseSlopeUnit {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (∏ c ∈ Finset.univ.erase (0 : ZMod p), cycEval ζ c (baseSlopeUnit p)) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
      cycEval ζ c (baseSlopeUnit p) = (cycEval ζ c (cycUnitGen 2)) ^ (p - 1) := by
    intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    have hzero_sum : (∑ z : ZMod p, ζ ^ (c * z).val) = 0 := by
      let ec : ZMod p ≃ ZMod p :=
        { toFun := fun z => c * z
          invFun := fun z => c⁻¹ * z
          left_inv := fun z => inv_mul_cancel_left₀ hc0 z
          right_inv := fun z => mul_inv_cancel_left₀ hc0 z }
      rw [Fintype.sum_equiv ec (fun z => ζ ^ (c * z).val) (fun w => ζ ^ w.val) (fun _ => rfl)]
      exact sum_zmod_pow_primitiveRoot_eq_zero hp hζ
    have hpow_eval := cycEval_pow hζ.pow_eq_one c (cycUnitGen (p := p) 2) (p - 1)
    unfold cycEval at hpow_eval
    unfold cycEval baseSlopeUnit
    simp_rw [Int.cast_sub, sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero_sum, mul_zero, sub_zero]
    exact hpow_eval
  rw [Finset.prod_congr rfl hterm, Finset.prod_pow,
    prod_cycEval_unitGen hp hζ (by omega) (by omega), one_pow]

/-- Exact binomial expansion of `(1 + X)^N` in `ℤ[ℤ_p]`. -/
private theorem cycPow_unitGen2_eq_sum_choose {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) :
    ∀ (N : ℕ) (z : ZMod p),
      cycPow (cycUnitGen 2) N z =
        ∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ => ((m : ℕ) : ZMod p) = z),
          ((N.choose m : ℕ) : ℤ)
  | 0, z => by
    rw [cycPow]
    dsimp only [cycOne]
    rw [Nat.zero_add, Finset.range_one, Finset.sum_filter, Finset.sum_singleton]
    by_cases hz : z = 0
    · subst hz; simp
    · have hne : (0 : ZMod p) ≠ z := Ne.symm hz
      simp [hz, hne]
  | N + 1, z => by
    have hstep : cycPow (cycUnitGen 2) (N + 1) z =
        cycPow (cycUnitGen 2) N z + cycPow (cycUnitGen 2) N (z - 1) := by
      rw [cycPow]
      unfold cycMul
      simp_rw [cycUnitGen2_eq_one_add_delta1 hp5, mul_add]
      rw [Finset.sum_add_distrib]
      have h0 : (∑ x : ZMod p, cycPow (cycUnitGen 2) N x * cycOne (z - x)) =
          cycPow (cycUnitGen 2) N z := by
        change cycMul (cycPow (cycUnitGen 2) N) cycOne z = _
        rw [cycMul_one]
      have h1 : (∑ x : ZMod p, cycPow (cycUnitGen 2) N x * cycDelta 1 (z - x)) =
          cycPow (cycUnitGen 2) N (z - 1) := by
        unfold cycDelta
        rw [Finset.sum_eq_single (z - 1)]
        · simp
        · intro x _ hx
          have hne : z - x ≠ 1 := fun h => hx (by linear_combination -h)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h0, h1]
    rw [hstep, cycPow_unitGen2_eq_sum_choose hp5 N z,
      cycPow_unitGen2_eq_sum_choose hp5 N (z - 1)]
    simp_rw [Finset.sum_filter]
    have hsum1 : (∑ m ∈ Finset.range (N + 1),
        if ((m : ℕ) : ZMod p) = z then ((N.choose m : ℕ) : ℤ) else 0) =
        ∑ m ∈ Finset.range (N + 2),
          if ((m : ℕ) : ZMod p) = z then ((N.choose m : ℕ) : ℤ) else 0 := by
      conv_rhs => rw [show N + 2 = (N + 1) + 1 by omega, Finset.sum_range_succ]
      simp only [Nat.choose_succ_self, Nat.cast_zero, ite_self, add_zero]
    have hsum2 : (∑ m ∈ Finset.range (N + 1),
        if (m : ZMod p) = z - 1 then ((N.choose m : ℕ) : ℤ) else 0) =
        ∑ k ∈ Finset.Ico 1 (N + 2),
          if (k : ZMod p) = z then ((N.choose (k - 1) : ℕ) : ℤ) else 0 := by
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        have := Finset.mem_range.mp hm
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m₁ _ m₂ _ h; omega
      · intro k hk
        have := Finset.mem_Ico.mp hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _
        have hcond : ((m : ZMod p) = z - 1) ↔ (((m + 1 : ℕ) : ZMod p) = z) := by
          rw [Nat.cast_succ]
          constructor
          · intro h; rw [h, sub_add_cancel]
          · intro h; rw [← h, add_sub_cancel_right]
        simp [hcond]
    have hsplit_r : Finset.range (N + 2) = insert 0 (Finset.Ico 1 (N + 2)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsum1, hsum2, hsplit_r, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0_eq : (if ((0 : ℕ) : ZMod p) = z then ((N.choose 0 : ℕ) : ℤ) else 0) =
        (if ((0 : ℕ) : ZMod p) = z then (((N + 1).choose 0 : ℕ) : ℤ) else 0) := by simp
    rw [h0_eq, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    by_cases hkz : (((j + 1 : ℕ) : ZMod p)) = z
    · simp only [hkz, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ', Nat.cast_add, add_comm]
    · simp only [hkz, ↓reduceIte, add_zero]

/-- Lucas + binomial absorption formula for `(p * (p - 1)).choose (p * j + r)` (`0 ≤ j < p - 1`,
`1 ≤ r < p`). -/
private theorem choose_p_mul_sub_one_div_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {j : ℕ} (hj : j < p - 1) :
    ∀ {r : ℕ}, 1 ≤ r → r < p →
      p ∣ (p * (p - 1)).choose (p * j + r) ∧
      ((((p * (p - 1)).choose (p * j + r) / p : ℕ)) : ZMod p) =
        (((p - 2).choose j : ℕ) : ZMod p) * (-1 : ZMod p) ^ r * ((r : ZMod p))⁻¹ := by
  have hp : p.Prime := Fact.out
  intro r hr_lo
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  clear hr_lo
  induction d with
  | zero =>
    intro _
    have hn_eq : (p * (p - 2) + (p - 1)) + 1 = p * (p - 1) := by
      calc
        (p * (p - 2) + (p - 1)) + 1 = p * (p - 2) + p * 1 := by omega
        _ = p * (p - 2 + 1) := (Nat.mul_add p (p - 2) 1).symm
        _ = p * (p - 1) := by rw [show p - 2 + 1 = p - 1 by omega]
    have habs := Nat.add_one_mul_choose_eq (p * (p - 2) + (p - 1)) (p * j)
    rw [hn_eq] at habs
    have hcop : Nat.Coprime p (p * j + 1) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p j)).mp hdvd
      exact hp.not_dvd_one h1
    have hdvd_rhs : p ∣ (p * (p - 1)).choose (p * j + 1) * (p * j + 1) := by
      rw [← habs]
      exact ⟨(p - 1) * (p * (p - 2) + (p - 1)).choose (p * j), by ring⟩
    have hdvd : p ∣ (p * (p - 1)).choose (p * j + 1) :=
      hcop.dvd_of_dvd_mul_right hdvd_rhs
    refine ⟨hdvd, ?_⟩
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ, Nat.mul_div_right Q hp.pos]
    have hQ_eq : Q * (p * j + 1) = (p - 1) * (p * (p - 2) + (p - 1)).choose (p * j) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (Q * (p * j + 1)) = (p * Q) * (p * j + 1) := by ring
        _ = (p * (p - 1)).choose (p * j + 1) * (p * j + 1) := by rw [← hQ]
        _ = (p * (p - 1)) * (p * (p - 2) + (p - 1)).choose (p * j) := habs.symm
        _ = p * ((p - 1) * (p * (p - 2) + (p - 1)).choose (p * j)) := by ring
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := p * (p - 2) + (p - 1)) (k := p * j) (p := p)
    have hn_mod : (p * (p - 2) + (p - 1)) % p = p - 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hn_div : (p * (p - 2) + (p - 1)) / p = p - 2 := by
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hk_mod : (p * j) % p = 0 := Nat.mul_mod_right p j
    have hk_div : (p * j) / p = j := Nat.mul_div_right j hp.pos
    rw [hn_mod, hn_div, hk_mod, hk_div, Nat.choose_zero_right, one_mul] at hlucas
    have hchoose_zmod :
        ((((p * (p - 2) + (p - 1)).choose (p * j) : ℕ)) : ZMod p) =
          (((p - 2).choose j : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr hlucas
    have hQ_zmod := congrArg (Nat.cast : ℕ → ZMod p) hQ_eq
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul, zero_add,
      Nat.cast_one, mul_one, hchoose_zmod] at hQ_zmod
    have hp1_zmod : (((p - 1 : ℕ) : ZMod p)) = -1 := by
      rw [Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hp1_zmod] at hQ_zmod
    rw [hQ_zmod]
    simp
  | succ d ih =>
    intro hd_lt
    obtain ⟨hdvd_prev, hmod_prev⟩ := ih (by omega)
    obtain ⟨Q_prev, hQ_prev⟩ := hdvd_prev
    have hstep := Nat.choose_succ_right_eq (p * (p - 1)) (p * j + (d + 1))
    have hcop : Nat.Coprime p (p * j + (d + 1) + 1) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have h1 : p ∣ (d + 2) := by
        have hrw : p * j + (d + 1) + 1 = p * j + (d + 2) := by omega
        rw [hrw] at hdvd
        exact (Nat.dvd_add_right (dvd_mul_right p j)).mp hdvd
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hdvd_rhs : p ∣ (p * (p - 1)).choose (p * j + (d + 1) + 1) * (p * j + (d + 1) + 1) := by
      rw [hstep, hQ_prev]
      exact ⟨Q_prev * (p * (p - 1) - (p * j + (d + 1))), by ring⟩
    have hdvd_next : p ∣ (p * (p - 1)).choose (p * j + (d + 1) + 1) :=
      hcop.dvd_of_dvd_mul_right hdvd_rhs
    refine ⟨hdvd_next, ?_⟩
    obtain ⟨Q_next, hQ_next⟩ := hdvd_next
    rw [show p * j + (d + 1 + 1) = p * j + (d + 1) + 1 by omega,
      hQ_next, Nat.mul_div_right Q_next hp.pos]
    rw [hQ_prev, Nat.mul_div_right Q_prev hp.pos] at hmod_prev
    have hQ_eq : Q_next * (p * j + (d + 1) + 1) =
        Q_prev * (p * (p - 1) - (p * j + (d + 1))) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (Q_next * (p * j + (d + 1) + 1))
          = (p * Q_next) * (p * j + (d + 1) + 1) := by ring
        _ = (p * (p - 1)).choose (p * j + (d + 1) + 1) * (p * j + (d + 1) + 1) := by
            rw [← hQ_next]
        _ = (p * (p - 1)).choose (p * j + (d + 1)) * (p * (p - 1) - (p * j + (d + 1))) := hstep
        _ = p * (Q_prev * (p * (p - 1) - (p * j + (d + 1)))) := by rw [hQ_prev]; ring
    have hle_sub : p * j + (d + 1) ≤ p * (p - 1) := by
      calc
        p * j + (d + 1) ≤ p * j + p := Nat.add_le_add_left (by omega) _
        _ = p * (j + 1) := by ring
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hj)
    have hQ_zmod := congrArg (Nat.cast : ℕ → ZMod p) hQ_eq
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_sub] at hQ_zmod
    have hL_simpl : (((p * j + (d + 1) + 1 : ℕ) : ZMod p)) = (((d + 1 + 1 : ℕ) : ZMod p)) := by
      rw [show p * j + (d + 1) + 1 = p * j + (d + 1 + 1) by omega, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, zero_add]
    have hR_simpl : (((p * (p - 1) : ℕ) : ZMod p)) - (((p * j + (d + 1) : ℕ) : ZMod p)) =
        -(((d + 1 : ℕ) : ZMod p)) := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hL_simpl, hR_simpl] at hQ_zmod
    have hd2_ne : (((d + 1 + 1 : ℕ) : ZMod p)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
    have hd1_ne : (((d + 1 : ℕ) : ZMod p)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
    apply mul_right_cancel₀ hd2_ne
    rw [hQ_zmod, hmod_prev, pow_succ (-1 : ZMod p) (d + 1)]
    calc
      ((((p - 2).choose j : ℕ) : ZMod p) * (-1 : ZMod p) ^ (d + 1) *
          (((d + 1 : ℕ) : ZMod p))⁻¹) * -(((d + 1 : ℕ) : ZMod p))
        = ((((p - 2).choose j : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (d + 1) * -1)) *
            ((((d + 1 : ℕ) : ZMod p))⁻¹ * (((d + 1 : ℕ) : ZMod p))) := by ring
      _ = ((((p - 2).choose j : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (d + 1) * -1)) * 1 := by
            rw [inv_mul_cancel₀ hd1_ne]
      _ = ((((p - 2).choose j : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (d + 1) * -1) *
            (((d + 1 + 1 : ℕ) : ZMod p))⁻¹) * (((d + 1 + 1 : ℕ) : ZMod p)) := by
            rw [inv_mul_cancel_right₀ hd2_ne]; ring

/-- First `p`-adic Witt quotient `d₀ = (g₀^p - 1) / p` in `ℤ[ℤ_p]`. -/
def baseSlopeDeriv (p : ℕ) [NeZero p] : ZMod p → ℤ :=
  fun z => (cycPow (baseSlopeUnit p) p z - cycOne z) / (p : ℤ)

/-- Exact identity `cycPow (baseSlopeUnit p) p = cycOne + p * baseSlopeDeriv p` and the three
universal mod-`p` power-series moments of `baseSlopeDeriv p` for every prime `p ≥ 5`. -/
theorem baseSlopeDeriv_spec {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    (∀ z : ZMod p,
      cycPow (baseSlopeUnit p) p z = cycOne z + (p : ℤ) * baseSlopeDeriv p z) ∧
    PowerSeries.coeff 0 (cycSeries p (baseSlopeDeriv p)) = 0 ∧
    PowerSeries.coeff 1 (cycSeries p (baseSlopeDeriv p)) = 0 ∧
    PowerSeries.coeff 2 (cycSeries p (baseSlopeDeriv p)) = -(8 : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro _
  let constElem : ℤ → CycGroupRing p := fun c => ⟨fun _ => c⟩
  have hmul_const : ∀ (a : CycGroupRing p) (c : ℤ),
      a * constElem c = constElem (cycAug a.fn * c) := by
    intro a c
    ext z
    rw [CycGroupRing.mul_fn]
    unfold cycMul cycAug
    dsimp only [constElem]
    rw [← Finset.sum_mul]
  let A : CycGroupRing p := ⟨cycPow (cycUnitGen 2) (p - 1)⟩
  have hsub_pow : ∀ m : ℕ, ∃ Cm : ℤ,
      (A - constElem (fermatQuot2 p)) ^ m = A ^ m - constElem Cm := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ?_⟩
      ext z; simp [constElem]
    | succ m ih =>
      rcases ih with ⟨Cm, hCm⟩
      refine ⟨cycAug (A ^ m).fn * fermatQuot2 p + Cm * cycAug A.fn -
        Cm * ((p : ℤ) * fermatQuot2 p), ?_⟩
      have h1 : (A ^ m) * constElem (fermatQuot2 p) =
          constElem (cycAug (A ^ m).fn * fermatQuot2 p) := hmul_const (A ^ m) _
      have h2 : constElem Cm * A = constElem (cycAug A.fn * Cm) := by
        rw [mul_comm, hmul_const]
      have h3 : constElem Cm * constElem (fermatQuot2 p) =
          constElem ((p : ℤ) * Cm * fermatQuot2 p) := by
        rw [hmul_const]
        congr 1
        unfold cycAug
        dsimp only [constElem]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [pow_succ, hCm]
      have hexp : (A ^ m - constElem Cm) * (A - constElem (fermatQuot2 p)) =
          A ^ (m + 1) - (A ^ m * constElem (fermatQuot2 p) +
            constElem Cm * A - constElem Cm * constElem (fermatQuot2 p)) := by
        rw [pow_succ]; ring
      rw [hexp, h1, h2, h3]
      ext z
      dsimp only [constElem, CycGroupRing.sub_fn, CycGroupRing.add_fn]
      ring
  obtain ⟨Cp, hCp_eq⟩ := hsub_pow p
  have hg0_elem : (⟨baseSlopeUnit p⟩ : CycGroupRing p) = A - constElem (fermatQuot2 p) := by
    ext z; rfl
  have hAp_fn : (A ^ p).fn = cycPow (cycUnitGen 2) (p * (p - 1)) := by
    rw [CycGroupRing.pow_fn]
    dsimp only [A]
    rw [← cycPow_mul, mul_comm]
  have hg0_pow_eq : ∀ z : ZMod p,
      cycPow (baseSlopeUnit p) p z =
        cycPow (cycUnitGen 2) (p * (p - 1)) z - Cp := by
    intro z
    have h := congrArg (fun x => x.fn z) (hg0_elem ▸ hCp_eq)
    rw [CycGroupRing.pow_fn, CycGroupRing.sub_fn, hAp_fn] at h
    exact h
  have haug_u2 : cycAug (cycUnitGen (p := p) 2) = 2 := by
    unfold cycAug
    simp_rw [cycUnitGen2_eq_one_add_delta1 hp5]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ z : ZMod p, cycOne z = 1 := cycAug_one
    have h2 : ∑ z : ZMod p, cycDelta (1 : ZMod p) z = 1 := by unfold cycDelta; simp
    omega
  have hp_mul_Cp : (p : ℤ) * Cp = (2 : ℤ) ^ (p * (p - 1)) - 1 := by
    have hsum := congrArg (fun f : ZMod p → ℤ => ∑ z : ZMod p, f z)
      (funext hg0_pow_eq)
    rw [show (∑ z : ZMod p, cycPow (baseSlopeUnit p) p z) =
        cycAug (cycPow (baseSlopeUnit p) p) from rfl,
      cycAug_pow, cycAug_baseSlopeUnit hp hp5, one_pow,
      Finset.sum_sub_distrib,
      show (∑ z : ZMod p, cycPow (cycUnitGen 2) (p * (p - 1)) z) =
        cycAug (cycPow (cycUnitGen 2) (p * (p - 1))) from rfl,
      cycAug_pow, haug_u2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      at hsum
    linarith
  have hdvd_Cp : (p : ℤ) ∣ Cp := by
    have h2_eq : (2 : ℤ) ^ (p - 1) = 1 + (p : ℤ) * fermatQuot2 p := by
      linarith [mul_fermatQuot2 hp hp5]
    have hpow_p : (2 : ℤ) ^ (p * (p - 1)) - 1 =
        ((p : ℤ) * fermatQuot2 p + 1) ^ p - 1 := by
      rw [mul_comm p (p - 1), pow_mul, h2_eq, add_comm]
    have hp2_dvd : (p : ℤ) ^ 2 ∣ ((p : ℤ) * fermatQuot2 p + 1) ^ p - 1 := by
      rw [add_pow]
      have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        add_sub_cancel_left]
      refine Finset.dvd_sum fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
      by_cases hk1 : k = 1
      · subst hk1
        rw [pow_one, Nat.choose_one_right]
        exact ⟨fermatQuot2 p, by ring⟩
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨r, rfl⟩ : ∃ r, k = 2 + r := ⟨k - 2, by omega⟩
        rw [mul_pow, pow_add (p : ℤ) 2 r]
        exact ⟨(p : ℤ) ^ r * (fermatQuot2 p) ^ (2 + r) * ((p.choose (2 + r) : ℕ) : ℤ), by ring⟩
    rw [← hpow_p, ← hp_mul_Cp, sq] at hp2_dvd
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rcases hp2_dvd with ⟨c, hc⟩
    refine ⟨c, mul_left_cancel₀ hp_ne ?_⟩
    linarith
  obtain ⟨c₀_int, hc₀_int⟩ := hdvd_Cp
  have hAp_nonzero : ∀ z : ZMod p, z ≠ 0 →
      cycPow (cycUnitGen 2) (p * (p - 1)) z =
        ∑ j ∈ Finset.range (p - 1), (((p * (p - 1)).choose (p * j + z.val) : ℕ) : ℤ) := by
    intro z hz0
    have hz_pos : 1 ≤ z.val :=
      Nat.pos_of_ne_zero fun hv => hz0 ((ZMod.val_eq_zero z).mp hv)
    have hz_lt : z.val < p := ZMod.val_lt z
    rw [cycPow_unitGen2_eq_sum_choose hp5 (p * (p - 1)) z]
    symm
    refine Finset.sum_bij (fun (j : ℕ) _ => p * j + z.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hj_lt : j < p - 1 := Finset.mem_range.mp hj
      have hm_lt : p * j + z.val < p * (p - 1) + 1 := by
        calc
          p * j + z.val < p * j + p := Nat.add_lt_add_left hz_lt _
          _ = p * (j + 1) := by ring
          _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hj_lt)
          _ < p * (p - 1) + 1 := Nat.lt_succ_self _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        ZMod.natCast_zmod_val]
    · intro j₁ _ j₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h)
    · intro m hm
      obtain ⟨hm_range, hm_mod⟩ := Finset.mem_filter.mp hm
      have hm_le : m ≤ p * (p - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
      have hrem : m % p = z.val := by
        have hv := congrArg ZMod.val hm_mod
        rw [ZMod.val_natCast] at hv
        exact hv
      let j := m / p
      have hmj : p * j + z.val = m := by
        dsimp only [j]
        rw [← hrem]
        exact Nat.div_add_mod m p
      have hj_lt : j < p - 1 := by
        by_contra hge
        have h1 : p - 1 ≤ j := by omega
        have h2 : p * (p - 1) ≤ p * j := Nat.mul_le_mul_left p h1
        omega
      exact ⟨j, Finset.mem_range.mpr hj_lt, hmj⟩
    · intro _ _; rfl
  have hdvd_diff_nonzero : ∀ z : ZMod p, z ≠ 0 →
      (p : ℤ) ∣ (cycPow (baseSlopeUnit p) p z - cycOne z) := by
    intro z hz0
    have h1 : cycOne z = 0 := by simp [cycOne, hz0]
    rw [h1, sub_zero, hg0_pow_eq z, hAp_nonzero z hz0, hc₀_int]
    refine dvd_sub ?_ (dvd_mul_right (p : ℤ) c₀_int)
    refine Finset.dvd_sum fun j hj => ?_
    have hz_pos : 1 ≤ z.val :=
      Nat.pos_of_ne_zero fun hv => hz0 ((ZMod.val_eq_zero z).mp hv)
    exact Int.natCast_dvd_natCast.mpr
      (choose_p_mul_sub_one_div_p hp5 (Finset.mem_range.mp hj) hz_pos (ZMod.val_lt z)).1
  have hdvd_diff_all : ∀ z : ZMod p,
      (p : ℤ) ∣ (cycPow (baseSlopeUnit p) p z - cycOne z) := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      have hsum0 : ∑ x : ZMod p, (cycPow (baseSlopeUnit p) p x - cycOne x) = 0 := by
        rw [Finset.sum_sub_distrib,
          show (∑ x : ZMod p, cycPow (baseSlopeUnit p) p x) =
            cycAug (cycPow (baseSlopeUnit p) p) from rfl,
          cycAug_pow, cycAug_baseSlopeUnit hp hp5, one_pow,
          show (∑ x : ZMod p, cycOne x) = cycAug (cycOne (p := p)) from rfl,
          cycAug_one, sub_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hsum0
      have heq_neg : cycPow (baseSlopeUnit p) p (0 : ZMod p) - cycOne (0 : ZMod p) =
          -∑ x ∈ Finset.univ.erase (0 : ZMod p),
            (cycPow (baseSlopeUnit p) p x - cycOne x) := by linarith
      rw [heq_neg]
      exact dvd_neg.mpr (Finset.dvd_sum fun x hx =>
        hdvd_diff_nonzero x (Finset.mem_erase.mp hx).1)
    · exact hdvd_diff_nonzero z hz0
  have hexact : ∀ z : ZMod p,
      cycPow (baseSlopeUnit p) p z = cycOne z + (p : ℤ) * baseSlopeDeriv p z := by
    intro z
    unfold baseSlopeDeriv
    have hm := Int.mul_ediv_cancel' (hdvd_diff_all z)
    linarith
  have hsum_d0 : ∑ z : ZMod p, baseSlopeDeriv p z = 0 := by
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply mul_left_cancel₀ hp_ne
    rw [mul_zero, Finset.mul_sum]
    have hterm : ∀ z : ZMod p,
        (p : ℤ) * baseSlopeDeriv p z = cycPow (baseSlopeUnit p) p z - cycOne z :=
      fun z => by linarith [hexact z]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib,
      show (∑ z : ZMod p, cycPow (baseSlopeUnit p) p z) =
        cycAug (cycPow (baseSlopeUnit p) p) from rfl,
      cycAug_pow, cycAug_baseSlopeUnit hp hp5, one_pow,
      show (∑ z : ZMod p, cycOne z) = cycAug (cycOne (p := p)) from rfl,
      cycAug_one, sub_self]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
  have h2pow_p2 : (2 : ZMod p) ^ (p - 2) = (2 : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ h2_ne
    rw [mul_inv_cancel₀ h2_ne, ← pow_succ', show (p - 2) + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2_ne
  have hd0_mod_nonzero : ∀ z : ZMod p, z ≠ 0 →
      (baseSlopeDeriv p z : ZMod p) =
        (2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ z.val * z⁻¹ - (c₀_int : ZMod p) := by
    intro z hz0
    have hz_pos : 1 ≤ z.val :=
      Nat.pos_of_ne_zero fun hv => hz0 ((ZMod.val_eq_zero z).mp hv)
    have hz_lt : z.val < p := ZMod.val_lt z
    have h1 : cycOne z = 0 := by simp [cycOne, hz0]
    have hquot_sum : baseSlopeDeriv p z =
        (∑ j ∈ Finset.range (p - 1),
          ((((p * (p - 1)).choose (p * j + z.val) / p : ℕ)) : ℤ)) - c₀_int := by
      have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply mul_left_cancel₀ hp_ne
      have hL : (p : ℤ) * baseSlopeDeriv p z =
          cycPow (cycUnitGen 2) (p * (p - 1)) z - (p : ℤ) * c₀_int := by
        have hx := hexact z
        rw [h1, zero_add, hg0_pow_eq z, hc₀_int] at hx
        exact hx.symm
      rw [hL, hAp_nonzero z hz0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hdvd_j := (choose_p_mul_sub_one_div_p hp5 (Finset.mem_range.mp hj) hz_pos hz_lt).1
      exact_mod_cast (Nat.mul_div_cancel' hdvd_j).symm
    rw [hquot_sum, Int.cast_sub, Int.cast_sum]
    congr 1
    have hterm : ∀ j ∈ Finset.range (p - 1),
        (((((p * (p - 1)).choose (p * j + z.val) / p : ℕ) : ℤ)) : ZMod p) =
          (((p - 2).choose j : ℕ) : ZMod p) * ((-1 : ZMod p) ^ z.val * z⁻¹) := by
      intro j hj
      rw [Int.cast_natCast,
        (choose_p_mul_sub_one_div_p hp5 (Finset.mem_range.mp hj) hz_pos hz_lt).2,
        ZMod.natCast_zmod_val]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hbinom_sum : (∑ j ∈ Finset.range (p - 1), (((p - 2).choose j : ℕ) : ZMod p)) =
        (2 : ZMod p)⁻¹ := by
      have hnat : ∑ j ∈ Finset.range (p - 2 + 1), (p - 2).choose j = 2 ^ (p - 2) :=
        Nat.sum_range_choose (p - 2)
      rw [show p - 2 + 1 = p - 1 by omega] at hnat
      have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
      rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, h2pow_p2] at hcast
      exact hcast
    rw [hbinom_sum]
    ring
  have hp_odd_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let h_half : ℕ := (p - 1) / 2
  have hp1_eq_2h : p - 1 = 2 * h_half := by dsimp only [h_half]; omega
  have hsum_alt_zero : ∀ m : ℕ,
      (∑ r ∈ Finset.Ico 1 (2 * m + 1), (-1 : ZMod p) ^ r) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ico 1 (2 * (m + 1) + 1) =
          insert (2 * m + 2) (insert (2 * m + 1) (Finset.Ico 1 (2 * m + 1))) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
      rw [hodd.neg_one_pow, heven.neg_one_pow]
      ring
  have hsum_alt_lin : ∀ m : ℕ,
      (∑ r ∈ Finset.Ico 1 (2 * m + 1), (-1 : ZMod p) ^ r * (r : ZMod p)) = (m : ZMod p) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ico 1 (2 * (m + 1) + 1) =
          insert (2 * m + 2) (insert (2 * m + 1) (Finset.Ico 1 (2 * m + 1))) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
      rw [hodd.neg_one_pow, heven.neg_one_pow]
      push_cast
      ring
  refine ⟨hexact, ?_, ?_, ?_⟩
  · -- coeff 0 = 0
    rw [coeff_cycSeries_lt hp.pos]
    have h0 : (∑ t : ZMod p, (baseSlopeDeriv p t : ZMod p) * t ^ 0) = 0 := by
      simp only [pow_zero, mul_one, ← Int.cast_sum, hsum_d0, Int.cast_zero]
    rw [h0, mul_zero]
  · -- coeff 1 = 0
    rw [coeff_cycSeries_lt (by omega)]
    have h1 : (∑ z : ZMod p, (baseSlopeDeriv p z : ZMod p) * z ^ 1) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [pow_one, mul_zero, zero_add]
      have hterm : ∀ z ∈ Finset.univ.erase (0 : ZMod p),
          (baseSlopeDeriv p z : ZMod p) * z =
            (2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ z.val - (c₀_int : ZMod p) * z := by
        intro z hz
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        rw [hd0_mod_nonzero z hz0, sub_mul, inv_mul_cancel_right₀ hz0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hsum_z_erase : (∑ z ∈ Finset.univ.erase (0 : ZMod p), z) = 0 := by
        have hfull : (∑ z : ZMod p, z ^ 1) = 0 := zmod_sum_pow_lt (by omega)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hfull
        simpa using hfull
      have hbij : (∑ z ∈ Finset.univ.erase (0 : ZMod p), (-1 : ZMod p) ^ z.val) =
          ∑ r ∈ Finset.Ico 1 (2 * h_half + 1), (-1 : ZMod p) ^ r := by
        have htop : 2 * h_half + 1 = p := by omega
        rw [htop]
        refine Finset.sum_bij (fun (z : ZMod p) _ => z.val) ?_ ?_ ?_ ?_
        · intro z hz
          have hz_pos : 1 ≤ z.val :=
            Nat.pos_of_ne_zero fun hv => (Finset.mem_erase.mp hz).1 ((ZMod.val_eq_zero z).mp hv)
          exact Finset.mem_Ico.mpr ⟨hz_pos, ZMod.val_lt z⟩
        · intro z₁ _ z₂ _ h; exact ZMod.val_injective p h
        · intro r hr
          obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.mp hr
          refine ⟨(r : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
            ZMod.val_natCast_of_lt hrp⟩
          intro hz0
          have hv := congrArg ZMod.val hz0
          rw [ZMod.val_natCast_of_lt hrp, ZMod.val_zero] at hv
          omega
        · intro _ _; rfl
      rw [hbij, hsum_alt_zero h_half, hsum_z_erase, mul_zero, mul_zero, sub_self]
    rw [h1, mul_zero]
  · -- coeff 2 = -(8 : ZMod p)⁻¹
    rw [coeff_cycSeries_lt (by omega)]
    have h2 : (∑ z : ZMod p, (baseSlopeDeriv p z : ZMod p) * z ^ 2) =
        -(4 : ZMod p)⁻¹ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      have hterm : ∀ z ∈ Finset.univ.erase (0 : ZMod p),
          (baseSlopeDeriv p z : ZMod p) * z ^ 2 =
            (2 : ZMod p)⁻¹ * ((-1 : ZMod p) ^ z.val * z) - (c₀_int : ZMod p) * z ^ 2 := by
        intro z hz
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        rw [hd0_mod_nonzero z hz0, sub_mul, sq]
        calc
          ((2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ z.val * z⁻¹) * (z * z) -
              (c₀_int : ZMod p) * (z * z)
            = ((2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ z.val) * (z⁻¹ * z) * z -
                (c₀_int : ZMod p) * (z * z) := by ring
          _ = (2 : ZMod p)⁻¹ * ((-1 : ZMod p) ^ z.val * z) -
                (c₀_int : ZMod p) * (z * z) := by rw [inv_mul_cancel₀ hz0]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hsum_z2_erase : (∑ z ∈ Finset.univ.erase (0 : ZMod p), z ^ 2) = 0 := by
        have hfull : (∑ z : ZMod p, z ^ 2) = 0 := zmod_sum_pow_lt (by omega)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hfull
        simpa using hfull
      have hbij : (∑ z ∈ Finset.univ.erase (0 : ZMod p), (-1 : ZMod p) ^ z.val * z) =
          ∑ r ∈ Finset.Ico 1 (2 * h_half + 1), (-1 : ZMod p) ^ r * (r : ZMod p) := by
        have htop : 2 * h_half + 1 = p := by omega
        rw [htop]
        refine Finset.sum_bij (fun (z : ZMod p) _ => z.val) ?_ ?_ ?_ ?_
        · intro z hz
          have hz_pos : 1 ≤ z.val :=
            Nat.pos_of_ne_zero fun hv => (Finset.mem_erase.mp hz).1 ((ZMod.val_eq_zero z).mp hv)
          exact Finset.mem_Ico.mpr ⟨hz_pos, ZMod.val_lt z⟩
        · intro z₁ _ z₂ _ h; exact ZMod.val_injective p h
        · intro r hr
          obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.mp hr
          refine ⟨(r : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
            ZMod.val_natCast_of_lt hrp⟩
          intro hz0
          have hv := congrArg ZMod.val hz0
          rw [ZMod.val_natCast_of_lt hrp, ZMod.val_zero] at hv
          omega
        · intro z _
          rw [ZMod.natCast_zmod_val]
      rw [hbij, hsum_alt_lin h_half, hsum_z2_erase, mul_zero, sub_zero]
      have hh_val : (h_half : ZMod p) = -(2 : ZMod p)⁻¹ := by
        apply mul_left_cancel₀ h2_ne
        rw [mul_neg, mul_inv_cancel₀ h2_ne]
        have h2h : (((2 * h_half : ℕ) : ZMod p)) = -1 := by
          rw [← hp1_eq_2h, Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
        simpa [Nat.cast_mul] using h2h
      rw [hh_val]
      have h4_eq : (4 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹ := by
        rw [← mul_inv_rev]; norm_num
      rw [h4_eq]
      ring
    rw [h2, Nat.factorial_two, Nat.cast_ofNat]
    have h8_eq : (8 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ * (4 : ZMod p)⁻¹ := by
      have : (8 : ZMod p) = (4 : ZMod p) * (2 : ZMod p) := by norm_num
      rw [this, mul_inv_rev]
    rw [h8_eq]
    ring

/-! ## Unified Slope Family and Companion Determinant Formula on `ℤ_{p^t} × ℤ_p` -/

/-- Frobenius-linearized slope units `w_b = (g₀^{(8 b^3).val})^{p^{t - 1}}` and integer quotients
`d_{b, t} = (w_b - 1) / p^{t - 1}` for all primes `p ≥ 5` and `t ≥ 2`. -/
theorem exists_frobenius_slope_family {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {t : ℕ} (ht : 2 ≤ t) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ∃ (w_slope d_slope : ZMod p → ZMod p → ℤ),
      (∀ b z : ZMod p,
        w_slope b z = cycOne z + (p : ℤ) ^ (t - 1) * d_slope b z) ∧
      (∀ b z : ZMod p,
        (d_slope b z : ZMod p) =
          ((8 : ZMod p) * b ^ 3) * (baseSlopeDeriv p z : ZMod p)) ∧
      (∀ b : ZMod p, ∑ z : ZMod p, d_slope b z = 0) ∧
      (∀ (b : ZMod p) {K : Type} [Field K] [CharZero K] {ζ : K},
        IsPrimitiveRoot ζ p →
          (∏ c ∈ Finset.univ.erase (0 : ZMod p), cycEval ζ c (w_slope b)) = 1) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro _
  obtain ⟨hd0_eq, _, _, _⟩ := baseSlopeDeriv_spec (p := p) hp5
  let g0_ring : CycGroupRing p := ⟨baseSlopeUnit p⟩
  let d0_ring : CycGroupRing p := ⟨baseSlopeDeriv p⟩
  have hg0_p : g0_ring ^ p = 1 + ((p : ℤ) : CycGroupRing p) * d0_ring := by
    ext z
    rw [CycGroupRing.pow_fn, CycGroupRing.add_fn, CycGroupRing.one_fn,
      CycGroupRing.intCast_mul_fn]
    exact hd0_eq z
  obtain ⟨dt, hdt_eq, hdt_mod⟩ :=
    CycGroupRing.frobenius_pow_iter hp (by omega) d0_ring (t - 2)
  have ht_sub : (t - 2) + 1 = t - 1 := by omega
  rw [ht_sub] at hdt_eq
  have hg0_pt1 : g0_ring ^ (p ^ (t - 1)) =
      1 + (((p : ℤ) ^ (t - 1) : ℤ) : CycGroupRing p) * dt := by
    have hpow_split : p ^ (t - 1) = p * p ^ (t - 2) := by
      conv_lhs => rw [← ht_sub, pow_succ']
    rw [hpow_split, pow_mul, hg0_p, hdt_eq]
  have hper_b : ∀ b : ZMod p, ∃ db : CycGroupRing p,
      (g0_ring ^ ((8 : ZMod p) * b ^ 3).val) ^ (p ^ (t - 1)) =
        1 + (((p : ℤ) ^ (t - 1) : ℤ) : CycGroupRing p) * db ∧
      ∀ z : ZMod p,
        (db.fn z : ZMod p) = ((8 : ZMod p) * b ^ 3) * (baseSlopeDeriv p z : ZMod p) := by
    intro b
    let eb : ℕ := ((8 : ZMod p) * b ^ 3).val
    obtain ⟨db, hdb_eq, hdb_mod⟩ := CycGroupRing.linearize_pow_exp ht dt eb
    refine ⟨db, ?_, ?_⟩
    · rw [← pow_mul, mul_comm eb (p ^ (t - 1)), pow_mul, hg0_pt1, hdb_eq]
    · intro z
      rw [hdb_mod z, hdt_mod z]
      dsimp only [eb, d0_ring]
      rw [ZMod.natCast_zmod_val]
  choose db_fn hdb_spec using hper_b
  let w_slope : ZMod p → ZMod p → ℤ := fun b =>
    cycPow (cycPow (baseSlopeUnit p) ((8 : ZMod p) * b ^ 3).val) (p ^ (t - 1))
  let d_slope : ZMod p → ZMod p → ℤ := fun b => (db_fn b).fn
  refine ⟨w_slope, d_slope, ?_, ?_, ?_, ?_⟩
  · intro b z
    have h := congrArg (fun x => x.fn z) (hdb_spec b).1
    simp only [CycGroupRing.pow_fn, CycGroupRing.add_fn, CycGroupRing.one_fn,
      CycGroupRing.intCast_mul_fn] at h
    exact h
  · intro b z
    exact (hdb_spec b).2 z
  · intro b
    have hpt1_ne : ((p : ℤ) ^ (t - 1)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hpt1_ne
    rw [mul_zero, Finset.mul_sum]
    have hterm : ∀ z : ZMod p,
        (p : ℤ) ^ (t - 1) * d_slope b z = w_slope b z - cycOne z := by
      intro z
      have h := congrArg (fun x => x.fn z) (hdb_spec b).1
      simp only [CycGroupRing.pow_fn, CycGroupRing.add_fn, CycGroupRing.one_fn,
        CycGroupRing.intCast_mul_fn] at h
      dsimp only [w_slope, d_slope, g0_ring] at h ⊢
      linarith
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib,
      show (∑ z : ZMod p, w_slope b z) = cycAug (w_slope b) from rfl]
    dsimp only [w_slope]
    rw [cycAug_pow, cycAug_pow, cycAug_baseSlopeUnit hp hp5, one_pow, one_pow,
      show (∑ z : ZMod p, cycOne z) = cycAug (cycOne (p := p)) from rfl,
      cycAug_one, sub_self]
  · intro b K _ _ ζ hζ
    dsimp only [w_slope]
    have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
        cycEval ζ c (cycPow (cycPow (baseSlopeUnit p) ((8 : ZMod p) * b ^ 3).val) (p ^ (t - 1))) =
          (cycEval ζ c (baseSlopeUnit p)) ^
            (((8 : ZMod p) * b ^ 3).val * p ^ (t - 1)) := by
      intro c _
      rw [cycEval_pow hζ.pow_eq_one, cycEval_pow hζ.pow_eq_one, ← pow_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow,
      prod_cycEval_baseSlopeUnit hp hp5 hζ, one_pow]

/-- Given any `u_inf : ZMod p → ℤ` with `(cycAug u_inf : ZMod p) = 0` and
`EqMod p (cycSeries p u_inf) (PowerSeries.X ^ 3)`, pairing `u_inf` with the Frobenius slope
projections `q_slope b = cycMul cycOneSubX (d_slope b)` satisfies the mod-`p` projective-line
compatibility condition on `ZMod p × ZMod p`. -/
private theorem mod_p_compat_of_series_X_cube {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (d_slope : ZMod p → ZMod p → ℤ)
    (hd_mod : ∀ b z : ZMod p,
      (d_slope b z : ZMod p) =
        ((8 : ZMod p) * b ^ 3) * (baseSlopeDeriv p z : ZMod p))
    (u_inf : ZMod p → ℤ)
    (haug_inf : (cycAug u_inf : ZMod p) = 0)
    (hser_inf : EqMod p (cycSeries p u_inf) (PowerSeries.X ^ 3)) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ∀ x y : ZMod p,
      (u_inf y : ZMod p) +
        (∑ b : ZMod p, (cycMul cycOneSubX (d_slope b) (x + b * y) : ZMod p)) = 0 := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro _
  obtain ⟨_, hd0_c0, hd0_c1, hd0_c2⟩ := baseSlopeDeriv_spec (p := p) hp5
  let q_slope : ZMod p → ZMod p → ℤ := fun b => cycMul cycOneSubX (d_slope b)
  let E_ser : PowerSeries (ZMod p) :=
    PowerSeries.C (8 : ZMod p) * cycSeries p (cycOneSubX (p := p)) *
      cycSeries p (baseSlopeDeriv p)
  have hd_ser : ∀ b : ZMod p,
      cycSeries p (d_slope b) =
        PowerSeries.C ((8 : ZMod p) * b ^ 3) * cycSeries p (baseSlopeDeriv p) := by
    intro b
    unfold cycSeries
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hd_mod b z, map_mul, mul_assoc]
  have hq_coeff : ∀ (b : ZMod p) {k : ℕ}, k < p →
      PowerSeries.coeff k (cycSeries p (q_slope b)) =
        b ^ 3 * PowerSeries.coeff k E_ser := by
    intro b k hk
    have hmul := eqMod_cycSeries_mul (p := p) cycOneSubX (d_slope b) k hk
    rw [hmul, hd_ser b]
    have hring : cycSeries p (cycOneSubX (p := p)) *
        (PowerSeries.C ((8 : ZMod p) * b ^ 3) * cycSeries p (baseSlopeDeriv p)) =
        PowerSeries.C (b ^ 3) * E_ser := by
      dsimp only [E_ser]
      rw [map_mul]
      ring
    rw [hring, PowerSeries.coeff_C_mul]
  have hE_c0 : PowerSeries.coeff 0 E_ser = 0 := by
    dsimp only [E_ser]
    rw [cycSeries_oneSubX (by omega)]
    have hr : PowerSeries.C (8 : ZMod p) * -(PowerSeries.X * expDivSeries p) *
        cycSeries p (baseSlopeDeriv p) =
        PowerSeries.X *
          (-(PowerSeries.C (8 : ZMod p) * expDivSeries p *
            cycSeries p (baseSlopeDeriv p))) := by ring
    rw [hr, PowerSeries.coeff_zero_X_mul]
  have hE_c1 : PowerSeries.coeff 1 E_ser = 0 := by
    dsimp only [E_ser]
    rw [cycSeries_oneSubX (by omega)]
    have hr : PowerSeries.C (8 : ZMod p) * -(PowerSeries.X * expDivSeries p) *
        cycSeries p (baseSlopeDeriv p) =
        PowerSeries.X *
          (-(PowerSeries.C (8 : ZMod p) * expDivSeries p *
            cycSeries p (baseSlopeDeriv p))) := by ring
    rw [hr, PowerSeries.coeff_succ_X_mul, map_neg,
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hd0_c0, mul_zero, neg_zero]
  have hE_c2 : PowerSeries.coeff 2 E_ser = 0 := by
    dsimp only [E_ser]
    rw [cycSeries_oneSubX (by omega)]
    have hr : PowerSeries.C (8 : ZMod p) * -(PowerSeries.X * expDivSeries p) *
        cycSeries p (baseSlopeDeriv p) =
        PowerSeries.X *
          (-(PowerSeries.C (8 : ZMod p) * expDivSeries p *
            cycSeries p (baseSlopeDeriv p))) := by ring
    rw [hr, show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul, map_neg,
      PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hd0_c0, hd0_c1]
  have hE_c3 : PowerSeries.coeff 3 E_ser = 1 := by
    dsimp only [E_ser]
    rw [cycSeries_oneSubX (by omega)]
    have hr : PowerSeries.C (8 : ZMod p) * -(PowerSeries.X * expDivSeries p) *
        cycSeries p (baseSlopeDeriv p) =
        PowerSeries.X *
          (-(PowerSeries.C (8 : ZMod p) * expDivSeries p *
            cycSeries p (baseSlopeDeriv p))) := by ring
    rw [hr, show (3 : ℕ) = 2 + 1 from rfl, PowerSeries.coeff_succ_X_mul, map_neg,
      PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, PowerSeries.coeff_C_mul,
      hd0_c0, hd0_c1, hd0_c2, mul_zero, add_zero]
    rw [coeff_zero_expDivSeries (by omega), mul_one]
    have h8_ne : (8 : ZMod p) ≠ 0 := by
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
        intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
      have h8_pow : (8 : ZMod p) = (2 : ZMod p) ^ 3 := by norm_num
      rw [h8_pow]
      exact pow_ne_zero 3 h2_ne
    rw [mul_neg, mul_inv_cancel₀ h8_ne, neg_neg]
  refine mod_p_line_reconstruction_of_series u_inf q_slope haug_inf ?_ ?_ ?_
  · intro b
    dsimp only [q_slope]
    rw [cycAug_mul, cycAug_oneSubX, zero_mul, Int.cast_zero]
  · intro k hk j hj
    simp_rw [hq_coeff _ hk]
    have hfac : (∑ b : ZMod p, b ^ j * (b ^ 3 * PowerSeries.coeff k E_ser)) =
        PowerSeries.coeff k E_ser * ∑ b : ZMod p, b ^ (j + 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [pow_add]; ring
    rw [hfac]
    by_cases hk3 : k < 3
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · rw [hE_c0, zero_mul]
      · rw [hE_c1, zero_mul]
      · rw [hE_c2, zero_mul]
    · rw [zmod_sum_pow_lt (by omega), mul_zero]
  · intro k hk
    rw [hser_inf k hk]
    simp_rw [hq_coeff _ hk]
    have hfac : (∑ b : ZMod p, b ^ (p - 1 - k) * (b ^ 3 * PowerSeries.coeff k E_ser)) =
        PowerSeries.coeff k E_ser * ∑ b : ZMod p, b ^ (p - 1 - k + 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [pow_add]; ring
    rw [hfac, PowerSeries.coeff_X_pow]
    by_cases hk3 : k < 3
    · have hk_ne3 : k ≠ 3 := by omega
      simp only [hk_ne3, ↓reduceIte, zero_add]
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · rw [hE_c0, zero_mul]
      · rw [hE_c1, zero_mul]
      · rw [hE_c2, zero_mul]
    · by_cases hk_eq3 : k = 3
      · subst hk_eq3
        simp only [↓reduceIte, hE_c3, one_mul]
        rw [show p - 1 - 3 + 3 = p - 1 by omega, zmod_sum_pow_sub_one, add_neg_cancel]
      · simp only [hk_eq3, ↓reduceIte, zero_add]
        rw [zmod_sum_pow_lt (by omega), mul_zero]

/-- Projective-line projections of `mixedCompanionRank2Vec p t F`. -/
private theorem lineProj_mixedCompanionRank2Vec {p t : ℕ} [NeZero p]
    (F : ZMod p × ZMod p → ℤ) :
    (∀ y : ZMod p,
      lineProjInf (mixedCompanionRank2Vec p t F) y =
        (p : ℤ) ^ (t - 1) * lineProjInf F y) ∧
    (∀ b z : ZMod p,
      lineProjSlope (mixedCompanionRank2Vec p t F) b z =
        cycOneSubX z + (p : ℤ) ^ (t - 1) * lineProjSlope F b z) := by
  refine ⟨?_, ?_⟩
  · intro y
    unfold lineProjInf mixedCompanionRank2Vec
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    by_cases hy : y = 0
    · subst hy
      have h0 : (∑ x : ZMod p, if x = 0 ∧ (0 : ZMod p) = 0 then (1 : ℤ) else 0) = 1 := by simp
      have h1 : (∑ x : ZMod p, if x = 1 ∧ (0 : ZMod p) = 0 then (1 : ℤ) else 0) = 1 := by simp
      rw [h0, h1, sub_self, zero_add]
    · simp [hy]
  · intro b z
    unfold lineProjSlope mixedCompanionRank2Vec cycOneSubX
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h0 : (∑ y : ZMod p, if z - b * y = 0 ∧ y = 0 then (1 : ℤ) else 0) =
        if z = 0 then 1 else 0 := by
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp
      · intro y _ hy; simp [hy]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
    have h1 : (∑ y : ZMod p, if z - b * y = 1 ∧ y = 0 then (1 : ℤ) else 0) =
        if z = 1 then 1 else 0 := by
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp
      · intro y _ hy; simp [hy]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
    rw [h0, h1]

/-! ## Exact `ℤ_{5^t} × ℤ_5` Full-Tail Construction (`5^{10 t - 1} * k` for All `t ≥ 2, k ∈ ℤ`) -/

private theorem zmod5_fac4_inv : (((Nat.factorial 4 : ℕ) : ZMod 5))⁻¹ = (-1 : ZMod 5) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : (((Nat.factorial 4 : ℕ) : ZMod 5)) ≠ 0 := by decide
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  decide

private theorem zmod5_fac2_inv : (((Nat.factorial (1 + 1) : ℕ) : ZMod 5))⁻¹ = (3 : ZMod 5) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : (((Nat.factorial (1 + 1) : ℕ) : ZMod 5)) ≠ 0 := by decide
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  decide

private theorem zmod5_one_mul_three_add : (1 : ZMod 5) * 3 + 3 * 1 = 1 := by decide

private theorem zmod5_one_mul_three_add_one : (1 : ZMod 5) * 3 + 1 * 1 = 4 := by decide

private theorem zmod5_card_erase_zero : (Finset.univ.erase (0 : ZMod 5)).card = 4 := by decide

private theorem zmod5_sum_erase_zero_val :
    (∑ c ∈ Finset.univ.erase (0 : ZMod 5), c.val) = 5 * 2 := by decide

/-- **All-`t` Sub-Theorem-3.2(i) Full-Tail Family on `ℤ_{5^t} × ℤ_5` (`t ≥ 2`)**:
For every `t ≥ 2` and every `k : ℤ`, there exists `v : ZMod (5 ^ t) × ZMod 5 → ℤ` satisfying
`∑ u, v u = 5^t * k` and `groupDet v = 5^{10 t - 1} * k`. -/
theorem exists_mixed_zmod5_vec {t : ℕ} (ht : 2 ≤ t) (k : ℤ) :
    ∃ v : ZMod (5 ^ t) × ZMod 5 → ℤ,
      (∑ u : ZMod (5 ^ t) × ZMod 5, v u = (5 : ℤ) ^ t * k) ∧
      groupDet v = (5 : ℤ) ^ (10 * t - 1) * k := by
  have hp5 : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨hp5⟩
  obtain ⟨w_slope, d_slope, hw_eq, hd_mod, hd_sum0, hw_norm⟩ :=
    exists_frobenius_slope_family (p := 5) le_rfl ht
  let r_shift : ZMod 5 := 1 - (k : ZMod 5)
  let g_inf : ZMod 5 → ℤ := cycMul cycNegOne (cycDelta r_shift)
  let π_inf : ZMod 5 → ℤ := fun y =>
    cycMul (cycPow cycOneSubX 3) g_inf y + k
  let π_slope : ZMod 5 → ZMod 5 → ℤ := fun b z =>
    cycMul cycOneSubX (d_slope b) z + k
  let s : ℤ := 5 * k
  have hsum_inf : ∑ y : ZMod 5, π_inf y = s := by
    dsimp only [π_inf, s]
    rw [Finset.sum_add_distrib,
      show (∑ y : ZMod 5, cycMul (cycPow cycOneSubX 3) g_inf y) =
        cycAug (cycMul (cycPow cycOneSubX 3) g_inf) from rfl,
      cycAug_mul, cycAug_pow, cycAug_oneSubX, zero_pow (by decide), zero_mul, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hsum_slope : ∀ b : ZMod 5, ∑ z : ZMod 5, π_slope b z = s := by
    intro b
    dsimp only [π_slope, s]
    rw [Finset.sum_add_distrib,
      show (∑ z : ZMod 5, cycMul cycOneSubX (d_slope b) z) =
        cycAug (cycMul cycOneSubX (d_slope b)) from rfl,
      cycAug_mul, cycAug_oneSubX, zero_mul, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have haug_inf_mod : (cycAug π_inf : ZMod 5) = 0 := by
    unfold cycAug
    rw [hsum_inf]
    dsimp only [s]
    push_cast
    rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]
  have hser_inf : EqMod 5 (cycSeries 5 π_inf) (PowerSeries.X ^ 3) := by
    have hsplit_ser : cycSeries 5 π_inf =
        cycSeries 5 (cycMul (cycPow cycOneSubX 3) g_inf) +
          cycSeries 5 (fun _ : ZMod 5 => k) := by
      unfold cycSeries
      dsimp only [π_inf]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Int.cast_add, map_add, add_mul]
    rw [hsplit_ser]
    have hconst_ser : EqMod 5 (cycSeries 5 (fun _ : ZMod 5 => k))
        (PowerSeries.C (k : ZMod 5) * PowerSeries.X ^ 4) := by
      intro j hj
      rw [coeff_cycSeries_lt hj, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      have hfac_sum : (∑ y : ZMod 5, (k : ZMod 5) * y ^ j) =
          (k : ZMod 5) * ∑ y : ZMod 5, y ^ j := (Finset.mul_sum _ _ _).symm
      rw [hfac_sum]
      by_cases hj4 : j < 4
      · have hne4 : j ≠ 4 := by omega
        simp only [hne4, ↓reduceIte, mul_zero]
        rw [zmod_sum_pow_lt (by omega), mul_zero, mul_zero]
      · have hj_eq4 : j = 4 := by omega
        subst hj_eq4
        simp only [↓reduceIte, mul_one]
        have hsum4 : (∑ y : ZMod 5, y ^ 4) = (-1 : ZMod 5) :=
          zmod_sum_pow_sub_one (p := 5)
        rw [hsum4, zmod5_fac4_inv]
        ring
    have hprod_ser : EqMod 5 (cycSeries 5 (cycMul (cycPow cycOneSubX 3) g_inf))
        (PowerSeries.X ^ 3 *
          ((expDivSeries 5) ^ 3 * expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X))) := by
      refine eqMod_trans (eqMod_cycSeries_mul _ _) ?_
      have h1 : EqMod 5 (cycSeries 5 (cycPow (cycOneSubX (p := 5)) 3))
          ((-(PowerSeries.X * expDivSeries 5)) ^ 3) := by
        rw [← cycSeries_oneSubX (p := 5) (by omega)]
        exact eqMod_cycSeries_pow _ 3
      have h2 : EqMod 5 (cycSeries 5 g_inf)
          (-expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X)) := by
        dsimp only [g_inf]
        refine eqMod_trans (eqMod_cycSeries_mul _ _) ?_
        rw [cycSeries_negOne, cycSeries_delta]
        intro j _
        have hr : (-1 : PowerSeries (ZMod 5)) *
            expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X) =
            -expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X) := by ring
        rw [hr]
      refine eqMod_trans (eqMod_mul h1 h2) ?_
      intro j _
      have hr : (-(PowerSeries.X * expDivSeries 5)) ^ 3 *
          -expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X) =
          PowerSeries.X ^ 3 *
            ((expDivSeries 5) ^ 3 * expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X)) := by
        ring
      rw [hr]
    refine eqMod_trans (eqMod_add hprod_ser hconst_ser) ?_
    let S5 : PowerSeries (ZMod 5) :=
      (expDivSeries 5) ^ 3 * expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X)
    have hE0_5 : PowerSeries.coeff 0 (expDivSeries 5) = 1 :=
      coeff_zero_expDivSeries (by omega)
    have hE2_0_5 : PowerSeries.coeff 0 (expDivSeries 5 * expDivSeries 5) = 1 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hE0_5, mul_one]
    have hE3_0 : PowerSeries.coeff 0 ((expDivSeries 5) ^ 3) = 1 := by
      rw [show (expDivSeries 5) ^ 3 = (expDivSeries 5 * expDivSeries 5) * expDivSeries 5 by ring,
        PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hE2_0_5, hE0_5, mul_one]
    have hS5_0 : PowerSeries.coeff 0 S5 = 1 := by
      dsimp only [S5]
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hE3_0, coeff_zero_expTrunc (by simp), mul_one]
    have hS5_1 : PowerSeries.coeff 1 S5 = -(k : ZMod 5) := by
      have hE_1 : PowerSeries.coeff 1 (expDivSeries 5) = (3 : ZMod 5) := by
        rw [coeff_expDivSeries]
        have hlt : 1 < 5 - 1 := by omega
        simp only [hlt, ↓reduceIte]
        exact zmod5_fac2_inv
      have hE3_1 : PowerSeries.coeff 1 ((expDivSeries 5) ^ 3) = (4 : ZMod 5) := by
        have hpow3 : (expDivSeries 5) ^ 3 =
            (expDivSeries 5 * expDivSeries 5) * expDivSeries 5 := by ring
        have hE2_1 : PowerSeries.coeff 1 (expDivSeries 5 * expDivSeries 5) = 1 := by
          rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, Nat.sub_self, hE0_5, hE_1]
          exact zmod5_one_mul_three_add
        rw [hpow3, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, hE2_0_5, hE2_1, hE0_5, hE_1]
        exact zmod5_one_mul_three_add_one
      have hexp_1 : PowerSeries.coeff 1
          (expTrunc 5 (PowerSeries.C r_shift * PowerSeries.X)) = r_shift := by
        unfold expTrunc
        rw [map_sum, Finset.sum_eq_single 1]
        · rw [pow_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_one_X]
          simp
        · intro m _ hm1
          rw [PowerSeries.coeff_C_mul, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X_pow]
          simp [Ne.symm hm1]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      dsimp only [S5]
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
        hE3_0, hE3_1, coeff_zero_expTrunc (by simp), hexp_1]
      dsimp only [r_shift]
      calc
        (1 : ZMod 5) * (1 - (k : ZMod 5)) + (4 : ZMod 5) * 1
          = ((4 + 1 : ZMod 5)) - (k : ZMod 5) := by ring
        _ = -(k : ZMod 5) := by rw [show (4 + 1 : ZMod 5) = 0 from rfl, zero_sub]
    intro j hj
    have hX3 : PowerSeries.X ^ 3 * S5 =
        PowerSeries.X * (PowerSeries.X * (PowerSeries.X * S5)) := by ring
    change PowerSeries.coeff j (PowerSeries.X ^ 3 * S5 +
        PowerSeries.C (k : ZMod 5) * PowerSeries.X ^ 4) =
      PowerSeries.coeff j (PowerSeries.X ^ 3)
    rw [map_add, hX3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow]
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp [PowerSeries.coeff_succ_X_mul]
    · simp [PowerSeries.coeff_succ_X_mul]
    · simp [PowerSeries.coeff_succ_X_mul, hS5_0]
    · simp [PowerSeries.coeff_succ_X_mul, hS5_1]
  have hcompat := mod_p_compat_of_series_X_cube (p := 5) le_rfl d_slope hd_mod
    π_inf haug_inf_mod hser_inf
  have hmod_π : ∀ x y : ZMod 5,
      (π_inf y : ZMod 5) + (∑ b : ZMod 5, (π_slope b (x + b * y) : ZMod 5)) -
        (s : ZMod 5) = 0 := by
    intro x y
    have hs0 : (s : ZMod 5) = 0 := by
      dsimp only [s]
      push_cast
      rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]
    have hslope_sum : (∑ b : ZMod 5, (π_slope b (x + b * y) : ZMod 5)) =
        ∑ b : ZMod 5, (cycMul cycOneSubX (d_slope b) (x + b * y) : ZMod 5) := by
      dsimp only [π_slope]
      simp_rw [Int.cast_add]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]
    rw [hs0, sub_zero, hslope_sum]
    exact hcompat x y
  let F : ZMod 5 × ZMod 5 → ℤ := reconstructRank2Vec s π_inf π_slope
  obtain ⟨hsum_F, hproj_inf_F, hproj_slope_F⟩ :=
    reconstructRank2Vec_spec s π_inf π_slope hsum_inf hsum_slope hmod_π
  let v : ZMod (5 ^ t) × ZMod 5 → ℤ := mixedPullbackVec 5 t F
  refine ⟨v, ?_, ?_⟩
  · dsimp only [v]
    rw [sum_mixedPullbackVec (by omega) (by omega) F, hsum_F]
    dsimp only [s]
    conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  · dsimp only [v]
    rw [groupDet_mixedPullbackVec_eq hp5 (by omega) F]
    let W := mixedCompanionRank2Vec 5 t F
    obtain ⟨hW_inf, hW_slope⟩ := lineProj_mixedCompanionRank2Vec (t := t) F
    let K := (Polynomial.cyclotomic 5 ℚ).SplittingField
    obtain ⟨ζ, hζ⟩ := exists_charZero_primitiveRoot 5 hp5
    have hdet_W : groupDet W = (5 : ℤ) ^ (5 * t + 4) * k := by
      have hcast := groupDet_zmod_prod_eq_line_norms (K := K) hp5 hζ W
      have hsum_W : ∑ u : ZMod 5 × ZMod 5, W u = (5 : ℤ) ^ t * k := by
        dsimp only [W]
        rw [sum_mixedCompanionRank2Vec F, hsum_F]
        dsimp only [s]
        conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        ring
      have hzero_sum : ∀ c : ZMod 5, c ≠ 0 → (∑ z : ZMod 5, ζ ^ (c * z).val) = 0 := by
        intro c hc0
        let ec : ZMod 5 ≃ ZMod 5 :=
          { toFun := fun z => c * z
            invFun := fun z => c⁻¹ * z
            left_inv := fun z => inv_mul_cancel_left₀ hc0 z
            right_inv := fun z => mul_inv_cancel_left₀ hc0 z }
        rw [Fintype.sum_equiv ec (fun z => ζ ^ (c * z).val) (fun w => ζ ^ w.val) (fun _ => rfl)]
        exact sum_zmod_pow_primitiveRoot_eq_zero hp5 hζ
      have hcard5 : (Finset.univ.erase (0 : ZMod 5)).card = 4 := zmod5_card_erase_zero
      have hsum5_val : (∑ c ∈ Finset.univ.erase (0 : ZMod 5), c.val) = 5 * 2 :=
        zmod5_sum_erase_zero_val
      have hg_inf_norm : (∏ c ∈ Finset.univ.erase (0 : ZMod 5), cycEval ζ c g_inf) = 1 := by
        have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod 5),
            cycEval ζ c g_inf = (-1 : K) * (ζ ^ r_shift.val) ^ c.val := by
          intro c _
          dsimp only [g_inf]
          rw [cycEval_mul hζ.pow_eq_one, cycEval_negOne, cycEval_delta]
          have hpow_mod : ∀ n : ℕ, ζ ^ (n % 5) = ζ ^ n := by
            intro n
            conv_rhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, hζ.pow_eq_one,
              one_pow, one_mul]
          rw [mul_comm c r_shift, ZMod.val_mul, hpow_mod, pow_mul]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
          hcard5, show (-1 : K) ^ 4 = 1 by dsimp only [K]; ring, one_mul,
          Finset.prod_pow_eq_pow_sum, hsum5_val,
          pow_mul (ζ ^ r_shift.val) 5 2, pow_right_comm ζ r_shift.val 5,
          hζ.pow_eq_one, one_pow, one_pow]
      have hprod_inf :
          (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
            ∑ y : ZMod 5, (lineProjInf W y : K) * ζ ^ (c * y).val) =
            (5 : K) ^ ((t - 1) * 4 + 3) := by
        have hWi : ∀ y : ZMod 5, lineProjInf W y = (5 : ℤ) ^ (t - 1) * π_inf y := by
          intro y; dsimp only [W, F]; rw [hW_inf y, hproj_inf_F y]; norm_num
        have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod 5),
            (∑ y : ZMod 5, (lineProjInf W y : K) * ζ ^ (c * y).val) =
              ((5 : K) ^ (t - 1) * (1 - ζ ^ c.val) ^ 3) * cycEval ζ c g_inf := by
          intro c hc
          simp_rw [hWi]
          dsimp only [π_inf]
          have hcast5 : ∀ y : ZMod 5,
              (((5 : ℤ) ^ (t - 1) *
                (cycMul (cycPow cycOneSubX 3) g_inf y + k) : ℤ) : K) *
                ζ ^ (c * y).val =
                (5 : K) ^ (t - 1) *
                  (((cycMul (cycPow cycOneSubX 3) g_inf y : K) * ζ ^ (c * y).val) +
                    (k : K) * ζ ^ (c * y).val) := by
            intro y; dsimp only [K]; push_cast; ring
          simp_rw [hcast5]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            hzero_sum c (Finset.mem_erase.mp hc).1, mul_zero, add_zero]
          change (5 : K) ^ (t - 1) * cycEval ζ c (cycMul (cycPow cycOneSubX 3) g_inf) = _
          rw [cycEval_mul hζ.pow_eq_one, cycEval_pow hζ.pow_eq_one, cycEval_oneSubX,
            mul_assoc]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, hg_inf_norm, mul_one,
          Finset.prod_mul_distrib, Finset.prod_const, hcard5, ← pow_mul,
          Finset.prod_pow, prod_one_sub_pow_primitiveRoot hp5 hζ, Nat.cast_ofNat, ← pow_add]
      have hprod_slope :
          (∏ b : ZMod 5, ∏ c ∈ Finset.univ.erase (0 : ZMod 5),
            ∑ z : ZMod 5, (lineProjSlope W b z : K) * ζ ^ (c * z).val) = (5 : K) ^ 5 := by
        have hper_b : ∀ b : ZMod 5,
            (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
              ∑ z : ZMod 5, (lineProjSlope W b z : K) * ζ ^ (c * z).val) = (5 : K) := by
          intro b
          have hw_line : ∀ z : ZMod 5,
              lineProjSlope W b z =
                cycMul cycOneSubX (w_slope b) z + (5 : ℤ) ^ (t - 1) * k := by
            intro z
            dsimp only [W, F]
            rw [hW_slope b z, hproj_slope_F b z]
            dsimp only [π_slope]
            have hconv : cycMul cycOneSubX (w_slope b) z =
                cycOneSubX z + (5 : ℤ) ^ (t - 1) * cycMul cycOneSubX (d_slope b) z := by
              unfold cycMul
              simp_rw [hw_eq b, mul_add]
              rw [Finset.sum_add_distrib]
              congr 1
              · change cycMul cycOneSubX cycOne z = cycOneSubX z
                exact congrFun (cycMul_one cycOneSubX) z
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
            rw [hconv]
            ring
          have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod 5),
              (∑ z : ZMod 5, (lineProjSlope W b z : K) * ζ ^ (c * z).val) =
                (1 - ζ ^ c.val) * cycEval ζ c (w_slope b) := by
            intro c hc
            simp_rw [hw_line, Int.cast_add, add_mul]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum,
              hzero_sum c (Finset.mem_erase.mp hc).1, mul_zero, add_zero]
            change cycEval ζ c (cycMul cycOneSubX (w_slope b)) = _
            rw [cycEval_mul hζ.pow_eq_one, cycEval_oneSubX]
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
            prod_one_sub_pow_primitiveRoot hp5 hζ, hw_norm b hζ, mul_one, Nat.cast_ofNat]
        simp_rw [hper_b]
        rw [Finset.prod_const, Finset.card_univ, ZMod.card]
      rw [hsum_W, hprod_inf, hprod_slope] at hcast
      have hrhs : (((5 : ℤ) ^ t * k : ℤ) : K) * (5 : K) ^ ((t - 1) * 4 + 3) * (5 : K) ^ 5 =
          (((5 : ℤ) ^ (5 * t + 4) * k : ℤ) : K) := by
        have hz : ((5 : ℤ) ^ t * k) * (5 : ℤ) ^ ((t - 1) * 4 + 3) * (5 : ℤ) ^ 5 =
            (5 : ℤ) ^ (5 * t + 4) * k := by
          have hexp : 5 * t + 4 = t + ((t - 1) * 4 + 3) + 5 := by omega
          rw [hexp, pow_add, pow_add]
          ring
        dsimp only [K]
        rw [← hz]
        push_cast
        ring
      rw [hrhs] at hcast
      exact Int.cast_injective hcast
    change (5 : ℤ) ^ ((t - 1) * 5) * groupDet W = (5 : ℤ) ^ (10 * t - 1) * k
    rw [hdet_W, ← mul_assoc, ← pow_add, show (t - 1) * 5 + (5 * t + 4) = 10 * t - 1 by omega]

/-! ## Exact `ℤ_{p^t} × ℤ_p` Full-Tail Construction for All Primes `p ≥ 7` (Regular & Irregular) -/

/-- **All-`(p, t)` Sub-Theorem-3.2(i) Full-Tail Family on `ℤ_{p^t} × ℤ_p` (`p ≥ 7, t ≥ 2`)**:
For every prime `p ≥ 7` (with no regularity restriction!) and every `t ≥ 2` and `m : ℤ`, there
exists `v : ZMod (p ^ t) × ZMod p → ℤ` satisfying
`∑ u, v u = p^{t + 1} * m` and `groupDet v = p^{2 t p - p + 5} * m`. -/
theorem exists_mixed_zmod_ge7_vec {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    {t : ℕ} (ht : 2 ≤ t) (m : ℤ) :
    ∃ v : ZMod (p ^ t) × ZMod p → ℤ,
      (∑ u : ZMod (p ^ t) × ZMod p, v u = (p : ℤ) ^ (t + 1) * m) ∧
      groupDet v = (p : ℤ) ^ (2 * t * p - p + 5) * m := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨w_slope, d_slope, hw_eq, hd_mod, _, hw_norm⟩ :=
    exists_frobenius_slope_family (p := p) (by omega) ht
  let L : PowerSeries (ZMod p) :=
    PowerSeries.C (-3 : ZMod p) * logTrunc p (expDivSeries p)
  have hEdiv0 : PowerSeries.coeff 0 (expDivSeries p) = 1 :=
    coeff_zero_expDivSeries (by omega)
  have hL0 : PowerSeries.coeff 0 L = 0 := by
    dsimp only [L]
    rw [PowerSeries.coeff_C_mul, coeff_zero_logTrunc _ hEdiv0, mul_zero]
  have hL_odd : ∀ k, 3 ≤ k → k ≤ p - 2 → Odd k → PowerSeries.coeff k L = 0 := by
    intro k hk3 hkp2 hodd
    dsimp only [L]
    rw [PowerSeries.coeff_C_mul, coeff_logTrunc_expDivSeries_odd (by omega) hk3 hkp2 hodd,
      mul_zero]
  have hL_irreg : ∀ i ∈ bernoulliIrregularIndices p, PowerSeries.coeff (2 * i) L = 0 := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := (mem_bernoulliIrregularIndices_iff.mp hi).1
    have hbern0 : bernoulliMod p (2 * i) = 0 :=
      (bernoulliMod_even_eq_zero_iff_mem_irregular (by omega) hi1 hi2).mpr hi
    dsimp only [L]
    rw [PowerSeries.coeff_C_mul, coeff_logTrunc_expDivSeries_even (by omega) hi1 hi2,
      hbern0, mul_zero, mul_zero]
  obtain ⟨g_inf, hg_inf_ser, hg_inf_norm⟩ :=
    exists_circular_unit_vec hp7 L hL0 hL_odd hL_irreg
  let u_inf : ZMod p → ℤ := cycMul (cycPow cycOneSubX 3) g_inf
  have haug_u_inf : cycAug u_inf = 0 := by
    dsimp only [u_inf]
    rw [cycAug_mul, cycAug_pow, cycAug_oneSubX, zero_pow (by decide), zero_mul]
  have hser_u_inf : EqMod p (cycSeries p u_inf) (PowerSeries.X ^ 3) := by
    have hE3_0 : PowerSeries.coeff 0 ((expDivSeries p) ^ 3) = 1 := by
      have hE2_0 : PowerSeries.coeff 0 (expDivSeries p * expDivSeries p) = 1 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          hEdiv0, mul_one]
      rw [show (expDivSeries p) ^ 3 = (expDivSeries p * expDivSeries p) * expDivSeries p by ring,
        PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hE2_0, hEdiv0, mul_one]
    have hlog_E3 : EqMod p (logTrunc p ((expDivSeries p) ^ 3)) (-L) := by
      refine eqMod_trans (logTrunc_pow hEdiv0 3) ?_
      intro j _
      dsimp only [L]
      rw [Nat.cast_ofNat, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      ring
    have hexp_negL : EqMod p ((expDivSeries p) ^ 3) (expTrunc p (-L)) :=
      eqMod_trans (eqMod_symm (expTrunc_logTrunc hE3_0)) (eqMod_expTrunc hlog_E3)
    have hnegL0 : PowerSeries.coeff 0 (-L) = 0 := by rw [map_neg, hL0, neg_zero]
    have hprod_one : EqMod p ((expDivSeries p) ^ 3 * expTrunc p L) 1 := by
      refine eqMod_trans (eqMod_mul hexp_negL (eqMod_refl p _)) ?_
      have hadd := eqMod_symm (expTrunc_add hnegL0 hL0)
      rw [neg_add_cancel] at hadd
      have hexp0 : expTrunc p 0 = 1 := by
        unfold expTrunc
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
        have hr : ∑ j ∈ (Finset.range p).erase 0,
            PowerSeries.C (((j.factorial : ZMod p))⁻¹) * (0 : PowerSeries (ZMod p)) ^ j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [zero_pow (Finset.mem_erase.mp hj).1, mul_zero]
        rw [hr, add_zero]; simp
      rwa [hexp0] at hadd
    have hg_cancel : EqMod (p - 3) ((expDivSeries p) ^ 3 * cycSeries p g_inf) (-1) := by
      refine eqMod_trans
        (eqMod_mul (eqMod_refl (p - 3) _) (eqMod_mono (by omega) hg_inf_ser)) ?_
      intro j hj
      have hr : (expDivSeries p) ^ 3 * -expTrunc p L =
          -((expDivSeries p) ^ 3 * expTrunc p L) := by ring
      rw [hr, map_neg, map_neg, hprod_one j (by omega)]
    have hu_mul : EqMod p (cycSeries p u_inf)
        (-(PowerSeries.X ^ 3 * ((expDivSeries p) ^ 3 * cycSeries p g_inf))) := by
      dsimp only [u_inf]
      refine eqMod_trans (eqMod_cycSeries_mul _ _) ?_
      have h1 : EqMod p (cycSeries p (cycPow (cycOneSubX (p := p)) 3))
          ((-(PowerSeries.X * expDivSeries p)) ^ 3) := by
        rw [← cycSeries_oneSubX (p := p) (by omega)]
        exact eqMod_cycSeries_pow _ 3
      refine eqMod_trans (eqMod_mul h1 (eqMod_refl p _)) ?_
      intro j _
      have hr : (-(PowerSeries.X * expDivSeries p)) ^ 3 * cycSeries p g_inf =
          -(PowerSeries.X ^ 3 * ((expDivSeries p) ^ 3 * cycSeries p g_inf)) := by ring
      rw [hr]
    refine eqMod_trans hu_mul ?_
    intro k hk
    let S := (expDivSeries p) ^ 3 * cycSeries p g_inf
    have hX3 : PowerSeries.X ^ 3 * S =
        PowerSeries.X * (PowerSeries.X * (PowerSeries.X * S)) := by ring
    rw [map_neg, hX3, PowerSeries.coeff_X_pow]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp [PowerSeries.coeff_succ_X_mul]
      | succ k =>
        cases k with
        | zero => simp [PowerSeries.coeff_succ_X_mul]
        | succ j =>
          simp only [PowerSeries.coeff_succ_X_mul]
          have hj_lt : j < p - 3 := by omega
          rw [hg_cancel j hj_lt, map_neg, neg_neg, PowerSeries.coeff_one]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have hne3 : j + 1 + 1 + 1 ≠ 3 := by omega
            simp [hj0, hne3]
  have hcompat := mod_p_compat_of_series_X_cube (p := p) (by omega) d_slope hd_mod
    u_inf (by rw [haug_u_inf]; simp) hser_u_inf
  let s : ℤ := (p : ℤ) ^ 2 * m
  let π_inf : ZMod p → ℤ := fun y => u_inf y + (p : ℤ) * m
  let π_slope : ZMod p → ZMod p → ℤ := fun b z =>
    cycMul cycOneSubX (d_slope b) z + (p : ℤ) * m
  have hsum_inf : ∑ y : ZMod p, π_inf y = s := by
    dsimp only [π_inf, s]
    rw [Finset.sum_add_distrib, show (∑ y : ZMod p, u_inf y) = cycAug u_inf from rfl,
      haug_u_inf, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hsum_slope : ∀ b : ZMod p, ∑ z : ZMod p, π_slope b z = s := by
    intro b
    dsimp only [π_slope, s]
    rw [Finset.sum_add_distrib,
      show (∑ z : ZMod p, cycMul cycOneSubX (d_slope b) z) =
        cycAug (cycMul cycOneSubX (d_slope b)) from rfl,
      cycAug_mul, cycAug_oneSubX, zero_mul, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hmod_π : ∀ x y : ZMod p,
      (π_inf y : ZMod p) + (∑ b : ZMod p, (π_slope b (x + b * y) : ZMod p)) -
        (s : ZMod p) = 0 := by
    intro x y
    have h1 : (π_inf y : ZMod p) = (u_inf y : ZMod p) := by simp [π_inf]
    have h2 : ∀ b : ZMod p,
        (π_slope b (x + b * y) : ZMod p) =
          (cycMul cycOneSubX (d_slope b) (x + b * y) : ZMod p) :=
      fun b => by simp [π_slope]
    have h3 : (s : ZMod p) = 0 := by simp [s]
    rw [h1, Finset.sum_congr rfl (fun b _ => h2 b), h3, sub_zero]
    exact hcompat x y
  let F : ZMod p × ZMod p → ℤ := reconstructRank2Vec s π_inf π_slope
  obtain ⟨hsum_F, hproj_inf_F, hproj_slope_F⟩ :=
    reconstructRank2Vec_spec s π_inf π_slope hsum_inf hsum_slope hmod_π
  let v : ZMod (p ^ t) × ZMod p → ℤ := mixedPullbackVec p t F
  refine ⟨v, ?_, ?_⟩
  · dsimp only [v]
    rw [sum_mixedPullbackVec hp.two_le (by omega) F, hsum_F]
    dsimp only [s]
    rw [show t + 1 = (t - 1) + 2 by omega, pow_add]
    ring
  · dsimp only [v]
    rw [groupDet_mixedPullbackVec_eq hp (by omega) F]
    let W := mixedCompanionRank2Vec p t F
    obtain ⟨hW_inf, hW_slope⟩ := lineProj_mixedCompanionRank2Vec (t := t) F
    let K := (Polynomial.cyclotomic p ℚ).SplittingField
    obtain ⟨ζ, hζ⟩ := exists_charZero_primitiveRoot p hp
    have hdet_W : groupDet W = (p : ℤ) ^ (t * p + 5) * m := by
      have hcast := groupDet_zmod_prod_eq_line_norms (K := K) hp hζ W
      have hsum_W : ∑ u : ZMod p × ZMod p, W u = (p : ℤ) ^ (t + 1) * m := by
        dsimp only [W]
        rw [sum_mixedCompanionRank2Vec F, hsum_F]
        dsimp only [s]
        rw [show t + 1 = (t - 1) + 2 by omega, pow_add]
        ring
      have hzero_sum : ∀ c : ZMod p, c ≠ 0 → (∑ z : ZMod p, ζ ^ (c * z).val) = 0 := by
        intro c hc0
        let ec : ZMod p ≃ ZMod p :=
          { toFun := fun z => c * z
            invFun := fun z => c⁻¹ * z
            left_inv := fun z => inv_mul_cancel_left₀ hc0 z
            right_inv := fun z => mul_inv_cancel_left₀ hc0 z }
        rw [Fintype.sum_equiv ec (fun z => ζ ^ (c * z).val) (fun w => ζ ^ w.val) (fun _ => rfl)]
        exact sum_zmod_pow_primitiveRoot_eq_zero hp hζ
      have hcard_erase : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have hprod_inf :
          (∏ c ∈ Finset.univ.erase (0 : ZMod p),
            ∑ y : ZMod p, (lineProjInf W y : K) * ζ ^ (c * y).val) =
            (p : K) ^ ((t - 1) * (p - 1) + 3) := by
        have hWi : ∀ y : ZMod p, lineProjInf W y = (p : ℤ) ^ (t - 1) * π_inf y := by
          intro y; dsimp only [W, F]; rw [hW_inf y, hproj_inf_F y]
        have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
            (∑ y : ZMod p, (lineProjInf W y : K) * ζ ^ (c * y).val) =
              ((p : K) ^ (t - 1) * (1 - ζ ^ c.val) ^ 3) * cycEval ζ c g_inf := by
          intro c hc
          simp_rw [hWi]
          dsimp only [π_inf]
          have hcast_p : ∀ y : ZMod p,
              (((p : ℤ) ^ (t - 1) * (u_inf y + (p : ℤ) * m) : ℤ) : K) * ζ ^ (c * y).val =
                (p : K) ^ (t - 1) *
                  (((u_inf y : K) * ζ ^ (c * y).val) +
                    ((p : K) * (m : K)) * ζ ^ (c * y).val) := by
            intro y; dsimp only [K]; push_cast; ring
          simp_rw [hcast_p]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            hzero_sum c (Finset.mem_erase.mp hc).1, mul_zero, add_zero]
          change (p : K) ^ (t - 1) * cycEval ζ c u_inf = _
          dsimp only [u_inf]
          rw [cycEval_mul hζ.pow_eq_one, cycEval_pow hζ.pow_eq_one, cycEval_oneSubX,
            mul_assoc]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, hg_inf_norm hζ, mul_one,
          Finset.prod_mul_distrib, Finset.prod_const, hcard_erase, ← pow_mul,
          Finset.prod_pow, prod_one_sub_pow_primitiveRoot hp hζ, ← pow_add]
      have hprod_slope :
          (∏ b : ZMod p, ∏ c ∈ Finset.univ.erase (0 : ZMod p),
            ∑ z : ZMod p, (lineProjSlope W b z : K) * ζ ^ (c * z).val) = (p : K) ^ p := by
        have hper_b : ∀ b : ZMod p,
            (∏ c ∈ Finset.univ.erase (0 : ZMod p),
              ∑ z : ZMod p, (lineProjSlope W b z : K) * ζ ^ (c * z).val) = (p : K) := by
          intro b
          have hw_line : ∀ z : ZMod p,
              lineProjSlope W b z =
                cycMul cycOneSubX (w_slope b) z + (p : ℤ) ^ t * m := by
            intro z
            dsimp only [W, F]
            rw [hW_slope b z, hproj_slope_F b z]
            dsimp only [π_slope]
            have hconv : cycMul cycOneSubX (w_slope b) z =
                cycOneSubX z + (p : ℤ) ^ (t - 1) * cycMul cycOneSubX (d_slope b) z := by
              unfold cycMul
              simp_rw [hw_eq b, mul_add]
              rw [Finset.sum_add_distrib]
              congr 1
              · change cycMul cycOneSubX cycOne z = cycOneSubX z
                exact congrFun (cycMul_one cycOneSubX) z
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
            rw [hconv]
            have hpt : (p : ℤ) ^ (t - 1) * ((p : ℤ) * m) = (p : ℤ) ^ t * m := by
              conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
              ring
            linarith
          have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
              (∑ z : ZMod p, (lineProjSlope W b z : K) * ζ ^ (c * z).val) =
                (1 - ζ ^ c.val) * cycEval ζ c (w_slope b) := by
            intro c hc
            simp_rw [hw_line, Int.cast_add, add_mul]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum,
              hzero_sum c (Finset.mem_erase.mp hc).1, mul_zero, add_zero]
            change cycEval ζ c (cycMul cycOneSubX (w_slope b)) = _
            rw [cycEval_mul hζ.pow_eq_one, cycEval_oneSubX]
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
            prod_one_sub_pow_primitiveRoot hp hζ, hw_norm b hζ, mul_one]
        simp_rw [hper_b]
        rw [Finset.prod_const, Finset.card_univ, ZMod.card]
      rw [hsum_W, hprod_inf, hprod_slope] at hcast
      have hrhs : (((p : ℤ) ^ (t + 1) * m : ℤ) : K) *
          (p : K) ^ ((t - 1) * (p - 1) + 3) * (p : K) ^ p =
          (((p : ℤ) ^ (t * p + 5) * m : ℤ) : K) := by
        have hexp_eq : t * p + 5 = (t + 1) + ((t - 1) * (p - 1) + 3) + p := by
          zify [show 1 ≤ t by omega, show 1 ≤ p by omega]
          ring
        have hz : ((p : ℤ) ^ (t + 1) * m) *
            (p : ℤ) ^ ((t - 1) * (p - 1) + 3) * (p : ℤ) ^ p =
            (p : ℤ) ^ (t * p + 5) * m := by
          rw [hexp_eq, pow_add, pow_add]
          ring
        dsimp only [K]
        rw [← hz]
        push_cast
        ring
      rw [hrhs] at hcast
      exact Int.cast_injective hcast
    change (p : ℤ) ^ ((t - 1) * p) * groupDet W = (p : ℤ) ^ (2 * t * p - p + 5) * m
    have hexp_tot : (t - 1) * p + (t * p + 5) = 2 * t * p - p + 5 := by
      have h2 : p ≤ 2 * t * p := by
        calc
          p = 1 * p := (one_mul p).symm
          _ ≤ (2 * t) * p := Nat.mul_le_mul_right p (by omega)
      zify [show 1 ≤ t by omega, h2]
      ring
    rw [hdet_W, ← mul_assoc, ← pow_add, hexp_tot]

end TruthMines.MixedAbelianGroupDeterminants

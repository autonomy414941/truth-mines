module

public import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples
public import Mathlib.Analysis.PSeries

/-!
# Pairwise coprime smooth moduli and an integrable common-divisor weight

For a modulus `T` of bounded radical (`rad(T) ≤ 30`), the sum of `g^(1/4) * gcd(g, T) / g²` is
uniformly bounded across all finite sets of positive `g`. Writing `gcd(g, T)` as a square times a
squarefree divisor of `rad(T)` makes the bound independent of both `T` and the exponents in its
factorization.
-/

open Filter Real Finset
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting

/-- Pairwise coprime `{2, 3, 5}`-smooth divisibility constraints for Mazur lower-bound lattices. -/
structure Moduli where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  ab : Nat.Coprime a b
  ac : Nat.Coprime a c
  bc : Nat.Coprime b c
  ra : ABC.radical a ≤ 2
  rb : ABC.radical b ≤ 3
  rc : ABC.radical c ≤ 5

namespace Moduli

def volume (M : Moduli) := M.a * M.b * M.c

lemma positive (M : Moduli) : 0 < M.volume := Nat.mul_pos (Nat.mul_pos M.ha M.hb) M.hc

def Member (M : Moduli) (X : ℝ) (u : Signed) : Prop :=
  Solution u ∧ (peak u : ℝ) ≤ X ∧ M.a ∣ u.1.natAbs ∧ M.b ∣ u.2.1.natAbs ∧ M.c ∣ u.2.2.natAbs

variable {M : Moduli} {X : ℝ} {u : Signed} {g : ℕ}

lemma costs (h : M.Member X (dilate g u)) (hg : 0 < g) (hu : Solution u) :
    ABC.radical u.1.natAbs * M.a ≤ 2 * Nat.gcd g M.a * u.1.natAbs ∧
    ABC.radical u.2.1.natAbs * M.b ≤ 3 * Nat.gcd g M.b * u.2.1.natAbs ∧
    ABC.radical u.2.2.natAbs * M.c ≤ 5 * Nat.gcd g M.c * u.2.2.natAbs := by
  obtain ⟨_, _, ha, hb, hc⟩ := h
  simp only [dilate, Int.natAbs_mul, Int.natAbs_natCast] at ha hb hc
  obtain ⟨h₁, h₂, h₃⟩ := magnitude_pos hu
  exact ⟨radical_after_division hg h₁ ha M.ra, radical_after_division hg h₂ hb M.rb,
    radical_after_division hg h₃ hc M.rc⟩

lemma product_cost (h : M.Member X (dilate g u)) (hg : 0 < g) (hu : Solution u) :
    productRad u * M.volume ≤ 30 * Nat.gcd g M.volume * peak u ^ 3 := by
  obtain ⟨ha, hb, hc⟩ := costs h hg hu
  have hp : productRad u ≤
      ABC.radical u.1.natAbs * ABC.radical u.2.1.natAbs * ABC.radical u.2.2.natAbs := by
    exact_mod_cast productRad_le u
  have hp' : u.1.natAbs * u.2.1.natAbs * u.2.2.natAbs ≤ peak u ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _)
      (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_right (le_max_right _ _))
  apply (Nat.mul_le_mul_right M.volume hp).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hp')
  rw [volume, (M.ac.mul_left M.bc).gcd_mul, M.ab.gcd_mul]
  convert Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc using 1 <;> ring

lemma volume_rad (M : Moduli) : ABC.radical M.volume ≤ 30 :=
  (radical_submul _ _).trans (Nat.mul_le_mul
    ((radical_submul _ _).trans (Nat.mul_le_mul M.ra M.rb)) M.rc)

end Moduli

private abbrev Code := Fin 31 × ℕ × ℕ

private def decode (i : Code) := i.2.1 ^ 2 * i.1.val * i.2.2

private def mass (i : Code) : ℝ := (i.2.1 : ℝ) ^ (-3/2 : ℝ) * (i.2.2 : ℝ) ^ (-3/2 : ℝ)

private lemma mass_nonneg (i : Code) : 0 ≤ mass i := by unfold mass; positivity

private lemma mass_summable : Summable mass := by
  have hp : Summable fun k : ℕ => (k : ℝ) ^ (-3/2 : ℝ) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hn : (0 : ℕ → ℝ) ≤ fun k : ℕ => (k : ℝ) ^ (-3/2 : ℝ) :=
    fun k => by change 0 ≤ _; positivity
  exact (summable_prod_of_nonneg (show 0 ≤ mass from mass_nonneg)).mpr
    ⟨fun _ => hp.mul_of_nonneg hp hn hn, (hasSum_fintype _).summable⟩

private lemma moment_le {g d b k : ℝ} (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hd : b ^ 2 ≤ d) (hg : g = d * k) :
    g ^ (1/4 : ℝ) * (d / g ^ 2) ≤ b ^ (-3/2 : ℝ) * k ^ (-3/2 : ℝ) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' := (sq_pos_of_pos hb').trans_le hd
  have hk' := zero_lt_one.trans_le hk
  have hg' : 0 < g := hg.symm ▸ mul_pos hd' hk'
  calc
    _ = d * g ^ (1/4 - 2 : ℝ) := by rw [rpow_sub hg', rpow_two]; ring
    _ = d ^ (-3/4 : ℝ) * k ^ (-7/4 : ℝ) := by
      rw [hg, mul_rpow hd'.le hk'.le, ← mul_assoc, mul_comm d (d ^ _), ← rpow_add_one hd'.ne']
      norm_num
    _ ≤ (b ^ 2) ^ (-3/4 : ℝ) * k ^ (-3/2 : ℝ) :=
      mul_le_mul (rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num))
        (rpow_le_rpow_of_exponent_le hk (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [← rpow_natCast_mul hb'.le]; norm_num

private lemma encode {T g : ℕ} (ht : 0 < T) (hr : ABC.radical T ≤ 30) (hg : 0 < g) :
    ∃ i : Code, g = decode i ∧
      (g : ℝ) ^ (1/4 : ℝ) * (Nat.gcd g T / (g : ℝ)^2) ≤ mass i := by
  have hd := Nat.gcd_pos_of_pos_left T hg
  obtain ⟨a, b, ha, hb, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hd
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left g T
  have hk' : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (by rw [← hk]; exact hg.ne'))
  have haT : a ∣ T := (dvd_of_mul_left_dvd (he ▸ Nat.gcd_dvd_right g T))
  have hl : a ≤ 30 := by
    rw [ABC.radical_eq] at hr
    exact (Nat.le_of_dvd (Nat.radical_pos T) ((hs.dvd_pow_iff_dvd ht.ne').mp
      (haT.trans (Nat.dvd_radical_pow_self ht.ne')))).trans hr
  refine ⟨(⟨a, by omega⟩, b, k), ?_, ?_⟩
  · exact hk.trans (congrArg (· * k) he.symm)
  · apply moment_le (b := b) (k := k) (by exact_mod_cast hb) (by exact_mod_cast hk')
    · exact_mod_cast (Nat.le_mul_of_pos_right (b ^ 2) ha).trans_eq he
    · exact_mod_cast hk

/-- A uniform moment bound with no divisor-function loss. -/
theorem gcd_moment :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, 0 < T → ABC.radical T ≤ 30 →
    ∀ s : Finset ℕ, (∀ g ∈ s, 0 < g) →
      ∑ g ∈ s, (g : ℝ) ^ (1/4 : ℝ) * (Nat.gcd g T / (g : ℝ)^2) ≤ D := by
  refine ⟨1 + ∑' i, mass i, add_pos_of_pos_of_nonneg zero_lt_one
    (tsum_nonneg mass_nonneg), ?_⟩
  intro T ht hr s hs
  choose! f hf hle using fun g hg => encode ht hr (hs g hg)
  have hinj : Set.InjOn f s := fun g hg k hk h =>
    (hf g hg).trans ((congrArg decode h).trans (hf k hk).symm)
  apply (sum_le_sum hle).trans
  rw [← sum_image hinj]
  exact (mass_summable.sum_le_tsum _ (fun i _ => mass_nonneg i)).trans
    (le_add_of_nonneg_left zero_le_one)

end TruthMines.Results.AbcCounting

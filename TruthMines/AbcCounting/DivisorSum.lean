import TruthMines.AbcCounting.Division
import Mathlib.Analysis.PSeries

/-!
# An integrable common-divisor weight

For a modulus T of bounded radical the sum of gcd(g,T) / g² has
a uniformly bounded positive moment. Write gcd(g,T) as a square
times a squarefree divisor of rad(T). This makes the proof independent
of both the size of T and the exponents in its factorization.
-/

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace AbcCounting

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
  obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hd
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left g T
  have hk' : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (by rw [← hk]; exact hg.ne'))
  have haT : a ∣ T := (dvd_of_mul_left_dvd (he ▸ Nat.gcd_dvd_right g T))
  have hl : a ≤ 30 := by
    rw [ABC.radical_eq] at hr
    exact (Nat.le_of_dvd (Nat.radical_pos T) ((hs.dvd_pow_iff_dvd ht.ne').mp
      (haT.trans (Nat.dvd_radical_pow_self ht.ne')))).trans hr
  refine ⟨(⟨a,by omega⟩,b,k), ?_, ?_⟩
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

lemma Moduli.volume_rad (M : Moduli) : ABC.radical M.volume ≤ 30 :=
  (radical_submul _ _).trans (Nat.mul_le_mul
    ((radical_submul _ _).trans (Nat.mul_le_mul M.ra M.rb)) M.rc)

end AbcCounting

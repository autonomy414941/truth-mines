import Mathlib.Data.ZMod.Basic
import TruthMines.UnconditionalPrimeGaps.SiegelZeroWTrickElimination
import TruthMines.UnconditionalPrimeGaps.UnconditionalBombieriVinogradov
import TruthMines.UnconditionalPrimeGaps.PrimeGapDefsAndTuples
import TruthMines.UnconditionalPrimeGaps.TotientKappaAsymptotics
import TruthMines.UnconditionalPrimeGaps.SimplexLatticeAsymptotics
import TruthMines.UnconditionalPrimeGaps.SelbergDiagonalization

/-!
# Excised Wheel CRT Infrastructure and Ordinary Divisor Majorant (`S₁`)

Wheel-excision (`W' = W₀ * p_bad`), Chinese Remainder Theorem progression coupling, prime-shifted
progression approximations via `thetaAP`, and the unconditional multidimensional Selberg upper bound
(`sieveS1_upper_bound`) shared by the two-array and probed three-array prime sieves.
-/

set_option autoImplicit false

open scoped BigOperators
open Filter MeasureTheory TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 2: Fixed Wheel `W₀` and Excised Wheel `W' = W₀ * p_bad` Properties -/

lemma wheelModulus_ge_one (w₀ : ℕ) : 1 ≤ wheelModulus w₀ :=
  wheelModulus_pos w₀

lemma dvd_wheelModulus_of_prime_le {w₀ p : ℕ} (hp : Nat.Prime p) (hle : p ≤ w₀) :
    p ∣ wheelModulus w₀ := by
  unfold wheelModulus
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hle⟩, hp⟩)

lemma squarefree_wheelModulus (w₀ : ℕ) : Squarefree (wheelModulus w₀) := by
  unfold wheelModulus
  suffices ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → Squarefree (∏ p ∈ S, p) from
    this _ (fun _ hp => (Finset.mem_filter.mp hp).2)
  intro S hS
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right (fun q hq =>
        hp.coprime_iff_not_dvd.mpr (fun hd =>
          hpT (((hT q hq).dvd_iff_eq hp.ne_one).mp hd ▸ hq)))
    rw [Finset.prod_cons, Nat.squarefree_mul_iff]
    exact ⟨hcop, hp.squarefree, ih hT⟩

lemma prime_le_of_dvd_wheelModulus {w₀ p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ wheelModulus w₀) :
    p ≤ w₀ := by
  unfold wheelModulus at hdvd
  obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
  rcases Finset.mem_filter.mp hqS with ⟨hqIcc, hq_pr⟩
  have heq : q = p := (hq_pr.dvd_iff_eq hp.ne_one).mp hpq
  exact heq ▸ (Finset.mem_Icc.mp hqIcc).2

lemma coprime_wheelModulus_of_prime_gt {w₀ p : ℕ} (hp : Nat.Prime p) (hgt : w₀ < p) :
    Nat.Coprime (wheelModulus w₀) p := by
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have hle := prime_le_of_dvd_wheelModulus hp hdvd
  omega

lemma card_primeFactors_wheelModulus_mul_prime_le {w₀ p_bad : ℕ} (hp : Nat.Prime p_bad) :
    (wheelModulus w₀ * p_bad).primeFactors.card ≤ w₀ + 1 := by
  classical
  have hsub : (wheelModulus w₀ * p_bad).primeFactors ⊆ insert p_bad (Finset.Icc 1 w₀) := by
    intro q hq
    rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, _⟩
    rcases hq_pr.dvd_mul.mp hq_dvd with hqW | hqp
    · exact Finset.mem_insert_of_mem
        (Finset.mem_Icc.mpr ⟨hq_pr.pos, prime_le_of_dvd_wheelModulus hq_pr hqW⟩)
    · have heq : p_bad = q := (hp.dvd_iff_eq hq_pr.ne_one).mp hqp
      exact heq ▸ Finset.mem_insert_self p_bad _
  calc (wheelModulus w₀ * p_bad).primeFactors.card
      ≤ (insert p_bad (Finset.Icc 1 w₀)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 w₀).card + 1 := Finset.card_insert_le _ _
    _ ≤ w₀ + 1 := by simp [Nat.card_Icc]

lemma totient_div_excised_wheel {w₀ p_bad : ℕ} (hw₀ : 2 ≤ w₀) (hp : Nat.Prime p_bad)
    (hgt : w₀ < p_bad) :
    let W₀ := wheelModulus w₀
    let W' := W₀ * p_bad
    ((W'.totient : ℝ) / (W' : ℝ) =
      ((W₀.totient : ℝ) / (W₀ : ℝ)) * (1 - 1 / (p_bad : ℝ))) ∧
    (((W₀.totient : ℝ) / (W₀ : ℝ)) / 2 ≤ (W'.totient : ℝ) / (W' : ℝ)) ∧
    ((W'.totient : ℝ) / (W' : ℝ) ≤ 1) ∧
    (1 - 1 / (w₀ : ℝ) ≤
      ((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) := by
  intro W₀ W'
  have hW₀1 : 1 ≤ W₀ := wheelModulus_ge_one w₀
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hW₀_tot_pos : (0 : ℝ) < (W₀.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hW₀1
  have hp_pos : (0 : ℝ) < (p_bad : ℝ) := by exact_mod_cast hp.pos
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by positivity
  have hcop : Nat.Coprime W₀ p_bad := coprime_wheelModulus_of_prime_gt hp hgt
  have htot : (W'.totient : ℝ) = (W₀.totient : ℝ) * ((p_bad : ℝ) - 1) := by
    dsimp [W']
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le,
      Nat.cast_one]
  have hW'_cast : (W' : ℝ) = (W₀ : ℝ) * (p_bad : ℝ) := by dsimp [W']; exact Nat.cast_mul _ _
  have hratio : (W'.totient : ℝ) / (W' : ℝ) =
      ((W₀.totient : ℝ) / (W₀ : ℝ)) * (1 - 1 / (p_bad : ℝ)) := by
    rw [htot, hW'_cast]
    field_simp [hW₀_pos.ne', hp_pos.ne']
  have hp_ge2 : (2 : ℝ) ≤ (p_bad : ℝ) := by exact_mod_cast hp.two_le
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / (p_bad : ℝ) := by
    have : 1 / (p_bad : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge2
    linarith
  have hw₀_le_p : (w₀ : ℝ) ≤ (p_bad : ℝ) := by exact_mod_cast hgt.le
  have hw_inv : 1 - 1 / (w₀ : ℝ) ≤ 1 - 1 / (p_bad : ℝ) := by
    have : 1 / (p_bad : ℝ) ≤ 1 / (w₀ : ℝ) := one_div_le_one_div_of_le hw₀_pos hw₀_le_p
    linarith
  refine ⟨hratio, ?_, ?_, ?_⟩
  · rw [hratio]
    have hnn : 0 ≤ (W₀.totient : ℝ) / (W₀ : ℝ) := div_nonneg hW₀_tot_pos.le hW₀_pos.le
    calc ((W₀.totient : ℝ) / (W₀ : ℝ)) / 2
        = ((W₀.totient : ℝ) / (W₀ : ℝ)) * (1 / 2) := by ring
      _ ≤ ((W₀.totient : ℝ) / (W₀ : ℝ)) * (1 - 1 / (p_bad : ℝ)) :=
          mul_le_mul_of_nonneg_left hhalf hnn
  · have hle : W'.totient ≤ W' := Nat.totient_le W'
    have hW'_pos : (0 : ℝ) < (W' : ℝ) := by rw [hW'_cast]; positivity
    exact (div_le_one hW'_pos).mpr (by exact_mod_cast hle)
  · rw [hratio]
    have hcancel : ((W₀ : ℝ) / (W₀.totient : ℝ)) *
        (((W₀.totient : ℝ) / (W₀ : ℝ)) * (1 - 1 / (p_bad : ℝ))) =
        1 - 1 / (p_bad : ℝ) := by
      field_simp [hW₀_pos.ne', hW₀_tot_pos.ne']
    rw [hcancel]
    exact hw_inv

/-! ## Section 3: Pairwise Coprimality on `n ≡ v₀ [MOD W₀]` and Multi-Modulus CRT -/

private lemma coprime_of_modEq_pos {x y m : ℕ} (hm : 1 ≤ m) (hmod : x ≡ y [MOD m])
    (hcop : Nat.Coprime y m) : Nat.Coprime x m := by
  have : NeZero m := ⟨by omega⟩
  have hz : (x : ZMod m) = (y : ZMod m) := (ZMod.natCast_eq_natCast_iff x y m).mpr hmod
  have hu : IsUnit (y : ZMod m) := (ZMod.isUnit_iff_coprime y m).mpr hcop
  rw [← hz] at hu
  exact (ZMod.isUnit_iff_coprime x m).mp hu

lemma shifts_coprime_of_wheel_basepoint {n_dim w₀ W₀ v₀ : ℕ}
    (hW₀1 : 1 ≤ W₀) (hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀)
    {h_vec : Fin n_dim → ℕ} (hinj : Function.Injective h_vec)
    (hh_le : ∀ i : Fin n_dim, h_vec i ≤ w₀)
    (hv₀ : ∀ i : Fin n_dim, Nat.Coprime (v₀ + h_vec i) W₀)
    {n : ℕ} (hn : n ≡ v₀ [MOD W₀]) :
    (∀ i : Fin n_dim, Nat.Coprime (n + h_vec i) W₀) ∧
    (∀ i j : Fin n_dim, i ≠ j → Nat.Coprime (n + h_vec i) (n + h_vec j)) := by
  have hcopW : ∀ i : Fin n_dim, Nat.Coprime (n + h_vec i) W₀ := fun i =>
    coprime_of_modEq_pos hW₀1 (hn.add_right (h_vec i)) (hv₀ i)
  refine ⟨hcopW, fun i j hij => ?_⟩
  by_contra hnot
  change Nat.gcd (n + h_vec i) (n + h_vec j) ≠ 1 at hnot
  let g := Nat.gcd (n + h_vec i) (n + h_vec j)
  let p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hnot
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpi : p ∣ n + h_vec i := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpj : p ∣ n + h_vec j := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hp_gt : w₀ < p := by
    by_contra hle; push Not at hle
    exact hp.not_dvd_one ((hcopW i).gcd_eq_one ▸ Nat.dvd_gcd hpi (hW₀_wheel p hp hle))
  have hne_val : h_vec i ≠ h_vec j := fun heq => hij (hinj heq)
  rcases lt_trichotomy (h_vec i) (h_vec j) with hlt | heq | hgt
  · have hsub_dvd : p ∣ (n + h_vec j) - (n + h_vec i) :=
      Nat.dvd_sub hpj hpi
    have hsub_eq : (n + h_vec j) - (n + h_vec i) = h_vec j - h_vec i := by omega
    rw [hsub_eq] at hsub_dvd
    have hp_le : p ≤ h_vec j - h_vec i := Nat.le_of_dvd (by omega) hsub_dvd
    have := hh_le j
    omega
  · exact absurd heq hne_val
  · have hsub_dvd : p ∣ (n + h_vec i) - (n + h_vec j) :=
      Nat.dvd_sub hpi hpj
    have hsub_eq : (n + h_vec i) - (n + h_vec j) = h_vec i - h_vec j := by omega
    rw [hsub_eq] at hsub_dvd
    have hp_le : p ≤ h_vec i - h_vec j := Nat.le_of_dvd (by omega) hsub_dvd
    have := hh_le i
    omega

private lemma crt_fin_system :
    ∀ (m : ℕ) (moduli : Fin m → ℕ) (res : Fin m → ℕ),
      Pairwise (fun j₁ j₂ => Nat.Coprime (moduli j₁) (moduli j₂)) →
      ∃ a : ℕ, ∀ n : ℕ,
        (∀ j : Fin m, n ≡ res j [MOD moduli j]) ↔ n ≡ a [MOD ∏ j : Fin m, moduli j]
  | 0, _, _, _ =>
      ⟨0, fun n => by simp [Nat.modEq_one]⟩
  | m + 1, moduli, res, hpw => by
      have hpw_tail : Pairwise (fun j₁ j₂ : Fin m => Nat.Coprime (moduli j₁.succ) (moduli j₂.succ)) :=
        fun j₁ j₂ hj => hpw (Fin.succ_inj.not.mpr hj)
      obtain ⟨a', ha'⟩ := crt_fin_system m (fun j => moduli j.succ) (fun j => res j.succ) hpw_tail
      have hcop0 : Nat.Coprime (moduli 0) (∏ j : Fin m, moduli j.succ) :=
        Nat.Coprime.prod_right (fun j _ => hpw (Fin.succ_ne_zero j).symm)
      let crt := Nat.chineseRemainder hcop0 (res 0) a'
      refine ⟨crt.1, fun n => ?_⟩
      rw [Fin.prod_univ_succ, ← Nat.modEq_and_modEq_iff_modEq_mul hcop0]
      constructor
      · intro hall
        exact ⟨(hall 0).trans crt.2.1.symm, ((ha' n).mp (fun j => hall j.succ)).trans crt.2.2.symm⟩
      · rintro ⟨h0, hrest⟩ j
        refine Fin.cases ?_ ?_ j
        · exact h0.trans crt.2.1
        · intro j'
          exact (ha' n).mpr (hrest.trans crt.2.2) j'

private lemma dvd_add_iff_modEq_compl {l h n : ℕ} (hl : 1 ≤ l) :
    l ∣ n + h ↔ n ≡ l - (h % l) [MOD l] := by
  have hmod_lt : h % l < l := Nat.mod_lt h hl
  have hsum : (l - (h % l)) + h = l * (1 + h / l) := by
    have hdiv := (Nat.div_add_mod h l).symm
    have h1 : (l - h % l) + (h % l) = l := Nat.sub_add_cancel hmod_lt.le
    calc (l - h % l) + h = (l - h % l) + (l * (h / l) + h % l) := by conv_lhs => rhs; rw [hdiv]
      _ = ((l - h % l) + h % l) + l * (h / l) := by ring
      _ = l + l * (h / l) := by rw [h1]
      _ = l * (1 + h / l) := by ring
  have hzero : ((l - (h % l)) + h) % l = 0 := by
    rw [hsum, Nat.mul_mod_right]
  constructor
  · intro hdvd
    have hn0 : (n + h) % l = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmeq : n + h ≡ (l - (h % l)) + h [MOD l] := by
      unfold Nat.ModEq; rw [hn0, hzero]
    exact hmeq.add_right_cancel' h
  · intro hmeq
    have hadd : n + h ≡ (l - (h % l)) + h [MOD l] := hmeq.add_right h
    unfold Nat.ModEq at hadd
    rw [hzero] at hadd
    exact Nat.dvd_of_mod_eq_zero hadd

theorem crt_wheel_and_tuple {m W₀ : ℕ} (v₀ : ℕ) (l h_shift : Fin m → ℕ)
    (hl1 : ∀ j : Fin m, 1 ≤ l j)
    (hlW : ∀ j : Fin m, Nat.Coprime (l j) W₀)
    (hpw : Pairwise (fun j₁ j₂ => Nat.Coprime (l j₁) (l j₂))) :
    ∃ a_CRT : ℕ, ∀ n : ℕ,
      (n ≡ v₀ [MOD W₀] ∧ ∀ j : Fin m, l j ∣ n + h_shift j) ↔
        n ≡ a_CRT [MOD W₀ * ∏ j : Fin m, l j] := by
  obtain ⟨a_tup, ha_tup⟩ :=
    crt_fin_system m l (fun j => l j - (h_shift j % l j)) hpw
  have hcopW : Nat.Coprime W₀ (∏ j : Fin m, l j) :=
    Nat.Coprime.prod_right (fun j _ => (hlW j).symm)
  let crt := Nat.chineseRemainder hcopW v₀ a_tup
  refine ⟨crt.1, fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcopW]
  have hdvd_iff : (∀ j : Fin m, l j ∣ n + h_shift j) ↔ n ≡ a_tup [MOD ∏ j : Fin m, l j] := by
    rw [← ha_tup n]
    exact ⟨fun h j => (dvd_add_iff_modEq_compl (hl1 j)).mp (h j),
      fun h j => (dvd_add_iff_modEq_compl (hl1 j)).mpr (h j)⟩
  rw [hdvd_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans crt.2.1.symm, h2.trans crt.2.2.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1.trans crt.2.1, h2.trans crt.2.2⟩⟩

/-! ## Section 4: Progression Count in `(X, 2X]` and `thetaAP` Difference Identity -/

private lemma card_range_modEq_bounds (M : ℕ) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    M / q ≤ ((Finset.range M).filter (fun n => n ≡ a [MOD q])).card ∧
    ((Finset.range M).filter (fun n => n ≡ a [MOD q])).card ≤ M / q + 1 := by
  let r := a % q
  have hr_lt : r < q := Nat.mod_lt a hq
  constructor
  · have hmaps : Set.MapsTo (fun t => q * t + r) ↑(Finset.range (M / q))
        ↑((Finset.range M).filter (fun n => n ≡ a [MOD q])) := by
      intro t ht
      have ht_lt : t < M / q := Finset.mem_range.mp (Finset.mem_coe.mp ht)
      have hqt_lt : q * t + r < M := by
        have h1 : q * (t + 1) ≤ q * (M / q) := Nat.mul_le_mul_left q ht_lt
        have h2 : q * (M / q) ≤ M := Nat.mul_div_le M q
        calc q * t + r < q * t + q := Nat.add_lt_add_left hr_lt _
          _ = q * (t + 1) := by ring
          _ ≤ M := le_trans h1 h2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqt_lt, ?_⟩)
      unfold Nat.ModEq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hinj : Set.InjOn (fun t => q * t + r) ↑(Finset.range (M / q)) := by
      intro t₁ _ t₂ _ heq
      have hmul : q * t₁ = q * t₂ := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hq hmul
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
  · have hmaps : Set.MapsTo (fun n => n / q)
        ↑((Finset.range M).filter (fun n => n ≡ a [MOD q]))
        ↑(Finset.range (M / q + 1)) := by
      intro n hn
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hn_lt, _⟩
      have hdiv_le : n / q ≤ M / q := Nat.div_le_div_right (Finset.mem_range.mp hn_lt).le
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_le))
    have hinj : Set.InjOn (fun n => n / q)
        ↑((Finset.range M).filter (fun n => n ≡ a [MOD q])) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hm₁ : n₁ % q = a % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
      dsimp only at heq
      have hm₂ : n₂ % q = a % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
      calc n₁ = q * (n₁ / q) + n₁ % q := (Nat.div_add_mod n₁ q).symm
        _ = q * (n₂ / q) + n₂ % q := by rw [heq, hm₁, hm₂]
        _ = n₂ := Nat.div_add_mod n₂ q
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

lemma abs_card_Ioc_modEq_sub_div_le (X : ℕ) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    |(((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
        (X : ℝ) / (q : ℝ)| ≤ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsdiff : (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q]) =
      ((Finset.range (2 * X + 1)).filter (fun n => n ≡ a [MOD q])) \
        ((Finset.range (X + 1)).filter (fun n => n ≡ a [MOD q])) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨fun ⟨⟨h1, h2⟩, hm⟩ => ⟨⟨by omega, hm⟩, fun ⟨h3, _⟩ => by omega⟩,
      fun ⟨⟨h2, hm⟩, hnot⟩ => ⟨⟨by by_contra hle; exact hnot ⟨by omega, hm⟩, by omega⟩, hm⟩⟩
  have hsub : ((Finset.range (X + 1)).filter (fun n => n ≡ a [MOD q])) ⊆
      ((Finset.range (2 * X + 1)).filter (fun n => n ≡ a [MOD q])) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hr, hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hm⟩
  have hcard_eq : (((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q])).card : ℝ) =
      (((Finset.range (2 * X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
        (((Finset.range (X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) := by
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rcases card_range_modEq_bounds (2 * X + 1) hq a with ⟨h2_lo, h2_hi⟩
  rcases card_range_modEq_bounds (X + 1) hq a with ⟨h1_lo, h1_hi⟩
  have hdiv_bounds : ∀ M : ℕ,
      (M : ℝ) / (q : ℝ) - 1 ≤ ((M / q : ℕ) : ℝ) ∧ ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
    intro M
    have hdm := (Nat.div_add_mod M q).symm
    have hlt : ((M % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt M hq
    have hnn : (0 : ℝ) ≤ ((M % q : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcast : (M : ℝ) = (q : ℝ) * ((M / q : ℕ) : ℝ) + ((M % q : ℕ) : ℝ) := by exact_mod_cast hdm
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hq_pos]
      linarith
    · rw [le_div_iff₀ hq_pos]
      linarith
  rcases hdiv_bounds (2 * X + 1) with ⟨hd2_lo, hd2_hi⟩
  rcases hdiv_bounds (X + 1) with ⟨hd1_lo, hd1_hi⟩
  have hc2_lo : ((2 * X + 1 : ℕ) : ℝ) / (q : ℝ) - 1 ≤
      (((Finset.range (2 * X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) :=
    hd2_lo.trans (by exact_mod_cast h2_lo)
  have hc2_hi : (((Finset.range (2 * X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤
      ((2 * X + 1 : ℕ) : ℝ) / (q : ℝ) + 1 := by
    have : (((Finset.range (2 * X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤
        ((2 * X + 1) / q : ℕ) + 1 := by exact_mod_cast h2_hi
    linarith
  have hc1_lo : ((X + 1 : ℕ) : ℝ) / (q : ℝ) - 1 ≤
      (((Finset.range (X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) :=
    hd1_lo.trans (by exact_mod_cast h1_lo)
  have hc1_hi : (((Finset.range (X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤
      ((X + 1 : ℕ) : ℝ) / (q : ℝ) + 1 := by
    have : (((Finset.range (X + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤
        ((X + 1) / q : ℕ) + 1 := by exact_mod_cast h1_hi
    linarith
  have hdiff_div : ((2 * X + 1 : ℕ) : ℝ) / (q : ℝ) - ((X + 1 : ℕ) : ℝ) / (q : ℝ) =
      (X : ℝ) / (q : ℝ) := by
    push_cast; ring
  rw [hcard_eq, abs_le]
  constructor <;> linarith

lemma sum_Ioc_primeLog_shift_modEq_eq_thetaAP_sub {X : ℕ} (hX : 1 ≤ X) (h q a : ℕ) :
    (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q]), primeLog (n + h)) =
      thetaAP (2 * X + h) q (a + h) - thetaAP (X + h) q (a + h) := by
  have hbij : (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q]), primeLog (n + h)) =
      ∑ m ∈ (Finset.Ioc (X + h) (2 * X + h)).filter (fun m => m ≡ a + h [MOD q]),
        primeLog m := by
    refine Finset.sum_bij (fun n _ => n + h) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIoc, hm⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hm.add_right h⟩
    · intro n₁ _ n₂ _ heq
      exact Nat.add_right_cancel heq
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hIoc, hmeq⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨h1, h2⟩
      refine ⟨m - h, ?_, Nat.sub_add_cancel (by omega)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      have : (m - h) + h ≡ a + h [MOD q] := by rwa [Nat.sub_add_cancel (by omega)]
      exact this.add_right_cancel' h
  rw [hbij]
  unfold thetaAP
  have hsub : ((Finset.Icc 1 (X + h)).filter (fun m => m ≡ a + h [MOD q])) ⊆
      ((Finset.Icc 1 (2 * X + h)).filter (fun m => m ≡ a + h [MOD q])) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hIcc, hmeq⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hmeq⟩
  have hsdiff : ((Finset.Ioc (X + h) (2 * X + h)).filter (fun m => m ≡ a + h [MOD q])) =
      ((Finset.Icc 1 (2 * X + h)).filter (fun m => m ≡ a + h [MOD q])) \
        ((Finset.Icc 1 (X + h)).filter (fun m => m ≡ a + h [MOD q])) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hm⟩
      exact ⟨⟨⟨by omega, h2⟩, hm⟩, fun ⟨⟨_, h3⟩, _⟩ => by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, hm⟩, hnot⟩
      exact ⟨⟨by by_contra hle; exact hnot ⟨⟨h1, by omega⟩, hm⟩, h2⟩, hm⟩
  rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]

lemma abs_sum_Ioc_primeLog_shift_sub_main_le {X q : ℕ} (hX : 1 ≤ X) (hq : 1 ≤ q)
    (h a : ℕ) (hcop : Nat.Coprime (a + h) q) :
    |(∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q]), primeLog (n + h)) -
        (X : ℝ) / (q.totient : ℝ)| ≤
      maxThetaAPDiscrepancy (2 * X + h) q + maxThetaAPDiscrepancy (X + h) q := by
  rw [sum_Ioc_primeLog_shift_modEq_eq_thetaAP_sub hX h q a]
  have hsplit :
      (thetaAP (2 * X + h) q (a + h) - thetaAP (X + h) q (a + h)) -
        (X : ℝ) / (q.totient : ℝ) =
      (thetaAP (2 * X + h) q (a + h) - ((2 * X + h : ℕ) : ℝ) / (q.totient : ℝ)) -
        (thetaAP (X + h) q (a + h) - ((X + h : ℕ) : ℝ) / (q.totient : ℝ)) := by
    push_cast; ring
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add
    (abs_thetaAP_sub_le_maxThetaAPDiscrepancy hq (a + h) hcop)
    (abs_thetaAP_sub_le_maxThetaAPDiscrepancy hq (a + h) hcop))

/-! ## Section 5: Sieve Sums `S₁`, `S₂^{(m)}`, Pigeonhole Bridge, and Sieve Bounds -/

private lemma coprime_lcm_left {a b c : ℕ} (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) :
    Nat.Coprime (Nat.lcm a b) c :=
  (ha.mul_left hb).coprime_dvd_left (Nat.lcm_dvd_mul a b)

private lemma coprime_lcm_right {c a b : ℕ} (ha : Nat.Coprime c a) (hb : Nat.Coprime c b) :
    Nat.Coprime c (Nat.lcm a b) :=
  (ha.mul_right hb).coprime_dvd_right (Nat.lcm_dvd_mul a b)

noncomputable def sieveFactor {k : ℕ} (W' : ℕ) (R : ℝ)
    (y : (Fin (k + 1) → ℕ) → ℝ) (h_vec : Fin (k + 1) → ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ (coupledSimplex (k + 1) W' R).filter (fun d => ∀ i : Fin (k + 1), d i ∣ n + h_vec i),
    selbergWeight W' R y d

noncomputable def sieveS1 {k : ℕ} (W₀ v₀ W' : ℕ) (R : ℝ)
    (y : (Fin (k + 1) → ℕ) → ℝ) (h_vec : Fin (k + 1) → ℕ) (X : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
    (sieveFactor W' R y h_vec n) ^ 2

noncomputable def sieveS2 {k : ℕ} (W₀ v₀ W' : ℕ) (R : ℝ)
    (y : (Fin (k + 1) → ℕ) → ℝ) (h_vec : Fin (k + 1) → ℕ) (X : ℕ) (m : Fin (k + 1)) : ℝ :=
  ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
    primeLog (n + h_vec m) * (sieveFactor W' R y h_vec n) ^ 2

theorem exists_multiPrime_translate_of_sieve_gt {k m_target W₀ v₀ W' X : ℕ}
    (hX : 1 ≤ X) {R : ℝ} {y : (Fin (k + 1) → ℕ) → ℝ}
    {h_vec : Fin (k + 1) → ℕ} (hhX : ∀ i : Fin (k + 1), h_vec i ≤ X)
    (hgt : (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) *
        sieveS1 W₀ v₀ W' R y h_vec X <
      ∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_vec X m) :
    ∃ n ∈ Finset.Ioc X (2 * X),
      m_target + 1 ≤ (Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i))).card := by
  by_contra hnone
  push Not at hnone
  have hlog3X_nn : 0 ≤ Real.log ((3 * X : ℕ) : ℝ) :=
    Real.log_nonneg (by have h3 : 1 ≤ 3 * X := (by omega); exact_mod_cast h3)
  have hper_n :
      ∀ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
        (∑ m : Fin (k + 1), primeLog (n + h_vec m)) * (sieveFactor W' R y h_vec n) ^ 2 ≤
          ((m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ)) * (sieveFactor W' R y h_vec n) ^ 2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIoc, _⟩
    have hn_le : n ≤ 2 * X := (Finset.mem_Ioc.mp hIoc).2
    have hcard_le : (Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i))).card ≤
        m_target := Nat.lt_succ_iff.mp (hnone n hIoc)
    have hsum_pl : (∑ m : Fin (k + 1), primeLog (n + h_vec m)) ≤
        (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) := by
      have hfilter : (∑ m : Fin (k + 1), primeLog (n + h_vec m)) =
          ∑ m ∈ Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i)),
            primeLog (n + h_vec m) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        unfold primeLog
        split_ifs <;> rfl
      rw [hfilter]
      have hterm : ∀ m ∈ Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i)),
          primeLog (n + h_vec m) ≤ Real.log ((3 * X : ℕ) : ℝ) := by
        intro m _
        have hle3X : n + h_vec m ≤ 3 * X := by have := hhX m; omega
        exact primeLog_le_log hle3X (by omega)
      calc (∑ m ∈ Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i)),
              primeLog (n + h_vec m))
          ≤ ∑ _m ∈ Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i)),
              Real.log ((3 * X : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i))).card : ℝ) *
              Real.log ((3 * X : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlog3X_nn
    exact mul_le_mul_of_nonneg_right hsum_pl (sq_nonneg _)
  have hsum_le : (∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_vec X m) ≤
      (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * sieveS1 W₀ v₀ W' R y h_vec X := by
    calc (∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_vec X m)
        = ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
            (∑ m : Fin (k + 1), primeLog (n + h_vec m)) * (sieveFactor W' R y h_vec n) ^ 2 := by
          unfold sieveS2
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun n _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
            ((m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ)) * (sieveFactor W' R y h_vec n) ^ 2 :=
          Finset.sum_le_sum hper_n
      _ = (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * sieveS1 W₀ v₀ W' R y h_vec X := by
          unfold sieveS1
          rw [Finset.mul_sum]
  linarith

theorem sieveS1_upper_bound {k w₀ W₀ v₀ W' X : ℕ}
    (hW₀1 : 1 ≤ W₀) (hW₀_dvd : W₀ ∣ W')
    (hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀)
    {h_vec : Fin (k + 1) → ℕ} (hinj : Function.Injective h_vec)
    (hh_le : ∀ i : Fin (k + 1), h_vec i ≤ w₀)
    (hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_vec i) W₀)
    {R : ℝ} (hR : 1 ≤ R) {y : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex (k + 1) W' R, |y u| ≤ M_F) :
    sieveS1 W₀ v₀ W' R y h_vec X ≤
      ((X : ℝ) / (W₀ : ℝ)) *
        (∑ d ∈ coupledSimplex (k + 1) W' R,
          ∑ e ∈ coupledSimplex (k + 1) W' R,
            open Classical in
            if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
              (selbergWeight W' R y d * selbergWeight W' R y e) /
                ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
            else 0) +
      2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) *
        (∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ (2 * k + 4) := by
  classical
  have hR0 : 0 ≤ R := by linarith
  let N_set := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀])
  let C_set := coupledSimplex (k + 1) W' R
  have hexpand :
      sieveS1 W₀ v₀ W' R y h_vec X =
      ∑ d ∈ C_set, ∑ e ∈ C_set,
        (selbergWeight W' R y d * selbergWeight W' R y e) *
          ((N_set.filter (fun n => (∀ i, d i ∣ n + h_vec i) ∧ (∀ j, e j ∣ n + h_vec j))).card : ℝ) := by
    unfold sieveS1 sieveFactor
    have hper_n : ∀ n ∈ N_set,
        (∑ d ∈ C_set.filter (fun d => ∀ i, d i ∣ n + h_vec i), selbergWeight W' R y d) ^ 2 =
        ∑ d ∈ C_set, ∑ e ∈ C_set,
          if (∀ i, d i ∣ n + h_vec i) ∧ (∀ j, e j ∣ n + h_vec j) then
            selbergWeight W' R y d * selbergWeight W' R y e
          else 0 := by
      intro n _
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hd : ∀ i, d i ∣ n + h_vec i <;> by_cases he : ∀ j, e j ∣ n + h_vec j <;>
        simp [hd, he]
    rw [Finset.sum_congr rfl hper_n, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexpand]
  have hper_de :
      ∀ d ∈ C_set, ∀ e ∈ C_set,
        (selbergWeight W' R y d * selbergWeight W' R y e) *
          ((N_set.filter (fun n => (∀ i, d i ∣ n + h_vec i) ∧ (∀ j, e j ∣ n + h_vec j))).card : ℝ) ≤
        ((X : ℝ) / (W₀ : ℝ)) *
          (if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
            (selbergWeight W' R y d * selbergWeight W' R y e) /
              ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
          else 0) +
        2 * |selbergWeight W' R y d| * |selbergWeight W' R y e| := by
    intro d hd e he
    rcases (mem_coupledSimplex hR0).mp hd with ⟨hd_c, _, hd_pw⟩
    rcases (mem_coupledSimplex hR0).mp he with ⟨he_c, _, he_pw⟩
    by_cases hcop : ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
      let l : Fin (k + 1) → ℕ := fun i => Nat.lcm (d i) (e i)
      have hl1 : ∀ i : Fin (k + 1), 1 ≤ l i := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt (hd_c i).1) (Nat.ne_of_gt (he_c i).1))
      have hlW : ∀ i : Fin (k + 1), Nat.Coprime (l i) W₀ := fun i =>
        coprime_lcm_left ((hd_c i).2.2.coprime_dvd_right hW₀_dvd)
          ((he_c i).2.2.coprime_dvd_right hW₀_dvd)
      have hpw_l : Pairwise (fun i₁ i₂ => Nat.Coprime (l i₁) (l i₂)) := by
        intro i₁ i₂ hij
        exact coprime_lcm_left
          (coprime_lcm_right (hd_pw hij) (hcop ⟨(i₁, i₂), hij⟩))
          (coprime_lcm_right (hcop ⟨(i₂, i₁), hij.symm⟩).symm (he_pw hij))
      obtain ⟨a_CRT, ha_CRT⟩ := crt_wheel_and_tuple v₀ l h_vec hl1 hlW hpw_l
      have hset_eq : N_set.filter (fun n => (∀ i, d i ∣ n + h_vec i) ∧ (∀ j, e j ∣ n + h_vec j)) =
          (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD W₀ * ∏ i : Fin (k + 1), l i]) := by
        ext n
        simp only [N_set, Finset.mem_filter]
        rw [← ha_CRT n]
        refine ⟨fun ⟨⟨hIoc, hv⟩, hd_n, he_n⟩ =>
            ⟨hIoc, hv, fun i => Nat.lcm_dvd (hd_n i) (he_n i)⟩,
          fun ⟨hIoc, hv, hl_n⟩ =>
            ⟨⟨hIoc, hv⟩,
              fun i => dvd_trans (Nat.dvd_lcm_left _ _) (hl_n i),
              fun i => dvd_trans (Nat.dvd_lcm_right _ _) (hl_n i)⟩⟩
      rw [hset_eq]
      let q := W₀ * ∏ i : Fin (k + 1), l i
      have hq1 : 1 ≤ q := Nat.mul_pos hW₀1 (Finset.prod_pos (fun i _ => hl1 i))
      have hcard_err := abs_card_Ioc_modEq_sub_div_le X hq1 a_CRT
      have hq_cast : (q : ℝ) = (W₀ : ℝ) * ∏ i : Fin (k + 1), (l i : ℝ) := by
        dsimp [q]; rw [Nat.cast_mul, Nat.cast_prod]
      let W_de := selbergWeight W' R y d * selbergWeight W' R y e
      have hmain_eq : W_de * ((X : ℝ) / (q : ℝ)) =
          ((X : ℝ) / (W₀ : ℝ)) * (W_de / ∏ i : Fin (k + 1), (l i : ℝ)) := by
        rw [hq_cast]; ring
      have herr_le : W_de *
          ((((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q])).card : ℝ) -
            (X : ℝ) / (q : ℝ)) ≤ 2 * |selbergWeight W' R y d| * |selbergWeight W' R y e| := by
        calc W_de *
              ((((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q])).card : ℝ) -
                (X : ℝ) / (q : ℝ))
            ≤ |W_de *
                ((((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q])).card : ℝ) -
                  (X : ℝ) / (q : ℝ))| := le_abs_self _
          _ = |selbergWeight W' R y d| * |selbergWeight W' R y e| *
                |(((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q])).card : ℝ) -
                  (X : ℝ) / (q : ℝ)| := by dsimp [W_de]; rw [abs_mul, abs_mul]
          _ ≤ |selbergWeight W' R y d| * |selbergWeight W' R y e| * 2 :=
              mul_le_mul_of_nonneg_left hcard_err (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = 2 * |selbergWeight W' R y d| * |selbergWeight W' R y e| := by ring
      have hsplit : W_de * (((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q])).card : ℝ) =
          W_de * ((X : ℝ) / (q : ℝ)) +
          W_de * ((((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q])).card : ℝ) -
            (X : ℝ) / (q : ℝ)) := by ring
      change W_de * (((Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q])).card : ℝ) ≤ _
      rw [hsplit, hmain_eq]
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), mul_zero, zero_add]
      have hemp : N_set.filter (fun n => (∀ i, d i ∣ n + h_vec i) ∧ (∀ j, e j ∣ n + h_vec j)) = ∅ := by
        ext n
        simp only [N_set, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hn_mod⟩, hd_n, he_n⟩
        apply hcop
        intro p
        have hpw_n := (shifts_coprime_of_wheel_basepoint hW₀1 hW₀_wheel hinj hh_le hv₀ hn_mod).2
          p.1.1 p.1.2 p.2
        exact (hpw_n.coprime_dvd_left (hd_n p.1.1)).coprime_dvd_right (he_n p.1.2)
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
  calc (∑ d ∈ C_set, ∑ e ∈ C_set,
          (selbergWeight W' R y d * selbergWeight W' R y e) *
            ((N_set.filter (fun n => (∀ i, d i ∣ n + h_vec i) ∧ (∀ j, e j ∣ n + h_vec j))).card : ℝ))
      ≤ ∑ d ∈ C_set, ∑ e ∈ C_set,
          (((X : ℝ) / (W₀ : ℝ)) *
            (if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
              (selbergWeight W' R y d * selbergWeight W' R y e) /
                ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
            else 0) +
          2 * |selbergWeight W' R y d| * |selbergWeight W' R y e|) :=
        Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => hper_de d hd e he))
    _ = ((X : ℝ) / (W₀ : ℝ)) *
          (∑ d ∈ C_set, ∑ e ∈ C_set,
            if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
              (selbergWeight W' R y d * selbergWeight W' R y e) /
                ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
            else 0) +
        2 * (∑ d ∈ C_set, |selbergWeight W' R y d|) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [← mul_assoc, Finset.mul_sum]
    _ ≤ ((X : ℝ) / (W₀ : ℝ)) *
          (∑ d ∈ C_set, ∑ e ∈ C_set,
            if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
              (selbergWeight W' R y d * selbergWeight W' R y e) /
                ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
            else 0) +
        2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) *
          (∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ (2 * k + 4) := by
        refine add_le_add le_rfl ?_
        let S_1d := ∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)
        have hS_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
        have hsum_abs : (∑ d ∈ C_set, |selbergWeight W' R y d|) ≤
            (R * (5 * (1 + Real.log R)) ^ (k + 1)) * (M_F * S_1d ^ (k + 2)) := by
          have hsub : C_set ⊆ decoupledSimplex (k + 1) W' R := Finset.filter_subset _ _
          have hcard : (C_set.card : ℝ) ≤ R * (5 * (1 + Real.log R)) ^ (k + 1) :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub)
              (card_decoupledSimplex_le (k + 1) W' hR)
          calc (∑ d ∈ C_set, |selbergWeight W' R y d|)
              ≤ ∑ _d ∈ C_set, (M_F * S_1d ^ (k + 2)) :=
                Finset.sum_le_sum (fun d _ => abs_selbergWeight_le hR hMF hy d)
            _ = (C_set.card : ℝ) * (M_F * S_1d ^ (k + 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (R * (5 * (1 + Real.log R)) ^ (k + 1)) * (M_F * S_1d ^ (k + 2)) :=
                mul_le_mul_of_nonneg_right hcard (mul_nonneg hMF (pow_nonneg hS_nn _))
        have hsq : (∑ d ∈ C_set, |selbergWeight W' R y d|) ^ 2 ≤
            ((R * (5 * (1 + Real.log R)) ^ (k + 1)) * (M_F * S_1d ^ (k + 2))) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hsum_abs 2
        calc 2 * (∑ d ∈ C_set, |selbergWeight W' R y d|) ^ 2
            ≤ 2 * ((R * (5 * (1 + Real.log R)) ^ (k + 1)) * (M_F * S_1d ^ (k + 2))) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ = 2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) * S_1d ^ (2 * k + 4) := by
              have hring : 2 * ((R * (5 * (1 + Real.log R)) ^ (k + 1)) * (M_F * S_1d ^ (k + 2))) ^ 2 =
                  2 * M_F ^ 2 * R ^ 2 * ((5 * (1 + Real.log R)) ^ (k + 1)) ^ 2 * (S_1d ^ (k + 2)) ^ 2 := by ring
              have hk1 : (k + 1) * 2 = 2 * (k + 1) := by ring
              have hk2 : (k + 2) * 2 = 2 * k + 4 := by ring
              rw [hring, ← pow_mul, ← pow_mul, hk1, hk2]


end TruthMines.UnconditionalPrimeGaps

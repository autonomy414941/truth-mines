import Mathlib.Data.ZMod.Basic
import TruthMines.UnconditionalPrimeGaps.SiegelZeroWTrickElimination
import TruthMines.UnconditionalPrimeGaps.UnconditionalBombieriVinogradov
import TruthMines.UnconditionalPrimeGaps.PrimeGapDefsAndTuples
import TruthMines.UnconditionalPrimeGaps.PureLeanMaynardConstant105
import TruthMines.UnconditionalPrimeGaps.TotientKappaAsymptotics
import TruthMines.UnconditionalPrimeGaps.SimplexLatticeAsymptotics
import TruthMines.UnconditionalPrimeGaps.SelbergDiagonalization

/-!
# Unconditional Bounded Prime Gaps via the Maynard–Tao Multidimensional Sieve

Assembles the unconditional Bombieri–Vinogradov theorem with `p_bad` wheel excision
(`UnconditionalBombieriVinogradov.lean`), multidimensional Selberg weight diagonalization
(`SelbergDiagonalization.lean`), simplex lattice asymptotics (`SimplexLatticeAsymptotics.lean`),
and pure-Lean polynomial variational bounds (`PureLeanMaynardConstant105.lean`) into a complete,
unconditional proof of bounded prime gaps (`DHL 105 2` and `BoundedPrimeGapAtMost 1 600`).

## Main Results
- `totalStandardMarginalEnergy_evalP2Poly`: coordinate symmetry of `evalP2Poly P` gives
  `totalStandardMarginalEnergy (evalP2Poly P) = (k + 1) * standardMarginalEnergy 0 (evalP2Poly P)`.
- `unconditional_dhl_of_coordPoly_rayleigh`: for any `k ≥ 1`, `m ≥ 1`, and coordinate polynomial
  `F` on `ℝ^{k+1}` with `0 < I_{k+1}(F)` and `4 * m < (∑_i J_i(F)) / I_{k+1}(F)`, the weak
  Dickson–Hardy–Littlewood statement `DHL (k + 1) (m + 1)` holds unconditionally.
- `unconditional_dhl_105_2`: unconditional proof of `DHL 105 2`.
- `unconditional_boundedPrimeGapAtMost_600`: unconditional proof of `BoundedPrimeGapAtMost 1 600`
  (`liminf_{n → ∞} (p_{n+1} - p_n) ≤ 600`).
-/

set_option autoImplicit false

open scoped BigOperators
open Filter MeasureTheory TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Marginal Symmetry for `evalP2Poly` -/

lemma coordSum_insertNth {k : ℕ} (m : Fin (k + 1)) (u : ℝ) (s : Fin k → ℝ) :
    coordSum (m.insertNth u s) = u + coordSum s := by
  unfold coordSum
  rw [Fin.sum_univ_succAbove _ m]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma coordSqSum_insertNth {k : ℕ} (m : Fin (k + 1)) (u : ℝ) (s : Fin k → ℝ) :
    coordSqSum (m.insertNth u s) = u ^ 2 + coordSqSum s := by
  unfold coordSqSum
  rw [Fin.sum_univ_succAbove _ m]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma evalP2Poly_insertNth_eq_zero {k : ℕ} (P : P2Poly) (m : Fin (k + 1)) (u : ℝ)
    (s : Fin k → ℝ) :
    evalP2Poly P (m.insertNth u s) = evalP2Poly P ((0 : Fin (k + 1)).insertNth u s) := by
  induction P with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨a, b, c⟩
    simp only [evalP2Poly, evalP2Term, coordSum_insertNth, coordSqSum_insertNth, ih]

lemma standardMarginalEnergy_evalP2Poly_eq_zero {k : ℕ} (P : P2Poly) (m : Fin (k + 1)) :
    standardMarginalEnergy m (evalP2Poly P) =
      standardMarginalEnergy (0 : Fin (k + 1)) (evalP2Poly P) := by
  unfold standardMarginalEnergy truncatedMarginalEnergy marginalFiberIntegral
  have hfun : (fun s : Fin k → ℝ =>
      (∫ u in (0 : ℝ)..(1 + 0 - ∑ j : Fin k, s j), evalP2Poly P (m.insertNth u s)) ^ 2) =
      (fun s : Fin k → ℝ =>
      (∫ u in (0 : ℝ)..(1 + 0 - ∑ j : Fin k, s j),
        evalP2Poly P ((0 : Fin (k + 1)).insertNth u s)) ^ 2) := by
    ext s
    congr 1
    exact intervalIntegral.integral_congr (fun u _ => evalP2Poly_insertNth_eq_zero P m u s)
  rw [hfun]

theorem totalStandardMarginalEnergy_evalP2Poly {k : ℕ} (P : P2Poly) :
    totalStandardMarginalEnergy (k := k) (evalP2Poly P) =
      ((k + 1 : ℕ) : ℝ) * standardMarginalEnergy (0 : Fin (k + 1)) (evalP2Poly P) := by
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
  have h1 : ∀ m : Fin (k + 1),
      truncatedMarginalEnergy 0 m (evalP2Poly P) =
        standardMarginalEnergy (0 : Fin (k + 1)) (evalP2Poly P) :=
    standardMarginalEnergy_evalP2Poly_eq_zero P
  rw [Finset.sum_congr rfl (fun m _ => h1 m), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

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

theorem sieveS2_lower_bound {k w₀ W₀ v₀ p_bad X : ℕ}
    (hX1 : 1 ≤ X) (hW₀1 : 1 ≤ W₀)
    (hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀)
    (hp_bad : Nat.Prime p_bad) (hp_copW₀ : Nat.Coprime W₀ p_bad)
    {h_vec : Fin (k + 1) → ℕ} (hinj : Function.Injective h_vec)
    (hh_le : ∀ i : Fin (k + 1), h_vec i ≤ w₀)
    (hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_vec i) W₀)
    {R : ℝ} (hR : 1 ≤ R) (hRX : R < (X : ℝ))
    {y : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex (k + 1) (W₀ * p_bad) R, |y u| ≤ M_F)
    (m : Fin (k + 1)) :
    let W' := W₀ * p_bad
    let Q := W₀ * (⌊R⌋₊ * ⌊R⌋₊)
    let S_1d := ∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)
    ((X : ℝ) / (W₀.totient : ℝ)) *
      (∑ d' ∈ coupledSimplex k W' R,
        ∑ e' ∈ coupledSimplex k W' R,
          open Classical in
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W' R y (m.insertNth 1 d') *
              selbergWeight W' R y (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) -
    M_F ^ 2 * S_1d ^ (2 * k + 4) *
      ((∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
          (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_vec m) q)) +
       (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
          (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_vec m) q))) ≤
      sieveS2 W₀ v₀ W' R y h_vec X m := by
  classical
  intro W' Q S_1d
  have hR0 : 0 ≤ R := by linarith
  let N_set := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀])
  let C'_set := coupledSimplex k W' R
  -- Step 1: On primes `n + h_vec m` (`n > X > R`), `d m ∣ n + h_vec m` with `d m ≤ R` forces `d m = 1`.
  have hfactor_prime :
      ∀ n ∈ N_set,
        primeLog (n + h_vec m) * (sieveFactor W' R y h_vec n) ^ 2 =
        primeLog (n + h_vec m) *
          (∑ d' ∈ C'_set.filter (fun d' => ∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)),
            selbergWeight W' R y (m.insertNth 1 d')) ^ 2 := by
    intro n hn
    by_cases hpr : Nat.Prime (n + h_vec m)
    · congr 2
      unfold sieveFactor
      refine Finset.sum_bij (fun d _ => m.removeNth d) ?_ ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_dvd⟩
        rcases (mem_coupledSimplex hR0).mp hd_mem with ⟨hd_c, hd_prod, hd_pw⟩
        have hle_prod : ∏ j : Fin k, m.removeNth d j ≤ ∏ l : Fin (k + 1), d l := by
          rw [Fin.prod_univ_succAbove d m]
          exact Nat.le_mul_of_pos_left _ (hd_c m).1
        refine Finset.mem_filter.mpr ⟨(mem_coupledSimplex hR0).mpr
          ⟨fun j => hd_c (m.succAbove j), le_trans (by exact_mod_cast hle_prod) hd_prod,
            fun j₁ j₂ hj => hd_pw (by
              intro heq; apply hj
              have := congrArg (m.insertNth j₁ id) heq
              simpa only [Fin.insertNth_apply_succAbove, id_eq] using this)⟩,
          fun j => hd_dvd (m.succAbove j)⟩
      · intro d₁ hd₁ d₂ hd₂ hrem_eq
        rcases Finset.mem_filter.mp hd₁ with ⟨hd₁_mem, hd₁_dvd⟩
        rcases Finset.mem_filter.mp hd₂ with ⟨hd₂_mem, hd₂_dvd⟩
        have hdm1 : ∀ d ∈ coupledSimplex (k + 1) W' R, d m ∣ n + h_vec m → d m = 1 := by
          intro d hd_m hdiv_m
          rcases (mem_coupledSimplex hR0).mp hd_m with ⟨hdc, hdp, _⟩
          have hdm_le_prod : d m ≤ ∏ l : Fin (k + 1), d l :=
            prod_ge_coord_of_pos (fun l => (hdc l).1) m
          have hdm_lt : d m < n + h_vec m := by
            have h1 : (d m : ℝ) ≤ R := le_trans (by exact_mod_cast hdm_le_prod) hdp
            have hn_gt : X < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
            have h2 : R < ((n + h_vec m : ℕ) : ℝ) := by
              have : (X : ℝ) < ((n + h_vec m : ℕ) : ℝ) := by exact_mod_cast (by omega : X < n + h_vec m)
              linarith
            exact_mod_cast lt_of_le_of_lt h1 h2
          rcases hpr.eq_one_or_self_of_dvd (d m) hdiv_m with h1 | hself
          · exact h1
          · omega
        have heq_m : d₁ m = d₂ m := by
          rw [hdm1 d₁ hd₁_mem (hd₁_dvd m), hdm1 d₂ hd₂_mem (hd₂_dvd m)]
        rw [← m.insertNth_self_removeNth d₁, ← m.insertNth_self_removeNth d₂, heq_m, hrem_eq]
      · intro d' hd'
        rcases Finset.mem_filter.mp hd' with ⟨hd'_mem, hd'_dvd⟩
        refine ⟨m.insertNth 1 d', ?_, ?_⟩
        · refine Finset.mem_filter.mpr
            ⟨(insertNth_one_mem_coupledSimplex_iff hR0 m d').mpr hd'_mem, fun l => ?_⟩
          refine m.succAboveCases ?_ ?_ l
          · simp [Fin.insertNth_apply_same]
          · intro j; simpa [Fin.insertNth_apply_succAbove] using hd'_dvd j
        · ext j; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_dvd⟩
        rcases (mem_coupledSimplex hR0).mp hd_mem with ⟨hdc, hdp, _⟩
        have hdm_le_prod : d m ≤ ∏ l : Fin (k + 1), d l :=
          prod_ge_coord_of_pos (fun l => (hdc l).1) m
        have hdm_lt : d m < n + h_vec m := by
          have h1 : (d m : ℝ) ≤ R := le_trans (by exact_mod_cast hdm_le_prod) hdp
          have hn_gt : X < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          have h2 : R < ((n + h_vec m : ℕ) : ℝ) := by
            have : (X : ℝ) < ((n + h_vec m : ℕ) : ℝ) := by exact_mod_cast (by omega : X < n + h_vec m)
            linarith
          exact_mod_cast lt_of_le_of_lt h1 h2
        have hdm1 : d m = 1 := by
          rcases hpr.eq_one_or_self_of_dvd (d m) (hd_dvd m) with h1 | hself
          · exact h1
          · omega
        have hins : (m.insertNth 1 (m.removeNth d) : Fin (k + 1) → ℕ) = d :=
          (congrArg (fun x => m.insertNth x (m.removeNth d)) hdm1.symm).trans
            (m.insertNth_self_removeNth d)
        rw [hins]
    · unfold primeLog
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpr), zero_mul, zero_mul]
  -- Step 2: Expand `(∑_{d'} λ_{m.insertNth 1 d'})^2` and swap with `∑_{n ∈ N_set}`.
  have hexpand :
      sieveS2 W₀ v₀ W' R y h_vec X m =
      ∑ d' ∈ C'_set, ∑ e' ∈ C'_set,
        (selbergWeight W' R y (m.insertNth 1 d') * selbergWeight W' R y (m.insertNth 1 e')) *
          (∑ n ∈ N_set.filter (fun n =>
              (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))),
            primeLog (n + h_vec m)) := by
    unfold sieveS2
    rw [Finset.sum_congr rfl hfactor_prime]
    have hper_n : ∀ n ∈ N_set,
        primeLog (n + h_vec m) *
          (∑ d' ∈ C'_set.filter (fun d' => ∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)),
            selbergWeight W' R y (m.insertNth 1 d')) ^ 2 =
        ∑ d' ∈ C'_set, ∑ e' ∈ C'_set,
          if (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j)) then
            (selbergWeight W' R y (m.insertNth 1 d') * selbergWeight W' R y (m.insertNth 1 e')) *
              primeLog (n + h_vec m)
          else 0 := by
      intro n _
      rw [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      by_cases hd' : ∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j) <;>
        by_cases he' : ∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j) <;>
        simp [hd', he', mul_comm]
    rw [Finset.sum_congr rfl hper_n, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d' _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hexpand]
  -- Step 3: Evaluate each `(d', e')` term via CRT + `abs_sum_Ioc_primeLog_shift_sub_main_le`.
  let q_of : (Fin k → ℕ) × (Fin k → ℕ) → ℕ :=
    fun de => W₀ * ∏ j : Fin k, Nat.lcm (de.1 j) (de.2 j)
  let S_Q := (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q))
  have hS_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  have hlam_max : ∀ d' : Fin k → ℕ,
      |selbergWeight W' R y (m.insertNth 1 d')| ≤ M_F * S_1d ^ (k + 2) :=
    fun d' => abs_selbergWeight_le hR hMF hy (m.insertNth 1 d')
  have hper_de :
      ∀ d' ∈ C'_set, ∀ e' ∈ C'_set,
        ((X : ℝ) / (W₀.totient : ℝ)) *
          (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W' R y (m.insertNth 1 d') *
              selbergWeight W' R y (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) -
        (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (M_F ^ 2 * S_1d ^ (2 * k + 4)) *
            (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of (d', e')) +
              maxThetaAPDiscrepancy (X + h_vec m) (q_of (d', e')))
        else 0) ≤
        (selbergWeight W' R y (m.insertNth 1 d') * selbergWeight W' R y (m.insertNth 1 e')) *
          (∑ n ∈ N_set.filter (fun n =>
              (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))),
            primeLog (n + h_vec m)) := by
    intro d' hd' e' he'
    rcases (mem_coupledSimplex hR0).mp hd' with ⟨hd'_c, hd'_p, hd'_pw⟩
    rcases (mem_coupledSimplex hR0).mp he' with ⟨he'_c, he'_p, he'_pw⟩
    by_cases hcop : ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
      let l' : Fin k → ℕ := fun j => Nat.lcm (d' j) (e' j)
      have hl'1 : ∀ j : Fin k, 1 ≤ l' j := fun j =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt (hd'_c j).1) (Nat.ne_of_gt (he'_c j).1))
      have hl'W : ∀ j : Fin k, Nat.Coprime (l' j) W₀ := fun j =>
        coprime_lcm_left
          ((hd'_c j).2.2.coprime_dvd_right (dvd_mul_right W₀ p_bad))
          ((he'_c j).2.2.coprime_dvd_right (dvd_mul_right W₀ p_bad))
      have hpw_l' : Pairwise (fun j₁ j₂ => Nat.Coprime (l' j₁) (l' j₂)) := by
        intro j₁ j₂ hj
        exact coprime_lcm_left
          (coprime_lcm_right (hd'_pw hj) (hcop ⟨(j₁, j₂), hj⟩))
          (coprime_lcm_right (hcop ⟨(j₂, j₁), hj.symm⟩).symm (he'_pw hj))
      obtain ⟨a_CRT, ha_CRT⟩ :=
        crt_wheel_and_tuple v₀ l' (fun j => h_vec (m.succAbove j)) hl'1 hl'W hpw_l'
      have hset_eq : N_set.filter (fun n =>
          (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
          (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))) =
          (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q_of (d', e')]) := by
        ext n
        simp only [N_set, Finset.mem_filter, q_of]
        rw [← ha_CRT n]
        refine ⟨fun ⟨⟨hIoc, hv⟩, hd_n, he_n⟩ =>
            ⟨hIoc, hv, fun j => Nat.lcm_dvd (hd_n j) (he_n j)⟩,
          fun ⟨hIoc, hv, hl_n⟩ =>
            ⟨⟨hIoc, hv⟩,
              fun j => dvd_trans (Nat.dvd_lcm_left _ _) (hl_n j),
              fun j => dvd_trans (Nat.dvd_lcm_right _ _) (hl_n j)⟩⟩
      rw [hset_eq]
      have hq1 : 1 ≤ q_of (d', e') :=
        Nat.mul_pos hW₀1 (Finset.prod_pos (fun j _ => hl'1 j))
      -- Verify `Nat.Coprime (a_CRT + h_vec m) (q_of (d', e'))`:
      have hcop_res : Nat.Coprime (a_CRT + h_vec m) (q_of (d', e')) := by
        have hc_self := (ha_CRT a_CRT).mpr (Nat.ModEq.refl a_CRT)
        have hcW₀ : Nat.Coprime (a_CRT + h_vec m) W₀ :=
          coprime_of_modEq_pos hW₀1 (hc_self.1.add_right (h_vec m)) (hv₀ m)
        have hc_prod : Nat.Coprime (a_CRT + h_vec m) (∏ j : Fin k, l' j) := by
          refine Nat.Coprime.prod_right (fun j _ => ?_)
          have hpw_a := (shifts_coprime_of_wheel_basepoint hW₀1 hW₀_wheel hinj hh_le hv₀ hc_self.1).2
            m (m.succAbove j) (m.ne_succAbove j)
          exact hpw_a.coprime_dvd_right (hc_self.2 j)
        exact hcW₀.mul_right hc_prod
      have htot_q : ((q_of (d', e')).totient : ℝ) =
          (W₀.totient : ℝ) * ∏ j : Fin k, ((l' j).totient : ℝ) := by
        dsimp [q_of]
        have hcop_Wp : Nat.Coprime W₀ (∏ j : Fin k, l' j) :=
          Nat.Coprime.prod_right (fun j _ => (hl'W j).symm)
        have htot_prod : (∏ j : Fin k, l' j).totient = ∏ j : Fin k, (l' j).totient := by
          suffices ∀ (S : Finset (Fin k)),
              (∏ j ∈ S, l' j).totient = ∏ j ∈ S, (l' j).totient from this Finset.univ
          intro S
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a T haT ih =>
            rw [Finset.prod_cons, Finset.prod_cons,
              Nat.totient_mul (Nat.Coprime.prod_right (fun b hb => hpw_l' (by rintro rfl; exact haT hb))),
              ih]
        rw [Nat.totient_mul hcop_Wp, htot_prod, Nat.cast_mul, Nat.cast_prod]
      let W_de := selbergWeight W' R y (m.insertNth 1 d') * selbergWeight W' R y (m.insertNth 1 e')
      have hmain_eq : W_de * ((X : ℝ) / ((q_of (d', e')).totient : ℝ)) =
          ((X : ℝ) / (W₀.totient : ℝ)) * (W_de / ∏ j : Fin k, ((l' j).totient : ℝ)) := by
        rw [htot_q]; ring
      have hbv_pt := abs_sum_Ioc_primeLog_shift_sub_main_le hX1 hq1 (h_vec m) a_CRT hcop_res
      have hW_abs : |W_de| ≤ M_F ^ 2 * S_1d ^ (2 * k + 4) := by
        dsimp [W_de]
        rw [abs_mul]
        calc |selbergWeight W' R y (m.insertNth 1 d')| *
              |selbergWeight W' R y (m.insertNth 1 e')|
            ≤ (M_F * S_1d ^ (k + 2)) * (M_F * S_1d ^ (k + 2)) :=
              mul_le_mul (hlam_max d') (hlam_max e') (abs_nonneg _)
                (mul_nonneg hMF (pow_nonneg hS_nn _))
          _ = M_F ^ 2 * S_1d ^ (2 * k + 4) := by
              have hk2 : (k + 2) + (k + 2) = 2 * k + 4 := by ring
              rw [← hk2, pow_add]; ring
      let Δ := (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q_of (d', e')]),
          primeLog (n + h_vec m)) - (X : ℝ) / ((q_of (d', e')).totient : ℝ)
      have herr_abs : |W_de * Δ| ≤
          (M_F ^ 2 * S_1d ^ (2 * k + 4)) *
            (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of (d', e')) +
              maxThetaAPDiscrepancy (X + h_vec m) (q_of (d', e'))) := by
        rw [abs_mul]
        exact mul_le_mul hW_abs hbv_pt (abs_nonneg _)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hS_nn _))
      have hsplit : W_de *
          (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q_of (d', e')]),
            primeLog (n + h_vec m)) =
          W_de * ((X : ℝ) / ((q_of (d', e')).totient : ℝ)) + W_de * Δ := by
        dsimp [Δ]; ring
      change _ ≤ W_de * _
      rw [hsplit, hmain_eq]
      have hneg := neg_abs_le (W_de * Δ)
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop),
        mul_zero, sub_zero]
      have hemp : N_set.filter (fun n =>
          (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
          (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))) = ∅ := by
        ext n
        simp only [N_set, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hn_mod⟩, hd_n, he_n⟩
        apply hcop
        intro p
        have hne : m.succAbove p.1.1 ≠ m.succAbove p.1.2 := by
          intro heq; apply p.2
          have := congrArg (m.insertNth p.1.1 id) heq
          simpa only [Fin.insertNth_apply_succAbove, id_eq] using this
        have hpw_n := (shifts_coprime_of_wheel_basepoint hW₀1 hW₀_wheel hinj hh_le hv₀ hn_mod).2
          (m.succAbove p.1.1) (m.succAbove p.1.2) hne
        exact (hpw_n.coprime_dvd_left (hd_n p.1.1)).coprime_dvd_right (he_n p.1.2)
      rw [hemp, Finset.sum_empty, mul_zero]
  -- Step 4: Sum `hper_de` over `(d', e') ∈ C'_set ×ˢ C'_set` and group the BV error by `q ∈ S_Q`.
  have hsum_de := Finset.sum_le_sum (fun d' hd' => Finset.sum_le_sum (fun e' he' => hper_de d' hd' e' he'))
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_de
  refine le_trans ?_ hsum_de
  refine sub_le_sub_left ?_ _
  -- Rewrite the double sum over `(d', e')` as a sum over `P_cross ⊆ C'_set ×ˢ C'_set` and group by `q_of`.
  let P_cross := (C'_set ×ˢ C'_set).filter
    (fun de => ∀ p : OffDiag k, Nat.Coprime (de.1 p.1.1) (de.2 p.1.2))
  have hdouble_eq :
      (∑ d' ∈ C'_set, ∑ e' ∈ C'_set,
        if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (M_F ^ 2 * S_1d ^ (2 * k + 4)) *
            (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of (d', e')) +
              maxThetaAPDiscrepancy (X + h_vec m) (q_of (d', e')))
        else 0) =
      (M_F ^ 2 * S_1d ^ (2 * k + 4)) *
        ∑ de ∈ P_cross,
          (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of de) +
            maxThetaAPDiscrepancy (X + h_vec m) (q_of de)) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hdouble_eq]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (pow_nonneg hS_nn _))
  have hmaps_Q : ∀ de ∈ P_cross, q_of de ∈ S_Q := by
    intro de hde
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hde).1 with ⟨hd', he'⟩
    rcases (mem_coupledSimplex hR0).mp hd' with ⟨hd'_c, hd'_p, _⟩
    rcases (mem_coupledSimplex hR0).mp he' with ⟨he'_c, he'_p, _⟩
    have hq1 : 1 ≤ q_of de :=
      Nat.mul_pos hW₀1 (Finset.prod_pos (fun j _ =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero
          (Nat.ne_of_gt (hd'_c j).1) (Nat.ne_of_gt (he'_c j).1))))
    have hprod_d : ∏ j : Fin k, de.1 j ≤ ⌊R⌋₊ := Nat.le_floor hd'_p
    have hprod_e : ∏ j : Fin k, de.2 j ≤ ⌊R⌋₊ := Nat.le_floor he'_p
    have hlcm_le : ∏ j : Fin k, Nat.lcm (de.1 j) (de.2 j) ≤ ⌊R⌋₊ * ⌊R⌋₊ := by
      calc ∏ j : Fin k, Nat.lcm (de.1 j) (de.2 j)
          ≤ ∏ j : Fin k, (de.1 j * de.2 j) :=
            Finset.prod_le_prod (fun j _ =>
              Nat.le_of_dvd (Nat.mul_pos (hd'_c j).1 (he'_c j).1) (Nat.lcm_dvd_mul _ _))
        _ = (∏ j : Fin k, de.1 j) * (∏ j : Fin k, de.2 j) := Finset.prod_mul_distrib
        _ ≤ ⌊R⌋₊ * ⌊R⌋₊ := Nat.mul_le_mul hprod_d hprod_e
    have hq_le : q_of de ≤ Q := Nat.mul_le_mul_left W₀ hlcm_le
    have hnot_pbad : ¬ (p_bad ∣ q_of de) := by
      have hcop_pb : Nat.Coprime p_bad (q_of de) := by
        refine hp_copW₀.symm.mul_right (Nat.Coprime.prod_right (fun j _ => ?_))
        have h1 : Nat.Coprime p_bad (de.1 j) :=
          ((hd'_c j).2.2.coprime_dvd_right (dvd_mul_left p_bad W₀)).symm
        have h2 : Nat.Coprime p_bad (de.2 j) :=
          ((he'_c j).2.2.coprime_dvd_right (dvd_mul_left p_bad W₀)).symm
        exact coprime_lcm_right h1 h2
      exact hp_bad.coprime_iff_not_dvd.mp hcop_pb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, hnot_pbad⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_Q]
  have hfiber :
      ∀ q ∈ S_Q,
        (∑ de ∈ P_cross.filter (fun de => q_of de = q),
          (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of de) +
            maxThetaAPDiscrepancy (X + h_vec m) (q_of de))) ≤
        ((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_vec m) q +
          ((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_vec m) q := by
    intro q hq
    have hq_ne0 : q ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
    have hcongr : (∑ de ∈ P_cross.filter (fun de => q_of de = q),
          (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of de) +
            maxThetaAPDiscrepancy (X + h_vec m) (q_of de))) =
        ((P_cross.filter (fun de => q_of de = q)).card : ℝ) *
          (maxThetaAPDiscrepancy (2 * X + h_vec m) q + maxThetaAPDiscrepancy (X + h_vec m) q) := by
      rw [Finset.sum_congr rfl (fun de hde => by rw [(Finset.mem_filter.mp hde).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hcongr, ← mul_add]
    have hsub_div : P_cross.filter (fun de => q_of de = q) ⊆
        (Fintype.piFinset (fun _ : Fin k => q.divisors)) ×ˢ
          (Fintype.piFinset (fun _ : Fin k => q.divisors)) := by
      intro de hde
      have hq_eq : q_of de = q := (Finset.mem_filter.mp hde).2
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),
        Fintype.mem_piFinset.mpr (fun j => ?_)⟩
      · refine Nat.mem_divisors.mpr ⟨?_, hq_ne0⟩
        rw [← hq_eq]
        have hd1 : de.1 j ∣ Nat.lcm (de.1 j) (de.2 j) := Nat.dvd_lcm_left _ _
        have hd2 : Nat.lcm (de.1 j) (de.2 j) ∣ ∏ i : Fin k, Nat.lcm (de.1 i) (de.2 i) :=
          Finset.dvd_prod_of_mem (fun i => Nat.lcm (de.1 i) (de.2 i)) (Finset.mem_univ j)
        have hd3 : (∏ i : Fin k, Nat.lcm (de.1 i) (de.2 i)) ∣ q_of de :=
          dvd_mul_left (∏ i : Fin k, Nat.lcm (de.1 i) (de.2 i)) W₀
        exact dvd_trans hd1 (dvd_trans hd2 hd3)
      · refine Nat.mem_divisors.mpr ⟨?_, hq_ne0⟩
        rw [← hq_eq]
        have hd1 : de.2 j ∣ Nat.lcm (de.1 j) (de.2 j) := Nat.dvd_lcm_right _ _
        have hd2 : Nat.lcm (de.1 j) (de.2 j) ∣ ∏ i : Fin k, Nat.lcm (de.1 i) (de.2 i) :=
          Finset.dvd_prod_of_mem (fun i => Nat.lcm (de.1 i) (de.2 i)) (Finset.mem_univ j)
        have hd3 : (∏ i : Fin k, Nat.lcm (de.1 i) (de.2 i)) ∣ q_of de :=
          dvd_mul_left (∏ i : Fin k, Nat.lcm (de.1 i) (de.2 i)) W₀
        exact dvd_trans hd1 (dvd_trans hd2 hd3)
    have hcard_le : (P_cross.filter (fun de => q_of de = q)).card ≤ q.divisors.card ^ (2 * k) := by
      calc (P_cross.filter (fun de => q_of de = q)).card
          ≤ ((Fintype.piFinset (fun _ : Fin k => q.divisors)) ×ˢ
              (Fintype.piFinset (fun _ : Fin k => q.divisors))).card :=
            Finset.card_le_card hsub_div
        _ = q.divisors.card ^ (2 * k) := by
            rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, ← pow_add, two_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
      (add_nonneg (maxThetaAPDiscrepancy_nonneg _ _) (maxThetaAPDiscrepancy_nonneg _ _))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hfiber

/-! ## Section 6: Master Asymptotic Assembly and Unconditional `BoundedPrimeGapAtMost 1 600` -/

private lemma sixteen_mul_mul_le_pow_four {B t : ℝ} (hBt : B ≤ t) (ht4 : 4 ≤ t) :
    16 * B * t ≤ t ^ 4 := by
  have h1 : 16 * B ≤ t ^ 3 := by
    calc 16 * B ≤ 16 * t := mul_le_mul_of_nonneg_left hBt (by norm_num)
      _ = (4 * 4) * t := by norm_num
      _ ≤ (t * t) * t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ht4 ht4 (by norm_num) (by linarith)) (by linarith)
      _ = t ^ 3 := by ring
  calc 16 * B * t = (16 * B) * t := by ring
    _ ≤ t ^ 3 * t := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = t ^ 4 := by ring

private lemma self_le_pow_four {t : ℝ} (ht : 1 ≤ t) : t ≤ t ^ 4 :=
  le_self_pow₀ ht (by norm_num)

private lemma self_lt_pow_four {t : ℝ} (ht : 1 < t) : t < t ^ 4 := by
  calc t = t ^ 1 := (pow_one t).symm
    _ < t ^ 4 := pow_lt_pow_right₀ ht (by norm_num)

private lemma fourthRoot_pow_four_self {t : ℝ} (ht : 0 ≤ t) : fourthRoot (t ^ 4) = t := by
  unfold fourthRoot
  have hsq : (t ^ 2) ^ 2 = t ^ 4 := by ring
  rw [← hsq, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht]

private theorem sieveS1_asymptotic_le
    {k m_target w₀ W₀ v₀ W' X : ℕ}
    {R M_F I_val δ c_W C_G : ℝ}
    {y : (Fin (k + 1) → ℕ) → ℝ}
    {h_v : Fin (k + 1) → ℕ}
    (hm : 1 ≤ m_target) (hw₀2 : 2 ≤ w₀) (hw₀_4k : 4 * ((k + 1) * (k + 1)) ≤ w₀)
    (hW₀1 : 1 ≤ W₀) (hW₀_dvd_W' : W₀ ∣ W')
    (hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀)
    (hW'_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W')
    (hinj : Function.Injective h_v)
    (hh_le_w₀ : ∀ i : Fin (k + 1), h_v i ≤ w₀)
    (hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) W₀)
    (hX1 : 1 ≤ X)
    (hR1 : 1 ≤ R) (hlogR1 : 1 ≤ Real.log R)
    (hR_le_fourthX : R ≤ fourthRoot (X : ℝ))
    (hlogR_le_L : Real.log R ≤ Real.log (X : ℝ))
    (hMF_pos : 0 < M_F) (hδ_pos : 0 < δ)
    (hc_W_pos : 0 < c_W) (hcW_le_W' : c_W ≤ (W'.totient : ℝ) / (W' : ℝ))
    (hCG_pos : 0 < C_G)
    (hy_dec : ∀ r ∈ decoupledSimplex (k + 1) W' R, |y r| ≤ M_F)
    (hlat_G :
      (∑ r ∈ decoupledSimplex (k + 1) W' R,
        (y r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) ≤
      (((W'.totient : ℝ) / (W' : ℝ)) * Real.log R) ^ (k + 1) * I_val +
        C_G * (1 + Real.log R) ^ k)
    (hC₁_w₀ :
      ((6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 * (2 : ℝ) ^ (k + 1)) / (w₀ : ℝ) ≤
        δ / (32 * (m_target : ℝ)))
    (huW_CG :
      64 * (m_target : ℝ) * C_G * (2 / c_W) ^ k ≤
        δ * (((W'.totient : ℝ) / (W' : ℝ)) * Real.log R))
    (htX_Cprog :
      (64 * (m_target : ℝ) * (W₀ : ℝ) *
        (2 * M_F ^ 2 * (10 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4) *
          (((4 ^ (4 * k + 6) * (4 * k + 6).factorial : ℕ) : ℝ)))) / δ ≤
        fourthRoot (X : ℝ))
    (huW_ge1 : 1 ≤ ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R)
    (hS1d_le :
      (∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)) ≤
        2 * (((W'.totient : ℝ) / (W' : ℝ)) * Real.log R))
    (hS1d_le_2L :
      (∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)) ≤
        2 * Real.log (X : ℝ)) :
    sieveS1 W₀ v₀ W' R y h_v X ≤
      ((X : ℝ) / (W₀ : ℝ)) *
        ((((W'.totient : ℝ) / (W' : ℝ)) * Real.log R) ^ (k + 1) *
          (I_val + δ / (16 * (m_target : ℝ)))) := by
  classical
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let L := Real.log (X : ℝ)
  let u_W := ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R
  let S_1d := ∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have hS1d_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  have hy_coup : ∀ u ∈ coupledSimplex (k + 1) W' R, |y u| ≤ M_F :=
    fun u hu => hy_dec u (Finset.filter_subset _ _ hu)
  have h1 := sieveS1_upper_bound (X := X) hW₀1 hW₀_dvd_W' hW₀_wheel hinj hh_le_w₀ hv₀
    hR1 hMF_pos.le hy_coup
  have h2 := (le_abs_self _).trans
    (selberg_S1_quadratic_approx (n := k + 1) hw₀2 hw₀_4k hW'_wheel hR1 hMF_pos.le hy_coup)
  have hy_sq_dec : ∀ r ∈ decoupledSimplex (k + 1) W' R, |(y r) ^ 2| ≤ M_F ^ 2 := by
    intro r hr
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hMF_pos]; exact hy_dec r hr)
  have h3' :
      (∑ r ∈ coupledSimplex (k + 1) W' R, (y r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) ≤
      (∑ r ∈ decoupledSimplex (k + 1) W' R, (y r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) +
        ((2 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 1) := by
    have hd := decoupled_minus_coupled_le (n := k + 1) hw₀2 hW'_wheel hR1
      (sq_nonneg M_F) hy_sq_dec
    have hl := (abs_le.mp hd).1
    linarith only [hl]
  have hw₀_S1 :
      (((4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 1)) +
      (((2 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 1)) ≤
      (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) := by
    have hpow : S_1d ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * u_W ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hS1d_nn hS1d_le (k + 1)
    let C₁ : ℝ := (6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 * (2 : ℝ) ^ (k + 1)
    calc (((4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 1)) +
          (((2 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 1))
        = ((6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 / (w₀ : ℝ)) * S_1d ^ (k + 1) := by
          push_cast; ring
      _ ≤ ((6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 / (w₀ : ℝ)) *
            ((2 : ℝ) ^ (k + 1) * u_W ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C₁ / (w₀ : ℝ)) * u_W ^ (k + 1) := by dsimp [C₁]; ring
      _ ≤ (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hC₁_w₀ (pow_nonneg huW_pos.le _)
  have hlat_S1 :
      C_G * (1 + Real.log R) ^ k ≤ (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1) := by
    have h1log : 1 + Real.log R ≤ (2 / c_W) * u_W := by
      have h1 : 1 + Real.log R ≤ 2 * Real.log R := by linarith only [hlogR1]
      have h2 : c_W * Real.log R ≤ u_W :=
        mul_le_mul_of_nonneg_right hcW_le_W' (le_trans zero_le_one hlogR1)
      have h3 : Real.log R ≤ u_W / c_W := (le_div_iff₀ hc_W_pos).mpr (by linarith only [h2])
      calc 1 + Real.log R ≤ 2 * Real.log R := h1
        _ ≤ 2 * (u_W / c_W) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = (2 / c_W) * u_W := by ring
    have hpow : (1 + Real.log R) ^ k ≤ (2 / c_W) ^ k * u_W ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith only [hlogR1]) h1log k
    have huW_CG' : C_G * (2 / c_W) ^ k ≤ (δ / (64 * (m_target : ℝ))) * u_W := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      change 64 * (m_target : ℝ) * C_G * (2 / c_W) ^ k ≤ δ * u_W at huW_CG
      linarith only [huW_CG]
    calc C_G * (1 + Real.log R) ^ k
        ≤ C_G * ((2 / c_W) ^ k * u_W ^ k) := mul_le_mul_of_nonneg_left hpow hCG_pos.le
      _ = (C_G * (2 / c_W) ^ k) * u_W ^ k := by ring
      _ ≤ ((δ / (64 * (m_target : ℝ))) * u_W) * u_W ^ k :=
          mul_le_mul_of_nonneg_right huW_CG' (pow_nonneg huW_pos.le k)
      _ = (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
  have hprog_S1 :
      2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) * S_1d ^ (2 * k + 4) ≤
      ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) := by
    let E_prog : ℕ := 4 * k + 6
    let C_prog : ℝ :=
      2 * M_F ^ 2 * (10 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4) *
        (((4 ^ E_prog * E_prog.factorial : ℕ) : ℝ))
    have hR_sq : R ^ 2 ≤ (fourthRoot (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hR_pos.le hR_le_fourthX 2
    have h5log : 5 * (1 + Real.log R) ≤ 10 * L := by
      change Real.log R ≤ L at hlogR_le_L
      linarith only [hlogR1, hlogR_le_L]
    have hp1 : (5 * (1 + Real.log R)) ^ (2 * (k + 1)) ≤ (10 : ℝ) ^ (2 * k + 2) * L ^ (2 * k + 2) := by
      have hk1 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hk1, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith only [hlogR1]) h5log (2 * k + 2)
    have hp2 : S_1d ^ (2 * k + 4) ≤ (2 : ℝ) ^ (2 * k + 4) * L ^ (2 * k + 4) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hS1d_nn hS1d_le_2L (2 * k + 4)
    have hL_E : L ^ E_prog ≤ (((4 ^ E_prog * E_prog.factorial : ℕ) : ℝ)) * fourthRoot (X : ℝ) :=
      log_pow_le_mul_fourthRoot E_prog (by exact_mod_cast hX1)
    have hprod_le :
        2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) * S_1d ^ (2 * k + 4) ≤
        C_prog * (fourthRoot (X : ℝ)) ^ 3 := by
      have hstep1 :
          2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) * S_1d ^ (2 * k + 4) ≤
          2 * M_F ^ 2 * (fourthRoot (X : ℝ)) ^ 2 *
            ((10 : ℝ) ^ (2 * k + 2) * L ^ (2 * k + 2)) *
            ((2 : ℝ) ^ (2 * k + 4) * L ^ (2 * k + 4)) := by
        have ha : 2 * M_F ^ 2 * R ^ 2 ≤ 2 * M_F ^ 2 * (fourthRoot (X : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hR_sq (by positivity)
        have hb := mul_le_mul ha hp1 (pow_nonneg (by linarith only [hlogR1]) _) (by positivity)
        exact mul_le_mul hb hp2 (pow_nonneg hS1d_nn _) (by positivity)
      have hexp_eq : L ^ (2 * k + 2) * L ^ (2 * k + 4) = L ^ E_prog := by
        rw [← pow_add]; congr 1; dsimp [E_prog]; ring
      calc 2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) * S_1d ^ (2 * k + 4)
          ≤ (2 * M_F ^ 2 * (10 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4) *
              (fourthRoot (X : ℝ)) ^ 2) * (L ^ (2 * k + 2) * L ^ (2 * k + 4)) := by
            linarith only [hstep1]
        _ = (2 * M_F ^ 2 * (10 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4) *
              (fourthRoot (X : ℝ)) ^ 2) * L ^ E_prog := by rw [hexp_eq]
        _ ≤ (2 * M_F ^ 2 * (10 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4) *
              (fourthRoot (X : ℝ)) ^ 2) *
            ((((4 ^ E_prog * E_prog.factorial : ℕ) : ℝ)) * fourthRoot (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hL_E (by positivity)
        _ = C_prog * (fourthRoot (X : ℝ)) ^ 3 := by dsimp [C_prog]; ring
    have htX_bound : C_prog * (fourthRoot (X : ℝ)) ^ 3 ≤
        ((X : ℝ) / (W₀ : ℝ)) * (δ / (64 * (m_target : ℝ))) := by
      have htX4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
      have hmul := (div_le_iff₀ hδ_pos).mp htX_Cprog
      have hmul3 : (64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) * (fourthRoot (X : ℝ)) ^ 3 ≤
          δ * (X : ℝ) := by
        calc (64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) * (fourthRoot (X : ℝ)) ^ 3
            ≤ (fourthRoot (X : ℝ) * δ) * (fourthRoot (X : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hmul (pow_nonneg (fourthRoot_nonneg _) 3)
          _ = δ * (fourthRoot (X : ℝ)) ^ 4 := by ring
          _ = δ * (X : ℝ) := by rw [htX4]
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      linarith only [hmul3]
    have huW_pow1 : (1 : ℝ) ≤ u_W ^ (k + 1) := one_le_pow₀ huW_ge1
    calc 2 * M_F ^ 2 * R ^ 2 * (5 * (1 + Real.log R)) ^ (2 * (k + 1)) * S_1d ^ (2 * k + 4)
        ≤ ((X : ℝ) / (W₀ : ℝ)) * (δ / (64 * (m_target : ℝ))) := hprod_le.trans htX_bound
      _ = ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * 1) := by ring
      _ ≤ ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left huW_pow1 (by positivity))
            (div_nonneg (Nat.cast_nonneg X) hW₀_pos.le)
  have hQ1_le :
      (∑ d ∈ coupledSimplex (k + 1) W' R,
        ∑ e ∈ coupledSimplex (k + 1) W' R,
          if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
            (selbergWeight W' R y d * selbergWeight W' R y e) /
              ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
          else 0) ≤
      u_W ^ (k + 1) * I_val +
        (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) +
        (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1) := by
    have h2' := sub_le_iff_le_add'.mp h2
    change (∑ r ∈ decoupledSimplex (k + 1) W' R,
        (y r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) ≤
      u_W ^ (k + 1) * I_val + C_G * (1 + Real.log R) ^ k at hlat_G
    linarith only [h2', h3', hlat_G, hw₀_S1, hlat_S1]
  have hXW_nn : 0 ≤ (X : ℝ) / (W₀ : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_pos.le
  calc sieveS1 W₀ v₀ W' R y h_v X
      ≤ ((X : ℝ) / (W₀ : ℝ)) *
          (u_W ^ (k + 1) * I_val +
            (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) +
            (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) +
        ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left hQ1_le hXW_nn) hprog_S1)
    _ = ((X : ℝ) / (W₀ : ℝ)) * (u_W ^ (k + 1) * (I_val + δ / (16 * (m_target : ℝ)))) := by
        ring

private theorem sieveS2_per_m_lower
    {k w₀ W₀ v₀ p_bad B_Q X : ℕ}
    {R M_F : ℝ}
    {F : (Fin (k + 1) → ℝ) → ℝ}
    {h_v : Fin (k + 1) → ℕ}
    (hw₀8 : 8 ≤ w₀)
    (hw₀_k : 8 * (k * k + k) ≤ w₀)
    (hW₀1 : 1 ≤ W₀)
    (hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀)
    (hp_bad : Nat.Prime p_bad)
    (hcop_Wp : Nat.Coprime W₀ p_bad)
    (hinj : Function.Injective h_v)
    (hh_le_w₀ : ∀ i : Fin (k + 1), h_v i ≤ w₀)
    (hh_le_X : ∀ i : Fin (k + 1), h_v i ≤ X)
    (hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) W₀)
    (hX1 : 1 ≤ X) (hL_pos : 0 < Real.log (X : ℝ))
    (hR1 : 1 ≤ R) (hlogR_pos : 0 < Real.log R) (hRX : R < (X : ℝ))
    (hQ_bv_cond :
      ((W₀ * (⌊R⌋₊ * ⌊R⌋₊) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_Q)
    (hMF_pos : 0 < M_F)
    (hMF_box : ∀ x : Fin (k + 1) → ℝ, (∀ l, 0 ≤ x l ∧ x l ≤ 1) → |F x| ≤ M_F)
    (hBV_X : ∀ {Y Q : ℕ}, X ≤ Y → Y ≤ 3 * X → 1 ≤ Q →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_Q →
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
        (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy Y q)) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ (3 * k + 10))
    (hS1d_le_2L :
      (∑ t ∈ sqFreeCoprimeIcc (W₀ * p_bad) ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)) ≤
        2 * Real.log (X : ℝ))
    (m : Fin (k + 1)) :
    let W' := W₀ * p_bad
    let y : (Fin (k + 1) → ℕ) → ℝ := fun r => F (fun l => Real.log (r l : ℝ) / Real.log R)
    let S_1d := ∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)
    ((X : ℝ) / (W₀.totient : ℝ)) *
      ((∑ r' ∈ decoupledSimplex k W' R,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
        (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
            (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2))) -
    (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (k + 6))) ≤
    sieveS2 W₀ v₀ W' R y h_v X m := by
  classical
  intro W' y S_1d
  have hw₀2 : 2 ≤ w₀ := by omega
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hW₀_tot_pos : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀1
  have hW'_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W' :=
    fun p hp hle => dvd_mul_of_dvd_left (hW₀_wheel p hp hle) p_bad
  let L := Real.log (X : ℝ)
  have hS1d_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  have hy_dec : ∀ r ∈ decoupledSimplex (k + 1) W' R, |y r| ≤ M_F := by
    intro r hr
    rcases (mem_decoupledSimplex hR_pos.le).mp hr with ⟨hr_c, hr_p⟩
    refine hMF_box _ (fun l => ⟨?_, ?_⟩)
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hr_c l).1)) hlogR_pos.le
    · refine (div_le_one hlogR_pos).mpr (Real.log_le_log ?_ ?_)
      · exact_mod_cast (hr_c l).1
      · have hle : r l ≤ ∏ i : Fin (k + 1), r i :=
          prod_ge_coord_of_pos (fun i => (hr_c i).1) l
        exact le_trans (by exact_mod_cast hle) hr_p
  have hy_coup : ∀ u ∈ coupledSimplex (k + 1) W' R, |y u| ≤ M_F :=
    fun u hu => hy_dec u (Finset.filter_subset _ _ hu)
  let Q := W₀ * (⌊R⌋₊ * ⌊R⌋₊)
  have hR_fl1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR1)
  have hQ1 : 1 ≤ Q := Nat.mul_pos hW₀1 (Nat.mul_pos hR_fl1 hR_fl1)
  have hh_m : h_v m ≤ X := hh_le_X m
  have hbv2 := hBV_X (Y := 2 * X + h_v m) (Q := Q) (by omega) (by omega) hQ1 hQ_bv_cond
  have hbv1 := hBV_X (Y := X + h_v m) (Q := Q) (by omega) (by omega) hQ1 hQ_bv_cond
  have hsum_bv :
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
          (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
       (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
          (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) ≤
      2 * ((X : ℝ) / L ^ (3 * k + 10)) := by
    calc (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
          (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q))
        ≤ (X : ℝ) / L ^ (3 * k + 10) + (X : ℝ) / L ^ (3 * k + 10) := add_le_add hbv2 hbv1
      _ = 2 * ((X : ℝ) / L ^ (3 * k + 10)) := (two_mul _).symm
  have hbv_m :
      M_F ^ 2 * S_1d ^ (2 * k + 4) *
        ((∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
         (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q))) ≤
      2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
    have hS_pow : S_1d ^ (2 * k + 4) ≤ (2 : ℝ) ^ (2 * k + 4) * L ^ (2 * k + 4) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1d_nn hS1d_le_2L (2 * k + 4)
    calc M_F ^ 2 * S_1d ^ (2 * k + 4) * _
        ≤ M_F ^ 2 * ((2 : ℝ) ^ (2 * k + 4) * L ^ (2 * k + 4)) *
            (2 * ((X : ℝ) / L ^ (3 * k + 10))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hS_pow (sq_nonneg _)) hsum_bv ?_
            (by positivity)
          exact add_nonneg
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (maxThetaAPDiscrepancy_nonneg _ _)))
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (maxThetaAPDiscrepancy_nonneg _ _)))
      _ = 2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
          have hpow_sp : L ^ (3 * k + 10) = L ^ (2 * k + 4) * L ^ (k + 6) := by
            rw [← pow_add]; congr 1; ring
          rw [hpow_sp]
          have hne1 : L ^ (2 * k + 4) ≠ 0 := (pow_pos hL_pos (2 * k + 4)).ne'
          have hne2 : L ^ (k + 6) ≠ 0 := (pow_pos hL_pos (k + 6)).ne'
          field_simp [hne1, hne2]
  let f_box : (Fin (k + 1) → ℕ) → ℝ :=
    fun t => if ∀ l : Fin (k + 1), 1 ≤ t l ∧ (t l : ℝ) ≤ R then y t else 0
  have hf_box_le : ∀ t : Fin (k + 1) → ℕ, |f_box t| ≤ M_F := by
    intro t
    by_cases ht : ∀ l : Fin (k + 1), 1 ≤ t l ∧ (t l : ℝ) ≤ R
    · have hfb : f_box t = y t := ite_eq_left_of_eq_true _ _ (eq_true ht)
      rw [hfb]
      refine hMF_box _ (fun l => ⟨?_, ?_⟩)
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (ht l).1)) hlogR_pos.le
      · exact (div_le_one hlogR_pos).mpr
          (Real.log_le_log (by exact_mod_cast (ht l).1) (ht l).2)
    · have hfb : f_box t = 0 := ite_eq_right_of_eq_false _ _ (eq_false ht)
      rw [hfb, abs_zero]
      exact hMF_pos.le
  have hf_box_agree :
      ∀ (r' : Fin k → ℕ), r' ∈ decoupledSimplex k W' R →
        ∀ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
          f_box (m.insertNth rₘ r') = y (m.insertNth rₘ r') := by
    intro r' hr' rₘ hrₘ
    rcases (mem_decoupledSimplex hR_pos.le).mp hr' with ⟨hr'_c, hr'_p⟩
    rcases mem_sqFreeCoprimeIcc.mp hrₘ with ⟨hrₘ1, hrₘ_le, _, _⟩
    have hP_ge1 : (1 : ℝ) ≤ ((∏ j : Fin k, r' j : ℕ) : ℝ) := by
      exact_mod_cast Finset.one_le_prod (fun j _ => (hr'_c j).1)
    have hrₘ_R : (rₘ : ℝ) ≤ R := by
      have h1 : (rₘ : ℝ) ≤ R / ((∏ j : Fin k, r' j : ℕ) : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hR_pos.le (le_trans zero_le_one hP_ge1))).mp hrₘ_le
      exact le_trans h1 (div_le_self hR_pos.le hP_ge1)
    have hbox : ∀ l : Fin (k + 1),
        1 ≤ (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l ∧
          ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) ≤ R := by
      intro l
      refine m.succAboveCases ?_ ?_ l
      · rw [Fin.insertNth_apply_same]
        exact ⟨hrₘ1, hrₘ_R⟩
      · intro j
        have hj_le : r' j ≤ ∏ i : Fin k, r' i :=
          prod_ge_coord_of_pos (fun i => (hr'_c i).1) j
        rw [Fin.insertNth_apply_succAbove]
        exact ⟨(hr'_c j).1, le_trans (by exact_mod_cast hj_le) hr'_p⟩
    exact ite_eq_left_of_eq_true _ _ (eq_true hbox)
  have hs2_main := sieveS2_lower_bound hX1 hW₀1 hW₀_wheel hp_bad hcop_Wp hinj hh_le_w₀
    hv₀ hR1 hRX hMF_pos.le hy_coup m
  have hquad := selberg_S2_quadratic_lower_bound hw₀8 hw₀_k hW'_wheel hR1 hMF_pos.le hy_coup m
  have hdec := decoupled_minus_coupled_marginalFiber_sq_le hw₀2 hW'_wheel m hR1 le_rfl
    hMF_pos.le hf_box_le
  have hdec_lhs :
      (∑ r' ∈ decoupledSimplex k W' R,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            f_box (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) =
      ∑ r' ∈ decoupledSimplex k W' R,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl (fun r' hr' => ?_)
    congr 2
    exact Finset.sum_congr rfl (fun rₘ hrₘ => by rw [hf_box_agree r' hr' rₘ hrₘ])
  have hdec_rhs :
      (∑ r' ∈ coupledSimplex k W' R,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ (sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊).filter
              (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (r' j)),
            f_box (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) =
      ∑ v ∈ coupledSimplex k W' R,
        (∏ j : Fin k, (1 : ℝ) / ((v j).totient : ℝ)) *
          (coupledFiberSum W' R y m v) ^ 2 := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    unfold coupledFiberSum
    congr 2
    refine Finset.sum_congr rfl (fun rₘ hrₘ => ?_)
    rw [hf_box_agree v (Finset.filter_subset _ _ hv) rₘ (Finset.mem_filter.mp hrₘ).1]
  rw [hdec_lhs, hdec_rhs] at hdec
  have hdec_lo := (le_abs_self _).trans hdec
  have hcomb_q :
      (∑ r' ∈ decoupledSimplex k W' R,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
      (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
          (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) ≤
      (∑ d' ∈ coupledSimplex k W' R,
        ∑ e' ∈ coupledSimplex k W' R,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W' R y (m.insertNth 1 d') *
              selbergWeight W' R y (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) := by
    have hring :
        ((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) +
          (((2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2) * S_1d ^ (k + 2) =
        ((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
          (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by ring
    change (((∑ v ∈ coupledSimplex k W' R,
          (∏ j : Fin k, (1 : ℝ) / ((v j).totient : ℝ)) *
            (coupledFiberSum W' R y m v) ^ 2) -
        (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) ≤ _) at hquad
    change (_ ≤ (((2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2) * S_1d ^ (k + 2)) at hdec_lo
    linarith only [hquad, hdec_lo, hring]
  have hXφ_nn : 0 ≤ (X : ℝ) / (W₀.totient : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hcomb_q hXφ_nn) hbv_m).trans hs2_main

private theorem sieveS2_sum_asymptotic_ge
    {k m_target w₀ W₀ v₀ W' X : ℕ}
    {R M_F I_val J_val δ c_W C_J_sum : ℝ}
    {y : (Fin (k + 1) → ℕ) → ℝ}
    {h_v : Fin (k + 1) → ℕ}
    (hm : 1 ≤ m_target) (hW₀1 : 1 ≤ W₀)
    (hL_ge1 : 1 ≤ Real.log (X : ℝ))
    (hlogR1 : 1 ≤ Real.log R)
    (hI_pos : 0 < I_val) (hδ_pos : 0 < δ)
    (hJ_eq_δ : J_val = 4 * (m_target : ℝ) * I_val + δ)
    (hc_W_pos : 0 < c_W) (hcW_le_W' : c_W ≤ (W'.totient : ℝ) / (W' : ℝ))
    (hw₀_ratio_le :
      1 - 1 / (w₀ : ℝ) ≤ ((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)))
    (hCJ_pos : 0 < C_J_sum)
    (hC₂_w₀ :
      (((k + 1 : ℝ) *
        (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)))) *
        M_F ^ 2 * (2 : ℝ) ^ (k + 2)) / (w₀ : ℝ) ≤ δ / 8)
    (hJ_w₀ : J_val / (w₀ : ℝ) ≤ δ / 8)
    (huW_CJ :
      16 * C_J_sum * (2 / c_W) ^ (k + 1) ≤
        δ * (((W'.totient : ℝ) / (W' : ℝ)) * Real.log R))
    (hC_bv_le_L :
      (32 * (W₀.totient : ℝ) * ((k + 1 : ℝ) * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4))) / δ ≤
        Real.log (X : ℝ))
    (huW_ge1 : 1 ≤ ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R)
    (hS1d_le :
      (∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)) ≤
        2 * (((W'.totient : ℝ) / (W' : ℝ)) * Real.log R))
    (hlat_sum :
      (((W'.totient : ℝ) / (W' : ℝ)) * Real.log R) ^ (k + 2) * J_val -
        C_J_sum * (1 + Real.log R) ^ (k + 1) ≤
      ∑ m : Fin (k + 1),
        ∑ r' ∈ decoupledSimplex k W' R,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)
    (hper_m_lower :
      ∀ m : Fin (k + 1),
        ((X : ℝ) / (W₀.totient : ℝ)) *
          ((∑ r' ∈ decoupledSimplex k W' R,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * M_F ^ 2 *
              (∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ (k + 2))) -
        (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (k + 6))) ≤
        sieveS2 W₀ v₀ W' R y h_v X m) :
    (((X : ℝ) / (W₀ : ℝ)) *
      ((((W'.totient : ℝ) / (W' : ℝ)) * Real.log R) ^ (k + 1))) *
      ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤
    ∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_v X m := by
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hW₀_tot_pos : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀1
  let L := Real.log (X : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let u_W := ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  let S_1d := ∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS1d_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  have hsum_m := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 1)))) (fun m _ => hper_m_lower m)
  have hw₀_S2 :
      ((k + 1 : ℕ) : ℝ) *
        (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
            (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) ≤
      (δ / 8) * u_W ^ (k + 2) := by
    have hpow : S_1d ^ (k + 2) ≤ (2 : ℝ) ^ (k + 2) * u_W ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1d_nn hS1d_le (k + 2)
    let C₂ : ℝ := ((k + 1 : ℝ) *
        (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)))) *
        M_F ^ 2 * (2 : ℝ) ^ (k + 2)
    calc ((k + 1 : ℕ) : ℝ) *
          (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
              (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2))
        ≤ ((k + 1 : ℕ) : ℝ) *
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * M_F ^ 2 * ((2 : ℝ) ^ (k + 2) * u_W ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg _)
      _ = (C₂ / (w₀ : ℝ)) * u_W ^ (k + 2) := by dsimp [C₂]; push_cast; ring
      _ ≤ (δ / 8) * u_W ^ (k + 2) :=
          mul_le_mul_of_nonneg_right hC₂_w₀ (pow_nonneg huW_pos.le _)
  have hlat_S2 :
      C_J_sum * (1 + Real.log R) ^ (k + 1) ≤ (δ / 16) * u_W ^ (k + 2) := by
    have h1log : 1 + Real.log R ≤ (2 / c_W) * u_W := by
      have h1 : 1 + Real.log R ≤ 2 * Real.log R := by linarith only [hlogR1]
      have h2 : c_W * Real.log R ≤ u_W :=
        mul_le_mul_of_nonneg_right hcW_le_W' (le_trans zero_le_one hlogR1)
      have h3 : Real.log R ≤ u_W / c_W := (le_div_iff₀ hc_W_pos).mpr (by linarith only [h2])
      calc 1 + Real.log R ≤ 2 * Real.log R := h1
        _ ≤ 2 * (u_W / c_W) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = (2 / c_W) * u_W := by ring
    have hpow : (1 + Real.log R) ^ (k + 1) ≤ (2 / c_W) ^ (k + 1) * u_W ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hlogR1]) h1log (k + 1)
    have huW_CJ' : C_J_sum * (2 / c_W) ^ (k + 1) ≤ (δ / 16) * u_W := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      change 16 * C_J_sum * (2 / c_W) ^ (k + 1) ≤ δ * u_W at huW_CJ
      linarith only [huW_CJ]
    calc C_J_sum * (1 + Real.log R) ^ (k + 1)
        ≤ C_J_sum * ((2 / c_W) ^ (k + 1) * u_W ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow hCJ_pos.le
      _ = (C_J_sum * (2 / c_W) ^ (k + 1)) * u_W ^ (k + 1) := by ring
      _ ≤ ((δ / 16) * u_W) * u_W ^ (k + 1) :=
          mul_le_mul_of_nonneg_right huW_CJ' (pow_nonneg huW_pos.le (k + 1))
      _ = (δ / 16) * u_W ^ (k + 2) := by rw [mul_assoc, ← pow_succ']
  have hbv_S2 :
      ((k + 1 : ℕ) : ℝ) * (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) ≤
      ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) := by
    have hL_pow_ge : L ≤ L ^ (k + 6) := le_self_pow₀ hL_ge1 (by omega)
    have hdiv_L : (X : ℝ) / L ^ (k + 6) ≤ (X : ℝ) / L :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg X) hL_pos hL_pow_ge
    have hmul_L :
        ((k + 1 : ℝ) * 2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4)) / L ≤
        (δ / 16) / (W₀.totient : ℝ) := by
      rw [div_le_div_iff₀ hL_pos hW₀_tot_pos]
      have hmul' := (div_le_iff₀ hδ_pos).mp hC_bv_le_L
      change 32 * (W₀.totient : ℝ) * ((k + 1 : ℝ) * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4)) ≤ L * δ at hmul'
      linarith only [hmul']
    have huW_pow1 : (1 : ℝ) ≤ u_W ^ (k + 2) := one_le_pow₀ huW_ge1
    calc ((k + 1 : ℕ) : ℝ) * (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)))
        ≤ ((k + 1 : ℕ) : ℝ) * (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_L (by positivity))
            (Nat.cast_nonneg _)
      _ = (X : ℝ) * (((k + 1 : ℝ) * 2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4)) / L) := by
          push_cast; ring
      _ ≤ (X : ℝ) * ((δ / 16) / (W₀.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_L (Nat.cast_nonneg X)
      _ = ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * 1) := by ring
      _ ≤ ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left huW_pow1 (by positivity))
            (div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le)
  have hS2_mid :
      ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4)) ≤
      ∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_v X m := by
    have hsum_lhs :
        (∑ m : Fin (k + 1),
          (((X : ℝ) / (W₀.totient : ℝ)) *
            ((∑ r' ∈ decoupledSimplex k W' R,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
              (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                  (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2))) -
          (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))))) =
        ((X : ℝ) / (W₀.totient : ℝ)) *
          ((∑ m : Fin (k + 1),
              ∑ r' ∈ decoupledSimplex k W' R,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
            ((k + 1 : ℕ) : ℝ) *
              (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                  (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2))) -
        ((k + 1 : ℕ) : ℝ) *
          (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    change (∑ m : Fin (k + 1),
      (((X : ℝ) / (W₀.totient : ℝ)) *
        ((∑ r' ∈ decoupledSimplex k W' R,
            (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
          (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
              (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2))) -
      (2 * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))))) ≤ _ at hsum_m
    rw [hsum_lhs] at hsum_m
    have hXφ_nn : 0 ≤ (X : ℝ) / (W₀.totient : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le
    change u_W ^ (k + 2) * J_val - C_J_sum * (1 + Real.log R) ^ (k + 1) ≤ _ at hlat_sum
    have hinner :
        u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ) ≤
        (∑ m : Fin (k + 1),
          ∑ r' ∈ decoupledSimplex k W' R,
            (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
          ((k + 1 : ℕ) : ℝ) *
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) := by
      linarith only [hlat_sum, hw₀_S2, hlat_S2]
    have hmul_in := mul_le_mul_of_nonneg_left hinner hXφ_nn
    calc ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4))
        = ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ)) -
            ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) := by ring
      _ ≤ ∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_v X m :=
          (sub_le_sub hmul_in hbv_S2).trans hsum_m
  have hfactor_W :
      ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4)) =
      (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
        ((((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) *
          (J_val - δ / 4) * Real.log R) := by
    dsimp [u_W]
    rw [pow_succ']
    field_simp [hW₀_pos.ne', hW₀_tot_pos.ne']
  have hJ_quarter_pos : 0 < J_val - δ / 4 := by
    have hmI_pos : 0 < (m_target : ℝ) * I_val := mul_pos hm_pos hI_pos
    linarith only [hmI_pos, hδ_pos, hJ_eq_δ]
  have hw_J :
      4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤
      (((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) * (J_val - δ / 4) := by
    have h1 : (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) ≤
        (((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) * (J_val - δ / 4) :=
      mul_le_mul_of_nonneg_right hw₀_ratio_le hJ_quarter_pos.le
    have h2 : 4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤
        (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) := by
      have hpos_div : 0 ≤ δ / (4 * (w₀ : ℝ)) :=
        div_nonneg hδ_pos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg w₀))
      have hexp : (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) =
          J_val - δ / 4 - J_val / (w₀ : ℝ) + δ / (4 * (w₀ : ℝ)) := by ring
      rw [hexp]
      linarith only [hpos_div, hJ_eq_δ, hJ_w₀]
    exact h2.trans h1
  refine le_trans ?_ hS2_mid
  rw [hfactor_W]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg X) hW₀_pos.le |> fun h =>
    mul_nonneg h (pow_nonneg huW_pos.le _))
  exact mul_le_mul_of_nonneg_right hw_J (le_trans zero_le_one hlogR1)

private lemma strict_sieve_dominance
    {m_target B_Q X : ℕ}
    {I_val δ L t_L R P_main S1_val S2_sum : ℝ}
    (hm : 1 ≤ m_target) (hX1 : 1 ≤ X)
    (hI_pos : 0 < I_val) (hδ_pos : 0 < δ)
    (hL_ge1 : 1 ≤ L) (ht_ge4 : 4 ≤ t_L)
    (htL4 : t_L ^ 4 = L)
    (hlogL_le : Real.log L ≤ 4 * t_L)
    (hlog3X_le : Real.log ((3 * X : ℕ) : ℝ) ≤ L + 2)
    (hlogR_eq : Real.log R = L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L)
    (ht_dom :
      (256 * ((4 * (m_target : ℝ) * I_val + δ) * ((B_Q + 1 : ℕ) : ℝ) +
        (4 * (m_target : ℝ) * I_val + δ) * 2 + 1)) / (3 * δ) ≤ t_L)
    (hP_pos : 0 < P_main)
    (hS1_nn : 0 ≤ S1_val)
    (hS1_bound : S1_val ≤ P_main * (I_val + δ / (16 * (m_target : ℝ))))
    (hS2_bound :
      P_main * ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤ S2_sum) :
    (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val < S2_sum := by
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hlhs_le :
      (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val ≤
      P_main * ((4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4)) := by
    have h1 : (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val ≤
        (m_target : ℝ) * (L + 2) * (P_main * (I_val + δ / (16 * (m_target : ℝ)))) := by
      have ha : (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) ≤ (m_target : ℝ) * (L + 2) :=
        mul_le_mul_of_nonneg_left hlog3X_le hm_pos.le
      exact mul_le_mul ha hS1_bound hS1_nn
        (mul_nonneg hm_pos.le (by linarith only [hL_ge1]))
    have h2 : (m_target : ℝ) * (L + 2) * (P_main * (I_val + δ / (16 * (m_target : ℝ)))) =
        P_main * ((4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4)) := by
      field_simp [hm_pos.ne']
      ring
    rwa [h2] at h1
  have hgap :
      (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4) <
      (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R := by
    let C_neg1 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * ((B_Q + 1 : ℕ) : ℝ)
    let C_neg2 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * 2
    let B₂ : ℝ := (256 * (C_neg1 + C_neg2 + 1)) / (3 * δ)
    have hC1_nn : 0 ≤ C_neg1 := by positivity
    have hC2_nn : 0 ≤ C_neg2 := by positivity
    have ht4_ge : 16 * B₂ * t_L ≤ t_L ^ 4 := sixteen_mul_mul_le_pow_four ht_dom ht_ge4
    have h1 : (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) *
        (((B_Q + 1 : ℕ) : ℝ) * Real.log L) ≤ C_neg1 * (4 * t_L) := by
      have ha : 4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤ 4 * (m_target : ℝ) * I_val + δ :=
        by linarith only [hδ_pos]
      have hb : ((B_Q + 1 : ℕ) : ℝ) * Real.log L ≤ ((B_Q + 1 : ℕ) : ℝ) * (4 * t_L) :=
        mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg _)
      calc (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * (((B_Q + 1 : ℕ) : ℝ) * Real.log L)
          ≤ (4 * (m_target : ℝ) * I_val + δ) * (((B_Q + 1 : ℕ) : ℝ) * (4 * t_L)) :=
            mul_le_mul ha hb
              (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL_ge1))
              (by positivity)
        _ = C_neg1 * (4 * t_L) := by dsimp [C_neg1]; ring
    have h2 : (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * (2 / 4 : ℝ) ≤ C_neg2 := by
      have hmI_pos : 0 < (m_target : ℝ) * I_val := mul_pos hm_pos hI_pos
      change (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * (2 / 4 : ℝ) ≤
        (4 * (m_target : ℝ) * I_val + δ) * 2
      linarith only [hmI_pos, hδ_pos]
    rw [hlogR_eq]
    have hdiff_id :
        (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) *
          (L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L) -
        (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4) =
        ((3 / 32 : ℝ) * δ) * L -
          (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * (((B_Q + 1 : ℕ) : ℝ) * Real.log L) -
          (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * (2 / 4 : ℝ) := by ring
    have hpos_diff : 0 < ((3 / 32 : ℝ) * δ) * L - C_neg1 * (4 * t_L) - C_neg2 := by
      have hL_lower : 128 * (C_neg1 * t_L + C_neg2 * t_L + t_L) ≤ ((3 / 32 : ℝ) * δ) * L := by
        rw [← htL4]
        calc 128 * (C_neg1 * t_L + C_neg2 * t_L + t_L)
            = ((3 / 32 : ℝ) * δ) * (16 * B₂ * t_L) := by
              dsimp [B₂]; field_simp [hδ_pos.ne']; ring
          _ ≤ ((3 / 32 : ℝ) * δ) * t_L ^ 4 :=
              mul_le_mul_of_nonneg_left ht4_ge (by positivity)
      have hc1_eq : C_neg1 * (4 * t_L) = 4 * (C_neg1 * t_L) := by ring
      have hc1_t : 0 ≤ C_neg1 * t_L := mul_nonneg hC1_nn (by linarith only [ht_ge4])
      have hc2_t : C_neg2 ≤ C_neg2 * t_L := le_mul_of_one_le_right hC2_nn (by linarith only [ht_ge4])
      linarith only [hL_lower, hc1_eq, hc1_t, hc2_t, hC2_nn, ht_ge4]
    linarith only [hdiff_id, h1, h2, hpos_diff]
  exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le (mul_lt_mul_of_pos_left hgap hP_pos) hS2_bound)

theorem unconditional_dhl_of_coordPoly_rayleigh {k m_target : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m_target)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : IsCoordPolynomial (k + 1) F)
    (hI_pos : 0 < standardSimplexEnergy (k + 1) F)
    (hRayleigh : 4 * (m_target : ℝ) <
      totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F) :
    DHL (k + 1) (m_target + 1) := by
  classical
  intro H hH_card hadm
  rw [Filter.frequently_atTop]
  have hex_enum : ∃ h_v : Fin (k + 1) → ℕ,
      Function.Injective h_v ∧ (∀ i, h_v i ∈ H) ∧
      ∀ x ∈ H, ∃ i, h_v i = x := by
    let eH : Fin (k + 1) ≃ {x // x ∈ H} :=
      (Fintype.equivFinOfCardEq (by simp [hH_card])).symm
    refine ⟨fun i => (eH i).1, ?_, fun i => (eH i).2, fun x hx => ⟨eH.symm ⟨x, hx⟩, by simp⟩⟩
    intro i₁ i₂ heq
    exact eH.injective (Subtype.ext heq)
  rcases hex_enum with ⟨h_v, hinj, hh_mem, hh_surj⟩
  let h_max : ℕ := 1 + ∑ i : Fin (k + 1), h_v i
  have hh_lt_max : ∀ i : Fin (k + 1), h_v i < h_max := fun i =>
    Nat.lt_one_add_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  generalize hI_def : standardSimplexEnergy (k + 1) F = I_val at hI_pos hRayleigh
  generalize hJ_def : totalStandardMarginalEnergy F = J_val at hRayleigh
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hJ_gt : 4 * (m_target : ℝ) * I_val < J_val := (lt_div_iff₀ hI_pos).mp hRayleigh
  have hδ_pos_raw : 0 < J_val - 4 * (m_target : ℝ) * I_val := sub_pos.mpr hJ_gt
  generalize hδ_def : J_val - 4 * (m_target : ℝ) * I_val = δ at hδ_pos_raw
  have hδ_pos : 0 < δ := hδ_pos_raw
  have hJ_eq_δ : J_val = 4 * (m_target : ℝ) * I_val + δ := by linarith only [hδ_def]
  obtain ⟨M_F, hMF_pos, hMF_box⟩ := hF.exists_sup_bound_on_box (le_rfl : (1 : ℝ) ≤ 1)
  let C₁ : ℝ := (6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 * (2 : ℝ) ^ (k + 1)
  let C₂ : ℝ := ((k + 1 : ℝ) *
      (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)))) *
      M_F ^ 2 * (2 : ℝ) ^ (k + 2)
  have hex_w₀ : ∃ w₀ : ℕ,
      8 ≤ w₀ ∧ (∀ i : Fin (k + 1), h_v i ≤ w₀) ∧
      8 * ((k + 1) * (k + 1) + (k + 1)) ≤ w₀ ∧
      C₁ / (w₀ : ℝ) ≤ δ / (32 * (m_target : ℝ)) ∧
      C₂ / (w₀ : ℝ) ≤ δ / 8 ∧
      J_val / (w₀ : ℝ) ≤ δ / 8 := by
    let w_cand : ℕ :=
      max (max 8 h_max)
        (max (8 * ((k + 1) * (k + 1) + (k + 1)))
          (Nat.ceil (max ((32 * (m_target : ℝ) * C₁) / δ)
            (max ((8 * C₂) / δ) ((8 * J_val) / δ))) + 1))
    have hw8 : 8 ≤ w_cand := le_trans (le_max_left _ _) (le_max_left _ _)
    have hw_pos : (0 : ℝ) < (w_cand : ℝ) := by positivity
    have hw_ceil : max ((32 * (m_target : ℝ) * C₁) / δ)
        (max ((8 * C₂) / δ) ((8 * J_val) / δ)) ≤ (w_cand : ℝ) := by
      have h1 : Nat.ceil (max ((32 * (m_target : ℝ) * C₁) / δ)
          (max ((8 * C₂) / δ) ((8 * J_val) / δ))) ≤ w_cand :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    refine ⟨w_cand, hw8,
      fun i => le_trans (hh_lt_max i).le (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_max_right _ _), ?_, ?_, ?_⟩
    · have hle : (32 * (m_target : ℝ) * C₁) / δ ≤ (w_cand : ℝ) := le_trans (le_max_left _ _) hw_ceil
      rw [div_le_div_iff₀ hw_pos (by positivity)]
      have hmul := (div_le_iff₀ hδ_pos).mp hle
      linarith only [hmul]
    · have hle : (8 * C₂) / δ ≤ (w_cand : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw_ceil)
      rw [div_le_div_iff₀ hw_pos (by positivity)]
      have hmul := (div_le_iff₀ hδ_pos).mp hle
      linarith only [hmul]
    · have hle : (8 * J_val) / δ ≤ (w_cand : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw_ceil)
      rw [div_le_div_iff₀ hw_pos (by positivity)]
      have hmul := (div_le_iff₀ hδ_pos).mp hle
      linarith only [hmul]
  rcases hex_w₀ with ⟨w₀, hw₀8, hh_le_w₀, hw₀_kcomb, hC₁_w₀, hC₂_w₀, hJ_w₀⟩
  have hw₀2 : 2 ≤ w₀ := by omega
  have hw₀_k : 8 * (k * k + k) ≤ w₀ :=
    le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add
      (Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ k)) (Nat.le_succ k))) hw₀_kcomb
  let W₀ := wheelModulus w₀
  have hW₀1 : 1 ≤ W₀ := wheelModulus_ge_one w₀
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀ :=
    fun _ hp hle => dvd_wheelModulus_of_prime_le hp hle
  obtain ⟨v₀, _, hv₀_H⟩ := exists_wheel_translate_coprime hadm (squarefree_wheelModulus w₀)
  have hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) W₀ :=
    fun i => hv₀_H (h_v i) (hh_mem i)
  let c_W : ℝ := ((W₀.totient : ℝ) / (W₀ : ℝ)) / 2
  have hc_W_pos : 0 < c_W := by
    have : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀1
    positivity
  let C_tot := totientLogErrConst (w₀ + 1) 0
  have hC_tot_pos : 0 < C_tot := totientLogErrConst_pos (w₀ + 1) 0
  obtain ⟨C_G, hCG_pos, hCG_approx⟩ :=
    simplex_lattice_coordPoly_approx (n := k + 1) (by omega) (w₀ + 1)
      (by norm_num : (0 : ℝ) < 1) (hF.pow 2)
  have hex_CJ : ∃ C_J_sum : ℝ, 0 < C_J_sum ∧
      ∀ {W : ℕ} {R : ℝ}, 1 ≤ W → W.primeFactors.card ≤ w₀ + 1 → 1 ≤ Real.log R → 1 ≤ R →
        (∑ m : Fin (k + 1),
          |(∑ r' ∈ decoupledSimplex k W R,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                      Real.log R) /
                    (rₘ.totient : ℝ)) ^ 2) -
            (((W.totient : ℝ) / (W : ℝ)) * Real.log R) ^ (k + 2) *
              standardMarginalEnergy m F|) ≤
        C_J_sum * (1 + Real.log R) ^ (k + 1) := by
    choose C_J hCJ_pos hCJ_bound using fun (m : Fin (k + 1)) =>
      simplex_lattice_marginalFiber_sq_approx hk (w₀ + 1) m
        (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1) hF
    refine ⟨∑ m : Fin (k + 1), C_J m,
      Finset.sum_pos (fun m _ => hCJ_pos m) Finset.univ_nonempty, ?_⟩
    intro W R hW1 hWω hlogR hR1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun m _ => ?_)
    exact hCJ_bound m hW1 hWω hlogR hR1 le_rfl (by ring) (by ring)
  rcases hex_CJ with ⟨C_J_sum, hCJ_pos, hCJ_approx⟩
  obtain ⟨B_Q, X₀_bv, hX₀_bv32, hBV⟩ :=
    unconditional_divisor_weighted_thetaAP_bv w₀ (3 * k + 10) (2 * k)
  intro N₀
  let K_logR_min : ℝ :=
    max 2
      (max ((C_tot + 1) / c_W)
        (max ((64 * (m_target : ℝ) * C_G * (2 / c_W) ^ k) / (δ * c_W))
          ((16 * C_J_sum * (2 / c_W) ^ (k + 1)) / (δ * c_W))))
  have hK_logR_pos : 2 ≤ K_logR_min := le_max_left _ _
  let C_bv_L : ℝ :=
    (32 * (W₀.totient : ℝ) * ((k + 1 : ℝ) * M_F ^ 2 * (2 : ℝ) ^ (2 * k + 4))) / δ
  let C_neg1 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * ((B_Q + 1 : ℕ) : ℝ)
  let C_neg2 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * 2
  let t_L_min : ℝ :=
    max 4
      (max (16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min)
        (max ((W₀ : ℝ) + C_bv_L + 4)
          ((256 * (C_neg1 + C_neg2 + 1)) / (3 * δ) + 4)))
  let L_thresh : ℝ := t_L_min ^ 4
  let E_prog : ℕ := 4 * k + 6
  let C_prog : ℝ :=
    2 * M_F ^ 2 * (10 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4) *
      (((4 ^ E_prog * E_prog.factorial : ℕ) : ℝ))
  let t_X_min : ℝ :=
    max 4 ((64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) / δ + 1)
  have hex_X : ∃ X : ℕ,
      N₀ ≤ X ∧ X₀_bv ≤ X ∧ (∀ i : Fin (k + 1), h_v i ≤ X) ∧
      L_thresh ≤ Real.log (X : ℝ) ∧ t_X_min ≤ fourthRoot (X : ℝ) := by
    let X_cand : ℕ :=
      max (max N₀ X₀_bv)
        (max h_max (max (Nat.ceil (Real.exp L_thresh) + 1) (Nat.ceil (t_X_min ^ 4) + 1)))
    have hX_exp : Real.exp L_thresh ≤ (X_cand : ℝ) := by
      have h1 : Nat.ceil (Real.exp L_thresh) ≤ X_cand :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hL_ge : L_thresh ≤ Real.log (X_cand : ℝ) := by
      have := Real.log_le_log (Real.exp_pos L_thresh) hX_exp
      rwa [Real.log_exp] at this
    have htX_ge : t_X_min ≤ fourthRoot (X_cand : ℝ) := by
      have hX_t : t_X_min ^ 4 ≤ (X_cand : ℝ) := by
        have h1 : Nat.ceil (t_X_min ^ 4) ≤ X_cand :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have h1 : fourthRoot (t_X_min ^ 4) ≤ fourthRoot (X_cand : ℝ) := fourthRoot_mono hX_t
      have htX4_ge : 0 ≤ t_X_min := le_trans (by norm_num : (0 : ℝ) ≤ 4) (le_max_left _ _)
      rwa [fourthRoot_pow_four_self htX4_ge] at h1
    exact ⟨X_cand, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      fun i => le_trans (hh_lt_max i).le (le_trans (le_max_left _ _) (le_max_right _ _)),
      hL_ge, htX_ge⟩
  rcases hex_X with ⟨X, hX_N₀, hX_bv, hh_le_X, hL_ge, htX_ge⟩
  have hX32 : 32 ≤ X := le_trans hX₀_bv32 hX_bv
  have hX1 : 1 ≤ X := by omega
  let L := Real.log (X : ℝ)
  have htL_ge4 : 4 ≤ t_L_min := le_max_left _ _
  have hL_ge1 : 1 ≤ L := by
    have h256 : (256 : ℝ) ≤ L_thresh := by
      calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
        _ ≤ t_L_min ^ 4 := pow_le_pow_left₀ (by norm_num) htL_ge4 4
    change L_thresh ≤ L at hL_ge
    linarith only [h256, hL_ge]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let t_L := fourthRoot L
  have htL_min_le : t_L_min ≤ t_L := by
    have h1 : fourthRoot (t_L_min ^ 4) ≤ fourthRoot L := fourthRoot_mono hL_ge
    rwa [fourthRoot_pow_four_self (le_trans (by norm_num : (0 : ℝ) ≤ 4) htL_ge4)] at h1
  have ht_ge4 : 4 ≤ t_L := le_trans htL_ge4 htL_min_le
  have htL4 : t_L ^ 4 = L := fourthRoot_pow_four hL_pos.le
  have hlogL_le : Real.log L ≤ 4 * t_L := by
    simpa using log_pow_le_mul_fourthRoot 1 hL_ge1
  obtain ⟨p_bad, hp_bad, hgt_pbad, hBV_X⟩ := hBV hX_bv
  let W' := W₀ * p_bad
  have hcop_Wp : Nat.Coprime W₀ p_bad := coprime_wheelModulus_of_prime_gt hp_bad hgt_pbad
  have hW'1 : 1 ≤ W' := Nat.mul_pos hW₀1 hp_bad.pos
  have hW'_ω : W'.primeFactors.card ≤ w₀ + 1 := card_primeFactors_wheelModulus_mul_prime_le hp_bad
  have hW'_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W' :=
    fun p hp hle => dvd_mul_of_dvd_left (hW₀_wheel p hp hle) p_bad
  rcases totient_div_excised_wheel hw₀2 hp_bad hgt_pbad with
    ⟨_, hcW_le_W', hW'_le1, hw₀_ratio_le⟩
  change c_W ≤ (W'.totient : ℝ) / (W' : ℝ) at hcW_le_W'
  let R : ℝ := fourthRoot (X : ℝ) / L ^ (B_Q + 1)
  have hR_pos : 0 < R := div_pos (fourthRoot_pos (by exact_mod_cast hX1)) (pow_pos hL_pos _)
  have hlog_fourthX : Real.log (fourthRoot (X : ℝ)) = L / 4 := by
    have h4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have hlog4 : Real.log ((fourthRoot (X : ℝ)) ^ 4) = 4 * Real.log (fourthRoot (X : ℝ)) := by
      rw [Real.log_pow]; norm_num
    rw [h4] at hlog4
    change Real.log (X : ℝ) = 4 * Real.log (fourthRoot (X : ℝ)) at hlog4
    change Real.log (fourthRoot (X : ℝ)) = Real.log (X : ℝ) / 4
    linarith only [hlog4]
  have hlogR_eq : Real.log R = L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L := by
    dsimp [R]
    rw [Real.log_div (fourthRoot_pos (by exact_mod_cast hX1)).ne' (pow_pos hL_pos _).ne',
      hlog_fourthX, Real.log_pow]
  have hlogR_ge_K : K_logR_min ≤ Real.log R := by
    have ht1 : 16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min ≤ t_L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) htL_min_le)
    let B₁ : ℝ := ((B_Q + 1 : ℕ) : ℝ) + K_logR_min
    have hB₁_le : B₁ ≤ t_L := by
      have h0 : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      change ((B_Q + 1 : ℕ) : ℝ) + K_logR_min ≤ t_L
      linarith only [ht1, h0, hK_logR_pos]
    have ht4_ge : 16 * B₁ * t_L ≤ t_L ^ 4 := sixteen_mul_mul_le_pow_four hB₁_le ht_ge4
    have h1 : ((B_Q + 1 : ℕ) : ℝ) * Real.log L ≤ ((B_Q + 1 : ℕ) : ℝ) * (4 * t_L) :=
      mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg _)
    have hK_t : K_logR_min ≤ K_logR_min * t_L :=
      le_mul_of_one_le_right (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
    have hexp_B : 16 * B₁ * t_L = 4 * (((B_Q + 1 : ℕ) : ℝ) * (4 * t_L)) + 16 * (K_logR_min * t_L) := by
      dsimp [B₁]; ring
    have hKt_nn : 0 ≤ K_logR_min * t_L :=
      mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (0 : ℝ) ≤ 4) ht_ge4)
    rw [htL4] at ht4_ge
    rw [hlogR_eq]
    linarith only [ht4_ge, h1, hK_t, hexp_B, hKt_nn]
  have hlogR1 : 1 ≤ Real.log R := le_trans (le_trans one_le_two hK_logR_pos) hlogR_ge_K
  have hR1 : 1 ≤ R := by
    by_contra hlt; push Not at hlt
    have hlog_le0 : Real.log R ≤ 0 := by
      have := Real.log_le_log hR_pos hlt.le
      rwa [Real.log_one] at this
    linarith only [hlogR1, hlog_le0]
  have hR_le_fourthX : R ≤ fourthRoot (X : ℝ) :=
    div_le_self (fourthRoot_nonneg _) (one_le_pow₀ hL_ge1)
  have hRX : R < (X : ℝ) := by
    have htX_gt1 : 1 < fourthRoot (X : ℝ) := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4)
      (le_trans (le_max_left _ _) htX_ge)
    have htX4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have hlt4 : fourthRoot (X : ℝ) < (fourthRoot (X : ℝ)) ^ 4 := self_lt_pow_four htX_gt1
    linarith only [hR_le_fourthX, htX4, hlt4]
  have hlogR_le_L : Real.log R ≤ L := by
    rw [hlogR_eq]
    have hnn : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) * Real.log L :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL_ge1)
    linarith only [hnn, hL_ge1]
  let u_W : ℝ := ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R
  have huW_ge : c_W * K_logR_min ≤ u_W :=
    mul_le_mul hcW_le_W' hlogR_ge_K (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
      (le_trans hc_W_pos.le hcW_le_W')
  have huW_ge1 : 1 ≤ u_W := by
    have h1 : (C_tot + 1) / c_W ≤ K_logR_min :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := (div_le_iff₀ hc_W_pos).mp h1
    linarith only [h2, huW_ge, hC_tot_pos]
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have huW_le_L : u_W ≤ L := by
    calc u_W ≤ 1 * Real.log R := mul_le_mul_of_nonneg_right hW'_le1 (le_trans zero_le_one hlogR1)
      _ = Real.log R := one_mul _
      _ ≤ L := hlogR_le_L
  let S_1d := ∑ t ∈ sqFreeCoprimeIcc W' ⌊R⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS1d_le : S_1d ≤ 2 * u_W := by
    have hap := sum_totient_inv_log_pow_approx hW'1 hW'_ω 0 hR1
    have hconv : (∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W'),
        (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) = S_1d := by
      dsimp [S_1d, sqFreeCoprimeIcc]
      refine Finset.sum_congr rfl (fun r _ => by simp)
    rw [hconv] at hap
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
    have h1 : S_1d - u_W ≤ C_tot := (le_abs_self _).trans hap
    have hk_c : (C_tot + 1) / c_W ≤ K_logR_min :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := (div_le_iff₀ hc_W_pos).mp hk_c
    change S_1d - u_W ≤ C_tot at h1
    linarith only [h1, h2, huW_ge]
  have hS1d_le_2L : S_1d ≤ 2 * L := le_trans hS1d_le (by linarith only [huW_le_L])
  let y : (Fin (k + 1) → ℕ) → ℝ :=
    fun r => F (fun l => Real.log (r l : ℝ) / Real.log R)
  have hy_dec : ∀ r ∈ decoupledSimplex (k + 1) W' R, |y r| ≤ M_F := by
    intro r hr
    rcases (mem_decoupledSimplex hR_pos.le).mp hr with ⟨hr_c, hr_p⟩
    refine hMF_box _ (fun l => ⟨?_, ?_⟩)
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hr_c l).1))
        (le_trans zero_le_one hlogR1)
    · refine (div_le_one (lt_of_lt_of_le zero_lt_one hlogR1)).mpr (Real.log_le_log ?_ ?_)
      · exact_mod_cast (hr_c l).1
      · have hle : r l ≤ ∏ i : Fin (k + 1), r i :=
          prod_ge_coord_of_pos (fun i => (hr_c i).1) l
        exact le_trans (by exact_mod_cast hle) hr_p
  -- Instantiate lattice bounds & threshold inequalities once for the helper theorems:
  have hlat_G :
      (∑ r ∈ decoupledSimplex (k + 1) W' R, (y r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) ≤
      u_W ^ (k + 1) * I_val + C_G * (1 + Real.log R) ^ k := by
    rw [← hI_def]
    have hc := hCG_approx hW'1 hW'_ω hlogR1 hR1 (one_mul (Real.log R)).symm
    have hl := (le_abs_self _).trans hc
    simpa only [Nat.add_sub_cancel, standardSimplexEnergy, simplexEnergy, u_W, y] using
      sub_le_iff_le_add'.mp hl
  have huW_CG : 64 * (m_target : ℝ) * C_G * (2 / c_W) ^ k ≤ δ * u_W := by
    have hK : (64 * (m_target : ℝ) * C_G * (2 / c_W) ^ k) / (δ * c_W) ≤ K_logR_min :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hmul := (div_le_iff₀ (mul_pos hδ_pos hc_W_pos)).mp hK
    have hmul2 : δ * (c_W * K_logR_min) ≤ δ * u_W :=
      mul_le_mul_of_nonneg_left huW_ge hδ_pos.le
    have hring : K_logR_min * (δ * c_W) = δ * (c_W * K_logR_min) := by ring
    linarith only [hmul, hmul2, hring]
  have htX_Cprog : (64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) / δ ≤ fourthRoot (X : ℝ) :=
    le_trans (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)) htX_ge
  have hS1_bound :
      sieveS1 W₀ v₀ W' R y h_v X ≤
        (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) * (I_val + δ / (16 * (m_target : ℝ))) := by
    have hw₀_4k : 4 * ((k + 1) * (k + 1)) ≤ w₀ := by nlinarith [hw₀_kcomb]
    have hs1 := sieveS1_asymptotic_le hm hw₀2 hw₀_4k hW₀1 (dvd_mul_right W₀ p_bad) hW₀_wheel hW'_wheel
      hinj hh_le_w₀ hv₀ hX1 hR1 hlogR1 hR_le_fourthX hlogR_le_L hMF_pos hδ_pos hc_W_pos hcW_le_W'
      hCG_pos hy_dec hlat_G hC₁_w₀ huW_CG htX_Cprog huW_ge1 hS1d_le hS1d_le_2L
    calc sieveS1 W₀ v₀ W' R y h_v X
        ≤ ((X : ℝ) / (W₀ : ℝ)) * (u_W ^ (k + 1) * (I_val + δ / (16 * (m_target : ℝ)))) := hs1
      _ = (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) * (I_val + δ / (16 * (m_target : ℝ))) :=
          (mul_assoc _ _ _).symm
  have hQ_bv_cond :
      ((W₀ * (⌊R⌋₊ * ⌊R⌋₊) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_Q := by
    have hfl_le : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR_pos.le
    have hQ_le_R2 : ((W₀ * (⌊R⌋₊ * ⌊R⌋₊) : ℕ) : ℝ) ≤ (W₀ : ℝ) * R ^ 2 := by
      push_cast
      have hfl2 : (⌊R⌋₊ : ℝ) * (⌊R⌋₊ : ℝ) ≤ R ^ 2 := by
        rw [sq]; exact mul_le_mul hfl_le hfl_le (Nat.cast_nonneg _) hR_pos.le
      exact mul_le_mul_of_nonneg_left hfl2 hW₀_pos.le
    have hfourth_sq : (fourthRoot (X : ℝ)) ^ 2 = Real.sqrt (X : ℝ) := by
      unfold fourthRoot
      exact Real.sq_sqrt (Real.sqrt_nonneg _)
    have hR2_eq : R ^ 2 = Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2) := by
      dsimp [R]
      rw [div_pow, hfourth_sq, ← pow_mul]
      have : (B_Q + 1) * 2 = 2 * B_Q + 2 := by ring
      rw [this]
    have hW₀_le_L : (W₀ : ℝ) ≤ L ^ (B_Q + 2) := by
      have hnn : 0 ≤ C_bv_L := by positivity
      have htW : (W₀ : ℝ) ≤ t_L :=
        le_trans (by linarith only [hnn] : (W₀ : ℝ) ≤ (W₀ : ℝ) + C_bv_L + 4)
          (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans htL_min_le)
      have ht_le_L : t_L ≤ L := by
        rw [← htL4]; exact self_le_pow_four (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
      exact le_trans htW (le_trans ht_le_L (le_self_pow₀ hL_ge1 (by omega)))
    calc ((W₀ * (⌊R⌋₊ * ⌊R⌋₊) : ℕ) : ℝ)
        ≤ (W₀ : ℝ) * (Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2)) := by rwa [hR2_eq] at hQ_le_R2
      _ ≤ L ^ (B_Q + 2) * (Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2)) :=
          mul_le_mul_of_nonneg_right hW₀_le_L (by positivity)
      _ = Real.sqrt (X : ℝ) / L ^ B_Q := by
          have hpow_split : L ^ (2 * B_Q + 2) = L ^ (B_Q + 2) * L ^ B_Q := by
            rw [← pow_add]; congr 1; ring
          rw [hpow_split]
          field_simp [(pow_pos hL_pos (B_Q + 2)).ne', (pow_pos hL_pos B_Q).ne']
  have hlat_sum :
      u_W ^ (k + 2) * J_val - C_J_sum * (1 + Real.log R) ^ (k + 1) ≤
      ∑ m : Fin (k + 1),
        ∑ r' ∈ decoupledSimplex k W' R,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2 := by
    have h1 := hCJ_approx hW'1 hW'_ω hlogR1 hR1
    have h2 :
        u_W ^ (k + 2) * J_val -
          (∑ m : Fin (k + 1),
            ∑ r' ∈ decoupledSimplex k W' R,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) ≤
        C_J_sum * (1 + Real.log R) ^ (k + 1) := by
      have hdiff_eq :
          u_W ^ (k + 2) * J_val -
            (∑ m : Fin (k + 1),
              ∑ r' ∈ decoupledSimplex k W' R,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) =
          ∑ m : Fin (k + 1),
            (u_W ^ (k + 2) * standardMarginalEnergy m F -
              ∑ r' ∈ decoupledSimplex k W' R,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊R / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) := by
        rw [← hJ_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hdiff_eq]
      refine (Finset.sum_le_sum (fun m _ => ?_)).trans h1
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith only [h2]
  have huW_CJ : 16 * C_J_sum * (2 / c_W) ^ (k + 1) ≤ δ * u_W := by
    have hK : (16 * C_J_sum * (2 / c_W) ^ (k + 1)) / (δ * c_W) ≤ K_logR_min :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hmul := (div_le_iff₀ (mul_pos hδ_pos hc_W_pos)).mp hK
    have hmul2 : δ * (c_W * K_logR_min) ≤ δ * u_W :=
      mul_le_mul_of_nonneg_left huW_ge hδ_pos.le
    have hring : K_logR_min * (δ * c_W) = δ * (c_W * K_logR_min) := by ring
    linarith only [hmul, hmul2, hring]
  have hC_bv_le_L : C_bv_L ≤ L := by
    have htC : C_bv_L ≤ t_L :=
      le_trans (by linarith only [hW₀_pos] : C_bv_L ≤ (W₀ : ℝ) + C_bv_L + 4)
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans htL_min_le)
    have ht_le_L : t_L ≤ L := by
      rw [← htL4]; exact self_le_pow_four (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
    exact le_trans htC ht_le_L
  have hS2_bound :
      (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
        ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤
      ∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_v X m :=
    sieveS2_sum_asymptotic_ge hm hW₀1 hL_ge1 hlogR1 hI_pos hδ_pos hJ_eq_δ hc_W_pos hcW_le_W'
      hw₀_ratio_le hCJ_pos hC₂_w₀ hJ_w₀ huW_CJ hC_bv_le_L huW_ge1 hS1d_le hlat_sum
      (sieveS2_per_m_lower hw₀8 hw₀_k hW₀1 hW₀_wheel hp_bad hcop_Wp hinj hh_le_w₀ hh_le_X hv₀
        hX1 hL_pos hR1 (lt_of_lt_of_le zero_lt_one hlogR1) hRX hQ_bv_cond hMF_pos hMF_box hBV_X
        hS1d_le_2L)
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (2 : ℝ)
      linarith only [h1]
    have := Real.log_le_log (by norm_num) hexp2
    rwa [Real.log_exp] at this
  have hlog3X_le : Real.log ((3 * X : ℕ) : ℝ) ≤ L + 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast (by omega : X ≠ 0))]
    change Real.log 3 + L ≤ L + 2
    linarith only [hlog3_le2]
  have ht_dom :
      (256 * (C_neg1 + C_neg2 + 1)) / (3 * δ) ≤ t_L :=
    le_trans (le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans htL_min_le)
  have hP_pos : 0 < ((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1) :=
    mul_pos (div_pos (by exact_mod_cast hX1) hW₀_pos) (pow_pos huW_pos _)
  have hS1_nn : 0 ≤ sieveS1 W₀ v₀ W' R y h_v X :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hstrict :
      (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * sieveS1 W₀ v₀ W' R y h_v X <
      ∑ m : Fin (k + 1), sieveS2 W₀ v₀ W' R y h_v X m :=
    strict_sieve_dominance hm hX1 hI_pos hδ_pos hL_ge1 ht_ge4 htL4 hlogL_le hlog3X_le hlogR_eq
      ht_dom hP_pos hS1_nn hS1_bound hS2_bound
  obtain ⟨n, hnIoc, hcard_fin⟩ :=
    exists_multiPrime_translate_of_sieve_gt hX1 hh_le_X hstrict
  have hn_ge_N₀ : N₀ ≤ n := le_trans hX_N₀ (Finset.mem_Ioc.mp hnIoc).1.le
  refine ⟨n, hn_ge_N₀, ?_⟩
  have himg_eq :
      (Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_v i))).image h_v =
      H.filter (fun h => Nat.Prime (n + h)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hpr, rfl⟩
      exact ⟨hh_mem i, hpr⟩
    · rintro ⟨hxH, hpr⟩
      obtain ⟨i, rfl⟩ := hh_surj x hxH
      exact ⟨i, hpr, rfl⟩
  rw [← himg_eq, Finset.card_image_of_injective _ hinj]
  exact hcard_fin

/-- Unconditional `DHL (k + 1) 2` from any `P2Poly` witness whose Rayleigh quotient exceeds `4`. -/
theorem unconditional_dhl_two_of_p2Poly {k : ℕ} (hk : 1 ≤ k) (P : P2Poly)
    (hI_pos : 0 < standardSimplexEnergy (k + 1) (evalP2Poly P))
    (hRayleigh : (4 : ℝ) <
      (((k + 1 : ℕ) : ℝ) * standardMarginalEnergy (0 : Fin (k + 1)) (evalP2Poly P)) /
        standardSimplexEnergy (k + 1) (evalP2Poly P)) :
    DHL (k + 1) 2 := by
  refine unconditional_dhl_of_coordPoly_rayleigh hk (le_rfl : 1 ≤ 1)
    (isCoordPolynomial_evalP2Poly P) hI_pos ?_
  rw [totalStandardMarginalEnergy_evalP2Poly P, Nat.cast_one, mul_one]
  exact hRayleigh

/-- **Unconditional Dickson–Hardy–Littlewood Theorem `DHL[105, 2]`**:
Every admissible `105`-tuple assumes at least two prime values infinitely often. -/
theorem unconditional_dhl_105_2 : DHL 105 2 := by
  rcases four_lt_k105Trial_rayleigh with ⟨hI_pos, hRay⟩
  unfold k105Trial at hI_pos hRay
  refine unconditional_dhl_two_of_p2Poly (k := 104) (by decide) k105Poly hI_pos ?_
  norm_num
  exact hRay

/-- **Unconditional Maynard–Tao Bounded Prime Gaps Theorem (`H_1 ≤ 600`)**:
Infinitely many consecutive primes differ by at most `600`, proved unconditionally in Lean 4
from standard axioms `[propext, Classical.choice, Quot.sound]` only. -/
theorem unconditional_boundedPrimeGapAtMost_600 : BoundedPrimeGapAtMost 1 600 :=
  boundedPrimeGapAtMost_600_of_dhl105 unconditional_dhl_105_2

end TruthMines.UnconditionalPrimeGaps

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.Statement
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import TruthMines.Core.NumberTheory.Automorphic.CompactOpenHeckeAlgebra
import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IdentitySum
import TruthMines.Core.NumberTheory.Automorphic.Spherical.CentralClass

/-!
# $\mathrm{GL}_2$ Spherical $\mathrm{Sym}^k$ Basic Functions, Hecke Shell Recurrence, and $q$-Binomial Multiplicativity

This module proves:
1. The combinatorial $q$-Gaussian binomial / shell telescoping decomposition of
   `symPowerTraceMvPoly k m` into complete homogeneous $\mathrm{GL}_2$ Schur polynomials
   $\chi_{r, k m - r}(X_0, X_1) = \sum_{i = r}^{k m - r} X_0^{k m - i} X_1^i$, together with
   the all-$k$ Cauchy $q$-binomial generating series identity.
2. Exact $\mathrm{GL}_2$ double-coset multiplication in `LocalHecke 2 v`:
   - Central shift: $Z_v \cdot \mathbf{1}_{(a, b)} = \mathbf{1}_{(a + 1, b + 1)}$,
   - Hecke recurrence: $T_v \cdot \mathbf{1}_{(0, 1)} = \mathbf{1}_{(0, 2)} + (q_v + 1) Z_v$
     and $T_v \cdot \mathbf{1}_{(0, d)} = \mathbf{1}_{(0, d + 1)} + q_v Z_v \mathbf{1}_{(0, d - 1)}$
     ($d \ge 2$),
   - Normalized Satake evaluation of every determinant-shell operator
     $\sum_{i = a}^{\lfloor (a + b) / 2 \rfloor} \mathbf{1}_{(i, a + b - i)}$.
3. Place-independent evaluation `localBasicShellCoeff v k m r = (symShellCoeff k m r : ℂ)` and
   global prime-power multiplicativity of `globalBasicShellCoeff k d u`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Filter MeasureTheory Matrix
open scoped BigOperators Topology Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.CompactOpenHecke
open TruthMines.Core.NumberTheory.Automorphic.Minuscule
open TruthMines.Core.NumberTheory.Automorphic.Spherical

noncomputable section

/-! ## 1. Weight Combinatorics, Shell Telescoping, and Cauchy $q$-Binomial Series -/

/-- Number of weight multi-indices `w ∈ symPowerWeightSet k m` with second Satake exponent `r`
(the $q$-Gaussian binomial coefficient $[m + k \choose k]_q$ coefficient of $q^r$). -/
def qBinomCoeff (k m r : ℕ) : ℕ :=
  ((symPowerWeightSet k m).filter (fun w => symPowerExp1 k w = r)).card

/-- Integer shell difference $d_{k, m}(r) = c_{k, m}(r) - \mathbf{1}_{r > 0} c_{k, m}(r - 1)$
for $2 r \le k m$ (and $0$ otherwise). -/
def symShellCoeff (k m r : ℕ) : ℤ :=
  if 2 * r ≤ k * m then
    (qBinomCoeff k m r : ℤ) - (if r = 0 then 0 else (qBinomCoeff k m (r - 1) : ℤ))
  else 0

lemma mem_symPowerWeightSet_iff (k m : ℕ) (w : Fin (k + 1) → ℕ) :
    w ∈ symPowerWeightSet k m ↔ ∑ j : Fin (k + 1), w j = m := by
  simp only [symPowerWeightSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => ?_, hsum⟩
    have hle : w j ≤ ∑ i : Fin (k + 1), w i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

lemma symPowerExp0_add_symPowerExp1 (k m : ℕ) {w : Fin (k + 1) → ℕ}
    (hw : w ∈ symPowerWeightSet k m) :
    symPowerExp0 k w + symPowerExp1 k w = k * m := by
  have hsum : ∑ j : Fin (k + 1), w j = m := (mem_symPowerWeightSet_iff k m w).mp hw
  unfold symPowerExp0 symPowerExp1
  rw [← Finset.sum_add_distrib]
  calc
    ∑ j : Fin (k + 1), ((k - j.val) * w j + j.val * w j)
        = ∑ j : Fin (k + 1), k * w j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
          rw [← Nat.add_mul, Nat.sub_add_cancel hj]
    _ = k * ∑ j : Fin (k + 1), w j := (Finset.mul_sum Finset.univ w k).symm
    _ = k * m := by rw [hsum]

lemma symPowerExp1_le (k m : ℕ) {w : Fin (k + 1) → ℕ}
    (hw : w ∈ symPowerWeightSet k m) :
    symPowerExp1 k w ≤ k * m := by
  have h := symPowerExp0_add_symPowerExp1 k m hw
  omega

lemma symPowerExp0_eq_sub (k m : ℕ) {w : Fin (k + 1) → ℕ}
    (hw : w ∈ symPowerWeightSet k m) :
    symPowerExp0 k w = k * m - symPowerExp1 k w := by
  have h := symPowerExp0_add_symPowerExp1 k m hw
  omega

private lemma symPowerExp1_rev_eq (k m : ℕ) {w : Fin (k + 1) → ℕ}
    (hw : w ∈ symPowerWeightSet k m) :
    symPowerExp1 k (w ∘ Fin.rev) = k * m - symPowerExp1 k w := by
  have hsum : ∑ j : Fin (k + 1), w j = m := (mem_symPowerWeightSet_iff k m w).mp hw
  have hrev_mem : w ∘ Fin.rev ∈ symPowerWeightSet k m := by
    rw [mem_symPowerWeightSet_iff]
    exact (Equiv.sum_comp Fin.revPerm w).trans hsum
  have h0 : symPowerExp1 k (w ∘ Fin.rev) = symPowerExp0 k w := by
    unfold symPowerExp1 symPowerExp0
    refine (Equiv.sum_comp Fin.revPerm
      (fun j : Fin (k + 1) => j.val * (w ∘ Fin.rev) j)).symm.trans ?_
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Function.comp, Fin.revPerm, Fin.val_rev, Fin.rev_rev]
  rw [h0, symPowerExp0_eq_sub k m hw]

lemma qBinomCoeff_symm (k m r : ℕ) (hr : r ≤ k * m) :
    qBinomCoeff k m (k * m - r) = qBinomCoeff k m r := by
  unfold qBinomCoeff
  refine Finset.card_bij (fun w _ => w ∘ Fin.rev) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    have hsum : ∑ j : Fin (k + 1), w j = m := (mem_symPowerWeightSet_iff k m w).mp hw.1
    refine ⟨(mem_symPowerWeightSet_iff k m _).mpr ((Equiv.sum_comp Fin.revPerm w).trans hsum), ?_⟩
    rw [symPowerExp1_rev_eq k m hw.1, hw.2]
    omega
  · intro w₁ _ w₂ _ hEq
    funext j
    simpa [Function.comp, Fin.rev_rev] using congrFun hEq (Fin.rev j)
  · intro w hw
    simp only [Finset.mem_filter] at hw
    have hsum : ∑ j : Fin (k + 1), w j = m := (mem_symPowerWeightSet_iff k m w).mp hw.1
    refine ⟨w ∘ Fin.rev, ?_, by funext j; simp [Function.comp, Fin.rev_rev]⟩
    simp only [Finset.mem_filter]
    refine ⟨(mem_symPowerWeightSet_iff k m _).mpr ((Equiv.sum_comp Fin.revPerm w).trans hsum), ?_⟩
    rw [symPowerExp1_rev_eq k m hw.1, hw.2]

lemma qBinomCoeff_eq_zero_of_gt (k m r : ℕ) (hr : k * m < r) :
    qBinomCoeff k m r = 0 := by
  unfold qBinomCoeff
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hEq
  have hle := symPowerExp1_le k m hw
  omega

lemma symPowerWeightSet_zero (k : ℕ) :
    symPowerWeightSet k 0 = {(0 : Fin (k + 1) → ℕ)} := by
  ext w
  rw [mem_symPowerWeightSet_iff, Finset.mem_singleton]
  constructor
  · intro h
    funext j
    exact Finset.sum_eq_zero_iff.mp h j (Finset.mem_univ j)
  · rintro rfl
    simp

lemma qBinomCoeff_zero_degree (k r : ℕ) :
    qBinomCoeff k 0 r = if r = 0 then 1 else 0 := by
  unfold qBinomCoeff
  rw [symPowerWeightSet_zero]
  have hexp0 : symPowerExp1 k (0 : Fin (k + 1) → ℕ) = 0 := by
    unfold symPowerExp1; simp
  by_cases hr : r = 0
  · subst hr
    rw [Finset.filter_true_of_mem (fun w hw => by rw [Finset.mem_singleton.mp hw, hexp0]),
      Finset.card_singleton, ite_eq_left rfl]
  · rw [Finset.filter_false_of_mem (fun w hw => by rw [Finset.mem_singleton.mp hw, hexp0]; exact Ne.symm hr),
      Finset.card_empty, ite_eq_right hr]

lemma symShellCoeff_zero_degree (k r : ℕ) :
    symShellCoeff k 0 r = if r = 0 then 1 else 0 := by
  unfold symShellCoeff
  by_cases hr : r = 0
  · subst hr
    simp [qBinomCoeff_zero_degree]
  · simp [hr]

lemma qBinomCoeff_one_degree (k r : ℕ) (hr : r ≤ k) :
    qBinomCoeff k 1 r = 1 := by
  unfold qBinomCoeff
  let w₀ : Fin (k + 1) → ℕ := fun j => if j.val = r then 1 else 0
  have hfilt : (symPowerWeightSet k 1).filter (fun w => symPowerExp1 k w = r) = {w₀} := by
    ext w
    simp only [Finset.mem_filter, mem_symPowerWeightSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hsum, hexp⟩
      have hex : ∃ j₀ : Fin (k + 1), w j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ j : Fin (k + 1), w j = 0 := Finset.sum_eq_zero (fun j _ => hall j)
        omega
      obtain ⟨j₀, hj₀⟩ := hex
      have hpos : 1 ≤ w j₀ := Nat.one_le_iff_ne_zero.mpr hj₀
      have hother : ∀ j : Fin (k + 1), j ≠ j₀ → w j = 0 := by
        intro j hj
        by_contra hjne
        have hpos' : 1 ≤ w j := Nat.one_le_iff_ne_zero.mpr hjne
        have hpair : w j₀ + w j ≤ ∑ i : Fin (k + 1), w i := by
          rw [← Finset.sum_pair hj.symm]
          exact Finset.sum_le_sum_of_subset (fun _ _ => Finset.mem_univ _)
        omega
      have hwj₀ : w j₀ = 1 := by
        have h1 : ∑ j : Fin (k + 1), w j = w j₀ :=
          Finset.sum_eq_single j₀ (fun j _ hj => hother j hj) (by simp)
        omega
      have hjr : j₀.val = r := by
        unfold symPowerExp1 at hexp
        have h2 : ∑ j : Fin (k + 1), j.val * w j = j₀.val * w j₀ :=
          Finset.sum_eq_single j₀ (fun j _ hj => by rw [hother j hj, mul_zero]) (by simp)
        rw [h2, hwj₀, mul_one] at hexp
        exact hexp
      funext j
      by_cases hj : j = j₀
      · subst hj
        simp [w₀, hjr, hwj₀]
      · have hjv : j.val ≠ r := by
          intro hEq
          exact hj (Fin.ext (hEq.trans hjr.symm))
        simp [w₀, hjv, hother j hj]
    · rintro rfl
      let rFin : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
      have hw₀_eq : ∀ j : Fin (k + 1), w₀ j = if j = rFin then 1 else 0 := by
        intro j
        simp only [w₀, rFin, Fin.ext_iff]
      refine ⟨?_, ?_⟩
      · simp_rw [hw₀_eq]
        simp
      · unfold symPowerExp1
        simp_rw [hw₀_eq]
        simp [rFin]
  rw [hfilt, Finset.card_singleton]

lemma symShellCoeff_one_degree (k r : ℕ) :
    symShellCoeff k 1 r = if r = 0 then 1 else 0 := by
  unfold symShellCoeff
  rw [Nat.mul_one]
  by_cases hr : r = 0
  · subst hr
    simp [qBinomCoeff_one_degree k 0 (Nat.zero_le k)]
  · by_cases h2r : 2 * r ≤ k
    · have hr_le : r ≤ k := by omega
      have hr1_le : r - 1 ≤ k := by omega
      rw [ite_eq_left h2r, ite_eq_right hr, ite_eq_right hr,
        qBinomCoeff_one_degree k r hr_le, qBinomCoeff_one_degree k (r - 1) hr1_le]
      ring
    · rw [ite_eq_right h2r, ite_eq_right hr]

lemma sum_qBinomCoeff_eq_card (k m : ℕ) :
    ∑ r ∈ Finset.range (k * m + 1), qBinomCoeff k m r = (symPowerWeightSet k m).card := by
  unfold qBinomCoeff
  have hmaps : ∀ w ∈ symPowerWeightSet k m, symPowerExp1 k w ∈ Finset.range (k * m + 1) := by
    intro w hw
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (symPowerExp1_le k m hw)
  exact Finset.sum_card_fiberwise_eq_card_filter (symPowerWeightSet k m)
    (Finset.range (k * m + 1)) (symPowerExp1 k) |>.trans <| by
    congr 1
    rw [Finset.filter_true_of_mem hmaps]

lemma card_symPowerWeightSet_le (k m : ℕ) :
    (symPowerWeightSet k m).card ≤ (m + 1) ^ (k + 1) := by
  unfold symPowerWeightSet
  calc
    ((Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (m + 1))).filter
        (fun w => ∑ j : Fin (k + 1), w j = m)).card
        ≤ (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (m + 1))).card :=
          Finset.card_filter_le _ _
    _ = (m + 1) ^ (k + 1) := by
          simp [Fintype.card_piFinset]

lemma sum_norm_symShellCoeff_le (k m : ℕ) :
    ∑ r ∈ Finset.range (k * m / 2 + 1), ‖(symShellCoeff k m r : ℂ)‖ ≤
      2 * ((m + 1 : ℝ) ^ (k + 1)) := by
  have hterm : ∀ r ∈ Finset.range (k * m / 2 + 1),
      ‖(symShellCoeff k m r : ℂ)‖ ≤
        (qBinomCoeff k m r : ℝ) + (if r = 0 then 0 else (qBinomCoeff k m (r - 1) : ℝ)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have h2r : 2 * r ≤ k * m := by omega
    unfold symShellCoeff
    simp only [h2r, ↓reduceIte]
    by_cases hr0 : r = 0
    · subst hr0
      simp [Int.cast_natCast]
    · simp only [hr0, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
      exact (norm_sub_le _ _).trans (by simp)
  have hsub : Finset.range (k * m / 2 + 1) ⊆ Finset.range (k * m + 1) :=
    Finset.range_mono (by omega)
  have hsum1 : ∑ r ∈ Finset.range (k * m / 2 + 1), (qBinomCoeff k m r : ℝ) ≤
      ((m + 1 : ℝ) ^ (k + 1)) := by
    calc
      ∑ r ∈ Finset.range (k * m / 2 + 1), (qBinomCoeff k m r : ℝ)
          ≤ ∑ r ∈ Finset.range (k * m + 1), (qBinomCoeff k m r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      _ = ((∑ r ∈ Finset.range (k * m + 1), qBinomCoeff k m r : ℕ) : ℝ) := by
            push_cast; rfl
      _ = ((symPowerWeightSet k m).card : ℝ) := by rw [sum_qBinomCoeff_eq_card]
      _ ≤ ((m + 1 : ℝ) ^ (k + 1)) := by exact_mod_cast card_symPowerWeightSet_le k m
  have hsum2 : ∑ r ∈ Finset.range (k * m / 2 + 1),
      (if r = 0 then (0 : ℝ) else (qBinomCoeff k m (r - 1) : ℝ)) ≤
      ((m + 1 : ℝ) ^ (k + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    calc
      ∑ i ∈ Finset.range (k * m / 2), (qBinomCoeff k m i : ℝ)
          ≤ ∑ r ∈ Finset.range (k * m / 2 + 1), (qBinomCoeff k m r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ ((m + 1 : ℝ) ^ (k + 1)) := hsum1
  calc
    ∑ r ∈ Finset.range (k * m / 2 + 1), ‖(symShellCoeff k m r : ℂ)‖
        ≤ ∑ r ∈ Finset.range (k * m / 2 + 1),
            ((qBinomCoeff k m r : ℝ) + (if r = 0 then 0 else (qBinomCoeff k m (r - 1) : ℝ))) :=
          Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range (k * m / 2 + 1), (qBinomCoeff k m r : ℝ)) +
          ∑ r ∈ Finset.range (k * m / 2 + 1),
            (if r = 0 then (0 : ℝ) else (qBinomCoeff k m (r - 1) : ℝ)) :=
          Finset.sum_add_distrib
    _ ≤ ((m + 1 : ℝ) ^ (k + 1)) + ((m + 1 : ℝ) ^ (k + 1)) := add_le_add hsum1 hsum2
    _ = 2 * ((m + 1 : ℝ) ^ (k + 1)) := by ring

lemma sum_symShellCoeff_range (k m M : ℕ) (hM : 2 * M ≤ k * m) :
    ∑ r ∈ Finset.range (M + 1), symShellCoeff k m r = (qBinomCoeff k m M : ℤ) := by
  induction M with
  | zero =>
    simp [symShellCoeff]
  | succ M ih =>
    have hM' : 2 * M ≤ k * m := by omega
    rw [Finset.sum_range_succ, ih hM']
    unfold symShellCoeff
    simp only [hM, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
    ring
/-- Complete homogeneous symmetric polynomial $\chi_{a, b}(X_0, X_1) = \sum_{i = a}^b X_0^{a + b - i} X_1^i$
representing the $\mathrm{GL}_2$ Schur character of highest weight $(a, b)$. -/
def shellCharMvPoly (a b : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ i ∈ Finset.Icc a b,
    (MvPolynomial.X (0 : Fin 2)) ^ (a + b - i) * (MvPolynomial.X (1 : Fin 2)) ^ i

lemma shellCharMvPoly_isSymmetric (a b : ℕ) (_hab : a ≤ b) :
    (shellCharMvPoly a b).IsSymmetric := by
  intro σ
  unfold shellCharMvPoly
  rw [map_sum]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> simp
  by_cases h0 : σ 0 = 0
  · have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      rcases hfin2 (σ 1) with h | h
      · exact False.elim (hne h)
      · exact h
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [map_mul, map_pow, MvPolynomial.rename_X, h0, h1]
  · have h0' : σ 0 = 1 := by
      rcases hfin2 (σ 0) with h | h
      · exact False.elim (h0 h)
      · exact h
    have h1' : σ 1 = 0 := by
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0'] at hne
      rcases hfin2 (σ 1) with h | h
      · exact h
      · exact False.elim (hne h)
    refine Finset.sum_bij (fun i _ => a + b - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨a + b - i, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hsub : a + b - (a + b - i) = i := by omega
      simp [map_mul, map_pow, MvPolynomial.rename_X, h0', h1', hsub, mul_comm]

/-- Element of `SymmetricLaurent 2` attached to `shellCharMvPoly a b`. -/
def shellCharLaurent (a b : ℕ) (hab : a ≤ b) : SymmetricLaurent 2 :=
  symmetricPolynomialToLaurent 2 ⟨shellCharMvPoly a b, shellCharMvPoly_isSymmetric a b hab⟩

lemma symPowerTraceMvPoly_eq_sum_qBinom (k m : ℕ) :
    symPowerTraceMvPoly k m =
      ∑ s ∈ Finset.range (k * m + 1),
        (qBinomCoeff k m s : ℂ) •
          ((MvPolynomial.X (0 : Fin 2)) ^ (k * m - s) * (MvPolynomial.X (1 : Fin 2)) ^ s) := by
  unfold symPowerTraceMvPoly qBinomCoeff
  have hmaps : ∀ w ∈ symPowerWeightSet k m, symPowerExp1 k w ∈ Finset.range (k * m + 1) := by
    intro w hw
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (symPowerExp1_le k m hw)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  let P : MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.X (0 : Fin 2)) ^ (k * m - s) * (MvPolynomial.X (1 : Fin 2)) ^ s
  have hcongr :
      ∑ w ∈ (symPowerWeightSet k m).filter (fun w => symPowerExp1 k w = s),
        ((MvPolynomial.X (0 : Fin 2)) ^ symPowerExp0 k w *
          (MvPolynomial.X (1 : Fin 2)) ^ symPowerExp1 k w : MvPolynomial (Fin 2) ℂ) =
      ∑ _w ∈ (symPowerWeightSet k m).filter (fun w => symPowerExp1 k w = s), P := by
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [Finset.mem_filter] at hw
    dsimp [P]
    rw [symPowerExp0_eq_sub k m hw.1, hw.2]
  rw [hcongr, Finset.sum_const]
  exact (Nat.cast_smul_eq_nsmul ℂ (qBinomCoeff k m s) P).symm

/-- General telescoping lemma over any additive commutative group / module over `ℂ`:
$\sum_{r = 0}^{\lfloor k m / 2 \rfloor} d_{k, m}(r) \sum_{s = r}^{k m - r} F(s)
= \sum_{s = 0}^{k m} c_{k, m}(s) F(s)$. -/
lemma sum_symShellCoeff_Icc {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k m : ℕ) (F : ℕ → M) :
    ∑ r ∈ Finset.range (k * m / 2 + 1),
      (symShellCoeff k m r : ℂ) • (∑ s ∈ Finset.Icc r (k * m - r), F s) =
    ∑ s ∈ Finset.range (k * m + 1), (qBinomCoeff k m s : ℂ) • F s := by
  have hIcc : ∀ r ∈ Finset.range (k * m / 2 + 1),
      ∑ s ∈ Finset.Icc r (k * m - r), F s =
        ∑ s ∈ Finset.range (k * m + 1), if r ≤ s ∧ s ≤ k * m - r then F s else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  calc
    ∑ r ∈ Finset.range (k * m / 2 + 1),
        (symShellCoeff k m r : ℂ) • (∑ s ∈ Finset.Icc r (k * m - r), F s)
        = ∑ r ∈ Finset.range (k * m / 2 + 1),
            ∑ s ∈ Finset.range (k * m + 1),
              if r ≤ s ∧ s ≤ k * m - r then (symShellCoeff k m r : ℂ) • F s else 0 := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [hIcc r hr, Finset.smul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          split_ifs <;> simp
    _ = ∑ s ∈ Finset.range (k * m + 1),
          ∑ r ∈ Finset.range (k * m / 2 + 1),
            if r ≤ s ∧ s ≤ k * m - r then (symShellCoeff k m r : ℂ) • F s else 0 :=
          Finset.sum_comm
    _ = ∑ s ∈ Finset.range (k * m + 1), (qBinomCoeff k m s : ℂ) • F s := by
          refine Finset.sum_congr rfl (fun s hs => ?_)
          rw [Finset.mem_range] at hs
          let M₀ := min s (k * m - s)
          have h2M₀ : 2 * M₀ ≤ k * m := by dsimp [M₀]; omega
          have hfilt :
              (Finset.range (k * m / 2 + 1)).filter (fun r => r ≤ s ∧ s ≤ k * m - r) =
                Finset.range (M₀ + 1) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_range, M₀]
            omega
          rw [← Finset.sum_filter, hfilt, ← Finset.sum_smul]
          have htel : (∑ r ∈ Finset.range (M₀ + 1), (symShellCoeff k m r : ℂ)) =
              (qBinomCoeff k m s : ℂ) := by
            have hZ := congrArg (Int.cast : ℤ → ℂ) (sum_symShellCoeff_range k m M₀ h2M₀)
            push_cast at hZ
            rw [hZ]
            congr 1
            by_cases hle : s ≤ k * m - s
            · have : M₀ = s := Nat.min_eq_left hle
              rw [this]
            · have : M₀ = k * m - s := Nat.min_eq_right (by omega)
              rw [this, qBinomCoeff_symm k m s (by omega)]
          rw [htel]

lemma symPowerTraceMvPoly_eq_sum_shellChar (k m : ℕ) :
    symPowerTraceMvPoly k m =
      ∑ r ∈ Finset.range (k * m / 2 + 1),
        (symShellCoeff k m r : ℂ) • shellCharMvPoly r (k * m - r) := by
  rw [symPowerTraceMvPoly_eq_sum_qBinom]
  symm
  refine (Finset.sum_congr rfl (fun r hr => ?_)).trans
    (sum_symShellCoeff_Icc k m (fun s =>
      (MvPolynomial.X (0 : Fin 2)) ^ (k * m - s) * (MvPolynomial.X (1 : Fin 2)) ^ s))
  rw [Finset.mem_range] at hr
  have hsub : r + (k * m - r) = k * m := by omega
  unfold shellCharMvPoly
  rw [hsub]

lemma symPowerTraceLaurent_eq_sum_shellChar (k m : ℕ) :
    symPowerTraceLaurent k m =
      ∑ r ∈ (Finset.range (k * m / 2 + 1)).attach,
        (symShellCoeff k m r.1 : ℂ) •
          shellCharLaurent r.1 (k * m - r.1) (by
            have hr' := Finset.mem_range.mp r.2; omega) := by
  apply Subtype.ext
  change polynomialToLaurent 2 (symPowerTraceMvPoly k m) = _
  rw [symPowerTraceMvPoly_eq_sum_shellChar, map_sum, AddSubmonoidClass.coe_finsetSum,
    ← Finset.sum_attach (Finset.range (k * m / 2 + 1))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_smul]
  rfl

/-- Local shell geometric identity:
$\sum_{r = 0}^{\lfloor k m / 2 \rfloor} d_{k, m}(r) \sum_{a = 0}^{k m - 2 r} Y^{r + a}
= \sum_{w \in W(k, m)} Y^{e_1(w)}$. -/
lemma sum_symShellCoeff_geom (k m : ℕ) (Y : ℂ) :
    ∑ r ∈ Finset.range (k * m / 2 + 1),
      (symShellCoeff k m r : ℂ) * (∑ a ∈ Finset.range (k * m - 2 * r + 1), Y ^ (r + a)) =
    ∑ w ∈ symPowerWeightSet k m, Y ^ symPowerExp1 k w := by
  have hshift : ∀ r ∈ Finset.range (k * m / 2 + 1),
      ∑ a ∈ Finset.range (k * m - 2 * r + 1), Y ^ (r + a) =
        ∑ s ∈ Finset.Icc r (k * m - r), Y ^ s := by
    intro r hr
    rw [Finset.mem_range] at hr
    refine Finset.sum_bij (fun a _ => r + a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Icc]
      omega
    · intro a₁ _ a₂ _ hEq; omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      exact ⟨s - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  calc
    ∑ r ∈ Finset.range (k * m / 2 + 1),
        (symShellCoeff k m r : ℂ) * (∑ a ∈ Finset.range (k * m - 2 * r + 1), Y ^ (r + a))
        = ∑ r ∈ Finset.range (k * m / 2 + 1),
            (symShellCoeff k m r : ℂ) • (∑ s ∈ Finset.Icc r (k * m - r), Y ^ s) := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [hshift r hr, smul_eq_mul]
    _ = ∑ s ∈ Finset.range (k * m + 1), (qBinomCoeff k m s : ℂ) • (Y ^ s) :=
          sum_symShellCoeff_Icc k m (fun s => Y ^ s)
    _ = ∑ w ∈ symPowerWeightSet k m, Y ^ symPowerExp1 k w := by
          have hmaps : ∀ w ∈ symPowerWeightSet k m,
              symPowerExp1 k w ∈ Finset.range (k * m + 1) := by
            intro w hw
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (symPowerExp1_le k m hw)
          symm
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hc : ∑ w ∈ (symPowerWeightSet k m).filter (fun w => symPowerExp1 k w = s),
              Y ^ symPowerExp1 k w =
            ∑ _w ∈ (symPowerWeightSet k m).filter (fun w => symPowerExp1 k w = s), Y ^ s :=
            Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
          rw [hc, Finset.sum_const, qBinomCoeff]
          exact (Nat.cast_smul_eq_nsmul (R := ℂ) (M := ℂ)
            ((symPowerWeightSet k m).filter (fun w => symPowerExp1 k w = s)).card (Y ^ s)).symm

/-- Recursive decomposition of `symPowerWeightSet (k + 1) m` along the last coordinate
`a = w (Fin.last (k + 1))` and `w' = w ∘ Fin.castSucc ∈ symPowerWeightSet k (m - a)`. -/
lemma sum_symPowerWeightSet_succ (k m : ℕ) (Y T : ℂ) :
    (∑ w ∈ symPowerWeightSet (k + 1) m, Y ^ symPowerExp1 (k + 1) w) * T ^ m =
      ∑ ij ∈ Finset.antidiagonal m,
        ((∑ w' ∈ symPowerWeightSet k ij.1, Y ^ symPowerExp1 k w') * T ^ ij.1) *
          ((Y ^ (k + 1) * T) ^ ij.2) := by
  rw [Finset.sum_mul]
  let φ : (Fin (k + 2) → ℕ) → ℕ × ℕ :=
    fun w => (m - w (Fin.last (k + 1)), w (Fin.last (k + 1)))
  have hmaps : ∀ w ∈ symPowerWeightSet (k + 1) m, φ w ∈ Finset.antidiagonal m := by
    intro w hw
    have hsum := (mem_symPowerWeightSet_iff (k + 1) m w).mp hw
    have hle : w (Fin.last (k + 1)) ≤ m := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [Finset.mem_antidiagonal]
    dsimp [φ]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  rw [Finset.mem_antidiagonal] at hij
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_bij (fun w _ => w ∘ Fin.castSucc) ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hφ1 : m - w (Fin.last (k + 1)) = ij.1 := congrArg Prod.fst hw.2
    have hφ2 : w (Fin.last (k + 1)) = ij.2 := congrArg Prod.snd hw.2
    have hsum := (mem_symPowerWeightSet_iff (k + 1) m w).mp hw.1
    rw [Fin.sum_univ_castSucc] at hsum
    rw [mem_symPowerWeightSet_iff]
    change (∑ i : Fin (k + 1), w i.castSucc) = ij.1
    omega
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [Finset.mem_filter] at hw₁ hw₂
    have h1 : w₁ (Fin.last (k + 1)) = ij.2 := congrArg Prod.snd hw₁.2
    have h2 : w₂ (Fin.last (k + 1)) = ij.2 := congrArg Prod.snd hw₂.2
    funext j
    refine Fin.lastCases ?_ (fun i => congrFun hEq i) j
    exact h1.trans h2.symm
  · intro w' hw'
    have hsum' := (mem_symPowerWeightSet_iff k ij.1 w').mp hw'
    let w : Fin (k + 2) → ℕ := Fin.snoc w' ij.2
    refine ⟨w, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_symPowerWeightSet_iff, Fin.sum_univ_castSucc]
        simp [w, hsum', hij]
      · apply Prod.ext
        · dsimp [φ, w]; simp; omega
        · dsimp [φ, w]; simp
    · funext i
      simp [w]
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hφ2 : w (Fin.last (k + 1)) = ij.2 := congrArg Prod.snd hw.2
    have hexp : symPowerExp1 (k + 1) w =
        symPowerExp1 k (w ∘ Fin.castSucc) + (k + 1) * ij.2 := by
      unfold symPowerExp1
      rw [Fin.sum_univ_castSucc]
      simp [Function.comp, hφ2]
    rw [hexp, ← hij, pow_add, pow_add, mul_pow, pow_mul]
    ring

private lemma prod_one_sub_inv_succ (k : ℕ) (Y T : ℂ) :
    (∏ j : Fin (k + 1), (1 - Y ^ j.val * T)⁻¹) * (1 - (Y ^ (k + 1) * T))⁻¹ =
      ∏ j : Fin (k + 1 + 1), (1 - Y ^ j.val * T)⁻¹ := by
  rw [Fin.prod_univ_castSucc (n := k + 1)]
  rfl

/-- Absolute summability and exact Cauchy $q$-binomial generating series identity:
when `‖Y ^ j * T‖ < 1` for every `0 ≤ j ≤ k`,
$\sum_{m = 0}^\infty \left(\sum_{w \in W(k, m)} Y^{e_1(w)}\right) T^m
= \prod_{j = 0}^k (1 - Y^j T)^{-1}$. -/
lemma summable_norm_and_tsum_symPowerWeight_geom (k : ℕ) (Y T : ℂ)
    (hYT : ∀ j : Fin (k + 1), ‖Y ^ j.val * T‖ < 1) :
    Summable (fun m : ℕ => ‖(∑ w ∈ symPowerWeightSet k m, Y ^ symPowerExp1 k w) * T ^ m‖) ∧
      (∑' m : ℕ, (∑ w ∈ symPowerWeightSet k m, Y ^ symPowerExp1 k w) * T ^ m) =
        ∏ j : Fin (k + 1), (1 - Y ^ j.val * T)⁻¹ := by
  induction k with
  | zero =>
    have hT : ‖T‖ < 1 := by simpa using hYT 0
    have hw0 : ∀ m : ℕ, (∑ w ∈ symPowerWeightSet 0 m, Y ^ symPowerExp1 0 w) * T ^ m = T ^ m := by
      intro m
      have hset : symPowerWeightSet 0 m = {fun _ => m} := by
        ext w
        rw [mem_symPowerWeightSet_iff, Finset.mem_singleton]
        constructor
        · intro h
          funext j
          fin_cases j
          simpa using h
        · rintro rfl
          simp
      rw [hset, Finset.sum_singleton]
      simp [symPowerExp1]
    have hfn : (fun m : ℕ => (∑ w ∈ symPowerWeightSet 0 m, Y ^ symPowerExp1 0 w) * T ^ m) =
        (fun m : ℕ => T ^ m) := funext hw0
    have hfnn : (fun m : ℕ => ‖(∑ w ∈ symPowerWeightSet 0 m, Y ^ symPowerExp1 0 w) * T ^ m‖) =
        (fun m : ℕ => ‖T‖ ^ m) := funext (fun m => by rw [hw0 m, norm_pow])
    rw [hfn, hfnn]
    refine ⟨summable_geometric_of_lt_one (norm_nonneg T) hT, ?_⟩
    rw [tsum_geometric_of_norm_lt_one hT, Fin.prod_univ_one]
    simp
  | succ k ih =>
    have hYTk : ∀ j : Fin (k + 1), ‖Y ^ j.val * T‖ < 1 :=
      fun j => by simpa using hYT j.castSucc
    obtain ⟨hsum1, htsum1⟩ := ih hYTk
    let q := Y ^ (k + 1) * T
    have hq : ‖q‖ < 1 := by simpa [q] using hYT (Fin.last (k + 1))
    have hsum2 : Summable (fun a : ℕ => ‖q ^ a‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg q) hq
    let f₀ : ℕ → ℂ := fun a => (∑ w' ∈ symPowerWeightSet k a, Y ^ symPowerExp1 k w') * T ^ a
    let g₀ : ℕ → ℂ := fun b => q ^ b
    have hf₀ : Summable (fun a => ‖f₀ a‖) := hsum1
    have hg₀ : Summable (fun b => ‖g₀ b‖) := hsum2
    have hfn :
        (fun m : ℕ => (∑ w ∈ symPowerWeightSet (k + 1) m, Y ^ symPowerExp1 (k + 1) w) * T ^ m) =
        (fun m : ℕ => ∑ ij ∈ Finset.antidiagonal m, f₀ ij.1 * g₀ ij.2) :=
      funext (fun m => sum_symPowerWeightSet_succ k m Y T)
    have hfnn :
        (fun m : ℕ => ‖(∑ w ∈ symPowerWeightSet (k + 1) m, Y ^ symPowerExp1 (k + 1) w) * T ^ m‖) =
        (fun m : ℕ => ‖∑ ij ∈ Finset.antidiagonal m, f₀ ij.1 * g₀ ij.2‖) :=
      funext (fun m => congrArg norm (sum_symPowerWeightSet_succ k m Y T))
    rw [hfnn, hfn]
    refine ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm hf₀ hg₀, ?_⟩
    have hprod := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := f₀) (g := g₀) hf₀ hg₀).symm
    have htf : (∑' a : ℕ, f₀ a) = ∏ j : Fin (k + 1), (1 - Y ^ j.val * T)⁻¹ := htsum1
    have htg : (∑' b : ℕ, g₀ b) = (1 - q)⁻¹ := tsum_geometric_of_norm_lt_one hq
    exact hprod.trans ((congrArg₂ (· * ·) htf htg).trans (prod_one_sub_inv_succ k Y T))

lemma hasSum_symPowerWeight_geom (k : ℕ) (Y T : ℂ)
    (hYT : ∀ j : Fin (k + 1), ‖Y ^ j.val * T‖ < 1) :
    HasSum
      (fun m : ℕ => (∑ w ∈ symPowerWeightSet k m, Y ^ symPowerExp1 k w) * T ^ m)
      (∏ j : Fin (k + 1), (1 - Y ^ j.val * T)⁻¹) := by
  obtain ⟨hsum, htsum⟩ := summable_norm_and_tsum_symPowerWeight_geom k Y T hYT
  exact htsum ▸ hsum.of_norm.hasSum

/-! ## 2. Exact $\mathrm{GL}_2$ Hecke Double-Coset Multiplication and Satake Shell Formula -/

private lemma ascendingWeight2_ext {ell eta : AscendingWeight 2}
    (h0 : ell.val 0 = eta.val 0) (h1 : ell.val 1 = eta.val 1) : ell = eta := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma weightDegree2_eq (ell : AscendingWeight 2) :
    weightDegree ell = ell.val 0 + ell.val 1 := by
  unfold weightDegree
  rw [Fin.sum_univ_two]

private lemma cartanPrefix2_one (ell : AscendingWeight 2) :
    cartanPrefix ell (1 : Fin 3) = ell.val 0 := by
  unfold cartanPrefix prefixSum
  simp

/-- Central translation in `LocalHecke 2 v`: multiplying by the scalar uniformizer class
`cartanOperator v (constantCartanWeight 2 m)` shifts any Cartan label by `(m, m)`. -/
lemma cartanOperator_central_mul (v : FinPlace ℚ) (m : ℤ) (ell : AscendingWeight 2) :
    cartanOperator v (constantCartanWeight 2 m) * cartanOperator v ell =
      cartanOperator v (addWeight (constantCartanWeight 2 m) ell) := by
  classical
  let z := uniformizerDiagonal v (constantCartanWeight 2 m).val
  let b := uniformizerDiagonal v ell.val
  let hA : (doubleCosetSupport (Hyperspecial 2 v) z).Finite := sphericalCosetSupport_finite v z
  let hB : (doubleCosetSupport (Hyperspecial 2 v) b).Finite := sphericalCosetSupport_finite v b
  apply (cartanCoefficients v).injective
  rw [cartanCoefficients_operator]
  apply Finsupp.ext
  intro nu
  rw [cartanCoefficients_apply]
  change (symbol (Hyperspecial 2 v)
    (trueDoubleCoset ℂ (Hyperspecial 2 v) z hA * trueDoubleCoset ℂ (Hyperspecial 2 v) b hB)).val.coeff
    (QuotientGroup.mk (uniformizerDiagonal v nu.val)) =
    Finsupp.single (addWeight (constantCartanWeight 2 m) ell) 1 nu
  rw [doubleCosetProduct_count]
  have hsing : hA.toFinset = {QuotientGroup.mk z} := by
    ext c
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    change c ∈ doubleCosetSupport (Hyperspecial 2 v) z ↔
      c ∈ ({QuotientGroup.mk z} : Set (FinitePlaceGL 2 v ⧸ Hyperspecial 2 v))
    rw [constantDoubleCosetSupport]
  unfold doubleCosetProductWitnesses
  rw [hsing]
  let c₀ : FinitePlaceGL 2 v ⧸ Hyperspecial 2 v := QuotientGroup.mk z
  let d : FinitePlaceGL 2 v ⧸ Hyperspecial 2 v := QuotientGroup.mk (uniformizerDiagonal v nu.val)
  have hout : QuotientGroup.mk (s := Hyperspecial 2 v) (Quotient.out c₀) = QuotientGroup.mk z :=
    Quotient.out_eq c₀
  have hrel : z⁻¹ * Quotient.out c₀ ∈ Hyperspecial 2 v := QuotientGroup.eq.mp hout.symm
  let k₀ : Hyperspecial 2 v := ⟨z⁻¹ * Quotient.out c₀, hrel⟩
  have hout_eq : Quotient.out c₀ = z * k₀.val := by
    change Quotient.out c₀ = z * (z⁻¹ * Quotient.out c₀)
    group
  have hmem_iff : (Quotient.out c₀)⁻¹ • d ∈ doubleCosetSupport (Hyperspecial 2 v) b ↔
      nu = addWeight (constantCartanWeight 2 m) ell := by
    have h1 : (Quotient.out c₀)⁻¹ • d ∈ doubleCosetSupport (Hyperspecial 2 v) b ↔
        (symbol (Hyperspecial 2 v) (trueDoubleCoset ℂ (Hyperspecial 2 v) b hB)).val.coeff
          ((Quotient.out c₀)⁻¹ • d) = 1 := by
      rw [symbol_doubleCoset_coeff]
      by_cases hm : (Quotient.out c₀)⁻¹ • d ∈ doubleCosetSupport (Hyperspecial 2 v) b <;> simp [hm]
    have h2 : (symbol (Hyperspecial 2 v) (trueDoubleCoset ℂ (Hyperspecial 2 v) b hB)).val.coeff
        ((Quotient.out c₀)⁻¹ • d) =
        (symbol (Hyperspecial 2 v) (trueDoubleCoset ℂ (Hyperspecial 2 v) b hB)).val.coeff (z⁻¹ • d) := by
      rw [hout_eq, _root_.mul_inv_rev, mul_smul]
      exact invariant_coeff_smul (Hyperspecial 2 v)
        (symbol (Hyperspecial 2 v) (trueDoubleCoset ℂ (Hyperspecial 2 v) b hB)) k₀⁻¹ (z⁻¹ • d)
    let nu_sub : AscendingWeight 2 :=
      ⟨fun i => nu.val i - m, fun i j hij => sub_le_sub_right (nu.property hij) m⟩
    have hzinv : z⁻¹ * uniformizerDiagonal v nu.val = uniformizerDiagonal v nu_sub.val := by
      have hadd : (constantCartanWeight 2 m).val + nu_sub.val = nu.val := by
        funext i; simp [constantCartanWeight, nu_sub]
      have hu := uniformizerDiagonal_add v (constantCartanWeight 2 m).val nu_sub.val
      rw [hadd] at hu
      change z⁻¹ * uniformizerDiagonal v nu.val = _
      rw [hu, inv_mul_cancel_left]
    have h3 : z⁻¹ • d = QuotientGroup.mk (uniformizerDiagonal v nu_sub.val) := by
      change QuotientGroup.mk (z⁻¹ * uniformizerDiagonal v nu.val) = _
      rw [hzinv]
    have h3' : ((symbol (Hyperspecial 2 v) (trueDoubleCoset ℂ (Hyperspecial 2 v) b hB)).val.coeff
        (QuotientGroup.mk (uniformizerDiagonal v nu_sub.val)) = 1) ↔
        (QuotientGroup.mk (uniformizerDiagonal v nu_sub.val) :
          FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈ doubleCosetSupport (Hyperspecial 2 v) b := by
      rw [symbol_doubleCoset_coeff]
      by_cases hm : (QuotientGroup.mk (uniformizerDiagonal v nu_sub.val) :
          FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈ doubleCosetSupport (Hyperspecial 2 v) b <;> simp [hm]
    have h4 : (QuotientGroup.mk (uniformizerDiagonal v nu_sub.val) :
        FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈
        doubleCosetSupport (Hyperspecial 2 v) b ↔ nu_sub = ell := by
      rw [← doubleOfCoset_eq_iff, doubleOfCoset_mk]
      exact (cartanDoubleCoset_injective v).eq_iff
    have h5 : nu_sub = ell ↔ nu = addWeight (constantCartanWeight 2 m) ell := by
      constructor
      · intro hEq
        apply Subtype.ext; funext i
        have hi := congrFun (congrArg Subtype.val hEq) i
        change nu_sub.val i = ell.val i at hi
        change nu.val i = m + ell.val i
        dsimp [nu_sub] at hi; omega
      · intro hEq
        apply Subtype.ext; funext i
        have hi := congrFun (congrArg Subtype.val hEq) i
        change nu.val i = m + ell.val i at hi
        change nu.val i - m = ell.val i
        omega
    rw [h1, h2, h3]
    exact h3'.trans (h4.trans h5)
  by_cases hnu : nu = addWeight (constantCartanWeight 2 m) ell
  · have hm : (Quotient.out c₀)⁻¹ • d ∈ doubleCosetSupport (Hyperspecial 2 v) b := hmem_iff.mpr hnu
    rw [Finset.filter_true_of_mem (fun x hx => by
      rw [Finset.mem_singleton.mp hx]; exact hm)]
    rw [Finset.card_singleton, Nat.cast_one, hnu, Finsupp.single_eq_same]
  · have hm : (Quotient.out c₀)⁻¹ • d ∉ doubleCosetSupport (Hyperspecial 2 v) b := fun h => hnu (hmem_iff.mp h)
    rw [Finset.filter_false_of_mem (fun x hx => by
      rw [Finset.mem_singleton.mp hx]; exact hm)]
    rw [Finset.card_empty, Nat.cast_zero, Finsupp.single_eq_of_ne hnu]

private lemma uniformizer_zpow_mem_subring_iff (v : FinPlace ℚ) (t : ℤ) :
    ((v.uniformizer : (Place.fin v).Completion) ^ t) ∈ (Place.fin v).subring ↔ 0 ≤ t := by
  change ((v.uniformizer : (Place.fin v).Completion) ^ t) ∈
    Local.integers (Place.fin v).Completion ↔ 0 ≤ t
  rw [Local.mem_integers]
  simpa only [v.ord_zpow, v.ord_uniformizer, mul_one, Units.val_zpow_eq_zpow_val] using
    (v.ord_nonneg_iff (v.uniformizer ^ t)).symm

private lemma uniformizer_inv_not_mem_subring (v : FinPlace ℚ) :
    ((v.uniformizer : (Place.fin v).Completion) ^ (-1 : ℤ)) ∉ (Place.fin v).subring := by
  rw [uniformizer_zpow_mem_subring_iff]
  omega

private lemma uniformizerDiagonal_mem_subring_matrix (v : FinPlace ℚ) (ell : Fin 2 → ℤ)
    (h : ∀ i, 0 ≤ ell i) :
    (uniformizerDiagonal v ell).val ∈ (Place.fin v).subring.matrix := by
  intro i j
  rw [uniformizerDiagonal_matrix]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact (uniformizer_zpow_mem_subring_iff v (ell i)).mpr (h i)
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact (Place.fin v).subring.zero_mem

private lemma doubleCoset_pair_zero_entries_integral (v : FinPlace ℚ) (d : ℕ)
    {M : FinitePlaceGL 2 v}
    (hM : (QuotientGroup.mk M : FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈
      doubleCosetSupport (Hyperspecial 2 v)
        (uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val)) :
    M.val ∈ (Place.fin v).subring.matrix := by
  have hmem : M ∈ DoubleCoset.doubleCoset
      (uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val)
      (Hyperspecial 2 v) (Hyperspecial 2 v) :=
    DoubleCoset.mem_doubleCoset.mpr
      (DoubleCoset.eq.mp ((doubleOfCoset_eq_iff (Hyperspecial 2 v)
        (QuotientGroup.mk M) _).mpr hM).symm)
  obtain ⟨u, hu, w, hw, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have hu' : u.val ∈ (Place.fin v).subring.matrix :=
    hasIntegralEntries_of_integralGroup v ⟨u, hu⟩
  have hw' : w.val ∈ (Place.fin v).subring.matrix :=
    hasIntegralEntries_of_integralGroup v ⟨w, hw⟩
  have hd' : (uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val).val ∈
      (Place.fin v).subring.matrix := by
    apply uniformizerDiagonal_mem_subring_matrix
    intro i; fin_cases i <;> simp [ascendingCartanPair]
  exact ((Place.fin v).subring.matrix (n := Fin 2)).mul_mem
    (((Place.fin v).subring.matrix (n := Fin 2)).mul_mem hu' hd') hw'

/-- Upper bound `nu.val 0 ≤ 1` on any Cartan class appearing in `T_v * 1_{(0, d)}`. -/
private lemma cartan_T_mul_pair_zero_le_one (v : FinPlace ℚ) (d : ℕ) (nu : AscendingWeight 2)
    (h : cartanCoefficients v
      (cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
        cartanOperator v (ascendingCartanPair 0 d (Nat.zero_le d))) nu ≠ 0) :
    nu.val 0 ≤ 1 := by
  rw [cartanCoefficients_apply] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := doubleCosetProduct_mem_of_coeff_ne_zero
    (Hyperspecial 2 v)
    (uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)
    (uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val)
    (uniformizerDiagonal v nu.val)
    (sphericalCosetSupport_finite v _) (sphericalCosetSupport_finite v _) h
  by_contra hgt
  have hnu0 : 2 ≤ nu.val 0 := by omega
  have hnu1 : 2 ≤ nu.val 1 := hnu0.trans (nu.property (by decide : (0 : Fin 2) ≤ 1))
  obtain ⟨ux, hux, wx, hwx, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨uy, huy, wy, hwy, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  let π : (Place.fin v).Completion := v.uniformizer
  have hπ0 : π ≠ 0 := v.uniformizer.ne_zero
  -- `π • x⁻¹.val = wx⁻¹ * diag(π, 1) * ux⁻¹ ∈ M_2(O_v)`
  have hxinv_int : π • ((ux * uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val * wx)⁻¹).val ∈
      (Place.fin v).subring.matrix := by
    have hinv_eq : ((ux * uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val * wx)⁻¹).val =
        (wx⁻¹).val * (uniformizerDiagonal v ![(0 : ℤ), -1]).val * (ux⁻¹).val := by
      have hdiag : (uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)⁻¹ =
          uniformizerDiagonal v ![(0 : ℤ), -1] := by
        apply mul_left_cancel (a := uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)
        rw [mul_inv_cancel, ← uniformizerDiagonal_add]
        have hzero : (jumpCartanWeight (0 : Fin 1)).val + ![(0 : ℤ), -1] =
            (constantCartanWeight 2 0).val := by
          funext i; fin_cases i <;> simp [jumpCartanWeight, constantCartanWeight]
        rw [hzero]
        apply Units.ext
        rw [uniformizerDiagonal_matrix]
        ext i j; by_cases hij : i = j <;> simp [hij, constantCartanWeight]
      have hg : (ux * uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val * wx)⁻¹ =
          wx⁻¹ * (uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)⁻¹ * ux⁻¹ := by
        group
      rw [hg, hdiag]
      rfl
    rw [hinv_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hmid : π • (uniformizerDiagonal v ![(0 : ℤ), -1]).val =
        (uniformizerDiagonal v ![(1 : ℤ), 0]).val := by
      rw [uniformizerDiagonal_matrix, uniformizerDiagonal_matrix]
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · simp [π]
        · simp [π]
      · simp [hij]
    rw [hmid]
    exact ((Place.fin v).subring.matrix (n := Fin 2)).mul_mem
      (((Place.fin v).subring.matrix (n := Fin 2)).mul_mem
        (hasIntegralEntries_of_integralGroup v ⟨wx⁻¹, (Hyperspecial 2 v).inv_mem hwx⟩)
        (uniformizerDiagonal_mem_subring_matrix v ![1, 0] (fun i => by fin_cases i <;> simp)))
      (hasIntegralEntries_of_integralGroup v ⟨ux⁻¹, (Hyperspecial 2 v).inv_mem hux⟩)
  -- `π^(-2) • z.val = diag(π^(nu_0 - 2), π^(nu_1 - 2)) ∈ M_2(O_v)`
  have hz_int : (π ^ (-2 : ℤ)) • (uniformizerDiagonal v nu.val).val ∈
      (Place.fin v).subring.matrix := by
    have heq : (π ^ (-2 : ℤ)) • (uniformizerDiagonal v nu.val).val =
        (uniformizerDiagonal v (fun i => nu.val i - 2)).val := by
      rw [uniformizerDiagonal_matrix, uniformizerDiagonal_matrix]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
        rw [← zpow_add₀ hπ0]
        congr 1; omega
      · simp [hij]
    rw [heq]
    exact uniformizerDiagonal_mem_subring_matrix v _ (fun i => by
      fin_cases i
      · dsimp; omega
      · dsimp; omega)
  -- Hence `π^(-1) • (uy * diag(0, d) * wy).val ∈ M_2(O_v)`
  have hy_eq : uy * uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val * wy =
      (ux * uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val * wx)⁻¹ *
        uniformizerDiagonal v nu.val := by
    rw [← hxy, inv_mul_cancel_left]
  have hy_int : (π ^ (-1 : ℤ)) •
      (uy * uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val * wy).val ∈
      (Place.fin v).subring.matrix := by
    have hprod : (π • ((ux * uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val * wx)⁻¹).val) *
        ((π ^ (-2 : ℤ)) • (uniformizerDiagonal v nu.val).val) =
        (π ^ (-1 : ℤ)) •
          (uy * uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val * wy).val := by
      rw [hy_eq]
      change (π • _) * ((π ^ (-2 : ℤ)) • _) =
        (π ^ (-1 : ℤ)) • (((ux * _ * wx)⁻¹).val * (uniformizerDiagonal v nu.val).val)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      calc
        π * π ^ (-2 : ℤ) = π ^ (1 : ℤ) * π ^ (-2 : ℤ) := by rw [zpow_one]
        _ = π ^ (-1 : ℤ) := by rw [← zpow_add₀ hπ0]; norm_num
    rw [← hprod]
    exact ((Place.fin v).subring.matrix (n := Fin 2)).mul_mem hxinv_int hz_int
  -- Multiply on left by `uy⁻¹` and right by `wy⁻¹` to get `π^(-1) • diag(1, π^d) ∈ M_2(O_v)`
  have hdiag_int : (π ^ (-1 : ℤ)) •
      (uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val).val ∈
      (Place.fin v).subring.matrix := by
    have hcancel : (uy⁻¹).val *
        ((π ^ (-1 : ℤ)) •
          (uy * uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val * wy).val) *
        (wy⁻¹).val =
        (π ^ (-1 : ℤ)) •
          (uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val).val := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      change (uy⁻¹ * (uy * uniformizerDiagonal v _ * wy) * wy⁻¹).val = _
      congr 1
      group
    rw [← hcancel]
    exact ((Place.fin v).subring.matrix (n := Fin 2)).mul_mem
      (((Place.fin v).subring.matrix (n := Fin 2)).mul_mem
        (hasIntegralEntries_of_integralGroup v ⟨uy⁻¹, (Hyperspecial 2 v).inv_mem huy⟩)
        hy_int)
      (hasIntegralEntries_of_integralGroup v ⟨wy⁻¹, (Hyperspecial 2 v).inv_mem hwy⟩)
  -- The `(0, 0)`-entry of `π^(-1) • diag(1, π^d)` is `π^(-1) ∈ O_v`, contradiction!
  have h00 := hdiag_int 0 0
  rw [uniformizerDiagonal_matrix] at h00
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, ascendingCartanPair,
    Matrix.cons_val_zero, Nat.cast_zero, zpow_zero, mul_one] at h00
  exact uniformizer_inv_not_mem_subring v h00

/-- Upper unitriangular element `[[1, x], [0, 1]] ∈ Hyperspecial 2 v` for `x ∈ O_v`. -/
private def upperUnitriangularIntegral (v : FinPlace ℚ)
    (x : Local.integers (Place.fin v).Completion) : Hyperspecial 2 v :=
  finitePlaceIntegralEquiv 2 v
    ⟨Matrix.of ![![1, x], ![0, 1]],
     Matrix.of ![![1, -x], ![0, 1]],
     by
       ext i j
       fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
     by
       ext i j
       fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma upperUnitriangularIntegral_val (v : FinPlace ℚ)
    (x : Local.integers (Place.fin v).Completion) (i j : Fin 2) :
    (upperUnitriangularIntegral v x).val.val i j =
      (((Matrix.of ![![1, x], ![0, 1]] :
        Matrix (Fin 2) (Fin 2) (Local.integers (Place.fin v).Completion)) i j :
          Local.integers (Place.fin v).Completion) : (Place.fin v).Completion) := rfl

private lemma jumpCartanWeight_zero_diagonal (v : FinPlace ℚ) :
    uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val =
      minusculeDiagonal v ({(1 : Fin 2)} : Finset (Fin 2)) := by
  have htail : Finset.univ.filter (fun j : Fin 2 => 2 - 1 ≤ j.val) = ({(1 : Fin 2)} : Finset (Fin 2)) := by
    ext j; fin_cases j <;> simp
  rw [jumpCartanWeight_eq_tail (0 : Fin 1)]
  simpa [htail] using minusculeTail_diagonal (K := ℚ) (n := 2) v 1

private lemma minusculeFreePositions_singleton_one :
    minusculeFreePositions ({(1 : Fin 2)} : Finset (Fin 2)) = ∅ := by
  ext p
  rw [mem_freePositions]
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

private lemma minusculeFreePositions_singleton_zero :
    minusculeFreePositions ({(0 : Fin 2)} : Finset (Fin 2)) = {((0 : Fin 2), (1 : Fin 2))} := by
  ext p
  rw [mem_freePositions]
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

private lemma schubert_singleton_one_val (v : FinPlace ℚ)
    (c : minusculeFreePositions ({(1 : Fin 2)} : Finset (Fin 2)) →
      Local.res (Place.fin v).Completion) :
    (schubertRepresentative v ({(1 : Fin 2)} : Finset (Fin 2)) c).val =
      uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val := by
  rw [schubertRepresentative_val, jumpCartanWeight_zero_diagonal]
  have hu : (liftedUnipotent v ({(1 : Fin 2)} : Finset (Fin 2)) c).val = 1 := by
    apply Units.ext
    ext i j
    rw [liftedUnipotent_apply]
    have hnot : (i, j) ∉ minusculeFreePositions ({(1 : Fin 2)} : Finset (Fin 2)) := by
      rw [minusculeFreePositions_singleton_one]; simp
    have hfe : freeEntryMatrix ({(1 : Fin 2)} : Finset (Fin 2))
        (liftFreeEntries v ({(1 : Fin 2)} : Finset (Fin 2)) c) i j = 0 := by
      unfold freeEntryMatrix
      exact dite_eq_right hnot
    simp only [Matrix.add_apply, hfe, add_zero, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hu, one_mul]

private lemma card_schubert_singleton_one (v : FinPlace ℚ)
    [Fintype (Local.res (Place.fin v).Completion)] :
    Fintype.card (minusculeFreePositions ({(1 : Fin 2)} : Finset (Fin 2)) →
      Local.res (Place.fin v).Completion) = 1 := by
  rw [Fintype.card_fun, Fintype.card_coe, minusculeFreePositions_singleton_one]
  simp

private lemma card_schubert_singleton_zero (v : FinPlace ℚ)
    [Fintype (Local.res (Place.fin v).Completion)] :
    Fintype.card (minusculeFreePositions ({(0 : Fin 2)} : Finset (Fin 2)) →
      Local.res (Place.fin v).Completion) = v.asIdeal.absNorm := by
  have hq : Fintype.card (Local.res (Place.fin v).Completion) = v.asIdeal.absNorm :=
    Nat.card_eq_fintype_card.symm.trans v.card_res
  rw [Fintype.card_fun, Fintype.card_coe, minusculeFreePositions_singleton_zero, hq]
  simp

/-- Evaluation of the two non-zero Cartan coefficients of `T_v * 1_{(0, d)}` for `d ≥ 1`. -/
private lemma cartan_T_mul_pair_coeffs (v : FinPlace ℚ) (d : ℕ) (hd : 1 ≤ d) :
    cartanCoefficients v
      (cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
        cartanOperator v (ascendingCartanPair 0 d (Nat.zero_le d)))
      (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)) = 1 ∧
    cartanCoefficients v
      (cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
        cartanOperator v (ascendingCartanPair 0 d (Nat.zero_le d)))
      (ascendingCartanPair 1 d hd) =
        if d = 1 then ((v.asIdeal.absNorm : ℂ) + 1) else (v.asIdeal.absNorm : ℂ) := by
  classical
  let : Fintype (Local.res (Place.fin v).Completion) := Fintype.ofFinite _
  let I₁ : Finset (Fin 2) := {(1 : Fin 2)}
  let I₀ : Finset (Fin 2) := {(0 : Fin 2)}
  let a := minusculeDiagonal v I₁
  let b := uniformizerDiagonal v (ascendingCartanPair 0 d (Nat.zero_le d)).val
  let hA : (doubleCosetSupport (Hyperspecial 2 v) a).Finite := sphericalCosetSupport_finite v a
  let hB : (doubleCosetSupport (Hyperspecial 2 v) b).Finite := sphericalCosetSupport_finite v b
  have ha_eq : uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val = a :=
    jumpCartanWeight_zero_diagonal v
  have hT_eq : cartanOperator v (jumpCartanWeight (0 : Fin 1)) =
      trueDoubleCoset ℂ (Hyperspecial 2 v) a hA := by
    unfold cartanOperator
    congr 1
  -- Helper rewriting any Cartan coefficient of `T_v * 1_{(0, d)}` at `z` as sum over the two cells
  have hcount : ∀ z : FinitePlaceGL 2 v,
      (symbol (Hyperspecial 2 v) (cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
        cartanOperator v (ascendingCartanPair 0 d (Nat.zero_le d)))).val.coeff
        (QuotientGroup.mk z) =
      (∑ c : minusculeFreePositions I₁ → Local.res (Place.fin v).Completion,
        if (QuotientGroup.mk ((schubertRepresentative v I₁ c).val⁻¹ * z) :
          FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈
          doubleCosetSupport (Hyperspecial 2 v) b then (1 : ℂ) else 0) +
      (∑ c : minusculeFreePositions I₀ → Local.res (Place.fin v).Completion,
        if (QuotientGroup.mk ((schubertRepresentative v I₀ c).val⁻¹ * z) :
          FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈
          doubleCosetSupport (Hyperspecial 2 v) b then (1 : ℂ) else 0) := by
    intro z
    have hmul_op : cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
        cartanOperator v (ascendingCartanPair 0 d (Nat.zero_le d)) =
        trueDoubleCoset ℂ (Hyperspecial 2 v) a hA *
          trueDoubleCoset ℂ (Hyperspecial 2 v) b hB := by
      rw [hT_eq]; rfl
    rw [hmul_op, doubleCosetProduct_count]
    unfold doubleCosetProductWitnesses
    let f : FinitePlaceGL 2 v → ℂ := fun x =>
      if (QuotientGroup.mk (x⁻¹ * z) : FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈
        doubleCosetSupport (Hyperspecial 2 v) b
      then 1 else 0
    have hf : ∀ x y : FinitePlaceGL 2 v,
        QuotientGroup.mk (s := Hyperspecial 2 v) x = QuotientGroup.mk y → f x = f y := by
      intro x y hxy
      let u := symbol (Hyperspecial 2 v) (trueDoubleCoset ℂ (Hyperspecial 2 v) b hB)
      have hk : x⁻¹ * y ∈ Hyperspecial 2 v := QuotientGroup.eq.mp hxy
      let k : Hyperspecial 2 v := ⟨x⁻¹ * y, hk⟩
      have hy_eq : y = x * k.val := by change y = x * (x⁻¹ * y); group
      have hc : u.val.coeff (QuotientGroup.mk (y⁻¹ * z)) =
          u.val.coeff (QuotientGroup.mk (x⁻¹ * z)) := by
        rw [hy_eq, _root_.mul_inv_rev, mul_assoc]
        exact invariant_coeff_smul (Hyperspecial 2 v) u k⁻¹ (QuotientGroup.mk (x⁻¹ * z))
      simp only [u, symbol_doubleCoset_coeff] at hc
      exact hc.symm
    calc
      ((hA.toFinset.filter (fun c =>
        (Quotient.out c)⁻¹ • (QuotientGroup.mk z : FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈
          doubleCosetSupport (Hyperspecial 2 v) b)).card : ℂ)
          = ∑ c ∈ hA.toFinset, f (Quotient.out c) := by
            rw [← Finset.sum_filter]
            simp
            rfl
      _ = _ := by
            change ∑ c ∈ (sphericalCosetSupport_finite v (minusculeDiagonal v I₁)).toFinset,
              f (Quotient.out c) = _
            rw [minusculeCosetSum_eq_schubert v I₁ f hf]
            let j₁ : {J : Finset (Fin 2) // J.card = I₁.card} := ⟨I₁, rfl⟩
            let j₀ : {J : Finset (Fin 2) // J.card = I₁.card} := ⟨I₀, rfl⟩
            have hj_ne : j₁ ≠ j₀ := by
              intro h; have hEq : I₁ = I₀ := congrArg Subtype.val h
              have h1 : (1 : Fin 2) ∈ I₁ := by simp [I₁]
              rw [hEq] at h1; simp [I₀] at h1
            have huniv : (Finset.univ : Finset {J : Finset (Fin 2) // J.card = I₁.card}) = {j₁, j₀} := by
              ext J
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp J.property
              fin_cases x
              · right; exact Subtype.ext hx
              · left; exact Subtype.ext hx
            rw [huniv, Finset.sum_pair hj_ne]
  constructor
  · -- First coefficient: `nu = (0, d + 1)`
    rw [cartanCoefficients_apply, hcount]
    -- Cell `I₁`: `(schubertRepresentative v I₁ c).val⁻¹ * diag(0, d + 1) = diag(0, d) = b`
    have hcell1 : ∀ c : minusculeFreePositions I₁ → Local.res (Place.fin v).Completion,
        (QuotientGroup.mk ((schubertRepresentative v I₁ c).val⁻¹ *
          uniformizerDiagonal v (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)).val) :
            FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈ doubleCosetSupport (Hyperspecial 2 v) b := by
      intro c
      rw [schubert_singleton_one_val]
      have hmul : (uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)⁻¹ *
          uniformizerDiagonal v (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)).val = b := by
        apply mul_left_cancel (a := uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)
        rw [mul_inv_cancel_left, ← uniformizerDiagonal_add]
        congr 1
        funext i; fin_cases i <;> simp [jumpCartanWeight, ascendingCartanPair, add_comm]
      rw [hmul]
      exact ⟨b, DoubleCoset.mem_doubleCoset_self (Hyperspecial 2 v) (Hyperspecial 2 v) b, rfl⟩
    -- Cell `I₀`: `(0, 0)`-entry of `g⁻¹ * diag(0, d + 1)` is `π⁻¹ ∉ O_v`
    have hcell0 : ∀ c : minusculeFreePositions I₀ → Local.res (Place.fin v).Completion,
        (QuotientGroup.mk ((schubertRepresentative v I₀ c).val⁻¹ *
          uniformizerDiagonal v (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)).val) :
            FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∉ doubleCosetSupport (Hyperspecial 2 v) b := by
      intro c hmem
      have hint := doubleCoset_pair_zero_entries_integral v d hmem 0 0
      let u := liftedUnipotent v I₀ c
      let U : Matrix (Fin 2) (Fin 2) (Place.fin v).Completion := u.val.val
      let Uinv : Matrix (Fin 2) (Fin 2) (Place.fin v).Completion := ((u⁻¹).val).val
      have hval : (((schubertRepresentative v I₀ c).val⁻¹ *
          uniformizerDiagonal v (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)).val).val) 0 0 =
          (v.uniformizer : (Place.fin v).Completion) ^ (-1 : ℤ) := by
        have hinv : (schubertRepresentative v I₀ c).val⁻¹ =
            (minusculeDiagonal v I₀)⁻¹ * (u⁻¹).val := by
          change (u.val * minusculeDiagonal v I₀)⁻¹ = (minusculeDiagonal v I₀)⁻¹ * u.val⁻¹
          group
        have hU00 : U 0 0 = 1 := by
          dsimp [U, u]; rw [liftedUnipotent_apply]
          have hnot : ((0 : Fin 2), (0 : Fin 2)) ∉ minusculeFreePositions I₀ := by
            rw [minusculeFreePositions_singleton_zero]; simp
          have hfe : freeEntryMatrix I₀ (liftFreeEntries v I₀ c) 0 0 = 0 := dite_eq_right hnot
          simp [hfe]
        have hU10 : U 1 0 = 0 := by
          dsimp [U, u]; rw [liftedUnipotent_apply]
          have hnot : ((1 : Fin 2), (0 : Fin 2)) ∉ minusculeFreePositions I₀ := by
            rw [minusculeFreePositions_singleton_zero]; simp
          have hfe : freeEntryMatrix I₀ (liftFreeEntries v I₀ c) 1 0 = 0 := dite_eq_right hnot
          simp [hfe]
        have hmul1 : Uinv * U = 1 := congrArg Units.val (inv_mul_cancel u.val)
        have h00 := congrFun (congrFun hmul1 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, hU00, hU10, Matrix.one_apply_eq] at h00
        have hi00 : Uinv 0 0 = 1 := by simpa using h00
        have hmd_inv : (minusculeDiagonal v I₀)⁻¹ = uniformizerDiagonal v ![(-1 : ℤ), 0] := by
          apply mul_left_cancel (a := minusculeDiagonal v I₀)
          rw [mul_inv_cancel]
          apply Units.ext
          change (1 : Matrix (Fin 2) (Fin 2) _) =
            (minusculeDiagonal v I₀).val * (uniformizerDiagonal v ![(-1 : ℤ), 0]).val
          rw [minusculeDiagonal_matrix, uniformizerDiagonal_matrix, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            fin_cases i
            · simp [I₀]
            · simp [I₀]
          · simp [hij]
        change ((schubertRepresentative v I₀ c).val⁻¹.val *
          (uniformizerDiagonal v (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)).val).val) 0 0 = _
        rw [hinv]
        change ((((minusculeDiagonal v I₀)⁻¹).val * Uinv *
          (uniformizerDiagonal v (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)).val).val) :
            Matrix (Fin 2) (Fin 2) _) 0 0 = _
        rw [hmd_inv, uniformizerDiagonal_matrix, uniformizerDiagonal_matrix]
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hi00, ascendingCartanPair]
      rw [hval] at hint
      exact uniformizer_inv_not_mem_subring v hint
    simp only [hcell1, hcell0, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      smul_zero, add_zero]
    rw [card_schubert_singleton_one]
    simp
  · -- Second coefficient: `nu = (1, d)`
    rw [cartanCoefficients_apply, hcount]
    -- Cell `I₀`: ALWAYS matches `b` for every `c` and every `d ≥ 1`!
    have hcell0 : ∀ c : minusculeFreePositions I₀ → Local.res (Place.fin v).Completion,
        (QuotientGroup.mk ((schubertRepresentative v I₀ c).val⁻¹ *
          uniformizerDiagonal v (ascendingCartanPair 1 d hd).val) :
            FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈ doubleCosetSupport (Hyperspecial 2 v) b := by
      intro c
      let pos₀₁ : minusculeFreePositions I₀ :=
        ⟨(0, 1), by rw [minusculeFreePositions_singleton_zero]; simp⟩
      let c_tilde : Local.integers (Place.fin v).Completion := liftFreeEntries v I₀ c pos₀₁
      let π_int : Local.integers (Place.fin v).Completion := integerUniformizer v
      have hπ_int_val : (π_int : (Place.fin v).Completion) = v.uniformizer := rfl
      let x : Local.integers (Place.fin v).Completion := -(c_tilde * π_int ^ (d - 1))
      let U_c : Hyperspecial 2 v := upperUnitriangularIntegral v x
      let L : Matrix (Fin 2) (Fin 2) (Place.fin v).Completion := (liftedUnipotent v I₀ c).val.val
      let R : Matrix (Fin 2) (Fin 2) (Place.fin v).Completion := U_c.val.val
      have hL00 : L 0 0 = 1 := by
        dsimp [L]; rw [liftedUnipotent_apply]
        have hnot : ((0 : Fin 2), (0 : Fin 2)) ∉ minusculeFreePositions I₀ := by
          rw [minusculeFreePositions_singleton_zero]; simp
        have hfe : freeEntryMatrix I₀ (liftFreeEntries v I₀ c) 0 0 = 0 := dite_eq_right hnot
        simp [hfe]
      have hL01 : L 0 1 = (c_tilde : (Place.fin v).Completion) := by
        dsimp [L]; rw [liftedUnipotent_apply]
        have hmem01 : ((0 : Fin 2), (1 : Fin 2)) ∈ minusculeFreePositions I₀ := pos₀₁.property
        have hfe : freeEntryMatrix I₀ (liftFreeEntries v I₀ c) 0 1 = c_tilde :=
          dite_eq_left hmem01
        simp [hfe]
      have hL10 : L 1 0 = 0 := by
        dsimp [L]; rw [liftedUnipotent_apply]
        have hnot : ((1 : Fin 2), (0 : Fin 2)) ∉ minusculeFreePositions I₀ := by
          rw [minusculeFreePositions_singleton_zero]; simp
        have hfe : freeEntryMatrix I₀ (liftFreeEntries v I₀ c) 1 0 = 0 := dite_eq_right hnot
        simp [hfe]
      have hL11 : L 1 1 = 1 := by
        dsimp [L]; rw [liftedUnipotent_apply]
        have hnot : ((1 : Fin 2), (1 : Fin 2)) ∉ minusculeFreePositions I₀ := by
          rw [minusculeFreePositions_singleton_zero]; simp
        have hfe : freeEntryMatrix I₀ (liftFreeEntries v I₀ c) 1 1 = 0 := dite_eq_right hnot
        simp [hfe]
      have hR00 : R 0 0 = 1 := by dsimp [R, U_c]; rw [upperUnitriangularIntegral_val]; simp
      have hR01 : R 0 1 = (x : (Place.fin v).Completion) := by
        dsimp [R, U_c]; rw [upperUnitriangularIntegral_val]; simp
      have hR10 : R 1 0 = 0 := by dsimp [R, U_c]; rw [upperUnitriangularIntegral_val]; simp
      have hR11 : R 1 1 = 1 := by dsimp [R, U_c]; rw [upperUnitriangularIntegral_val]; simp
      have hprod : (schubertRepresentative v I₀ c).val * (b * U_c.val) =
          uniformizerDiagonal v (ascendingCartanPair 1 d hd).val := by
        apply Units.ext
        change (L * (minusculeDiagonal v I₀).val) * (b.val * R) =
          (uniformizerDiagonal v (ascendingCartanPair 1 d hd).val).val
        rw [minusculeDiagonal_matrix, uniformizerDiagonal_matrix, uniformizerDiagonal_matrix]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
        fin_cases i <;> fin_cases j
        · simp [hL00, hL01, hR00, hR10, I₀, ascendingCartanPair]
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
            Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
            hL00, hL01, hR01, hR11, I₀, Finset.mem_singleton, ↓reduceIte,
            ascendingCartanPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Nat.cast_zero, zpow_zero, zpow_natCast]
          push_cast [x, hπ_int_val]
          have hd_pow : (v.uniformizer : (Place.fin v).Completion) *
              (v.uniformizer : (Place.fin v).Completion) ^ (d - 1) =
              (v.uniformizer : (Place.fin v).Completion) ^ d := by
            rw [← pow_succ']; congr 1; omega
          linear_combination -(c_tilde : (Place.fin v).Completion) * hd_pow
        · simp [hL10, hL11, hR00, hR10, I₀, ascendingCartanPair]
        · simp [hL10, hL11, hR01, hR11, I₀, ascendingCartanPair, zpow_natCast]
      have hM_eq : (schubertRepresentative v I₀ c).val⁻¹ *
          uniformizerDiagonal v (ascendingCartanPair 1 d hd).val = b * U_c.val := by
        rw [← hprod, inv_mul_cancel_left]
      rw [hM_eq]
      exact ⟨b * U_c.val, DoubleCoset.mem_doubleCoset.mpr
        ⟨1, (Hyperspecial 2 v).one_mem, U_c.val, U_c.property, by simp⟩, rfl⟩
    -- Cell `I₁`: `(schubertRepresentative v I₁ c).val⁻¹ * diag(1, d) = diag(1, d - 1)`
    by_cases hd1 : d = 1
    · subst hd1
      have hcell1 : ∀ c : minusculeFreePositions I₁ → Local.res (Place.fin v).Completion,
          (QuotientGroup.mk ((schubertRepresentative v I₁ c).val⁻¹ *
            uniformizerDiagonal v (ascendingCartanPair 1 1 le_rfl).val) :
              FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∈ doubleCosetSupport (Hyperspecial 2 v) b := by
        intro c
        rw [schubert_singleton_one_val]
        have hmul : (uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)⁻¹ *
            uniformizerDiagonal v (ascendingCartanPair 1 1 le_rfl).val =
            minusculeDiagonal v I₀ := by
          apply mul_left_cancel (a := uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)
          rw [mul_inv_cancel_left]
          apply Units.ext
          change (uniformizerDiagonal v (ascendingCartanPair 1 1 le_rfl).val).val =
            (uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val).val *
              (minusculeDiagonal v I₀).val
          rw [uniformizerDiagonal_matrix, uniformizerDiagonal_matrix, minusculeDiagonal_matrix,
            Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; fin_cases i <;> simp [ascendingCartanPair, jumpCartanWeight, I₀]
          · simp [hij]
        have hb_eq : b = minusculeDiagonal v I₁ := by
          dsimp [b]; rw [← jumpCartanWeight_zero_diagonal]
          congr 1; funext i; fin_cases i <;> simp [ascendingCartanPair, jumpCartanWeight]
        rw [hmul, hb_eq]
        have hdc := minusculeDoubleCoset_eq_of_card_eq v I₀ I₁ rfl
        have hmem0 : minusculeDiagonal v I₀ ∈
            DoubleCoset.doubleCoset (minusculeDiagonal v I₁) (Hyperspecial 2 v) (Hyperspecial 2 v) := by
          rw [← hdc]
          exact DoubleCoset.mem_doubleCoset_self (Hyperspecial 2 v) (Hyperspecial 2 v) _
        exact ⟨minusculeDiagonal v I₀, hmem0, rfl⟩
      simp only [hcell1, hcell0, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      rw [card_schubert_singleton_one, card_schubert_singleton_zero]
      push_cast
      ring
    · have hd2 : 2 ≤ d := by omega
      have hcell1 : ∀ c : minusculeFreePositions I₁ → Local.res (Place.fin v).Completion,
          (QuotientGroup.mk ((schubertRepresentative v I₁ c).val⁻¹ *
            uniformizerDiagonal v (ascendingCartanPair 1 d hd).val) :
              FinitePlaceGL 2 v ⧸ Hyperspecial 2 v) ∉ doubleCosetSupport (Hyperspecial 2 v) b := by
        intro c hmem
        rw [schubert_singleton_one_val] at hmem
        let eta : AscendingWeight 2 := ascendingCartanPair 1 (d - 1) (by omega)
        have hmul : (uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)⁻¹ *
            uniformizerDiagonal v (ascendingCartanPair 1 d hd).val =
            uniformizerDiagonal v eta.val := by
          apply mul_left_cancel (a := uniformizerDiagonal v (jumpCartanWeight (0 : Fin 1)).val)
          rw [mul_inv_cancel_left, ← uniformizerDiagonal_add]
          congr 1
          funext i
          fin_cases i
          · simp [jumpCartanWeight, ascendingCartanPair, eta]
          · simp [jumpCartanWeight, ascendingCartanPair, eta]; omega
        rw [hmul, ← doubleOfCoset_eq_iff, doubleOfCoset_mk] at hmem
        have hinj := cartanDoubleCoset_injective v hmem
        have h0 := congrFun (congrArg Subtype.val hinj) 0
        simp [eta, ascendingCartanPair] at h0
      simp only [hd1, hcell1, hcell0, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        smul_zero, zero_add, nsmul_eq_mul, mul_one]
      rw [card_schubert_singleton_zero]

/-- Exact Hecke double-coset product `T_v * 1_{(0, 1)} = 1_{(0, 2)} + (q_v + 1) Z_v`. -/
lemma cartanOperator_T_mul_one (v : FinPlace ℚ) :
    cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
      cartanOperator v (ascendingCartanPair 0 1 (by decide)) =
    cartanOperator v (ascendingCartanPair 0 2 (by decide)) +
      ((v.asIdeal.absNorm : ℂ) + 1) • cartanOperator v (constantCartanWeight 2 1) := by
  have h11 : constantCartanWeight 2 1 = ascendingCartanPair 1 1 le_rfl :=
    ascendingWeight2_ext rfl rfl
  rw [h11]
  apply (cartanCoefficients v).injective
  rw [map_add, map_smul, cartanCoefficients_operator, cartanCoefficients_operator]
  apply Finsupp.ext
  intro nu
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨hc0, hc1⟩ := cartan_T_mul_pair_coeffs v 1 le_rfl
  simp only [↓reduceIte] at hc1
  by_cases hnu0 : nu = ascendingCartanPair 0 2 (by decide)
  · subst hnu0
    have hne : ascendingCartanPair 1 1 le_rfl ≠ ascendingCartanPair 0 2 (by decide) := by
      intro h; have := congrFun (congrArg Subtype.val h) 0; simp [ascendingCartanPair] at this
    rw [hc0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)]
    ring
  · by_cases hnu1 : nu = ascendingCartanPair 1 1 le_rfl
    · subst hnu1
      have hne : ascendingCartanPair 0 2 (by decide) ≠ ascendingCartanPair 1 1 le_rfl := by
        intro h; have := congrFun (congrArg Subtype.val h) 0; simp [ascendingCartanPair] at this
      rw [hc1, Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same]
      ring
    · have hzero : cartanCoefficients v
          (cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
            cartanOperator v (ascendingCartanPair 0 1 (by decide))) nu = 0 := by
        by_contra hne0
        obtain ⟨hdeg, hpref⟩ := cartanCoefficients_product_bound v
          (jumpCartanWeight (0 : Fin 1)) (ascendingCartanPair 0 1 (by decide)) nu hne0
        have hle1 := cartan_T_mul_pair_zero_le_one v 1 nu hne0
        have hge0 : 0 ≤ nu.val 0 := by
          have hp := hpref (1 : Fin 3)
          simp [cartanPrefix2_one, jumpCartanWeight, ascendingCartanPair] at hp
          exact hp
        rw [weightDegree2_eq, weightDegree2_eq, weightDegree2_eq] at hdeg
        simp [jumpCartanWeight, ascendingCartanPair] at hdeg
        have hcases : nu.val 0 = 0 ∨ nu.val 0 = 1 := by omega
        rcases hcases with h0 | h1
        · apply hnu0
          apply ascendingWeight2_ext h0
          change nu.val 1 = (2 : ℤ)
          omega
        · apply hnu1
          apply ascendingWeight2_ext h1
          change nu.val 1 = (1 : ℤ)
          omega
      rw [hzero, Finsupp.single_eq_of_ne hnu0, Finsupp.single_eq_of_ne hnu1]
      ring

/-- Exact Hecke double-coset product `T_v * 1_{(0, d)} = 1_{(0, d + 1)} + q_v Z_v 1_{(0, d - 1)}`
for every `d ≥ 2`. -/
lemma cartanOperator_T_mul_ge_two (v : FinPlace ℚ) (d : ℕ) (hd : 2 ≤ d) :
    cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
      cartanOperator v (ascendingCartanPair 0 d (Nat.zero_le d)) =
    cartanOperator v (ascendingCartanPair 0 (d + 1) (Nat.zero_le _)) +
      (v.asIdeal.absNorm : ℂ) •
        (cartanOperator v (constantCartanWeight 2 1) *
          cartanOperator v (ascendingCartanPair 0 (d - 1) (Nat.zero_le _))) := by
  rw [cartanOperator_central_mul]
  have hshift : addWeight (constantCartanWeight 2 1)
      (ascendingCartanPair 0 (d - 1) (Nat.zero_le _)) =
      ascendingCartanPair 1 d (by omega) := by
    apply ascendingWeight2_ext
    · simp [addWeight, constantCartanWeight, ascendingCartanPair]
    · change 1 + ((d - 1 : ℕ) : ℤ) = (d : ℤ)
      omega
  rw [hshift]
  apply (cartanCoefficients v).injective
  rw [map_add, map_smul, cartanCoefficients_operator, cartanCoefficients_operator]
  apply Finsupp.ext
  intro nu
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨hc0, hc1⟩ := cartan_T_mul_pair_coeffs v d (by omega)
  have hd_ne : d ≠ 1 := by omega
  simp only [hd_ne, ↓reduceIte] at hc1
  by_cases hnu0 : nu = ascendingCartanPair 0 (d + 1) (Nat.zero_le _)
  · subst hnu0
    have hne : ascendingCartanPair 1 d (by omega) ≠
        ascendingCartanPair 0 (d + 1) (Nat.zero_le _) := by
      intro h; have := congrFun (congrArg Subtype.val h) 0; simp [ascendingCartanPair] at this
    rw [hc0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)]
    ring
  · by_cases hnu1 : nu = ascendingCartanPair 1 d (by omega)
    · subst hnu1
      have hne : ascendingCartanPair 0 (d + 1) (Nat.zero_le _) ≠
          ascendingCartanPair 1 d (by omega) := by
        intro h; have := congrFun (congrArg Subtype.val h) 0; simp [ascendingCartanPair] at this
      rw [hc1, Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same]
      ring
    · have hzero : cartanCoefficients v
          (cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
            cartanOperator v (ascendingCartanPair 0 d (Nat.zero_le d))) nu = 0 := by
        by_contra hne0
        obtain ⟨hdeg, hpref⟩ := cartanCoefficients_product_bound v
          (jumpCartanWeight (0 : Fin 1)) (ascendingCartanPair 0 d (Nat.zero_le d)) nu hne0
        have hle1 := cartan_T_mul_pair_zero_le_one v d nu hne0
        have hge0 : 0 ≤ nu.val 0 := by
          have hp := hpref (1 : Fin 3)
          simp [cartanPrefix2_one, jumpCartanWeight, ascendingCartanPair] at hp
          exact hp
        rw [weightDegree2_eq, weightDegree2_eq, weightDegree2_eq] at hdeg
        simp [jumpCartanWeight, ascendingCartanPair] at hdeg
        have hcases : nu.val 0 = 0 ∨ nu.val 0 = 1 := by omega
        rcases hcases with h0 | h1
        · apply hnu0
          apply ascendingWeight2_ext h0
          change nu.val 1 = ((d + 1 : ℕ) : ℤ)
          omega
        · apply hnu1
          apply ascendingWeight2_ext h1
          change nu.val 1 = (d : ℤ)
          omega
      rw [hzero, Finsupp.single_eq_of_ne hnu0, Finsupp.single_eq_of_ne hnu1]
      ring

/-- The determinant-shell Hecke operator $\sum_{i = a}^{\lfloor (a + b) / 2 \rfloor}
\mathbf{1}_{K \mathrm{diag}(\varpi_v^i, \varpi_v^{a + b - i}) K}$ for $a \le b$. -/
def shellHeckeOperator (v : FinPlace ℚ) (a b : ℕ) : LocalHecke 2 v :=
  ∑ i ∈ Finset.Icc a ((a + b) / 2),
    if h : 2 * i ≤ a + b then
      cartanOperator v (ascendingCartanPair i (a + b - i) (by omega))
    else 0

lemma shellHeckeOperator_central_shift (v : FinPlace ℚ) (a d : ℕ) :
    cartanOperator v (constantCartanWeight 2 (a : ℤ)) * shellHeckeOperator v 0 d =
      shellHeckeOperator v a (a + d) := by
  unfold shellHeckeOperator
  rw [Finset.mul_sum]
  simp only [zero_add]
  refine Finset.sum_bij (fun i _ => a + i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ _ i₂ _ hEq; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - a, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have h2i : 2 * i ≤ d := by omega
    have h2ai : 2 * (a + i) ≤ a + (a + d) := by omega
    rw [dite_eq_left h2i, dite_eq_left h2ai, cartanOperator_central_mul]
    congr 1
    apply ascendingWeight2_ext
    · simp [addWeight, constantCartanWeight, ascendingCartanPair]
    · change (a : ℤ) + ((d - i : ℕ) : ℤ) = ((a + (a + d) - (a + i) : ℕ) : ℤ)
      omega

private lemma shellHeckeOperator_zero_rec (v : FinPlace ℚ) (d : ℕ) (hd : 1 ≤ d) :
    cartanOperator v (jumpCartanWeight (0 : Fin 1)) * shellHeckeOperator v 0 d =
      shellHeckeOperator v 0 (d + 1) +
        (v.asIdeal.absNorm : ℂ) •
          (cartanOperator v (constantCartanWeight 2 1) * shellHeckeOperator v 0 (d - 1)) := by
  -- Express `shellHeckeOperator v 0 m = ∑ i ∈ range (m / 2 + 1), Z^i * 1_{(0, m - 2i)}`
  have hexpr : ∀ m : ℕ, shellHeckeOperator v 0 m =
      ∑ i ∈ Finset.range (m / 2 + 1),
        cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (m - 2 * i) (Nat.zero_le _)) := by
    intro m
    unfold shellHeckeOperator
    simp only [zero_add]
    have hIcc : Finset.Icc 0 (m / 2) = Finset.range (m / 2 + 1) := by
      ext i; simp [Finset.mem_Icc, Finset.mem_range]
    rw [hIcc]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have h2i : 2 * i ≤ m := by omega
    rw [dite_eq_left h2i, cartanOperator_central_mul]
    congr 1
    apply ascendingWeight2_ext
    · simp [addWeight, constantCartanWeight, ascendingCartanPair]
    · change ((m - i : ℕ) : ℤ) = (i : ℤ) + ((m - 2 * i : ℕ) : ℤ)
      omega
  rw [hexpr d, hexpr (d + 1), hexpr (d - 1), Finset.mul_sum, Finset.mul_sum]
  -- Move `T_v` past `Z^i` using commutativity of `cartanOperator v (constantCartanWeight 2 i)`
  have hcomm_Z : ∀ (m : ℤ) (t : LocalHecke 2 v),
      t * cartanOperator v (constantCartanWeight 2 m) =
        cartanOperator v (constantCartanWeight 2 m) * t :=
    fun m t => localHecke_mul_comm v t _
  have hZ_step : ∀ i : ℕ,
      cartanOperator v (constantCartanWeight 2 1) *
        (cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (d - 1 - 2 * i) (Nat.zero_le _))) =
      cartanOperator v (constantCartanWeight 2 ((i + 1 : ℕ) : ℤ)) *
        cartanOperator v (ascendingCartanPair 0 (d - 1 - 2 * i) (Nat.zero_le _)) := by
    intro i
    rw [← mul_assoc, cartanOperator_constant_add]
    have hc : (1 : ℤ) + (i : ℤ) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hc]
  simp_rw [hZ_step]
  -- Split by parity of `d` (`d = 2 * h` or `d = 2 * h + 1`)
  rcases Nat.even_or_odd' d with ⟨h, rfl | rfl⟩
  · -- Even `d = 2 * h` (`h ≥ 1` since `1 ≤ d`)
    have hh : 1 ≤ h := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
    have hd_div : (2 * (m + 1)) / 2 = m + 1 := by omega
    have hd1_div : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
    have hdm1_div : (2 * (m + 1) - 1) / 2 = m := by omega
    rw [hd_div, hd1_div, hdm1_div]
    rw [Finset.sum_range_succ (n := m + 1) (f := fun i =>
      cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
        (cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (2 * (m + 1) - 2 * i) (Nat.zero_le _))))]
    rw [Finset.sum_range_succ (n := m + 1) (f := fun i =>
      cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
        cartanOperator v (ascendingCartanPair 0 (2 * (m + 1) + 1 - 2 * i) (Nat.zero_le _)))]
    have hlast :
        cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
          (cartanOperator v (constantCartanWeight 2 ((m + 1 : ℕ) : ℤ)) *
            cartanOperator v (ascendingCartanPair 0 (2 * (m + 1) - 2 * (m + 1)) (Nat.zero_le _))) =
        cartanOperator v (constantCartanWeight 2 ((m + 1 : ℕ) : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (2 * (m + 1) + 1 - 2 * (m + 1)) (Nat.zero_le _)) := by
      have h00 : ascendingCartanPair 0 (2 * (m + 1) - 2 * (m + 1)) (Nat.zero_le _) =
          constantCartanWeight 2 0 :=
        ascendingWeight2_ext rfl (by simp [ascendingCartanPair, constantCartanWeight])
      have h01 : ascendingCartanPair 0 (2 * (m + 1) + 1 - 2 * (m + 1)) (Nat.zero_le _) =
          jumpCartanWeight (0 : Fin 1) := by
        apply ascendingWeight2_ext <;> simp [ascendingCartanPair, jumpCartanWeight]
      rw [h00, h01, cartanOperator_constant_zero, mul_one, hcomm_Z]
    rw [hlast]
    have hmain : ∀ i ∈ Finset.range (m + 1),
        cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
          (cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
            cartanOperator v (ascendingCartanPair 0 (2 * (m + 1) - 2 * i) (Nat.zero_le _))) =
        cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (2 * (m + 1) + 1 - 2 * i) (Nat.zero_le _)) +
        (v.asIdeal.absNorm : ℂ) •
          (cartanOperator v (constantCartanWeight 2 ((i + 1 : ℕ) : ℤ)) *
            cartanOperator v (ascendingCartanPair 0 (2 * (m + 1) - 1 - 2 * i) (Nat.zero_le _))) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hge2 : 2 ≤ 2 * (m + 1) - 2 * i := by omega
      rw [← mul_assoc, hcomm_Z ((i : ℤ)), mul_assoc, cartanOperator_T_mul_ge_two v _ hge2,
        mul_add, mul_smul_comm, ← mul_assoc, cartanOperator_constant_add]
      have hsub1 : 2 * (m + 1) - 2 * i + 1 = 2 * (m + 1) + 1 - 2 * i := by omega
      have hsub2 : 2 * (m + 1) - 2 * i - 1 = 2 * (m + 1) - 1 - 2 * i := by omega
      have hcast : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      simp_rw [hsub1, hsub2, hcast]
    rw [Finset.sum_congr rfl hmain, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel
  · -- Odd `d = 2 * h + 1`
    have hd_div : (2 * h + 1) / 2 = h := by omega
    have hd1_div : (2 * h + 1 + 1) / 2 = h + 1 := by omega
    have hdm1_div : (2 * h + 1 - 1) / 2 = h := by omega
    rw [hd_div, hd1_div, hdm1_div]
    rw [Finset.sum_range_succ (n := h) (f := fun i =>
      cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
        (cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (2 * h + 1 - 2 * i) (Nat.zero_le _))))]
    rw [Finset.sum_range_succ (n := h + 1), Finset.sum_range_succ (n := h)]
    rw [Finset.sum_range_succ (n := h) (f := fun i =>
      cartanOperator v (constantCartanWeight 2 ((i + 1 : ℕ) : ℤ)) *
        cartanOperator v (ascendingCartanPair 0 (2 * h + 1 - 1 - 2 * i) (Nat.zero_le _)))]
    have hlast :
        cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
          (cartanOperator v (constantCartanWeight 2 (h : ℤ)) *
            cartanOperator v (ascendingCartanPair 0 (2 * h + 1 - 2 * h) (Nat.zero_le _))) =
        cartanOperator v (constantCartanWeight 2 (h : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (2 * h + 1 + 1 - 2 * h) (Nat.zero_le _)) +
        cartanOperator v (constantCartanWeight 2 ((h + 1 : ℕ) : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (2 * h + 1 + 1 - 2 * (h + 1)) (Nat.zero_le _)) +
        (v.asIdeal.absNorm : ℂ) •
          (cartanOperator v (constantCartanWeight 2 ((h + 1 : ℕ) : ℤ)) *
            cartanOperator v (ascendingCartanPair 0 (2 * h + 1 - 1 - 2 * h) (Nat.zero_le _))) := by
      have h1 : 2 * h + 1 - 2 * h = 1 := by omega
      have h2 : 2 * h + 1 + 1 - 2 * h = 2 := by omega
      have h0a : 2 * h + 1 + 1 - 2 * (h + 1) = 0 := by omega
      have h0b : 2 * h + 1 - 1 - 2 * h = 0 := by omega
      simp_rw [h1, h2, h0a, h0b]
      have hp00 : ascendingCartanPair 0 0 (Nat.zero_le _) = constantCartanWeight 2 0 :=
        ascendingWeight2_ext rfl rfl
      rw [hp00, cartanOperator_constant_zero, mul_one]
      rw [← mul_assoc, hcomm_Z (h : ℤ), mul_assoc, cartanOperator_T_mul_one,
        mul_add, mul_smul_comm, cartanOperator_constant_add]
      have hcast : (h : ℤ) + 1 = ((h + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, add_smul, one_smul]
      abel
    rw [hlast]
    have hmain : ∀ i ∈ Finset.range h,
        cartanOperator v (jumpCartanWeight (0 : Fin 1)) *
          (cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
            cartanOperator v (ascendingCartanPair 0 (2 * h + 1 - 2 * i) (Nat.zero_le _))) =
        cartanOperator v (constantCartanWeight 2 (i : ℤ)) *
          cartanOperator v (ascendingCartanPair 0 (2 * h + 1 + 1 - 2 * i) (Nat.zero_le _)) +
        (v.asIdeal.absNorm : ℂ) •
          (cartanOperator v (constantCartanWeight 2 ((i + 1 : ℕ) : ℤ)) *
            cartanOperator v (ascendingCartanPair 0 (2 * h + 1 - 1 - 2 * i) (Nat.zero_le _))) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hge2 : 2 ≤ 2 * h + 1 - 2 * i := by omega
      rw [← mul_assoc, hcomm_Z ((i : ℤ)), mul_assoc, cartanOperator_T_mul_ge_two v _ hge2,
        mul_add, mul_smul_comm, ← mul_assoc, cartanOperator_constant_add]
      have hsub1 : 2 * h + 1 - 2 * i + 1 = 2 * h + 1 + 1 - 2 * i := by omega
      have hsub2 : 2 * h + 1 - 2 * i - 1 = 2 * h + 1 - 1 - 2 * i := by omega
      have hcast : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      simp_rw [hsub1, hsub2, hcast]
    rw [Finset.sum_congr rfl hmain, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum]
    abel

/-- Polynomial identity $(X_0 + X_1) \chi_{0, d} = \chi_{0, d + 1} + X_0 X_1 \chi_{0, d - 1}$ for $d \ge 1$. -/
private lemma shellCharMvPoly_zero_rec (d : ℕ) (hd : 1 ≤ d) :
    (MvPolynomial.esymm (Fin 2) ℂ 1) * shellCharMvPoly 0 d =
      shellCharMvPoly 0 (d + 1) +
        (MvPolynomial.esymm (Fin 2) ℂ 2) * shellCharMvPoly 0 (d - 1) := by
  have he1 : MvPolynomial.esymm (Fin 2) ℂ 1 =
      MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) := by
    rw [MvPolynomial.esymm]
    have hp : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hp, Finset.sum_pair (by decide)]
    simp
  have he2 : MvPolynomial.esymm (Fin 2) ℂ 2 =
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by
    rw [MvPolynomial.esymm]
    have hp : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
    rw [hp, Finset.sum_singleton, Finset.prod_pair (by decide)]
  rw [he1, he2]
  unfold shellCharMvPoly
  simp only [zero_add]
  have hIcc : ∀ m : ℕ, Finset.Icc 0 m = Finset.range (m + 1) := by
    intro m; ext i; simp [Finset.mem_Icc, Finset.mem_range]
  rw [hIcc d, hIcc (d + 1), hIcc (d - 1), add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  -- Split `X_0 * ∑_{i=0}^d X_0^{d-i} X_1^i` at `i = 0` and `X_1 * ∑_{i=0}^d X_0^{d-i} X_1^i` at `i = d`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (n := m + 1), Finset.sum_range_succ (n := m + 1)]
  rw [Finset.sum_range_succ (n := m + 2), Finset.sum_range_succ' (n := m + 1)]
  let X0 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X (0 : Fin 2)
  let X1 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X (1 : Fin 2)
  have hs1 : ∑ k ∈ Finset.range (m + 1),
      X0 * (X0 ^ (m + 1 - (k + 1)) * X1 ^ (k + 1)) =
      ∑ k ∈ Finset.range (m + 1),
        (X0 ^ (m + 1 + 1 - (k + 1)) * X1 ^ (k + 1)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    have he : m + 1 + 1 - (k + 1) = (m + 1 - (k + 1)) + 1 := by omega
    rw [he, pow_succ]; ring
  have hs2 : ∑ x ∈ Finset.range (m + 1),
      X1 * (X0 ^ (m + 1 - x) * X1 ^ x) =
      ∑ x ∈ Finset.range (m + 1),
        (X0 * X1) * (X0 ^ (m - x) * X1 ^ x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_range] at hx
    have he : m + 1 - x = (m - x) + 1 := by omega
    rw [he, pow_succ]; ring
  change (∑ k ∈ Finset.range (m + 1), X0 * (X0 ^ (m + 1 - (k + 1)) * X1 ^ (k + 1)) +
      X0 * (X0 ^ (m + 1 - 0) * X1 ^ 0)) +
    (∑ x ∈ Finset.range (m + 1), X1 * (X0 ^ (m + 1 - x) * X1 ^ x) +
      X1 * (X0 ^ (m + 1 - (m + 1)) * X1 ^ (m + 1))) =
    ((∑ k ∈ Finset.range (m + 1), X0 ^ (m + 1 + 1 - (k + 1)) * X1 ^ (k + 1) +
      X0 ^ (m + 1 + 1 - 0) * X1 ^ 0) +
      X0 ^ (m + 1 + 1 - (m + 2)) * X1 ^ (m + 2)) +
    ∑ x ∈ Finset.range (m + 1), (X0 * X1) * (X0 ^ (m - x) * X1 ^ x)
  rw [hs1, hs2]
  have hm2 : m + 1 + 1 - (m + 2) = 0 := by omega
  rw [hm2]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul, pow_succ']
  ring

private lemma shellCharLaurent_zero_rec (d : ℕ) (hd : 1 ≤ d) :
    elementaryLaurent 2 1 * shellCharLaurent 0 d (Nat.zero_le _) =
      shellCharLaurent 0 (d + 1) (Nat.zero_le _) +
        uniformLaurent 2 1 * shellCharLaurent 0 (d - 1) (Nat.zero_le _) := by
  rw [← elementaryLaurent_top 2]
  unfold elementaryLaurent shellCharLaurent
  rw [← map_mul, ← map_mul, ← map_add]
  congr 1
  apply Subtype.ext
  exact shellCharMvPoly_zero_rec d hd

private lemma shellCharLaurent_central_shift (a d : ℕ) :
    uniformLaurent 2 (a : ℤ) * shellCharLaurent 0 d (Nat.zero_le _) =
      shellCharLaurent a (a + d) (by omega) := by
  have hunif_pow : uniformLaurent 2 (a : ℤ) = (elementaryLaurent 2 2) ^ a := by
    rw [elementaryLaurent_top 2]
    induction a with
    | zero => exact uniformLaurent_zero 2
    | succ a ih => rw [Nat.cast_succ, uniformLaurent_add, ih, pow_succ]
  rw [hunif_pow]
  unfold elementaryLaurent shellCharLaurent
  rw [← map_pow, ← map_mul]
  congr 1
  apply Subtype.ext
  change (MvPolynomial.esymm (Fin 2) ℂ 2) ^ a * shellCharMvPoly 0 d =
    shellCharMvPoly a (a + d)
  have he2 : MvPolynomial.esymm (Fin 2) ℂ 2 =
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by
    rw [MvPolynomial.esymm]
    have hp : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
    rw [hp, Finset.sum_singleton, Finset.prod_pair (by decide)]
  rw [he2]
  unfold shellCharMvPoly
  rw [Finset.mul_sum]
  simp only [zero_add]
  refine Finset.sum_bij (fun i _ => a + i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ _ i₂ _ hEq; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - a, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hsub : a + (a + d) - (a + i) = a + (d - i) := by omega
    rw [hsub, mul_pow, pow_add, pow_add]
    ring

/-- Exact normalized Satake image of every $\mathrm{GL}_2$ determinant-shell Hecke operator. -/
lemma finitePlaceNormalizedSatake_shellHecke (v : FinPlace ℚ) (a b : ℕ) (hab : a ≤ b) :
    finitePlaceNormalizedSatake 1 v (shellHeckeOperator v a b) =
      ((residueCardSqrt v : ℂ) ^ (b - a)) • shellCharLaurent a b hab := by
  have hzero : ∀ d : ℕ,
      finitePlaceNormalizedSatake 1 v (shellHeckeOperator v 0 d) =
        ((residueCardSqrt v : ℂ) ^ d) • shellCharLaurent 0 d (Nat.zero_le _) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      rcases d with _ | _ | m
      · -- `d = 0`
        unfold shellHeckeOperator
        have hIcc : Finset.Icc 0 ((0 + 0) / 2) = {0} := by decide
        rw [hIcc, Finset.sum_singleton, dite_eq_left (by decide)]
        have hp : ascendingCartanPair 0 (0 + 0 - 0) (Nat.zero_le _) = constantCartanWeight 2 0 :=
          ascendingWeight2_ext rfl rfl
        have hL : shellCharLaurent 0 0 le_rfl = 1 := by
          unfold shellCharLaurent
          have h1 : (⟨shellCharMvPoly 0 0, shellCharMvPoly_isSymmetric 0 0 le_rfl⟩ :
              MvPolynomial.symmetricSubalgebra (Fin 2) ℂ) = 1 := by
            apply Subtype.ext
            change shellCharMvPoly 0 0 = 1
            unfold shellCharMvPoly; simp
          rw [h1, map_one]
        rw [hp, cartanOperator_constant_zero, map_one, pow_zero, one_smul, hL]
      · -- `d = 1`
        unfold shellHeckeOperator
        have hIcc : Finset.Icc 0 ((0 + 1) / 2) = {0} := by decide
        rw [hIcc, Finset.sum_singleton, dite_eq_left (by decide)]
        have hp : ascendingCartanPair 0 (0 + 1 - 0) (Nat.zero_le _) = jumpCartanWeight (0 : Fin 1) := by
          apply ascendingWeight2_ext <;> simp [ascendingCartanPair, jumpCartanWeight]
        have hL : elementaryLaurent 2 1 = shellCharLaurent 0 1 (Nat.zero_le _) := by
          unfold elementaryLaurent shellCharLaurent
          congr 1
          apply Subtype.ext
          change MvPolynomial.esymm (Fin 2) ℂ 1 = shellCharMvPoly 0 1
          rw [MvPolynomial.esymm]
          have hp1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
          have hI1 : Finset.Icc 0 1 = {0, 1} := by decide
          unfold shellCharMvPoly
          rw [hp1, hI1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
          simp
        rw [hp, finitePlaceNormalizedSatake_minuscule, satakeNormalizationUnit_val]
        simp [hL]
      · -- `d = m + 2`: use `shellHeckeOperator_zero_rec v (m + 1)`
        have hrec := congrArg (finitePlaceNormalizedSatake 1 v)
          (shellHeckeOperator_zero_rec v (m + 1) (by omega))
        simp only [map_mul, map_add, map_smul, finitePlaceNormalizedSatake_minuscule,
          finitePlaceNormalizedSatake_central, satakeNormalizationUnit_val, Fin.val_zero,
          Nat.sub_zero, one_mul, pow_one, Nat.add_sub_cancel] at hrec
        rw [ih (m + 1) (by omega), ih m (by omega)] at hrec
        have hq : (v.asIdeal.absNorm : ℂ) = (residueCardSqrt v : ℂ) ^ 2 :=
          (residueCardSqrt_sq v).symm
        rw [hq] at hrec
        have hlhs :
            ((residueCardSqrt v : ℂ) • elementaryLaurent 2 1) *
              (((residueCardSqrt v : ℂ) ^ (m + 1)) •
                shellCharLaurent 0 (m + 1) (Nat.zero_le _)) =
            ((residueCardSqrt v : ℂ) ^ (m + 2)) •
              (shellCharLaurent 0 (m + 2) (Nat.zero_le _) +
                uniformLaurent 2 1 * shellCharLaurent 0 m (Nat.zero_le _)) := by
          rw [smul_mul_smul_comm, ← pow_succ', shellCharLaurent_zero_rec (m + 1) (by omega)]
          rfl
        have hrhs2 :
            ((residueCardSqrt v : ℂ) ^ 2) •
              (uniformLaurent 2 1 *
                (((residueCardSqrt v : ℂ) ^ m) • shellCharLaurent 0 m (Nat.zero_le _))) =
            ((residueCardSqrt v : ℂ) ^ (m + 2)) •
              (uniformLaurent 2 1 * shellCharLaurent 0 m (Nat.zero_le _)) := by
          rw [mul_smul_comm, smul_smul, ← pow_add, Nat.add_comm 2 m]
        rw [hlhs, hrhs2, smul_add] at hrec
        exact (add_right_cancel hrec).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.add_sub_cancel_left]
  rw [← shellHeckeOperator_central_shift v a d, map_mul,
    finitePlaceNormalizedSatake_central, hzero d, mul_smul_comm,
    shellCharLaurent_central_shift]

/-! ## 3. Place-Independence of `localBasicShellCoeff` and Global Multiplicativity -/

/-- Intrinsic expansion of `symBasicHecke v k m` into determinant-shell Hecke operators. -/
lemma symBasicHecke_eq_sum_shellHecke (v : FinPlace ℚ) (k m : ℕ) :
    symBasicHecke v k m =
      ∑ r ∈ Finset.range (k * m / 2 + 1),
        ((symShellCoeff k m r : ℂ) * (((residueCardSqrt v : ℂ) ^ (k * m - 2 * r))⁻¹)) •
          shellHeckeOperator v r (k * m - r) := by
  apply (finitePlaceNormalizedSatake 1 v).injective
  unfold symBasicHecke
  rw [AlgEquiv.apply_symm_apply, map_sum, symPowerTraceLaurent_eq_sum_shellChar,
    ← Finset.sum_attach (Finset.range (k * m / 2 + 1))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hr := Finset.mem_range.mp r.2
  have hsub : k * m - r.1 - r.1 = k * m - 2 * r.1 := by omega
  rw [map_smul, finitePlaceNormalizedSatake_shellHecke v r.1 (k * m - r.1) (by omega),
    hsub, smul_smul]
  have hne : ((residueCardSqrt v : ℂ) ^ (k * m - 2 * r.1)) ≠ 0 :=
    pow_ne_zero _ (Units.ne_zero (residueCardSqrt v))
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Exact Cartan coefficient formula for `symBasicHecke v k m`. -/
lemma cartanBasicCoeff_eq_sum (v : FinPlace ℚ) (k m s : ℕ) (hs : 2 * s ≤ k * m) :
    cartanBasicCoeff v k m s =
      ∑ r ∈ Finset.range (s + 1),
        (symShellCoeff k m r : ℂ) * (((residueCardSqrt v : ℂ) ^ (k * m - 2 * r))⁻¹) := by
  unfold cartanBasicCoeff
  rw [dite_eq_left hs, symBasicHecke_eq_sum_shellHecke, map_sum, Finsupp.finsetSum_apply]
  have hshell : ∀ r ∈ Finset.range (k * m / 2 + 1),
      cartanCoefficients v (shellHeckeOperator v r (k * m - r))
        (ascendingCartanPair s (k * m - s) (by omega)) =
      if r ≤ s then 1 else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold shellHeckeOperator
    rw [map_sum, Finsupp.finsetSum_apply]
    have hsum_km : r + (k * m - r) = k * m := by omega
    simp_rw [hsum_km]
    by_cases hrs : r ≤ s
    · rw [Finset.sum_eq_single s]
      · rw [dite_eq_left hs, cartanCoefficients_operator, Finsupp.single_eq_same, ite_eq_left hrs]
      · intro i _ hne
        by_cases h2i : 2 * i ≤ k * m
        · have hne_wt : ascendingCartanPair i (k * m - i) (by omega) ≠
              ascendingCartanPair s (k * m - s) (by omega) := by
            intro hEq
            have h0 := congrFun (congrArg Subtype.val hEq) 0
            simp [ascendingCartanPair] at h0
            omega
          rw [dite_eq_left h2i, cartanCoefficients_operator, Finsupp.single_eq_of_ne hne_wt.symm]
        · rw [dite_eq_right h2i, map_zero, Finsupp.zero_apply]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_Icc]; omega
    · rw [ite_eq_right hrs]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases h2i : 2 * i ≤ k * m
      · have hne_wt : ascendingCartanPair i (k * m - i) (by omega) ≠
            ascendingCartanPair s (k * m - s) (by omega) := by
          intro hEq
          have h0 := congrFun (congrArg Subtype.val hEq) 0
          simp [ascendingCartanPair] at h0
          omega
        rw [dite_eq_left h2i, cartanCoefficients_operator, Finsupp.single_eq_of_ne hne_wt.symm]
      · rw [dite_eq_right h2i, map_zero, Finsupp.zero_apply]
  have hcongr :
      ∑ r ∈ Finset.range (k * m / 2 + 1),
        (cartanCoefficients v
          (((symShellCoeff k m r : ℂ) * (((residueCardSqrt v : ℂ) ^ (k * m - 2 * r))⁻¹)) •
            shellHeckeOperator v r (k * m - r)))
          (ascendingCartanPair s (k * m - s) (by omega)) =
      ∑ r ∈ (Finset.range (k * m / 2 + 1)).filter (fun r => r ≤ s),
        (symShellCoeff k m r : ℂ) * (((residueCardSqrt v : ℂ) ^ (k * m - 2 * r))⁻¹) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hshell r hr]
    by_cases hrs : r ≤ s <;> simp [hrs]
  rw [hcongr]
  have hfilt : (Finset.range (k * m / 2 + 1)).filter (fun r => r ≤ s) = Finset.range (s + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

/-- **Main Local Theorem**: `localBasicShellCoeff v k m r` equals the place-independent
combinatorial $q$-binomial shell multiplicity `(symShellCoeff k m r : ℂ)`. -/
theorem localBasicShellCoeff_eq (v : FinPlace ℚ) (k m r : ℕ) :
    localBasicShellCoeff v k m r = (symShellCoeff k m r : ℂ) := by
  unfold localBasicShellCoeff
  by_cases h2r : 2 * r ≤ k * m
  · rw [ite_eq_left h2r]
    have hne : ((residueCardSqrt v : ℂ) ^ (k * m - 2 * r)) ≠ 0 :=
      pow_ne_zero _ (Units.ne_zero (residueCardSqrt v))
    by_cases hr0 : r = 0
    · subst hr0
      rw [ite_eq_left rfl, sub_zero, cartanBasicCoeff_eq_sum v k m 0 h2r, Finset.sum_range_one]
      rw [mul_comm ((symShellCoeff k m 0 : ℂ)) _, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      rw [ite_eq_right (Nat.succ_ne_zero s), Nat.succ_sub_one]
      have h2s : 2 * s ≤ k * m := by omega
      rw [cartanBasicCoeff_eq_sum v k m (s + 1) h2r, cartanBasicCoeff_eq_sum v k m s h2s,
        Finset.sum_range_succ, add_sub_cancel_left]
      rw [mul_comm ((symShellCoeff k m (s + 1) : ℂ)) _, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · rw [ite_eq_right h2r]
    unfold symShellCoeff
    rw [ite_eq_right h2r]
    simp

/-- Extension of `globalBasicShellCoeff k d u` to any finite superset `S` of prime factors
when `d ≠ 0` and `u ≠ 0`. -/
lemma globalBasicShellCoeff_eq_prod_on (k d u : ℕ) (hd : d ≠ 0) (hu : u ≠ 0)
    (S : Finset ℕ) (hS : (d * u).primeFactors ⊆ S) :
    globalBasicShellCoeff k d u =
      ∏ p ∈ S, (symShellCoeff k (d.factorization p) (u.factorization p) : ℂ) := by
  unfold globalBasicShellCoeff
  have hatt :
      (∏ p ∈ (d * u).primeFactors.attach,
        localBasicShellCoeff (ratPlaceOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2))
          k (d.factorization p.1) (u.factorization p.1)) =
      ∏ p ∈ (d * u).primeFactors,
        (symShellCoeff k (d.factorization p) (u.factorization p) : ℂ) := by
    conv_lhs =>
      arg 2; ext p
      rw [localBasicShellCoeff_eq]
    exact Finset.prod_attach (d * u).primeFactors
      (fun p => (symShellCoeff k (d.factorization p) (u.factorization p) : ℂ))
  rw [hatt]
  refine Finset.prod_subset hS (fun p _ hpnot => ?_)
  have hndvd : ¬ (p ∣ d * u) ∨ ¬ p.Prime := by
    by_contra h
    push Not at h
    exact hpnot (Nat.mem_primeFactors.mpr ⟨h.2, h.1, mul_ne_zero hd hu⟩)
  rcases hndvd with hnd | hnp
  · have hnd_d : ¬ (p ∣ d) := fun h => hnd (dvd_mul_of_dvd_left h u)
    have hnd_u : ¬ (p ∣ u) := fun h => hnd (dvd_mul_of_dvd_right h d)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd_d,
      Nat.factorization_eq_zero_of_not_dvd hnd_u, symShellCoeff_zero_degree]
    simp
  · rw [Nat.factorization_eq_zero_of_not_prime d hnp,
      Nat.factorization_eq_zero_of_not_prime u hnp, symShellCoeff_zero_degree]
    simp

/-- Coprime multiplicativity of `globalBasicShellCoeff k d u`. -/
lemma globalBasicShellCoeff_mul_coprime (k d₁ d₂ u₁ u₂ : ℕ)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hc : Nat.Coprime (d₁ * u₁) (d₂ * u₂)) :
    globalBasicShellCoeff k (d₁ * d₂) (u₁ * u₂) =
      globalBasicShellCoeff k d₁ u₁ * globalBasicShellCoeff k d₂ u₂ := by
  let S₁ := (d₁ * u₁).primeFactors
  let S₂ := (d₂ * u₂).primeFactors
  have hdisj : Disjoint S₁ S₂ := hc.disjoint_primeFactors
  have hsub : ((d₁ * d₂) * (u₁ * u₂)).primeFactors ⊆ S₁ ∪ S₂ := by
    have hmul : (d₁ * d₂) * (u₁ * u₂) = (d₁ * u₁) * (d₂ * u₂) := by ring
    rw [hmul, Nat.primeFactors_mul (mul_ne_zero hd₁ hu₁) (mul_ne_zero hd₂ hu₂)]
  rw [globalBasicShellCoeff_eq_prod_on k (d₁ * d₂) (u₁ * u₂)
      (mul_ne_zero hd₁ hd₂) (mul_ne_zero hu₁ hu₂) (S₁ ∪ S₂) hsub,
    Finset.prod_union hdisj,
    globalBasicShellCoeff_eq_prod_on k d₁ u₁ hd₁ hu₁ S₁ (Finset.Subset.refl _),
    globalBasicShellCoeff_eq_prod_on k d₂ u₂ hd₂ hu₂ S₂ (Finset.Subset.refl _)]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpnot2 : p ∉ S₂ := Finset.disjoint_left.mp hdisj hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnd2 : ¬ (p ∣ d₂ * u₂) := fun h =>
      hpnot2 (Nat.mem_primeFactors.mpr ⟨hp_prime, h, mul_ne_zero hd₂ hu₂⟩)
    have hfd2 : d₂.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hnd2 (dvd_mul_of_dvd_left h u₂))
    have hfu2 : u₂.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hnd2 (dvd_mul_of_dvd_right h d₂))
    rw [Nat.factorization_mul hd₁ hd₂, Nat.factorization_mul hu₁ hu₂]
    simp [Finsupp.add_apply, hfd2, hfu2]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpnot1 : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnd1 : ¬ (p ∣ d₁ * u₁) := fun h =>
      hpnot1 (Nat.mem_primeFactors.mpr ⟨hp_prime, h, mul_ne_zero hd₁ hu₁⟩)
    have hfd1 : d₁.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hnd1 (dvd_mul_of_dvd_left h u₁))
    have hfu1 : u₁.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hnd1 (dvd_mul_of_dvd_right h d₁))
    rw [Nat.factorization_mul hd₁ hd₂, Nat.factorization_mul hu₁ hu₂]
    simp [Finsupp.add_apply, hfd1, hfu1]

/-- Prime-power evaluation `globalBasicShellCoeff k (p ^ m) (p ^ r) = (symShellCoeff k m r : ℂ)`. -/
lemma globalBasicShellCoeff_prime_pow (k p m r : ℕ) (hp : p.Prime) :
    globalBasicShellCoeff k (p ^ m) (p ^ r) = (symShellCoeff k m r : ℂ) := by
  have hd : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
  have hu : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hsub : (p ^ m * p ^ r).primeFactors ⊆ {p} := by
    intro q hq
    rw [← pow_add, Nat.mem_primeFactors] at hq
    rw [Finset.mem_singleton]
    exact (Nat.dvd_prime hp).mp (hq.1.dvd_of_dvd_pow hq.2.1) |>.resolve_left hq.1.ne_one
  rw [globalBasicShellCoeff_eq_prod_on k (p ^ m) (p ^ r) hd hu {p} hsub,
    Finset.prod_singleton, hp.factorization_pow, hp.factorization_pow]
  simp

end

end TruthMines.Results.BeyondEndoscopySymPower

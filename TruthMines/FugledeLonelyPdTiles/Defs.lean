import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cyclic Positive-Definite Weak Tilings, Lonely PD-Tiles, and Unit-Interval Spectrality

Foundational definitions and finite harmonic-analysis toolkit for Fuglede's spectral set problem in
dimension one and positive-definite weak tilings of finite cyclic groups `ℤ/nℤ`, bridging:
* Aditya Reddy Pullagurla, *A sixty-interval counterexample to Problem 4.2 of
  Kolountzakis–Lev–Matolcsi on weak tiling* (`doi:10.5281/zenodo.24881465`, December 2026);
* Shilei Fan and Gergely Kiss, *Positive-definite weak tilings in cyclic groups*
  (`arXiv:2612.15147v1`, December 2026).

All predicates are formulated directly over `ZMod n`, `ℝ`, `ℂ`, and Lebesgue `L²` on unions of open
unit intervals `⋃ a ∈ A, (a, a + 1) ⊂ ℝ`, without auxiliary axioms. Tiling, weak-tiling, and
positive-definite weak-tiling predicates (`IsWeakComplement`, `IsPositiveDefiniteComplement`,
`IsPdWeakTile`, `IsCyclicTile`) are formalized on finite cyclic groups `ZMod n`; on `ℝ`, this
package formalizes `L²(Ω_A)` exponential spectrality (`IsRealUnitIntervalSpectrum`,
`IsRealUnitIntervalSpectral`).
-/

set_option autoImplicit false

namespace FugledeLonelyPdTiles

open scoped BigOperators
open MeasureTheory

/-- Complex root-of-unity phase `exp(2π i m / n)` at modulus `n` and integer exponent `m`. -/
noncomputable def cyclicPhase (n : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ))

/-- Canonical additive character `(k, x) ↦ exp(-2π i · k.val · x.val / n)` on `ZMod n`. -/
noncomputable def cyclicChar (n : ℕ) (freq elem : ZMod n) : ℂ :=
  cyclicPhase n (-((freq.val * elem.val : ℕ) : ℤ))

/-- Cyclic convolution `(w * 1_A)(x) = ∑_{a ∈ A} w(x - a)` on `ZMod n`. -/
def cyclicConv (n : ℕ) (weight : ZMod n → ℝ) (support : Finset (ZMod n))
    (shift : ZMod n) : ℝ :=
  ∑ elem ∈ support, weight (shift - elem)

/-- Discrete Fourier transform `ŵ(k) = ∑_{x ∈ ZMod n} w(x) exp(-2π i k x / n)` of a real weight on
`ZMod n`. -/
noncomputable def cyclicFourier (n : ℕ) [NeZero n] (weight : ZMod n → ℝ) (freq : ZMod n) : ℂ :=
  ∑ elem : ZMod n, (weight elem : ℂ) * cyclicChar n freq elem

/-- Discrete Fourier transform `1̂_A(k) = ∑_{a ∈ A} exp(-2π i k a / n)` of a subset `A ⊆ ZMod n`. -/
noncomputable def cyclicSetFourier (n : ℕ) (support : Finset (ZMod n)) (freq : ZMod n) : ℂ :=
  ∑ elem ∈ support, cyclicChar n freq elem

/-- A nonnegative weight `w : ZMod n → ℝ` with `w(0) = 1` is a weak complement to `A ⊆ ZMod n` when
`1_A * w = 1` everywhere on `ZMod n`. -/
def IsWeakComplement (n : ℕ) (support : Finset (ZMod n)) (weight : ZMod n → ℝ) : Prop :=
  (∀ elem : ZMod n, 0 ≤ weight elem) ∧
    weight 0 = 1 ∧
    ∀ shift : ZMod n, cyclicConv n weight support shift = 1

/-- A positive-definite weak complement on `ZMod n` is a weak complement whose discrete Fourier
transform is real and nonnegative everywhere on the dual group. -/
def IsPositiveDefiniteComplement (n : ℕ) [NeZero n] (support : Finset (ZMod n))
    (weight : ZMod n → ℝ) : Prop :=
  IsWeakComplement n support weight ∧
    ∀ freq : ZMod n,
      (cyclicFourier n weight freq).im = 0 ∧ 0 ≤ (cyclicFourier n weight freq).re

/-- `A ⊆ ZMod n` is a positive-definite weak tile (`pd-tile`) if it admits a positive-definite weak
complement on `ZMod n`. -/
def IsPdWeakTile (n : ℕ) [NeZero n] (support : Finset (ZMod n)) : Prop :=
  ∃ weight : ZMod n → ℝ, IsPositiveDefiniteComplement n support weight

/-- Direct-sum translational tiling `A ⊕ B = ZMod n`. -/
def IsCyclicTileComplement (n : ℕ) (tile complement : Finset (ZMod n)) : Prop :=
  tile.card * complement.card = n ∧
    ∀ target : ZMod n,
      ∃! pair : ZMod n × ZMod n,
        pair.1 ∈ tile ∧ pair.2 ∈ complement ∧ pair.1 + pair.2 = target

/-- `A ⊆ ZMod n` tiles `ZMod n` by translation. -/
def IsCyclicTile (n : ℕ) (tile : Finset (ZMod n)) : Prop :=
  ∃ complement : Finset (ZMod n), IsCyclicTileComplement n tile complement

/-- `Λ ⊆ ZMod n` is a cyclic spectrum for `A ⊆ ZMod n` if `A` is nonempty, `|Λ| = |A|`, and distinct
frequencies in `Λ` have mutually orthogonal character restrictions on `A`. -/
def IsCyclicSpectrum (n : ℕ) (support spectrum : Finset (ZMod n)) : Prop :=
  support.Nonempty ∧
    spectrum.card = support.card ∧
    ∀ leftFreq ∈ spectrum, ∀ rightFreq ∈ spectrum,
      leftFreq ≠ rightFreq → cyclicSetFourier n support (leftFreq - rightFreq) = 0

/-- `A ⊆ ZMod n` is spectral in `ZMod n` if it admits a cyclic spectrum. -/
def IsCyclicSpectral (n : ℕ) (support : Finset (ZMod n)) : Prop :=
  ∃ spectrum : Finset (ZMod n), IsCyclicSpectrum n support spectrum

/-- Following Fan and Kiss (`arXiv:2612.15147v1`), `A ⊆ ZMod n` is a lonely positive-definite tile
if it positive-definitely weak-tiles `ZMod n` yet neither tiles `ZMod n` by translation nor is
spectral in `ZMod n`. -/
def IsLonelyPdTile (n : ℕ) [NeZero n] (support : Finset (ZMod n)) : Prop :=
  IsPdWeakTile n support ∧ ¬ IsCyclicTile n support ∧ ¬ IsCyclicSpectral n support

/-- Separated open unit-interval union `Ω_A = ⋃_{a ∈ A} (a, a + 1) ⊂ ℝ` indexed by integer left
endpoints `A ⊂ ℤ`. -/
def unitIntervalUnion (anchors : Finset ℤ) : Set ℝ :=
  ⋃ anchor ∈ anchors, Set.Ioo (anchor : ℝ) ((anchor : ℝ) + 1)

/-- Continuous exponential wave `x ↦ exp(2π i ξ x)` on `ℝ`. -/
noncomputable def realExpWave (freq : ℝ) (pos : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (freq : ℂ) * (pos : ℂ))

/-- `Λ ⊆ ℝ` is a continuous `L²(Ω_A)`-spectrum for `Ω_A = ⋃_{a ∈ A} (a, a + 1)` when `A` is
nonempty, distinct frequencies in `Λ` yield orthogonal exponential waves on `Ω_A`, and no nonzero
function in `L²(Ω_A)` is orthogonal to all exponential waves `{exp(2π i ξ ·) : ξ ∈ Λ}`. -/
def IsRealUnitIntervalSpectrum (anchors : Finset ℤ) (spectrum : Set ℝ) : Prop :=
  anchors.Nonempty ∧
    (∀ leftFreq ∈ spectrum, ∀ rightFreq ∈ spectrum, leftFreq ≠ rightFreq →
      ∫ pos in unitIntervalUnion anchors,
        realExpWave leftFreq pos * star (realExpWave rightFreq pos) = 0) ∧
    ∀ fn : ℝ → ℂ,
      MemLp fn 2 (volume.restrict (unitIntervalUnion anchors)) →
      (∀ freq ∈ spectrum,
        ∫ pos in unitIntervalUnion anchors, fn pos * star (realExpWave freq pos) = 0) →
      fn =ᵐ[volume.restrict (unitIntervalUnion anchors)] 0

/-- `Ω_A = ⋃_{a ∈ A} (a, a + 1) ⊂ ℝ` is spectral in `L²(Ω_A)` over arbitrary real frequency sets
`Λ ⊆ ℝ`. -/
def IsRealUnitIntervalSpectral (anchors : Finset ℤ) : Prop :=
  ∃ spectrum : Set ℝ, IsRealUnitIntervalSpectrum anchors spectrum

/-! ## Finite Cyclic Character Calculus, Orthogonality, and Fourier Inversion -/

@[simp]
theorem cyclicPhase_zero (n : ℕ) : cyclicPhase n 0 = 1 := by
  simp [cyclicPhase]

theorem cyclicPhase_add (n : ℕ) (leftExp rightExp : ℤ) :
    cyclicPhase n (leftExp + rightExp) = cyclicPhase n leftExp * cyclicPhase n rightExp := by
  unfold cyclicPhase
  rw [Int.cast_add, mul_add, add_div, Complex.exp_add]

theorem star_cyclicPhase (n : ℕ) (expInt : ℤ) :
    star (cyclicPhase n expInt) = cyclicPhase n (-expInt) := by
  unfold cyclicPhase
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp [Complex.conj_ofReal, map_ofNat]

theorem cyclicPhase_mul_modulus (n : ℕ) [NeZero n] (mult : ℤ) :
    cyclicPhase n (mult * (n : ℤ)) = 1 := by
  unfold cyclicPhase
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((mult * (n : ℤ) : ℤ) : ℂ) / (n : ℂ) =
        (mult : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hn]
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I mult

theorem cyclicPhase_congr_mod {n : ℕ} [NeZero n] {leftExp rightExp : ℤ}
    (hmod : leftExp ≡ rightExp [ZMOD (n : ℤ)]) :
    cyclicPhase n leftExp = cyclicPhase n rightExp := by
  rcases hmod.dvd with ⟨mult, hsub⟩
  have heq : rightExp = leftExp + mult * (n : ℤ) := by linarith
  rw [heq, cyclicPhase_add, cyclicPhase_mul_modulus, mul_one]

@[simp]
theorem cyclicChar_zero_left (n : ℕ) [NeZero n] (elem : ZMod n) :
    cyclicChar n 0 elem = 1 := by
  simp [cyclicChar, ZMod.val_zero]

@[simp]
theorem cyclicChar_zero_right (n : ℕ) [NeZero n] (freq : ZMod n) :
    cyclicChar n freq 0 = 1 := by
  simp [cyclicChar, ZMod.val_zero]

theorem cyclicChar_comm (n : ℕ) (freq elem : ZMod n) :
    cyclicChar n freq elem = cyclicChar n elem freq := by
  simp [cyclicChar, mul_comm]

theorem star_cyclicChar (n : ℕ) (freq elem : ZMod n) :
    star (cyclicChar n freq elem) = cyclicPhase n ((freq.val * elem.val : ℕ) : ℤ) := by
  unfold cyclicChar
  rw [star_cyclicPhase, neg_neg]

theorem cyclicChar_mul_star_self (n : ℕ) (freq elem : ZMod n) :
    cyclicChar n freq elem * star (cyclicChar n freq elem) = 1 := by
  rw [star_cyclicChar]
  unfold cyclicChar
  rw [← cyclicPhase_add, neg_add_cancel, cyclicPhase_zero]

theorem cyclicChar_add_right (n : ℕ) [NeZero n] (freq leftElem rightElem : ZMod n) :
    cyclicChar n freq (leftElem + rightElem) =
      cyclicChar n freq leftElem * cyclicChar n freq rightElem := by
  unfold cyclicChar
  rw [← cyclicPhase_add]
  apply cyclicPhase_congr_mod
  have hval : ((leftElem + rightElem).val : ℤ) ≡
      ((leftElem.val : ℤ) + (rightElem.val : ℤ)) [ZMOD (n : ℤ)] := by
    rw [ZMod.val_add]
    exact_mod_cast Nat.mod_modEq (leftElem.val + rightElem.val) n
  have hmul := hval.mul_left (-(freq.val : ℤ))
  convert hmul using 1 <;> push_cast <;> ring

theorem cyclicChar_add_left (n : ℕ) [NeZero n] (leftFreq rightFreq elem : ZMod n) :
    cyclicChar n (leftFreq + rightFreq) elem =
      cyclicChar n leftFreq elem * cyclicChar n rightFreq elem := by
  rw [cyclicChar_comm, cyclicChar_add_right, cyclicChar_comm n leftFreq, cyclicChar_comm n rightFreq]

theorem cyclicChar_neg_right (n : ℕ) [NeZero n] (freq elem : ZMod n) :
    cyclicChar n freq (-elem) = star (cyclicChar n freq elem) := by
  have hprod : cyclicChar n freq elem * cyclicChar n freq (-elem) = 1 := by
    rw [← cyclicChar_add_right, add_neg_cancel, cyclicChar_zero_right]
  have hstar := cyclicChar_mul_star_self n freq elem
  have hne : cyclicChar n freq elem ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hstar
    exact zero_ne_one hstar
  exact mul_left_cancel₀ hne (hprod.trans hstar.symm)

theorem cyclicChar_neg_left (n : ℕ) [NeZero n] (freq elem : ZMod n) :
    cyclicChar n (-freq) elem = star (cyclicChar n freq elem) := by
  rw [cyclicChar_comm, cyclicChar_neg_right, cyclicChar_comm]

theorem cyclicChar_sub_right (n : ℕ) [NeZero n] (freq leftElem rightElem : ZMod n) :
    cyclicChar n freq (leftElem - rightElem) =
      cyclicChar n freq leftElem * star (cyclicChar n freq rightElem) := by
  rw [sub_eq_add_neg, cyclicChar_add_right, cyclicChar_neg_right]

theorem cyclicChar_sub_left (n : ℕ) [NeZero n] (leftFreq rightFreq elem : ZMod n) :
    cyclicChar n (leftFreq - rightFreq) elem =
      cyclicChar n leftFreq elem * star (cyclicChar n rightFreq elem) := by
  rw [sub_eq_add_neg, cyclicChar_add_left, cyclicChar_neg_left]

@[simp]
theorem cyclicSetFourier_zero (n : ℕ) [NeZero n] (support : Finset (ZMod n)) :
    cyclicSetFourier n support 0 = (support.card : ℂ) := by
  simp [cyclicSetFourier]

/-- Character orthogonality over `ZMod n`: `∑_{x ∈ ZMod n} exp(-2π i k x / n) = n` if `k = 0` and
`0` otherwise. -/
theorem sum_cyclicChar_univ (n : ℕ) [NeZero n] (freq : ZMod n) :
    (∑ elem : ZMod n, cyclicChar n freq elem) = if freq = 0 then (n : ℂ) else 0 := by
  by_cases hfreq : freq = 0
  · subst hfreq
    simp [ZMod.card]
  · simp only [hfreq, ↓reduceIte]
    have hn_gt : 1 < n := by
      by_contra hle
      have hn1 : n = 1 := by
        have h0 : n ≠ 0 := NeZero.ne n
        omega
      subst hn1
      exact hfreq (Subsingleton.elim freq 0)
    have : Fact (1 < n) := ⟨hn_gt⟩
    have hne_one : cyclicChar n freq 1 ≠ 1 := by
      unfold cyclicChar cyclicPhase
      rw [ZMod.val_one, mul_one]
      intro hexp
      rcases Complex.exp_eq_one_iff.mp hexp with ⟨mult, hmult⟩
      have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        have hpi_r : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi_r) Complex.I_ne_zero
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hdiv : (-((freq.val : ℕ) : ℤ) : ℂ) = (mult : ℂ) * (n : ℂ) := by
        have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (-((freq.val : ℕ) : ℤ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((mult : ℂ) * (n : ℂ)) := by
          have h2 := (div_eq_iff hn_c).mp hmult
          push_cast at h2 ⊢
          linear_combination h2
        exact mul_left_cancel₀ hpi h1
      have hint : -((freq.val : ℕ) : ℤ) = mult * (n : ℤ) := by
        exact_mod_cast hdiv
      have hpos : 0 < freq.val := Nat.pos_of_ne_zero fun hv => hfreq ((ZMod.val_eq_zero freq).mp hv)
      have hlt : freq.val < n := freq.val_lt
      have hdvd : (n : ℤ) ∣ ((freq.val : ℕ) : ℤ) := ⟨-mult, by linarith⟩
      have hdvd_nat : n ∣ freq.val := Int.ofNat_dvd.mp hdvd
      exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvd_nat) hlt
    have hshift :
        (∑ elem : ZMod n, cyclicChar n freq (elem + 1)) =
          ∑ elem : ZMod n, cyclicChar n freq elem :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun elem => cyclicChar n freq elem)
    have hmul :
        (cyclicChar n freq 1 - 1) * (∑ elem : ZMod n, cyclicChar n freq elem) = 0 := by
      have hexp :
          (∑ elem : ZMod n, cyclicChar n freq (elem + 1)) =
            (∑ elem : ZMod n, cyclicChar n freq elem) * cyclicChar n freq 1 := by
        simp_rw [cyclicChar_add_right]
        rw [← Finset.sum_mul]
      linear_combination hexp.symm.trans hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne_one)

/-- Discrete convolution theorem: `F(w * 1_A)(k) = ŵ(k) · 1̂_A(k)`. -/
theorem cyclicFourier_cyclicConv (n : ℕ) [NeZero n] (weight : ZMod n → ℝ)
    (support : Finset (ZMod n)) (freq : ZMod n) :
    cyclicFourier n (fun shift => cyclicConv n weight support shift) freq =
      cyclicFourier n weight freq * cyclicSetFourier n support freq := by
  unfold cyclicFourier cyclicConv cyclicSetFourier
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ elem ∈ support,
      (∑ shift : ZMod n, (weight (shift - elem) : ℂ) * cyclicChar n freq shift) =
        (∑ pos : ZMod n, (weight pos : ℂ) * cyclicChar n freq pos) * cyclicChar n freq elem := by
    intro elem _
    have hcomp :
        (∑ pos : ZMod n, (weight pos : ℂ) * cyclicChar n freq (pos + elem)) =
          ∑ shift : ZMod n, (weight (shift - elem) : ℂ) * cyclicChar n freq shift := by
      have := Equiv.sum_comp (Equiv.addRight elem)
        (fun shift : ZMod n => (weight (shift - elem) : ℂ) * cyclicChar n freq shift)
      simpa using this
    rw [← hcomp]
    simp_rw [cyclicChar_add_right, ← mul_assoc]
    rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_mul]

/-- Discrete Fourier inversion on `ZMod n`: `n · w(x) = ∑_k ŵ(k) · conj(χ_k(x))`. -/
theorem cyclicFourier_inversion (n : ℕ) [NeZero n] (weight : ZMod n → ℝ) (target : ZMod n) :
    (n : ℂ) * (weight target : ℂ) =
      ∑ freq : ZMod n, cyclicFourier n weight freq * star (cyclicChar n freq target) := by
  unfold cyclicFourier
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ elem : ZMod n,
      (∑ freq : ZMod n,
          (weight elem : ℂ) * cyclicChar n freq elem * star (cyclicChar n freq target)) =
        if elem = target then (n : ℂ) * (weight target : ℂ) else 0 := by
    intro elem
    have hrew : ∀ freq : ZMod n,
        (weight elem : ℂ) * cyclicChar n freq elem * star (cyclicChar n freq target) =
          (weight elem : ℂ) * cyclicChar n (elem - target) freq := by
      intro freq
      rw [mul_assoc, ← cyclicChar_sub_right, cyclicChar_comm]
    simp_rw [hrew, ← Finset.mul_sum, sum_cyclicChar_univ]
    by_cases heq : elem = target
    · subst heq
      simp [mul_comm]
    · have hsub : elem - target ≠ 0 := sub_ne_zero.mpr heq
      simp [heq, hsub]
  simp_rw [hinner]
  simp

/-- Fourier criterion for weak complements: if `w ≥ 0`, `w(0) = 1`, `ŵ(0) · |A| = n`, and
`ŵ(k) · 1̂_A(k) = 0` for every `k ≠ 0`, then `w` is a weak complement to `A`. -/
theorem isWeakComplement_of_fourier {n : ℕ} [NeZero n]
    {support : Finset (ZMod n)} {weight : ZMod n → ℝ}
    (hNonneg : ∀ elem : ZMod n, 0 ≤ weight elem)
    (hOrigin : weight 0 = 1)
    (hZeroFreq : cyclicFourier n weight 0 * (support.card : ℂ) = (n : ℂ))
    (hVanish : ∀ freq : ZMod n, freq ≠ 0 →
      cyclicFourier n weight freq * cyclicSetFourier n support freq = 0) :
    IsWeakComplement n support weight := by
  refine ⟨hNonneg, hOrigin, ?_⟩
  intro shift
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hinv := cyclicFourier_inversion n (fun pos => cyclicConv n weight support pos) shift
  simp_rw [cyclicFourier_cyclicConv] at hinv
  have hsum :
      (∑ freq : ZMod n,
        (cyclicFourier n weight freq * cyclicSetFourier n support freq) *
          star (cyclicChar n freq shift)) = (n : ℂ) := by
    rw [Finset.sum_eq_single (0 : ZMod n)]
    · simpa [cyclicSetFourier_zero] using hZeroFreq
    · intro freq _ hne
      rw [hVanish freq hne, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim
  rw [hsum] at hinv
  have hc : (cyclicConv n weight support shift : ℂ) = 1 := by
    apply mul_left_cancel₀ hn_c
    rw [hinv, mul_one]
  exact_mod_cast hc

theorem IsCyclicTile.card_dvd {n : ℕ} {tile : Finset (ZMod n)} (hTile : IsCyclicTile n tile) :
    tile.card ∣ n := by
  rcases hTile with ⟨complement, hCard, _⟩
  exact ⟨complement.card, hCard.symm⟩

/-- Direct-sum tiling `A ⊕ B = ZMod n` implies `1_A * 1_B = 1`, hence `1̂_A(k) · 1̂_B(k) = 0` at every
nonzero frequency `k ≠ 0`. -/
theorem IsCyclicTileComplement.fourier_mul_eq_zero {n : ℕ} [NeZero n]
    {tile complement : Finset (ZMod n)}
    (hTile : IsCyclicTileComplement n tile complement)
    {freq : ZMod n} (hfreq : freq ≠ 0) :
    cyclicSetFourier n tile freq * cyclicSetFourier n complement freq = 0 := by
  let indComp : ZMod n → ℝ := fun elem => if elem ∈ complement then 1 else 0
  have hconv_one : ∀ shift : ZMod n, cyclicConv n indComp tile shift = 1 := by
    intro shift
    rcases hTile.2 shift with ⟨⟨aStar, bStar⟩, ⟨haStar, hbStar, hsumStar⟩, huniq⟩
    dsimp at haStar hbStar hsumStar
    unfold cyclicConv
    rw [Finset.sum_eq_single aStar]
    · have hmem : shift - aStar ∈ complement := by
        have hsub : shift - aStar = bStar := by rw [← hsumStar, add_sub_cancel_left]
        rwa [hsub]
      simp [indComp, hmem]
    · intro elem helem hne
      have hnot : shift - elem ∉ complement := by
        intro hmem
        have heq := huniq (elem, shift - elem) ⟨helem, hmem, add_sub_cancel elem shift⟩
        exact hne (congrArg Prod.fst heq)
      simp [indComp, hnot]
    · intro hnot
      exact (hnot haStar).elim
  have hf_ind : cyclicFourier n indComp freq = cyclicSetFourier n complement freq := by
    unfold cyclicFourier cyclicSetFourier indComp
    refine Eq.trans
      (b := ∑ elem : ZMod n, if elem ∈ complement then cyclicChar n freq elem else 0) ?_ ?_
    · refine Finset.sum_congr rfl fun elem _ => ?_
      by_cases hm : elem ∈ complement <;> simp [hm]
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hfour := cyclicFourier_cyclicConv n indComp tile freq
  have hconv_fn : (fun shift => cyclicConv n indComp tile shift) = fun _ => (1 : ℝ) :=
    funext hconv_one
  rw [hconv_fn] at hfour
  have hzero : cyclicFourier n (fun _ : ZMod n => (1 : ℝ)) freq = 0 := by
    unfold cyclicFourier
    simp [sum_cyclicChar_univ, hfreq]
  rw [hzero, hf_ind, mul_comm] at hfour
  exact hfour.symm

/-- Unitary spectral row-column duality on `ZMod n`: if `Λ` is a cyclic spectrum for `A`, then
`A` is a cyclic spectrum for `Λ`; in particular `∑_{ξ ∈ Λ} χ_ξ(a - a') = 0` for all distinct
`a ≠ a'` in `A`. -/
theorem IsCyclicSpectrum.dual_spatial_orthogonality {n : ℕ} [NeZero n]
    {support spectrum : Finset (ZMod n)}
    (hSpec : IsCyclicSpectrum n support spectrum)
    {leftElem rightElem : ZMod n}
    (hLeft : leftElem ∈ support) (hRight : rightElem ∈ support) (hNe : leftElem ≠ rightElem) :
    (∑ freq ∈ spectrum, cyclicChar n freq (leftElem - rightElem)) = 0 := by
  rcases hSpec with ⟨hNonempty, hCard, hOrth⟩
  have hCardPos : 0 < support.card := Finset.card_pos.mpr hNonempty
  have hCardRealPos : (0 : ℝ) < (support.card : ℝ) := Nat.cast_pos.mpr hCardPos
  have hCardComplexNe : (support.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hCardPos)
  let eqv : {x // x ∈ support} ≃ {y // y ∈ spectrum} :=
    Fintype.equivOfCardEq (by simp [hCard])
  let scale : ℂ := ((1 / Real.sqrt (support.card : ℝ) : ℝ) : ℂ)
  have hScaleSq : scale * star scale = (1 : ℂ) / (support.card : ℂ) := by
    have hstar : star scale = scale := Complex.conj_ofReal _
    rw [hstar]
    dsimp [scale]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hCardRealPos)]
    push_cast
    rfl
  let U : Matrix {x // x ∈ support} {x // x ∈ support} ℂ :=
    fun row col => scale * cyclicChar n (eqv col).1 row.1
  have hU_left : Matrix.conjTranspose U * U = 1 := by
    ext colA colB
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ row : {x // x ∈ support},
        Matrix.conjTranspose U colA row * U row colB =
          (scale * star scale) * cyclicChar n ((eqv colB).1 - (eqv colA).1) row.1 := by
      intro row
      rw [Matrix.conjTranspose_apply]
      dsimp [U]
      rw [map_mul, cyclicChar_sub_left]
      change (star scale * star (cyclicChar n (eqv colA).1 row.1)) *
        (scale * cyclicChar n (eqv colB).1 row.1) =
        (scale * star scale) *
          (cyclicChar n (eqv colB).1 row.1 * star (cyclicChar n (eqv colA).1 row.1))
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_attach :
        (∑ row : {x // x ∈ support}, cyclicChar n ((eqv colB).1 - (eqv colA).1) row.1) =
          cyclicSetFourier n support ((eqv colB).1 - (eqv colA).1) := by
      unfold cyclicSetFourier
      rw [← Finset.sum_attach support]
      rfl
    rw [hsum_attach, hScaleSq]
    by_cases hcol : colA = colB
    · subst hcol
      rw [sub_self, cyclicSetFourier_zero, one_div_mul_cancel hCardComplexNe]
      simp
    · have hne_freq : (eqv colB).1 ≠ (eqv colA).1 := by
        intro heq
        exact hcol (eqv.injective (Subtype.ext heq.symm))
      simp [hcol, hOrth (eqv colB).1 (eqv colB).2 (eqv colA).1 (eqv colA).2 hne_freq]
  have hU_right : U * Matrix.conjTranspose U = 1 := mul_eq_one_comm.mp hU_left
  let rowL : {x // x ∈ support} := ⟨leftElem, hLeft⟩
  let rowR : {x // x ∈ support} := ⟨rightElem, hRight⟩
  have hRowNe : rowL ≠ rowR := fun h => hNe (congrArg Subtype.val h)
  have hentry := congrFun (congrFun hU_right rowL) rowR
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simp only [hRowNe, ↓reduceIte] at hentry
  have htermR : ∀ col : {x // x ∈ support},
      U rowL col * Matrix.conjTranspose U col rowR =
        (scale * star scale) * cyclicChar n (eqv col).1 (leftElem - rightElem) := by
    intro col
    rw [Matrix.conjTranspose_apply]
    dsimp [U, rowL, rowR]
    rw [map_mul, cyclicChar_sub_right]
    change (scale * cyclicChar n (eqv col).1 leftElem) *
      (star scale * star (cyclicChar n (eqv col).1 rightElem)) =
      (scale * star scale) *
        (cyclicChar n (eqv col).1 leftElem * star (cyclicChar n (eqv col).1 rightElem))
    ring
  simp_rw [htermR, ← Finset.mul_sum, hScaleSq] at hentry
  have hsum_col :
      (∑ col : {x // x ∈ support}, cyclicChar n (eqv col).1 (leftElem - rightElem)) =
        ∑ freq ∈ spectrum, cyclicChar n freq (leftElem - rightElem) := by
    have hbij := Equiv.sum_comp eqv (fun y : {y // y ∈ spectrum} => cyclicChar n y.1 (leftElem - rightElem))
    rw [hbij]
    exact Finset.sum_attach spectrum (fun freq => cyclicChar n freq (leftElem - rightElem))
  rw [hsum_col] at hentry
  have hScaleNe : ((1 : ℂ) / (support.card : ℂ)) ≠ 0 := one_div_ne_zero hCardComplexNe
  exact (mul_eq_zero.mp hentry).resolve_left hScaleNe

theorem IsWeakComplement.sum_weight_mul_card {n : ℕ} [NeZero n]
    {support : Finset (ZMod n)} {weight : ZMod n → ℝ}
    (hWeak : IsWeakComplement n support weight) :
    (support.card : ℝ) * (∑ elem : ZMod n, weight elem) = (n : ℝ) := by
  rcases hWeak with ⟨_, _, hConv⟩
  have hSum : ∑ shift : ZMod n, cyclicConv n weight support shift = (n : ℝ) := by
    simp [hConv, ZMod.card]
  rw [← hSum]
  unfold cyclicConv
  rw [Finset.sum_comm]
  have hInner : ∀ elem ∈ support,
      (∑ shift : ZMod n, weight (shift - elem)) = ∑ pos : ZMod n, weight pos := by
    intro elem _
    exact Equiv.sum_comp (Equiv.subRight elem) weight
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, nsmul_eq_mul]

end FugledeLonelyPdTiles

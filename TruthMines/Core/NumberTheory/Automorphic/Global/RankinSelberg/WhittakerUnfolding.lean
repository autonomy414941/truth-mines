/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullCenterPairing
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.UniformThetaMajorant
public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerPeriod
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RankOneCharacters
import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Rankin–Selberg mirabolic and rank-two Whittaker unfolding

We prove the classical global Rankin–Selberg unfolding theorems of
Jacquet–Shalika (1981, I, §4.4–4.5):

1. **All-rank mirabolic unfolding (`globalRankinSelberg_mirabolic_unfolding`):**
   for every rank `n + 1 ≥ 1`, every Schwartz–Bruhat vector test `Φ`, every
   Hecke character `ω`, every pair of rapid-input automorphic functions
   `φ₁, φ₂`, and every `s : ℂ` with `3 < s.re`, the global pairing unfolds
   unconditionally from `GL_{n+1}(K) \ GL_{n+1}^1(𝔸_K)` to
   `P_{n+1}(K) \ GL_{n+1}^1(𝔸_K) × (K^× \ 𝔸_K^×)`. The small-idele absolute
   majorant `tsum_norm_rowScaleRight_le_one_le` is proved unconditionally from
   `schwartzBruhat_rowScaleRight_uniform_height_bound` and
   `tsum_adele_decay_idele_le` using the real split center. The threshold
   `3 < s.re` comes from the `|t|^{-3n}` majorant used there rather than the
   natural convergence range `1 < s.re` of the Eisenstein series.
   The helper `mirabolicDomain_integrable_ae` exposes the resulting almost-everywhere
   integrability on `mirabolicDomain n K`.
2. **Rank-two Whittaker unfolding (`rankTwo_inner_unipotent_eq_whittaker_tsum`,
   `globalRankinSelberg_rankTwo_whittaker_unfolding`):**
   for `GL_2`, Parseval on the compact probability quotient `K \ 𝔸_K`
   (using `Arith.Thesis.span_dense` and `Adele.psi_separates`) removes the
   absolute Whittaker-summability hypothesis, Bessel's inequality together with
   `mirabolicDomain_integrable_ae` discharges absolute integrability of the
   unfolded Whittaker integrand, and combining with the all-rank mirabolic
   unfolding and general Weil integration
   (`GeneralWeilIntegration.lintegral_quotientMeasureLCSC`) unfolds the pairing
   unconditionally (for continuous rapid-input forms with vanishing constant
   term on `φ₁` and `3 < s.re`) to the global Whittaker integral over
   `K^× \ 𝔸_K^× × N_2(𝔸_K) \ GL_2^1(𝔸_K)` with exact Haar constant `1`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open scoped InnerProductSpace
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory
open scoped Classical BigOperators NNReal ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.Global

section MirabolicCosets

variable {n : ℕ} {K : Type*} [Field K]

/-- Every nonzero row vector `ξ : Fin (n + 1) → K` is the last row of some
matrix in `GL_{n+1}(K)`. -/
theorem exists_gl_lastMatrixRow_eq {ξ : Fin (n + 1) → K} (hξ : ξ ≠ 0) :
    ∃ γ : GeneralLinearGroup (Fin (n + 1)) K, lastMatrixRow γ = ξ := by
  have hex : ∃ k : Fin (n + 1), ξ k ≠ 0 := Function.ne_iff.mp hξ
  obtain ⟨k, hk⟩ := hex
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap k (Fin.last n)
  let ξ' : Fin (n + 1) → K := ξ ∘ σ
  have hlast : ξ' (Fin.last n) ≠ 0 := by simpa [ξ', σ] using hk
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => if i = Fin.last n then ξ' j else if i = j then 1 else 0
  have hA_det : A.det = ξ' (Fin.last n) := by
    have hlow : A.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hne_last : i ≠ Fin.last n := (lt_of_lt_of_le hlt (Fin.le_last j)).ne
      change (if i = Fin.last n then ξ' j else if i = j then 1 else 0) = 0
      rw [ite_eq_right hne_last, ite_eq_right hlt.ne]
    rw [Matrix.det_of_isLowerTriangular A hlow, Fin.prod_univ_castSucc]
    have hinit : ∏ i : Fin n, A i.castSucc i.castSucc = 1 := by
      apply Finset.prod_eq_one
      intro i _
      change (if i.castSucc = Fin.last n then ξ' i.castSucc else if i.castSucc = i.castSucc then 1 else 0) = 1
      rw [ite_eq_right (Fin.castSucc_lt_last i).ne, ite_eq_left rfl]
    rw [hinit, one_mul]
    simp [A]
  let gA : GeneralLinearGroup (Fin (n + 1)) K :=
    ((Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hA_det]; exact isUnit_iff_ne_zero.mpr hlast)).unit
  let Pσ : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => if σ i = j then 1 else 0
  have hPσ_det : IsUnit Pσ.det := by
    have hsub : Pσ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix σ id := by
      ext i j; simp [Pσ, Matrix.one_apply]
    rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]
    exact (Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom K)
  let gσ : GeneralLinearGroup (Fin (n + 1)) K :=
    ((Matrix.isUnit_iff_isUnit_det Pσ).mpr hPσ_det).unit
  refine ⟨gA * gσ, ?_⟩
  funext j
  change (A * gσ.val) (Fin.last n) j = ξ j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · have hσ : σ (σ j) = j := Equiv.swap_apply_self k (Fin.last n) j
    have hgσ : gσ.val (σ j) j = 1 := by
      change (if σ (σ j) = j then (1 : K) else 0) = 1
      simp [hσ]
    rw [hgσ, mul_one]
    simp [A, ξ', hσ]
  · intro m _ hm
    have hne : σ m ≠ j := fun h => hm (by
      have := congrArg σ h
      simpa [σ] using this)
    have hgσ : gσ.val m j = 0 := by
      change (if σ m = j then (1 : K) else 0) = 0
      simp [hne]
    rw [hgσ, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Right cosets `P_{n+1}(K) \ GL_{n+1}(K)` (represented via `InverseCoset.inverseCoset`)
biject onto nonzero row vectors `K^{n+1} \ {0}` via `γ ↦ lastMatrixRow γ`. -/
def mirabolicCosetEquivNonzeroRow (n : ℕ) (K : Type*) [Field K] :
    (GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K) ≃
      {x : Fin (n + 1) → K // x ≠ 0} := by
  refine Equiv.ofBijective
    (fun c => ⟨lastMatrixRow c.out⁻¹, fun h0 => ?_⟩) ⟨?_, ?_⟩
  · have hdet : (c.out⁻¹ : GeneralLinearGroup (Fin (n + 1)) K).val.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (c.out⁻¹).isUnit)
    rw [Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) (fun j => congrFun h0 j)] at hdet
    exact hdet rfl
  · intro c₁ c₂ heq
    have hrow : lastMatrixRow c₁.out⁻¹ = lastMatrixRow c₂.out⁻¹ := congrArg Subtype.val heq
    have hmem : c₁.out⁻¹ * (c₂.out⁻¹)⁻¹ ∈ mirabolicSubgroup (n + 1) K :=
      (lastMatrixRow_eq_iff_mul_inv c₁.out⁻¹ c₂.out⁻¹).mp hrow
    have hmem' : c₂.out⁻¹ * (c₁.out⁻¹)⁻¹ ∈ mirabolicSubgroup (n + 1) K := by
      simpa [_root_.mul_inv_rev] using (mirabolicSubgroup (n + 1) K).inv_mem hmem
    have hcos : inverseCoset (mirabolicSubgroup (n + 1) K) c₁.out⁻¹ =
        inverseCoset (mirabolicSubgroup (n + 1) K) c₂.out⁻¹ :=
      (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) c₁.out⁻¹ c₂.out⁻¹).mpr
        ⟨⟨c₂.out⁻¹ * (c₁.out⁻¹)⁻¹, hmem'⟩, by simp⟩
    simpa only [inverseCoset_out_inv] using hcos
  · rintro ⟨ξ, hξ⟩
    obtain ⟨γ, hγ⟩ := exists_gl_lastMatrixRow_eq hξ
    refine ⟨inverseCoset (mirabolicSubgroup (n + 1) K) γ, Subtype.ext ?_⟩
    have hq : inverseCoset (mirabolicSubgroup (n + 1) K) γ =
        inverseCoset (mirabolicSubgroup (n + 1) K)
          (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ :=
      (inverseCoset_out_inv (mirabolicSubgroup (n + 1) K) _).symm
    obtain ⟨u, hu⟩ := (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) γ _).mp hq
    have hmem : (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ * γ⁻¹ ∈
        mirabolicSubgroup (n + 1) K := by
      rw [hu, mul_inv_cancel_right]; exact u.property
    exact ((lastMatrixRow_eq_iff_mul_inv _ γ).mpr hmem).trans hγ

@[simp] theorem mirabolicCosetEquivNonzeroRow_apply
    (γ : GeneralLinearGroup (Fin (n + 1)) K) :
    (mirabolicCosetEquivNonzeroRow n K (inverseCoset (mirabolicSubgroup (n + 1) K) γ)).val =
      lastMatrixRow γ := by
  have hq : inverseCoset (mirabolicSubgroup (n + 1) K) γ =
      inverseCoset (mirabolicSubgroup (n + 1) K)
        (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ :=
    (inverseCoset_out_inv (mirabolicSubgroup (n + 1) K) _).symm
  obtain ⟨u, hu⟩ := (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) γ _).mp hq
  have hmem : (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ * γ⁻¹ ∈
      mirabolicSubgroup (n + 1) K := by
    rw [hu, mul_inv_cancel_right]; exact u.property
  exact (lastMatrixRow_eq_iff_mul_inv _ γ).mpr hmem

end MirabolicCosets

section MirabolicUnfolding

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

private theorem countable_numberField (K : Type*) [Field K] [NumberField K] : Countable K :=
  let b := Module.finBasis ℚ K
  b.equivFun.toEquiv.countable_iff.mpr inferInstance

private theorem countable_gl_quotient (m : ℕ) (K : Type*) [Field K] [NumberField K]
    (H : Subgroup (GeneralLinearGroup (Fin m) K)) :
    Countable (GeneralLinearGroup (Fin m) K ⧸ H) := by
  have : Countable K := countable_numberField K
  have : Countable (Matrix (Fin m) (Fin m) K) := inferInstanceAs (Countable (Fin m → Fin m → K))
  have : Countable (GeneralLinearGroup (Fin m) K) :=
    Units.val_injective.countable
  exact QuotientGroup.mk_surjective.countable

/-- The rational mirabolic subgroup embedded inside `normOneGL (n + 1) K`. -/
def rationalMirabolicNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (normOneGL (n + 1) K) :=
  ((rationalNormOneGL (n + 1) K).comp (mirabolicSubgroup (n + 1) K).subtype).range

/-- Exact measurable fundamental domain for `P_{n+1}(K)` in `normOneGL (n + 1) K`,
tiled by the rational coset representatives of `P_{n+1}(K) \ GL_{n+1}(K)` acting on
`exactDomain (rationalNormOneGL (n + 1) K).range`. -/
def mirabolicDomain (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Set (normOneGL (n + 1) K) :=
  ⋃ c : GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K,
    (fun g : normOneGL (n + 1) K => rationalNormOneGL (n + 1) K c.out⁻¹ * g) ''
      exactDomain (rationalNormOneGL (n + 1) K).range

theorem measurableSet_mirabolicDomain (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (mirabolicDomain n K) := by
  have : Countable (GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K) :=
    countable_gl_quotient (n + 1) K _
  apply MeasurableSet.iUnion
  intro c
  have heq : (fun g : normOneGL (n + 1) K => rationalNormOneGL (n + 1) K c.out⁻¹ * g) ''
      exactDomain (rationalNormOneGL (n + 1) K).range =
    (fun g : normOneGL (n + 1) K => rationalNormOneGL (n + 1) K c.out * g) ⁻¹'
      exactDomain (rationalNormOneGL (n + 1) K).range := by
    ext g; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [← mul_assoc, ← map_mul] using hx
    · intro hg; exact ⟨rationalNormOneGL (n + 1) K c.out * g, hg, by simp [← mul_assoc]⟩
  rw [heq]
  exact (measurableSet_exactDomain (rationalNormOneGL (n + 1) K).range).preimage
    (continuous_const_mul _).measurable

theorem pairwise_disjoint_mirabolicDomain_tiles (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Pairwise (Function.onFun Disjoint fun c : GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K =>
      (fun g : normOneGL (n + 1) K => rationalNormOneGL (n + 1) K c.out⁻¹ * g) ''
        exactDomain (rationalNormOneGL (n + 1) K).range) := by
  intro c₁ c₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro x ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
  have h1 := (exactDomain_unique (rationalNormOneGL (n + 1) K).range g₁).unique
    (y₁ := (1 : (rationalNormOneGL (n + 1) K).range))
    (y₂ := ⟨rationalNormOneGL (n + 1) K ((c₂.out⁻¹)⁻¹ * c₁.out⁻¹),
      ⟨(c₂.out⁻¹)⁻¹ * c₁.out⁻¹, rfl⟩⟩)
    (by change (1 : normOneGL (n + 1) K) * g₁ ∈ _; simpa using hg₁)
    (by
      have hmul : rationalNormOneGL (n + 1) K ((c₂.out⁻¹)⁻¹ * c₁.out⁻¹) * g₁ = g₂ := by
        rw [map_mul, map_inv, mul_assoc]
        have := congrArg (fun y => (rationalNormOneGL (n + 1) K c₂.out⁻¹)⁻¹ * y) heq
        simpa [mul_assoc] using this.symm
      change rationalNormOneGL (n + 1) K ((c₂.out⁻¹)⁻¹ * c₁.out⁻¹) * g₁ ∈ _
      rwa [hmul])
  have hrat : (c₂.out⁻¹)⁻¹ * c₁.out⁻¹ = 1 := by
    have hv := congrArg (fun u : (rationalNormOneGL (n + 1) K).range => u.val.val) h1
    have hv' : (1 : AdelicGL (n + 1) K) = rationalGL (n + 1) K ((c₂.out⁻¹)⁻¹ * c₁.out⁻¹) := hv
    exact rationalGL_injective (n + 1) K (by simpa using hv'.symm)
  have hc_eq : c₁.out⁻¹ = c₂.out⁻¹ := (inv_mul_eq_one.mp hrat).symm
  have hcos : c₁ = c₂ := by
    calc c₁ = inverseCoset (mirabolicSubgroup (n + 1) K) c₁.out⁻¹ :=
          (inverseCoset_out_inv (mirabolicSubgroup (n + 1) K) c₁).symm
      _ = inverseCoset (mirabolicSubgroup (n + 1) K) c₂.out⁻¹ := by rw [hc_eq]
      _ = c₂ := inverseCoset_out_inv (mirabolicSubgroup (n + 1) K) c₂
  exact hne hcos

theorem mirabolicDomain_unique (g : normOneGL (n + 1) K) :
    ∃! p : rationalMirabolicNormOne n K, p.val * g ∈ mirabolicDomain n K := by
  let Γ := (rationalNormOneGL (n + 1) K).range
  obtain ⟨⟨_, γ, rfl⟩, hγ_mem, hγ_uniq⟩ := exactDomain_unique Γ g
  let c := inverseCoset (mirabolicSubgroup (n + 1) K) γ⁻¹
  have hp_mem : c.out⁻¹ * γ ∈ mirabolicSubgroup (n + 1) K := by
    obtain ⟨u, hu⟩ := (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) γ⁻¹ c.out⁻¹).mp
      (inverseCoset_out_inv (mirabolicSubgroup (n + 1) K) c).symm
    have : c.out⁻¹ * γ = u.val := by rw [hu, mul_assoc, inv_mul_cancel, mul_one]
    rw [this]; exact u.property
  let p : rationalMirabolicNormOne n K :=
    ⟨rationalNormOneGL (n + 1) K (c.out⁻¹ * γ), ⟨⟨c.out⁻¹ * γ, hp_mem⟩, rfl⟩⟩
  refine ⟨p, ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨c, rationalNormOneGL (n + 1) K γ * g, hγ_mem, ?_⟩
    change rationalNormOneGL (n + 1) K c.out⁻¹ * (rationalNormOneGL (n + 1) K γ * g) =
      rationalNormOneGL (n + 1) K (c.out⁻¹ * γ) * g
    rw [map_mul, mul_assoc]
  · rintro ⟨_, ⟨⟨q₀, hq₀⟩, rfl⟩⟩ hq_mem
    obtain ⟨c', h', hh'_mem, hh'_eq⟩ := Set.mem_iUnion.mp hq_mem
    have heq : rationalNormOneGL (n + 1) K ((c'.out⁻¹)⁻¹ * q₀) * g = h' := by
      rw [map_mul, map_inv, mul_assoc]
      have := congrArg (fun y => (rationalNormOneGL (n + 1) K c'.out⁻¹)⁻¹ * y) hh'_eq
      simpa [mul_assoc] using this.symm
    have hu := hγ_uniq ⟨rationalNormOneGL (n + 1) K ((c'.out⁻¹)⁻¹ * q₀), ⟨_, rfl⟩⟩
      (by change rationalNormOneGL (n + 1) K ((c'.out⁻¹)⁻¹ * q₀) * g ∈ exactDomain Γ; rwa [heq])
    have hrat : (c'.out⁻¹)⁻¹ * q₀ = γ := by
      have hv := congrArg (fun u : Γ => u.val.val) hu
      exact rationalGL_injective (n + 1) K hv
    have hqval : q₀ = c'.out⁻¹ * γ := by
      rw [← hrat, ← mul_assoc, mul_inv_cancel, one_mul]
    have hc'_eq : c' = c := by
      have hq_eq : c'.out⁻¹ = q₀ * γ⁻¹ := by
        rw [hqval, mul_assoc, mul_inv_cancel, mul_one]
      have hcos := (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) γ⁻¹ c'.out⁻¹).mpr
        ⟨⟨q₀, hq₀⟩, by simpa only [inv_inv] using hq_eq⟩
      simpa only [c, inverseCoset_out_inv] using hcos.symm
    exact Subtype.ext (by change rationalNormOneGL (n + 1) K q₀ = _; rw [hqval, hc'_eq])

theorem isFundamentalDomain_mirabolicDomain (μ : Measure (normOneGL (n + 1) K)) :
    IsFundamentalDomain (rationalMirabolicNormOne n K) (mirabolicDomain n K) μ :=
  .mk' (measurableSet_mirabolicDomain n K).nullMeasurableSet mirabolicDomain_unique

/-- Unfolding a nonnegative integral from `mirabolicDomain` to the sum over
`P_{n+1}(K) \ GL_{n+1}(K)` of integrals on `exactDomain Γ`. -/
theorem lintegral_mirabolicDomain_eq_tsum (μ : Measure (normOneGL (n + 1) K))
    [μ.IsHaarMeasure] {f : normOneGL (n + 1) K → ℝ≥0∞} (_hf : Measurable f) :
    (∫⁻ g in mirabolicDomain n K, f g ∂μ) =
      ∑' c : GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K,
        ∫⁻ g in exactDomain (rationalNormOneGL (n + 1) K).range,
          f (rationalNormOneGL (n + 1) K c.out⁻¹ * g) ∂μ := by
  have : Countable (GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K) :=
    countable_gl_quotient (n + 1) K _
  have hmeas (c : GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K) :
      MeasurableSet ((fun g : normOneGL (n + 1) K => rationalNormOneGL (n + 1) K c.out⁻¹ * g) ''
        exactDomain (rationalNormOneGL (n + 1) K).range) :=
    (MeasurableEquiv.mulLeft _).measurableSet_image.mpr (measurableSet_exactDomain _)
  rw [mirabolicDomain, lintegral_iUnion hmeas (pairwise_disjoint_mirabolicDomain_tiles n K) f]
  apply tsum_congr
  intro c
  have hmp : MeasurePreserving (fun g : normOneGL (n + 1) K =>
      rationalNormOneGL (n + 1) K c.out⁻¹ * g) μ μ :=
    measurePreserving_mul_left μ _
  rw [← hmp.setLIntegral_comp_emb (MeasurableEquiv.mulLeft _).measurableEmbedding f _]

/-- Relation between `rowScaleRight` at `lastMatrixRow γ` and translating `g` on the left by `γ`. -/
theorem rowScaleRight_diagVec_lastMatrixRow (t : Idele K) (g : AdelicGL (n + 1) K)
    (γ : GeneralLinearGroup (Fin (n + 1)) K) :
    rowScaleRight t g (diagVec (Fin (n + 1)) K (lastMatrixRow γ)) =
      rowScaleRight t (rationalGL (n + 1) K γ * g) (diagVec (Fin (n + 1)) K (lastMatrixRow 1)) := by
  have h1 := rowScaleRight_rationalGL_mul t γ g (lastMatrixRow 1)
  rw [h1]
  congr 1
  funext j
  change algebraMap K (Adele K) (γ.val (Fin.last n) j) =
    algebraMap K (Adele K) ((lastMatrixRow 1 ᵥ* γ.val) j)
  congr 1
  simp [Matrix.vecMul, dotProduct, lastMatrixRow, Matrix.one_apply]

/-- Scaling by the real split center with modulus `|t| ≤ 1` lowers any adelic height
by at most a factor of `|t|`. -/
private theorem realCenterIdele_mul_height_ge {t : Idele K} (ht : Idele.moduleCharacter t ≤ 1)
    (a : Adele K) :
    let u := Real.log (Idele.moduleCharacter t) / (Module.finrank ℚ K : ℝ)
    Idele.moduleCharacter t * a.height ≤ (Idele.toAdele (realCenterIdele u) * a).height := by
  intro u
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hu_le : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht_pos.le ht) hdeg_pos.le
  have hmod_z : Idele.moduleCharacter (realCenterIdele (K := K) u) = Idele.moduleCharacter t := by
    rw [moduleCharacter_realCenterIdele, div_mul_cancel₀ _ hdeg_pos.ne', Real.exp_log ht_pos]
  rw [← hmod_z, Idele.moduleCharacter_def, Adele.height, Adele.height]
  have hf1 : Function.mulSupport (fun v : Place K =>
      v.moduleCharacter (realCenterIdele (K := K) u v)) |>.Finite :=
    (realCenterIdele (K := K) u).finite_moduleCharacter
  have hf2 : Function.mulSupport (fun v : Place K => max 1 (v.moduleCharacter (a v))) |>.Finite :=
    Adele.finite_height a
  rw [← finprod_mul_distrib hf1 hf2]
  let S : Finset (Place K) := hf1.toFinset ∪ hf2.toFinset
  have hmul_S : (∏ᶠ v : Place K, v.moduleCharacter (realCenterIdele (K := K) u v) *
        max 1 (v.moduleCharacter (a v))) =
      ∏ v ∈ S, v.moduleCharacter (realCenterIdele (K := K) u v) *
        max 1 (v.moduleCharacter (a v)) :=
    finprod_eq_prod_of_mulSupport_subset _ (fun v hv => by
      rw [Finset.mem_coe, Finset.mem_union]; by_contra hc; push Not at hc
      have h1 : v.moduleCharacter (realCenterIdele (K := K) u v) = 1 :=
        not_not.mp (mt hf1.mem_toFinset.mpr hc.1)
      have h2 : max 1 (v.moduleCharacter (a v)) = 1 :=
        not_not.mp (mt hf2.mem_toFinset.mpr hc.2)
      exact hv (by dsimp only; rw [h1, h2, mul_one]))
  have hrhs_S : (∏ᶠ v : Place K, max 1 (v.moduleCharacter ((Idele.toAdele (realCenterIdele (K := K) u) * a) v))) =
      ∏ v ∈ S, max 1 (v.moduleCharacter ((Idele.toAdele (realCenterIdele (K := K) u) * a) v)) :=
    finprod_eq_prod_of_mulSupport_subset _ (fun v hv => by
      rw [Finset.mem_coe, Finset.mem_union]; by_contra hc; push Not at hc
      have h1 : v.moduleCharacter (realCenterIdele (K := K) u v) = 1 :=
        not_not.mp (mt hf1.mem_toFinset.mpr hc.1)
      have h2 : max 1 (v.moduleCharacter (a v)) = 1 :=
        not_not.mp (mt hf2.mem_toFinset.mpr hc.2)
      apply hv
      change max 1 (v.moduleCharacter ((realCenterIdele (K := K) u v : v.Completion) * a v)) = 1
      rw [map_mul, h1, one_mul]; exact h2)
  rw [hmul_S, hrhs_S]
  have hpoint (v : Place K) :
      v.moduleCharacter (realCenterIdele (K := K) u v) * max 1 (v.moduleCharacter (a v)) ≤
      max 1 (v.moduleCharacter ((Idele.toAdele (realCenterIdele (K := K) u) * a) v)) := by
    rw [show (Idele.toAdele (realCenterIdele (K := K) u) * a) v =
      (realCenterIdele (K := K) u v : v.Completion) * a v from rfl, map_mul]
    rcases v with w | w
    · have hr_eq : (Place.inf w).moduleCharacter (realCenterIdele (K := K) u (.inf w)) =
          (Real.exp u) ^ w.mult := by
        have hval : realCenterIdele (K := K) u (.inf w) =
            Units.map (algebraMap ℝ (Place.inf w).Completion).toMonoidHom
              (Units.mk0 (Real.exp u) (Real.exp_ne_zero u)) := by
          unfold realCenterIdele
          change Idele.eval (.inf w) (∏ x : InfinitePlace K, Idele.single (.inf x)
            (Units.map (algebraMap ℝ (Place.inf x).Completion).toMonoidHom
              (Units.mk0 (Real.exp u) (Real.exp_ne_zero u)))) = _
          rw [map_prod, Finset.prod_eq_single w]
          · simp [Idele.eval, Idele.single]
          · intro x _ hxw; simp [Idele.eval, Idele.single, hxw]
          · intro h; exact (h (Finset.mem_univ w)).elim
        rw [hval, Place.moduleCharacter_def, Place.deg_inf]
        change ‖algebraMap ℝ (Place.inf w).Completion (Real.exp u)‖ ^ w.mult = _
        rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
      have hr_le : (Place.inf w).moduleCharacter (realCenterIdele (K := K) u (.inf w)) ≤ 1 := by
        rw [hr_eq]
        exact pow_le_one₀ (Real.exp_pos u).le (Real.exp_le_one_iff.mpr hu_le)
      rw [mul_max_of_nonneg _ _ (Place.moduleCharacter_nonneg _ _)]
      exact max_le (le_trans (mul_one _).le hr_le |>.trans (le_max_left _ _)) (le_max_right _ _)
    · have h1 : realCenterIdele (K := K) u (.fin w) = 1 := by
        unfold realCenterIdele
        change Idele.eval (.fin w) (∏ x : InfinitePlace K, Idele.single (.inf x)
          (Units.map (algebraMap ℝ (Place.inf x).Completion).toMonoidHom
            (Units.mk0 (Real.exp u) (Real.exp_ne_zero u)))) = 1
        rw [map_prod]
        exact Finset.prod_eq_one fun x _ => by simp [Idele.eval, Idele.single]
      change (Place.fin w).moduleCharacter (realCenterIdele (K := K) u (.fin w)) *
          max 1 ((Place.fin w).moduleCharacter (a (.fin w))) ≤
        max 1 ((Place.fin w).moduleCharacter
          ((realCenterIdele (K := K) u (.fin w) : (Place.fin w).Completion)) *
          (Place.fin w).moduleCharacter (a (.fin w)))
      rw [h1, Units.val_one, map_one, one_mul, one_mul]
  induction S using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    exact mul_le_mul (hpoint v) ih
      (Finset.prod_nonneg fun w _ =>
        mul_nonneg (Place.moduleCharacter_nonneg _ _) (le_trans zero_le_one (le_max_left _ _)))
      (le_trans zero_le_one (le_max_left _ _))

/-- Unconditional uniform polynomial majorant for `∑' ξ, ‖Φ (rowScaleRight t g (diagVec ξ))‖`
when `|t|_{𝔸_K} ≤ 1`, complementing `tsum_norm_rowScaleRight_ge_one_le`. -/
theorem tsum_norm_rowScaleRight_le_one_le {Φ : (Fin n → Adele K) → ℂ}
    (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), Idele.moduleCharacter t ≤ 1 →
      (Summable fun ξ : {x : Fin n → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ∧
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ≤
        C * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹ := by
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := schwartzBruhat_rowScaleRight_uniform_height_bound hΦ 3
  obtain ⟨K₀, hK₀_nn, hdecay_bd⟩ := tsum_adele_decay_idele_le K
  refine ⟨C₀ * K₀ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₀_nn n), fun g t ht => ?_⟩
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  let u : ℝ := Real.log (Idele.moduleCharacter t) / (Module.finrank ℚ K : ℝ)
  let z : Idele K := realCenterIdele u
  let t₁ : Idele K := z⁻¹ * t
  have hmod_z : Idele.moduleCharacter z = Idele.moduleCharacter t := by
    dsimp only [z, u]
    rw [moduleCharacter_realCenterIdele, div_mul_cancel₀ _ hdeg_pos.ne', Real.exp_log ht_pos]
  have hmod_t₁ : Idele.moduleCharacter t₁ = 1 := by
    dsimp only [t₁]
    rw [map_mul, map_inv, hmod_z, inv_mul_cancel₀ ht_pos.ne']
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t₁ hmod_t₁.ge
  have hterm_bd (ξ : {x : Fin n → K // x ≠ 0}) :
      ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ ≤
        (C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹) *
          ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).decay := by
    let y : Fin n → Adele K := fun j => Idele.toAdele t * algebraMap K (Adele K) (ξ.1 j)
    have hrow : rowScaleRight t g (diagVec (Fin n) K ξ.1) = rowScaleRight 1 g y := by
      funext j
      change (Idele.toAdele t * (diagVec (Fin n) K ξ.1 ᵥ* g.val) j) =
        (Idele.toAdele (1 : Idele K) * (y ᵥ* g.val) j)
      rw [map_one, one_mul]
      dsimp only [y, diagVec, Matrix.vecMul, dotProduct]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have hbd := hΦ_bd g y
    rw [← hrow] at hbd
    have hprod_lb :
        (Idele.moduleCharacter t) ^ (3 * n) *
          ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3 ≤
        ∏ j : Fin n, (y j).height ^ 3 := by
      calc (Idele.moduleCharacter t) ^ (3 * n) *
            ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3
          = (∏ _j : Fin n, (Idele.moduleCharacter t) ^ 3) *
              ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3 := by
            rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
        _ = ∏ j : Fin n, (Idele.moduleCharacter t *
              (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height) ^ 3 := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro j _; rw [mul_pow]
        _ ≤ ∏ j : Fin n, (y j).height ^ 3 := by
            have hpl (T : Finset (Fin n)) (a b : Fin n → ℝ)
                (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
                ∏ i ∈ T, a i ≤ ∏ i ∈ T, b i := by
              induction T using Finset.induction_on with
              | empty => simp
              | insert x R hx ih =>
                rw [Finset.prod_insert hx, Finset.prod_insert hx]
                exact mul_le_mul (hab x) ih (Finset.prod_nonneg fun i _ => ha i)
                  ((ha x).trans (hab x))
            apply hpl Finset.univ
            · intro j; exact pow_nonneg (mul_nonneg ht_pos.le (Adele.height_pos _).le) 3
            · intro j
              apply pow_le_pow_left₀ (mul_nonneg ht_pos.le (Adele.height_pos _).le)
              have hyt : y j = Idele.toAdele z * (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)) := by
                dsimp only [y, t₁]
                rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]
              rw [hyt]
              exact realCenterIdele_mul_height_ge ht _
    have hH_pos : 0 < ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3 :=
      Finset.prod_pos fun j _ => pow_pos (Adele.height_pos _) 3
    have hmul : (Idele.moduleCharacter t) ^ (3 * n) *
        (∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3) *
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ ≤
        C₀ * (adelicGLHeight g) ^ (3 * n) := by
      calc _ ≤ (∏ j : Fin n, (y j).height ^ 3) *
              ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ :=
            mul_le_mul_of_nonneg_right hprod_lb (norm_nonneg _)
        _ ≤ C₀ * (adelicGLHeight g) ^ (n * 3) := hbd
        _ = C₀ * (adelicGLHeight g) ^ (3 * n) := by rw [mul_comm n 3]
    have hprod_dec :
        (∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).decay) =
          (∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3)⁻¹ := by
      simp_rw [Adele.decay, Finset.prod_inv_distrib]
    rw [hprod_dec]
    have htp : 0 < (Idele.moduleCharacter t) ^ (3 * n) := pow_pos ht_pos _
    calc ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖
        ≤ (C₀ * (adelicGLHeight g) ^ (3 * n)) /
            ((Idele.moduleCharacter t) ^ (3 * n) *
              ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3) :=
          (le_div_iff₀' (mul_pos htp hH_pos)).mpr hmul
      _ = (C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹) *
            (∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).height ^ 3)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
  have hpi_sum : ∀ {k : ℕ} (f : Fin k → K → ℝ), (∀ i x, 0 ≤ f i x) →
      (∀ i, Summable (f i)) → Summable (fun ξ : Fin k → K => ∏ i, f i (ξ i)) := by
    intro k
    induction k with
    | zero => intro _ _ _; exact (hasSum_fintype _).summable
    | succ k ih =>
      intro f hnn hs
      let e : (K × (Fin k → K)) ≃ (Fin (k + 1) → K) :=
        { toFun := fun q i => Fin.cases q.1 q.2 i
          invFun := fun ξ => (ξ 0, fun i => ξ i.succ)
          left_inv := fun ⟨a, b⟩ => by ext <;> simp
          right_inv := fun ξ => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      have hIH := ih (fun i => f i.succ) (fun i x => hnn i.succ x) (fun i => hs i.succ)
      let g : K × (Fin k → K) → ℝ := fun q => f 0 q.1 * ∏ i : Fin k, f i.succ (q.2 i)
      have hf_eq : ((fun ξ : Fin (k + 1) → K => ∏ i, f i (ξ i)) ∘ e) = g := by
        funext ⟨a, b⟩; dsimp only [Function.comp_apply, g, e]
        rw [Fin.prod_univ_succ]
        simp
      have hmul_sum : Summable (fun q : K × (Fin k → K) =>
          f 0 q.1 * ∏ i : Fin k, f i.succ (q.2 i)) :=
        Summable.mul_of_nonneg (f := f 0) (g := fun y : Fin k → K => ∏ i : Fin k, f i.succ (y i))
          (hs 0) hIH (fun x => hnn 0 x) (fun y => Finset.prod_nonneg fun i _ => hnn i.succ (y i))
      have hcomp_sum : Summable ((fun ξ : Fin (k + 1) → K => ∏ i, f i (ξ i)) ∘ e) :=
        hmul_sum.congr fun ⟨a, b⟩ => (congrFun hf_eq (a, b)).symm
      exact e.summable_iff.mp hcomp_sum
  have hsum_prod : Summable (fun ξ : Fin n → K =>
      ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ j)).decay) :=
    hpi_sum (fun _ β => (Idele.toAdele t₁ * algebraMap K (Adele K) β).decay)
      (fun _ _ => Adele.decay_nonneg _) (fun _ => hsum_d)
  have hsum_sub : Summable (fun ξ : {x : Fin n → K // x ≠ 0} =>
      ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).decay) :=
    hsum_prod.comp_injective Subtype.val_injective
  have hc_nn : 0 ≤ C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹ :=
    mul_nonneg (mul_nonneg hC₀_nn (pow_nonneg (adelicGLHeight_pos g).le _))
      (inv_nonneg.mpr (pow_nonneg ht_pos.le _))
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsum_sub.mul_left _), ?_⟩
  calc ∑' ξ : {x : Fin n → K // x ≠ 0}, ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖
      ≤ ∑' ξ : {x : Fin n → K // x ≠ 0},
          (C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹) *
            ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).decay :=
        Summable.tsum_le_tsum hterm_bd
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsum_sub.mul_left _))
          (hsum_sub.mul_left _)
    _ = (C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹) *
          ∑' ξ : {x : Fin n → K // x ≠ 0},
            ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ.1 j)).decay :=
        tsum_mul_left
    _ ≤ (C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹) *
          ∑' ξ : Fin n → K,
            ∏ j : Fin n, (Idele.toAdele t₁ * algebraMap K (Adele K) (ξ j)).decay := by
        refine mul_le_mul_of_nonneg_left ?_ hc_nn
        exact hsum_sub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun _ _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _) (fun _ => le_rfl) hsum_prod
    _ = (C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹) *
          (∑' β : K, (Idele.toAdele t₁ * algebraMap K (Adele K) β).decay) ^ n := by
        congr 1
        have hpi_tsum : ∀ {k : ℕ} (f : Fin k → K → ℝ), (∀ i x, 0 ≤ f i x) →
            (∀ i, Summable (f i)) →
            (∑' ξ : Fin k → K, ∏ i, f i (ξ i)) = ∏ i, ∑' x : K, f i x := by
          intro k
          induction k with
          | zero => intro _ _ _; rw [tsum_fintype]; simp
          | succ k ih =>
            intro f hnn hs
            let e : (K × (Fin k → K)) ≃ (Fin (k + 1) → K) :=
              { toFun := fun q i => Fin.cases q.1 q.2 i
                invFun := fun ξ => (ξ 0, fun i => ξ i.succ)
                left_inv := fun ⟨a, b⟩ => by ext <;> simp
                right_inv := fun ξ => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
            have hsp := hpi_sum f hnn hs
            have hp : Summable (fun c : K × (Fin k → K) => ∏ i : Fin (k + 1), f i (e c i)) :=
              hsp.comp_injective e.injective
            rw [← e.tsum_eq (fun ξ => ∏ i : Fin (k + 1), f i (ξ i))]
            change (∑' c : K × (Fin k → K), ∏ i : Fin (k + 1), f i (e c i)) = _
            rw [hp.tsum_prod]
            have hfn (a : K) : (fun b : Fin k → K => ∏ i : Fin (k + 1), f i (e (a, b) i)) =
                fun b => f 0 a * ∏ i : Fin k, f i.succ (b i) := by
              funext b; dsimp only [e]; rw [Fin.prod_univ_succ]; simp
            simp_rw [hfn, tsum_mul_left, tsum_mul_right,
              ih (fun i => f i.succ) (fun i x => hnn i.succ x) (fun i => hs i.succ),
              Fin.prod_univ_succ]
        have h := hpi_tsum (k := n) (fun _ β => (Idele.toAdele t₁ * algebraMap K (Adele K) β).decay)
          (fun _ _ => Adele.decay_nonneg _) (fun _ => hsum_d)
        simpa [Finset.prod_const, Finset.card_fin] using h
    _ ≤ (C₀ * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹) *
          K₀ ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ hc_nn
        exact pow_le_pow_left₀ (tsum_nonneg fun _ => Adele.decay_nonneg _) htsum_d n
    _ = (C₀ * K₀ ^ n) * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ (3 * n))⁻¹ := by
        ring

private theorem tsum_norm_rowScaleRight_rationalGL_inv (Φ : (Fin n → Adele K) → ℂ)
    (γ : GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) (t : Idele K) :
    (∑' ξ : {x : Fin n → K // x ≠ 0},
      ‖Φ (rowScaleRight t (rationalGL n K γ * g) (diagVec (Fin n) K ξ.1))‖) =
    ∑' ξ : {x : Fin n → K // x ≠ 0},
      ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ := by
  let e : {x : Fin n → K // x ≠ 0} ≃ {x : Fin n → K // x ≠ 0} :=
    { toFun := fun ξ => ⟨ξ.1 ᵥ* γ.val, fun h0 => ξ.2 (by
        have h1 := congrArg (fun v => v ᵥ* (γ⁻¹ : GeneralLinearGroup (Fin n) K).val) h0
        simpa [Matrix.vecMul_vecMul] using h1)⟩
      invFun := fun ξ => ⟨ξ.1 ᵥ* (γ⁻¹ : GeneralLinearGroup (Fin n) K).val, fun h0 => ξ.2 (by
        have h1 := congrArg (fun v => v ᵥ* γ.val) h0
        simpa [Matrix.vecMul_vecMul] using h1)⟩
      left_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul])
      right_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul]) }
  simp_rw [rowScaleRight_rationalGL_mul]
  exact e.tsum_eq fun ξ => ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖

private theorem integrableOn_rapid_mul_height_pow {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    (φ₁ φ₂ : GlobalRapidInput μ) (N : ℕ) :
    IntegrableOn (fun g : normOneGL n K =>
      ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ * (quotientGLHeight g.val) ^ N)
      (exactDomain (rationalNormOneGL n K).range) μ := by
  have h1 := φ₁.height_moments N
  have h2 := φ₂.height_moments N
  have hmeas : AEStronglyMeasurable (fun g : normOneGL n K =>
      ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ * (quotientGLHeight g.val) ^ N)
      (μ.restrict (exactDomain (rationalNormOneGL n K).range)) := by
    exact ((φ₁.continuous_on_norm_one.mul (continuous_star.comp φ₂.continuous_on_norm_one)).norm.measurable.mul
      (measurable_quotientGLHeight_normOne.pow_const N)).aestronglyMeasurable
  refine ((h1.add h2).div_const 2).mono' hmeas (.of_forall fun g => ?_)
  have hh : 0 ≤ (quotientGLHeight g.val) ^ N := pow_nonneg (quotientGLHeight_pos g.val).le N
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hh), norm_mul, Complex.norm_conj]
  have ham : ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ ≤
      (‖φ₁.toFun g.val‖ ^ 2 + ‖φ₂.toFun g.val‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖φ₁.toFun g.val‖ - ‖φ₂.toFun g.val‖)]
  calc ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N
      ≤ ((‖φ₁.toFun g.val‖ ^ 2 + ‖φ₂.toFun g.val‖ ^ 2) / 2) * (quotientGLHeight g.val) ^ N :=
        mul_le_mul_of_nonneg_right ham hh
    _ = (‖φ₁.toFun g.val‖ ^ 2 * (quotientGLHeight g.val) ^ N +
          ‖φ₂.toFun g.val‖ ^ 2 * (quotientGLHeight g.val) ^ N) / 2 := by ring

private theorem lintegral_tsum_majorant_lt_top
    {Φ : (Fin (n + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (n + 1)) K)
    {μ : Measure (normOneGL (n + 1) K)} [μ.IsHaarMeasure]
    (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) {s : ℂ} (hs : 3 < s.re) :
    (∫⁻ g in exactDomain (rationalNormOneGL (n + 1) K).range,
      ∫⁻ t, ∑' ξ : {x : Fin (n + 1) → K // x ≠ 0},
        ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          Φ (rowScaleRight t g.val (diagVec (Fin (n + 1)) K ξ.1)) *
          ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ (((n + 1 : ℕ) : ℂ) * s))‖ₑ
        ∂Idele.classSlice K ∂μ) < ⊤ := by
  let N := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos n
  let ε₁ : ℝ := (N : ℝ) * (s.re - 3)
  have hε₁_pos : 0 < ε₁ := mul_pos hN_pos (sub_pos.mpr hs)
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) * s.re + 1)
  let ε₂ : ℝ := (M : ℝ) - (N : ℝ) * s.re
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; linarith
  obtain ⟨C_le, hC_le_nn, hbd_le⟩ := tsum_norm_rowScaleRight_le_one_le hΦ
  obtain ⟨C_ge, hC_ge_nn, hbd_ge⟩ := tsum_norm_rowScaleRight_ge_one_le hΦ M
  let P := max (3 * N) (N * (M + 3))
  let S_le : Set (Idele K) := {t | Idele.moduleCharacter t ≤ 1}
  let S_ge : Set (Idele K) := {t | 1 ≤ Idele.moduleCharacter t}
  let wt (t : Idele K) : ℝ :=
    C_le * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ ε₁) t +
      C_ge * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε₂)) t
  have hwt_int : Integrable wt (Idele.classSlice K) :=
    ((integrableOn_idele_le_rpow (K := K) zero_lt_one hε₁_pos).const_mul C_le).add
      ((integrableOn_idele_ge_neg_rpow (K := K) zero_lt_one hε₂_pos).const_mul C_ge)
  have hwt_nn (t : Idele K) : 0 ≤ wt t := by
    refine add_nonneg (mul_nonneg hC_le_nn ?_) (mul_nonneg hC_ge_nn ?_)
    · by_cases h : t ∈ S_le
      · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem h]
    · by_cases h : t ∈ S_ge
      · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem h]
  have hinner_bd (g : normOneGL N K) (t : Idele K) :
      (∑' ξ : {x : Fin N → K // x ≠ 0},
        ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1)) *
          ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))‖ₑ) ≤
      ENNReal.ofReal (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
        (quotientGLHeight g.val + 1) ^ P * wt t) := by
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hmod_norm : ‖(ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s)‖ =
        (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) := by
      rw [norm_mul, ω.norm_coe_apply, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      congr 1; simp
    -- Pick a rational representative with height ≤ quotientGLHeight g.val + 1.
    have hinf_exists : ∃ γ : GeneralLinearGroup (Fin N) K,
        adelicGLHeight (rationalGL N K γ * g.val) ≤ quotientGLHeight g.val + 1 := by
      have hlt : quotientGLHeight g.val < quotientGLHeight g.val + 1 := lt_add_one _
      obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨γ, hγ.le⟩
    obtain ⟨γ, hγ⟩ := hinf_exists
    have hH_le (k : ℕ) (hk : k ≤ P) :
        (adelicGLHeight (rationalGL N K γ * g.val)) ^ k ≤ (quotientGLHeight g.val + 1) ^ P := by
      have h1 : 1 ≤ quotientGLHeight g.val + 1 := by linarith [one_le_quotientGLHeight g.val]
      calc (adelicGLHeight (rationalGL N K γ * g.val)) ^ k
          ≤ (quotientGLHeight g.val + 1) ^ k :=
            pow_le_pow_left₀ (adelicGLHeight_pos _).le hγ k
        _ ≤ (quotientGLHeight g.val + 1) ^ P := pow_le_pow_right₀ h1 hk
    have htsum_eq :
        (∑' ξ : {x : Fin N → K // x ≠ 0},
          ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖) =
        ∑' ξ : {x : Fin N → K // x ≠ 0},
          ‖Φ (rowScaleRight t (rationalGL N K γ * g.val) (diagVec (Fin N) K ξ.1))‖ :=
      (tsum_norm_rowScaleRight_rationalGL_inv Φ γ g.val t).symm
    have hsum_θ : Summable (fun ξ : {x : Fin N → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖) ∧
        (∑' ξ : {x : Fin N → K // x ≠ 0},
          ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖) *
            (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) ≤
        (quotientGLHeight g.val + 1) ^ P * wt t := by
      rcases le_total (Idele.moduleCharacter t) 1 with htle | htge
      · obtain ⟨hsγ, hbγ⟩ := hbd_le (rationalGL N K γ * g.val) t htle
        have hs0 : Summable (fun ξ : {x : Fin N → K // x ≠ 0} =>
            ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖) := by
          let e : {x : Fin N → K // x ≠ 0} ≃ {x : Fin N → K // x ≠ 0} :=
            { toFun := fun ξ => ⟨ξ.1 ᵥ* (γ⁻¹ : GeneralLinearGroup (Fin N) K).val, fun h0 => ξ.2 (by
                have h1 := congrArg (fun v => v ᵥ* γ.val) h0
                simpa [Matrix.vecMul_vecMul] using h1)⟩
              invFun := fun ξ => ⟨ξ.1 ᵥ* γ.val, fun h0 => ξ.2 (by
                have h1 := congrArg (fun v => v ᵥ* (γ⁻¹ : GeneralLinearGroup (Fin N) K).val) h0
                simpa [Matrix.vecMul_vecMul] using h1)⟩
              left_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul])
              right_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul]) }
          refine (e.summable_iff.mpr hsγ).congr fun ξ => ?_
          change ‖Φ (rowScaleRight t (rationalGL N K γ * g.val) (diagVec (Fin N) K (ξ.1 ᵥ* (γ⁻¹).val)))‖ = _
          rw [rowScaleRight_rationalGL_mul]
          simp only [Matrix.vecMul_vecMul]
          have hmul1 : (γ⁻¹ : GeneralLinearGroup (Fin N) K).val * γ.val = 1 := by
            change ((γ⁻¹ * γ : GeneralLinearGroup (Fin N) K)).val = 1; simp
          rw [hmul1, Matrix.vecMul_one]
        refine ⟨hs0, ?_⟩
        rw [htsum_eq]
        have hexp : ((Idele.moduleCharacter t) ^ (3 * N))⁻¹ *
            (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) = (Idele.moduleCharacter t) ^ ε₁ := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
          congr 1; dsimp [ε₁]; push_cast; ring
        have h1 : (∑' ξ : {x : Fin N → K // x ≠ 0},
              ‖Φ (rowScaleRight t (rationalGL N K γ * g.val) (diagVec (Fin N) K ξ.1))‖) *
            (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) ≤
          (quotientGLHeight g.val + 1) ^ P * (C_le * (Idele.moduleCharacter t) ^ ε₁) := by
          calc _ ≤ C_le * (adelicGLHeight (rationalGL N K γ * g.val)) ^ (3 * N) *
                (((Idele.moduleCharacter t) ^ (3 * N))⁻¹ *
                  (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re)) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hbγ (Real.rpow_nonneg ht_pos.le _)
            _ = (adelicGLHeight (rationalGL N K γ * g.val)) ^ (3 * N) *
                  (C_le * (Idele.moduleCharacter t) ^ ε₁) := by rw [hexp]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hH_le (3 * N) (le_max_left _ _))
                  (mul_nonneg hC_le_nn (Real.rpow_nonneg ht_pos.le _))
        have h2_nn : 0 ≤ C_ge * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε₂)) t := by
          by_cases h : t ∈ S_ge
          · rw [Set.indicator_of_mem h]
            exact mul_nonneg hC_ge_nn (Real.rpow_nonneg ht_pos.le _)
          · rw [Set.indicator_of_notMem h, mul_zero]
        have hmem : t ∈ S_le := htle
        dsimp [wt]
        rw [Set.indicator_of_mem hmem]
        exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h2_nn)
          (pow_nonneg (by linarith [one_le_quotientGLHeight g.val]) P))
      · obtain ⟨hsγ, hbγ⟩ := hbd_ge (rationalGL N K γ * g.val) t htge
        have hs0 : Summable (fun ξ : {x : Fin N → K // x ≠ 0} =>
            ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖) := by
          let e : {x : Fin N → K // x ≠ 0} ≃ {x : Fin N → K // x ≠ 0} :=
            { toFun := fun ξ => ⟨ξ.1 ᵥ* (γ⁻¹ : GeneralLinearGroup (Fin N) K).val, fun h0 => ξ.2 (by
                have h1 := congrArg (fun v => v ᵥ* γ.val) h0
                simpa [Matrix.vecMul_vecMul] using h1)⟩
              invFun := fun ξ => ⟨ξ.1 ᵥ* γ.val, fun h0 => ξ.2 (by
                have h1 := congrArg (fun v => v ᵥ* (γ⁻¹ : GeneralLinearGroup (Fin N) K).val) h0
                simpa [Matrix.vecMul_vecMul] using h1)⟩
              left_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul])
              right_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul]) }
          refine (e.summable_iff.mpr hsγ).congr fun ξ => ?_
          change ‖Φ (rowScaleRight t (rationalGL N K γ * g.val) (diagVec (Fin N) K (ξ.1 ᵥ* (γ⁻¹).val)))‖ = _
          rw [rowScaleRight_rationalGL_mul]
          rw [Matrix.vecMul_vecMul]
          have hmul1 : (γ⁻¹ : GeneralLinearGroup (Fin N) K).val * γ.val = 1 := by
            change ((γ⁻¹ * γ : GeneralLinearGroup (Fin N) K)).val = 1; simp
          rw [hmul1, Matrix.vecMul_one]
        refine ⟨hs0, ?_⟩
        rw [htsum_eq]
        have hexp : ((Idele.moduleCharacter t) ^ M)⁻¹ *
            (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) = (Idele.moduleCharacter t) ^ (-ε₂) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
          congr 1; dsimp [ε₂]; ring
        have h1 : (∑' ξ : {x : Fin N → K // x ≠ 0},
              ‖Φ (rowScaleRight t (rationalGL N K γ * g.val) (diagVec (Fin N) K ξ.1))‖) *
            (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) ≤
          (quotientGLHeight g.val + 1) ^ P * (C_ge * (Idele.moduleCharacter t) ^ (-ε₂)) := by
          calc _ ≤ C_ge * (adelicGLHeight (rationalGL N K γ * g.val)) ^ (N * (M + 3)) *
                (((Idele.moduleCharacter t) ^ M)⁻¹ *
                  (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re)) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hbγ (Real.rpow_nonneg ht_pos.le _)
            _ = (adelicGLHeight (rationalGL N K γ * g.val)) ^ (N * (M + 3)) *
                  (C_ge * (Idele.moduleCharacter t) ^ (-ε₂)) := by rw [hexp]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hH_le (N * (M + 3)) (le_max_right _ _))
                  (mul_nonneg hC_ge_nn (Real.rpow_nonneg ht_pos.le _))
        have h1_nn : 0 ≤ C_le * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ ε₁) t := by
          by_cases h : t ∈ S_le
          · rw [Set.indicator_of_mem h]
            exact mul_nonneg hC_le_nn (Real.rpow_nonneg ht_pos.le _)
          · rw [Set.indicator_of_notMem h, mul_zero]
        have hmem : t ∈ S_ge := htge
        dsimp [wt]
        rw [Set.indicator_of_mem hmem]
        exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h1_nn)
          (pow_nonneg (by linarith [one_le_quotientGLHeight g.val]) P))
    have hfactor (ξ : {x : Fin N → K // x ≠ 0}) :
        ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1)) *
          ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))‖ₑ =
        ENNReal.ofReal (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
          (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) *
          ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖) := by
      rw [← ofReal_norm, norm_mul, norm_mul, hmod_norm]
      congr 1; ring
    simp_rw [hfactor]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_θ.1.mul_left _),
      tsum_mul_left]
    apply ENNReal.ofReal_le_ofReal
    calc ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
          (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re) *
          ∑' ξ : {x : Fin N → K // x ≠ 0},
            ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖
        = ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
            ((∑' ξ : {x : Fin N → K // x ≠ 0},
              ‖Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1))‖) *
              (Idele.moduleCharacter t) ^ ((N : ℝ) * s.re)) := by ring
      _ ≤ ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
            ((quotientGLHeight g.val + 1) ^ P * wt t) :=
          mul_le_mul_of_nonneg_left hsum_θ.2 (norm_nonneg _)
      _ = _ := by ring
  have hwt_lt : (∫⁻ t, ENNReal.ofReal (wt t) ∂Idele.classSlice K) < ⊤ := by
    have := hwt_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hwt_nn)] at this
    exact this
  have hφ_int : IntegrableOn (fun g : normOneGL N K =>
      ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ * (quotientGLHeight g.val + 1) ^ P)
      (exactDomain (rationalNormOneGL N K).range) μ := by
    have h0 := integrableOn_rapid_mul_height_pow φ₁ φ₂ 0
    have hP := integrableOn_rapid_mul_height_pow φ₁ φ₂ P
    have hmeas : AEStronglyMeasurable (fun g : normOneGL N K =>
        ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ * (quotientGLHeight g.val + 1) ^ P)
        (μ.restrict (exactDomain (rationalNormOneGL N K).range)) :=
      ((φ₁.continuous_on_norm_one.mul (continuous_star.comp φ₂.continuous_on_norm_one)).norm.measurable.mul
        ((measurable_quotientGLHeight_normOne.add measurable_const).pow_const P)).aestronglyMeasurable
    refine (hP.const_mul ((2 : ℝ) ^ P)).mono' hmeas (.of_forall fun g => ?_)
    have h1 : 1 ≤ quotientGLHeight g.val := one_le_quotientGLHeight g.val
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) P))]
    calc ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ * (quotientGLHeight g.val + 1) ^ P
        ≤ ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ * (2 * quotientGLHeight g.val) ^ P :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) P) (norm_nonneg _)
      _ = (2 : ℝ) ^ P * (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
            (quotientGLHeight g.val) ^ P) := by rw [mul_pow]; ring
  have hφ_lt : (∫⁻ g in exactDomain (rationalNormOneGL N K).range,
      ENNReal.ofReal (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
        (quotientGLHeight g.val + 1) ^ P) ∂μ) < ⊤ := by
    have := hφ_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun g =>
      mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [one_le_quotientGLHeight g.val]) P))] at this
    exact this
  calc (∫⁻ g in exactDomain (rationalNormOneGL N K).range,
        ∫⁻ t, ∑' ξ : {x : Fin N → K // x ≠ 0},
          ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
            Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1)) *
            ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))‖ₑ
          ∂Idele.classSlice K ∂μ)
      ≤ ∫⁻ g in exactDomain (rationalNormOneGL N K).range,
          ∫⁻ t, ENNReal.ofReal (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
            (quotientGLHeight g.val + 1) ^ P * wt t) ∂Idele.classSlice K ∂μ :=
        lintegral_mono fun g => lintegral_mono fun t => hinner_bd g t
    _ = (∫⁻ g in exactDomain (rationalNormOneGL N K).range,
          ENNReal.ofReal (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
            (quotientGLHeight g.val + 1) ^ P) ∂μ) *
        (∫⁻ t, ENNReal.ofReal (wt t) ∂Idele.classSlice K) := by
        have hstep (g : normOneGL N K) :
            (∫⁻ t, ENNReal.ofReal (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
              (quotientGLHeight g.val + 1) ^ P * wt t) ∂Idele.classSlice K) =
            ENNReal.ofReal (‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
              (quotientGLHeight g.val + 1) ^ P) *
            ∫⁻ t, ENNReal.ofReal (wt t) ∂Idele.classSlice K := by
          have hc_nn : 0 ≤ ‖φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)‖ *
              (quotientGLHeight g.val + 1) ^ P :=
            mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [one_le_quotientGLHeight g.val]) P)
          conv_lhs => arg 2; ext t; rw [ENNReal.ofReal_mul hc_nn]
          exact lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)
        simp_rw [hstep]
        exact lintegral_mul_const' _ _ hwt_lt.ne
    _ < ⊤ := ENNReal.mul_lt_top hφ_lt hwt_lt

private theorem mirabolic_tsum_lintegral_lt_top {N : ℕ}
    {C : Type*} [Countable C]
    {μ : Measure (normOneGL N K)}
    (f : C → normOneGL N K → ℝ≥0∞)
    (hf : ∀ c, Measurable (f c))
    (hfin : (∫⁻ g, ∑' c : C, f c g ∂μ) < ⊤) :
    (∑' c : C, ∫⁻ g, f c g ∂μ) < ⊤ := by
  rwa [← MeasureTheory.lintegral_tsum (fun c => (hf c).aemeasurable)]

/-- Almost-everywhere integrability of the folded mirabolic integrand on
`mirabolicDomain n K` for `3 < s.re`, extracted from the absolute majorant
`lintegral_tsum_majorant_lt_top` (the threshold `3 < s.re` comes from the
`|t|^{-3n}` bound rather than the natural `1 < s.re` range). -/
theorem mirabolicDomain_integrable_ae
    {Φ : (Fin (n + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (n + 1)) K)
    {μ : Measure (normOneGL (n + 1) K)} [μ.IsHaarMeasure]
    (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) {s : ℂ} (hs : 3 < s.re) :
    ∀ᵐ t ∂Idele.classSlice K,
      IntegrableOn (fun g : normOneGL (n + 1) K =>
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          Φ (rowScaleRight t g.val (diagVec (Fin (n + 1)) K (lastMatrixRow 1))))
        (mirabolicDomain n K) μ := by
  let N := n + 1
  let e₀ : Fin N → Adele K := diagVec (Fin N) K (lastMatrixRow 1)
  let eC := mirabolicCosetEquivNonzeroRow n K
  let F (g : normOneGL N K) (t : Idele K) : ℂ :=
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      Φ (rowScaleRight t g.val e₀) *
      ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))
  let Γ := (rationalNormOneGL N K).range
  let D := exactDomain Γ
  let C := GeneralLinearGroup (Fin N) K ⧸ mirabolicSubgroup N K
  let : MeasurableSpace C := ⊤
  have : DiscreteMeasurableSpace C := ⟨fun _ => trivial⟩
  have : Countable C := countable_gl_quotient N K _
  have hΦ_cont : Continuous Φ := by
    induction hΦ using Submodule.span_induction with
    | mem _ hf => obtain ⟨T, rfl⟩ := hf; exact T.continuous
    | zero => exact continuous_zero
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul c _ _ ha => exact continuous_const.mul ha
  have hF_meas : ∀ c : C, Measurable (fun p : normOneGL N K × Idele K =>
      F (rationalNormOneGL N K c.out⁻¹ * p.1) p.2) := by
    intro c
    have hφ : Measurable (fun p : normOneGL N K × Idele K =>
        φ₁.toFun (rationalNormOneGL N K c.out⁻¹ * p.1).val *
          starRingEnd ℂ (φ₂.toFun (rationalNormOneGL N K c.out⁻¹ * p.1).val)) := by
      have hmul : Continuous (fun p : normOneGL N K × Idele K =>
          rationalNormOneGL N K c.out⁻¹ * p.1) := continuous_const.mul continuous_fst
      exact ((φ₁.continuous_on_norm_one.comp hmul).mul
        (continuous_star.comp (φ₂.continuous_on_norm_one.comp hmul))).measurable
    have hrow_cont : Continuous (fun p : normOneGL N K × Idele K =>
        rowScaleRight p.2 (rationalNormOneGL N K c.out⁻¹ * p.1).val e₀) := by
      refine continuous_pi fun j => ?_
      change Continuous (fun p : normOneGL N K × Idele K =>
        Idele.toAdele p.2 * (e₀ ᵥ* (rationalNormOneGL N K c.out⁻¹ * p.1).val.val) j)
      refine (Idele.continuous_toAdele.comp continuous_snd).mul ?_
      have hM : Continuous (fun p : normOneGL N K × Idele K =>
          ((rationalNormOneGL N K c.out⁻¹ * p.1).val.val : Matrix (Fin N) (Fin N) (Adele K))) :=
        (Units.continuous_val (M := Matrix (Fin N) (Fin N) (Adele K))).comp
          (continuous_subtype_val.comp (continuous_const.mul continuous_fst))
      change Continuous (fun p : normOneGL N K × Idele K =>
        ∑ i : Fin N, e₀ i * (rationalNormOneGL N K c.out⁻¹ * p.1).val.val i j)
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hM))
    have htwist : Measurable (fun p : normOneGL N K × Idele K =>
        (ω p.2 : ℂ) * (Idele.moduleCharacter p.2 : ℂ) ^ ((N : ℂ) * s)) :=
      (ω.continuous_zetaTwist ((N : ℂ) * s)).measurable.comp measurable_snd
    exact (hφ.mul (hΦ_cont.comp hrow_cont).measurable).mul htwist
  have hF_norm_eq (g : normOneGL N K) (t : Idele K) (c : C) :
      ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ =
      ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        Φ (rowScaleRight t g.val (diagVec (Fin N) K (eC c).val)) *
        ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))‖ₑ := by
    congr 1
    dsimp only [F]
    rw [show (rationalNormOneGL N K c.out⁻¹ * g).val = rationalGL N K c.out⁻¹ * g.val from rfl,
      φ₁.automorphic_left c.out⁻¹ g.val, φ₂.automorphic_left c.out⁻¹ g.val,
      show (eC c).val = lastMatrixRow c.out⁻¹ from by
        simpa [eC, inverseCoset_out_inv] using mirabolicCosetEquivNonzeroRow_apply c.out⁻¹,
      rowScaleRight_diagVec_lastMatrixRow t g.val c.out⁻¹]
  let ν := μ.restrict D
  let σ := Idele.classSlice K
  let G (q : normOneGL N K × Idele K) : ℝ≥0∞ :=
    ∑' c : C, ‖F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2‖ₑ
  have hG_meas : Measurable G := Measurable.tsum fun c => (hF_meas c).enorm
  have hfin : (∫⁻ g in D, ∫⁻ t, ∑' c : C, ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ
      ∂σ ∂μ) < ⊤ := by
    have h := lintegral_tsum_majorant_lt_top hΦ ω φ₁ φ₂ hs
    refine lt_of_eq_of_lt ?_ h
    apply lintegral_congr; intro g
    apply lintegral_congr; intro t
    simp_rw [hF_norm_eq g t]
    exact eC.tsum_eq fun ξ =>
      ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1)) *
        ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))‖ₑ
  have hlt_t : (∫⁻ t, ∫⁻ g, G (g, t) ∂ν ∂σ) < ⊤ := by
    rw [← lintegral_prod_symm G hG_meas.aemeasurable, lintegral_prod G hG_meas.aemeasurable]
    exact hfin
  filter_upwards [ae_lt_top (hG_meas.lintegral_prod_left') hlt_t.ne] with t ht
  have hInt_F : IntegrableOn (fun g : normOneGL N K => F g t) (mirabolicDomain n K) μ := by
    have hmeas_g : Measurable (fun g : normOneGL N K => F g t) := by
      have hφ : Continuous (fun g : normOneGL N K =>
          φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) :=
        φ₁.continuous_on_norm_one.mul (continuous_star.comp φ₂.continuous_on_norm_one)
      have hrow : Continuous (fun g : normOneGL N K => rowScaleRight t g.val e₀) := by
        refine continuous_pi fun j => continuous_const.mul ?_
        have hM : Continuous (fun g : normOneGL N K => (g.val.val : Matrix (Fin N) (Fin N) (Adele K))) :=
          (Units.continuous_val (M := Matrix (Fin N) (Fin N) (Adele K))).comp continuous_subtype_val
        change Continuous (fun g : normOneGL N K => ∑ i : Fin N, e₀ i * g.val.val i j)
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hM))
      exact (hφ.mul (hΦ_cont.comp hrow)).measurable.mul measurable_const
    refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_mirabolicDomain_eq_tsum μ hmeas_g.enorm]
    exact mirabolic_tsum_lintegral_lt_top (μ := ν)
      (f := fun (c : C) g => ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ)
      (fun c => (hmeas_g.comp (continuous_const.mul continuous_id).measurable).enorm)
      ht
  let tw : ℂ := (ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s)
  have htw_ne : tw ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast ω.ne_zero t) ?_
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by
      exact_mod_cast (Idele.moduleCharacter_pos t).ne'))
  have heq : (fun g : normOneGL N K =>
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          Φ (rowScaleRight t g.val e₀)) =
      fun g => F g t * tw⁻¹ := by
    funext g
    change _ = (_ * tw) * tw⁻¹
    exact (mul_inv_cancel_right₀ htw_ne _).symm
  rw [heq]
  exact hInt_F.mul_const tw⁻¹

/-- **All-rank global Rankin–Selberg mirabolic unfolding** (Jacquet–Shalika 1981, I, §4.4):
for every rank `n + 1 ≥ 1`, every Schwartz–Bruhat vector test `Φ`, every Hecke character `ω`,
every pair of rapid-input automorphic functions `φ₁, φ₂`, and every `s : ℂ` with `3 < s.re`,
the global pairing unfolds unconditionally to `P_{n+1}(K) \ GL_{n+1}^1(𝔸_K) × (K^× \ 𝔸_K^×)`.
The threshold `3 < s.re` comes from the crude `|t|^{-3n}` majorant in
`tsum_norm_rowScaleRight_le_one_le`, not from the natural convergence range `1 < s.re`. -/
theorem globalRankinSelberg_mirabolic_unfolding
    {Φ : (Fin (n + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (n + 1)) K)
    {μ : Measure (normOneGL (n + 1) K)} [μ.IsHaarMeasure]
    (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) {s : ℂ} (hs : 3 < s.re) :
    globalRankinSelberg Φ ω φ₁ φ₂ s =
      ∫ t, (∫ g in mirabolicDomain n K,
          (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
            Φ (rowScaleRight t g.val (diagVec (Fin (n + 1)) K (lastMatrixRow 1)))
          ∂μ) * ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ (((n + 1 : ℕ) : ℂ) * s))
        ∂Idele.classSlice K := by
  let N := n + 1
  let e₀ : Fin N → Adele K := diagVec (Fin N) K (lastMatrixRow 1)
  let eC := mirabolicCosetEquivNonzeroRow n K
  let F (g : normOneGL N K) (t : Idele K) : ℂ :=
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      Φ (rowScaleRight t g.val e₀) *
      ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))
  let Γ := (rationalNormOneGL N K).range
  let D := exactDomain Γ
  let C := GeneralLinearGroup (Fin N) K ⧸ mirabolicSubgroup N K
  let : MeasurableSpace C := ⊤
  have : DiscreteMeasurableSpace C := ⟨fun _ => trivial⟩
  have : Countable C := countable_gl_quotient N K _
  have hs1 : 1 < s.re := by linarith
  have hs_ne : ω = 1 → s ≠ 0 ∧ s ≠ 1 := by
    intro _; constructor <;> rintro rfl <;> norm_num at hs1
  have hΦ_cont : Continuous Φ := by
    induction hΦ using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨T, rfl⟩ := hf
      exact T.continuous
    | zero => exact continuous_zero
    | add _ _ _ _ hf hg => exact hf.add hg
    | smul a _ _ hf => exact continuous_const.mul hf
  have hF_meas (c : C) : Measurable (Function.uncurry fun (g : normOneGL N K) (t : Idele K) =>
      F (rationalNormOneGL N K c.out⁻¹ * g) t) := by
    have hφ : Measurable (fun p : normOneGL N K × Idele K =>
        φ₁.toFun (rationalNormOneGL N K c.out⁻¹ * p.1).val *
          starRingEnd ℂ (φ₂.toFun (rationalNormOneGL N K c.out⁻¹ * p.1).val)) :=
      ((φ₁.continuous_on_norm_one.comp (continuous_const.mul continuous_fst)).mul
        (continuous_star.comp (φ₂.continuous_on_norm_one.comp (continuous_const.mul continuous_fst)))).measurable
    have hrow_cont : Continuous (fun p : normOneGL N K × Idele K =>
        rowScaleRight p.2 (rationalNormOneGL N K c.out⁻¹ * p.1).val e₀) := by
      refine continuous_pi fun j => ?_
      change Continuous (fun p : normOneGL N K × Idele K =>
        Idele.toAdele p.2 * (e₀ ᵥ* (rationalNormOneGL N K c.out⁻¹ * p.1).val.val) j)
      refine (Idele.continuous_toAdele.comp continuous_snd).mul ?_
      have hM : Continuous (fun p : normOneGL N K × Idele K =>
          ((rationalNormOneGL N K c.out⁻¹ * p.1).val.val : Matrix (Fin N) (Fin N) (Adele K))) :=
        (Units.continuous_val (M := Matrix (Fin N) (Fin N) (Adele K))).comp
          (continuous_subtype_val.comp (continuous_const.mul continuous_fst))
      change Continuous (fun p : normOneGL N K × Idele K =>
        ∑ i : Fin N, e₀ i * (rationalNormOneGL N K c.out⁻¹ * p.1).val.val i j)
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hM))
    have htwist : Measurable (fun p : normOneGL N K × Idele K =>
        (ω p.2 : ℂ) * (Idele.moduleCharacter p.2 : ℂ) ^ ((N : ℂ) * s)) :=
      (ω.continuous_zetaTwist ((N : ℂ) * s)).measurable.comp measurable_snd
    exact (hφ.mul (hΦ_cont.comp hrow_cont).measurable).mul htwist
  have hF_norm_eq (g : normOneGL N K) (t : Idele K) (c : C) :
      ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ =
      ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        Φ (rowScaleRight t g.val (diagVec (Fin N) K (eC c).val)) *
        ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))‖ₑ := by
    congr 1
    dsimp only [F]
    rw [show (rationalNormOneGL N K c.out⁻¹ * g).val = rationalGL N K c.out⁻¹ * g.val from rfl,
      φ₁.automorphic_left c.out⁻¹ g.val, φ₂.automorphic_left c.out⁻¹ g.val,
      show (eC c).val = lastMatrixRow c.out⁻¹ from by
        simpa [eC, inverseCoset_out_inv] using mirabolicCosetEquivNonzeroRow_apply c.out⁻¹,
      rowScaleRight_diagVec_lastMatrixRow t g.val c.out⁻¹]
  have hfin : (∫⁻ g in D, ∫⁻ t, ∑' c : C, ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ
      ∂Idele.classSlice K ∂μ) < ⊤ := by
    have h := lintegral_tsum_majorant_lt_top hΦ ω φ₁ φ₂ hs
    refine lt_of_eq_of_lt ?_ h
    apply lintegral_congr; intro g
    apply lintegral_congr; intro t
    simp_rw [hF_norm_eq g t]
    exact eC.tsum_eq fun ξ =>
      ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        Φ (rowScaleRight t g.val (diagVec (Fin N) K ξ.1)) *
        ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((N : ℂ) * s))‖ₑ
  -- Step 1: Rewrite LHS as `∫ g in D, ∫ t, ∑' c, F (γ_c g) t`.
  rw [globalRankinSelberg_eq_integral_mirabolicEisenstein (Nat.succ_pos n) hΦ ω φ₁ φ₂ hs_ne]
  have hL_eq :
      (∫ g in D, (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        mirabolicEisenstein Φ ω g.val s ∂μ) =
      ∫ g in D, ∫ t, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂Idele.classSlice K ∂μ := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun g => ?_
    dsimp only
    rw [mirabolicEisenstein_eq_on_re_gt_one (Nat.succ_pos n) hΦ ω g.val hs1,
      show determinantModulus N K g.val = 1 from g.property, Complex.ofReal_one,
      Complex.one_cpow, one_mul]
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    unfold Thesis.Tate.twist
    have hθ : mirabolicTheta Φ g.val t =
        ∑' c : C, Φ (rowScaleRight t (rationalNormOneGL N K c.out⁻¹ * g).val e₀) := by
      unfold mirabolicTheta
      rw [← eC.tsum_eq]
      apply tsum_congr
      intro c
      have hrow : (eC c).val = lastMatrixRow c.out⁻¹ := by
        simpa [eC, inverseCoset_out_inv] using mirabolicCosetEquivNonzeroRow_apply c.out⁻¹
      rw [hrow, rowScaleRight_diagVec_lastMatrixRow]
      rfl
    dsimp only
    rw [hθ, ← tsum_mul_right, ← tsum_mul_left]
    apply tsum_congr
    intro c
    dsimp only [F]
    rw [show (rationalNormOneGL N K c.out⁻¹ * g).val = rationalGL N K c.out⁻¹ * g.val from rfl,
      φ₁.automorphic_left c.out⁻¹ g.val, φ₂.automorphic_left c.out⁻¹ g.val,
      CFT.Hecke.zetaTwist_apply, show (n.succ : ℂ) = (N : ℂ) from rfl]
    ring
  rw [hL_eq]
  -- Step 2: Swap `∫ g`, `∫ t`, and `∑' c` using Tonelli/Fubini on the finite triple integral.
  let ν := μ.restrict D
  let σ := Idele.classSlice K
  have hcount_eq {f : C → ℂ} (hf : Integrable f Measure.count) :
      ∫ c : C, f c ∂Measure.count = ∑' c : C, f c := by
    rw [integral_countable hf]
    simp [Measure.real]
  let G (q : normOneGL N K × Idele K) : ℝ≥0∞ :=
    ∑' c : C, ‖F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2‖ₑ
  have hG_meas : Measurable G := Measurable.tsum fun c => (hF_meas c).enorm
  have hsum_int : Integrable (fun p : (normOneGL N K × Idele K) × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1.1) p.1.2) ((ν.prod σ).prod Measure.count) := by
    refine ⟨?_, ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      have hpair : ∀ c : C, Measurable (fun q : normOneGL N K × Idele K =>
          F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2) := hF_meas
      intro s hs'
      have : ((fun p : (normOneGL N K × Idele K) × C =>
          F (rationalNormOneGL N K p.2.out⁻¹ * p.1.1) p.1.2) ⁻¹' s) =
          ⋃ c : C, ((fun q => F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2) ⁻¹' s) ×ˢ {c} := by
        ext ⟨q, c⟩; simp
      rw [this]
      exact MeasurableSet.iUnion fun c => (hpair c hs').prod (measurableSet_singleton c)
    · rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ (by
        refine Measurable.aemeasurable ?_
        intro s hs'
        have : ((fun p : (normOneGL N K × Idele K) × C =>
            ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1.1) p.1.2‖ₑ) ⁻¹' s) =
            ⋃ c : C, ((fun q => ‖F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2‖ₑ) ⁻¹' s) ×ˢ {c} := by
          ext ⟨q, c⟩; simp
        rw [this]
        exact MeasurableSet.iUnion fun c => ((hF_meas c).enorm hs').prod (measurableSet_singleton c))]
      simp_rw [lintegral_count]
      change (∫⁻ q, G q ∂ν.prod σ) < ⊤
      rw [lintegral_prod G hG_meas.aemeasurable]
      exact hfin
  -- Swap `((ν.prod σ).prod count)` -> `σ.prod (count.prod ν)`
  have h1 : (∫ g, ∫ t, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂σ ∂ν) =
      ∫ t, ∫ g, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν ∂σ := by
    have hprod_int : Integrable (fun q : normOneGL N K × Idele K =>
        ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2) (ν.prod σ) := by
      refine hsum_int.integral_prod_left.congr ?_
      filter_upwards [hsum_int.prod_right_ae] with q hq
      exact hcount_eq hq
    have h1a := (integral_prod _ hprod_int).symm
    have h1b := (integral_prod_symm _ hprod_int)
    exact h1a.trans h1b
  rw [h1]
  -- Swap `∫ g, ∑' c` -> `∑' c, ∫ g` for a.e. `t`, then fold over `mirabolicDomain n K`.
  have hae_t : ∀ᵐ t ∂σ, Integrable (fun p : normOneGL N K × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) (ν.prod Measure.count) := by
    have hlt_t : (∫⁻ t, ∫⁻ g, G (g, t) ∂ν ∂σ) < ⊤ := by
      rw [← lintegral_prod_symm G hG_meas.aemeasurable, lintegral_prod G hG_meas.aemeasurable]
      exact hfin
    filter_upwards [ae_lt_top (hG_meas.lintegral_prod_left') hlt_t.ne] with t ht
    refine ⟨?_, ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      intro s hs'
      have : ((fun p : normOneGL N K × C =>
          F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) ⁻¹' s) =
          ⋃ c : C, ((fun g => F (rationalNormOneGL N K c.out⁻¹ * g) t) ⁻¹' s) ×ˢ {c} := by
        ext ⟨g, c⟩; simp
      rw [this]
      exact MeasurableSet.iUnion fun c =>
        (((hF_meas c).comp (measurable_id.prodMk measurable_const)) hs').prod (measurableSet_singleton c)
    · rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ (Measurable.aemeasurable (by
        intro s hs'
        have : ((fun p : normOneGL N K × C =>
            ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t‖ₑ) ⁻¹' s) =
            ⋃ c : C, ((fun g => ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ) ⁻¹' s) ×ˢ {c} := by
          ext ⟨g, c⟩; simp
        rw [this]
        exact MeasurableSet.iUnion fun c =>
          (((hF_meas c).comp (measurable_id.prodMk measurable_const)).enorm hs').prod
            (measurableSet_singleton c)))]
      simpa only [lintegral_count] using ht
  apply integral_congr_ae
  filter_upwards [hae_t] with t ht
  have hswap_c : (∫ g, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν) =
      ∑' c : C, ∫ g, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν := by
    have hL := integral_prod (fun p : normOneGL N K × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) ht
    have hR := integral_prod_symm (fun p : normOneGL N K × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) ht
    have hL' : (∫ g, ∫ c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂Measure.count ∂ν) =
        ∫ g, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ht.prod_right_ae] with g hg
      exact hcount_eq hg
    have hR' : (∫ c : C, ∫ g, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν ∂Measure.count) =
        ∑' c : C, ∫ g, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν :=
      hcount_eq ht.integral_prod_right
    exact hL'.symm.trans ((hL.symm.trans hR).trans hR')
  rw [hswap_c]
  have hInt_dom : IntegrableOn (fun g : normOneGL N K => F g t) (mirabolicDomain n K) μ := by
    have hmeas_g : Measurable (fun g : normOneGL N K => F g t) := by
      have hφ : Continuous (fun g : normOneGL N K =>
          φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) :=
        φ₁.continuous_on_norm_one.mul (continuous_star.comp φ₂.continuous_on_norm_one)
      have hrow : Continuous (fun g : normOneGL N K => rowScaleRight t g.val e₀) := by
        refine continuous_pi fun j => continuous_const.mul ?_
        have hM : Continuous (fun g : normOneGL N K => (g.val.val : Matrix (Fin N) (Fin N) (Adele K))) :=
          (Units.continuous_val (M := Matrix (Fin N) (Fin N) (Adele K))).comp continuous_subtype_val
        change Continuous (fun g : normOneGL N K => ∑ i : Fin N, e₀ i * g.val.val i j)
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hM))
      exact (hφ.mul (hΦ_cont.comp hrow)).measurable.mul measurable_const
    refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_mirabolicDomain_eq_tsum μ hmeas_g.enorm]
    have hmeas_Ft : Measurable (fun p : normOneGL N K × C =>
        ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t‖ₑ) := by
      intro s hs'
      have heq_pre : ((fun p : normOneGL N K × C =>
          ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t‖ₑ) ⁻¹' s) =
          ⋃ c : C, ((fun g => ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ) ⁻¹' s) ×ˢ {c} := by
        ext ⟨g, c⟩; simp
      rw [heq_pre]
      exact MeasurableSet.iUnion fun c =>
        (((hF_meas c).comp (measurable_id.prodMk measurable_const)).enorm hs').prod
          (measurableSet_singleton c)
    have h := ht.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hmeas_Ft.aemeasurable] at h
    simpa only [lintegral_count] using h
  have hfold : (∑' c : C, ∫ g in D, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂μ) =
      ∫ g in mirabolicDomain n K, F g t ∂μ := by
    have hmeas (c : C) :
        MeasurableSet ((fun g : normOneGL N K => rationalNormOneGL N K c.out⁻¹ * g) '' D) :=
      (MeasurableEquiv.mulLeft _).measurableSet_image.mpr (measurableSet_exactDomain _)
    rw [mirabolicDomain, integral_iUnion hmeas (pairwise_disjoint_mirabolicDomain_tiles n K) hInt_dom]
    apply tsum_congr
    intro c
    let γ : normOneGL N K := rationalNormOneGL N K c.out⁻¹
    have hmp : MeasurePreserving (fun g : normOneGL N K => γ * g) μ μ :=
      measurePreserving_mul_left μ γ
    have hemb := (MeasurableEquiv.mulLeft γ).measurableEmbedding
    rw [← integral_indicator (measurableSet_exactDomain _),
      ← integral_indicator (hmeas c),
      ← hmp.integral_comp hemb (((fun g => γ * g) '' D).indicator (fun g => F g t))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    by_cases hg : g ∈ D
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (Set.mem_image_of_mem (fun g => γ * g) hg)]
    · have hni : γ * g ∉ (fun g => γ * g) '' D := by
        rintro ⟨g', hg', heq⟩
        exact hg ((mul_left_cancel heq) ▸ hg')
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hni]
  rw [hfold]
  dsimp only [F]
  exact integral_mul_const _ _

end MirabolicUnfolding

section RankTwoWhittakerUnfolding

variable {K : Type*} [Field K] [NumberField K]

/-- The upper unitriangular subgroup `N_2(𝔸_K)` embedded inside `normOneGL 2 K`. -/
def adelicUnipotent2NormOne (K : Type*) [Field K] [NumberField K] :
    Subgroup (normOneGL 2 K) where
  carrier := {g | g.val.val 0 0 = 1 ∧ g.val.val 1 0 = 0 ∧ g.val.val 1 1 = 1}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha00, ha10, ha11⟩ ⟨hb00, hb10, hb11⟩
    refine ⟨?_, ?_, ?_⟩
    · change (a.val.val * b.val.val) 0 0 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha00, hb00, hb10]; simp
    · change (a.val.val * b.val.val) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha10, ha11, hb10]; simp
    · change (a.val.val * b.val.val) 1 1 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha10, ha11, hb11]; simp
  inv_mem' := by
    rintro a ⟨ha00, ha10, ha11⟩
    have hmul : a.val.val * (a⁻¹).val.val = 1 := by
      change (a.val * a.val⁻¹).val = 1; rw [mul_inv_cancel]; rfl
    have h10 : (a⁻¹).val.val 1 0 = 0 := by
      have := congrFun (congrFun hmul 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha10, ha11] at this
      simpa using this
    have h11 : (a⁻¹).val.val 1 1 = 1 := by
      have := congrFun (congrFun hmul 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha10, ha11] at this
      simpa using this
    have h00 : (a⁻¹).val.val 0 0 = 1 := by
      have := congrFun (congrFun hmul 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha00, h10] at this
      simpa using this
    exact ⟨h00, h10, h11⟩

theorem isClosed_adelicUnipotent2NormOne :
    IsClosed (adelicUnipotent2NormOne K : Set (normOneGL 2 K)) := by
  have hM : Continuous (fun g : normOneGL 2 K => (g.val.val : Matrix (Fin 2) (Fin 2) (Adele K))) :=
    (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Adele K))).comp continuous_subtype_val
  have hcont (i j : Fin 2) : Continuous (fun g : normOneGL 2 K => g.val.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  exact (isClosed_eq (hcont 0 0) continuous_const).inter
    ((isClosed_eq (hcont 1 0) continuous_const).inter
      (isClosed_eq (hcont 1 1) continuous_const))

/-- Exact measurable fundamental domain for `N_2(K)` inside `normOneGL 2 K`,
formed by translating `mirabolicDomain 1 K` along `diagFirst2 α` for `α ∈ Kˣ`. -/
def unipotent2Domain (K : Type*) [Field K] [NumberField K] : Set (normOneGL 2 K) :=
  ⋃ α : Kˣ, (fun g : normOneGL 2 K => rationalNormOneGL 2 K (diagFirst2 α) * g) ''
    mirabolicDomain 1 K

private lemma quotient_isOpenPosMeasure_adele {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K)) :
    let _ : MeasurableSpace (Adele K ⧸ Adele.principal K) := borel _
    have _ : BorelSpace (Adele K ⧸ Adele.principal K) := ⟨rfl⟩
    (((Adele.dx K).restrict s).map (QuotientAddGroup.mk' (Adele.principal K))).IsOpenPosMeasure := by
  let _ : MeasurableSpace (Adele K ⧸ Adele.principal K) := borel _
  have _ : BorelSpace (Adele K ⧸ Adele.principal K) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' (Adele.principal K)
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk (Adele.principal K)
  refine ⟨fun U ho hn => ?_⟩
  have op := ho.preimage hq.continuous
  rw [Measure.map_apply hq.continuous.measurable ho.measurableSet,
    Measure.restrict_apply op.measurableSet]
  intro hz
  apply (op.measure_pos (Adele.dx K) (hn.preimage hq.surjective)).ne'
  refine hs.measure_zero_of_invariant _ (fun g => ?_) hz
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  change q (-g.val + x) ∈ U ↔ q x ∈ U
  rw [map_add, map_neg, show q g.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr g.property,
    neg_zero, zero_add]

private lemma lift_periodic_adele (f : Adele K → ℂ) (hf : Continuous f)
    (h : ∀ (g : Adele.principal K) x, f (g +ᵥ x) = f x) :
    ∃ F : C(Adele K ⧸ Adele.principal K, ℂ), ∀ x : Adele K, F x = f x := by
  let F : Adele K ⧸ Adele.principal K → ℂ := Quotient.lift f (by
    intro a b hab
    rw [← h ⟨-a + b, QuotientAddGroup.eq.mp (Quotient.sound hab)⟩ a]
    change f (-a + b + a) = _
    congr 1; abel)
  exact ⟨⟨F, (QuotientAddGroup.isQuotientMap_mk (Adele.principal K)).continuous_iff.mpr hf⟩,
    fun _ => rfl⟩

/-- Complete orthonormal Fourier basis of `L²(K \ 𝔸_K)` indexed by `K`,
built from `Arith.Thesis.span_dense`, `Adele.psi_separates`, and
`integral_psi_rational_mul_eq_zero`. -/
private lemma adele_quotient_isProbabilityMeasure
    {s : Set (Adele K)} (hs_meas : MeasurableSet s)
    (hs_uniq : ∀ x : Adele K, ∃! h : Adele.principal K, h +ᵥ x ∈ s) :
    let _ : MeasurableSpace (Adele K ⧸ Adele.principal K) := borel _
    IsProbabilityMeasure (((Adele.dx K).restrict s).map (QuotientAddGroup.mk' (Adele.principal K))) := by
  let _ : MeasurableSpace (Adele K ⧸ Adele.principal K) := borel _
  have _ : BorelSpace (Adele K ⧸ Adele.principal K) := ⟨rfl⟩
  have hvol : Adele.dx K s = 1 := adele_dx_domain_eq_one (.mk' hs_meas.nullMeasurableSet hs_uniq)
  refine ⟨?_⟩
  have hmk_meas : Measurable (QuotientAddGroup.mk' (Adele.principal K)) :=
    (QuotientAddGroup.continuous_mk (N := Adele.principal K)).measurable
  rw [Measure.map_apply hmk_meas MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, hvol]

private theorem exists_adele_fourier_hilbertBasis
    {s : Set (Adele K)} (hs_meas : MeasurableSet s)
    (hs_uniq : ∀ x : Adele K, ∃! h : Adele.principal K, h +ᵥ x ∈ s) :
    let _ : CompactSpace (Adele K ⧸ Adele.principal K) := Adele.compact_quotient K
    let _ : MeasurableSpace (Adele K ⧸ Adele.principal K) := borel _
    have _ : BorelSpace (Adele K ⧸ Adele.principal K) := ⟨rfl⟩
    let ν := ((Adele.dx K).restrict s).map (QuotientAddGroup.mk' (Adele.principal K))
    let _ : IsProbabilityMeasure ν := adele_quotient_isProbabilityMeasure hs_meas hs_uniq
    ∃ (χ : K → C(Adele K ⧸ Adele.principal K, ℂ))
      (b : HilbertBasis K ℂ (Lp ℂ 2 ν)),
      (∀ (a : K) (x : Adele K), χ a x = Adele.psi (algebraMap K (Adele K) a * x)) ∧
      (∀ a : K, b a = ContinuousMap.toLp 2 ν ℂ (χ a)) := by
  let _ : CompactSpace (Adele K ⧸ Adele.principal K) := Adele.compact_quotient K
  let H := Adele.principal K
  let X := Adele K ⧸ H
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq_cont : Continuous q := QuotientAddGroup.continuous_mk
  have hs_dom : IsAddFundamentalDomain H s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hs_uniq
  have hvol : Adele.dx K s = 1 := adele_dx_domain_eq_one hs_dom
  let ν : Measure X := ((Adele.dx K).restrict s).map q
  have hv_univ : ν Set.univ = 1 := by
    rw [Measure.map_apply hq_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, hvol]
  have _ : IsProbabilityMeasure ν := ⟨hv_univ⟩
  have _ : ν.IsOpenPosMeasure := quotient_isOpenPosMeasure_adele hs_dom
  have _ : IsClosed (H : Set (Adele K)) := H.isClosed_of_discreteTopology
  have _ : T3Space X := inferInstance
  have _ : SecondCountableTopology X :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      ⟨QuotientAddGroup.mk_surjective, hq_cont, QuotientAddGroup.isOpenMap_coe⟩
  have _ : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have _ : ν.WeaklyRegular := inferInstance
  have hψ_per (a : K) (g : H) (x : Adele K) :
      Adele.psi (algebraMap K (Adele K) a * (g +ᵥ x)) =
        Adele.psi (algebraMap K (Adele K) a * x) := by
    obtain ⟨b, hb⟩ := g.property
    change Adele.psi (algebraMap K (Adele K) a * (g.val + x)) = _
    rw [← hb, mul_add, AddChar.map_add_eq_mul, ← (algebraMap K (Adele K)).map_mul,
      Adele.psi_diag, one_mul]
  choose χ hχ using fun a : K =>
    lift_periodic_adele (fun x => Adele.psi (algebraMap K (Adele K) a * x))
      (Adele.continuous_psi.comp (continuous_const.mul continuous_id)) (hψ_per a)
  have h0 : χ 0 = 1 := by
    apply ContinuousMap.ext; intro z
    refine Quotient.inductionOn' z fun x => ?_
    change χ 0 (x : X) = 1
    exact (hχ 0 x).trans (by simp [AddChar.map_zero_eq_one])
  have hadd (a b : K) : χ (a + b) = χ a * χ b := by
    ext ⟨x⟩
    change χ (a + b) (x : X) = χ a (x : X) * χ b (x : X)
    rw [hχ, hχ, hχ, map_add, add_mul, AddChar.map_add_eq_mul]
  have hn (a : K) (z : X) : ‖χ a z‖ = 1 := by
    refine Quotient.inductionOn' z fun x => ?_
    exact (congrArg norm (hχ a x)).trans (Adele.norm_psi _)
  have hs_sep : ∀ z w : X, (∀ a : K, χ a z = χ a w) → z = w := by
    intro z w hzw
    refine Quotient.inductionOn₂' z w (fun x y hxy => ?_) hzw
    apply QuotientAddGroup.eq.mpr
    obtain ⟨c, hc⟩ := Adele.psi_separates (-x + y) fun a => by
      have heq := (hχ a x).symm.trans ((hxy a).trans (hχ a y))
      have hne : Adele.psi (algebraMap K (Adele K) a * x) ≠ 0 := by
        intro hz; have := Adele.norm_psi (algebraMap K (Adele K) a * x); rw [hz, norm_zero] at this
        norm_num at this
      rw [mul_comm (-x + y), mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
        ← heq, inv_mul_cancel₀ hne]
    exact ⟨c, hc⟩
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  have hconj_χ (a : K) (x : Adele K) :
      starRingEnd ℂ (Adele.psi (algebraMap K (Adele K) a * x)) =
        Adele.psi (algebraMap K (Adele K) (-a) * x) := by
    rw [← Complex.inv_eq_conj (Adele.norm_psi _)]
    symm
    refine eq_inv_of_mul_eq_one_left ?_
    rw [map_neg, neg_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h_ortho : Orthonormal ℂ (fun a : K => u (χ a)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hinn : ⟪u (χ a), u (χ b)⟫_ℂ = ∫ z, χ b z * starRingEnd ℂ (χ a z) ∂ν :=
      ContinuousMap.inner_toLp ν (χ a) (χ b)
    rw [hinn, integral_map (φ := q) (μ := (Adele.dx K).restrict s)
      (f := fun z : X => χ b z * starRingEnd ℂ (χ a z))
      hq_cont.measurable.aemeasurable
      ((χ b).continuous.mul (continuous_star.comp (χ a).continuous)).aestronglyMeasurable]
    have hpt : (fun x : Adele K => χ b (x : X) * starRingEnd ℂ (χ a (x : X))) =
        fun x => Adele.psi (algebraMap K (Adele K) (b - a) * x) := by
      funext x
      rw [hχ, hχ, hconj_χ, ← AddChar.map_add_eq_mul, ← add_mul, ← map_add,
        ← sub_eq_add_neg]
    rw [show (∫ x in s, χ b (q x) * starRingEnd ℂ (χ a (q x)) ∂Adele.dx K) =
        ∫ x in s, Adele.psi (algebraMap K (Adele K) (b - a) * x) ∂Adele.dx K from
      setIntegral_congr_fun hs_meas fun x _ => congrFun hpt x]
    by_cases hab : a = b
    · subst hab
      simp [AddChar.map_zero_eq_one, Measure.real_def, hvol]
    · rw [ite_eq_right hab]
      exact integral_psi_rational_mul_eq_zero hs_dom (sub_ne_zero.mpr (Ne.symm hab))
  have h_bot : (Submodule.span ℂ (Set.range fun a : K => u (χ a)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h_on_χ : ∀ a : K, ⟪y, u (χ a)⟫_ℂ = 0 := fun a =>
      (inner_eq_zero_symm.mp (hy (u (χ a)) (Submodule.subset_span ⟨a, rfl⟩)))
    have h_on_cont : ∀ f : C(X, ℂ), ⟪y, u f⟫_ℂ = 0 := fun f =>
      closure_minimal (t := {f : C(X, ℂ) | ⟪y, u f⟫_ℂ = 0}) (fun g hg => by
        change ⟪y, u g⟫_ℂ = 0
        induction hg using Submodule.span_induction with
        | mem _ hm => obtain ⟨a, rfl⟩ := hm; exact h_on_χ a
        | zero => simp
        | add _ _ _ _ ha hb => rw [map_add, inner_add_right, ha, hb, add_zero]
        | smul _ _ _ ha => rw [map_smul, inner_smul_right, ha, mul_zero])
        (isClosed_eq (by fun_prop) continuous_const)
        (Thesis.span_dense χ h0 hadd hn hs_sep f)
    have h_on_all : ∀ z : Lp ℂ 2 ν, ⟪y, z⟫_ℂ = 0 := fun z => by
      have hdense : Dense (Set.range u) :=
        ContinuousMap.toLp_denseRange (α := X) (E := ℂ) (p := 2) (μ := ν) ℂ ENNReal.ofNat_ne_top
      exact closure_minimal (t := {z : Lp ℂ 2 ν | ⟪y, z⟫_ℂ = 0})
        (by rintro _ ⟨f, rfl⟩; exact h_on_cont f)
        (isClosed_eq (by fun_prop) continuous_const)
        (hdense z)
    exact inner_self_eq_zero.mp (h_on_all y)
  let b : HilbertBasis K ℂ (Lp ℂ 2 ν) := HilbertBasis.mkOfOrthogonalEqBot h_ortho h_bot
  refine ⟨χ, b, hχ, fun a => ?_⟩
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot h_ortho h_bot) a

/-- **Bessel's inequality for `GL_2` Whittaker coefficients** on any measurable
fundamental domain `s` of `K \ 𝔸_K`, requiring only continuity and left mirabolic
invariance (no vanishing constant term and no summability hypothesis). -/
private theorem rankTwo_whittaker_bessel
    {φ : AdelicGL 2 K → ℂ} (hcont : Continuous φ) (hmir : IsLeftMirabolicInvariant φ)
    (g : AdelicGL 2 K)
    {s : Set (Adele K)} (hs_meas : MeasurableSet s)
    (hs_uniq : ∀ x : Adele K, ∃! h : Adele.principal K, h +ᵥ x ∈ s) :
    ∑' α : Kˣ, ‖globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)‖ₑ ^ 2 ≤
      ∫⁻ x in s, ‖φ ((upperUnipotent2 x).val * g)‖ₑ ^ 2 ∂Adele.dx K := by
  let _ : CompactSpace (Adele K ⧸ Adele.principal K) := Adele.compact_quotient K
  let H := Adele.principal K
  let X := Adele K ⧸ H
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq_cont : Continuous q := QuotientAddGroup.continuous_mk
  have hs_dom : IsAddFundamentalDomain H s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hs_uniq
  have hvol : Adele.dx K s = 1 := adele_dx_domain_eq_one hs_dom
  let ν : Measure X := ((Adele.dx K).restrict s).map q
  have hv_univ : ν Set.univ = 1 := by
    rw [Measure.map_apply hq_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, hvol]
  have _ : IsProbabilityMeasure ν := ⟨hv_univ⟩
  obtain ⟨χ, b, hχ, hb⟩ := exists_adele_fourier_hilbertBasis hs_meas hs_uniq
  have hf_cont : Continuous (fun x : Adele K => φ ((upperUnipotent2 x).val * g)) :=
    hcont.comp ((continuous_subtype_val.comp continuous_upperUnipotent2).mul continuous_const)
  have hf_per : ∀ (h : H) (x : Adele K),
      φ ((upperUnipotent2 (h +ᵥ x)).val * g) = φ ((upperUnipotent2 x).val * g) := by
    intro h x
    obtain ⟨c, hc⟩ := h.property
    change φ ((upperUnipotent2 (h.val + x)).val * g) = _
    rw [← hc]
    rw [upperUnipotent2_add]
    change φ (((upperUnipotent2 (algebraMap K (Adele K) c)).val *
      (upperUnipotent2 x).val) * g) = _
    rw [← rationalGL_upperUnipotent2 c, mul_assoc,
      hmir (N_le_mirabolicSubgroup 2 K (upperUnipotent2 c).property)]
  obtain ⟨F, hF⟩ := lift_periodic_adele _ hf_cont hf_per
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  have hi_eq (f : X → ℂ) (hf : Continuous f) :
      ∫ z, f z ∂ν = ∫ x in s, f (x : X) ∂Adele.dx K :=
    integral_map (φ := q) (μ := (Adele.dx K).restrict s) (f := f)
      hq_cont.measurable.aemeasurable hf.aestronglyMeasurable
  have hconj_χ (a : K) (x : Adele K) :
      starRingEnd ℂ (Adele.psi (algebraMap K (Adele K) a * x)) =
        Adele.psi (-(algebraMap K (Adele K) a * x)) := by
    rw [← Complex.inv_eq_conj (Adele.norm_psi _)]
    symm
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hcoeff (α : Kˣ) :
      ⟪b α.val, u F⟫_ℂ = globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g) := by
    rw [hb α.val, ContinuousMap.inner_toLp ν (χ α.val) F,
      hi_eq (fun z => F z * starRingEnd ℂ (χ α.val z))
        (F.continuous.mul (continuous_star.comp (χ α.val).continuous))]
    rw [show (fun x : Adele K => F (x : X) * starRingEnd ℂ (χ α.val (x : X))) =
        fun x => φ ((upperUnipotent2 x).val * g) *
          Adele.psi (-(algebraMap K (Adele K) α.val * x)) from by
      funext x; rw [hF, hχ, hconj_χ]]
    exact fourierCoeff2_eq_globalWhittakerCoeff hs_meas hs_uniq hmir α g
  have hnorm_sq : ENNReal.ofReal (‖u F‖ ^ 2) =
      ∫⁻ x in s, ‖φ ((upperUnipotent2 x).val * g)‖ₑ ^ 2 ∂Adele.dx K := by
    have h1 : ‖u F‖ ^ 2 = (∫ z, ‖F z‖ ^ 2 ∂ν) := by
      have hre : ‖u F‖ ^ 2 = (⟪u F, u F⟫_ℂ).re := by
        have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u F))
        change (⟪u F, u F⟫_ℂ).re = ((‖u F‖ : ℂ) ^ 2).re at h
        rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
        exact h.symm
      rw [hre, ContinuousMap.inner_toLp ν F F, ← RCLike.re_eq_complex_re, ← integral_re]
      · refine integral_congr_ae (.of_forall fun z => ?_)
        change (F z * starRingEnd ℂ (F z)).re = ‖F z‖ ^ 2
        rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · exact Continuous.integrable_of_hasCompactSupport
          (F.continuous.mul (continuous_star.comp F.continuous))
          (HasCompactSupport.of_compactSpace _)
    have hmap_r : ∫ z, ‖F z‖ ^ 2 ∂ν = ∫ x in s, ‖φ ((upperUnipotent2 x).val * g)‖ ^ 2 ∂Adele.dx K := by
      have hm := integral_map (φ := q) (μ := (Adele.dx K).restrict s) (f := fun z : X => ‖F z‖ ^ 2)
        hq_cont.measurable.aemeasurable (F.continuous.norm.pow 2).aestronglyMeasurable
      exact hm.trans (setIntegral_congr_fun hs_meas fun x _ => by
        rw [show F (q x) = F (x : X) from rfl, hF])
    rw [h1, hmap_r]
    have hF_sq_int : IntegrableOn (fun x : Adele K => ‖φ ((upperUnipotent2 x).val * g)‖ ^ 2) s
        (Adele.dx K) := by
      have hcont_F : Continuous (fun z : X => ‖F z‖ ^ 2) := F.continuous.norm.pow 2
      have hbd := isCompact_univ.exists_bound_of_continuousOn hcont_F.continuousOn
      obtain ⟨C, hC⟩ := hbd
      refine IntegrableOn.of_bound (by rw [hvol]; exact ENNReal.one_lt_top)
        (hf_cont.norm.pow 2).aestronglyMeasurable (max C 0) (.of_forall fun x => ?_)
      have hx := hC (x : X) (Set.mem_univ _)
      have hnn : 0 ≤ ‖φ ((upperUnipotent2 x).val * g)‖ ^ 2 := sq_nonneg _
      have heq : ‖F (x : X)‖ ^ 2 = ‖φ ((upperUnipotent2 x).val * g)‖ ^ 2 := by rw [hF]
      rw [heq] at hx
      exact le_trans (by simpa [Real.norm_of_nonneg hnn] using hx) (le_max_left _ _)
    rw [ofReal_integral_eq_lintegral_ofReal hF_sq_int (.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr; intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hnorm_sq, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have hfin_le : ∑ α ∈ S, ‖globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)‖ ^ 2 ≤
      ‖u F‖ ^ 2 := by
    let T : Finset K := S.image Units.val
    have hsum_eq : ∑ α ∈ S, ‖globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)‖ ^ 2 =
        ∑ a ∈ T, ‖⟪b a, u F⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Units.ext h)]
      exact Finset.sum_congr rfl fun α _ => by rw [hcoeff α]
    rw [hsum_eq]
    exact b.orthonormal.sum_inner_products_le (u F)
  calc ∑ α ∈ S, ‖globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)‖ₑ ^ 2
      = ENNReal.ofReal (∑ α ∈ S,
          ‖globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun α _ => by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (‖u F‖ ^ 2) := ENNReal.ofReal_le_ofReal hfin_le

/-- **Rank-two Parseval identity on `N_2(K) \ N_2(𝔸_K)`**: given a continuous
left-mirabolic-invariant function `φ₁` with vanishing constant term and any
continuous left-mirabolic-invariant `φ₂`,
`∫_{K \ 𝔸_K} φ₁(u(x) g) conj(φ₂(u(x) g)) dx = ∑' α : Kˣ, W_{φ₁}(d_α g) conj(W_{φ₂}(d_α g))`.
Proved unconditionally via `L²(K \ 𝔸_K)` Parseval (no Whittaker summability hypothesis). -/
theorem rankTwo_inner_unipotent_eq_whittaker_tsum
    {φ₁ φ₂ : AdelicGL 2 K → ℂ} (hcont₁ : Continuous φ₁) (hcont₂ : Continuous φ₂)
    (hmir₁ : IsLeftMirabolicInvariant φ₁) (hmir₂ : IsLeftMirabolicInvariant φ₂)
    (g : AdelicGL 2 K)
    (hct₁ : PatternUnipotent.constantTerm (maximalParabolicPattern 2 1) φ₁ g = 0)
    {s : Set (Adele K)} (hs_meas : MeasurableSet s)
    (hs_uniq : ∀ x : Adele K, ∃! h : Adele.principal K, h +ᵥ x ∈ s) :
    (∫ x in s, φ₁ ((upperUnipotent2 x).val * g) *
        starRingEnd ℂ (φ₂ ((upperUnipotent2 x).val * g)) ∂Adele.dx K) =
      ∑' α : Kˣ,
        globalWhittakerCoeff φ₁ (rationalGL 2 K (diagFirst2 α) * g) *
          starRingEnd ℂ (globalWhittakerCoeff φ₂ (rationalGL 2 K (diagFirst2 α) * g)) := by
  let _ : CompactSpace (Adele K ⧸ Adele.principal K) := Adele.compact_quotient K
  let H := Adele.principal K
  let X := Adele K ⧸ H
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq_cont : Continuous q := QuotientAddGroup.continuous_mk
  have hs_dom : IsAddFundamentalDomain H s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hs_uniq
  have hvol : Adele.dx K s = 1 := adele_dx_domain_eq_one hs_dom
  let ν : Measure X := ((Adele.dx K).restrict s).map q
  have hv_univ : ν Set.univ = 1 := by
    rw [Measure.map_apply hq_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, hvol]
  have _ : IsProbabilityMeasure ν := ⟨hv_univ⟩
  obtain ⟨χ, b, hχ, hb⟩ := exists_adele_fourier_hilbertBasis hs_meas hs_uniq
  have hper (φ : AdelicGL 2 K → ℂ) (hmir : IsLeftMirabolicInvariant φ) (h : H) (x : Adele K) :
      φ ((upperUnipotent2 (h +ᵥ x)).val * g) = φ ((upperUnipotent2 x).val * g) := by
    obtain ⟨c, hc⟩ := h.property
    change φ ((upperUnipotent2 (h.val + x)).val * g) = _
    rw [← hc, upperUnipotent2_add]
    change φ (((upperUnipotent2 (algebraMap K (Adele K) c)).val *
      (upperUnipotent2 x).val) * g) = _
    rw [← rationalGL_upperUnipotent2 c, mul_assoc,
      hmir (N_le_mirabolicSubgroup 2 K (upperUnipotent2 c).property)]
  obtain ⟨F₁, hF₁⟩ := lift_periodic_adele (fun x => φ₁ ((upperUnipotent2 x).val * g))
    (hcont₁.comp ((continuous_subtype_val.comp continuous_upperUnipotent2).mul continuous_const))
    (hper φ₁ hmir₁)
  obtain ⟨F₂, hF₂⟩ := lift_periodic_adele (fun x => φ₂ ((upperUnipotent2 x).val * g))
    (hcont₂.comp ((continuous_subtype_val.comp continuous_upperUnipotent2).mul continuous_const))
    (hper φ₂ hmir₂)
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  have hi_eq (f : X → ℂ) (hf : Continuous f) :
      ∫ z, f z ∂ν = ∫ x in s, f (x : X) ∂Adele.dx K :=
    integral_map (φ := q) (μ := (Adele.dx K).restrict s) (f := f)
      hq_cont.measurable.aemeasurable hf.aestronglyMeasurable
  have hconj_χ (a : K) (x : Adele K) :
      starRingEnd ℂ (Adele.psi (algebraMap K (Adele K) a * x)) =
        Adele.psi (-(algebraMap K (Adele K) a * x)) := by
    rw [← Complex.inv_eq_conj (Adele.norm_psi _)]
    symm
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hparseval := b.tsum_inner_mul_inner (u F₂) (u F₁)
  have hLHS : ⟪u F₂, u F₁⟫_ℂ =
      ∫ x in s, φ₁ ((upperUnipotent2 x).val * g) *
        starRingEnd ℂ (φ₂ ((upperUnipotent2 x).val * g)) ∂Adele.dx K := by
    rw [ContinuousMap.inner_toLp ν F₂ F₁,
      hi_eq (fun z => F₁ z * starRingEnd ℂ (F₂ z))
        (F₁.continuous.mul (continuous_star.comp F₂.continuous))]
    exact setIntegral_congr_fun hs_meas fun x _ => by rw [hF₁, hF₂]
  have hterm_zero : ⟪u F₂, b 0⟫_ℂ * ⟪b 0, u F₁⟫_ℂ = 0 := by
    have h0 : ⟪b 0, u F₁⟫_ℂ = 0 := by
      rw [hb 0, ContinuousMap.inner_toLp ν (χ 0) F₁,
        hi_eq (fun z => F₁ z * starRingEnd ℂ (χ 0 z))
          (F₁.continuous.mul (continuous_star.comp (χ 0).continuous))]
      rw [show (fun x : Adele K => F₁ (x : X) * starRingEnd ℂ (χ 0 (x : X))) =
          fun x => φ₁ ((upperUnipotent2 x).val * g) from by
        funext x; rw [hF₁, hχ]; simp [AddChar.map_zero_eq_one]]
      rw [← constantTerm2_eq_adeleIntegral hs_meas hs_uniq
        (fun γ h => hmir₁ (N_le_mirabolicSubgroup 2 K γ.property) h), hct₁]
    rw [h0, mul_zero]
  have hterm_unit (α : Kˣ) :
      ⟪u F₂, b α.val⟫_ℂ * ⟪b α.val, u F₁⟫_ℂ =
        globalWhittakerCoeff φ₁ (rationalGL 2 K (diagFirst2 α) * g) *
          starRingEnd ℂ (globalWhittakerCoeff φ₂ (rationalGL 2 K (diagFirst2 α) * g)) := by
    have h1 : ⟪b α.val, u F₁⟫_ℂ = globalWhittakerCoeff φ₁ (rationalGL 2 K (diagFirst2 α) * g) := by
      rw [hb α.val, ContinuousMap.inner_toLp ν (χ α.val) F₁,
        hi_eq (fun z => F₁ z * starRingEnd ℂ (χ α.val z))
          (F₁.continuous.mul (continuous_star.comp (χ α.val).continuous))]
      rw [show (fun x : Adele K => F₁ (x : X) * starRingEnd ℂ (χ α.val (x : X))) =
          fun x => φ₁ ((upperUnipotent2 x).val * g) *
            Adele.psi (-(algebraMap K (Adele K) α.val * x)) from by
        funext x; rw [hF₁, hχ, hconj_χ]]
      exact fourierCoeff2_eq_globalWhittakerCoeff hs_meas hs_uniq hmir₁ α g
    have h2 : ⟪b α.val, u F₂⟫_ℂ = globalWhittakerCoeff φ₂ (rationalGL 2 K (diagFirst2 α) * g) := by
      rw [hb α.val, ContinuousMap.inner_toLp ν (χ α.val) F₂,
        hi_eq (fun z => F₂ z * starRingEnd ℂ (χ α.val z))
          (F₂.continuous.mul (continuous_star.comp (χ α.val).continuous))]
      rw [show (fun x : Adele K => F₂ (x : X) * starRingEnd ℂ (χ α.val (x : X))) =
          fun x => φ₂ ((upperUnipotent2 x).val * g) *
            Adele.psi (-(algebraMap K (Adele K) α.val * x)) from by
        funext x; rw [hF₂, hχ, hconj_χ]]
      exact fourierCoeff2_eq_globalWhittakerCoeff hs_meas hs_uniq hmir₂ α g
    rw [← inner_conj_symm (u F₂) (b α.val), h1, h2, mul_comm]
  have htsum_split :
      (∑' a : K, ⟪u F₂, b a⟫_ℂ * ⟪b a, u F₁⟫_ℂ) =
        ∑' α : Kˣ, ⟪u F₂, b α.val⟫_ℂ * ⟪b α.val, u F₁⟫_ℂ := by
    have hsupp : Function.support (fun a : K => ⟪u F₂, b a⟫_ℂ * ⟪b a, u F₁⟫_ℂ) ⊆
        Set.range (Units.val : Kˣ → K) := by
      intro a ha
      by_cases h0 : a = 0
      · subst h0; exact (ha hterm_zero).elim
      · exact ⟨Units.mk0 a h0, rfl⟩
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    exact ((Equiv.ofInjective (Units.val : Kˣ → K) Units.val_injective).tsum_eq
      (fun x => ⟪u F₂, b x.val⟫_ℂ * ⟪b x.val, u F₁⟫_ℂ)).symm
  rw [← hLHS, ← hparseval, htsum_split]
  exact tsum_congr hterm_unit

end RankTwoWhittakerUnfolding

section RankTwoGlobalUnfolding

variable {K : Type*} [Field K] [NumberField K]

private theorem secondCountable_ideleNormOne (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (IdeleNormOne K) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Topological group isomorphism from `Multiplicative (Adele K)` onto `adelicUnipotent2NormOne K`. -/
def upperUnipotent2NormOne (K : Type*) [Field K] [NumberField K] (x : Adele K) :
    adelicUnipotent2NormOne K :=
  ⟨⟨(upperUnipotent2 x).val, by
      have hdet : GeneralLinearGroup.det (upperUnipotent2 x).val = 1 := by
        apply Units.ext
        change ((upperUnipotent2 x).val.val).det = 1
        rw [Matrix.det_fin_two]
        change (upperUnipotent2 x).val.val 0 0 * (upperUnipotent2 x).val.val 1 1 -
          (upperUnipotent2 x).val.val 0 1 * (upperUnipotent2 x).val.val 1 0 = 1
        rw [upperUnipotent2_apply_zero_zero, upperUnipotent2_apply_zero_one,
          upperUnipotent2_apply_one_zero, upperUnipotent2_apply_one_one]; ring
      change Idele.moduleCharacter (Idele.unitsEquiv.symm (GeneralLinearGroup.det (upperUnipotent2 x).val)) = 1
      rw [hdet, map_one, map_one]⟩,
    ⟨upperUnipotent2_apply_zero_zero x, upperUnipotent2_apply_one_zero x,
      upperUnipotent2_apply_one_one x⟩⟩

def upperUnipotent2Equiv (K : Type*) [Field K] [NumberField K] :
    Multiplicative (Adele K) ≃ₜ* adelicUnipotent2NormOne K where
  toFun x := upperUnipotent2NormOne K (Multiplicative.toAdd x)
  invFun u := Multiplicative.ofAdd (u.val.val.val 0 1)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    change (upperUnipotent2 (Multiplicative.toAdd x)).val.val 0 1 = Multiplicative.toAdd x
    exact upperUnipotent2_apply_zero_one _
  right_inv u := by
    rcases u with ⟨⟨g, hdet⟩, h00, h10, h11⟩
    let x : Adele K := g.val 0 1
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · change (upperUnipotent2 x).val.val 0 0 = g.val 0 0
      rw [upperUnipotent2_apply_zero_zero, h00]
    · change (upperUnipotent2 x).val.val 0 1 = x
      exact upperUnipotent2_apply_zero_one x
    · change (upperUnipotent2 x).val.val 1 0 = g.val 1 0
      rw [upperUnipotent2_apply_one_zero, h10]
    · change (upperUnipotent2 x).val.val 1 1 = g.val 1 1
      rw [upperUnipotent2_apply_one_one, h11]
  map_mul' x y := by
    apply Subtype.ext; apply Subtype.ext
    change (upperUnipotent2 (Multiplicative.toAdd x + Multiplicative.toAdd y)).val =
      (upperUnipotent2 (Multiplicative.toAdd x)).val * (upperUnipotent2 (Multiplicative.toAdd y)).val
    rw [upperUnipotent2_add]
    rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp (continuous_upperUnipotent2.comp continuous_id)
  continuous_invFun :=
    let hM : Continuous (fun u : adelicUnipotent2NormOne K =>
        (u.val.val.val : Matrix (Fin 2) (Fin 2) (Adele K))) :=
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Adele K))).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    (continuous_apply 1).comp ((continuous_apply 0).comp hM)

instance secondCountableTopology_adelicUnipotent2NormOne :
    SecondCountableTopology (adelicUnipotent2NormOne K) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance locallyCompactSpace_adelicUnipotent2NormOne :
    LocallyCompactSpace (adelicUnipotent2NormOne K) :=
  let h : Adele K ≃ₜ adelicUnipotent2NormOne K :=
    { toFun := fun x => upperUnipotent2NormOne K x
      invFun := fun u => u.val.val.val 0 1
      left_inv := fun x => upperUnipotent2_apply_zero_one x
      right_inv := fun u => (upperUnipotent2Equiv K).right_inv u
      continuous_toFun := (upperUnipotent2Equiv K).continuous
      continuous_invFun := (upperUnipotent2Equiv K).symm.continuous }
  h.locallyCompactSpace_iff.mp inferInstance

/-- Additive Haar measure on `N_2(𝔸_K)` transported from `Adele.dx K` (covolume `1` on `N_2(K)`). -/
def unipotent2Haar (K : Type*) [Field K] [NumberField K] :
    Measure (adelicUnipotent2NormOne K) :=
  (Adele.dx K).map (fun x : Adele K => upperUnipotent2NormOne K x)

instance isHaarMeasure_unipotent2Haar : (unipotent2Haar K).IsHaarMeasure := by
  let f : Adele K → adelicUnipotent2NormOne K := fun x => upperUnipotent2NormOne K x
  let e := upperUnipotent2Equiv K
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp continuous_upperUnipotent2
  have hmul : ∀ a x, f (a + x) = f a * f x := fun a x => by
    apply Subtype.ext; apply Subtype.ext
    change (upperUnipotent2 (a + x)).val = (upperUnipotent2 a).val * (upperUnipotent2 x).val
    rw [upperUnipotent2_add]; rfl
  have hmap : unipotent2Haar K = (Adele.dx K).map f := rfl
  rw [hmap]
  refine
    { lt_top_of_isCompact := fun s hs => by
        rw [Measure.map_apply hf_cont.measurable hs.isClosed.measurableSet]
        have hcomp : IsCompact (f ⁻¹' s) := e.toHomeomorph.isCompact_preimage.mpr hs
        exact hcomp.measure_lt_top
      open_pos := fun U hU hne => by
        rw [Measure.map_apply hf_cont.measurable hU.measurableSet]
        exact (hU.preimage hf_cont).measure_ne_zero (Adele.dx K) (by
          obtain ⟨y, hy⟩ := hne
          have hfy : f (Multiplicative.toAdd (e.symm y)) = y := e.apply_symm_apply y
          exact ⟨Multiplicative.toAdd (e.symm y), by
            show f (Multiplicative.toAdd (e.symm y)) ∈ U
            rw [hfy]; exact hy⟩)
      map_mul_left_eq_self := fun a => by
        rw [Measure.map_map (continuous_const_mul a).measurable hf_cont.measurable]
        let a₀ : Adele K := Multiplicative.toAdd (e.symm a)
        have ha₀ : f a₀ = a := e.apply_symm_apply a
        have hcomp : ((a * ·) ∘ f) = f ∘ (a₀ + ·) := by
          funext x; dsimp only [Function.comp_apply]; rw [← ha₀, hmul]
        rw [hcomp, ← Measure.map_map hf_cont.measurable (continuous_const_add a₀).measurable,
          map_add_left_eq_self (Adele.dx K) a₀] }

instance isMulRightInvariant_unipotent2Haar : (unipotent2Haar K).IsMulRightInvariant := by
  constructor
  intro a
  have heq : (· * a) = (a * ·) := by
    funext b
    exact (upperUnipotent2Equiv K).symm.injective (by
      rw [map_mul, map_mul, mul_comm])
  rw [heq]
  exact map_mul_left_eq_self (unipotent2Haar K) a

/-- Canonical Weil quotient measure on `N_2(𝔸_K) \ GL_2^1(𝔸_K)` normalized with covolume `1`
on `N_2(K) \ N_2(𝔸_K)`. -/
def unipotent2QuotientMeasure (μ : Measure (normOneGL 2 K)) [μ.IsHaarMeasure] :
    Measure (normOneGL 2 K ⧸ adelicUnipotent2NormOne K) :=
  Weil.quotientMeasureLCSC (adelicUnipotent2NormOne K) μ (unipotent2Haar K)
    isClosed_adelicUnipotent2NormOne

/-- Bochner-integral form of `Weil.lintegral_quotientMeasureLCSC` for `ℂ`-valued functions. -/
private theorem integral_quotientMeasureLCSC_complex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G)
    (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [η.IsHaarMeasure] [SigmaFinite η] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) {f : G → ℂ} (hf_meas : Measurable f) (hf_int : Integrable f μ) :
    (∫ q, (∫ u : H, f ((u : G) * q.out⁻¹) ∂η) ∂Weil.quotientMeasureLCSC H μ η hH) =
      ∫ g, f g ∂μ := by
  let ν := Weil.quotientMeasureLCSC H μ η hH
  have hreal_nn (g : G → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
      (hg_fin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ⊤) :
      (∫ q, (∫ u : H, g ((u : G) * q.out⁻¹) ∂η) ∂ν) = ∫ x, g x ∂μ := by
    have hL : (∫⁻ q, leftAverage H η (ENNReal.ofReal ∘ g) q ∂ν) =
        ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
      Weil.lintegral_quotientMeasureLCSC H μ η hH (ENNReal.measurable_ofReal.comp hg_meas)
    have htoReal : (∫ q, (∫ u : H, g ((u : G) * q.out⁻¹) ∂η) ∂ν) =
        (∫⁻ q, leftAverage H η (ENNReal.ofReal ∘ g) q ∂ν).toReal := by
      have hae_fin : ∀ᵐ q ∂ν, leftAverage H η (ENNReal.ofReal ∘ g) q < ⊤ :=
        ae_lt_top (measurable_leftAverage η (ENNReal.measurable_ofReal.comp hg_meas))
          (by rw [hL]; exact hg_fin.ne)
      have htr := integral_toReal (μ := ν)
        (measurable_leftAverage η (ENNReal.measurable_ofReal.comp hg_meas)).aemeasurable
        hae_fin
      rw [← htr]
      apply integral_congr_ae
      filter_upwards [hae_fin] with q hq
      have havg : leftAverage H η (ENNReal.ofReal ∘ g) q =
          ∫⁻ u : H, ENNReal.ofReal (g ((u : G) * q.out⁻¹)) ∂η := by
        have := leftAverage_projection η (ENNReal.measurable_ofReal.comp hg_meas) q.out⁻¹
        rwa [inverseCoset_out_inv H q] at this
      rw [havg] at hq ⊢
      have hgu_meas : Measurable (fun u : H => g ((u : G) * q.out⁻¹)) :=
        hg_meas.comp (continuous_subtype_val.mul continuous_const).measurable
      exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => hg_nn _)
        hgu_meas.aestronglyMeasurable
    rw [htoReal, hL, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
      hg_meas.aestronglyMeasurable]
  have hpart_int (g : G → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
      (hg_le : ∀ x, g x ≤ ‖f x‖) :
      Integrable (fun q : G ⧸ H => ∫ u : H, g ((u : G) * q.out⁻¹) ∂η) ν ∧
      (∫ q, (∫ u : H, g ((u : G) * q.out⁻¹) ∂η) ∂ν) = ∫ x, g x ∂μ := by
    have hg_fin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun x => by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hg_le x))
        hf_int.hasFiniteIntegral
    have hL : (∫⁻ q, leftAverage H η (ENNReal.ofReal ∘ g) q ∂ν) =
        ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
      Weil.lintegral_quotientMeasureLCSC H μ η hH (ENNReal.measurable_ofReal.comp hg_meas)
    have hae_fin : ∀ᵐ q ∂ν, leftAverage H η (ENNReal.ofReal ∘ g) q < ⊤ :=
      ae_lt_top (measurable_leftAverage η (ENNReal.measurable_ofReal.comp hg_meas))
        (by rw [hL]; exact hg_fin.ne)
    have hInt : Integrable (fun q : G ⧸ H => ∫ u : H, g ((u : G) * q.out⁻¹) ∂η) ν := by
      have hmeas_q : AEStronglyMeasurable (fun q : G ⧸ H =>
          (leftAverage H η (ENNReal.ofReal ∘ g) q).toReal) ν :=
        (measurable_leftAverage η (ENNReal.measurable_ofReal.comp hg_meas)).ennreal_toReal.aestronglyMeasurable
      have hae_eq : (fun q : G ⧸ H =>
          (leftAverage H η (ENNReal.ofReal ∘ g) q).toReal) =ᵐ[ν]
          fun q => ∫ u : H, g ((u : G) * q.out⁻¹) ∂η := by
        filter_upwards with q
        have havg : leftAverage H η (ENNReal.ofReal ∘ g) q =
            ∫⁻ u : H, ENNReal.ofReal (g ((u : G) * q.out⁻¹)) ∂η := by
          have := leftAverage_projection η (ENNReal.measurable_ofReal.comp hg_meas) q.out⁻¹
          rwa [inverseCoset_out_inv H q] at this
        rw [havg]
        have hgu_meas : Measurable (fun u : H => g ((u : G) * q.out⁻¹)) :=
          hg_meas.comp (continuous_subtype_val.mul continuous_const).measurable
        exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => hg_nn _)
          hgu_meas.aestronglyMeasurable).symm
      refine ⟨(show AEStronglyMeasurable (fun q : G ⧸ H => (leftAverage H η (ENNReal.ofReal ∘ g) q).toReal) ν from hmeas_q).congr hae_eq, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hle : (∫⁻ q, ‖∫ u : H, g ((u : G) * q.out⁻¹) ∂η‖ₑ ∂ν) ≤
          ∫⁻ q, leftAverage H η (ENNReal.ofReal ∘ g) q ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hae_eq, hae_fin] with q hq hfin
        rw [← hq, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
      exact lt_of_le_of_lt hle (by rw [hL]; exact hg_fin)
    exact ⟨hInt, hreal_nn g hg_meas hg_nn hg_fin⟩
  have hrp := hpart_int (fun x => max (f x).re 0)
    ((Complex.continuous_re.measurable.comp hf_meas).max measurable_const)
    (fun _ => le_max_right _ _)
    (fun x => max_le ((Complex.re_le_norm (f x)).trans le_rfl) (norm_nonneg _))
  have hrm := hpart_int (fun x => max (-(f x).re) 0)
    (((Complex.continuous_re.measurable.comp hf_meas).neg).max measurable_const)
    (fun _ => le_max_right _ _)
    (fun x => max_le (by have := Complex.abs_re_le_norm (f x); exact (neg_le_abs _).trans this)
      (norm_nonneg _))
  have hip := hpart_int (fun x => max (f x).im 0)
    ((Complex.continuous_im.measurable.comp hf_meas).max measurable_const)
    (fun _ => le_max_right _ _)
    (fun x => max_le ((Complex.im_le_norm (f x)).trans le_rfl) (norm_nonneg _))
  have him := hpart_int (fun x => max (-(f x).im) 0)
    (((Complex.continuous_im.measurable.comp hf_meas).neg).max measurable_const)
    (fun _ => le_max_right _ _)
    (fun x => max_le (by have := Complex.abs_im_le_norm (f x); exact (neg_le_abs _).trans this)
      (norm_nonneg _))
  have hae_fu : ∀ᵐ q ∂ν, Integrable (fun u : H => f ((u : G) * q.out⁻¹)) η := by
    have hL : (∫⁻ q, leftAverage H η (fun x => ‖f x‖ₑ) q ∂ν) = ∫⁻ x, ‖f x‖ₑ ∂μ :=
      Weil.lintegral_quotientMeasureLCSC H μ η hH hf_meas.enorm
    filter_upwards [ae_lt_top (measurable_leftAverage η hf_meas.enorm)
      (by rw [hL]; exact hf_int.hasFiniteIntegral.ne)] with q hq
    have havg : leftAverage H η (fun x => ‖f x‖ₑ) q = ∫⁻ u : H, ‖f ((u : G) * q.out⁻¹)‖ₑ ∂η := by
      have := leftAverage_projection η hf_meas.enorm q.out⁻¹
      rwa [inverseCoset_out_inv H q] at this
    rw [havg] at hq
    exact ⟨(hf_meas.comp (continuous_subtype_val.mul continuous_const).measurable).aestronglyMeasurable,
      hq⟩
  have hsplit (z : ℂ) : z =
      ((max z.re 0 : ℝ) - (max (-z.re) 0 : ℝ) : ℂ) +
        Complex.I * ((max z.im 0 : ℝ) - (max (-z.im) 0 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hq_eq : (fun q : G ⧸ H => ∫ u : H, f ((u : G) * q.out⁻¹) ∂η) =ᵐ[ν] fun q =>
      (((∫ u : H, max (f ((u : G) * q.out⁻¹)).re 0 ∂η) -
        (∫ u : H, max (-(f ((u : G) * q.out⁻¹)).re) 0 ∂η)) : ℂ) +
      Complex.I * (((∫ u : H, max (f ((u : G) * q.out⁻¹)).im 0 ∂η) -
        (∫ u : H, max (-(f ((u : G) * q.out⁻¹)).im) 0 ∂η)) : ℂ) := by
    filter_upwards [hae_fu] with q hq
    have hint_part (g : G → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
        (hg_le : ∀ x, g x ≤ ‖f x‖) : Integrable (fun u : H => g ((u : G) * q.out⁻¹)) η :=
      hq.norm.mono' (hg_meas.comp (continuous_subtype_val.mul continuous_const).measurable).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le _)
    have h1 := hint_part (fun x => max (f x).re 0)
      ((Complex.continuous_re.measurable.comp hf_meas).max measurable_const)
      (fun _ => le_max_right _ _) (fun x => max_le (Complex.re_le_norm _) (norm_nonneg _))
    have h2 := hint_part (fun x => max (-(f x).re) 0)
      (((Complex.continuous_re.measurable.comp hf_meas).neg).max measurable_const)
      (fun _ => le_max_right _ _)
      (fun x => max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _))
    have h3 := hint_part (fun x => max (f x).im 0)
      ((Complex.continuous_im.measurable.comp hf_meas).max measurable_const)
      (fun _ => le_max_right _ _) (fun x => max_le (Complex.im_le_norm _) (norm_nonneg _))
    have h4 := hint_part (fun x => max (-(f x).im) 0)
      (((Complex.continuous_im.measurable.comp hf_meas).neg).max measurable_const)
      (fun _ => le_max_right _ _)
      (fun x => max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _))
    calc ∫ u : H, f ((u : G) * q.out⁻¹) ∂η
        = ∫ u : H,
            (((max (f ((u : G) * q.out⁻¹)).re 0 : ℝ) - (max (-(f ((u : G) * q.out⁻¹)).re) 0 : ℝ) : ℂ) +
              Complex.I * ((max (f ((u : G) * q.out⁻¹)).im 0 : ℝ) -
                (max (-(f ((u : G) * q.out⁻¹)).im) 0 : ℝ) : ℂ)) ∂η :=
          integral_congr_ae (Eventually.of_forall fun u => hsplit _)
      _ = _ := by
          have hof {r : H → ℝ} (hr : Integrable r η) :
              (∫ u : H, ((r u : ℝ) : ℂ) ∂η) = ((∫ u : H, r u ∂η : ℝ) : ℂ) :=
            Complex.ofRealCLM.integral_comp_comm hr
          rw [integral_add (μ := η)
              (f := fun u : H => ((max (f ((u : G) * q.out⁻¹)).re 0 : ℝ) : ℂ) -
                ((max (-(f ((u : G) * q.out⁻¹)).re) 0 : ℝ) : ℂ))
              (g := fun u : H => Complex.I *
                (((max (f ((u : G) * q.out⁻¹)).im 0 : ℝ) : ℂ) -
                  ((max (-(f ((u : G) * q.out⁻¹)).im) 0 : ℝ) : ℂ)))
              (h1.ofReal.sub h2.ofReal) ((h3.ofReal.sub h4.ofReal).const_mul Complex.I),
            integral_sub h1.ofReal h2.ofReal, integral_const_mul, integral_sub h3.ofReal h4.ofReal,
            hof h1, hof h2, hof h3, hof h4]
  have hofν {r : G ⧸ H → ℝ} (hr : Integrable r ν) :
      (∫ a : G ⧸ H, ((r a : ℝ) : ℂ) ∂ν) = ((∫ a : G ⧸ H, r a ∂ν : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hr
  rw [integral_congr_ae hq_eq,
    integral_add (μ := ν)
      (f := fun a : G ⧸ H => ((∫ u : H, max (f ((u : G) * a.out⁻¹)).re 0 ∂η : ℝ) : ℂ) -
        ((∫ u : H, max (-(f ((u : G) * a.out⁻¹)).re) 0 ∂η : ℝ) : ℂ))
      (g := fun a : G ⧸ H => Complex.I *
        (((∫ u : H, max (f ((u : G) * a.out⁻¹)).im 0 ∂η : ℝ) : ℂ) -
          ((∫ u : H, max (-(f ((u : G) * a.out⁻¹)).im) 0 ∂η : ℝ) : ℂ)))
      (hrp.1.ofReal.sub hrm.1.ofReal) ((hip.1.ofReal.sub him.1.ofReal).const_mul Complex.I),
    integral_sub hrp.1.ofReal hrm.1.ofReal, integral_const_mul,
    integral_sub hip.1.ofReal him.1.ofReal,
    hofν hrp.1, hofν hrm.1, hofν hip.1, hofν him.1,
    hrp.2, hrm.2, hip.2, him.2]
  have hf_int_part (g : G → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
      (hg_le : ∀ x, g x ≤ ‖f x‖) : Integrable g μ :=
    hf_int.norm.mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le _)
  have hf1 := hf_int_part (fun x => max (f x).re 0)
    ((Complex.continuous_re.measurable.comp hf_meas).max measurable_const)
    (fun _ => le_max_right _ _) (fun x => max_le (Complex.re_le_norm _) (norm_nonneg _))
  have hf2 := hf_int_part (fun x => max (-(f x).re) 0)
    (((Complex.continuous_re.measurable.comp hf_meas).neg).max measurable_const)
    (fun _ => le_max_right _ _)
    (fun x => max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _))
  have hf3 := hf_int_part (fun x => max (f x).im 0)
    ((Complex.continuous_im.measurable.comp hf_meas).max measurable_const)
    (fun _ => le_max_right _ _) (fun x => max_le (Complex.im_le_norm _) (norm_nonneg _))
  have hf4 := hf_int_part (fun x => max (-(f x).im) 0)
    (((Complex.continuous_im.measurable.comp hf_meas).neg).max measurable_const)
    (fun _ => le_max_right _ _)
    (fun x => max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _))
  have h12 : Integrable (fun x => ((max (f x).re 0 : ℝ) : ℂ) - ((max (-(f x).re) 0 : ℝ) : ℂ)) μ :=
    hf1.ofReal.sub hf2.ofReal
  have h34 : Integrable (fun x =>
      Complex.I * (((max (f x).im 0 : ℝ) : ℂ) - ((max (-(f x).im) 0 : ℝ) : ℂ))) μ :=
    (hf3.ofReal.sub hf4.ofReal).const_mul Complex.I
  have hrhs : (∫ x, f x ∂μ) =
      ((∫ x, max (f x).re 0 ∂μ : ℝ) : ℂ) - ((∫ x, max (-(f x).re) 0 ∂μ : ℝ) : ℂ) +
      Complex.I * (((∫ x, max (f x).im 0 ∂μ : ℝ) : ℂ) - ((∫ x, max (-(f x).im) 0 ∂μ : ℝ) : ℂ)) := by
    calc (∫ x, f x ∂μ)
        = ∫ x, (((max (f x).re 0 : ℝ) : ℂ) - ((max (-(f x).re) 0 : ℝ) : ℂ)) +
            Complex.I * (((max (f x).im 0 : ℝ) : ℂ) - ((max (-(f x).im) 0 : ℝ) : ℂ)) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => hsplit (f x))
      _ = (∫ x, ((max (f x).re 0 : ℝ) : ℂ) - ((max (-(f x).re) 0 : ℝ) : ℂ) ∂μ) +
            (∫ x, Complex.I * (((max (f x).im 0 : ℝ) : ℂ) - ((max (-(f x).im) 0 : ℝ) : ℂ)) ∂μ) :=
          integral_add h12 h34
      _ = ((∫ x, max (f x).re 0 ∂μ : ℝ) : ℂ) - ((∫ x, max (-(f x).re) 0 ∂μ : ℝ) : ℂ) +
            Complex.I * (((∫ x, max (f x).im 0 ∂μ : ℝ) : ℂ) - ((∫ x, max (-(f x).im) 0 ∂μ : ℝ) : ℂ)) := by
          have hofμ {r : G → ℝ} (hr : Integrable r μ) :
              (∫ a, (r a : ℂ) ∂μ) = ((∫ a, r a ∂μ : ℝ) : ℂ) :=
            Complex.ofRealCLM.integral_comp_comm hr
          rw [integral_sub hf1.ofReal hf2.ofReal, integral_const_mul, integral_sub hf3.ofReal hf4.ofReal,
            hofμ hf1, hofμ hf2, hofμ hf3, hofμ hf4]
  exact hrhs.symm

/-- The rational upper-unitriangular subgroup `N_2(K)` inside `normOneGL 2 K`. -/
def rationalUnipotent2NormOne (K : Type*) [Field K] [NumberField K] :
    Subgroup (normOneGL 2 K) where
  carrier := {g | ∃ b : K, g = rationalNormOneGL 2 K (upperUnipotent2 b).val}
  one_mem' := ⟨0, by simp [upperUnipotent2_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [← map_mul]; congr 1; exact (congrArg Subtype.val (upperUnipotent2_add a b)).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by
      rw [← map_inv]; congr 1
      apply inv_eq_of_mul_eq_one_right
      change (upperUnipotent2 a * upperUnipotent2 (-a)).val = 1
      rw [← upperUnipotent2_add, add_neg_cancel, upperUnipotent2_zero]; rfl⟩

/-- `unipotent2Domain K` is measurable and has a unique `N_2(K)`-representative in every
left coset of `normOneGL 2 K`. -/
theorem measurableSet_unipotent2Domain : MeasurableSet (unipotent2Domain K) := by
  have : Countable K := countable_numberField K
  have : Countable Kˣ := Units.val_injective.countable
  exact MeasurableSet.iUnion fun α =>
    (MeasurableEquiv.mulLeft _).measurableSet_image.mpr (measurableSet_mirabolicDomain 1 K)

theorem unipotent2Domain_unique (g : normOneGL 2 K) :
    ∃! u : rationalUnipotent2NormOne K, (u : normOneGL 2 K) * g ∈ unipotent2Domain K := by
  obtain ⟨γ, hγ, hγ_uniq⟩ := mirabolicDomain_unique g
  have hfac : ∀ p : mirabolicSubgroup 2 K,
      ∃! pair : Kˣ × K, p.val = (diagFirst2 pair.1)⁻¹ * (upperUnipotent2 pair.2).val := by
    intro p
    obtain ⟨x, α, hx⟩ := mirabolicSubgroup2_eq_upperUnipotent2_mul_diagFirst2 p.property
    refine ⟨(α⁻¹, α.val⁻¹ * x), ?_, ?_⟩
    · have hdiag_inv : (diagFirst2 α⁻¹)⁻¹ = diagFirst2 α := by
        apply inv_eq_of_mul_eq_one_left
        apply Units.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [diagFirst2, Gn.val_diag, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only; rw [hdiag_inv, hx]
      have h := diagFirst2_mul_upperUnipotent2 α (α.val⁻¹ * x)
      rw [show (α.val : K) * (α.val⁻¹ * x) = x by field_simp [α.ne_zero]] at h
      exact h.symm
    · rintro ⟨β, y⟩ hβy
      have hmat : ((diagFirst2 β)⁻¹ * (upperUnipotent2 y).val).val =
          ((upperUnipotent2 x).val * diagFirst2 α).val := by
        rw [← hβy, hx]
      have h00 := congrFun (congrFun hmat 0) 0
      have h01 := congrFun (congrFun hmat 0) 1
      have hdiag_inv_eq (γ : Kˣ) : (diagFirst2 γ)⁻¹ = diagFirst2 γ⁻¹ := by
        apply inv_eq_of_mul_eq_one_left
        apply Units.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [diagFirst2, Gn.val_diag, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hdiag_inv_eq β] at h00 h01
      have hβ_eq : β = α⁻¹ := by
        have h00' : (β⁻¹ : Kˣ).val = α.val := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, diagFirst2, Gn.val_diag,
            upperUnipotent2_apply_zero_zero, upperUnipotent2_apply_zero_one,
            upperUnipotent2_apply_one_zero, upperUnipotent2_apply_one_one] using h00
        exact inv_eq_iff_eq_inv.mp (Units.ext h00')
      subst hβ_eq
      have hy_eq : y = α.val⁻¹ * x := by
        have h01' : α.val * y = x := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, diagFirst2, Gn.val_diag,
            upperUnipotent2_apply_zero_zero, upperUnipotent2_apply_zero_one,
            upperUnipotent2_apply_one_zero, upperUnipotent2_apply_one_one] using h01
        rw [← h01', ← mul_assoc, inv_mul_cancel₀ α.ne_zero, one_mul]
      subst hy_eq; rfl
  obtain ⟨p, hp⟩ := γ.property
  obtain ⟨⟨α, b⟩, hγ_eq, huniq_ab⟩ := hfac p
  refine ⟨⟨rationalNormOneGL 2 K (upperUnipotent2 b).val, ⟨b, rfl⟩⟩, ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨α, γ.val * g, hγ, ?_⟩
    change rationalNormOneGL 2 K (diagFirst2 α) * (γ.val * g) =
      rationalNormOneGL 2 K (upperUnipotent2 b).val * g
    rw [← hp]
    change rationalNormOneGL 2 K (diagFirst2 α) * (rationalNormOneGL 2 K p.val * g) = _
    rw [← mul_assoc, ← map_mul, hγ_eq, ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨_, b', rfl⟩ hb'
    obtain ⟨β, m, hm, hbm⟩ := Set.mem_iUnion.mp hb'
    have hq_mem : rationalNormOneGL 2 K ((diagFirst2 β)⁻¹ * (upperUnipotent2 b').val) * g ∈
        mirabolicDomain 1 K := by
      have hmul : rationalNormOneGL 2 K ((diagFirst2 β)⁻¹ * (upperUnipotent2 b').val) * g = m := by
        rw [map_mul, map_inv, mul_assoc]
        have := congrArg (fun y => (rationalNormOneGL 2 K (diagFirst2 β))⁻¹ * y) hbm
        simpa [mul_assoc] using this.symm
      rwa [hmul]
    have hq_sub : (diagFirst2 β)⁻¹ * (upperUnipotent2 b').val ∈ mirabolicSubgroup 2 K :=
      mul_mem (inv_mem (diagFirst2_mem_mirabolicSubgroup β))
        (N_le_mirabolicSubgroup 2 K (upperUnipotent2 b').property)
    have hγ_eq' := hγ_uniq ⟨rationalNormOneGL 2 K ((diagFirst2 β)⁻¹ * (upperUnipotent2 b').val),
      ⟨⟨_, hq_sub⟩, rfl⟩⟩ hq_mem
    have hrat : (diagFirst2 β)⁻¹ * (upperUnipotent2 b').val = p.val := by
      have hv := congrArg (fun u : rationalMirabolicNormOne 1 K => u.val.val) hγ_eq'
      rw [← hp] at hv
      exact rationalGL_injective 2 K hv
    have hpair : (β, b') = (α, b) := huniq_ab (β, b') hrat.symm
    have hb_eq : b' = b := congrArg Prod.snd hpair
    exact Subtype.ext (by rw [hb_eq])

private theorem diagFirst2_conj_mem_adelicUnipotent2NormOne
    (α : Kˣ) (u : adelicUnipotent2NormOne K) :
    rationalNormOneGL 2 K (diagFirst2 α) * u.val * (rationalNormOneGL 2 K (diagFirst2 α))⁻¹ ∈
      adelicUnipotent2NormOne K := by
  let x : Adele K := u.val.val.val 0 1
  let y : Adele K := algebraMap K (Adele K) α.val * x
  have hu_val : u.val.val = (upperUnipotent2 x).val := by
    apply Units.ext; refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact u.property.1.trans (upperUnipotent2_apply_zero_zero x).symm
    · exact (upperUnipotent2_apply_zero_one x).symm
    · exact u.property.2.1.trans (upperUnipotent2_apply_one_zero x).symm
    · exact u.property.2.2.trans (upperUnipotent2_apply_one_one x).symm
  have hconj_val : rationalGL 2 K (diagFirst2 α) * u.val.val *
      (rationalGL 2 K (diagFirst2 α))⁻¹ = (upperUnipotent2 y).val := by
    rw [hu_val, rationalGL_diagFirst2_mul_upperUnipotent2, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · change (rationalGL 2 K (diagFirst2 α) * u.val.val * (rationalGL 2 K (diagFirst2 α))⁻¹).val 0 0 = 1
    rw [hconj_val]; exact upperUnipotent2_apply_zero_zero y
  · change (rationalGL 2 K (diagFirst2 α) * u.val.val * (rationalGL 2 K (diagFirst2 α))⁻¹).val 1 0 = 0
    rw [hconj_val]; exact upperUnipotent2_apply_one_zero y
  · change (rationalGL 2 K (diagFirst2 α) * u.val.val * (rationalGL 2 K (diagFirst2 α))⁻¹).val 1 1 = 1
    rw [hconj_val]; exact upperUnipotent2_apply_one_one y

private theorem normOneIdeleDet_diagFirst2 (α : Kˣ) :
    normOneIdeleDet K 2 (rationalNormOneGL 2 K (diagFirst2 α)) =
      ⟨Idele.diag α, Idele.moduleCharacter_diag α⟩ := by
  apply Subtype.ext; apply Idele.unitsEquiv.injective
  apply Units.ext
  change ((rationalGL 2 K (diagFirst2 α)).val).det = Idele.toAdele (Idele.diag α)
  rw [Matrix.det_fin_two]
  simp [diagFirst2, rationalGL, Idele.diag, Idele.toAdele]

private theorem normOneIdeleDet_upperUnipotent2 (c : K) :
    normOneIdeleDet K 2 (rationalNormOneGL 2 K (upperUnipotent2 c).val) = 1 := by
  apply Subtype.ext; apply Idele.unitsEquiv.injective; apply Units.ext
  change ((rationalGL 2 K (upperUnipotent2 c).val).val).det = 1
  rw [Matrix.det_fin_two]
  simp [upperUnipotent2_apply_zero_zero, upperUnipotent2_apply_zero_one,
    upperUnipotent2_apply_one_zero, upperUnipotent2_apply_one_one]

private theorem isFundamentalDomain_mirabolic2_split
    (μ : Measure (normOneGL 2 K)) [μ.IsHaarMeasure]
    [SecondCountableTopology (IdeleNormOne K)] [LocallyCompactSpace (IdeleNormOne K)]
    [Countable K] [Countable Kˣ]
    (hD1_meas : MeasurableSet (exactDomain (principalNormOne K)))
    (hdet_cont : Continuous (normOneIdeleDet K 2)) :
    IsFundamentalDomain (rationalMirabolicNormOne 1 K)
      (unipotent2Domain K ∩ (normOneIdeleDet K 2) ⁻¹' exactDomain (principalNormOne K)) μ := by
  have hM0_meas : MeasurableSet
      (unipotent2Domain K ∩ (normOneIdeleDet K 2) ⁻¹' exactDomain (principalNormOne K)) :=
    measurableSet_unipotent2Domain.inter (hD1_meas.preimage hdet_cont.measurable)
  refine .mk' hM0_meas.nullMeasurableSet fun g => ?_
  obtain ⟨⟨_, α, rfl⟩, hα_mem, hα_uniq⟩ :=
    DiscreteQuotient.exactDomain_unique (principalNormOne K) (normOneIdeleDet K 2 g)
  obtain ⟨⟨_, b, rfl⟩, hb_mem, hb_uniq⟩ :=
    unipotent2Domain_unique (rationalNormOneGL 2 K (diagFirst2 α) * g)
  have hp_sub : (upperUnipotent2 b).val * diagFirst2 α ∈ mirabolicSubgroup 2 K :=
    mul_mem (N_le_mirabolicSubgroup 2 K (upperUnipotent2 b).property)
      (diagFirst2_mem_mirabolicSubgroup α)
  refine ⟨⟨rationalNormOneGL 2 K ((upperUnipotent2 b).val * diagFirst2 α), ⟨⟨_, hp_sub⟩, rfl⟩⟩,
    ⟨?_, ?_⟩, ?_⟩
  · change rationalNormOneGL 2 K ((upperUnipotent2 b).val * diagFirst2 α) * g ∈ unipotent2Domain K
    rw [map_mul, mul_assoc]; exact hb_mem
  · change normOneIdeleDet K 2 (rationalNormOneGL 2 K ((upperUnipotent2 b).val * diagFirst2 α) * g) ∈
      exactDomain (principalNormOne K)
    rw [map_mul, map_mul, map_mul, normOneIdeleDet_upperUnipotent2 b, one_mul,
      normOneIdeleDet_diagFirst2]
    exact hα_mem
  · rintro q ⟨hq_u, hq_d⟩
    obtain ⟨⟨q₀, hq₀⟩, hq_def⟩ := q.property
    have hq_val : q.val = rationalNormOneGL 2 K q₀ := hq_def.symm
    change q.val * g ∈ unipotent2Domain K at hq_u
    change q.val * g ∈ (normOneIdeleDet K 2) ⁻¹' exactDomain (principalNormOne K) at hq_d
    rw [hq_val] at hq_u hq_d
    obtain ⟨b', α', hq_eq⟩ := mirabolicSubgroup2_eq_upperUnipotent2_mul_diagFirst2 hq₀
    let dα' : IdeleNormOne K := ⟨Idele.diag α', Idele.moduleCharacter_diag α'⟩
    have hdet_q : normOneIdeleDet K 2 (rationalNormOneGL 2 K q₀ * g) =
        dα' * normOneIdeleDet K 2 g := by
      rw [hq_eq, map_mul, map_mul, map_mul, normOneIdeleDet_upperUnipotent2 b', one_mul,
        normOneIdeleDet_diagFirst2]
    have hα_eq' := hα_uniq ⟨dα', α', rfl⟩ (by
      change dα' * normOneIdeleDet K 2 g ∈ exactDomain (principalNormOne K)
      rwa [← hdet_q])
    have hα_val : α' = α :=
      Idele.diag_injective (congrArg (fun u => u.val.val) hα_eq')
    have hb_mem' : rationalNormOneGL 2 K (upperUnipotent2 b').val ∈ rationalUnipotent2NormOne K :=
      ⟨b', rfl⟩
    have hb_eq' := hb_uniq ⟨rationalNormOneGL 2 K (upperUnipotent2 b').val, hb_mem'⟩ (by
      have hmul : rationalNormOneGL 2 K (upperUnipotent2 b').val *
          (rationalNormOneGL 2 K (diagFirst2 α) * g) = rationalNormOneGL 2 K q₀ * g := by
        rw [← mul_assoc, ← map_mul, ← hα_val, ← hq_eq]
      dsimp only
      rwa [hmul])
    have hb_val : b' = b := by
      have hv := congrArg (fun u : rationalUnipotent2NormOne K => (u.val.val.val) 0 1) hb_eq'
      simpa [upperUnipotent2, rationalGL] using hv
    exact Subtype.ext (hq_val.trans (by rw [hq_eq, hb_val, hα_val]))

private theorem eq_of_diag_mul_mem_exactDomain
    [SecondCountableTopology (IdeleNormOne K)] [LocallyCompactSpace (IdeleNormOne K)]
    {α β : Kˣ} {d₁ d₂ : IdeleNormOne K}
    (hd₁ : d₁ ∈ exactDomain (principalNormOne K))
    (hd₂ : d₂ ∈ exactDomain (principalNormOne K))
    (heq : ⟨Idele.diag α, Idele.moduleCharacter_diag α⟩ * d₁ =
      ⟨Idele.diag β, Idele.moduleCharacter_diag β⟩ * d₂) :
    α = β := by
  have h2 : (⟨Idele.diag (β⁻¹ * α), Idele.moduleCharacter_diag _⟩ : IdeleNormOne K) * d₁ = d₂ := by
    apply Subtype.ext
    have hv := congrArg Subtype.val heq
    change Idele.diag α * d₁.val = Idele.diag β * d₂.val at hv
    change Idele.diag (β⁻¹ * α) * d₁.val = d₂.val
    rw [map_mul, map_inv, mul_assoc, hv, ← mul_assoc, inv_mul_cancel, one_mul]
  have hu := (DiscreteQuotient.exactDomain_unique (principalNormOne K) d₁).unique
    (y₁ := 1) (y₂ := ⟨⟨Idele.diag (β⁻¹ * α), Idele.moduleCharacter_diag _⟩, β⁻¹ * α, rfl⟩)
    (by change (1 : IdeleNormOne K) * d₁ ∈ _; rwa [one_mul])
    (by change (⟨Idele.diag (β⁻¹ * α), Idele.moduleCharacter_diag _⟩ : IdeleNormOne K) * d₁ ∈ _
        rwa [h2])
  have hαβ : β⁻¹ * α = 1 :=
    Idele.diag_injective (by
      have hv : (1 : Idele K) = Idele.diag (β⁻¹ * α) := congrArg (fun u => u.val.val) hu
      exact hv.symm)
  exact (eq_of_inv_mul_eq_one hαβ).symm

private theorem continuous_of_mem_schwartzBruhat {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {Φ : (Fin m → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin m) K) :
    Continuous Φ := by
  induction hΦ using Submodule.span_induction with
  | mem _ hf => obtain ⟨T, rfl⟩ := hf; exact T.continuous
  | zero => exact continuous_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact continuous_const.mul ha

private theorem continuous_setIntegral_of_compact_superset_local
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y]
    {μ : Measure X} {s : Set X} (hs_meas : MeasurableSet s)
    (hs_lt_top : μ s < ⊤) (hvol_one : μ.real s = 1)
    {S_comp : Set X} (hS_comp : IsCompact S_comp) (hsS : s ⊆ S_comp)
    {F : X → Y → ℂ} (hF : Continuous (fun p : X × Y => F p.1 p.2)) :
    Continuous (fun y : Y => ∫ x in s, F x y ∂μ) := by
  have hint : ∀ y : Y, IntegrableOn (fun x => F x y) s μ := by
    intro y
    have hfy_cont : Continuous (fun x : X => F x y) :=
      hF.comp (continuous_id.prodMk continuous_const)
    let Cy : ℝ := sSup (insert 0 ((fun x : X => ‖F x y‖) '' S_comp))
    have hbdd : BddAbove (insert 0 ((fun x : X => ‖F x y‖) '' S_comp)) :=
      ((hS_comp.image hfy_cont.norm).bddAbove).insert 0
    refine IntegrableOn.of_bound hs_lt_top hfy_cont.aestronglyMeasurable Cy ?_
    rw [ae_restrict_iff' hs_meas]
    exact Eventually.of_forall fun x hx =>
      le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨x, hsS hx, rfl⟩)
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hdiff_cont : Continuous (fun p : X × Y => ‖F p.1 p.2 - F p.1 y₀‖) :=
    (hF.sub (hF.comp (continuous_fst.prodMk continuous_const))).norm
  have htube : ∀ x ∈ S_comp,
      {p : X × Y | ‖F p.1 p.2 - F p.1 y₀‖ < ε / 2} ∈ 𝓝 (x, y₀) := by
    intro x _
    refine (isOpen_lt hdiff_cont continuous_const).mem_nhds ?_
    change ‖F x y₀ - F x y₀‖ < ε / 2
    rw [sub_self, norm_zero]
    exact half_pos hε
  choose Ux Vx hUx_open hUx_mem hVx_open hVx_mem hsub using fun x (hx : x ∈ S_comp) =>
    mem_nhds_prod_iff'.mp (htube x hx)
  obtain ⟨G, hG_cov⟩ := hS_comp.elim_nhds_subcover'
    (fun x hx => Ux x hx) (fun x hx => (hUx_open x hx).mem_nhds (hUx_mem x hx))
  have hV_nhds : (⋂ i ∈ G, Vx i.1 i.2) ∈ 𝓝 y₀ :=
    (biInter_finset_mem G).mpr fun i _ => (hVx_open i.1 i.2).mem_nhds (hVx_mem i.1 i.2)
  filter_upwards [hV_nhds] with y hy
  have hpt_le : ∀ x ∈ s, ‖F x y - F x y₀‖ ≤ ε / 2 := by
    intro x hx
    obtain ⟨i, hiG, hxi⟩ := Set.mem_iUnion₂.mp (hG_cov (hsS hx))
    have hyi : y ∈ Vx i.1 i.2 := Set.mem_iInter₂.mp hy i hiG
    have hmem : (x, y) ∈ Ux i.1 i.2 ×ˢ Vx i.1 i.2 := ⟨hxi, hyi⟩
    have hlt : ‖F x y - F x y₀‖ < ε / 2 := hsub i.1 i.2 hmem
    exact le_of_lt hlt
  rw [dist_eq_norm, ← integral_sub (hint y) (hint y₀)]
  calc ‖∫ x in s, (F x y - F x y₀) ∂μ‖
      ≤ (ε / 2) * μ.real s := norm_setIntegral_le_of_norm_le_const hs_lt_top hpt_le
    _ = ε / 2 := by rw [hvol_one, mul_one]
    _ < ε := half_lt_self hε

private theorem continuous_rowScaleRight2 (t : Idele K) (e₀ : Fin 2 → Adele K) :
    Continuous (fun g : normOneGL 2 K => rowScaleRight t g.val e₀) := by
  refine continuous_pi fun j => continuous_const.mul ?_
  have hM : Continuous (fun g : normOneGL 2 K =>
      (g.val.val : Matrix (Fin 2) (Fin 2) (Adele K))) :=
    (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Adele K))).comp continuous_subtype_val
  change Continuous (fun g : normOneGL 2 K => ∑ i : Fin 2, e₀ i * g.val.val i j)
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hM))

private theorem adelicUnipotent2NormOne_eq_upperUnipotent2 (v : adelicUnipotent2NormOne K) :
    v.val.val = (upperUnipotent2 (v.val.val.val 0 1)).val := by
  apply Units.ext; refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact v.property.1.trans (upperUnipotent2_apply_zero_zero _).symm
  · exact (upperUnipotent2_apply_zero_one _).symm
  · exact v.property.2.1.trans (upperUnipotent2_apply_one_zero _).symm
  · exact v.property.2.2.trans (upperUnipotent2_apply_one_one _).symm

private theorem rowScaleRight2_rationalMirabolic_mul (t : Idele K)
    {p₀ : GeneralLinearGroup (Fin 2) K} (hp₀ : p₀ ∈ mirabolicSubgroup 2 K)
    (g : AdelicGL 2 K) :
    let e₀ := diagVec (Fin 2) K (lastMatrixRow 1)
    rowScaleRight t (rationalGL 2 K p₀ * g) e₀ = rowScaleRight t g e₀ := by
  intro e₀
  have hp_last : lastMatrixRow p₀ = lastMatrixRow 1 :=
    (mem_mirabolicSubgroup_iff_lastMatrixRow p₀).mp hp₀
  have heq_row : e₀ ᵥ* (rationalGL 2 K p₀).val = e₀ := by
    funext i
    have hi := congrFun hp_last i
    simpa [e₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two, diagVec, rationalGL,
      lastMatrixRow, Matrix.one_apply, _root_.map_sum, RingHom.map_mul] using
      congrArg (algebraMap K (Adele K)) hi
  funext j; dsimp only [rowScaleRight]; congr 1
  have hmul : (rationalGL 2 K p₀ * g).val = (rationalGL 2 K p₀).val * g.val := rfl
  rw [hmul, ← Matrix.vecMul_vecMul, heq_row]

private theorem rowScaleRight2_unipotent_mul (t : Idele K) (e₀ : Fin 2 → Adele K)
    (he₀ : e₀ = diagVec (Fin 2) K (lastMatrixRow 1))
    (u : adelicUnipotent2NormOne K) (g : normOneGL 2 K) :
    rowScaleRight t (u.val * g).val e₀ = rowScaleRight t g.val e₀ := by
  subst he₀
  funext j
  have hmul : (u.val.val * g.val).val 1 j = g.val.val 1 j := by
    change (u.val.val.val * g.val.val) 1 j = g.val.val 1 j
    rw [Matrix.mul_apply, Fin.sum_univ_two, u.property.2.1, u.property.2.2]; simp
  dsimp only [rowScaleRight]
  simp only [diagVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, lastMatrixRow]
  change Idele.toAdele t * (algebraMap K (Adele K) 0 * (u.val.val * g.val).val 0 j +
      algebraMap K (Adele K) 1 * (u.val.val * g.val).val 1 j) =
    Idele.toAdele t * (algebraMap K (Adele K) 0 * g.val.val 0 j +
      algebraMap K (Adele K) 1 * g.val.val 1 j)
  simp [hmul]

private theorem whittakerPair_out_eq
    {φ₁ φ₂ : AdelicGL 2 K → ℂ}
    (hmir₁ : IsLeftMirabolicInvariant φ₁) (hmir₂ : IsLeftMirabolicInvariant φ₂)
    (t : Idele K) (Φ : (Fin 2 → Adele K) → ℂ) (g : normOneGL 2 K) :
    let H := adelicUnipotent2NormOne K
    let e₀ := diagVec (Fin 2) K (lastMatrixRow 1)
    let qg := (inverseCoset H g).out⁻¹
    (globalWhittakerCoeff φ₁ qg.val * starRingEnd ℂ (globalWhittakerCoeff φ₂ qg.val)) *
      Φ (rowScaleRight t qg.val e₀) =
    (globalWhittakerCoeff φ₁ g.val * starRingEnd ℂ (globalWhittakerCoeff φ₂ g.val)) *
      Φ (rowScaleRight t g.val e₀) := by
  intro H e₀ qg
  have heq_ic : inverseCoset H qg = inverseCoset H g := inverseCoset_out_inv H (inverseCoset H g)
  obtain ⟨u, hu_eq⟩ := (inverseCoset_eq_iff H qg g).mp heq_ic
  have hqg_eq : qg = (u⁻¹ : H).val * g := by
    rw [hu_eq]; change qg = u.val⁻¹ * (u.val * qg); group
  let v : H := u⁻¹
  let u₀ : Gn.N 2 (Adele K) := upperUnipotent2 (v.val.val.val 0 1)
  have hv_eq : v.val.val = u₀.val := adelicUnipotent2NormOne_eq_upperUnipotent2 v
  rw [hqg_eq, rowScaleRight2_unipotent_mul t e₀ rfl v g]
  have hu1 := globalWhittakerCoeff_unipotent_mul
    (fun γ h => hmir₁ (N_le_mirabolicSubgroup 2 K γ.property) h) u₀ g.val
  have hu2 := globalWhittakerCoeff_unipotent_mul
    (fun γ h => hmir₂ (N_le_mirabolicSubgroup 2 K γ.property) h) u₀ g.val
  congr 1
  change globalWhittakerCoeff φ₁ (v.val.val * g.val) *
      starRingEnd ℂ (globalWhittakerCoeff φ₂ (v.val.val * g.val)) = _
  rw [hv_eq, hu1, hu2, map_mul]
  have hunit : (globalGenericChar 2 K u₀ : ℂ) *
      starRingEnd ℂ (globalGenericChar 2 K u₀ : ℂ) = 1 := by
    rw [globalGenericChar_val, Complex.mul_conj', Adele.norm_psi]; norm_num
  calc ((globalGenericChar 2 K u₀ : ℂ) * globalWhittakerCoeff φ₁ g.val) *
        (starRingEnd ℂ (globalGenericChar 2 K u₀ : ℂ) *
          starRingEnd ℂ (globalWhittakerCoeff φ₂ g.val))
      = ((globalGenericChar 2 K u₀ : ℂ) * starRingEnd ℂ (globalGenericChar 2 K u₀ : ℂ)) *
          (globalWhittakerCoeff φ₁ g.val * starRingEnd ℂ (globalWhittakerCoeff φ₂ g.val)) := by ring
    _ = _ := by rw [hunit, one_mul]

private theorem unipotent2Domain_fiber_unique (g : normOneGL 2 K) :
    ∀ x : Adele K, ∃! h : Adele.principal K,
      h +ᵥ x ∈ {y : Adele K | (upperUnipotent2NormOne K y).val * g ∈ unipotent2Domain K} := by
  have hu2_add (a x : Adele K) :
      (upperUnipotent2NormOne K (a + x)).val =
        (upperUnipotent2NormOne K a).val * (upperUnipotent2NormOne K x).val := by
    apply Subtype.ext
    change (upperUnipotent2 (a + x)).val = (upperUnipotent2 a).val * (upperUnipotent2 x).val
    rw [upperUnipotent2_add]; rfl
  have hrat_u2 (b : K) :
      (upperUnipotent2NormOne K (algebraMap K (Adele K) b)).val =
        rationalNormOneGL 2 K (upperUnipotent2 b).val :=
    Subtype.ext (rationalGL_upperUnipotent2 b).symm
  intro x
  obtain ⟨⟨_, b, rfl⟩, hb, hb_uniq⟩ :=
    unipotent2Domain_unique ((upperUnipotent2NormOne K x).val * g)
  refine ⟨⟨algebraMap K (Adele K) b, b, rfl⟩, ?_, ?_⟩
  · change (upperUnipotent2NormOne K (algebraMap K (Adele K) b + x)).val * g ∈
      unipotent2Domain K
    rw [hu2_add, hrat_u2, mul_assoc]; exact hb
  · rintro ⟨_, b', rfl⟩ hb'
    have hmem' : (rationalNormOneGL 2 K (upperUnipotent2 b').val : normOneGL 2 K) *
        ((upperUnipotent2NormOne K x).val * g) ∈ unipotent2Domain K := by
      rw [← mul_assoc, ← hrat_u2, ← hu2_add]; exact hb'
    have heq := hb_uniq ⟨rationalNormOneGL 2 K (upperUnipotent2 b').val, b', rfl⟩ hmem'
    have hv : b' = b := by
      have := congrArg (fun u : rationalUnipotent2NormOne K => (u.val.val.val) 0 1) heq
      simpa [upperUnipotent2, rationalGL] using this
    exact Subtype.ext (by rw [hv])

private theorem globalGenericChar2_norm_one (u₀ : Gn.N 2 (Adele K)) :
    ‖(globalGenericChar 2 K u₀ : ℂ)‖ = 1 := by
  rw [globalGenericChar_val, Adele.norm_psi]

private theorem continuous_globalWhittakerCoeff2
    {φ : AdelicGL 2 K → ℂ} (hcont : Continuous φ)
    (hmir : IsLeftMirabolicInvariant φ) :
    Continuous (globalWhittakerCoeff φ) := by
  obtain ⟨S_comp, hS_comp, hS_cov⟩ := Adele.compact_reps K
  obtain ⟨s₀, hs₀S, hs₀_meas, hs₀_uniq⟩ :=
    Thesis.tile_add (Adele.principal K) S_comp hS_comp.measurableSet fun x => by
      obtain ⟨a, ha⟩ := hS_cov x
      exact ⟨-(Adele.principalEquiv K a), by
        change -(algebraMap K (Adele K) a) + x ∈ S_comp
        rwa [add_comm, ← sub_eq_add_neg]⟩
  have hs₀_dom : IsAddFundamentalDomain (Adele.principal K) s₀ (Adele.dx K) :=
    .mk' hs₀_meas.nullMeasurableSet hs₀_uniq
  have hvol : Adele.dx K s₀ = 1 := adele_dx_domain_eq_one hs₀_dom
  have heq : globalWhittakerCoeff φ =
      fun g => ∫ x in s₀, φ ((upperUnipotent2 x).val * g) * Adele.psi (-x) ∂Adele.dx K :=
    funext fun g => globalWhittakerCoeff2_eq_adeleIntegral hs₀_meas hs₀_uniq
      (fun γ h => hmir (N_le_mirabolicSubgroup 2 K γ.property) h) g
  rw [heq]
  exact continuous_setIntegral_of_compact_superset_local hs₀_meas
    (by rw [hvol]; exact ENNReal.one_lt_top)
    (by rw [Measure.real_def, hvol, ENNReal.toReal_one])
    hS_comp hs₀S
    ((hcont.comp ((continuous_subtype_val.comp (continuous_upperUnipotent2.comp continuous_fst)).mul
      continuous_snd)).mul (Adele.continuous_psi.comp (continuous_neg.comp continuous_fst)))

private theorem rankTwo_whittaker_sq_lt_top
    {μ : Measure (normOneGL 2 K)} [μ.IsHaarMeasure]
    [SecondCountableTopology (IdeleNormOne K)]
    [LocallyCompactSpace (IdeleNormOne K)]
    [OpensMeasurableSpace (normOneGL 2 K ⧸ adelicUnipotent2NormOne K)]
    {Φ : (Fin 2 → Adele K) → ℂ} (hΦ_cont_global : Continuous Φ)
    (t : Idele K)
    (φ : GlobalRapidInput μ) (hcont : Continuous φ.toFun)
    (ht_Fφ : IntegrableOn (fun g : normOneGL 2 K =>
      (φ.toFun g.val * starRingEnd ℂ (φ.toFun g.val)) *
        Φ (rowScaleRight t g.val (diagVec (Fin 2) K (lastMatrixRow 1))))
      (mirabolicDomain 1 K) μ)
    (hD1_meas : MeasurableSet (DiscreteQuotient.exactDomain (principalNormOne K)))
    (hdet_cont : Continuous (normOneIdeleDet K 2)) :
    let H := adelicUnipotent2NormOne K
    let e₀ := diagVec (Fin 2) K (lastMatrixRow 1)
    let D₁ := DiscreteQuotient.exactDomain (principalNormOne K)
    let Q₀ : Set (normOneGL 2 K ⧸ H) := {q | normOneIdeleDet K 2 q.out⁻¹ ∈ D₁}
    (∫⁻ q in Q₀, (∑' α : Kˣ,
        ‖globalWhittakerCoeff φ.toFun
          (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
        ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ ∂unipotent2QuotientMeasure μ) < ⊤ := by
  intro H e₀ D₁ Q₀
  have : Countable K := countable_numberField K
  have : Countable Kˣ := Units.val_injective.countable
  have : Countable (GeneralLinearGroup (Fin 2) K) :=
    Function.Injective.countable (f := fun g : GeneralLinearGroup (Fin 2) K => fun i j => g.val i j)
      (fun g h hgh => Units.ext (Matrix.ext fun i j => congrFun (congrFun hgh i) j))
  have : Countable (rationalMirabolicNormOne 1 K) :=
    Function.Surjective.countable (f := fun p : mirabolicSubgroup 2 K =>
      (⟨rationalNormOneGL 2 K p.val, ⟨p, rfl⟩⟩ : rationalMirabolicNormOne 1 K))
      (fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩)
  let ν := unipotent2QuotientMeasure μ
  let M₀ : Set (normOneGL 2 K) := unipotent2Domain K ∩ (normOneIdeleDet K 2) ⁻¹' D₁
  have hM0_meas : MeasurableSet M₀ :=
    measurableSet_unipotent2Domain.inter (hD1_meas.preimage hdet_cont.measurable)
  have hM0_dom : IsFundamentalDomain (rationalMirabolicNormOne 1 K) M₀ μ :=
    isFundamentalDomain_mirabolic2_split μ hD1_meas hdet_cont
  have hdet_eq_of_rel (g₁ g₂ : normOneGL 2 K) (hr : g₁⁻¹ * g₂ ∈ H) :
      normOneIdeleDet K 2 g₁⁻¹ = normOneIdeleDet K 2 g₂⁻¹ := by
    have h1 : g₂⁻¹ = (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹ := by group
    rw [h1, map_mul]
    have hmem : (g₁⁻¹ * g₂)⁻¹ ∈ H := H.inv_mem hr
    have hdet1 : normOneIdeleDet K 2 (g₁⁻¹ * g₂)⁻¹ = 1 := by
      apply Subtype.ext; apply Idele.unitsEquiv.injective
      change GeneralLinearGroup.det (g₁⁻¹ * g₂)⁻¹.val = 1
      apply Units.ext
      change ((g₁⁻¹ * g₂)⁻¹.val.val : Matrix (Fin 2) (Fin 2) (Adele K)).det = 1
      rw [Matrix.det_fin_two, hmem.1, hmem.2.1, hmem.2.2]; simp
    rw [hdet1, one_mul]
  let detQ : normOneGL 2 K ⧸ H → IdeleNormOne K :=
    Quotient.lift (fun g => normOneIdeleDet K 2 g⁻¹) fun g₁ g₂ hr =>
      hdet_eq_of_rel g₁ g₂ (QuotientGroup.leftRel_apply.mp hr)
  have hdetQ_cont : Continuous detQ :=
    Continuous.quotient_lift (hdet_cont.comp continuous_inv) _
  have hQ0_eq : Q₀ = detQ ⁻¹' D₁ := by
    ext q; change normOneIdeleDet K 2 q.out⁻¹ ∈ D₁ ↔ detQ q ∈ D₁
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  have hQ0_meas : MeasurableSet Q₀ := hQ0_eq ▸ hD1_meas.preimage hdetQ_cont.measurable
  have hu2_cont : Continuous (fun x : Adele K => upperUnipotent2NormOne K x) :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_upperUnipotent2) _) _
  have hdet_inv (u : H) (g : normOneGL 2 K) :
      normOneIdeleDet K 2 (u.val * g) = normOneIdeleDet K 2 g := by
    rw [map_mul]
    have h1 : normOneIdeleDet K 2 u.val = 1 := by
      apply Subtype.ext; apply Idele.unitsEquiv.injective
      change GeneralLinearGroup.det u.val.val = 1
      apply Units.ext
      change (u.val.val.val : Matrix (Fin 2) (Fin 2) (Adele K)).det = 1
      rw [Matrix.det_fin_two, u.property.1, u.property.2.1, u.property.2.2]; simp
    rw [h1, one_mul]
  let Gφ (g : normOneGL 2 K) : ℝ≥0∞ :=
    ‖φ.toFun g.val‖ₑ ^ 2 * ‖Φ (rowScaleRight t g.val e₀)‖ₑ
  have hGφ_eq (g : normOneGL 2 K) :
      Gφ g = ‖(φ.toFun g.val * starRingEnd ℂ (φ.toFun g.val)) *
        Φ (rowScaleRight t g.val e₀)‖ₑ := by
    dsimp only [Gφ]; rw [enorm_mul, enorm_mul, RCLike.enorm_conj, sq]
  have hGφ_meas : Measurable Gφ :=
    ((hcont.comp continuous_subtype_val).measurable.enorm.pow_const 2).mul
      (hΦ_cont_global.comp (continuous_rowScaleRight2 t e₀)).measurable.enorm
  have hpt : ∀ q : normOneGL 2 K ⧸ H,
      Q₀.indicator (fun q => (∑' α : Kˣ,
          ‖globalWhittakerCoeff φ.toFun
            (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
          ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ) q ≤
        leftAverage H (unipotent2Haar K) (M₀.indicator Gφ) q := by
    intro q
    by_cases hq : q ∈ Q₀
    · rw [Set.indicator_of_mem hq]
      have hdet_q : normOneIdeleDet K 2 q.out⁻¹ ∈ D₁ := hq
      let s_q : Set (Adele K) :=
        {x : Adele K | (upperUnipotent2NormOne K x).val * q.out⁻¹ ∈ unipotent2Domain K}
      have hs_meas : MeasurableSet s_q :=
        measurableSet_unipotent2Domain.preimage
          ((continuous_subtype_val.comp hu2_cont).mul continuous_const).measurable
      have hbessel := rankTwo_whittaker_bessel hcont
        (fun {γ} _ g => φ.automorphic_left γ g) q.out⁻¹.val hs_meas
        (unipotent2Domain_fiber_unique q.out⁻¹)
      calc (∑' α : Kˣ,
            ‖globalWhittakerCoeff φ.toFun
              (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
            ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ
          ≤ (∫⁻ x in s_q, ‖φ.toFun ((upperUnipotent2 x).val * q.out⁻¹.val)‖ₑ ^ 2 ∂Adele.dx K) *
              ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ := by gcongr
        _ = ∫⁻ x in s_q,
              ‖φ.toFun ((upperUnipotent2 x).val * q.out⁻¹.val)‖ₑ ^ 2 *
                ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ ∂Adele.dx K :=
            (lintegral_mul_const _
              ((hcont.comp ((continuous_subtype_val.comp continuous_upperUnipotent2).mul
                continuous_const)).measurable.enorm.pow_const 2)).symm
        _ = ∫⁻ x, s_q.indicator (fun x => Gφ ((upperUnipotent2NormOne K x).val * q.out⁻¹)) x
              ∂Adele.dx K := by
            rw [← lintegral_indicator hs_meas]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ s_q
            · simp only [Set.indicator_of_mem hx, Gφ]
              rw [rowScaleRight2_unipotent_mul t e₀ rfl (upperUnipotent2NormOne K x) q.out⁻¹]
              rfl
            · simp [Set.indicator_of_notMem hx]
        _ = ∫⁻ u : H, M₀.indicator Gφ ((u : normOneGL 2 K) * q.out⁻¹) ∂unipotent2Haar K := by
            unfold unipotent2Haar
            rw [lintegral_map (μ := Adele.dx K) (g := fun x => upperUnipotent2NormOne K x)
              (f := fun u : H => M₀.indicator Gφ ((u : normOneGL 2 K) * q.out⁻¹))
              ((hGφ_meas.indicator hM0_meas).comp
                (continuous_subtype_val.mul continuous_const).measurable)
              hu2_cont.measurable]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ s_q
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (s := M₀)
                ⟨hx, show normOneIdeleDet K 2 ((upperUnipotent2NormOne K x).val * q.out⁻¹) ∈ D₁ by
                  rw [hdet_inv]; exact hdet_q⟩]
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx h.1)]
        _ = leftAverage H (unipotent2Haar K) (M₀.indicator Gφ) q := by
            have h := leftAverage_projection (unipotent2Haar K)
              (hGφ_meas.indicator hM0_meas) q.out⁻¹
            rwa [inverseCoset_out_inv H q] at h
    · rw [Set.indicator_of_notMem hq]; exact bot_le
  have hM0_lt : (∫⁻ g in M₀, Gφ g ∂μ) < ⊤ := by
    let Fφ (g : normOneGL 2 K) : ℂ :=
      (φ.toFun g.val * starRingEnd ℂ (φ.toFun g.val)) * Φ (rowScaleRight t g.val e₀)
    have hFφ_inv : ∀ (p : rationalMirabolicNormOne 1 K) (g : normOneGL 2 K),
        Fφ (p.val * g) = Fφ g := by
      rintro ⟨_, ⟨⟨p₀, hp₀⟩, rfl⟩⟩ g
      dsimp only [Fφ]
      have hrow_p := rowScaleRight2_rationalMirabolic_mul t hp₀ g.val
      change (φ.toFun (rationalGL 2 K p₀ * g.val) *
          starRingEnd ℂ (φ.toFun (rationalGL 2 K p₀ * g.val))) *
          Φ (rowScaleRight t (rationalGL 2 K p₀ * g.val) e₀) = _
      rw [φ.automorphic_left p₀ g.val, hrow_p]
    have hdom_int : IntegrableOn Fφ M₀ μ :=
      ((isFundamentalDomain_mirabolicDomain μ).integrableOn_iff hM0_dom hFφ_inv).mp ht_Fφ
    have hfin := hdom_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hfin
    exact lt_of_eq_of_lt (lintegral_congr fun g => hGφ_eq g) hfin
  calc (∫⁻ q in Q₀, (∑' α : Kˣ,
          ‖globalWhittakerCoeff φ.toFun
            (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
          ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ ∂ν)
      = ∫⁻ q, Q₀.indicator (fun q => (∑' α : Kˣ,
          ‖globalWhittakerCoeff φ.toFun
            (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
          ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ) q ∂ν :=
        (lintegral_indicator hQ0_meas _).symm
    _ ≤ ∫⁻ q, leftAverage H (unipotent2Haar K) (M₀.indicator Gφ) q ∂ν :=
        lintegral_mono hpt
    _ = ∫⁻ g, M₀.indicator Gφ g ∂μ :=
        Weil.lintegral_quotientMeasureLCSC H μ (unipotent2Haar K)
          isClosed_adelicUnipotent2NormOne (hGφ_meas.indicator hM0_meas)
    _ = ∫⁻ g in M₀, Gφ g ∂μ := lintegral_indicator hM0_meas _
    _ < ⊤ := hM0_lt

private theorem rankTwo_whittakerNorm_tsum_measurable
    {μ : Measure (normOneGL 2 K)} [μ.IsHaarMeasure]
    [OpensMeasurableSpace (normOneGL 2 K ⧸ adelicUnipotent2NormOne K)]
    {Φ : (Fin 2 → Adele K) → ℂ} (hΦ_cont_global : Continuous Φ)
    (t : Idele K)
    (φ : GlobalRapidInput μ) (hW_c : Continuous (globalWhittakerCoeff φ.toFun))
    (diagEquiv : Kˣ → normOneGL 2 K ⧸ adelicUnipotent2NormOne K ≃ₜ
      normOneGL 2 K ⧸ adelicUnipotent2NormOne K)
    (hdiag_meas : ∀ α : Kˣ, Measurable (diagEquiv α))
    (hdiag_def : ∀ (α : Kˣ) (q : normOneGL 2 K ⧸ adelicUnipotent2NormOne K),
      diagEquiv α q = inverseCoset (adelicUnipotent2NormOne K)
        (rationalNormOneGL 2 K (diagFirst2 α) * q.out⁻¹)) :
    let H := adelicUnipotent2NormOne K
    let e₀ := diagVec (Fin 2) K (lastMatrixRow 1)
    Measurable (fun q : normOneGL 2 K ⧸ H =>
      (∑' α : Kˣ, ‖globalWhittakerCoeff φ.toFun
        (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
        ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ) := by
  intro H e₀
  have : Countable K := countable_numberField K
  have : Countable Kˣ := Units.val_injective.countable
  have hmir : IsLeftMirabolicInvariant φ.toFun := fun {γ} _ g => φ.automorphic_left γ g
  have hq_map : Topology.IsQuotientMap (inverseCoset H) :=
    (isOpenMap_inverseCoset H).isQuotientMap (continuous_inverseCoset H) (inverseCoset_surj H)
  have hW_out (g : normOneGL 2 K) :
      ‖globalWhittakerCoeff φ.toFun (inverseCoset H g).out⁻¹.val‖ₑ =
        ‖globalWhittakerCoeff φ.toFun g.val‖ₑ := by
    obtain ⟨u, hu_eq⟩ := (inverseCoset_eq_iff H (inverseCoset H g).out⁻¹ g).mp
      (inverseCoset_out_inv H (inverseCoset H g))
    let v : H := u⁻¹
    have hqg_eq : (inverseCoset H g).out⁻¹ = v.val * g := by
      dsimp only [v]; exact eq_inv_mul_of_mul_eq hu_eq.symm
    let u₀ : Gn.N 2 (Adele K) := upperUnipotent2 (v.val.val.val 0 1)
    have hv_eq : v.val.val = u₀.val := adelicUnipotent2NormOne_eq_upperUnipotent2 v
    rw [hqg_eq]
    change ‖globalWhittakerCoeff φ.toFun (v.val.val * g.val)‖ₑ = _
    rw [hv_eq, globalWhittakerCoeff_unipotent_mul
      (fun γ h => hmir (N_le_mirabolicSubgroup 2 K γ.property) h) u₀ g.val,
      enorm_mul, show ‖(globalGenericChar 2 K u₀ : ℂ)‖ₑ = 1 by
        rw [← ofReal_norm, globalGenericChar2_norm_one, ENNReal.ofReal_one],
      one_mul]
  have hWnorm_meas : Measurable (fun q : normOneGL 2 K ⧸ H =>
      ‖globalWhittakerCoeff φ.toFun q.out⁻¹.val‖ₑ) := by
    have hcont_q : Continuous (fun q : normOneGL 2 K ⧸ H =>
        ‖globalWhittakerCoeff φ.toFun q.out⁻¹.val‖) := by
      refine hq_map.continuous_iff.mpr ?_
      have heq_f : ((fun q : normOneGL 2 K ⧸ H =>
          ‖globalWhittakerCoeff φ.toFun q.out⁻¹.val‖) ∘ inverseCoset H) =
          fun g : normOneGL 2 K => ‖globalWhittakerCoeff φ.toFun g.val‖ := by
        funext g
        have := congrArg ENNReal.toReal (hW_out g)
        simpa [Function.comp_def, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using this
      rw [heq_f]
      exact (hW_c.comp continuous_subtype_val).norm
    simpa only [Function.comp_def, ofReal_norm] using
      (ENNReal.continuous_ofReal.comp hcont_q).measurable
  have hΦnorm_meas : Measurable (fun q : normOneGL 2 K ⧸ H =>
      ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ) := by
    have hcont_q : Continuous (fun q : normOneGL 2 K ⧸ H =>
        ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖) := by
      refine hq_map.continuous_iff.mpr ?_
      have heq_f : ((fun q : normOneGL 2 K ⧸ H =>
          ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖) ∘ inverseCoset H) =
          fun g : normOneGL 2 K => ‖Φ (rowScaleRight t g.val e₀)‖ := by
        funext g
        obtain ⟨u, hu_eq⟩ := (inverseCoset_eq_iff H (inverseCoset H g).out⁻¹ g).mp
          (inverseCoset_out_inv H (inverseCoset H g))
        let v : H := u⁻¹
        have hqg_eq : (inverseCoset H g).out⁻¹ = v.val * g := by
          dsimp only [v]; exact eq_inv_mul_of_mul_eq hu_eq.symm
        change ‖Φ (rowScaleRight t (inverseCoset H g).out⁻¹.val e₀)‖ = _
        rw [hqg_eq, rowScaleRight2_unipotent_mul t e₀ rfl v g]
      rw [heq_f]
      exact (hΦ_cont_global.comp (continuous_rowScaleRight2 t e₀)).norm
    simpa only [Function.comp_def, ofReal_norm] using
      (ENNReal.continuous_ofReal.comp hcont_q).measurable
  have heq_f : (fun q : normOneGL 2 K ⧸ H =>
      (∑' α : Kˣ, ‖globalWhittakerCoeff φ.toFun
        (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
        ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ) =
      fun q => (∑' α : Kˣ,
        ‖globalWhittakerCoeff φ.toFun (diagEquiv α q).out⁻¹.val‖ₑ ^ 2) *
        ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ := by
    funext q; congr 1; refine tsum_congr fun α => ?_
    rw [hdiag_def α q]
    exact congrArg (· ^ 2) (hW_out (rationalNormOneGL 2 K (diagFirst2 α) * q.out⁻¹)).symm
  rw [heq_f]
  exact (Measurable.tsum fun α =>
    (hWnorm_meas.comp (hdiag_meas α)).pow_const 2).mul hΦnorm_meas

omit [NumberField K] in
private theorem rankTwo_whittaker_sum_norm_lt_top
    {Q : Type*} [MeasurableSpace Q] {ν : Measure Q} [Countable Kˣ]
    (Q₀ : Set Q) (hQ0_meas : MeasurableSet Q₀)
    (diagMeasEquiv : Kˣ → Q ≃ᵐ Q)
    (hdiag_mp : ∀ α : Kˣ, MeasurePreserving (diagMeasEquiv α) ν ν)
    (hQ_tiles : (⋃ α : Kˣ, (diagMeasEquiv α) '' Q₀) = Set.univ)
    (hQ_disj : Pairwise (Function.onFun Disjoint fun α : Kˣ => (diagMeasEquiv α) '' Q₀))
    (hQ_tile_meas : ∀ α : Kˣ, MeasurableSet ((diagMeasEquiv α) '' Q₀))
    (Wq : Q → ℂ) (ht_W : Integrable Wq ν) :
    (∑' α : Kˣ, ∫⁻ q in Q₀, ‖Wq (diagMeasEquiv α q)‖ₑ ∂ν) < ⊤ := by
  have htile (α : Kˣ) :
      (∫⁻ q in Q₀, ‖Wq (diagMeasEquiv α q)‖ₑ ∂ν) =
        ∫⁻ q in (diagMeasEquiv α) '' Q₀, ‖Wq q‖ₑ ∂ν := by
    have hemb := (diagMeasEquiv α).measurableEmbedding
    rw [← lintegral_indicator hQ0_meas, ← lintegral_indicator (hQ_tile_meas α)]
    have hcomp := (hdiag_mp α).lintegral_comp_emb hemb
      (((diagMeasEquiv α) '' Q₀).indicator fun q => ‖Wq q‖ₑ)
    rw [← hcomp]
    refine lintegral_congr fun q => ?_
    change Q₀.indicator (fun r => ‖Wq (diagMeasEquiv α r)‖ₑ) q =
      ((diagMeasEquiv α) '' Q₀).indicator (fun r => ‖Wq r‖ₑ) (diagMeasEquiv α q)
    by_cases hq : q ∈ Q₀
    · rw [Set.indicator_of_mem hq,
        Set.indicator_of_mem (Set.mem_image_of_mem (diagMeasEquiv α) hq)]
    · have hni : diagMeasEquiv α q ∉ (diagMeasEquiv α) '' Q₀ := by
        rintro ⟨q', hq', heq⟩; exact hq ((diagMeasEquiv α).injective heq ▸ hq')
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hni]
  have hsum_eq : (∑' α : Kˣ, ∫⁻ q in Q₀, ‖Wq (diagMeasEquiv α q)‖ₑ ∂ν) =
      ∫⁻ q, ‖Wq q‖ₑ ∂ν := by
    rw [tsum_congr htile, ← lintegral_iUnion hQ_tile_meas hQ_disj (fun q => ‖Wq q‖ₑ),
      hQ_tiles, Measure.restrict_univ]
  rw [hsum_eq]; exact ht_W.hasFiniteIntegral

/-- **Jacquet–Shalika I (1981), §4.4–4.5 rank-two global Whittaker unfolding:**
for `GL_2` over any number field `K`, a Schwartz–Bruhat vector test `Φ`, a Hecke
character `ω`, continuous rapid-input automorphic forms `φ₁, φ₂` where `φ₁` has
vanishing constant term, and `3 < s.re`, the global Rankin–Selberg pairing unfolds
unconditionally with exact Haar constant `1` to
`∫_{K^× \ 𝔸_K^×} (∫_{N_2(𝔸_K) \ GL_2^1(𝔸_K)} W_{φ₁}(g) conj(W_{φ₂}(g)) Φ(e_2 g · t) dν(g)) ω(t) |t|^{2s} d×t`.
The threshold `3 < s.re` comes from the `|t|^{-3n}` majorant in
`tsum_norm_rowScaleRight_le_one_le`, not from the natural convergence range `1 < s.re`. -/
theorem globalRankinSelberg_rankTwo_whittaker_unfolding
    {Φ : (Fin 2 → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin 2) K)
    {μ : Measure (normOneGL 2 K)} [μ.IsHaarMeasure]
    (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    (hcont₁ : Continuous φ₁.toFun) (hcont₂ : Continuous φ₂.toFun)
    (hct₁ : ∀ g : AdelicGL 2 K,
      PatternUnipotent.constantTerm (maximalParabolicPattern 2 1) φ₁.toFun g = 0)
    {s : ℂ} (hs : 3 < s.re) :
    globalRankinSelberg Φ ω φ₁ φ₂ s =
      ∫ t, (∫ q, (globalWhittakerCoeff φ₁.toFun q.out⁻¹.val *
            starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun q.out⁻¹.val)) *
            Φ (rowScaleRight t q.out⁻¹.val (diagVec (Fin 2) K (lastMatrixRow 1)))
          ∂unipotent2QuotientMeasure μ) *
        ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ ((2 : ℂ) * s))
      ∂Idele.classSlice K := by
  have hΦ_cont_global : Continuous Φ := continuous_of_mem_schwartzBruhat hΦ
  let e₀ : Fin 2 → Adele K := diagVec (Fin 2) K (lastMatrixRow 1)
  let H := adelicUnipotent2NormOne K
  let ν := unipotent2QuotientMeasure μ
  have : SecondCountableTopology (IdeleNormOne K) := secondCountable_ideleNormOne K
  have : LocallyCompactSpace (IdeleNormOne K) := (isClosed_ideleNormOne K).locallyCompactSpace
  let D₁ := DiscreteQuotient.exactDomain (principalNormOne K)
  let M₀ : Set (normOneGL 2 K) := unipotent2Domain K ∩ (normOneIdeleDet K 2) ⁻¹' D₁
  let Q₀ : Set (normOneGL 2 K ⧸ H) := {q | normOneIdeleDet K 2 q.out⁻¹ ∈ D₁}
  have hdet_inv (u : H) (g : normOneGL 2 K) :
      normOneIdeleDet K 2 ((u : normOneGL 2 K) * g) = normOneIdeleDet K 2 g := by
    rw [map_mul]
    have hu_det : normOneIdeleDet K 2 (u : normOneGL 2 K) = 1 := by
      apply Subtype.ext; apply Idele.unitsEquiv.injective
      change GeneralLinearGroup.det u.val.val = 1
      apply Units.ext; change u.val.val.val.det = 1
      rw [Matrix.det_fin_two, u.property.1, u.property.2.1, u.property.2.2]; simp
    rw [hu_det, one_mul]
  have hrow_inv (t : Idele K) (u : H) (g : normOneGL 2 K) :
      rowScaleRight t ((u : normOneGL 2 K) * g).val e₀ = rowScaleRight t g.val e₀ := by
    funext j
    have hmul : (((u : normOneGL 2 K).val * g.val).val 1 j) = g.val.val 1 j := by
      change (u.val.val.val * g.val.val) 1 j = g.val.val 1 j
      rw [Matrix.mul_apply, Fin.sum_univ_two, u.property.2.1, u.property.2.2]; simp
    dsimp only [rowScaleRight]
    simp only [e₀, diagVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, lastMatrixRow]
    change Idele.toAdele t * ((algebraMap K (Adele K) 0) * ((u : normOneGL 2 K).val * g.val).val 0 j +
      (algebraMap K (Adele K) 1) * ((u : normOneGL 2 K).val * g.val).val 1 j) =
      Idele.toAdele t * ((algebraMap K (Adele K) 0) * g.val.val 0 j +
      (algebraMap K (Adele K) 1) * g.val.val 1 j)
    simp [hmul]
  have hmir₁ : IsLeftMirabolicInvariant φ₁.toFun := fun {γ} _ g =>
    φ₁.automorphic_left γ g
  have hmir₂ : IsLeftMirabolicInvariant φ₂.toFun := fun {γ} _ g =>
    φ₂.automorphic_left γ g
  have hF_int := mirabolicDomain_integrable_ae hΦ ω φ₁ φ₂ hs
  have hF1_int := mirabolicDomain_integrable_ae hΦ ω φ₁ φ₁ hs
  have hF2_int := mirabolicDomain_integrable_ae hΦ ω φ₂ φ₂ hs
  have hW_cont₁ : Continuous (globalWhittakerCoeff φ₁.toFun) :=
    continuous_globalWhittakerCoeff2 hcont₁ hmir₁
  have hW_cont₂ : Continuous (globalWhittakerCoeff φ₂.toFun) :=
    continuous_globalWhittakerCoeff2 hcont₂ hmir₂
  rw [globalRankinSelberg_mirabolic_unfolding hΦ ω φ₁ φ₂ hs]
  apply integral_congr_ae
  filter_upwards [hF_int, hF1_int, hF2_int] with t ht_F ht_F1 ht_F2
  congr 1
  have : Countable K := countable_numberField K
  have : Countable Kˣ := Units.val_injective.countable
  have : Countable (GeneralLinearGroup (Fin 2) K) :=
    Function.Injective.countable (f := fun g : GeneralLinearGroup (Fin 2) K => fun i j => g.val i j)
      (fun g h hgh => Units.ext (Matrix.ext fun i j => congrFun (congrFun hgh i) j))
  have : Countable (rationalMirabolicNormOne 1 K) :=
    Function.Surjective.countable (f := fun p : mirabolicSubgroup 2 K =>
      (⟨rationalNormOneGL 2 K p.val, ⟨p, rfl⟩⟩ : rationalMirabolicNormOne 1 K))
      (fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩)
  have hD1_meas : MeasurableSet D₁ := DiscreteQuotient.measurableSet_exactDomain (principalNormOne K)
  have hdet_cont : Continuous (normOneIdeleDet K 2) := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun g : normOneGL 2 K => Idele.unitsEquiv.symm (GeneralLinearGroup.det g.val))
    let hM : Continuous (fun g : normOneGL 2 K => (g.val.val : Matrix (Fin 2) (Fin 2) (Adele K))) :=
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Adele K))).comp continuous_subtype_val
    let hMi : Continuous (fun g : normOneGL 2 K => (g.val⁻¹.val : Matrix (Fin 2) (Fin 2) (Adele K))) :=
      (Units.continuous_coe_inv (M := Matrix (Fin 2) (Fin 2) (Adele K))).comp continuous_subtype_val
    exact Idele.continuous_unitsEquiv_symm.comp
      (Units.continuous_iff.mpr ⟨hM.matrix_det, hMi.matrix_det⟩)
  have hM0_meas : MeasurableSet M₀ :=
    measurableSet_unipotent2Domain.inter (hD1_meas.preimage hdet_cont.measurable)
  have hdiag_det := normOneIdeleDet_diagFirst2 (K := K)
  have hM0_dom : IsFundamentalDomain (rationalMirabolicNormOne 1 K) M₀ μ :=
    isFundamentalDomain_mirabolic2_split μ hD1_meas hdet_cont
  let Ft (g : normOneGL 2 K) : ℂ :=
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) * Φ (rowScaleRight t g.val e₀)
  have hFt_inv : ∀ (p : rationalMirabolicNormOne 1 K) (g : normOneGL 2 K),
      Ft (p.val * g) = Ft g := by
    rintro ⟨_, ⟨⟨p₀, hp₀⟩, rfl⟩⟩ g
    dsimp only [Ft]
    have hrow_p : rowScaleRight t (rationalGL 2 K p₀ * g.val) e₀ = rowScaleRight t g.val e₀ :=
      rowScaleRight2_rationalMirabolic_mul t hp₀ g.val
    change (φ₁.toFun (rationalGL 2 K p₀ * g.val) *
        starRingEnd ℂ (φ₂.toFun (rationalGL 2 K p₀ * g.val))) *
        Φ (rowScaleRight t (rationalGL 2 K p₀ * g.val) e₀) = _
    rw [hmir₁ hp₀, hmir₂ hp₀, hrow_p]
  have hswap_dom : (∫ g in mirabolicDomain 1 K, Ft g ∂μ) = ∫ g in M₀, Ft g ∂μ :=
    (isFundamentalDomain_mirabolicDomain μ).setIntegral_eq hM0_dom hFt_inv
  rw [hswap_dom]
  have hFt_cont : Continuous Ft := by
    have hΦ_cont : Continuous (fun g : normOneGL 2 K => Φ (rowScaleRight t g.val e₀)) := by
      have hsc : Continuous (fun g : normOneGL 2 K => rowScaleRight t g.val e₀) := by
        refine continuous_pi fun j => continuous_const.mul ?_
        have hM : Continuous (fun g : normOneGL 2 K => (g.val.val : Matrix (Fin 2) (Fin 2) (Adele K))) :=
          (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Adele K))).comp continuous_subtype_val
        change Continuous (fun g : normOneGL 2 K => ∑ i : Fin 2, e₀ i * g.val.val i j)
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hM))
      exact hΦ_cont_global.comp hsc
    exact ((hcont₁.comp continuous_subtype_val).mul
      (continuous_star.comp (hcont₂.comp continuous_subtype_val))).mul hΦ_cont
  have hM0_int : IntegrableOn Ft M₀ μ :=
    ((isFundamentalDomain_mirabolicDomain μ).integrableOn_iff hM0_dom hFt_inv).mp ht_F
  rw [← integral_indicator hM0_meas,
    ← integral_quotientMeasureLCSC_complex H μ (unipotent2Haar K) isClosed_adelicUnipotent2NormOne
      (hFt_cont.measurable.indicator hM0_meas) (hM0_int.integrable_indicator hM0_meas)]
  let Wq (q : normOneGL 2 K ⧸ H) : ℂ :=
    (globalWhittakerCoeff φ₁.toFun q.out⁻¹.val * starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun q.out⁻¹.val)) *
      Φ (rowScaleRight t q.out⁻¹.val e₀)
  have hu2_cont : Continuous (fun x : Adele K => upperUnipotent2NormOne K x) :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_upperUnipotent2) _) _
  have hu2_add (a x : Adele K) :
      (upperUnipotent2NormOne K (a + x)).val =
        (upperUnipotent2NormOne K a).val * (upperUnipotent2NormOne K x).val := by
    apply Subtype.ext
    change (upperUnipotent2 (a + x)).val = (upperUnipotent2 a).val * (upperUnipotent2 x).val
    rw [upperUnipotent2_add]; rfl
  have hrat_u2 (b : K) :
      (upperUnipotent2NormOne K (algebraMap K (Adele K) b)).val =
        rationalNormOneGL 2 K (upperUnipotent2 b).val :=
    Subtype.ext (rationalGL_upperUnipotent2 b).symm
  have hWq_eq_tsum : (fun q : normOneGL 2 K ⧸ H =>
      ∫ u : H, M₀.indicator Ft ((u : normOneGL 2 K) * q.out⁻¹) ∂unipotent2Haar K) =
      Q₀.indicator (fun q => ∑' α : Kˣ, Wq (inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) * q.out⁻¹))) := by
    funext q
    by_cases hq : q ∈ Q₀
    · rw [Set.indicator_of_mem hq]
      have hdet_q : normOneIdeleDet K 2 q.out⁻¹ ∈ D₁ := hq
      let s_q : Set (Adele K) := {x : Adele K | (upperUnipotent2NormOne K x).val * q.out⁻¹ ∈ unipotent2Domain K}
      have hs_meas : MeasurableSet s_q :=
        measurableSet_unipotent2Domain.preimage
          ((continuous_subtype_val.comp hu2_cont).mul continuous_const).measurable
      have hs_uniq : ∀ x : Adele K, ∃! h : Adele.principal K, h +ᵥ x ∈ s_q := by
        intro x
        obtain ⟨⟨_, b, rfl⟩, hb, hb_uniq⟩ :=
          unipotent2Domain_unique ((upperUnipotent2NormOne K x).val * q.out⁻¹)
        refine ⟨⟨algebraMap K (Adele K) b, b, rfl⟩, ?_, ?_⟩
        · change (upperUnipotent2NormOne K (algebraMap K (Adele K) b + x)).val * q.out⁻¹ ∈ unipotent2Domain K
          rw [hu2_add, hrat_u2, mul_assoc]; exact hb
        · rintro ⟨_, b', rfl⟩ hb'
          have hmem' : (rationalNormOneGL 2 K (upperUnipotent2 b').val : normOneGL 2 K) *
              ((upperUnipotent2NormOne K x).val * q.out⁻¹) ∈ unipotent2Domain K := by
            rw [← mul_assoc, ← hrat_u2, ← hu2_add]; exact hb'
          have heq := hb_uniq ⟨rationalNormOneGL 2 K (upperUnipotent2 b').val, b', rfl⟩ hmem'
          have hv : b' = b := by
            have := congrArg (fun u : rationalUnipotent2NormOne K => (u.val.val.val) 0 1) heq
            simpa [upperUnipotent2, rationalGL] using this
          exact Subtype.ext (by rw [hv])
      have hint_eq : (∫ u : H, M₀.indicator Ft ((u : normOneGL 2 K) * q.out⁻¹) ∂unipotent2Haar K) =
          ∫ x in s_q, Ft ((upperUnipotent2NormOne K x).val * q.out⁻¹) ∂Adele.dx K := by
        let φ : H → ℂ := fun u => M₀.indicator Ft (u.val * q.out⁻¹)
        have hφ_meas : AEStronglyMeasurable φ (unipotent2Haar K) :=
          ((hFt_cont.measurable.indicator hM0_meas).comp
            (continuous_subtype_val.mul continuous_const).measurable).aestronglyMeasurable
        change (∫ u : H, φ u ∂unipotent2Haar K) = _
        rw [show unipotent2Haar K = (Adele.dx K).map (upperUnipotent2NormOne K) from rfl,
          integral_map hu2_cont.measurable.aemeasurable hφ_meas]
        rw [← integral_indicator hs_meas]
        apply integral_congr_ae; filter_upwards with x
        dsimp only [φ]
        by_cases hx : x ∈ s_q
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (s := M₀)
            ⟨hx, show normOneIdeleDet K 2 ((upperUnipotent2NormOne K x).val * q.out⁻¹) ∈ D₁ by
              rw [hdet_inv]; exact hdet_q⟩]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx h.1)]
      rw [hint_eq]
      have hpull : (∫ x in s_q, Ft ((upperUnipotent2NormOne K x).val * q.out⁻¹) ∂Adele.dx K) =
          (∫ x in s_q, φ₁.toFun ((upperUnipotent2 x).val * q.out⁻¹.val) *
            starRingEnd ℂ (φ₂.toFun ((upperUnipotent2 x).val * q.out⁻¹.val)) ∂Adele.dx K) *
          Φ (rowScaleRight t q.out⁻¹.val e₀) := by
        have heq_f : (fun x : Adele K => Ft ((upperUnipotent2NormOne K x).val * q.out⁻¹)) =
            fun x => (φ₁.toFun ((upperUnipotent2 x).val * q.out⁻¹.val) *
              starRingEnd ℂ (φ₂.toFun ((upperUnipotent2 x).val * q.out⁻¹.val))) *
              Φ (rowScaleRight t q.out⁻¹.val e₀) := by
          funext x
          dsimp only [Ft]
          rw [hrow_inv t (upperUnipotent2NormOne K x) q.out⁻¹]
          rfl
        rw [heq_f, integral_mul_const]
      rw [hpull, rankTwo_inner_unipotent_eq_whittaker_tsum hcont₁ hcont₂ hmir₁ hmir₂
        q.out⁻¹.val (hct₁ q.out⁻¹.val) hs_meas hs_uniq, ← tsum_mul_right]
      apply tsum_congr; intro α
      have hW_out : ∀ g : normOneGL 2 K,
          Wq (inverseCoset H g) =
            (globalWhittakerCoeff φ₁.toFun g.val *
              starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun g.val)) *
              Φ (rowScaleRight t g.val e₀) := by
        intro g
        let qg : normOneGL 2 K := (inverseCoset H g).out⁻¹
        have heq_ic : inverseCoset H qg = inverseCoset H g :=
          inverseCoset_out_inv H (inverseCoset H g)
        obtain ⟨u, hu_eq⟩ := (inverseCoset_eq_iff H qg g).mp heq_ic
        have hqg_eq : qg = (u⁻¹ : H).val * g := by
          rw [hu_eq]; change qg = u.val⁻¹ * (u.val * qg); group
        let v : H := u⁻¹
        let u₀ : Gn.N 2 (Adele K) := upperUnipotent2 (v.val.val.val 0 1)
        have hv_eq : v.val.val = u₀.val := by
          apply Units.ext; refine Matrix.ext fun i j => ?_
          fin_cases i <;> fin_cases j
          · exact v.property.1.trans (upperUnipotent2_apply_zero_zero _).symm
          · exact (upperUnipotent2_apply_zero_one _).symm
          · exact v.property.2.1.trans (upperUnipotent2_apply_one_zero _).symm
          · exact v.property.2.2.trans (upperUnipotent2_apply_one_one _).symm
        dsimp only [Wq]
        change (globalWhittakerCoeff φ₁.toFun qg.val *
            starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun qg.val)) *
            Φ (rowScaleRight t qg.val e₀) = _
        rw [hqg_eq, hrow_inv t v g]
        have hu1 := globalWhittakerCoeff_unipotent_mul
          (fun γ h => hmir₁ (N_le_mirabolicSubgroup 2 K γ.property) h)
          u₀ g.val
        have hu2 := globalWhittakerCoeff_unipotent_mul
          (fun γ h => hmir₂ (N_le_mirabolicSubgroup 2 K γ.property) h)
          u₀ g.val
        congr 1
        change globalWhittakerCoeff φ₁.toFun (v.val.val * g.val) *
            starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun (v.val.val * g.val)) = _
        rw [hv_eq, hu1, hu2, map_mul]
        have hpsi : (globalGenericChar 2 K u₀ : ℂ) *
            starRingEnd ℂ (globalGenericChar 2 K u₀ : ℂ) = 1 := by
          rw [globalGenericChar_val, Complex.mul_conj', Adele.norm_psi]; norm_num
        calc _ = ((globalGenericChar 2 K u₀ : ℂ) *
              starRingEnd ℂ (globalGenericChar 2 K u₀ : ℂ)) *
              (globalWhittakerCoeff φ₁.toFun g.val *
                starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun g.val)) := by ring
          _ = _ := by rw [hpsi, one_mul]
      rw [hW_out]
      have hrow_d : rowScaleRight t (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val) e₀ =
          rowScaleRight t q.out⁻¹.val e₀ := by
        funext j
        dsimp only [rowScaleRight]
        have hmul : (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val).val 1 j = q.out⁻¹.val.val 1 j := by
          change ((rationalGL 2 K (diagFirst2 α)).val * q.out⁻¹.val.val) 1 j = q.out⁻¹.val.val 1 j
          rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [diagFirst2, rationalGL]
        simp only [e₀, diagVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, lastMatrixRow]
        change Idele.toAdele t * (algebraMap K (Adele K) 0 * (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val).val 0 j +
          algebraMap K (Adele K) 1 * (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val).val 1 j) =
          Idele.toAdele t * (algebraMap K (Adele K) 0 * q.out⁻¹.val.val 0 j +
          algebraMap K (Adele K) 1 * q.out⁻¹.val.val 1 j)
        simp only [map_zero, zero_mul, zero_add, map_one, one_mul]
        exact congrArg (Idele.toAdele t * ·) hmul
      change (globalWhittakerCoeff φ₁.toFun (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val) *
          starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val))) *
          Φ (rowScaleRight t q.out⁻¹.val e₀) =
        (globalWhittakerCoeff φ₁.toFun (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val) *
          starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val))) *
          Φ (rowScaleRight t (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val) e₀)
      rw [hrow_d]
    · rw [Set.indicator_of_notMem hq]
      apply integral_eq_zero_of_ae; filter_upwards with u
      exact Set.indicator_of_notMem (f := Ft) (s := M₀) (fun h => hq (show normOneIdeleDet K 2 q.out⁻¹ ∈ D₁ by
        rw [← hdet_inv u q.out⁻¹]; exact h.2))
  rw [hWq_eq_tsum]
  -- Fold `∫_{Q₀} ∑' α, Wq (d_α • q) ∂ν = ∫_Q Wq q ∂ν` via `d_α`-invariance of `ν`.
  have : OpensMeasurableSpace (normOneGL 2 K ⧸ H) :=
    ⟨MeasurableSpace.generateFrom_le fun s hs =>
      (IsOpen.preimage QuotientGroup.continuous_mk (show IsOpen s from hs)).measurableSet⟩
  have hdet_eq_of_rel (g₁ g₂ : normOneGL 2 K) (hrel : g₁⁻¹ * g₂ ∈ H) :
      normOneIdeleDet K 2 g₁⁻¹ = normOneIdeleDet K 2 g₂⁻¹ := by
    have heq : g₁⁻¹ = (⟨g₁⁻¹ * g₂, hrel⟩ : H).val * g₂⁻¹ := by group
    rw [heq, hdet_inv]
  let detQ : (normOneGL 2 K ⧸ H) → IdeleNormOne K :=
    Quotient.lift (fun g => normOneIdeleDet K 2 g⁻¹) fun g₁ g₂ h =>
      hdet_eq_of_rel g₁ g₂ (QuotientGroup.leftRel_apply.mp h)
  have hdetQ_cont : Continuous detQ := (hdet_cont.comp continuous_inv).quotient_lift _
  have hQ0_eq : Q₀ = detQ ⁻¹' D₁ := by
    ext q
    change normOneIdeleDet K 2 q.out⁻¹ ∈ D₁ ↔ detQ q ∈ D₁
    have : detQ q = normOneIdeleDet K 2 q.out⁻¹ := by
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    rw [this]
  have hQ0_meas : MeasurableSet Q₀ := hQ0_eq ▸ hD1_meas.preimage hdetQ_cont.measurable
  -- `d_α` acts on `normOneGL 2 K ⧸ H` continuously and preserves `ν`.
  have hdiag_norm := diagFirst2_conj_mem_adelicUnipotent2NormOne (K := K)
  let diagAct (α : Kˣ) : (normOneGL 2 K ⧸ H) → (normOneGL 2 K ⧸ H) :=
    Quotient.lift (fun g => inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) * g⁻¹)) fun g₁ g₂ h => by
      have hrel : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp h
      apply (inverseCoset_eq_iff H _ _).mpr
      refine ⟨⟨rationalNormOneGL 2 K (diagFirst2 α) * (g₁⁻¹ * g₂)⁻¹ *
        (rationalNormOneGL 2 K (diagFirst2 α))⁻¹, hdiag_norm α ⟨(g₁⁻¹ * g₂)⁻¹, H.inv_mem hrel⟩⟩, ?_⟩
      change rationalNormOneGL 2 K (diagFirst2 α) * g₂⁻¹ =
        (rationalNormOneGL 2 K (diagFirst2 α) * (g₁⁻¹ * g₂)⁻¹ *
          (rationalNormOneGL 2 K (diagFirst2 α))⁻¹) * (rationalNormOneGL 2 K (diagFirst2 α) * g₁⁻¹)
      group
  have hdiagAct_cont (α : Kˣ) : Continuous (diagAct α) :=
    ((continuous_inverseCoset H).comp ((continuous_const_mul _).comp continuous_inv)).quotient_lift _
  have hdiagAct_mul (α β : Kˣ) (q : normOneGL 2 K ⧸ H) :
      diagAct α (diagAct β q) = diagAct (α * β) q := by
    refine Quotient.inductionOn' q fun g => ?_
    change diagAct α (inverseCoset H (rationalNormOneGL 2 K (diagFirst2 β) * g⁻¹)) =
      inverseCoset H (rationalNormOneGL 2 K (diagFirst2 (α * β)) * g⁻¹)
    change inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) *
      (rationalNormOneGL 2 K (diagFirst2 β) * g⁻¹)⁻¹⁻¹) = _
    rw [inv_inv, ← mul_assoc, ← map_mul, diagFirst2_mul]
  have hdiagAct_one (q : normOneGL 2 K ⧸ H) : diagAct 1 q = q := by
    refine Quotient.inductionOn' q fun g => ?_
    change inverseCoset H (rationalNormOneGL 2 K (diagFirst2 1) * g⁻¹) = ⟦g⟧
    simp [diagFirst2_one, inverseCoset]
  let diagEquiv (α : Kˣ) : (normOneGL 2 K ⧸ H) ≃ₜ (normOneGL 2 K ⧸ H) :=
    { toFun := diagAct α
      invFun := diagAct α⁻¹
      left_inv := fun q => by rw [hdiagAct_mul, inv_mul_cancel, hdiagAct_one]
      right_inv := fun q => by rw [hdiagAct_mul, mul_inv_cancel, hdiagAct_one]
      continuous_toFun := hdiagAct_cont α
      continuous_invFun := hdiagAct_cont α⁻¹ }
  have hdiag_meas (α : Kˣ) : Measurable (diagEquiv α) := by
    intro s hs
    change MeasurableSet ((fun g => inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) * g⁻¹)) ⁻¹' s)
    exact ((measurable_inverseCoset H).comp ((measurable_const_mul _).comp measurable_inv)) hs
  let diagMeasEquiv (α : Kˣ) : (normOneGL 2 K ⧸ H) ≃ᵐ (normOneGL 2 K ⧸ H) :=
    { toEquiv := (diagEquiv α).toEquiv
      measurable_toFun := hdiag_meas α
      measurable_invFun := hdiag_meas α⁻¹ }
  have hdiag_mp (α : Kˣ) : MeasurePreserving (diagEquiv α) ν ν := by
    have hmap_eq : ν.map (diagEquiv α) = ν := by
      apply Weil.quotientMeasureLCSC_unique H μ (unipotent2Haar K) isClosed_adelicUnipotent2NormOne
      intro f hf
      rw [lintegral_map (measurable_leftAverage (unipotent2Haar K) hf) (hdiag_meas α)]
      have havg_eq (q : normOneGL 2 K ⧸ H) :
          leftAverage H (unipotent2Haar K) f (diagEquiv α q) =
          leftAverage H (unipotent2Haar K)
            (fun g => f (rationalNormOneGL 2 K (diagFirst2 α) * g)) q := by
        refine Quotient.inductionOn' q fun g => ?_
        change leftAverage H (unipotent2Haar K) f
          (inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) * g⁻¹)) =
          leftAverage H (unipotent2Haar K)
            (fun g' => f (rationalNormOneGL 2 K (diagFirst2 α) * g')) (inverseCoset H g⁻¹)
        rw [leftAverage_projection (unipotent2Haar K) hf _,
          leftAverage_projection (unipotent2Haar K)
            (f := fun g' => f (rationalNormOneGL 2 K (diagFirst2 α) * g'))
            (hf.comp (measurable_const_mul _)) _]
        unfold unipotent2Haar
        rw [lintegral_map (f := fun u : H => f (u.val * (rationalNormOneGL 2 K (diagFirst2 α) * g⁻¹)))
            (hf.comp (continuous_subtype_val.mul continuous_const).measurable)
            hu2_cont.measurable,
          lintegral_map (f := fun u : H => f (rationalNormOneGL 2 K (diagFirst2 α) * (u.val * g⁻¹)))
            ((hf.comp (measurable_const_mul _)).comp
              (continuous_subtype_val.mul continuous_const).measurable)
            hu2_cont.measurable]
        have hmp_a := adele_measurePreserving_mul_rationalUnit α
        rw [← hmp_a.lintegral_comp_emb (mulRationalUnitAdeleEquiv α).toHomeomorph.measurableEmbedding]
        apply lintegral_congr; intro x
        have hcomm : (upperUnipotent2NormOne K (algebraMap K (Adele K) α.val * x)).val *
            (rationalNormOneGL 2 K (diagFirst2 α) * g⁻¹) =
            rationalNormOneGL 2 K (diagFirst2 α) * ((upperUnipotent2NormOne K x).val * g⁻¹) := by
          apply Subtype.ext
          change (upperUnipotent2 (algebraMap K (Adele K) α.val * x)).val *
            (rationalGL 2 K (diagFirst2 α) * g⁻¹.val) =
            rationalGL 2 K (diagFirst2 α) * ((upperUnipotent2 x).val * g⁻¹.val)
          rw [← mul_assoc, ← mul_assoc, rationalGL_diagFirst2_mul_upperUnipotent2]
        exact congrArg f hcomm
      rw [lintegral_congr havg_eq]
      dsimp only [ν, unipotent2QuotientMeasure]
      rw [Weil.lintegral_quotientMeasureLCSC H μ (unipotent2Haar K) isClosed_adelicUnipotent2NormOne
          (f := fun g => f (rationalNormOneGL 2 K (diagFirst2 α) * g))
          (hf.comp (measurable_const_mul _)),
        lintegral_mul_left_eq_self]
    exact ⟨hdiag_meas α, hmap_eq⟩
  have hWq_diag (α : Kˣ) (q : normOneGL 2 K ⧸ H) :
      Wq (inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) * q.out⁻¹)) = Wq (diagEquiv α q) := by
    have : inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) * q.out⁻¹) = diagEquiv α q := by
      conv_rhs => rw [← Quotient.out_eq q]
      rfl
    rw [this]
  have hQ_tiles : (⋃ α : Kˣ, (diagEquiv α) '' Q₀) = Set.univ := by
    ext q; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨⟨_, α, rfl⟩, hα, _⟩ :=
      DiscreteQuotient.exactDomain_unique (principalNormOne K) (detQ q)
    refine ⟨α⁻¹, diagEquiv α q, ?_, by simp [diagEquiv, hdiagAct_mul, hdiagAct_one]⟩
    rw [hQ0_eq]
    change detQ (diagAct α q) ∈ D₁
    have hdet_act : detQ (diagAct α q) = ⟨Idele.diag α, Idele.moduleCharacter_diag α⟩ * detQ q := by
      refine Quotient.inductionOn' q fun g => ?_
      change normOneIdeleDet K 2 (rationalNormOneGL 2 K (diagFirst2 α) * g⁻¹)⁻¹⁻¹ =
        ⟨Idele.diag α, Idele.moduleCharacter_diag α⟩ * normOneIdeleDet K 2 g⁻¹
      rw [inv_inv, map_mul, hdiag_det]
    rwa [hdet_act]
  have hQ_disj : Pairwise (Function.onFun Disjoint fun α : Kˣ => (diagEquiv α) '' Q₀) := by
    intro α β hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro q ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
    have hdet_act (γ : Kˣ) (r : normOneGL 2 K ⧸ H) :
        detQ (diagEquiv γ r) = ⟨Idele.diag γ, Idele.moduleCharacter_diag γ⟩ * detQ r := by
      refine Quotient.inductionOn' r fun g => ?_
      change detQ (inverseCoset H (rationalNormOneGL 2 K (diagFirst2 γ) * g⁻¹)) =
        ⟨Idele.diag γ, Idele.moduleCharacter_diag γ⟩ * normOneIdeleDet K 2 g⁻¹
      change normOneIdeleDet K 2 (rationalNormOneGL 2 K (diagFirst2 γ) * g⁻¹)⁻¹⁻¹ = _
      rw [inv_inv, map_mul, hdiag_det]
    have hq₁_d : detQ q₁ ∈ D₁ := by rwa [hQ0_eq] at hq₁
    have hq₂_d : detQ q₂ ∈ D₁ := by rwa [hQ0_eq] at hq₂
    have h1 : detQ (diagEquiv α q₁) = detQ (diagEquiv β q₂) := congrArg detQ heq.symm
    rw [hdet_act, hdet_act] at h1
    exact hne (eq_of_diag_mul_mem_exactDomain hq₁_d hq₂_d h1)
  have hQ_tile_meas (α : Kˣ) : MeasurableSet ((diagEquiv α) '' Q₀) :=
    (diagMeasEquiv α).measurableSet_image.mpr hQ0_meas
  -- Prove `Integrable Wq ν` unconditionally via Bessel's inequality, AM–GM, Tonelli, and `ht_F1`/`ht_F2`.
  have hWq_cont : Continuous Wq := by
    have hq_map : Topology.IsQuotientMap (inverseCoset H) :=
      (isOpenMap_inverseCoset H).isQuotientMap (continuous_inverseCoset H) (inverseCoset_surj H)
    refine hq_map.continuous_iff.mpr ?_
    have hcomp : (Wq ∘ inverseCoset H) = fun g : normOneGL 2 K =>
        (globalWhittakerCoeff φ₁.toFun g.val *
          starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun g.val)) *
          Φ (rowScaleRight t g.val e₀) :=
      funext fun g => whittakerPair_out_eq hmir₁ hmir₂ t Φ g
    rw [hcomp]
    have hrow_cont := continuous_rowScaleRight2 t e₀
    exact ((hW_cont₁.comp continuous_subtype_val).mul
      (continuous_star.comp (hW_cont₂.comp continuous_subtype_val))).mul
      (hΦ_cont_global.comp hrow_cont)
  have hWq_meas : Measurable Wq := hWq_cont.measurable
  have ht_W : Integrable Wq ν := by
    refine ⟨hWq_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hW_out_norm : ∀ (g : normOneGL 2 K),
        ‖Wq (inverseCoset H g)‖ₑ =
          ‖globalWhittakerCoeff φ₁.toFun g.val‖ₑ *
            ‖globalWhittakerCoeff φ₂.toFun g.val‖ₑ *
            ‖Φ (rowScaleRight t g.val e₀)‖ₑ := by
      intro g
      rw [show Wq (inverseCoset H g) =
          (globalWhittakerCoeff φ₁.toFun g.val *
            starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun g.val)) *
            Φ (rowScaleRight t g.val e₀) from whittakerPair_out_eq hmir₁ hmir₂ t Φ g,
        enorm_mul, enorm_mul, RCLike.enorm_conj]
    have hsq_lt (φ : GlobalRapidInput μ) (hcont : Continuous φ.toFun)
        (ht_Fφ : IntegrableOn (fun g : normOneGL 2 K =>
          (φ.toFun g.val * starRingEnd ℂ (φ.toFun g.val)) *
            Φ (rowScaleRight t g.val e₀)) (mirabolicDomain 1 K) μ) :
        (∫⁻ q in Q₀, (∑' α : Kˣ,
            ‖globalWhittakerCoeff φ.toFun
              (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
            ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ ∂ν) < ⊤ :=
      rankTwo_whittaker_sq_lt_top hΦ_cont_global t φ hcont ht_Fφ hD1_meas hdet_cont
    calc (∫⁻ q, ‖Wq q‖ₑ ∂ν)
        = ∫⁻ q in ⋃ α : Kˣ, (diagEquiv α) '' Q₀, ‖Wq q‖ₑ ∂ν := by
          rw [hQ_tiles, Measure.restrict_univ]
      _ = ∑' α : Kˣ, ∫⁻ q in (diagEquiv α) '' Q₀, ‖Wq q‖ₑ ∂ν :=
          lintegral_iUnion hQ_tile_meas hQ_disj (fun q => ‖Wq q‖ₑ)
      _ = ∑' α : Kˣ, ∫⁻ q in Q₀, ‖Wq (diagEquiv α q)‖ₑ ∂ν :=
          tsum_congr fun α => by
            have hemb := (diagMeasEquiv α).measurableEmbedding
            rw [← lintegral_indicator (hQ_tile_meas α), ← lintegral_indicator hQ0_meas,
              ← (hdiag_mp α).lintegral_comp_emb hemb
                (((diagEquiv α) '' Q₀).indicator fun q => ‖Wq q‖ₑ)]
            refine lintegral_congr fun q => ?_
            by_cases hq : q ∈ Q₀
            · rw [Set.indicator_of_mem (Set.mem_image_of_mem (diagEquiv α) hq),
                Set.indicator_of_mem hq]
            · have hni : diagEquiv α q ∉ (diagEquiv α) '' Q₀ := by
                rintro ⟨q', hq', heq⟩; exact hq ((diagEquiv α).injective heq ▸ hq')
              rw [Set.indicator_of_notMem hni, Set.indicator_of_notMem hq]
      _ = ∫⁻ q in Q₀, ∑' α : Kˣ, ‖Wq (diagEquiv α q)‖ₑ ∂ν :=
          (lintegral_tsum fun α => (hWq_meas.comp (hdiag_meas α)).enorm.aemeasurable).symm
      _ ≤ ∫⁻ q in Q₀,
            ((∑' α : Kˣ,
                ‖globalWhittakerCoeff φ₁.toFun
                  (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
              ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ +
            (∑' α : Kˣ,
                ‖globalWhittakerCoeff φ₂.toFun
                  (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
              ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ) ∂ν := by
          refine lintegral_mono fun q => ?_
          rw [← add_mul, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun α => ?_
          rw [← hWq_diag α q, hW_out_norm]
          have hrow_d : rowScaleRight t (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val) e₀ =
              rowScaleRight t q.out⁻¹.val e₀ := by
            funext j; dsimp only [rowScaleRight]
            have hmul : (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val).val 1 j =
                q.out⁻¹.val.val 1 j := by
              change ((rationalGL 2 K (diagFirst2 α)).val * q.out⁻¹.val.val) 1 j = _
              rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [diagFirst2, rationalGL]
            simp only [e₀, diagVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, lastMatrixRow]
            exact congrArg (Idele.toAdele t * ·) (by simpa using hmul)
          change ‖globalWhittakerCoeff φ₁.toFun (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ *
              ‖globalWhittakerCoeff φ₂.toFun (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ *
              ‖Φ (rowScaleRight t (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val) e₀)‖ₑ ≤ _
          rw [hrow_d]
          gcongr
          -- `a * b ≤ a^2 + b^2` in `ℝ≥0∞`
          have hamgm (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
            rcases le_total a b with h | h
            · calc a * b ≤ b * b := by gcongr
                _ = b ^ 2 := (sq b).symm
                _ ≤ a ^ 2 + b ^ 2 := le_add_self
            · calc a * b ≤ a * a := by gcongr
                _ = a ^ 2 := (sq a).symm
                _ ≤ a ^ 2 + b ^ 2 := le_self_add
          exact hamgm _ _
      _ = (∫⁻ q in Q₀, (∑' α : Kˣ,
              ‖globalWhittakerCoeff φ₁.toFun
                (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
              ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ ∂ν) +
          (∫⁻ q in Q₀, (∑' α : Kˣ,
              ‖globalWhittakerCoeff φ₂.toFun
                (rationalGL 2 K (diagFirst2 α) * q.out⁻¹.val)‖ₑ ^ 2) *
              ‖Φ (rowScaleRight t q.out⁻¹.val e₀)‖ₑ ∂ν) := by
          exact lintegral_add_left (rankTwo_whittakerNorm_tsum_measurable hΦ_cont_global t φ₁ hW_cont₁
            diagEquiv hdiag_meas (fun α q => by
              have h1 : diagEquiv α q = diagAct α ⟦q.out⟧ :=
                congrArg (diagAct α) (Quotient.out_eq q).symm
              rw [h1]; exact Quotient.lift_mk _ _ _)) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hsq_lt φ₁ hcont₁ ht_F1, hsq_lt φ₂ hcont₂ ht_F2⟩
  have hWq_int_tile (α : Kˣ) : IntegrableOn Wq ((diagEquiv α) '' Q₀) ν :=
    ht_W.mono_measure Measure.restrict_le_self
  have hWq_comp_int (α : Kˣ) : IntegrableOn (fun q => Wq (diagEquiv α q)) Q₀ ν := by
    have h := (hdiag_mp α).integrableOn_comp_preimage (diagMeasEquiv α).measurableEmbedding
      (f := Wq) (s := (diagEquiv α) '' Q₀)
    have hpre : (diagEquiv α) ⁻¹' ((diagEquiv α) '' Q₀) = Q₀ :=
      Set.preimage_image_eq Q₀ (diagEquiv α).injective
    rw [hpre] at h
    exact h.mpr (hWq_int_tile α)
  have hnorm_sum_fin : (∑' α : Kˣ, ∫⁻ q in Q₀, ‖Wq (diagEquiv α q)‖ₑ ∂ν) < ⊤ :=
    rankTwo_whittaker_sum_norm_lt_top Q₀ hQ0_meas diagMeasEquiv hdiag_mp
      hQ_tiles hQ_disj hQ_tile_meas Wq ht_W
  rw [integral_indicator hQ0_meas]
  calc (∫ q in Q₀, ∑' α : Kˣ, Wq (inverseCoset H (rationalNormOneGL 2 K (diagFirst2 α) * q.out⁻¹)) ∂ν)
      = ∫ q in Q₀, ∑' α : Kˣ, Wq (diagEquiv α q) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun q => tsum_congr fun α => hWq_diag α q)
    _ = ∑' α : Kˣ, ∫ q in Q₀, Wq (diagEquiv α q) ∂ν :=
        integral_tsum (fun α => (hWq_comp_int α).aestronglyMeasurable) hnorm_sum_fin.ne
    _ = ∑' α : Kˣ, ∫ q in (diagEquiv α) '' Q₀, Wq q ∂ν :=
        tsum_congr fun α => by
          have hemb := (diagMeasEquiv α).measurableEmbedding
          rw [← integral_indicator hQ0_meas, ← integral_indicator (hQ_tile_meas α),
            ← (hdiag_mp α).integral_comp hemb (((diagEquiv α) '' Q₀).indicator Wq)]
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          dsimp only
          by_cases hq : q ∈ Q₀
          · rw [Set.indicator_of_mem hq,
              Set.indicator_of_mem (Set.mem_image_of_mem (diagEquiv α) hq)]
          · have hni : diagEquiv α q ∉ (diagEquiv α) '' Q₀ := by
              rintro ⟨q', hq', heq⟩; exact hq ((diagEquiv α).injective heq ▸ hq')
            rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hni]
    _ = ∫ q in ⋃ α : Kˣ, (diagEquiv α) '' Q₀, Wq q ∂ν :=
        (integral_iUnion hQ_tile_meas hQ_disj (by rw [hQ_tiles]; exact ht_W.integrableOn)).symm
    _ = ∫ q, Wq q ∂ν := by rw [hQ_tiles, Measure.restrict_univ]

/-- Non-vacuous witness instantiating `globalRankinSelberg_mirabolic_unfolding` on the
genuine rank-one automorphic quotient with `rankOneUnitCusp`, `standardVectorTest 1 K`,
`ω = 1`, and `s = 4`. -/
theorem globalRankinSelberg_mirabolic_unfolding_witness_rankOne
    (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure] :
    globalRankinSelberg (standardVectorTest 1 K).eval 1
        (GlobalRapidInput.ofRankOneCusp μ (rankOneUnitCusp μ))
        (GlobalRapidInput.ofRankOneCusp μ (rankOneUnitCusp μ)) 4 =
      ∫ t, (∫ g in mirabolicDomain 0 K,
          ((rankOneUnitCusp μ).val.val g.val *
            starRingEnd ℂ ((rankOneUnitCusp μ).val.val g.val)) *
            (standardVectorTest 1 K).eval
              (rowScaleRight t g.val (diagVec (Fin 1) K (lastMatrixRow 1)))
          ∂μ) * (((1 : CFT.Hecke K) t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ (4 : ℂ))
        ∂Idele.classSlice K := by
  have h := globalRankinSelberg_mirabolic_unfolding
    (standardVectorTest_mem_schwartzBruhat 1 K) 1
    (GlobalRapidInput.ofRankOneCusp μ (rankOneUnitCusp μ))
    (GlobalRapidInput.ofRankOneCusp μ (rankOneUnitCusp μ))
    (show (3 : ℝ) < (4 : ℂ).re by norm_num)
  convert h using 1
  simp [GlobalRapidInput.ofRankOneCusp, GlobalRapidInput.ofCusp]

end RankTwoGlobalUnfolding

end TruthMines.Core.NumberTheory.Automorphic.Global

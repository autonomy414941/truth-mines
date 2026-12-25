/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerNonzeroFrequency

/-!
# All-rank adelic cuspidal Whittaker detection

The proof uses one compact vector quotient per column. Fourier uniqueness
is only applied to a function whose coefficients have been shown to vanish;
no summability assumption is placed on arbitrary continuous cuspidal
functions.

Classical antecedents: Shalika, *The multiplicity one theorem for GL(n)*,
Ann. of Math. 100 (1974), 171–193, and the mirabolic Fourier argument
of Piatetski-Shapiro. This module proves detection, not spectral
factorization, analytic Fourier-series convergence, or strong multiplicity
one.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix MeasureTheory NumberField Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

theorem columnWhittakerPeriod_one (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) :
    columnWhittakerPeriod 1 φ g = globalWhittakerCoeff φ g := by
  have h (p : Pattern n) (hp : p.grp (Adele K) ≤ Gn.N n (Adele K))
      (he : p = Pattern.full n) :
      radicalPeriod p (radicalGenericCharacter p hp) φ g = globalWhittakerCoeff φ g := by
    subst p
    rfl
  exact h (afterColumns n 1) (afterColumns_le_full 1 (Adele K)) (afterColumns_one n)

theorem columnSlice_zero_input {r : ℕ} (hrn : r < n) (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) :
    columnSlice hrn φ g 0 = columnWhittakerPeriod (r + 1) φ g := by
  let u := columnVector hrn (0 : Fin r → Adele K)
  have he : u = u * u := by
    simpa only [zero_add] using
      (columnVector_add (R := Adele K) hrn (0 : Fin r → Adele K) (0 : Fin r → Adele K))
  have hu : u = 1 := (mul_left_cancel ((mul_one u).trans he)).symm
  change columnWhittakerPeriod (r + 1) φ (u.val * g) = _
  simp [hu]

/-- One upward reconstruction step on all adelic mirabolic arguments. -/
theorem columnWhittakerPeriod_succ_zero_on_mirabolic {r : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (h : ∀ p ∈ mirabolicSubgroup n (Adele K), columnWhittakerPeriod r φ p = 0) :
    ∀ p ∈ mirabolicSubgroup n (Adele K), columnWhittakerPeriod (r + 1) φ p = 0 := by
  intro g hg
  let s := (exists_compact_exact_adele_domain K).choose
  obtain ⟨hs, _, hu⟩ := (exists_compact_exact_adele_domain K).choose_spec
  have hs' : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs.nullMeasurableSet hu
  have hzero (a : Fin r → K) : columnFourier hrn φ g a = 0 := by
    by_cases ha : a = 0
    · rw [ha, columnFourier_zero hrn hr hφ]
    · obtain ⟨d, hd⟩ := columnFourier_nonzero hrn hr hφ g a ha
      rw [hd, h _ ((mirabolicSubgroup n (Adele K)).mul_mem d.property hg)]
  have hf := vecFourier_zero_of_coefficients_zero hs hu (adele_dx_domain_eq_one hs')
    (columnSlice hrn φ g) (continuous_columnSlice hrn hφ.continuous g)
    (columnSlice_periodic hrn hφ.left_invariant g) hzero
  have he := congrFun hf (0 : Fin r → Adele K)
  simpa only [columnSlice_zero_input, Pi.zero_apply] using he

/-- Vanishing of the Whittaker coefficient on the actual adelic
mirabolic detects the vanishing of the cusp function there. -/
theorem _root_.TruthMines.Core.NumberTheory.Automorphic.IsCuspidalAutomorphicFunction.zero_on_mirabolic_of_whittaker_zero_on_mirabolic
    (hn : 0 < n) {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (hW : ∀ p ∈ mirabolicSubgroup n (Adele K), globalWhittakerCoeff φ p = 0) :
    ∀ p ∈ mirabolicSubgroup n (Adele K), φ p = 0 := by
  have h (k : ℕ) : k + 1 ≤ n → ∀ p ∈ mirabolicSubgroup n (Adele K),
      columnWhittakerPeriod (k + 1) φ p = 0 := by
    induction k with
    | zero =>
      intro _ p hp
      exact (columnWhittakerPeriod_one φ p).trans (hW p hp)
    | succ k ih =>
      intro hk
      exact columnWhittakerPeriod_succ_zero_on_mirabolic (r := k + 1) (by omega) (by omega)
        hφ (ih (by omega))
  intro p hp
  have he : n - 1 + 1 = n := by omega
  have hp' := h (n - 1) (by omega) p hp
  rwa [he, columnWhittakerPeriod_end] at hp'

/-- The classical globally generic detection theorem, expressed on genuine
continuous adelic cusp functions before choosing representation
realizations. -/
theorem _root_.TruthMines.Core.NumberTheory.Automorphic.IsCuspidalAutomorphicFunction.eq_zero_of_globalWhittakerCoeff_zero
    (hn : 0 < n) {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (hz : ∀ g, globalWhittakerCoeff φ g = 0) : φ = 0 := by
  funext g
  let φg : AdelicGL n K → ℂ := fun p => φ (p * g)
  have hg : IsCuspidalAutomorphicFunction φg := hφ.mulRight g
  have hgW (p : AdelicGL n K) : globalWhittakerCoeff φg p = 0 := by
    rw [show φg = (fun h => φ (h * g)) from rfl, globalWhittakerCoeff_mulRight, hz]
  have hp := hg.zero_on_mirabolic_of_whittaker_zero_on_mirabolic hn
    (fun p _ => hgW p) 1 (mirabolicSubgroup n (Adele K)).one_mem
  simpa only [φg, one_mul, Pi.zero_apply] using hp

/-- A fixed central transformation law lets the actual adelic mirabolic
detection theorem determine the entire cusp function. -/
theorem _root_.TruthMines.Core.NumberTheory.Automorphic.IsCuspidalAutomorphicFunction.eq_zero_of_mirabolic_whittaker_zero (m : ℕ)
    {φ : AdelicGL (m + 1) K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (ω : (Adele K)ˣ →* ℂˣ)
    (hω : ∀ (p : AdelicGL (m + 1) K) (z : (Adele K)ˣ),
      φ (p * Gn.scalar (m + 1) z) = (ω z : ℂ) * φ p)
    (hW : ∀ p ∈ mirabolicSubgroup (m + 1) (Adele K), globalWhittakerCoeff φ p = 0) :
    φ = 0 := by
  let S : Set (AdelicGL (m + 1) K) := {x | φ x = 0}
  have hp := hφ.zero_on_mirabolic_of_whittaker_zero_on_mirabolic (by omega) hW
  have hS : Dense S := (dense_global_rational_mirabolic_center (K := K) m).mono (by
    rintro _ ⟨γ, p, hpm, z, rfl⟩
    change φ (rationalGL (m + 1) K γ * p * Gn.scalar (m + 1) z) = 0
    rw [mul_assoc, hφ.left_invariant, hω, hp p hpm, mul_zero])
  have hc : IsClosed S := isClosed_eq hφ.continuous continuous_const
  have hU := hS.closure_eq
  rw [hc.closure_eq] at hU
  funext g
  change g ∈ S
  rw [hU]
  exact Set.mem_univ g

end TruthMines.Core.NumberTheory.Automorphic.Global

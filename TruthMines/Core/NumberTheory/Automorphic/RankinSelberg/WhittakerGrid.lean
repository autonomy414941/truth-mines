/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.JacquetChamberFinite
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RecurrenceSeries

/-! # The actual Whittaker recurrences in integral chamber coordinates

The simple-root coordinates are successive differences of diagonal
valuations; the last coordinate is the common central translation. -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix Filter NumberField Topology Representation
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Finset

/-- Successive differences, including the final central coordinate,
recover the torus valuation vector. -/
def chamberExponent {m : ℕ} (b : Fin m → ℤ) (j : Fin m) : ℤ :=
  ∑ i : Fin m, if j.val ≤ i.val then b i else 0

theorem chamberExponent_difference {n : ℕ} (b : Fin (n + 1) → ℤ) (i : Fin n) :
    chamberExponent b i.castSucc - chamberExponent b i.succ = b i.castSucc := by
  rw [chamberExponent, chamberExponent, ← sum_sub_distrib]
  rw [sum_eq_single i.castSucc]
  · simp
  · intro j _ hj
    have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
    change (if i.val ≤ j.val then b j else 0) -
      (if i.val + 1 ≤ j.val then b j else 0) = 0
    by_cases h : i.val ≤ j.val
    · rw [ite_eq_left h, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right h, ite_eq_right (by omega), sub_self]
  · simp

theorem chamberExponent_single_add {m : ℕ} (b : Fin m → ℤ)
    (i j : Fin m) (h : ℤ) :
    chamberExponent (Function.update b i (b i + h)) j =
      chamberExponent b j + if j.val ≤ i.val then h else 0 := by
  classical
  have he (k : Fin m) :
      (if j.val ≤ k.val then Function.update b i (b i + h) k else 0) =
        (if j.val ≤ k.val then b k else 0) +
          if k = i then (if j.val ≤ i.val then h else 0) else 0 := by
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self, ite_true]
      split <;> simp_all
    · simp [hk]
  simp only [chamberExponent, he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- The diagonal torus indexed by its successive root valuations. -/
noncomputable def chamberCoordinates {m : ℕ} (b : Fin m → ℤ) :
    Fin m → Fvˣ :=
  fun j => v.uniformizer ^ chamberExponent b j

theorem chamberCoordinates_simpleRatio {n : ℕ} (b : Fin (n + 1) → ℤ) (i : Fin n) :
    chamberCoordinates v b i.castSucc / chamberCoordinates v b i.succ =
      v.uniformizer ^ b i.castSucc := by
  rw [chamberCoordinates, chamberCoordinates, div_eq_mul_inv, ← _root_.zpow_sub, chamberExponent_difference]

theorem chamberCoordinates_step {m : ℕ} (b : Fin m → ℤ) (i : Fin m) :
    Gn.diag (chamberCoordinates v (Function.update b i (b i + 1))) =
      Gn.diag (chamberCoordinates v b) *
        maximalParabolicDiagonal v (i.val + 1) v.uniformizer := by
  rw [maximalParabolicDiagonal, ← map_mul]
  congr 1
  funext j
  change v.uniformizer ^ chamberExponent (Function.update b i (b i + 1)) j =
    v.uniformizer ^ chamberExponent b j *
      if j.val < i.val + 1 then v.uniformizer else 1
  rw [chamberExponent_single_add, _root_.zpow_add]
  by_cases hj : j.val ≤ i.val
  · rw [ite_eq_left hj, ite_eq_left (by omega), zpow_one]
  · rw [ite_eq_right hj, ite_eq_right (by omega), zpow_zero]

/-- Uniformizer contraction in the actual place topology. This is not
the modulus of the normalized additive Haar measure. -/
private theorem chamberUniformizer_norm :
    ‖(v.uniformizer : Fv)‖ = v.step⁻¹ := by
  simpa only [v.ord_uniformizer, _root_.zpow_neg_one] using v.norm_eq v.uniformizer

/-- A genuine torus grid in the Whittaker model. -/
noncomputable def chamberWhittaker {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL m v) V) (ell : V →ₗ[ℂ] ℂ) (w : V)
    (L : Fin m → ℤ) (a : Fin m → ℕ) : ℂ :=
  ell (ρ (Gn.diag (chamberCoordinates v (fun j => L j + a j))) w)

theorem chamberWhittaker_shift_aeval {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL m v) V) (ell : V →ₗ[ℂ] ℂ) (w : V)
    (L : Fin m → ℤ) (a : Fin m → ℕ) (i : Fin m) (P : Polynomial ℂ) (r : ℕ) :
    (Polynomial.aeval (sequenceShiftAlg ℂ).toLinearMap P
      (fun k => chamberWhittaker v ρ ell w L (Function.update a i k))) r =
      chamberWhittaker v ρ ell (Polynomial.aeval
        (ρ (maximalParabolicDiagonal v (i.val + 1) v.uniformizer)) P w)
        L (Function.update a i r) := by
  classical
  let f : V →ₗ[ℂ] (ℕ → ℂ) := LinearMap.pi fun k =>
    ell ∘ₗ ρ (Gn.diag (chamberCoordinates v (fun j => L j + Function.update a i k j)))
  have hf (x : V) :
      f (ρ (maximalParabolicDiagonal v (i.val + 1) v.uniformizer) x) =
        (sequenceShiftAlg ℂ).toLinearMap (f x) := by
    funext k
    change ell (ρ _ (ρ _ x)) = ell (ρ _ x)
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    have he : (fun j => L j + Function.update a i (k+1) j : Fin m → ℤ) =
        Function.update (fun j => L j + Function.update a i k j) i
          ((fun j => L j + Function.update a i k j) i + 1) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [Nat.cast_succ, add_assoc]
      · simp [hj]
    rw [he, chamberCoordinates_step]
  exact congrFun (map_aeval_apply_of_intertwines _ _ f hf P w).symm r

/-- For each genuine simple-root direction there is a common polynomial,
with the start of its recurrence uniform in every other torus index. -/
theorem chamberWhittaker_simpleRoot_tail {n : ℕ} (i : Fin n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (hρ : IsSmooth ρ)
    (hadm : ∀ (J : Subgroup (FinitePlaceGL (n+1) v)),
      IsCompact (J : Set (FinitePlaceGL (n+1) v)) →
      IsOpen (J : Set (FinitePlaceGL (n+1) v)) →
        Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)))
    {I : Type*} [Finite I] (generators : I → V)
    (hgen : Submodule.span ℂ (Set.range
      (fun gi : FinitePlaceGL (n+1) v × I => ρ gi.1 (generators gi.2))) = ⊤) :
    ∃ P : Polynomial ℂ, P.Monic ∧ ∀ (ell : V →ₗ[ℂ] ℂ)
      (χ : Gn.N (n+1) Fv →* ℂˣ),
      (∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n+1) u = 1 → χ u = 1) →
      (∀ u w, ell (ρ u.val w) = (χ u).val * ell w) →
      ∀ (w : V) (L : Fin (n+1) → ℤ), ∃ N : ℕ,
        ∀ (a : Fin (n+1) → ℕ) (r : ℕ), N ≤ r →
          (Polynomial.aeval (sequenceShiftAlg ℂ).toLinearMap P
            (fun k => chamberWhittaker v ρ ell w L
              (Function.update a i.castSucc k))) r = 0 := by
  classical
  have hπ : ‖(v.uniformizer : Fv)‖ < 1 := by
    rw [chamberUniformizer_norm]
    exact inv_lt_one_of_one_lt₀ v.one_lt_step
  obtain ⟨P, hP, htail⟩ := exists_finitePlace_whittaker_root_recurrence v i
    v.uniformizer hπ.le ρ hρ hadm generators hgen
  refine ⟨P, hP, fun ell χ hχ hcov w L => ?_⟩
  let A := Fin (n+1) → ℕ
  let F : Filter A := Filter.comap (fun a => a i.castSucc) atTop
  let d : A → Fin (n+1) → Fvˣ :=
    fun a => chamberCoordinates v (fun j => L j + a j)
  have hnorm (a : A) : ‖(d a i.castSucc / d a i.succ).val‖ =
      ‖((v.uniformizer ^ L i.castSucc) : Fvˣ).val‖ *
        ‖(v.uniformizer : Fv)‖ ^ (a i.castSucc) := by
    change ‖(chamberCoordinates v _ i.castSucc / chamberCoordinates v _ i.succ).val‖ = _
    rw [chamberCoordinates_simpleRatio, _root_.zpow_add, Units.val_mul, norm_mul,
      zpow_natCast, Units.val_pow_eq_pow_val, norm_pow]
  have ht : Tendsto (fun a : A => ‖(d a i.castSucc / d a i.succ).val‖) F (𝓝 0) := by
    simp_rw [hnorm]
    have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := ‖(v.uniformizer : Fv)‖) (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hπ)
    have hh := hp.const_mul ‖((v.uniformizer ^ L i.castSucc) : Fvˣ).val‖
    rw [mul_zero] at hh
    exact hh.comp (Filter.tendsto_comap)
  have h := htail F d ht ell χ hχ hcov w
  obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hS)
  refine ⟨N, fun a r hr => ?_⟩
  rw [chamberWhittaker_shift_aeval]
  exact hsub (show (Function.update a i.castSucc r) i.castSucc ∈ S by
    rw [Function.update_self]
    exact hN r hr)


/-- The final parabolic cut has trivial radical, so its positive
Jacquet polynomial is an actual central operator annihilator. -/
theorem finitePlaceCentralShift_monic {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL m v) V) (hρ : IsSmooth ρ)
    (hadm : ∀ (J : Subgroup (FinitePlaceGL m v)),
      IsCompact (J : Set (FinitePlaceGL m v)) → IsOpen (J : Set (FinitePlaceGL m v)) →
        Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)))
    {I : Type*} [Finite I] (generators : I → V)
    (hgen : Submodule.span ℂ (Set.range
      (fun gi : FinitePlaceGL m v × I => ρ gi.1 (generators gi.2))) = ⊤) :
    ∃ P : Polynomial ℂ, P.Monic ∧
      Polynomial.aeval (ρ (maximalParabolicDiagonal v m v.uniformizer)) P = 0 := by
  have hπ : ‖(v.uniformizer : Fv)‖ ≤ 1 := by
    rw [chamberUniformizer_norm]
    exact (inv_lt_one_of_one_lt₀ v.one_lt_step).le
  obtain ⟨P, hP, hann⟩ := finitePlaceMaximalJacquetShift_monic v
    (le_refl m) v.uniformizer hπ ρ hρ hadm generators hgen
  let U := (maximalParabolicPattern m m).grp Fv
  have hU (u : U) : u.val = 1 := by
    apply Units.ext
    ext i j
    exact u.property (by simp only [maximalParabolicPattern_lt]; omega)
  let f : Coinvariants (ρ.comp U.subtype) →ₗ[ℂ] V :=
    Coinvariants.lift _ LinearMap.id (fun u => by
      change LinearMap.id ∘ₗ ρ u.val = LinearMap.id
      rw [hU, map_one]
      rfl)
  have hfi (x : V) : f (Coinvariants.mk (ρ.comp U.subtype) x) = x := rfl
  refine ⟨P, hP, LinearMap.ext fun x => ?_⟩
  have h := jacquetShift_aeval_mk ρ U (maximalParabolicDiagonal v m v.uniformizer)
    (diag_conj_mem_maximalParabolicRadical (fun j => if j.val < m then v.uniformizer else 1))
    P x
  change Coinvariants.mk (ρ.comp U.subtype) (Polynomial.aeval
    (ρ (maximalParabolicDiagonal v m v.uniformizer)) P x) =
    Polynomial.aeval (finitePlaceMaximalJacquetShift v m v.uniformizer ρ) P
      (Coinvariants.mk (ρ.comp U.subtype) x) at h
  rw [hann, LinearMap.zero_apply] at h
  have hf := congrArg f h
  rw [hfi, map_zero] at hf
  exact hf

/-- The true torus grid has uniform recurrences in every simple-root
direction and the central direction, with independently variable tails. -/
theorem chamberWhittaker_grid_tail {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (hρ : IsSmooth ρ)
    (hadm : ∀ (J : Subgroup (FinitePlaceGL (n+1) v)),
      IsCompact (J : Set (FinitePlaceGL (n+1) v)) →
      IsOpen (J : Set (FinitePlaceGL (n+1) v)) →
        Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)))
    {I : Type*} [Finite I] (generators : I → V)
    (hgen : Submodule.span ℂ (Set.range
      (fun gi : FinitePlaceGL (n+1) v × I => ρ gi.1 (generators gi.2))) = ⊤) :
    ∃ P : Fin (n+1) → Polynomial ℂ, (∀ i, (P i).Monic) ∧
      ∀ (ell : V →ₗ[ℂ] ℂ) (χ : Gn.N (n+1) Fv →* ℂˣ),
      (∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n+1) u = 1 → χ u = 1) →
      (∀ u w, ell (ρ u.val w) = (χ u).val * ell w) →
      ∀ (w : V) (L : Fin (n+1) → ℤ), ∃ N : Fin (n+1) → ℕ,
        ∀ i (a : Fin (n+1) → ℕ) (r : ℕ), N i ≤ r →
          (Polynomial.aeval (sequenceShiftAlg ℂ).toLinearMap (P i)
            (fun k => chamberWhittaker v ρ ell w L (Function.update a i k))) r = 0 := by
  classical
  have hex (i : Fin (n+1)) : ∃ P : Polynomial ℂ, P.Monic ∧
      ∀ (ell : V →ₗ[ℂ] ℂ) (χ : Gn.N (n+1) Fv →* ℂˣ),
      (∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n+1) u = 1 → χ u = 1) →
      (∀ u w, ell (ρ u.val w) = (χ u).val * ell w) →
      ∀ (w : V) (L : Fin (n+1) → ℤ), ∃ N : ℕ,
        ∀ (a : Fin (n+1) → ℕ) (r : ℕ), N ≤ r →
          (Polynomial.aeval (sequenceShiftAlg ℂ).toLinearMap P
            (fun k => chamberWhittaker v ρ ell w L (Function.update a i k))) r = 0 := by
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have hij : j.castSucc = i := Fin.ext rfl
      rw [← hij]
      exact chamberWhittaker_simpleRoot_tail v j ρ hρ hadm generators hgen
    · have hi' : i.val + 1 = n+1 := by omega
      obtain ⟨P, hP, hann⟩ := finitePlaceCentralShift_monic v ρ hρ hadm generators hgen
      refine ⟨P, hP, fun ell χ hχ hcov w L => ⟨0, fun a r hr => ?_⟩⟩
      rw [chamberWhittaker_shift_aeval, hi', hann, LinearMap.zero_apply]
      simp [chamberWhittaker]
  choose P hP htail using hex
  refine ⟨P, hP, fun ell χ hχ hcov w L => ?_⟩
  choose N hN using fun i => htail i ell χ hχ hcov w L
  exact ⟨N, fun i => hN i⟩

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.ChamberRowTest
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RecurrenceGridAnalytic

/-!
# A common rational denominator for actual paired Whittaker series

The Schwartz test is evaluated on the true row of the torus times the
chosen right compact element. Only its central coordinate varies.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix Filter NumberField Topology Representation Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Finset

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "G" => FinitePlaceGL (n+1) v

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The genuine paired coefficient at the torus applied to a fixed row
test. For an actual right translate the vectors are `ρ k w`, `τ k z`
and the row is `lastMatrixRow k`. -/
noncomputable def pairedChamberCoefficient (ρ : Representation ℂ G V)
    (ell : V →ₗ[ℂ] ℂ) (τ : Representation ℂ G W) (m : W →ₗ[ℂ] ℂ)
    (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ) (x : Fin (n+1) → Fv)
    (L : Fin (n+1) → ℤ) (a : Fin (n+1) → ℕ) : ℂ :=
  chamberWhittaker v ρ ell w L a * chamberWhittaker v τ m z L a *
    Φ (((v.uniformizer ^ (L (Fin.last n) + a (Fin.last n)) : Fvˣ).val) • x)

private theorem aeval_shift_eq_zero_of_tail_eq_mul {P : Polynomial ℂ}
    (f g : ℕ → ℂ) (c : ℂ) (r : ℕ)
    (hfg : ∀ j, r ≤ j → f j = g j * c)
    (hg : (Polynomial.aeval (sequenceShiftAlg ℂ).toLinearMap P g) r = 0) :
    (Polynomial.aeval (sequenceShiftAlg ℂ).toLinearMap P f) r = 0 := by
  rw [aeval_sequenceShift_apply] at hg ⊢
  calc
    _ = (∑ j ∈ range (P.natDegree+1), P.coeff j * g (r+j)) * c := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [hfg _ (by omega), mul_assoc]
    _ = 0 := by rw [hg, zero_mul]

/-- One common denominator and one genuine absolute convergence disk
work for every pair of Whittaker data and every compact locally constant
row test. The integer origin may be chosen separately for each test. -/
theorem exists_pairedChamber_common_denominator
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hρadm : ∀ (J : Subgroup G), IsCompact (J : Set G) → IsOpen (J : Set G) →
      Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)))
    {I : Type*} [Finite I] (gρ : I → V)
    (hρgen : Submodule.span ℂ (Set.range (fun gi : G × I => ρ gi.1 (gρ gi.2))) = ⊤)
    (τ : Representation ℂ G W) (hτ : IsSmooth τ)
    (hτadm : ∀ (J : Subgroup G), IsCompact (J : Set G) → IsOpen (J : Set G) →
      Module.Finite ℂ ↥(Representation.invariants (τ.comp J.subtype)))
    {J : Type*} [Finite J] (gτ : J → W)
    (hτgen : Submodule.span ℂ (Set.range (fun gi : G × J => τ gi.1 (gτ gi.2))) = ⊤)
    (T : Fin (n+1) → Polynomial ℂ) (hT : ∀ i, (T i).eval 0 = 0) :
    ∃ (D : Polynomial ℂ) (r : ℝ), D.eval 0 = 1 ∧ 0 < r ∧
      ∀ (ell : V →ₗ[ℂ] ℂ) (m : W →ₗ[ℂ] ℂ),
      (∀ u w, ell (ρ u.val w) =
        (Whittaker.upperUnipotentWhittakerCharacter v (n+1) u).val * ell w) →
      (∀ u z, m (τ u.val z) =
        ((Whittaker.upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z) →
      ∀ (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ),
      IsLocallyConstant Φ → HasCompactSupport Φ →
      ∀ (x : Fin (n+1) → Fv) (L : Fin (n+1) → ℤ),
      ∃ Q : Polynomial ℂ, ∀ t : ℂ, ‖t‖ < r →
        Summable (fun a : Fin (n+1) → ℕ =>
          ‖pairedChamberCoefficient v ρ ell τ m w z Φ x L a *
            ∏ i, (T i).eval t ^ (a i)‖) ∧
        D.eval t * (∑' a : Fin (n+1) → ℕ,
          pairedChamberCoefficient v ρ ell τ m w z Φ x L a *
            ∏ i, (T i).eval t ^ (a i)) = Q.eval t := by
  classical
  obtain ⟨P, hP, hPt⟩ := chamberWhittaker_grid_tail v ρ hρ hρadm gρ hρgen
  obtain ⟨Q, hQ, hQt⟩ := chamberWhittaker_grid_tail v τ hτ hτadm gτ hτgen
  choose R hR hRt using fun i =>
    exists_monic_for_pointwise_tail_product (P i) (Q i) (hP i) (hQ i)
  obtain ⟨r, hr, hD, hsum⟩ := exists_grid_common_denominator R T hR hT
  refine ⟨∏ i, (R i).reverse.comp (T i), r, hD, hr, fun ell m hcovl hcovm w z Φ hΦ hΦc x L => ?_⟩
  let χ := Whittaker.upperUnipotentWhittakerCharacter v (n+1)
  let χ' : Gn.N (n+1) Fv →* ℂˣ :=
    { toFun := fun u => (χ u)⁻¹
      map_one' := by simp
      map_mul' := fun u t => by simp [map_mul, mul_comm] }
  have hχ' (u : Gn.N (n+1) Fv) : χ' u = (χ u)⁻¹ := rfl
  obtain ⟨N₁, h₁⟩ := hPt ell χ (fun _ hu => hu) hcovl w L
  obtain ⟨N₂, h₂⟩ := hQt m χ' (fun u hu => by simp [hχ', χ, hu])
    hcovm z L
  have hφ : ∃ C : ℕ, ∀ a : ℕ, C ≤ a →
      Φ (((v.uniformizer ^ (L (Fin.last n) + a) : Fvˣ).val) • x) = Φ 0 := by
    by_cases hx : x = 0
    · exact ⟨0, fun a _ => by simp [hx]⟩
    obtain ⟨_, U, _, _, hU⟩ := exists_chamberRowTest_cutoffs v Φ hΦ hΦc
      {x} isCompact_singleton ⟨x, rfl⟩ (by simpa using Ne.symm hx)
    refine ⟨(U-L (Fin.last n)).toNat, fun a ha => ?_⟩
    apply hU x rfl _ (by omega)
  obtain ⟨C, hC⟩ := hφ
  let N (i : Fin (n+1)) := max (max (N₁ i) (N₂ i)) C
  refine hsum (pairedChamberCoefficient v ρ ell τ m w z Φ x L) N (fun i a b hb => ?_)
  let u (j : ℕ) := chamberWhittaker v ρ ell w L (Function.update a i j)
  let t (j : ℕ) := chamberWhittaker v τ m z L (Function.update a i j)
  have htail := hRt i u t (N i)
    (fun j hj => h₁ i a j (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)))
    (fun j hj => h₂ i a j (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj)))
    b hb
  by_cases hi : i = Fin.last n
  · subst i
    refine aeval_shift_eq_zero_of_tail_eq_mul _ (u * t) (Φ 0) b ?_ htail
    intro j hj
    simp only [pairedChamberCoefficient, Function.update_self, Pi.mul_apply, u, t]
    rw [hC j (le_trans (le_max_right _ _) (le_trans hb hj))]
  · refine aeval_shift_eq_zero_of_tail_eq_mul _ (u * t)
      (Φ (((v.uniformizer ^ (L (Fin.last n) + a (Fin.last n)) : Fvˣ).val) • x))
      b ?_ htail
    intro j _
    simp [pairedChamberCoefficient, u, t, Function.update_of_ne (Ne.symm hi)]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

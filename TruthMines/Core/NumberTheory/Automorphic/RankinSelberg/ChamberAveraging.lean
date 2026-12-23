/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.CompactChamberData
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.ChamberWeights
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WhittakerPairSeries

/-!
# Genuine compact averages of the arbitrary local zeta integrand

The true Schwartz test and paired Whittaker functions give a single
lower-bounded integer chamber. Finite right-compact data transfer the
uniform recurrence denominator to the actual Haar averages and ensure
absolute integrability of their orbit sum.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Filter Topology Polynomial Representation
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Finset Whittaker

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "G" => FinitePlaceGL (n+1) v
local notation "K₀" => finitePlaceIntegralSubgroup (n+1) v
local notation "μ" => finitePlaceSphericalHaar (n+1) v

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The paired Whittaker and Schwartz factor on the actual chamber
matrix times a right compact representative. -/
noncomputable def chamberPairAt (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G W) (m : W →ₗ[ℂ] ℂ)
    (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ)
    (b : Fin (n+1) → ℤ) (k : G) : ℂ :=
  let g := Gn.diag (chamberCoordinates v b) * k
  ell (ρ g w) * m (τ g z) * Φ (lastMatrixRow g)

/-- The factor depends only on the three simultaneous right-compact
data: the two translated vectors and the full central row profile. -/
theorem chamberPairAt_eq_of_chamberRightData
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G W) (m : W →ₗ[ℂ] ℂ)
    (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ)
    (b : Fin (n+1) → ℤ) (k k' : K₀)
    (h : chamberRightData v ρ τ w z Φ k = chamberRightData v ρ τ w z Φ k') :
    chamberPairAt v ρ ell τ m w z Φ b k.val =
      chamberPairAt v ρ ell τ m w z Φ b k'.val := by
  have hρ : ρ k.val w = ρ k'.val w := congrArg (fun t => t.1.1) h
  have hτ : τ k.val z = τ k'.val z := congrArg (fun t => t.1.2) h
  have hp : chamberRowProfile v Φ k (b (Fin.last n)) =
      chamberRowProfile v Φ k' (b (Fin.last n)) := congrArg (fun t => t.2 (b (Fin.last n))) h
  simp only [chamberPairAt, map_mul, Module.End.mul_apply, hρ, hτ,
    lastMatrixRow_chamber_mul]
  exact congrArg (_ * ·) hp

theorem chamberPairAt_shift
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G W) (m : W →ₗ[ℂ] ℂ)
    (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ)
    (L : Fin (n+1) → ℤ) (a : Fin (n+1) → ℕ) (k : G) :
    chamberPairAt v ρ ell τ m w z Φ (fun i => L i + a i) k =
      pairedChamberCoefficient v ρ ell τ m (ρ k w) (τ k z) Φ (lastMatrixRow k) L a := by
  simp [chamberPairAt, pairedChamberCoefficient, chamberWhittaker, map_mul,
    Module.End.mul_apply, lastMatrixRow_chamber_mul]

/-- The full arbitrary-data compact averages of the arithmetic-weighted
integer chamber have one common denominator, an explicit Laurent origin,
and an absolutely summable series of genuine Haar integrals of norms. -/
theorem exists_compactChamber_common_denominator
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hρadm : ∀ (J : Subgroup G), IsCompact (J : Set G) → IsOpen (J : Set G) →
      Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)))
    {I : Type*} [Finite I] (gρ : I → V)
    (hρgen : Submodule.span ℂ (Set.range (fun gi : G × I => ρ gi.1 (gρ gi.2))) = ⊤)
    (τ : Representation ℂ G W) (hτ : IsSmooth τ)
    (hτadm : ∀ (J : Subgroup G), IsCompact (J : Set G) → IsOpen (J : Set G) →
      Module.Finite ℂ ↥(Representation.invariants (τ.comp J.subtype)))
    {J : Type*} [Finite J] (gτ : J → W)
    (hτgen : Submodule.span ℂ (Set.range (fun gi : G × J => τ gi.1 (gτ gi.2))) = ⊤) :
    ∃ (D : Polynomial ℂ) (r : ℝ), D.eval 0 = 1 ∧ 0 < r ∧
      ∀ (ell : V →ₗ[ℂ] ℂ) (m : W →ₗ[ℂ] ℂ),
      (∀ u w, ell (ρ u.val w) =
        (upperUnipotentWhittakerCharacter v (n+1) u).val * ell w) →
      (∀ u z, m (τ u.val z) =
        ((upperUnipotentWhittakerCharacter v (n+1) u)⁻¹).val * m z) →
      ∀ (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ),
      IsLocallyConstant Φ → HasCompactSupport Φ →
      ∃ (L : Fin (n+1) → ℤ) (P : Polynomial ℂ),
        (∀ b : Fin (n+1) → ℤ, (∃ i, b i < L i) →
          ∀ k ∈ K₀, chamberPairAt v ρ ell τ m w z Φ b k = 0) ∧
        ∀ s : ℂ, ‖(finitePlaceLaurentParameter v s : ℂ)‖ < r →
          (∀ b : Fin (n+1) → ℤ,
            IntegrableOn (fun k => chamberSpectralWeight v b s *
              chamberPairAt v ρ ell τ m w z Φ b k) (K₀ : Set G) μ) ∧
          Summable (fun a : Fin (n+1) → ℕ =>
            ∫ k in K₀, ‖chamberSpectralWeight v (fun i => L i + a i) s *
              chamberPairAt v ρ ell τ m w z Φ (fun i => L i + a i) k‖ ∂μ) ∧
          D.eval (finitePlaceLaurentParameter v s : ℂ) *
            (∑' a : Fin (n+1) → ℕ, ∫ k in K₀,
              chamberSpectralWeight v (fun i => L i + a i) s *
              chamberPairAt v ρ ell τ m w z Φ (fun i => L i + a i) k ∂μ) =
            chamberSpectralWeight v L s * P.eval (finitePlaceLaurentParameter v s : ℂ) := by
  classical
  let T := chamberWeightPolynomial (n := n) v
  obtain ⟨D, r, hD, hr, hden⟩ := exists_pairedChamber_common_denominator v
    ρ hρ hρadm gρ hρgen τ hτ hτadm gτ hτgen T (chamberWeightPolynomial_eval_zero v)
  refine ⟨D, r, hD, hr, fun ell m hcovl hcovm w z Φ hΦ hΦc => ?_⟩
  let CData := (V × W) × (ℤ → ℂ)
  let f : K₀ → CData := chamberRightData v ρ τ w z Φ
  have hloc : IsLocallyConstant f := isLocallyConstant_chamberRightData v ρ hρ τ hτ w z Φ hΦ hΦc
  obtain ⟨F, hF, hAvg⟩ := finite_fiber_setIntegral (E := ℂ) (K₀ : Set G)
    (finitePlaceIntegralSubgroup_isOpen (n+1) v) (finitePlaceIntegralSubgroup_isCompact (n+1) v)
    μ f hloc
  obtain ⟨F', hF', hAbs⟩ := finite_fiber_setIntegral (E := ℝ) (K₀ : Set G)
    (finitePlaceIntegralSubgroup_isOpen (n+1) v) (finitePlaceIntegralSubgroup_isCompact (n+1) v)
    μ f hloc
  have hFF : F' = F := by ext c; rw [hF, hF']
  subst F'
  let rep (c : CData) : K₀ :=
    if hc : c ∈ F then Classical.choose ((hF c).1 hc) else 1
  have hrep (c : CData) (hc : c ∈ F) : f (rep c) = c := by
    rw [show rep c = Classical.choose ((hF c).1 hc) by simp [rep, hc]]
    exact Classical.choose_spec ((hF c).1 hc)
  have hFne : F.Nonempty := ⟨f 1, (hF _).2 ⟨1, rfl⟩⟩
  let b₀ : CData → Fin n → ℤ := fun c i =>
    Classical.choose (exists_whittaker_chamber_lowerBound v i ρ hρ ell
      (upperUnipotentWhittakerCharacter v (n+1)) (fun _ h => h) hcovl (ρ (rep c).val w))
  have hb₀ (c : CData) (i : Fin n) (b : Fin (n+1) → ℤ) (hb : b i.castSucc < b₀ c i) :
      ell (ρ (Gn.diag (chamberCoordinates v b)) (ρ (rep c).val w)) = 0 :=
    Classical.choose_spec (exists_whittaker_chamber_lowerBound v i ρ hρ ell
      (upperUnipotentWhittakerCharacter v (n+1)) (fun _ h => h) hcovl (ρ (rep c).val w)) b hb
  let S := lastMatrixRow '' (K₀ : Set G)
  obtain ⟨L₀, T₀, _, hrow, _⟩ := exists_chamberRowTest_cutoffs v Φ hΦ hΦc S
    ((finitePlaceIntegralSubgroup_isCompact (n+1) v).image continuous_lastMatrixRow)
    ⟨lastMatrixRow (1 : G), ⟨1, (finitePlaceIntegralSubgroup (n+1) v).one_mem, rfl⟩⟩
    (by rintro ⟨k, _, hk⟩; exact lastMatrixRow_ne_zero k hk)
  let L : Fin (n+1) → ℤ := Fin.lastCases L₀ (fun i => F.inf' hFne (fun c => b₀ c i))
  have hsupp (b : Fin (n+1) → ℤ) (hb : ∃ i, b i < L i) (k : G) (hk : k ∈ K₀) :
      chamberPairAt v ρ ell τ m w z Φ b k = 0 := by
    obtain ⟨i, hi⟩ := hb
    let k' : K₀ := ⟨k, hk⟩
    let c := f k'
    have hc : c ∈ F := (hF _).2 ⟨k', rfl⟩
    rw [chamberPairAt_eq_of_chamberRightData v ρ ell τ m w z Φ b k' (rep c) (hrep c hc).symm]
    refine Fin.lastCases (motive := fun i => b i < L i →
      chamberPairAt v ρ ell τ m w z Φ b (rep c).val = 0) ?_ (fun j => ?_) i hi
    · intro hi
      rw [show L (Fin.last n) = L₀ by simp [L]] at hi
      simp only [chamberPairAt, lastMatrixRow_chamber_mul]
      rw [hrow _ ⟨(rep c).val, (rep c).property, rfl⟩ _ hi, mul_zero]
    · intro hi
      have hlow : L j.castSucc ≤ b₀ c j := by
        simpa only [L, Fin.lastCases_castSucc] using (Finset.inf'_le (fun c => b₀ c j) hc)
      simp only [chamberPairAt, map_mul, Module.End.mul_apply]
      rw [hb₀ c j b (hi.trans_le hlow), zero_mul, zero_mul]
  let U (c : CData) (a : Fin (n+1) → ℕ) (t : ℂ) :=
    pairedChamberCoefficient v ρ ell τ m (ρ (rep c).val w) (τ (rep c).val z)
      Φ (lastMatrixRow (rep c).val) L a * ∏ i, (T i).eval t ^ (a i)
  choose Q hQ using fun c =>
    hden ell m hcovl hcovm (ρ (rep c).val w) (τ (rep c).val z) Φ hΦ hΦc
      (lastMatrixRow (rep c).val) L
  let mass (c : CData) : ℝ := (finitePlaceSphericalHaar (n+1) v).real (Subtype.val '' (f ⁻¹' {c}))
  refine ⟨L, ∑ c ∈ F, Polynomial.C (mass c : ℂ) * Q c, hsupp, fun s hs => ?_⟩
  let t : ℂ := finitePlaceLaurentParameter v s
  let scale := chamberSpectralWeight v L s
  let g (b : Fin (n+1) → ℤ) (k : G) :=
    chamberSpectralWeight v b s * chamberPairAt v ρ ell τ m w z Φ b k
  have hg (b : Fin (n+1) → ℤ) (k : K₀) : g b k.val = g b (rep (f k)).val := by
    exact congrArg (chamberSpectralWeight v b s * ·)
      (chamberPairAt_eq_of_chamberRightData v ρ ell τ m w z Φ b k (rep (f k))
        (hrep _ ((hF _).2 ⟨k, rfl⟩)).symm)
  have hgs (c : CData) (a : Fin (n+1) → ℕ) :
      g (fun i => L i + a i) (rep c).val = scale * U c a t := by
    simp only [g, chamberPairAt_shift, chamberSpectralWeight_shift,
      scale, U, t]
    ring
  have hAv (a : Fin (n+1) → ℕ) :
      (∫ k in K₀, g (fun i => L i + a i) k ∂μ) =
        ∑ c ∈ F, (mass c : ℂ) * (scale * U c a t) := by
    have hh := (hAvg (g (fun i => L i + a i))
      (fun c => g (fun i => L i + a i) (rep c).val) (hg _)).2
    rw [hh]
    refine sum_congr rfl fun c _ => ?_
    rw [hgs, Complex.real_smul]
    rfl
  have hAb (a : Fin (n+1) → ℕ) :
      (∫ k in K₀, ‖g (fun i => L i + a i) k‖ ∂μ) =
        ∑ c ∈ F, mass c * (‖scale‖ * ‖U c a t‖) := by
    have hh := (hAbs (fun k => ‖g (fun i => L i + a i) k‖)
      (fun c => ‖g (fun i => L i + a i) (rep c).val‖)
      (fun k => congrArg (fun z : ℂ => ‖z‖) (hg _ k))).2
    rw [hh]
    refine sum_congr rfl fun c _ => ?_
    rw [hgs, smul_eq_mul, norm_mul]
    rfl
  have hsum (c : CData) : Summable fun a => ‖U c a t‖ := (hQ c t hs).1
  have hrhs (c : CData) : D.eval t * (∑' a, U c a t) = (Q c).eval t := (hQ c t hs).2
  refine ⟨fun b => (hAvg (g b) (fun c => g b (rep c).val) (hg b)).1, ?_, ?_⟩
  · change Summable fun a : Fin (n+1) → ℕ => ∫ k in K₀, ‖g (fun i => L i + a i) k‖ ∂μ
    simp_rw [hAb]
    exact summable_sum fun c _ => ((hsum c).mul_left ‖scale‖).mul_left (mass c)
  · change D.eval t * (∑' a : Fin (n+1) → ℕ, ∫ k in K₀, g (fun i => L i + a i) k ∂μ) =
      scale * (∑ c ∈ F, Polynomial.C (mass c : ℂ) * Q c).eval t
    simp_rw [hAv]
    rw [Summable.tsum_finsetSum
      (fun c _ => ((hsum c).of_norm.mul_left scale).mul_left (mass c : ℂ)),
      mul_sum, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [tsum_mul_left, tsum_mul_left, Polynomial.eval_mul, Polynomial.eval_C]
    calc
      _ = (mass c : ℂ) * scale * (D.eval t * (∑' a, U c a t)) := by ring
      _ = _ := by rw [hrhs]; ring

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

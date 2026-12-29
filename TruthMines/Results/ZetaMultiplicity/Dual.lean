module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Continuation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Reflection of the absolute value of the completed zeta function

At a complex place the Gaussian with parameter `2π` is self-dual
for the trace pairing with the self-dual measure. At a finite place
one gets a dilation and a nonzero constant. Thus a change to the dual
test multiplies the absolute value by the exponential of a real affine
function of the real part.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis Place Infinity NumberField
open Filter Set
open scoped FourierTransform ComplexConjugate Topology Classical

namespace TruthMines.ZetaMultiplicity

private lemma gaussian (x : ℂ) :
    2 * 𝓕 (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) (conj (2 * x)) =
      (Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) : ℂ) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < (2 * (Real.pi : ℂ)).re := by simp; positivity
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  rw [fourier_gaussian_innerProductSpace hb, Complex.finrank_real_complex, Nat.cast_ofNat,
    div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, Complex.norm_conj,
    norm_mul, Complex.norm_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
    show (2 : ℂ) * (Real.pi / (2 * (Real.pi : ℂ))) = 1 by field_simp, one_mul]
  congr 1
  field_simp

variable {K : Type*} [Field K] [NumberField K]

private lemma self_dual (w : InfinitePlace K) :
    (inf w).fourier ((1 : Hecke K).standard (inf w)) = (1 : Hecke K).standard (inf w) := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [Hecke.standard_real _ hw, Hecke.parityBit_one,
      fourier_wave_small hw (.inl rfl)]
    simp
  · rw [Hecke.standard_complex _ hw, fourier_complex hw
      (fun z => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ))]
    funext x
    rw [map_mul, map_ofNat]
    exact gaussian _

private lemma basic_nonzero (w : FinPlace K) :
    (fin w).fourier (fin w).basic ≠ 0 := by
  intro he
  have hi := fourier_fourier_basic_fin w
  rw [he, Place.fourier_zero] at hi
  have h := congrFun hi (0 : (fin w).Completion)
  simp [basic, indicator] at h

private theorem local_scale (v : Place K) :
    ∃ a b : ℝ, ∀ s : ℂ,
      ‖(1 : Hecke K).localZeta v (hat (1 : Hecke K).standard v) s‖ =
        Real.exp (a * s.re + b) * ‖(1 : Hecke K).localZeta v ((1 : Hecke K).standard v) s‖ := by
  cases v with
  | inf w =>
    refine ⟨0, 0, fun s => ?_⟩
    rw [hat, self_dual]
    simp
  | fin w =>
    obtain ⟨u, c, hc⟩ := exists_fourier_basic_scaled w
    have hc' : c ≠ 0 := by
      intro h
      apply basic_nonzero w
      rw [hc, h]
      ext
      simp
    have hp := (fin w).moduleCharacter_pos (u⁻¹)
    refine ⟨Real.log ((fin w).moduleCharacter ↑(u⁻¹)), Real.log ‖c‖, fun s => ?_⟩
    rw [hat, Hecke.standard, ite_eq_left Hecke.unramified_one, hc,
      Hecke.localZeta_mul, Hecke.localZeta_dilate, norm_mul, norm_mul, Hecke.norm_localTwist,
      Real.rpow_def_of_pos hp, Real.exp_add, Real.exp_log (norm_pos_iff.mpr hc')]
    ring

/-- The completed Dedekind zeta function in Tate's integral normalization. -/
def completedZeta (K : Type*) [Field K] [NumberField K] : ℂ → ℂ :=
  Z (1 : Hecke K).standard 1

/-- Reflection in the left half-plane. The precise real constants
will not be needed. -/
theorem reflection (K : Type*) [Field K] [NumberField K] :
    ∃ a b : ℝ, ∀ s : ℂ, s.re < 0 →
      ‖completedZeta K s‖ = Real.exp (a * (1 - s).re + b) * ‖completedZeta K (1 - s)‖ := by
  let ψ : Hecke K := 1
  choose a b h using (local_scale (K := K))
  have he : ∀ᶠ v in cofinite, hat ψ.standard v = ψ.standard v := by
    filter_upwards [ψ.test_standard.hat.basic, ψ.test_standard.basic] with v hd ho
    exact hd.trans ho.symm
  obtain ⟨S, hS⟩ := outside_finset he
  refine ⟨∑ v ∈ S, a v, ∑ v ∈ S, b v, fun s hs => ?_⟩
  let t := 1 - s
  have ht : 1 < t.re := by simp [t]; linarith
  have hfac : HasProd (fun v => if v ∈ S then Real.exp (a v * t.re + b v) else 1)
      (Real.exp ((∑ v ∈ S, a v) * t.re + ∑ v ∈ S, b v)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Real.exp_sum]
    convert! hasProd_prod_of_ne_finset_one
      (s := S) (f := fun v => if v ∈ S then Real.exp (a v * t.re + b v) else 1)
      (fun _ hv => ite_eq_right hv) using 1
    · exact Finset.prod_congr rfl fun v hv => (ite_eq_left hv).symm
    · infer_instance
  rw [completedZeta, (1 : Hecke K).test_standard.Z_fe 1, inv_one]
  refine (HasProd.norm (ψ.test_standard.hat.Z_hasProd ψ ht)).unique ?_
  refine (hfac.mul (HasProd.norm (ψ.test_standard.Z_hasProd ψ ht))).congr_fun ?_
  intro v
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv]
    exact h v t
  · rw [ite_eq_right hv, one_mul, hS v hv]

end TruthMines.ZetaMultiplicity

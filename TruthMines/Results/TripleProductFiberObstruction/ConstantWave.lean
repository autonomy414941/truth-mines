/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.ConstantSymbol
public import TruthMines.Results.TripleProductFiberObstruction.AngularConstant
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Action of the Hankel transform on a table supported at the origin

Use Fourier orthogonality and the constant phase computation. The
values are actual L² classes on the torus.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped Classical

private lemma power_nontrivial {m : ℤ} (hm : m ≠ 0) : ∃ x : Circle, (x : ℂ)^m ≠ 1 := by
  have hn : m.natAbs + 1 ≠ 0 := by omega
  obtain ⟨c,hc⟩ : ∃ c : ℂ, IsPrimitiveRoot c (m.natAbs+1) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ hn⟩
  refine ⟨⟨c,mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_pow_eq_one hc.pow_eq_one hn)⟩,fun e => ?_⟩
  have he := Int.natAbs_dvd_natAbs.mpr ((hc.zpow_eq_one_iff_dvd m).mp e)
  have := Nat.le_of_dvd (by omega : 0 < m.natAbs) he
  omega

private lemma frequency_integral (L m : ℤ) :
    (∫ z, frequency L m z ∂torusMass) = if L = 0 ∧ m = 0 then 1 else 0 := by
  split
  next h => simp [frequency,h.1,h.2]
  next h =>
    obtain ⟨v,hv⟩ : ∃ v, frequency L m v ≠ 1 := by
      by_cases hm : m = 0
      · obtain ⟨x,hx⟩ := power_nontrivial (show L ≠ 0 from fun e => h ⟨e,hm⟩)
        exact ⟨(1,x),by simpa [frequency] using hx⟩
      · obtain ⟨x,hx⟩ := power_nontrivial hm
        exact ⟨(x,1),by simpa [frequency] using hx⟩
    have he (z : Torus) : frequency L m (v*z) = frequency L m v * frequency L m z := by
      simp only [frequency,Prod.fst_mul,Prod.snd_mul,Circle.coe_mul,mul_zpow]
      ring
    have hi := integral_mul_left_eq_self (μ := torusMass) (frequency L m) v
    simp only [he,integral_const_mul] at hi
    by_contra hn
    exact hv (mul_right_cancel₀ hn (hi.trans (one_mul _).symm))

variable {U : Type} [MeasurableSpace U] {ν : Measure U}

private lemma constant_wave (a : Multiplicity ν) (L m : ℤ) :
    coefficient (Lp.const 2 torusMass a) L m = if L = 0 ∧ m = 0 then a else 0 := by
  trans ∫ z, frequency (-L) (-m) z • a ∂torusMass
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 torusMass a] with z hz
    rw [hz]
    rfl
  · rw [integral_smul_const,frequency_integral]
    simp only [neg_eq_zero]
    split <;> simp

public scoped instance : IsFiniteMeasure reference := by unfold reference; infer_instance

@[expose] public def origin : Channel := ⟨0,0,1⟩

public def single (a : Multiplicity ν) : Table reference ν :=
  fun c => if c = origin then Lp.const 2 reference a else 0

public lemma single_self (a : Multiplicity ν) : single a origin = Lp.const 2 reference a :=
  ite_eq_left rfl

public lemma single_other (a : Multiplicity ν) {c : Channel} (hc : c ≠ origin) :
    single a c = 0 := ite_eq_right hc

public lemma single_ae (a : Multiplicity ν) (c : Channel) :
    ∀ᵐ p ∂reference, single a c p = if c = origin then a else 0 := by
  by_cases hc : c = origin
  · rw [hc,single_self,ite_eq_left rfl]
    exact Lp.coeFn_const 2 reference a
  · rw [single_other a hc,ite_eq_right hc]
    exact Lp.coeFn_zero _ _ _

private lemma single_wave (a : Multiplicity ν) (χ : Angular) :
    Expands (single a) χ (fun _ => Lp.const 2 torusMass (if χ = 1 then a else 0)) := by
  intro L m
  filter_upwards [single_ae a ⟨L,m,χ⟩] with p hp
  rw [hp,constant_wave]
  have he : (Channel.mk L m χ = origin) ↔ L = 0 ∧ m = 0 ∧ χ = 1 := by
    simp only [origin,Channel.mk.injEq]
  simp only [he]
  split_ifs <;> first | rfl | tauto

public lemma single_hankel (D : InducingData) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v : Multiplicity ν, HankelStep D (single v) (single (a • v)) := by
  obtain ⟨a,ha,he⟩ := constant_symbol D
  refine ⟨a,ha,fun v χ => ⟨_,_,single_wave v χ⁻¹,single_wave (a • v) χ,?_⟩⟩
  filter_upwards with p
  have hi := Measure.measurePreserving_inv torusMass
  filter_upwards [Lp.coeFn_const 2 torusMass (if χ = 1 then a • v else 0),
    hi.quasiMeasurePreserving.ae
      (Lp.coeFn_const 2 torusMass (if χ⁻¹ = 1 then v else 0))] with z hz ht
  rw [hz,ht]
  by_cases hχ : χ = 1
  · simp only [Function.const_apply,angular_inv_one,hχ,he,↓reduceIte]
  · simp only [Function.const_apply,angular_inv_one,hχ,↓reduceIte,smul_zero]

end TruthMines.Results.TripleProductFiberObstruction.Chart

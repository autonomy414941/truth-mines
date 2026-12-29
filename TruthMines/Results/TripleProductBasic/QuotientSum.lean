/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagVolume
public import TruthMines.Results.TripleProductBasic.PeriodFormula

/-!
# Absolute and oscillatory integrals on the reduced quotient
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Joint integrability before cancellation under the integral

For fixed torus orders and fixed matrices we only need a compact
set, since the Iwasawa factors translate the support by a constant.
-/

section

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

private def shift (c : Triple v) : Domain v ≃ₜ Domain v :=
  (Homeomorph.refl _).prodCongr ((Homeomorph.addRight c).prodCongr (Homeomorph.refl _))

include h hw

public lemma Lifts.integrable (P : Parameters) (t : Shell) (g : Groups v) :
    Integrable (kernel v χ F P α W t g) (localMeasures v) := by
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  let x := Base.read t.T t.κ m
  by_cases hm : x.diagonal = m
  swap
  · rw [h.kernel_zero P α W t u m k hm]
    exact integrable_zero _ _ _
  rw [← hm]
  let e := shift (lastRoot u)
  let l := onChart v (average (balanced v) A) x ∘ e
  have hl : Continuous l := (average_smooth A (balanced_smooth v) x).continuous.comp e.continuous
  have hs : HasCompactSupport l := (slice_compact x (average_supported A (balanced_support v))).comp_homeomorph e
  let ξ (a : Variables v) := oscillator v χ x t.p a.1 a.2.1 (a.2.2.1 + lastRoot u) a.2.2.2
  have ho : Continuous ξ := by
    have hz : Continuous (fun a : Variables v => a.1.val.val) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
    exact (phase_continuous v χ).comp ((continuous_const.mul hz).mul
      ((joint_continuous v x).comp (e.continuous.comp continuous_snd)))
  have he : kernel v χ F P α W t (matrixTuple u x.diagonal k) =
      fun a => prefactor P α W x t.p * (l a.2 * ξ a) :=
    funext fun a => h.kernel_value hw P x t.p u k a
  rw [he]
  let : SecondCountableTopology (Angular v) :=
    (Units.isEmbedding_val₀.comp (Topology.IsEmbedding.subtypeVal
      (p := fun u => u ∈ Place.subgroup (Place.fin v)))).secondCountableTopology
  unfold localMeasures volume tensorHaar angularHaar angles
  apply (continuous_const.mul ((hl.comp continuous_snd).mul ho)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((isCompact_univ (X := Angular v)).prod hs.isCompact)
  intro a ha
  have hn : a.2 ∉ tsupport l := fun hl => ha ⟨Set.mem_univ _,hl⟩
  change prefactor P α W x t.p * (l a.2 * ξ a) = 0
  rw [image_eq_zero_of_notMem_tsupport hn,zero_mul,mul_zero]

end

/-!
## Removing the choice of the unipotent representative

Apply Fubini on each fiber and translate the last root. Apply the
same translation to the absolute integral before any cancellation.
-/

section

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

include h hw

public lemma Lifts.inner (P : Parameters) (x : Base) (p : ℤ) (u : Uppers v)
    (k : CompactFactors v) :
    (∫ a, kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a ∂localMeasures v) =
      prefactor P α W x p * orbital v χ (average (balanced v) A) x p := by
  rw [shift_integral (fun z w y d => prefactor P α W x p *
    (average (balanced v) A x w y d * oscillator v χ x p z w y d))
    (lastRoot u) (h.integrable hw _ _ _) (h.kernel_value hw P x p u k)]
  simp only [integral_const_mul,orbital]

public lemma Lifts.inner_norm (P : Parameters) (x : Base) (p : ℤ) (u : Uppers v)
    (k : CompactFactors v) :
    (∫ a, ‖kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a‖ ∂localMeasures v) =
      ‖prefactor P α W x p‖ * fiberNorm v (average (balanced v) A) x := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  rw [shift_integral (fun _ w y d => ‖prefactor P α W x p‖ * ‖average (balanced v) A x w y d‖)
    (lastRoot u) (h.integrable hw _ _ _).norm (fun a => by
      rw [h.kernel_value hw P x p u k a,oscillator,norm_mul,norm_mul,phase_norm,mul_one])]
  rw [fiberNorm,split_domain (slice_integrable x (average_supported A (balanced_support v))
    (average_smooth A (balanced_smooth v))).norm]
  simp [integral_const_mul,onChart]

end

/-!
## Finite support in the hyperspecial orbits and the total weight

The orbit exponent gives precisely the missing power of the
residue cardinal in the chart integrand.
-/

section

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

public lemma mass_prefactor (P : Parameters) (α : Satake) (W : Functions v) (x : Base) (p : ℤ) :
    (mass v x.diagonal : ℂ) * prefactor P α W x p = weight v P α W x p := by
  rw [mass,Complex.ofReal_prod,prefactor,weight,mul_left_comm,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  have he : -positiveRootOrderSum (x.diagonal i) + ((x.T i : ℤ) + p + x.κ i) =
      -3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i := by
    rw [root_order_three]
    change -(2 * ((x.b i : ℤ) - -((x.a i : ℤ) + x.b i))) + _ = _
    ring
  rw [Complex.ofReal_zpow,Complex.ofReal_natCast,radial,← he,zpow_add₀ (q_ne_zero v) (-positiveRootOrderSum _)]
  unfold q
  ac_rfl

include h in
public lemma Lifts.window (P : Parameters) (α : Satake) (W : Functions v) (t : Shell)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℂ → E) (hφ : φ 0 = 0)
    (u : Uppers v) (m : Exponents) (k : CompactFactors v)
    (hne : (∫ a, φ (kernel v χ F P α W t (matrixTuple u m k) a) ∂localMeasures v) ≠ 0) :
    ∃ l ∈ t.window, m = (t.point l).diagonal := by
  have ha : ∃ a, kernel v χ F P α W t (matrixTuple u m k) a ≠ 0 := by
    by_contra! hh
    exact hne (by simp only [hh,hφ,integral_zero])
  obtain ⟨a,ha⟩ := ha
  by_cases hm : (Base.read t.T t.κ m).diagonal = m
  swap
  · rw [h.kernel_zero P α W t u m k hm,Pi.zero_apply] at ha
    exact (ha rfl).elim
  let x := Base.read t.T t.κ m
  have hn : average (balanced v) A x a.2.1 (lastRoot (rows a.2.2.1 u)) a.2.2.2 ≠ 0 := by
    intro hz
    rw [kernel,translate_tuple,h,value,ite_eq_left hm,hz,mul_zero,zero_mul,mul_zero] at ha
    exact ha rfl
  exact ⟨(x.a,x.b),t.window_mem _ (average_supported A (balanced_support v) _ _ _ _ hn).1,hm.symm⟩

end

/-!
## Both integrals on the flag quotient

The smaller cone is only used when we later sum the norms across
shells. Every individual shell is regular without cone assumptions.
-/

section

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

namespace Lifts

variable (P : Parameters) {L : Flags v → Groups v} (hL : representatives v L) (t : Shell)

include h hw in
public lemma independent : descends v (kernel v χ F P α W) := by
  intro L L' hL hL' t b
  obtain ⟨u,m,k,he⟩ := frame_exists (L b)
  obtain ⟨u',m',k',he'⟩ := frame_exists (L' b)
  have hm := (flag_mem hL he m').mp ((flag_mem hL' he' m').mpr rfl)
  subst m'
  rw [he,he']
  by_cases hh : (Base.read t.T t.κ m).diagonal = m
  · rw [← hh]
    let x := Base.read t.T t.κ m
    exact ⟨(h.inner hw P x t.p u k).trans (h.inner hw P x t.p u' k').symm,
      (h.inner_norm hw P x t.p u k).trans (h.inner_norm hw P x t.p u' k').symm⟩
  · rw [h.kernel_zero P α W t u m k hh,h.kernel_zero P α W t u' m k' hh]
    exact ⟨rfl,rfl⟩

include h hw hL

public lemma shell :
    Integrable (fun b => ∫ a, kernel v χ F P α W t (L b) a ∂localMeasures v) (flagHaar v) ∧
    HasSum (fun l => zeta v χ (average (balanced v) A) P α W (t.point l,t.p))
      (shellIntegral v id L (kernel v χ F P α W) t) := by
  obtain ⟨hi,hs⟩ := t.integrate hL
    (fun g => ∫ a, kernel v χ F P α W t g a ∂localMeasures v)
    (fun l => prefactor P α W (t.point l) t.p * orbital v χ (average (balanced v) A) (t.point l) t.p)
    (fun l => h.inner hw P (t.point l) t.p) (h.window P α W t id rfl)
  simp only [Complex.real_smul,← mul_assoc,mass_prefactor] at hs
  exact ⟨hi,hs⟩

public lemma shell_norm :
    Integrable (fun b => ∫ a, ‖kernel v χ F P α W t (L b) a‖ ∂localMeasures v) (flagHaar v) ∧
    HasSum (fun l => ‖weight v P α W (t.point l) t.p‖ * fiberNorm v (average (balanced v) A) (t.point l))
      (shellIntegral v norm L (kernel v χ F P α W) t) := by
  obtain ⟨hi,hs⟩ := t.integrate hL
    (fun g => ∫ a, ‖kernel v χ F P α W t g a‖ ∂localMeasures v)
    (fun l => ‖prefactor P α W (t.point l) t.p‖ * fiberNorm v (average (balanced v) A) (t.point l))
    (fun l => h.inner_norm hw P (t.point l) t.p) (h.window P α W t norm (norm_zero))
  have he (x : Base) : mass v x.diagonal * ‖prefactor P α W x t.p‖ = ‖weight v P α W x t.p‖ := by
    rw [← mass_prefactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mass_nonneg v _)]
  simp only [smul_eq_mul,← mul_assoc,he] at hs
  exact ⟨hi,hs⟩

end Lifts

end

/-!
## Evaluation and absolute convergence on the full matrix quotient

Regroup the unconditionally convergent chart sums by torus shells.
-/

section

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

private def regroup : Shell × Shell.Pair ≃ Base × ℤ where
  toFun r := (r.1.point r.2,r.1.p)
  invFun t := (⟨t.1.T,t.1.κ,t.2⟩,t.1.a,t.1.b)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Lifts

include h hw

public lemma regularity (P : Parameters) : regular v (kernel v χ F P α W) :=
  ⟨h.integrable hw P,fun _ hL t => ⟨(h.shell hw P hL t).1,(h.shell_norm hw P hL t).1⟩⟩

variable {P : Parameters} (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
  {L : Flags v → Groups v} (hL : representatives v L)

include hD hL

public lemma evaluate (hc : P.cone (rootQ v)) :
    HasSum (shellIntegral v id L (kernel v χ F P α W))
      (P.euler (rootQ v) A * ∏ i, W i 1) :=
  (regroup.hasSum_iff.mpr (symmetric_sum v A hD hw hc)).prod_fiberwise fun t =>
    (h.shell hw P hL t).2

public lemma absolute_sum (hc : P.integralCone (rootQ v)) :
    Summable (shellIntegral v norm L (kernel v χ F P α W)) :=
  ((regroup.hasSum_iff.mpr (symmetric_absolute v A hD hw hc).hasSum).prod_fiberwise
    (g := shellIntegral v norm L (kernel v χ F P α W))
    (fun t => (h.shell_norm hw P hL t).2)).summable

end Lifts

end

end TruthMines.Results.TripleProductBasic

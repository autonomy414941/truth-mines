/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Dyson circular unitary ensemble law and factorial correlations

A positive probability measure on the actual circle-power torus gives
the ordered spectrum of Haar U(N) for every continuous test, averaging
uniformly over all labelings. Its k-point factorial marginal is the
projection-kernel determinant at every k ≤ N.

Forrester, *Log-Gases and Random Matrices*, §2.2.1; Forrester–Shen,
*Finite size corrections in the bulk for circular beta ensembles*,
Forum of Mathematics, Sigma (2026) 14:e105, §1.1, equations (1.1)–(1.4).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators Topology
open Matrix Finset MeasureTheory Filter
open TruthMines.Core
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open UnitaryWeylIntegration

variable {N k : ℕ}

/-- The nonnegative full torus joint eigenvalue density, normalized
with respect to the product of probability Haar measures. -/
def cueDensity (N : ℕ) (z : FullTorus N) : ℝ :=
  ‖(Matrix.vandermonde (fun i => un1Entry (z i))).det‖^2 / N.factorial

theorem cueDensity_nonneg (z : FullTorus N) : 0 ≤ cueDensity N z := by
  unfold cueDensity
  positivity

theorem cueDensity_coe (z : FullTorus N) :
    (cueDensity N z:ℂ) = (N.factorial:ℂ)⁻¹*fullWeylWeight N z := by
  unfold cueDensity fullWeylWeight
  rw [complex_star_mul_eq_norm_sq,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem continuous_cueDensity : Continuous (cueDensity N) := by
  have h : cueDensity N = fun z => (fullWeylWeight N z).re / N.factorial := by
    funext z
    unfold cueDensity fullWeylWeight
    rw [complex_star_mul_eq_norm_sq,Complex.ofReal_re]
  rw [h]
  exact (Complex.continuous_re.comp continuous_fullWeylWeight).div_const _

def cueLaw (N : ℕ) : Measure (FullTorus N) :=
  (fullHaar N).withDensity (fun z => ENNReal.ofReal (cueDensity N z))

theorem integral_cueLaw (h : FullTorus N → ℂ) :
    (∫ z, h z ∂cueLaw N) = (N.factorial:ℂ)⁻¹ * ∫ z, fullWeylWeight N z * h z ∂fullHaar N := by
  rw [cueLaw,integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [ENNReal.toReal_ofReal (cueDensity_nonneg z),Complex.real_smul,cueDensity_coe]
    ring
  · exact ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable
  · filter_upwards [] with z
    exact ENNReal.ofReal_lt_top

theorem cue_spectral_law [NeZero N] (h : C(FullTorus N,ℂ)) (hs : IsSymmetric h) :
    ∃ f : C(UN N,ℂ), CompactHarmonic.IsCentral f ∧
      (∀ p : UN N × FullTorus N, f (conjugationParam p) = h p.2) ∧
      (∫ U, f U ∂unHaar N) = ∫ z, h z ∂cueLaw N := by
  obtain ⟨f,hf,hfe⟩ := exists_spectral_test h hs
  refine ⟨f,hf,hfe,?_⟩
  rw [full_weyl_class_integration f hf,integral_cueLaw]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  have he := hfe (1,z)
  simpa [conjugationParam] using congrArg (fun w : ℂ => fullWeylWeight N z * w) he

theorem cueLaw_probability [NeZero N] : IsProbabilityMeasure (cueLaw N) := by
  have hf : CompactHarmonic.IsCentral (1 : C(UN N,ℂ)) := by
    intro v
    ext U
    rfl
  have h := full_weyl_class_integration (1 : C(UN N,ℂ)) hf
  have he := integral_cueLaw (N:=N) (fun _ => (1:ℂ))
  simp only [ContinuousMap.one_apply,mul_one,integral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul,RCLike.real_smul_eq_coe_mul] at h he
  have hreal : (cueLaw N Set.univ).toReal = 1 := by
    have he' := congrArg Complex.re (he.trans h.symm)
    simpa using he'
  refine ⟨?_⟩
  have hfin : cueLaw N Set.univ ≠ ⊤ := by intro hh; rw [hh,ENNReal.toReal_top] at hreal; norm_num at hreal
  exact (ENNReal.toReal_eq_toReal_iff' hfin (by simp)).mp (by simpa using hreal)

private theorem continuous_append_pair {m : ℕ} : Continuous
    (fun p : FullTorus m × FullTorus k => Fin.append p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    change Continuous (fun p : FullTorus m × FullTorus k => p.1 j)
    exact (continuous_apply j : Continuous (fun x : FullTorus m => x j)).comp continuous_fst
  · simp only [Fin.append_right]
    change Continuous (fun p : FullTorus m × FullTorus k => p.2 j)
    exact (continuous_apply j : Continuous (fun x : FullTorus k => x j)).comp continuous_snd

private theorem append_measurePreserving (m k : ℕ) :
    MeasurePreserving (fun p : FullTorus m × FullTorus k => Fin.append p.1 p.2)
      ((fullHaar m).prod (fullHaar k)) (fullHaar (m+k)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => UN 1)).symm
  let e' := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+k) => UN 1) finSumFinEquiv
  have he := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin k => unHaar 1)
  have he' := measurePreserving_piCongrLeft (fun _ : Fin (m+k) => unHaar 1) finSumFinEquiv
  have hh : (fun p : FullTorus m × FullTorus k => Fin.append p.1 p.2) = e' ∘ e := by
    funext p i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      change p.1 j = e' (e p) (Fin.castAdd k j)
      rw [← finSumFinEquiv_apply_left,MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · rw [Fin.append_right]
      change p.2 j = e' (e p) (Fin.natAdd m j)
      rw [← finSumFinEquiv_apply_right,MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
  rw [hh]
  exact he'.comp he

/-- Actual joint law integrates any continuous test of the last k labeled
eigenvalues with the exact determinantal marginal density. -/
theorem cue_marginal_integral (m : ℕ) (g : C(FullTorus k,ℂ)) :
    (∫ z : FullTorus (m+k), g (z ∘ Fin.natAdd m) ∂cueLaw (m+k)) =
      ((m+k).factorial:ℂ)⁻¹ * (m.factorial:ℂ) *
        ∫ z, correlationDeterminant (m+k) z * g z ∂fullHaar k := by
  let F : FullTorus (m+k) → ℂ := fun z => correlationDeterminant (m+k) z * g (z ∘ Fin.natAdd m)
  have hc : Continuous F := (continuous_correlationDeterminant (N:=m+k)).mul (g.continuous.comp (continuous_pi fun i => continuous_apply _))
  have hcp : Continuous (fun p : FullTorus m × FullTorus k => F (Fin.append p.1 p.2)) :=
    hc.comp continuous_append_pair
  rw [integral_cueLaw]
  simp_rw [← correlationDeterminant_full]
  change ((m+k).factorial:ℂ)⁻¹ * (∫ z, F z ∂fullHaar (m+k)) = _
  rw [← (append_measurePreserving m k).map_eq,
    integral_map (append_measurePreserving m k).measurable.aemeasurable hc.aestronglyMeasurable,
    integral_prod_symm _ (hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner (z : FullTorus k) :
      (∫ x : FullTorus m, F (Fin.append x z) ∂fullHaar m) =
        (m.factorial:ℂ) * (correlationDeterminant (m+k) z * g z) := by
    have he (x : FullTorus m) : F (Fin.append x z) = correlationDeterminant (m+k) (Fin.append x z) * g z := by
      unfold F
      congr 2
      funext i
      exact Fin.append_right _ _ _
    simp_rw [he]
    rw [integral_mul_const,correlationDeterminant_marginal m (le_refl (m+k)) z,
      Nat.add_sub_cancel_right,Nat.descFactorial_self,mul_assoc]
  simp_rw [hinner]
  rw [integral_const_mul,mul_assoc]

/-- Dyson factorial correlation identity with respect to normalized
one-coordinate Haar. This is valid in every rank and at every k≤N. -/
theorem cue_correlation (m : ℕ) (g : C(FullTorus k,ℂ)) :
    ((m+k).descFactorial k:ℂ) *
      (∫ z : FullTorus (m+k), g (z ∘ Fin.natAdd m) ∂cueLaw (m+k)) =
      ∫ z, correlationDeterminant (m+k) z * g z ∂fullHaar k := by
  rw [cue_marginal_integral]
  have hnat := Nat.factorial_mul_descFactorial (n:=m+k) (k:=k) (by omega : k≤m+k)
  rw [Nat.add_sub_cancel_right,mul_comm] at hnat
  have h : ((m+k).descFactorial k:ℂ) * (m.factorial:ℂ) = ((m+k).factorial:ℂ) := by exact_mod_cast hnat
  calc
    _ = (((m+k).descFactorial k:ℂ) * (m.factorial:ℂ)) * ((m+k).factorial:ℂ)⁻¹ *
          (∫ z, correlationDeterminant (m+k) z * g z ∂fullHaar k) := by ring
    _ = _ := by rw [h,mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _),one_mul]

/-- The full joint eigenvalue law is invariant under relabeling. -/
theorem cueLaw_relabel (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun z : FullTorus N => z ∘ σ) (cueLaw N) (cueLaw N) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => UN 1) σ.symm
  have he : (fun z : FullTorus N => z ∘ σ) = e := by
    funext z i
    change z (σ i) = e z i
    symm
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => UN 1) σ.symm z (σ i))
  have hp : MeasurePreserving e (fullHaar N) (fullHaar N) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => unHaar 1) σ.symm
  have hd (z : FullTorus N) : cueDensity N (e z) = cueDensity N z := by
    apply Complex.ofReal_injective
    rw [cueDensity_coe,cueDensity_coe,← correlationDeterminant_full,← correlationDeterminant_full,← he]
    rw [correlationDeterminant_reindex σ]
  rw [he]
  refine ⟨e.measurable,Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply e.measurable hs, cueLaw,withDensity_apply _ (e.measurable hs),withDensity_apply _ hs]
  have hL := hp.setLIntegral_comp_preimage hs (ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable)
  simpa only [Function.comp_apply,hd] using hL

/-- Uniformly average a labeled continuous statistic over every ordering
of the actual N eigenvalues. -/
def orderingAverage (h : C(FullTorus N,ℂ)) : C(FullTorus N,ℂ) :=
  ⟨fun z => (N.factorial:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), h (z ∘ σ), by
    apply continuous_const.mul
    apply continuous_finsetSum
    intro σ hσ
    exact h.continuous.comp (continuous_pi fun i => continuous_apply (σ i))⟩

theorem orderingAverage_symmetric (h : C(FullTorus N,ℂ)) : IsSymmetric (orderingAverage h) := by
  intro z σ
  change (N.factorial:ℂ)⁻¹ * (∑ τ : Equiv.Perm (Fin N), h ((z ∘ σ) ∘ τ)) =
    (N.factorial:ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), h (z ∘ τ)
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => h (z ∘ τ))

theorem integral_orderingAverage (h : C(FullTorus N,ℂ)) [NeZero N] :
    (∫ z, orderingAverage h z ∂cueLaw N) = ∫ z, h z ∂cueLaw N := by
  let inst := cueLaw_probability (N:=N)
  change (∫ z, (N.factorial:ℂ)⁻¹ * (∑ σ : Equiv.Perm (Fin N), h (z ∘ σ)) ∂cueLaw N) = _
  rw [integral_const_mul,integral_finsetSum]
  · have he (σ : Equiv.Perm (Fin N)) : (∫ z, h (z ∘ σ) ∂cueLaw N) = ∫ z, h z ∂cueLaw N := by
      rw [← integral_map (cueLaw_relabel σ).measurable.aemeasurable h.continuous.aestronglyMeasurable,
        (cueLaw_relabel σ).map_eq]
    simp_rw [he]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _),one_mul]
  · intro σ hσ
    exact (h.continuous.comp (continuous_pi fun i => continuous_apply (σ i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The actual Haar-unitary spectrum in uniform random order has law
cueLaw, in the full continuous-test characterization. -/
theorem cue_uniform_ordered_spectrum [NeZero N] (h : C(FullTorus N,ℂ)) :
    ∃ f : C(UN N,ℂ), CompactHarmonic.IsCentral f ∧
      (∀ p : UN N × FullTorus N, f (conjugationParam p) =
        (N.factorial:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), h (p.2 ∘ σ)) ∧
      (∫ U, f U ∂unHaar N) = ∫ z, h z ∂cueLaw N := by
  obtain ⟨f,hf,he,hi⟩ := cue_spectral_law (orderingAverage h) (orderingAverage_symmetric h)
  exact ⟨f,hf,he,hi.trans (integral_orderingAverage h)⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

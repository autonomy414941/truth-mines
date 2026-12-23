module

public import TruthMines.PlaquetteInfrared.Domination
public import TruthMines.PlaquetteInfrared.Bilinear
public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Separation

/-!
# Positivity and separation for the spatial Wilson layer
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer
open scoped Matrix

abbrev Spin := SUN 2

/-- The kinetic term for an individual temporal plaquette. -/
def k (β : ℝ) (u v : Spin) := Real.exp (-β * (1 - (u*v⁻¹).1.trace.re / 2))

theorem k_pos (β : ℝ) (u v : Spin) : 0 < k β u v := Real.exp_pos _

theorem cont_k {X : Type} [TopologicalSpace X] (β : ℝ) {f g : X → Spin}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => k β (f x) (g x) :=
  Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub ((continuous_sun_trace_re.comp
      (hf.mul hg.inv)).div_const _)))

theorem gram_k {β : ℝ} (hβ : 0 ≤ β) : Gram (k β) := by
  have h : Gram (fun x y : Spin => (x*y⁻¹).1.trace.re) := by
    simp_rw [re_trace_mul_inv_eq_sum_cPart]
    refine Gram.sum _ (fun a (x y : Spin) => ∑ b, ∑ s : Fin 2,
      cPart s (x.1 a b) * cPart s (y.1 a b)) ?_
    intro a _
    refine Gram.sum _ (fun b (x y : Spin) => ∑ s : Fin 2,
      cPart s (x.1 a b) * cPart s (y.1 a b)) ?_
    intro b _
    exact Gram.sum _ (fun s (x y : Spin) => cPart s (x.1 a b) * cPart s (y.1 a b))
      (fun s _ => Gram.rank fun x : Spin => cPart s (x.1 a b))
  refine (((h.scale (show 0 ≤ β/2 by positivity)).exp).scale
    (Real.exp_nonneg (-β))).congr ?_
  intro x y
  unfold k
  rw [← Real.exp_add]
  ring_nf

variable {I : Type} [Fintype I]

abbrev Spins (I : Type) := I → Spin

/-- Kinetic kernel on a finite set of columns in temporal gauge. -/
def kinetic (β : ℝ) (x y : Spins I) := ∏ i, k β (x i) (y i)

theorem kinetic_pos (β : ℝ) (x y : Spins I) : 0 < kinetic β x y :=
  Finset.prod_pos fun i _ => k_pos β (x i) (y i)

theorem cont_kinetic {X : Type} [TopologicalSpace X] (β : ℝ) {f g : X → Spins I}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => kinetic β (f x) (g x) :=
  continuous_finsetProd _ fun i _ => cont_k β ((continuous_apply i).comp hf)
    ((continuous_apply i).comp hg)

theorem gram_kinetic {β : ℝ} (hβ : 0 ≤ β) :
    Gram (kinetic (I := I) β) := by
  unfold kinetic
  exact Gram.prod Finset.univ (fun i (x y : Spins I) => k β (x i) (y i))
    fun i _ => (gram_k hβ).pull (fun x : Spins I => x i)

theorem kinetic_eq (β : ℝ) (x y : Spins I) :
    kinetic β x y = Real.exp (-β * wilsonKernelEnergy x y) := by
  simp only [kinetic, k, wilsonKernelEnergy, Nat.cast_ofNat, Finset.mul_sum, Real.exp_sum]

theorem kinetic_move (β : ℝ) (u v x : Spins I) :
    kinetic β (u * x⁻¹) v = kinetic β x (v⁻¹ * u) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [k, Pi.mul_apply, Pi.inv_apply, mul_inv_rev, inv_inv]
  rw [← re_trace_sun_inv (u i * (x i)⁻¹ * (v i)⁻¹), mul_inv_rev, inv_inv, mul_inv_rev, inv_inv]
  have hh (a b : Spin) : (a*b).1.trace.re = (b*a).1.trace.re := by
    change (a.1 * b.1).trace.re = (b.1 * a.1).trace.re
    rw [Matrix.trace_mul_comm]
  rw [hh (v i), mul_assoc]

abbrev spinLaw (I : Type) [Fintype I] := sunProductHaar 2 I

/-- Annihilation by every section of the Wilson kernel is impossible for a
nonzero continuous function. This is the strict Wilson transfer on Haar L². -/
theorem separates {β : ℝ} (hβ : 0 < β) (f : C(Spins I, ℝ))
    (h : ∀ x, ∫ y, kinetic β x y * f y ∂spinLaw I = 0) : f = 0 := by
  let F : C(Spins I, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let J := ContinuousMap.toLp 2 (spinLaw I) ℂ (E := ℂ)
  have hT : wilsonTransferContinuous β 1 (J F) = 0 := by
    ext x : 1
    rw [wilsonTransferContinuous_eq_integral hβ.le]
    change _ = (0 : ℂ)
    rw [← Complex.ofReal_zero, ← h x, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (spinLaw I) (𝕜 := ℂ) F] with y hy
    have e : (J F) y = F y := hy
    simp only [e, F, ContinuousMap.coe_mk, kinetic_eq, Complex.ofReal_mul,
      ContinuousMap.one_apply, star_one, one_mul]
  have hz : J F = 0 := by
    by_contra hn
    have hu := wilsonTransferL2_quadratic_pos hβ 1 (by simp) hn
    change 0 < (inner ℂ (J F) (J (wilsonTransferContinuous β 1 (J F)))).re at hu
    simp [hT] at hu
  have : Measure.IsOpenPosMeasure (spinLaw I) := by
    unfold spinLaw sunProductHaar
    infer_instance
  have he : F = 0 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (spinLaw I)
    (hz.trans (map_zero J).symm)
  ext x
  exact Complex.ofReal_injective (by simpa [F] using DFunLike.congr_fun he x)


end TruthMines.PlaquetteInfrared

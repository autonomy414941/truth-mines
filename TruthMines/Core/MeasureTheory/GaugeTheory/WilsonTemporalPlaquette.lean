module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabKernel

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

variable {S : Fin 3 → ℕ} {N : ℕ}

def sliceCoordinate (p : SliceLink S) (a b : Fin N) (s : Fin 2) : C(SliceSpace S N, ℂ) :=
  ⟨fun U => (cPart s ((U p).1 a b) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_cPart s).comp
      ((continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply p).subtype_val))))⟩

def timelikePlaquetteOnPair (p : SliceLink S) : C(SliceSpace S N × SliceSpace S N, ℂ) := by
  have hTrace : Continuous (fun a : SUN N => a.1.trace.re) := by
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)
  have hPair : Continuous (fun z : SliceSpace S N × SliceSpace S N => z.2 p * (z.1 p)⁻¹) :=
    ((continuous_apply p).comp continuous_snd).mul (((continuous_apply p).comp continuous_fst).inv)
  exact ⟨fun z => ((1 - ((z.2 p * (z.1 p)⁻¹).1.trace).re / (N : ℝ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.sub ((hTrace.comp hPair).div_const _))⟩

theorem timelikePlaquetteOnPair_apply (p : SliceLink S) (U V : SliceSpace S N) :
    timelikePlaquetteOnPair p (U, V) =
      ((1 - ((V p * (U p)⁻¹).1.trace).re / (N : ℝ) : ℝ) : ℂ) :=
  rfl

/-- The actual temporal plaquette, before Haar averaging, is a finite sum
of separated coordinate products in the consecutive spatial fields after
transporting the outgoing field by the temporal vertex links. -/
theorem timelikePlaquetteOnPair_sum (p : SliceLink S) (U V : SliceSpace S N) :
    timelikePlaquetteOnPair p (U, V) =
      1 - (∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
        sliceCoordinate p a b s U * sliceCoordinate p a b s V) / (N : ℂ) := by
  rw [timelikePlaquetteOnPair_apply, re_trace_mul_inv_eq_sum_cPart, Complex.ofReal_sub,
    Complex.ofReal_div]
  simp only [Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_mul,
    sliceCoordinate, ContinuousMap.coe_mk, mul_comm]

theorem timelikePlaquetteOnPair_separated (p : SliceLink S) :
    ∃ a b : Option (Fin N × Fin N × Fin 2) → C(SliceSpace S N, ℂ),
      ∀ U V, timelikePlaquetteOnPair p (U, V) = ∑ i, a i U * b i V := by
  let d := -(N : ℂ)⁻¹
  let a : Option (Fin N × Fin N × Fin 2) → C(SliceSpace S N, ℂ)
    | none => 1
    | some i => d • sliceCoordinate p i.1 i.2.1 i.2.2
  let b : Option (Fin N × Fin N × Fin 2) → C(SliceSpace S N, ℂ)
    | none => 1
    | some i => sliceCoordinate p i.1 i.2.1 i.2.2
  refine ⟨a, b, fun U V => ?_⟩
  rw [timelikePlaquetteOnPair_sum, Fintype.sum_option]
  simp only [a, b, ContinuousMap.one_apply, one_mul, ContinuousMap.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have hFact :
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 2,
        (d * sliceCoordinate p i j k U) * sliceCoordinate p i j k V) =
      d * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 2, sliceCoordinate p i j k U * sliceCoordinate p i j k V) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hFact]
  dsimp only [d]
  rw [div_eq_mul_inv]
  ring

/-- The actual temporal plaquette satisfies the finite-separation
hypothesis of the one-slice trace theorem. -/
theorem timelikePlaquetteOnPair_isSeparated (p : SliceLink S) :
    IsSeparatedSlabObservable (timelikePlaquetteOnPair (N := N) p) := by
  classical
  obtain ⟨f, g, hf⟩ := timelikePlaquetteOnPair_separated (N := N) p
  let I := Option (Fin N × Fin N × Fin 2)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => f (e.symm i), fun i => g (e.symm i), ?_⟩
  apply ContinuousMap.ext
  rintro ⟨U, V⟩
  rw [hf]
  simp only [ContinuousMap.sum_apply, separatedSlabObservable_apply]
  exact (e.symm.sum_comp fun i => f i U * g i V).symm

variable [∀ j, NeZero (S j)]

theorem timelikePlaquetteOnPair_gaugeBoth (p : SliceLink S) (U V : SliceSpace S N)
    (g : SliceGaugeGroup (S := S) (N := N)) :
    timelikePlaquetteOnPair p (sliceGauge g U, sliceGauge g V) =
      timelikePlaquetteOnPair p (U, V) := by
  have he : sliceGauge g V p * (sliceGauge g U p)⁻¹ =
      g p.1.1 * (V p * (U p)⁻¹) * (g p.1.1)⁻¹ := by
    simp only [sliceGauge_apply, mul_inv_rev]
    group
  have hTrace (a b : SUN N) : ((a * b * a⁻¹).1.trace).re = b.1.trace.re := by
    change ((a.1 * b.1 * (a⁻¹).1).trace).re = _
    rw [Matrix.trace_mul_cycle]
    have h : ((a⁻¹).1 * a.1) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      change (a⁻¹ * a).1 = _
      rw [inv_mul_cancel]
      rfl
    rw [h, one_mul]
  simp only [timelikePlaquetteOnPair_apply, he, hTrace]

/-- Inserting the original temporal links gives the same temporal energy
as the sum used in the existing Wilson slab, with no temporal gauge fixing. -/
theorem sum_timelikePlaquetteOnPair_slab (U V : SliceSpace S N)
    (W : SliceGaugeGroup (S := S) (N := N)) :
    (∑ p : SliceLink S, timelikePlaquetteOnPair p (U, sliceGauge W V)) =
      (temporalEnergyWithLinks U V W : ℂ) := by
  rw [temporalEnergyWithLinks, Complex.ofReal_sum]
  simp only [timelikePlaquetteOnPair_apply, sliceGauge_apply]

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

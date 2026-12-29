module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroSharp
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.TimeZeroSpecification

/-! # Arbitrary finite ordered products of fields on the true Wilson Hilbert space -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

private def pathWord : List (ℕ × TimeZero.algebra (SUN N)) → futureObservables (SUN N)
  | [] => vacuumObservable (SUN N)
  | (d,f) :: more => forwardObservable d (TimeZero.multiplyFuture f (pathWord more))

private theorem pathWord_eval (w : List (ℕ × TimeZero.algebra (SUN N))) (t : ℕ)
    (u : InfiniteGaugeConfig N) :
    (pathWord w).val (translate (t:ℤ) u) =
      productAt (fun f : TimeZero.algebra (SUN N) => f.val) (fun n => translate (n:ℤ)) t w u := by
  induction w generalizing t with
  | nil => rfl
  | cons df rest ih =>
    obtain ⟨d,f⟩ := df
    change f.val (translate (d:ℤ) (translate (t:ℤ) u)) *
      (pathWord rest).val (translate (d:ℤ) (translate (t:ℤ) u)) =
      f.val (translate ((t+d:ℕ):ℤ) u) *
        productAt (fun a : TimeZero.algebra (SUN N) => a.val) (fun n => translate (n:ℤ)) (t+d) rest u
    rw [translate_add,show (d:ℤ)+(t:ℤ) = ((t+d:ℕ):ℤ) by omega,ih]

/-- Physical and classical words use the same original measure and the same
dense observable vectors; only the latter evaluates by multiplying functions. -/
private theorem operatorWord_test (hμ : IsEvenTimePeriodicLimit N β μ)
    (π : TimeZero.algebra (SUN N) →⋆ₐ[ℂ] ((measureData hμ).space.PhysicalHilbert →L[ℂ]
      (measureData hμ).space.PhysicalHilbert))
    (hπ : ∀ (f : TimeZero.algebra (SUN N)) (v : futureObservables (SUN N)),
      π f (localQ hμ v) = localQ hμ (TimeZero.multiplyFuture f v))
    (w : List (ℕ × TimeZero.algebra (SUN N))) :
    operatorWord (fun f => π f) (measureStep hμ).forward.transfer
      (localQ hμ (vacuumObservable (SUN N))) w = localQ hμ (pathWord w) := by
  induction w with
  | nil => rfl
  | cons df rest ih =>
    obtain ⟨d,f⟩ := df
    change ((measureStep hμ).forward.transfer^d) (π f (operatorWord (fun a => π a)
      (measureStep hμ).forward.transfer (localQ hμ (vacuumObservable (SUN N))) rest)) =
      localQ hμ (forwardObservable d (TimeZero.multiplyFuture f (pathWord rest)))
    let T := (measureStep hμ).forward.transfer
    let v := pathWord rest
    exact (congrArg (fun z : (measureData hμ).space.PhysicalHilbert => (T^d) (π f z)) ih).trans
      ((congrArg (fun z : (measureData hμ).space.PhysicalHilbert => (T^d) z)
        (hπ f v)).trans (transfer_pow_localQ hμ d (TimeZero.multiplyFuture f v)))

/-- Boundary fields act on the existing completed Wilson physical space. -/
private abbrev sliceRep (hμ : IsEvenTimePeriodicLimit N β μ) :=
  (wilson_slice_datum hμ).representation

private theorem sliceRep_test (hμ : IsEvenTimePeriodicLimit N β μ)
    (f : TimeZero.algebra (SUN N)) (v : futureObservables (SUN N)) :
    sliceRep hμ f (localQ hμ v) = localQ hμ (TimeZero.multiplyFuture f v) :=
  (wilson_slice_datum hμ).operator_q f v

private theorem sliceRep_vacuum (hμ : IsEvenTimePeriodicLimit N β μ)
    (f : TimeZero.algebra (SUN N)) :
    sliceRep hμ f (localQ hμ (vacuumObservable (SUN N))) = localQ hμ (TimeZero.toFuture f) :=
  (sliceRep_test hμ f (vacuumObservable (SUN N))).trans
    (congrArg (localQ hμ) (Subtype.ext (mul_one f.val)))

private theorem sliceRep_norm (hμ : IsEvenTimePeriodicLimit N β μ)
    (f : TimeZero.algebra (SUN N)) (C : ℝ) (hC : 0 ≤ C) :
    ‖sliceRep hμ f‖ ≤ C ↔ ∀ᵐ x ∂(μ : Measure _), ‖f.val x‖ ≤ C :=
  ⟨(wilson_slice_datum hμ).ae_norm_le_of_operator f C hC,
   (wilson_slice_datum hμ).operator_norm_le f C hC⟩

private theorem sliceRep_word (hμ : IsEvenTimePeriodicLimit N β μ)
    (w : List (ℕ × TimeZero.algebra (SUN N))) :
    let Ω := localQ hμ (vacuumObservable (SUN N))
    inner ℂ Ω (operatorWord (fun f => sliceRep hμ f) (measureStep hμ).forward.transfer Ω w) =
      ∫ u, productAt (fun f : TimeZero.algebra (SUN N) => f.val)
        (fun n => translate (n:ℤ)) 0 w u ∂(μ : Measure _) := by
  let Ω := localQ hμ (vacuumObservable (SUN N))
  calc
    _ = inner ℂ Ω (localQ hμ (pathWord w)) :=
      congrArg (fun z : (measureData hμ).space.PhysicalHilbert => inner ℂ Ω z)
        (operatorWord_test hμ (sliceRep hμ) (sliceRep_test hμ) w)
    _ = _ := (localQ_inner hμ (vacuumObservable (SUN N)) (pathWord w)).trans (by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      change star (1:ℂ) * (pathWord w).val u = _
      simpa using pathWord_eval w 0 u)

private theorem sliceRep_unique (hμ : IsEvenTimePeriodicLimit N β μ)
    (Ψ : TimeZero.algebra (SUN N) →⋆ₐ[ℂ] ((measureData hμ).space.PhysicalHilbert →L[ℂ]
      (measureData hμ).space.PhysicalHilbert))
    (hΨ : ∀ (f : TimeZero.algebra (SUN N)) (v : futureObservables (SUN N)),
      Ψ f (localQ hμ v) = localQ hμ (TimeZero.multiplyFuture f v)) :
    Ψ = sliceRep hμ := by
  apply DFunLike.ext Ψ (sliceRep hμ)
  intro f
  exact (wilson_slice_datum hμ).ext_on_tests
    (fun v => (hΨ f v).trans (sliceRep_test hμ f v).symm)

/-- Continuous time-zero reconstruction and ordered arbitrary-degree vacuum
expectations for every genuine infinite-volume Wilson law. It needs neither the
Markov property nor an injective transfer, even for equal-time insertions. -/
theorem wilson_time_zero_npoint_reconstruction : WilsonTimeZeroNPointReconstruction :=
  fun _ _ _ hμ => ⟨sliceRep hμ,
    ⟨sliceRep_test hμ, sliceRep_vacuum hμ, sliceRep_norm hμ, sliceRep_word hμ⟩,
    fun Ψ hΨ => sliceRep_unique hμ Ψ hΨ.1⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

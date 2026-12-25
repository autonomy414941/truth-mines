/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Polynomial exceptional loci for local Haar integration

A nonzero polynomial over a field extension vanishes on a product-null set
of vectors in the smaller field, whenever the one-dimensional measure
has no atoms. In the twisted Weyl formula the norm characteristic
polynomial is polynomial in coordinates over the base field, not over
the extension field.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  [TopologicalSpace F] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [T2Space E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private theorem continuous_eval_base {n : ℕ} (p : MvPolynomial (Fin n) E)
    (hcont : Continuous (algebraMap F E)) :
    Continuous (fun x : Fin n → F => MvPolynomial.eval (fun i => algebraMap F E (x i)) p) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i => hcont.comp (continuous_apply i))

/-- A nonzero multivariate polynomial with extension-field coefficients
has product-measure-zero vanishing locus on the base-field coordinates.
The statement applies to the actual additive Haar measures in local
coordinates. -/
theorem measure_zero_mvPolynomial_base (μ : Measure F) [SigmaFinite μ] [NullSingletonClass μ]
    (hcont : Continuous (algebraMap F E)) :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) E), p≠0 →
      (Measure.pi (fun _ : Fin n => μ))
        {x | MvPolynomial.eval (fun i => algebraMap F E (x i)) p = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    let e := MvPolynomial.isEmptyAlgEquiv E (Fin 0)
    have he : e p ≠ 0 := fun h => hp (e.injective (by simpa using h))
    have hC : p = MvPolynomial.C (e p) := by
      rw [← MvPolynomial.isEmptyAlgEquiv_symm_apply]
      exact (e.symm_apply_apply p).symm
    have hempty : {x : Fin 0 → F | MvPolynomial.eval (fun i => algebraMap F E (x i)) p = 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      change _ = 0 at hx
      nth_rw 1 [hC] at hx
      rw [MvPolynomial.eval_C] at hx
      exact he hx
    rw [hempty,measure_empty]
  | succ n ih =>
    intro p hp
    let q := MvPolynomial.finSuccEquiv E n p
    have hq : q≠0 := by
      intro h
      apply hp
      apply (MvPolynomial.finSuccEquiv E n).injective
      change q = _
      simpa only [map_zero] using h
    let a := q.leadingCoeff
    have ha : a≠0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    let ν := Measure.pi (fun _ : Fin n => μ)
    have hae : ∀ᵐ x : Fin n → F ∂ν, MvPolynomial.eval (fun i => algebraMap F E (x i)) a ≠ 0 := by
      rw [ae_iff]
      simpa [ν] using ih a ha
    let Z : Set ((Fin n → F) × F) :=
      {z | MvPolynomial.eval (fun i => algebraMap F E ((@Fin.cons n (fun _ => F) z.2 z.1) i)) p = 0}
    have hcons : Continuous (fun z : (Fin n → F) × F => @Fin.cons n (fun _ => F) z.2 z.1) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_snd
      · simp only [Fin.cons_succ]
        change Continuous ((fun x : Fin n → F => x j) ∘
          (Prod.fst : (Fin n → F) × F → Fin n → F))
        exact (continuous_apply j).comp continuous_fst
    have hZ : MeasurableSet Z := (isClosed_singleton.preimage
      ((continuous_eval_base p hcont).comp hcons)).measurableSet
    have hnull : (ν.prod μ) Z = 0 := by
      apply Measure.measure_prod_null_of_ae_null hZ
      filter_upwards [hae] with x hx
      let ev := MvPolynomial.eval (fun i => algebraMap F E (x i))
      let Q := q.map ev
      have hQ : Q≠0 := by
        intro hz
        have hz' := congrArg (fun b : Polynomial E => b.coeff q.natDegree) hz
        apply hx
        change ev (q.coeff q.natDegree) = 0
        simpa only [Q,Polynomial.coeff_map,Polynomial.coeff_zero] using hz'
      have hev (t : F) :
          MvPolynomial.eval (fun i => algebraMap F E ((@Fin.cons n (fun _ => F) t x) i)) p =
            Q.eval (algebraMap F E t) := by
        have he : (fun i => algebraMap F E ((@Fin.cons n (fun _ => F) t x) i)) =
            Fin.cons (algebraMap F E t) (fun i => algebraMap F E (x i)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rw [he,MvPolynomial.eval_eq_eval_mv_eval']
      have heq : Prod.mk x ⁻¹' Z = (algebraMap F E) ⁻¹' {t : E | Q.IsRoot t} := by
        ext t
        change (MvPolynomial.eval (fun i => algebraMap F E ((@Fin.cons n (fun _ => F) t x) i)) p = 0) ↔ Q.eval (algebraMap F E t) = 0
        rw [hev]
      rw [heq]
      exact ((Polynomial.finite_setOfPred_isRoot hQ).preimage (algebraMap F E).injective.injOn).measure_zero μ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => F) 0
    let b := e.trans ((MeasurableEquiv.prodComm : F × (Fin n → F) ≃ᵐ (Fin n → F) × F))
    have hb : MeasurePreserving b (Measure.pi (fun _ : Fin (n+1) => μ)) (ν.prod μ) :=
      (Measure.measurePreserving_swap).comp (measurePreserving_piFinSuccAbove (fun _ => μ) 0)
    have hpre : b ⁻¹' Z =
        {x : Fin (n+1) → F | MvPolynomial.eval (fun i => algebraMap F E (x i)) p=0} := by
      ext x
      change (MvPolynomial.eval (fun i => algebraMap F E ((@Fin.cons n (fun _ => F) ((b x).2) ((b x).1)) i)) p=0) ↔ _
      have hvec : Fin.cons ((b x).2) ((b x).1) = x := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp [b,e,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm,Fin.tail]
      rw [hvec]
      rfl
    rw [← hpre,hb.measure_preimage hZ.nullMeasurableSet,hnull]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

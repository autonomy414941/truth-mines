module

public import TruthMines.ThermalPressure.Variance
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Trace

/-!
# Inserting a real plaquette at two distinct times
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {L p : ℕ} [NeZero L] [NeZero p]

private theorem time_index (t : ZMod p) {n : ℕ} (hn : n < p) :
    ((ZMod.finEquiv p).symm t).val = n ↔ t = ↑n := by
  have he : ((ZMod.finEquiv p).symm (n : ZMod p)).val = n := by
    cases p with
    | zero => omega
    | succ m => exact ZMod.val_natCast_of_lt hn
  constructor
  · intro h
    exact (ZMod.finEquiv p).symm.injective (Fin.ext (h.trans he.symm))
  exact fun h => h.symm ▸ he

private theorem two_times {A : Type*} [One A] (x : A) (n i k : ℕ) :
    (((x :: List.replicate n 1) ++ x :: List.replicate k 1)[i]?).getD 1 =
      if i = 0 then x else if i = n+1 then x else 1 := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.cons_append, List.getElem?_cons_succ, Nat.succ_ne_zero, ↓reduceIte,
      Nat.succ_inj]
    rcases lt_trichotomy i n with h|h|h
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate,
        ite_eq_left h, ite_eq_right h.ne]
      rfl
    · subst i
      simp
    rw [List.getElem?_append_right (by simpa using h.le), List.length_replicate,
      ite_eq_right h.ne']
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i-n ≠ 0 by omega)
    rw [hj, List.getElem?_cons_succ, List.getElem?_replicate]
    split <;> rfl

omit [NeZero p] in
private def pairWord (f : Face L) (n : ℕ) : Word (cube L) 2 :=
  ⟨(loop f) :: List.replicate n 1, loop f⟩

omit [NeZero p] in
private theorem pairWidth (f : Face L) (n : ℕ) : (pairWord f n).width = n+1 := by
  simp [pairWord,Word.width]

private theorem pair_times (f : Face L) {n : ℕ} (hn : n+1 < p) (t : ZMod p)
    (U : Slice L) :
    ((pairWord f n).slice p t).1 U =
      (if t = 0 then (loop f).1 U else 1) *
        (if t = ↑(n+1 : ℕ) then (loop f).1 U else 1) := by
  have hz : ((ZMod.finEquiv p).symm t).val = 0 ↔ t = 0 := by
    simpa only [Nat.cast_zero] using time_index t (NeZero.pos p)
  unfold Word.slice Word.pad pairWord
  dsimp only
  rw [two_times]
  simp only [hz, time_index t hn]
  by_cases h : t = 0
  · have he : t ≠ ↑(n+1 : ℕ) := fun ht => by
      have h0 := hz.mpr h
      have h1 := (time_index t hn).mpr ht
      omega
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right he, mul_one]
  rw [ite_eq_right h, ite_eq_right h, one_mul]
  split <;> rfl

abbrev slabShape (p L : ℕ) : Fin 4 → ℕ := Fin.cons p (cube L)

private theorem pair_expectation (β : ℝ) (f : Face L) {n : ℕ} (hn : n+1 < p) :
    ((pairWord f n).expectation β p).re =
      wilsonExpectation 2 (slabShape p L) β (fun U => magnetic f (spatialSliceAt U 0) *
        magnetic f (spatialSliceAt U (↑(n+1:ℕ)))) := by
  have he : spatialWilsonPeriodicObservable (L := slabShape p L) (N := 2)
      (fun t => ((pairWord f n).slice p t).1) =
      fun U => (↑(magnetic f (spatialSliceAt U 0) *
        magnetic f (spatialSliceAt U (↑(n+1:ℕ)))) : ℂ) := by
    funext U
    have hs (V : ZMod p → Slice L) :
        (∏ t : ZMod p, ((pairWord f n).slice p t).1 (V t)) =
          ((magnetic f (V 0) * magnetic f (V ↑(n+1 : ℕ)) : ℝ) : ℂ) := by
      simp only [pair_times f hn, Finset.prod_mul_distrib, Fintype.prod_ite_eq', Complex.ofReal_mul]
      rfl
    exact hs (spatialSliceAt U)
  have h := congrArg (wilsonExpectationC 2 (slabShape p L) β) he
  have hh (F : GaugeConfig 2 (slabShape p L) → ℝ) :
      (wilsonExpectationC 2 (slabShape p L) β (fun U => ↑(F U))).re =
        wilsonExpectation 2 (slabShape p L) β F := by
    rw [← integral_wilsonMeasure_complex, integral_complex_ofReal,
      integral_wilsonMeasure, Complex.ofReal_re]
  exact (congrArg Complex.re h).trans (hh _)

/-- Identify the operator pair with the original uncentered Wilson
average, before taking either of the two large-size limits. -/
theorem pair_magnetic {β : ℝ} (hβ : 0 ≤ β) (f : Face L) {n : ℕ}
    (hn : n+1 < p) :
    ((transfer 2 (cube L) hβ).pair p 0 (n+1) (loop f).M).re =
      wilsonExpectation 2 (slabShape p L) β (fun U => magnetic f (spatialSliceAt U 0) *
        magnetic f (spatialSliceAt U (↑(n+1:ℕ)))) := by
  have h := Word.mean_eq hβ (pairWord f n) (p := p) (by rwa [pairWidth])
  rw [pairWidth, ThermalTransfer.mean] at h
  have hm : (pairWord f n).op β =
      star (loop f).M * (transfer 2 (cube L) hβ).op^(n+1) * (loop f).M := by
    simp only [pairWord, Word.op, SliceObs.steps_cons, SliceObs.steps_free, op_eq, loop_star,
      pow_succ', mul_assoc]
  rw [hm] at h
  rw [← pair_expectation β f hn]
  simp only [ThermalTransfer.pair, mul_zero, zero_add]
  exact congrArg Complex.re h

end TruthMines.ThermalPressure

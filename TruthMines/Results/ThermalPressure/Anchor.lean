module

public import TruthMines.Results.ThermalPressure.BandFloor
public import TruthMines.Results.ThermalPressure.Statement
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Trace
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit

/-!
# From physical transfer pairs to the elementary lattice correlator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## Inserting a real plaquette at two distinct times
-/

section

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

end

/-!
## Transport of elementary plaquette pairs to any spatial anchor
-/

section

open TruthMines.YangMills4DPlaquetteCorrelationLength

variable {L p : ℕ}

def face12 (x : Site L) : Face L :=
  ⟨⟨(siteEquiv L x, 1, 2), show (1 : Fin 4) < 2 by decide⟩, show (1 : Fin 4) ≠ 0 by decide⟩

theorem face12_injective (L : ℕ) : Function.Injective (face12 (L := L)) := by
  intro x y h
  exact (siteEquiv L).injective (congrArg (fun f : Face L => f.1.1.1) h)

/-- Restore a time coordinate to a site of a single spatial slice. -/
private def placed (t : ZMod p) (z : Point L) : Site4D (slabShape p L) :=
  Fin.cons (α := fun j => ZMod (slabShape p L j)) t (fun j => z j.succ)

private theorem placed_shift (t : ZMod p) (z : Point L) (i : Fin 4) (hi : i ≠ 0) :
    placed t (shiftSite z i) = shiftSite (placed t z) i := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · conv_rhs => rw [shiftSite, Function.update_of_ne hi.symm]
    rfl
  by_cases h : k.succ = i
  · subst i
    change shiftSite z k.succ k.succ = shiftSite (placed t z) k.succ k.succ
    simp only [shiftSite, Function.update_self]
    rfl
  change shiftSite z i k.succ = shiftSite (placed t z) i k.succ
  simp only [shiftSite, Function.update_of_ne h]
  rfl

private theorem placed_add (t : ZMod p) (z : Point L) :
    timeShiftSite t (0 : Site4D (slabShape p L)) + placed 0 z = placed t z := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Pi.add_apply, timeShiftSite, Function.update_self, Pi.zero_apply]
    change (0 : ZMod p) + t + 0 = t
    simp
  simp only [Pi.add_apply, timeShiftSite, Function.update_of_ne (Fin.succ_ne_zero k), Pi.zero_apply,
    zero_add]
  rfl

private def plane (z : Site4D (slabShape p L)) : Plaquette4D (slabShape p L) :=
  ⟨(z, 1, 2), show (1 : Fin 4) < 2 by decide⟩

private theorem lift12 (t : ZMod p) (x : Site L) (U : GaugeConfig 2 (slabShape p L)) :
    plaquetteHolonomy (sliceLift (spatialSliceAt U t)) (face12 x).1 =
      plaquetteHolonomy U (plane (placed t (siteEquiv L x))) := by
  refine (face_formula (spatialSliceAt U t) (face12 x)).trans ?_
  let z := siteEquiv L x
  change U (placed t z,1) * U (placed t (shiftSite z 1),2) *
      (U (placed t (shiftSite z 2),1))⁻¹ * (U (placed t z,2))⁻¹ = _
  rw [placed_shift _ _ 1 (by decide), placed_shift _ _ 2 (by decide)]
  rfl

private theorem magnetic_translate (x : Site L) (t : ZMod p) (U : GaugeConfig 2 (slabShape p L)) :
    magnetic (face12 x) (spatialSliceAt U t) =
      zeroSliceSpatialPlaquette 0 (timeShiftConfig t
        (translateConfig (placed (0 : ZMod p) (siteEquiv L x)) U)) := by
  let a := placed (0 : ZMod p) (siteEquiv L x)
  have ht : plaquetteHolonomy (timeShiftConfig t (translateConfig a U)) (zeroSlicePlaquette12 0) =
      plaquetteHolonomy (translateConfig a U) (plane (timeShiftSite t 0)) := by
    have he : Function.update (0 : Site4D (slabShape p L)) 0 0 = 0 := by
      funext i
      by_cases h : i = 0
      · subst i; simp
      simp [h]
    simp only [zeroSlicePlaquette12, he, plane, plaquetteHolonomy,
      timeShiftConfig_apply t (translateConfig a U), timeShiftSite_shiftSite (L := slabShape p L) t]
  rw [plaquetteHolonomy_translateConfig] at ht
  have ha : translatePlaquetteEquiv a (plane (timeShiftSite t 0)) =
      plane (placed t (siteEquiv L x)) := congrArg plane (placed_add t (siteEquiv L x))
  rw [ha] at ht
  refine (congrArg halfTrace ((lift12 t x U).trans ht.symm)).trans ?_
  rw [zeroSliceSpatialPlaquette, halfTrace, Nat.cast_ofNat]

variable [NeZero L] [NeZero p]

/-- Any spatial anchor of a 12 plaquette gives the canonical axial
correlation, with the same disconnected term for all delays. -/
theorem canonical_pair {β : ℝ} (hβ : 0 ≤ β) (x : Site L) {n : ℕ} (hn : n+1 < p) :
    plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure 2 (slabShape p L) β) (n+1) =
      β^2 * (((transfer 2 (cube L) hβ).pair p 0 (n+1) (loop (face12 x)).M).re -
        wilsonExpectation 2 (slabShape p L) β (zeroSliceSpatialPlaquette 0)^2) := by
  have hc := continuous_zeroSliceSpatialPlaquette (N := 2) (0 : Site4D (slabShape p L))
  rw [plaquetteAxialCorrelator_wilsonPeriodicProbMeasure, sliceConnectedCorrelator_eq_sub_sq β hc,
    pair_magnetic hβ _ hn]
  have hh := wilsonExpectation_translateConfig β (placed (0 : ZMod p) (siteEquiv L x))
    (hc.mul (hc.comp (continuous_timeShiftConfig (↑(n+1 : ℕ) : ZMod p))))
  simp only [Pi.mul_apply, Function.comp_apply] at hh
  apply congrArg (β^2 * ·)
  apply congrArg (· - wilsonExpectation 2 (slabShape p L) β (zeroSliceSpatialPlaquette 0)^2)
  symm
  refine Eq.trans ?_ hh
  congr 1
  funext U
  have hz := magnetic_translate x (0 : ZMod p) U
  refine congrArg₂ (· * ·) (hz.trans ?_) (magnetic_translate x (↑(n+1:ℕ) : ZMod p) U)
  exact congrArg (zeroSliceSpatialPlaquette 0)
    (timeShiftConfig_zero (translateConfig (placed (0 : ZMod p) (siteEquiv L x)) U))

end

end TruthMines.ThermalPressure

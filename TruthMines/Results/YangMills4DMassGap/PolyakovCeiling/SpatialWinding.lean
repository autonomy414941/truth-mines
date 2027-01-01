module

public import TruthMines.Results.YangMills4DMassGap.PolyakovCeiling.SpinOnePositivity
public import TruthMines.Results.YangMills4DMassGap.PolyakovCeiling.CenterOdd
public import TruthMines.Results.YangMills4DMassGap.PolyakovCeiling.CylinderEnergy
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.FixedBox

/-!
# Actual spatial Polyakov insertions in the Wilson transfer

The observable is the original winding holonomy in the embedded one-time
slice. Gauge invariance follows from closed-loop covariance. The finite
periodic Wilson expectations of the width-zero and width-one words are
identified with the same winding observables on the original torus.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

open _root_.MeasureTheory Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
open scoped BigOperators Topology InnerProductSpace Matrix

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]

/-- A genuine gauge-invariant spatial slice observable, not a new loop model. -/
def spatialWinding (d : Fin 3) : SliceObs S 2 where
  val := ⟨fun V => (windingTrace d.succ 0 (sliceLift V):ℂ),
    Complex.continuous_ofReal.comp ((continuous_windingTrace _ _).comp continuous_sliceLift)⟩
  property g V := by
    apply congrArg Complex.ofReal
    have hd : d.succ ≠ 0 := Fin.succ_ne_zero _
    have he : straightHolonomy (sliceLift (sliceGauge g V)) d.succ (S d) 0 =
        straightHolonomy (gaugeTransform g (sliceLift V)) d.succ (S d) 0 := by
      apply straightHolonomy_congr_slots
      intro j _
      simp only [sliceLift, dite_eq_left hd]
      rfl
    unfold windingTrace
    change halfTrace (straightHolonomy (sliceLift (sliceGauge g V)) d.succ (S d) 0) = _
    rw [he, straightHolonomy_gaugeTransform]
    have hw : shiftSiteN (0 : Site4D (sliceLengths S)) d.succ (S d) = 0 := by
      funext i
      by_cases hi : i = d.succ
      · subst i; simp [shiftSiteN_coord, sliceLengths]; exact ZMod.natCast_self (S d)
      · simp [shiftSiteN_coord, hi]
    rw [hw]
    unfold halfTrace
    change ((g 0).1 * _ * ((g 0)⁻¹).1).trace.re / 2 = _
    rw [Matrix.trace_mul_comm, ← mul_assoc]
    change (((g 0)⁻¹ * g 0).1 * _).trace.re / 2 = _
    simp

@[simp] theorem spatialWinding_real (d : Fin 3) (V : SliceSpace S 2) :
    (spatialWinding (S := S) d).1 V = (windingTrace d.succ 0 (sliceLift V):ℂ) := rfl

theorem spatialWinding_star (d : Fin 3) :
    star (spatialWinding (S := S) d) = spatialWinding d := by
  apply Subtype.ext
  ext V
  change (star (spatialWinding (S := S) d).1) V = (spatialWinding d).1 V
  simp [ContinuousMap.star_apply, spatialWinding_real]

def insertTime {n : ℕ} (t : ZMod n) (x : Site4D (sliceLengths S)) :
    Site4D (Fin.cons n S) := Fin.cons t (fun j => x j.succ)

omit [∀ j, NeZero (S j)] in
private theorem insertTime_shift {n : ℕ} (t : ZMod n) (x : Site4D (sliceLengths S))
    (d : Fin 3) : insertTime t (shiftSite x d.succ) =
      shiftSite (insertTime t x) d.succ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change t = Function.update (insertTime t x) d.succ ((insertTime t x) d.succ+1) 0
    rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero d))]
    rfl
  · change Function.update x d.succ (x d.succ+1) j.succ =
      Function.update (insertTime t x) d.succ ((insertTime t x) d.succ+1) j.succ
    by_cases h : j=d
    · subst j; simp only [Function.update_self]; rfl
    · have hh : j.succ ≠ d.succ := fun he => h (Fin.succ_inj.mp he)
      rw [Function.update_of_ne hh, Function.update_of_ne hh]
      rfl

private theorem sliceHolonomy_eq {n : ℕ} (U : GaugeConfig 2 (Fin.cons n S))
    (t : ZMod n) (d : Fin 3) (k : ℕ) (x : Site4D (sliceLengths S)) :
    straightHolonomy (sliceLift (spatialSliceAt U t)) d.succ k x =
      straightHolonomy U d.succ k (insertTime t x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      change (sliceLift (spatialSliceAt U t)) (x,d.succ) *
        straightHolonomy (sliceLift (spatialSliceAt U t)) d.succ k (shiftSite x d.succ) =
        U (insertTime t x,d.succ) * straightHolonomy U d.succ k (shiftSite (insertTime t x) d.succ)
      calc
        _ = (sliceLift (spatialSliceAt U t)) (x,d.succ) *
            straightHolonomy U d.succ k (insertTime t (shiftSite x d.succ)) :=
          congrArg (fun a => (sliceLift (spatialSliceAt U t)) (x,d.succ)*a) (ih _)
        _ = _ := by
          rw [insertTime_shift]
          congr 1
          simp only [sliceLift, dite_eq_left (Fin.succ_ne_zero d), spatialSliceAt, insertTime]

theorem spatialWinding_at_time {n : ℕ} (U : GaugeConfig 2 (Fin.cons n S))
    (t : ZMod n) (d : Fin 3) :
    (spatialWinding (S := S) d).1 (spatialSliceAt U t) =
      (windingTrace d.succ (insertTime t 0) U : ℂ) := by
  change (windingTrace d.succ 0 (sliceLift (spatialSliceAt U t)):ℂ) = _
  unfold windingTrace
  congr 2
  exact sliceHolonomy_eq U t d (S d) 0

omit [∀ j, NeZero (S j)] in
theorem insertTime_zero {n : ℕ} : insertTime (0 : ZMod n) (0 : Site4D (sliceLengths S)) = 0 := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

omit [∀ j, NeZero (S j)] in
theorem insertTime_one {n : ℕ} : insertTime (1 : ZMod n) (0 : Site4D (sliceLengths S)) =
    shiftSite 0 0 := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [insertTime, shiftSite, Fin.succ_ne_zero] <;> rfl

/-- Words with one marked initial slice and with two adjacent slices. -/
def initialWord (F : SliceObs S 2) : Word S 2 := ⟨[], F⟩
def adjacentWord (F G : SliceObs S 2) : Word S 2 := ⟨[F], G⟩

private theorem initialWord_slice {n : ℕ} [NeZero n] (F : SliceObs S 2) (t : ZMod n) :
    (initialWord F).slice n t = if t=0 then F else 1 := by
  classical
  have hv : ((ZMod.finEquiv n).symm t).val = t.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [Word.slice, hv]
  by_cases ht : t=0
  · simp [ht, initialWord, Word.pad, Word.width]
  · have hval : t.val ≠ 0 := fun h => ht (by
      rw [← ZMod.natCast_zmod_val t, h, Nat.cast_zero])
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hval
    simp [ht, initialWord, Word.pad, Word.width,hk]

private theorem adjacentWord_slice {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (F G : SliceObs S 2) (t : ZMod n) :
    (adjacentWord F G).slice n t = if t=0 then F else if t=1 then G else 1 := by
  classical
  have hv : ((ZMod.finEquiv n).symm t).val = t.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [Word.slice, hv]
  by_cases ht : t=0
  · simp [ht, adjacentWord, Word.pad, Word.width]
  · by_cases h1 : t=1
    · subst t
      rw [ZMod.val_one'' (by omega : n ≠ 1), ite_eq_right ht, ite_eq_left rfl]
      rfl
    · have hval0 : t.val ≠ 0 := fun h => ht (by
        rw [← ZMod.natCast_zmod_val t, h, Nat.cast_zero])
      have hval1 : t.val ≠ 1 := fun h => h1 (by
        rw [← ZMod.natCast_zmod_val t, h, Nat.cast_one])
      obtain ⟨k,hk⟩ : ∃ k, t.val=k+2 := ⟨t.val-2, by omega⟩
      rw [ite_eq_right ht, ite_eq_right h1, hk]
      change (List.replicate (n-2) (1:SliceObs S 2))[k]?.getD 1 = 1
      simp

theorem initialWord_expectation {n : ℕ} [NeZero n] (β : ℝ) (F : SliceObs S 2) :
    (initialWord F).expectation β n = wilsonExpectationC 2 (Fin.cons n S) β
      (fun U => F.1 (spatialSliceAt U 0)) := by
  classical
  unfold Word.expectation spatialWilsonPeriodicObservable
  congr 1
  funext U
  change (∏ t : ZMod n, ((initialWord F).slice n t).1 (spatialSliceAt U t)) =
    F.1 (spatialSliceAt U 0)
  simp_rw [initialWord_slice F]
  calc
    _ = (if (0:ZMod n)=0 then F else 1).1 (spatialSliceAt U 0) := by
      apply Finset.prod_eq_single (0 : ZMod n)
      · intro b _ hb; rw [ite_eq_right hb]; rfl
      · simp
    _ = _ := by simp

theorem adjacentWord_expectation {n : ℕ} [NeZero n] (hn : 2 ≤ n) (β : ℝ)
    (F G : SliceObs S 2) :
    (adjacentWord F G).expectation β n = wilsonExpectationC 2 (Fin.cons n S) β
      (fun U => F.1 (spatialSliceAt U 0)*G.1 (spatialSliceAt U 1)) := by
  classical
  unfold Word.expectation spatialWilsonPeriodicObservable
  congr 1
  funext U
  have h01 : (0 : ZMod n) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : n ≠ 1)] at hv
    omega
  change (∏ t : ZMod n, ((adjacentWord F G).slice n t).1 (spatialSliceAt U t)) =
    F.1 (spatialSliceAt U 0)*G.1 (spatialSliceAt U 1)
  simp_rw [adjacentWord_slice hn F G]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : ZMod n => t=0 ∨ t=1)
    (fun t => (if t=0 then F else if t=1 then G else 1).1 (spatialSliceAt U t))]
  have he : Finset.univ.filter (fun t : ZMod n => t=0 ∨ t=1) = {0,1} := by
    ext t; simp
  rw [he, Finset.prod_insert (by simpa using h01)]
  simp only [Finset.prod_singleton, ite_eq_right (Ne.symm h01)]
  have hh : (∏ t ∈ Finset.univ.filter (fun t : ZMod n => ¬(t=0 ∨ t=1)),
      (if t=0 then F else if t=1 then G else 1).1 (spatialSliceAt U t))=1 := by
    apply Finset.prod_eq_one
    intro t ht
    have h := (Finset.mem_filter.mp ht).2
    simp only [not_or] at h
    rw [ite_eq_right h.1, ite_eq_right h.2]; rfl
  rw [hh,mul_one]
  simp only [ite_true]

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

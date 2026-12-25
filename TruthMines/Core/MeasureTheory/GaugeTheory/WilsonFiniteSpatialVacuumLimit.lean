module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFiniteSpatialVacuum
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Connected
import Mathlib.Data.List.OfFn

/-!
# Fixed-spatial-volume zero-temperature Wilson correlations

Keep the spatial torus and coupling fixed and lengthen only the periodic
time direction. The original Wilson correlations of a fixed finite list
of slab insertions converge to matrix coefficients in the true vacuum.
This is the transfer-matrix zero-temperature limit in Lüscher, p. 461, not
an infinite-spatial-volume or continuum statement.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory
open scoped Topology BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

noncomputable section
variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

local notation "Cfg" => SliceSpace S N
local notation "Gg" => SliceGaugeGroup (S := S) (N := N)
local notation "Obs" => C(Cfg × Cfg, ℂ)
local notation "H" => (gaugeFixed (S := S) (N := N))
local notation "EndH" => (H →L[ℂ] H)
local notation "A" => spatialPhysicalWilsonTransfer (S := S) (N := N)

private instance tailPeriodNeZero (k n : ℕ) : NeZero (k + (n + 1)) := ⟨by omega⟩

instance tailLengthsNeZero (k n : ℕ) (i : Fin 4) :
    NeZero ((Fin.cons (k + (n + 1)) S : Fin 4 → ℕ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change NeZero (k + (n+1))
    infer_instance
  · change NeZero (S j)
    infer_instance

/-- The same initial finitely many slab observables, padded on the right
with units as the genuine periodic time length grows. -/
def paddedWilsonSlabObservables {k : ℕ} (Q : Fin k → Obs) (n : ℕ)
    (t : ZMod (k + (n + 1))) : Obs :=
  Fin.addCases Q (fun _ => 1) ((ZMod.finEquiv (k + (n + 1))).symm t)

/-- The original normalized Wilson expectation on the indicated periodic
lattice, with the time coordinate lengthened and the observable padded. -/
abbrev paddedWilsonExpectation {k : ℕ} (β : ℝ) (Q : Fin k → Obs) (n : ℕ) : ℂ :=
  @wilsonExpectationC N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n) β
    (@wilsonPeriodicSlabObservable N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n)
      (paddedWilsonSlabObservables Q n))

/-- The finite time-ordered operator product before the unobserved tail. -/
def wilsonSlabPrefix {k : ℕ} (β : ℝ) (Q : Fin k → Obs) : EndH :=
  (List.ofFn fun i => insertedWilsonSlabTransfer β (Q i)).prod

private theorem insertedWilsonSlabTransfer_one {β : ℝ} (hβ : 0 ≤ β) :
    insertedWilsonSlabTransfer β (1 : Obs) = A β := by
  have hSep : separatedSlabObservable (1 : C(Cfg, ℂ)) 1 = (1 : Obs) := by
    apply ContinuousMap.ext
    rintro ⟨U,V⟩
    simp only [separatedSlabObservable_apply, ContinuousMap.one_apply, one_mul]
  rw [← hSep, insertedWilsonSlabTransfer_eq_spatial hβ 1 (fun _ _ => rfl)]
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [physicalSliceMultiplier_apply_ae (1 : C(Cfg, ℂ)) (fun _ _ => rfl) (A β f)]
    with U hU
  simpa only [ContinuousMap.one_apply, one_mul, mul_apply_eq_comp] using hU

theorem paddedWilsonSlabObservables_gauge {k : ℕ} (Q : Fin k → Obs)
    (hQ : ∀ j (g : Gg) U V, Q j (sliceGauge g U, sliceGauge g V) = Q j (U,V))
    (n : ℕ) (t : ZMod (k + (n + 1))) (g : Gg) (U V : Cfg) :
    paddedWilsonSlabObservables Q n t (sliceGauge g U, sliceGauge g V) =
      paddedWilsonSlabObservables Q n t (U,V) := by
  let R : Fin (k + (n + 1)) → Obs := Fin.addCases Q (fun _ => 1)
  have h (i : Fin (k + (n + 1))) : R i (sliceGauge g U, sliceGauge g V) = R i (U,V) :=
    Fin.addCases (fun j => by simpa only [R, Fin.addCases_left] using hQ j g U V)
      (fun j => by simp only [R, Fin.addCases_right, ContinuousMap.one_apply]) i
  exact h ((ZMod.finEquiv _).symm t)

private theorem finEquiv_last_eq_neg_one (n : ℕ) :
    ZMod.finEquiv (n + 1) (Fin.last n) = -1 := by
  have hlast : Fin.last n + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_last, Nat.mod_self, Fin.val_zero]
  have hz : ZMod.finEquiv (n + 1) (Fin.last n) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using congrArg (ZMod.finEquiv (n + 1)) hlast
  exact add_right_cancel (hz.trans (neg_add_cancel (1 : ZMod (n + 1))).symm)

omit [∀ j, NeZero (S j)] in
theorem paddedWilsonSlabObservables_last {k : ℕ} (Q : Fin k → Obs) (n : ℕ) :
    paddedWilsonSlabObservables Q n (-1) = 1 := by
  have hlast : Fin.last (k+n) = (Fin.last n).natAdd k := by
    apply Fin.ext
    simp only [Fin.val_last, Fin.val_natAdd]
  have hNeg : ZMod.finEquiv (k + (n + 1)) (Fin.last (k+n)) = (-1 : ZMod (k+(n+1))) :=
    finEquiv_last_eq_neg_one (k+n)
  rw [← hNeg]
  unfold paddedWilsonSlabObservables
  rw [RingEquiv.symm_apply_apply, hlast, Fin.addCases_right]

omit [∀ j, NeZero (S j)] in
private theorem one_isSeparatedSlabObservable : IsSeparatedSlabObservable (1 : Obs) := by
  refine ⟨1, fun _ => 1, fun _ => 1, ?_⟩
  apply ContinuousMap.ext
  rintro ⟨U,V⟩
  simp only [Fin.sum_univ_one, ContinuousMap.one_apply, separatedSlabObservable_apply, one_mul]

theorem orderedWilsonSlabTransfer_padded {k : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (Q : Fin k → Obs) (n : ℕ) :
    orderedWilsonSlabTransfer β (paddedWilsonSlabObservables Q n) =
      wilsonSlabPrefix β Q * (A β) ^ (n + 1) := by
  unfold orderedWilsonSlabTransfer wilsonSlabPrefix
  rw [List.ofFn_add, List.prod_append]
  congr 1
  · apply congrArg (fun f : Fin k → EndH => (List.ofFn f).prod)
    funext i
    change insertedWilsonSlabTransfer β
      (paddedWilsonSlabObservables Q n (ZMod.finEquiv _ (i.castAdd (n+1)))) = _
    simp only [paddedWilsonSlabObservables, RingEquiv.symm_apply_apply, Fin.addCases_left]
  · have h : (fun i : Fin (n + 1) =>
        insertedWilsonSlabTransfer β
          (paddedWilsonSlabObservables Q n (ZMod.finEquiv _ (i.natAdd k)))) =
        (fun _ : Fin (n + 1) => A β) := by
      funext i
      simp only [paddedWilsonSlabObservables, RingEquiv.symm_apply_apply, Fin.addCases_right,
        insertedWilsonSlabTransfer_one hβ]
    rw [h, List.ofFn_const, List.prod_replicate]


private theorem thermalTransfer_mean_tendsto_of_ground
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer E) (i : T.Index) {b : ℝ}
    (hi : 0 < T.value i) (hb : b ∈ Set.Ico 0 1)
    (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i)
    (ω : E) (hNorm : ‖ω‖ = 1)
    (hUniq : ∀ w : E, T.op w = (T.value i : ℂ) • w → ∃ z : ℂ, w = z • ω)
    (k : ℕ) (B : E →L[ℂ] E) (f : ℕ → ℂ)
    (hSum : ∀ n : ℕ, HasSum
      (fun j => ⟪T.basis j, (B * T.op ^ (n + 1)) (T.basis j)⟫_ℂ / (T.Z (k + (n + 1)) : ℂ))
      (f n)) :
    Tendsto f atTop (𝓝 (⟪ω, B ω⟫_ℂ / (T.value i : ℂ) ^ k)) := by
  obtain ⟨c, hc⟩ := hUniq (T.basis i) (T.eigen i)
  have hcNorm : ‖c‖ = 1 := by
    have h1 := T.basis.orthonormal.1 i
    rw [hc, norm_smul, hNorm, mul_one] at h1
    exact h1
  have hInnerEq : ⟪T.basis i, B (T.basis i)⟫_ℂ = ⟪ω, B ω⟫_ℂ := by
    rw [hc, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', hcNorm, Complex.ofReal_one, one_pow, one_mul]
  have hstrict : ∀ j, j ≠ i → T.value j < T.value i := fun j hj =>
    (hrest j hj).trans_lt (mul_lt_of_lt_one_left hi hb.2)
  have hEqMean (n : ℕ) : f n = T.mean (k + (n + 1)) k B := by
    have hMean := T.hasSum_mean_ordered (p := k + (n + 1)) (w := k) (by omega) B
    have hSub : k + (n + 1) - k = n + 1 := by omega
    rw [hSub] at hMean
    exact (hSum n).unique hMean
  have hShift : Tendsto (fun n : ℕ => k + (n + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun n hn => by omega⟩
  rw [← hInnerEq]
  exact ((T.mean_tendsto_vacuum hi hstrict k B).comp hShift).congr fun n => (hEqMean n).symm

/-- With spatial volume fixed, the original periodic Wilson Gibbs
correlation of any finitely placed simultaneous-gauge-invariant continuous
slab insertions tends to the vacuum matrix coefficient. The right tail
contains only unobserved full Wilson transfer steps, and no trace-class
assumption is made on the inserted steps. This holds for arbitrary
positive spatial lengths, rank and nonnegative coupling. -/
theorem wilsonExpectationC_tendsto_fixedSpatialVacuum {β : ℝ} (hβ : 0 ≤ β) :
    ∃ ω : H, ‖ω‖ = 1 ∧ A β ω = (‖A β‖ : ℂ) • ω ∧
      ∀ {k : ℕ} (Q : Fin k → Obs)
        (_hQ : ∀ j (g : Gg) U V, Q j (sliceGauge g U, sliceGauge g V) = Q j (U,V)),
      Tendsto (paddedWilsonExpectation β Q) atTop
        (𝓝 (⟪ω,wilsonSlabPrefix β Q ω⟫_ℂ / (‖A β‖ : ℂ) ^ k)) := by
  obtain ⟨ω, _, hNorm, _, _, hω, hUniq⟩ :=
    exists_unique_positive_Wilson_ground (S := S) (N := N) hβ
  have hop : (WilsonThermal.transfer N S hβ).op = A β := WilsonThermal.op_eq N S hβ
  have hNormEq : ‖A β‖ = (WilsonThermal.transfer N S hβ).value
      (WilsonThermal.exists_wilson_vacuum N S hβ).choose :=
    opNorm_spatialPhysicalWilsonTransfer_eq_top hβ
  obtain ⟨hi, _, hrest⟩ := (WilsonThermal.exists_wilson_vacuum N S hβ).choose_spec
  have hb := WilsonThermal.hopfRatio_mem S hβ
  have hUniqT : ∀ w : H, (WilsonThermal.transfer N S hβ).op w =
      ((WilsonThermal.transfer N S hβ).value
        (WilsonThermal.exists_wilson_vacuum N S hβ).choose : ℂ) • w →
      ∃ z : ℂ, w = z • ω := by
    intro w hw
    rw [hop, ← hNormEq] at hw
    exact hUniq w hw
  refine ⟨ω, hNorm, hω, ?_⟩
  intro k Q hQ
  have hPosSep (n : ℕ) : IsSeparatedSlabObservable (paddedWilsonSlabObservables Q n (-1)) := by
    rw [paddedWilsonSlabObservables_last]
    exact one_isSeparatedSlabObservable
  have hSumGen {ι : Type} (e : HilbertBasis ι ℂ H) (op : EndH) (Z : ℕ → ℝ)
      (hop' : op = A β)
      (hZ' : ∀ n, Z (k + (n + 1)) =
        @partitionFunction N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n) β) (n : ℕ) :
      HasSum
        (fun j =>
          ⟪e j, (wilsonSlabPrefix β Q * op ^ (n + 1)) (e j)⟫_ℂ / (Z (k + (n + 1)) : ℂ))
        (paddedWilsonExpectation β Q n) := by
    subst hop'
    rw [hZ' n]
    have hh := @wilsonExpectationC_hasSum_orderedWilsonSlabTransfer
      N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n) β hβ (paddedWilsonSlabObservables Q n)
      (paddedWilsonSlabObservables_gauge Q hQ n) (hPosSep n) _ e
    change HasSum (fun j =>
      ⟪e j, orderedWilsonSlabTransfer β (paddedWilsonSlabObservables Q n) (e j)⟫_ℂ /
        (@partitionFunction N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n) β : ℂ))
      (paddedWilsonExpectation β Q n) at hh
    rw [orderedWilsonSlabTransfer_padded (S := S) (N := N) hβ Q n] at hh
    exact hh
  have hSum := hSumGen (WilsonThermal.transfer N S hβ).basis
    (WilsonThermal.transfer N S hβ).op (WilsonThermal.transfer N S hβ).Z
    hop (fun n => by
      have h := WilsonThermal.Z_eq N S hβ (k + (n + 1))
      convert h using 1)
  have hLim := thermalTransfer_mean_tendsto_of_ground
    (WilsonThermal.transfer N S hβ) (WilsonThermal.exists_wilson_vacuum N S hβ).choose
    hi hb hrest ω hNorm hUniqT k (wilsonSlabPrefix β Q) (paddedWilsonExpectation β Q) hSum
  rwa [← hNormEq] at hLim

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

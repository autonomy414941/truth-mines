module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFiniteSpatialVacuum
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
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

private theorem traceOnWilsonVacuumProjection {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (hUnit : ‖ω‖ = 1) (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (τ : EndH →L[ℂ] ℂ) {J : Type*} (e : HilbertBasis J ℂ H)
    (hτ : ∀ B : EndH, HasSum (fun j => ⟪e j, B (A β (e j))⟫_ℂ) (τ B))
    (B : EndH) :
    τ (B * (ℂ ∙ ω).starProjection) = (‖A β‖ : ℂ) * ⟪ω,B ω⟫_ℂ := by
  have hP := spatialPhysicalWilsonTransfer_positive (S := S) (N := N) hβ
  have hSym (x : H) : ⟪ω,A β x⟫_ℂ = (‖A β‖ : ℂ) * ⟪ω,x⟫_ℂ := by
    calc
      _ = ⟪A β ω,x⟫_ℂ := (hP.isSymmetric ω x).symm
      _ = _ := by
        have he : starRingEnd ℂ (‖A β‖ : ℂ) = (‖A β‖ : ℂ) := Complex.conj_ofReal _
        rw [hω]
        exact (inner_smul_left (𝕜 := ℂ) ω x (‖A β‖ : ℂ)).trans
          (congrArg (fun z : ℂ => z * ⟪ω,x⟫_ℂ) he)
  have hDiag (j : J) :
      ⟪e j, (B * (ℂ ∙ ω).starProjection) (A β (e j))⟫_ℂ =
      (‖A β‖ : ℂ) * (⟪ω,e j⟫_ℂ * ⟪e j,B ω⟫_ℂ) := by
    change ⟪e j, B ((ℂ ∙ ω).starProjection (A β (e j)))⟫_ℂ = _
    rw [Submodule.starProjection_unit_singleton ℂ hUnit, hSym, map_smul]
    exact (inner_smul_right (𝕜 := ℂ) (e j) (B ω)
      ((‖A β‖ : ℂ) * ⟪ω,e j⟫_ℂ)).trans (mul_assoc _ _ _)
  apply (hτ (B * (ℂ ∙ ω).starProjection)).unique
  simpa only [hDiag] using (e.hasSum_inner_mul_inner ω (B ω)).mul_left (‖A β‖ : ℂ)

private theorem scalar_normalized_powers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (t : ℂ) (ht : t ≠ 0) (n : ℕ) :
    t ^ n • (t⁻¹ • T) ^ n = T ^ n := by
  let M : E →L[ℂ] E := t⁻¹ • T
  have hM (x : E) : M x = t⁻¹ • T x := rfl
  induction n with
  | zero => simp
  | succ n ih =>
    apply ContinuousLinearMap.ext
    intro x
    change (t ^ (n+1) • M ^ (n+1)) x = (T ^ (n+1)) x
    calc
      _ = t ^ (n+1) • (t⁻¹ • T ((M ^ n) x)) := by
        rw [smul_apply, pow_succ' M n, mul_apply_eq_comp, hM]
      _ = T (t ^ n • (M ^ n) x) := by
        rw [map_smul, smul_smul, pow_succ t n, mul_assoc, mul_inv_cancel₀ ht, mul_one]
      _ = _ := by
        rw [pow_succ' T, mul_apply_eq_comp]
        exact congrArg T (congrArg (fun F : E →L[ℂ] E => F x) ih)

set_option maxHeartbeats 1600000 in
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
  obtain ⟨ω,hNorm,hω,hMlim⟩ := exists_Wilson_ground_operatorNorm_limit (S := S) (N := N) hβ
  obtain ⟨I,a,_,v,_,ha,hm,_,hRank,_,_⟩ := spatialPhysicalWilsonTransfer_squareExpansion
    (S := S) (N := N) hβ
  obtain ⟨τ,hτ⟩ := FiniteKernelTrace.exists_continuous_diagonalTrace_of_rankOne a v ha hm (A β) hRank
  obtain ⟨J,e,_⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let top : ℂ := (‖A β‖ : ℂ)
  let M : EndH := top⁻¹ • A β
  let P : EndH := (ℂ ∙ ω).starProjection
  have h0 : top ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((norm_ne_zero_iff (a := (A β : EndH))).mpr
      (spatialPhysicalWilsonTransfer_ne_zero (S := S) (N := N) hβ))
  have hTrace (B : EndH) : HasSum (fun j => ⟪e j, B (A β (e j))⟫_ℂ) (τ B) := hτ B e
  have hP (B : EndH) : τ (B * P) = top * ⟪ω,B ω⟫_ℂ :=
    traceOnWilsonVacuumProjection hβ ω hNorm hω τ e hTrace B
  have hLim (B : EndH) :
      Tendsto (fun n : ℕ => τ (B * M ^ n)) atTop (𝓝 (top * ⟪ω,B ω⟫_ℂ)) := by
    rw [← hP B]
    let L : EndH →L[ℂ] EndH := ContinuousLinearMap.compL ℂ H H H B
    have hprod : Tendsto (fun n : ℕ => L (M ^ n)) atTop (𝓝 (L P)) :=
      L.continuous.continuousAt.tendsto.comp hMlim
    exact τ.continuous.continuousAt.tendsto.comp hprod
  have hScale (n : ℕ) : top ^ n • M ^ n = (A β) ^ n :=
    scalar_normalized_powers (A β) top h0 n
  have hLongTrace (B : EndH) (n : ℕ) :
      HasSum (fun j => ⟪e j, (B * (A β) ^ (n + 1)) (e j)⟫_ℂ)
        (top ^ n * τ (B * M ^ n)) := by
    have hAlg : B * (A β) ^ (n + 1) = top ^ n • ((B * M ^ n) * A β) := by
      rw [pow_succ, ← hScale n]
      apply ContinuousLinearMap.ext
      intro x
      change B (top ^ n • (M ^ n) (A β x)) = top ^ n • B ((M ^ n) (A β x))
      exact B.map_smul _ _
    have hDiag (j : J) : ⟪e j, (B * (A β) ^ (n + 1)) (e j)⟫_ℂ =
        top ^ n * ⟪e j, (B * M ^ n) (A β (e j))⟫_ℂ := by
      rw [hAlg]
      exact inner_smul_right (𝕜 := ℂ) (e j) ((B * M ^ n) (A β (e j))) (top ^ n)
    simpa only [hDiag] using (hTrace (B * M ^ n)).mul_left (top ^ n)
  refine ⟨ω,hNorm,hω,?_⟩
  intro k Q hQ
  let B := wilsonSlabPrefix β Q
  let Z (n : ℕ) : ℂ := (@partitionFunction N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n) β : ℂ)
  have hZ (n : ℕ) : Z n = top ^ n * τ ((A β) ^ k * M ^ n) := by
    have hz := @partitionFunction_hasSum_physicalWilsonTransfer
      N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n) β hβ _ e
    change HasSum (fun j => ⟪e j, ((A β) ^ (k+(n+1))) (e j)⟫_ℂ) (Z n) at hz
    rw [pow_add] at hz
    exact hz.unique (hLongTrace ((A β) ^ k) n)
  have hPosSep (n : ℕ) : IsSeparatedSlabObservable (paddedWilsonSlabObservables Q n (-1)) := by
    rw [paddedWilsonSlabObservables_last]
    exact one_isSeparatedSlabObservable
  have hObs (n : ℕ) : paddedWilsonExpectation β Q n =
        τ (B * M ^ n) / τ ((A β) ^ k * M ^ n) := by
    have hh := @wilsonExpectationC_hasSum_orderedWilsonSlabTransfer
      N (Fin.cons (k + (n + 1)) S) (tailLengthsNeZero k n) β hβ (paddedWilsonSlabObservables Q n)
      (paddedWilsonSlabObservables_gauge Q hQ n) (hPosSep n) _ e
    change HasSum (fun j =>
      ⟪e j, orderedWilsonSlabTransfer β (paddedWilsonSlabObservables Q n) (e j)⟫_ℂ / Z n)
      (paddedWilsonExpectation β Q n) at hh
    have hn := orderedWilsonSlabTransfer_padded hβ Q n
    rw [hn] at hh
    have he := hh.unique ((hLongTrace B n).div_const (Z n))
    calc
      _ = (top ^ n * τ (B * M ^ n)) / Z n := he
      _ = _ := by
        rw [hZ n]
        exact mul_div_mul_left (τ (B * M ^ n)) (τ ((A β) ^ k * M ^ n)) (pow_ne_zero n h0)
  have hEigPow (m : ℕ) : (A β ^ m) ω = top ^ m • ω := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hω, smul_smul, pow_succ]
  have hSelf : ⟪ω,ω⟫_ℂ = 1 :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ω).trans (by
      rw [hNorm]; norm_num)
  have hDen : Tendsto (fun n : ℕ => τ ((A β) ^ k * M ^ n)) atTop (𝓝 (top * top ^ k)) := by
    have he : ⟪ω, ((A β) ^ k) ω⟫_ℂ = top ^ k := by
      rw [hEigPow k]
      exact (inner_smul_right (𝕜 := ℂ) ω ω (top ^ k)).trans (by rw [hSelf, mul_one])
    simpa only [he] using hLim ((A β) ^ k)
  have hEnd := (hLim B).div hDen (mul_ne_zero h0 (pow_ne_zero _ h0))
  rw [mul_div_mul_left _ _ h0] at hEnd
  exact hEnd.congr (fun n => (hObs n).symm)

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

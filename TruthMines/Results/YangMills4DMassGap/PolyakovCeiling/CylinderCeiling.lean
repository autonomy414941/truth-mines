module

public import TruthMines.Results.YangMills4DMassGap.PolyakovCeiling.VacuumMoments
public import TruthMines.Results.YangMills4DMassGap.PolyakovCeiling.EntropyBound
public import TruthMines.Results.YangMills4DMassGap.ContinuumBarePartitions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Covariance

/-!
# Actual bare SU(2) Polyakov ceiling

The three winding directions are summed before the fixed-box cylinder
limit. This uses the temporal subset of the positive plaquette defect,
with the exact finite-volume energy bound. All three Polyakov vectors
are orthogonal to the vacuum and each has squared norm at least (1/4).
An upper bound on every excited ratio would contradict the resulting
Rayleigh bound. No UVS, crossover or physical-mass-gap hypothesis enters.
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
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.BesselEnergy
open scoped BigOperators Topology InnerProductSpace

private theorem windingIncrement_eq (m n : ℕ) [NeZero m] [NeZero n] (β : ℝ)
    (d : Fin 3) :
    windingIncrement m n β d =
      2*(wilsonExpectation 2 (cylinderLengths m n) β
        (fun U => (windingTrace d.succ 0 U)^2) -
        wilsonExpectation 2 (cylinderLengths m n) β
          (fun U => windingTrace d.succ 0 U*windingTrace d.succ (shiftSite 0 0) U)) := by
  let K := cylinderLengths m n
  let f := windingTrace (L := K) d.succ 0
  let g := windingTrace (L := K) d.succ (shiftSite 0 0)
  have htrans : wilsonExpectation 2 K β (fun U => (g U)^2) =
      wilsonExpectation 2 K β (fun U => (f U)^2) := by
    rw [← wilsonExpectation_timeShiftConfig β 1 (fun U => (f U)^2)]
    congr 1; funext U
    simp only [f,g,windingTrace,straightHolonomy_timeShiftConfig]
    rfl
  have hf : Continuous f := continuous_windingTrace _ _
  have hg : Continuous g := continuous_windingTrace _ _
  have hi (h : GaugeConfig 2 K → ℝ) (hc : Continuous h) :
      Integrable h (wilsonMeasure 2 K β) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change wilsonExpectation 2 K β (fun U => (g U-f U)^2) =
    2*(wilsonExpectation 2 K β (fun U => (f U)^2) -
      wilsonExpectation 2 K β (fun U => f U*g U))
  rw [show (fun U => (g U-f U)^2) =
    (fun U => (g U)^2+(f U)^2-2*(f U*g U)) by funext U; ring]
  have ha : Integrable (fun U => (g U)^2+(f U)^2) (wilsonMeasure 2 K β) :=
    hi _ ((hg.pow 2).add (hf.pow 2))
  have hb : Integrable (fun U => 2*(f U*g U)) (wilsonMeasure 2 K β) :=
    hi _ (continuous_const.mul (hf.mul hg))
  have hf2 : Integrable (fun U => (f U)^2) (wilsonMeasure 2 K β) := hi _ (hf.pow 2)
  have hg2 : Integrable (fun U => (g U)^2) (wilsonMeasure 2 K β) := hi _ (hg.pow 2)
  rw [← integral_wilsonMeasure, integral_sub ha hb, integral_add hg2 hf2, integral_const_mul]
  simp_rw [integral_wilsonMeasure,htrans]
  ring

/-- The finite increment limit, on the actual vacuum of the thermal transfer. -/
theorem windingIncrement_limit (m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 ≤ β)
    {i : (transfer 2 (fun _ : Fin 3 => m) hβ).Index}
    (hi : 0 < (transfer 2 (fun _ : Fin 3 => m) hβ).value i)
    (hstrict : ∀ j, j ≠ i → (transfer 2 (fun _ : Fin 3 => m) hβ).value j <
      (transfer 2 (fun _ : Fin 3 => m) hβ).value i) (d : Fin 3) :
    Tendsto (fun k : ℕ => windingIncrement m (k+2) β d) atTop
      (𝓝 (2*(‖windingVector hβ i d‖^2 -
        (⟪windingVector hβ i d, (transfer 2 (fun _ : Fin 3 => m) hβ).op
          (windingVector hβ i d)⟫_ℂ).re / (transfer 2 (fun _ : Fin 3 => m) hβ).value i))) := by
  simpa only [windingIncrement_eq] using
    ((winding_square_limit hβ hi hstrict d).sub
      (winding_pair_limit hβ hi hstrict d)).const_mul 2

/-- Three-direction vacuum Rayleigh deficits from the true finite Gibbs
energy estimate, with the correction tending to zero in time period. -/
theorem windingVector_sum_deficit_le (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    {β : ℝ} (hβ : 0 < β)
    {i : (transfer 2 (fun _ : Fin 3 => m) hβ.le).Index}
    (hi : 0 < (transfer 2 (fun _ : Fin 3 => m) hβ.le).value i)
    (hstrict : ∀ j, j ≠ i → (transfer 2 (fun _ : Fin 3 => m) hβ.le).value j <
      (transfer 2 (fun _ : Fin 3 => m) hβ.le).value i) :
    (∑ d : Fin 3, 2*(‖windingVector hβ.le i d‖^2 -
      (⟪windingVector hβ.le i d, (transfer 2 (fun _ : Fin 3 => m) hβ.le).op
        (windingVector hβ.le i d)⟫_ℂ).re / (transfer 2 (fun _ : Fin 3 => m) hβ.le).value i)) ≤
      2*(m:ℝ)^2*(6*Real.log 24/β) := by
  let C := 4/(3*β)*(-3*Real.log (I (β/4))-Real.log (I (6*β)))
  have ht : Tendsto (fun k : ℕ => ((k+2:ℕ):ℝ)*(m:ℝ)^3) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).atTop_mul_const (by positivity)
  have hc : Tendsto (fun k : ℕ => C/(((k+2)*m^3:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      (tendsto_const_nhds.div_atTop ht : Tendsto _ atTop (𝓝 (0:ℝ)))
  have hright : Tendsto (fun k : ℕ => 2*(m:ℝ)^2*(6*Real.log 24/β+C/(((k+2)*m^3:ℕ):ℝ)))
      atTop (𝓝 (2*(m:ℝ)^2*(6*Real.log 24/β))) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := 6*Real.log 24/β)).add hc).const_mul (2*(m:ℝ)^2)
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum Finset.univ (fun d _ => windingIncrement_limit m hβ.le hi hstrict d))
    hright
  exact Eventually.of_forall fun k => windingIncrement_sum_le m (k+2) hm (by omega) hβ

set_option maxHeartbeats 1000000 in
/-- There is a genuine excited mode of the Wilson transfer above the
Polyakov lower Rayleigh threshold. The underlying physical transfer
is the adopted gauge-invariant Haar-(L^2) operator. -/
theorem exists_polyakov_excited (L : ℕ) (hL : 4 ≤ L) {β : ℝ}
    (hβ : 51*(L:ℝ)^3 ≤ β) :
    letI : NeZero (2*L) := ⟨by omega⟩
    let hbp : 0 < β := lt_of_lt_of_le (by positivity) hβ
    let T := transfer 2 (fun _ : Fin 3 => 2*L) hbp.le
    ∃ i j, j ≠ i ∧ 0 < T.value i ∧ (∀ a, T.value a ≤ T.value i) ∧
      (1-(1017/10:ℝ)*(L:ℝ)^2/β)*T.value i < T.value j := by
  have : NeZero (2*L) := ⟨by omega⟩
  let hbp : 0 < β := lt_of_lt_of_le (by positivity) hβ
  let T := transfer 2 (fun _ : Fin 3 => 2*L) hbp.le
  obtain ⟨i, hi, htop, hr⟩ := exists_wilson_vacuum 2 (fun _ : Fin 3 => 2*L) hbp.le
  have hstrict (j : T.Index) (hj : j ≠ i) : T.value j < T.value i :=
    (hr j hj).trans_lt (mul_lt_of_lt_one_left hi (hopfRatio_mem _ hbp.le).2)
  let c : ℝ := 1-(1017/10:ℝ)*(L:ℝ)^2/β
  have hc : 0 ≤ c := by
    dsimp [c]
    rw [sub_nonneg, div_le_iff₀ hbp, one_mul]
    have h₁ : (4:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_nonneg (show 0 ≤ (51:ℝ)*(L:ℝ)-(1017/10:ℝ) by linarith)
      (sq_nonneg (L:ℝ))]
  have hc1 : 0 ≤ 1-c := by dsimp [c]; rw [sub_sub_cancel]; positivity
  change ∃ i j : T.Index, j ≠ i ∧ 0 < T.value i ∧ (∀ a, T.value a ≤ T.value i) ∧ c*T.value i < T.value j
  by_contra hn
  have hrest (j : T.Index) (hj : j ≠ i) : T.value j ≤ c*T.value i := by
    by_contra! hk
    apply hn
    exact ⟨i,j,hj,hi,htop,hk⟩
  let z (d : Fin 3) := windingVector hbp.le i d
  have hvar (d : Fin 3) : (1/4:ℝ) ≤ ‖z d‖^2 :=
    windingVector_norm_sq_ge hbp.le hi hstrict d rfl
  have hray (d : Fin 3) : (⟪z d, T.op (z d)⟫_ℂ).re / T.value i ≤ c*‖z d‖^2 := by
    have h := T.spectral_row_bound hc hrest (z d) 1
    rw [pow_one, pow_one, pow_one, windingVector_orthogonal hbp.le hi hstrict d] at h
    simp only [norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add] at h
    apply (div_le_iff₀ hi).mpr
    have hh := Complex.re_le_norm ⟪z d, T.op (z d)⟫_ℂ
    exact hh.trans (h.trans_eq (by ring))
  have hsum : (3/2:ℝ)*(1-c) ≤ ∑ d : Fin 3,
      2*(‖z d‖^2 - (⟪z d, T.op (z d)⟫_ℂ).re / T.value i) := by
    have he (d : Fin 3) : (1-c)/2 ≤
         2*(‖z d‖^2 - (⟪z d, T.op (z d)⟫_ℂ).re / T.value i) := by
      calc
        _ = 2*((1-c)*(1/4)) := by ring
        _ ≤ 2*((1-c)*‖z d‖^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hvar d) hc1) (by norm_num)
        _ = 2*(‖z d‖^2-c*‖z d‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (hray d) _) (by norm_num)
    calc
      _ = ∑ _ : Fin 3, ((1-c)/2) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun d _ => he d
  have h := hsum.trans (windingVector_sum_deficit_le (2*L) (by omega) hbp hi hstrict)
  have h' : (3/2:ℝ)*((1017/10:ℝ)*(L:ℝ)^2/β) ≤
      (48*(L:ℝ)^2*Real.log 24)/β := by
    convert h using 1 <;> (try dsimp only [c]) <;> push_cast <;> ring
  have h'' := mul_le_mul_of_nonneg_right h' hbp.le
  have hleft : (3/2:ℝ)*((1017/10:ℝ)*(L:ℝ)^2/β)*β =
      (3/2:ℝ)*(1017/10:ℝ)*(L:ℝ)^2 := by field_simp
  rw [hleft, div_mul_cancel₀ _ hbp.ne'] at h''
  have hLp : 0 < (L:ℝ)^2 := by positivity
  have hc' := mul_lt_mul_of_pos_right log24_bound hLp
  nlinarith only [h'',hc']

/-- The bare SU(2) logarithmic purity ceiling at exact spatial side `2L`
and temporal periods `L,2L`. -/
theorem su2_polyakov_ceiling (L : ℕ) (hL : 4 ≤ L) (hdiv : 4 ∣ L)
    {β : ℝ} (hβ : 51*(L:ℝ)^3 ≤ β) :
    letI : NeZero L := ⟨by omega⟩
    letI : NeZero (2*L) := ⟨by omega⟩
    (3/50:ℝ) < 2*Real.log (partitionFunction 2 (cylinderLengths (2*L) L) β) -
      Real.log (partitionFunction 2 (cylinderLengths (2*L) (2*L)) β) := by
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2*L) := ⟨by omega⟩
  let hbp : 0 < β := lt_of_lt_of_le (by positivity) hβ
  let T := transfer 2 (fun _ : Fin 3 => 2*L) hbp.le
  obtain ⟨i,j,hij,hi,htop,hj⟩ := exists_polyakov_excited L hL hβ
  have h := log_purity_gt_of_excited T hij hi htop L hL hdiv hβ hj
  have hz := T.pos L (by omega)
  have hz₂ := T.pos (2*L) (by omega)
  unfold ThermalTransfer.defect at h
  rw [show 1+(T.Z L^2/T.Z (2*L)-1)=T.Z L^2/T.Z (2*L) by ring,
      Real.log_div (pow_ne_zero _ hz.ne') hz₂.ne', Real.log_pow] at h
  simpa only [Nat.cast_ofNat, T, Z_eq] using h


/-- Identification with the existing literal bare logarithmic Rényi entry
of the master bridge. Both normalized actions are definitionally the
same SU(2) fundamental Wilson action. -/
theorem boxLogPurity_polyakov_ceiling (L : ℕ) (hL : 4 ≤ L) (hdiv : 4 ∣ L)
    {β : ℝ} (hβ : 51*(L:ℝ)^3 ≤ β) :
    letI : NeZero L := ⟨by omega⟩
    letI : NeZero (2*L) := ⟨by omega⟩
    (3/50:ℝ) < ContinuumBridge.boxLogPurity (CompactGraph.sunUnitaryInclusion 2)
      (cylinderLengths (2*L) L) β L (by omega) := by
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2*L) := ⟨by omega⟩
  have hp (p : ℕ) (hp : 0<p) :
      ContinuumBridge.boxPartition (CompactGraph.sunUnitaryInclusion 2)
        (cylinderLengths (2*L) L) β p hp =
        (letI : NeZero p := ⟨hp.ne'⟩; partitionFunction 2 (cylinderLengths (2*L) p) β) := by
    have : NeZero p := ⟨hp.ne'⟩
    unfold ContinuumBridge.boxPartition
    change @partitionFunction 2 (ContinuumBridge.timeBox (cylinderLengths (2*L) L) p) (ContinuumBridge.timeBox_neZero _ hp) β = _
    have he : ContinuumBridge.timeBox (cylinderLengths (2*L) L) p = cylinderLengths (2*L) p := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ContinuumBridge.timeBox, cylinderLengths]
      · simp [ContinuumBridge.timeBox, cylinderLengths, Fin.succ_ne_zero]
    congr 1
  unfold ContinuumBridge.boxLogPurity
  rw [hp L (by omega), hp (2*L) (by omega)]
  exact su2_polyakov_ceiling L hL hdiv hβ

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

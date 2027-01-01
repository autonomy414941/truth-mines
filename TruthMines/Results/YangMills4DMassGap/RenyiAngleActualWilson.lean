module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleEnergyTrace
public import TruthMines.Results.YangMills4DMassGap.RenyiAngleWilsonDerivative
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The Rényi inequality on the actual finite periodic Wilson law -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators InnerProductSpace

noncomputable section

private theorem covariance_of_real_mean_pair {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (T : ThermalTransfer H') {p n : ℕ} (hp : 2+n<p) (A : H'→L[ℂ]H')
    {x y : ℝ} (hm : T.mean p 1 A=(x:ℂ)) (hy : T.pair p 1 n A=(y:ℂ)) :
    T.covariance p 1 n A=((y-x^2:ℝ):ℂ) := by
  rw [T.covariance_eq hp A,hm,hy]
  simp only [Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_pow, sq_abs, Complex.ofReal_sub]

private theorem covariance_re_nonneg {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (T : ThermalTransfer H') {p n : ℕ} (hp : 2+n<p) (A : H'→L[ℂ]H') :
    0≤(T.covariance p 1 n A).re := by
  exact (T.lehmann hp (T.center p 1 A)).1.nonneg
    (T.weight_nonneg (by omega) 1 n (T.center p 1 A))

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N p : ℕ} [NeZero p]
local notation "Box" => (Fin.cons p S : Fin 4→ℕ)
local notation "H" => gaugeFixed (S:=S) (N:=N)
variable [hBox : ∀ i : Fin 4, NeZero ((Fin.cons p S : Fin 4→ℕ) i)]

/-- Actual centered one-step signed action, on the original Wilson law. -/
def centeredOriginalScore (b : ℝ) (t : ZMod p) (U : GaugeConfig N Box) : ℝ :=
  originalSlabScore t U - (∫ V, originalSlabScore 0 V ∂wilsonMeasure N Box b)

/-- The genuine connected energy covariance over the actual periodic
lattice. Subtracting the additive plaquette-count normalization from the
unsubtracted energy does not change this covariance. -/
def originalScoreCovariance (b : ℝ) (t : ZMod p) : ℝ :=
  ∫ U, centeredOriginalScore b 0 U * centeredOriginalScore b t U ∂wilsonMeasure N Box b

theorem originalScoreCovariance_eq_pair_minus_mean (b : ℝ) (t : ZMod p) :
    originalScoreCovariance (S:=S) (N:=N) b t =
      (∫ U, originalSlabScore 0 U*originalSlabScore t U ∂wilsonMeasure N Box b) -
        (∫ U, originalSlabScore 0 U ∂wilsonMeasure N Box b)^2 := by
  let μ := wilsonMeasure N Box b
  let f := originalSlabScore (S:=S) (N:=N) (p:=p) 0
  let g := originalSlabScore (S:=S) (N:=N) t
  let m := ∫ U, f U ∂μ
  have hf : Continuous f := continuous_originalSlabScore 0
  have hg : Continuous g := continuous_originalSlabScore t
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfg : Integrable (fun U=>f U*g U) μ :=
    (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, (f U-m)*(g U-m) ∂μ) = (∫ U, f U*g U ∂μ)-m^2
  simp_rw [show ∀ U, (f U-m)*(g U-m)=f U*g U-m*f U-m*g U+m^2 by intro;ring]
  have hA : (∫ U, f U*g U-m*f U-m*g U+m^2 ∂μ) =
      (∫ U, f U*g U-m*f U-m*g U ∂μ)+(∫ _ : GaugeConfig N Box, m^2 ∂μ) := by
    exact integral_add ((hfg.sub (hfi.const_mul m)).sub (hgi.const_mul m)) (integrable_const (m^2))
  have hB : (∫ U, f U*g U-m*f U-m*g U ∂μ) =
      (∫ U, f U*g U-m*f U ∂μ)-(∫ U,m*g U ∂μ) := by
    exact integral_sub (hfg.sub (hfi.const_mul m)) (hgi.const_mul m)
  have hC : (∫ U, f U*g U-m*f U ∂μ) =
      (∫ U,f U*g U ∂μ)-(∫ U,m*f U ∂μ) := by
    exact integral_sub hfg (hfi.const_mul m)
  rw [hA,hB,hC,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  have hm : (∫ U,g U ∂μ)=m := integral_originalSlabScore_eq_zero b t
  rw [hm,show (∫ U,f U ∂μ)=m from rfl]
  ring

/-- The true periodic connected expectation is the actual Lehmann
covariance, with no operator-realization premise remaining. -/
theorem originalScoreCovariance_eq_thermal {b : ℝ} (hb : 0<b) (j : Fin p)
    (hj : 0<j.val) (hj' : j.val+1<p) :
    let T := transfer N S hb.le
    let A := insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore
    T.covariance p 1 (j.val-1) A =
      (originalScoreCovariance (N:=N) (S:=S) b (ZMod.finEquiv p j):ℂ) := by
  have h := covariance_of_real_mean_pair (transfer N S hb.le) (by omega : 2+(j.val-1)<p)
    (insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore)
    (originalSlabScore_mean_eq (p:=p) (N:=N) (S:=S) hb (by omega))
    (originalSlabScore_pair_eq (N:=N) (S:=S) hb j hj hj')
  exact h.trans (congrArg Complex.ofReal (originalScoreCovariance_eq_pair_minus_mean (N:=N) (S:=S) b _).symm)

/-- The exact long-time energy covariance on this finite period is nonnegative. -/
theorem originalScoreCovariance_nonneg {b : ℝ} (hb : 0<b) (j : Fin p)
    (hj : 0<j.val) (hj' : j.val+1<p) :
    0≤originalScoreCovariance (N:=N) (S:=S) b (ZMod.finEquiv p j) := by
  have h := covariance_re_nonneg (transfer N S hb.le) (by omega : 2+(j.val-1)<p)
    (insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore)
  rw [originalScoreCovariance_eq_thermal (N:=N) (S:=S) hb j hj hj',Complex.ofReal_re] at h
  exact h

omit [NeZero p] in
/-- The literal canonical energy insertion uses only the separated slab
that contains the two adjacent spatial slices and the intervening temporal links. -/
theorem originalSlabScore_zero_supported {m : ℕ} (hp : p=4*m) (hm : 2≤m)
    (U V : GaugeConfig N Box) (hUV : ∀ e∈renyiSlab m,U e=V e) :
    originalSlabScore (0:ZMod p) U=originalSlabScore 0 V := by
  have hz (t : ZMod p) (ht : t.val≤m-1) :
      spatialSliceAt (L:=Box) U t=spatialSliceAt (L:=Box) V t := by
    funext j
    unfold spatialSliceAt
    apply hUV
    simp only [renyiSlab,Finset.mem_filter,Finset.mem_univ,true_and,Fin.cons_zero,
      j.property,ite_false]
    exact Or.inl ht
  have h0 := hz 0 (by simp)
  have hv : (1:ZMod p).val=1 := by
    rw [← Nat.cast_one]
    exact ZMod.val_natCast_of_lt (by omega)
  have h1 := hz 1 (by rw [hv]; omega)
  have ht : temporalVertexFieldAt (L:=Box) U 0=temporalVertexFieldAt (L:=Box) V 0 := by
    funext j
    unfold temporalVertexFieldAt
    apply hUV
    simp only [renyiSlab,Finset.mem_filter,Finset.mem_univ,true_and,Fin.cons_zero,
      ite_true,ZMod.val_zero]
    exact Or.inl (by omega)
  simp only [originalSlabScore_eq,zero_add,h0,h1,ht]

omit [NeZero p] in
/-- Arbitrarily many actual heat-bath updates in the first slab bound the
long-time covariance of the *same signed insertion* used in the trace,
not a different energy observable. -/
theorem originalScoreCovariance_heatBath_bound {m : ℕ} (hp : p=4*m) (hm : 2≤m)
    (b : ℝ) (bs : List (Finset (Link4D Box))) (hbs : ∀ C∈bs,C⊆renyiSlab m) :
    |originalScoreCovariance (N:=N) (S:=S) b ((2*m:ℕ):ZMod p)|≤
      (∫ U,(blockHeatBath N b (renyiSlab m) (centeredOriginalScore b 0) U)^2
        ∂wilsonMeasure N Box b) ∧
    (∫ U,(blockHeatBath N b (renyiSlab m) (centeredOriginalScore b 0) U)^2
        ∂wilsonMeasure N Box b)≤
      ∫ U,(applyHeatBaths b bs (centeredOriginalScore b 0) U)^2 ∂wilsonMeasure N Box b := by
  have hf : Continuous (centeredOriginalScore (N:=N) (S:=S) b (0:ZMod p)) :=
    (continuous_originalSlabScore (N:=N) (S:=S) (p:=p) 0).sub continuous_const
  have h := shifted_block_covariance_le (N:=N) (L:=Box) b ((2*m:ℕ):ZMod p)
    (renyiSlab m) (renyiSlab_plaquetteSeparated hp hm) hf
    (fun U V hUV => by unfold centeredOriginalScore; rw [originalSlabScore_zero_supported hp hm U V hUV])
    bs hbs
  simpa only [originalScoreCovariance,centeredOriginalScore,originalSlabScore_shift,zero_add] using h

omit [NeZero p] in
/-- The actual long-time quantity is bounded by the L² size after any
finite collection of genuine slab heat-bath updates. -/
theorem originalScoreK_heatBath_bound {m : ℕ} (hp : p=4*m) (hm : 2≤m)
    (b : ℝ) (bs : List (Finset (Link4D Box))) (hbs : ∀ C∈bs,C⊆renyiSlab m) :
    (p:ℝ)*Real.sqrt (originalScoreCovariance (N:=N) (S:=S) b ((2*m:ℕ):ZMod p))≤
      (p:ℝ)*Real.sqrt (∫ U,(applyHeatBaths b bs (centeredOriginalScore b 0) U)^2
        ∂wilsonMeasure N Box b) := by
  have h := originalScoreCovariance_heatBath_bound (N:=N) (S:=S) hp hm b bs hbs
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((le_abs_self _).trans (h.1.trans h.2)))
    (by positivity)

section TwoPeriods

variable [NeZero (2*p)] [∀ i,NeZero ((Fin.cons (2*p) S : Fin 4→ℕ) i)]

/-- Log reciprocal purity of the two genuine Wilson boxes, with the same
spatial periods and time sides p and 2p. -/
def actualWilsonLogPurity (b : ℝ) : ℝ :=
  2*Real.log (partitionFunction N Box b) - Real.log (partitionFunction N (Fin.cons (2*p) S) b)

theorem actualWilsonLogPurity_eq {b : ℝ} (hb : 0≤b) :
    actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b = logPurity (transfer N S hb) p := by
  unfold actualWilsonLogPurity logPurity
  rw [Z_eq N S hb p,Z_eq N S hb (2*p)]

/-- Exact coupling derivative of the genuine two-period log-purity ratio.
The physical insertion identities are derived, not supplied as inputs. -/
theorem actualWilsonLogPurity_hasDerivAt {b : ℝ} (hb : 0<b) (hp : 1<p) :
    HasDerivAt (actualWilsonLogPurity (N:=N) (S:=S) (p:=p))
      (insertionContrast (transfer N S hb.le) p (insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore)) b := by
  let T := transfer N S hb.le
  let A := insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore
  have hp' : 1<2*p := by omega
  have hm := originalSlabScore_mean_eq (N:=N) (S:=S) hb hp
  have hm' := originalSlabScore_mean_eq (N:=N) (S:=S) (p:=2*p) hb hp'
  have hpZ : partitionFunction N Box b=T.Z p := (Z_eq N S hb.le p).symm
  have hqZ : partitionFunction N (Fin.cons (2*p) S) b=T.Z (2*p) := (Z_eq N S hb.le (2*p)).symm
  have hM : (∫ U,-wilsonAction 1 U ∂wilsonMeasure N Box b)=(p:ℝ)*(T.mean p 1 A).re := by
    rw [integral_wilsonAction_eq_period_score]
    rw [hm,Complex.ofReal_re]
  have hM' : (∫ U,-wilsonAction 1 U ∂wilsonMeasure N (Fin.cons (2*p) S) b)=
      2*(p:ℝ)*(T.mean (2*p) 1 A).re := by
    rw [integral_wilsonAction_eq_period_score,hm',Complex.ofReal_re,Nat.cast_mul]
    norm_num
  have dP := wilsonPartition_derivative N Box b
  have dQ := wilsonPartition_derivative N (Fin.cons (2*p) S) b
  rw [hM,hpZ] at dP
  rw [hM',hqZ] at dQ
  exact logPartition_derivative_of_trace_rates T (by omega) A _ _ b hpZ hqZ dP dQ

/-- The actual all-positive-coupling covariance bound on the genuine
log-purity derivative. The intermediate spectral variance is retained
in the first inequality. -/
theorem wilson_renyi_covariance_bound {b : ℝ} (hb : 0<b) (j : Fin p)
    (hj : 0<j.val) (hj' : j.val+1<p) :
    let T := transfer N S hb.le
    let A := insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore
    let α := actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b
    let K := (p:ℝ)*Real.sqrt (originalScoreCovariance (N:=N) (S:=S) b (ZMod.finEquiv p j))
    |deriv (actualWilsonLogPurity (N:=N) (S:=S) (p:=p)) b|≤
      2*Real.sqrt (Real.exp (α/2)-1)*Real.sqrt (scoreVariance T p A) ∧
    2*Real.sqrt (Real.exp (α/2)-1)*Real.sqrt (scoreVariance T p A)≤
      2*Real.sqrt (Real.exp (α/2)-1)*K := by
  intro T A α K
  have h := logPurity_insertionContrast_bounds T (p:=p) (n:=j.val-1) (by omega) A
  have hCov := originalScoreCovariance_eq_thermal (N:=N) (S:=S) hb j hj hj'
  change T.covariance p 1 (j.val-1) A = _ at hCov
  rw [hCov,Complex.ofReal_re] at h
  rw [show α=logPurity T p from actualWilsonLogPurity_eq (N:=N) (S:=S) (p:=p) hb.le,
    (actualWilsonLogPurity_hasDerivAt (N:=N) (S:=S) (p:=p) hb (by omega)).deriv]
  exact h

/-- At a strictly positive actual log purity, the genuine angle rate is
bounded by the true long-time Wilson energy covariance. -/
theorem wilson_renyi_angle_derivative_bound {b : ℝ} (hb : 0<b) (j : Fin p)
    (hj : 0<j.val) (hj' : j.val+1<p)
    (hpos : 0<actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b) :
    |deriv (fun t=>angle (actualWilsonLogPurity (N:=N) (S:=S) (p:=p) t)) b|≤
      (p:ℝ)*Real.sqrt (originalScoreCovariance (N:=N) (S:=S) b (ZMod.finEquiv p j)) := by
  have h := wilson_renyi_covariance_bound (N:=N) (S:=S) hb j hj hj'
  have hd := actualWilsonLogPurity_hasDerivAt (N:=N) (S:=S) (p:=p) hb (by omega)
  have hh := h.1.trans h.2
  rw [hd.deriv] at hh
  have hr := angle_rate_bound hd hpos hh
  rw [show (fun t=>angle (actualWilsonLogPurity (N:=N) (S:=S) (p:=p) t)) =
    angle∘actualWilsonLogPurity from rfl,hr.1.deriv]
  exact hr.2

/-- The total Lean derivative bound is also valid at zero log purity.
At such a point the nonnegative angle has a local minimum. This statement
does not assert differentiability at a zero of log purity. -/
theorem wilson_renyi_angle_deriv_bound_all {b : ℝ} (hb : 0<b) (j : Fin p)
    (hj : 0<j.val) (hj' : j.val+1<p) :
    |deriv (fun t=>angle (actualWilsonLogPurity (N:=N) (S:=S) (p:=p) t)) b|≤
      (p:ℝ)*Real.sqrt (originalScoreCovariance (N:=N) (S:=S) b (ZMod.finEquiv p j)) := by
  by_cases ha : 0<actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b
  · exact wilson_renyi_angle_derivative_bound hb j hj hj' ha
  have hn : 0≤actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b :=
    (actualWilsonLogPurity_eq (N:=N) (S:=S) (p:=p) hb.le).symm ▸ logPurity_nonneg (transfer N S hb.le) (by omega : 0<p)
  have hzero : actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b=0 := le_antisymm (le_of_not_gt ha) hn
  have hmin : IsLocalMin (fun t=>angle (actualWilsonLogPurity (N:=N) (S:=S) (p:=p) t)) b := by
    apply IsMinOn.isLocalMin (s:=Set.univ) _ (by simp)
    intro x _
    change angle (actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b) ≤ angle (actualWilsonLogPurity (N:=N) (S:=S) (p:=p) x)
    rw [hzero]
    simp only [angle,zero_div,Real.exp_zero,sub_self,Real.sqrt_zero,Real.arctan_zero,mul_zero]
    exact mul_nonneg (by norm_num) (by rw [← Real.arctan_zero]; exact Real.arctan_mono (Real.sqrt_nonneg _))
  rw [hmin.deriv_eq_zero,abs_zero]
  positivity

/-- At the actual opposite time slice of a period divisible by four,
the angular derivative is bounded by the norm after any sequence of
heat-bath updates supported inside the separated slab. -/
theorem wilson_renyi_halfPeriod_heatBath_bound {m : ℕ} (hp : p=4*m) (hm : 2≤m)
    {b : ℝ} (hb : 0<b) (bs : List (Finset (Link4D Box))) (hbs : ∀ C∈bs,C⊆renyiSlab m) :
    |deriv (fun t=>angle (actualWilsonLogPurity (N:=N) (S:=S) (p:=p) t)) b|≤
      (p:ℝ)*Real.sqrt (∫ U,(applyHeatBaths b bs (centeredOriginalScore b 0) U)^2
        ∂wilsonMeasure N Box b) := by
  let j : Fin p := ⟨2*m,by omega⟩
  have hv : (ZMod.finEquiv p j).val=j.val := by
    cases p with
    | zero => exact Fin.elim0 j
    | succ n => rfl
  have hj : ZMod.finEquiv p j=((2*m:ℕ):ZMod p) := by
    apply ZMod.val_injective p
    rw [hv,ZMod.val_natCast_of_lt (by omega : 2*m<p)]
  have h := wilson_renyi_angle_deriv_bound_all (N:=N) (S:=S) hb j
    (by dsimp [j]; omega) (by dsimp [j]; omega)
  rw [hj] at h
  exact h.trans (originalScoreK_heatBath_bound hp hm b bs hbs)

end TwoPeriods

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle

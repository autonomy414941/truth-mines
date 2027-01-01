module

public import TruthMines.Results.YangMills4DMassGap.HighMomentKernelPowers
public import TruthMines.Results.YangMills4DMassGap.HighMomentContrast

/-! # Exact even trace on a closed physical L² subspace

The trace is computed on the actual Hilbert basis, not on a finite matrix
surrogate. Parseval is applied to the continuous conjugate kernel rows,
and Dini's theorem passes the entire finite-sum net through the finite
measure integral (also when the basis index is not given as countable).
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.YangMills4DMassGap.HighMoment

open TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]


/-- Actual conjugate kernel row, the Riesz representer of point evaluation of
the continuous integral operator. -/
def kernelRow (K : C(X×X,ℂ)) (x : X) : (Lp ℂ (2:ℝ≥0∞) μ) :=
  ContinuousMap.toLp 2 μ ℂ ⟨fun y=>star (K (x,y)),by fun_prop⟩

omit [SecondCountableTopology X] in
theorem kernelRow_continuous (K : C(X×X,ℂ)) : Continuous (kernelRow μ K) := by
  apply (ContinuousMap.toLp 2 μ ℂ).continuous.comp
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : X×X=>star (K z))
  fun_prop

omit [SecondCountableTopology X] in
theorem kernelRow_inner (K : C(X×X,ℂ)) (x : X) (f : (Lp ℂ (2:ℝ≥0∞) μ)) :
    ⟪kernelRow μ K x,f⟫_ℂ=kernelToContinuous μ K f x := by
  rw [kernelToContinuous_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) μ (𝕜:=ℂ)
    (⟨fun y=>star (K (x,y)),by fun_prop⟩ : C(X,ℂ))] with y hy
  change kernelRow μ K x y=star (K (x,y)) at hy
  rw [hy,RCLike.inner_apply]
  simp [mul_comm]

omit [SecondCountableTopology X] in
private theorem norm_toLp_sq (f : C(X,ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ f‖^2=∫ x,‖f x‖^2 ∂μ := by
  let v := ContinuousMap.toLp 2 μ ℂ f
  have h := L2.integrable_inner (𝕜:=ℂ) v v
  rw [norm_sq_eq_re_inner (𝕜:=ℂ), L2.inner_def,← integral_re h]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) μ (𝕜:=ℂ) f] with x hx
  change v x=f x at hx
  rw [hx,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re]

omit [SecondCountableTopology X] in
theorem kernelRow_norm_sq (K : C(X×X,ℂ)) (x : X) :
    ‖kernelRow μ K x‖^2=∫ y,‖K (x,y)‖^2 ∂μ := by
  unfold kernelRow
  rw [norm_toLp_sq]
  simp

variable (G : Submodule ℂ (Lp ℂ (2:ℝ≥0∞) μ)) [CompleteSpace G]

/-- The literal kernel action on the physical Hilbert space. This is a
pointwise operator representation, not a trace or moment bound. -/
def Represents (A : G→L[ℂ]G) (K : C(X×X,ℂ)) : Prop :=
  ∀ f : G,(A f:(Lp ℂ (2:ℝ≥0∞) μ))=kernelToL2 μ K (f:(Lp ℂ (2:ℝ≥0∞) μ))

/-- The conjugate rows lie in the physical input space, as for gauge
invariant kernels; on the full L² space this is automatic. -/
def RowsIn (K : C(X×X,ℂ)) : Prop := ∀ x,kernelRow μ K x∈G

omit [SecondCountableTopology X] [CompleteSpace ↥G] in
private theorem row_parseval {ι : Type*} (b : HilbertBasis ι ℂ G)
    (K : C(X×X,ℂ)) (hrow : RowsIn μ G K) (x : X) :
    HasSum (fun i=>‖kernelToContinuous μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ)) x‖^2) (‖kernelRow μ K x‖^2) := by
  let v : G := ⟨kernelRow μ K x,hrow x⟩
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v v)
  have h' : HasSum (fun i=>‖kernelToContinuous μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ)) x‖^2)
      (Complex.reCLM ⟪v,v⟫_ℂ) := by
    refine h.congr_fun fun i=>?_
    rw [Complex.reCLM_apply,← inner_conj_symm (b i) v]
    change ‖kernelToContinuous μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ)) x‖^2 =
      RCLike.re (⟪v,b i⟫_ℂ * (starRingEnd ℂ) ⟪v,b i⟫_ℂ)
    have he : ⟪v,b i⟫_ℂ=kernelToContinuous μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ)) x := by
      rw [G.coe_inner,show (v:(Lp ℂ (2:ℝ≥0∞) μ))=kernelRow μ K x from rfl,kernelRow_inner]
    rw [he,RCLike.re_eq_norm_of_mul_conj,norm_mul,RCLike.norm_conj,sq]
  have hv : Complex.reCLM ⟪v,v⟫_ℂ=‖kernelRow μ K x‖^2 := by
    change RCLike.re ⟪v,v⟫_ℂ=_
    rw [inner_self_eq_norm_sq]
    rfl
  rw [hv] at h'
  exact h'

/-- Exact Hilbert--Schmidt trace identity for the actual integral operator.
The diagonal is the squared norm of each basis image; all sums converge. -/
omit [CompleteSpace ↥G] in
theorem kernel_hasSum_hilbertSchmidt {ι : Type*} (b : HilbertBasis ι ℂ G)
    (A : G→L[ℂ]G) (K : C(X×X,ℂ))
    (hA : Represents μ G A K) (hrows : RowsIn μ G K) :
    HasSum (fun i=>‖A (b i)‖^2) (∫ x,∫ y,‖K (x,y)‖^2 ∂μ ∂μ) := by
  classical
  let q (i : ι) : C(X,ℝ) :=
    ⟨fun x=>‖kernelToContinuous μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ)) x‖^2,
      (kernelToContinuous μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ))).continuous.norm.pow 2⟩
  let F (s : Finset ι) : C(X,ℝ) := ∑ i∈s,q i
  let f : C(X,ℝ) := ⟨fun x=>‖kernelRow μ K x‖^2,(kernelRow_continuous μ K).norm.pow 2⟩
  have hm : Monotone F := by
    intro s t hst x
    change (∑ i∈s,q i) x≤ (∑ i∈t,q i) x
    simp only [ContinuousMap.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun i _ _=>sq_nonneg _)
  have ht : Tendsto F atTop (𝓝 f) :=
    ContinuousMap.tendsto_of_monotone_of_pointwise hm fun x=>by
      have hx := row_parseval μ G b K hrows x
      change Tendsto (fun s : Finset ι=>∑ i∈s,q i x) atTop (𝓝 (f x)) at hx
      simpa only [F,ContinuousMap.sum_apply] using hx
  have h := (continuous_cintegral (F:=ℝ) μ).continuousAt.tendsto.comp ht
  have hi (i : ι) : ‖A (b i)‖^2=∫ x,q i x ∂μ := by
    change ‖(A (b i):(Lp ℂ (2:ℝ≥0∞) μ))‖^2=_
    rw [hA,show kernelToL2 μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ))=ContinuousMap.toLp 2 μ ℂ
      (kernelToContinuous μ K (b i:(Lp ℂ (2:ℝ≥0∞) μ))) from rfl,norm_toLp_sq]
    rfl
  change Tendsto (fun s : Finset ι=>∫ x,F s x ∂μ) atTop (𝓝 (∫ x,f x ∂μ)) at h
  have he (s : Finset ι) : (∫ x,F s x ∂μ)=∑ i∈s,‖A (b i)‖^2 := by
    simp only [F,ContinuousMap.sum_apply,hi]
    rw [integral_finsetSum]
    exact fun i _ => (q i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [he] at h
  change Tendsto (fun s : Finset ι=>∑ i∈s,‖A (b i)‖^2) atTop (𝓝 _) at h
  have hf : (∫ x,f x ∂μ)=(∫ x,∫ y,‖K (x,y)‖^2 ∂μ ∂μ) :=
    integral_congr_ae (Eventually.of_forall fun x=>kernelRow_norm_sq μ K x)
  rw [← hf]
  exact h

variable [T2Space X] [μ.WeaklyRegular]

omit [CompleteSpace ↥G] in
theorem represents_power (A : G→L[ℂ]G) (K : C(X×X,ℂ))
    (hA : Represents μ G A K) (n : ℕ) :
    Represents μ G (A^(n+1)) (kernelPower μ K n) := by
  intro f
  rw [kernelToL2_power]
  induction n generalizing f with
  | zero => simpa using hA f
  | succ n ih =>
    rw [pow_succ' A,pow_succ' (kernelToL2 μ K),mul_apply_eq_comp,mul_apply_eq_comp,
      hA,ih]

/-- Equation (13) on the physical Hilbert space. Only pointwise domination
of signed slab kernels is used. The even trace is the convergent positive
diagonal of the actual self-adjoint operator power. -/
theorem even_kernel_trace_bound (T : ThermalTransfer G) (w n : ℕ) (hw : 0<w)
    (J : G→L[ℂ]G) (hJ : IsSelfAdjoint J) (K L : C(X×X,ℂ))
    (hK : Represents μ G (T.op^w) K) (hL : Represents μ G J L)
    (hrowsK : RowsIn μ G (kernelPower μ K n))
    (hrowsL : RowsIn μ G (kernelPower μ L n))
    (R : ℝ) (hR : 0≤R) (hn : NonnegativeKernel K)
    (hdom : ∀ z,‖L z‖≤R*(K z).re) :
    Summable (fun i=>‖(J^(n+1)) (T.basis i)‖^2) ∧
      (∑' i,‖(J^(n+1)) (T.basis i)‖^2)≤R^(2*(n+1))*T.Z (w*(2*(n+1))) ∧
      HasSum (fun i=>(⟪T.basis i,((operatorAbsolute J)^(2*(n+1))) (T.basis i)⟫_ℂ).re)
        (∑' i,‖(J^(n+1)) (T.basis i)‖^2) := by
  have hLsum := kernel_hasSum_hilbertSchmidt μ G T.basis (J^(n+1)) (kernelPower μ L n)
    (represents_power μ G J L hL n) hrowsL
  have hKsum := kernel_hasSum_hilbertSchmidt μ G T.basis ((T.op^w)^(n+1)) (kernelPower μ K n)
    (represents_power μ G (T.op^w) K hK n) hrowsK
  have he (i : T.Index) : ‖((T.op^w)^(n+1)) (T.basis i)‖^2 =
      T.value i^(w*(2*(n+1))) := by
    rw [← pow_mul,T.op_pow_basis,norm_smul,T.basis.orthonormal.1 i,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (T.nonneg i) _),
      ← pow_mul,show w*(n+1)*2=w*(2*(n+1)) by ring]
  have hZ : T.Z (w*(2*(n+1)))=∫ x,∫ y,‖kernelPower μ K n (x,y)‖^2 ∂μ ∂μ :=
    ((T.powers _ (by positivity)).unique (hKsum.congr_fun fun i=>(he i).symm))
  refine ⟨hLsum.summable, ?_, ?_⟩
  · rw [hLsum.tsum_eq,hZ,← integral_const_mul]
    have hN := kernelPower_nonnegative μ hn n
    apply integral_mono
    · rw [show (fun x=>∫ y,‖kernelPower μ L n (x,y)‖^2 ∂μ) =
        fun x=>‖kernelRow μ (kernelPower μ L n) x‖^2 by
          funext x; rw [kernelRow_norm_sq]]
      exact ((kernelRow_continuous μ _).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · rw [show (fun x=> R^(2*(n+1))*(∫ y,‖kernelPower μ K n (x,y)‖^2 ∂μ)) =
          fun x=>R^(2*(n+1))*‖kernelRow μ (kernelPower μ K n) x‖^2 by
          funext x; rw [kernelRow_norm_sq]]
      exact (continuous_const.mul ((kernelRow_continuous μ _).norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro x
      change (∫ y,‖kernelPower μ L n (x,y)‖^2 ∂μ) ≤ R^(2*(n+1))*(∫ y,‖kernelPower μ K n (x,y)‖^2 ∂μ)
      rw [← integral_const_mul]
      apply integral_mono
        ((show Continuous (fun y=>‖kernelPower μ L n (x,y)‖^2) by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((show Continuous (fun y=>R^(2*(n+1))*‖kernelPower μ K n (x,y)‖^2) by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      intro y
      have hh := pow_le_pow_left₀ (norm_nonneg _) (kernelPower_dominated μ L K R hR hn hdom n (x,y)) 2
      have hreal : ‖kernelPower μ K n (x,y)‖=(kernelPower μ K n (x,y)).re := by
        nth_rw 1 [(hN (x,y)).1]
        rw [Complex.norm_real,Real.norm_of_nonneg (hN (x,y)).2]
      simpa only [hreal,mul_pow,← pow_mul,show (n+1)*2=2*(n+1) by ring] using hh
  · refine hLsum.summable.hasSum.congr_fun fun i=>?_
    rw [abs_even_power J hJ,even_inner_eq J hJ (n+1),← Complex.ofReal_pow,Complex.ofReal_re]

end
end TruthMines.Results.YangMills4DMassGap.HighMoment


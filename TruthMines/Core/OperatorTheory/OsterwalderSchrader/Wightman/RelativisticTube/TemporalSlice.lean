module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.ForwardTube

/-! Exact equality of the native positive-time cutoff with the actual
full Fourier--Laplace multiplier on compact absolute frequency
packets. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory
open scoped Topology BigOperators ContDiff SchwartzMap FourierTransform InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

/-- Physical positive consecutive time translations in the genuine
absolute flattened tuple. -/
def temporalLift (k : ℕ) : TemporalMomentum k→L[ℝ]Flat (k+1) :=
  (flat (k+1)).toContinuousLinearMap.comp
    ((-absoluteTimeLift k).comp (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap)

theorem temporalLift_shift (k : ℕ) (a : TemporalMomentum k) (f : Test (k+1)) :
    flatShift (temporalLift k) a f=jointTemporalShift k a f := by
  simp [flatShift,temporalLift,jointTemporalShift]

private theorem timeLift_component (k : ℕ) (a : TemporalMomentum k) (j : Fin (k+1)) :
    (-(absoluteTimeLift k ((EuclideanSpace.equiv (Fin k) ℝ) a)) j) =
      spacetimePoint (∑ i∈Finset.univ.filter (fun i : Fin k=>i.val<j.val),a i) 0 := by
  ext μ
  refine Fin.cases ?_ (fun s=>?_) μ
  · simp [absoluteTimeLift,absoluteGapLift,Fin.partialSum,List.sum_take_ofFn]
  · simp [absoluteTimeLift,absoluteGapLift,spacetimePoint]

theorem temporalLift_adjoint (k : ℕ) (p : Flat (k+1)) (i : Fin k) :
    (temporalLift k).adjoint p i=suffixMomentumAfter (k+1) (i.val+1) p 0 := by
  let v : TemporalMomentum k :=
    WithLp.toLp 2 (fun j=>suffixMomentumAfter (k+1) (j.val+1) p 0)
  have he : (temporalLift k).adjoint p=v := by
    apply ext_inner_right ℝ
    intro a
    calc
      _ = inner ℝ p (temporalLift k a) := (temporalLift k).adjoint_inner_left a p
      _ = ∑ j : Fin (k+1),inner ℝ ((flat (k+1)).symm p j)
          ((-(absoluteTimeLift k ((EuclideanSpace.equiv (Fin k) ℝ) a))) j) := by
        rw [show temporalLift k a=flat (k+1) (-(absoluteTimeLift k ((EuclideanSpace.equiv (Fin k) ℝ) a))) from rfl,
          ← (flat (k+1)).apply_symm_apply p,flat_inner_sum]
        simp
      _ = ∑ j : Fin (k+1), (∑ i∈Finset.univ.filter (fun i : Fin k=>i.val<j.val),a i)*
          ((flat (k+1)).symm p j) 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show ((-(absoluteTimeLift k ((EuclideanSpace.equiv (Fin k) ℝ) a))) j)=
            -(absoluteTimeLift k ((EuclideanSpace.equiv (Fin k) ℝ) a) j) from rfl,
          timeLift_component,spatial_inner_split]
        simp [mul_comm]
      _ = ∑ i : Fin k,a i * suffixMomentumAfter (k+1) (i.val+1) p 0 := by
        simp only [Finset.sum_filter,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [suffixMomentumAfter]
        simp only [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_filter,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i.val<j.val <;> simp [h,show i.val+1≤j.val ↔ i.val<j.val by omega]
      _ = inner ℝ v a := by
        rw [PiLp.inner_apply]
        rfl
  rw [he]

/-- The exact negative temporal energy exponent induced by the
canonical positive imaginary-time regulator. -/
def temporalPhase (k : ℕ) (s : Fin k→ℝ) : Flat (k+1)→L[ℝ]ℂ :=
  (-(transportMultiplier (jointTimeLift k s))).comp (temporalLift k).adjoint

theorem temporalPhase_apply (k : ℕ) (s : Fin k→ℝ) (p : Flat (k+1)) :
    temporalPhase k s p =
      ((-(2*Real.pi)*(∑ i : Fin k,s i*suffixMomentumAfter (k+1) (i.val+1) p 0):ℝ):ℂ) := by
  simp only [temporalPhase,ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
    transportMultiplier_apply,←Complex.ofReal_neg,neg_neg]
  congr 1
  rw [PiLp.inner_apply,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [jointTimeLift_apply,temporalLift_adjoint,mul_assoc,mul_comm,mul_left_comm]

/-- A pure imaginary-time physical vector is contained in the full
forward tube for every independent positive time height. -/
def heightGaps (k : ℕ) (s : Fin k→ℝ) : ComplexGaps k :=
  fun i=>Fin.cons (Complex.I*(s i:ℂ)) (fun _ : Fin 3=>0)

theorem complexPhase_height (k : ℕ) (s : Fin k→ℝ) (p : Flat (k+1)) :
    complexPhase k (heightGaps k s) p=temporalPhase k s p := by
  rw [temporalPhase_apply,complexPhase_apply,phaseValue]
  simp only [heightGaps,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_zero,Finset.sum_const_zero,add_zero]
  push_cast
  simp only [mul_left_comm _ Complex.I,←Finset.mul_sum]
  ring_nf
  rw [Complex.I_sq]
  simp only [mul_comm]
  ring

/-- The native absolute pairing at a fixed positive height equals
tempered Fourier boundary evaluation on the genuine compact packet
multiplied by the temporal damping exponential. -/
theorem native_cutoff_compact_packet {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (k : ℕ) {s : Fin k→ℝ} (hs : ∀ i,0<s i)
    (G : 𝓢(Flat (k+1),ℂ)) (hG : HasCompactSupport (G:Flat (k+1)→ℂ)) :
    absolutePair T k s (unflattenTest (k+1) (𝓕 G))=
      flatMomentumDistribution U (k+1) (compactExp G hG (temporalPhase k s) 1) := by
  let L := temporalLift k
  obtain ⟨g,hg,_,hg1⟩ := exists_schwartz_one_on_compact
    (hG.image L.adjoint.continuous) isOpen_univ (subset_univ _)
  have hgG : adjointMultiplier L g G=G := by
    ext p
    rw [adjointMultiplier_apply]
    by_cases hp : p∈tsupport (G:Flat (k+1)→ℂ)
    · rw [hg1 _ (mem_image_of_mem _ hp),one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have hR : adjointMultiplier L (compactExp g hg (transportMultiplier (jointTimeLift k s)) (-1)) G=
      compactExp G hG (temporalPhase k s) 1 := by
    ext p
    rw [adjointMultiplier_apply]
    change (g (L.adjoint p)*Complex.exp ((-1:ℝ) • transportMultiplier (jointTimeLift k s) (L.adjoint p)))*G p=
      G p*Complex.exp ((1:ℝ) • temporalPhase k s p)
    rw [neg_one_smul,one_smul]
    by_cases hp : p∈tsupport (G:Flat (k+1)→ℂ)
    · rw [hg1 _ (mem_image_of_mem _ hp),one_mul,mul_comm]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have h := (hU.joint k (unflattenTest (k+1) (𝓕 G))).laplace s hs g hg
  simp_rw [←temporalLift_shift] at h
  change (∫ a : TemporalMomentum k,absolutePair T k s (flatShift L a (unflattenTest (k+1) (𝓕 G)))*(𝓕 g) a)=
    ∫ a : TemporalMomentum k,U (k+1) (flatShift L a (unflattenTest (k+1) (𝓕 G)))*
      (𝓕 (compactExp g hg (transportMultiplier (jointTimeLift k s)) (-1))) a at h
  rw [actual_cutoff_shift_multiplier T k hs L G g,
    actual_boundary_shift_multiplier hU k L G _,hgG,hR] at h
  exact h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

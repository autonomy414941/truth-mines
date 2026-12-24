module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.FourierMultiplier
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticSpectrum
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Genuine flattened absolute momentum support from all of the actual
smeared suffix spectral conditions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Complex FourierTransform Function
open scoped Topology SchwartzMap FourierTransform InnerProductSpace ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

/-- A compact subset of an open set has an actual compact Schwartz
multiplier supported in the open set and equal to one on the subset. -/
theorem exists_schwartz_one_on_compact {K O : Set A} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K⊆O) :
    ∃ g : 𝓢(A,ℂ),HasCompactSupport (g:A→ℂ) ∧ tsupport (g:A→ℂ)⊆O ∧
      ∀ x∈K,g x=1 := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:A)
  let U := O ∩ Metric.ball (0:A) R
  have hU : IsOpen U := hO.inter Metric.isOpen_ball
  have hKU : K⊆U := subset_inter hKO hR
  obtain ⟨V,hVo,hKV,hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.2 hKU)
  obtain ⟨f,hf,hf01,hfs,hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    hVo hK.isClosed hKV
  let g : A→ℂ := fun x=>(f x:ℂ)
  have hgC : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hgs : support g=V := by
    ext x
    change ((f x : ℂ) ≠ 0) ↔ x∈V
    exact (not_congr Complex.ofReal_eq_zero).trans (Set.ext_iff.mp hfs x)
  have hgt : tsupport g=closure V := by rw [tsupport,hgs]
  have hg : HasCompactSupport g := by
    change IsCompact (tsupport g)
    rw [hgt]
    exact (isCompact_closedBall (0:A) R).of_isClosed_subset isClosed_closure
      (hVU.trans (inter_subset_right.trans Metric.ball_subset_closedBall))
  refine ⟨hg.toSchwartzMap hgC,?_,?_,?_⟩
  · exact hg
  · exact hgt.trans_le (hVU.trans inter_subset_left)
  · intro x hx
    change (f x:ℂ)=1
    simp [(hf1 x).mp hx]

private theorem boundary_shift_nonzero {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) {n : ℕ} (hn : 0<n)
    (L : A→L[ℝ]Flat n) (G : 𝓢(Flat n,ℂ)) (g : 𝓢(A,ℂ)) :
    (∫ a : A,U n (flatShift L a (unflattenTest n (𝓕 G)))*(𝓕 g) a)=
      (𝓕 (flatWightman U n)) (adjointMultiplier L g G) := by
  cases n with
  | zero => omega
  | succ k => exact actual_boundary_shift_multiplier hU k L G g

/-- The actual flattened absolute Fourier distribution. -/
def flatMomentumDistribution (U : DistributionFamily) (n : ℕ) : 𝓢'(Flat n,ℂ) :=
  𝓕 (flatWightman U n)

/-- From vanishing of the translated coefficients on any open momentum
set, deduce the full Fourier distribution's vanishing on its adjoint
preimage. No tensor-product restriction on the full absolute test. -/
theorem flat_fourier_vanishing_of_translated {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) {n : ℕ} (hn : 0<n)
    (L : A→L[ℝ]Flat n) (O : Set A) (hO : IsOpen O)
    (hV : ∀ (G : 𝓢(Flat n,ℂ)) (g : 𝓢(A,ℂ)),tsupport (g:A→ℂ)⊆O →
      (∫ a : A,U n (flatShift L a (unflattenTest n (𝓕 G)))*(𝓕 g) a)=0) :
    Distribution.IsVanishingOn (flatMomentumDistribution U n) (L.adjoint ⁻¹' O) := by
  intro G hG
  apply continuous_zero_on_of_compact (flatMomentumDistribution U n)
    (flatMomentumDistribution U n).continuous (L.adjoint ⁻¹' O) _ G hG
  intro G hGc hGs
  let K := L.adjoint '' tsupport (G:Flat n→ℂ)
  have hK : IsCompact K := hGc.image L.adjoint.continuous
  have hKO : K⊆O := by rintro _ ⟨p,hp,rfl⟩; exact hGs hp
  obtain ⟨g,hgc,hgs,h1⟩ := exists_schwartz_one_on_compact hK hO hKO
  have hM : adjointMultiplier L g G=G := by
    ext p
    rw [adjointMultiplier_apply]
    by_cases hp : p∈tsupport (G:Flat n→ℂ)
    · rw [h1 _ ⟨p,hp,rfl⟩,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp,mul_zero]
  rw [flatMomentumDistribution,←hM,←boundary_shift_nonzero hU hn L G g]
  exact hV G g hgs

/-- The actual four-vector displacement of all last n slots. -/
def absoluteSuffixLift (m n : ℕ) : Euclidean4→L[ℝ]AbsoluteTuple (m+n) :=
  ({toFun := fun a=>Fin.append (0:Fin m→Euclidean4) (fun _ : Fin n=>a)
    map_add' := by
      intro a b
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp
    map_smul' := by
      intro r a
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp} :
    Euclidean4→ₗ[ℝ]AbsoluteTuple (m+n)).toContinuousLinearMap

def suffixLift (m n : ℕ) : Euclidean4→L[ℝ]Flat (m+n) :=
  (flat (m+n)).toContinuousLinearMap.comp (absoluteSuffixLift m n)

/-- Suffix momentum, the adjoint of the actual suffix translation. -/
def suffixMomentum (m n : ℕ) : Flat (m+n)→L[ℝ]Euclidean4 :=
  (suffixLift m n).adjoint

theorem flatShift_suffix (m n : ℕ) (a : Euclidean4) (f : Test (m+n)) :
    flatShift (suffixLift m n) a f=suffixTranslation m n a f := by
  simp only [flatShift,suffixLift,suffixTranslation,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem forwardCone_closed : IsClosed forwardCone := by
  have hm : Continuous minkowskiSq := by unfold minkowskiSq; fun_prop
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_le continuous_const hm)

/-- Exact Fourier distribution support in each individual genuine
Minkowski suffix cone. All compact and noncompact Schwartz tests are
covered, not just tensorized projections. -/
theorem flat_fourier_suffix_vanishing {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (m n : ℕ) (hn : 0<m+n) :
    Distribution.IsVanishingOn (flatMomentumDistribution U (m+n))
      (suffixMomentum m n ⁻¹' forwardConeᶜ) := by
  apply flat_fourier_vanishing_of_translated hU hn (suffixLift m n) _
    forwardCone_closed.isOpen_compl
  intro G g hg
  simp_rw [flatShift_suffix]
  exact hSpec m n (unflattenTest (m+n) (𝓕 G)) g hg

/-- The all-slot translation and its adjoint total momentum. -/
def totalLift (n : ℕ) : Euclidean4→L[ℝ]Flat n :=
  (flat n).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin n=>ContinuousLinearMap.id ℝ Euclidean4)

def totalMomentum (n : ℕ) : Flat n→L[ℝ]Euclidean4 :=
  (totalLift n).adjoint

theorem flatShift_total (n : ℕ) (a : Euclidean4) (f : Test n) :
    flatShift (totalLift n) a f=actTest (Poincare.translate a) n f := by
  ext x
  rw [actTest_apply]
  simp [flatShift,totalLift,SchwartzMap.compSubConstCLM_apply,
    Poincare.inverse_apply,Poincare.translate,Lorentz.identity]
  apply congrArg (f : AbsoluteTuple n→ℂ)
  funext i
  rfl

/-- Genuine translation covariance forces total momentum support at
zero, even before making any relative-coordinate reduction. -/
theorem flat_fourier_total_vanishing {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n), U n (actTest g n f)=U n f)
    (n : ℕ) (hn : 0<n) :
    Distribution.IsVanishingOn (flatMomentumDistribution U n)
      (totalMomentum n ⁻¹' ({0}:Set Euclidean4)ᶜ) := by
  apply flat_fourier_vanishing_of_translated hU hn (totalLift n) _ isClosed_singleton.isOpen_compl
  intro G g hg
  simp_rw [flatShift_total,hCov]
  rw [integral_const_mul]
  have hI : (∫ a,(𝓕 g) a)=g 0 := by
    have he₀ : (𝓕⁻ (𝓕 g : 𝓢(Euclidean4,ℂ)) : 𝓢(Euclidean4,ℂ))=g := fourierInv_fourier_eq g
    have he := congrArg (fun f : 𝓢(Euclidean4,ℂ)=>f 0) he₀
    rw [SchwartzMap.fourierInv_coe] at he
    rw [Real.fourierInv_eq'] at he
    simpa using he
  rw [hI,image_eq_zero_of_notMem_tsupport (show (0:Euclidean4)∉tsupport (g:Euclidean4→ℂ) from
    fun h=>(hg h) rfl),mul_zero]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

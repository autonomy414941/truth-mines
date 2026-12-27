module

public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultHomotopy
public import TruthMines.Core.Geometry.Hodge.ComplexTori.LefschetzWedge
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The second-order obstruction for the PPAV theta-kernel bundle

The determinant trivialization and the scalar untwisting step use the actual kernel
frames and the two automorphy cocycles constructed in `ThetaKernelBundle`.
-/

@[expose] public section

namespace TruthMines.Results.WeakSemiregularityObstruction

open Complex Set Filter Bundle
open scoped BigOperators ContDiff Manifold Matrix Topology
open TruthMines.Core.Geometry.Hodge

noncomputable section

/-- The determinant of the central kernel transition is the ratio of the
holomorphic augmented-frame determinants. This is the actual determinant
trivialization, not merely the vanishing of the first Chern class. -/
theorem ppavTransitionMat_det_ratio (yi yj y : AbelianCover 3)
    (l : (ppavPeriodData 3).L₀)
    (hi : (ppavAugMatrix yi y).det ≠ 0) :
    (ppavTransitionMat yi yj l y).det =
      (ppavAugMatrix yj (y + l.val)).det / (ppavAugMatrix yi y).det := by
  let A := ppavAugMatrix yi y
  let B := ppavAugMatrix yj (y + l.val)
  let J := ppavJTilde10 l y
  let H := ppavJTilde6 l y
  let Q : Matrix (Fin 10) (Fin 10) ℂ := A.det⁻¹ • A.adjugate
  let T := ppavTransitionMat yi yj l y
  have hAQ : A * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hi,one_smul]
  let M := B * J * Q
  let N := Matrix.reindex ppavAugEquiv.symm ppavAugEquiv.symm M
  have htop : M.submatrix (fun r : Fin 6 => ppavAugEquiv (Sum.inl r)) id =
      H * ((1 : Matrix (Fin 10) (Fin 10) ℂ).submatrix
      (fun r : Fin 6 => ppavAugEquiv (Sum.inl r)) id) := by
    calc
      _ = (ppavG0 (ppavZCoord (y + l.val)) * J) * Q := by
        ext r s
        simp only [M,B,Matrix.submatrix_apply,id_eq,Matrix.mul_apply,ppavAugMatrix_inl]
      _ = (H * ppavG0 (ppavZCoord y)) * Q := by
        rw [ppavG0_intertwine]
      _ = H * ((A * Q).submatrix (fun r : Fin 6 => ppavAugEquiv (Sum.inl r)) id) := by
        rw [Matrix.mul_assoc]
        congr 1
        ext r s
        simp only [A,Matrix.submatrix_apply,id_eq,Matrix.mul_apply,ppavAugMatrix_inl]
      _ = _ := by rw [hAQ]
  have h11 : N.toBlocks₁₁ = H := by
    ext r s
    have h := congrArg (fun D : Matrix (Fin 6) (Fin 10) ℂ =>
      D r (ppavAugEquiv (Sum.inl s))) htop
    change M (ppavAugEquiv (Sum.inl r)) (ppavAugEquiv (Sum.inl s)) = H r s
    simpa only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq,Sum.inl.injEq,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
  have h12 : N.toBlocks₁₂ = 0 := by
    ext r s
    have h := congrArg (fun D : Matrix (Fin 6) (Fin 10) ℂ =>
      D r (ppavAugEquiv (Sum.inr s))) htop
    change M (ppavAugEquiv (Sum.inl r)) (ppavAugEquiv (Sum.inr s)) = 0
    simpa only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq,Sum.inl_ne_inr,ite_false,mul_zero,Finset.sum_const_zero] using h
  have h22 : N.toBlocks₂₂ = T := by
    ext b a
    change M (ppavAugEquiv (Sum.inr b)) (ppavAugEquiv (Sum.inr a)) = T b a
    simp only [M,B,Q,T,ppavTransitionMat,ppavLocalFrame,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,ppavAugMatrix_inr,A,J]
  have hdetN : N.det = H.det * T.det := by
    rw [← Matrix.fromBlocks_toBlocks N,h11,h12,h22,Matrix.det_fromBlocks_zero₁₂]
  have hdetM : B.det * J.det * Q.det = H.det * T.det := by
    rw [← hdetN]
    change B.det * J.det * Q.det = (Matrix.reindex ppavAugEquiv.symm ppavAugEquiv.symm M).det
    rw [Matrix.det_reindex_self]
    simp only [M,Matrix.det_mul]
  have hAQdet : A.det * Q.det = 1 := by
    simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det hAQ
  have hJdet : J.det = H.det := ppavJTilde10_det_eq_ppavJTilde6_det l y
  have hH : H.det ≠ 0 := by
    intro h
    have hc := congrArg Matrix.det (ppavJTilde6_add l (-l) y)
    rw [Matrix.det_mul,add_neg_cancel,ppavJTilde6_zero,Matrix.det_one] at hc
    change (ppavJTilde6 (-l) (y+l.val)).det * H.det = 1 at hc
    rw [h,mul_zero] at hc
    exact zero_ne_one hc
  rw [hJdet] at hdetM
  have ht : B.det * Q.det = T.det := by
    apply mul_left_cancel₀ hH
    calc
      _ = B.det * H.det * Q.det := by ring
      _ = _ := hdetM
  change T.det = B.det / A.det
  apply (eq_div_iff hi).2
  calc
    _ = B.det * Q.det * A.det := by rw [← ht]
    _ = B.det * (A.det * Q.det) := by ring
    _ = B.det := by rw [hAQdet,mul_one]

/-- The principal inverse fourth root, on the slit plane in particular. -/
def ppavInvFourthRoot (z : ℂ) : ℂ := Complex.exp (-Complex.log z / 4)

theorem ppavInvFourthRoot_ne_zero (z : ℂ) : ppavInvFourthRoot z ≠ 0 :=
  Complex.exp_ne_zero _

@[simp] theorem ppavInvFourthRoot_one : ppavInvFourthRoot 1 = 1 := by
  simp [ppavInvFourthRoot]

theorem ppavInvFourthRoot_pow {z : ℂ} (hz : z ≠ 0) : ppavInvFourthRoot z ^ 4 = z⁻¹ := by
  rw [ppavInvFourthRoot, ← Complex.exp_nat_mul]
  push_cast
  rw [show (4 : ℂ) * (-Complex.log z / 4) = -Complex.log z by ring]
  rw [Complex.exp_neg,Complex.exp_log hz]

theorem contDiffAt_ppavInvFourthRoot {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℂ ∞ ppavInvFourthRoot z := by
  unfold ppavInvFourthRoot
  exact Complex.contDiff_exp.contDiffAt.comp z ((Complex.contDiffAt_log hz).neg.div_const 4)

/-- Determinant-one normalization of an actual complex rank-four transition. -/
def ppavNormalizeTransition (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ppavInvFourthRoot A.det • A

theorem ppavNormalizeTransition_det {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.det ≠ 0) :
    (ppavNormalizeTransition A).det = 1 := by
  rw [ppavNormalizeTransition,Matrix.det_smul,Fintype.card_fin,ppavInvFourthRoot_pow hA,
    inv_mul_cancel₀ hA]

/-- The scalar cocycle after the determinant normalization. -/
def ppavNormalizedTwist (A B C : Matrix (Fin 4) (Fin 4) ℂ) (θ : ℂ) : ℂ :=
  ppavInvFourthRoot A.det * ppavInvFourthRoot B.det * θ / ppavInvFourthRoot C.det

theorem ppavNormalizeTransition_comp {A B C : Matrix (Fin 4) (Fin 4) ℂ}
    {θ : ℂ} (h : A * B = θ • C) :
    ppavNormalizeTransition A * ppavNormalizeTransition B =
      ppavNormalizedTwist A B C θ • ppavNormalizeTransition C := by
  unfold ppavNormalizeTransition ppavNormalizedTwist
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,smul_smul,smul_smul]
  congr 1
  field_simp [ppavInvFourthRoot_ne_zero]

theorem ppavNormalizedTwist_pow {A B C : Matrix (Fin 4) (Fin 4) ℂ}
    {θ : ℂ} (h : A * B = θ • C) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hC : C.det ≠ 0) : ppavNormalizedTwist A B C θ ^ 4 = 1 := by
  have e := congrArg Matrix.det (ppavNormalizeTransition_comp h)
  rw [Matrix.det_mul,Matrix.det_smul,Fintype.card_fin,ppavNormalizeTransition_det hA,
    ppavNormalizeTransition_det hB,ppavNormalizeTransition_det hC,one_mul,mul_one] at e
  exact e.symm

private theorem ppavFourthRoot_mem {z : ℂ} (hz : z ^ 4 = 1) :
    z ∈ ({1,-1,Complex.I,-Complex.I} : Set ℂ) := by
  have h : (z - 1) * (z + 1) * ((z - Complex.I) * (z + Complex.I)) = 0 := by
    calc
      _ = (z^2-1) * (z^2-Complex.I^2) := by ring
      _ = z^4-1 := by rw [Complex.I_sq]; ring
      _ = 0 := by rw [hz,sub_self]
  rcases mul_eq_zero.mp h with h | h <;> rcases mul_eq_zero.mp h with e | e
  · have e' : z = 1 := sub_eq_zero.mp e
    simp [e']
  · have e' : z = -1 := eq_neg_of_add_eq_zero_left e
    simp [e']
  · have e' : z = Complex.I := sub_eq_zero.mp e
    simp [e']
  · have e' : z = -Complex.I := eq_neg_of_add_eq_zero_left e
    simp [e']

/-- On a connected overlap a normalized scalar twist agreeing with the
ordinary central cocycle is identically one. -/
theorem ppavFourthRoot_eq_one_of_preconnected {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) (f : X → ℂ) (hf : ContinuousOn f s)
    (hpow : ∀ x ∈ s, f x ^ 4 = 1) {x₀ : X} (hx₀ : x₀ ∈ s) (h₀ : f x₀ = 1) :
    ∀ x ∈ s, f x = 1 := by
  have hsub : f '' s ⊆ ({1,-1,Complex.I,-Complex.I} : Set ℂ) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ppavFourthRoot_mem (hpow x hx)
  have hfin : (f '' s).Finite := (show ({1,-1,Complex.I,-Complex.I} : Set ℂ).Finite by simp).subset hsub
  intro x hx
  by_contra hn
  have hnt : (f '' s).Nontrivial := ⟨f x, ⟨x,hx,rfl⟩,f x₀,⟨x₀,hx₀,rfl⟩,by simpa [h₀] using hn⟩
  exact (hs.image f hf).infinite_of_nontrivial hnt hfin


section NativeBundleFrames

variable {E E' X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E' Y]
  {V : X → Type} {W : Y → Type}
  [TopologicalSpace (Bundle.TotalSpace (Fin 4 → ℂ) V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (Fin 4 → ℂ) V] [VectorBundle ℂ (Fin 4 → ℂ) V]
  [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V 𝓘(ℂ,E)]
  [TopologicalSpace (Bundle.TotalSpace (Fin 4 → ℂ) W)]
  [∀ y, TopologicalSpace (W y)] [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
  [FiberBundle (Fin 4 → ℂ) W] [VectorBundle ℂ (Fin 4 → ℂ) W]
  [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) W 𝓘(ℂ,E')]

private def d5FrameForward (b : X → Y) (φ : ∀ x, V x ≃ₗ[ℂ] W (b x))
    (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) W)) [MemTrivializationAtlas f]
    (x : X) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix' ((f.continuousLinearMapAt ℂ (b x)).toLinearMap.comp
    ((φ x).toLinearMap.comp (e.symmL ℂ x).toLinearMap))

private def d5FrameInverse (b : X → Y) (φ : ∀ x, V x ≃ₗ[ℂ] W (b x))
    (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) W)) [MemTrivializationAtlas f]
    (x : X) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix' ((e.continuousLinearMapAt ℂ x).toLinearMap.comp
    ((φ x).symm.toLinearMap.comp (f.symmL ℂ (b x)).toLinearMap))

private theorem d5FrameForward_mul_inverse (b : X → Y) (φ : ∀ x, V x ≃ₗ[ℂ] W (b x))
    (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) W)) [MemTrivializationAtlas f]
    {x : X} (he : x ∈ e.baseSet) (hf : b x ∈ f.baseSet) :
    d5FrameForward b φ e f x * d5FrameInverse b φ e f x = 1 := by
  unfold d5FrameForward d5FrameInverse
  rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext
  intro v
  funext j
  change (f.continuousLinearMapAt ℂ (b x)
    (φ x (e.symmL ℂ x (e.continuousLinearMapAt ℂ x
      ((φ x).symm (f.symmL ℂ (b x) v)))))) j = v j
  simp only [← Trivialization.coe_continuousLinearEquivAt_eq e he,
    ← Trivialization.coe_continuousLinearEquivAt_eq f hf,
    ← Trivialization.symm_continuousLinearEquivAt_eq e he,
    ← Trivialization.symm_continuousLinearEquivAt_eq f hf,
    ContinuousLinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem d5ForwardEntry_holomorphic (b : X → Y)
    (hb : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E') ∞ b)
    (φ : ∀ x, V x ≃ₗ[ℂ] W (b x))
    (hφ : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ,Fin 4 → ℂ))
      (𝓘(ℂ,E').prod 𝓘(ℂ,Fin 4 → ℂ)) ∞
      (fun p : Bundle.TotalSpace (Fin 4 → ℂ) V =>
        (⟨b p.proj,φ p.proj p.snd⟩ : Bundle.TotalSpace (Fin 4 → ℂ) W)))
    (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) W)) [MemTrivializationAtlas f]
    {x : X} (he : x ∈ e.baseSet) (hf : b x ∈ f.baseSet) (i j : Fin 4) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (fun y => d5FrameForward b φ e f y i j) x := by
  let v : Fin 4 → ℂ := Pi.single j 1
  let s (y : X) : Bundle.TotalSpace (Fin 4 → ℂ) V := e.toOpenPartialHomeomorph.symm (y,v)
  let t (y : X) : Bundle.TotalSpace (Fin 4 → ℂ) W := ⟨b (s y).proj,φ (s y).proj (s y).snd⟩
  have hsFrame (y : X) (hy : y ∈ e.baseSet) :
      s y = Bundle.TotalSpace.mk' (Fin 4 → ℂ) y (e.symmL ℂ y v) := by
    rw [e.symmL_apply hy]
    exact (e.mk_symm hy _).symm
  have hTarget : (x,v) ∈ e.target := by
    rw [e.target_eq]
    exact ⟨he,mem_univ _⟩
  have heSmooth := (e.contMDiffOn_symm (IB := 𝓘(ℂ,E)) (n := ∞)).contMDiffAt
    (e.open_target.mem_nhds hTarget)
  have hs : ContMDiffAt 𝓘(ℂ,E) (𝓘(ℂ,E).prod 𝓘(ℂ,Fin 4 → ℂ)) ∞ s x :=
    heSmooth.comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have ht : ContMDiffAt 𝓘(ℂ,E) (𝓘(ℂ,E').prod 𝓘(ℂ,Fin 4 → ℂ)) ∞ t x :=
    hφ.contMDiffAt.comp x hs
  have htSource : t x ∈ f.source := by
    apply f.mem_source.mpr
    change b (s x).proj ∈ f.baseSet
    rw [hsFrame x he]
    exact hf
  have hF := (f.contMDiffOn (IB := 𝓘(ℂ,E')) (n := ∞)).contMDiffAt
    (f.open_source.mem_nhds htSource)
  have hrow : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Fin 4 → ℂ) ∞ (fun y => (f (t y)).2) x :=
    contMDiff_snd.contMDiffAt.comp x (hF.comp x ht)
  have hentry := (ContinuousLinearMap.proj (R := ℂ) i).contMDiff.contMDiffAt.comp x hrow
  apply hentry.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he,
    (f.open_baseSet.preimage hb.continuous).mem_nhds hf] with y hy₁ hy₂
  unfold d5FrameForward
  rw [LinearMap.toMatrix'_apply]
  change (f.continuousLinearMapAt ℂ (b y)
    (φ y (e.symmL ℂ y v))) i = (f (t y)).2 i
  unfold t
  rw [hsFrame y hy₁]
  exact congrFun (f.continuousLinearMapAt_apply_of_mem ℂ hy₂ _) i

private theorem d5Det_contMDiffAt {k : ℕ} {M : X → Matrix (Fin k) (Fin k) ℂ}
    {x : X} (hm : ∀ i j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (fun y => M y i j) x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hm (σ i) i)

private theorem d5Adj_contMDiffAt {k : ℕ} {M : X → Matrix (Fin k) (Fin k) ℂ}
    {x : X} (hm : ∀ i j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (fun y => M y i j) x) (i j : Fin k) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (fun y => (M y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  apply d5Det_contMDiffAt
  intro a b
  by_cases hab : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contMDiffAt_const
  · simpa only [Matrix.updateRow_ne hab] using hm a b

private theorem d5FrameForward_det_ne (b : X → Y) (φ : ∀ x, V x ≃ₗ[ℂ] W (b x))
    (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) W)) [MemTrivializationAtlas f]
    {x : X} (he : x ∈ e.baseSet) (hf : b x ∈ f.baseSet) :
    (d5FrameForward b φ e f x).det ≠ 0 := by
  have h := congrArg Matrix.det (d5FrameForward_mul_inverse b φ e f he hf)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro h0
  rw [h0,zero_mul] at h
  exact zero_ne_one h

private theorem d5FrameInverse_entry (b : X → Y) (φ : ∀ x, V x ≃ₗ[ℂ] W (b x))
    (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) W)) [MemTrivializationAtlas f]
    {x : X} (he : x ∈ e.baseSet) (hf : b x ∈ f.baseSet) (i j : Fin 4) :
    d5FrameInverse b φ e f x i j =
      (d5FrameForward b φ e f x).det⁻¹ * (d5FrameForward b φ e f x).adjugate i j := by
  let P := d5FrameForward b φ e f x
  let Q := d5FrameInverse b φ e f x
  have hpq : P * Q = 1 := d5FrameForward_mul_inverse b φ e f he hf
  have hdet : P.det ≠ 0 := d5FrameForward_det_ne b φ e f he hf
  have h := congrArg (fun D => P.adjugate * D) hpq
  rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one] at h
  have h' := congrArg (fun D => D i j) h
  simp only [Matrix.smul_apply,smul_eq_mul] at h'
  change Q i j = P.det⁻¹ * P.adjugate i j
  rw [← h']
  exact (inv_mul_cancel_left₀ hdet _).symm

private theorem d5InverseEntry_holomorphic (b : X → Y)
    (hb : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E') ∞ b)
    (φ : ∀ x, V x ≃ₗ[ℂ] W (b x))
    (hφ : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ,Fin 4 → ℂ))
      (𝓘(ℂ,E').prod 𝓘(ℂ,Fin 4 → ℂ)) ∞
      (fun p : Bundle.TotalSpace (Fin 4 → ℂ) V =>
        (⟨b p.proj,φ p.proj p.snd⟩ : Bundle.TotalSpace (Fin 4 → ℂ) W)))
    (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) W)) [MemTrivializationAtlas f]
    {x : X} (he : x ∈ e.baseSet) (hf : b x ∈ f.baseSet) (i j : Fin 4) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (fun y => d5FrameInverse b φ e f y i j) x := by
  have hm := d5ForwardEntry_holomorphic b hb φ hφ e f he hf
  have hdet := d5Det_contMDiffAt hm
  have hadj := d5Adj_contMDiffAt hm i j
  have h0 := d5FrameForward_det_ne b φ e f he hf
  refine ((hdet.inv₀ h0).mul hadj).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds he,
    (f.open_baseSet.preimage hb.continuous).mem_nhds hf] with y hy₁ hy₂
  exact d5FrameInverse_entry b φ e f hy₁ hy₂ i j

end NativeBundleFrames


/-- Every ordinary holomorphic continuation gives actual Čech twisted
continuation data, with scalar two-cocycle and central cochain equal to one. -/
theorem ppavOrdinary_extension_imp_twisted (g : ℕ) (hg : 3 ≤ g) (U : Set ℂ)
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    ExtendsAsHolomorphicBundle (ppavPeriodData g) (ppavAnalyticTotalSpace g)
      (ppavWitnessBundle g hg) U hU h0 →
    ExtendsAsTwistedHolomorphicBundle (ppavPeriodData g) (ppavAnalyticTotalSpace g)
      (ppavWitnessBundle g hg) U := by
  classical
  let F := ppavPeriodData g
  let T := ppavAnalyticTotalSpace g
  let V := ppavWitnessBundle g hg
  let X := ComplexTorus F.L₀
  let Y := PPAVTotalSpace g
  let _ : DiscreteTopology F.L₀ := F.fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) X := torusChartedSpace F.L₀
  let _ : IsManifold 𝓘(ℂ,AbelianCover g) ∞ X :=
    have : IsManifold 𝓘(ℂ,AbelianCover g) (⊤ : ℕ∞ω) X := torus_isManifold F.L₀
    IsManifold.of_le le_top
  let _ : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V 𝓘(ℂ,AbelianCover g) :=
    ppavWitnessBundle_isHolomorphic g hg
  let YU : TopologicalSpace.Opens Y := ⟨T.proj ⁻¹' U,hU.preimage T.holomorphic_proj.continuous⟩
  let b (x : X) : YU := ⟨T.ι 0 x,by
    have hx : T.ι 0 x ∈ Set.range (T.ι 0) := Set.mem_range_self x
    rw [T.ι_range 0 (Metric.mem_ball_self F.ε_pos)] at hx
    have hx0 : T.proj (T.ι 0 x) = 0 := hx
    change T.proj (T.ι 0 x) ∈ U
    rw [hx0]
    exact h0⟩
  have hb : ContMDiff 𝓘(ℂ,AbelianCover g) 𝓘(ℂ,ℂ × AbelianCover g) ∞ b := by
    apply (ContMDiff.subtypeVal_comp_iff YU b).mp
    exact T.ι_holomorphic 0 (Metric.mem_ball_self F.ε_pos)
  intro h
  change ExtendsAsHolomorphicBundle F T V U hU h0 at h
  unfold ExtendsAsHolomorphicBundle at h
  obtain ⟨W,hWt,hWf,hWa,hWm,hWfb,hWvb,hWsm,φ,hφ⟩ := h
  let _ := hWt
  let _ := hWf
  let _ := hWa
  let _ := hWm
  let _ := hWfb
  let _ := hWvb
  let _ := hWsm
  let e (α : YU) := trivializationAt (Fin 4 → ℂ) W α
  let O (α : YU) : Set Y := Subtype.val '' (e α).baseSet
  have hmem (α : YU) (y : YU) : y.val ∈ O α ↔ y ∈ (e α).baseSet := by
    constructor
    · rintro ⟨z,hz,hzy⟩
      exact (Subtype.ext hzy) ▸ hz
    · intro hy
      exact ⟨y,hy,rfl⟩
  let M (α β : YU) (y : YU) : Matrix (Fin 4) (Fin 4) ℂ :=
    LinearMap.toMatrix' ((e β).coordChangeL ℂ (e α) y).toLinearMap
  let Φ (α β : YU) (y : Y) : Matrix (Fin 4) (Fin 4) ℂ :=
    if hy : y ∈ (YU : Set Y) then M α β ⟨y,hy⟩ else 0
  have hΦ (α β : YU) (y : YU) : Φ α β y.val = M α β y := by
    simp [Φ,y.property]
  let frames (α : YU) (x : X) : (Fin 4 → ℂ) →ₗ[ℂ] V x :=
    (φ x).symm.toLinearMap.comp ((e α).symmL ℂ (b x)).toLinearMap
  have hM_comp (α β γ : YU) (y : YU) (ha : y ∈ (e α).baseSet)
      (hβ : y ∈ (e β).baseSet) (hc : y ∈ (e γ).baseSet) :
      M α β y * M β γ y = M α γ y := by
    unfold M
    rw [← LinearMap.toMatrix'_comp]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext
    intro v
    change (e β).coordChangeL ℂ (e α) y ((e γ).coordChangeL ℂ (e β) y v) =
      (e γ).coordChangeL ℂ (e α) y v
    rw [(e β).coordChangeL_apply (e α) ⟨hβ,ha⟩,
      (e γ).coordChangeL_apply (e β) ⟨hc,hβ⟩,
      (e β).symm_apply_apply_mk hβ,(e γ).coordChangeL_apply (e α) ⟨hc,ha⟩]
  have hM_self (α : YU) (y : YU) (ha : y ∈ (e α).baseSet) : M α α y = 1 := by
    ext i j
    unfold M
    rw [LinearMap.toMatrix'_apply]
    change ((e α).coordChangeL ℂ (e α) y (Pi.single j 1)) i = _
    rw [(e α).coordChangeL_apply (e α) ⟨ha,ha⟩,(e α).apply_mk_symm ha]
    simp [Matrix.one_apply,Pi.single_apply]
  have hM_unit (α β : YU) (y : YU) (ha : y ∈ (e α).baseSet)
      (hβ : y ∈ (e β).baseSet) : IsUnit (M α β y).det := by
    have hp := hM_comp α β α y ha hβ ha
    rw [hM_self α y ha] at hp
    exact isUnit_iff_exists_inv.mpr ⟨(M β α y).det,by rw [← Matrix.det_mul,hp,Matrix.det_one]⟩
  have hM_holo (α β : YU) (y : YU) (ha : y ∈ (e α).baseSet)
      (hβ : y ∈ (e β).baseSet) (i j : Fin 4) :
      ContMDiffAt 𝓘(ℂ,ℂ × AbelianCover g) 𝓘(ℂ,ℂ) ∞ (fun y => M α β y i j) y := by
    have hc : ContMDiffAt 𝓘(ℂ,ℂ × AbelianCover g)
        𝓘(ℂ,(Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) ∞
        (fun z => ((e β).coordChangeL ℂ (e α) z : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ))) y :=
        contMDiffAt_coordChangeL hβ ha
    have hv := hc.clm_apply (contMDiffAt_const (c := Pi.single j (1 : ℂ)))
    have hi := (ContinuousLinearMap.proj (R := ℂ) i).contMDiff.contMDiffAt.comp y hv
    change ContMDiffAt 𝓘(ℂ,ℂ × AbelianCover g) 𝓘(ℂ,ℂ) ∞
      (fun z => ((e β).coordChangeL ℂ (e α) z (Pi.single j 1)) i) y at hi
    change ContMDiffAt 𝓘(ℂ,ℂ × AbelianCover g) 𝓘(ℂ,ℂ) ∞
      (fun z => ((e β).coordChangeL ℂ (e α) z (Pi.single j 1)) i) y
    exact hi
  change ExtendsAsTwistedHolomorphicBundle F T V U
  unfold ExtendsAsTwistedHolomorphicBundle
  refine ⟨YU,O,(fun _ _ _ _ => 1),Φ,(fun _ _ _ => 1),frames,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro α
    exact YU.isOpen.isOpenMap_subtype_val _ (e α).open_baseSet
  · intro α y hy
    obtain ⟨z,_,rfl⟩ := hy
    exact z.property
  · intro y hy
    let z : YU := ⟨y,hy⟩
    exact Set.mem_iUnion.2 ⟨z,(hmem z z).2 (mem_baseSet_trivializationAt _ W z)⟩
  · intros; exact contMDiffOn_const
  · intros; exact one_ne_zero
  · intro α β i j y hy
    obtain ⟨z,ha,rfl⟩ := hy.1
    have hβ := (hmem β z).1 hy.2
    have hh := hM_holo α β z ha hβ i j
    have hs : (fun z : YU => Φ α β z.val i j) = fun z => M α β z i j := by
      funext z; rw [hΦ]
    rw [← hs] at hh
    exact ((contMDiffAt_subtype_iff).1 hh).contMDiffWithinAt
  · intro α β y hy
    obtain ⟨z,ha,rfl⟩ := hy.1
    rw [hΦ]
    exact hM_unit α β z ha ((hmem β z).1 hy.2)
  · intro α β γ y hy
    obtain ⟨z,ha,rfl⟩ := hy.1.1
    rw [hΦ,hΦ,hΦ,one_smul]
    exact hM_comp α β γ z ha ((hmem β z).1 hy.1.2) ((hmem γ z).1 hy.2)
  · intros; exact contMDiffOn_const
  · intros; exact one_ne_zero
  · intro α x hx
    have ha : b x ∈ (e α).baseSet := (hmem α (b x)).1 hx
    let L := ((e α).continuousLinearEquivAt ℂ (b x) ha).toLinearEquiv.symm.trans (φ x).symm
    have ee : frames α x = L.toLinearMap := by
      ext v
      simp [frames,L,Trivialization.symm_continuousLinearEquivAt_eq (e α) ha]
    rw [ee]
    exact L.bijective
  · intro α x₀ i j x hx
    have ha : b x ∈ (e α).baseSet := (hmem α (b x)).1 hx.1
    have hs := d5InverseEntry_holomorphic b hb φ hφ
      (trivializationAt (Fin 4 → ℂ) V x₀) (e α) hx.2 ha i j
    apply ContMDiffAt.contMDiffWithinAt
    simpa only [d5FrameInverse,LinearMap.toMatrix'_apply,frames,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,LinearEquiv.coe_coe] using hs
  · intro α β x hx
    have ha : b x ∈ (e α).baseSet := (hmem α (b x)).1 hx.1
    have hβ : b x ∈ (e β).baseSet := (hmem β (b x)).1 hx.2
    rw [one_smul,show (T.ι 0 x : Y) = (b x).val by rfl,hΦ]
    unfold M frames
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change (φ x).symm ((e β).symmL ℂ (b x) v) =
      (φ x).symm ((e α).symmL ℂ (b x) ((e β).coordChangeL ℂ (e α) (b x) v))
    congr 1
    rw [(e β).coordChangeL_apply (e α) ⟨hβ,ha⟩,(e α).symmL_apply ha,
      (e α).symm_apply_apply_mk ha,(e β).symmL_apply hβ]


section HalfPeriod

open scoped PeriodPair

private theorem d5Weierstrass_deriv_half (L : PeriodPair) {a : ℂ}
    (ha : a + a ∈ L.lattice) : L.derivWeierstrassP a = 0 := by
  have h := L.derivWeierstrassP_add_coe (-a) ⟨a+a,ha⟩
  simp only [show -a + (⟨a+a,ha⟩ : L.lattice).val = a by simp, L.derivWeierstrassP_neg] at h
  exact (CharZero.eq_neg_self_iff.mp h)

/-- The ordinary half-period product identity, in a form that does not
require division by a possibly zero Weierstrass value. -/
theorem ppavHalfPeriod_product (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice)
    (ha2 : a+a ∈ L.lattice) :
    ∃ C : ℂ, ∀ z, z ∉ L.lattice → z+a ∉ L.lattice →
      (L.weierstrassP z-L.weierstrassP a) *
        (L.weierstrassP (z+a)-L.weierstrassP a) = C := by
  classical
  let p := L.weierstrassP
  let e := p a
  let g : ℂ → ℂ := fun z => p (z+a)-e
  have hga : AnalyticAt ℂ g 0 := by
    have hp : AnalyticAt ℂ p (0+a) := by
      simpa only [zero_add] using L.analyticOnNhd_weierstrassP a ha
    have hc : AnalyticAt ℂ (fun z : ℂ => z+a) 0 := by fun_prop
    have h := hp.comp (f := fun z : ℂ => z+a) hc
    exact h.sub analyticAt_const
  have hg0 : g 0 = 0 := by simp [g,e]
  have hg1 : deriv g 0 = 0 := by
    have hp : HasDerivAt p (deriv p a) ((fun z : ℂ => z+a) 0) := by
      simpa only [zero_add] using (L.analyticOnNhd_weierstrassP a ha).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ => z+a) 1 0 := (hasDerivAt_id (0 : ℂ)).add_const a
    have hg := (hp.comp 0 hlin).sub_const e
    have hh : HasDerivAt g (deriv p a) 0 := by
      simpa [g,p] using hg
    rw [hh.deriv]
    change deriv L.weierstrassP a = 0
    rw [L.deriv_weierstrassP,d5Weierstrass_deriv_half L ha2]
  obtain ⟨F,hF,heq⟩ := hga.exists_eventuallyEq_sum_add_pow_mul 2
  have hgTaylor : ∀ᶠ z in 𝓝 0, g z = z^2 * F z := by
    filter_upwards [heq] with z hz
    simpa [Finset.sum_range_succ,hg0,hg1,smul_eq_mul] using hz
  let f : ℂ → ℂ := fun z =>
    if z ∈ L.lattice ∨ z+a ∈ L.lattice then F 0 else (p z-e)*(p (z+a)-e)
  have hlocal : ∀ᶠ z in 𝓝 0, f z = (1+z^2*(L.weierstrassPExcept 0 z-e))*F z := by
    have hn : ∀ᶠ z : ℂ in 𝓝 0, z+a ∉ L.lattice :=
      (continuous_id.add continuous_const).continuousAt.eventually_mem
        (show (L.lattice : Set ℂ)ᶜ ∈ 𝓝 ((0 : ℂ)+a) by
          simpa only [zero_add] using L.isClosed_lattice.isOpen_compl.mem_nhds ha)
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds (0 : ℂ),hn,hgTaylor]
      with z hz hn hgt
    by_cases hz0 : z = 0
    · subst z
      simp [f]
    have hzL : z ∉ L.lattice := by
      intro h
      exact hz ⟨h,by simpa using hz0⟩
    have hpEq := L.weierstrassPExcept_def (0 : L.lattice) z
    norm_num at hpEq
    simp only [f,hzL,hn,or_self,ite_false]
    change (p z-e)*g z = _
    rw [hgt]
    have heqP : p z = L.weierstrassPExcept 0 z + 1 / z^2 := by
      change L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z^2
      linear_combination -hpEq
    rw [heqP]
    field_simp [hz0]
    ring
  have hf0 : AnalyticAt ℂ f 0 := by
    have hP := L.analyticAt_weierstrassPExcept 0
    have ht : AnalyticAt ℂ
        (fun z => (1+z^2*(L.weierstrassPExcept 0 z-e))*F z) 0 := by fun_prop
    exact ht.congr (hlocal.mono fun _ h => h.symm)
  have hperiod : ∀ z w, w ∈ L.lattice → f (z+w) = f z := by
    intro z w hw
    have hmem (x : ℂ) : x+w ∈ L.lattice ↔ x ∈ L.lattice :=
      ⟨fun h => by simpa using L.lattice.sub_mem h hw, fun h => L.lattice.add_mem h hw⟩
    have hp (x : ℂ) : p (x+w) = p x := L.weierstrassP_add_coe x ⟨w,hw⟩
    simp only [f,show z+w+a = z+a+w by ring,hmem,hp]
  have haPeriod : ∀ z, f (z+a) = f z := by
    intro z
    have hm : z+a+a ∈ L.lattice ↔ z ∈ L.lattice := by
      rw [add_assoc]
      exact ⟨fun h => by simpa using L.lattice.sub_mem h ha2,fun h => L.lattice.add_mem h ha2⟩
    have hp : p (z+a+a) = p z := by
      rw [add_assoc]
      exact L.weierstrassP_add_coe z ⟨a+a,ha2⟩
    by_cases hz : z∈L.lattice <;> by_cases hza : z+a∈L.lattice <;>
      simp [f,hm,hp,hz,hza,mul_comm]
  have hf : ∀ z, AnalyticAt ℂ f z := by
    intro z
    have atMem : ∀ x ∈ L.lattice, AnalyticAt ℂ f x := by
      intro x hx
      have hsub : AnalyticAt ℂ (fun y : ℂ => y-x) x := by fun_prop
      have hh : AnalyticAt ℂ (fun y : ℂ => f (y-x)) x :=
        (show AnalyticAt ℂ f (x-x) by simpa using hf0).comp
          (f := fun y : ℂ => y-x) hsub
      apply hh.congr
      apply Filter.Eventually.of_forall
      intro y
      simpa using (hperiod (y-x) x hx).symm
    by_cases hz : z ∈ L.lattice
    · exact atMem z hz
    by_cases hza : z+a ∈ L.lattice
    · have hh := (atMem (z+a) hza).comp (f := fun y : ℂ => y+a)
        (show AnalyticAt ℂ (fun y : ℂ => y+a) z by fun_prop)
      exact hh.congr (Filter.Eventually.of_forall haPeriod)
    · have hp := L.analyticOnNhd_weierstrassP z hz
      have hpa := (L.analyticOnNhd_weierstrassP (z+a) hza).comp (f := fun y : ℂ => y+a)
        (show AnalyticAt ℂ (fun y : ℂ => y+a) z by fun_prop)
      have hh : AnalyticAt ℂ (fun y => (p y-e)*(p (y+a)-e)) z := by
        exact (hp.sub analyticAt_const).mul (hpa.sub analyticAt_const)
      apply hh.congr
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
        (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds hza]
        with y hy hya
      have hy0 : y ∉ L.lattice := hy
      have hy1 : y+a ∉ L.lattice := hya
      simp [f,hy0,hy1]
  have hd : Differentiable ℂ f := fun z => (hf z).differentiableAt
  have hcompact := IsZLattice.isCompact_range_of_periodic L.lattice f hd.continuous hperiod
  refine ⟨f 0,fun z hz hza => ?_⟩
  have h := hd.apply_eq_apply_of_bounded hcompact.isBounded z 0
  simpa [f,hz,hza,p,e] using h

end HalfPeriod



section SquarePeriod

/-- The actual square lattice of the prescribed elliptic components. -/
def ppavSquarePeriodPair : PeriodPair :=
  ⟨1, Complex.I, by simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent⟩

private theorem d5Square_mem {z : ℂ} : z ∈ ppavSquarePeriodPair.lattice ↔
    ∃ m n : ℤ, (m : ℂ) + (n : ℂ)*Complex.I = z := by
  simpa [ppavSquarePeriodPair] using (PeriodPair.mem_lattice (L := ppavSquarePeriodPair) (x := z))

private theorem d5Square_rot_mem {z : ℂ} (hz : z ∈ ppavSquarePeriodPair.lattice) :
    Complex.I * z ∈ ppavSquarePeriodPair.lattice := by
  obtain ⟨m,n,rfl⟩ := d5Square_mem.mp hz
  apply d5Square_mem.mpr
  refine ⟨-n,m,?_⟩
  push_cast
  linear_combination - (n : ℂ) * Complex.I_mul_I

private def d5SquareRotate : ppavSquarePeriodPair.lattice ≃ ppavSquarePeriodPair.lattice where
  toFun x := ⟨Complex.I*x.val,d5Square_rot_mem x.property⟩
  invFun x := ⟨-(Complex.I*x.val), ppavSquarePeriodPair.lattice.neg_mem (d5Square_rot_mem x.property)⟩
  left_inv x := by apply Subtype.ext; dsimp; rw [← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_neg]
  right_inv x := by apply Subtype.ext; dsimp; rw [mul_neg,← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_neg]

private theorem d5Square_weierstrass_rotate (z : ℂ) :
    ppavSquarePeriodPair.weierstrassP (Complex.I*z) = -ppavSquarePeriodPair.weierstrassP z := by
  simp only [PeriodPair.weierstrassP]
  rw [← tsum_neg,← d5SquareRotate.tsum_eq]
  apply tsum_congr
  intro l
  change 1/(Complex.I*z-Complex.I*l.val)^2 - 1/(Complex.I*l.val)^2 =
    -(1/(z-l.val)^2-1/l.val^2)
  rw [← mul_sub, mul_pow, mul_pow,Complex.I_sq,neg_one_mul,neg_one_mul]
  simp only [one_div,inv_neg]
  ring

private theorem d5Square_conj_mem {z : ℂ} (hz : z ∈ ppavSquarePeriodPair.lattice) :
    star z ∈ ppavSquarePeriodPair.lattice := by
  obtain ⟨m,n,rfl⟩ := d5Square_mem.mp hz
  exact d5Square_mem.mpr ⟨m,-n,by simp [mul_neg,neg_mul]⟩

private def d5SquareConj : ppavSquarePeriodPair.lattice ≃ ppavSquarePeriodPair.lattice where
  toFun x := ⟨star x.val,d5Square_conj_mem x.property⟩
  invFun x := ⟨star x.val,d5Square_conj_mem x.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

private theorem d5Square_weierstrass_conj (z : ℂ) :
    ppavSquarePeriodPair.weierstrassP (star z) = star (ppavSquarePeriodPair.weierstrassP z) := by
  change ppavSquarePeriodPair.weierstrassP (starRingEnd ℂ z) =
    starRingEnd ℂ (ppavSquarePeriodPair.weierstrassP z)
  simp only [PeriodPair.weierstrassP]
  rw [Complex.conj_tsum,← d5SquareConj.tsum_eq]
  apply tsum_congr
  intro l
  change 1/(star z-star l.val)^2 - 1/(star l.val)^2 =
    star (1/(z-l.val)^2-1/l.val^2)
  simp

private theorem d5Square_weierstrass_real (x : ℝ) :
    (ppavSquarePeriodPair.weierstrassP x).im = 0 := by
  have h := d5Square_weierstrass_conj x
  change ppavSquarePeriodPair.weierstrassP (starRingEnd ℂ (x : ℂ)) =
    starRingEnd ℂ (ppavSquarePeriodPair.weierstrassP (x : ℂ)) at h
  rw [Complex.conj_ofReal] at h
  have h' := congrArg Complex.im h
  simp only [Complex.conj_im] at h'
  linarith

private theorem d5Square_re_notMem {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (b : ℝ) :
    (x : ℂ) + b*Complex.I ∉ ppavSquarePeriodPair.lattice := by
  intro h
  obtain ⟨m,n,e⟩ := d5Square_mem.mp h
  have he := congrArg Complex.re e
  simp at he
  have hm : 0 < m := by exact_mod_cast (show 0 < (m : ℝ) by linarith)
  have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega

private theorem d5Square_half_ne : (1/2 : ℂ) ∉ ppavSquarePeriodPair.lattice := by
  simpa [ppavSquarePeriodPair] using ppavSquarePeriodPair.ω₁_div_two_notMem_lattice

private theorem d5Square_ihalf_ne : (Complex.I/2 : ℂ) ∉ ppavSquarePeriodPair.lattice := by
  simpa [ppavSquarePeriodPair] using ppavSquarePeriodPair.ω₂_div_two_notMem_lattice

private theorem d5Square_halfperiod : (ppavSquarePeriodPair.weierstrassP ((1+Complex.I)/2)) = 0 := by
  let z := (1+Complex.I)/2
  have hrot := d5Square_weierstrass_rotate z
  have hp := ppavSquarePeriodPair.weierstrassP_add_coe (Complex.I*z)
    ⟨1,ppavSquarePeriodPair.ω₁_mem_lattice⟩
  have hz : Complex.I*z+1 = z := by
    unfold z
    linear_combination (1/2 : ℂ) * Complex.I_mul_I
  change ppavSquarePeriodPair.weierstrassP (Complex.I*z+1) =
    ppavSquarePeriodPair.weierstrassP (Complex.I*z) at hp
  rw [hz,hrot] at hp
  exact CharZero.eq_neg_self_iff.mp hp

private theorem d5Square_ihalf_value :
    ppavSquarePeriodPair.weierstrassP (Complex.I/2) =
    -ppavSquarePeriodPair.weierstrassP (1/2) := by
  rw [show Complex.I/2 = Complex.I*(1/2) by ring]
  exact d5Square_weierstrass_rotate (1/2)

private theorem d5Square_prod_horizontal :
    ∀ z, z ∉ ppavSquarePeriodPair.lattice → z+1/2 ∉ ppavSquarePeriodPair.lattice →
    (ppavSquarePeriodPair.weierstrassP z-ppavSquarePeriodPair.weierstrassP (1/2)) *
      (ppavSquarePeriodPair.weierstrassP (z+1/2)-ppavSquarePeriodPair.weierstrassP (1/2)) =
      2*(ppavSquarePeriodPair.weierstrassP (1/2))^2 := by
  have h2 : (1/2 : ℂ)+1/2 ∈ ppavSquarePeriodPair.lattice := by
    rw [show (1/2 : ℂ)+1/2 = 1 by ring]
    exact ppavSquarePeriodPair.ω₁_mem_lattice
  obtain ⟨C,hC⟩ := ppavHalfPeriod_product ppavSquarePeriodPair d5Square_half_ne h2
  have hb : (Complex.I/2 : ℂ)+1/2 ∉ ppavSquarePeriodPair.lattice := by
    convert d5Square_re_notMem (x := (1/2 : ℝ)) (by norm_num) (by norm_num) (1/2) using 1; push_cast; ring
  have hce := hC (Complex.I/2) d5Square_ihalf_ne hb
  rw [d5Square_ihalf_value,show Complex.I/2+1/2 = (1+Complex.I)/2 by ring,d5Square_halfperiod] at hce
  intro z hz hza
  rw [show 2*(ppavSquarePeriodPair.weierstrassP (1/2))^2 = C by linear_combination hce]
  exact hC z hz hza

private theorem d5Square_prod_vertical :
    ∀ z, z ∉ ppavSquarePeriodPair.lattice → z+Complex.I/2 ∉ ppavSquarePeriodPair.lattice →
    (ppavSquarePeriodPair.weierstrassP z+ppavSquarePeriodPair.weierstrassP (1/2)) *
      (ppavSquarePeriodPair.weierstrassP (z+Complex.I/2)+ppavSquarePeriodPair.weierstrassP (1/2)) =
      2*(ppavSquarePeriodPair.weierstrassP (1/2))^2 := by
  have h2 : (Complex.I/2 : ℂ)+Complex.I/2 ∈ ppavSquarePeriodPair.lattice := by
    rw [show (Complex.I/2 : ℂ)+Complex.I/2 = Complex.I by ring]
    exact ppavSquarePeriodPair.ω₂_mem_lattice
  obtain ⟨C,hC⟩ := ppavHalfPeriod_product ppavSquarePeriodPair d5Square_ihalf_ne h2
  have hb : (1/2 : ℂ)+Complex.I/2 ∉ ppavSquarePeriodPair.lattice := by
    convert d5Square_re_notMem (x := (1/2 : ℝ)) (by norm_num) (by norm_num) (1/2) using 1; push_cast; ring
  have hce := hC (1/2) d5Square_half_ne hb
  rw [d5Square_ihalf_value,show (1/2 : ℂ)+Complex.I/2 = (1+Complex.I)/2 by ring,d5Square_halfperiod] at hce
  intro z hz hza
  have h := hC z hz hza
  rw [d5Square_ihalf_value,sub_neg_eq_add,sub_neg_eq_add] at h
  rw [h,← hce]
  ring

private theorem d5Square_near_pole (b ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ x < 1 ∧
      b < (ppavSquarePeriodPair.weierstrassP x).re := by
  let p := ppavSquarePeriodPair.weierstrassP
  let r := ppavSquarePeriodPair.weierstrassPExcept 0
  have hc0 : ContinuousAt r ((fun x : ℝ => (x : ℂ)) 0) := by
    simpa [r] using (ppavSquarePeriodPair.analyticAt_weierstrassPExcept 0).continuousAt
  have hc1 : ContinuousAt (fun x : ℝ => r (x : ℂ)) 0 :=
    hc0.comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt
  have hc : ContinuousAt (fun x : ℝ => (r x).re) 0 :=
    Complex.continuous_re.continuousAt.comp hc1
  have he : ∀ᶠ x : ℝ in 𝓝 0, -1 < (r x).re := by
    apply hc.eventually_mem (s := Ioi (-1))
    apply isOpen_Ioi.mem_nhds
    simp [r]
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  let x := min (min (δ/2) (ε/2)) (min (1/2) (1/(|b|+2)))
  have hx0 : 0 < x := by positivity
  have hxδ : x < δ := by
    have : x ≤ δ/2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hxε : x < ε := by
    have : x ≤ ε/2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hx1 : x < 1 := by
    have : x ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hxb : x ≤ 1/(|b|+2) := (min_le_right _ _).trans (min_le_right _ _)
  have hri : -1 < (r x).re := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hx0] using hxδ)
  have hinv : |b|+2 ≤ x⁻¹ := by
    have hh := one_div_le_one_div_of_le hx0 hxb
    simpa only [one_div,inv_inv] using hh
  have hxsq : |b|+2 ≤ 1/x^2 := by
    have hInv1 : 1 ≤ x⁻¹ := by
      have hbb := abs_nonneg b
      linarith
    have hh : x⁻¹ ≤ x⁻¹*x⁻¹ := le_mul_of_one_le_right (by positivity) hInv1
    rw [one_div,← inv_pow,pow_two]
    exact hinv.trans hh
  have hp := ppavSquarePeriodPair.weierstrassPExcept_def (0 : ppavSquarePeriodPair.lattice) (x : ℂ)
  norm_num at hp
  have hp' : p x = r x + (1 / (x : ℂ)^2) := by
    change ppavSquarePeriodPair.weierstrassP x = ppavSquarePeriodPair.weierstrassPExcept 0 x + 1/(x : ℂ)^2
    linear_combination -hp
  refine ⟨x,hx0,hxε,hx1,?_⟩
  change b < (p x).re
  rw [hp',Complex.add_re,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
  linarith [le_abs_self b]

private theorem d5Square_e_ne : ppavSquarePeriodPair.weierstrassP (1/2) ≠ 0 := by
  let p := ppavSquarePeriodPair.weierstrassP
  let a : ℂ := 1/2
  intro he
  obtain ⟨x,hx,hx4,hx1,hxp⟩ := d5Square_near_pole 1 (1/4) (by norm_num)
  have hz : (x : ℂ) ∉ ppavSquarePeriodPair.lattice := by
    simpa using d5Square_re_notMem hx hx1 0
  have hzA : (x : ℂ)+a ∉ ppavSquarePeriodPair.lattice := by
    convert d5Square_re_notMem (x := x+1/2) (by linarith) (by linarith) 0 using 1
    simp [a]
  have hn : p x ≠ 0 := by
    intro hz0
    change 1 < (p x).re at hxp
    rw [hz0,Complex.zero_re] at hxp
    linarith
  have hP := (ppavSquarePeriodPair.analyticOnNhd_weierstrassP _ hz).continuousAt
  have hmem := (ppavSquarePeriodPair.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hmemA := ((ppavSquarePeriodPair.isClosed_lattice.isOpen_compl.preimage
    (continuous_id.add continuous_const))).mem_nhds hzA
  have hEv : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), p (z+a) = 0 := by
    filter_upwards [hmem,hmemA,hP.eventually_ne hn] with z hz hzA hn
    have hh := d5Square_prod_horizontal z hz hzA
    change (p z-p a)*(p (z+a)-p a)=2*(p a)^2 at hh
    have he0 : p a=0 := he
    rw [he0,sub_zero,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at hh
    have hh0 : p z * p (z+a) = 0 := hh
    exact (mul_eq_zero.mp hh0).resolve_left hn
  have hEv2 : p =ᶠ[𝓝 ((x : ℂ)+a)] (fun _ : ℂ => 0) := by
    have hh := (show ContinuousAt (fun z : ℂ => z-a) ((x : ℂ)+a) by fun_prop).eventually_mem
      (s := {z|p (z+a)=0}) (by rw [add_sub_cancel_right]; exact hEv)
    exact hh.mono fun y hy => by
      change p (y-a+a) = 0 at hy
      simpa only [sub_add_cancel] using hy
  have hcount : (ppavSquarePeriodPair.lattice : Set ℂ).Countable :=
    (Set.countable_range (fun mn : ℤ × ℤ => (mn.1 : ℂ)+(mn.2 : ℂ)*Complex.I)).mono (by
      intro z hz
      obtain ⟨m,n,hh⟩ := d5Square_mem.mp hz
      exact ⟨(m,n),hh⟩)
  have hpc : IsPathConnected (ppavSquarePeriodPair.lattice : Set ℂ)ᶜ :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank ℝ ℂ,Complex.finrank_real_complex]; norm_num) hcount
  have hconn := hpc.isConnected.isPreconnected
  have hall := ppavSquarePeriodPair.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hconn hzA hEv2
  exact hn (hall hz)

private theorem d5Square_e_pos :
    0 < (ppavSquarePeriodPair.weierstrassP (1/2)).re := by
  let p := ppavSquarePeriodPair.weierstrassP
  let e := p (1/2)
  have he_ne : e ≠ 0 := d5Square_e_ne
  have heR : e.im = 0 := by
    simpa [e,p,Complex.ofReal_div] using d5Square_weierstrass_real (1/2)
  have he_re_ne : e.re ≠ 0 := by
    intro h
    exact he_ne (Complex.ext h heR)
  by_contra h
  have heneg : e.re < 0 := lt_of_le_of_ne (le_of_not_gt h) he_re_ne
  obtain ⟨x,hx,hx4,hx1,hxp⟩ := d5Square_near_pole (-e.re) (1/4) (by norm_num)
  have hcont : ContinuousOn (fun y : ℝ => (p y).re) (Icc x (1/2)) := by
    intro y hy
    have hL : (y : ℂ) ∉ ppavSquarePeriodPair.lattice := by
      simpa using d5Square_re_notMem (lt_of_lt_of_le hx hy.1) (by linarith [hy.2]) 0
    exact (Complex.continuous_re.continuousAt.comp
      ((ppavSquarePeriodPair.analyticOnNhd_weierstrassP _ hL).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨y,hy,hye⟩ := intermediate_value_Icc' (by linarith : x ≤ (1/2 : ℝ)) hcont
    (show -e.re ∈ Icc ((p (1/2 : ℝ)).re) ((p x).re) from
      ⟨by simpa [e,Complex.ofReal_div] using (show e.re ≤ -e.re by linarith),le_of_lt hxp⟩)
  have hyL : (y : ℂ) ∉ ppavSquarePeriodPair.lattice := by
    simpa using d5Square_re_notMem (lt_of_lt_of_le hx hy.1) (by linarith [hy.2]) 0
  have hyLi : (y : ℂ)+Complex.I/2 ∉ ppavSquarePeriodPair.lattice := by
    convert d5Square_re_notMem (lt_of_lt_of_le hx hy.1) (by linarith [hy.2]) (1/2) using 1; push_cast; ring
  have hyE : p y = -e := Complex.ext hye (by simp [heR,p,d5Square_weierstrass_real])
  have hh := d5Square_prod_vertical y hyL hyLi
  change (p y+e)*(p ((y : ℂ)+Complex.I/2)+e) = 2*e^2 at hh
  rw [hyE,neg_add_cancel,zero_mul] at hh
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ he_ne)) hh.symm


/-- The first of the two marked quarter-period values is strictly larger than
the real half-period value. -/
private theorem d5Square_quarter_gt_e :
    (ppavSquarePeriodPair.weierstrassP (1/2)).re <
      (ppavSquarePeriodPair.weierstrassP (1/4)).re := by
  let p := ppavSquarePeriodPair.weierstrassP
  let e := p (1/2)
  have he_ne : e ≠ 0 := d5Square_e_ne
  have heR : e.im = 0 := by
    simpa [e,p,Complex.ofReal_div] using d5Square_weierstrass_real (1/2)
  by_contra hh
  obtain ⟨x,hx,hx4,hx1,hxp⟩ := d5Square_near_pole (e.re+1) (1/4) (by norm_num)
  have hcont : ContinuousOn (fun y : ℝ => (p y).re) (Icc x (1/4)) := by
    intro y hy
    have hL : (y : ℂ) ∉ ppavSquarePeriodPair.lattice := by
      simpa using d5Square_re_notMem (lt_of_lt_of_le hx hy.1) (by linarith [hy.2]) 0
    exact (Complex.continuous_re.continuousAt.comp
      ((ppavSquarePeriodPair.analyticOnNhd_weierstrassP _ hL).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨y,hy,hye⟩ := intermediate_value_Icc' (le_of_lt hx4) hcont
    (show e.re ∈ Icc ((p (1/4 : ℝ)).re) ((p x).re) from
      ⟨by simpa [p,e,Complex.ofReal_div] using le_of_not_gt hh,by linarith⟩)
  have hyL : (y : ℂ) ∉ ppavSquarePeriodPair.lattice := by
    simpa using d5Square_re_notMem (lt_of_lt_of_le hx hy.1) (by linarith [hy.2]) 0
  have hyLa : (y : ℂ)+1/2 ∉ ppavSquarePeriodPair.lattice := by
    convert d5Square_re_notMem (x := y+1/2) (by linarith [hy.1]) (by linarith [hy.2]) 0 using 1; simp
  have hyE : p y = e := Complex.ext hye (by simp [heR,p,d5Square_weierstrass_real])
  have h := d5Square_prod_horizontal y hyL hyLa
  change (p y-e)*(p ((y : ℂ)+1/2)-e) = 2*e^2 at h
  rw [hyE,sub_self,zero_mul] at h
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ he_ne)) h.symm

private theorem d5Square_quarter_ne : (1/4 : ℂ) ∉ ppavSquarePeriodPair.lattice := by
  convert d5Square_re_notMem (x := (1/4 : ℝ)) (by norm_num) (by norm_num) 0 using 1; norm_num

/-- The marked elliptic chord value for the square lattice, obtained from
the true half-period product and its real branch rather than a numerical
approximation. -/
theorem ppavSquareWeierstrass_quarter :
    ppavSquarePeriodPair.weierstrassP (1/4) =
      (1 + (Real.sqrt 2 : ℂ))*ppavSquarePeriodPair.weierstrassP (1/2) := by
  let p := ppavSquarePeriodPair.weierstrassP
  let e := p (1/2)
  let z := p (1/4)
  have h₁ : (1/4 : ℂ)+1/2 ∉ ppavSquarePeriodPair.lattice := by
    convert d5Square_re_notMem (x := (3/4 : ℝ)) (by norm_num) (by norm_num) 0 using 1; norm_num
  have hp := ppavSquarePeriodPair.weierstrassP_add_coe (-(1/4 : ℂ))
    ⟨1,ppavSquarePeriodPair.ω₁_mem_lattice⟩
  change p (-(1/4 : ℂ)+1) = p (-(1/4 : ℂ)) at hp
  rw [show -(1/4 : ℂ)+1 = 1/4+1/2 by ring, show p (-(1/4 : ℂ)) = z from ppavSquarePeriodPair.weierstrassP_neg _] at hp
  have h := d5Square_prod_horizontal (1/4) d5Square_quarter_ne h₁
  change (z-e)*(p (1/4+1/2)-e) = 2*e^2 at h
  rw [hp,← pow_two] at h
  have hsq : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hf : ((z-e)-(Real.sqrt 2 : ℂ)*e)*((z-e)+(Real.sqrt 2 : ℂ)*e)=0 := by
    calc
      _ = (z-e)^2-(Real.sqrt 2 : ℂ)^2*e^2 := by ring
      _ = 0 := by rw [h,hsq,sub_self]
  rcases mul_eq_zero.mp hf with hf|hf
  · change z = (1+(Real.sqrt 2 : ℂ))*e
    linear_combination hf
  · have hh := congrArg Complex.re hf
    have hrealE : e.im = 0 := by
      simpa [e,p,Complex.ofReal_div] using d5Square_weierstrass_real (1/2)
    have hepos : 0 < e.re := d5Square_e_pos
    have hzgt : e.re < z.re := d5Square_quarter_gt_e
    have hspos : 0 < Real.sqrt 2 * e.re := mul_pos (Real.sqrt_pos.2 (by norm_num)) hepos
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] at hh
    linarith

/-- Exact square-lattice Weierstrass identity for the two actual marked chords
in the six-component PPAV construction. -/
theorem ppavSquareWeierstrass_chord_difference :
    ppavSquarePeriodPair.weierstrassP (1/4) -
      ppavSquarePeriodPair.weierstrassP (Complex.I/2-1/4) =
      2*(Real.sqrt 2 : ℂ)*ppavSquarePeriodPair.weierstrassP (1/2) := by
  let p := ppavSquarePeriodPair.weierstrassP
  let e := p (1/2)
  let z := p (1/4)
  let w := p (Complex.I/2-1/4)
  have h₀ : -(1/4 : ℂ) ∉ ppavSquarePeriodPair.lattice := by
    intro hn
    exact d5Square_quarter_ne (by simpa using ppavSquarePeriodPair.lattice.neg_mem hn)
  have h₁ : -(1/4 : ℂ)+Complex.I/2 ∉ ppavSquarePeriodPair.lattice := by
    intro hn
    have hm := ppavSquarePeriodPair.lattice.neg_mem hn
    have hq := d5Square_re_notMem (x := (1/4 : ℝ)) (by norm_num) (by norm_num) (-1/2)
    apply hq
    convert hm using 1; push_cast; ring
  have h := d5Square_prod_vertical (-(1/4)) h₀ h₁
  rw [ppavSquarePeriodPair.weierstrassP_neg,show -(1/4 : ℂ)+Complex.I/2 = Complex.I/2-1/4 by ring] at h
  change (z+e)*(w+e) = 2*e^2 at h
  have hz : z = (1+(Real.sqrt 2 : ℂ))*e := ppavSquareWeierstrass_quarter
  have hsq : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hnon : z+e ≠ 0 := by
    intro hh
    have hh' := congrArg Complex.re hh
    have hepos : 0 < e.re := d5Square_e_pos
    have hzgt : e.re < z.re := d5Square_quarter_gt_e
    simp only [Complex.add_re,Complex.zero_re] at hh'
    linarith
  have hw : w = (1-(Real.sqrt 2 : ℂ))*e := by
    apply mul_left_cancel₀ hnon
    calc
      (z+e)*w = 2*e^2-(z+e)*e := by linear_combination h
      _ = (z+e)*((1-(Real.sqrt 2 : ℂ))*e) := by rw [hz]; linear_combination (e^2)*hsq
  change z-w = 2*(Real.sqrt 2 : ℂ)*e
  rw [hz,hw]
  ring

theorem ppavSquareWeierstrass_two_chords_ne :
    ppavSquarePeriodPair.weierstrassP (1/4) ≠
      ppavSquarePeriodPair.weierstrassP (Complex.I/2-1/4) := by
  intro h
  have h' := ppavSquareWeierstrass_chord_difference
  rw [h,sub_self] at h'
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (by
    exact_mod_cast (Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ)<2)))) d5Square_e_ne) h'.symm

end SquarePeriod


section Slice

private theorem d5Transition_comp (yi yj yk y : AbelianCover 3)
    (l₁ l₂ : (ppavPeriodData 3).L₀)
    (hi : (ppavAugMatrix yi y).det ≠ 0)
    (hj : (ppavAugMatrix yj (y+l₁.val)).det ≠ 0) :
    ppavTransitionMat yj yk l₂ (y+l₁.val) * ppavTransitionMat yi yj l₁ y =
      ppavTransitionMat yi yk (l₁+l₂) y := by
  have hkerM : ppavG0 (ppavZCoord (y+l₁.val)) *
      (ppavJTilde10 l₁ y * ppavLocalFrame yi y) = 0 := by
    rw [← Matrix.mul_assoc,ppavG0_intertwine,Matrix.mul_assoc,ppavG0_mul_localFrame hi,Matrix.mul_zero]
  unfold ppavTransitionMat
  calc
    _ = ppavBotProj yk * ppavJTilde10 l₂ (y+l₁.val) *
        (ppavLocalFrame yj (y+l₁.val) *
          (ppavBotProj yj * (ppavJTilde10 l₁ y * ppavLocalFrame yi y))) := by
      simp only [Matrix.mul_assoc]
    _ = ppavBotProj yk * (ppavJTilde10 l₂ (y+l₁.val) * ppavJTilde10 l₁ y) *
        ppavLocalFrame yi y := by
      rw [ppavLocalFrame_mul_botProj_mul hj hkerM]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [ppavJTilde10_add]

private abbrev D5X (g : ℕ) := ComplexTorus (ppavPeriodData g).L₀

private theorem d5CoverProj_three (y : AbelianCover 3) :
    ppavCoverProj 3 (le_refl 3) y = y := by ext k; rfl

private theorem d5ChartLift_mk {g : ℕ} (hg : 3 ≤ g) (i x : D5X g)
    (hx : x ∈ ppavBaseSet hg i) :
    QuotientAddGroup.mk (s := (ppavPeriodData 3).L₀.toAddSubgroup) (ppavChartLift hg i x) =
      ppavTorusProj hg x := by
  let L := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L := (ppavPeriodData g).fiberDiscrete 0
  have h := AppellHumbert.proj_chart L i x hx.1
  exact congrArg (ppavTorusProj hg) h

private theorem d5ChartLift3_mk (i x : D5X 3) (hx : x ∈ ppavBaseSet (le_refl 3) i) :
    QuotientAddGroup.mk (s := (ppavPeriodData 3).L₀.toAddSubgroup)
      (ppavChartLift (le_refl 3) i x) = x := by
  let _ : DiscreteTopology (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberDiscrete 0
  unfold ppavChartLift
  rw [d5CoverProj_three]
  exact AppellHumbert.proj_chart (ppavPeriodData 3).L₀ i x hx.1

private def d5CrossDisp {g : ℕ} (hg : 3 ≤ g) (i : D5X g) (j x : D5X 3) :
    (ppavPeriodData 3).L₀ := by
  classical
  exact if h : ppavTorusSlice hg x ∈ ppavBaseSet hg i ∧ x ∈ ppavBaseSet (le_refl 3) j then
    ⟨ppavChartLift (le_refl 3) j x - ppavChartLift hg i (ppavTorusSlice hg x),
      QuotientAddGroup.eq_iff_sub_mem.1
        ((d5ChartLift3_mk j x h.2).trans
          ((d5ChartLift_mk hg i (ppavTorusSlice hg x) h.1).trans
            (ppavTorusProj_comp_slice hg x)).symm)⟩
  else 0

private theorem d5CrossDisp_val {g : ℕ} (hg : 3 ≤ g) (i : D5X g) (j x : D5X 3)
    (hi : ppavTorusSlice hg x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j) :
    (d5CrossDisp hg i j x).val = ppavChartLift (le_refl 3) j x -
      ppavChartLift hg i (ppavTorusSlice hg x) := by
  have h : ppavTorusSlice hg x ∈ ppavBaseSet hg i ∧ x ∈ ppavBaseSet (le_refl 3) j := ⟨hi,hj⟩
  simp only [d5CrossDisp,dite_eq_left h]

private theorem d5Disp3_val {g : ℕ} (hg : 3 ≤ g) (i j x : D5X g)
    (hi : x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet hg j) :
    (ppavDisp3 hg i j x).val = ppavChartLift hg j x-ppavChartLift hg i x := by
  let _ : DiscreteTopology (ppavPeriodData g).L₀ := (ppavPeriodData g).fiberDiscrete 0
  change ppavCoverProj g hg (AppellHumbert.displacement (ppavPeriodData g).L₀ i j x).val =
    ppavCoverProj g hg (AppellHumbert.chart (ppavPeriodData g).L₀ j x) -
    ppavCoverProj g hg (AppellHumbert.chart (ppavPeriodData g).L₀ i x)
  rw [AppellHumbert.displacement_val _ _ _ _ ⟨hi.1,hj.1⟩,map_sub]

private def d5CrossTransition {g : ℕ} (hg : 3 ≤ g) (i : D5X g) (j x : D5X 3) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter (le_refl 3) j)
    (d5CrossDisp hg i j x) (ppavChartLift hg i (ppavTorusSlice hg x))

private theorem d5CrossTransition_det {g : ℕ} (hg : 3 ≤ g) (i : D5X g) (j x : D5X 3)
    (hi : ppavTorusSlice hg x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j) :
    (d5CrossTransition hg i j x).det ≠ 0 := by
  unfold d5CrossTransition
  have hiDet : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i (ppavTorusSlice hg x))).det ≠ 0 := hi.2
  rw [ppavTransitionMat_det_ratio _ _ _ _ hiDet,d5CrossDisp_val _ _ _ _ hi hj]
  rw [show ppavChartLift hg i (ppavTorusSlice hg x) +
      (ppavChartLift (le_refl 3) j x-ppavChartLift hg i (ppavTorusSlice hg x)) =
      ppavChartLift (le_refl 3) j x by abel]
  exact div_ne_zero hj.2 hi.2

private theorem d5CrossTransition_left {g : ℕ} (hg : 3 ≤ g) (i i' : D5X g) (j x : D5X 3)
    (hi : ppavTorusSlice hg x ∈ ppavBaseSet hg i)
    (hi' : ppavTorusSlice hg x ∈ ppavBaseSet hg i')
    (hj : x ∈ ppavBaseSet (le_refl 3) j) :
    d5CrossTransition hg i' j x *
      ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg i')
        (ppavDisp3 hg i i' (ppavTorusSlice hg x)) (ppavChartLift hg i (ppavTorusSlice hg x)) =
    d5CrossTransition hg i j x := by
  have hlift : ppavChartLift hg i (ppavTorusSlice hg x) +
      (ppavDisp3 hg i i' (ppavTorusSlice hg x)).val =
      ppavChartLift hg i' (ppavTorusSlice hg x) := by
    rw [d5Disp3_val _ _ _ _ hi hi']; abel
  have hd : ppavDisp3 hg i i' (ppavTorusSlice hg x) + d5CrossDisp hg i' j x =
      d5CrossDisp hg i j x := by
    apply Subtype.ext
    change (ppavDisp3 hg i i' (ppavTorusSlice hg x)).val + (d5CrossDisp hg i' j x).val =
      (d5CrossDisp hg i j x).val
    rw [d5Disp3_val _ _ _ _ hi hi',d5CrossDisp_val _ _ _ _ hi' hj,d5CrossDisp_val _ _ _ _ hi hj]
    abel
  unfold d5CrossTransition
  have hiDet : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i (ppavTorusSlice hg x))).det ≠ 0 := hi.2
  have hjDet : (ppavAugMatrix (ppavChartCenter hg i')
    (ppavChartLift hg i (ppavTorusSlice hg x) + (ppavDisp3 hg i i' (ppavTorusSlice hg x)).val)).det ≠ 0 := by
    rw [hlift]; exact hi'.2
  rw [← hlift,d5Transition_comp _ _ _ _ _ _ hiDet hjDet,hd]

private theorem d5CrossTransition_right {g : ℕ} (hg : 3 ≤ g) (i : D5X g) (j j' x : D5X 3)
    (hi : ppavTorusSlice hg x ∈ ppavBaseSet hg i)
    (hj : x ∈ ppavBaseSet (le_refl 3) j) (hj' : x ∈ ppavBaseSet (le_refl 3) j') :
    ppavTransitionMat (ppavChartCenter (le_refl 3) j) (ppavChartCenter (le_refl 3) j')
        (ppavDisp3 (le_refl 3) j j' x) (ppavChartLift (le_refl 3) j x) *
      d5CrossTransition hg i j x = d5CrossTransition hg i j' x := by
  have hlift : ppavChartLift hg i (ppavTorusSlice hg x) + (d5CrossDisp hg i j x).val =
      ppavChartLift (le_refl 3) j x := by
    rw [d5CrossDisp_val _ _ _ _ hi hj]; abel
  have hd : d5CrossDisp hg i j x + ppavDisp3 (le_refl 3) j j' x =
      d5CrossDisp hg i j' x := by
    apply Subtype.ext
    change (d5CrossDisp hg i j x).val + (ppavDisp3 (le_refl 3) j j' x).val =
      (d5CrossDisp hg i j' x).val
    rw [d5CrossDisp_val _ _ _ _ hi hj,d5Disp3_val _ _ _ _ hj hj',d5CrossDisp_val _ _ _ _ hi hj']
    abel
  unfold d5CrossTransition
  have hiDet : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i (ppavTorusSlice hg x))).det ≠ 0 := hi.2
  have hjDet : (ppavAugMatrix (ppavChartCenter (le_refl 3) j)
    (ppavChartLift hg i (ppavTorusSlice hg x) + (d5CrossDisp hg i j x).val)).det ≠ 0 := by
    rw [hlift]; exact hj.2
  rw [← hlift,d5Transition_comp _ _ _ _ _ _ hiDet hjDet,hd]

set_option maxHeartbeats 1000000 in
private theorem d5CrossTransition_contMDiffAt {g : ℕ} (hg : 3 ≤ g) (i : D5X g) (j x : D5X 3)
    (hi : ppavTorusSlice hg x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j)
    (a b : Fin 4) :
    letI : DiscreteTopology (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace (ppavPeriodData 3).L₀
    ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞ (fun x => d5CrossTransition hg i j x a b) x := by
  let L := (ppavPeriodData 3).L₀
  let Lg := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
  let _ : DiscreteTopology Lg := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace L
  let _ : ChartedSpace (AbelianCover g) (D5X g) := torusChartedSpace Lg
  let _ : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ (D5X 3) :=
    have : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) (D5X 3) := torus_isManifold L
    IsManifold.of_le le_top
  let _ : IsManifold 𝓘(ℂ,AbelianCover g) ∞ (D5X g) :=
    have : IsManifold 𝓘(ℂ,AbelianCover g) (⊤ : ℕ∞ω) (D5X g) := torus_isManifold Lg
    IsManifold.of_le le_top
  let V := (ppavTorusSlice hg) ⁻¹' ppavBaseSet hg i ∩ ppavBaseSet (le_refl 3) j
  have hopen : IsOpen V :=
    ((isOpen_ppavBaseSet hg i).preimage (ppavTorusSlice_holomorphic hg).continuous).inter
      (isOpen_ppavBaseSet (le_refl 3) j)
  let f := fun y : D5X 3 => ppavChartLift (le_refl 3) j y
  let k := fun y : D5X 3 => ppavChartLift hg i (ppavTorusSlice hg y)
  have hf : ContinuousOn f V := by
    unfold f ppavChartLift
    apply (ppavCoverProj 3 (le_refl 3)).continuous.comp_continuousOn
    exact (AppellHumbert.chart L j).continuousOn.mono (fun _ hy => hy.2.1)
  have hk : ContinuousOn k V := by
    unfold k ppavChartLift
    apply (ppavCoverProj g hg).continuous.comp_continuousOn
    exact (AppellHumbert.chart Lg i).continuousOn.comp (ppavTorusSlice_holomorphic hg).continuous.continuousOn
      (fun _ hy => hy.1.1)
  have hdisp := eventually_eq_add_of_lattice_displacement (L := L) hopen hf hk
    (fun y hy => by rw [← d5CrossDisp_val hg i j y hy.1 hy.2]; exact (d5CrossDisp hg i j y).property)
    (show x ∈ V from ⟨hi,hj⟩)
  have hde : d5CrossDisp hg i j =ᶠ[𝓝 x] fun _ => d5CrossDisp hg i j x := by
    filter_upwards [hdisp,hopen.mem_nhds (show x ∈ V from ⟨hi,hj⟩)] with y h hy
    have hyi : ppavTorusSlice hg y ∈ ppavBaseSet hg i := hy.1
    have hyj : y ∈ ppavBaseSet (le_refl 3) j := hy.2
    have h1 : (d5CrossDisp hg i j y).val = f y-k y := d5CrossDisp_val hg i j y hyi hyj
    have h2 : (d5CrossDisp hg i j x).val = f x-k x := d5CrossDisp_val hg i j x hi hj
    have h3 : f y-k y=f x-k x := by rw [h]; abel
    exact Subtype.ext (h1.trans (h3.trans h2.symm))
  have hchart : ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,AbelianCover g) ∞
      (fun y => AppellHumbert.chart Lg i (ppavTorusSlice hg y)) x :=
    ((contMDiffOn_chart (I := 𝓘(ℂ,AbelianCover g)) (n := ∞) (x := i)).contMDiffAt
      ((AppellHumbert.chart Lg i).open_source.mem_nhds hi.1)).comp x
        (ppavTorusSlice_holomorphic hg).contMDiffAt
  have htr := (contDiffAt_ppavTransitionCLM g hg (ppavChartCenter hg i)
    (ppavChartCenter (le_refl 3) j) (d5CrossDisp hg i j x) hi.2).contMDiffAt.comp x hchart
  have hv := htr.clm_apply (contMDiffAt_const (c := Pi.single b (1 : ℂ)))
  have hentry := (ContinuousLinearMap.proj (R := ℂ) a).contMDiff.contMDiffAt.comp x hv
  apply hentry.congr_of_eventuallyEq
  filter_upwards [hde] with y hy
  change d5CrossTransition hg i j y a b = (ppavMatrixToCLM4
    (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter (le_refl 3) j)
      (d5CrossDisp hg i j x) (ppavChartLift hg i (ppavTorusSlice hg y)))
      (Pi.single b 1)) a
  rw [ppavMatrixToCLM4_apply,← hy]
  simp [d5CrossTransition,Matrix.mulVec, dotProduct,Pi.single_apply]


private def d5SliceFiber {g : ℕ} (hg : 3 ≤ g) (x : D5X 3) :
    ppavWitnessBundle g hg (ppavTorusSlice hg x) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x :=
  Matrix.toLin' (d5CrossTransition hg (ppavTorusSlice hg x) x x)

private theorem d5SliceFiber_bij {g : ℕ} (hg : 3 ≤ g) (x : D5X 3) :
    Function.Bijective (d5SliceFiber hg x) := by
  have hdet := d5CrossTransition_det hg (ppavTorusSlice hg x) x x
    (self_mem_ppavBaseSet hg _) (self_mem_ppavBaseSet (le_refl 3) _)
  have hinj : Function.Injective (Matrix.toLin' (d5CrossTransition hg (ppavTorusSlice hg x) x x)) := by
    rw [← LinearMap.ker_eq_bot,Matrix.ker_toLin'_eq_bot_iff]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  change Function.Bijective (Matrix.toLin' (d5CrossTransition hg (ppavTorusSlice hg x) x x))
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

/-- Matrix formula for the actual central-fiber map in arbitrary source and
target bundle trivializations. -/
private theorem d5SliceFiber_local {g : ℕ} (hg : 3 ≤ g) (i : D5X g) (j x : D5X 3)
    (hi : ppavTorusSlice hg x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j)
    (v : ppavWitnessBundle g hg (ppavTorusSlice hg x)) :
    (trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle 3 (le_refl 3)) j).continuousLinearMapAt ℂ x
      (d5SliceFiber hg x v) =
    ppavMatrixToCLM4 (d5CrossTransition hg i j x)
      ((trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) i).continuousLinearMapAt ℂ
        (ppavTorusSlice hg x) v) := by
  rw [(ppavBundleCore 3 (le_refl 3)).trivializationAt_continuousLinearMapAt hj,
    (ppavBundleCore g hg).trivializationAt_continuousLinearMapAt hi]
  change ppavMatrixToCLM4
    (ppavTransitionMat (ppavChartCenter (le_refl 3) x) (ppavChartCenter (le_refl 3) j)
      (ppavDisp3 (le_refl 3) x j x) (ppavChartLift (le_refl 3) x x))
    (Matrix.toLin' (d5CrossTransition hg (ppavTorusSlice hg x) x x) v) =
    ppavMatrixToCLM4 (d5CrossTransition hg i j x) (ppavMatrixToCLM4
      (ppavTransitionMat (ppavChartCenter hg (ppavTorusSlice hg x)) (ppavChartCenter hg i)
        (ppavDisp3 hg (ppavTorusSlice hg x) i (ppavTorusSlice hg x))
        (ppavChartLift hg (ppavTorusSlice hg x) (ppavTorusSlice hg x))) v)
  let w : Fin 4 → ℂ := v
  change ppavMatrixToCLM4 _ (Matrix.toLin' _ w) = ppavMatrixToCLM4 _ (ppavMatrixToCLM4 _ w)
  simp only [ppavMatrixToCLM4_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec]
  rw [d5CrossTransition_right _ _ _ _ _ (self_mem_ppavBaseSet hg _) (self_mem_ppavBaseSet (le_refl 3) _) hj,
    d5CrossTransition_left _ _ _ _ _ (self_mem_ppavBaseSet hg _) hi hj]

/-- Pullback along the actual zero-section slice of the period family
preserves the full Čech twisted extension predicate. -/
theorem ppavTwisted_extension_slice (g : ℕ) (hg : 3 ≤ g) (U : Set ℂ) :
    ExtendsAsTwistedHolomorphicBundle (ppavPeriodData g) (ppavAnalyticTotalSpace g)
      (ppavWitnessBundle g hg) U →
    ExtendsAsTwistedHolomorphicBundle (ppavPeriodData 3) (ppavAnalyticTotalSpace 3)
      (ppavWitnessBundle 3 (le_refl 3)) U := by
  let F := ppavPeriodData g
  let T := ppavAnalyticTotalSpace g
  let E := ppavWitnessBundle g hg
  let F3 := ppavPeriodData 3
  let T3 := ppavAnalyticTotalSpace 3
  let E3 := ppavWitnessBundle 3 (le_refl 3)
  let _ : DiscreteTopology F.L₀ := F.fiberDiscrete 0
  let _ : DiscreteTopology F3.L₀ := F3.fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (D5X g) := torusChartedSpace F.L₀
  let _ : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace F3.L₀
  let _ : IsManifold 𝓘(ℂ,AbelianCover g) ∞ (D5X g) :=
    have : IsManifold 𝓘(ℂ,AbelianCover g) (⊤ : ℕ∞ω) (D5X g) := torus_isManifold F.L₀
    IsManifold.of_le le_top
  let _ : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ (D5X 3) :=
    have : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) (D5X 3) := torus_isManifold F3.L₀
    IsManifold.of_le le_top
  intro h
  change ExtendsAsTwistedHolomorphicBundle F T E U at h
  unfold ExtendsAsTwistedHolomorphicBundle at h
  obtain ⟨I,W,θ,Φ,ψ,frames,hOpen,hSub,hCover,hθ,hθne,hΦ,hΦunit,hCocycle,hψ,hψne,
    hBij,hFrame,hCompat⟩ := h
  let S := ppavSlice hg
  let s := ppavTorusSlice hg
  have hS := ppavSlice_holomorphic hg
  have hs := ppavTorusSlice_holomorphic hg
  have hι (x : D5X 3) : S (T3.ι 0 x) = T.ι 0 (s x) := ppavSlice_ι_zero hg x
  let O : I → Set (PPAVTotalSpace 3) := fun α => S ⁻¹' W α
  have hpre (α : I) (x : D5X 3) : x ∈ T3.ι 0 ⁻¹' O α ↔ s x ∈ T.ι 0 ⁻¹' W α := by
    change S (T3.ι 0 x) ∈ W α ↔ T.ι 0 (s x) ∈ W α
    rw [hι]
  let frames' (α : I) (x : D5X 3) := (d5SliceFiber hg x).comp (frames α (s x))
  change ExtendsAsTwistedHolomorphicBundle F3 T3 E3 U
  unfold ExtendsAsTwistedHolomorphicBundle
  refine ⟨I,O,(fun α β γ y => θ α β γ (S y)),(fun α β y => Φ α β (S y)),
    (fun α β x => ψ α β (s x)),frames',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro α; exact (hOpen α).preimage hS.continuous
  · intro α y hy
    change T3.proj y ∈ U
    rw [← ppavSlice_proj hg y]
    exact hSub α hy
  · intro y hy
    have hSy : S y ∈ T.proj ⁻¹' U := by
      change T.proj (S y) ∈ U
      rw [ppavSlice_proj]
      exact hy
    obtain ⟨α,hα⟩ := Set.mem_iUnion.1 (hCover hSy)
    exact Set.mem_iUnion.2 ⟨α,hα⟩
  · intro α β γ
    exact (hθ α β γ).comp hS.contMDiffOn (fun _ hy => hy)
  · intro α β γ y hy
    exact hθne α β γ (S y) hy
  · intro α β a b
    exact (hΦ α β a b).comp hS.contMDiffOn (fun _ hy => hy)
  · intro α β y hy
    exact hΦunit α β (S y) hy
  · intro α β γ y hy
    exact hCocycle α β γ (S y) hy
  · intro α β
    apply (hψ α β).comp hs.contMDiffOn
    intro x hx
    exact ⟨(hpre α x).1 hx.1,(hpre β x).1 hx.2⟩
  · intro α β x hx
    exact hψne α β (s x) ⟨(hpre α x).1 hx.1,(hpre β x).1 hx.2⟩
  · intro α x hx
    exact (d5SliceFiber_bij hg x).comp (hBij α (s x) ((hpre α x).1 hx))
  · intro α j a b x hx
    have hj : x ∈ ppavBaseSet (le_refl 3) j := hx.2
    let i := s x
    have hi : s x ∈ ppavBaseSet hg i := self_mem_ppavBaseSet hg _
    have hW := (hpre α x).1 hx.1
    have hO₀ : IsOpen ((T.ι 0 ⁻¹' W α) ∩ (trivializationAt (Fin 4 → ℂ) E i).baseSet) :=
      ((hOpen α).preimage (T.ι_holomorphic 0 (Metric.mem_ball_self F.ε_pos)).continuous).inter
        (trivializationAt (Fin 4 → ℂ) E i).open_baseSet
    have hm (k : Fin 4) := ((hFrame α i k b).contMDiffAt
      (hO₀.mem_nhds ⟨hW,hi⟩)).comp x hs.contMDiffAt
    let z (y : D5X 3) := (trivializationAt (Fin 4 → ℂ) E i).continuousLinearMapAt ℂ (s y)
      (frames α (s y) (Pi.single b (1 : ℂ)))
    have hsum : ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞
        (fun y => ∑ k : Fin 4, d5CrossTransition hg i j y a k * z y k) x := by
      exact ContMDiffAt.sum fun k _ => (d5CrossTransition_contMDiffAt hg i j x hi hj a k).mul (hm k)
    apply ContMDiffAt.contMDiffWithinAt
    apply hsum.congr_of_eventuallyEq
    filter_upwards [((isOpen_ppavBaseSet hg i).preimage hs.continuous).mem_nhds hi,
      (isOpen_ppavBaseSet (le_refl 3) j).mem_nhds hj] with y hyi hyj
    have hh := congrFun (d5SliceFiber_local hg i j y hyi hyj (frames α (s y) (Pi.single b 1))) a
    rw [ppavMatrixToCLM4_apply,Matrix.mulVec,dotProduct] at hh
    exact hh
  · intro α β x hx
    have h := hCompat α β (s x) ⟨(hpre α x).1 hx.1,(hpre β x).1 hx.2⟩
    change (d5SliceFiber hg x).comp (frames β (s x)) =
      ((d5SliceFiber hg x).comp (frames α (s x))).comp
        (ψ α β (s x) • Matrix.toLin' (Φ α β (S (T3.ι 0 x))))
    rw [hι,h,LinearMap.comp_assoc]

end Slice



section HolomorphicFourthRoot

/-- A continuous inverse fourth root on an open complex-manifold domain is
holomorphic. The argument is local comparison with the principal root in a
neighborhood of one, using the discreteness of the four phases. -/
private theorem d5ContinuousInverseRoot_holomorphic {E X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    {s : Set X} (hs : IsOpen s) {f r : X → ℂ} {x : X} (hx : x ∈ s)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ f x) (hr : ContinuousOn r s)
    (hfne : ∀ y ∈ s, f y ≠ 0) (hrpow : ∀ y ∈ s, r y^4 = (f y)⁻¹) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ r x := by
  let q (y : X) := f y/f x
  have hq : q x=1 := div_self (hfne x hx)
  have hqs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ q x := hf.div_const _
  let rLoc (y : X) := r x * ppavInvFourthRoot (q y)
  have hrx : r x ≠ 0 := by
    intro h
    have h' := hrpow x hx
    rw [h,zero_pow (by norm_num : (4:ℕ) ≠ 0)] at h'
    exact inv_ne_zero (hfne x hx) h'.symm
  have hrlx : rLoc x=r x := by simp [rLoc,hq]
  have hrl : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ rLoc x := by
    have hrAt : ContDiffAt ℂ ∞ ppavInvFourthRoot (q x) :=
      contDiffAt_ppavInvFourthRoot (by rw [hq]; exact Complex.one_mem_slitPlane)
    exact contMDiffAt_const.mul (hrAt.contMDiffAt.comp x hqs)
  let phase (y : X) := r y / rLoc y
  have hph : ContinuousAt phase x :=
    (hr.continuousAt (hs.mem_nhds hx)).div hrl.continuousAt (by simpa only [hrlx] using hrx)
  have hphx : phase x=1 := by simp [phase,hrlx,hrx]
  have hnmem : (1 : ℂ) ∉ ({-1,Complex.I,-Complex.I} : Set ℂ) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    refine ⟨by norm_num,?_,?_⟩
    · intro h; have := congrArg Complex.re h; norm_num at this
    · intro h; have := congrArg Complex.re h; norm_num at this
  have hOpen : IsOpen ({-1,Complex.I,-Complex.I} : Set ℂ)ᶜ :=
    (show ({-1,Complex.I,-Complex.I} : Set ℂ).Finite by simp).isClosed.isOpen_compl
  have hEv := hph.eventually_mem (hOpen.mem_nhds (show phase x∈_ from by rw [hphx]; exact hnmem))
  have hEq : r =ᶠ[𝓝 x] rLoc := by
    filter_upwards [hs.mem_nhds hx,hEv] with y hy hyph
    have hq0 : q y ≠ 0 := div_ne_zero (hfne y hy) (hfne x hx)
    have hLocPow : rLoc y^4=(f y)⁻¹ := by
      unfold rLoc
      rw [mul_pow,hrpow x hx,ppavInvFourthRoot_pow hq0]
      unfold q
      field_simp [hfne x hx,hfne y hy]
    have hPhiPow : phase y^4=1 := by
      unfold phase
      rw [div_pow,hrpow y hy,hLocPow,div_self (inv_ne_zero (hfne y hy))]
    have hMem := ppavFourthRoot_mem hPhiPow
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hMem
    have hpOne : phase y=1 := by
      rcases hMem with h|h
      · exact h
      · exact (hyph (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h)).elim
    exact (div_eq_one_iff_eq (mul_ne_zero hrx (ppavInvFourthRoot_ne_zero _))).mp hpOne
  exact hrl.congr_of_eventuallyEq hEq

end HolomorphicFourthRoot



section CechUntwisting

private theorem d5FourRoot_nonzero {z : ℂ} (h : z^4=1) : z ≠ 0 := by
  intro hz; simp [hz] at h

private theorem d5FourRoot_const {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsPreconnected s) (f : Y → ℂ) (hf : ContinuousOn f s)
    (hpow : ∀ x ∈ s, f x^4=1) (x₀ : Y) (h₀ : x₀∈s) :
    ∀ x∈s, f x=f x₀ := by
  have hn := d5FourRoot_nonzero (hpow x₀ h₀)
  intro x hx
  have h := ppavFourthRoot_eq_one_of_preconnected hs (fun y => f y/f x₀)
    (hf.div_const _) (fun y hy => by rw [div_pow,hpow y hy,hpow x₀ h₀,one_div,inv_one])
    h₀ (div_self hn) x hx
  exact (div_eq_one_iff_eq hn).mp h

/-- The central scalar fourth-root phase must be restored on each connected
pair. It is not valid to simply discard the given central scalar cochain.
The roots may be built on simply connected overlaps by local principal
branches. -/
private theorem d5UntwistCech_with_roots
    {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)]
    (ι : Y → X) (hι : Continuous ι) (W : I → Set X)
    (Φ : I → I → X → Matrix (Fin 4) (Fin 4) ℂ)
    (θ : I → I → I → X → ℂ) (ψ : I → I → Y → ℂ)
    (frames : I → ∀ y, (Fin 4 → ℂ) →ₗ[ℂ] V y)
    (r : I → I → X → ℂ)
    (hrcont : ∀ α β, ContinuousOn (r α β) (W α∩W β))
    (hrpow : ∀ α β, ∀ y∈W α∩W β, r α β y^4=(Φ α β y).det⁻¹)
    (hθ : ∀ α β γ, ContinuousOn (θ α β γ) (W α∩W β∩W γ))
    (hψ : ∀ α β, ContinuousOn (ψ α β) (ι ⁻¹' (W α∩W β)))
    (hdet : ∀ α β, ∀ y∈W α∩W β, (Φ α β y).det ≠ 0)
    (hcomp : ∀ α β γ, ∀ y∈W α∩W β∩W γ, Φ α β y*Φ β γ y=θ α β γ y • Φ α γ y)
    (hcentral_det : ∀ α β, ∀ x∈ι ⁻¹' (W α∩W β), ψ α β x^4*(Φ α β (ι x)).det=1)
    (hframe : ∀ α, ∀ x∈ι ⁻¹' W α, Function.Injective (frames α x))
    (hcompat : ∀ α β, ∀ x∈ι ⁻¹' (W α∩W β),
      frames β x=(frames α x).comp (ψ α β x • Matrix.toLin' (Φ α β (ι x))))
    (hpairs : ∀ α β, IsPreconnected (ι ⁻¹' (W α∩W β)))
    (htriples : ∀ α β γ, IsPreconnected (W α∩W β∩W γ))
    (hcenter : ∀ α β γ, (W α∩W β∩W γ).Nonempty → (ι ⁻¹' (W α∩W β∩W γ)).Nonempty) :
    ∃ phase : I → I → ℂ,
      (∀ α β, phase α β^4=1) ∧
      (∀ α β, ∀ y∈W α∩W β, ((phase α β*r α β y) • Φ α β y).det=1) ∧
      (∀ α β γ, ∀ y∈W α∩W β∩W γ,
        ((phase α β*r α β y) • Φ α β y) *
          ((phase β γ*r β γ y) • Φ β γ y) =
            (phase α γ*r α γ y) • Φ α γ y) ∧
      (∀ α β, ∀ x∈ι ⁻¹' (W α∩W β),
        frames β x=(frames α x).comp
          (Matrix.toLin' ((phase α β*r α β (ι x)) • Φ α β (ι x)))) := by
  classical
  have hrne (α β : I) (y : X) (hy : y∈W α∩W β) : r α β y ≠ 0 := by
    intro h
    have h' := hrpow α β y hy
    rw [h,zero_pow (by norm_num : (4:ℕ)≠0)] at h'
    exact inv_ne_zero (hdet α β y hy) h'.symm
  let p (α β : I) (x : Y) := ψ α β x / r α β (ι x)
  have hpcont (α β : I) : ContinuousOn (p α β) (ι ⁻¹' (W α∩W β)) :=
    (hψ α β).div ((hrcont α β).comp hι.continuousOn (fun _ hy => hy))
      (fun x hx => hrne α β (ι x) hx)
  have hppow (α β : I) (x : Y) (hx : x∈ι ⁻¹' (W α∩W β)) : p α β x^4=1 := by
    unfold p
    rw [div_pow,hrpow α β (ι x) hx,div_inv_eq_mul]
    exact hcentral_det α β x hx
  let phase (α β : I) := if h : (ι ⁻¹' (W α∩W β)).Nonempty then p α β h.choose else 1
  have hPhase (α β : I) : phase α β^4=1 := by
    unfold phase
    split_ifs with h
    · exact hppow α β h.choose h.choose_spec
    · simp
  have hphase_eq (α β : I) (x : Y) (hx : x∈ι ⁻¹' (W α∩W β)) : phase α β=p α β x := by
    have h : (ι ⁻¹' (W α∩W β)).Nonempty := ⟨x,hx⟩
    unfold phase
    rw [dite_eq_left h]
    exact (d5FourRoot_const (hpairs α β) (p α β) (hpcont α β) (hppow α β)
      h.choose h.choose_spec x hx).symm
  let q (α β : I) (y : X) := phase α β*r α β y
  have hqne (α β : I) (y : X) (hy : y∈W α∩W β) : q α β y ≠ 0 :=
    mul_ne_zero (d5FourRoot_nonzero (hPhase α β)) (hrne α β y hy)
  let M (α β : I) (y : X) := q α β y • Φ α β y
  have hMdet (α β : I) (y : X) (hy : y∈W α∩W β) : (M α β y).det=1 := by
    unfold M q
    rw [Matrix.det_smul,Fintype.card_fin,mul_pow,hPhase,one_mul,hrpow α β y hy,inv_mul_cancel₀ (hdet α β y hy)]
  have hMframe (α β : I) (x : Y) (hx : x∈ι ⁻¹' (W α∩W β)) :
      frames β x=(frames α x).comp (Matrix.toLin' (M α β (ι x))) := by
    rw [hcompat α β x hx]
    congr 1
    unfold M q
    rw [hphase_eq α β x hx]
    unfold p
    rw [div_mul_cancel₀ _ (hrne α β (ι x) hx),map_smul]
  refine ⟨phase,hPhase,hMdet,?_,hMframe⟩
  intro α β γ y hy
  let twist (w : X) := q α β w * q β γ w * θ α β γ w / q α γ w
  have htw (w : X) (hw : w∈W α∩W β∩W γ) :
      M α β w*M β γ w=twist w • M α γ w := by
    unfold M twist
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hcomp α β γ w hw,smul_smul,smul_smul]
    congr 1
    field_simp [hqne α γ w ⟨hw.1.1,hw.2⟩]
  have htwPow (w : X) (hw : w∈W α∩W β∩W γ) : twist w^4=1 := by
    have hleft : (M α β w*M β γ w).det=1 := by
      rw [Matrix.det_mul,hMdet α β w hw.1,hMdet β γ w ⟨hw.1.2,hw.2⟩,one_mul]
    have hright : (twist w • M α γ w).det=twist w^4 := by
      rw [Matrix.det_smul,Fintype.card_fin,hMdet α γ w ⟨hw.1.1,hw.2⟩,mul_one]
    exact hright.symm.trans ((congrArg Matrix.det (htw w hw)).symm.trans hleft)
  have htwCont : ContinuousOn twist (W α∩W β∩W γ) := by
    have hq (α β : I) : ContinuousOn (q α β) (W α∩W β) := continuousOn_const.mul (hrcont α β)
    exact (((hq α β).mono (fun _ hw => hw.1)).mul
      ((hq β γ).mono (fun _ hw => ⟨hw.1.2,hw.2⟩)) |>.mul (hθ α β γ)).div
      ((hq α γ).mono (fun _ hw => ⟨hw.1.1,hw.2⟩)) (fun w hw => hqne α γ w ⟨hw.1.1,hw.2⟩)
  obtain ⟨x,hx⟩ := hcenter α β γ ⟨y,hy⟩
  have hx' : ι x∈W α∩W β∩W γ := hx
  have hh : M α β (ι x)*M β γ (ι x)=M α γ (ι x) := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    apply LinearMap.ext
    intro v
    apply hframe α x hx'.1.1
    have h₁ := congrArg (fun f : (Fin 4 → ℂ) →ₗ[ℂ] V x => f (Matrix.toLin' (M β γ (ι x)) v))
      (hMframe α β x hx'.1)
    have h₂ := congrArg (fun f : (Fin 4 → ℂ) →ₗ[ℂ] V x => f v) (hMframe β γ x ⟨hx'.1.2,hx'.2⟩)
    have h₃ := congrArg (fun f : (Fin 4 → ℂ) →ₗ[ℂ] V x => f v) (hMframe α γ x ⟨hx'.1.1,hx'.2⟩)
    exact h₁.symm.trans (h₂.symm.trans h₃)
  have htwOne : twist (ι x)=1 := by
    have heq := (htw (ι x) hx').symm.trans hh
    have hNon : M α γ (ι x) ≠ 0 := by
      intro h0
      have hd := hMdet α γ (ι x) ⟨hx'.1.1,hx'.2⟩
      rw [h0,Matrix.det_zero] at hd
      exact zero_ne_one hd
    have hz : (twist (ι x)-1) • M α γ (ι x)=0 := by
      rw [sub_smul,one_smul,heq,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hNon)
  have ht1 := ppavFourthRoot_eq_one_of_preconnected (htriples α β γ) twist htwCont htwPow hx' htwOne y hy
  exact (htw y hy).trans (by rw [ht1,one_smul])

end CechUntwisting



section GoodBalls

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Submodule ℤ V) [DiscreteTopology L]

omit [NormedSpace ℝ V] in
/-- A discrete central period lattice has a strictly positive injectivity
scale, used for all the lift balls. -/
private theorem d5Lattice_separation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : V, v ∈ L → ‖v‖ < ε → v = 0 := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L))
    0 (Set.mem_singleton _)
  refine ⟨ε,hε,fun v hv hn => ?_⟩
  have h : (⟨v,hv⟩ : L) ∈ Metric.ball 0 ε := by
    change dist v 0 < ε
    simpa [dist_eq_norm] using hn
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp (hball h))

omit [DiscreteTopology L] in
/-- Any nonempty intersection of finitely many sufficiently small quotient
balls is the injective projection of a convex intersection of aligned lift
balls. The bound is uniform but the individual radii can vary. -/
private theorem d5GoodBallIntersection {I : Type*} [Finite I] [Nonempty I]
    (c : I → V) (r : I → ℝ) {ε : ℝ}
    (hsep : ∀ v : V, v ∈ L → ‖v‖ < ε → v = 0)
    (hr : ∀ i, 4*r i < ε)
    (hN : (⋂ i, (QuotientAddGroup.mk (s := L.toAddSubgroup)) '' Metric.ball (c i) (r i)).Nonempty) :
    ∃ D : Set V, Convex ℝ D ∧ IsOpen D ∧ D.Nonempty ∧
      (QuotientAddGroup.mk (s := L.toAddSubgroup)) '' D =
        ⋂ i, (QuotientAddGroup.mk (s := L.toAddSubgroup)) '' Metric.ball (c i) (r i) ∧
      Set.InjOn (QuotientAddGroup.mk (s := L.toAddSubgroup)) D := by
  classical
  let q : V → ComplexTorus L := QuotientAddGroup.mk
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨x,hx⟩ := hN
  choose u hu hq using (fun i => Set.mem_iInter.mp hx i)
  let δ (i : I) := u i₀-u i
  have hδ (i : I) : δ i ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 ((hq i₀).trans (hq i).symm)
  let D := ⋂ i, Metric.ball (c i+δ i) (r i)
  have hD : u i₀ ∈ D := by
    apply Set.mem_iInter.mpr
    intro i
    have h := hu i
    change dist (u i₀) (c i+δ i) < r i
    rw [dist_eq_norm,show u i₀-(c i+δ i) = u i-c i by unfold δ; abel]
    simpa [dist_eq_norm] using h
  have hDconv : Convex ℝ D := convex_iInter fun i => convex_ball _ _
  have hDopen : IsOpen D := isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hshift (w : V) (i : I) : w ∈ Metric.ball (c i+δ i) (r i) ↔
      w-δ i ∈ Metric.ball (c i) (r i) := by
    simp only [Metric.mem_ball,dist_eq_norm]
    rw [show w-δ i-c i=w-(c i+δ i) by abel]
  have hqshift (w : V) (i : I) : q (w-δ i) = q w := by
    apply QuotientAddGroup.eq_iff_sub_mem.2
    change w-δ i-w ∈ L
    convert L.neg_mem (hδ i) using 1; abel
  have himg : q '' D = ⋂ i, q '' Metric.ball (c i) (r i) := by
    apply Set.Subset.antisymm
    · rintro y ⟨w,hw,rfl⟩
      apply Set.mem_iInter.mpr
      intro i
      exact ⟨w-δ i,(hshift w i).mp (Set.mem_iInter.mp hw i),hqshift w i⟩
    · intro y hy
      choose v hv hqv using fun i => Set.mem_iInter.mp hy i
      refine ⟨v i₀,Set.mem_iInter.mpr ?_,hqv i₀⟩
      intro i
      have hδ' : v i₀-v i ∈ L := QuotientAddGroup.eq_iff_sub_mem.1
        ((hqv i₀).trans (hqv i).symm)
      have hmem : (v i₀-v i)-δ i ∈ L := L.sub_mem hδ' (hδ i)
      have hnorm (j : I) : ‖v j-u j‖ < 2*r j := by
        rw [← dist_eq_norm]
        have hvj := hv j
        have huj := hu j
        change dist (v j) (c j) < r j at hvj
        change dist (u j) (c j) < r j at huj
        have ht := dist_triangle (v j) (c j) (u j)
        rw [dist_comm (c j) (u j)] at ht
        linarith
      have hb : ‖(v i₀-v i)-δ i‖ < ε := by
        rw [show (v i₀-v i)-δ i = (v i₀-u i₀)-(v i-u i) by unfold δ; abel]
        have ht := norm_sub_le (v i₀-u i₀) (v i-u i)
        linarith [hnorm i₀,hnorm i,hr i₀,hr i]
      have he := hsep _ hmem hb
      apply (hshift (v i₀) i).mpr
      have heq := sub_eq_zero.mp he
      rw [show v i₀-δ i = v i by rw [← heq]; abel]
      exact hv i
  have hDinj : Set.InjOn q D := by
    intro a ha b hb hab
    have hm : a-b ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 hab
    have ha0 := Set.mem_iInter.mp ha i₀
    have hb0 := Set.mem_iInter.mp hb i₀
    have hnorm : ‖a-b‖ < ε := by
      rw [← dist_eq_norm]
      change dist a (c i₀+δ i₀) < r i₀ at ha0
      change dist b (c i₀+δ i₀) < r i₀ at hb0
      have ht := dist_triangle a (c i₀+δ i₀) b
      rw [dist_comm (c i₀+δ i₀) b] at ht
      have hnon : 0 ≤ dist a (c i₀+δ i₀) := dist_nonneg
      linarith [hr i₀,hnon]
    exact sub_eq_zero.mp (hsep _ hm hnorm)
  exact ⟨D,hDconv,hDopen,⟨u i₀,hD⟩,himg,hDinj⟩

end GoodBalls



section PPAVProductGoodCover

private abbrev D5Base := ↥(ppavPeriodData 3).base

private def d5BaseZero : D5Base :=
  ⟨0,Metric.mem_ball_self (ppavPeriodData 3).ε_pos⟩

private theorem d5Central_product (x : ComplexTorus (ppavPeriodData 3).L₀) :
    ppavTotalHomeomorphProd 3 ((ppavAnalyticTotalSpace 3).ι 0 x) = (d5BaseZero,x) := by
  change ppavTotalHomeomorphProd 3 (ppavFiberInclusion 3 0 x) = (d5BaseZero,x)
  have ht : (0:ℂ) ∈ (ppavPeriodData 3).base := Metric.mem_ball_self (ppavPeriodData 3).ε_pos
  rw [ppavFiberInclusion_of_mem ht]
  change ((⟨0,ht⟩ : D5Base),ppavFiberToCentral 3 0 x)=(d5BaseZero,x)
  apply Prod.ext
  · rfl
  change ppavFiberToCentral 3 0 x = x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change QuotientAddGroup.mk ((ppavGMTransport 3 0).symm z) = QuotientAddGroup.mk z
    rw [ppavGMTransport_zero,ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.refl_apply]

private def d5BallOpen (c : AbelianCover 3) (r : ℝ) :
    Set (ComplexTorus (ppavPeriodData 3).L₀) :=
  QuotientAddGroup.mk '' Metric.ball c r

private def d5ProductOpen (δ : ℝ) (V : Set (ComplexTorus (ppavPeriodData 3).L₀)) :
    Set (PPAVTotalSpace 3) :=
  ppavTotalHomeomorphProd 3 ⁻¹' (Metric.ball d5BaseZero δ ×ˢ V)

private theorem d5BallOpen_isOpen (c : AbelianCover 3) (r : ℝ) : IsOpen (d5BallOpen c r) := by
  let _ : DiscreteTopology (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberDiscrete 0
  exact (torus_projection_covering (ppavPeriodData 3).L₀).isLocalHomeomorph.isOpenMap
    _ Metric.isOpen_ball

private theorem d5ProductOpen_isOpen {δ : ℝ} {V : Set (ComplexTorus (ppavPeriodData 3).L₀)}
    (hV : IsOpen V) : IsOpen (d5ProductOpen δ V) :=
  (Metric.isOpen_ball.prod hV).preimage (ppavTotalHomeomorphProd 3).continuous

private theorem d5ProductOpen_ι_mem (δ : ℝ) (hδ : 0 < δ)
    (V : Set (ComplexTorus (ppavPeriodData 3).L₀)) (x : ComplexTorus (ppavPeriodData 3).L₀) :
    ((ppavAnalyticTotalSpace 3).ι 0 x) ∈ d5ProductOpen δ V ↔ x∈V := by
  change ppavTotalHomeomorphProd 3 ((ppavAnalyticTotalSpace 3).ι 0 x) ∈ Metric.ball d5BaseZero δ ×ˢ V ↔ x ∈ V
  rw [d5Central_product]
  exact ⟨fun h => h.2,fun h => ⟨Metric.mem_ball_self hδ,h⟩⟩

/-- A finite small-lift-ball refinement of any cover of the central fiber,
using the actual product topology of the varying complex period family.
This makes all nonempty total intersections meet the central fiber. -/
private theorem d5Central_goodCover {I : Type}
    (W : I → Set (PPAVTotalSpace 3)) (hOpen : ∀ i, IsOpen (W i))
    (hCover : ∀ x : ComplexTorus (ppavPeriodData 3).L₀,
      ∃ i, (ppavAnalyticTotalSpace 3).ι 0 x ∈ W i) :
    ∃ (J : Type) (_ : Fintype J) (a : J → I) (c : J → AbelianCover 3)
      (r : J → ℝ) (ε δ : ℝ),
      0 < ε ∧ 0 < δ ∧
      (∀ v : AbelianCover 3, v ∈ (ppavPeriodData 3).L₀ → ‖v‖ < ε → v=0) ∧
      (∀ j, 0 < r j ∧ 4*r j < ε) ∧
      (⋃ j, d5BallOpen (c j) (r j)) = Set.univ ∧
      ∀ j, d5ProductOpen δ (d5BallOpen (c j) (r j)) ⊆ W (a j) := by
  classical
  let L := (ppavPeriodData 3).L₀
  let X := ComplexTorus L
  let H := ppavTotalHomeomorphProd 3
  let _ : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
  let _ : CompactSpace X := (ppavPeriodData 3).fiberCompact 0
  let q : AbelianCover 3 → X := QuotientAddGroup.mk
  obtain ⟨ε,hε,hsep⟩ := d5Lattice_separation L
  have hLocal : ∀ x : X, ∃ (a : I) (c : AbelianCover 3) (r d : ℝ),
      q c = x ∧ 0 < r ∧ 4*r < ε ∧ 0 < d ∧ d5ProductOpen d (d5BallOpen c r) ⊆ W a := by
    intro x
    obtain ⟨a,ha⟩ := hCover x
    have hW : IsOpen (H '' W a) := H.isOpenMap _ (hOpen a)
    have hWx : (d5BaseZero,x) ∈ H '' W a := by
      exact ⟨(ppavAnalyticTotalSpace 3).ι 0 x,ha,d5Central_product x⟩
    obtain ⟨V,hV,U,hU,hVU⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hWx)
    obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨c,hc⟩ := (show Function.Surjective q from Quotient.mk_surjective) x
    have hUc : q ⁻¹' U ∈ 𝓝 c :=
      (show ContinuousAt q c from QuotientAddGroup.continuous_mk.continuousAt).eventually_mem (hc.symm ▸ hU)
    obtain ⟨r₀,hr₀,hr₀sub⟩ := Metric.mem_nhds_iff.mp hUc
    let r := min r₀ (ε/8)
    have hr : 0 < r := lt_min hr₀ (by positivity)
    have h4r : 4*r < ε := by
      have h := min_le_right r₀ (ε/8)
      change r ≤ ε/8 at h
      linarith
    refine ⟨a,c,r,d,hc,hr,h4r,hd,?_⟩
    intro y hy
    have hy1 : (H y).1 ∈ V := hdsub hy.1
    obtain ⟨z,hz,hzq⟩ := hy.2
    have hz₀ : z ∈ Metric.ball c r₀ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hy2 : (H y).2 ∈ U := by
      rw [← hzq]
      exact hr₀sub hz₀
    obtain ⟨y',hy'W,hyy'⟩ := hVU ⟨hy1,hy2⟩
    exact (H.injective hyy') ▸ hy'W
  choose a c r d hcx hr h4r hd hsub using hLocal
  have hC : (Set.univ : Set X) ⊆ ⋃ x : X, d5BallOpen (c x) (r x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,c x,Metric.mem_ball_self (hr x),hcx x⟩
  obtain ⟨K,hK⟩ := isCompact_univ.elim_finite_subcover (fun x => d5BallOpen (c x) (r x))
    (fun x => d5BallOpen_isOpen _ _) hC
  let J : Type := ↑K
  let D : Set D5Base := ⋂ j : J, Metric.ball d5BaseZero (d j.val)
  have hDopen : IsOpen D := isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hDzero : d5BaseZero ∈ D := Set.mem_iInter.mpr fun j => Metric.mem_ball_self (hd j.val)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hDopen.mem_nhds hDzero)
  refine ⟨J,inferInstance,a ∘ Subtype.val,c ∘ Subtype.val,r ∘ Subtype.val,ε,δ,hε,hδ,hsep,
    fun j => ⟨hr j.val,h4r j.val⟩,?_,?_⟩
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x hx
    have h := hK hx
    simp only [Set.mem_iUnion] at h ⊢
    obtain ⟨y,hy,hxy⟩ := h
    exact ⟨⟨y,hy⟩,hxy⟩
  · intro j y hy
    apply hsub j.val
    exact ⟨Set.mem_iInter.mp (hδsub hy.1) j,hy.2⟩

end PPAVProductGoodCover



section GoodBallContractibility

private theorem d5QuotientBallIntersection_contractible
    {I : Type*} [Finite I] [Nonempty I]
    (c : I → AbelianCover 3) (r : I → ℝ) {ε : ℝ}
    (hsep : ∀ v : AbelianCover 3, v ∈ (ppavPeriodData 3).L₀ → ‖v‖<ε → v=0)
    (hr : ∀ i, 4*r i<ε)
    (hN : (⋂ i, d5BallOpen (c i) (r i)).Nonempty) :
    ContractibleSpace (⋂ i, d5BallOpen (c i) (r i)) := by
  let L := (ppavPeriodData 3).L₀
  let _ : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
  let q : AbelianCover 3 → ComplexTorus L := QuotientAddGroup.mk
  let A := ⋂ i, d5BallOpen (c i) (r i)
  obtain ⟨D,hDconv,hDopen,hDNon,hImg,hInj⟩ := d5GoodBallIntersection L c r hsep hr hN
  have hsub (x : D) : q x.val ∈ A := by
    change q x.val ∈ ⋂ i, q '' Metric.ball (c i) (r i)
    rw [← hImg]
    exact ⟨x.val,x.property,rfl⟩
  let f (x : D) : A := ⟨q x.val,hsub x⟩
  have hfcont : Continuous f := (QuotientAddGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hfopen : IsOpenMap f :=
    ((torus_projection_covering L).isLocalHomeomorph.isOpenMap.comp hDopen.isOpenMap_subtype_val).subtype_mk hsub
  have hfb : Function.Bijective f := by
    refine ⟨fun x y he=>Subtype.ext (hInj x.property y.property (congrArg Subtype.val he)),?_⟩
    intro x
    have hx : x.val ∈ q '' D := by rw [hImg]; exact x.property
    obtain ⟨z,hz,hqz⟩ := hx
    exact ⟨⟨z,hz⟩,Subtype.ext hqz⟩
  let H := (Equiv.ofBijective f hfb).toHomeomorphOfContinuousOpen hfcont hfopen
  let _ : ContractibleSpace D := hDconv.contractibleSpace hDNon
  exact H.symm.contractibleSpace

private theorem d5BaseBall_contractible (δ : ℝ) (hδ : 0<δ) :
    ContractibleSpace (Metric.ball d5BaseZero δ : Set D5Base) := by
  let S : Set ℂ := Metric.ball 0 δ ∩ (ppavPeriodData 3).base
  let H : (Metric.ball d5BaseZero δ : Set D5Base) ≃ₜ S :=
    { toFun := fun x => ⟨x.val.val,⟨x.property,x.val.property⟩⟩
      invFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hSConvex : Convex ℝ S := (convex_ball _ _).inter (convex_ball _ _)
  have hSNon : S.Nonempty := ⟨0,Metric.mem_ball_self hδ,d5BaseZero.property⟩
  let _ : ContractibleSpace S := hSConvex.contractibleSpace hSNon
  exact H.contractibleSpace

private theorem d5ProductOpen_contractible (δ : ℝ) (hδ : 0 < δ)
    (V : Set (ComplexTorus (ppavPeriodData 3).L₀)) (hV : ContractibleSpace V) :
    ContractibleSpace (d5ProductOpen δ V) := by
  let H := ppavTotalHomeomorphProd 3
  let U := Metric.ball d5BaseZero δ ×ˢ V
  have hUsub : U ⊆ Set.range H := by simp
  let e := H.isEmbedding.homeomorphOfSubsetRange hUsub
  let _ : ContractibleSpace (Metric.ball d5BaseZero δ : Set D5Base) := d5BaseBall_contractible δ hδ
  let _ : ContractibleSpace V := hV
  let _ : ContractibleSpace U := (Homeomorph.Set.prod (Metric.ball d5BaseZero δ) V).contractibleSpace
  exact e.contractibleSpace

private theorem d5ProductOpen_empty_or_contractible {I : Type*} [Finite I] [Nonempty I]
    (δ : ℝ) (hδ : 0 < δ) (c : I → AbelianCover 3) (r : I → ℝ) {ε : ℝ}
    (hsep : ∀ v : AbelianCover 3, v∈(ppavPeriodData 3).L₀ → ‖v‖<ε → v=0)
    (hr : ∀ j, 4*r j<ε)
    (hN : (⋂ j, d5ProductOpen δ (d5BallOpen (c j) (r j))).Nonempty) :
    ContractibleSpace (⋂ j, d5ProductOpen δ (d5BallOpen (c j) (r j))) := by
  have hEq : (⋂ j, d5ProductOpen δ (d5BallOpen (c j) (r j))) =
      d5ProductOpen δ (⋂ j, d5BallOpen (c j) (r j)) := by
    ext y
    simp only [d5ProductOpen,Set.mem_iInter,Set.mem_preimage,Set.mem_prod]
    exact ⟨fun h => ⟨(h (Classical.choice inferInstance)).1,fun j => (h j).2⟩,
      fun h j => ⟨h.1,h.2 j⟩⟩
  have hN' : (⋂ j, d5BallOpen (c j) (r j)).Nonempty := by
    rw [hEq] at hN
    obtain ⟨y,hy⟩ := hN
    exact ⟨(ppavTotalHomeomorphProd 3 y).2,hy.2⟩
  rw [hEq]
  exact d5ProductOpen_contractible δ hδ _ (d5QuotientBallIntersection_contractible c r hsep hr hN')

end GoodBallContractibility



section NormalSectionResidues

/-- A one-dimensional normal section with a prescribed simple pole and
additive quasiperiods has derivative differences determined entirely by the
true Weierstrass function. In particular the constants of integration do not
alter the second-order node-residue comparison. -/
private theorem d5NormalDerivative_difference (L : PeriodPair) (f g : ℂ → ℂ) (lam : ℂ)
    (c : L.lattice → ℂ)
    (hper : ∀ z (l : L.lattice), f (z+l.val)=f z+c l)
    (han : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ)
    (hg : AnalyticAt ℂ g 0)
    (hpole : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → f z = lam/z+g z) :
    ∀ x y, x∉L.lattice → y∉L.lattice →
      deriv f x-deriv f y = -lam*(L.weierstrassP x-L.weierstrassP y) := by
  classical
  let p := L.weierstrassP
  let q := L.weierstrassPExcept 0
  let A : ℂ → ℂ := fun z => deriv g z+lam*q z
  let H : ℂ → ℂ := fun z => if z∈L.lattice then A 0 else deriv f z+lam*p z
  have hA : AnalyticAt ℂ A 0 := hg.deriv.add
    (analyticAt_const.mul (L.analyticAt_weierstrassPExcept 0))
  obtain ⟨O,hOsub,hO,hO0⟩ := eventually_nhds_iff.mp hpole
  have hLocal : ∀ᶠ z in 𝓝 0, H z=A z := by
    filter_upwards [hO.mem_nhds hO0,L.compl_lattice_sdiff_singleton_mem_nhds (0 : ℂ)]
      with z hzO hzL
    by_cases hz0 : z=0
    · subst z
      simp [H]
    have hn : z ∉ L.lattice := by
      intro hl
      exact hzL ⟨hl,by simpa using hz0⟩
    have hfeq : f =ᶠ[𝓝 z] (fun w => lam/w+g w) := by
      filter_upwards [hO.mem_nhds hzO,isOpen_compl_singleton.mem_nhds hz0] with w hw hwe
      exact hOsub w hw hwe
    have hfd : deriv f z = -lam/z^2+deriv g z := by
      rw [hfeq.deriv_eq]
      have hdiv : HasDerivAt (fun w : ℂ => lam/w) (-lam/z^2) z := by
        simpa only [div_eq_mul_inv,mul_neg,neg_mul] using (hasDerivAt_inv hz0).const_mul lam
      have hreg : DifferentiableAt ℂ g z := by
        have hdf := (han z hn).differentiableAt
        have he : g =ᶠ[𝓝 z] (fun w => f w-lam/w) := by
          filter_upwards [hfeq] with w hw
          rw [hw]; ring
        exact (hdf.sub hdiv.differentiableAt).congr_of_eventuallyEq he
      exact (hdiv.add hreg.hasDerivAt).deriv
    have hpEq := L.weierstrassPExcept_def (0 : L.lattice) z
    norm_num at hpEq
    have hp' : p z = q z+1/z^2 := by
      change L.weierstrassP z = L.weierstrassPExcept 0 z+1/z^2
      linear_combination -hpEq
    simp only [H,hn,ite_false,A]
    rw [hfd,hp']
    ring
  have hH0 : AnalyticAt ℂ H 0 := hA.congr (hLocal.mono fun _ h => h.symm)
  have hperiod : ∀ z w, w∈L.lattice → H (z+w)=H z := by
    intro z w hw
    let l : L.lattice := ⟨w,hw⟩
    have hFun : (fun x => f (x+w)) = fun x => f x+c l := by
      funext x; exact hper x l
    have hd : deriv f (z+w)=deriv f z := by
      rw [← deriv_comp_add_const f w z,hFun,deriv_add_const]
    have hp : p (z+w)=p z := L.weierstrassP_add_coe z l
    have hm : z+w∈L.lattice ↔ z∈L.lattice :=
      ⟨fun h => by simpa using L.lattice.sub_mem h hw, fun h => L.lattice.add_mem h hw⟩
    simp only [H,hd,hp,hm]
  have hH : ∀ z, AnalyticAt ℂ H z := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hshift : AnalyticAt ℂ (fun y : ℂ => y-z) z := by fun_prop
      have h := (show AnalyticAt ℂ H (z-z) from by simpa using hH0).comp
        (f := fun y : ℂ => y-z) hshift
      apply h.congr
      exact Filter.Eventually.of_forall (fun y => by simpa using (hperiod (y-z) z hz).symm)
    · have hp := L.analyticOnNhd_weierstrassP z hz
      have h := (han z hz).deriv.add ((analyticAt_const (v := lam)).mul hp)
      apply h.congr
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      have hn : w ∉ L.lattice := hw
      simp [H,hn,p]
  have hdiff : Differentiable ℂ H := fun z => (hH z).differentiableAt
  have hcompact := IsZLattice.isCompact_range_of_periodic L.lattice H hdiff.continuous hperiod
  intro x y hx hy
  have h := hdiff.apply_eq_apply_of_bounded hcompact.isBounded x y
  simp only [H,hx,hy,ite_false,p] at h
  linear_combination h

end NormalSectionResidues



section NormalHalfShift

private theorem d5HalfRatio_antiperiod (L : PeriodPair) {a C : ℂ}
    (hC : C≠0) (hprod : ∀ z, z∉L.lattice → z+a∉L.lattice →
      (L.weierstrassP z-L.weierstrassP a)*(L.weierstrassP (z+a)-L.weierstrassP a)=C)
    {z : ℂ} (hz : z∉L.lattice) (hza : z+a∉L.lattice) :
    L.derivWeierstrassP (z+a)/(2*(L.weierstrassP (z+a)-L.weierstrassP a)) =
      -(L.derivWeierstrassP z/(2*(L.weierstrassP z-L.weierstrassP a))) := by
  let p := L.weierstrassP
  let e := p a
  have hNe₁ : p z-e ≠ 0 := by
    intro h; have h' := hprod z hz hza; change (p z-e)*(p (z+a)-e)=C at h'
    rw [h,zero_mul] at h'; exact hC h'.symm
  have hNe₂ : p (z+a)-e ≠ 0 := by
    intro h; have h' := hprod z hz hza; change (p z-e)*(p (z+a)-e)=C at h'
    rw [h,mul_zero] at h'; exact hC h'.symm
  have heq : (fun w => (p w-e)*(p (w+a)-e)) =ᶠ[𝓝 z] fun _ => C := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds hza]
      with w hW hWa
    exact hprod w hW hWa
  have hp : HasDerivAt p (L.derivWeierstrassP z) z := by
    simpa only [p,L.deriv_weierstrassP] using (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  have hpa : HasDerivAt p (L.derivWeierstrassP (z+a)) (z+a) := by
    simpa only [p,L.deriv_weierstrassP] using (L.analyticOnNhd_weierstrassP (z+a) hza).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun w => (p w-e)*(p (w+a)-e))
      (L.derivWeierstrassP z*(p (z+a)-e)+(p z-e)*L.derivWeierstrassP (z+a)) z := by
    have hPA : HasDerivAt (fun w : ℂ => p (w+a)) (L.derivWeierstrassP (z+a)) z :=
      hpa.comp_add_const z a
    exact (hp.sub_const e).mul (hPA.sub_const e)
  have hd0 := hd.deriv.symm.trans heq.deriv_eq
  simp only [deriv_const] at hd0
  change L.derivWeierstrassP (z+a)/(2*(p (z+a)-e)) =
    -(L.derivWeierstrassP z/(2*(p z-e)))
  field_simp [hNe₁,hNe₂]
  linear_combination hd0

/-- The half-shift of any actual first-order normal section having the
prescribed simple pole and zero real-period jump is the logarithmic
derivative of the half-period Weierstrass factor. This formulation avoids
assuming a separate theta-product identity. -/
private theorem d5NormalHalfShift_formula (L : PeriodPair) {a C : ℂ}
    (ha : a∉L.lattice) (ha2 : a+a∈L.lattice) (hC : C≠0)
    (hprod : ∀ z, z∉L.lattice → z+a∉L.lattice →
      (L.weierstrassP z-L.weierstrassP a)*(L.weierstrassP (z+a)-L.weierstrassP a)=C)
    (f g : ℂ→ℂ) (lam : ℂ) (c : L.lattice→ℂ)
    (hper : ∀ z (l : L.lattice), f (z+l.val)=f z+c l)
    (hc : c ⟨a+a,ha2⟩=0)
    (han : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ)
    (hg : AnalyticAt ℂ g 0)
    (hpole : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → f z=lam/z+g z) :
    ∀ z, z∉L.lattice → z+a∉L.lattice →
      f (z+a)-f z=lam * (L.derivWeierstrassP z/(2*(L.weierstrassP z-L.weierstrassP a))) := by
  classical
  let p := L.weierstrassP
  let e := p a
  let D (z : ℂ) := L.derivWeierstrassP z/(2*(p z-e))
  let h (z : ℂ) := 1+z^2*(L.weierstrassPExcept 0 z-e)
  have hh0 : h 0=1 := by simp [h]
  have hh : AnalyticAt ℂ h 0 := by
    have hp := L.analyticAt_weierstrassPExcept 0
    unfold h
    fun_prop
  let R (z : ℂ) := (z^2*L.derivWeierstrassPExcept 0 z+2*z*(L.weierstrassPExcept 0 z-e))/(2*h z)
  have hR : AnalyticAt ℂ R 0 := by
    have hp := L.analyticAt_weierstrassPExcept 0
    have hd := L.analyticAt_derivWeierstrassPExcept 0
    unfold R
    apply AnalyticAt.div (by fun_prop) (by fun_prop)
    simp [hh0]
  have hLocR : ∀ᶠ z in 𝓝 0, z≠0 → D z+1/z=R z := by
    filter_upwards [hh.continuousAt.eventually_ne (y := 0) (by rw [hh0]; norm_num)] with z hhz hz0
    have hp := L.weierstrassPExcept_def (0 : L.lattice) z
    have hd := L.derivWeierstrassPExcept_def (0 : L.lattice) z
    norm_num at hp hd
    have hp' : p z=L.weierstrassPExcept 0 z+1/z^2 := by
      change L.weierstrassP z = _
      linear_combination -hp
    have hd' : L.derivWeierstrassP z=L.derivWeierstrassPExcept 0 z-2/z^3 := by
      linear_combination -hd
    have hEq : p z-e=h z/z^2 := by
      rw [hp']
      unfold h
      field_simp [hz0]
      ring
    have hn : p z-e≠0 := by rw [hEq]; exact div_ne_zero hhz (pow_ne_zero _ hz0)
    unfold D R
    rw [hd',hEq]
    field_simp [hz0,hhz]
    unfold h
    ring
  let A (z : ℂ) := f (z+a)-g z-lam*R z
  have hA : AnalyticAt ℂ A 0 := by
    have hf : AnalyticAt ℂ f ((fun z : ℂ=>z+a) 0) := by simpa only [zero_add] using han a ha
    have hfg := hf.comp (f := fun z : ℂ => z+a) (show AnalyticAt ℂ (fun z : ℂ => z+a) 0 by fun_prop)
    exact (hfg.sub hg).sub (analyticAt_const.mul hR)
  let H (z : ℂ) := if z∈L.lattice then A 0 else if z+a∈L.lattice then -A 0 else f (z+a)-f z-lam*D z
  have hLoc : ∀ᶠ z in 𝓝 0, H z=A z := by
    have hn : ∀ᶠ z : ℂ in 𝓝 0, z+a∉L.lattice :=
      (continuous_id.add continuous_const).continuousAt.eventually_mem
        (show (L.lattice : Set ℂ)ᶜ ∈ 𝓝 ((0:ℂ)+a) by simpa only [zero_add] using L.isClosed_lattice.isOpen_compl.mem_nhds ha)
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0,hn,hpole,hLocR] with z hz hn hf hR
    by_cases hz0 : z=0
    · subst z; simp [H]
    have hzL : z∉L.lattice := fun h=>hz ⟨h,by simpa using hz0⟩
    simp only [H,hzL,hn,ite_false,A]
    rw [hf hz0,← hR hz0]
    ring
  have h0 : AnalyticAt ℂ H 0 := hA.congr (hLoc.mono fun _ h => h.symm)
  have hperiod : ∀ z w, w∈L.lattice → H (z+w)=H z := by
    intro z w hw
    let l : L.lattice := ⟨w,hw⟩
    have hm (x : ℂ) : x+w∈L.lattice ↔ x∈L.lattice :=
      ⟨fun h => by simpa using L.lattice.sub_mem h hw,fun h => L.lattice.add_mem h hw⟩
    have hp (x : ℂ) : p (x+w)=p x := L.weierstrassP_add_coe x l
    have hd (x : ℂ) : L.derivWeierstrassP (x+w)=L.derivWeierstrassP x := L.derivWeierstrassP_add_coe x l
    have hf (x : ℂ) : f (x+w)=f x+c l := hper x l
    by_cases hz : z∈L.lattice <;> by_cases hza : z+a∈L.lattice <;>
      simp [H,show z+w+a=z+a+w by ring,hm,D,hp,hd,hf,hz,hza]
  have hanti : ∀ z, H (z+a)=-H z := by
    intro z
    have hm : z+a+a∈L.lattice ↔ z∈L.lattice := by
      rw [add_assoc]
      exact ⟨fun h=>by simpa using L.lattice.sub_mem h ha2,fun h=>L.lattice.add_mem h ha2⟩
    have hf : f (z+a+a)=f z := by
      rw [add_assoc]
      change f (z+(⟨a+a,ha2⟩ : L.lattice).val)=f z
      rw [hper,hc,add_zero]
    by_cases hz : z∈L.lattice
    · have hn : z+a∉L.lattice := by
        intro h; exact ha (by simpa using L.lattice.sub_mem h hz)
      simp [H,hz,hn,hm]
    by_cases hza : z+a∈L.lattice
    · simp [H,hz,hza]
    · have hD : D (z+a)=-D z := d5HalfRatio_antiperiod L hC hprod hz hza
      simp only [H,hz,hza,hm,ite_false,hf,hD]
      ring
  have hH : ∀ z, AnalyticAt ℂ H z := by
    intro z
    have hAtLat : ∀ z∈L.lattice, AnalyticAt ℂ H z := by
      intro w hw
      have hsub : AnalyticAt ℂ (fun y : ℂ=>y-w) w := by fun_prop
      have h := (show AnalyticAt ℂ H (w-w) by simpa using h0).comp (f := fun y:ℂ=>y-w) hsub
      exact h.congr (Filter.Eventually.of_forall fun y=>by simpa using (hperiod (y-w) w hw).symm)
    by_cases hz : z∈L.lattice
    · exact hAtLat z hz
    by_cases hza : z+a∈L.lattice
    · have h := (hAtLat (z+a) hza).comp (f := fun y:ℂ=>y+a)
        (show AnalyticAt ℂ (fun y:ℂ=>y+a) z by fun_prop)
      exact h.neg.congr (Filter.Eventually.of_forall fun y=>by
        change -H (y+a)=H y
        rw [hanti,neg_neg])
    · have hp := L.analyticOnNhd_weierstrassP z hz
      have hd := L.analyticOnNhd_derivWeierstrassP z hz
      have hn : p z-e≠0 := by
        intro h; have h' := hprod z hz hza
        change (p z-e)*(p (z+a)-e)=C at h'
        rw [h,zero_mul] at h'; exact hC h'.symm
      have hD : AnalyticAt ℂ D z := hd.div (analyticAt_const.mul (hp.sub analyticAt_const)) (mul_ne_zero (by norm_num) hn)
      have hf := (han (z+a) hza).comp (f := fun y:ℂ=>y+a)
        (show AnalyticAt ℂ (fun y:ℂ=>y+a) z by fun_prop)
      have h := (hf.sub (han z hz)).sub ((analyticAt_const (v := lam)).mul hD)
      apply h.congr
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
        (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds hza] with w hw hwa
      have hw' : w∉L.lattice := hw
      have hwa' : w+a∉L.lattice := hwa
      simp [H,hw',hwa']
  have hdiff : Differentiable ℂ H := fun z => (hH z).differentiableAt
  have hcompact := IsZLattice.isCompact_range_of_periodic L.lattice H hdiff.continuous hperiod
  have hz0 : ∀ z, H z=0 := by
    intro z
    have h := hdiff.apply_eq_apply_of_bounded hcompact.isBounded (z+a) z
    rw [hanti] at h
    exact CharZero.eq_neg_self_iff.mp h.symm
  intro z hz hza
  have h := hz0 z
  simp only [H,hz,hza,ite_false,D] at h
  exact sub_eq_zero.mp h

end NormalHalfShift



section CentralDetGauge

private theorem d5MatrixToLin (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (ppavMatrixToCLM4 A).toLinearMap = Matrix.toLin' A := by
  apply LinearMap.ext
  intro v
  exact ppavMatrixToCLM4_apply A v

private def d5FrameMat (x : D5X 3) (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix' (show (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) from f)

private def d5FrameMatAt (i x : D5X 3) (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix' (((trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle 3 (le_refl 3)) i).continuousLinearMapAt ℂ x).toLinearMap.comp f)

private theorem d5FrameMatAt_formula (i x : D5X 3)
    (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x)
    (hi : x ∈ ppavBaseSet (le_refl 3) i) :
    d5FrameMatAt i x f =
      ppavTransitionMat (ppavChartCenter (le_refl 3) x) (ppavChartCenter (le_refl 3) i)
        (ppavDisp3 (le_refl 3) x i x) (ppavChartLift (le_refl 3) x x) * d5FrameMat x f := by
  unfold d5FrameMatAt
  rw [(ppavBundleCore 3 (le_refl 3)).trivializationAt_continuousLinearMapAt hi]
  change LinearMap.toMatrix' ((ppavMatrixToCLM4 _).toLinearMap.comp
    (show (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) from f)) = _
  rw [LinearMap.toMatrix'_comp,d5MatrixToLin,LinearMap.toMatrix'_toLin']
  rfl

private def d5DetGauge (x : D5X 3) (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x) :
    ℂ := (d5FrameMat x f).det /
      (ppavAugMatrix (ppavChartCenter (le_refl 3) x) (ppavChartLift (le_refl 3) x x)).det

private theorem d5DetGauge_local (i x : D5X 3)
    (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x)
    (hi : x ∈ ppavBaseSet (le_refl 3) i) :
    d5DetGauge x f =
      (d5FrameMatAt i x f).det /
        (ppavAugMatrix (ppavChartCenter (le_refl 3) i) (ppavChartLift (le_refl 3) i x)).det := by
  have hx := self_mem_ppavBaseSet (le_refl 3) x
  have hdx : (ppavAugMatrix (ppavChartCenter (le_refl 3) x) (ppavChartLift (le_refl 3) x x)).det ≠ 0 := hx.2
  have hdi : (ppavAugMatrix (ppavChartCenter (le_refl 3) i) (ppavChartLift (le_refl 3) i x)).det ≠ 0 := hi.2
  unfold d5DetGauge
  rw [d5FrameMatAt_formula i x f hi,Matrix.det_mul,ppavTransitionMat_det_ratio _ _ _ _ hdx]
  rw [d5Disp3_val _ _ _ _ hx hi,show ppavChartLift (le_refl 3) x x +
    (ppavChartLift (le_refl 3) i x-ppavChartLift (le_refl 3) x x) = ppavChartLift (le_refl 3) i x by abel]
  field_simp [hdx,hdi]

private theorem d5DetGauge_nonzero (x : D5X 3)
    (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x) (hf : Function.Bijective f) :
    d5DetGauge x f ≠ 0 := by
  unfold d5DetGauge d5FrameMat
  apply div_ne_zero _ (self_mem_ppavBaseSet (le_refl 3) x).2
  intro h
  let f' : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := f
  change (LinearMap.toMatrix' f').det=0 at h
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hv' : f' v = 0 := by
    rw [← Matrix.toLin'_toMatrix' f',Matrix.toLin'_apply,hv0]
  exact hv (hf.1 (show f v = f 0 from hv'.trans (map_zero f').symm))

private theorem d5DetGauge_smul (x : D5X 3)
    (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x) (z : ℂ) :
    d5DetGauge x (z • f)=z^4 * d5DetGauge x f := by
  let g : (Fin 4→ℂ) →ₗ[ℂ] (Fin 4→ℂ) := f
  change (LinearMap.toMatrix' (z • g)).det / _ = z^4 * ((LinearMap.toMatrix' g).det / _)
  rw [map_smul,Matrix.det_smul,Fintype.card_fin,mul_div_assoc]

private theorem d5DetGauge_comp (x : D5X 3)
    (f : (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x)
    (M : Matrix (Fin 4) (Fin 4) ℂ) :
    d5DetGauge x (f.comp (Matrix.toLin' M)) = d5DetGauge x f * M.det := by
  let g : (Fin 4→ℂ) →ₗ[ℂ] (Fin 4→ℂ) := f
  change (LinearMap.toMatrix' (g.comp (Matrix.toLin' M))).det / _ = (LinearMap.toMatrix' g).det / _ * M.det
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',Matrix.det_mul,mul_div_right_comm]

/-- Holomorphicity of the actual determinant gauge constructed from augmented
kernel frames; no hypothesis of an abstract trivial determinant line is used. -/
private theorem d5DetGauge_holo (V : Set (D5X 3)) (hV : IsOpen V)
    (frames : ∀ x : D5X 3, (Fin 4 → ℂ) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x)
    (hframes :
      letI : DiscreteTopology (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberDiscrete 0
      letI : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace (ppavPeriodData 3).L₀
      ∀ i a b, ContMDiffOn 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞ (fun x => d5FrameMatAt i x (frames x) a b)
        (V ∩ ppavBaseSet (le_refl 3) i)) :
    letI : DiscreteTopology (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace (ppavPeriodData 3).L₀
    ContMDiffOn 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞ (fun x => d5DetGauge x (frames x)) V := by
  let L := (ppavPeriodData 3).L₀
  let _ : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace L
  let _ : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ (D5X 3) :=
    have : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) (D5X 3) := torus_isManifold L
    IsManifold.of_le le_top
  intro x hx
  let i := x
  have hi := self_mem_ppavBaseSet (le_refl 3) i
  have hlocal := (hV.inter (isOpen_ppavBaseSet (le_refl 3) i)).mem_nhds ⟨hx,hi⟩
  have hn := d5Det_contMDiffAt (fun a b => (hframes i a b).contMDiffAt hlocal)
  have hch : ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,AbelianCover 3) ∞
      (AppellHumbert.chart L i) x :=
    (contMDiffOn_chart (I := 𝓘(ℂ,AbelianCover 3)) (n := ∞) (x := i)).contMDiffAt
      ((AppellHumbert.chart L i).open_source.mem_nhds hi.1)
  have hA : ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y => (ppavAugMatrix (ppavChartCenter (le_refl 3) i) (ppavChartLift (le_refl 3) i y)).det) x :=
    ((contDiff_ppavAugMatrix_det _).contMDiff.contMDiffAt.comp x
      (((ppavCoverProj 3 (le_refl 3)).contDiff.contMDiff.contMDiffAt).comp x hch))
  have hne : (ppavAugMatrix (ppavChartCenter (le_refl 3) i) (ppavChartLift (le_refl 3) i x)).det≠0 := hi.2
  apply ContMDiffAt.contMDiffWithinAt
  apply (hn.div₀ hA hne).congr_of_eventuallyEq
  filter_upwards [(isOpen_ppavBaseSet (le_refl 3) i).mem_nhds hi] with y hy
  exact d5DetGauge_local i y (frames y) hy

end CentralDetGauge



section PairTriple

private theorem d5Central_ball_contractible (c : AbelianCover 3) (r : ℝ) (hr0 : 0<r)
    {ε : ℝ} (hsep : ∀ v : AbelianCover 3, v∈(ppavPeriodData 3).L₀ → ‖v‖<ε → v=0)
    (hr : 4*r<ε) : ContractibleSpace (d5BallOpen c r) := by
  have hN : (d5BallOpen c r).Nonempty := ⟨QuotientAddGroup.mk c,c,Metric.mem_ball_self hr0,rfl⟩
  have he : (⋂ _ : Unit, d5BallOpen c r) = d5BallOpen c r := by
    ext x; exact ⟨fun hx => Set.mem_iInter.1 hx (),fun hx=>Set.mem_iInter.2 fun _=>hx⟩
  have h := d5QuotientBallIntersection_contractible (I:=Unit) (fun _=>c) (fun _=>r) hsep
    (fun _=>hr) (by rw [he]; exact hN)
  rw [he] at h
  exact h

private theorem d5Central_pair_contractible (c₁ c₂ : AbelianCover 3) (r₁ r₂ : ℝ)
    {ε : ℝ} (hsep : ∀ v : AbelianCover 3, v∈(ppavPeriodData 3).L₀ → ‖v‖<ε → v=0)
    (h₁ : 4*r₁<ε) (h₂ : 4*r₂<ε)
    (hN : (d5BallOpen c₁ r₁ ∩ d5BallOpen c₂ r₂).Nonempty) :
    ContractibleSpace ↥(d5BallOpen c₁ r₁ ∩ d5BallOpen c₂ r₂) := by
  let c : Fin 2→AbelianCover 3 := ![c₁,c₂]
  let r : Fin 2→ℝ := ![r₁,r₂]
  have he : (⋂ i, d5BallOpen (c i) (r i)) = d5BallOpen c₁ r₁∩d5BallOpen c₂ r₂ := by
    ext x
    constructor
    · intro hx; exact ⟨Set.mem_iInter.1 hx 0,Set.mem_iInter.1 hx 1⟩
    · intro hx; apply Set.mem_iInter.2; intro i; fin_cases i
      · exact hx.1
      · exact hx.2
  rw [← he] at hN ⊢
  exact d5QuotientBallIntersection_contractible c r hsep (by intro i; fin_cases i; exact h₁; exact h₂) hN

private theorem d5Total_pair_contractible (δ : ℝ) (hδ : 0<δ)
    (c₁ c₂ : AbelianCover 3) (r₁ r₂ : ℝ)
    {ε : ℝ} (hsep : ∀ v : AbelianCover 3, v∈(ppavPeriodData 3).L₀ → ‖v‖<ε → v=0)
    (h₁ : 4*r₁<ε) (h₂ : 4*r₂<ε)
    (hN : (d5ProductOpen δ (d5BallOpen c₁ r₁) ∩ d5ProductOpen δ (d5BallOpen c₂ r₂)).Nonempty) :
    ContractibleSpace ↥(d5ProductOpen δ (d5BallOpen c₁ r₁) ∩ d5ProductOpen δ (d5BallOpen c₂ r₂)) := by
  let c : Fin 2→AbelianCover 3 := ![c₁,c₂]
  let r : Fin 2→ℝ := ![r₁,r₂]
  have he : (⋂ i, d5ProductOpen δ (d5BallOpen (c i) (r i))) =
      d5ProductOpen δ (d5BallOpen c₁ r₁)∩d5ProductOpen δ (d5BallOpen c₂ r₂) := by
    ext x
    constructor
    · intro hx; exact ⟨Set.mem_iInter.1 hx 0,Set.mem_iInter.1 hx 1⟩
    · intro hx; apply Set.mem_iInter.2; intro i; fin_cases i
      · exact hx.1
      · exact hx.2
  rw [← he] at hN ⊢
  exact d5ProductOpen_empty_or_contractible δ hδ c r hsep (by intro i; fin_cases i; exact h₁; exact h₂) hN

private theorem d5Total_triple_contractible (δ : ℝ) (hδ : 0<δ)
    (c₁ c₂ c₃ : AbelianCover 3) (r₁ r₂ r₃ : ℝ)
    {ε : ℝ} (hsep : ∀ v : AbelianCover 3, v∈(ppavPeriodData 3).L₀ → ‖v‖<ε → v=0)
    (h₁ : 4*r₁<ε) (h₂ : 4*r₂<ε) (h₃ : 4*r₃<ε)
    (hN : (d5ProductOpen δ (d5BallOpen c₁ r₁) ∩ d5ProductOpen δ (d5BallOpen c₂ r₂)∩
       d5ProductOpen δ (d5BallOpen c₃ r₃)).Nonempty) :
    ContractibleSpace ↥(d5ProductOpen δ (d5BallOpen c₁ r₁) ∩ d5ProductOpen δ (d5BallOpen c₂ r₂)∩
       d5ProductOpen δ (d5BallOpen c₃ r₃)) := by
  let c : Fin 3→AbelianCover 3 := ![c₁,c₂,c₃]
  let r : Fin 3→ℝ := ![r₁,r₂,r₃]
  have he : (⋂ i, d5ProductOpen δ (d5BallOpen (c i) (r i))) =
      d5ProductOpen δ (d5BallOpen c₁ r₁)∩d5ProductOpen δ (d5BallOpen c₂ r₂)∩d5ProductOpen δ (d5BallOpen c₃ r₃) := by
    ext x
    constructor
    · intro hx; exact ⟨⟨Set.mem_iInter.1 hx 0,Set.mem_iInter.1 hx 1⟩,Set.mem_iInter.1 hx 2⟩
    · intro hx; apply Set.mem_iInter.2; intro i; fin_cases i
      · exact hx.1.1
      · exact hx.1.2
      · exact hx.2
  rw [← he] at hN ⊢
  exact d5ProductOpen_empty_or_contractible δ hδ c r hsep (by intro i; fin_cases i; exact h₁; exact h₂; exact h₃) hN

end PairTriple



section ActualUntwisting

/-- Actual untwisted holomorphic Čech data with determinant-one transition
matrices and the exact central bundle identified in the native frames. -/
private def D5SL4CechExtension (U : Set ℂ) : Prop :=
  let F := ppavPeriodData 3
  let T := ppavAnalyticTotalSpace 3
  let E := ppavWitnessBundle 3 (le_refl 3)
  letI : DiscreteTopology F.L₀ := F.fiberDiscrete 0
  letI : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace F.L₀
  ∃ (I : Type) (_ : Fintype I) (W : I→Set (PPAVTotalSpace 3))
    (M : I→I→PPAVTotalSpace 3→Matrix (Fin 4) (Fin 4) ℂ)
    (frames : I→∀ x : D5X 3, (Fin 4→ℂ) →ₗ[ℂ] E x),
    (∀ α, IsOpen (W α)) ∧
    (∀ α, W α ⊆ T.proj ⁻¹' U) ∧ T.proj ⁻¹' U ⊆ ⋃ α, W α ∧
    (∀ α β a b, ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y=> M α β y a b) (W α∩W β)) ∧
    (∀ α β y, y∈W α∩W β → (M α β y).det=1) ∧
    (∀ α β γ y, y∈W α∩W β∩W γ → M α β y*M β γ y=M α γ y) ∧
    (∀ α x, x∈T.ι 0 ⁻¹' W α → Function.Bijective (frames α x)) ∧
    (∀ α i a b, ContMDiffOn 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun x => d5FrameMatAt i x (frames α x) a b) ((T.ι 0 ⁻¹' W α)∩ppavBaseSet (le_refl 3) i)) ∧
    (∀ α β x, x∈T.ι 0 ⁻¹' (W α∩W β) →
      frames β x=(frames α x).comp (Matrix.toLin' (M α β (T.ι 0 x))))

set_option maxHeartbeats 1500000 in
private theorem d5Twisted_to_SL4Cech (U : Set ℂ) (h0 : (0:ℂ)∈U)
    (hExt : ExtendsAsTwistedHolomorphicBundle (ppavPeriodData 3) (ppavAnalyticTotalSpace 3)
      (ppavWitnessBundle 3 (le_refl 3)) U) :
    ∃ U'⊆U, IsOpen U' ∧ (0:ℂ)∈U' ∧ D5SL4CechExtension U' := by
  classical
  let F := ppavPeriodData 3
  let T := ppavAnalyticTotalSpace 3
  let E := ppavWitnessBundle 3 (le_refl 3)
  let X := D5X 3
  let Y := PPAVTotalSpace 3
  let _ : DiscreteTopology F.L₀ := F.fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover 3) X := torusChartedSpace F.L₀
  let _ : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ X :=
    have : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤:ℕ∞ω) X := torus_isManifold F.L₀
    IsManifold.of_le le_top
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (AbelianCover 3) X
  let _ : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace (ℂ×AbelianCover 3) Y
  unfold ExtendsAsTwistedHolomorphicBundle at hExt
  obtain ⟨I,W,θ,Φ,ψ,frames,hOpen,hSub,hCover,hθ,hθne,hΦ,hΦunit,hCocycle,hψ,hψne,hBij,hFrame,hCompat⟩ := hExt
  have hι : Continuous (T.ι 0) := (T.ι_holomorphic 0 (Metric.mem_ball_self F.ε_pos)).continuous
  have hcentercover (x : X) : ∃ i, T.ι 0 x∈W i := by
    have hx : T.ι 0 x∈T.proj ⁻¹' U := by
      change T.proj (T.ι 0 x)∈U
      have he : T.proj (T.ι 0 x)=0 := congrArg (fun p : D5Base×X => p.1.val) (d5Central_product x)
      rw [he]; exact h0
    exact Set.mem_iUnion.1 (hCover hx)
  obtain ⟨J,hJ,a,c,r,ε,δ,hε,hδ,hsep,hr,hCV,hWV⟩ := d5Central_goodCover W hOpen hcentercover
  let V (j : J) := d5BallOpen (c j) (r j)
  let O (j : J) := d5ProductOpen δ (V j)
  let U' := Metric.ball (0:ℂ) δ ∩ F.base
  have hO (j : J) : IsOpen (O j) := d5ProductOpen_isOpen (d5BallOpen_isOpen _ _)
  have hV (j : J) : IsOpen (V j) := d5BallOpen_isOpen _ _
  have hVO (j : J) (x : X) : T.ι 0 x∈O j ↔ x∈V j :=
    d5ProductOpen_ι_mem δ hδ _ _
  have hVC (j : J) (x : X) (hx : x∈V j) : T.ι 0 x∈W (a j) := hWV j ((hVO j x).2 hx)
  have hpro (y : Y) : T.proj y∈U' ↔ (ppavTotalHomeomorphProd 3 y).1∈Metric.ball d5BaseZero δ := by
    change y.t.val∈Metric.ball (0:ℂ) δ ∩ F.base ↔ y.t∈Metric.ball d5BaseZero δ
    exact ⟨fun hy => hy.1,fun hy => ⟨hy,y.t.property⟩⟩
  have hOsub (j : J) : O j ⊆ T.proj ⁻¹' U' := fun y hy => (hpro y).2 hy.1
  have hOCover : T.proj ⁻¹' U' ⊆ ⋃ j,O j := by
    intro y hy
    have hy₁ := (hpro y).1 hy
    have hxy : y.x∈⋃ j,V j := by rw [hCV]; exact Set.mem_univ _
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hxy
    exact Set.mem_iUnion.2 ⟨j,hy₁,hj⟩
  have hU'sub : U' ⊆ U := by
    intro t ht
    let y : Y := ⟨⟨t,ht.2⟩,0⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 (hOCover (show y∈T.proj ⁻¹' U' from ht))
    exact hSub (a j) (hWV j hj)
  have hU' : IsOpen U' := Metric.isOpen_ball.inter Metric.isOpen_ball
  have h0' : (0:ℂ)∈U' := ⟨Metric.mem_ball_self hδ,d5BaseZero.property⟩
  let d (j : J) (x : X) := d5DetGauge x (frames (a j) x)
  have hdne (j : J) (x : X) (hx : x∈V j) : d j x≠0 :=
    d5DetGauge_nonzero x _ (hBij (a j) x (hVC j x hx))
  have hdHolo (j : J) : ContMDiffOn 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞ (d j) (V j) := by
    apply d5DetGauge_holo (V j) (hV j)
    intro i k l
    have hsub : V j ∩ ppavBaseSet (le_refl 3) i ⊆
        (T.ι 0 ⁻¹' W (a j)) ∩ (trivializationAt (Fin 4→ℂ) E i).baseSet := fun x hx => ⟨hVC j x hx.1,hx.2⟩
    have hh := (hFrame (a j) i k l).mono hsub
    simpa only [d5FrameMatAt,LinearMap.toMatrix'_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe] using hh
  have hroot (j : J) : ∃ ρ : X→ℂ, ContinuousOn ρ (V j) ∧ ∀ x∈V j, ρ x^4=(d j x)⁻¹ := by
    let _ : ContractibleSpace (V j) := d5Central_ball_contractible (c j) (r j) (hr j).1 hsep (hr j).2
    have hs : IsSimplyConnected (V j) := by change SimplyConnectedSpace ↥(V j); infer_instance
    obtain ⟨ρ,hρ,hpow⟩ := Complex.exists_continuousOn_pow_eq hs (hV j)
      ((hdHolo j).continuousOn.inv₀ (hdne j))
      (by rintro ⟨x,hx,he⟩; exact inv_ne_zero (hdne j x hx) he)
      (by norm_num : (4:ℕ)≠0)
    exact ⟨ρ,hρ,fun x _ => hpow x⟩
  choose ρ hρcont hρpow using hroot
  have hρne (j : J) (x : X) (hx : x∈V j) : ρ j x≠0 := by
    intro h; have h' := hρpow j x hx; rw [h,zero_pow (by norm_num : (4:ℕ)≠0)] at h'
    exact inv_ne_zero (hdne j x hx) h'.symm
  have hρholo (j : J) : ContMDiffOn 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞ (ρ j) (V j) := fun x hx =>
    (d5ContinuousInverseRoot_holomorphic (hV j) hx ((hdHolo j).contMDiffAt ((hV j).mem_nhds hx))
      (hρcont j) (hdne j) (hρpow j)).contMDiffWithinAt
  let f (j : J) (x : X) := ρ j x • frames (a j) x
  have hfdet (j : J) (x : X) (hx : x∈V j) : d5DetGauge x (f j x)=1 := by
    unfold f
    rw [d5DetGauge_smul,hρpow j x hx]
    exact inv_mul_cancel₀ (hdne j x hx)
  have hfBij (j : J) (x : X) (hx : x∈V j) : Function.Bijective (f j x) := by
    have hb := hBij (a j) x (hVC j x hx)
    refine ⟨?_,?_⟩
    · intro v w h
      apply hb.1
      have h' := congrArg (fun u : E x => (ρ j x)⁻¹ • u) h
      simpa [f,smul_smul,inv_mul_cancel₀ (hρne j x hx)] using h'
    · intro v
      obtain ⟨w,hw⟩ := hb.2 ((ρ j x)⁻¹ • v)
      refine ⟨w,?_⟩
      change ρ j x • frames (a j) x w = v
      rw [hw,smul_smul,mul_inv_cancel₀ (hρne j x hx),one_smul]
  let P (α β : J) (y : Y) := Φ (a α) (a β) y
  let Θ (α β γ : J) (y : Y) := θ (a α) (a β) (a γ) y
  let Ψ (α β : J) (x : X) := (ρ β x/ρ α x)*ψ (a α) (a β) x
  have hpair (α β : J) : T.ι 0 ⁻¹' (O α∩O β)=V α∩V β := by
    ext x; exact and_congr (hVO α x) (hVO β x)
  have hOldPair (α β : J) : O α∩O β ⊆ W (a α)∩W (a β) := fun y hy=>⟨hWV α hy.1,hWV β hy.2⟩
  have hPdet (α β : J) (y : Y) (hy : y∈O α∩O β) : (P α β y).det≠0 :=
    isUnit_iff_ne_zero.mp (hΦunit _ _ y (hOldPair α β hy))
  have hPentry (α β : J) (k l : Fin 4) : ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y=>P α β y k l) (O α∩O β) := (hΦ _ _ k l).mono (hOldPair α β)
  have hPdetHolo (α β : J) : ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y=>(P α β y).det) (O α∩O β) := by
    intro y hy
    exact (d5Det_contMDiffAt (fun k l=>(hPentry α β k l).contMDiffAt
      (((hO α).inter (hO β)).mem_nhds hy))).contMDiffWithinAt
  have hpairRoot (α β : J) : ∃ s : Y→ℂ, ContinuousOn s (O α∩O β) ∧
      ∀ y∈O α∩O β, s y^4=(P α β y).det⁻¹ := by
    by_cases hn : (O α∩O β).Nonempty
    · let _ : ContractibleSpace ↥(O α∩O β) :=
        d5Total_pair_contractible δ hδ _ _ _ _ hsep (hr α).2 (hr β).2 hn
      have hs : IsSimplyConnected (O α∩O β) := by change SimplyConnectedSpace ↥(O α∩O β); infer_instance
      obtain ⟨s,hsC,hsP⟩ := Complex.exists_continuousOn_pow_eq hs ((hO α).inter (hO β))
        ((hPdetHolo α β).continuousOn.inv₀ (hPdet α β))
        (by rintro ⟨x,hx,he⟩; exact inv_ne_zero (hPdet α β x hx) he)
        (by norm_num : (4:ℕ)≠0)
      exact ⟨s,hsC,fun y _=>hsP y⟩
    · refine ⟨fun _=>1,continuousOn_const,fun y hy=>?_⟩
      exact (hn ⟨y,hy⟩).elim
  choose s hscont hspow using hpairRoot
  have hsHolo (α β : J) : ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (s α β) (O α∩O β) := fun y hy =>
    (d5ContinuousInverseRoot_holomorphic ((hO α).inter (hO β)) hy
      ((hPdetHolo α β).contMDiffAt (((hO α).inter (hO β)).mem_nhds hy))
      (hscont α β) (hPdet α β) (hspow α β)).contMDiffWithinAt
  have hfcompat (α β : J) (x : X) (hx : x∈T.ι 0 ⁻¹' (O α∩O β)) :
      f β x=(f α x).comp (Ψ α β x • Matrix.toLin' (P α β (T.ι 0 x))) := by
    have hxV : x∈V α∩V β := by rw [← hpair]; exact hx
    have ho := hCompat (a α) (a β) x (hOldPair α β hx)
    unfold f Ψ P
    rw [ho,LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.comp_smul,smul_smul,smul_smul]
    congr 1
    field_simp [hρne α x hxV.1]
  have hcentralDet (α β : J) (x : X) (hx : x∈T.ι 0 ⁻¹' (O α∩O β)) :
      Ψ α β x^4*(P α β (T.ι 0 x)).det=1 := by
    have h := congrArg (d5DetGauge x) (hfcompat α β x hx)
    have hxV : x∈V α∩V β := by rw [← hpair]; exact hx
    rw [hfdet β x hxV.2,← map_smul, d5DetGauge_comp,hfdet α x hxV.1,
      one_mul,Matrix.det_smul,Fintype.card_fin] at h
    exact h.symm
  have hCentPair (α β : J) : IsPreconnected (T.ι 0 ⁻¹' (O α∩O β)) := by
    rw [hpair]
    by_cases hn : (V α∩V β).Nonempty
    · let _ : ContractibleSpace ↥(V α∩V β) := d5Central_pair_contractible _ _ _ _ hsep (hr α).2 (hr β).2 hn
      exact (show IsSimplyConnected (V α∩V β) from (by change SimplyConnectedSpace ↥(V α∩V β); infer_instance)).isPathConnected.isConnected.isPreconnected
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact isPreconnected_empty
  have hTotalTriple (α β γ : J) : IsPreconnected (O α∩O β∩O γ) := by
    by_cases hn : (O α∩O β∩O γ).Nonempty
    · let _ : ContractibleSpace ↥(O α∩O β∩O γ) := d5Total_triple_contractible δ hδ _ _ _ _ _ _ hsep (hr α).2 (hr β).2 (hr γ).2 hn
      exact (show IsSimplyConnected (O α∩O β∩O γ) from (by change SimplyConnectedSpace ↥(O α∩O β∩O γ); infer_instance)).isPathConnected.isConnected.isPreconnected
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact isPreconnected_empty
  have hTripCenter (α β γ : J) (hn : (O α∩O β∩O γ).Nonempty) :
      (T.ι 0 ⁻¹' (O α∩O β∩O γ)).Nonempty := by
    obtain ⟨y,hy⟩ := hn
    exact ⟨y.x,⟨⟨(hVO α y.x).2 hy.1.1.2,(hVO β y.x).2 hy.1.2.2⟩,(hVO γ y.x).2 hy.2.2⟩⟩
  have hΘ (α β γ : J) : ContinuousOn (Θ α β γ) (O α∩O β∩O γ) :=
    (hθ _ _ _).continuousOn.mono (fun y hy=>⟨hOldPair α β hy.1,hWV γ hy.2⟩)
  have hΨ (α β : J) : ContinuousOn (Ψ α β) (T.ι 0 ⁻¹' (O α∩O β)) := by
    rw [hpair]
    exact (((hρcont β).mono inter_subset_right).div ((hρcont α).mono inter_subset_left)
      (fun x hx => hρne α x hx.1)).mul
      ((hψ _ _).continuousOn.mono (fun x hx=>⟨hVC α x hx.1,hVC β x hx.2⟩))
  have hComp (α β γ : J) (y : Y) (hy : y∈O α∩O β∩O γ) :
      P α β y*P β γ y=Θ α β γ y • P α γ y :=
    hCocycle _ _ _ y ⟨hOldPair α β hy.1,hWV γ hy.2⟩
  obtain ⟨phase,hphase,hMdet,hMcomp,hMframe⟩ := d5UntwistCech_with_roots (T.ι 0) hι O P Θ Ψ f s hscont hspow hΘ hΨ hPdet
    hComp hcentralDet (fun α x hx=>(hfBij α x ((hVO α x).1 hx)).1) hfcompat hCentPair hTotalTriple hTripCenter
  let M (α β : J) (y : Y) := (phase α β*s α β y) • P α β y
  refine ⟨U',hU'sub,hU',h0',?_⟩
  unfold D5SL4CechExtension
  refine ⟨J,hJ,O,M,f,hO,hOsub,hOCover,?_,hMdet,hMcomp,fun α x hx=>hfBij α x ((hVO α x).1 hx),?_,hMframe⟩
  · intro α β k l
    have hs' : ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ (fun y=>phase α β*s α β y) (O α∩O β) :=
      contMDiffOn_const.mul (hsHolo α β)
    exact hs'.mul (hPentry α β k l)
  · intro α i k l
    have hsub : (T.ι 0 ⁻¹' O α)∩ppavBaseSet (le_refl 3) i ⊆ V α :=
      fun x hx=>(hVO α x).1 hx.1
    have hsub' : (T.ι 0 ⁻¹' O α)∩ppavBaseSet (le_refl 3) i ⊆
      (T.ι 0 ⁻¹' W (a α))∩(trivializationAt (Fin 4→ℂ) E i).baseSet :=
      fun x hx=>⟨hVC α x ((hVO α x).1 hx.1),hx.2⟩
    have hrh := (hρholo α).mono hsub
    have hfh := (hFrame (a α) i k l).mono hsub'
    have hEntry : (fun x : X => d5FrameMatAt i x (f α x) k l) =
        (fun x : X => ρ α x * d5FrameMatAt i x (frames (a α) x) k l) := by
      funext x
      unfold d5FrameMatAt f
      simp only [LinearMap.comp_smul,map_smul,Matrix.smul_apply,smul_eq_mul]
    rw [hEntry]
    exact hrh.mul hfh

end ActualUntwisting



section CrossingJet

/-- In a third-order parameter ring, the product of two first-order
matrix perturbations depends only on their first-order terms. -/
private theorem d5Jet_product {R : Type*} [CommRing R] (t : R) (ht : t^3=0)
    (A A₂ B B₂ : Matrix (Fin 2) (Fin 2) R) :
    (t • A+t^2 • A₂)*(t • B+t^2 • B₂)=t^2 • (A*B) := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [show t*t=t^2 by ring,show t*t^2=t^3 by ring,show t^2*t=t^3 by ring,
    show t^2*t^2=t^3*t by ring,ht,zero_mul]
  simp only [zero_smul,add_zero]

private theorem d5Jet_mul_cancel_complex {R : Type*} [CommRing R] [Algebra ℂ R]
    {t : R} (ht : t^2≠0) {z : ℂ} (h : t^2*algebraMap ℂ R z=0) : z=0 := by
  by_contra hz
  have hunit : IsUnit (algebraMap ℂ R z) := (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ R)
  obtain ⟨u,hu⟩ := hunit
  rw [← hu] at h
  have hh := congrArg (fun x : R => x*(↑u⁻¹ : R)) h
  rw [mul_assoc,Units.mul_inv, mul_one,zero_mul] at hh
  exact ht hh

/-- At an unglued transverse crossing, the first-order off-diagonal
deformation entries are forced to vanish when the two normal displacement
values differ. This uses the exact second-order commuting-action relation
after evaluation at the crossing, including arbitrary second-order entries. -/
private theorem d5CrossingOffDiagonal_zero {R : Type*} [CommRing R] [Algebra ℂ R]
    (t : R) (ht : t^3=0) (ht2 : t^2≠0) (h l : ℂ) (hne : h≠l)
    (D₁ : Matrix (Fin 2) (Fin 2) ℂ) (D₂ Z₂ Z'₂ : Matrix (Fin 2) (Fin 2) R)
    (hcomm :
      (t • Matrix.diagonal ![algebraMap ℂ R h,algebraMap ℂ R l]+t^2 • Z₂) *
        (t • D₁.map (algebraMap ℂ R)+t^2 • D₂) =
      (t • D₁.map (algebraMap ℂ R)+t^2 • D₂) *
        (t • Matrix.diagonal ![algebraMap ℂ R h,algebraMap ℂ R l]+t^2 • Z'₂)) :
    D₁ 0 1=0 ∧ D₁ 1 0=0 := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![algebraMap ℂ R h,algebraMap ℂ R l]
  let B : Matrix (Fin 2) (Fin 2) R := D₁.map (algebraMap ℂ R)
  have hEq : t^2 • (A*B)=t^2 • (B*A) := by
    simpa only [d5Jet_product t ht] using hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R=>M 0 1) hEq
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R=>M 1 0) hEq
  simp only [Matrix.smul_apply,smul_eq_mul,A,B,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.map_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h01 h10
  have e01 : t^2*algebraMap ℂ R ((h-l)*D₁ 0 1)=0 := by
    rw [map_mul,map_sub]
    linear_combination h01
  have e10 : t^2*algebraMap ℂ R ((l-h)*D₁ 1 0)=0 := by
    rw [map_mul,map_sub]
    linear_combination h10
  exact ⟨(mul_eq_zero.mp (d5Jet_mul_cancel_complex ht2 e01)).resolve_left (sub_ne_zero.mpr hne),
    (mul_eq_zero.mp (d5Jet_mul_cancel_complex ht2 e10)).resolve_left (sub_ne_zero.mpr hne.symm)⟩

end CrossingJet


section SquareCrossingDisplacements

private theorem d5Square_diag_half_ne : ((1+Complex.I)/2 : ℂ) ∉ ppavSquarePeriodPair.lattice := by
  convert d5Square_re_notMem (x := (1/2:ℝ)) (by norm_num) (by norm_num) (1/2) using 1
  push_cast
  ring

private theorem d5HalfPeriod_derivative_zero (L : PeriodPair) (a : ℂ) (ha : a+a∈L.lattice) :
    L.derivWeierstrassP a=0 := by
  have h := L.derivWeierstrassP_add_coe (-a) ⟨a+a,ha⟩
  change L.derivWeierstrassP (-a+(a+a))=L.derivWeierstrassP (-a) at h
  rw [show -a+(a+a)=a by ring,L.derivWeierstrassP_neg] at h
  exact CharZero.eq_neg_self_iff.mp h

private theorem d5Square_cubic :
    ppavSquarePeriodPair.g₃=0 ∧
    ppavSquarePeriodPair.g₂=4*(ppavSquarePeriodPair.weierstrassP (1/2))^2 := by
  let L := ppavSquarePeriodPair
  have h1lat : (1/2:ℂ)+1/2∈L.lattice := by
    rw [show (1/2:ℂ)+1/2=1 by ring]
    exact L.ω₁_mem_lattice
  have hlat : ((1+Complex.I)/2:ℂ)+(1+Complex.I)/2∈L.lattice := by
    rw [show ((1+Complex.I)/2:ℂ)+(1+Complex.I)/2=1+Complex.I by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  have h3 := L.derivWeierstrassP_sq ((1+Complex.I)/2) d5Square_diag_half_ne
  rw [d5HalfPeriod_derivative_zero L _ hlat,d5Square_halfperiod] at h3
  have hg3 : L.g₃=0 := by simpa using h3.symm
  have h2 := L.derivWeierstrassP_sq (1/2) d5Square_half_ne
  rw [d5HalfPeriod_derivative_zero L _ h1lat,hg3] at h2
  refine ⟨hg3,?_⟩
  apply mul_right_cancel₀ d5Square_e_ne
  linear_combination h2

private theorem d5Square_deriv_cubic (z : ℂ) (hz : z∉ppavSquarePeriodPair.lattice) :
    ppavSquarePeriodPair.derivWeierstrassP z^2 =
      4*ppavSquarePeriodPair.weierstrassP z*
        (ppavSquarePeriodPair.weierstrassP z-ppavSquarePeriodPair.weierstrassP (1/2))*
        (ppavSquarePeriodPair.weierstrassP z+ppavSquarePeriodPair.weierstrassP (1/2)) := by
  have h := ppavSquarePeriodPair.derivWeierstrassP_sq z hz
  rw [d5Square_cubic.1,d5Square_cubic.2] at h
  linear_combination h

private theorem d5Square_value_gt_half {x : ℝ} (hx : 0<x) (hx' : x<1/2) :
    (ppavSquarePeriodPair.weierstrassP (1/2)).re <
      (ppavSquarePeriodPair.weierstrassP x).re := by
  let L := ppavSquarePeriodPair
  let p := L.weierstrassP
  let e := p (1/2)
  have heR : e.im=0 := by
    simpa [e,p,Complex.ofReal_div] using d5Square_weierstrass_real (1/2)
  by_contra h
  obtain ⟨y,hy,hyx,hy1,hyP⟩ := d5Square_near_pole (e.re+1) x hx
  have hcont : ContinuousOn (fun z : ℝ=>(p z).re) (Icc y x) := by
    intro z hz
    have hL : (z:ℂ)∉L.lattice := by
      simpa using d5Square_re_notMem (hy.trans_le hz.1) (by linarith [hz.2]) 0
    exact (Complex.continuous_re.continuousAt.comp
      ((L.analyticOnNhd_weierstrassP _ hL).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨z,hz,hze⟩ := intermediate_value_Icc' (le_of_lt hyx) hcont
    (show e.re∈Icc ((p x).re) ((p y).re) from ⟨le_of_not_gt h,by linarith⟩)
  have hzL : (z:ℂ)∉L.lattice := by
    simpa using d5Square_re_notMem (hy.trans_le hz.1) (by linarith [hz.2]) 0
  have hzA : (z:ℂ)+1/2∉L.lattice := by
    change (z:ℂ)+1/2∉ppavSquarePeriodPair.lattice
    convert d5Square_re_notMem (x:=z+1/2) (by linarith [hz.1]) (by linarith [hz.2]) 0 using 1
    simp
  have hzE : p z=e := Complex.ext hze (by simp [heR,p,L,d5Square_weierstrass_real])
  have hp := d5Square_prod_horizontal z hzL hzA
  change (p z-e)*(p ((z:ℂ)+1/2)-e)=2*e^2 at hp
  rw [hzE,sub_self,zero_mul] at hp
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ d5Square_e_ne)) hp.symm

private theorem d5Square_deriv_real_nonzero {x : ℝ} (hx : 0<x) (hx' : x<1/2) :
    (ppavSquarePeriodPair.derivWeierstrassP x).im=0 ∧
      (ppavSquarePeriodPair.derivWeierstrassP x).re≠0 := by
  let L := ppavSquarePeriodPair
  let p := L.weierstrassP
  let e := p (1/2)
  let q := L.derivWeierstrassP x
  have heR : e.im=0 := by simpa [e,p,Complex.ofReal_div] using d5Square_weierstrass_real (1/2)
  have hpR : (p x).im=0 := d5Square_weierstrass_real x
  have hePos : 0<e.re := d5Square_e_pos
  have hpe : e.re<(p x).re := d5Square_value_gt_half hx hx'
  have hL : (x:ℂ)∉L.lattice := by simpa using d5Square_re_notMem hx (by linarith) 0
  have h := d5Square_deriv_cubic x hL
  change q^2=4*p x*(p x-e)*(p x+e) at h
  have hRe := congrArg Complex.re h
  have hIm := congrArg Complex.im h
  simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,hpR,heR] at hRe hIm
  have hp : 0<4*(p x).re*((p x).re-e.re)*((p x).re+e.re) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (hePos.trans hpe)) (sub_pos.mpr hpe))
      (add_pos (hePos.trans hpe) hePos)
  have hqn : q.re≠0 := by
    intro hq
    rw [hq,zero_mul] at hRe
    nlinarith [sq_nonneg q.im]
  have hz : q.re*q.im=0 := by nlinarith [hIm]
  exact ⟨(mul_eq_zero.mp hz).resolve_left hqn,hqn⟩

private theorem d5Square_deriv_quarter_negative :
    (ppavSquarePeriodPair.derivWeierstrassP (1/4)).re<0 := by
  let L := ppavSquarePeriodPair
  let p := L.weierstrassP
  let f (x:ℝ) := (p x).re
  let q (x:ℝ) := (L.derivWeierstrassP x).re
  obtain ⟨a,ha,ha',ha1,hap⟩ := d5Square_near_pole (p (1/4)).re (1/4) (by norm_num)
  have hL (x:ℝ) (hx:x∈Icc a (1/4)) : (x:ℂ)∉L.lattice := by
    simpa using d5Square_re_notMem (ha.trans_le hx.1) (by linarith [hx.2]) 0
  have hf (x:ℝ) (hx:x∈Icc a (1/4)) : HasDerivAt f (q x) x := by
    have h := (L.analyticOnNhd_weierstrassP x (hL x hx)).differentiableAt.hasDerivAt
    rw [L.deriv_weierstrassP] at h
    exact h.real_of_complex
  have hc : ContinuousOn f (Icc a (1/4)) := fun x hx=>(hf x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := exists_hasDerivAt_eq_slope f q ha' hc (fun x hx=>hf x ⟨hx.1.le,hx.2.le⟩)
  have hneg : q x<0 := by
    rw [hm]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (by simpa [f] using hap)) (sub_pos.mpr ha')
  have hqcont : ContinuousOn q (Icc x (1/4)) := by
    intro y hy
    have hy' : y∈Icc a (1/4) := ⟨hx.1.le.trans hy.1,hy.2⟩
    exact (Complex.continuous_re.continuousAt.comp
      ((L.analyticOnNhd_derivWeierstrassP y (hL y hy')).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  by_contra h
  obtain ⟨y,hy,hqy⟩ := intermediate_value_Icc hx.2.le hqcont
    (show (0:ℝ)∈Icc (q x) (q (1/4)) from ⟨hneg.le,by simpa [q,Complex.ofReal_div] using le_of_not_gt h⟩)
  have hqy' := d5Square_deriv_real_nonzero (ha.trans (hx.1.trans_le hy.1)) (by linarith [hy.2])
  exact hqy'.2 hqy

private def d5SquareDelta (z:ℂ) : ℂ :=
  ppavSquarePeriodPair.derivWeierstrassP z /
    (2*(ppavSquarePeriodPair.weierstrassP z-ppavSquarePeriodPair.weierstrassP (1/2)))

private theorem d5SquareDelta_odd (z : ℂ) : d5SquareDelta (-z) = -d5SquareDelta z := by
  simp [d5SquareDelta,PeriodPair.derivWeierstrassP_neg,PeriodPair.weierstrassP_neg,neg_div]

private theorem d5SquareDelta_quarter :
    d5SquareDelta (1/4) = -(1+(Real.sqrt 2:ℂ))*(Real.sqrt (ppavSquarePeriodPair.weierstrassP (1/2)).re:ℂ) := by
  let L := ppavSquarePeriodPair
  let e := L.weierstrassP (1/2)
  let p := L.weierstrassP (1/4)
  let q := L.derivWeierstrassP (1/4)
  let s := (Real.sqrt 2:ℂ)
  let t := (Real.sqrt e.re:ℂ)
  have hs : s^2=2 := by
    change (Real.sqrt 2:ℂ)^2=2
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hsp : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsN : s≠0 := by
    change (Real.sqrt 2:ℂ)≠0
    exact_mod_cast hsp.ne'
  have heN : e≠0 := d5Square_e_ne
  have hePos : 0<e.re := d5Square_e_pos
  have heR : e.im=0 := by simpa [e,Complex.ofReal_div] using d5Square_weierstrass_real (1/2)
  have ht : t^2=e := by
    calc
      t^2=(e.re:ℂ) := by
        change (Real.sqrt e.re:ℂ)^2=(e.re:ℂ)
        exact_mod_cast Real.sq_sqrt hePos.le
      _=e := Complex.ext (by simp) (by simp [heR])
  have hp : p=(1+s)*e := ppavSquareWeierstrass_quarter
  have hpe : p-e=s*e := by rw [hp]; ring
  have hsq := d5Square_deriv_cubic (1/4) d5Square_quarter_ne
  change q^2=4*p*(p-e)*(p+e) at hsq
  have hδ : d5SquareDelta (1/4)=q/(2*s*e) := by
    change q/(2*(p-e))=_
    rw [hpe,mul_assoc]
  have hδsq : (d5SquareDelta (1/4))^2=((1+s)*t)^2 := by
    rw [hδ,div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hsN) heN)),mul_pow,ht,hsq,hpe,hp]
    linear_combination (-4*e^3*s*(1+s))*hs
  have hfactor : (d5SquareDelta (1/4)-(1+s)*t)*(d5SquareDelta (1/4)+(1+s)*t)=0 := by
    linear_combination hδsq
  rcases mul_eq_zero.mp hfactor with h|h
  · have hR := congrArg Complex.re h
    have hqneg : q.re<0 := d5Square_deriv_quarter_negative
    have heeq : e=(e.re:ℂ) := Complex.ext (by simp) (by simpa using heR)
    rw [hδ,heeq] at hR
    have hneg : (q/(2*s*(e.re:ℂ))).re<0 := by
      rw [show (2:ℂ)*s*(e.re:ℂ)=((2*Real.sqrt 2*e.re:ℝ):ℂ) by push_cast; rfl]
      rw [Complex.div_ofReal_re]
      exact div_neg_of_neg_of_pos hqneg (by positivity)
    have hpos : ((1+s)*t).re>0 := by
      change ((1+(Real.sqrt 2:ℂ))*(Real.sqrt e.re:ℂ)).re>0
      simp [Complex.mul_re]
      positivity
    simp only [Complex.sub_re,Complex.zero_re] at hR
    linarith
  · change d5SquareDelta (1/4)=-(1+s)*t
    linear_combination h

end SquareCrossingDisplacements

section SquareSixCrossings

private theorem d5SquareDelta_secondChord :
    d5SquareDelta (Complex.I/2-1/4) =
      ((Real.sqrt 2:ℂ)-1)*(Real.sqrt (ppavSquarePeriodPair.weierstrassP (1/2)).re:ℂ) := by
  let L := ppavSquarePeriodPair
  let e := L.weierstrassP (1/2)
  let p := L.weierstrassP (1/4)
  let w := L.weierstrassP (Complex.I/2-1/4)
  let q := L.derivWeierstrassP (1/4)
  let r := L.derivWeierstrassP (Complex.I/2-1/4)
  let s := (Real.sqrt 2:ℂ)
  let t := (Real.sqrt e.re:ℂ)
  have hs : s^2=2 := by
    change (Real.sqrt 2:ℂ)^2=2
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hslt : Real.sqrt 2<2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hsN : s≠0 := by
    change (Real.sqrt 2:ℂ)≠0
    exact_mod_cast hspos.ne'
  have heN : e≠0 := d5Square_e_ne
  have hp : p=(1+s)*e := ppavSquareWeierstrass_quarter
  have hw : w=(1-s)*e := by
    have h := ppavSquareWeierstrass_chord_difference
    change p-w=2*s*e at h
    rw [hp] at h
    linear_combination -h
  have hnon₁ : p+e≠0 := by
    rw [hp,show (1+s)*e+e=(2+s)*e by ring]
    refine mul_ne_zero ?_ heN
    intro h
    have hh := congrArg Complex.re h
    simp [s] at hh
    linarith
  have hnon₂ : w+e≠0 := by
    rw [hw,show (1-s)*e+e=(2-s)*e by ring]
    refine mul_ne_zero ?_ heN
    intro h
    have hh := congrArg Complex.re h
    simp [s] at hh
    linarith
  have hnon₃ : p-e≠0 := by rw [hp,show (1+s)*e-e=s*e by ring]; exact mul_ne_zero hsN heN
  have hnon₄ : w-e≠0 := by rw [hw,show (1-s)*e-e=(-s)*e by ring]; exact mul_ne_zero (neg_ne_zero.mpr hsN) heN
  have hminus : -(1/4:ℂ)∉L.lattice := by
    intro h; exact d5Square_quarter_ne (by simpa using L.lattice.neg_mem h)
  have hchord : -(1/4:ℂ)+Complex.I/2∉L.lattice := by
    intro h
    apply d5Square_re_notMem (x:=1/4) (by norm_num) (by norm_num) (-1/2)
    convert L.lattice.neg_mem h using 1
    push_cast
    ring
  have hprod : ∀ z, z∉L.lattice → z+Complex.I/2∉L.lattice →
      (L.weierstrassP z-L.weierstrassP (Complex.I/2))*
        (L.weierstrassP (z+Complex.I/2)-L.weierstrassP (Complex.I/2))=2*e^2 := by
    intro z hz hza
    rw [d5Square_ihalf_value,sub_neg_eq_add,sub_neg_eq_add]
    exact d5Square_prod_vertical z hz hza
  have h := d5HalfRatio_antiperiod L (mul_ne_zero (by norm_num) (pow_ne_zero _ heN)) hprod hminus hchord
  rw [show -(1/4:ℂ)+Complex.I/2=Complex.I/2-1/4 by ring,
    d5Square_ihalf_value,L.weierstrassP_neg,L.derivWeierstrassP_neg,sub_neg_eq_add,
    sub_neg_eq_add,neg_div,neg_neg] at h
  change r/(2*(w+e))=q/(2*(p+e)) at h
  have hr : r*(2*(p+e))=q*(2*(w+e)) :=
    (div_eq_div_iff (mul_ne_zero (by norm_num) hnon₂) (mul_ne_zero (by norm_num) hnon₁)).mp h
  have hq := d5SquareDelta_quarter
  change q/(2*(p-e))= -(1+s)*t at hq
  have hqd := (div_eq_iff (mul_ne_zero (by norm_num) hnon₃)).mp hq
  change r/(2*(w-e))=(s-1)*t
  apply (div_eq_iff (mul_ne_zero (by norm_num) hnon₄)).mpr
  apply mul_right_cancel₀ (mul_ne_zero (show (2:ℂ)≠0 by norm_num) hnon₁)
  rw [hr,hqd,hp,hw]
  linear_combination (8*s*t*e^2)*hs

/-- The six actual nonzero separations have the cyclic values dictated by the
two marked chords and the period velocity entries S₀₂=S₁₂=1, S₀₁=0. -/
private def d5SquareCrossShift : Fin 6→ℂ := ![
  d5SquareDelta (Complex.I/2-1/4)+d5SquareDelta (1/4),
  d5SquareDelta (1/4),d5SquareDelta (1/4),
  d5SquareDelta (1/4)+d5SquareDelta (Complex.I/2-1/4),
  d5SquareDelta (Complex.I/2-1/4),d5SquareDelta (Complex.I/2-1/4)]

private theorem d5SquareCrossShift_values :
    d5SquareCrossShift = fun n => (Real.sqrt (ppavSquarePeriodPair.weierstrassP (1/2)).re:ℂ) *
      (![(-2:ℂ),-1-(Real.sqrt 2:ℂ),-1-(Real.sqrt 2:ℂ),-2,
        (Real.sqrt 2:ℂ)-1,(Real.sqrt 2:ℂ)-1] : Fin 6→ℂ) n := by
  let t := (Real.sqrt (ppavSquarePeriodPair.weierstrassP (1/2)).re:ℂ)
  let r := (Real.sqrt 2:ℂ)
  funext n
  fin_cases n
  · change d5SquareDelta (Complex.I/2-1/4)+d5SquareDelta (1/4)=t*(-2)
    rw [d5SquareDelta_secondChord,d5SquareDelta_quarter]
    dsimp [t]; ring
  · change d5SquareDelta (1/4)=t*(-1-r)
    rw [d5SquareDelta_quarter]
    dsimp [t,r]; ring
  · change d5SquareDelta (1/4)=t*(-1-r)
    rw [d5SquareDelta_quarter]
    dsimp [t,r]; ring
  · change d5SquareDelta (1/4)+d5SquareDelta (Complex.I/2-1/4)=t*(-2)
    rw [d5SquareDelta_quarter,d5SquareDelta_secondChord]
    dsimp [t]; ring
  · change d5SquareDelta (Complex.I/2-1/4)=t*(r-1)
    rw [d5SquareDelta_secondChord]
    dsimp [t,r]; ring
  · change d5SquareDelta (Complex.I/2-1/4)=t*(r-1)
    rw [d5SquareDelta_secondChord]
    dsimp [t,r]; ring

private theorem d5SquareCrossShift_ne (n : Fin 6) : d5SquareCrossShift n≠0 := by
  rw [d5SquareCrossShift_values]
  have ht : (Real.sqrt (ppavSquarePeriodPair.weierstrassP (1/2)).re:ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.2 d5Square_e_pos).ne'
  have hs : 1<Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  apply mul_ne_zero ht
  fin_cases n <;> simp
  all_goals
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith

end SquareSixCrossings
section ShiftedDolbeault

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols TorusDolbeaultModes TorusDolbeaultFourier
open TorusFourierSynthesis TorusFourierWeights TorusModeVector DerivativeTypes
open ContinuousAlternatingMap

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (b : Module.Basis ι ℤ L)

/-- The logarithmic differential of a possibly non-integral unitary character. -/
private def d5RealPhase (r : ι → ℝ) : E →L[ℝ] ℝ :=
  ∑ i, r i • ((b.ofZLatticeBasis ℝ L).coord i).toContinuousLinearMap

private def d5Prefactor : ℂ := 2*(Real.pi:ℂ)*Complex.I

private def d5Phase (r : ι → ℝ) : E →L[ℝ] ℂ :=
  d5Prefactor • Complex.ofRealCLM.comp (d5RealPhase L b r)

private def d5Eta (r : ι → ℝ) : E →L[ℝ] ℂ :=
  minusPart (d5Phase L b r)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem d5RealPhase_apply (r : ι → ℝ) (x : E) :
    d5RealPhase L b r x = ∑ j, r j * (b.ofZLatticeBasis ℝ L).coord j x := by
  simp [d5RealPhase,smul_eq_mul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem d5Phase_apply (r : ι → ℝ) (x : E) :
    d5Phase L b r x = d5Prefactor * ((d5RealPhase L b r x : ℝ) : ℂ) := by
  simp [d5Phase,smul_eq_mul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem d5Phase_re (r : ι → ℝ) (x : E) : (d5Phase L b r x).re = 0 := by
  simp [d5Phase_apply,d5Prefactor,Complex.mul_re,Complex.mul_im]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem d5Phase_im (r : ι → ℝ) (x : E) :
    (d5Phase L b r x).im = 2 * Real.pi * d5RealPhase L b r x := by
  simp [d5Phase_apply,d5Prefactor,Complex.mul_re,Complex.mul_im,mul_comm]

private theorem d5Eta_im (r : ι → ℝ) (x : E) :
    (d5Eta L b r x).im = Real.pi * (∑ j, r j * (b.ofZLatticeBasis ℝ L).coord j x) := by
  simp only [d5Eta, minusPart, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, Slots.J_apply, smul_eq_mul, Complex.mul_im, Complex.add_im,
    Complex.add_re, Complex.div_re, Complex.div_im, Complex.one_re, Complex.one_im,
    Complex.normSq_ofNat, Complex.I_re, Complex.I_im,d5Phase_re,d5Phase_im,zero_mul,one_mul,
    zero_add,add_zero,d5RealPhase_apply]
  norm_num [Complex.mul_re,Complex.mul_im,d5Phase_re]
  ring

private theorem d5Eta_I (r : ι → ℝ) (x : E) :
    d5Eta L b r (Complex.I • x) = -Complex.I * d5Eta L b r x := by
  rw [d5Eta,minusPart_complex_smul,Complex.conj_I]
  rfl

private def d5Dir (r : ι → ℝ) : E := ∑ j, r j • (b.ofZLatticeBasis ℝ L) j

private def d5Squares (r : ι → ℝ) : ℝ := ∑ j, (r j)^2

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem d5Dir_coord (r : ι → ℝ) (j : ι) :
    (b.ofZLatticeBasis ℝ L).coord j (d5Dir L b r) = r j := by
  classical
  simp [d5Dir,Module.Basis.coord_apply,Finsupp.single_apply]

private theorem d5Eta_dir_im (r : ι → ℝ) :
    (d5Eta L b r (d5Dir L b r)).im = Real.pi * d5Squares r := by
  simp only [d5Eta_im,d5Dir_coord,d5Squares,pow_two]

private def d5BasisNorm (B : Module.Basis ι ℝ E) : ℝ := ∑ j, ‖B j‖

private def d5ContractDir (r : ι → ℝ) : E :=
  (starRingEnd ℂ) ((d5Eta L b r (d5Dir L b r))⁻¹) • d5Dir L b r

private theorem d5ContractDir_eval (r : ι → ℝ) (hr : 0 < d5Squares r) :
    d5Eta L b r (d5ContractDir L b r) = 1 := by
  have hn : d5Eta L b r (d5Dir L b r) ≠ 0 := by
    intro h
    have hi := d5Eta_dir_im L b r
    rw [h,Complex.zero_im] at hi
    exact (ne_of_gt (mul_pos Real.pi_pos hr)) hi.symm
  unfold d5ContractDir d5Eta
  rw [minusPart_complex_smul,Complex.conj_conj]
  exact inv_mul_cancel₀ hn

/-- A lower bound on the shifted frequency distance controls the whole
contracting family uniformly, including arbitrarily large frequencies. -/
private theorem d5ContractDir_bound (r : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hr : ε ≤ d5Squares r) :
    ‖d5ContractDir L b r‖ ≤ (1+ε⁻¹)*d5BasisNorm (b.ofZLatticeBasis ℝ L)/Real.pi := by
  have hs : 0 < d5Squares r := hε.trans_le hr
  have hp : Real.pi * d5Squares r ≤ ‖d5Eta L b r (d5Dir L b r)‖ := by
    rw [← d5Eta_dir_im L b r]
    exact Complex.im_le_norm _
  have hpositive := (mul_pos Real.pi_pos hs).trans_le hp
  let B := b.ofZLatticeBasis ℝ L
  have hB : 0 ≤ d5BasisNorm B := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hK : 0 ≤ (1+ε⁻¹)*d5BasisNorm B/Real.pi := by positivity
  have hOne : 1 ≤ d5Squares r / ε := (le_div_iff₀ hε).2 (by simpa using hr)
  have habs (j : ι) : |r j| ≤ d5Squares r * (1+ε⁻¹) := by
    have hsq : (r j)^2 ≤ d5Squares r :=
      Finset.single_le_sum (fun i _=>sq_nonneg (r i)) (Finset.mem_univ j)
    have hn : |r j| ≤ (r j)^2+1 := by nlinarith [sq_nonneg (|r j|-1/2),sq_abs (r j)]
    calc
      _ ≤ d5Squares r+1 := by linarith
      _ ≤ d5Squares r+d5Squares r/ε := add_le_add_right hOne _
      _ = _ := by ring
  have hd : ‖d5Dir L b r‖ ≤ d5Squares r*(1+ε⁻¹)*d5BasisNorm B := by
    calc
      _ ≤ ∑ j, ‖r j • B j‖ := norm_sum_le _ _
      _ ≤ ∑ j, (d5Squares r*(1+ε⁻¹))*‖B j‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (habs j) (norm_nonneg _)
      _ = _ := by rw [d5BasisNorm,Finset.mul_sum]
  rw [d5ContractDir,norm_smul,Complex.norm_conj,norm_inv,← div_eq_inv_mul,div_le_iff₀ hpositive]
  calc
    _ ≤ d5Squares r*(1+ε⁻¹)*d5BasisNorm B := hd
    _ = (1+ε⁻¹)*d5BasisNorm B/Real.pi*(Real.pi*d5Squares r) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hK

/-- A single nonintegral phase coordinate excludes resonance and gives a
strict lower bound for all translated integral frequencies. -/
private theorem d5Shift_gap (α : ι → ℝ) (j : ι) (hn : ∀ m : ℤ, α j ≠ (m : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ι → ℤ, ε ≤ d5Squares (fun i => (m i : ℝ)+α i) := by
  let z := ⌊α j⌋
  let a := α j-(z:ℝ)
  have h0 : 0 < a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hn z)))
  have h1 : a < 1 := by
    change Int.fract (α j)<1
    exact Int.fract_lt_one _
  let δ := min a (1-a)
  have hδ : 0 < δ := lt_min h0 (sub_pos.mpr h1)
  refine ⟨δ^2,sq_pos_of_pos hδ,fun m=>?_⟩
  have he : (m j : ℝ)+α j = ((m j+z : ℤ):ℝ)+a := by push_cast; dsimp [a]; ring
  have hm : δ ≤ |(m j : ℝ)+α j| := by
    rw [he]
    by_cases hz : 0 ≤ m j+z
    · have hzr : (0:ℝ) ≤ ((m j+z : ℤ):ℝ) := by exact_mod_cast hz
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
    · have hz' : m j+z ≤ -1 := by omega
      have hzr : ((m j+z : ℤ):ℝ) ≤ -1 := by exact_mod_cast hz'
      exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))
  have hsq : δ^2 ≤ ((m j : ℝ)+α j)^2 := by
    rw [← sq_abs ((m j : ℝ)+α j)]
    exact pow_le_pow_left₀ hδ.le hm _
  exact hsq.trans (Finset.single_le_sum (fun i _=>sq_nonneg ((m i:ℝ)+α i)) (Finset.mem_univ j))

variable {k : ℕ}

/-- The Koszul contracting identity for a nonresonant translated frequency. -/
private theorem d5ShiftedKoszul (r : ι → ℝ) (hr : 0 < d5Squares r) (a : Alt (k+1) E) :
    antiInterior (d5ContractDir L b r) (leftWedge (d5Eta L b r) a) +
      leftWedge (d5Eta L b r) (antiInterior (d5ContractDir L b r) a) = a := by
  let ξ:=d5Eta L b r
  let z:=d5ContractDir L b r
  have hW : leftWedge ξ (antiInterior z a)=
      (1/2:ℂ) • (leftWedge ξ (a.curryLeft z)+Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    simp only [← leftWedgeCLM_apply,antiInterior,map_add,map_smul]
  rw [show antiInterior z (leftWedge ξ a)+leftWedge ξ (antiInterior z a)=
      (1/2:ℂ) • (((leftWedge ξ a).curryLeft z+leftWedge ξ (a.curryLeft z))+
        Complex.I • ((leftWedge ξ a).curryLeft (Complex.I • z)+leftWedge ξ (a.curryLeft (Complex.I • z)))) from by
      rw [antiInterior,hW]
      simp only [smul_add]
      abel,leftWedge_curryLeft,leftWedge_curryLeft]
  change (1/2:ℂ) • (ξ z • a+Complex.I • (ξ (Complex.I • z) • a))=a
  rw [show ξ (Complex.I • z)=-Complex.I*ξ z from d5Eta_I L b r z,
    show ξ z=1 from d5ContractDir_eval L b r hr]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,smul_eq_mul,mul_one]
  ring_nf
  rw [Complex.I_sq]
  ring

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem d5AntiInterior_bound (z : E) (a : Alt (k+1) E) :
    ‖antiInterior z a‖ ≤ ‖a‖*‖z‖ := by
  unfold antiInterior
  rw [norm_smul,Complex.norm_div,norm_one]
  simp only [Complex.norm_ofNat]
  have h₁:=norm_curry_eval_le z a
  have h₂:=norm_curry_eval_le (Complex.I • z) a
  rw [norm_smul,Complex.norm_I,one_mul] at h₂
  calc
    _ ≤ (1/2:ℝ)*(‖a.curryLeft z‖+‖Complex.I • a.curryLeft (Complex.I • z)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ _ := by rw [norm_smul,Complex.norm_I,one_mul]; linarith

/-- The translated mode contraction preserves rapid decay, using the uniform
lower bound rather than a bound depending on the individual mode. -/
private theorem d5ShiftedRapid (α : ι → ℝ) {ε : ℝ} (hε : 0<ε)
    (hgap : ∀ m : ι → ℤ, ε ≤ d5Squares (fun i=>(m i:ℝ)+α i))
    (a : (ι→ℤ)→Alt (k+1) E) (ha : RapidDecay a) :
    RapidDecay (fun m=>antiInterior (d5ContractDir L b (fun i=>(m i:ℝ)+α i)) (a m)) := by
  intro n
  obtain ⟨C,hC,h⟩ := ha n
  let R := (1+ε⁻¹)*d5BasisNorm (b.ofZLatticeBasis ℝ L)/Real.pi
  have hR : 0 ≤ R := (norm_nonneg _).trans (d5ContractDir_bound L b _ hε (hgap 0))
  refine ⟨R*C,mul_nonneg hR hC,fun m=>?_⟩
  calc
    _ ≤ freqHeight m^n * (‖a m‖ * ‖d5ContractDir L b (fun i=>(m i:ℝ)+α i)‖) :=
      mul_le_mul_of_nonneg_left (d5AntiInterior_bound _ _) (pow_nonneg (height_pos m).le _)
    _ ≤ freqHeight m^n*(‖a m‖*R) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d5ContractDir_bound L b _ hε (hgap m)) (norm_nonneg _))
      (pow_nonneg (height_pos m).le _)
    _ = R*(freqHeight m^n*‖a m‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h m) hR

end ShiftedDolbeault

section ShiftedDolbeaultActual

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols TorusDolbeaultModes TorusDolbeaultFourier TorusLefschetzWedge TorusDolbeault
open TorusFourierSynthesis TorusFourierWeights TorusModeVector DerivativeTypes ExponentialSeries TorusFourierCoefficients
open ContinuousAlternatingMap

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (b : Module.Basis ι ℤ L) {k : ℕ}

private theorem d5Eta_shift (α : ι → ℝ) (m : ι → ℤ) :
    d5Eta L b (fun i=>(m i:ℝ)+α i) = etaMode L b m+d5Eta L b α := by
  have hp : d5Phase L b (fun i=>(m i:ℝ)+α i)=modeLinear L b m+d5Phase L b α := by
    ext x
    apply Complex.ext
    · simp only [_root_.add_apply,Complex.add_re,d5Phase_re,modeLinear_re,add_zero]
    · simp only [_root_.add_apply,Complex.add_im,d5Phase_im,modeLinear_im,d5RealPhase_apply,modeReal_apply,
        Module.Basis.equivFun_apply,Module.Basis.coord_apply,add_mul,Finset.sum_add_distrib,mul_add]
  rw [d5Eta,etaMode,hp,d5Eta]
  ext x
  simp [minusPart,smul_eq_mul]
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem d5Wedge_add (u v : E →L[ℝ] ℂ) (a : Alt k E) :
    leftWedge (u+v) a = leftWedge u a+leftWedge v a := by
  ext w
  simp only [leftWedge_apply,_root_.add_apply,ContinuousAlternatingMap.add_apply,add_mul,smul_add,
    Finset.sum_add_distrib]

set_option maxHeartbeats 600000 in
omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem d5Rapid_constWedge (ξ : E →L[ℝ] ℂ) (a : (ι→ℤ)→Alt k E) (ha : RapidDecay a) :
    RapidDecay (fun m=>leftWedge ξ (a m)) := by
  intro n
  obtain ⟨C,hC,h⟩:=ha n
  let W : Alt k E →L[ℂ] Alt (k+1) E := leftWedgeCLM ξ
  let R := ‖W‖
  have hR : 0≤R := norm_nonneg W
  refine ⟨R*C,mul_nonneg hR hC,fun m=>?_⟩
  have hW : W (a m)=leftWedge ξ (a m) := leftWedgeCLM_apply ξ (a m)
  have hnorm : ‖leftWedge ξ (a m)‖≤R*‖a m‖ := by rw [←hW]; exact W.le_opNorm _
  calc
    _ ≤ freqHeight m^n * (R*‖a m‖) :=
      mul_le_mul_of_nonneg_left hnorm (pow_nonneg (height_pos m).le _)
    _ = R*(freqHeight m^n*‖a m‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h m) hR

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem d5Rapid_add (a c : (ι→ℤ)→Alt k E) (ha : RapidDecay a) (hc : RapidDecay c) :
    RapidDecay (fun m=>a m+c m) := by
  intro n
  obtain ⟨A,hA,ha⟩:=ha n
  obtain ⟨C,hC,hc⟩:=hc n
  refine ⟨A+C,add_nonneg hA hC,fun m=>?_⟩
  calc
    _ ≤ freqHeight m^n * (‖a m‖+‖c m‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (height_pos m).le _)
    _ = freqHeight m^n*‖a m‖+freqHeight m^n*‖c m‖ := by ring
    _ ≤ _ := add_le_add (ha m) (hc m)

private theorem d5Rapid_shiftWedge (α : ι→ℝ) (a : (ι→ℤ)→Alt k E) (ha : RapidDecay a) :
    RapidDecay (fun m=>leftWedge (d5Eta L b (fun i=>(m i:ℝ)+α i)) (a m)) := by
  simp only [d5Eta_shift,d5Wedge_add]
  exact d5Rapid_add _ _ (rapidDecay_wedgeMode L b _ ha) (d5Rapid_constWedge (d5Eta L b α) _ ha)

/-- The actual scalar Dolbeault differential after passing from unitary
quasiperiodic functions to periodic forms using the exponential character. -/
private def d5ShiftedDiff (α : ι→ℝ) (p : ℕ) (a : TorusSmoothForm L k) :=
  dTypeMinus p a+wedgeOneForm L (d5Eta L b α) a

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem d5FormCoeffRapid (a : TorusSmoothForm L k) : RapidDecay (formCoeff L b a) :=
  rapidDecay_torusCoeff L b (smoothCoverCoeff L a)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem d5TermSummable (A : (ι→ℤ)→Alt k E) (hA : RapidDecay A) (x : E) :
    Summable (fun m=>term (modeLinear L b m) (A m) x) := by
  apply Summable.of_norm
  simpa only [term,norm_smul,Complex.norm_exp,modeLinear_re,Real.exp_zero,one_mul] using
    rapidDecay_norm_summable hA

private theorem d5SynthesizePure (p : ℕ) (A : (ι→ℤ)→Alt k E) (hA : RapidDecay A)
    (hw : ∀ m,K (A m)=weight k p • A m) : synthesize L b A hA∈torusPureForms L p := by
  apply (mem_torusPureForms_iff L p _).2
  intro x
  rw [lift_synthesize]
  let T : Alt k E →L[ℂ] Alt k E := weight k p • ContinuousLinearMap.id ℂ (Alt k E)
  have hT (a:Alt k E) : T a=weight k p • a := by simp [T]
  rw [← KCLM_apply,← hT,KCLM.map_tsum (d5TermSummable L b A hA x),
    T.map_tsum (d5TermSummable L b A hA x)]
  apply tsum_congr
  intro m
  simp only [term,map_smul,KCLM_apply,hw,hT]
  exact smul_comm _ _ _

private theorem d5ShiftedDiff_synthesize (α : ι→ℝ) (p : ℕ) (hp : p≤k)
    (A : (ι→ℤ)→Alt k E) (hA : RapidDecay A)
    (hweight : ∀ m,K (A m)=weight k p • A m) :
    d5ShiftedDiff L b α p (synthesize L b A hA) =
      synthesize L b (fun m=>leftWedge (d5Eta L b (fun i=>(m i:ℝ)+α i)) (A m))
        (d5Rapid_shiftWedge L b α A hA) := by
  let a := synthesize L b A hA
  let B (m:ι→ℤ) := leftWedge (etaMode L b m) (A m)
  have hB : RapidDecay B := rapidDecay_wedgeMode L b A hA
  have hd : dTypeMinus p a=synthesize L b B hB := by
    have hcoeff (m:ι→ℤ) : formCoeff L b (dTypeMinus p a) m=B m := by
      rw [coeff_dbar L b p hp a (d5SynthesizePure L b p A hA hweight)]
      dsimp only [a]
      rw [coeff_synthesize]
    apply TorusSmoothForm.ext_of_lift
    funext x
    have h := congrArg (fun f:TorusSmoothForm L (k+1)=>f.lift x)
      (synthesize_fourier_coeff L b (dTypeMinus p a))
    rw [lift_synthesize] at h
    rw [← h,lift_synthesize]
    exact tsum_congr (fun m=>by rw [show torusCoeff L b (smoothCoverCoeff L (dTypeMinus p a)).toFun m = B m from hcoeff m])
  apply TorusSmoothForm.ext_of_lift
  funext x
  change (d5ShiftedDiff L b α p a).lift x = _
  rw [d5ShiftedDiff,TorusSmoothForm.lift_add,Pi.add_apply,hd,lift_wedgeOneForm,lift_synthesize,lift_synthesize]
  let ξ := d5Eta L b α
  have h1 := d5TermSummable L b _ hB x
  have h2 := d5TermSummable L b _ (d5Rapid_constWedge ξ A hA) x
  have hMap := (leftWedgeCLM ξ : Alt k E →L[ℂ] Alt (k+1) E).map_tsum
    (d5TermSummable L b A hA x)
  rw [lift_synthesize]
  change (∑' m,term (modeLinear L b m) (B m) x) +
      leftWedge ξ (∑' m,term (modeLinear L b m) (A m) x) = _
  rw [← leftWedgeCLM_apply,hMap]
  have hMapMode (m : ι→ℤ) : leftWedgeCLM ξ (term (modeLinear L b m) (A m) x)=
      term (modeLinear L b m) (leftWedge ξ (A m)) x := by
    simp only [term,map_smul,leftWedgeCLM_apply]
  simp_rw [hMapMode]
  rw [← h1.tsum_add h2]
  apply tsum_congr
  intro m
  rw [d5Eta_shift,d5Wedge_add]
  simp [term,smul_add,ξ,B]

private theorem d5ShiftedDiff_coeff (α : ι→ℝ) (p : ℕ) (hp : p≤k)
    (a : TorusSmoothForm L k) (ha : a∈torusPureForms L p) (m : ι→ℤ) :
    formCoeff L b (d5ShiftedDiff L b α p a) m =
      leftWedge (d5Eta L b (fun i=>(m i:ℝ)+α i)) (formCoeff L b a m) := by
  have hA := d5FormCoeffRapid L b a
  have hw := coeff_pure L b p a ha
  have h := d5ShiftedDiff_synthesize L b α p hp (formCoeff L b a) hA hw
  have hre : synthesize L b (formCoeff L b a) hA=a := synthesize_fourier_coeff L b a
  rw [hre] at h
  rw [h,coeff_synthesize]

/-- A genuine closed form for a nonresonant flat character connection is
exact. The primitive is a smooth Fourier synthesis with bounded contraction
at every translated mode. -/
private theorem d5Shifted_acyclic (α : ι→ℝ) (j : ι) (hn : ∀ m:ℤ,α j≠(m:ℝ))
    (p : ℕ) (hp : p≤k) (a : TorusSmoothForm L (k+1)) (ha : a∈torusPureForms L p)
    (hz : d5ShiftedDiff L b α p a=0) :
    ∃ c : TorusSmoothForm L k, c∈torusPureForms L p ∧ d5ShiftedDiff L b α p c=a := by
  obtain ⟨ε,hε,hgap⟩ := d5Shift_gap α j hn
  let A := formCoeff L b a
  let C (m : ι→ℤ) := antiInterior (d5ContractDir L b (fun i=>(m i:ℝ)+α i)) (A m)
  have hC : RapidDecay C := d5ShiftedRapid L b α hε hgap A (d5FormCoeffRapid L b a)
  have hw : ∀ m,K (C m)=weight k p • C m := fun m=>antiInterior_weight _ _ (coeff_pure L b p a ha m) _
  refine ⟨synthesize L b C hC,d5SynthesizePure L b p C hC hw,?_⟩
  have hZ (m : ι→ℤ) : leftWedge (d5Eta L b (fun i=>(m i:ℝ)+α i)) (A m)=0 := by
    rw [← d5ShiftedDiff_coeff L b α p (hp.trans (Nat.le_succ k)) a ha m,hz,formCoeff_zero]
  have hQ (m : ι→ℤ) : leftWedge (d5Eta L b (fun i=>(m i:ℝ)+α i)) (C m)=A m := by
    have h := d5ShiftedKoszul L b _ (hε.trans_le (hgap m)) (A m)
    rw [hZ] at h
    have hz' : antiInterior (d5ContractDir L b (fun i=>(m i:ℝ)+α i)) (0 : Alt (k+2) E)=0 := by
      ext v
      simp [antiInterior]
    rw [hz',zero_add] at h
    exact h
  rw [d5ShiftedDiff_synthesize L b α p hp C hC hw]
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [lift_synthesize,← synthesize_fourier_coeff L b a, lift_synthesize]
  exact tsum_congr (fun m=>by rw [hQ]; rfl)

end ShiftedDolbeaultActual


section CechTaylorJets

open scoped Polynomial
open Polynomial

/-- The native second infinitesimal neighbourhood of the parameter origin. -/
private def d5JetIdeal : Ideal ℂ[X] := Ideal.span {((X : ℂ[X])^3)}

private abbrev d5JetRing := ℂ[X] ⧸ d5JetIdeal
private def d5JetT : d5JetRing := Ideal.Quotient.mk d5JetIdeal X

private theorem d5JetT_cube : d5JetT^3=0 := by
  rw [d5JetT,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem d5JetT_square_ne : d5JetT^2≠0 := by
  intro h
  have hm : (X : ℂ[X])^2∈d5JetIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_pow,d5JetT] using h)
  change (X : ℂ[X])^2∈Ideal.span {((X : ℂ[X])^3)} at hm
  rw [Ideal.mem_span_singleton] at hm
  have hc := (Polynomial.X_pow_dvd_iff.mp hm) 2 (by norm_num)
  simp at hc

private theorem d5JetT_four : d5JetT^4=0 := by
  rw [pow_succ,d5JetT_cube,zero_mul]

/-- The Taylor polynomial in the actual quotient ring ℂ[t]/(t³).
The coefficients are derivatives of the given analytic path itself. -/
private def d5TaylorJet (f : ℂ→ℂ) : d5JetRing :=
  algebraMap ℂ d5JetRing (f 0)+
    algebraMap ℂ d5JetRing (deriv f 0)*d5JetT+
    algebraMap ℂ d5JetRing ((1/2:ℂ)*iteratedDeriv 2 f 0)*d5JetT^2

private theorem d5TaylorJet_congr {f g : ℂ→ℂ} (h : f=ᶠ[𝓝 0]g) :
    d5TaylorJet f=d5TaylorJet g := by
  simp only [d5TaylorJet,h.eq_of_nhds,h.deriv_eq,h.iteratedDeriv_eq 2]

private theorem d5TaylorJet_const (c : ℂ) :
    d5TaylorJet (fun _=>c)=algebraMap ℂ d5JetRing c := by
  simp [d5TaylorJet,iteratedDeriv_const]

private theorem d5TaylorJet_add {f g : ℂ→ℂ} (hf : ContDiffAt ℂ 2 f 0) (hg : ContDiffAt ℂ 2 g 0) :
    d5TaylorJet (fun t=>f t+g t)=d5TaylorJet f+d5TaylorJet g := by
  have hdf := hf.differentiableAt (by norm_num : (2:WithTop ℕ∞)≠0)
  have hdg := hg.differentiableAt (by norm_num : (2:WithTop ℕ∞)≠0)
  have hi := iteratedDeriv_add hf hg
  change iteratedDeriv 2 (fun t=>f t+g t) 0=iteratedDeriv 2 f 0+iteratedDeriv 2 g 0 at hi
  have hd : deriv (fun t=>f t+g t) 0=deriv f 0+deriv g 0 :=
    (hdf.hasDerivAt.add hdg.hasDerivAt).deriv
  simp only [d5TaylorJet,hd,hi,mul_add,map_add]
  ring

private theorem d5TaylorJet_sum {I : Type*} (s : Finset I) (f : I→ℂ→ℂ)
    (hf : ∀ i∈s,ContDiffAt ℂ 2 (f i) 0) :
    d5TaylorJet (fun t=>∑ i∈s,f i t)=∑ i∈s,d5TaylorJet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d5TaylorJet_const]
  | insert i s hi ih =>
    have hfi:=hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j∈s,ContDiffAt ℂ 2 (f j) 0 := fun j hj=>hf j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℂ 2 (fun t=>∑ j∈s,f j t) 0 :=
      ContDiffAt.sum (fun j hj=>hfs j hj)
    simp only [Finset.sum_insert hi]
    rw [d5TaylorJet_add hfi hsum,ih hfs]

private theorem d5TaylorJet_mul {f g : ℂ→ℂ} (hf : ContDiffAt ℂ 2 f 0) (hg : ContDiffAt ℂ 2 g 0) :
    d5TaylorJet (fun t=>f t*g t)=d5TaylorJet f*d5TaylorJet g := by
  have hdf := hf.differentiableAt (by norm_num : (2:WithTop ℕ∞)≠0)
  have hdg := hg.differentiableAt (by norm_num : (2:WithTop ℕ∞)≠0)
  have hi := iteratedDeriv_mul hf hg
  change iteratedDeriv 2 (fun t=>f t*g t) 0 = _ at hi
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one] at hi
  have hd : deriv (fun t=>f t*g t) 0=deriv f 0*g 0+f 0*deriv g 0 :=
    (hdf.hasDerivAt.mul hdg.hasDerivAt).deriv
  simp only [d5TaylorJet,hd,hi,mul_add,map_add,map_mul]
  have hhalf : algebraMap ℂ d5JetRing (1/2) * algebraMap ℂ d5JetRing 2=1 := by
    rw [← map_mul]
    ring_nf
    exact map_one _
  ring_nf
  simp only [d5JetT_cube,d5JetT_four,zero_mul,add_zero]
  linear_combination (algebraMap ℂ d5JetRing (deriv f 0)*algebraMap ℂ d5JetRing (deriv g 0)*d5JetT^2)*hhalf

private def d5MatrixJet {I J : Type*} (M : ℂ→Matrix I J ℂ) : Matrix I J d5JetRing :=
  fun i j=>d5TaylorJet (fun t=>M t i j)

private theorem d5MatrixJet_mul {I J K : Type*} [Fintype J]
    (A : ℂ→Matrix I J ℂ) (B : ℂ→Matrix J K ℂ)
    (hA : ∀ i j,ContDiffAt ℂ 2 (fun t=>A t i j) 0)
    (hB : ∀ j k,ContDiffAt ℂ 2 (fun t=>B t j k) 0) :
    d5MatrixJet (fun t=>A t*B t)=d5MatrixJet A*d5MatrixJet B := by
  ext i k
  simp only [d5MatrixJet,Matrix.mul_apply]
  rw [d5TaylorJet_sum Finset.univ _ (fun j _=>(hA i j).mul (hB j k))]
  exact Finset.sum_congr rfl (fun j _=>d5TaylorJet_mul (hA i j) (hB j k))

/-- The constant Gauss--Manin point is a holomorphic curve in the actual
period family, although the whole product trivialization is not holomorphic. -/
private def d5PointPath (x : D5X 3) (t : ℂ) : PPAVTotalSpace 3 :=
  ppavQuotient 3 (t,ppavGMTransport 3 t (Quotient.out x))

private theorem d5PointPath_at (x : D5X 3) {t : ℂ} (ht : t∈(ppavPeriodData 3).base) :
    d5PointPath x t=⟨⟨t,ht⟩,x⟩ := by
  rw [d5PointPath,ppavQuotient_of_mem ht,ContinuousLinearEquiv.symm_apply_apply]
  apply PPAVTotalSpace.ext
  · rfl
  · change (⟦Quotient.out x⟧ : D5X 3)=x
    exact Quotient.out_eq x

private theorem d5PointPath_zero (x : D5X 3) :
    d5PointPath x 0=(ppavAnalyticTotalSpace 3).ι 0 x := by
  rw [d5PointPath_at x (Metric.mem_ball_self ppavRadius_pos)]
  apply (ppavTotalHomeomorphProd 3).injective
  exact (d5Central_product x).symm

private theorem d5PointPath_holo (x : D5X 3) :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ×AbelianCover 3) ∞ (d5PointPath x) (ppavPeriodData 3).base := by
  apply (ppavQuotient_holomorphic 3).comp
  · rw [contMDiffOn_iff_contDiffOn]
    exact contDiffOn_id.prodMk (ppavGMTransport_const_holomorphic 3 (Quotient.out x))
  · exact fun t ht=>⟨ht,Set.mem_univ _⟩

/-- Every true holomorphic transition matrix in the SL4 extension has an
actual Taylor-jet matrix at the fixed Gauss--Manin point. -/
private theorem d5PathEntry_contDiff {W : Set (PPAVTotalSpace 3)} (hW : IsOpen W)
    {x : D5X 3} (hx : (ppavAnalyticTotalSpace 3).ι 0 x∈W)
    {f : PPAVTotalSpace 3→ℂ} (hf : ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W) :
    ContDiffAt ℂ 2 (fun t=>f (d5PointPath x t)) 0 := by
  have h0 : (0:ℂ)∈(ppavPeriodData 3).base := Metric.mem_ball_self ppavRadius_pos
  have hp := (d5PointPath_holo x).contMDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hx' : d5PointPath x 0∈W := by rw [d5PointPath_zero]; exact hx
  have h := (hf.contMDiffAt (hW.mem_nhds hx')).comp 0 hp
  rw [contMDiffAt_iff_contDiffAt] at h
  exact h.of_le (by norm_num)

private theorem d5PathCocycle_jet {I : Type*} (W : I→Set (PPAVTotalSpace 3))
    (M : I→I→PPAVTotalSpace 3→Matrix (Fin 4) (Fin 4) ℂ)
    (hW : ∀ i,IsOpen (W i))
    (hM : ∀ i j a b,ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y=>M i j y a b) (W i∩W j))
    (hc : ∀ i j k y,y∈W i∩W j∩W k→M i j y*M j k y=M i k y)
    (i j k : I) (x : D5X 3) (hx : (ppavAnalyticTotalSpace 3).ι 0 x∈W i∩W j∩W k) :
    d5MatrixJet (fun t=>M i j (d5PointPath x t))*
      d5MatrixJet (fun t=>M j k (d5PointPath x t)) =
      d5MatrixJet (fun t=>M i k (d5PointPath x t)) := by
  have hA (a b:Fin 4) := d5PathEntry_contDiff ((hW i).inter (hW j)) hx.1 (hM i j a b)
  have hB (a b:Fin 4) := d5PathEntry_contDiff ((hW j).inter (hW k)) (show _∈W j∩W k from ⟨hx.1.2,hx.2⟩) (hM j k a b)
  rw [← d5MatrixJet_mul _ _ hA hB]
  have h0 : (0:ℂ)∈(ppavPeriodData 3).base := Metric.mem_ball_self ppavRadius_pos
  have hp := ((d5PointPath_holo x).contMDiffAt (Metric.isOpen_ball.mem_nhds h0)).continuousAt
  have he : ∀ᶠ t in 𝓝 (0:ℂ),d5PointPath x t∈W i∩W j∩W k :=
    hp.eventually_mem ((((hW i).inter (hW j)).inter (hW k)).mem_nhds (by rw [d5PointPath_zero]; exact hx))
  ext a b
  apply d5TaylorJet_congr
  filter_upwards [he] with t ht
  exact congrArg (fun A:Matrix (Fin 4) (Fin 4) ℂ=>A a b) (hc i j k _ ht)

end CechTaylorJets


section CentralQuotientProbes

private def d5Rows (r0 : Fin 1→ℂ) (r1 r2 : Fin 2→ℂ) (r3 : Fin 1→ℂ) (r4 r5 : Fin 2→ℂ) :
    PPAVBlockIdx10→ℂ :=
  Sum.elim (Sum.elim (Sum.elim r0 r1) (Sum.elim r2 r3)) (Sum.elim r4 r5)

private def d5ProbeRaw (n : Fin 6) (u v : ℝ) (z : AbelianCover 3) : PPAVBlockIdx10→ℂ :=
  d5Rows (if n=0 then fun _=>ppavEvalH1 u v 0 (z 0) else 0)
    (if n=1 then fun a=>ppavEvalH2 a u v (z 1) else 0)
    (if n=2 then fun a=>ppavEvalH2 a u v (z 2) else 0)
    (if n=3 then fun _=>ppavEvalH1 u v (1/2) (z 0) else 0)
    (if n=4 then fun a=>ppavEvalH2 a u v (z 1) else 0)
    (if n=5 then fun a=>ppavEvalH2 a u v (z 2) else 0)

/-- The six families of genuine elliptic evaluation functionals in the
dual theta presentation, before passing to the quotient by G₀ᵀ. -/
private def d5ProbeRow (n : Fin 6) (u v : ℝ) (z : AbelianCover 3) : Fin 10→ℂ :=
  d5ProbeRaw n u v z ∘ ppavBlock10Equiv.symm

private def d5ProbeDir : Fin 6→Fin 3 := ![0,1,2,0,1,2]

private def d5ProbeEB (n : Fin 6) (u v : ℝ) (l : (ppavPeriodData 3).L₀) : ℂ :=
  ppavPBaseEB n l+(u:ℂ)*(ppavLatticeS l (d5ProbeDir n):ℂ)-
    (v:ℂ)*(ppavLatticeM l (d5ProbeDir n):ℂ)

private def d5ProbeChar (n : Fin 6) (u v : ℝ) (l : (ppavPeriodData 3).L₀) : ℂ :=
  Complex.exp (-2*(Real.pi:ℂ)*Complex.I*d5ProbeEB n u v l)

private theorem d5ProbeChar_add (n : Fin 6) (u v : ℝ) (l₁ l₂ : (ppavPeriodData 3).L₀) :
    d5ProbeChar n u v (l₁+l₂)=d5ProbeChar n u v l₁*d5ProbeChar n u v l₂ := by
  rw [d5ProbeChar,d5ProbeChar,d5ProbeChar,← Complex.exp_add]
  congr 1
  simp only [d5ProbeEB,ppavPBaseEB_add,ppavLatticeS_add,ppavLatticeM_add,Pi.add_apply,Int.cast_add]
  ring

private theorem d5ProbeChar_ne (n : Fin 6) (u v : ℝ) (l : (ppavPeriodData 3).L₀) :
    d5ProbeChar n u v l≠0 := Complex.exp_ne_zero _

private theorem d5Rows_vecMul (r0 : Fin 1→ℂ) (r1 r2 : Fin 2→ℂ) (r3 : Fin 1→ℂ) (r4 r5 : Fin 2→ℂ)
    (B0 : Matrix (Fin 1) (Fin 1) ℂ) (B1 B2 : Matrix (Fin 2) (Fin 2) ℂ)
    (B3 : Matrix (Fin 1) (Fin 1) ℂ) (B4 B5 : Matrix (Fin 2) (Fin 2) ℂ) :
    d5Rows r0 r1 r2 r3 r4 r5 ᵥ*
      Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks B0 0 0 B1) 0 0
        (Matrix.fromBlocks B2 0 0 B3)) 0 0 (Matrix.fromBlocks B4 0 0 B5) =
    d5Rows (r0 ᵥ* B0) (r1 ᵥ* B1) (r2 ᵥ* B2) (r3 ᵥ* B3) (r4 ᵥ* B4) (r5 ᵥ* B5) := by
  simp only [d5Rows,Matrix.vecMul_fromBlocks,Function.comp_def,Sum.elim_inl,
    Sum.elim_inr,Matrix.vecMul_zero,add_zero,zero_add]

private theorem d5Probe_block1 (u v : ℝ) (eb α w : ℂ) (m s : ℤ) :
    (fun _ : Fin 1=>ppavEvalH1 u v α (w+(m:ℂ)+(s:ℂ)*Complex.I)) ᵥ* ppavBlock1 eb α w s =
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(eb+(u:ℂ)*(s:ℂ)-(v:ℂ)*(m:ℂ))) •
        (fun _ : Fin 1=>ppavEvalH1 u v α w) := by
  funext j
  rw [Subsingleton.elim j 0]
  simpa only [Matrix.vecMul, dotProduct,Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul] using
    ppavEvalH1_intertwine u v eb α w m s

private theorem d5Probe_block2 (u v : ℝ) (eb w : ℂ) (m s : ℤ) :
    (fun a : Fin 2=>ppavEvalH2 a u v (w+(m:ℂ)+(s:ℂ)*Complex.I)) ᵥ* ppavBlock2 eb w m s =
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(eb+(u:ℂ)*(s:ℂ)-(v:ℂ)*(m:ℂ))) •
        (fun a : Fin 2=>ppavEvalH2 a u v w) := by
  funext j
  simpa only [Matrix.vecMul,dotProduct,Pi.smul_apply,smul_eq_mul] using
    ppavEvalH2_intertwine u v eb w m s j

private theorem d5ProbeRaw_intertwine (n : Fin 6) (u v : ℝ)
    (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    d5ProbeRaw n u v (z+ppavZCoord l.val) ᵥ* ppavJE10Raw l z =
      d5ProbeChar n u v l • d5ProbeRaw n u v z := by
  have hz (j:Fin 3) : (z+ppavZCoord l.val) j=z j+(ppavLatticeM l j:ℂ)+(ppavLatticeS l j:ℂ)*Complex.I := by
    rw [Pi.add_apply,ppavZCoord_L0,← add_assoc]
  unfold d5ProbeRaw ppavJE10Raw
  rw [d5Rows_vecMul]
  fin_cases n <;>
    simp only [hz,d5ProbeChar,d5ProbeEB,d5ProbeDir] <;>
    funext c <;>
    rcases c with (((i | i) | (i | i)) | (i | i)) <;>
    simp [d5Rows,Pi.smul_apply,smul_eq_mul]
  · simpa [Pi.smul_apply,smul_eq_mul] using congrFun
      (d5Probe_block1 u v (ppavPBaseEB 0 l) 0 (z 0) (ppavLatticeM l 0) (ppavLatticeS l 0)) i
  · simpa [Pi.smul_apply,smul_eq_mul] using congrFun
      (d5Probe_block2 u v (ppavPBaseEB 1 l) (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1)) i
  · simpa [Pi.smul_apply,smul_eq_mul] using congrFun
      (d5Probe_block2 u v (ppavPBaseEB 2 l) (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2)) i
  · simpa [Pi.smul_apply,smul_eq_mul] using congrFun
      (d5Probe_block1 u v (ppavPBaseEB 3 l) (1/2) (z 0) (ppavLatticeM l 0) (ppavLatticeS l 0)) i
  · simpa [Pi.smul_apply,smul_eq_mul] using congrFun
      (d5Probe_block2 u v (ppavPBaseEB 4 l) (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1)) i
  · simpa [Pi.smul_apply,smul_eq_mul] using congrFun
      (d5Probe_block2 u v (ppavPBaseEB 5 l) (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2)) i

private theorem d5ProbeRow_intertwine (n : Fin 6) (u v : ℝ)
    (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    d5ProbeRow n u v (z+ppavZCoord l.val) ᵥ* ppavJE10 l z =
      d5ProbeChar n u v l • d5ProbeRow n u v z := by
  funext c
  rw [Matrix.vecMul,dotProduct,← ppavBlock10Equiv.sum_comp]
  have h := congrFun (d5ProbeRaw_intertwine n u v l z) (ppavBlock10Equiv.symm c)
  simpa only [d5ProbeRow,Function.comp_apply,ppavJE10,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Matrix.vecMul,dotProduct,Pi.smul_apply] using h

private def d5NodePlusU : Fin 6→ℝ := ![0,1/4,1/4,1/4,0,0]
private def d5NodePlusV : Fin 6→ℝ := ![0,0,0,0,1/2,1/2]
private def d5NodeNext : Fin 6→Fin 6 := ![1,2,3,4,5,0]
private def d5NodeNextU : Fin 6→ℝ := ![0,0,0,1/4,1/4,1/4]
private def d5NodeNextV : Fin 6→ℝ := ![0,0,0,0,0,-1/2]

set_option maxHeartbeats 1500000 in
/-- The exact row relations identify the two evaluation functionals at each
of the six glued nodes. The six additional crossings have no fabricated row
relation in the quotient presentation. -/
private theorem d5Probe_glued_rel (n : Fin 6) (z : AbelianCover 3) :
    d5ProbeRow n (d5NodePlusU n) (d5NodePlusV n) z-
      d5ProbeRow (d5NodeNext n) (d5NodeNextU n) (d5NodeNextV n) z =
        ppavG0 z n := by
  have hs0 : ppavBlock10Equiv.symm 0 = Sum.inl (Sum.inl (Sum.inl 0)) := by decide
  have hs1 : ppavBlock10Equiv.symm 1 = Sum.inl (Sum.inl (Sum.inr 0)) := by decide
  have hs2 : ppavBlock10Equiv.symm 2 = Sum.inl (Sum.inl (Sum.inr 1)) := by decide
  have hs3 : ppavBlock10Equiv.symm 3 = Sum.inl (Sum.inr (Sum.inl 0)) := by decide
  have hs4 : ppavBlock10Equiv.symm 4 = Sum.inl (Sum.inr (Sum.inl 1)) := by decide
  have hs5 : ppavBlock10Equiv.symm 5 = Sum.inl (Sum.inr (Sum.inr 0)) := by decide
  have hs6 : ppavBlock10Equiv.symm 6 = Sum.inr (Sum.inl 0) := by decide
  have hs7 : ppavBlock10Equiv.symm 7 = Sum.inr (Sum.inl 1) := by decide
  have hs8 : ppavBlock10Equiv.symm 8 = Sum.inr (Sum.inr 0) := by decide
  have hs9 : ppavBlock10Equiv.symm 9 = Sum.inr (Sum.inr 1) := by decide
  funext c
  fin_cases n <;> fin_cases c <;> norm_num [d5ProbeRow,d5ProbeRaw,d5Rows,d5NodePlusU,d5NodePlusV,
    d5NodeNext,d5NodeNextU,d5NodeNextV,ppavG0,hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8,hs9]

/-- Restrict an evaluation functional to the genuine rank-four central
kernel in its native augmented frame. -/
private def d5ProbeInFrame (n : Fin 6) (u v : ℝ) (yi y : AbelianCover 3) : Fin 4→ℂ :=
  d5ProbeRow n u v (ppavZCoord y) ᵥ* ppavLocalFrame yi y

private theorem d5ProbeInFrame_glued (n : Fin 6) (yi y : AbelianCover 3)
    (h : (ppavAugMatrix yi y).det≠0) :
    d5ProbeInFrame n (d5NodePlusU n) (d5NodePlusV n) yi y =
      d5ProbeInFrame (d5NodeNext n) (d5NodeNextU n) (d5NodeNextV n) yi y := by
  have hrow := d5Probe_glued_rel n (ppavZCoord y)
  have hzero : ppavG0 (ppavZCoord y) n ᵥ* ppavLocalFrame yi y=0 := by
    funext j
    have h' := congrArg (fun M:Matrix (Fin 6) (Fin 4) ℂ=>M n j) (ppavG0_mul_localFrame h)
    simpa only [Matrix.vecMul,dotProduct,Matrix.mul_apply,Matrix.zero_apply,Pi.zero_apply] using h'
  rw [← hrow,Matrix.sub_vecMul,sub_eq_zero] at hzero
  exact hzero

end CentralQuotientProbes


section ActualRelativeDifferential

/-- In the fixed central real coordinates, the vertical antiholomorphic
directions of the varying torus are ∂/∂qⱼ − Ω(t)ᵢⱼ ∂/∂xᵢ.
These use the actual real derivatives of sections, not a substitute
coefficient differential. -/
private def d5RelativeD (t : ℂ) (j : Fin 3) (f : AbelianCover 3→ℂ)
    (w : AbelianCover 3) : ℂ :=
  fderiv ℝ f w (fun i=>ppavOmega 3 0 i j)-
    ∑ i:Fin 3,ppavOmega 3 t i j*fderiv ℝ f w (Pi.single i 1)

/-- The period velocity is precisely the first-order term in this spanning
family of vertical (0,1) differential operators. -/
private def d5RelativeVelocity (j : Fin 3) (f : AbelianCover 3→ℂ)
    (w : AbelianCover 3) : ℂ :=
  -∑ i:Fin 3,(ppavVelMat 3 i j:ℂ)*fderiv ℝ f w (Pi.single i 1)

private theorem d5RelativeD_linear {t : ℂ} (ht : t∈(ppavPeriodData 3).base)
    (j : Fin 3) (f : AbelianCover 3→ℂ) (w : AbelianCover 3) :
    d5RelativeD t j f w=d5RelativeD 0 j f w+t*d5RelativeVelocity j f w := by
  have hΩ (i:Fin 3) : ppavOmega 3 t i j=ppavOmega 3 0 i j+t*(ppavVelMat 3 i j:ℂ) := by
    rw [ppavOmega_of_mem ht,ppavOmega_zero]
    rfl
  unfold d5RelativeD d5RelativeVelocity
  simp only [hΩ,add_mul,Finset.sum_add_distrib,mul_neg]
  rw [Finset.mul_sum]
  ring_nf

/-- Pulling a holomorphic function back by the real Gauss--Manin map is
annihilated by the exact relative antiholomorphic directions. -/
private theorem d5RelativeD_pullback (t : ℂ) (j : Fin 3) (f : AbelianCover 3→ℂ)
    (w : AbelianCover 3) (hf : DifferentiableAt ℂ f (ppavGMTransport 3 t w)) :
    d5RelativeD t j (fun z=>f (ppavGMTransport 3 t z)) w=0 := by
  let G := ppavGMTransport 3 t
  let D := fderiv ℂ f (G w)
  have hd : fderiv ℝ (fun z=>f (G z)) w=(D.restrictScalars ℝ).comp G.toContinuousLinearMap :=
    ((hf.hasFDerivAt.restrictScalars ℝ).comp w G.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (fun z=>f (G z)) w (fun i=>ppavOmega 3 0 i j)-
    ∑ i:Fin 3,ppavOmega 3 t i j*fderiv ℝ (fun z=>f (G z)) w (Pi.single i 1)=0
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',ContinuousLinearEquiv.coe_coe,
    G,ppavGMTransport_inr,ppavGMTransport_inl]
  have hcol : (fun i=>ppavOmega 3 t i j)=(∑ i:Fin 3,ppavOmega 3 t i j • (Pi.single i 1:AbelianCover 3)) := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  rw [hcol,map_sum]
  simp only [map_smul,smul_eq_mul,sub_self]

/-- The actual holomorphic Čech functions supplied by an extension satisfy
the relative differential equation in the real product coordinates. -/
private theorem d5RelativeD_transition {t : ℂ} (ht : t∈(ppavPeriodData 3).base)
    (j : Fin 3) (w : AbelianCover 3)
    {U : Set (PPAVTotalSpace 3)} (hU : IsOpen U)
    {h : PPAVTotalSpace 3→ℂ} (hh : ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ h U)
    (hw : ppavQuotient 3 (t,ppavGMTransport 3 t w)∈U) :
    d5RelativeD t j (fun v=>h (ppavQuotient 3 (t,ppavGMTransport 3 t v))) w=0 := by
  apply d5RelativeD_pullback t j (fun v=>h (ppavQuotient 3 (t,v))) w
  let z:=ppavGMTransport 3 t w
  have hq : ContMDiffAt 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ×AbelianCover 3) ∞
      (ppavQuotient 3) (t,z) :=
    (ppavQuotient_holomorphic 3).contMDiffAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨ht,Set.mem_univ _⟩)
  have hlin : ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ×AbelianCover 3) ∞
      (fun v:AbelianCover 3=>(t,v)) z := by
    rw [contMDiffAt_iff_contDiffAt]
    exact contDiffAt_const.prodMk contDiffAt_id
  have hf := (hh.contMDiffAt (hU.mem_nhds hw)).comp z (hq.comp z hlin)
  rw [contMDiffAt_iff_contDiffAt] at hf
  exact hf.differentiableAt (by simp)

/-- Arbitrary constant complex combinations of actual real directional
derivatives. This includes the relative operators above. -/
private def d5ConstDiff {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : I→E) (c : I→ℂ) (f : E→ℂ) (x : E) : ℂ :=
  ∑ i,c i*fderiv ℝ f x (v i)

private theorem d5ConstDiff_derivative {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : I→E) (c : I→ℂ) (f : E→ℂ) (x a : E) (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (d5ConstDiff v c f) x a=
      ∑ i,c i*(fderiv ℝ (fderiv ℝ f) x a) (v i) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfd.differentiable (by simp)).differentiableAt
  let A (i:I) : E →L[ℝ] ℂ :=
    c i • ((ContinuousLinearMap.apply ℝ ℂ (v i)).comp (fderiv ℝ (fderiv ℝ f) x))
  have hA (i:I) : HasFDerivAt (fun z=>c i*fderiv ℝ f z (v i)) (A i) x := by
    have he := (ContinuousLinearMap.apply ℝ ℂ (v i)).hasFDerivAt.comp x hdf.hasFDerivAt
    convert he.const_smul (c i) using 1
    funext z
    simp [Function.comp_def,smul_eq_mul]
  have h := (HasFDerivAt.sum (u:=Finset.univ) (fun i _=>hA i)).fderiv
  have heq : d5ConstDiff v c f=∑ i,fun z=>c i*fderiv ℝ f z (v i) := by
    funext z; simp [d5ConstDiff,Finset.sum_apply]
  rw [heq,h]
  simp only [_root_.sum_apply,A,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,smul_eq_mul]

/-- Constant vertical directions commute on the original smooth Functions;
the proof is the genuine symmetry of their real Hessian. -/
private theorem d5ConstDiff_comm {I J E : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : I→E) (c : I→ℂ) (u : J→E) (a : J→ℂ) (f : E→ℂ) (hf : ContDiff ℝ ∞ f) :
    d5ConstDiff v c (d5ConstDiff u a f)=d5ConstDiff u a (d5ConstDiff v c f) := by
  funext x
  have hsymm := (hf.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp)
  change (∑ i,c i*fderiv ℝ (d5ConstDiff u a f) x (v i))=
    ∑ j,a j*fderiv ℝ (d5ConstDiff v c f) x (u j)
  simp_rw [d5ConstDiff_derivative _ _ _ _ _ hf,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [hsymm (v i) (u j)]
  ring

end ActualRelativeDifferential

section RelativePoincare

/-- The integral imaginary-period coordinate on the real central cover. -/
private def d5QCoord (j : Fin 3) : AbelianCover 3 →L[ℝ] ℝ :=
  ∑ m:Fin 3,ppavImBaseInv 3 j m •
    Complex.imCLM.comp (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 3=>ℂ) m)).restrictScalars ℝ)

private theorem d5QCoord_apply (j : Fin 3) (w : AbelianCover 3) :
    d5QCoord j w=(ppavImBaseInv 3 *ᵥ fun m=>(w m).im) j := by
  simp [d5QCoord,Matrix.mulVec,dotProduct,smul_eq_mul]

private theorem d5QCoord_a (i j : Fin 3) : d5QCoord j (Pi.single i 1)=0 := by
  rw [d5QCoord_apply]
  have h : (fun m:Fin 3=>((Pi.single i (1:ℂ):AbelianCover 3) m).im)=0 := by
    funext m; by_cases hm:m=i <;> simp [hm]
  rw [h,Matrix.mulVec_zero,Pi.zero_apply]

private theorem d5QCoord_b (i j : Fin 3) :
    d5QCoord j (fun k=>ppavOmega 3 0 k i)= (Pi.single i (1:ℝ) : Fin 3→ℝ) j := by
  rw [d5QCoord_apply]
  have h : (fun m:Fin 3=>(ppavOmega 3 0 m i).im)=fun m=>ppavImBase 3 m i := by
    funext m; simp [ppavOmega_zero]
  rw [h]
  change (ppavImBaseInv 3*ppavImBase 3) j i = _
  rw [ppavImBaseInv_mul]
  by_cases h:j=i <;> simp [Matrix.one_apply,h]

private theorem d5QCoord_lattice (l : (ppavPeriodData 3).L₀) (j : Fin 3) :
    d5QCoord j l.val=(ppavLatticeQ l j:ℝ) := by
  rw [d5QCoord_apply]
  have h : (fun m:Fin 3=>(l.val m).im)=ppavImBase 3 *ᵥ (fun m=>(ppavLatticeQ l m:ℝ)) := by
    funext m
    rw [ppavL0_val_eq]
    simp [Matrix.mulVec,dotProduct,ppavImBase,ppavImZero,Complex.mul_im,Complex.mul_re]
  rw [h,Matrix.mulVec_mulVec,ppavImBaseInv_mul,Matrix.one_mulVec]

/-- The holomorphic dual parameter p has the standard Poincaré factor
exp(-2πi ∑ qⱼ(l)pⱼ); this smooth gauge realizes it on the fixed cover. -/
private def d5PoincarePhase (p : AbelianCover 3) : AbelianCover 3→L[ℝ]ℂ :=
  (-2*(Real.pi:ℂ)*Complex.I) • ∑ j:Fin 3,p j • Complex.ofRealCLM.comp (d5QCoord j)

private def d5PoincareGauge (p w : AbelianCover 3) : ℂ := Complex.exp (d5PoincarePhase p w)

private theorem d5PoincarePhase_apply (p w : AbelianCover 3) :
    d5PoincarePhase p w=(-2*(Real.pi:ℂ)*Complex.I)*∑ j:Fin 3,p j*(d5QCoord j w:ℂ) := by
  simp [d5PoincarePhase,smul_eq_mul]

private theorem d5PoincarePhase_a (p : AbelianCover 3) (i : Fin 3) :
    d5PoincarePhase p (Pi.single i 1)=0 := by
  simp [d5PoincarePhase_apply,d5QCoord_a]

private theorem d5PoincarePhase_b (p : AbelianCover 3) (i : Fin 3) :
    d5PoincarePhase p (fun k=>ppavOmega 3 0 k i)=-2*(Real.pi:ℂ)*Complex.I*p i := by
  rw [d5PoincarePhase_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [d5QCoord_b]
  · intro j hj hji
    simp [d5QCoord_b,Pi.single_eq_of_ne hji]
  · simp

private theorem d5PoincareGauge_lattice (p w : AbelianCover 3) (l : (ppavPeriodData 3).L₀) :
    d5PoincareGauge p (w+l.val)=
      Complex.exp ((-2*(Real.pi:ℂ)*Complex.I)*∑ j:Fin 3,p j*(ppavLatticeQ l j:ℂ)) *
        d5PoincareGauge p w := by
  unfold d5PoincareGauge
  rw [map_add,Complex.exp_add,d5PoincarePhase_apply p l.val]
  simp only [d5QCoord_lattice]
  exact mul_comm _ _

private theorem d5PoincareGauge_D (t : ℂ) (p : AbelianCover 3) (j : Fin 3) (w : AbelianCover 3) :
    d5RelativeD t j (d5PoincareGauge p) w=
      (-2*(Real.pi:ℂ)*Complex.I*p j)*d5PoincareGauge p w := by
  let P := d5PoincarePhase p
  have hfd : fderiv ℝ (d5PoincareGauge p) w= d5PoincareGauge p w • P := by
    exact (P.hasFDerivAt.cexp).fderiv
  rw [d5RelativeD,hfd,_root_.smul_apply,d5PoincarePhase_b]
  simp [P,d5PoincarePhase_a,smul_eq_mul,mul_comm]

end RelativePoincare


section ProbeHolomorphicParameter

private def d5ProbePointB (n : Fin 6) (w : ℂ) : AbelianCover 3 :=
  match n with
  | 0 => ![w,0,0]
  | 1 => ![0,w,0]
  | 2 => ![0,1/4,w]
  | 3 => ![w,1/4,1/4]
  | 4 => ![1/4,w,1/4]
  | _ => ![1/4,Complex.I/2,w]

private theorem d5ProbeEB_gaussian (n : Fin 6) (u v : ℝ) (l : (ppavPeriodData 3).L₀) :
    d5ProbeEB n u v l =
      ∑ i:Fin 3,(((d5ProbePointB n ((u:ℂ)+(v:ℂ)*Complex.I) i).re:ℂ)*(ppavLatticeS l i:ℂ)-
        ((d5ProbePointB n ((u:ℂ)+(v:ℂ)*Complex.I) i).im:ℂ)*(ppavLatticeM l i:ℂ)) := by
  fin_cases n <;>
    norm_num [d5ProbeEB,d5ProbePointB,d5ProbeDir,ppavPBaseEB,Fin.sum_univ_three,
      Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

private def d5ProbeHolGauge (n : Fin 6) (u v : ℝ) (z : AbelianCover 3) : ℂ :=
  Complex.exp ((-2*(Real.pi:ℂ)*Complex.I)*
    ∑ i:Fin 3,((d5ProbePointB n ((u:ℂ)+(v:ℂ)*Complex.I) i).im:ℂ)*z i)

private def d5ProbeHolRow (n : Fin 6) (u v : ℝ) (z : AbelianCover 3) : Fin 10→ℂ :=
  d5ProbeHolGauge n u v z • d5ProbeRow n u v z

private theorem d5ProbeHolGauge_factor (n : Fin 6) (u v : ℝ)
    (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    d5ProbeHolGauge n u v (z+ppavZCoord l.val)*d5ProbeChar n u v l =
      Complex.exp ((-2*(Real.pi:ℂ)*Complex.I)*
        ∑ i:Fin 3,d5ProbePointB n ((u:ℂ)+(v:ℂ)*Complex.I) i*(ppavLatticeS l i:ℂ))*
      d5ProbeHolGauge n u v z := by
  unfold d5ProbeHolGauge d5ProbeChar
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  rw [d5ProbeEB_gaussian]
  let a := d5ProbePointB n ((u:ℂ)+(v:ℂ)*Complex.I)
  change (-2*(Real.pi:ℂ)*Complex.I)*(∑ i,((a i).im:ℂ)*(z i+ppavZCoord l.val i))+
    (-2*(Real.pi:ℂ)*Complex.I)*(∑ i,(((a i).re:ℂ)*(ppavLatticeS l i:ℂ)-((a i).im:ℂ)*(ppavLatticeM l i:ℂ))) =
      (-2*(Real.pi:ℂ)*Complex.I)*(∑ i,a i*(ppavLatticeS l i:ℂ))+
        (-2*(Real.pi:ℂ)*Complex.I)*(∑ i,((a i).im:ℂ)*z i)
  rw [← mul_add,← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ppavZCoord_L0]
  have ha : a i=((a i).re:ℂ)+((a i).im:ℂ)*Complex.I := (Complex.re_add_im (a i)).symm
  linear_combination -((ppavLatticeS l i:ℂ))*ha

private theorem d5ProbeHolRow_intertwine (n : Fin 6) (u v : ℝ)
    (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    d5ProbeHolRow n u v (z+ppavZCoord l.val) ᵥ* ppavJE10 l z =
      Complex.exp ((-2*(Real.pi:ℂ)*Complex.I)*
        ∑ i:Fin 3,d5ProbePointB n ((u:ℂ)+(v:ℂ)*Complex.I) i*(ppavLatticeS l i:ℂ))•
        d5ProbeHolRow n u v z := by
  unfold d5ProbeHolRow
  rw [Matrix.smul_vecMul,d5ProbeRow_intertwine,smul_smul,smul_smul,d5ProbeHolGauge_factor]

/-- The marked curve parameter on the normalized dual torus is obtained by
the actual transpose of the Gaussian imaginary-period matrix. -/
private def d5ProbePointA (n : Fin 6) (w : ℂ) : AbelianCover 3 :=
  (ppavTwoQInt.transpose.map Int.cast) *ᵥ d5ProbePointB n w

private theorem d5ProbePointA_pairing (n : Fin 6) (w : ℂ) (l : (ppavPeriodData 3).L₀) :
    (∑ i:Fin 3,d5ProbePointB n w i*(ppavLatticeS l i:ℂ)) =
      ∑ j:Fin 3,d5ProbePointA n w j*(ppavLatticeQ l j:ℂ) := by
  simp only [d5ProbePointA,ppavLatticeS,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.transpose_apply,
    Int.cast_sum,Int.cast_mul]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end ProbeHolomorphicParameter


section RelativeDifferentialConnection

private def d5RelBasicVector (j : Fin 3) : Unit ⊕ Fin 3 → AbelianCover 3 :=
  Sum.elim (fun _=>fun k=>ppavOmega 3 0 k j) (fun i=>Pi.single i 1)

private def d5RelBasicWeight (t : ℂ) (j : Fin 3) : Unit ⊕ Fin 3 → ℂ :=
  Sum.elim (fun _=>1) (fun i=>-ppavOmega 3 t i j)

private theorem d5RelativeD_as_const (t : ℂ) (j : Fin 3) (f : AbelianCover 3→ℂ) :
    d5RelativeD t j f=d5ConstDiff (d5RelBasicVector j) (d5RelBasicWeight t j) f := by
  funext w
  simp [d5RelativeD,d5ConstDiff,d5RelBasicVector,d5RelBasicWeight,Fintype.sum_sum_type,neg_mul,
    Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem d5RelativeD_comm (t : ℂ) (i j : Fin 3) (f : AbelianCover 3→ℂ)
    (hf : ContDiff ℝ ∞ f) :
    d5RelativeD t i (d5RelativeD t j f)=d5RelativeD t j (d5RelativeD t i f) := by
  simp only [d5RelativeD_as_const]
  exact d5ConstDiff_comm _ _ _ _ f hf

private theorem d5RelativeD_leibniz (t : ℂ) (j : Fin 3) (f g : AbelianCover 3→ℂ)
    (w : AbelianCover 3) (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    d5RelativeD t j (fun x=>f x*g x) w=
      f w*d5RelativeD t j g w+g w*d5RelativeD t j f w := by
  have hD (v : AbelianCover 3) :
      fderiv ℝ (fun x=>f x*g x) w v =
        f w*fderiv ℝ g w v+g w*fderiv ℝ f w v := by
    rw [fderiv_fun_mul hf hg]
    rfl
  have hsum :
      (∑ i:Fin 3,ppavOmega 3 t i j*fderiv ℝ (fun x=>f x*g x) w (Pi.single i 1)) =
        f w*(∑ i:Fin 3,ppavOmega 3 t i j*fderiv ℝ g w (Pi.single i 1)) +
        g w*(∑ i:Fin 3,ppavOmega 3 t i j*fderiv ℝ f w (Pi.single i 1)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hD]
    ring
  unfold d5RelativeD
  rw [hD,hsum]
  ring

/-- Twisting by the actual holomorphic Poincaré parameter introduces the
constant linear term in the true relative Dolbeault operator. -/
private theorem d5RelativeD_Poincare (t : ℂ) (p : AbelianCover 3) (j : Fin 3)
    (f : AbelianCover 3→ℂ) (w : AbelianCover 3) (hf : DifferentiableAt ℝ f w) :
    d5RelativeD t j (fun x=>d5PoincareGauge p x*f x) w =
      d5PoincareGauge p w*(d5RelativeD t j f w+(-2*(Real.pi:ℂ)*Complex.I*p j)*f w) := by
  have hg : DifferentiableAt ℝ (d5PoincareGauge p) w := (d5PoincarePhase p).differentiableAt.cexp
  rw [d5RelativeD_leibniz t j _ _ w hg hf,d5PoincareGauge_D]
  ring

/-- The Gauss--Manin map is jointly real-smooth on the actual parameter
disk and the entire central covering vector space. -/
private theorem d5GMTransport_smooth :
    ContDiffOn ℝ ∞ (fun p : ℂ×AbelianCover 3=>ppavGMTransport 3 p.1 p.2)
      ((ppavPeriodData 3).base×ˢ(Set.univ : Set (AbelianCover 3))) := by
  let S := (ppavPeriodData 3).base×ˢ(Set.univ : Set (AbelianCover 3))
  rw [contDiffOn_pi]
  intro i
  have hre : ContDiffOn ℝ ∞ (fun p : ℂ×AbelianCover 3=>((p.2 i).re:ℂ)) S :=
    (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp
      (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 3=>ℂ) i).restrictScalars ℝ).contDiff.comp contDiff_snd))).contDiffOn
  have hq (j : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℂ×AbelianCover 3=>(d5QCoord j p.2:ℂ)) S :=
    (Complex.ofRealCLM.contDiff.comp ((d5QCoord j).contDiff.comp contDiff_snd)).contDiffOn
  have hΩ (j : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℂ×AbelianCover 3=>ppavOmega 3 p.1 i j) S :=
    ((ppavOmega_holomorphic 3 i j).restrict_scalars ℝ).comp contDiffOn_fst (fun p hp=>hp.1)
  have hs : ContDiffOn ℝ ∞ (fun p : ℂ×AbelianCover 3=>
      ∑ j:Fin 3,(d5QCoord j p.2:ℂ)*ppavOmega 3 p.1 i j) S :=
    ContDiffOn.sum (fun j _=>(hq j).mul (hΩ j))
  refine (hre.add hs).congr ?_
  intro p hp
  simp only [d5QCoord_apply,ppavGMTransport_apply]
  rfl

end RelativeDifferentialConnection



section OscillatorPrimitive

open MeasureTheory
open scoped Interval SchwartzMap

/-- The positive-degree theta Dolbeault equation, after its Fourier terms
are unwrapped along the real imaginary-axis coordinate. -/
private def d5OscillatorPrimitive (a : ℝ) (f : ℝ→ℂ) (x : ℝ) : ℂ :=
  Real.exp (-a*x^2) • ∫ y in (0:ℝ)..x, Real.exp (a*y^2) • f y

private theorem d5Oscillator_derivative (a : ℝ) (f : ℝ→ℂ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (d5OscillatorPrimitive a f)
      (f x-(2*a*x) • d5OscillatorPrimitive a f x) x := by
  let h (y:ℝ) := Real.exp (a*y^2) • f y
  have hc : Continuous h := by unfold h; fun_prop
  have hI : HasDerivAt (fun u=>∫ y in (0:ℝ)..u,h y) (h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hq : HasDerivAt (fun y:ℝ=>-a*y^2) (-2*a*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (-a) using 1 <;> simp [id,Pi.pow_apply,mul_comm,mul_left_comm]
  have he := hq.exp
  have hh := he.smul hI
  have hh' : HasDerivAt (d5OscillatorPrimitive a f)
      (Real.exp (-a*x^2) • h x + (Real.exp (-a*x^2)*(-2*a*x)) • ∫ y in (0:ℝ)..x,h y) x := hh
  convert hh' using 1
  change f x-(2*a*x) • (Real.exp (-a*x^2) • ∫ y in (0:ℝ)..x,h y) =
    Real.exp (-a*x^2) • h x + (Real.exp (-a*x^2)*(-2*a*x)) • ∫ y in (0:ℝ)..x,h y
  unfold h
  simp only [smul_smul]
  rw [← Real.exp_add,show -a*x^2+a*x^2=0 by ring,Real.exp_zero,one_smul]
  rw [sub_eq_add_neg,← neg_smul]
  congr 1
  congr 1
  ring

private theorem d5Oscillator_smooth (a : ℝ) (f : ℝ→ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (d5OscillatorPrimitive a f) := by
  let h (y:ℝ) := Real.exp (a*y^2) • f y
  let H (x:ℝ) := ∫ y in (0:ℝ)..x,h y
  have hh : ContDiff ℝ ∞ h := by unfold h; fun_prop
  have hD (x:ℝ) : HasDerivAt H (h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      hh.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuous.continuousAt
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x=>(hD x).differentiableAt,?_⟩
    rw [show deriv H=h from funext fun x=>(hD x).deriv]
    exact hh
  unfold d5OscillatorPrimitive
  change ContDiff ℝ ∞ (fun x=>Real.exp (-a*x^2) • H x)
  fun_prop

private theorem d5Oscillator_kernelFormula (a : ℝ) (f : ℝ→ℂ) (x : ℝ) :
    d5OscillatorPrimitive a f x =
      ∫ y in (0:ℝ)..x, Real.exp (-a*(x^2-y^2)) • f y := by
  unfold d5OscillatorPrimitive
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro y hy
  change Real.exp (-a*x^2) • (Real.exp (a*y^2) • f y)=Real.exp (-a*(x^2-y^2)) • f y
  rw [smul_smul,← Real.exp_add]
  congr 1
  ring

/-- Polynomially weighted pointwise bounds in a form convenient for
convolution with a Gaussian. -/
private def d5WeightedDecay (f : ℝ→ℂ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ,(1+|x|)^n*‖f x‖≤C

private theorem d5Schwartz_weighted (f : SchwartzMap ℝ ℂ) :
    d5WeightedDecay f := by
  intro n
  obtain ⟨C0,hC0,h0⟩ := f.decay 0 0
  obtain ⟨Cn,hCn,hn⟩ := f.decay n 0
  have h0' (x:ℝ) : ‖f x‖≤C0 := by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h0 x
  have hn' (x:ℝ) : |x|^n*‖f x‖≤Cn := by simpa [Real.norm_eq_abs,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hn x
  refine ⟨2^n*(C0+Cn),by positivity,fun x=>?_⟩
  by_cases hx:|x|≤1
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|)
        (show 1+|x|≤2 by linarith) n
    calc
      _ ≤ 2^n*‖f x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ ≤ 2^n*C0 := mul_le_mul_of_nonneg_left (h0' x) (by positivity)
      _ ≤ _ := by gcongr; linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|)
        (show 1+|x|≤2*|x| by linarith) n
    calc
      _ ≤ (2*|x|)^n*‖f x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = 2^n*(|x|^n*‖f x‖) := by rw [mul_pow,mul_assoc]
      _ ≤ 2^n*Cn := mul_le_mul_of_nonneg_left (hn' x) (by positivity)
      _ ≤ _ := by gcongr; linarith

private def d5OscillatorMajorant (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1+|x|)^n*Real.exp (-a*x^2)

private theorem d5OscillatorMajorant_nonneg (a : ℝ) (n : ℕ) (x : ℝ) :
    0≤d5OscillatorMajorant a n x := by unfold d5OscillatorMajorant; positivity

private theorem d5OscillatorMajorant_integrable {a : ℝ} (ha : 0<a) (n : ℕ) :
    Integrable (d5OscillatorMajorant a n) := by
  have h0 := integrable_exp_neg_mul_sq ha
  have hn : Integrable (fun x:ℝ=>|x|^n*Real.exp (-a*x^2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq ha (s:=(n:ℝ))
      (show -1<(n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])).norm
    simpa [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)] using h
  have hB : Integrable (fun x:ℝ=>(2^n:ℝ)*(Real.exp (-a*x^2)+|x|^n*Real.exp (-a*x^2))) :=
    (h0.add hn).const_mul _
  apply hB.mono'
  · exact (by unfold d5OscillatorMajorant; fun_prop : Continuous (d5OscillatorMajorant a n)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (d5OscillatorMajorant_nonneg a n x)]
    unfold d5OscillatorMajorant
    by_cases hx : |x|≤1
    · have h := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|)
          (show 1+|x|≤2 by linarith) n
      calc
        _ ≤ 2^n*Real.exp (-a*x^2) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have h := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|)
          (show 1+|x|≤2*|x| by linarith) n
      calc
        _ ≤ (2*|x|)^n*Real.exp (-a*x^2) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
        _ = 2^n*(|x|^n*Real.exp (-a*x^2)) := by rw [mul_pow,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- The Gaussian kernel is dominated by the Gaussian in the difference
variable whenever the integration point is between zero and the endpoint. -/
private theorem d5Oscillator_kernel_bound {a : ℝ} (ha : 0<a) (f : ℝ→ℂ)
    (n : ℕ) {C : ℝ} (hC : 0≤C)
    (hf : ∀ y:ℝ,(1+|y|)^n*‖f y‖≤C) (x y : ℝ) (hy : y∈uIcc 0 x) :
    (1+|x|)^n*‖Real.exp (-a*(x^2-y^2)) • f y‖≤C*d5OscillatorMajorant a n (x-y) := by
  have hr : (x-y)^2≤x^2-y^2 := by
    rw [uIcc] at hy
    have hmul : 0≤y*(x-y) := by
      by_cases hx:0≤x
      · rw [min_eq_left hx,max_eq_right hx] at hy
        exact mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
      · have hx' : x≤0:=le_of_not_ge hx
        rw [min_eq_right hx',max_eq_left hx'] at hy
        exact mul_nonneg_of_nonpos_of_nonpos hy.2 (sub_nonpos.mpr hy.1)
    nlinarith
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (show -a≤0 by linarith))
  have hw : 1+|x|≤(1+|y|)*(1+|x-y|) := by
    have h := abs_add_le y (x-y)
    rw [show y+(x-y)=x by ring] at h
    nlinarith [mul_nonneg (abs_nonneg y) (abs_nonneg (x-y))]
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|) hw n
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ((1+|y|)*(1+|x-y|))^n*(Real.exp (-a*(x^2-y^2))*‖f y‖) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = ((1+|y|)^n*‖f y‖)*((1+|x-y|)^n*Real.exp (-a*(x^2-y^2))) := by rw [mul_pow]; ring
    _ ≤ C*((1+|x-y|)^n*Real.exp (-a*(x^2-y^2))) :=
      mul_le_mul_of_nonneg_right (hf y) (by positivity)
    _ ≤ _ := by unfold d5OscillatorMajorant; gcongr

end OscillatorPrimitive


section OscillatorSchwartzResolution

open MeasureTheory
open scoped Interval SchwartzMap

private theorem d5Oscillator_weighted {a : ℝ} (ha : 0<a) (f : ℝ→ℂ)
    (hf : Continuous f) (hd : d5WeightedDecay f) :
    d5WeightedDecay (d5OscillatorPrimitive a f) := by
  intro n
  obtain ⟨C,hC,hfC⟩:=hd n
  let G := d5OscillatorMajorant a n
  have hG : Integrable G := d5OscillatorMajorant_integrable ha n
  have hG0 : ∀ x,0≤G x := d5OscillatorMajorant_nonneg a n
  refine ⟨C*(∫ x:ℝ,G x),mul_nonneg hC (integral_nonneg hG0),fun x=>?_⟩
  let W : ℝ := (1+|x|)^n
  have hW : 0≤W := by positivity
  let K (y:ℝ) := Real.exp (-a*(x^2-y^2)) • f y
  have hK : Continuous K := by unfold K; fun_prop
  let J := Set.uIoc (0:ℝ) x
  have hJ : MeasurableSet J := measurableSet_uIoc
  have hN : ‖d5OscillatorPrimitive a f x‖≤∫ y in J,‖K y‖ := by
    rw [d5Oscillator_kernelFormula]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have h1 : IntegrableOn (fun y=>W*‖K y‖) J :=
    intervalIntegrable_iff.mp ((continuous_const.mul hK.norm).intervalIntegrable 0 x)
  have hGc : Continuous G := by unfold G d5OscillatorMajorant; fun_prop
  have h2 : IntegrableOn (fun y=>C*G (x-y)) J :=
    intervalIntegrable_iff.mp ((continuous_const.mul (hGc.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 x)
  have hM : (∫ y in J,W*‖K y‖)≤∫ y in J,C*G (x-y) :=
    setIntegral_mono_on h1 h2 hJ (fun y hy=>d5Oscillator_kernel_bound ha f n hC hfC x y
      (uIoc_subset_uIcc hy))
  have hTrans : (∫ y in J,G (x-y))≤∫ y:ℝ,G y := by
    change (∫ y in Ioc (min 0 x) (max 0 x),G (x-y))≤_
    rw [← intervalIntegral.integral_of_le (min_le_max : min 0 x≤max 0 x),
      intervalIntegral.integral_comp_sub_left G x,
      intervalIntegral.integral_of_le (sub_le_sub_left (min_le_max : min 0 x≤max 0 x) x)]
    exact setIntegral_le_integral hG (Filter.Eventually.of_forall hG0)
  calc
    W*‖d5OscillatorPrimitive a f x‖ ≤ W*(∫ y in J,‖K y‖) := mul_le_mul_of_nonneg_left hN hW
    _ = ∫ y in J,W*‖K y‖ := (integral_const_mul W _).symm
    _ ≤ _ := hM
    _ = C*(∫ y in J,G (x-y)) := integral_const_mul C _
    _ ≤ _ := mul_le_mul_of_nonneg_left hTrans hC

private theorem d5WeightedDecay_add {f g : ℝ→ℂ}
    (hf : d5WeightedDecay f) (hg : d5WeightedDecay g) : d5WeightedDecay (fun x=>f x+g x) := by
  intro n
  obtain ⟨C,hC,hf⟩ := hf n
  obtain ⟨D,hD,hg⟩ := hg n
  refine ⟨C+D,add_nonneg hC hD,fun x=>?_⟩
  calc
    _ ≤ (1+|x|)^n*(‖f x‖+‖g x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1+|x|)^n*‖f x‖+(1+|x|)^n*‖g x‖ := by ring
    _ ≤ _ := add_le_add (hf x) (hg x)

private theorem d5WeightedDecay_const_mul (c : ℂ) {f : ℝ→ℂ}
    (hf : d5WeightedDecay f) : d5WeightedDecay (fun x=>c*f x) := by
  intro n
  obtain ⟨C,hC,hf⟩:=hf n
  refine ⟨‖c‖*C,by positivity,fun x=>?_⟩
  rw [norm_mul]
  calc
    _ = ‖c‖*((1+|x|)^n*‖f x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)

private theorem d5WeightedDecay_sub {f g : ℝ→ℂ}
    (hf : d5WeightedDecay f) (hg : d5WeightedDecay g) : d5WeightedDecay (fun x=>f x-g x) := by
  simpa [sub_eq_add_neg] using d5WeightedDecay_add hf (d5WeightedDecay_const_mul (-1) hg)

private theorem d5WeightedDecay_sum {I : Type*} (s : Finset I) (f : I→ℝ→ℂ)
    (hf : ∀ i∈s,d5WeightedDecay (f i)) : d5WeightedDecay (fun x=>∑ i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; refine ⟨0,le_rfl,fun x=>?_⟩; simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact d5WeightedDecay_add (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

private theorem d5WeightedDecay_linearGrowth {f g : ℝ→ℂ} {C : ℝ}
    (hC : 0≤C) (hf : ∀ x,‖f x‖≤C*(1+|x|)) (hg : d5WeightedDecay g) :
    d5WeightedDecay (fun x=>f x*g x) := by
  intro n
  obtain ⟨D,hD,hg⟩:=hg (n+1)
  refine ⟨C*D,by positivity,fun x=>?_⟩
  rw [norm_mul]
  calc
    _ ≤ (1+|x|)^n*(C*(1+|x|)*‖g x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)) (by positivity)
    _ = C*((1+|x|)^(n+1)*‖g x‖) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg x) hC

private theorem d5Schwartz_derivative_weighted (f : SchwartzMap ℝ ℂ) (m : ℕ) :
    d5WeightedDecay (iteratedDeriv m f) := by
  intro n
  obtain ⟨C0,hC0,h0⟩ := f.decay 0 m
  obtain ⟨Cn,hCn,hn⟩ := f.decay n m
  have h0' (x:ℝ) : ‖iteratedDeriv m f x‖≤C0 := by
    simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h0 x
  have hn' (x:ℝ) : |x|^n*‖iteratedDeriv m f x‖≤Cn := by
    simpa [Real.norm_eq_abs,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hn x
  refine ⟨2^n*(C0+Cn),by positivity,fun x=>?_⟩
  by_cases hx:|x|≤1
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|) (show 1+|x|≤2 by linarith) n
    calc
      _ ≤ 2^n*‖iteratedDeriv m f x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ ≤ 2^n*C0 := mul_le_mul_of_nonneg_left (h0' x) (by positivity)
      _ ≤ _ := by gcongr; linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|)
        (show 1+|x|≤2*|x| by linarith) n
    calc
      _ ≤ (2*|x|)^n*‖iteratedDeriv m f x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = 2^n*(|x|^n*‖iteratedDeriv m f x‖) := by rw [mul_pow,mul_assoc]
      _ ≤ 2^n*Cn := mul_le_mul_of_nonneg_left (hn' x) (by positivity)
      _ ≤ _ := by gcongr; linarith

private theorem d5LinearFactor_deriv_bound (a : ℝ) (m : ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ x,‖iteratedDeriv m (fun y:ℝ=>((2*a*y:ℝ):ℂ)) x‖≤C*(1+|x|) := by
  let L : ℝ→L[ℝ]ℂ := (2*a) • Complex.ofRealCLM
  have hL : (fun y:ℝ=>((2*a*y:ℝ):ℂ))=L := by funext y; simp [L,Complex.real_smul]
  have hDeriv : deriv (fun y:ℝ=>((2*a*y:ℝ):ℂ))=fun _=>L 1 := by
    rw [hL]
    funext y
    exact L.hasFDerivAt.hasDerivAt.deriv
  refine ⟨|2*a|,abs_nonneg _,fun x=>?_⟩
  cases m with
  | zero =>
    simp only [iteratedDeriv_zero,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (abs_nonneg (2:ℝ)) (abs_nonneg a))
  | succ m =>
    rw [iteratedDeriv_succ',hDeriv]
    cases m with
    | zero =>
      simp only [iteratedDeriv_zero,L,_root_.smul_apply,Complex.ofRealCLM_apply,Complex.ofReal_one,
        norm_smul,Real.norm_eq_abs,norm_one,mul_one]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg x])
    | succ n => simp [iteratedDeriv_const]; positivity

/-- The oscillator primitive has rapidly decaying derivatives of every
order, by the exact differentiated first-order equation. -/
private theorem d5Oscillator_solution_derivative_weighted (a : ℝ) (f : SchwartzMap ℝ ℂ)
    (g : ℝ→ℂ) (hg : ContDiff ℝ ∞ g) (h0 : d5WeightedDecay g)
    (hd0 : deriv g=fun x=>f x-(2*a*x) • g x) (m : ℕ) :
    d5WeightedDecay (iteratedDeriv m g) := by
  let L (x:ℝ) := ((2*a*x:ℝ):ℂ)
  have hL : ContDiff ℝ ∞ L := by
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  have hf : ContDiff ℝ ∞ (f:ℝ→ℂ) := f.smooth ⊤
  have hd : deriv g=fun x=>f x-L x*g x := by simpa [L,Complex.real_smul] using hd0
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using h0
    | succ m =>
      change d5WeightedDecay (iteratedDeriv (m+1) g)
      rw [iteratedDeriv_succ',hd]
      have hsub : iteratedDeriv m (fun x=>f x-L x*g x) =
          fun x=>iteratedDeriv m f x-iteratedDeriv m (fun x=>L x*g x) x := by
        funext x
        exact iteratedDeriv_sub (hf.contDiffAt.of_le (by simp)) ((hL.mul hg).contDiffAt.of_le (by simp))
      rw [hsub]
      apply d5WeightedDecay_sub (d5Schwartz_derivative_weighted f m)
      have hprod : iteratedDeriv m (fun x=>L x*g x) =
          fun x=>∑ i∈Finset.range (m+1),(m.choose i:ℂ)*iteratedDeriv i L x*iteratedDeriv (m-i) g x := by
        funext x
        change iteratedDeriv m (L*g) x=_
        simpa only [mul_assoc] using iteratedDeriv_mul (hL.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
      rw [hprod]
      apply d5WeightedDecay_sum
      intro i hi
      obtain ⟨C,hC,hb⟩:=d5LinearFactor_deriv_bound a i
      have hgi : d5WeightedDecay (iteratedDeriv (m-i) g) := ih (m-i) (by omega)
      have he : (fun x=>(m.choose i:ℂ)*iteratedDeriv i L x*iteratedDeriv (m-i) g x)=
          fun x=>(m.choose i:ℂ)*(iteratedDeriv i L x*iteratedDeriv (m-i) g x) := by funext x; ring
      rw [he]
      exact d5WeightedDecay_const_mul _ (d5WeightedDecay_linearGrowth hC hb hgi)

private theorem d5Oscillator_derivative_weighted {a : ℝ} (ha : 0<a) (f : SchwartzMap ℝ ℂ)
    (m : ℕ) : d5WeightedDecay (iteratedDeriv m (d5OscillatorPrimitive a f)) := by
  let g := d5OscillatorPrimitive a f
  have hf : ContDiff ℝ ∞ (f:ℝ→ℂ) := f.smooth ⊤
  have hg : ContDiff ℝ ∞ g := d5Oscillator_smooth a f hf
  have hd0 : deriv g=fun x=>f x-(2*a*x) • g x := funext fun x=>(d5Oscillator_derivative a f hf.continuous x).deriv
  exact d5Oscillator_solution_derivative_weighted a f g hg
    (d5Oscillator_weighted ha f hf.continuous (d5Schwartz_weighted f)) hd0 m

/-- Surjectivity of the positive scalar oscillator on genuine Schwartz
functions. No finite Fourier cutoff or pointwise approximation is used. -/
private theorem d5Oscillator_schwartz_surjective {a : ℝ} (ha : 0<a) (f : SchwartzMap ℝ ℂ) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x, deriv g x+(2*a*x) • g x=f x := by
  let g0 := d5OscillatorPrimitive a f
  have hg : ContDiff ℝ ∞ g0 := d5Oscillator_smooth a f (f.smooth ⊤)
  let g : SchwartzMap ℝ ℂ :=
    ⟨g0,hg,fun k n=>by
      obtain ⟨C,hC,h⟩:=d5Oscillator_derivative_weighted ha f n k
      refine ⟨C,fun x=>?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |x|≤1+|x|) k) (norm_nonneg _)).trans (h x)⟩
  refine ⟨g,fun x=>?_⟩
  change deriv g0 x+(2*a*x) • g0 x=f x
  rw [(d5Oscillator_derivative a f (f.smooth ⊤).continuous x).deriv,sub_add_cancel]

end OscillatorSchwartzResolution


section OscillatorKernel

open scoped SchwartzMap

private def d5Gaussian (a : ℝ) (x : ℝ) : ℂ := (Real.exp (-a*x^2):ℂ)

private theorem d5Gaussian_deriv (a x : ℝ) :
    HasDerivAt (d5Gaussian a) (-(2*a*x) • d5Gaussian a x) x := by
  have hq : HasDerivAt (fun y:ℝ=>-a*y^2) (-2*a*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (-a) using 1 <;> simp [id,Pi.pow_apply,mul_comm,mul_left_comm]
  have h := hq.exp.ofReal_comp
  have h' : HasDerivAt (d5Gaussian a) ((Real.exp (-a*x^2)*(-2*a*x):ℝ):ℂ) x := h
  convert h' using 1
  simp [d5Gaussian,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,mul_comm]

/-- The kernel of the positive oscillator consists exactly of a single
Gaussian line, for all differentiable scalar functions. -/
private theorem d5Oscillator_kernel (a : ℝ) (f : ℝ→ℂ) (hf : Differentiable ℝ f)
    (he : ∀ x,deriv f x+(2*a*x) • f x=0) :
    ∀ x,f x= d5Gaussian a x*f 0 := by
  let F (x : ℝ) := Real.exp (a*x^2) • f x
  have hd (x:ℝ) : HasDerivAt F 0 x := by
    have hq : HasDerivAt (fun y:ℝ=>a*y^2) (2*a*x) x := by
      convert ((hasDerivAt_id x).pow 2).const_mul a using 1 <;> simp [id,Pi.pow_apply,mul_comm,mul_left_comm]
    have h := hq.exp.smul (hf x).hasDerivAt
    convert h using 1
    change 0=Real.exp (a*x^2) • deriv f x+(Real.exp (a*x^2)*(2*a*x)) • f x
    rw [← smul_smul,← smul_add,he,smul_zero]
  have hF (x:ℝ) : F x=F 0 :=
    is_const_of_deriv_eq_zero (fun y=>(hd y).differentiableAt) (fun y=>(hd y).deriv) x 0
  intro x
  have h := congrArg (fun z:ℂ=>Real.exp (-a*x^2) • z) (hF x)
  change Real.exp (-a*x^2) • (Real.exp (a*x^2) • f x)=
    Real.exp (-a*x^2) • (Real.exp (a*0^2) • f 0) at h
  rw [smul_smul,←Real.exp_add,show -a*x^2+a*x^2=0 by ring] at h
  simpa [d5Gaussian,Complex.real_smul] using h

private theorem d5Gaussian_weighted {a : ℝ} (ha : 0<a) : d5WeightedDecay (d5Gaussian a) := by
  intro n
  let B : ℝ := (n.factorial:ℝ)/a^n
  have hB : 0≤B := by positivity
  have hfac : 0<(n.factorial:ℝ) := by positivity
  refine ⟨2^n*(1+B),by positivity,fun x=>?_⟩
  have hnorm : ‖d5Gaussian a x‖=Real.exp (-a*x^2) := by
    change ‖((Real.exp (-a*x^2)):ℂ)‖=_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [hnorm]
  by_cases hx:|x|≤1
  · have hw := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|) (show 1+|x|≤2 by linarith) n
    have he : Real.exp (-a*x^2)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    calc
      _ ≤ 2^n*Real.exp (-a*x^2) := mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
      _ ≤ 2^n*1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ _ := by gcongr; linarith
  · have hxa : |x| > 1 := lt_of_not_ge hx
    have hx2 : |x|≤x^2 := by nlinarith [sq_abs x]
    have hw : 1+|x|≤2*x^2 := by linarith
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|x|) hw n
    have he := Real.pow_div_factorial_le_exp (a*x^2) (show 0≤a*x^2 by positivity) n
    have he1 := (div_le_iff₀ hfac).mp he
    have he2 := mul_le_mul_of_nonneg_right he1 (Real.exp_pos (-a*x^2)).le
    have he3 : (a*x^2)^n*Real.exp (-a*x^2)≤(n.factorial:ℝ) := by
      calc
        _ ≤ (Real.exp (a*x^2)*(n.factorial:ℝ))*Real.exp (-a*x^2) := he2
        _ = (n.factorial:ℝ)*(Real.exp (a*x^2)*Real.exp (-a*x^2)) := by ring
        _ = _ := by rw [←Real.exp_add,show a*x^2+(-a)*x^2=0 by ring,Real.exp_zero,mul_one]
    have he4 : (x^2)^n*Real.exp (-a*x^2)≤B := by
      apply (le_div_iff₀ (pow_pos ha n)).mpr
      rw [mul_pow] at he3
      calc
        _ = a^n*(x^2)^n*Real.exp (-a*x^2) := by ring
        _ ≤ _ := he3
    calc
      _ ≤ (2*x^2)^n*Real.exp (-a*x^2) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = 2^n*((x^2)^n*Real.exp (-a*x^2)) := by rw [mul_pow,mul_assoc]
      _ ≤ 2^n*B := mul_le_mul_of_nonneg_left he4 (by positivity)
      _ ≤ _ := by gcongr; linarith

/-- The line generator in the genuine smooth rapidly-decaying space. -/
private def d5GaussianSchwartz {a : ℝ} (ha : 0<a) : SchwartzMap ℝ ℂ where
  toFun := d5Gaussian a
  smooth' := Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x:ℝ=>Real.exp (-a*x^2)))
  decay' k n := by
    have hg : ContDiff ℝ ∞ (d5Gaussian a) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x:ℝ=>Real.exp (-a*x^2)))
    have hd : deriv (d5Gaussian a)=fun x=>(0:SchwartzMap ℝ ℂ) x-(2*a*x) • d5Gaussian a x := by
      funext x
      simpa using (d5Gaussian_deriv a x).deriv
    obtain ⟨C,hC,h⟩:=d5Oscillator_solution_derivative_weighted a 0 (d5Gaussian a) hg
      (d5Gaussian_weighted ha) hd n k
    refine ⟨C,fun x=>?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (norm_nonneg _)).trans (h x)

end OscillatorKernel


section ThetaFourierAxis

open MeasureTheory intervalIntegral

/-- The actual degree-d unitary automorphy on a square elliptic curve,
obtained from the holomorphic theta factor by the Gaussian gauge. -/
private def d5AxisAutomorphy (d : ℤ) (f : ℝ×ℝ→ℂ) : Prop :=
  (∀ x y,f (x+1,y)=f (x,y)) ∧
  (∀ x y,f (x,y+1)=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(d:ℂ)*(x:ℂ))*f (x,y))

private def d5AxisPhase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ))

private theorem d5AxisPhase_add (n m : ℤ) (x : ℝ) :
    d5AxisPhase n x*d5AxisPhase m x=d5AxisPhase (n+m) x := by
  rw [d5AxisPhase,d5AxisPhase,d5AxisPhase,←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem d5AxisPhase_zero (n : ℤ) : d5AxisPhase n 0=1 := by
  simp [d5AxisPhase]

private theorem d5AxisPhase_one (n : ℤ) : d5AxisPhase n 1=1 := by
  rw [d5AxisPhase,Complex.ofReal_one,mul_one,
    show -2*(Real.pi:ℂ)*Complex.I*(n:ℂ)=((-n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem d5AxisPhase_norm (n : ℤ) (x : ℝ) : ‖d5AxisPhase n x‖=1 := by
  rw [d5AxisPhase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]

private theorem d5AxisPhase_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (d5AxisPhase n)
      ((-2*(Real.pi:ℂ)*Complex.I*(n:ℂ))*d5AxisPhase n x) x := by
  let c : ℂ := -2*(Real.pi:ℂ)*Complex.I*(n:ℂ)
  have h : HasDerivAt (fun u:ℝ=>c*(u:ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul c
  have hh := h.cexp
  have heq : (fun u:ℝ=>Complex.exp (c*(u:ℂ)))=d5AxisPhase n := rfl
  rw [heq] at hh
  simpa only [c,d5AxisPhase,mul_comm] using hh

private def d5AxisCoeff (f : ℝ×ℝ→ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1,d5AxisPhase n x*f (x,y)

private def d5AxisDx (f : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℂ :=
  fderiv ℝ f p (1,0)

private def d5AxisDy (f : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℂ :=
  fderiv ℝ f p (0,1)

private theorem d5AxisDx_smooth {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (d5AxisDx f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem d5AxisDy_smooth {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (d5AxisDy f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem d5AxisDx_deriv {f : ℝ×ℝ→ℂ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t=>f (t,y)) (d5AxisDx f (x,y)) x := by
  have hp : HasDerivAt (fun t:ℝ=>(t,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hf (x,y)).hasFDerivAt.comp_hasDerivAt x hp

private theorem d5AxisDy_deriv {f : ℝ×ℝ→ℂ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t=>f (x,t)) (d5AxisDy f (x,y)) y := by
  have hp : HasDerivAt (fun t:ℝ=>(x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hf (x,y)).hasFDerivAt.comp_hasDerivAt y hp

/-- The actual automorphy makes the coefficient sequence on y+1 shift
by the Chern degree. This is the relation used to unfold to the real line. -/
private theorem d5AxisCoeff_shift {d : ℤ} {f : ℝ×ℝ→ℂ}
    (ha : d5AxisAutomorphy d f) (n : ℤ) (y : ℝ) :
    d5AxisCoeff f n (y+1)=d5AxisCoeff f (n+d) y := by
  unfold d5AxisCoeff
  apply intervalIntegral.integral_congr
  intro x hx
  change d5AxisPhase n x*f (x,y+1)=_
  rw [ha.2 x y]
  change d5AxisPhase n x*(d5AxisPhase d x*f (x,y))=_
  rw [←mul_assoc,d5AxisPhase_add]

/-- Exact coefficient of the real x derivative, with periodic boundary
terms cancelling by automorphy. -/
private theorem d5AxisCoeff_dx {f : ℝ×ℝ→ℂ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ x y,f (x+1,y)=f (x,y)) (n : ℤ) (y : ℝ) :
    d5AxisCoeff (d5AxisDx f) n y=
      (2*(Real.pi:ℂ)*Complex.I*(n:ℂ))*d5AxisCoeff f n y := by
  have hdiff := hf.differentiable (by simp : (∞:WithTop ℕ∞)≠0)
  let c : ℂ := -2*(Real.pi:ℂ)*Complex.I*(n:ℂ)
  have hPhase : Continuous (d5AxisPhase n) := continuous_iff_continuousAt.mpr
    (fun x=>(d5AxisPhase_deriv n x).continuousAt)
  have hF : Continuous (fun x:ℝ=>f (x,y)) := hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hF' : Continuous (fun x:ℝ=>d5AxisDx f (x,y)) :=
    (d5AxisDx_smooth hf).continuous.comp (continuous_id.prodMk continuous_const)
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=1) hPhase.continuousOn hF.continuousOn
    (fun x _=>d5AxisPhase_deriv n x)
    (fun x _=>d5AxisDx_deriv hdiff x y)
    ((continuous_const.mul hPhase).continuousOn.intervalIntegrable)
    (hF'.continuousOn.intervalIntegrable)
  have hperiod : f (1,y)=f (0,y) := by simpa using ha 0 y
  rw [d5AxisPhase_one,d5AxisPhase_zero,one_mul,one_mul,hperiod,sub_self,zero_sub] at hIBP
  have hInt : (∫ x in (0:ℝ)..1,(c*d5AxisPhase n x)*f (x,y))=
      c*d5AxisCoeff f n y := by
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul,d5AxisCoeff]
  change d5AxisCoeff (d5AxisDx f) n y= -(∫ x in (0:ℝ)..1,(c*d5AxisPhase n x)*f (x,y)) at hIBP
  rw [hIBP,hInt]
  simp [c,neg_mul]

/-- The real y derivative differentiates the actual Fourier coefficient.
Dominating on the compact cylinder gives the differentiation theorem,
not a formal interchange of divergent series. -/
private theorem d5AxisCoeff_dy {f : ℝ×ℝ→ℂ}
    (hf : ContDiff ℝ ∞ f) (n : ℤ) (y : ℝ) :
    HasDerivAt (d5AxisCoeff f n) (d5AxisCoeff (d5AxisDy f) n y) y := by
  let S (v x : ℝ) := d5AxisPhase n x*f (x,v)
  let D (v x : ℝ) := d5AxisPhase n x*d5AxisDy f (x,v)
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have hdiff := hf.differentiable (by simp : (∞:WithTop ℕ∞)≠0)
  have hPhase : Continuous (d5AxisPhase n) := continuous_iff_continuousAt.mpr
    (fun x=>(d5AxisPhase_deriv n x).continuousAt)
  have hS (v : ℝ) : Continuous (S v) := hPhase.mul
    (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hD (v : ℝ) : Continuous (D v) := hPhase.mul
    ((d5AxisDy_smooth hf).continuous.comp (continuous_id.prodMk continuous_const))
  have hb : Bornology.IsBounded (d5AxisDy f '' (Set.Icc 0 1×ˢSet.Icc (y-1) (y+1))) :=
    ((isCompact_Icc.prod isCompact_Icc).image (d5AxisDy_smooth hf).continuous).isBounded
  obtain ⟨R,hR⟩:=hb.exists_norm_le
  have hLoc : Set.Icc (y-1) (y+1)∈𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have hSInt : Integrable (S y) μ := by
    change IntegrableOn (S y) (Set.Ioc 0 1)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      ((hS y).continuousOn.intervalIntegrable)
  have hbound : ∀ᵐ x ∂μ,∀ v∈Set.Icc (y-1) (y+1),‖D v x‖≤R := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    intro v hv
    change ‖d5AxisPhase n x*d5AxisDy f (x,v)‖≤R
    rw [norm_mul,d5AxisPhase_norm,one_mul]
    exact hR _ ⟨(x,v),⟨⟨hx.1.le,hx.2⟩,hv⟩,rfl⟩
  have hSdiff (v x : ℝ) : HasDerivAt (fun t=>S t x) (D v x) v :=
    (d5AxisDy_deriv hdiff x v).const_mul _
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨_,hh⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=S) (F':=D)
    hLoc (Filter.Eventually.of_forall fun v=>(hS v).aestronglyMeasurable) hSInt
    (hD y).aestronglyMeasurable hbound (integrable_const R)
    (Filter.Eventually.of_forall fun x v _=>hSdiff v x)
  have heq : (fun v=>∫ x,S v x ∂μ)=d5AxisCoeff f n := by
    funext v
    simp only [d5AxisCoeff,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),S,μ]
  rw [heq] at hh
  simpa only [d5AxisCoeff,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),D,μ] using hh

/-- Before projection onto transverse harmonic forms, the actual positive
line's relative Dolbeault operator becomes the shifted oscillator in each
Fourier coefficient. -/
private def d5AxisDolbeault (d : ℤ) (f : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℂ :=
  d5AxisDy f p-Complex.I*d5AxisDx f p+
    2*(Real.pi:ℂ)*(d:ℂ)*(p.2:ℂ)*f p

private theorem d5AxisCoeff_Dolbeault {d : ℤ} {f : ℝ×ℝ→ℂ}
    (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f) (n : ℤ) (y : ℝ) :
    d5AxisCoeff (d5AxisDolbeault d f) n y=
      deriv (d5AxisCoeff f n) y+2*(Real.pi:ℂ)*((n:ℂ)+(d:ℂ)*(y:ℂ))*d5AxisCoeff f n y := by
  let C := d5AxisPhase n
  let a : ℂ := 2*(Real.pi:ℂ)*(d:ℂ)*(y:ℂ)
  have hF : Continuous (fun x:ℝ=>C x*f (x,y)) :=
    (continuous_iff_continuousAt.mpr (fun x=>(d5AxisPhase_deriv n x).continuousAt)).mul
      (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hX : Continuous (fun x:ℝ=>C x*d5AxisDx f (x,y)) :=
    (continuous_iff_continuousAt.mpr (fun x=>(d5AxisPhase_deriv n x).continuousAt)).mul
      ((d5AxisDx_smooth hf).continuous.comp (continuous_id.prodMk continuous_const))
  have hY : Continuous (fun x:ℝ=>C x*d5AxisDy f (x,y)) :=
    (continuous_iff_continuousAt.mpr (fun x=>(d5AxisPhase_deriv n x).continuousAt)).mul
      ((d5AxisDy_smooth hf).continuous.comp (continuous_id.prodMk continuous_const))
  have he : d5AxisCoeff (d5AxisDolbeault d f) n y =
      ∫ x in (0:ℝ)..1,(C x*d5AxisDy f (x,y)-Complex.I*(C x*d5AxisDx f (x,y)))+
        a*(C x*f (x,y)) := by
    unfold d5AxisCoeff
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [d5AxisDolbeault,C,a]
    ring
  rw [he]
  have hA : IntervalIntegrable (fun x=>C x*d5AxisDy f (x,y)-Complex.I*(C x*d5AxisDx f (x,y))) volume 0 1 :=
    (hY.sub (continuous_const.mul hX)).continuousOn.intervalIntegrable
  have hB : IntervalIntegrable (fun x=>a*(C x*f (x,y))) volume 0 1 :=
    (continuous_const.mul hF).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_add hA hB]
  have hX' : IntervalIntegrable (fun x=>Complex.I*(C x*d5AxisDx f (x,y))) volume 0 1 :=
    (continuous_const.mul hX).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_sub hY.continuousOn.intervalIntegrable hX',
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change d5AxisCoeff (d5AxisDy f) n y-Complex.I*d5AxisCoeff (d5AxisDx f) n y+
    a*d5AxisCoeff f n y=_
  rw [(d5AxisCoeff_dy hf n y).deriv,d5AxisCoeff_dx hf ha.1]
  simp only [a]
  ring_nf
  rw [Complex.I_sq]
  ring

end ThetaFourierAxis


section ThirdOrderCohomology

variable {R A B C D P : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup P] [Module R P]

/-- The three actual Taylor coefficients, with multiplication by the
parameter represented by the usual shift. -/
private abbrev d5Triple (B : Type*) := B × B × B

private def d5TripleShift : d5Triple B→ₗ[R] d5Triple B where
  toFun v := (0,v.1,v.2.1)
  map_add' a b := by simp
  map_smul' r a := by simp

private def d5TripleDiff (f0 f1 f2 : A→ₗ[R]B) : d5Triple A→ₗ[R]d5Triple B where
  toFun v := (f0 v.1,f1 v.1+f0 v.2.1,f2 v.1+f1 v.2.1+f0 v.2.2)
  map_add' u v := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp <;> abel
  map_smul' r v := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [smul_add]

private theorem d5TripleShift_comm (f0 f1 f2 : A→ₗ[R]B) (v : d5Triple A) :
    d5TripleDiff f0 f1 f2 (d5TripleShift (R:=R) v)=
      d5TripleShift (R:=R) (d5TripleDiff f0 f1 f2 v) := by
  apply Prod.ext
  · simp [d5TripleDiff,d5TripleShift]
  · apply Prod.ext <;> simp [d5TripleDiff,d5TripleShift]

private theorem d5TripleShift_cube (v : d5Triple B) :
    d5TripleShift (R:=R) (d5TripleShift (R:=R) (d5TripleShift (R:=R) v))=0 := rfl

/-- Exactness in a central degree implies exactness through the entire
cubic-nilpotent thickening, using only the actual square-zero relation. -/
private theorem d5Triple_exact (f0 f1 f2 : A→ₗ[R]B) (g0 g1 g2 : B→ₗ[R]C)
    (hcentral : Function.Exact f0 g0)
    (hsq : ∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0)
    (v : d5Triple B) (hv : d5TripleDiff g0 g1 g2 v=0) :
    ∃ u : d5Triple A,d5TripleDiff f0 f1 f2 u=v := by
  let F := d5TripleDiff f0 f1 f2
  let G := d5TripleDiff g0 g1 g2
  have hv0 : g0 v.1=0 := congrArg Prod.fst hv
  obtain ⟨u0,hu0⟩:=(hcentral v.1).mp hv0
  let v1 := v-F (u0,0,0)
  have hv1 : G v1=0 := by simp [v1,map_sub,hv,hsq,F,G]
  have hv1a : v1.1=0 := by change v.1-f0 u0=0; rw [hu0,sub_self]
  have hv1b : g0 v1.2.1=0 := by
    have h:=congrArg (fun z:d5Triple C=>z.2.1) hv1
    change g1 v1.1+g0 v1.2.1=0 at h
    simpa [hv1a] using h
  obtain ⟨u1,hu1⟩:=(hcentral v1.2.1).mp hv1b
  let v2 := v1-F (0,u1,0)
  have hv2 : G v2=0 := by simp [v2,map_sub,hv1,hsq,F,G]
  have hv2a : v2.1=0 := by change v1.1-f0 0=0; simp [hv1a]
  have hv2b : v2.2.1=0 := by change v1.2.1-(f1 0+f0 u1)=0; simp [hu1]
  have hv2c : g0 v2.2.2=0 := by
    have h:=congrArg (fun z:d5Triple C=>z.2.2) hv2
    change g2 v2.1+g1 v2.2.1+g0 v2.2.2=0 at h
    simpa [hv2a,hv2b] using h
  obtain ⟨u2,hu2⟩:=(hcentral v2.2.2).mp hv2c
  have hv2eq : v2=F (0,0,u2) := by
    apply Prod.ext
    · simp [F,d5TripleDiff,hv2a]
    · apply Prod.ext
      · simp [F,d5TripleDiff,hv2b]
      · simp [F,d5TripleDiff,hu2]
  refine ⟨(u0,0,0)+(0,u1,0)+(0,0,u2),?_⟩
  change F ((u0,0,0)+(0,u1,0)+(0,0,u2))=v
  rw [map_add,map_add,←hv2eq]
  unfold v2 v1
  abel

/-- Any central cycle lifts to an actual closed Taylor triple when the
following central degree is exact. -/
private theorem d5Triple_lift_cycle (g0 g1 g2 : B→ₗ[R]C) (h0 h1 h2 : C→ₗ[R]D)
    (hcentral : Function.Exact g0 h0)
    (hsq : ∀ v,d5TripleDiff h0 h1 h2 (d5TripleDiff g0 g1 g2 v)=0)
    (z0 : B) (hz0 : g0 z0=0) :
    ∃ z1 z2 : B,d5TripleDiff g0 g1 g2 (z0,z1,z2)=0 := by
  have hz1ker : h0 (-g1 z0)=0 := by
    have h:=congrArg (fun v:d5Triple D=>v.2.1) (hsq (z0,0,0))
    change h1 (g0 z0)+h0 (g1 z0+g0 0)=0 at h
    simp only [hz0,map_zero,zero_add,add_zero] at h
    rw [map_neg,h,neg_zero]
  obtain ⟨z1,hz1⟩:=(hcentral _).mp hz1ker
  have hz2ker : h0 (-(g2 z0+g1 z1))=0 := by
    have h:=congrArg (fun v:d5Triple D=>v.2.2) (hsq (z0,z1,0))
    change h2 (g0 z0)+h1 (g1 z0+g0 z1)+h0 (g2 z0+g1 z1+g0 0)=0 at h
    simp only [hz0,hz1,map_zero,add_neg_cancel,zero_add,add_zero] at h
    rw [map_neg,h,neg_zero]
  obtain ⟨z2,hz2⟩:=(hcentral _).mp hz2ker
  refine ⟨z1,z2,?_⟩
  apply Prod.ext
  · exact hz0
  · apply Prod.ext <;> simp [d5TripleDiff,hz1,hz2]

/-- The cohomology in a single central degree has the exact flat
annihilator property through order two. No choice of a formal inverse
or splitting of analytic support modules is required. -/
private theorem d5Triple_cohom_annihilator
    (e0 e1 e2 : P→ₗ[R]A) (f0 f1 f2 : A→ₗ[R]B) (g0 g1 g2 : B→ₗ[R]C) (h0 h1 h2 : C→ₗ[R]D)
    (he : Function.Exact e0 f0) (hg : Function.Exact g0 h0)
    (hEF : ∀ v,d5TripleDiff f0 f1 f2 (d5TripleDiff e0 e1 e2 v)=0)
    (hFG : ∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0)
    (hGH : ∀ v,d5TripleDiff h0 h1 h2 (d5TripleDiff g0 g1 g2 v)=0)
    (c : d5Triple B) (hc : d5TripleDiff g0 g1 g2 c=0)
    (b : d5Triple A) (hb : d5TripleDiff f0 f1 f2 b=d5TripleShift (R:=R) c) :
    ∃ z : d5Triple B,∃ w : d5Triple A,d5TripleDiff g0 g1 g2 z=0 ∧
      c=d5TripleDiff f0 f1 f2 w+d5TripleShift (R:=R) (d5TripleShift (R:=R) z) := by
  let E := d5TripleDiff e0 e1 e2
  let F := d5TripleDiff f0 f1 f2
  let G := d5TripleDiff g0 g1 g2
  have hb0 : f0 b.1=0 := congrArg Prod.fst hb
  obtain ⟨a,ha⟩:=(he _).mp hb0
  let b' := b-E (a,0,0)
  have hb'0 : b'.1=0 := by change b.1-e0 a=0; rw [ha,sub_self]
  have hb' : F b'=d5TripleShift (R:=R) c := by simp [b',map_sub,hEF,E,F,hb]
  have hc0 : f0 b'.2.1=c.1 := by
    have h:=congrArg (fun z:d5Triple B=>z.2.1) hb'
    change f1 b'.1+f0 b'.2.1=c.1 at h
    simpa [hb'0] using h
  have hc1 : f1 b'.2.1+f0 b'.2.2=c.2.1 := by
    have h:=congrArg (fun z:d5Triple B=>z.2.2) hb'
    change f2 b'.1+f1 b'.2.1+f0 b'.2.2=c.2.1 at h
    simpa [hb'0] using h
  let w : d5Triple A := (b'.2.1,b'.2.2,0)
  let c' := c-F w
  have hc'0 : c'.1=0 := by change c.1-f0 b'.2.1=0; rw [hc0,sub_self]
  have hc'1 : c'.2.1=0 := by change c.2.1-(f1 b'.2.1+f0 b'.2.2)=0; rw [hc1,sub_self]
  have hc' : G c'=0 := by simp [c',map_sub,G,F,hc,hFG]
  have hz0 : g0 c'.2.2=0 := by
    have h:=congrArg (fun v:d5Triple C=>v.2.2) hc'
    change g2 c'.1+g1 c'.2.1+g0 c'.2.2=0 at h
    simpa [hc'0,hc'1] using h
  obtain ⟨z1,z2,hz⟩:=d5Triple_lift_cycle g0 g1 g2 h0 h1 h2 hg hGH _ hz0
  let z : d5Triple B := (c'.2.2,z1,z2)
  have hshift : d5TripleShift (R:=R) (d5TripleShift (R:=R) z)=c' := by
    apply Prod.ext
    · exact hc'0.symm
    · apply Prod.ext
      · exact hc'1.symm
      · rfl
  exact ⟨z,w,hz,by rw [hshift]; unfold c'; abel⟩

end ThirdOrderCohomology


section NilpotentPresentation

open scoped TensorProduct Polynomial

private theorem d5JetRing_annihilator (r : d5JetRing) (hr : d5JetT*r=0) :
    ∃ q:d5JetRing,d5JetT^2*q=r := by
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective (I:=d5JetIdeal) r
  have hm : (Polynomial.X : ℂ[X])*p∈d5JetIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_mul]
    exact hr)
  change (Polynomial.X : ℂ[X])*p∈Ideal.span {((Polynomial.X:ℂ[X])^3)} at hm
  rw [Ideal.mem_span_singleton,Polynomial.X_pow_dvd_iff] at hm
  have hdiv : (Polynomial.X:ℂ[X])^2∣p := Polynomial.X_pow_dvd_iff.mpr fun n hn=>by
    have h := hm (n+1) (by omega)
    rwa [Polynomial.coeff_X_mul] at h
  obtain ⟨q,rfl⟩:=hdiv
  refine ⟨Ideal.Quotient.mk d5JetIdeal q,?_⟩
  rw [map_mul,map_pow]
  rfl

/-- Flatness over the genuine second-order parameter ring implies the
annihilator identity used in lifting local module presentations. -/
private theorem d5JetFlat_annihilator (M : Type*) [AddCommGroup M] [Module d5JetRing M]
    [Module.Flat d5JetRing M] (m : M) (hm : d5JetT • m=0) :
    ∃ u : M,d5JetT^2 • u=m := by
  let A : d5JetRing→ₗ[d5JetRing] d5JetRing := d5JetT^2 • LinearMap.id
  let B : d5JetRing→ₗ[d5JetRing] d5JetRing := d5JetT • LinearMap.id
  have hE : Function.Exact A B := by
    intro x
    constructor
    · intro hx
      obtain ⟨q,hq⟩:=d5JetRing_annihilator x hx
      exact ⟨q,hq⟩
    · rintro ⟨q,rfl⟩
      change d5JetT*(d5JetT^2*q)=0
      rw [← mul_assoc,show d5JetT*d5JetT^2=d5JetT^3 by ring,d5JetT_cube,zero_mul]
  have hE' := Module.Flat.rTensor_exact M hE
  have hker : B.rTensor M ((1:d5JetRing) ⊗ₜ[d5JetRing] m)=0 := by
    rw [LinearMap.rTensor_tmul]
    change (d5JetT • (1:d5JetRing)) ⊗ₜ[d5JetRing] m = 0
    calc
      _ = (1:d5JetRing) ⊗ₜ[d5JetRing] (d5JetT • m) := TensorProduct.smul_tmul d5JetT 1 m
      _ = _ := by rw [hm,TensorProduct.tmul_zero]
  obtain ⟨v,hv⟩ := (hE' _).mp hker
  let L := TensorProduct.lid d5JetRing M
  have hL (w:d5JetRing ⊗[d5JetRing] M) : L (A.rTensor M w)=d5JetT^2 • L w := by
    induction w using TensorProduct.inductionOn with
    | tmul r u => simp [L,A,smul_smul]
    | add p q hp hq => simp only [map_add,hp,hq,smul_add]
  refine ⟨L v,?_⟩
  rw [← hL,hv]
  simp [L]

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]

/-- Surjectivity modulo a cubic-nilpotent parameter lifts without a finite
generation hypothesis on the target. -/
private theorem d5Nilpotent_surjective (t : R) (ht : t^3=0) (φ : V→ₗ[R] M)
    (hred : ∀ m : M,∃ a : V,∃ u : M,m=φ a+t • u) : Function.Surjective φ := by
  intro m
  obtain ⟨a,u,ha⟩:=hred m
  obtain ⟨b,v,hb⟩:=hred u
  obtain ⟨c,w,hc⟩:=hred v
  refine ⟨a+t • b+t^2 • c,?_⟩
  rw [ha,hb,hc]
  simp only [map_add,map_smul,smul_add,smul_smul]
  rw [show t*t=t^2 by ring,show t*t^2=t^3 by ring,ht,zero_smul,add_zero]
  abel

/-- Relations of a flat module presentation lift modulo the same
nilpotent parameter. The flat annihilator identity is derived above
from the genuine quotient ring rather than assumed as an obstruction. -/
private theorem d5Nilpotent_relations (t : R) (ht : t^3=0) (φ : V→ₗ[R] M)
    (D : V→ₗ[R] V) (hφ : Function.Surjective φ) (hD : φ.comp D=0)
    (hflat : ∀ m : M,t • m=0→∃ u:M,t^2 • u=m)
    (hred : ∀ v : V,φ v=0→∃ a w : V,v=D a+t • w) :
    Function.Exact D φ := by
  have hstep (v : V) (hv : φ v=0) : ∃ a w : V,φ w=0 ∧ v=D a+t • w := by
    obtain ⟨a,w,hw⟩:=hred v hv
    have hDw : φ (D a)=0 := by
      have h:=congrArg (fun g:V→ₗ[R]M=>g a) hD
      exact h
    have hw0 : t • φ w=0 := by
      rw [hw,map_add,map_smul,hDw,zero_add] at hv
      exact hv
    obtain ⟨m,hm⟩:=hflat (φ w) hw0
    obtain ⟨u,hu⟩:=hφ m
    let w' := w-t^2 • u
    have hw' : φ w'=0 := by
      simp only [w',map_sub,map_smul,hu,hm,sub_self]
    have heq : t • w'=t • w := by
      simp only [w',smul_sub,smul_smul]
      rw [show t*t^2=t^3 by ring,ht,zero_smul,sub_zero]
    exact ⟨a,w',hw',by rw [heq]; exact hw⟩
  intro v
  constructor
  · intro hv
    obtain ⟨a,w,hw,ha⟩:=hstep v hv
    obtain ⟨b,u,hu,hb⟩:=hstep w hw
    obtain ⟨c,z,hz,hc⟩:=hstep u hu
    refine ⟨a+t • b+t^2 • c,?_⟩
    rw [ha,hb,hc]
    simp only [map_add,map_smul,smul_add,smul_smul]
    rw [show t*t=t^2 by ring,show t*t^2=t^3 by ring,ht,zero_smul,add_zero]
    abel
  · rintro ⟨a,rfl⟩
    exact congrArg (fun g:V→ₗ[R]M=>g a) hD

/-- A transverse coordinate acting trivially on the central fibre lifts
to the nilpotent presentation, and induces a commuting-action matrix
on the relation module. This uses projectivity of the actual free
presentation modules and not an assumed deformation model. -/
private theorem d5Presentation_action [Module.Projective R V]
    (t : R) (D : V→ₗ[R] V) (φ : V→ₗ[R] M) (T : M→ₗ[R] M)
    (hφ : Function.Surjective φ) (hE : Function.Exact D φ)
    (hT : ∀ m:M,∃ u:M,T m=t • u) :
    ∃ Z Z' : V→ₗ[R] V,(∃ L:V→ₗ[R]V,Z=t • L) ∧ φ.comp Z=T.comp φ ∧ Z.comp D=D.comp Z' := by
  let I : Submodule R M := LinearMap.range (t • LinearMap.id : M→ₗ[R]M)
  let A : V→ₗ[R] I := (t • φ).codRestrict I fun v=>⟨φ v,rfl⟩
  let B : V→ₗ[R] I := (T.comp φ).codRestrict I fun v=>by
    obtain ⟨u,hu⟩:=hT (φ v)
    exact ⟨u,hu.symm⟩
  have hA : Function.Surjective A := by
    intro m
    obtain ⟨u,hu⟩:=m.property
    obtain ⟨v,hv⟩:=hφ u
    refine ⟨v,Subtype.ext ?_⟩
    change t • φ v=m.val
    rw [hv]
    exact hu
  obtain ⟨L,hL⟩:=Module.projective_lifting_property A B hA
  let Z : V→ₗ[R]V := t • L
  have hZ : φ.comp Z=T.comp φ := by
    ext v
    have h:=congrArg (fun g:V→ₗ[R]I=>(g v).val) hL
    have hh : t • φ (L v)=T (φ v) := h
    change φ (t • L v)=T (φ v)
    rw [map_smul,hh]
  let K := LinearMap.ker φ
  let D' : V→ₗ[R]K := D.codRestrict K fun v=>(hE (D v)).mpr ⟨v,rfl⟩
  let ZD : V→ₗ[R]K := (Z.comp D).codRestrict K fun v=>by
    have he : φ (Z (D v))=T (φ (D v)) := congrArg (fun g:V→ₗ[R]M=>g (D v)) hZ
    change φ (Z (D v))=0
    rw [he,(hE (D v)).mpr ⟨v,rfl⟩,map_zero]
  have hD' : Function.Surjective D' := by
    intro k
    obtain ⟨v,hv⟩:=(hE k.val).mp k.property
    exact ⟨v,Subtype.ext hv⟩
  obtain ⟨Z',hZ'⟩:=Module.projective_lifting_property D' ZD hD'
  refine ⟨Z,Z',⟨L,rfl⟩,hZ,?_⟩
  ext v
  exact (congrArg (fun g:V→ₗ[R]K=>(g v).val) hZ').symm

end NilpotentPresentation


section LiftedPresentationMatrix

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]

/-- Lift the actual central relation map to an exact presentation over
a cubic-nilpotent parameter, using a correction divisible by the parameter.
In particular the off-diagonal entries are first order when the central
map is diagonal. -/
private theorem d5LiftRelationMap [Module.Projective R V]
    (t : R) (ht : t^3=0) (D0 : V→ₗ[R]V) (φ : V→ₗ[R]M)
    (hφ : Function.Surjective φ)
    (hD0 : ∀ v:V,∃ u:M,φ (D0 v)=t • u)
    (hflat : ∀ m:M,t • m=0→∃ u:M,t^2 • u=m)
    (hred : ∀ v:V,φ v=0→∃ a w:V,v=D0 a+t • w) :
    ∃ D L : V→ₗ[R]V,D=D0-t • L ∧ Function.Exact D φ := by
  let I := LinearMap.range (t • LinearMap.id : M→ₗ[R]M)
  let A : V→ₗ[R]I := (t • φ).codRestrict I fun v=>⟨φ v,rfl⟩
  let B : V→ₗ[R]I := (φ.comp D0).codRestrict I fun v=>by
    obtain ⟨u,hu⟩:=hD0 v
    exact ⟨u,hu.symm⟩
  have hA : Function.Surjective A := by
    intro m
    obtain ⟨u,hu⟩:=m.property
    obtain ⟨v,hv⟩:=hφ u
    exact ⟨v,Subtype.ext (by change t • φ v=m.val; rw [hv]; exact hu)⟩
  obtain ⟨L,hL⟩:=Module.projective_lifting_property A B hA
  let D := D0-t • L
  have hD : φ.comp D=0 := by
    ext v
    have h:=congrArg (fun g:V→ₗ[R]I=>(g v).val) hL
    have hv : t • φ (L v)=φ (D0 v) := h
    change φ (D0 v-t • L v)=0
    rw [map_sub,map_smul,hv,sub_self]
  refine ⟨D,L,rfl,d5Nilpotent_relations t ht φ D hφ hD hflat ?_⟩
  intro v hv
  obtain ⟨a,w,hw⟩:=hred v hv
  exact ⟨a,w+L a,by change v=D0 a-t • L a+t • (w+L a); rw [hw,smul_add]; abel⟩

/-- If the central relation map is injective on reduction, the other
action in the commuting diagram can also be chosen divisible by the
parameter. -/
private theorem d5Presentation_action_other_divisible [Module.Projective R V]
    (t : R) (D0 D L Z Z' LZ : V→ₗ[R]V) (hD : D=D0-t • L)
    (hZ : Z=t • LZ) (hcomm : Z.comp D=D.comp Z')
    (hred : ∀ v:V,(∃ u:V,D0 v=t • u)→∃ w:V,v=t • w) :
    ∃ L' : V→ₗ[R]V,Z'=t • L' := by
  have hdiv (v:V) : ∃ w:V,Z' v=t • w := by
    apply hred
    refine ⟨LZ (D v)+L (Z' v),?_⟩
    have h := congrArg (fun f:V→ₗ[R]V=>f v) hcomm
    change Z (D v)=D (Z' v) at h
    rw [hZ] at h
    change t • LZ (D v)=D (Z' v) at h
    have hD' : D (Z' v)=D0 (Z' v)-t • L (Z' v) := by rw [hD]; rfl
    rw [hD'] at h
    rw [smul_add,h]
    abel
  let I := LinearMap.range (t • LinearMap.id : V→ₗ[R]V)
  let A : V→ₗ[R]I := (t • LinearMap.id : V→ₗ[R]V).codRestrict I fun v=>⟨v,rfl⟩
  let B : V→ₗ[R]I := Z'.codRestrict I fun v=>by
    obtain ⟨w,hw⟩:=hdiv v
    exact ⟨w,hw.symm⟩
  have hA : Function.Surjective A := by
    intro u
    obtain ⟨v,hv⟩:=u.property
    exact ⟨v,Subtype.ext hv⟩
  obtain ⟨L',hL'⟩:=Module.projective_lifting_property A B hA
  refine ⟨L',?_⟩
  ext v
  exact (congrArg (fun g:V→ₗ[R]I=>(g v).val) hL').symm

end LiftedPresentationMatrix


section CechSmoothGauge

/-- A third-order Cech jet is congruent to its central matrix, entrywise
with the same genuine parameter generator. -/
private def d5MatrixJetCentral {I J : Type*} (M : Matrix I J ℂ) :
    Matrix I J d5JetRing := M.map (algebraMap ℂ d5JetRing)

private def d5MatrixJetPositive {I J : Type*} (M : ℂ→Matrix I J ℂ) :
    Matrix I J d5JetRing :=
  fun i j => algebraMap ℂ d5JetRing (deriv (fun t=>M t i j) 0) +
    algebraMap ℂ d5JetRing ((1/2:ℂ)*iteratedDeriv 2 (fun t=>M t i j) 0)*d5JetT

private theorem d5MatrixJet_decomposition {I J : Type*} (M : ℂ→Matrix I J ℂ) :
    d5MatrixJet M=d5MatrixJetCentral (M 0)+d5JetT • d5MatrixJetPositive M := by
  ext i j
  simp only [d5MatrixJet,d5MatrixJetCentral,d5MatrixJetPositive,Matrix.map_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,d5TaylorJet]
  ring

private theorem d5MatrixJetCentral_mul {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    d5MatrixJetCentral (A*B)=d5MatrixJetCentral A*d5MatrixJetCentral B := by
  ext i j
  simp [d5MatrixJetCentral,Matrix.mul_apply,map_sum,map_mul]

private theorem d5MatrixJetCentral_one {I : Type*} [DecidableEq I] :
    d5MatrixJetCentral (1:Matrix I I ℂ)=1 := by
  ext i j
  by_cases h:i=j <;> simp [d5MatrixJetCentral,Matrix.one_apply,h]

/-- Actual formal inverse of the smooth gauge. Its finite inverse formula
uses the cubic nilpotence, not convergence or any formal power series
invertibility postulate. -/
private theorem d5JetGauge_inverse_aux {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (t : R) (ht:t^3=0) (B : Matrix I I R) :
    let N := t • B
    (1+N)*(1-N+N^2)=1 ∧ (1-N+N^2)*(1+N)=1 := by
  let N := t • B
  have hN : N^3=0 := by
    change (t • B)^3=0
    simp only [pow_succ,pow_zero,one_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [show t*(t*(t:R))=t^3 by ring,ht,zero_smul]
  change (1+N)*(1-N+N^2)=1 ∧ (1-N+N^2)*(1+N)=1
  constructor
  · rw [add_mul,one_mul,mul_add,mul_sub,mul_one,←pow_two,
      show N*N^2=N^3 from (pow_succ' N 2).symm,hN]
    abel
  · rw [mul_add,mul_one,add_mul,sub_mul,one_mul,←pow_two,
      show N^2*N=N^3 from (pow_succ N 2).symm,hN]
    abel

private theorem d5JetGauge_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I d5JetRing) :
    let N := d5JetT • B
    (1+N)*(1-N+N^2)=1 ∧ (1-N+N^2)*(1+N)=1 :=
  d5JetGauge_inverse_aux d5JetT d5JetT_cube B

/-- Cech averaging of the exact deformed transition matrices. This is a
matrix between a central frame and the corresponding deformed frame.
The weight-zero terms need no frame on an open set not containing x. -/
private def d5CechGauge {I : Type*} [Fintype I]
    (χ : I→ℂ) (J : I→I→Matrix (Fin 4) (Fin 4) d5JetRing)
    (C : I→I→Matrix (Fin 4) (Fin 4) ℂ) (i : I) :
    Matrix (Fin 4) (Fin 4) d5JetRing :=
  ∑ j,algebraMap ℂ d5JetRing (χ j) • (J i j*d5MatrixJetCentral (C j i))

private def d5CechGaugeRaw {R I : Type*} [CommRing R] [Fintype I]
    (χ : I→R) (J C : I→I→Matrix (Fin 4) (Fin 4) R) (i : I) :
    Matrix (Fin 4) (Fin 4) R := ∑ j,χ j • (J i j*C j i)

private theorem d5CechGaugeRaw_unitPlus {R I : Type*} [CommRing R] [Fintype I]
    (t : R) (χ : I→R) (J C B : I→I→Matrix (Fin 4) (Fin 4) R) (i : I)
    (hχ : ∑ j,χ j=1)
    (hc : ∀ j,χ j≠0→C i j*C j i=1)
    (hJ : ∀ j,χ j≠0→J i j=C i j+t•B i j) :
    d5CechGaugeRaw χ J C i=1+t • (∑ j,χ j • (B i j*C j i)) := by
  have hterm (j : I) : χ j • (J i j*C j i)=χ j • (1+t • (B i j*C j i)) := by
    by_cases h:χ j=0
    · simp [h]
    · rw [hJ j h,Matrix.add_mul,Matrix.smul_mul,hc j h]
  unfold d5CechGaugeRaw
  simp_rw [hterm,smul_add]
  rw [Finset.sum_add_distrib,←Finset.sum_smul,hχ,one_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_comm]

private theorem d5CechGaugeRaw_compat {R I : Type*} [CommRing R] [Fintype I]
    (χ : I→R) (J C : I→I→Matrix (Fin 4) (Fin 4) R) (i k : I)
    (hC : ∀ j,χ j≠0→C j i*C i k=C j k)
    (hJ : ∀ j,χ j≠0→J i k*J k j=J i j) :
    d5CechGaugeRaw χ J C i*C i k=J i k*d5CechGaugeRaw χ J C k := by
  unfold d5CechGaugeRaw
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h:χ j=0
  · simp [h]
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,hC j h,
      ←Matrix.mul_assoc,hJ j h]

/-- The central value of the true averaged gauge is the identity, and
the entire correction is divisible by the actual infinitesimal parameter. -/
private theorem d5CechGauge_unitPlus {I : Type*} [Fintype I]
    (χ : I→ℂ) (J : I→I→Matrix (Fin 4) (Fin 4) d5JetRing)
    (C : I→I→Matrix (Fin 4) (Fin 4) ℂ)
    (B : I→I→Matrix (Fin 4) (Fin 4) d5JetRing) (i : I)
    (hχ : ∑ j,χ j=1)
    (hc : ∀ j, χ j≠0 → C i j*C j i=1)
    (hJ : ∀ j,χ j≠0→ J i j=d5MatrixJetCentral (C i j)+d5JetT•B i j) :
    d5CechGauge χ J C i=1+d5JetT •
      (∑ j,algebraMap ℂ d5JetRing (χ j) • (B i j*d5MatrixJetCentral (C j i))) := by
  let ψ (j:I) := algebraMap ℂ d5JetRing (χ j)
  have hψ : ∑ j,ψ j=1 := by dsimp [ψ]; rw [←map_sum,hχ,map_one]
  have hn (j:I) (h:ψ j≠0) : χ j≠0 := fun he=>h (by simp [ψ,he])
  have hCc (j:I) (h:ψ j≠0) :
      d5MatrixJetCentral (C i j)*d5MatrixJetCentral (C j i)=1 := by
    rw [←d5MatrixJetCentral_mul,hc j (hn j h),d5MatrixJetCentral_one]
  exact d5CechGaugeRaw_unitPlus d5JetT ψ J (fun i j=>d5MatrixJetCentral (C i j)) B i hψ
    hCc (fun j h=>hJ j (hn j h))

/-- Cech averaging conjugates the actual analytic Taylor transitions to
the central bundle's transitions. -/
private theorem d5CechGauge_compat {I : Type*} [Fintype I]
    (χ : I→ℂ) (J : I→I→Matrix (Fin 4) (Fin 4) d5JetRing)
    (C : I→I→Matrix (Fin 4) (Fin 4) ℂ) (i k : I)
    (hC : ∀ j,χ j≠0→C j i*C i k=C j k)
    (hJ : ∀ j,χ j≠0→J i k*J k j=J i j) :
    d5CechGauge χ J C i*d5MatrixJetCentral (C i k)=
      J i k*d5CechGauge χ J C k := by
  let ψ (j:I) := algebraMap ℂ d5JetRing (χ j)
  have hn (j:I) (h:ψ j≠0) : χ j≠0 := fun he=>h (by simp [ψ,he])
  have hCc (j:I) (h:ψ j≠0) :
      d5MatrixJetCentral (C j i)*d5MatrixJetCentral (C i k)=d5MatrixJetCentral (C j k) := by
    rw [←d5MatrixJetCentral_mul,hC j (hn j h)]
  exact d5CechGaugeRaw_compat ψ J (fun i j=>d5MatrixJetCentral (C i j)) i k hCc
    (fun j h=>hJ j (hn j h))

end CechSmoothGauge


section CechNativeGauge

/-- The actual compact central torus supplies the smooth averaging weights;
the sets are the genuine central restrictions of the extension's cover. -/
private theorem d5Cech_native_partition {I : Type} [Fintype I]
    (U : Set ℂ) (h0 : (0:ℂ)∈U)
    (W : I→Set (PPAVTotalSpace 3)) (hW : ∀ i,IsOpen (W i))
    (hcover : (ppavAnalyticTotalSpace 3).proj ⁻¹' U ⊆ ⋃ i,W i) :
    let L := (ppavPeriodData 3).L₀
    letI : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace L
    ∃ ρ : SmoothPartitionOfUnity I 𝓘(ℝ,AbelianCover 3) (D5X 3) Set.univ,
      (∀ i,tsupport (ρ i)⊆(ppavAnalyticTotalSpace 3).ι 0 ⁻¹' W i) ∧
      ∀ x,∑ i,ρ i x=1 := by
  dsimp only
  let F := ppavPeriodData 3
  let T := ppavAnalyticTotalSpace 3
  let L := F.L₀
  let X := D5X 3
  let _ : DiscreteTopology L := F.fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover 3) X := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ,AbelianCover 3) ∞ X := torus_isRealManifold L
  let _ : CompactSpace X := F.fiberCompact 0
  let _ : T2Space X := F.fiberT2 0
  let V (i : I) := T.ι 0 ⁻¹' W i
  have hι : Continuous (T.ι 0) :=
    (T.ι_holomorphic 0 (Metric.mem_ball_self ppavRadius_pos)).continuous
  have hV (i : I) : IsOpen (V i) := (hW i).preimage hι
  have hVcover : (Set.univ : Set X)⊆⋃ i,V i := by
    intro x hx
    have htx : T.proj (T.ι 0 x)=0 := congrArg (fun p:D5Base×X=>p.1.val) (d5Central_product x)
    have hxU : T.ι 0 x∈T.proj ⁻¹' U := by change T.proj (T.ι 0 x)∈U; rw [htx]; exact h0
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (hcover hxU)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate
    (I:=𝓘(ℝ,AbelianCover 3)) isClosed_univ V hV hVcover
  refine ⟨ρ,hρ,fun x=>?_⟩
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)

/-- In the central frames the multiplicative Cech data are genuinely
identity on equal indices. The determinant condition excludes the
spurious idempotent solution. -/
private theorem d5Cech_diagonal_one {I : Type}
    (W : I→Set (PPAVTotalSpace 3))
    (M : I→I→PPAVTotalSpace 3→Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : ∀ i j y,y∈W i∩W j→(M i j y).det=1)
    (hc : ∀ i j k y,y∈W i∩W j∩W k→M i j y*M j k y=M i k y)
    (i : I) (y : PPAVTotalSpace 3) (hy : y∈W i) : M i i y=1 := by
  have hU : IsUnit (M i i y).det := by rw [hdet i i y ⟨hy,hy⟩]; exact isUnit_one
  have h := hc i i i y ⟨⟨hy,hy⟩,hy⟩
  have hh := congrArg (fun A=> (M i i y)⁻¹ * A) h
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hU,one_mul] at hh
  exact hh

/-- For the actual extension, at every central point the smooth averaging
has a two-sided formal inverse and conjugates all honest local jets to the
central transition data. The nonzero weights lie on actual overlaps. -/
private theorem d5Cech_native_gauge {I : Type} [Fintype I]
    (W : I→Set (PPAVTotalSpace 3))
    (M : I→I→PPAVTotalSpace 3→Matrix (Fin 4) (Fin 4) ℂ)
    (hW : ∀ i,IsOpen (W i))
    (hM : ∀ i j a b,ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y=>M i j y a b) (W i∩W j))
    (hdet : ∀ i j y,y∈W i∩W j→(M i j y).det=1)
    (hc : ∀ i j k y,y∈W i∩W j∩W k→M i j y*M j k y=M i k y)
    (x : D5X 3) (χ : I→ℂ) (hχ : ∑ j,χ j=1)
    (hsub : ∀ i,χ i≠0 → (ppavAnalyticTotalSpace 3).ι 0 x∈W i) :
    let C : I→I→Matrix (Fin 4) (Fin 4) ℂ :=
      fun i j=>M i j ((ppavAnalyticTotalSpace 3).ι 0 x)
    let J : I→I→Matrix (Fin 4) (Fin 4) d5JetRing :=
      fun i j=>d5MatrixJet (fun t=>M i j (d5PointPath x t))
    let G := d5CechGauge χ J C
    (∀ i,(ppavAnalyticTotalSpace 3).ι 0 x∈W i→
      ∃ Q : Matrix (Fin 4) (Fin 4) d5JetRing,G i*Q=1 ∧ Q*G i=1) ∧
    (∀ i k,(ppavAnalyticTotalSpace 3).ι 0 x∈W i∩W k→
      G i*d5MatrixJetCentral (C i k)=J i k*G k) := by
  let y := (ppavAnalyticTotalSpace 3).ι 0 x
  let C : I→I→Matrix (Fin 4) (Fin 4) ℂ := fun i j=>M i j y
  let J : I→I→Matrix (Fin 4) (Fin 4) d5JetRing :=
    fun i j=>d5MatrixJet (fun t=>M i j (d5PointPath x t))
  let B : I→I→Matrix (Fin 4) (Fin 4) d5JetRing :=
    fun i j=>d5MatrixJetPositive (fun t=>M i j (d5PointPath x t))
  let G := d5CechGauge χ J C
  change (∀ i,y∈W i→∃ Q,G i*Q=1 ∧ Q*G i=1) ∧ _
  constructor
  · intro i hi
    have hC' (j : I) (hj : χ j≠0) : C i j*C j i=1 := by
      change M i j y*M j i y=1
      rw [hc i j i y ⟨⟨hi,hsub j hj⟩,hi⟩,d5Cech_diagonal_one W M hdet hc i y hi]
    have hJ' (j : I) (_ : χ j≠0) : J i j=d5MatrixJetCentral (C i j)+d5JetT•B i j := by
      dsimp only [J,C,B,y]
      rw [d5MatrixJet_decomposition,d5PointPath_zero]
    change ∃ Q,d5CechGauge χ J C i*Q=1 ∧ Q*d5CechGauge χ J C i=1
    rw [d5CechGauge_unitPlus χ J C B i hχ hC' hJ']
    let A := ∑ j,algebraMap ℂ d5JetRing (χ j) • (B i j*d5MatrixJetCentral (C j i))
    refine ⟨1-d5JetT•A+(d5JetT•A)^2,?_⟩
    exact d5JetGauge_inverse A
  · intro i k hik
    apply d5CechGauge_compat
    · intro j hj
      exact hc j i k y ⟨⟨hsub j hj,hik.1⟩,hik.2⟩
    · intro j hj
      exact d5PathCocycle_jet W M hW hM hc i k j x ⟨hik,hsub j hj⟩

end CechNativeGauge


section CentralGaussianCover

/-- All pairs of integral marked coordinates exist, by the genuine
basis of the principal central period lattice. -/
private theorem d5Lattice_marked_surj (p q : Fin 3→ℤ) :
    ∃ l : (ppavPeriodData 3).L₀,ppavLatticeP l=p ∧ ppavLatticeQ l=q := by
  let c : Fin 3 ⊕ Fin 3 → ℤ := Sum.elim p q
  let b : (Fin 3 ⊕ Fin 3)→₀ℤ := Finsupp.equivFunOnFinite.symm c
  let l := ppavBasis0.repr.symm b
  have h : ppavBasis0.repr l=b := ppavBasis0.repr.apply_symm_apply b
  refine ⟨l,?_,?_⟩
  · funext i
    rw [ppavLatticeP,h]
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply c) (Sum.inl i)
  · funext i
    rw [ppavLatticeQ,h]
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply c) (Sum.inr i)

/-- The actual Gaussian lattice has index-eight parity description:
the real part has even coordinate sum and the imaginary coordinates
have equal parity. This is not a replacement lattice. -/
private theorem d5Gaussian_lattice_iff (m s : Fin 3→ℤ) :
    (∃ l : (ppavPeriodData 3).L₀,ppavLatticeM l=m ∧ ppavLatticeS l=s) ↔
      (m 0+m 1+m 2)%2=0 ∧ s 0%2=s 2%2 ∧ s 1%2=s 2%2 := by
  constructor
  · rintro ⟨l,rfl,rfl⟩
    norm_num [ppavLatticeM,ppavLatticeS,ppavTwoPInt,ppavTwoQInt,
      Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    omega
  · rintro ⟨hm,hs0,hs1⟩
    let p : Fin 3→ℤ := ![m 0,m 1-m 0,(m 2-m 1+m 0)/2]
    let q : Fin 3→ℤ := ![(s 0+s 1)/2,(s 1+s 2)/2,s 2]
    obtain ⟨l,hlp,hlq⟩ := d5Lattice_marked_surj p q
    refine ⟨l,?_,?_⟩
    · rw [ppavLatticeM,hlp]
      funext i
      fin_cases i <;> norm_num [p,ppavTwoPInt,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
      all_goals omega
    · rw [ppavLatticeS,hlq]
      funext i
      fin_cases i <;> norm_num [q,ppavTwoQInt,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
      all_goals omega

/-- Every even rectangular Gaussian period belongs to the actual
central lattice. This gives the finite product cover used for the
positive active-axis line and the two flat transverse factors. -/
private theorem d5Gaussian_even_period (m s : Fin 3→ℤ) :
    ∃ l : (ppavPeriodData 3).L₀,ppavLatticeM l=2 • m ∧ ppavLatticeS l=2 • s := by
  apply (d5Gaussian_lattice_iff (2 • m) (2 • s)).mpr
  simp only [Pi.smul_apply,nsmul_eq_mul]
  omega

/-- The six possible independent deck coordinates, reduced to the
three parity bits actually occurring in the Gaussian lattice. -/
private def d5Gaussian_deck (l : (ppavPeriodData 3).L₀) : Fin 2×Fin 2×Fin 2 :=
  (⟨(ppavLatticeM l 0 % 2).toNat,by omega⟩,
   ⟨(ppavLatticeM l 1 % 2).toNat,by omega⟩,
   ⟨(ppavLatticeS l 2 % 2).toNat,by omega⟩)

private theorem d5Gaussian_deck_eq_iff (l k : (ppavPeriodData 3).L₀) :
    d5Gaussian_deck l=d5Gaussian_deck k ↔
      (∀ i,ppavLatticeM l i%2=ppavLatticeM k i%2) ∧
      ∀ i,ppavLatticeS l i%2=ppavLatticeS k i%2 := by
  have hl := (d5Gaussian_lattice_iff _ _).mp ⟨l,rfl,rfl⟩
  have hk := (d5Gaussian_lattice_iff _ _).mp ⟨k,rfl,rfl⟩
  constructor
  · intro h
    have h0 := congrArg (fun u:Fin 2×Fin 2×Fin 2=>u.1.val) h
    have h1 := congrArg (fun u:Fin 2×Fin 2×Fin 2=>u.2.1.val) h
    have h2 := congrArg (fun u:Fin 2×Fin 2×Fin 2=>u.2.2.val) h
    change (ppavLatticeM l 0%2).toNat=(ppavLatticeM k 0%2).toNat at h0
    change (ppavLatticeM l 1%2).toNat=(ppavLatticeM k 1%2).toNat at h1
    change (ppavLatticeS l 2%2).toNat=(ppavLatticeS k 2%2).toNat at h2
    have he0 : ppavLatticeM l 0%2=ppavLatticeM k 0%2 := by omega
    have he1 : ppavLatticeM l 1%2=ppavLatticeM k 1%2 := by omega
    have he2 : ppavLatticeS l 2%2=ppavLatticeS k 2%2 := by omega
    refine ⟨fun i=>?_,fun i=>?_⟩
    · fin_cases i
      · exact he0
      · exact he1
      · change ppavLatticeM l 2%2=ppavLatticeM k 2%2
        omega
    · fin_cases i
      · change ppavLatticeS l 0%2=ppavLatticeS k 0%2
        omega
      · change ppavLatticeS l 1%2=ppavLatticeS k 1%2
        omega
      · exact he2
  · rintro ⟨hm,hs⟩
    unfold d5Gaussian_deck
    apply Prod.ext
    · apply Fin.ext; simp [hm 0]
    · apply Prod.ext
      · apply Fin.ext; simp [hm 1]
      · apply Fin.ext; simp [hs 2]

private theorem d5Gaussian_deck_surjective : Function.Surjective d5Gaussian_deck := by
  intro b
  let m : Fin 3→ℤ := ![(b.1.val:ℤ),(b.2.1.val:ℤ),(b.1.val:ℤ)+(b.2.1.val:ℤ)]
  let s : Fin 3→ℤ := fun _=>(b.2.2.val:ℤ)
  obtain ⟨l,hlm,hls⟩ := (d5Gaussian_lattice_iff m s).mpr (by norm_num [m,s]; omega)
  refine ⟨l,?_⟩
  unfold d5Gaussian_deck
  apply Prod.ext
  · apply Fin.ext
    change (ppavLatticeM l 0%2).toNat=b.1.val
    rw [hlm]
    simp [m,Int.emod_eq_of_lt (by omega : (0:ℤ)≤(b.1.val:ℤ)) (by omega : (b.1.val:ℤ)<2)]
  · apply Prod.ext
    · apply Fin.ext
      change (ppavLatticeM l 1%2).toNat=b.2.1.val
      rw [hlm]
      simp [m,Int.emod_eq_of_lt (by omega : (0:ℤ)≤(b.2.1.val:ℤ)) (by omega : (b.2.1.val:ℤ)<2)]
    · apply Fin.ext
      change (ppavLatticeS l 2%2).toNat=b.2.2.val
      rw [hls]
      simp [s,Int.emod_eq_of_lt (by omega : (0:ℤ)≤(b.2.2.val:ℤ)) (by omega : (b.2.2.val:ℤ)<2)]

end CentralGaussianCover


section ActualThetaFamily

/-- The difference of the true period matrices, paired with the marked
integral imaginary coordinates. -/
private def d5ThetaCross (t : ℂ) (l k : (ppavPeriodData 3).L₀) : ℂ :=
  ∑ i:Fin 3,∑ j:Fin 3,(ppavLatticeQ l i:ℂ)*
    (ppavOmega 3 t i j-ppavOmega 3 0 i j)*(ppavLatticeQ k j:ℂ)

private theorem d5ThetaCross_symm (t : ℂ) (l k : (ppavPeriodData 3).L₀) :
    d5ThetaCross t l k=d5ThetaCross t k l := by
  unfold d5ThetaCross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [(ppavOmega_isSymm 3 t).apply i j,(ppavOmega_isSymm 3 0).apply i j]
  ring

private theorem d5ThetaCross_add_left (t : ℂ) (l k a : (ppavPeriodData 3).L₀) :
    d5ThetaCross t (l+k) a=d5ThetaCross t l a+d5ThetaCross t k a := by
  simp only [d5ThetaCross,ppavLatticeQ_add,Pi.add_apply,Int.cast_add,
    add_mul,Finset.sum_add_distrib]

private theorem d5ThetaCross_add_right (t : ℂ) (a l k : (ppavPeriodData 3).L₀) :
    d5ThetaCross t a (l+k)=d5ThetaCross t a l+d5ThetaCross t a k := by
  simp only [d5ThetaCross,ppavLatticeQ_add,Pi.add_apply,Int.cast_add,
    mul_add,Finset.sum_add_distrib]

/-- The actual marked transport changes a lattice period by precisely
the period matrix difference times its integral q coordinate. -/
private theorem d5Theta_period_delta (t : ℂ) (l : (ppavPeriodData 3).L₀) (i : Fin 3) :
    ppavGMTransport 3 t l.val i-l.val i=
      ∑ j:Fin 3,(ppavLatticeQ l j:ℂ)*(ppavOmega 3 t i j-ppavOmega 3 0 i j) := by
  have h0 (t' : ℂ) : ppavGMTransport 3 t' l.val i=((l.val i).re:ℂ)+
      ∑ j:Fin 3,(ppavLatticeQ l j:ℂ)*ppavOmega 3 t' i j := by
    rw [ppavGMTransport_apply]
    change ((l.val i).re:ℂ)+∑ j:Fin 3,(d5QCoord j l.val:ℂ)*ppavOmega 3 t' i j=_
    simp [d5QCoord_lattice]
  have hzero := h0 0
  rw [ppavGMTransport_zero] at hzero
  calc
    _ = (((l.val i).re:ℂ)+∑ j:Fin 3,(ppavLatticeQ l j:ℂ)*ppavOmega 3 t i j) -
        (((l.val i).re:ℂ)+∑ j:Fin 3,(ppavLatticeQ l j:ℂ)*ppavOmega 3 0 i j) :=
      congrArg₂ (·-·) (h0 t) hzero
    _ = _ := by simp only [mul_sub,Finset.sum_sub_distrib]; ring

private theorem d5Theta_pairing (l : (ppavPeriodData 3).L₀) (w : AbelianCover 3) :
    (∑ i:Fin 3,(ppavLatticeS l i:ℂ)*ppavZCoord w i)=
      2*∑ i:Fin 3,(ppavLatticeQ l i:ℂ)*w i := by
  simp only [ppavZCoord_apply,ppavLatticeS,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    ppavTwoP,ppavTwoPInt,ppavTwoQInt,Matrix.map_apply,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

/-- The theta character includes the actual fourth-root Picard twist of
the central witness. Only the quadratic marked period term varies. -/
private def d5FamilyTheta (t : ℂ) (l : (ppavPeriodData 3).L₀) (w : AbelianCover 3) : ℂ :=
  ppavJTheta l (ppavZCoord w)*Complex.exp (-(Real.pi:ℂ)*Complex.I*d5ThetaCross t l l)

private theorem d5FamilyTheta_zero (l : (ppavPeriodData 3).L₀) (w : AbelianCover 3) :
    d5FamilyTheta 0 l w=ppavJTheta l (ppavZCoord w) := by
  simp [d5FamilyTheta,d5ThetaCross]

private theorem d5FamilyTheta_ne (t : ℂ) (l : (ppavPeriodData 3).L₀) (w : AbelianCover 3) :
    d5FamilyTheta t l w≠0 :=
  mul_ne_zero (ppavJTheta_ne_zero _ _) (Complex.exp_ne_zero _)

private theorem d5Theta_translate (l : (ppavPeriodData 3).L₀) (w h : AbelianCover 3) :
    ppavJTheta l (ppavZCoord (w+h))=
      ppavJTheta l (ppavZCoord w)*Complex.exp
        (-2*(Real.pi:ℂ)*Complex.I*(∑ j:Fin 3,(ppavLatticeQ l j:ℂ)*h j)) := by
  unfold ppavJTheta
  rw [←Complex.exp_add]
  apply congrArg Complex.exp
  simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [d5Theta_pairing l w,d5Theta_pairing l h]
  ring

private theorem d5Theta_translate_delta (t : ℂ) (l k : (ppavPeriodData 3).L₀) (w : AbelianCover 3) :
    ppavJTheta l (ppavZCoord (w+ppavGMTransport 3 t k.val))=
      ppavJTheta l (ppavZCoord (w+k.val))*
        Complex.exp (-2*(Real.pi:ℂ)*Complex.I*d5ThetaCross t l k) := by
  have he : w+ppavGMTransport 3 t k.val=(w+k.val)+(ppavGMTransport 3 t k.val-k.val) := by abel
  rw [he,d5Theta_translate]
  congr 2
  simp only [Pi.sub_apply,d5Theta_period_delta,Finset.mul_sum,d5ThetaCross]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The genuine relative theta factors satisfy the complete lattice cocycle
on every actual fibre, because the marked period variation is symmetric. -/
private theorem d5FamilyTheta_cocycle (t : ℂ) (l k : (ppavPeriodData 3).L₀) (w : AbelianCover 3) :
    d5FamilyTheta t k (w+ppavGMTransport 3 t l.val)*d5FamilyTheta t l w=
      d5FamilyTheta t (l+k) w := by
  unfold d5FamilyTheta
  rw [d5Theta_translate_delta]
  rw [show ppavZCoord (w+l.val)=ppavZCoord w+ppavZCoord l.val from map_add _ _ _]
  rw [show (ppavJTheta k (ppavZCoord w+ppavZCoord l.val)*
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*d5ThetaCross t k l)*
      Complex.exp (-(Real.pi:ℂ)*Complex.I*d5ThetaCross t k k))*
      (ppavJTheta l (ppavZCoord w)*Complex.exp (-(Real.pi:ℂ)*Complex.I*d5ThetaCross t l l))=
      (ppavJTheta k (ppavZCoord w+ppavZCoord l.val)*ppavJTheta l (ppavZCoord w))*
      (Complex.exp (-2*(Real.pi:ℂ)*Complex.I*d5ThetaCross t k l)*
       Complex.exp (-(Real.pi:ℂ)*Complex.I*d5ThetaCross t k k)*
       Complex.exp (-(Real.pi:ℂ)*Complex.I*d5ThetaCross t l l)) from by ring]
  rw [ppavJTheta_cocycle,←Complex.exp_add,←Complex.exp_add]
  congr 2
  simp only [d5ThetaCross_add_left,d5ThetaCross_add_right]
  rw [d5ThetaCross_symm t l k]
  ring

/-- All factors are holomorphic in the true complex family coordinate and
the base parameter on the given analytic period disk. -/
private theorem d5FamilyTheta_holo (l : (ppavPeriodData 3).L₀) :
    ContDiffOn ℂ ∞ (fun p : ℂ×AbelianCover 3=>d5FamilyTheta p.1 l p.2)
      ((ppavPeriodData 3).base×ˢ(Set.univ : Set (AbelianCover 3))) := by
  let S := (ppavPeriodData 3).base×ˢ(Set.univ : Set (AbelianCover 3))
  have hC : ContDiffOn ℂ ∞ (fun p:ℂ×AbelianCover 3=>d5ThetaCross p.1 l l) S := by
    unfold d5ThetaCross
    apply ContDiffOn.sum
    intro i hi
    apply ContDiffOn.sum
    intro j hj
    exact (contDiffOn_const.mul (((ppavOmega_holomorphic 3 i j).comp
      contDiffOn_fst (fun p hp=>hp.1)).sub contDiffOn_const)).mul contDiffOn_const
  exact ((contDiff_ppavJTheta l).comp contDiff_snd).contDiffOn.mul
    ((contDiffOn_const.mul hC).cexp)

end ActualThetaFamily


section ThetaAxisUnwrapping

open MeasureTheory intervalIntegral

/-- The actual iterated Cartesian derivatives of the unitary theta
representative, retaining its smooth structure. -/
private def d5AxisDxN (f : ℝ×ℝ→ℂ) : ℕ→ℝ×ℝ→ℂ
  | 0 => f
  | n+1 => d5AxisDx (d5AxisDxN f n)

private def d5AxisDyN (f : ℝ×ℝ→ℂ) : ℕ→ℝ×ℝ→ℂ
  | 0 => f
  | n+1 => d5AxisDy (d5AxisDyN f n)

private theorem d5AxisDxN_smooth {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (d5AxisDxN f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact d5AxisDx_smooth ih

private theorem d5AxisDyN_smooth {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (d5AxisDyN f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact d5AxisDy_smooth ih

private theorem d5AxisDx_periodic {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+1,y)=f (x,y)) (x y : ℝ) :
    d5AxisDx f (x+1,y)=d5AxisDx f (x,y) := by
  have hd := hf.differentiable (by simp : (∞:WithTop ℕ∞)≠0)
  have h1 := (d5AxisDx_deriv hd (x+1) y).scomp x ((hasDerivAt_id x).add_const 1)
  have h1' : HasDerivAt (fun t:ℝ=>f (t+1,y)) (d5AxisDx f (x+1,y)) x := by
    simpa [Function.comp_def] using h1
  rw [show (fun t:ℝ=>f (t+1,y))=(fun t:ℝ=>f (t,y)) from funext fun t=>hp t y] at h1'
  exact h1'.unique (d5AxisDx_deriv hd x y)

private theorem d5AxisDxN_periodic {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+1,y)=f (x,y)) (r : ℕ) :
    ∀ x y,d5AxisDxN f r (x+1,y)=d5AxisDxN f r (x,y) := by
  induction r with
  | zero => exact hp
  | succ r ih => exact d5AxisDx_periodic (d5AxisDxN_smooth hf r) ih

private theorem d5AxisDy_automorphy {d : ℤ} {f : ℝ×ℝ→ℂ}
    (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f) :
    d5AxisAutomorphy d (d5AxisDy f) := by
  have hd := hf.differentiable (by simp : (∞:WithTop ℕ∞)≠0)
  constructor
  · intro x y
    have h1 := d5AxisDy_deriv hd (x+1) y
    rw [show (fun t:ℝ=>f (x+1,t))=(fun t:ℝ=>f (x,t)) from funext fun t=>ha.1 x t] at h1
    exact h1.unique (d5AxisDy_deriv hd x y)
  · intro x y
    have h1 := (d5AxisDy_deriv hd x (y+1)).scomp y ((hasDerivAt_id y).add_const 1)
    have h1' : HasDerivAt (fun t:ℝ=>f (x,t+1)) (d5AxisDy f (x,y+1)) y := by
      simpa [Function.comp_def] using h1
    rw [show (fun t:ℝ=>f (x,t+1))=(fun t:ℝ=>d5AxisPhase d x*f (x,t)) from funext fun t=>ha.2 x t] at h1'
    exact h1'.unique ((d5AxisDy_deriv hd x y).const_mul _)

private theorem d5AxisDyN_automorphy {d : ℤ} {f : ℝ×ℝ→ℂ}
    (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f) (r : ℕ) :
    d5AxisAutomorphy d (d5AxisDyN f r) := by
  induction r with
  | zero => exact ha
  | succ r ih => exact d5AxisDy_automorphy (d5AxisDyN_smooth hf r) ih

/-- Iterating the actual integration-by-parts formula bounds Fourier
coefficients by x derivatives at arbitrary order. Only the x-periodic
condition is used, so the derivative representatives need not remain
holomorphic sections in the y direction. -/
private theorem d5AxisCoeff_dxN {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+1,y)=f (x,y)) (n : ℤ) (y : ℝ) (r : ℕ) :
    d5AxisCoeff (d5AxisDxN f r) n y=
      (2*(Real.pi:ℂ)*Complex.I*(n:ℂ))^r*d5AxisCoeff f n y := by
  induction r with
  | zero => simp [d5AxisDxN]
  | succ r ih =>
    change d5AxisCoeff (d5AxisDx (d5AxisDxN f r)) n y=_
    rw [d5AxisCoeff_dx (d5AxisDxN_smooth hf r) (d5AxisDxN_periodic hf hp r),ih,pow_succ]
    ring

private theorem d5AxisCoeff_dyN {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (n : ℤ) (r : ℕ) :
    iteratedDeriv r (d5AxisCoeff f n)=d5AxisCoeff (d5AxisDyN f r) n := by
  induction r with
  | zero => simp [d5AxisDyN]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext y
    exact (d5AxisCoeff_dy (d5AxisDyN_smooth hf r) n y).deriv

private theorem d5AxisCoeff_smooth {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (n : ℤ) :
    ContDiff ℝ ∞ (d5AxisCoeff f n) := by
  rw [contDiff_infty]
  intro r
  induction r with
  | zero =>
    change ContDiff ℝ 0 (d5AxisCoeff f n)
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun y=>(d5AxisCoeff_dy hf n y).continuousAt)
  | succ r ih =>
    rw [contDiff_nat_succ_iff_contDiff_one_iteratedDeriv]
    refine ⟨ih,?_⟩
    rw [d5AxisCoeff_dyN hf n r,contDiff_one_iff_deriv]
    refine ⟨fun y=>(d5AxisCoeff_dy (d5AxisDyN_smooth hf r) n y).differentiableAt,?_⟩
    rw [show deriv (d5AxisCoeff (d5AxisDyN f r) n)=d5AxisCoeff (d5AxisDyN f (r+1)) n from
      funext fun y=>(d5AxisCoeff_dy (d5AxisDyN_smooth hf r) n y).deriv]
    exact continuous_iff_continuousAt.mpr
      (fun y=>(d5AxisCoeff_dy (d5AxisDyN_smooth hf (r+1)) n y).continuousAt)

private theorem d5AxisCoeff_shift_int {d : ℤ} {f : ℝ×ℝ→ℂ}
    (ha : d5AxisAutomorphy d f) (n k : ℤ) (y : ℝ) :
    d5AxisCoeff f n (y+(k:ℝ))=d5AxisCoeff f (n+k*d) y := by
  induction k using Int.induction_on generalizing n y with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add,Int.cast_one,←add_assoc,d5AxisCoeff_shift ha,ih]
    congr 1
    ring
  | pred k ih =>
    have h : d5AxisCoeff f (n-d) (y-(k:ℝ))=d5AxisCoeff f (n-d+(-(k:ℤ))*d) y := by
      simpa only [Int.cast_neg,Int.cast_natCast,sub_eq_add_neg] using ih (n-d) y
    have h' := d5AxisCoeff_shift ha (n-d) (y-(k:ℝ)-1)
    rw [sub_add_cancel,h,show n-d+d=n by ring] at h'
    have hindex : n-d+(-(k:ℤ))*d=n+(-(k:ℤ)-1)*d := by ring
    calc
      _ = d5AxisCoeff f n (y-(k:ℝ)-1) := by
        congr 1
        simp only [Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one]
        ring
      _ = d5AxisCoeff f (n-d+(-(k:ℤ))*d) y := h'.symm
      _ = _ := by rw [hindex]

private theorem d5AxisCoeff_compact_bound {f : ℝ×ℝ→ℂ} (hf : Continuous f) :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℤ,∀ y∈Set.Icc (0:ℝ) 1,‖d5AxisCoeff f n y‖≤C := by
  obtain ⟨C,hC⟩:=((isCompact_Icc.prod (isCompact_Icc :
    IsCompact (Set.Icc (0:ℝ) 1))).image hf).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,fun n y hy=>?_⟩
  unfold d5AxisCoeff
  have hbound (x:ℝ) (hx:x∈uIoc 0 1) : ‖d5AxisPhase n x*f (x,y)‖≤max C 0 := by
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    rw [norm_mul,d5AxisPhase_norm,one_mul]
    exact (hC _ ⟨(x,y),⟨⟨hx.1.le,hx.2⟩,hy⟩,rfl⟩).trans (le_max_left _ _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- The actual x derivatives give uniform polynomial decay in the Fourier
index on one period strip. The constant is independent of that index. -/
private theorem d5AxisCoeff_rapid {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+1,y)=f (x,y)) (r : ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℤ,∀ y∈Set.Icc (0:ℝ) 1,
      (1+|(n:ℝ)|)^r*‖d5AxisCoeff f n y‖≤C := by
  obtain ⟨C0,h0,hC0⟩:=d5AxisCoeff_compact_bound hf.continuous
  obtain ⟨Cr,hr,hCr⟩:=d5AxisCoeff_compact_bound (d5AxisDxN_smooth hf r).continuous
  refine ⟨(2:ℝ)^r*(C0+Cr),by positivity,fun n y hy=>?_⟩
  by_cases hn:n=0
  · simp only [hn,Int.cast_zero,abs_zero,add_zero,one_pow,one_mul]
    calc
      _ ≤ C0 := hC0 0 y hy
      _ ≤ _ := by have h : (1:ℝ)≤2^r := one_le_pow₀ (by norm_num); nlinarith
  · have hnorm : ‖2*(Real.pi:ℂ)*Complex.I*(n:ℂ)‖ = 2*Real.pi*|(n:ℝ)| := by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hn1 : 1≤|(n:ℝ)| := by
      by_cases h:n≥0
      · rw [abs_of_nonneg (by exact_mod_cast h)]
        exact_mod_cast (show 1≤n by omega)
      · rw [abs_of_nonpos (by exact_mod_cast (show n≤0 by omega))]
        exact_mod_cast (show 1≤-n by omega)
    have hfreq : (1+|(n:ℝ)|)^r≤(2:ℝ)^r*(2*Real.pi*|(n:ℝ)|)^r := by
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (show 0≤Real.pi-1 by linarith [Real.one_le_pi_div_two]) (abs_nonneg (n:ℝ))]
    have hh := hCr n y hy
    rw [d5AxisCoeff_dxN hf hp, norm_mul,norm_pow,hnorm] at hh
    calc
      _ ≤ (2:ℝ)^r*(2*Real.pi*|(n:ℝ)|)^r*‖d5AxisCoeff f n y‖ :=
        mul_le_mul_of_nonneg_right hfreq (norm_nonneg _)
      _ = (2:ℝ)^r*((2*Real.pi*|(n:ℝ)|)^r*‖d5AxisCoeff f n y‖) := by ring
      _ ≤ (2:ℝ)^r*Cr := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by gcongr; linarith

/-- Each fixed-index unfolded coefficient is a genuine Schwartz
function on the real line, in all ordinary derivative orders. -/
private theorem d5AxisCoeff_unwrapped {d : ℤ} (hd:0<d) {f : ℝ×ℝ→ℂ}
    (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f) (n : ℤ) :
    ∃ g:SchwartzMap ℝ ℂ,∀ y,g y=d5AxisCoeff f n y := by
  refine ⟨⟨d5AxisCoeff f n,d5AxisCoeff_smooth hf n,?_⟩,fun y=>rfl⟩
  intro k r
  obtain ⟨C,hC,h⟩:=d5AxisCoeff_rapid (d5AxisDyN_smooth hf r)
    (d5AxisDyN_automorphy hf ha r).1 k
  refine ⟨(2+|(n:ℝ)|)^k*C,fun y=>?_⟩
  rw [Real.norm_eq_abs,norm_iteratedFDeriv_eq_norm_iteratedDeriv,d5AxisCoeff_dyN hf n r]
  let a:ℤ := ⌊y⌋
  let u:ℝ := y-(a:ℝ)
  have hu : u∈Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le y),by
      have hfloor:=Int.lt_floor_add_one y
      change y-(⌊y⌋:ℝ)≤1
      linarith⟩
  have hy : y=u+(a:ℝ) := by dsimp [u]; ring
  have hn : 1≤(d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  have hab : |(a:ℝ)|≤|(n:ℝ)|+|((n+a*d:ℤ):ℝ)| := by
    have htriangle := abs_add_le ((n+a*d:ℤ):ℝ) (-(n:ℝ))
    push_cast at htriangle
    have h : ((n:ℝ)+(a:ℝ)*(d:ℝ))+(-(n:ℝ))=(a:ℝ)*(d:ℝ) := by ring
    rw [h,abs_mul,abs_of_nonneg (by linarith : (0:ℝ)≤(d:ℝ)),abs_neg] at htriangle
    push_cast
    nlinarith [mul_nonneg (abs_nonneg (a:ℝ)) (show 0≤(d:ℝ)-1 by linarith)]
  have hyb : |y|≤(2+|(n:ℝ)|)*(1+|((n+a*d:ℤ):ℝ)|) := by
    have htriangle := abs_add_le u (a:ℝ)
    rw [←hy,abs_of_nonneg hu.1] at htriangle
    calc
      |y|≤u+|(a:ℝ)| := htriangle
      _≤1+(|(n:ℝ)|+|((n+a*d:ℤ):ℝ)|) := add_le_add hu.2 hab
      _≤_ := by nlinarith [mul_nonneg (abs_nonneg (n:ℝ)) (abs_nonneg (((n+a*d:ℤ):ℝ))), abs_nonneg (((n+a*d:ℤ):ℝ))]
  have hp := pow_le_pow_left₀ (abs_nonneg y) hyb k
  have hcoeff : d5AxisCoeff (d5AxisDyN f r) n y=
    d5AxisCoeff (d5AxisDyN f r) (n+a*d) u := hy.symm ▸
      d5AxisCoeff_shift_int (d5AxisDyN_automorphy hf ha r) n a u
  rw [hcoeff]
  calc
    _ ≤ ((2+|(n:ℝ)|)*(1+|((n+a*d:ℤ):ℝ)|))^k*
      ‖d5AxisCoeff (d5AxisDyN f r) (n+a*d) u‖ :=
      mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = (2+|(n:ℝ)|)^k*((1+|((n+a*d:ℤ):ℝ)|)^k*
      ‖d5AxisCoeff (d5AxisDyN f r) (n+a*d) u‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ u hu) (by positivity)

end ThetaAxisUnwrapping


section ThetaAxisSchwartzSynthesis

open MeasureTheory

private def d5SchwartzDN (g : SchwartzMap ℝ ℂ) : ℕ→SchwartzMap ℝ ℂ
  | 0=>g
  | b+1=>SchwartzMap.derivCLM ℂ ℂ (d5SchwartzDN g b)

private theorem d5SchwartzDN_apply (g : SchwartzMap ℝ ℂ) (b : ℕ) (x : ℝ) :
    d5SchwartzDN g b x=iteratedDeriv b g x := by
  induction b generalizing x with
  | zero => simp [d5SchwartzDN]
  | succ b ih =>
    rw [d5SchwartzDN,SchwartzMap.derivCLM_apply,iteratedDeriv_succ,
      show (d5SchwartzDN g b:ℝ→ℂ)=iteratedDeriv b g from funext ih]

private def d5SeriesOmega (d r k : ℤ) : ℂ :=
  2*(Real.pi:ℂ)*Complex.I*((r+k*d:ℤ):ℂ)

/-- One actual Fourier residue orbit of the scalar positive-degree
theta bundle. Schwartz data are unfolded by the exact automorphy. -/
private def d5SeriesTerm (d r : ℤ) (g : SchwartzMap ℝ ℂ) (a b : ℕ)
    (k : ℤ) (p : ℝ×ℝ) : ℂ :=
  d5SeriesOmega d r k^a*d5AxisPhase (-(r+k*d)) p.1*d5SchwartzDN g b (p.2+(k:ℝ))

private def d5AxisSynth (d r : ℤ) (g : SchwartzMap ℝ ℂ) (a b : ℕ) (p : ℝ×ℝ) : ℂ :=
  ∑' k:ℤ,d5SeriesTerm d r g a b k p

private theorem d5InvQuadratic_summable : Summable (fun k:ℤ=>((1+|(k:ℝ)|)^2)⁻¹) := by
  have h := Real.summable_abs_int_rpow (b:=2) (by norm_num)
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with k hk
  have hpos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (abs_nonneg _)]
  change _ ≤ (|(k:ℝ)| ^ ((2:ℕ):ℝ))⁻¹
  rw [Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  gcongr
  linarith

/-- Uniform summable bounds on every differentiated Fourier orbit on
any bounded y strip, with no restriction on the x coordinate. -/
private theorem d5SeriesTerm_bound (d r : ℤ) (g : SchwartzMap ℝ ℂ) (a b : ℕ)
    (R : ℝ) (hR:0≤R) :
    ∃ C:ℝ,0≤C ∧ ∀ k:ℤ,∀ p:ℝ×ℝ,|p.2|≤R →
      ‖d5SeriesTerm d r g a b k p‖≤C*((1+|(k:ℝ)|)^2)⁻¹ := by
  let K : ℝ := 2*Real.pi*(1+|(r:ℝ)|+|(d:ℝ)|)
  have hK:0<K := by dsimp [K]; positivity
  obtain ⟨C,hC,hg⟩ := d5Schwartz_weighted (d5SchwartzDN g b) (a+2)
  refine ⟨K^a*(1+R)^(a+2)*C,by positivity,fun k p hp=>?_⟩
  have hfreq : ‖d5SeriesOmega d r k‖≤K*(1+|(k:ℝ)|) := by
    have h : ‖d5SeriesOmega d r k‖=
        2*Real.pi*|((r:ℝ)+(k:ℝ)*(d:ℝ))| := by
      rw [d5SeriesOmega,norm_mul,Complex.norm_intCast]
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,
        norm_ofNat,mul_one]
      push_cast
      ring
    rw [h]
    have ht := abs_add_le (r:ℝ) ((k:ℝ)*(d:ℝ))
    rw [abs_mul] at ht
    have hr0 := abs_nonneg (r:ℝ)
    have hd0 := abs_nonneg (d:ℝ)
    have hk0 := abs_nonneg (k:ℝ)
    have hb : |(r:ℝ)|+|(k:ℝ)| * |(d:ℝ)| ≤
        (1+|(r:ℝ)|+|(d:ℝ)|)*(1+|(k:ℝ)|) := by
      nlinarith [mul_nonneg hr0 hk0]
    calc
      _ ≤ 2*Real.pi*(|(r:ℝ)|+|(k:ℝ)| * |(d:ℝ)|) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ 2*Real.pi*((1+|(r:ℝ)|+|(d:ℝ)|)*(1+|(k:ℝ)|)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp [K]; ring
  have htranslate : 1+|(k:ℝ)|≤(1+R)*(1+|p.2+(k:ℝ)|) := by
    have h := abs_add_le (p.2+(k:ℝ)) (-p.2)
    rw [show p.2+(k:ℝ)+(-p.2)=(k:ℝ) by ring,abs_neg] at h
    nlinarith [mul_nonneg hR (abs_nonneg (p.2+(k:ℝ)))]
  have hf := pow_le_pow_left₀ (norm_nonneg _) hfreq a
  have ht := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|(k:ℝ)|) htranslate (a+2)
  have hpos:0<(1+|(k:ℝ)|)^2 := by positivity
  rw [←div_eq_mul_inv,le_div_iff₀ hpos]
  simp only [d5SeriesTerm,norm_mul,norm_pow,d5AxisPhase_norm,mul_one]
  calc
    _ ≤ ((K*(1+|(k:ℝ)|))^a*‖d5SchwartzDN g b (p.2+(k:ℝ))‖)*(1+|(k:ℝ)|)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (norm_nonneg _)) hpos.le
    _ = K^a*((1+|(k:ℝ)|)^(a+2)*‖d5SchwartzDN g b (p.2+(k:ℝ))‖) := by
      rw [mul_pow,pow_add]; ring
    _ ≤ K^a*(((1+R)*(1+|p.2+(k:ℝ)|))^(a+2)*‖d5SchwartzDN g b (p.2+(k:ℝ))‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (by positivity)
    _ = K^a*(1+R)^(a+2)*((1+|p.2+(k:ℝ)|)^(a+2)*‖d5SchwartzDN g b (p.2+(k:ℝ))‖) := by
      simp only [mul_pow]; ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg _) (by positivity)

private theorem d5Series_summable (d r : ℤ) (g : SchwartzMap ℝ ℂ)
    (a b:ℕ) (p:ℝ×ℝ) : Summable (fun k:ℤ=>‖d5SeriesTerm d r g a b k p‖) := by
  obtain ⟨C,hC,h⟩:=d5SeriesTerm_bound d r g a b |p.2| (abs_nonneg _)
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>h k p le_rfl)
    (d5InvQuadratic_summable.mul_left C)

private def d5AxisSeriesFDeriv (d r : ℤ) (g : SchwartzMap ℝ ℂ)
    (a b : ℕ) (k : ℤ) (p : ℝ×ℝ) : (ℝ×ℝ)→L[ℝ]ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (d5SeriesTerm d r g (a+1) b k p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d5SeriesTerm d r g a (b+1) k p)

private theorem d5SeriesTerm_hasFDerivAt (d r : ℤ) (g : SchwartzMap ℝ ℂ)
    (a b:ℕ) (k:ℤ) (p:ℝ×ℝ) :
    HasFDerivAt (d5SeriesTerm d r g a b k) (d5AxisSeriesFDeriv d r g a b k p) p := by
  have h1 := (d5AxisPhase_deriv (-(r+k*d)) p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 := ((d5SchwartzDN g b).hasDerivAt (p.2+(k:ℝ))).hasFDerivAt.comp p
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add_const (k:ℝ))
  have he := (h1.mul h2).const_mul (d5SeriesOmega d r k^a)
  convert he using 1
  · funext q
    simp only [d5SeriesTerm,Function.comp_apply,Pi.mul_apply,ContinuousLinearMap.coe_snd',mul_assoc]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [d5AxisSeriesFDeriv,d5SeriesTerm,_root_.add_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',d5SchwartzDN,
      SchwartzMap.derivCLM_apply,_root_.smul_apply,Complex.real_smul,
      smul_eq_mul,Function.comp_apply,d5SeriesOmega,pow_succ,Int.cast_neg,neg_mul,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring

private theorem d5SeriesFDeriv_norm_le (d r : ℤ) (g : SchwartzMap ℝ ℂ)
    (a b:ℕ) (k:ℤ) (p:ℝ×ℝ) :
    ‖d5AxisSeriesFDeriv d r g a b k p‖≤
      ‖d5SeriesTerm d r g (a+1) b k p‖+‖d5SeriesTerm d r g a (b+1) k p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [d5AxisSeriesFDeriv,_root_.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
  calc
    _ ≤ ‖v.1‖*‖d5SeriesTerm d r g (a+1) b k p‖+
        ‖v.2‖*‖d5SeriesTerm d r g a (b+1) k p‖ := by
      simpa only [norm_smul] using norm_add_le (v.1 • d5SeriesTerm d r g (a+1) b k p)
        (v.2 • d5SeriesTerm d r g a (b+1) k p)
    _ ≤ ‖v‖*‖d5SeriesTerm d r g (a+1) b k p‖+
        ‖v‖*‖d5SeriesTerm d r g a (b+1) k p‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _))
    _ = _ := by ring

/-- Differentiation of the reconstructed function uses local summability
on a true open strip, and gives the two actual termwise derivatives. -/
private theorem d5AxisSynth_hasFDerivAt (d r : ℤ) (g : SchwartzMap ℝ ℂ)
    (a b:ℕ) (p:ℝ×ℝ) :
    HasFDerivAt (d5AxisSynth d r g a b)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (d5AxisSynth d r g (a+1) b p)+
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d5AxisSynth d r g a (b+1) p)) p := by
  let R := 1+|p.2|
  let U := Metric.ball p 1
  obtain ⟨C1,hC1,h1⟩:=d5SeriesTerm_bound d r g (a+1) b R (by positivity)
  obtain ⟨C2,hC2,h2⟩:=d5SeriesTerm_bound d r g a (b+1) R (by positivity)
  have hbound (k:ℤ) (q:ℝ×ℝ) (hq:q∈U) :
      ‖d5AxisSeriesFDeriv d r g a b k q‖≤(C1+C2)*((1+|(k:ℝ)|)^2)⁻¹ := by
    have hqy : |q.2|≤R := by
      have h := norm_snd_le (q-p)
      have h' := Metric.mem_ball.mp hq
      rw [dist_eq_norm] at h'
      have ht := abs_add_le (q.2-p.2) p.2
      rw [sub_add_cancel] at ht
      simp only [Prod.snd_sub,Real.norm_eq_abs] at h
      dsimp [R]; linarith
    calc
      _ ≤ _ := d5SeriesFDeriv_norm_le _ _ _ _ _ _ _
      _ ≤ C1*((1+|(k:ℝ)|)^2)⁻¹+C2*((1+|(k:ℝ)|)^2)⁻¹ :=
        add_le_add (h1 k q hqy) (h2 k q hqy)
      _ = _ := by ring
  have hDsum : Summable (d5AxisSeriesFDeriv d r g a b · p) :=
    .of_norm_bounded (d5InvQuadratic_summable.mul_left (C1+C2))
      (fun k=>hbound k p (Metric.mem_ball_self zero_lt_one))
  have hD := hasFDerivAt_tsum_of_isPreconnected
    (x₀:=p) (s:=U) (d5InvQuadratic_summable.mul_left (C1+C2))
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun k q _=>d5SeriesTerm_hasFDerivAt d r g a b k q) hbound
    (Metric.mem_ball_self zero_lt_one) (d5Series_summable d r g a b p).of_norm
    (Metric.mem_ball_self zero_lt_one)
  have heq : (fun y=>∑' k:ℤ,d5SeriesTerm d r g a b k y)=d5AxisSynth d r g a b := rfl
  rw [heq] at hD
  convert hD using 1
  apply ContinuousLinearMap.ext
  intro v
  have hleft := (d5Series_summable d r g (a+1) b p).of_norm
  have hright := (d5Series_summable d r g a (b+1) p).of_norm
  rw [show (∑' k:ℤ,d5AxisSeriesFDeriv d r g a b k p) v =
    ∑' k:ℤ,d5AxisSeriesFDeriv d r g a b k p v from
      (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hDsum]
  simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',d5AxisSeriesFDeriv,d5AxisSynth]
  rw [Summable.tsum_add (hleft.const_smul v.1) (hright.const_smul v.2),
    hleft.tsum_const_smul v.1,hright.tsum_const_smul v.2]

private theorem d5AxisSynth_smooth (d r : ℤ) (g : SchwartzMap ℝ ℂ) (a b : ℕ) :
    ContDiff ℝ ∞ (d5AxisSynth d r g a b) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing a b with
  | zero =>
    change ContDiff ℝ 0 (d5AxisSynth d r g a b)
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun p=>(d5AxisSynth_hasFDerivAt d r g a b p).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p=>(d5AxisSynth_hasFDerivAt d r g a b p).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (d5AxisSynth d r g a b)=fun p=>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (d5AxisSynth d r g (a+1) b p)+
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d5AxisSynth d r g a (b+1) p)
       from funext fun p=>(d5AxisSynth_hasFDerivAt d r g a b p).fderiv]
    exact (((ContinuousLinearMap.smulRightL ℝ (ℝ×ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp (ih (a+1) b)).add
      ((ContinuousLinearMap.smulRightL ℝ (ℝ×ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp (ih a (b+1))))

private theorem d5AxisSynth_dx (d r : ℤ) (g : SchwartzMap ℝ ℂ) (a b : ℕ) (p:ℝ×ℝ) :
    d5AxisDx (d5AxisSynth d r g a b) p=d5AxisSynth d r g (a+1) b p := by
  rw [d5AxisDx,(d5AxisSynth_hasFDerivAt d r g a b p).fderiv]
  simp

private theorem d5AxisSynth_dy (d r : ℤ) (g : SchwartzMap ℝ ℂ) (a b : ℕ) (p:ℝ×ℝ) :
    d5AxisDy (d5AxisSynth d r g a b) p=d5AxisSynth d r g a (b+1) p := by
  rw [d5AxisDy,(d5AxisSynth_hasFDerivAt d r g a b p).fderiv]
  simp

/-- The reconstructed residue orbit has exact degree-d unitary automorphy.
The y period is the integer reindexing k↦k+1, not a truncated sum. -/
private theorem d5AxisSynth_automorphy (d r : ℤ) (g : SchwartzMap ℝ ℂ) :
    d5AxisAutomorphy d (d5AxisSynth d r g 0 0) := by
  have hphase (n:ℤ) (x:ℝ) :
      d5AxisPhase n (x+1)=d5AxisPhase n x := by
    unfold d5AxisPhase
    push_cast
    rw [mul_add,Complex.exp_add]
    change _*d5AxisPhase n 1=_
    rw [d5AxisPhase_one,mul_one]
  constructor
  · intro x y
    unfold d5AxisSynth
    apply tsum_congr
    intro k
    simp only [d5SeriesTerm,pow_zero,one_mul,hphase]
  · intro x y
    change (∑' k:ℤ,d5SeriesTerm d r g 0 0 k (x,y+1))=
      d5AxisPhase d x*(∑' k:ℤ,d5SeriesTerm d r g 0 0 k (x,y))
    rw [←(Equiv.addRight (1:ℤ)).tsum_eq (fun k=>d5SeriesTerm d r g 0 0 k (x,y))]
    rw [←tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [d5SeriesTerm,pow_zero,one_mul,d5SchwartzDN]
    change d5AxisPhase (-(r+k*d)) x*g (y+1+(k:ℝ))=
      d5AxisPhase d x*(d5AxisPhase (-(r+(k+1)*d)) x*g (y+((k+1:ℤ):ℝ)))
    rw [show y+1+(k:ℝ)=y+((k+1:ℤ):ℝ) by push_cast; ring,
      ←mul_assoc,d5AxisPhase_add,show d+(-(r+(k+1)*d))=-(r+k*d) by ring]

end ThetaAxisSchwartzSynthesis


section ThetaPositiveAxisExactness

open MeasureTheory Function

private theorem d5AxisCoeff_summable {d:ℤ} {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy d f) (y:ℝ) :
    Summable (fun n:ℤ=>‖d5AxisCoeff f n y‖) := by
  let k:ℤ := ⌊y⌋
  let u:ℝ := y-(k:ℝ)
  have hu: u∈Set.Icc (0:ℝ) 1 := by
    dsimp [u,k]; constructor
    · exact sub_nonneg.mpr (Int.floor_le y)
    · change y-(⌊y⌋:ℝ)≤1; linarith [Int.lt_floor_add_one y]
  obtain ⟨C,hC,h⟩:=d5AxisCoeff_rapid hf ha.1 2
  have hs : Summable (fun n:ℤ=>‖d5AxisCoeff f n u‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>by
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      simpa [mul_comm] using h n u hu) (d5InvQuadratic_summable.mul_left C)
  have heq (n:ℤ) : d5AxisCoeff f n y=d5AxisCoeff f (n+k*d) u := by
    have he := d5AxisCoeff_shift_int ha n k u
    rwa [show u+(k:ℝ)=y by dsimp [u]; ring] at he
  simp_rw [heq]
  exact (Equiv.addRight (k*d)).summable_iff.mpr hs

/-- Pointwise Fourier inversion for the genuine smooth theta representative
on each real circle, using Mathlib's classical Fourier theorem. -/
private theorem d5Axis_fourier_reconstruct {d:ℤ} {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy d f) (x y:ℝ) :
    f (x,y)=∑' n:ℤ,d5AxisPhase (-n) x*d5AxisCoeff f n y := by
  let hper : Periodic (fun x:ℝ=>f (x,y)) 1 := fun x=>ha.1 x y
  let F : C(UnitAddCircle,ℂ) := ⟨hper.lift,continuous_coinduced_dom.mpr
    (hf.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let _ : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  have hc (n:ℤ) : fourierCoeff F n=d5AxisCoeff f n y := by
    rw [fourierCoeff_eq_intervalIntegral F n 0]
    simp only [one_div,inv_one,one_smul,zero_add]
    unfold d5AxisCoeff
    apply intervalIntegral.integral_congr
    intro v hv
    change fourier (-n) (v:UnitAddCircle)*f (v,y)=d5AxisPhase n v*f (v,y)
    rw [fourier_coe_apply,d5AxisPhase]
    push_cast
    ring_nf
  have hs : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F=(fun n=>d5AxisCoeff f n y) from funext hc]
    exact (d5AxisCoeff_summable hf ha y).of_norm
  have he := (has_pointwise_sum_fourier_series_of_summable hs (x:UnitAddCircle)).tsum_eq
  change (∑' n:ℤ,fourierCoeff F n • fourier n (x:UnitAddCircle))=f (x,y) at he
  rw [←he]
  apply tsum_congr
  intro n
  rw [hc,smul_eq_mul,fourier_coe_apply,d5AxisPhase]
  push_cast
  ring_nf

/-- The shifted oscillator is surjective in the same Schwartz class,
by the genuine translated Gaussian primitive. -/
private theorem d5ShiftOscillator_surj (d:ℤ) (hd:0<d) (r:ℤ) (f:SchwartzMap ℝ ℂ) :
    ∃ g:SchwartzMap ℝ ℂ,∀ x,deriv g x+
      (2*Real.pi*((r:ℝ)+(d:ℝ)*x)) • g x=f x := by
  let τ:ℝ := (r:ℝ)/(d:ℝ)
  let F := SchwartzMap.compSubConstCLM ℂ τ f
  have hD:0<(d:ℝ) := by exact_mod_cast hd
  obtain ⟨v,hv⟩:=d5Oscillator_schwartz_surjective (a:=Real.pi*(d:ℝ)) (by positivity) F
  let g := SchwartzMap.compSubConstCLM ℂ (-τ) v
  refine ⟨g,fun x=>?_⟩
  have hg (x:ℝ) : g x=v (x+τ) := by simp [g,SchwartzMap.compSubConstCLM_apply,sub_eq_add_neg]
  have hg' : deriv g x=deriv v (x+τ) := by
    rw [show (g:ℝ→ℂ)=(fun y=>v (y+τ)) from funext hg]
    have h := (v.hasDerivAt (x+τ)).scomp x ((hasDerivAt_id x).add_const τ)
    simpa [Function.comp_def] using h.deriv
  rw [hg',hg]
  have h := hv (x+τ)
  rw [show F (x+τ)=f x by simp [F,SchwartzMap.compSubConstCLM_apply]] at h
  have he : 2*(Real.pi*(d:ℝ))*(x+τ)=2*Real.pi*((r:ℝ)+(d:ℝ)*x) := by
    dsimp [τ]
    field_simp
    ring
  rw [he] at h
  exact h

/-- After solving the unfolded scalar equations, the actual Dolbeault
derivative of the reconstructed residue orbit is its original Fourier
residue orbit. No denominator or convergence hypothesis is omitted. -/
private theorem d5AxisSynth_solve (d r : ℤ) (f : ℝ×ℝ→ℂ) (g h : SchwartzMap ℝ ℂ)
    (ha:d5AxisAutomorphy d f)
    (hh:∀ x,h x=d5AxisCoeff f r x)
    (hg:∀ x,deriv g x+(2*Real.pi*((r:ℝ)+(d:ℝ)*x)) • g x=h x)
    (p:ℝ×ℝ) :
    d5AxisDolbeault d (d5AxisSynth d r g 0 0) p =
      ∑' k:ℤ,d5AxisPhase (-(r+k*d)) p.1*d5AxisCoeff f (r+k*d) p.2 := by
  rw [d5AxisDolbeault,d5AxisSynth_dy,d5AxisSynth_dx]
  let c:ℂ := 2*(Real.pi:ℂ)*(d:ℂ)*(p.2:ℂ)
  change d5AxisSynth d r g 0 1 p-Complex.I*d5AxisSynth d r g 1 0 p+
    c*d5AxisSynth d r g 0 0 p=_
  unfold d5AxisSynth
  have hsY := (d5Series_summable d r g 0 1 p).of_norm
  have hsX := (d5Series_summable d r g 1 0 p).of_norm
  have hs0 := (d5Series_summable d r g 0 0 p).of_norm
  rw [←tsum_mul_left,←tsum_mul_left,←Summable.tsum_sub hsY (hsX.mul_left Complex.I),
    ←Summable.tsum_add (hsY.sub (hsX.mul_left Complex.I)) (hs0.mul_left c)]
  apply tsum_congr
  intro k
  have he := hg (p.2+(k:ℝ))
  rw [hh,d5AxisCoeff_shift_int ha] at he
  simp only [d5SeriesTerm,d5SchwartzDN,SchwartzMap.derivCLM_apply,pow_zero,pow_one,one_mul]
  rw [←he]
  simp only [Complex.real_smul,c,d5SeriesOmega]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem d5AxisDolbeault_sum {I:Type*} (d:ℤ) (s:Finset I)
    (f:I→ℝ×ℝ→ℂ) (hf:∀ i∈s,ContDiff ℝ ∞ (f i)) (p:ℝ×ℝ) :
    d5AxisDolbeault d (fun x=>∑ i∈s,f i x) p =
      ∑ i∈s,d5AxisDolbeault d (f i) p := by
  have hD (v:ℝ×ℝ) : fderiv ℝ (fun x=>∑ i∈s,f i x) p v =
      ∑ i∈s,fderiv ℝ (f i) p v := by
    have hD (i:I) (hi:i∈s) : HasFDerivAt (f i) (fderiv ℝ (f i) p) p :=
      ((hf i hi).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hh := (HasFDerivAt.sum (u:=s) hD).fderiv
    rw [show (fun x=>∑ i∈s,f i x)=∑ i∈s,f i from funext fun x=>by simp]
    rw [hh,_root_.sum_apply]
  unfold d5AxisDolbeault d5AxisDx d5AxisDy
  rw [hD,hD,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]

/-- Positive degree scalar Dolbeault exactness on the true square
elliptic curve automorphy class. The quotient proof is the finite residue
decomposition of the full Fourier series and a Schwartz solution on
each orbit. -/
private theorem d5PositiveAxis_exact (d:ℤ) (hd:0<d) (f:ℝ×ℝ→ℂ)
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy d f) :
    ∃ u:ℝ×ℝ→ℂ,ContDiff ℝ ∞ u ∧ d5AxisAutomorphy d u ∧
      d5AxisDolbeault d u=f := by
  let _ : NeZero d.toNat := ⟨by omega⟩
  have hH (r:Fin d.toNat) := d5AxisCoeff_unwrapped hd hf ha (r.val:ℤ)
  choose h hh using hH
  have hG (r:Fin d.toNat) := d5ShiftOscillator_surj d hd (r.val:ℤ) (h r)
  choose g hg using hG
  let u (p:ℝ×ℝ) := ∑ r:Fin d.toNat,d5AxisSynth d (r.val:ℤ) (g r) 0 0 p
  refine ⟨u,ContDiff.sum (fun r _=>d5AxisSynth_smooth _ _ _ _ _),?_,?_⟩
  · constructor
    · intro x y
      unfold u
      apply Finset.sum_congr rfl
      intro r hr
      exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).1 x y
    · intro x y
      unfold u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).2 x y
  · funext p
    unfold u
    rw [d5AxisDolbeault_sum d Finset.univ _ (fun r _=>d5AxisSynth_smooth _ _ _ _ _)]
    simp_rw [d5AxisSynth_solve d _ f _ _ ha (hh _) (hg _)]
    rw [d5Axis_fourier_reconstruct hf ha p.1 p.2]
    let F (n:ℤ) := d5AxisPhase (-n) p.1*d5AxisCoeff f n p.2
    have hFS : Summable F := by
      apply Summable.of_norm
      simpa only [F,norm_mul,d5AxisPhase_norm,one_mul] using d5AxisCoeff_summable hf ha p.2
    have hdn : (d.toNat:ℤ)=d := Int.toNat_of_nonneg hd.le
    let e := (Int.divModEquiv d.toNat).symm
    have he (p:ℤ×Fin d.toNat) : e p=(p.2.val:ℤ)+p.1*d := by
      simp [e,Int.divModEquiv_symm_apply,hdn,add_comm]
    calc
      _ = ∑ r:Fin d.toNat,∑' k:ℤ,F ((r.val:ℤ)+k*d) := rfl
      _ = ∑' q:Fin d.toNat×ℤ,F ((q.1.val:ℤ)+q.2*d) := by
        have hE' : Summable (F∘(Equiv.prodComm (Fin d.toNat) ℤ).trans e) :=
          ((Equiv.prodComm (Fin d.toNat) ℤ).trans e).summable_iff.mpr hFS
        have hS : Summable (fun q:Fin d.toNat×ℤ=>F ((q.1.val:ℤ)+q.2*d)) := by
          simpa [Function.comp_def,he] using hE'
        rw [hS.tsum_prod,tsum_fintype]
      _ = ∑' q:Fin d.toNat×ℤ,F (((Equiv.prodComm (Fin d.toNat) ℤ).trans e) q) := by
        apply tsum_congr
        intro q
        rw [Equiv.trans_apply,he]; rfl
      _ = ∑' n:ℤ,F n := ((Equiv.prodComm (Fin d.toNat) ℤ).trans e).tsum_eq F

end ThetaPositiveAxisExactness


section NormalRectangleResidue

open MeasureTheory intervalIntegral

/-- The positively oriented boundary integral, in the four actual
real-coordinate interval integrals of the Cauchy--Goursat theorem. -/
private def d5RectIntegral (a b c d : ℝ) (f : ℂ→ℂ) : ℂ :=
  (∫ x in a..b,f ((x:ℂ)+(c:ℂ)*Complex.I)) -
  (∫ x in a..b,f ((x:ℂ)+(d:ℂ)*Complex.I)) +
  Complex.I*(∫ y in c..d,f ((b:ℂ)+(y:ℂ)*Complex.I)) -
  Complex.I*(∫ y in c..d,f ((a:ℂ)+(y:ℂ)*Complex.I))

private theorem d5LogNeg_upper {z:ℂ} (hz:0<z.im) :
    Complex.log (-z)=Complex.log z-(Real.pi:ℂ)*Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re,Complex.mul_re]
  · simp [Complex.log_im,Complex.mul_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

private theorem d5LogNeg_lower {z:ℂ} (hz:z.im<0) :
    Complex.log (-z)=Complex.log z+(Real.pi:ℂ)*Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re,Complex.mul_re]
  · simp [Complex.log_im,Complex.mul_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- Integrating the principal logarithm derivative along a segment on
its actual slit domain. -/
private theorem d5Segment_log (A B : ℂ) (a b : ℝ)
    (h:∀ x∈uIcc a b,A+(x:ℂ)*B∈Complex.slitPlane) :
    (∫ x in a..b,B*(A+(x:ℂ)*B)⁻¹) =
      Complex.log (A+(b:ℂ)*B)-Complex.log (A+(a:ℂ)*B) := by
  have hD (x:ℝ) (hx:x∈uIcc a b) :
      HasDerivAt (fun y:ℝ=>Complex.log (A+(y:ℂ)*B)) (B*(A+(x:ℂ)*B)⁻¹) x := by
    have hlin : HasDerivAt (fun y:ℝ=>A+(y:ℂ)*B) B x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const B).const_add A
    have hd := ((Complex.hasDerivAt_log (h x hx)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
    convert hd using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
  have hC : ContinuousOn (fun x:ℝ=>B*(A+(x:ℂ)*B)⁻¹) (uIcc a b) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀
    · fun_prop
    · intro x hx
      exact fun he=>Complex.zero_notMem_slitPlane (he ▸ h x hx)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hD hC.intervalIntegrable

/-- The simple pole contributes exactly 2πi on the actual rectangle.
The left edge uses log(-z), so the two endpoint branch jumps are
accounted for explicitly rather than silently assuming a winding number. -/
private theorem d5Rect_inv (a b c d:ℝ) (p:ℂ)
    (ha:a<p.re) (hb:p.re<b) (hc:c<p.im) (hd:p.im<d) :
    d5RectIntegral a b c d (fun z=>(z-p)⁻¹)=2*(Real.pi:ℂ)*Complex.I := by
  let A := (-(p:ℂ)+(c:ℂ)*Complex.I)
  let B := (-(p:ℂ)+(d:ℂ)*Complex.I)
  let C := ((b:ℂ)-p)
  let D := (p-(a:ℂ))
  have hA (x:ℝ) (_:x∈uIcc a b) : A+(x:ℂ)*1∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp [A,Complex.mul_im]; linarith
  have hB (x:ℝ) (_:x∈uIcc a b) : B+(x:ℂ)*1∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp [B,Complex.mul_im]; linarith
  have hC (y:ℝ) (_:y∈uIcc c d) : C+(y:ℂ)*Complex.I∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp [C,Complex.mul_re]; linarith
  have hD (y:ℝ) (_:y∈uIcc c d) : D+(y:ℂ)*(-Complex.I)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp [D,Complex.mul_re]; linarith
  have hbot := d5Segment_log A 1 a b hA
  have htop := d5Segment_log B 1 a b hB
  have hr := d5Segment_log C Complex.I c d hC
  have hl := d5Segment_log D (-Complex.I) c d hD
  have hAform (x:ℝ) : A+(x:ℂ)*1=(x:ℂ)+(c:ℂ)*Complex.I-p := by dsimp [A]; ring
  have hBform (x:ℝ) : B+(x:ℂ)*1=(x:ℂ)+(d:ℂ)*Complex.I-p := by dsimp [B]; ring
  have hCform (y:ℝ) : C+(y:ℂ)*Complex.I=(b:ℂ)+(y:ℂ)*Complex.I-p := by dsimp [C]; ring
  have hDform (y:ℝ) : D+(y:ℂ)*(-Complex.I)=-((a:ℂ)+(y:ℂ)*Complex.I-p) := by dsimp [D]; ring
  simp only [hAform,one_mul] at hbot
  simp only [hBform,one_mul] at htop
  simp only [hCform,intervalIntegral.integral_const_mul] at hr
  have hl' : Complex.I*(∫ y in c..d,((a:ℂ)+(y:ℂ)*Complex.I-p)⁻¹) =
      Complex.log (-((a:ℂ)+(d:ℂ)*Complex.I-p))-
        Complex.log (-((a:ℂ)+(c:ℂ)*Complex.I-p)) := by
    rw [←intervalIntegral.integral_const_mul]
    convert hl using 1
    · apply intervalIntegral.integral_congr
      intro y hy
      change _=(-Complex.I)*(D+(y:ℂ)*(-Complex.I))⁻¹
      rw [hDform,inv_neg,neg_mul,mul_neg,neg_neg]
    · rw [hDform,hDform]
  unfold d5RectIntegral
  rw [hbot,htop,hr,hl']
  have hu : 0<((a:ℂ)+(d:ℂ)*Complex.I-p).im := by simp [Complex.mul_im]; linarith
  have hLo : ((a:ℂ)+(c:ℂ)*Complex.I-p).im<0 := by simp [Complex.mul_im]; linarith
  rw [d5LogNeg_upper hu,d5LogNeg_lower hLo]
  ring

/-- A double pole contributes zero, because its true antiderivative is
single-valued on each edge (all endpoints telescope). -/
private theorem d5Rect_doublePole (a b c d:ℝ) (p:ℂ)
    (ha:a<p.re) (hb:p.re<b) (hc:c<p.im) (hd:p.im<d) :
    d5RectIntegral a b c d (fun z=>(z-p)⁻¹^2)=0 := by
  have hsegment (A B : ℂ) (u v:ℝ)
      (hn:∀ t∈uIcc u v,A+(t:ℂ)*B≠0) :
      (∫ t in u..v,B*(A+(t:ℂ)*B)⁻¹^2)=
       -(A+(v:ℂ)*B)⁻¹+(A+(u:ℂ)*B)⁻¹ := by
    have hD (t:ℝ) (ht:t∈uIcc u v) :
        HasDerivAt (fun x:ℝ=>-(A+(x:ℂ)*B)⁻¹) (B*(A+(t:ℂ)*B)⁻¹^2) t := by
      have hl : HasDerivAt (fun x:ℝ=>A+(x:ℂ)*B) B t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const B).const_add A
      have hh := ((hasDerivAt_inv (hn t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hl
      convert hh.neg using 1
      · rfl
      · simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,inv_pow]
    have hC : ContinuousOn (fun t:ℝ=>B*(A+(t:ℂ)*B)⁻¹^2) (uIcc u v) := by
      apply continuousOn_const.mul
      exact (ContinuousOn.inv₀ (by fun_prop) hn).pow _
    simpa [sub_eq_add_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hD hC.intervalIntegrable
  have hb' := hsegment (-(p:ℂ)+(c:ℂ)*Complex.I) 1 a b
    (fun t _ hz=>by have h:=congrArg Complex.im hz; simp [Complex.mul_im] at h; linarith)
  have ht' := hsegment (-(p:ℂ)+(d:ℂ)*Complex.I) 1 a b
    (fun t _ hz=>by have h:=congrArg Complex.im hz; simp [Complex.mul_im] at h; linarith)
  have hr' := hsegment ((b:ℂ)-p) Complex.I c d
    (fun t _ hz=>by have h:=congrArg Complex.re hz; simp [Complex.mul_re] at h; linarith)
  have hl' := hsegment ((a:ℂ)-p) Complex.I c d
    (fun t _ hz=>by have h:=congrArg Complex.re hz; simp [Complex.mul_re] at h; linarith)
  have hbform (t:ℝ) : -(p:ℂ)+(c:ℂ)*Complex.I+(t:ℂ)*1=(t:ℂ)+(c:ℂ)*Complex.I-p := by ring
  have htform (t:ℝ) : -(p:ℂ)+(d:ℂ)*Complex.I+(t:ℂ)*1=(t:ℂ)+(d:ℂ)*Complex.I-p := by ring
  have hrform (t:ℝ) : (b:ℂ)-p+(t:ℂ)*Complex.I=(b:ℂ)+(t:ℂ)*Complex.I-p := by ring
  have hlform (t:ℝ) : (a:ℂ)-p+(t:ℂ)*Complex.I=(a:ℂ)+(t:ℂ)*Complex.I-p := by ring
  simp only [hbform,one_mul] at hb'
  simp only [htform,one_mul] at ht'
  simp only [hrform,intervalIntegral.integral_const_mul] at hr'
  simp only [hlform,intervalIntegral.integral_const_mul] at hl'
  unfold d5RectIntegral
  rw [hb',ht',hr',hl']
  ring

/-- A square elliptic quasiperiodic section has boundary integral equal to
minus its imaginary-period jump plus i times its real-period jump.
The functions are evaluated only on the true boundary. -/
private theorem d5Rect_quasiperiod (f:ℂ→ℂ) (a c:ℝ) (C D:ℂ)
    (h₁:∀ z,f (z+1)=f z+C) (hᵢ:∀ z,f (z+Complex.I)=f z+D)
    (hbot:ContinuousOn (fun x:ℝ=>f ((x:ℂ)+(c:ℂ)*Complex.I)) (uIcc a (a+1)))
    (hleft:ContinuousOn (fun y:ℝ=>f ((a:ℂ)+(y:ℂ)*Complex.I)) (uIcc c (c+1))) :
    d5RectIntegral a (a+1) c (c+1) f=-D+Complex.I*C := by
  have htop (x:ℝ) : f ((x:ℂ)+((c+1:ℝ):ℂ)*Complex.I)=
      f ((x:ℂ)+(c:ℂ)*Complex.I)+D := by
    rw [show (x:ℂ)+((c+1:ℝ):ℂ)*Complex.I=((x:ℂ)+(c:ℂ)*Complex.I)+Complex.I by push_cast; ring,hᵢ]
  have hright (y:ℝ) : f (((a+1:ℝ):ℂ)+(y:ℂ)*Complex.I)=
      f ((a:ℂ)+(y:ℂ)*Complex.I)+C := by
    rw [show (((a+1:ℝ):ℂ)+(y:ℂ)*Complex.I)=((a:ℂ)+(y:ℂ)*Complex.I)+1 by push_cast; ring,h₁]
  unfold d5RectIntegral
  simp_rw [htop,hright]
  rw [intervalIntegral.integral_add hbot.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_add hleft.intervalIntegrable intervalIntegrable_const]
  simp [intervalIntegral.integral_const]
  ring

end NormalRectangleResidue


section NormalRectanglePrincipalParts

open MeasureTheory intervalIntegral

private def d5RectContinuous (a b c d:ℝ) (f:ℂ→ℂ) : Prop :=
  ContinuousOn (fun x:ℝ=>f ((x:ℂ)+(c:ℂ)*Complex.I)) (uIcc a b) ∧
  ContinuousOn (fun x:ℝ=>f ((x:ℂ)+(d:ℂ)*Complex.I)) (uIcc a b) ∧
  ContinuousOn (fun y:ℝ=>f ((b:ℂ)+(y:ℂ)*Complex.I)) (uIcc c d) ∧
  ContinuousOn (fun y:ℝ=>f ((a:ℂ)+(y:ℂ)*Complex.I)) (uIcc c d)

private theorem d5RectCont_add {a b c d:ℝ} {f g:ℂ→ℂ}
    (hf:d5RectContinuous a b c d f) (hg:d5RectContinuous a b c d g) :
    d5RectContinuous a b c d (fun z=>f z+g z) :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.1.add hg.2.2.1,hf.2.2.2.add hg.2.2.2⟩

private theorem d5RectCont_const_mul {a b c d:ℝ} {f:ℂ→ℂ} (x:ℂ)
    (hf:d5RectContinuous a b c d f) : d5RectContinuous a b c d (fun z=>x*f z) :=
  ⟨continuousOn_const.mul hf.1,continuousOn_const.mul hf.2.1,
   continuousOn_const.mul hf.2.2.1,continuousOn_const.mul hf.2.2.2⟩

private theorem d5RectCont_pow {a b c d:ℝ} {f:ℂ→ℂ} (n:ℕ)
    (hf:d5RectContinuous a b c d f) : d5RectContinuous a b c d (fun z=>f z^n) :=
  ⟨hf.1.pow n,hf.2.1.pow n,hf.2.2.1.pow n,hf.2.2.2.pow n⟩

private theorem d5Rect_add {a b c d:ℝ} {f g:ℂ→ℂ}
    (hf:d5RectContinuous a b c d f) (hg:d5RectContinuous a b c d g) :
    d5RectIntegral a b c d (fun z=>f z+g z)=d5RectIntegral a b c d f+d5RectIntegral a b c d g := by
  unfold d5RectIntegral
  rw [intervalIntegral.integral_add hf.1.intervalIntegrable hg.1.intervalIntegrable,
    intervalIntegral.integral_add hf.2.1.intervalIntegrable hg.2.1.intervalIntegrable,
    intervalIntegral.integral_add hf.2.2.1.intervalIntegrable hg.2.2.1.intervalIntegrable,
    intervalIntegral.integral_add hf.2.2.2.intervalIntegrable hg.2.2.2.intervalIntegrable]
  ring

private theorem d5Rect_mul {a b c d:ℝ} (s:ℂ) (f:ℂ→ℂ) :
    d5RectIntegral a b c d (fun z=>s*f z)=s*d5RectIntegral a b c d f := by
  unfold d5RectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

private theorem d5RectCont_sum {a b c d:ℝ} {I:Type*} (s:Finset I) (f:I→ℂ→ℂ)
    (hf:∀ i∈s,d5RectContinuous a b c d (f i)) :
    d5RectContinuous a b c d (fun z=>∑ i∈s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuousOn_const,continuousOn_const,continuousOn_const,continuousOn_const⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact d5RectCont_add (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

private theorem d5Rect_sum {a b c d:ℝ} {I:Type*} (s:Finset I) (f:I→ℂ→ℂ)
    (hf:∀ i∈s,d5RectContinuous a b c d (f i)) :
    d5RectIntegral a b c d (fun z=>∑ i∈s,f i z)=∑ i∈s,d5RectIntegral a b c d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d5RectIntegral]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs (j:I) (hj:j∈s) := hf j (Finset.mem_insert_of_mem hj)
    rw [d5Rect_add (hf i (Finset.mem_insert_self i s)) (d5RectCont_sum s f hs),ih hs]

private theorem d5RectCont_inv (a b c d:ℝ) (p:ℂ) (ha:a<p.re) (hb:p.re<b)
    (hc:c<p.im) (hd:p.im<d) :
    d5RectContinuous a b c d (fun z=>(z-p)⁻¹) := by
  unfold d5RectContinuous
  refine ⟨ContinuousOn.inv₀ (by fun_prop) ?_,ContinuousOn.inv₀ (by fun_prop) ?_,
    ContinuousOn.inv₀ (by fun_prop) ?_,ContinuousOn.inv₀ (by fun_prop) ?_⟩
  · intro x hx h
    have h':=congrArg Complex.im h
    simp [Complex.mul_im] at h'; linarith
  · intro x hx h
    have h':=congrArg Complex.im h
    simp [Complex.mul_im] at h'; linarith
  · intro y hy h
    have h':=congrArg Complex.re h
    simp [Complex.mul_re] at h'; linarith
  · intro y hy h
    have h':=congrArg Complex.re h
    simp [Complex.mul_re] at h'; linarith

private theorem d5Rect_congr {a b c d:ℝ} {f g:ℂ→ℂ}
    (h₁:∀ x∈uIcc a b,f ((x:ℂ)+(c:ℂ)*Complex.I)=g ((x:ℂ)+(c:ℂ)*Complex.I))
    (h₂:∀ x∈uIcc a b,f ((x:ℂ)+(d:ℂ)*Complex.I)=g ((x:ℂ)+(d:ℂ)*Complex.I))
    (h₃:∀ y∈uIcc c d,f ((b:ℂ)+(y:ℂ)*Complex.I)=g ((b:ℂ)+(y:ℂ)*Complex.I))
    (h₄:∀ y∈uIcc c d,f ((a:ℂ)+(y:ℂ)*Complex.I)=g ((a:ℂ)+(y:ℂ)*Complex.I)) :
    d5RectIntegral a b c d f=d5RectIntegral a b c d g := by
  unfold d5RectIntegral
  rw [intervalIntegral.integral_congr h₁,intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_congr h₃,intervalIntegral.integral_congr h₄]

/-- Subtraction of the actual Laurent principal parts supplies an honest
holomorphic function throughout the rectangle. Its boundary integral
vanishes, giving the exact finite residue theorem needed for the nodal
deformation. No contour theorem for meromorphic functions is assumed. -/
private theorem d5Rect_residue_sum {I:Type*} [Fintype I] (a b c d:ℝ)
    (hab:a<b) (hcd:c<d) (p:I→ℂ) (hp:Function.Injective p)
    (hInt:∀ i,a<(p i).re ∧ (p i).re<b ∧ c<(p i).im ∧ (p i).im<d)
    (f:ℂ→ℂ) (r s:I→ℂ) (g:I→ℂ→ℂ)
    (hDiff:∀ z∈Set.Icc a b×ℂ Set.Icc c d,z∉Set.range p→DifferentiableAt ℂ f z)
    (hg:∀ i,AnalyticAt ℂ (g i) (p i))
    (hLocal:∀ i,∀ᶠ z in 𝓝 (p i),z≠p i→f z=r i*(z-p i)⁻¹+s i*(z-p i)⁻¹^2+g i z) :
    d5RectIntegral a b c d f=2*(Real.pi:ℂ)*Complex.I*(∑ i,r i) := by
  classical
  let P (i:I) (z:ℂ) := r i*(z-p i)⁻¹+s i*(z-p i)⁻¹^2
  let Q (i:I) (z:ℂ) := g i z-∑ j∈Finset.univ.erase i,P j z
  let H (z:ℂ) := if h:z∈Set.range p then Q (Classical.choose h) z else f z-∑ j,P j z
  have hRangeClosed : IsClosed (Set.range p) := (Set.finite_range p).isClosed
  have hP (i:I) (z:ℂ) (hz:z≠p i) : AnalyticAt ℂ (P i) z := by
    have hInv : AnalyticAt ℂ (fun w:ℂ=>(w-p i)⁻¹) z :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz)
    exact (analyticAt_const.mul hInv).add (analyticAt_const.mul (hInv.pow _))
  have hHAtPole (i:I) : AnalyticAt ℂ H (p i) := by
    have hQ : AnalyticAt ℂ (Q i) (p i) := by
      exact (hg i).sub (Finset.analyticAt_fun_sum _ (fun j hj=>hP j _ (fun he=>
        (Finset.mem_erase.mp hj).1 (hp he).symm)))
    apply hQ.congr
    have hAvoid : ∀ᶠ z in 𝓝 (p i),∀ j∈Finset.univ.erase i,z≠p j := by
      rw [Filter.eventually_all_finset]
      intro j hj
      exact isOpen_compl_singleton.mem_nhds (fun he=>(Finset.mem_erase.mp hj).1 (hp he).symm)
    filter_upwards [hLocal i,hAvoid] with z hz havo
    by_cases he:z=p i
    · subst z
      have hm:p i∈Set.range p:=⟨i,rfl⟩
      dsimp only [H]
      rw [dite_eq_left hm]
      congr 1
      exact hp (Classical.choose_spec hm).symm
    · have hnr:z∉Set.range p := by
        rintro ⟨j,hj⟩
        by_cases hji:j=i
        · subst j; exact he hj.symm
        · exact havo j (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩) hj.symm
      dsimp only [H]
      rw [dite_eq_right hnr,hz he]
      dsimp only [Q]
      have hsum := Finset.sum_erase_add (Finset.univ:Finset I) (fun j=>P j z) (Finset.mem_univ i)
      rw [←hsum]
      dsimp [P]
      ring
  have hH : DifferentiableOn ℂ H (Set.Icc a b×ℂ Set.Icc c d) := by
    intro z hz
    by_cases hm:z∈Set.range p
    · obtain ⟨i,rfl⟩:=hm
      exact (hHAtPole i).differentiableAt.differentiableWithinAt
    · have hd' := (hDiff z hz hm).sub (DifferentiableAt.sum (u:=Finset.univ) fun i _=>
        (hP i z (fun he=>hm ⟨i,he.symm⟩)).differentiableAt)
      apply (hd'.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hRangeClosed.isOpen_compl.mem_nhds hm] with w hw
      dsimp only [H]
      rw [dite_eq_right hw]
      simp only [Pi.sub_apply,Finset.sum_apply]
  have hZero : d5RectIntegral a b c d H=0 := by
    have hh : DifferentiableOn ℂ H (uIcc a b×ℂ uIcc c d) := by
      rwa [uIcc_of_le hab.le,uIcc_of_le hcd.le]
    simpa only [d5RectIntegral,smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ⟨a,c⟩ ⟨b,d⟩ hh
  have hHC : d5RectContinuous a b c d H := by
    have hh := hH.continuousOn
    refine ⟨hh.comp (by fun_prop) ?_,hh.comp (by fun_prop) ?_,
      hh.comp (by fun_prop) ?_,hh.comp (by fun_prop) ?_⟩
    · intro x hx
      rw [uIcc_of_le hab.le] at hx
      exact ⟨by simpa [Complex.mul_re] using hx,by simp [Complex.mul_im,hcd.le]⟩
    · intro x hx
      rw [uIcc_of_le hab.le] at hx
      exact ⟨by simpa [Complex.mul_re] using hx,by simp [Complex.mul_im,hcd.le]⟩
    · intro y hy
      rw [uIcc_of_le hcd.le] at hy
      exact ⟨by simp [Complex.mul_re,hab.le],by simpa [Complex.mul_im] using hy⟩
    · intro y hy
      rw [uIcc_of_le hcd.le] at hy
      exact ⟨by simp [Complex.mul_re,hab.le],by simpa [Complex.mul_im] using hy⟩
  have hPC (i:I) : d5RectContinuous a b c d (P i) :=
    let h := d5RectCont_inv a b c d (p i) (hInt i).1 (hInt i).2.1 (hInt i).2.2.1 (hInt i).2.2.2
    d5RectCont_add (d5RectCont_const_mul (r i) h) (d5RectCont_const_mul (s i) (d5RectCont_pow 2 h))
  have heq (z:ℂ) (hz:z∉Set.range p) : f z=H z+∑ i,P i z := by
    dsimp only [H]
    rw [dite_eq_right hz]; abel
  have hrect : d5RectIntegral a b c d f=d5RectIntegral a b c d (fun z=>H z+∑ i,P i z) := by
    apply d5Rect_congr
    all_goals
      intro x hx
      apply heq
      rintro ⟨i,hi⟩
      first
      | have he := congrArg Complex.im hi; simp [Complex.mul_im] at he; linarith [(hInt i).2.2.1,(hInt i).2.2.2]
      | have he := congrArg Complex.re hi; simp [Complex.mul_re] at he; linarith [(hInt i).1,(hInt i).2.1]
  rw [hrect,d5Rect_add hHC (d5RectCont_sum Finset.univ P fun i _=>hPC i),
    hZero,zero_add,d5Rect_sum Finset.univ P (fun i _=>hPC i)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let h := d5RectCont_inv a b c d (p i) (hInt i).1 (hInt i).2.1 (hInt i).2.2.1 (hInt i).2.2.2
  rw [show P i=(fun z=>r i*(z-p i)⁻¹+s i*(z-p i)⁻¹^2) from rfl,
    d5Rect_add (d5RectCont_const_mul (r i) h) (d5RectCont_const_mul (s i) (d5RectCont_pow 2 h)),
    d5Rect_mul,d5Rect_mul,d5Rect_inv a b c d _ (hInt i).1 (hInt i).2.1 (hInt i).2.2.1 (hInt i).2.2.2,
    d5Rect_doublePole a b c d _ (hInt i).1 (hInt i).2.1 (hInt i).2.2.1 (hInt i).2.2.2]
  ring

end NormalRectanglePrincipalParts


section NativeJetCohomologyModule

open scoped Polynomial
open Polynomial

variable {R A B C D P:Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup P] [Module R P]

/-- An actual cycles modulo boundaries module, for any honest differential
pair. This is used both at the central parameter and on the third-order
Taylor complex. -/
private def d5Boundaries (f:A→ₗ[R]B) (g:B→ₗ[R]C)
    (hs:∀ v,g (f v)=0) : Submodule R (LinearMap.ker g) :=
  LinearMap.range (f.codRestrict (LinearMap.ker g) hs)

private abbrev d5CohomModule (f:A→ₗ[R]B) (g:B→ₗ[R]C)
    (hs:∀ v,g (f v)=0) := (LinearMap.ker g) ⧸ d5Boundaries f g hs

private theorem d5Cohom_mk_zero_iff (f:A→ₗ[R]B) (g:B→ₗ[R]C) (hs:∀ v,g (f v)=0)
    (z:LinearMap.ker g) :
    (Submodule.Quotient.mk z:d5CohomModule f g hs)=0 ↔ ∃ a:A,f a=z.val := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,Subtype.ext ha⟩

/-- The actual parameter shift preserves cycles by the differential
commutation proved on Taylor coefficients. -/
private def d5JetCycleShift (g0 g1 g2:B→ₗ[R]C) :
    LinearMap.ker (d5TripleDiff g0 g1 g2) →ₗ[R] LinearMap.ker (d5TripleDiff g0 g1 g2) :=
  ((d5TripleShift (R:=R)).comp (LinearMap.ker (d5TripleDiff g0 g1 g2)).subtype).codRestrict _
    (fun z=>by
      change d5TripleDiff g0 g1 g2 (d5TripleShift (R:=R) z.val)=0
      rw [d5TripleShift_comm,z.property,map_zero])

/-- Multiplication by the true infinitesimal parameter on cohomology,
obtained by descending the cochain shift through the actual boundaries. -/
private def d5JetCohomShift (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0) :
    Module.End R (d5CohomModule (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hs) := by
  let F:=d5TripleDiff f0 f1 f2
  let G:=d5TripleDiff g0 g1 g2
  let I:=d5Boundaries F G hs
  refine I.mapQ I (d5JetCycleShift g0 g1 g2) ?_
  intro z hz
  obtain ⟨v,hv⟩:=hz
  refine ⟨d5TripleShift (R:=R) v,Subtype.ext ?_⟩
  change F (d5TripleShift (R:=R) v)=d5TripleShift (R:=R) z.val
  rw [d5TripleShift_comm]
  exact congrArg (d5TripleShift (R:=R)) (congrArg Subtype.val hv)

private theorem d5JetCohomShift_mk (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0)
    (z:LinearMap.ker (d5TripleDiff g0 g1 g2)) :
    d5JetCohomShift f0 f1 f2 g0 g1 g2 hs (Submodule.Quotient.mk z)=
      Submodule.Quotient.mk (d5JetCycleShift g0 g1 g2 z) := rfl

private theorem d5JetCohomShift_cube (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0) :
    (d5JetCohomShift f0 f1 f2 g0 g1 g2 hs)^3=0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change d5JetCohomShift f0 f1 f2 g0 g1 g2 hs
    (d5JetCohomShift f0 f1 f2 g0 g1 g2 hs
      (d5JetCohomShift f0 f1 f2 g0 g1 g2 hs (Submodule.Quotient.mk z)))=0
  simp only [d5JetCohomShift_mk]
  have h : d5JetCycleShift g0 g1 g2 (d5JetCycleShift g0 g1 g2 (d5JetCycleShift g0 g1 g2 z))=0 := by
    apply Subtype.ext
    exact d5TripleShift_cube (R:=R) z.val
  rw [h]
  rfl

/-- Coefficients are the genuine polynomial quotient over the given
local coefficient ring, not a freely assumed flat deformation object. -/
private def d5CubicIdeal (R:Type*) [CommRing R] : Ideal R[X] := Ideal.span {((X:R[X])^3)}
private abbrev d5CubicRing (R:Type*) [CommRing R] := R[X]⧸d5CubicIdeal R
private def d5CubicParam (R:Type*) [CommRing R] : d5CubicRing R := Ideal.Quotient.mk (d5CubicIdeal R) X

private theorem d5CubicParam_cube (R:Type*) [CommRing R] : d5CubicParam R^3=0 := by
  unfold d5CubicParam
  rw [←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private def d5CubicEndHom {M:Type*} [AddCommGroup M] [Module R M]
    (T:Module.End R M) (hT:T^3=0) : d5CubicRing R→+*Module.End R M :=
  Ideal.Quotient.lift _ (Polynomial.aeval T).toRingHom (fun q hq=>by
    change q∈Ideal.span {((X:R[X])^3)} at hq
    rw [Ideal.mem_span_singleton] at hq
    obtain ⟨v,rfl⟩:=hq
    simp [map_mul,Polynomial.aeval_X_pow,hT])

private theorem d5CubicEndHom_param {M:Type*} [AddCommGroup M] [Module R M]
    (T:Module.End R M) (hT:T^3=0) :
    d5CubicEndHom T hT (d5CubicParam R)=T := by
  rw [d5CubicEndHom,d5CubicParam,Ideal.Quotient.lift_mk]
  exact Polynomial.aeval_X _

/-- The actual cohomology module over the third-order Taylor base. -/
private abbrev d5JetCohomModule (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0) :
    Module (d5CubicRing R) (d5CohomModule (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hs) :=
  Module.compHom _ (d5CubicEndHom (d5JetCohomShift f0 f1 f2 g0 g1 g2 hs)
    (d5JetCohomShift_cube f0 f1 f2 g0 g1 g2 hs))

private theorem d5JetCohom_smul_param (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0)
    (q:d5CohomModule (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hs) :
    letI := d5JetCohomModule f0 f1 f2 g0 g1 g2 hs
    d5CubicParam R • q=d5JetCohomShift f0 f1 f2 g0 g1 g2 hs q := by
  change d5CubicEndHom (d5JetCohomShift f0 f1 f2 g0 g1 g2 hs)
    (d5JetCohomShift_cube f0 f1 f2 g0 g1 g2 hs) (d5CubicParam R) q=_
  rw [d5CubicEndHom_param]

/-- The previously established cycle-level annihilator identity now
becomes the genuine module identity ker(t)=t² H, on the actual quotient.
It is derived only from exactness in the two adjacent central degrees
and the true square-zero Taylor differentials. -/
private theorem d5JetCohom_annihilator
    (e0 e1 e2:P→ₗ[R]A) (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C) (h0 h1 h2:C→ₗ[R]D)
    (he:Function.Exact e0 f0) (hg:Function.Exact g0 h0)
    (hEF:∀ v,d5TripleDiff f0 f1 f2 (d5TripleDiff e0 e1 e2 v)=0)
    (hFG:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0)
    (hGH:∀ v,d5TripleDiff h0 h1 h2 (d5TripleDiff g0 g1 g2 v)=0) :
    letI := d5JetCohomModule f0 f1 f2 g0 g1 g2 hFG
    ∀ m:d5CohomModule (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hFG,
      d5CubicParam R • m=0→∃ q,d5CubicParam R^2 • q=m := by
  let := d5JetCohomModule f0 f1 f2 g0 g1 g2 hFG
  intro m hm
  obtain ⟨c,rfl⟩:=Submodule.Quotient.mk_surjective _ m
  rw [d5JetCohom_smul_param,d5JetCohomShift_mk] at hm
  obtain ⟨b,hb⟩:=(d5Cohom_mk_zero_iff _ _ _ _).mp hm
  have hb' : d5TripleDiff f0 f1 f2 b=d5TripleShift (R:=R) c.val := hb
  obtain ⟨z,w,hz,heq⟩:=d5Triple_cohom_annihilator e0 e1 e2 f0 f1 f2 g0 g1 g2 h0 h1 h2
    he hg hEF hFG hGH c.val c.property b hb'
  let zz:LinearMap.ker (d5TripleDiff g0 g1 g2):=⟨z,hz⟩
  refine ⟨Submodule.Quotient.mk zz,?_⟩
  rw [pow_two,mul_smul,d5JetCohom_smul_param,d5JetCohom_smul_param,
    d5JetCohomShift_mk,d5JetCohomShift_mk]
  let W:LinearMap.ker (d5TripleDiff g0 g1 g2):=⟨d5TripleDiff f0 f1 f2 w,hFG w⟩
  have hEq : c=W+d5JetCycleShift g0 g1 g2 (d5JetCycleShift g0 g1 g2 zz) := Subtype.ext heq
  have hW : (Submodule.Quotient.mk W:d5CohomModule (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hFG)=0 :=
    (d5Cohom_mk_zero_iff _ _ _ W).mpr ⟨w,rfl⟩
  rw [hEq,Submodule.Quotient.mk_add,hW,zero_add]

end NativeJetCohomologyModule


section NativeJetReduction

variable {R A B C D:Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- A genuinely closed Taylor triple with zero constant term comes from a
closed triple by a single shift, when the next central degree is exact. -/
private theorem d5Triple_divisible_cycle (g0 g1 g2:B→ₗ[R]C) (h0 h1 h2:C→ₗ[R]D)
    (he:Function.Exact g0 h0)
    (hs:∀ v,d5TripleDiff h0 h1 h2 (d5TripleDiff g0 g1 g2 v)=0)
    (c:d5Triple B) (hc:d5TripleDiff g0 g1 g2 c=0) (hc0:c.1=0) :
    ∃ z:d5Triple B,d5TripleDiff g0 g1 g2 z=0 ∧ d5TripleShift (R:=R) z=c := by
  have h1' : g0 c.2.1=0 := by
    have h:=congrArg (fun v:d5Triple C=>v.2.1) hc
    change g1 c.1+g0 c.2.1=0 at h
    simpa [hc0] using h
  have h2' : g1 c.2.1+g0 c.2.2=0 := by
    have h:=congrArg (fun v:d5Triple C=>v.2.2) hc
    change g2 c.1+g1 c.2.1+g0 c.2.2=0 at h
    simpa [hc0] using h
  have hker:h0 (-(g2 c.2.1+g1 c.2.2))=0 := by
    have h:=congrArg (fun v:d5Triple D=>v.2.2) (hs (c.2.1,c.2.2,0))
    change h2 (g0 c.2.1)+h1 (g1 c.2.1+g0 c.2.2)+
      h0 (g2 c.2.1+g1 c.2.2+g0 0)=0 at h
    simp only [h1',h2',map_zero,zero_add,add_zero] at h
    rw [map_neg,h,neg_zero]
  obtain ⟨v,hv⟩:=(he _).mp hker
  refine ⟨(c.2.1,c.2.2,v),?_,?_⟩
  · apply Prod.ext
    · exact h1'
    · apply Prod.ext
      · exact h2'
      · change g2 c.2.1+g1 c.2.2+g0 v=0
        rw [hv,add_neg_cancel]
  · apply Prod.ext
    · exact hc0.symm
    · rfl

private theorem d5Triple_squareZero_central (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0) :
    ∀ v,g0 (f0 v)=0 := fun v=>congrArg Prod.fst (hs (v,0,0))

/-- Reduction on cycles is literally the constant Taylor coefficient. -/
private def d5JetCycleReduce (g0 g1 g2:B→ₗ[R]C) :
    LinearMap.ker (d5TripleDiff g0 g1 g2)→ₗ[R]LinearMap.ker g0 :=
  ((LinearMap.fst R B (B×B)).comp (LinearMap.ker (d5TripleDiff g0 g1 g2)).subtype).codRestrict _
    (fun z=>congrArg Prod.fst z.property)

/-- The native reduction map on the actual cohomology quotient. -/
private def d5JetCohomReduce (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0) :
    d5CohomModule (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hs →ₗ[R]
      d5CohomModule f0 g0 (d5Triple_squareZero_central f0 f1 f2 g0 g1 g2 hs) := by
  let I := d5Boundaries (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hs
  let J := d5Boundaries f0 g0 (d5Triple_squareZero_central f0 f1 f2 g0 g1 g2 hs)
  refine I.mapQ J (d5JetCycleReduce g0 g1 g2) ?_
  intro z hz
  obtain ⟨v,hv⟩:=hz
  refine ⟨v.1,Subtype.ext ?_⟩
  exact congrArg Prod.fst (congrArg Subtype.val hv)

private theorem d5JetCohomReduce_mk (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (hs:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0)
    (z:LinearMap.ker (d5TripleDiff g0 g1 g2)) :
    d5JetCohomReduce f0 f1 f2 g0 g1 g2 hs (Submodule.Quotient.mk z)=
      Submodule.Quotient.mk (d5JetCycleReduce g0 g1 g2 z) := rfl

/-- Exact reduction sequence H_t --t--> H_t --> H_0, with the last
map surjective. This is the needed central-generator and relation
lifting input for the actual relative Dolbeault complex. -/
private theorem d5JetCohomReduction_exact (f0 f1 f2:A→ₗ[R]B) (g0 g1 g2:B→ₗ[R]C)
    (h0 h1 h2:C→ₗ[R]D) (he:Function.Exact g0 h0)
    (hFG:∀ v,d5TripleDiff g0 g1 g2 (d5TripleDiff f0 f1 f2 v)=0)
    (hGH:∀ v,d5TripleDiff h0 h1 h2 (d5TripleDiff g0 g1 g2 v)=0) :
    Function.Exact (d5JetCohomShift f0 f1 f2 g0 g1 g2 hFG)
      (d5JetCohomReduce f0 f1 f2 g0 g1 g2 hFG) ∧
    Function.Surjective (d5JetCohomReduce f0 f1 f2 g0 g1 g2 hFG) := by
  constructor
  · intro q
    obtain ⟨c,rfl⟩:=Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hc
      rw [d5JetCohomReduce_mk] at hc
      obtain ⟨a,ha⟩:=(d5Cohom_mk_zero_iff _ _ _ _).mp hc
      let W:LinearMap.ker (d5TripleDiff g0 g1 g2):=
        ⟨d5TripleDiff f0 f1 f2 (a,0,0),hFG _⟩
      let v:=c-W
      have hv:v.val.1=0 := by
        have ha':f0 a=c.val.1 := ha
        change c.val.1-f0 a=0
        rw [ha',sub_self]
      obtain ⟨z,hz,heq⟩:=d5Triple_divisible_cycle g0 g1 g2 h0 h1 h2 he hGH _ v.property hv
      let zz:LinearMap.ker (d5TripleDiff g0 g1 g2):=⟨z,hz⟩
      refine ⟨Submodule.Quotient.mk zz,?_⟩
      rw [d5JetCohomShift_mk]
      have hEq : d5JetCycleShift g0 g1 g2 zz=v := Subtype.ext heq
      have hW:(Submodule.Quotient.mk W:d5CohomModule (d5TripleDiff f0 f1 f2) (d5TripleDiff g0 g1 g2) hFG)=0 :=
        (d5Cohom_mk_zero_iff _ _ _ W).mpr ⟨(a,0,0),rfl⟩
      rw [hEq]
      change Submodule.Quotient.mk (c-W)=_
      rw [Submodule.Quotient.mk_sub,hW,sub_zero]
    · rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩:=Submodule.Quotient.mk_surjective _ z
      rw [←hz,d5JetCohomShift_mk,d5JetCohomReduce_mk]
      have hz0:d5JetCycleReduce g0 g1 g2 (d5JetCycleShift g0 g1 g2 w)=0 :=
        Subtype.ext rfl
      rw [hz0]
      rfl
  · intro q
    obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
    obtain ⟨z1,z2,hz⟩:=d5Triple_lift_cycle g0 g1 g2 h0 h1 h2 he hGH z.val z.property
    let zz:LinearMap.ker (d5TripleDiff g0 g1 g2):=⟨(z.val,z1,z2),hz⟩
    refine ⟨Submodule.Quotient.mk zz,?_⟩
    rw [d5JetCohomReduce_mk]
    rfl

end NativeJetReduction

section HolomorphicParameterSmoothSections

-- The coefficient variable is genuinely complex. The moving-torus
-- variable is only smooth after Gauss--Manin trivialization.
variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def d5CRSmooth (S : Set (P×V)) (f : P×V→ℂ) : Prop :=
  ContDiffOn ℝ ∞ f S ∧ ∀ x∈S,∀ v:P,
    fderiv ℝ f x (Complex.I • v,0)=Complex.I*fderiv ℝ f x (v,0)

private theorem d5CR_mono {S T:Set (P×V)} {f:P×V→ℂ}
    (hf:d5CRSmooth T f) (h:S⊆T) : d5CRSmooth S f :=
  ⟨hf.1.mono h,fun x hx=>hf.2 x (h hx)⟩

private theorem d5CR_const (S:Set (P×V)) (c:ℂ) :
    d5CRSmooth S (fun _=>c) := by
  exact ⟨contDiffOn_const,by simp⟩

private theorem d5CR_congr {S:Set (P×V)} (hS:IsOpen S) {f g:P×V→ℂ}
    (hf:d5CRSmooth S f) (hfg:Set.EqOn f g S) : d5CRSmooth S g := by
  refine ⟨hf.1.congr (fun x hx=>(hfg hx).symm),fun x hx v=>?_⟩
  have h : f=ᶠ[𝓝 x] g := Filter.mem_of_superset (hS.mem_nhds hx) hfg
  rw [←h.fderiv_eq]
  exact hf.2 x hx v

private theorem d5CR_add {S:Set (P×V)} (hS:IsOpen S) {f g:P×V→ℂ}
    (hf:d5CRSmooth S f) (hg:d5CRSmooth S g) : d5CRSmooth S (fun x=>f x+g x) := by
  refine ⟨hf.1.add hg.1,fun x hx v=>?_⟩
  have hd := (hf.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have he := (hg.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_fun_add hd he]
  simp only [_root_.add_apply,hf.2 x hx v,hg.2 x hx v]
  ring

private theorem d5CR_neg {S:Set (P×V)} (_hS:IsOpen S) {f:P×V→ℂ}
    (hf:d5CRSmooth S f) : d5CRSmooth S (fun x=>-f x) := by
  refine ⟨hf.1.neg,fun x hx v=>?_⟩
  rw [fderiv_fun_neg]
  simp only [_root_.neg_apply,hf.2 x hx v]
  ring

private theorem d5CR_mul {S:Set (P×V)} (hS:IsOpen S) {f g:P×V→ℂ}
    (hf:d5CRSmooth S f) (hg:d5CRSmooth S g) : d5CRSmooth S (fun x=>f x*g x) := by
  refine ⟨hf.1.mul hg.1,fun x hx v=>?_⟩
  have hd := (hf.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have he := (hg.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_fun_mul hd he]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,hf.2 x hx v,hg.2 x hx v]
  ring

omit [NormedSpace ℂ P] in
/-- Derivative in any actual fixed direction, on the open domain. -/
private theorem d5CR_dir_smooth {S:Set (P×V)} (hS:IsOpen S) {f:P×V→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) (u:P×V) :
    ContDiffOn ℝ ∞ (fun x=>fderiv ℝ f x u) S := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by simp)
  exact (ContinuousLinearMap.apply ℝ ℂ u).contDiff.comp_contDiffOn hd

omit [NormedSpace ℂ P] in
private theorem d5CR_dir_derivative {S:Set (P×V)} (hS:IsOpen S) {f:P×V→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) {x:P×V} (hx:x∈S) (u v:P×V) :
    fderiv ℝ (fun z=>fderiv ℝ f z u) x v=(fderiv ℝ (fderiv ℝ f) x v) u := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by simp)
  have he := (hd.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have h := (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x he.hasFDerivAt
  exact congrArg (fun L:(P×V)→L[ℝ]ℂ=>L v) h.fderiv

/-- The CR equations survive real vertical differentiation. This uses
the actual symmetric Hessian, and the identity on an open neighbourhood,
so no parameter derivative is silently assumed smooth. -/
private theorem d5CR_vertical {S:Set (P×V)} (hS:IsOpen S) {f:P×V→ℂ}
    (hf:d5CRSmooth S f) (u:V) :
    d5CRSmooth S (fun x=>fderiv ℝ f x (0,u)) := by
  refine ⟨d5CR_dir_smooth hS hf.1 (0,u),fun x hx v=>?_⟩
  have hs := (hf.1.contDiffAt (hS.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  rw [d5CR_dir_derivative hS hf.1 hx,d5CR_dir_derivative hS hf.1 hx,
    hs (Complex.I • v,0) (0,u),hs (v,0) (0,u)]
  have he : (fun z:P×V=>fderiv ℝ f z (Complex.I • v,0)) =ᶠ[𝓝 x]
      (fun z=>Complex.I*fderiv ℝ f z (v,0)) :=
    Filter.mem_of_superset (hS.mem_nhds hx) (fun z hz=>hf.2 z hz v)
  have hd : DifferentiableAt ℝ (fun z:P×V=>fderiv ℝ f z (v,0)) x :=
    ((d5CR_dir_smooth hS hf.1 (v,0)).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have h := congrArg (fun L:(P×V)→L[ℝ]ℂ=>L (0,u)) he.fderiv_eq
  rw [d5CR_dir_derivative hS hf.1 hx] at h
  change (fderiv ℝ (fderiv ℝ f) x (0,u)) (Complex.I • v,0)=
    fderiv ℝ (fun z:P×V=>Complex.I • fderiv ℝ f z (v,0)) x (0,u) at h
  rw [fderiv_fun_const_smul hd,_root_.smul_apply,smul_eq_mul,
    d5CR_dir_derivative hS hf.1 hx] at h
  exact h

variable [IsScalarTower ℝ ℂ P]

/-- On a fixed fiber coordinate the CR equations really give a
complex Fréchet derivative in every dual parameter direction. -/
private theorem d5CR_parameter_differentiable {S:Set (P×V)} (hS:IsOpen S) {f:P×V→ℂ}
    (hf:d5CRSmooth S f) {p:P} {w:V} (hx:(p,w)∈S) :
    DifferentiableAt ℂ (fun z:P=>f (z,w)) p := by
  have hd := (hf.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  let L : P→L[ℝ]ℂ := (fderiv ℝ f (p,w)).comp
    (ContinuousLinearMap.inl ℝ P V)
  have hL : HasFDerivAt (fun z:P=>f (z,w)) L p := by
    exact hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p w)
  have hLI (v:P) : L (Complex.I • v)=Complex.I • L v := hf.2 _ hx v
  let M : P→L[ℂ]ℂ := {
    toFun := L
    map_add' := map_add L
    map_smul' := fun c v=>by
      change L (c • v)=c • L v
      rw [DerivativeTypes.complex_smul_components c v,map_add,map_smul,map_smul,hLI,
        Complex.real_smul,Complex.real_smul,smul_eq_mul,smul_eq_mul]
      have heq:=Complex.re_add_im c
      calc
        _ = ((c.re:ℂ)+(c.im:ℂ)*Complex.I)*L v := by ring
        _ = _ := by rw [heq]
    cont := L.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ hL (f':=M) rfl).differentiableAt

end HolomorphicParameterSmoothSections

section NativeHolomorphicParameterGerms

open Filter
variable {P V:Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual complex-differentiable smooth coefficient functions on an
open subset of the dual parameter space. -/
private def d5CoeffSmooth (U:Set P) (a:P→ℂ) : Prop :=
  ContDiffOn ℝ ∞ a U ∧ DifferentiableOn ℂ a U

/-- The coefficient ring consists of actual germs of local holomorphic
functions. Values away from the parameter neighbourhood are irrelevant. -/
private def d5CoeffGermRing (p:P) : Subring (Germ (𝓝 p) ℂ) where
  carrier := {g | ∃ a:P→ℂ,(a:Germ (𝓝 p) ℂ)=g ∧
    ∃ U:Set P,IsOpen U ∧ p∈U ∧ d5CoeffSmooth U a}
  zero_mem' := ⟨0,rfl,Set.univ,isOpen_univ,Set.mem_univ _,contDiffOn_const,differentiableOn_const 0⟩
  one_mem' := ⟨1,rfl,Set.univ,isOpen_univ,Set.mem_univ _,contDiffOn_const,differentiableOn_const 1⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl,U,hU,hp,ha,ha'⟩ ⟨b,rfl,T,hT,hq,hb,hb'⟩
    refine ⟨a+b,rfl,U∩T,hU.inter hT,⟨hp,hq⟩,?_,?_⟩
    · exact (ha.mono Set.inter_subset_left).add (hb.mono Set.inter_subset_right)
    · exact (ha'.mono Set.inter_subset_left).add (hb'.mono Set.inter_subset_right)
  neg_mem' := by
    rintro _ ⟨a,rfl,U,hU,hp,ha,ha'⟩
    exact ⟨-a,rfl,U,hU,hp,ha.neg,ha'.neg⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl,U,hU,hp,ha,ha'⟩ ⟨b,rfl,T,hT,hq,hb,hb'⟩
    refine ⟨a*b,rfl,U∩T,hU.inter hT,⟨hp,hq⟩,?_,?_⟩
    · exact (ha.mono Set.inter_subset_left).mul (hb.mono Set.inter_subset_right)
    · exact (ha'.mono Set.inter_subset_left).mul (hb'.mono Set.inter_subset_right)

private abbrev d5CoeffGerm (p:P) := ↥(d5CoeffGermRing p)

private theorem d5CR_parameter_scalar {U:Set P} (hU:IsOpen U) {a:P→ℂ}
    (ha:d5CoeffSmooth U a) :
    d5CRSmooth (U×ˢ(Set.univ:Set V)) (fun x:P×V=>a x.1) := by
  refine ⟨ha.1.comp contDiff_fst.contDiffOn (fun x hx=>hx.1),fun x hx v=>?_⟩
  have h := ((ha.2 x.1 hx.1).differentiableAt (hU.mem_nhds hx.1)).hasFDerivAt
  have hD : HasFDerivAt (fun z:P×V=>a z.1)
      (((fderiv ℂ a x.1).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ P V)) x :=
    (h.restrictScalars ℝ).comp x hasFDerivAt_fst
  rw [hD.fderiv]
  change fderiv ℂ a x.1 (Complex.I • v)=Complex.I*fderiv ℂ a x.1 v
  rw [map_smul,smul_eq_mul]

private theorem d5CR_scalar_vertical {U:Set P} (hU:IsOpen U) {a:P→ℂ}
    (ha:d5CoeffSmooth U a) {p:P} (hp:p∈U) (w u:V) :
    fderiv ℝ (fun x:P×V=>a x.1) (p,w) (0,u)=0 := by
  have h := ((ha.2 p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hD : HasFDerivAt (fun z:P×V=>a z.1)
      (((fderiv ℂ a p).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ P V)) (p,w) :=
    (h.restrictScalars ℝ).comp (p,w) hasFDerivAt_fst
  rw [hD.fderiv]
  change fderiv ℂ a p 0=0
  rw [map_zero]

omit [IsScalarTower ℝ ℂ P] in
private theorem d5CoeffGerm_isUnit (p:P) {a:P→ℂ} {U:Set P} (hU:IsOpen U) (hp:p∈U)
    (ha:d5CoeffSmooth U a) (hn:a p≠0) :
    IsUnit (⟨(a:Germ (𝓝 p) ℂ),⟨a,rfl,U,hU,hp,ha⟩⟩:d5CoeffGerm p) := by
  have hc : ContinuousAt a p := ((ha.2 p hp).differentiableAt (hU.mem_nhds hp)).continuousAt
  have hnon : {q:P|a q≠0}∈𝓝 p :=
    hc (isOpen_compl_singleton.mem_nhds hn)
  obtain ⟨T,hTsub,hT,hpT⟩ := mem_nhds_iff.mp hnon
  let b:P→ℂ:=fun q=>(a q)⁻¹
  have hb : d5CoeffSmooth (U∩T) b := by
    exact ⟨(ha.1.mono Set.inter_subset_left).inv (fun q hq=>hTsub hq.2),
      (ha.2.mono Set.inter_subset_left).inv (fun q hq=>hTsub hq.2)⟩
  let x:d5CoeffGerm p:=⟨(a:Germ (𝓝 p) ℂ),⟨a,rfl,U,hU,hp,ha⟩⟩
  let y:d5CoeffGerm p:=⟨(b:Germ (𝓝 p) ℂ),⟨b,rfl,U∩T,hU.inter hT,⟨hp,hpT⟩,hb⟩⟩
  have hxy : x*y=1 := by
    apply Subtype.ext
    change ((a*b:Germ (𝓝 p) ℂ))=1
    apply Germ.coe_eq.mpr
    filter_upwards [hT.mem_nhds hpT] with q hq
    exact mul_inv_cancel₀ (hTsub hq)
  exact ⟨⟨x,y,hxy,mul_comm x y ▸ hxy⟩,rfl⟩

/-- Restriction of the native germ module, by the literal inclusion of
the holomorphic coefficient ring. -/
private local instance d5CoeffGermAction (p:P) : Module (d5CoeffGerm p) (Germ (𝓝 p) (V→ℂ)) :=
  Module.compHom _ (d5CoeffGermRing p).subtype

/-- Germ in the dual parameter of actual smooth functions on the whole
vertical covering vector space. Smoothness and the CR equation are
required jointly on one parameter neighbourhood times the entire space. -/
private def d5ParameterSections (p:P) : Submodule (d5CoeffGerm p) (Germ (𝓝 p) (V→ℂ)) where
  carrier := {g | ∃ f:P→V→ℂ,(f:Germ (𝓝 p) (V→ℂ))=g ∧
    ∃ U:Set P,IsOpen U ∧ p∈U ∧ d5CRSmooth (U×ˢ(Set.univ:Set V)) (fun x=>f x.1 x.2)}
  zero_mem' := ⟨0,rfl,Set.univ,isOpen_univ,Set.mem_univ _,d5CR_const _ 0⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,U,hU,hp,hf⟩ ⟨g,rfl,T,hT,hq,hg⟩
    let S := (U∩T)×ˢ(Set.univ:Set V)
    have hS : IsOpen S := (hU.inter hT).prod isOpen_univ
    refine ⟨f+g,rfl,U∩T,hU.inter hT,⟨hp,hq⟩,?_⟩
    exact d5CR_add hS (d5CR_mono hf (fun x hx=>⟨hx.1.1,hx.2⟩))
      (d5CR_mono hg (fun x hx=>⟨hx.1.2,hx.2⟩))
  smul_mem' := by
    rintro a _ ⟨f,rfl,U,hU,hp,hf⟩
    obtain ⟨b,hb,T,hT,hq,hb'⟩ := a.property
    let S := (T∩U)×ˢ(Set.univ:Set V)
    have hS : IsOpen S := (hT.inter hU).prod isOpen_univ
    refine ⟨fun q w=>b q*f q w,?_,T∩U,hT.inter hU,⟨hq,hp⟩,?_⟩
    · change ((fun q w=>b q*f q w):Germ (𝓝 p) (V→ℂ))=a.val • (f:Germ (𝓝 p) (V→ℂ))
      rw [←hb]
      rfl
    · exact d5CR_mul hS (d5CR_mono (d5CR_parameter_scalar hT hb') (fun x hx=>⟨hx.1.1,hx.2⟩))
        (d5CR_mono hf (fun x hx=>⟨hx.1.2,hx.2⟩))

private def d5GermVerticalFun (u:V) (f:P→V→ℂ) (q:P) (w:V) : ℂ :=
  fderiv ℝ (fun x:P×V=>f x.1 x.2) (q,w) (0,u)

omit [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] in
/-- The vertical derivative respects genuine eventual equality on the
parameter neighbourhood, with equality of the entire vertical function. -/
private theorem d5GermVertical_congr (p:P) (u:V) {f g:P→V→ℂ}
    (h:f=ᶠ[𝓝 p] g) : d5GermVerticalFun u f=ᶠ[𝓝 p] d5GermVerticalFun u g := by
  obtain ⟨U,hUsub,hU,hp⟩ := mem_nhds_iff.mp h
  filter_upwards [hU.mem_nhds hp] with q hq
  funext w
  have he : (fun x:P×V=>f x.1 x.2)=ᶠ[𝓝 (q,w)] (fun x:P×V=>g x.1 x.2) :=
    Filter.mem_of_superset ((hU.prod isOpen_univ).mem_nhds (show (q,w)∈U×ˢ(Set.univ:Set V) from ⟨hq,Set.mem_univ _⟩))
      (fun x hx=>congrFun (hUsub hx.1) x.2)
  exact congrArg (fun L:(P×V)→L[ℝ]ℂ=>L (0,u)) he.fderiv_eq

private def d5GermVertical (p:P) (u:V) :
    Germ (𝓝 p) (V→ℂ)→Germ (𝓝 p) (V→ℂ) :=
  Germ.map' (d5GermVerticalFun u) (fun _ _ h=>d5GermVertical_congr p u h)

/-- The actual derivative is linear over the genuine holomorphic local
coefficient ring, not merely pointwise over the complex numbers. -/
private def d5GermVerticalLinear (p:P) (u:V) :
    ↥(d5ParameterSections (V:=V) p) →ₗ[d5CoeffGerm p] ↥(d5ParameterSections (V:=V) p) where
  toFun g := ⟨d5GermVertical p u g.val,by
    obtain ⟨f,hf,U,hU,hp,hsm⟩ := g.property
    refine ⟨d5GermVerticalFun u f,?_,U,hU,hp,?_⟩
    · rw [←hf]; rfl
    · exact d5CR_vertical (hU.prod isOpen_univ) hsm u⟩
  map_add' := by
    rintro ⟨g,hg⟩ ⟨h,hh⟩
    obtain ⟨f,rfl,U,hU,hp,hf⟩ := hg
    obtain ⟨v,rfl,T,hT,hq,hv⟩ := hh
    apply Subtype.ext
    change ((d5GermVerticalFun u (f+v)):Germ (𝓝 p) (V→ℂ))=
      ((d5GermVerticalFun u f+d5GermVerticalFun u v):Germ (𝓝 p) (V→ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [hU.mem_nhds hp,hT.mem_nhds hq] with q hu ht
    funext w
    have hf' := (hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (q,w)∈U×ˢ(Set.univ:Set V) from ⟨hu,Set.mem_univ _⟩))).differentiableAt (by simp)
    have hv' := (hv.1.contDiffAt ((hT.prod isOpen_univ).mem_nhds
      (show (q,w)∈T×ˢ(Set.univ:Set V) from ⟨ht,Set.mem_univ _⟩))).differentiableAt (by simp)
    change fderiv ℝ (fun x:P×V=>f x.1 x.2+v x.1 x.2) (q,w) (0,u)=
      fderiv ℝ (fun x:P×V=>f x.1 x.2) (q,w) (0,u)+fderiv ℝ (fun x:P×V=>v x.1 x.2) (q,w) (0,u)
    rw [fderiv_fun_add hf' hv',_root_.add_apply]
  map_smul' := by
    rintro ⟨a,ha⟩ ⟨g,hg⟩
    obtain ⟨b,rfl,T,hT,hq,hb⟩ := ha
    obtain ⟨f,rfl,U,hU,hp,hf⟩ := hg
    apply Subtype.ext
    change ((d5GermVerticalFun u (fun q w=>b q*f q w)):Germ (𝓝 p) (V→ℂ))=
      ((fun q w=>b q*d5GermVerticalFun u f q w):Germ (𝓝 p) (V→ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [hU.mem_nhds hp,hT.mem_nhds hq] with q hu ht
    funext w
    have hB:=d5CR_parameter_scalar (V:=V) hT hb
    have hf' := (hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (q,w)∈U×ˢ(Set.univ:Set V) from ⟨hu,Set.mem_univ _⟩))).differentiableAt (by simp)
    have hb' := (hB.1.contDiffAt ((hT.prod isOpen_univ).mem_nhds
      (show (q,w)∈T×ˢ(Set.univ:Set V) from ⟨ht,Set.mem_univ _⟩))).differentiableAt (by simp)
    change fderiv ℝ (fun x:P×V=>b x.1*f x.1 x.2) (q,w) (0,u)=
      b q*fderiv ℝ (fun x:P×V=>f x.1 x.2) (q,w) (0,u)
    rw [fderiv_fun_mul hb' hf']
    simp [d5CR_scalar_vertical hT hb ht w u,smul_eq_mul]

end NativeHolomorphicParameterGerms

section CompactParameterIntegrals

open MeasureTheory
universe u
variable {E F:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def d5PartialIntegralDeriv (f:E×ℝ→F) (z:E×ℝ) : E→L[ℝ]F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private theorem d5PartialIntegralDeriv_smooth {S:Set E} {A:Set ℝ}
    (hS:IsOpen S) (hA:IsOpen A) {f:E×ℝ→F} (hf:ContDiffOn ℝ ∞ f (S×ˢ A)) :
    ContDiffOn ℝ ∞ (d5PartialIntegralDeriv f) (S×ˢ A) := by
  let L : ((E×ℝ)→L[ℝ]F)→L[ℝ](E→L[ℝ]F) :=
    (ContinuousLinearMap.compL ℝ E (E×ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
  exact L.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen (hS.prod hA) (by simp))

omit [CompleteSpace F] in
/-- Differentiation of a compact integral of the actual smooth
parameter-dependent functions. The domination comes from a compact
closed ball times the integration interval. -/
private theorem d5CompactParameter_hasFDerivAt {S:Set E} {A:Set ℝ} {a b:ℝ}
    (hab:a≤b) (hS:IsOpen S) (hA:IsOpen A) (hAB:Set.Icc a b⊆A)
    {f:E×ℝ→F} (hf:ContDiffOn ℝ ∞ f (S×ˢ A)) {x:E} (hx:x∈S) :
    HasFDerivAt (fun z:E=>∫ t in a..b,f (z,t))
      (∫ t in a..b,d5PartialIntegralDeriv f (x,t)) x := by
  let D := d5PartialIntegralDeriv f
  have hD : ContDiffOn ℝ ∞ D (S×ˢ A) := d5PartialIntegralDeriv_smooth hS hA hf
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
  have hε' : 0<ε/2 := by positivity
  have hcball : Metric.closedBall x (ε/2)⊆S := by
    intro y hy
    apply hball
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
  have hcK : IsCompact (Metric.closedBall x (ε/2)×ˢSet.Icc a b) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKsub : Metric.closedBall x (ε/2)×ˢSet.Icc a b⊆S×ˢA :=
    fun z hz=>⟨hcball hz.1,hAB hz.2⟩
  obtain ⟨C,hC⟩ := (hcK.image_of_continuousOn (hD.continuousOn.mono hKsub)).isBounded.exists_norm_le
  let μ := (volume : Measure ℝ).restrict (Set.Ioc a b)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hfC (z:E) (hz:z∈S) : ContinuousOn (fun t:ℝ=>f (z,t)) (Set.Icc a b) :=
    hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht=>⟨hz,hAB ht⟩)
  have hdC (z:E) (hz:z∈S) : ContinuousOn (fun t:ℝ=>D (z,t)) (Set.Icc a b) :=
    hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht=>⟨hz,hAB ht⟩)
  have hFint : Integrable (fun t:ℝ=>f (x,t)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ((hfC x hx).intervalIntegrable_of_Icc hab)
  have hDmeas : AEStronglyMeasurable (fun t:ℝ=>D (x,t)) μ :=
    ((hdC x hx).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hFmeas : ∀ᶠ z in 𝓝 x,AEStronglyMeasurable (fun t:ℝ=>f (z,t)) μ := by
    filter_upwards [hS.mem_nhds hx] with z hz
    exact ((hfC z hz).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hBound : ∀ᵐ t ∂μ,∀ z∈Metric.closedBall x (ε/2),‖D (z,t)‖≤C := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    intro z hz
    exact hC _ ⟨(z,t),⟨hz,⟨ht.1.le,ht.2⟩⟩,rfl⟩
  have hDiff : ∀ᵐ t ∂μ,∀ z∈Metric.closedBall x (ε/2),
      HasFDerivAt (fun w:E=>f (w,t)) (D (z,t)) z := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    intro z hz
    have he := (hf.contDiffAt ((hS.prod hA).mem_nhds
      (show (z,t)∈S×ˢA from ⟨hcball hz,hAB ⟨ht.1.le,ht.2⟩⟩))).differentiableAt (by simp)
    exact he.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ:=μ) (F:=fun z t=>f (z,t)) (F':=fun z t=>D (z,t))
      (Metric.closedBall_mem_nhds x hε') hFmeas hFint hDmeas hBound
      (integrable_const C) hDiff
  simpa only [intervalIntegral.integral_of_le hab,μ,D] using h

private theorem d5CompactParameter_contDiff_nat {S:Set E} {A:Set ℝ} {a b:ℝ}
    (hab:a≤b) (hS:IsOpen S) (hA:IsOpen A) (hAB:Set.Icc a b⊆A) (n:ℕ) :
    ∀ {G:Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {f:E×ℝ→G},ContDiffOn ℝ ∞ f (S×ˢA)→
      ContDiffOn ℝ n (fun z:E=>∫ t in a..b,f (z,t)) S := by
  induction n with
  | zero =>
    intro G _ _ _ f hf
    rw [Nat.cast_zero,contDiffOn_zero]
    exact DifferentiableOn.continuousOn (fun x hx=>
      (d5CompactParameter_hasFDerivAt hab hS hA hAB hf hx).differentiableAt.differentiableWithinAt)
  | succ n ih =>
    intro G _ _ _ f hf
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hS]
    refine ⟨fun x hx=>(d5CompactParameter_hasFDerivAt hab hS hA hAB hf hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have h := ih (G:=E→L[ℝ]G) (d5PartialIntegralDeriv_smooth hS hA hf)
    apply h.congr
    intro x hx
    exact (d5CompactParameter_hasFDerivAt hab hS hA hAB hf hx).fderiv

private theorem d5CompactParameter_smooth {S:Set E} {A:Set ℝ} {a b:ℝ}
    (hab:a≤b) (hS:IsOpen S) (hA:IsOpen A) (hAB:Set.Icc a b⊆A)
    {f:E×ℝ→F} (hf:ContDiffOn ℝ ∞ f (S×ˢ A)) :
    ContDiffOn ℝ ∞ (fun z:E=>∫ t in a..b,f (z,t)) S :=
  contDiffOn_infty.mpr (fun n=>d5CompactParameter_contDiff_nat hab hS hA hAB n hf)

end CompactParameterIntegrals

section ParameterCoordinateDivision

open MeasureTheory
variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P]
  [IsScalarTower ℝ ℂ P]

/-- CR converts the actual real derivative into a complex derivative on
the full complex vector space. -/
private def d5ComplexOfReal (L:P→L[ℝ]ℂ) (hL:∀ v:P,L (Complex.I • v)=Complex.I*L v) :
    P→L[ℂ]ℂ where
  toFun := L
  map_add' := map_add L
  map_smul' := fun c v=>by
    change L (c • v)=c*L v
    rw [DerivativeTypes.complex_smul_components c v,map_add,map_smul,map_smul,hL,
      Complex.real_smul,Complex.real_smul]
    calc
      _ = ((c.re:ℂ)+(c.im:ℂ)*Complex.I)*L v := by ring
      _ = _ := by rw [Complex.re_add_im]
  cont := L.continuous

private theorem d5ComplexOfReal_diff {f:P→ℂ} {x:P} (h:DifferentiableAt ℝ f x)
    (hCR:∀ v:P,fderiv ℝ f x (Complex.I • v)=Complex.I*fderiv ℝ f x v) :
    DifferentiableAt ℂ f x :=
  (hasFDerivAt_of_restrictScalars ℝ h.hasFDerivAt (f':=d5ComplexOfReal _ hCR) rfl).differentiableAt

private theorem d5CoeffCR {U:Set P} (hU:IsOpen U) {f:P→ℂ} (hf:d5CoeffSmooth U f)
    {x:P} (hx:x∈U) (v:P) :
    fderiv ℝ f x (Complex.I • v)=Complex.I*fderiv ℝ f x v := by
  rw [((hf.2 x hx).differentiableAt (hU.mem_nhds hx)).fderiv_restrictScalars ℝ]
  change fderiv ℂ f x (Complex.I • v)=Complex.I*fderiv ℂ f x v
  rw [map_smul,smul_eq_mul]

private theorem d5Coeff_dir_smooth {U:Set P} (hU:IsOpen U) {f:P→ℂ} (hf:d5CoeffSmooth U f) (u:P) :
    d5CoeffSmooth U (fun x=>fderiv ℝ f x u) := by
  have hC (v:P) : ContDiffOn ℝ ∞ (fun z:P=>fderiv ℝ f z v) U := by
    exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn
      (hf.1.fderiv_of_isOpen hU (by simp))
  refine ⟨hC u,fun x hx=>?_⟩
  apply DifferentiableAt.differentiableWithinAt
  apply d5ComplexOfReal_diff (((hC u).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  intro v
  have hH := (hf.1.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hDer (y z:P) : fderiv ℝ (fun q:P=>fderiv ℝ f q y) x z=
      (fderiv ℝ (fderiv ℝ f) x z) y := by
    have hfd := hf.1.fderiv_of_isOpen hU (m:=∞) (by simp)
    have hh := (hfd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have h := (ContinuousLinearMap.apply ℝ ℂ y).hasFDerivAt.comp x hh.hasFDerivAt
    exact congrArg (fun L:P→L[ℝ]ℂ=>L z) h.fderiv
  rw [hDer,hDer,hH (Complex.I • v) u,hH v u]
  have he : (fun q:P=>fderiv ℝ f q (Complex.I • v))=ᶠ[𝓝 x](fun q=>Complex.I*fderiv ℝ f q v) :=
    Filter.mem_of_superset (hU.mem_nhds hx) (fun q hq=>d5CoeffCR hU hf hq v)
  have h := congrArg (fun L:P→L[ℝ]ℂ=>L u) he.fderiv_eq
  rw [hDer] at h
  change (fderiv ℝ (fderiv ℝ f) x u) (Complex.I • v)=
    fderiv ℝ (fun q:P=>Complex.I • fderiv ℝ f q v) x u at h
  rw [fderiv_fun_const_smul (((hC v).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)),
    _root_.smul_apply,smul_eq_mul,hDer] at h
  exact h

/-- Compact integration preserves full holomorphicity in the parameter
when the given joint real-smooth function is holomorphic in the
parameter. The complex linearity of the derivative is passed through the
actual Bochner integral. -/
private theorem d5CompactParameter_holomorphic [FiniteDimensional ℝ P] {S:Set P}
    {A:Set ℝ} {a b:ℝ} (hab:a≤b) (hS:IsOpen S) (hA:IsOpen A) (hAB:Set.Icc a b⊆A)
    {f:P×ℝ→ℂ} (hf:d5CRSmooth (S×ˢA) f) :
    d5CoeffSmooth S (fun z:P=>∫ t in a..b,f (z,t)) := by
  have hsm := d5CompactParameter_smooth hab hS hA hAB hf.1
  refine ⟨hsm,fun x hx=>?_⟩
  apply DifferentiableAt.differentiableWithinAt
  apply d5ComplexOfReal_diff ((hsm.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp))
  intro v
  let D := d5PartialIntegralDeriv f
  have hD := d5PartialIntegralDeriv_smooth hS hA hf.1
  have hDc : ContinuousOn (fun t:ℝ=>D (x,t)) (Set.Icc a b) :=
    hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht=>⟨hx,hAB ht⟩)
  have hi := hDc.intervalIntegrable_of_Icc hab (μ:=volume)
  have hder := (d5CompactParameter_hasFDerivAt hab hS hA hAB hf.1 hx).fderiv
  rw [hder]
  change (∫ t in a..b,D (x,t)) (Complex.I • v)=Complex.I*(∫ t in a..b,D (x,t)) v
  have hl := ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • v)).intervalIntegral_comp_comm hi).symm
  have hr := ((ContinuousLinearMap.apply ℝ ℂ v).intervalIntegral_comp_comm hi).symm
  change (∫ t in a..b,D (x,t)) (Complex.I • v)=∫ t in a..b,D (x,t) (Complex.I • v) at hl
  change (∫ t in a..b,D (x,t)) v=∫ t in a..b,D (x,t) v at hr
  rw [hl,hr,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  exact hf.2 (x,t) ⟨hx,hAB (by simpa [uIcc_of_le hab] using ht)⟩ v

/-- An actual line segment in the complex coordinate. The second
coordinate is untouched, so all other parameter directions remain
holomorphic. -/
private def d5CoordinateSegment (a:ℂ) (p:ℂ×P) (t:ℝ) : ℂ×P :=
  (a+(t:ℂ)*(p.1-a),p.2)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] in
private theorem d5CoordinateSegment_mem {a:ℂ} {W:Set P} {r:ℝ}
    (p:ℂ×P) (hp:p∈Metric.ball a (r/2)×ˢW)
    {t:ℝ} (ht:t∈Set.Ioo (-1:ℝ) 2) :
    d5CoordinateSegment a p t∈Metric.ball a r×ˢW := by
  refine ⟨?_,hp.2⟩
  have hdist : ‖p.1-a‖<r/2 := by simpa [dist_eq_norm] using hp.1
  have habs : |t|<2 := abs_lt.mpr ⟨by linarith [ht.1],ht.2⟩
  have hr : 0<r := by linarith [norm_nonneg (p.1-a)]
  change dist (a+(t:ℂ)*(p.1-a)) a<r
  rw [dist_eq_norm,show a+(t:ℂ)*(p.1-a)-a=(t:ℂ)*(p.1-a) by ring,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |t| * (r/2) := mul_le_mul_of_nonneg_left hdist.le (abs_nonneg t)
    _ < 2*(r/2) := mul_lt_mul_of_pos_right habs (by positivity)
    _ = _ := by ring

omit [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] in
private theorem d5CoordinateSegment_smooth (a:ℂ) :
    ContDiff ℝ ∞ (fun x:(ℂ×P)×ℝ=>d5CoordinateSegment a x.1 x.2) := by
  unfold d5CoordinateSegment
  have h1 : ContDiff ℝ ∞ (fun x:(ℂ×P)×ℝ=>(x.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.add (h1.mul (contDiff_fst.fst.sub contDiff_const))).prodMk contDiff_fst.snd

omit [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] in
private theorem d5CoordinateSegment_holomorphic (a:ℂ) (t:ℝ) :
    Differentiable ℂ (fun p:ℂ×P=>d5CoordinateSegment a p t) := by
  unfold d5CoordinateSegment
  fun_prop

private def d5CoordinateDivision (f:ℂ×P→ℂ) (a:ℂ) (p:ℂ×P) : ℂ :=
  ∫ t in (0:ℝ)..1,fderiv ℝ f (d5CoordinateSegment a p t) (1,0)

/-- Actual holomorphic division by the first local complex coordinate,
when the numerator vanishes on the coordinate hyperplane. The quotient
is defined by a compact integral even on the divisor. -/
private theorem d5CoordinateDivision_spec [FiniteDimensional ℝ P]
    {a:ℂ} {W:Set P} {r:ℝ} (hW:IsOpen W) (_hr:0<r) {f:ℂ×P→ℂ}
    (hf:d5CoeffSmooth (Metric.ball a r×ˢ W) f) :
    d5CoeffSmooth (Metric.ball a (r/2)×ˢW) (d5CoordinateDivision f a) ∧
    ∀ p∈Metric.ball a (r/2)×ˢW,f p-f (a,p.2)=(p.1-a)*d5CoordinateDivision f a p := by
  let U := Metric.ball a r×ˢW
  let S := Metric.ball a (r/2)×ˢW
  let A := Set.Ioo (-1:ℝ) 2
  have hU:IsOpen U := Metric.isOpen_ball.prod hW
  have hS:IsOpen S := Metric.isOpen_ball.prod hW
  have hA:IsOpen A := isOpen_Ioo
  have hAB:Set.Icc (0:ℝ) 1⊆A := fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  let g := fun q:ℂ×P=>fderiv ℝ f q (1,0)
  have hg : d5CoeffSmooth U g := d5Coeff_dir_smooth hU hf (1,0)
  have hMap : Set.MapsTo (fun x:(ℂ×P)×ℝ=>d5CoordinateSegment a x.1 x.2) (S×ˢ A) U :=
    fun x hx=>d5CoordinateSegment_mem x.1 hx.1 hx.2
  have hG : d5CRSmooth (S×ˢ A) (fun x:(ℂ×P)×ℝ=>g (d5CoordinateSegment a x.1 x.2)) := by
    refine ⟨hg.1.comp (d5CoordinateSegment_smooth a).contDiffOn hMap,fun x hx v=>?_⟩
    have hc := ((hg.2 _ (hMap hx)).differentiableAt (hU.mem_nhds (hMap hx))).comp x.1
      (d5CoordinateSegment_holomorphic a x.2 x.1)
    have hd : DifferentiableAt ℝ (fun y:(ℂ×P)×ℝ=>g (d5CoordinateSegment a y.1 y.2)) x :=
      ((hg.1.comp (d5CoordinateSegment_smooth a).contDiffOn hMap).contDiffAt
        ((hS.prod hA).mem_nhds hx)).differentiableAt (by simp)
    have hd' : HasFDerivAt (fun y:(ℂ×P)×ℝ=>g (d5CoordinateSegment a y.1 y.2))
        (fderiv ℝ (fun y:(ℂ×P)×ℝ=>g (d5CoordinateSegment a y.1 y.2)) x) (x.1,x.2) :=
      hd.hasFDerivAt
    have hL : HasFDerivAt (fun q:ℂ×P=>(q,x.2))
        (ContinuousLinearMap.inl ℝ (ℂ×P) ℝ) x.1 := hasFDerivAt_prodMk_left x.1 x.2
    have hD : HasFDerivAt (fun q:ℂ×P=>g (d5CoordinateSegment a q x.2))
      ((fderiv ℝ (fun y:(ℂ×P)×ℝ=>g (d5CoordinateSegment a y.1 y.2)) x).comp
        (ContinuousLinearMap.inl ℝ (ℂ×P) ℝ)) x.1 :=
      by
        simpa only [Function.comp_def] using
          (HasFDerivAt.comp (f:=fun q:ℂ×P=>(q,x.2)) (g:=fun y:(ℂ×P)×ℝ=>g (d5CoordinateSegment a y.1 y.2)) x.1 hd' hL)
    have hEq := hD.fderiv.symm.trans (hc.fderiv_restrictScalars ℝ)
    have hl := congrArg (fun L:(ℂ×P)→L[ℝ]ℂ=>L (Complex.I • v)) hEq
    have hv := congrArg (fun L:(ℂ×P)→L[ℝ]ℂ=>L v) hEq
    change fderiv ℝ (fun y:(ℂ×P)×ℝ=>g (d5CoordinateSegment a y.1 y.2)) x (Complex.I • v,0)=
      fderiv ℂ (fun p:ℂ×P=>g (d5CoordinateSegment a p x.2)) x.1 (Complex.I • v) at hl
    change fderiv ℝ (fun y:(ℂ×P)×ℝ=>g (d5CoordinateSegment a y.1 y.2)) x (v,0)=
      fderiv ℂ (fun p:ℂ×P=>g (d5CoordinateSegment a p x.2)) x.1 v at hv
    rw [hl,hv,map_smul,smul_eq_mul]
  refine ⟨d5CompactParameter_holomorphic (by norm_num) hS hA hAB hG,fun p hp=>?_⟩
  have hDer (t:ℝ) (ht:t∈uIcc 0 1) :
      HasDerivAt (fun s:ℝ=>f (d5CoordinateSegment a p s))
        ((p.1-a)*g (d5CoordinateSegment a p t)) t := by
    have ht' : t∈A := hAB (by simpa [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using ht)
    have hmem := hMap (show (p,t)∈S×ˢA from ⟨hp,ht'⟩)
    have hF := ((hf.2 _ hmem).differentiableAt (hU.mem_nhds hmem)).hasFDerivAt
    have hC : HasDerivAt (fun s:ℝ=>d5CoordinateSegment a p s) (p.1-a,0) t := by
      have h1 : HasDerivAt (fun s:ℝ=>a+(s:ℂ)*(p.1-a)) (p.1-a) t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const (p.1-a)).const_add a
      exact h1.prodMk (hasDerivAt_const t p.2)
    have h : HasDerivAt (fun s:ℝ=>f (d5CoordinateSegment a p s))
        (fderiv ℂ f (d5CoordinateSegment a p t) (p.1-a,0)) t :=
      (hF.restrictScalars ℝ).comp_hasDerivAt t hC
    have hg' : g (d5CoordinateSegment a p t)=fderiv ℂ f (d5CoordinateSegment a p t) (1,0) := by
      dsimp only [g]
      rw [((hf.2 _ hmem).differentiableAt (hU.mem_nhds hmem)).fderiv_restrictScalars ℝ]
      rfl
    have he : (p.1-a)*g (d5CoordinateSegment a p t)=
        fderiv ℂ f (d5CoordinateSegment a p t) (p.1-a,0) := by
      rw [hg',←smul_eq_mul,←map_smul]
      congr 1
      simp
    rwa [he]
  have hC : ContinuousOn (fun t:ℝ=>(p.1-a)*g (d5CoordinateSegment a p t)) (uIcc 0 1) :=
    continuousOn_const.mul (hg.1.continuousOn.comp
      ((d5CoordinateSegment_smooth a).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht=>hMap (show (p,t)∈S×ˢA from ⟨hp,hAB (by simpa [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using ht)⟩)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hC.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at h
  simpa [d5CoordinateDivision,d5CoordinateSegment,g] using h.symm

end ParameterCoordinateDivision

section CoordinateGermQuotient

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private def d5CoordinateRestriction (a:ℂ) (p:P) : d5CoeffGerm (a,p)→+*d5CoeffGerm p where
  toFun g := ⟨g.val.compTendsto (fun w:P=>(a,w))
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto),by
    obtain ⟨f,hf,U,hU,hp,hsm⟩:=g.property
    refine ⟨fun w=>f (a,w),?_,(fun w:P=>(a,w))⁻¹'U,
      hU.preimage (continuous_const.prodMk continuous_id),hp,?_⟩
    · rw [←hf]; rfl
    · exact ⟨hsm.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h=>h),
        hsm.2.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn (fun _ h=>h)⟩⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' := by
    rintro ⟨g,hg⟩ ⟨j,hj⟩
    obtain ⟨f,rfl,_⟩:=hg
    obtain ⟨v,rfl,_⟩:=hj
    exact Subtype.ext rfl
  map_mul' := by
    rintro ⟨g,hg⟩ ⟨j,hj⟩
    obtain ⟨f,rfl,_⟩:=hg
    obtain ⟨v,rfl,_⟩:=hj
    exact Subtype.ext rfl

private def d5CoordinateLift (a:ℂ) (p:P) : d5CoeffGerm p→+*d5CoeffGerm (a,p) where
  toFun g := ⟨g.val.compTendsto (Prod.snd : ℂ×P→P) continuous_snd.continuousAt.tendsto,by
    obtain ⟨f,hf,U,hU,hp,hsm⟩:=g.property
    refine ⟨fun z=>f z.2,?_,Prod.snd⁻¹'U,hU.preimage continuous_snd,hp,?_⟩
    · rw [←hf]; rfl
    · exact ⟨hsm.1.comp contDiff_snd.contDiffOn (fun _ h=>h),
        hsm.2.comp differentiable_snd.differentiableOn (fun _ h=>h)⟩⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' := by
    rintro ⟨g,hg⟩ ⟨j,hj⟩
    obtain ⟨f,rfl,_⟩:=hg
    obtain ⟨v,rfl,_⟩:=hj
    exact Subtype.ext rfl
  map_mul' := by
    rintro ⟨g,hg⟩ ⟨j,hj⟩
    obtain ⟨f,rfl,_⟩:=hg
    obtain ⟨v,rfl,_⟩:=hj
    exact Subtype.ext rfl

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5CoordinateRestriction_lift (a:ℂ) (p:P) (g:d5CoeffGerm p) :
    d5CoordinateRestriction a p (d5CoordinateLift a p g)=g := by
  rcases g with ⟨g,hg⟩
  obtain ⟨f,rfl,_⟩:=hg
  exact Subtype.ext rfl

private def d5LocalCoordinate (a:ℂ) (p:P) : d5CoeffGerm (a,p) :=
  ⟨((fun z:ℂ×P=>z.1-a):Germ (𝓝 (a,p)) ℂ),
    ⟨fun z=>z.1-a,rfl,Set.univ,isOpen_univ,Set.mem_univ _,
      (contDiff_fst.sub contDiff_const).contDiffOn,
      (differentiable_fst.sub (differentiable_const a)).differentiableOn⟩⟩

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5CoordinateRestriction_coordinate (a:ℂ) (p:P) :
    d5CoordinateRestriction a p (d5LocalCoordinate a p)=0 := by
  apply Subtype.ext
  change ((fun _ :P=>a-a):Germ (𝓝 p) ℂ)=0
  apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall (fun _=>sub_self a)

omit [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5ProductBall_subset {U:Set (ℂ×P)} (hU:IsOpen U) {a:ℂ} {p:P}
    (hp:(a,p)∈U) :
    ∃ r:ℝ,0<r ∧ Metric.ball a r×ˢMetric.ball p r⊆U := by
  obtain ⟨r,hr,hs⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  refine ⟨r,hr,fun q hq=>hs ?_⟩
  apply Metric.mem_ball.mpr
  rw [Prod.dist_eq]
  exact max_lt_iff.mpr ⟨Metric.mem_ball.mp hq.1,Metric.mem_ball.mp hq.2⟩

/-- The kernel of actual restriction is the principal coordinate ideal.
No regular sequence or flatness theorem is imposed as a hypothesis. -/
private theorem d5CoordinateRestriction_exact (a:ℂ) (p:P) (g:d5CoeffGerm (a,p)) :
    d5CoordinateRestriction a p g=0 ↔ ∃ h:d5CoeffGerm (a,p),d5LocalCoordinate a p*h=g := by
  constructor
  · intro hg
    rcases g with ⟨g,hg'⟩
    obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg'
    have h0 : (fun w:P=>f (a,w))=ᶠ[𝓝 p] 0 := by
      have h := congrArg Subtype.val hg
      change ((fun w:P=>f (a,w)):Germ (𝓝 p) ℂ)=0 at h
      exact Germ.coe_eq.mp h
    obtain ⟨T,hTsub,hT,hpT⟩ := mem_nhds_iff.mp h0
    obtain ⟨r,hr,hrsub⟩ := d5ProductBall_subset hU hp
    let W := T∩Metric.ball p r
    have hW:IsOpen W := hT.inter Metric.isOpen_ball
    have hpW : p∈W := ⟨hpT,Metric.mem_ball_self hr⟩
    have hsub : Metric.ball a r×ˢW⊆U := fun z hz=>hrsub ⟨hz.1,hz.2.2⟩
    have hf' : d5CoeffSmooth (Metric.ball a r×ˢW) f := ⟨hf.1.mono hsub,hf.2.mono hsub⟩
    have hdiv := d5CoordinateDivision_spec hW hr hf'
    let S:=Metric.ball a (r/2)×ˢW
    have hS:IsOpen S := Metric.isOpen_ball.prod hW
    have hpS : (a,p)∈S := ⟨Metric.mem_ball_self (by positivity),hpW⟩
    let k:=d5CoordinateDivision f a
    refine ⟨⟨(k:Germ (𝓝 (a,p)) ℂ),⟨k,rfl,S,hS,hpS,hdiv.1⟩⟩,?_⟩
    apply Subtype.ext
    change ((fun z:ℂ×P=>(z.1-a)*k z):Germ (𝓝 (a,p)) ℂ)=(f:Germ (𝓝 (a,p)) ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards [hS.mem_nhds hpS] with z hz
    have hzero : f (a,z.2)=0 := hTsub hz.2.1
    simpa only [hzero,sub_zero] using (hdiv.2 z hz).symm
  · rintro ⟨h,rfl⟩
    rw [map_mul,d5CoordinateRestriction_coordinate,zero_mul]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
/-- The coordinate is a non-zero-divisor on the holomorphic germ ring.
The point on the divisor is recovered from the punctured line by actual
continuity, rather than treating the germ ring as a formal polynomial. -/
private theorem d5LocalCoordinate_regular (a:ℂ) (p:P) (g:d5CoeffGerm (a,p)) :
    d5LocalCoordinate a p*g=0→g=0 := by
  intro hg
  rcases g with ⟨g,hg'⟩
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg'
  have hEq : (fun z:ℂ×P=>(z.1-a)*f z)=ᶠ[𝓝 (a,p)] 0 := by
    have h := congrArg Subtype.val hg
    change ((fun z:ℂ×P=>(z.1-a)*f z):Germ (𝓝 (a,p)) ℂ)=0 at h
    exact Germ.coe_eq.mp h
  obtain ⟨T,hTsub,hT,hpT⟩:=mem_nhds_iff.mp hEq
  obtain ⟨r,hr,hrsub⟩:=d5ProductBall_subset (hU.inter hT) ⟨hp,hpT⟩
  let S:=Metric.ball a r×ˢMetric.ball p r
  have hS:IsOpen S := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hpS:(a,p)∈S := ⟨Metric.mem_ball_self hr,Metric.mem_ball_self hr⟩
  apply Subtype.ext
  change (f:Germ (𝓝 (a,p)) ℂ)=0
  apply Germ.coe_eq.mpr
  filter_upwards [hS.mem_nhds hpS] with z hz
  have hnon (q:ℂ×P) (hq:q∈S) (hne:q.1≠a) : f q=0 :=
    (mul_eq_zero.mp (hTsub (hrsub hq).2)).resolve_left (sub_ne_zero.mpr hne)
  by_cases hza:z.1=a
  · obtain ⟨b,w⟩:=z
    change b=a at hza
    subst b
    have hc' : ContinuousAt f (a,w) :=
      (hf.1.contDiffAt (hU.mem_nhds (hrsub hz).1)).continuousAt
    have hi' : ContinuousAt (fun t:ℂ=>(t,w)) a :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hc : ContinuousAt (fun t:ℂ=>f (t,w)) a := hc'.comp_of_eq hi' rfl
    have he : (fun t:ℂ=>f (t,w))=ᶠ[𝓝[≠] a] 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr),self_mem_nhdsWithin] with t ht hne
      exact hnon (t,w) ⟨ht,hz.2⟩ (by simpa using hne)
    have h1 : Tendsto (fun t:ℂ=>f (t,w)) (𝓝[≠] a) (𝓝 (f (a,w))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t:ℂ=>f (t,w)) (𝓝[≠] a) (𝓝 0) :=
      tendsto_const_nhds.congr' he.symm
    exact tendsto_nhds_unique h1 h2
  · exact hnon z hz hza

end CoordinateGermQuotient

section ActualLocalKoszulAlgebra

variable {R S:Type*} [CommRing R] [CommRing S]

private def d5KoszulPair0 (x y:R) : R→ₗ[R]R×R where
  toFun a:=(x*a,y*a)
  map_add' a b:=by ext <;> simp [mul_add]
  map_smul' a b:=by ext <;> simp [smul_eq_mul] <;> ring

private def d5KoszulPair1 (x y:R) : R×R→ₗ[R]R where
  toFun a:=x*a.2-y*a.1
  map_add' a b:=by simp [mul_add]; ring
  map_smul' a b:=by simp [smul_eq_mul]; ring

/-- Genuine Koszul exactness from one coordinate quotient and
non-zero-divisors on the successive strata. -/
private theorem d5KoszulPair_exact (ρ:R→+*S) (x y:R)
    (hx:∀ a:R,x*a=0→a=0) (hρx:ρ x=0)
    (hker:∀ a:R,ρ a=0↔∃ b:R,x*b=a)
    (hy:∀ b:S,ρ y*b=0→b=0) :
    Function.Exact (d5KoszulPair0 x y) (d5KoszulPair1 x y) := by
  intro q
  rcases q with ⟨a,b⟩
  change x*b-y*a=0 ↔ _
  constructor
  · intro h
    have h' := congrArg ρ h
    simp only [map_sub,map_mul,map_zero,hρx,zero_mul,zero_sub,neg_eq_zero] at h'
    obtain ⟨u,hu⟩:=(hker a).mp (hy _ h')
    refine ⟨u,Prod.ext hu ?_⟩
    have hb : x*(b-y*u)=0 := by rw [←hu] at h; linear_combination h
    have hb' := hx _ hb
    exact (sub_eq_zero.mp hb').symm
  · rintro ⟨u,hu⟩
    have ha : x*u=a := congrArg Prod.fst hu
    have hb : y*u=b := congrArg Prod.snd hu
    rw [←ha,←hb]
    ring

private def d5KoszulTriple0 (x y z:R) : R→ₗ[R](R×R×R) where
  toFun a := (x*a,y*a,z*a)
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' a b := by ext <;> simp [smul_eq_mul] <;> ring

private def d5KoszulTriple1 (x y z:R) : (R×R×R)→ₗ[R](R×R×R) where
  toFun a := (x*a.2.1-y*a.1,x*a.2.2-z*a.1,y*a.2.2-z*a.2.1)
  map_add' a b := by ext <;> simp [mul_add] <;> ring
  map_smul' a b := by ext <;> simp [smul_eq_mul] <;> ring

private def d5KoszulTriple2 (x y z:R) : (R×R×R)→ₗ[R]R where
  toFun a := x*a.2.2-y*a.2.1+z*a.1
  map_add' a b := by simp [mul_add]; ring
  map_smul' a b := by simp [smul_eq_mul]; ring

/-- The actual point Koszul complex is exact in both middle degrees,
with no assumption of exactness for the three-variable complex itself. -/
private theorem d5KoszulTriple_exact (ρ:R→+*S) (x y z:R)
    (hρ:Function.Surjective ρ) (hx:∀ a:R,x*a=0→a=0) (hρx:ρ x=0)
    (hker:∀ a:R,ρ a=0↔∃ b:R,x*b=a)
    (hy:∀ b:S,ρ y*b=0→b=0)
    (hyz:Function.Exact (d5KoszulPair0 (ρ y) (ρ z)) (d5KoszulPair1 (ρ y) (ρ z))) :
    Function.Exact (d5KoszulTriple0 x y z) (d5KoszulTriple1 x y z) ∧
      Function.Exact (d5KoszulTriple1 x y z) (d5KoszulTriple2 x y z) := by
  constructor
  · intro q
    rcases q with ⟨a,b,c⟩
    constructor
    · intro h
      have h1 : d5KoszulPair1 x y (a,b)=0 := congrArg Prod.fst h
      obtain ⟨u,hu⟩ := (d5KoszulPair_exact ρ x y hx hρx hker hy (a,b)).mp h1
      have ha : x*u=a := congrArg Prod.fst hu
      have hb : y*u=b := congrArg Prod.snd hu
      have h2 : x*c-z*a=0 := congrArg (fun v:R×R×R=>v.2.1) h
      have hc : c=z*u := sub_eq_zero.mp (hx _ (by rw [←ha] at h2; linear_combination h2))
      refine ⟨u,Prod.ext ha (Prod.ext hb hc.symm)⟩
    · rintro ⟨u,hu⟩
      rw [←hu]
      apply Prod.ext
      · change x*(y*u)-y*(x*u)=0
        ring
      · apply Prod.ext
        · change x*(z*u)-z*(x*u)=0
          ring
        · change y*(z*u)-z*(y*u)=0
          ring
  · intro q
    rcases q with ⟨a,b,c⟩
    constructor
    · intro h
      change x*c-y*b+z*a=0 at h
      have h' := congrArg ρ h
      simp only [map_add,map_sub,map_mul,hρx,map_zero,zero_mul,zero_sub] at h'
      have hpair : d5KoszulPair1 (ρ y) (ρ z) (ρ a,ρ b)=0 := by
        change ρ y*ρ b-ρ z*ρ a=0
        linear_combination -h'
      obtain ⟨w,hw⟩:=(hyz (ρ a,ρ b)).mp hpair
      obtain ⟨u,rfl⟩:=hρ w
      have ha : ρ y*ρ u=ρ a := congrArg Prod.fst hw
      have hb : ρ z*ρ u=ρ b := congrArg Prod.snd hw
      have ha' : ρ (a-y*u)=0 := by rw [map_sub,map_mul,ha,sub_self]
      have hb' : ρ (b-z*u)=0 := by rw [map_sub,map_mul,hb,sub_self]
      obtain ⟨v,hv⟩:=(hker _).mp ha'
      obtain ⟨w,hw⟩:=(hker _).mp hb'
      have hc : c=y*w-z*v := by
        apply sub_eq_zero.mp
        apply hx
        linear_combination h - y*hw + z*hv
      refine ⟨(-u,v,w),?_⟩
      apply Prod.ext
      · change x*v-y*(-u)=a
        linear_combination hv
      · apply Prod.ext
        · change x*w-z*(-u)=b
          linear_combination hw
        · exact hc.symm
    · rintro ⟨u,hu⟩
      rw [←hu]
      change x*(y*u.2.2-z*u.2.1)-y*(x*u.2.2-z*u.1)+z*(x*u.2.1-y*u.1)=0
      ring

/-- In the top Koszul degree the cohomology is literally the quotient
by the ideal of the corresponding transverse coordinates. -/
private theorem d5KoszulPair_range (x y:R) :
    LinearMap.range (d5KoszulPair1 x y)= (Ideal.span {x,y}:Submodule R R) := by
  apply le_antisymm
  · rintro a ⟨⟨u,v⟩,rfl⟩
    change x*v-y*u∈Ideal.span {x,y}
    apply sub_mem
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · exact ⟨(0,1),by simp [d5KoszulPair1]⟩
    · exact ⟨(-1,0),by simp [d5KoszulPair1]⟩

private theorem d5KoszulTriple_range (x y z:R) :
    LinearMap.range (d5KoszulTriple2 x y z)= (Ideal.span {x,y,z}:Submodule R R) := by
  apply le_antisymm
  · rintro a ⟨⟨u,v,w⟩,rfl⟩
    change x*w-y*v+z*u∈Ideal.span {x,y,z}
    apply add_mem
    · apply sub_mem
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨(0,0,1),by simp [d5KoszulTriple2]⟩
    · exact ⟨(0,-1,0),by simp [d5KoszulTriple2]⟩
    · exact ⟨(1,0,0),by simp [d5KoszulTriple2]⟩

end ActualLocalKoszulAlgebra

section NodalConeModule

variable {R:Type*} [CommRing R]

/-- Presentation obtained from the two transverse-axis Koszul complexes
and the point Koszul complex. The two nonzero evaluations are units
α and β at the glued node. -/
private def d5NodeRelations (x y z:R) (α β:Rˣ) : Submodule R (R×R×R) :=
  Submodule.span R {(0,y,0),(0,z,0),(0,0,x),(0,0,z),
    (x,(α:R),0),(y,0,(β:R)),(z,0,0)}

private def d5NodeIdeal (x y z:R) : Ideal R := Ideal.span {x*y,z}

private def d5NodeReduce (x y _z:R) (α β:Rˣ) : (R×R×R)→ₗ[R]R where
  toFun q:=q.1-q.2.1*x*(↑α⁻¹:R)-q.2.2*y*(↑β⁻¹:R)
  map_add' a b:=by simp; ring
  map_smul' a b:=by simp [smul_eq_mul]; ring

/-- The two unit coefficients make the cone module cyclic; its exact
annihilator is the nodal ideal (xy,z). This is the explicit row and
column reduction used at the six glued nodes, not a dimension count. -/
private def d5NodePresentation (x y z:R) (α β:Rˣ) :
    ((R×R×R)⧸d5NodeRelations x y z α β) ≃ₗ[R] (R⧸(d5NodeIdeal x y z:Submodule R R)) := by
  let T:=d5NodeRelations x y z α β
  let I:=d5NodeIdeal x y z
  let L:=d5NodeReduce x y z α β
  let Φ : (R×R×R)→ₗ[R]R⧸(I:Submodule R R) := (I:Submodule R R).mkQ.comp L
  have hxα : ((α:R)*(↑α⁻¹:R))=1 := α.val_inv
  have hyβ : ((β:R)*(↑β⁻¹:R))=1 := β.val_inv
  have hxy : x*y∈I := Ideal.subset_span (by simp)
  have hz : z∈I := Ideal.subset_span (by simp)
  have hTker : T≤LinearMap.ker Φ := by
    apply Submodule.span_le.mpr
    intro q hq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    change Φ q=0
    change (Submodule.Quotient.mk (L q):R⧸(I:Submodule R R))=0
    rw [Submodule.Quotient.mk_eq_zero]
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change 0-y*x*(↑α⁻¹:R)-0*y*(↑β⁻¹:R)∈I
      simpa [mul_comm y x] using I.neg_mem (I.mul_mem_right (↑α⁻¹:R) hxy)
    · change 0-z*x*(↑α⁻¹:R)-0*y*(↑β⁻¹:R)∈I
      simpa using I.neg_mem (I.mul_mem_right (↑α⁻¹:R) (I.mul_mem_right x hz))
    · change 0-0*x*(↑α⁻¹:R)-x*y*(↑β⁻¹:R)∈I
      simpa using I.neg_mem (I.mul_mem_right (↑β⁻¹:R) hxy)
    · change 0-0*x*(↑α⁻¹:R)-z*y*(↑β⁻¹:R)∈I
      simpa using I.neg_mem (I.mul_mem_right (↑β⁻¹:R) (I.mul_mem_right y hz))
    · have he : L (x,(α:R),0)=0 := by
        change x-(α:R)*x*(↑α⁻¹:R)-0*y*(↑β⁻¹:R)=0
        calc
          _ = x-x*((α:R)*(↑α⁻¹:R)) := by ring
          _ = _ := by rw [hxα,mul_one,sub_self]
      rw [he]
      exact zero_mem _
    · have he : L (y,0,(β:R))=0 := by
        change y-0*x*(↑α⁻¹:R)-(β:R)*y*(↑β⁻¹:R)=0
        calc
          _ = y-y*((β:R)*(↑β⁻¹:R)) := by ring
          _ = _ := by rw [hyβ,mul_one,sub_self]
      rw [he]
      exact zero_mem _
    · simpa [L,d5NodeReduce] using hz
  have hgen1 : (x,(α:R),0)∈T := Submodule.subset_span (by simp)
  have hgen2 : (y,0,(β:R))∈T := Submodule.subset_span (by simp)
  have hgen3 : (0,y,0)∈T := Submodule.subset_span (by simp)
  have hgen4 : (z,0,0)∈T := Submodule.subset_span (by simp)
  let Λ : R→ₗ[R](R×R×R) := (LinearMap.id).prod (0:R→ₗ[R](R×R))
  have hIL : (I:Submodule R R)≤T.comap Λ := by
    apply Submodule.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · change (x*y,0,0)∈T
      have h := T.sub_mem (T.smul_mem y hgen1) (T.smul_mem (α:R) hgen3)
      convert h using 1
      simp [smul_eq_mul,mul_comm]
    · exact hgen4
  have hkerT : LinearMap.ker Φ≤T := by
    rintro ⟨m,u,v⟩ hq
    have hI : L (m,u,v)∈I := by
      change (Submodule.Quotient.mk (L (m,u,v)):R⧸(I:Submodule R R))=0 at hq
      rwa [Submodule.Quotient.mk_eq_zero] at hq
    have hbase : Λ (L (m,u,v))∈T := hIL hI
    have hrel := T.add_mem (T.smul_mem (u*(↑α⁻¹:R)) hgen1) (T.smul_mem (v*(↑β⁻¹:R)) hgen2)
    have he : Λ (L (m,u,v))+
        (u*(↑α⁻¹:R))•(x,(α:R),0)+(v*(↑β⁻¹:R))•(y,0,(β:R))=(m,u,v) := by
      apply Prod.ext
      · change m-u*x*(↑α⁻¹:R)-v*y*(↑β⁻¹:R)+(u*(↑α⁻¹:R))*x+(v*(↑β⁻¹:R))*y=m
        ring
      · apply Prod.ext
        · change 0+(u*(↑α⁻¹:R))*(α:R)+(v*(↑β⁻¹:R))*0=u
          rw [mul_zero,add_zero,zero_add]
          calc
            _ = u*((α:R)*(↑α⁻¹:R)) := by ring
            _ = _ := by rw [hxα,mul_one]
        · change 0+(u*(↑α⁻¹:R))*0+(v*(↑β⁻¹:R))*(β:R)=v
          rw [mul_zero,add_zero,zero_add]
          calc
            _ = v*((β:R)*(↑β⁻¹:R)) := by ring
            _ = _ := by rw [hyβ,mul_one]
    rw [←he,add_assoc]
    exact T.add_mem hbase hrel
  have hsur : Function.Surjective Φ := by
    intro q
    obtain ⟨r,rfl⟩:=Submodule.Quotient.mk_surjective _ q
    refine ⟨(r,0,0),?_⟩
    change Submodule.Quotient.mk (L (r,0,0))=_
    simp [L,d5NodeReduce]
  have hk : T=LinearMap.ker Φ := le_antisymm hTker hkerT
  change ((R×R×R)⧸T)≃ₗ[R]R⧸(I:Submodule R R)
  rw [hk]
  exact Φ.quotKerEquivOfSurjective hsur

end NodalConeModule

section HolomorphicOscillatorKernel

open MeasureTheory

/-- The positive-degree scalar oscillator with the true complex
holomorphic flat parameter b, rather than a real shifted character. -/
private def d5ComplexOscillatorExp (a:ℝ) (b:ℂ) (x y:ℝ) : ℂ :=
  Complex.exp (-(a:ℂ)*((x:ℂ)^2-(y:ℂ)^2)-b*((x:ℂ)-(y:ℂ)))

private def d5ComplexOscillatorMoment (a:ℝ) (b:ℂ) (m:ℕ) (f:ℝ→ℂ) (x:ℝ) : ℂ :=
  ∫ y in (0:ℝ)..x,((y:ℂ)-(x:ℂ))^m*d5ComplexOscillatorExp a b x y*f y

private def d5ComplexOscillatorPrimitive (a:ℝ) (b:ℂ) (f:ℝ→ℂ) (x:ℝ) : ℂ :=
  Complex.exp (-(a:ℂ)*(x:ℂ)^2-b*(x:ℂ)) *
    ∫ y in (0:ℝ)..x,Complex.exp ((a:ℂ)*(y:ℂ)^2+b*(y:ℂ))*f y

private theorem d5ComplexOscillator_formula (a:ℝ) (b:ℂ) (f:ℝ→ℂ) (x:ℝ) :
    d5ComplexOscillatorPrimitive a b f x=d5ComplexOscillatorMoment a b 0 f x := by
  unfold d5ComplexOscillatorPrimitive d5ComplexOscillatorMoment
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [pow_zero,one_mul,←mul_assoc,←Complex.exp_add,d5ComplexOscillatorExp]
  congr 2
  ring

private theorem d5ComplexOscillator_derivative (a:ℝ) (b:ℂ) (f:ℝ→ℂ) (hf:Continuous f) (x:ℝ) :
    HasDerivAt (d5ComplexOscillatorPrimitive a b f)
      (f x-(2*(a:ℂ)*(x:ℂ)+b)*d5ComplexOscillatorPrimitive a b f x) x := by
  let q := fun y:ℝ=>(a:ℂ)*(y:ℂ)^2+b*(y:ℂ)
  let G := fun y:ℝ=>Complex.exp (q y)*f y
  have hReal : Continuous (fun y:ℝ=>(y:ℂ)) := Complex.ofRealCLM.continuous
  have hG : Continuous G := by
    unfold G q
    fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 x)
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hR : HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x := by simpa [id] using (hasDerivAt_id x).ofReal_comp
  have hq : HasDerivAt q (2*(a:ℂ)*(x:ℂ)+b) x := by
    convert ((hR.pow 2).const_mul (a:ℂ)).add (hR.const_mul b) using 1
    ring
  have hE := hq.neg.cexp
  have h := hE.mul hI
  have h' : HasDerivAt (fun t:ℝ=>Complex.exp (-q t)*∫ y in (0:ℝ)..t,G y)
      (Complex.exp (-q x)*G x+(-(2*(a:ℂ)*(x:ℂ)+b)*Complex.exp (-q x))*
        (∫ y in (0:ℝ)..x,G y)) x := by
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have heq : d5ComplexOscillatorPrimitive a b f =
      (fun t:ℝ=>Complex.exp (-q t)*∫ y in (0:ℝ)..t,G y) := by
    funext t
    unfold d5ComplexOscillatorPrimitive q G
    congr 2
    ring
  rw [←heq] at h'
  convert h' using 1
  rw [congrFun heq x]
  have hcancel : Complex.exp (-q x)*G x=f x := by
    unfold G
    rw [←mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
  rw [hcancel]
  ring

/-- Uniform two-sided Gaussian majorization for the genuinely complex
parameter on any compact parameter set. This controls every parameter
derivative by allowing an arbitrary polynomial moment in the kernel. -/
private theorem d5ComplexOscillator_exp_bound {a:ℝ} (ha:0<a) {b:ℂ} {B:ℝ}
    (hB:‖b‖≤B) (x y:ℝ) (hy:y∈uIcc 0 x) :
    ‖d5ComplexOscillatorExp a b x y‖≤Real.exp (B^2/(2*a))*Real.exp (-(a/2)*(x-y)^2) := by
  have hB0 : 0≤B := (norm_nonneg b).trans hB
  have hr : (x-y)^2≤x^2-y^2 := by
    rw [uIcc] at hy
    have hm : 0≤y*(x-y) := by
      by_cases hx:0≤x
      · rw [min_eq_left hx,max_eq_right hx] at hy
        exact mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
      · have hx' : x≤0 := le_of_not_ge hx
        rw [min_eq_right hx',max_eq_left hx'] at hy
        exact mul_nonneg_of_nonpos_of_nonpos hy.2 (sub_nonpos.mpr hy.1)
    nlinarith
  have hA : -(b.re*(x-y))≤B*|x-y| := by
    calc
      _ ≤ |b.re*(x-y)| := neg_le_abs _
      _ = |b.re| * |x-y| := abs_mul _ _
      _ ≤ B*|x-y| := mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm b).trans hB) (abs_nonneg _)
  have hYoung : B*|x-y|≤a/2*(x-y)^2+B^2/(2*a) := by
    have hden : 0<2*a := by positivity
    have hsq : 0≤(a*|x-y|-B)^2 := sq_nonneg _
    have hs : B*|x-y| * (2*a)≤a/2*(x-y)^2*(2*a)+B^2 := by
      rw [←sq_abs (x-y)]
      nlinarith
    calc
      _ = (B*|x-y| * (2*a))/(2*a) := by field_simp
      _ ≤ (a/2*(x-y)^2*(2*a)+B^2)/(2*a) := div_le_div_of_nonneg_right hs hden.le
      _ = _ := by field_simp
  rw [d5ComplexOscillatorExp,Complex.norm_exp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hRe : (-(a:ℂ)*((x:ℂ)^2-(y:ℂ)^2)-b*((x:ℂ)-(y:ℂ))).re=
      -a*(x^2-y^2)-b.re*(x-y) := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_sub,←Complex.ofReal_neg,
      ←Complex.ofReal_mul,←Complex.ofReal_sub]
    simp [pow_two,Complex.mul_re,Complex.sub_re]
  rw [hRe]
  nlinarith [mul_le_mul_of_nonneg_left hr ha.le]

private theorem d5ComplexOscillator_moment_bound {a:ℝ} (ha:0<a) {b:ℂ} {B:ℝ}
    (hB:‖b‖≤B) (m n:ℕ) (f:ℝ→ℂ) {C:ℝ} (_hC:0≤C)
    (hf:∀ y:ℝ,(1+|y|)^n*‖f y‖≤C) (x y:ℝ) (hy:y∈uIcc 0 x) :
    (1+|x|)^n*‖((y:ℂ)-(x:ℂ))^m*d5ComplexOscillatorExp a b x y*f y‖≤
      (C*Real.exp (B^2/(2*a)))*d5OscillatorMajorant (a/2) (n+m) (x-y) := by
  have hE := d5ComplexOscillator_exp_bound ha hB x y hy
  have hw : 1+|x|≤(1+|y|)*(1+|x-y|) := by
    have h := abs_add_le y (x-y)
    rw [show y+(x-y)=x by ring] at h
    nlinarith [mul_nonneg (abs_nonneg y) (abs_nonneg (x-y))]
  have hp := pow_le_pow_left₀ (by positivity:(0:ℝ)≤1+|x|) hw n
  have hm := pow_le_pow_left₀ (abs_nonneg (x-y)) (show |x-y|≤1+|x-y| by linarith) m
  have hdiff : ‖(y:ℂ)-(x:ℂ)‖=|x-y| := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  rw [norm_mul,norm_mul,norm_pow,hdiff]
  calc
    _ ≤ ((1+|y|)*(1+|x-y|))^n*(((1+|x-y|)^m*
      (Real.exp (B^2/(2*a))*Real.exp (-(a/2)*(x-y)^2)))*‖f y‖) := by
        gcongr
    _ = ((1+|y|)^n*‖f y‖)*(Real.exp (B^2/(2*a))*d5OscillatorMajorant (a/2) (n+m) (x-y)) := by
        unfold d5OscillatorMajorant
        rw [mul_pow,pow_add]
        ring
    _ ≤ C*(Real.exp (B^2/(2*a))*d5OscillatorMajorant (a/2) (n+m) (x-y)) :=
      mul_le_mul_of_nonneg_right (hf y) (mul_nonneg (Real.exp_pos _).le (d5OscillatorMajorant_nonneg _ _ _))
    _ = _ := by ring

/-- A single uniform bound works for all b with norm at most B and all
input functions with the same Schwartz weight bound. -/
private theorem d5ComplexOscillatorMoment_weighted {a:ℝ} (ha:0<a) {b:ℂ} {B:ℝ}
    (hB:‖b‖≤B) (m n:ℕ) (f:ℝ→ℂ) (hfc:Continuous f) {C:ℝ} (hC:0≤C)
    (hf:∀ y:ℝ,(1+|y|)^n*‖f y‖≤C) (x:ℝ) :
    (1+|x|)^n*‖d5ComplexOscillatorMoment a b m f x‖≤
      (C*Real.exp (B^2/(2*a)))*(∫ t:ℝ,d5OscillatorMajorant (a/2) (n+m) t) := by
  let D:=C*Real.exp (B^2/(2*a))
  have hD:0≤D := by dsimp [D]; positivity
  let G:=d5OscillatorMajorant (a/2) (n+m)
  have hG := d5OscillatorMajorant_integrable (show 0<a/2 by positivity) (n+m)
  have hG0 := d5OscillatorMajorant_nonneg (a/2) (n+m)
  let W:ℝ:=(1+|x|)^n
  have hW:0≤W := by positivity
  let K:=fun y:ℝ=>((y:ℂ)-(x:ℂ))^m*d5ComplexOscillatorExp a b x y*f y
  have hReal : Continuous (fun y:ℝ=>(y:ℂ)) := Complex.ofRealCLM.continuous
  have hK : Continuous K := by
    unfold K d5ComplexOscillatorExp
    fun_prop
  let J:=Set.uIoc (0:ℝ) x
  have hJ:MeasurableSet J:=measurableSet_uIoc
  have hN:‖d5ComplexOscillatorMoment a b m f x‖≤∫ y in J,‖K y‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have h1:IntegrableOn (fun y=>W*‖K y‖) J :=
    intervalIntegrable_iff.mp ((continuous_const.mul hK.norm).intervalIntegrable 0 x)
  have hGc:Continuous G := by unfold G d5OscillatorMajorant; fun_prop
  have h2:IntegrableOn (fun y=>D*G (x-y)) J :=
    intervalIntegrable_iff.mp ((continuous_const.mul (hGc.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 x)
  have hM : (∫ y in J,W*‖K y‖)≤∫ y in J,D*G (x-y) :=
    setIntegral_mono_on h1 h2 hJ (fun y hy=>d5ComplexOscillator_moment_bound ha hB m n f hC hf x y
      (uIoc_subset_uIcc hy))
  have hTrans : (∫ y in J,G (x-y))≤∫ t:ℝ,G t := by
    change (∫ y in Ioc (min 0 x) (max 0 x),G (x-y))≤_
    rw [←intervalIntegral.integral_of_le (min_le_max:min 0 x≤max 0 x),
      intervalIntegral.integral_comp_sub_left G x,
      intervalIntegral.integral_of_le (sub_le_sub_left (min_le_max:min 0 x≤max 0 x) x)]
    exact setIntegral_le_integral hG (Filter.Eventually.of_forall hG0)
  calc
    W*‖d5ComplexOscillatorMoment a b m f x‖ ≤ W*(∫ y in J,‖K y‖) := mul_le_mul_of_nonneg_left hN hW
    _ = ∫ y in J,W*‖K y‖ := (integral_const_mul W _).symm
    _ ≤ _ := hM
    _ = D*(∫ y in J,G (x-y)) := integral_const_mul D _
    _ ≤ _ := mul_le_mul_of_nonneg_left hTrans hD

end HolomorphicOscillatorKernel

section ActualRelativeChartJets

/-- The holomorphic quotient composed with the actual smooth
Gauss--Manin transport, on its universal vector-space cover. -/
private def d5GMFamily (p:ℂ×AbelianCover 3) : PPAVTotalSpace 3 :=
  ppavQuotient 3 (p.1,ppavGMTransport 3 p.1 p.2)

private theorem d5GMFamily_path (t:ℂ) (w:AbelianCover 3)
    (ht:t∈(ppavPeriodData 3).base) :
    d5GMFamily (t,w)=d5PointPath (⟦w⟧:D5X 3) t := by
  rw [d5PointPath_at _ ht,d5GMFamily,ppavQuotient_of_mem ht,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem d5GMFamily_entry_smoothAt {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W)
    {f:PPAVTotalSpace 3→ℂ}
    (hf:ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W)
    {t:ℂ} {w:AbelianCover 3} (ht:t∈(ppavPeriodData 3).base) (hw:d5GMFamily (t,w)∈W) :
    ContDiffAt ℝ ∞ (fun q:ℂ×AbelianCover 3=>f (d5GMFamily q)) (t,w) := by
  let z := (t,ppavGMTransport 3 t w)
  have hz : z∈(ppavPeriodData 3).base×ˢ(Set.univ:Set (AbelianCover 3)) := ⟨ht,Set.mem_univ _⟩
  have hDom : IsOpen ((ppavPeriodData 3).base×ˢ(Set.univ:Set (AbelianCover 3))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hQ := (ppavQuotient_holomorphic 3).contMDiffAt (hDom.mem_nhds hz)
  have hF := (hf.contMDiffAt (hW.mem_nhds hw)).comp z hQ
  rw [contMDiffAt_iff_contDiffAt] at hF
  have hG : ContDiffAt ℝ ∞ (fun p:ℂ×AbelianCover 3=>(p.1,ppavGMTransport 3 p.1 p.2)) (t,w) :=
    contDiff_fst.contDiffAt.prodMk (d5GMTransport_smooth.contDiffAt
      (hDom.mem_nhds (show (t,w)∈_ from ⟨ht,Set.mem_univ _⟩)))
  have hF' : ContDiffAt ℝ ∞ (fun q:ℂ×AbelianCover 3=>f (ppavQuotient 3 q)) z :=
    hF.restrict_scalars ℝ
  simpa only [Function.comp_def,d5GMFamily] using
    (hF'.comp (t,w) hG)

/-- The derivative in the real unit direction of the complex base
agrees with the genuine complex derivative along the holomorphic path.
This is an equality of actual derivatives, not a formal Taylor symbol. -/
private theorem d5GMFamily_entry_first {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W)
    {f:PPAVTotalSpace 3→ℂ}
    (hf:ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W)
    {t:ℂ} {w:AbelianCover 3} (ht:t∈(ppavPeriodData 3).base) (hw:d5GMFamily (t,w)∈W) :
    fderiv ℝ (fun q:ℂ×AbelianCover 3=>f (d5GMFamily q)) (t,w) (1,0)=
      deriv (fun z=>f (d5PointPath (⟦w⟧:D5X 3) z)) t := by
  let F := fun q:ℂ×AbelianCover 3=>f (d5GMFamily q)
  let h := fun z:ℂ=>f (d5PointPath (⟦w⟧:D5X 3) z)
  have hF := (d5GMFamily_entry_smoothAt hW hf ht hw).differentiableAt (by simp)
  have hPathMem : d5PointPath (⟦w⟧:D5X 3) t∈W := by rwa [d5GMFamily_path t w ht] at hw
  have hH := (hf.contMDiffAt (hW.mem_nhds hPathMem)).comp t
    ((d5PointPath_holo (⟦w⟧:D5X 3)).contMDiffAt (Metric.isOpen_ball.mem_nhds ht))
  rw [contMDiffAt_iff_contDiffAt] at hH
  have hh : DifferentiableAt ℂ h t := hH.differentiableAt (by simp)
  have he : (fun z=>F (z,w))=ᶠ[𝓝 t] h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with z hz
    simp [F,h,d5GMFamily_path z w hz]
  have hS : HasFDerivAt (fun z:ℂ=>F (z,w))
      ((fderiv ℝ F (t,w)).comp (ContinuousLinearMap.inl ℝ ℂ (AbelianCover 3))) t :=
    by
      have hL : HasFDerivAt (fun z:ℂ=>(z,w)) (ContinuousLinearMap.inl ℝ ℂ (AbelianCover 3)) t :=
        hasFDerivAt_prodMk_left t w
      simpa only [Function.comp_def] using
        (HasFDerivAt.comp (f:=fun z:ℂ=>(z,w)) (g:=F) t hF.hasFDerivAt hL)
  have hEq := hS.fderiv.symm.trans he.fderiv_eq
  rw [hh.fderiv_restrictScalars ℝ] at hEq
  have h1 := congrArg (fun L:ℂ→L[ℝ]ℂ=>L 1) hEq
  change fderiv ℝ F (t,w) (1,0)=fderiv ℂ h t 1 at h1
  exact h1

private theorem d5GMFamily_entry_second {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W)
    {f:PPAVTotalSpace 3→ℂ}
    (hf:ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W)
    {t:ℂ} {w:AbelianCover 3} (ht:t∈(ppavPeriodData 3).base) (hw:d5GMFamily (t,w)∈W) :
    fderiv ℝ (fun q:ℂ×AbelianCover 3=>
      fderiv ℝ (fun y:ℂ×AbelianCover 3=>f (d5GMFamily y)) q (1,0)) (t,w) (1,0)=
      iteratedDeriv 2 (fun z=>f (d5PointPath (⟦w⟧:D5X 3) z)) t := by
  let F := fun q:ℂ×AbelianCover 3=>f (d5GMFamily q)
  let h := fun z:ℂ=>f (d5PointPath (⟦w⟧:D5X 3) z)
  let F1 := fun q:ℂ×AbelianCover 3=>fderiv ℝ F q (1,0)
  have hDiff : ContDiffAt ℝ ∞ F (t,w) := d5GMFamily_entry_smoothAt hW hf ht hw
  have hFder : ContDiffAt ℝ ∞ (fderiv ℝ F) (t,w) := hDiff.fderiv_right (by simp)
  let D : ((ℂ×AbelianCover 3)→L[ℝ]ℂ)→L[ℝ]ℂ := ContinuousLinearMap.apply ℝ ℂ (1,0)
  have hF1 : ContDiffAt ℝ ∞ F1 (t,w) := by
    simpa only [Function.comp_def,F1,D,ContinuousLinearMap.apply_apply] using
      (D.contDiff.contDiffAt.comp (t,w) hFder)
  have hPathMem : d5PointPath (⟦w⟧:D5X 3) t∈W := by rwa [d5GMFamily_path t w ht] at hw
  have hH := (hf.contMDiffAt (hW.mem_nhds hPathMem)).comp t
    ((d5PointPath_holo (⟦w⟧:D5X 3)).contMDiffAt (Metric.isOpen_ball.mem_nhds ht))
  rw [contMDiffAt_iff_contDiffAt] at hH
  have hHs : ContDiffAt ℂ ∞ h t := hH
  have h1 : DifferentiableAt ℂ (deriv h) t :=
    (hHs.derivWithin (m:=∞) (by simp)).differentiableAt (by simp)
  have hPathCont := ((d5PointPath_holo (⟦w⟧:D5X 3)).contMDiffAt
    (Metric.isOpen_ball.mem_nhds ht)).continuousAt
  have he : (fun z:ℂ=>F1 (z,w))=ᶠ[𝓝 t] deriv h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht,hPathCont.eventually_mem (hW.mem_nhds hPathMem)] with z hz hzw
    have hmem : d5GMFamily (z,w)∈W := by rwa [d5GMFamily_path z w hz]
    exact d5GMFamily_entry_first hW hf hz hmem
  have hS : HasFDerivAt (fun z:ℂ=>F1 (z,w))
      ((fderiv ℝ F1 (t,w)).comp (ContinuousLinearMap.inl ℝ ℂ (AbelianCover 3))) t :=
    by
      have hL : HasFDerivAt (fun z:ℂ=>(z,w)) (ContinuousLinearMap.inl ℝ ℂ (AbelianCover 3)) t :=
        hasFDerivAt_prodMk_left t w
      simpa only [Function.comp_def] using
        (HasFDerivAt.comp (f:=fun z:ℂ=>(z,w)) (g:=F1) t
          ((hF1.differentiableAt (by simp)).hasFDerivAt) hL)
  have hEq := hS.fderiv.symm.trans he.fderiv_eq
  rw [h1.fderiv_restrictScalars ℝ] at hEq
  have h1' := congrArg (fun L:ℂ→L[ℝ]ℂ=>L 1) hEq
  change fderiv ℝ F1 (t,w) (1,0)=fderiv ℂ (deriv h) t 1 at h1'
  simpa only [F1,F,h,iteratedDeriv_succ,iteratedDeriv_zero,fderiv_apply_one_eq_deriv] using h1'

/-- All three coefficients of the honest transition's Taylor jet are
jointly smooth in the actual central cover. -/
private theorem d5GMFamily_jet_smoothAt {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W)
    {f:PPAVTotalSpace 3→ℂ}
    (hf:ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W)
    {w:AbelianCover 3} (hw:d5GMFamily (0,w)∈W) :
    ContDiffAt ℝ ∞ (fun z:AbelianCover 3=>f (d5PointPath (⟦z⟧:D5X 3) 0)) w ∧
    ContDiffAt ℝ ∞ (fun z:AbelianCover 3=>deriv (fun t=>f (d5PointPath (⟦z⟧:D5X 3) t)) 0) w ∧
    ContDiffAt ℝ ∞ (fun z:AbelianCover 3=>iteratedDeriv 2 (fun t=>f (d5PointPath (⟦z⟧:D5X 3) t)) 0) w := by
  let F:=fun q:ℂ×AbelianCover 3=>f (d5GMFamily q)
  let F1:=fun q:ℂ×AbelianCover 3=>fderiv ℝ F q (1,0)
  let F2:=fun q:ℂ×AbelianCover 3=>fderiv ℝ F1 q (1,0)
  have h0 : (0:ℂ)∈(ppavPeriodData 3).base := Metric.mem_ball_self ppavRadius_pos
  have hF : ContDiffAt ℝ ∞ F (0,w) := d5GMFamily_entry_smoothAt hW hf h0 hw
  let D : ((ℂ×AbelianCover 3)→L[ℝ]ℂ)→L[ℝ]ℂ := ContinuousLinearMap.apply ℝ ℂ (1,0)
  have hF1 : ContDiffAt ℝ ∞ F1 (0,w) := by
    simpa only [Function.comp_def,F1,D,ContinuousLinearMap.apply_apply] using
      (D.contDiff.contDiffAt.comp (0,w) (hF.fderiv_right (m:=∞) (by simp)))
  have hF2 : ContDiffAt ℝ ∞ F2 (0,w) := by
    simpa only [Function.comp_def,F2,D,ContinuousLinearMap.apply_apply] using
      (D.contDiff.contDiffAt.comp (0,w) (hF1.fderiv_right (m:=∞) (by simp)))
  have hWne : ∀ᶠ z in 𝓝 w,d5GMFamily (0,z)∈W := by
    have hC : ContinuousAt (fun z:AbelianCover 3=>d5GMFamily (0,z)) w := by
      have hG : ContinuousAt (fun z:AbelianCover 3=>((0:ℂ),ppavGMTransport 3 0 z)) w :=
        (continuous_const.prodMk (ppavGMTransport 3 0).continuous).continuousAt
      have hQ := ((ppavQuotient_holomorphic 3).contMDiffAt
        ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
          (show ((0:ℂ),ppavGMTransport 3 0 w)∈(ppavPeriodData 3).base×ˢ(Set.univ:Set (AbelianCover 3))
            from ⟨h0,Set.mem_univ _⟩))).continuousAt
      exact ContinuousAt.comp (f:=fun z:AbelianCover 3=>((0:ℂ),ppavGMTransport 3 0 z)) hQ hG
    exact hC.eventually_mem (hW.mem_nhds hw)
  have hIns : ContDiffAt ℝ ∞ (fun z:AbelianCover 3=>((0:ℂ),z)) w :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨(hF.comp w hIns).congr_of_eventuallyEq ?_,
    (hF1.comp w hIns).congr_of_eventuallyEq ?_,
    (hF2.comp w hIns).congr_of_eventuallyEq ?_⟩
  · exact Filter.Eventually.of_forall (fun z=>by dsimp [F]; rw [d5GMFamily_path 0 z h0])
  · filter_upwards [hWne] with z hz
    exact (d5GMFamily_entry_first hW hf h0 hz).symm
  · filter_upwards [hWne] with z hz
    exact (d5GMFamily_entry_second hW hf h0 hz).symm

end ActualRelativeChartJets

section AffineRelativeTaylorDifferential

variable {E I:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

private def d5AffineRelative (v:I→E) (a b:I→ℂ)
    (f:ℂ×E→ℂ) (p:ℂ×E) : ℂ :=
  ∑ i,(a i+p.1*b i)*fderiv ℝ f p (0,v i)

private def d5AffineLinearPart (v:I→E) (b:I→ℂ)
    (f:ℂ×E→ℂ) (p:ℂ×E) : ℂ :=
  ∑ i,b i*fderiv ℝ f p (0,v i)

private def d5BaseDir (f:ℂ×E→ℂ) (p:ℂ×E) : ℂ := fderiv ℝ f p (1,0)

private theorem d5BaseDir_smooth {S:Set (ℂ×E)} (hS:IsOpen S) {f:ℂ×E→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (d5BaseDir f) S :=
  d5CR_dir_smooth hS hf (1,0)

private theorem d5AffineRelative_smooth {S:Set (ℂ×E)} (hS:IsOpen S) {f:ℂ×E→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) (v:I→E) (a b:I→ℂ) :
    ContDiffOn ℝ ∞ (d5AffineRelative v a b f) S := by
  unfold d5AffineRelative
  exact ContDiffOn.sum (fun i _=>(contDiffOn_const.add (contDiff_fst.contDiffOn.mul contDiffOn_const)).mul
    (d5CR_dir_smooth hS hf (0,v i)))

private theorem d5AffineLinearPart_smooth {S:Set (ℂ×E)} (hS:IsOpen S) {f:ℂ×E→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) (v:I→E) (b:I→ℂ) :
    ContDiffOn ℝ ∞ (d5AffineLinearPart v b f) S := by
  unfold d5AffineLinearPart
  exact ContDiffOn.sum (fun i _=>contDiffOn_const.mul (d5CR_dir_smooth hS hf (0,v i)))

/-- Base differentiation of the moving Dolbeault differential:
the exact first-order coefficient is its affine variation. -/
private theorem d5AffineRelative_base_deriv {S:Set (ℂ×E)} (hS:IsOpen S)
    {f:ℂ×E→ℂ} (hf:ContDiffOn ℝ ∞ f S) (v:I→E) (a b:I→ℂ)
    {p:ℂ×E} (hp:p∈S) :
    d5BaseDir (d5AffineRelative v a b f) p =
      d5AffineRelative v a b (d5BaseDir f) p+d5AffineLinearPart v b f p := by
  have hSym := (hf.contDiffAt (hS.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  let F (i:I) := fun q:ℂ×E=>(a i+q.1*b i)*fderiv ℝ f q (0,v i)
  have hA (i:I) : HasFDerivAt (fun q:ℂ×E=>a i+q.1*b i)
      (b i • ContinuousLinearMap.fst ℝ ℂ E) p := by
    have h := (hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).const_smul (b i)
    convert h.const_add (a i) using 1
    funext q
    simp [smul_eq_mul,mul_comm]
  have hB (i:I) : DifferentiableAt ℝ (fun q:ℂ×E=>fderiv ℝ f q (0,v i)) p :=
    ((d5CR_dir_smooth hS hf (0,v i)).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hF (i:I) : HasFDerivAt (F i)
      ((a i+p.1*b i) • fderiv ℝ (fun q:ℂ×E=>fderiv ℝ f q (0,v i)) p+
        (fderiv ℝ f p (0,v i)) • (b i • ContinuousLinearMap.fst ℝ ℂ E)) p :=
    (hA i).mul (hB i).hasFDerivAt
  have hs := (HasFDerivAt.sum (u:=Finset.univ) (fun i _=>hF i)).fderiv
  have heq : d5AffineRelative v a b f = ∑ i,F i := by
    funext q; simp [d5AffineRelative,F,Finset.sum_apply]
  unfold d5BaseDir
  rw [heq,hs]
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.coe_fst',
    smul_eq_mul,mul_one]
  unfold d5AffineRelative d5AffineLinearPart
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [d5CR_dir_derivative hS hf hp,d5CR_dir_derivative hS hf hp,hSym (1,0) (0,v i)]
  ring

private theorem d5AffineLinearPart_base_deriv {S:Set (ℂ×E)} (hS:IsOpen S)
    {f:ℂ×E→ℂ} (hf:ContDiffOn ℝ ∞ f S) (v:I→E) (b:I→ℂ)
    {p:ℂ×E} (hp:p∈S) :
    d5BaseDir (d5AffineLinearPart v b f) p=
      d5AffineLinearPart v b (d5BaseDir f) p := by
  have he (g:ℂ×E→ℂ) : d5AffineRelative v b (0:I→ℂ) g=d5AffineLinearPart v b g := by
    funext q
    simp [d5AffineRelative,d5AffineLinearPart]
  have h := d5AffineRelative_base_deriv hS hf v b (0:I→ℂ) hp
  rw [he,he] at h
  simpa [d5AffineLinearPart,d5BaseDir] using h

private theorem d5AffineRelative_second_deriv {S:Set (ℂ×E)} (hS:IsOpen S)
    {f:ℂ×E→ℂ} (hf:ContDiffOn ℝ ∞ f S) (v:I→E) (a b:I→ℂ)
    {p:ℂ×E} (hp:p∈S) :
    d5BaseDir (d5BaseDir (d5AffineRelative v a b f)) p =
      d5AffineRelative v a b (d5BaseDir (d5BaseDir f)) p+
        2*d5AffineLinearPart v b (d5BaseDir f) p := by
  have he : d5BaseDir (d5AffineRelative v a b f)=ᶠ[𝓝 p]
      (fun q=>d5AffineRelative v a b (d5BaseDir f) q+d5AffineLinearPart v b f q) :=
    Filter.mem_of_superset (hS.mem_nhds hp) (fun q hq=>d5AffineRelative_base_deriv hS hf v a b hq)
  have h1 : DifferentiableAt ℝ (d5AffineRelative v a b (d5BaseDir f)) p :=
    ((d5AffineRelative_smooth hS (d5BaseDir_smooth hS hf) v a b).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (d5AffineLinearPart v b f) p :=
    ((d5AffineLinearPart_smooth hS hf v b).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  change fderiv ℝ (d5BaseDir (d5AffineRelative v a b f)) p (1,0)=_
  rw [he.fderiv_eq,fderiv_fun_add h1 h2,_root_.add_apply]
  change d5BaseDir (d5AffineRelative v a b (d5BaseDir f)) p+
    d5BaseDir (d5AffineLinearPart v b f) p=_
  rw [d5AffineRelative_base_deriv hS (d5BaseDir_smooth hS hf) v a b hp,
    d5AffineLinearPart_base_deriv hS hf v b hp]
  ring

/-- All three formal relative equations are inherited from actual
holomorphic transition functions on a neighbourhood, with the second
Taylor coefficient divided by 2. -/
private theorem d5AffineRelative_jet_closed {S:Set (ℂ×E)} (hS:IsOpen S)
    {f:ℂ×E→ℂ} (hf:ContDiffOn ℝ ∞ f S) (v:I→E) (a b:I→ℂ)
    (hclosed:∀ q∈S,d5AffineRelative v a b f q=0) {p:ℂ×E} (hp:p∈S) :
    d5AffineRelative v a b f p=0 ∧
    d5AffineRelative v a b (d5BaseDir f) p+d5AffineLinearPart v b f p=0 ∧
    d5AffineRelative v a b (d5BaseDir (d5BaseDir f)) p+
      2*d5AffineLinearPart v b (d5BaseDir f) p=0 := by
  have h1 (q:ℂ×E) (hq:q∈S) : d5BaseDir (d5AffineRelative v a b f) q=0 := by
    have he : d5AffineRelative v a b f=ᶠ[𝓝 q] (fun _=>0) :=
      Filter.mem_of_superset (hS.mem_nhds hq) (fun z hz=>hclosed z hz)
    simp [d5BaseDir,he.fderiv_eq]
  have he : d5BaseDir (d5AffineRelative v a b f)=ᶠ[𝓝 p] (fun _=>0) :=
    Filter.mem_of_superset (hS.mem_nhds hp) (fun q hq=>h1 q hq)
  have h2 : d5BaseDir (d5BaseDir (d5AffineRelative v a b f)) p=0 := by
    simp [d5BaseDir,he.fderiv_eq]
  exact ⟨hclosed p hp,(d5AffineRelative_base_deriv hS hf v a b hp).symm.trans (h1 p hp),
    (d5AffineRelative_second_deriv hS hf v a b hp).symm.trans h2⟩

/-- Restricting a smooth function at the central parameter commutes
with its actual real vertical derivative. -/
private theorem d5Relative_restrict_fderiv {S:Set (ℂ×E)} (hS:IsOpen S)
    {f:ℂ×E→ℂ} (hf:ContDiffOn ℝ ∞ f S) {t:ℂ} {w:E} (hp:(t,w)∈S) (u:E) :
    fderiv ℝ (fun z:E=>f (t,z)) w u=fderiv ℝ f (t,w) (0,u) := by
  have h := (hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hh : HasFDerivAt (fun z:E=>f (t,z))
      ((fderiv ℝ f (t,w)).comp (ContinuousLinearMap.inr ℝ ℂ E)) w :=
    h.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
  exact congrArg (fun L:E→L[ℝ]ℂ=>L u) hh.fderiv

end AffineRelativeTaylorDifferential

section GenuineTransitionTaylorEquations

private def d5RelCentralWeight (j:Fin 3) : Unit⊕Fin 3→ℂ :=
  Sum.elim (fun _=>1) (fun i=>-ppavOmega 3 0 i j)

private def d5RelVelocityWeight (j:Fin 3) : Unit⊕Fin 3→ℂ :=
  Sum.elim (fun _=>0) (fun i=>-(ppavVelMat 3 i j:ℂ))

private theorem d5RelativeWeight_affine {t:ℂ} (ht:t∈(ppavPeriodData 3).base)
    (j:Fin 3) (i:Unit⊕Fin 3) :
    d5RelBasicWeight t j i=d5RelCentralWeight j i+t*d5RelVelocityWeight j i := by
  cases i with
  | inl i => simp [d5RelBasicWeight,d5RelCentralWeight,d5RelVelocityWeight]
  | inr i =>
    have hΩ : ppavOmega 3 t i j=ppavOmega 3 0 i j+t*(ppavVelMat 3 i j:ℂ) := by
      rw [ppavOmega_of_mem ht,ppavOmega_zero]
      rfl
    simp only [d5RelBasicWeight,d5RelCentralWeight,d5RelVelocityWeight,Sum.elim_inr,hΩ]
    ring

private theorem d5AffineRelative_actual {S:Set (ℂ×AbelianCover 3)} (hS:IsOpen S)
    {f:ℂ×AbelianCover 3→ℂ} (hf:ContDiffOn ℝ ∞ f S)
    {t:ℂ} {w:AbelianCover 3} (hp:(t,w)∈S)
    (ht:t∈(ppavPeriodData 3).base) (j:Fin 3) :
    d5AffineRelative (d5RelBasicVector j) (d5RelCentralWeight j) (d5RelVelocityWeight j)
      f (t,w)=d5RelativeD t j (fun z=>f (t,z)) w := by
  rw [d5RelativeD_as_const]
  unfold d5AffineRelative d5ConstDiff
  apply Finset.sum_congr rfl
  intro i hi
  rw [d5RelativeWeight_affine ht j i,d5Relative_restrict_fderiv hS hf hp]

private theorem d5AffineVelocity_actual {S:Set (ℂ×AbelianCover 3)} (hS:IsOpen S)
    {f:ℂ×AbelianCover 3→ℂ} (hf:ContDiffOn ℝ ∞ f S)
    {t:ℂ} {w:AbelianCover 3} (hp:(t,w)∈S) (j:Fin 3) :
    d5AffineLinearPart (d5RelBasicVector j) (d5RelVelocityWeight j) f (t,w)=
      d5RelativeVelocity j (fun z=>f (t,z)) w := by
  unfold d5AffineLinearPart d5RelativeVelocity
  rw [Fintype.sum_sum_type]
  simp only [d5RelVelocityWeight,d5RelBasicVector,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,
    zero_mul,zero_add,neg_mul,Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [d5Relative_restrict_fderiv hS hf hp]

private def d5GMChartDomain (W:Set (PPAVTotalSpace 3)) : Set (ℂ×AbelianCover 3) :=
  {q | q.1∈(ppavPeriodData 3).base ∧ d5GMFamily q∈W}

private theorem d5GMChartDomain_open {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W) :
    IsOpen (d5GMChartDomain W) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  rcases q with ⟨t,w⟩
  have ht : t∈(ppavPeriodData 3).base := hq.1
  have hw : d5GMFamily (t,w)∈W := hq.2
  let S := (ppavPeriodData 3).base×ˢ(Set.univ:Set (AbelianCover 3))
  have hS : IsOpen S := Metric.isOpen_ball.prod isOpen_univ
  have hG : ContinuousAt (fun q:ℂ×AbelianCover 3=>(q.1,ppavGMTransport 3 q.1 q.2)) (t,w) :=
    (continuous_fst.continuousAt.prodMk (d5GMTransport_smooth.contDiffAt
      (hS.mem_nhds ⟨ht,Set.mem_univ _⟩)).continuousAt)
  have hQ := ((ppavQuotient_holomorphic 3).contMDiffAt
    (hS.mem_nhds (show (t,ppavGMTransport 3 t w)∈S from ⟨ht,Set.mem_univ _⟩))).continuousAt
  have hComp : ContinuousAt d5GMFamily (t,w) := by
    change ContinuousAt (fun q:ℂ×AbelianCover 3=>ppavQuotient 3 (q.1,ppavGMTransport 3 q.1 q.2)) (t,w)
    exact ContinuousAt.comp (f:=fun q:ℂ×AbelianCover 3=>(q.1,ppavGMTransport 3 q.1 q.2))
      (g:=ppavQuotient 3) hQ hG
  apply Filter.mem_of_superset (Filter.inter_mem (hS.mem_nhds ⟨ht,Set.mem_univ _⟩)
    (hComp.eventually_mem (hW.mem_nhds hw)))
  intro q hq
  exact ⟨hq.1.1,hq.2⟩

/-- Actual Taylor coefficients, at the moving holomorphic section with
the fixed real central lattice marking. The second coefficient is
already normalized by 1/2. -/
private def d5GMEntry0 (f:PPAVTotalSpace 3→ℂ) (w:AbelianCover 3) : ℂ :=
  f (d5GMFamily (0,w))

private def d5GMEntry1 (f:PPAVTotalSpace 3→ℂ) (w:AbelianCover 3) : ℂ :=
  d5BaseDir (fun q:ℂ×AbelianCover 3=>f (d5GMFamily q)) (0,w)

private def d5GMEntry2 (f:PPAVTotalSpace 3→ℂ) (w:AbelianCover 3) : ℂ :=
  (1/2:ℂ)*d5BaseDir (d5BaseDir (fun q:ℂ×AbelianCover 3=>f (d5GMFamily q))) (0,w)

/-- True holomorphic transition functions satisfy the exact three
relative Taylor differential identities on the central cover. These
are the identities needed to make the actual Čech jet gluing compatible
with the differential. -/
private theorem d5GMEntry_jet_closed {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W)
    {f:PPAVTotalSpace 3→ℂ}
    (hf:ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W)
    {w:AbelianCover 3} (hw:d5GMFamily (0,w)∈W) (j:Fin 3) :
    d5RelativeD 0 j (d5GMEntry0 f) w=0 ∧
    d5RelativeD 0 j (d5GMEntry1 f) w+d5RelativeVelocity j (d5GMEntry0 f) w=0 ∧
    d5RelativeD 0 j (d5GMEntry2 f) w+d5RelativeVelocity j (d5GMEntry1 f) w=0 := by
  let F:=fun q:ℂ×AbelianCover 3=>f (d5GMFamily q)
  let S:=d5GMChartDomain W
  have hS : IsOpen S := d5GMChartDomain_open hW
  have hF : ContDiffOn ℝ ∞ F S := by
    intro q hq
    exact (d5GMFamily_entry_smoothAt hW hf hq.1 hq.2).contDiffWithinAt
  have hF1 := d5BaseDir_smooth hS hF
  have hF2 := d5BaseDir_smooth hS hF1
  have h0 : (0:ℂ)∈(ppavPeriodData 3).base := Metric.mem_ball_self ppavRadius_pos
  have hp : ((0:ℂ),w)∈S := ⟨h0,hw⟩
  have hclosed (q:ℂ×AbelianCover 3) (hq:q∈S) :
      d5AffineRelative (d5RelBasicVector j) (d5RelCentralWeight j) (d5RelVelocityWeight j) F q=0 := by
    rcases q with ⟨t,z⟩
    rw [d5AffineRelative_actual hS hF hq hq.1 j]
    exact d5RelativeD_transition hq.1 j z hW hf hq.2
  obtain ⟨hA,hB,hC⟩ := d5AffineRelative_jet_closed hS hF
    (d5RelBasicVector j) (d5RelCentralWeight j) (d5RelVelocityWeight j) hclosed hp
  rw [d5AffineRelative_actual hS hF hp h0 j] at hA
  rw [d5AffineRelative_actual hS hF1 hp h0 j,d5AffineVelocity_actual hS hF hp j] at hB
  rw [d5AffineRelative_actual hS hF2 hp h0 j,d5AffineVelocity_actual hS hF1 hp j] at hC
  refine ⟨hA,hB,?_⟩
  have hSmooth : DifferentiableAt ℝ (fun z:AbelianCover 3=>d5BaseDir (d5BaseDir F) (0,z)) w := by
    have hIns : ContDiffAt ℝ ∞ (fun z:AbelianCover 3=>((0:ℂ),z)) w :=
      contDiffAt_const.prodMk contDiffAt_id
    have hh := (hF2.contDiffAt (hS.mem_nhds hp)).comp w hIns
    exact hh.differentiableAt (by simp)
  have hScale : d5RelativeD 0 j (d5GMEntry2 f) w=
      (1/2:ℂ)*d5RelativeD 0 j (fun z=>d5BaseDir (d5BaseDir F) (0,z)) w := by
    have he : d5GMEntry2 f=(fun z=> (1/2:ℂ) • d5BaseDir (d5BaseDir F) (0,z)) := by
      funext z
      simp [d5GMEntry2,F,smul_eq_mul]
    rw [he]
    unfold d5RelativeD
    rw [fderiv_fun_const_smul hSmooth]
    simp only [_root_.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hScale]
  change _+(d5RelativeVelocity j (fun z=>d5BaseDir F (0,z)) w)=0
  linear_combination (1/2:ℂ)*hC

end GenuineTransitionTaylorEquations

section ActualJetCoefficientEquivalence

open Polynomial

/-- Coefficient expansion of the actual quotient by X^3. -/
private def d5JetPoly (q:d5Triple ℂ) : ℂ[X] :=
  C q.1+C q.2.1*X+C q.2.2*X^2

private def d5JetPack (q:d5Triple ℂ) : d5JetRing :=
  Ideal.Quotient.mk d5JetIdeal (d5JetPoly q)

private theorem d5JetPack_eq (q:d5Triple ℂ) :
    d5JetPack q=algebraMap ℂ d5JetRing q.1+
      algebraMap ℂ d5JetRing q.2.1*d5JetT+
      algebraMap ℂ d5JetRing q.2.2*d5JetT^2 := by
  simp only [d5JetPack,d5JetPoly,map_add,map_mul,map_pow,d5JetT]
  rfl

private theorem d5JetPoly_coeff0 (q:d5Triple ℂ) : (d5JetPoly q).coeff 0=q.1 := by
  simp [d5JetPoly]

private theorem d5JetPoly_coeff1 (q:d5Triple ℂ) : (d5JetPoly q).coeff 1=q.2.1 := by
  simp [d5JetPoly]

private theorem d5JetPoly_coeff2 (q:d5Triple ℂ) : (d5JetPoly q).coeff 2=q.2.2 := by
  simp [d5JetPoly]

private theorem d5JetPack_injective : Function.Injective d5JetPack := by
  intro u v h
  have hmem : d5JetPoly u-d5JetPoly v∈d5JetIdeal := Ideal.Quotient.eq.mp h
  have hdiv : (X:ℂ[X])^3 ∣ d5JetPoly u-d5JetPoly v :=
    Ideal.mem_span_singleton.mp hmem
  have hc := Polynomial.X_pow_dvd_iff.mp hdiv
  apply Prod.ext
  · simpa only [Polynomial.coeff_sub,d5JetPoly_coeff0,sub_eq_zero] using hc 0 (by norm_num)
  · apply Prod.ext
    · simpa only [Polynomial.coeff_sub,d5JetPoly_coeff1,sub_eq_zero] using hc 1 (by norm_num)
    · simpa only [Polynomial.coeff_sub,d5JetPoly_coeff2,sub_eq_zero] using hc 2 (by norm_num)

private theorem d5JetPack_surjective : Function.Surjective d5JetPack := by
  intro q
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective q
  let v:d5Triple ℂ:=(p.coeff 0,p.coeff 1,p.coeff 2)
  refine ⟨v,?_⟩
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  have h : n=0∨n=1∨n=2 := by omega
  rcases h with rfl|rfl|rfl
  · simp [v,Polynomial.coeff_sub,d5JetPoly_coeff0]
  · simp [v,Polynomial.coeff_sub,d5JetPoly_coeff1]
  · simp [v,Polynomial.coeff_sub,d5JetPoly_coeff2]

private def d5JetPackLinear : d5Triple ℂ→ₗ[ℂ]d5JetRing where
  toFun:=d5JetPack
  map_add' a b:=by
    rw [d5JetPack_eq,d5JetPack_eq,d5JetPack_eq]
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    ring
  map_smul' c a:=by
    change (Submodule.Quotient.mk (d5JetPoly (c*a.1,c*a.2.1,c*a.2.2)):d5JetRing)=
      c • (Submodule.Quotient.mk (d5JetPoly a):d5JetRing)
    rw [←Submodule.Quotient.mk_smul]
    congr 1
    unfold d5JetPoly
    rw [Polynomial.smul_eq_C_mul]
    simp only [Polynomial.C_mul]
    ring

private def d5JetCoefficientEquiv : d5Triple ℂ≃ₗ[ℂ]d5JetRing :=
  LinearEquiv.ofBijective d5JetPackLinear ⟨d5JetPack_injective,d5JetPack_surjective⟩

private def d5JetUnpack : d5JetRing→ₗ[ℂ]d5Triple ℂ :=
  d5JetCoefficientEquiv.symm.toLinearMap

private theorem d5JetUnpack_pack (q:d5Triple ℂ) : d5JetUnpack (d5JetPack q)=q :=
  d5JetCoefficientEquiv.symm_apply_apply q

private theorem d5JetPack_unpack (q:d5JetRing) : d5JetPack (d5JetUnpack q)=q :=
  d5JetCoefficientEquiv.apply_symm_apply q

private def d5JetTripleMul (u v:d5Triple ℂ) : d5Triple ℂ :=
  (u.1*v.1,u.1*v.2.1+u.2.1*v.1,u.1*v.2.2+u.2.1*v.2.1+u.2.2*v.1)

private theorem d5JetPack_mul (u v:d5Triple ℂ) :
    d5JetPack (d5JetTripleMul u v)=d5JetPack u*d5JetPack v := by
  simp only [d5JetPack_eq,d5JetTripleMul,map_add,map_mul]
  ring_nf
  simp only [d5JetT_cube,d5JetT_four,zero_mul,mul_zero,add_zero]

private theorem d5JetUnpack_mul (u v:d5JetRing) :
    d5JetUnpack (u*v)=d5JetTripleMul (d5JetUnpack u) (d5JetUnpack v) := by
  apply d5JetPack_injective
  rw [d5JetPack_unpack,d5JetPack_mul,d5JetPack_unpack,d5JetPack_unpack]

private theorem d5JetUnpack_algMap (c:ℂ) :
    d5JetUnpack (algebraMap ℂ d5JetRing c)=(c,0,0) := by
  apply d5JetPack_injective
  rw [d5JetPack_unpack,d5JetPack_eq]
  simp

private theorem d5JetUnpack_T : d5JetUnpack d5JetT=(0,1,0) := by
  apply d5JetPack_injective
  rw [d5JetPack_unpack,d5JetPack_eq]
  simp

private theorem d5JetUnpack_taylor (f:ℂ→ℂ) :
    d5JetUnpack (d5TaylorJet f)=(f 0,deriv f 0,(1/2:ℂ)*iteratedDeriv 2 f 0) := by
  apply d5JetPack_injective
  rw [d5JetPack_unpack,d5JetPack_eq]
  rfl

end ActualJetCoefficientEquivalence

section ActualSmoothJetGauge

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def d5JetSmoothAt (f:E→d5JetRing) (x:E) : Prop :=
  ContDiffAt ℝ ∞ (fun y=> (d5JetUnpack (f y)).1) x ∧
  ContDiffAt ℝ ∞ (fun y=> (d5JetUnpack (f y)).2.1) x ∧
  ContDiffAt ℝ ∞ (fun y=> (d5JetUnpack (f y)).2.2) x

private theorem d5JetSmoothAt_pack {f0 f1 f2:E→ℂ} {x:E}
    (h0:ContDiffAt ℝ ∞ f0 x) (h1:ContDiffAt ℝ ∞ f1 x) (h2:ContDiffAt ℝ ∞ f2 x) :
    d5JetSmoothAt (fun y=>d5JetPack (f0 y,f1 y,f2 y)) x := by
  simpa only [d5JetSmoothAt,d5JetUnpack_pack] using And.intro h0 (And.intro h1 h2)

private theorem d5JetSmoothAt_const (x:E) (c:d5JetRing) : d5JetSmoothAt (fun _=>c) x :=
  ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const⟩

private theorem d5JetSmoothAt_congr {f g:E→d5JetRing} {x:E}
    (hf:d5JetSmoothAt f x) (h:g=ᶠ[𝓝 x] f) : d5JetSmoothAt g x :=
  ⟨hf.1.congr_of_eventuallyEq (h.fun_comp (fun q=>(d5JetUnpack q).1)),
    hf.2.1.congr_of_eventuallyEq (h.fun_comp (fun q=>(d5JetUnpack q).2.1)),
    hf.2.2.congr_of_eventuallyEq (h.fun_comp (fun q=>(d5JetUnpack q).2.2))⟩

private theorem d5JetSmoothAt_algMap {f:E→ℂ} {x:E} (hf:ContDiffAt ℝ ∞ f x) :
    d5JetSmoothAt (fun y=>algebraMap ℂ d5JetRing (f y)) x := by
  simp only [d5JetSmoothAt,d5JetUnpack_algMap]
  exact ⟨hf,contDiffAt_const,contDiffAt_const⟩

private theorem d5JetSmoothAt_add {f g:E→d5JetRing} {x:E}
    (hf:d5JetSmoothAt f x) (hg:d5JetSmoothAt g x) : d5JetSmoothAt (fun y=>f y+g y) x := by
  simp only [d5JetSmoothAt,map_add,Prod.fst_add,Prod.snd_add]
  exact ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.add hg.2.2⟩

private theorem d5JetSmoothAt_neg {f:E→d5JetRing} {x:E}
    (hf:d5JetSmoothAt f x) : d5JetSmoothAt (fun y=>-f y) x := by
  simp only [d5JetSmoothAt,map_neg,Prod.fst_neg,Prod.snd_neg]
  exact ⟨hf.1.neg,hf.2.1.neg,hf.2.2.neg⟩

private theorem d5JetSmoothAt_mul {f g:E→d5JetRing} {x:E}
    (hf:d5JetSmoothAt f x) (hg:d5JetSmoothAt g x) : d5JetSmoothAt (fun y=>f y*g y) x := by
  simp only [d5JetSmoothAt,d5JetUnpack_mul,d5JetTripleMul]
  exact ⟨hf.1.mul hg.1,(hf.1.mul hg.2.1).add (hf.2.1.mul hg.1),
    ((hf.1.mul hg.2.2).add (hf.2.1.mul hg.2.1)).add (hf.2.2.mul hg.1)⟩

private theorem d5JetSmoothAt_sum {I:Type*} (s:Finset I) (f:I→E→d5JetRing) {x:E}
    (hf:∀ i∈s,d5JetSmoothAt (f i) x) : d5JetSmoothAt (fun y=>∑ i∈s,f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d5JetSmoothAt_const (E:=E) x 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact d5JetSmoothAt_add (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

private def d5JetMatSmoothAt {I J:Type*} (F:E→Matrix I J d5JetRing) (x:E) : Prop :=
  ∀ i j,d5JetSmoothAt (fun y=>F y i j) x

private theorem d5JetMatSmoothAt_const {I J:Type*} (x:E) (M:Matrix I J d5JetRing) :
    d5JetMatSmoothAt (fun _=>M) x := fun i j=>d5JetSmoothAt_const x (M i j)

private theorem d5JetMatSmoothAt_mul {I J K:Type*} [Fintype J]
    {F:E→Matrix I J d5JetRing} {G:E→Matrix J K d5JetRing} {x:E}
    (hf:d5JetMatSmoothAt F x) (hg:d5JetMatSmoothAt G x) :
    d5JetMatSmoothAt (fun y=>F y*G y) x := by
  intro i k
  simp only [Matrix.mul_apply]
  exact d5JetSmoothAt_sum Finset.univ _ (fun j _=>d5JetSmoothAt_mul (hf i j) (hg j k))

private theorem d5JetMatSmoothAt_add {I J:Type*}
    {F G:E→Matrix I J d5JetRing} {x:E}
    (hf:d5JetMatSmoothAt F x) (hg:d5JetMatSmoothAt G x) :
    d5JetMatSmoothAt (fun y=>F y+G y) x := fun i j=>d5JetSmoothAt_add (hf i j) (hg i j)

private theorem d5JetMatSmoothAt_sub {I J:Type*}
    {F G:E→Matrix I J d5JetRing} {x:E}
    (hf:d5JetMatSmoothAt F x) (hg:d5JetMatSmoothAt G x) :
    d5JetMatSmoothAt (fun y=>F y-G y) x := by
  intro i j
  simpa only [Matrix.sub_apply,sub_eq_add_neg] using d5JetSmoothAt_add (hf i j) (d5JetSmoothAt_neg (hg i j))

private theorem d5JetMatSmoothAt_smul {I J:Type*}
    {c:E→d5JetRing} {F:E→Matrix I J d5JetRing} {x:E}
    (hc:d5JetSmoothAt c x) (hf:d5JetMatSmoothAt F x) :
    d5JetMatSmoothAt (fun y=>c y • F y) x := fun i j=>d5JetSmoothAt_mul hc (hf i j)

private theorem d5JetEntrySmoothAt_path {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W)
    {f:PPAVTotalSpace 3→ℂ}
    (hf:ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W)
    {w:AbelianCover 3} (hw:d5GMFamily (0,w)∈W) :
    d5JetSmoothAt (fun z=>d5TaylorJet (fun t=>f (d5PointPath (⟦z⟧:D5X 3) t))) w := by
  obtain ⟨h0,h1,h2⟩:=d5GMFamily_jet_smoothAt hW hf hw
  simp only [d5JetSmoothAt,d5JetUnpack_taylor]
  exact ⟨h0,h1,contDiffAt_const.mul h2⟩

end ActualSmoothJetGauge

section NativeCechAveragingSmooth

private def d5CentralCoverPoint (w:AbelianCover 3) : PPAVTotalSpace 3 :=
  (ppavAnalyticTotalSpace 3).ι 0 (⟦w⟧:D5X 3)

private theorem d5CentralCoverPoint_GM (w:AbelianCover 3) :
    d5CentralCoverPoint w=d5GMFamily (0,w) := by
  rw [d5CentralCoverPoint, d5GMFamily_path 0 w (Metric.mem_ball_self ppavRadius_pos),d5PointPath_zero]

/-- The finite compact central partition gives a genuinely smooth
averaging gauge on every extension patch. All the functions are
evaluated on the actual universal cover. Nonoverlap terms are
identically zero on a neighbourhood, by subordinate support. -/
private theorem d5CechGauge_cover_smooth {I:Type} [Fintype I]
    (W:I→Set (PPAVTotalSpace 3))
    (M:I→I→PPAVTotalSpace 3→Matrix (Fin 4) (Fin 4) ℂ)
    (hW:∀ i,IsOpen (W i))
    (hM:∀ i j a b,ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y=>M i j y a b) (W i∩W j)) :
    let L:=(ppavPeriodData 3).L₀
    letI : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace L
    ∀ ρ:SmoothPartitionOfUnity I 𝓘(ℝ,AbelianCover 3) (D5X 3) Set.univ,
      (∀ i,tsupport (ρ i)⊆(ppavAnalyticTotalSpace 3).ι 0 ⁻¹' W i) →
      ∀ i w,d5CentralCoverPoint w∈W i→
      d5JetMatSmoothAt (fun z:AbelianCover 3=>
        d5CechGauge (fun j=>(ρ j (⟦z⟧:D5X 3):ℂ))
          (fun j k=>d5MatrixJet (fun t=>M j k (d5PointPath (⟦z⟧:D5X 3) t)))
          (fun j k=>M j k (d5CentralCoverPoint z)) i) w := by
  dsimp only
  let L:=(ppavPeriodData 3).L₀
  let _ : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ,AbelianCover 3) ∞ (D5X 3) := torus_isRealManifold L
  intro ρ hρ i w hi a b
  let χ (j:I) := fun z:AbelianCover 3=>(ρ j (⟦z⟧:D5X 3):ℂ)
  let J (j k:I) := fun z:AbelianCover 3=>d5MatrixJet (fun t=>M j k (d5PointPath (⟦z⟧:D5X 3) t))
  let C (j k:I) := fun z:AbelianCover 3=>d5MatrixJetCentral (M j k (d5CentralCoverPoint z))
  have hχ (j:I) : ContDiff ℝ ∞ (χ j) := by
    have hProj : ContMDiff 𝓘(ℝ,AbelianCover 3) 𝓘(ℝ,AbelianCover 3) ∞
      (QuotientAddGroup.mk (s:=L.toAddSubgroup)) := torus_projection_smooth L
    have h := (ρ j).contMDiff.comp hProj
    rw [contMDiff_iff_contDiff] at h
    change ContDiff ℝ ∞ (fun z:AbelianCover 3=>Complex.ofRealCLM (ρ j (⟦z⟧:D5X 3)))
    exact Complex.ofRealCLM.contDiff.comp h
  simp only [d5CechGauge,Matrix.sum_apply]
  change d5JetSmoothAt (fun z=>∑ j,
    (algebraMap ℂ d5JetRing (χ j z) • (J i j z*C j i z)) a b) w
  exact d5JetSmoothAt_sum Finset.univ _ (fun j _=>by
    by_cases hj:d5CentralCoverPoint w∈W j
    · have hJ : d5JetMatSmoothAt (J i j) w := by
        intro c d
        exact d5JetEntrySmoothAt_path ((hW i).inter (hW j)) (hM i j c d)
          (by rw [←d5CentralCoverPoint_GM]; exact ⟨hi,hj⟩)
      have hC : d5JetMatSmoothAt (C j i) w := by
        intro c d
        apply d5JetSmoothAt_algMap
        have h := (d5GMFamily_jet_smoothAt ((hW j).inter (hW i)) (hM j i c d)
          (w:=w) (by rw [←d5CentralCoverPoint_GM]; exact ⟨hj,hi⟩)).1
        simpa [d5CentralCoverPoint,d5PointPath_zero] using h
      exact d5JetMatSmoothAt_smul (d5JetSmoothAt_algMap (hχ j).contDiffAt)
        (d5JetMatSmoothAt_mul hJ hC) a b
    · have hn : (⟦w⟧:D5X 3)∉tsupport (ρ j) := fun hw=>hj (hρ j hw)
      have hq : Continuous (fun z:AbelianCover 3=>(⟦z⟧:D5X 3)) := QuotientAddGroup.continuous_mk
      have hc : IsClosed (tsupport (ρ j)) := isClosed_closure
      have he : ∀ᶠ z in 𝓝 w,(⟦z⟧:D5X 3)∉tsupport (ρ j) :=
        hq.continuousAt.eventually_mem (hc.isOpen_compl.mem_nhds hn)
      apply d5JetSmoothAt_congr (d5JetSmoothAt_const w 0)
      filter_upwards [he] with z hz
      have hzero : ρ j (⟦z⟧:D5X 3)=0 := by
        by_contra h
        exact hz (subset_closure h)
      simp [χ,hzero])

end NativeCechAveragingSmooth

section TrueJetRelativeDerivative

private theorem d5ConstDiff_addAt {I E:Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v:I→E) (c:I→ℂ)
    {f g:E→ℂ} {w:E} (hf:DifferentiableAt ℝ f w) (hg:DifferentiableAt ℝ g w) :
    d5ConstDiff v c (fun z=>f z+g z) w=d5ConstDiff v c f w+d5ConstDiff v c g w := by
  unfold d5ConstDiff
  rw [fderiv_fun_add hf hg,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [_root_.add_apply,mul_add]

private theorem d5ConstDiff_mulAt {I E:Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v:I→E) (c:I→ℂ)
    {f g:E→ℂ} {w:E} (hf:DifferentiableAt ℝ f w) (hg:DifferentiableAt ℝ g w) :
    d5ConstDiff v c (fun z=>f z*g z) w=f w*d5ConstDiff v c g w+g w*d5ConstDiff v c f w := by
  unfold d5ConstDiff
  rw [fderiv_fun_mul hf hg,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

private theorem d5ConstDiff_smoothAt {I E:Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v:I→E) (c:I→ℂ)
    {f:E→ℂ} {w:E} (hf:ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (d5ConstDiff v c f) w := by
  let L (i:I) : (E→L[ℝ]ℂ)→L[ℝ]ℂ := ContinuousLinearMap.apply ℝ ℂ (v i)
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ f) w := hf.fderiv_right (by simp)
  have h (i:I) : ContDiffAt ℝ ∞ (fun z=>c i*fderiv ℝ f z (v i)) w :=
    contDiffAt_const.mul (by simpa only [Function.comp_def,L,ContinuousLinearMap.apply_apply] using
      ((L i).contDiff.contDiffAt.comp w hD))
  unfold d5ConstDiff
  exact ContDiffAt.sum (fun i _=>h i)

private theorem d5ConstDiff_derivAt {I E:Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v:I→E) (c:I→ℂ)
    {f:E→ℂ} {w:E} (hf:ContDiffAt ℝ ∞ f w) (u:E) :
    fderiv ℝ (d5ConstDiff v c f) w u=∑ i,c i*(fderiv ℝ (fderiv ℝ f) w u) (v i) := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ f) w := hf.fderiv_right (by simp)
  have hdf := hD.differentiableAt (by simp)
  let A (i:I) : E→L[ℝ]ℂ :=
    c i • ((ContinuousLinearMap.apply ℝ ℂ (v i)).comp (fderiv ℝ (fderiv ℝ f) w))
  have hA (i:I) : HasFDerivAt (fun z=>c i*fderiv ℝ f z (v i)) (A i) w := by
    have he := (ContinuousLinearMap.apply ℝ ℂ (v i)).hasFDerivAt.comp w hdf.hasFDerivAt
    convert he.const_smul (c i) using 1
    funext z
    simp [Function.comp_def,smul_eq_mul]
  have h := (HasFDerivAt.sum (u:=Finset.univ) (fun i _=>hA i)).fderiv
  have heq : d5ConstDiff v c f=∑ i,fun z=>c i*fderiv ℝ f z (v i) := by
    funext z; simp [d5ConstDiff,Finset.sum_apply]
  rw [heq,h]
  simp only [_root_.sum_apply,A,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,smul_eq_mul]

private theorem d5ConstDiff_commAt {I J E:Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v:I→E) (c:I→ℂ) (u:J→E) (a:J→ℂ)
    {f:E→ℂ} {w:E} (hf:ContDiffAt ℝ ∞ f w) :
    d5ConstDiff v c (d5ConstDiff u a f) w=d5ConstDiff u a (d5ConstDiff v c f) w := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  change (∑ i,c i*fderiv ℝ (d5ConstDiff u a f) w (v i))=
    ∑ j,a j*fderiv ℝ (d5ConstDiff v c f) w (u j)
  simp_rw [d5ConstDiff_derivAt _ _ hf,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [hs (v i) (u j)]
  ring

private theorem d5RelativeVelocity_as_const (j:Fin 3) (f:AbelianCover 3→ℂ) :
    d5RelativeVelocity j f=d5ConstDiff (d5RelBasicVector j) (d5RelVelocityWeight j) f := by
  funext w
  simp [d5RelativeVelocity,d5ConstDiff,d5RelBasicVector,d5RelVelocityWeight,
    Fintype.sum_sum_type,neg_mul,Finset.sum_neg_distrib]

/-- Actual moving differential acting on the three true jet coefficient
functions. This is precisely the original affine vertical operator
reduced modulo t^3. -/
private def d5JetRelativeD (j:Fin 3) (f:AbelianCover 3→d5JetRing) (w:AbelianCover 3) : d5JetRing :=
  let f0 := fun z=> (d5JetUnpack (f z)).1
  let f1 := fun z=> (d5JetUnpack (f z)).2.1
  let f2 := fun z=> (d5JetUnpack (f z)).2.2
  d5JetPack (d5RelativeD 0 j f0 w,d5RelativeD 0 j f1 w+d5RelativeVelocity j f0 w,
    d5RelativeD 0 j f2 w+d5RelativeVelocity j f1 w)

private theorem d5JetRelativeD_smoothAt (j:Fin 3) {f:AbelianCover 3→d5JetRing}
    {w:AbelianCover 3} (hf:d5JetSmoothAt f w) : d5JetSmoothAt (d5JetRelativeD j f) w := by
  have h0 := d5ConstDiff_smoothAt (d5RelBasicVector j) (d5RelBasicWeight 0 j) hf.1
  have h1 := d5ConstDiff_smoothAt (d5RelBasicVector j) (d5RelBasicWeight 0 j) hf.2.1
  have h2 := d5ConstDiff_smoothAt (d5RelBasicVector j) (d5RelBasicWeight 0 j) hf.2.2
  have hv0 := d5ConstDiff_smoothAt (d5RelBasicVector j) (d5RelVelocityWeight j) hf.1
  have hv1 := d5ConstDiff_smoothAt (d5RelBasicVector j) (d5RelVelocityWeight j) hf.2.1
  unfold d5JetRelativeD
  apply d5JetSmoothAt_pack
  · simpa only [d5RelativeD_as_const] using h0
  · simpa only [d5RelativeD_as_const,d5RelativeVelocity_as_const] using h1.add hv0
  · simpa only [d5RelativeD_as_const,d5RelativeVelocity_as_const] using h2.add hv1

private theorem d5ConstDiff_congrAt {I E:Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v:I→E) (c:I→ℂ)
    {f g:E→ℂ} {w:E} (hf:f=ᶠ[𝓝 w] g) :
    d5ConstDiff v c f w=d5ConstDiff v c g w := by
  unfold d5ConstDiff
  rw [hf.fderiv_eq]

private theorem d5JetRelativeD_congrAt (j:Fin 3) {f g:AbelianCover 3→d5JetRing}
    {w:AbelianCover 3} (hf:f=ᶠ[𝓝 w]g) : d5JetRelativeD j f w=d5JetRelativeD j g w := by
  have h0 : (fun z=>(d5JetUnpack (f z)).1)=ᶠ[𝓝 w](fun z=>(d5JetUnpack (g z)).1) :=
    hf.fun_comp (fun q=>(d5JetUnpack q).1)
  have h1 : (fun z=>(d5JetUnpack (f z)).2.1)=ᶠ[𝓝 w](fun z=>(d5JetUnpack (g z)).2.1) :=
    hf.fun_comp (fun q=>(d5JetUnpack q).2.1)
  have h2 : (fun z=>(d5JetUnpack (f z)).2.2)=ᶠ[𝓝 w](fun z=>(d5JetUnpack (g z)).2.2) :=
    hf.fun_comp (fun q=>(d5JetUnpack q).2.2)
  unfold d5JetRelativeD
  simp only [d5RelativeD_as_const,d5RelativeVelocity_as_const,
    d5ConstDiff_congrAt _ _ h0,d5ConstDiff_congrAt _ _ h1,d5ConstDiff_congrAt _ _ h2]

private theorem d5JetRelativeD_leibniz (j:Fin 3) {f g:AbelianCover 3→d5JetRing}
    {w:AbelianCover 3} (hf:d5JetSmoothAt f w) (hg:d5JetSmoothAt g w) :
    d5JetRelativeD j (fun z=>f z*g z) w=f w*d5JetRelativeD j g w+g w*d5JetRelativeD j f w := by
  let f0 := fun z:AbelianCover 3=>(d5JetUnpack (f z)).1
  let f1 := fun z:AbelianCover 3=>(d5JetUnpack (f z)).2.1
  let f2 := fun z:AbelianCover 3=>(d5JetUnpack (f z)).2.2
  let g0 := fun z:AbelianCover 3=>(d5JetUnpack (g z)).1
  let g1 := fun z:AbelianCover 3=>(d5JetUnpack (g z)).2.1
  let g2 := fun z:AbelianCover 3=>(d5JetUnpack (g z)).2.2
  let A := d5RelBasicVector j
  let C := d5RelBasicWeight 0 j
  let B := d5RelVelocityWeight j
  have hd0 : DifferentiableAt ℝ f0 w := hf.1.differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ f1 w := hf.2.1.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ f2 w := hf.2.2.differentiableAt (by simp)
  have he0 : DifferentiableAt ℝ g0 w := hg.1.differentiableAt (by simp)
  have he1 : DifferentiableAt ℝ g1 w := hg.2.1.differentiableAt (by simp)
  have he2 : DifferentiableAt ℝ g2 w := hg.2.2.differentiableAt (by simp)
  apply d5JetCoefficientEquiv.symm.injective
  change d5JetUnpack _=d5JetUnpack _
  simp only [d5JetRelativeD,d5JetUnpack_pack,d5JetUnpack_mul,map_add,d5JetTripleMul,
    d5RelativeD_as_const,d5RelativeVelocity_as_const]
  change (d5ConstDiff A C (fun z=>f0 z*g0 z) w,
    d5ConstDiff A C (fun z=>f0 z*g1 z+f1 z*g0 z) w+d5ConstDiff A B (fun z=>f0 z*g0 z) w,
    d5ConstDiff A C (fun z=>f0 z*g2 z+f1 z*g1 z+f2 z*g0 z) w+
      d5ConstDiff A B (fun z=>f0 z*g1 z+f1 z*g0 z) w)=_
  have h01 : DifferentiableAt ℝ (fun z=>f0 z*g1 z) w := hd0.mul he1
  have h10 : DifferentiableAt ℝ (fun z=>f1 z*g0 z) w := hd1.mul he0
  have h02 : DifferentiableAt ℝ (fun z=>f0 z*g2 z) w := hd0.mul he2
  have h11 : DifferentiableAt ℝ (fun z=>f1 z*g1 z) w := hd1.mul he1
  have h20 : DifferentiableAt ℝ (fun z=>f2 z*g0 z) w := hd2.mul he0
  have hsum02 : DifferentiableAt ℝ (fun z=>f0 z*g2 z+f1 z*g1 z) w := h02.add h11
  rw [d5ConstDiff_addAt A C hsum02 h20,d5ConstDiff_addAt A C h02 h11,
    d5ConstDiff_addAt A C h01 h10,d5ConstDiff_addAt A B h01 h10,
    d5ConstDiff_mulAt A C hd0 he0,d5ConstDiff_mulAt A B hd0 he0,
    d5ConstDiff_mulAt A C hd0 he1,d5ConstDiff_mulAt A C hd1 he0,
    d5ConstDiff_mulAt A C hd0 he2,d5ConstDiff_mulAt A C hd1 he1,d5ConstDiff_mulAt A C hd2 he0,
    d5ConstDiff_mulAt A B hd0 he1,d5ConstDiff_mulAt A B hd1 he0]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> dsimp only [A,B,C,f0,f1,f2,g0,g1,g2] <;> ring

end TrueJetRelativeDerivative

section HolomorphicGaussianKernel

private def d5ComplexGaussian (a:ℝ) (b:ℂ) (x:ℝ) : ℂ :=
  Complex.exp (-(a:ℂ)*(x:ℂ)^2-b*(x:ℂ))

private theorem d5ComplexGaussian_derivative (a:ℝ) (b:ℂ) (x:ℝ) :
    HasDerivAt (d5ComplexGaussian a b) (-(2*(a:ℂ)*(x:ℂ)+b)*d5ComplexGaussian a b x) x := by
  have hR : HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x := by simpa [id] using (hasDerivAt_id x).ofReal_comp
  have hq : HasDerivAt (fun y:ℝ=>-(a:ℂ)*(y:ℂ)^2-b*(y:ℂ))
      (-(2*(a:ℂ)*(x:ℂ)+b)) x := by
    convert ((hR.pow 2).const_mul (-(a:ℂ))).sub (hR.const_mul b) using 1
    ring
  convert hq.cexp using 1
  · rfl
  · simp [d5ComplexGaussian,mul_comm]

private theorem d5ComplexGaussian_smooth (a:ℝ) (b:ℂ) : ContDiff ℝ ∞ (d5ComplexGaussian a b) := by
  have hReal : ContDiff ℝ ∞ (fun x:ℝ=>(x:ℂ)) := Complex.ofRealCLM.contDiff
  unfold d5ComplexGaussian
  fun_prop

/-- The precise one-dimensional kernel for arbitrary complex flat
parameter. The proof is by the integrating factor on the original real
line, not by an abstract index calculation. -/
private theorem d5ComplexOscillator_kernel (a:ℝ) (b:ℂ) (f:ℝ→ℂ) (hf:Differentiable ℝ f)
    (he:∀ x,deriv f x+(2*(a:ℂ)*(x:ℂ)+b)*f x=0) :
    ∀ x,f x=d5ComplexGaussian a b x*f 0 := by
  let q (x:ℝ) := (a:ℂ)*(x:ℂ)^2+b*(x:ℂ)
  let F (x:ℝ) := Complex.exp (q x)*f x
  have hD (x:ℝ) : HasDerivAt F 0 x := by
    have hR : HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x := by simpa [id] using (hasDerivAt_id x).ofReal_comp
    have hq : HasDerivAt q (2*(a:ℂ)*(x:ℂ)+b) x := by
      convert ((hR.pow 2).const_mul (a:ℂ)).add (hR.const_mul b) using 1
      ring
    have h := hq.cexp.mul (hf x).hasDerivAt
    convert h using 1
    change 0=Complex.exp (q x)*(2*(a:ℂ)*(x:ℂ)+b)*f x+Complex.exp (q x)*deriv f x
    calc
      _ = Complex.exp (q x)*(deriv f x+(2*(a:ℂ)*(x:ℂ)+b)*f x) := by rw [he,mul_zero]
      _ = _ := by ring
  have hF : ∀ x:ℝ,F x=F 0 :=
    fun x=>is_const_of_deriv_eq_zero (fun y=>(hD y).differentiableAt) (fun y=>(hD y).deriv) x 0
  intro x
  have h := congrArg (fun z:ℂ=>Complex.exp (-q x)*z) (hF x)
  change Complex.exp (-q x)*(Complex.exp (q x)*f x)=
    Complex.exp (-q x)*(Complex.exp (q 0)*f 0) at h
  rw [←mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul] at h
  have hq0 : q 0=0 := by simp [q]
  rw [hq0,Complex.exp_zero,one_mul] at h
  have hg : Complex.exp (-q x)=d5ComplexGaussian a b x := by
    unfold q d5ComplexGaussian
    congr 1
    ring
  rwa [hg] at h

private theorem d5ComplexGaussian_norm {a:ℝ} (ha:0<a) {b:ℂ} {B:ℝ} (hB:‖b‖≤B) (x:ℝ) :
    ‖d5ComplexGaussian a b x‖≤Real.exp (B^2/(2*a))*Real.exp (-(a/2)*x^2) := by
  have h := d5ComplexOscillator_exp_bound ha hB x 0 (by simp : (0:ℝ)∈uIcc 0 x)
  simpa [d5ComplexOscillatorExp,d5ComplexGaussian] using h

private theorem d5ComplexGaussian_weighted {a:ℝ} (ha:0<a) (b:ℂ) :
    d5WeightedDecay (d5ComplexGaussian a b) := by
  intro n
  obtain ⟨C,hC,h⟩:=d5Gaussian_weighted (show 0<a/2 by positivity) n
  refine ⟨Real.exp (‖b‖^2/(2*a))*C,by positivity,fun x=>?_⟩
  have hg : ‖d5Gaussian (a/2) x‖=Real.exp (-(a/2)*x^2) := by
    change ‖((Real.exp (-(a/2)*x^2)):ℂ)‖=_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hx:=h x
  rw [hg] at hx
  calc
    _ ≤ (1+|x|)^n*(Real.exp (‖b‖^2/(2*a))*Real.exp (-(a/2)*x^2)) :=
      mul_le_mul_of_nonneg_left (d5ComplexGaussian_norm ha le_rfl x) (by positivity)
    _ = Real.exp (‖b‖^2/(2*a))*((1+|x|)^n*Real.exp (-(a/2)*x^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

/-- Multiplying by the true affine oscillator coefficient preserves
weighted decay. -/
private theorem d5ComplexLinearGrowth (a:ℝ) (b:ℂ) {f:ℝ→ℂ} (hf:d5WeightedDecay f) :
    d5WeightedDecay (fun t=> (2*(a:ℂ)*(t:ℂ)+b)*f t) := by
  apply d5WeightedDecay_linearGrowth (C:=2*|a|+‖b‖) (by positivity) _ hf
  intro t
  have h := norm_add_le (2*(a:ℂ)*(t:ℂ)) b
  simp only [norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs] at h
  calc
    _ ≤ 2*|a| * |t|+‖b‖ := h
    _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg b) (abs_nonneg t),abs_nonneg a,norm_nonneg b]

end HolomorphicGaussianKernel

section CentralNormalizedDualLattice

/-- The standard normalized dual character pairing on the actual
Gaussian image of the original lattice. -/
private def d5DualPairing (p:AbelianCover 3) (l:(ppavPeriodData 3).L₀) : ℝ :=
  ∑ i:Fin 3,((p i).re*(ppavLatticeS l i:ℝ)-(p i).im*(ppavLatticeM l i:ℝ))

private def d5NormalizedDualPeriod (p:AbelianCover 3) : Prop :=
  ∀ l:(ppavPeriodData 3).L₀,∃ k:ℤ,d5DualPairing p l=k

private theorem d5ParityDot_even (a b:Fin 3→ℤ)
    (ha:(a 0+a 1+a 2)%2=0) (hb0:b 0%2=b 2%2) (hb1:b 1%2=b 2%2) :
    (∑ i:Fin 3,a i*b i)%2=0 := by
  have hsum:a 0+a 1+a 2=2*((a 0+a 1+a 2)/2) := by omega
  let c:=b 2%2
  have h0:b 0=c+2*(b 0/2) := by dsimp [c]; omega
  have h1:b 1=c+2*(b 1/2) := by dsimp [c]; omega
  have h2:b 2=c+2*(b 2/2) := by dsimp [c]; omega
  have h : (∑ i:Fin 3,a i*b i)=
      2*(((a 0+a 1+a 2)/2)*c+a 0*(b 0/2)+a 1*(b 1/2)+a 2*(b 2/2)) := by
    rw [Fin.sum_univ_three]
    linear_combination a 0*h0+a 1*h1+a 2*h2+c*hsum
  rw [h]
  omega

/-- The actual normalized dual lattice is precisely one half of the
Gaussian parity lattice. This follows from integral character pairing
on all original marked periods, and proves the converse as well. -/
private theorem d5NormalizedDualPeriod_iff (p:AbelianCover 3) :
    d5NormalizedDualPeriod p ↔
      ∃ m s:Fin 3→ℤ,(m 0+m 1+m 2)%2=0 ∧ s 0%2=s 2%2 ∧ s 1%2=s 2%2 ∧
        ∀ i:Fin 3,2*(p i).re=(m i:ℝ) ∧ 2*(p i).im=(s i:ℝ) := by
  constructor
  · intro hp
    have hreal (i:Fin 3) : ∃ m:ℤ,2*(p i).re=(m:ℝ) := by
      obtain ⟨l,hM,hS⟩:=d5Gaussian_even_period (0:Fin 3→ℤ) (Pi.single i 1)
      obtain ⟨k,hk⟩:=hp l
      refine ⟨k,?_⟩
      fin_cases i <;>
        norm_num [d5DualPairing,hM,hS,Fin.sum_univ_three,Pi.smul_apply,Pi.single_apply] at hk ⊢ <;> linarith
    have himag (i:Fin 3) : ∃ s:ℤ,2*(p i).im=(s:ℝ) := by
      obtain ⟨l,hM,hS⟩:=d5Gaussian_even_period (Pi.single i 1) (0:Fin 3→ℤ)
      obtain ⟨k,hk⟩:=hp l
      refine ⟨-k,?_⟩
      fin_cases i <;>
        norm_num [d5DualPairing,hM,hS,Fin.sum_univ_three,Pi.smul_apply,Pi.single_apply] at hk ⊢ <;> linarith
    choose m hm using hreal
    choose s hs using himag
    refine ⟨m,s,?_,?_,?_,fun i=>⟨hm i,hs i⟩⟩
    · obtain ⟨l,hM,hS⟩:=(d5Gaussian_lattice_iff 0 ![1,1,1]).mpr (by norm_num)
      obtain ⟨k,hk⟩:=hp l
      norm_num [d5DualPairing,hM,hS,Fin.sum_univ_three] at hk
      have h : ((m 0+m 1+m 2:ℤ):ℝ)=(2*k:ℤ) := by
        push_cast
        linarith [hm 0,hm 1,hm 2]
      have h' : m 0+m 1+m 2=2*k := by exact_mod_cast h
      omega
    · obtain ⟨l,hM,hS⟩:=(d5Gaussian_lattice_iff ![1,0,1] 0).mpr (by norm_num)
      obtain ⟨k,hk⟩:=hp l
      norm_num [d5DualPairing,hM,hS,Fin.sum_univ_three] at hk
      have h : ((s 0+s 2:ℤ):ℝ)=(-2*k:ℤ) := by
        push_cast
        linarith [hs 0,hs 2]
      have h' : s 0+s 2=-2*k := by exact_mod_cast h
      omega
    · obtain ⟨l,hM,hS⟩:=(d5Gaussian_lattice_iff ![0,1,1] 0).mpr (by norm_num)
      obtain ⟨k,hk⟩:=hp l
      norm_num [d5DualPairing,hM,hS,Fin.sum_univ_three] at hk
      have h : ((s 1+s 2:ℤ):ℝ)=(-2*k:ℤ) := by
        push_cast
        linarith [hs 1,hs 2]
      have h' : s 1+s 2=-2*k := by exact_mod_cast h
      omega
  · rintro ⟨m,s,hm,hs0,hs1,hcoord⟩ l
    have hl := (d5Gaussian_lattice_iff _ _).mp ⟨l,rfl,rfl⟩
    let A:=∑ i:Fin 3,m i*ppavLatticeS l i
    let B:=∑ i:Fin 3,ppavLatticeM l i*s i
    have hA : A%2=0 := d5ParityDot_even m (ppavLatticeS l) hm hl.2.1 hl.2.2
    have hB : B%2=0 := d5ParityDot_even (ppavLatticeM l) s hl.1 hs0 hs1
    refine ⟨(A-B)/2,?_⟩
    have hAB : A-B=2*((A-B)/2) := by omega
    have hpair : 2*d5DualPairing p l=((A-B:ℤ):ℝ) := by
      unfold d5DualPairing A B
      push_cast
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have h:=hcoord i
      linear_combination (ppavLatticeS l i:ℝ)*h.1-(ppavLatticeM l i:ℝ)*h.2
    have hc : ((A-B:ℤ):ℝ)=2*(((A-B)/2:ℤ):ℝ) := by exact_mod_cast hAB
    linarith

/-- Equality in one coordinate elliptic curve, using its full square
period lattice. -/
private def d5CurveModEq (u v:ℂ) : Prop :=
  ∃ k l:ℤ,u-v=(k:ℂ)+(l:ℂ)*Complex.I

private theorem d5CurveModEq_iff (u v:ℂ) :
    d5CurveModEq u v ↔
      (∃ k:ℤ,u.re-v.re=(k:ℝ)) ∧ ∃ l:ℤ,u.im-v.im=(l:ℝ) := by
  constructor
  · rintro ⟨k,l,h⟩
    refine ⟨⟨k,?_⟩,⟨l,?_⟩⟩
    · simpa [Complex.sub_re,Complex.add_re,Complex.mul_re] using congrArg Complex.re h
    · simpa [Complex.sub_im,Complex.add_im,Complex.mul_im] using congrArg Complex.im h
  · rintro ⟨⟨k,hk⟩,⟨l,hl⟩⟩
    refine ⟨k,l,?_⟩
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,hk,hl]

/-- On the square product torus the actual dual lattice has exactly
the eight half-period deck representatives determined by the parity
conditions. -/
private def d5DualDeckReal (b:Fin 2×Fin 2×Fin 2) : Fin 3→ℕ :=
  ![b.1.val,b.2.1.val,(b.1.val+b.2.1.val)%2]

private def d5DualHalfDeck (b:Fin 2×Fin 2×Fin 2) (i:Fin 3) : ℂ :=
  ((d5DualDeckReal b i:ℂ)+(b.2.2.val:ℂ)*Complex.I)/2

private theorem d5DualHalfDeck_re (b:Fin 2×Fin 2×Fin 2) (i:Fin 3) :
    (d5DualHalfDeck b i).re=(d5DualDeckReal b i:ℝ)/2 := by
  norm_num [d5DualHalfDeck,Complex.div_re,Complex.mul_re,Complex.mul_im]

private theorem d5DualHalfDeck_im (b:Fin 2×Fin 2×Fin 2) (i:Fin 3) :
    (d5DualHalfDeck b i).im=(b.2.2.val:ℝ)/2 := by
  norm_num [d5DualHalfDeck,Complex.div_im,Complex.mul_re,Complex.mul_im]

private theorem d5NormalizedDualPeriod_deck (p:AbelianCover 3) :
    d5NormalizedDualPeriod p ↔ ∃ b:Fin 2×Fin 2×Fin 2,∀ i:Fin 3,d5CurveModEq (p i) (d5DualHalfDeck b i) := by
  constructor
  · intro hp
    obtain ⟨m,s,hm,hs0,hs1,hc⟩:=(d5NormalizedDualPeriod_iff p).mp hp
    let b:Fin 2×Fin 2×Fin 2 :=
      (⟨(m 0%2).toNat,by omega⟩,⟨(m 1%2).toNat,by omega⟩,⟨(s 2%2).toNat,by omega⟩)
    have hb0 : (b.1.val:ℤ)=m 0%2 := by dsimp [b]; omega
    have hb1 : (b.2.1.val:ℤ)=m 1%2 := by dsimp [b]; omega
    have hb2 : (((b.1.val+b.2.1.val)%2:ℕ):ℤ)=m 2%2 := by
      push_cast
      rw [hb0,hb1]
      omega
    have hbs : (b.2.2.val:ℤ)=s 2%2 := by dsimp [b]; omega
    have hbm (i:Fin 3) : (d5DualDeckReal b i:ℤ)=m i%2 := by
      fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2
    refine ⟨b,fun i=>(d5CurveModEq_iff _ _).mpr ⟨⟨m i/2,?_⟩,⟨s i/2,?_⟩⟩⟩
    · rw [d5DualHalfDeck_re]
      have hcast : (((m i%2:ℤ):ℝ))+2*((m i/2:ℤ):ℝ)=(m i:ℝ) := by
        exact_mod_cast (show m i%2+2*(m i/2)=m i by omega)
      have h := (hc i).1
      have hb' : (d5DualDeckReal b i:ℝ)=((m i%2:ℤ):ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℝ)) (hbm i)
      linarith
    · rw [d5DualHalfDeck_im]
      have hcast : (((s i%2:ℤ):ℝ))+2*((s i/2:ℤ):ℝ)=(s i:ℝ) := by
        exact_mod_cast (show s i%2+2*(s i/2)=s i by omega)
      have h := (hc i).2
      have hpar : s i%2=s 2%2 := by fin_cases i <;> simp_all
      rw [hpar] at hcast
      have hb' : (b.2.2.val:ℝ)=((s 2%2:ℤ):ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℝ)) hbs
      linarith
  · rintro ⟨b,hb⟩
    have h := fun i=>(d5CurveModEq_iff _ _).mp (hb i)
    choose u hu using fun i=>(h i).1
    choose v hv using fun i=>(h i).2
    let m:Fin 3→ℤ := fun i=>2*u i+(d5DualDeckReal b i:ℤ)
    let s:Fin 3→ℤ := fun i=>2*v i+(b.2.2.val:ℤ)
    refine (d5NormalizedDualPeriod_iff p).mpr ⟨m,s,?_,?_,?_,fun i=>?_⟩
    · norm_num [m,d5DualDeckReal]
      omega
    · dsimp [s]; omega
    · dsimp [s]; omega
    · constructor
      · have hi:=hu i
        rw [d5DualHalfDeck_re] at hi
        dsimp [m]
        push_cast
        linarith
      · have hi:=hv i
        rw [d5DualHalfDeck_im] at hi
        dsimp [s]
        push_cast
        linarith

end CentralNormalizedDualLattice

section TwistedAxisKernel

open Polynomial
open scoped SchwartzMap

private theorem d5PolynomialGaussian_weighted {a:ℝ} (ha:0<a) (b:ℂ) (p:ℂ[X]) :
    d5WeightedDecay (fun x:ℝ=>p.eval (x:ℂ)*d5ComplexGaussian a b x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add,add_mul] using d5WeightedDecay_add hp hq
  | monomial k c =>
    intro n
    obtain ⟨C,hC,h⟩:=d5ComplexGaussian_weighted ha b (n+k)
    refine ⟨‖c‖*C,by positivity,fun x=>?_⟩
    change (1+|x|)^n*‖(Polynomial.monomial k c).eval (x:ℂ)*d5ComplexGaussian a b x‖≤_
    rw [Polynomial.eval_monomial,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have hp:=pow_le_pow_left₀ (abs_nonneg x) (show |x|≤1+|x| by linarith) k
    calc
      _ ≤ (1+|x|)^n*(‖c‖*(1+|x|)^k*‖d5ComplexGaussian a b x‖) := by
        gcongr
      _ = ‖c‖*((1+|x|)^(n+k)*‖d5ComplexGaussian a b x‖) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

private def d5GaussianDifferentialPoly (a:ℝ) (b:ℂ) (p:ℂ[X]) : ℂ[X] :=
  p.derivative-(C (2*(a:ℂ))*X+C b)*p

private theorem d5PolynomialGaussian_derivative (a:ℝ) (b:ℂ) (p:ℂ[X]) (x:ℝ) :
    HasDerivAt (fun z:ℝ=>p.eval (z:ℂ)*d5ComplexGaussian a b z)
      ((d5GaussianDifferentialPoly a b p).eval (x:ℂ)*d5ComplexGaussian a b x) x := by
  have hP := (p.hasDerivAt (x:ℂ)).comp_ofReal
  have h := hP.mul (d5ComplexGaussian_derivative a b x)
  convert h using 1
  simp only [d5GaussianDifferentialPoly,eval_sub,eval_mul,eval_add,eval_C,eval_X]
  ring

private def d5GaussianIterPoly (a:ℝ) (b:ℂ) : ℕ→ℂ[X]
  | 0=>1
  | n+1=>d5GaussianDifferentialPoly a b (d5GaussianIterPoly a b n)

private theorem d5ComplexGaussian_iteratedDeriv (a:ℝ) (b:ℂ) (n:ℕ) :
    iteratedDeriv n (d5ComplexGaussian a b)=
      fun x:ℝ=>(d5GaussianIterPoly a b n).eval (x:ℂ)*d5ComplexGaussian a b x := by
  induction n with
  | zero => simp [iteratedDeriv_zero,d5GaussianIterPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    exact (d5PolynomialGaussian_derivative a b (d5GaussianIterPoly a b n) x).deriv

/-- The genuine complex-parameter Gaussian kernel is in the same
Schwartz space used for the actual unwrapped Fourier coefficients. -/
private def d5ComplexGaussianSchwartz {a:ℝ} (ha:0<a) (b:ℂ) : SchwartzMap ℝ ℂ where
  toFun:=d5ComplexGaussian a b
  smooth':=d5ComplexGaussian_smooth a b
  decay' k n := by
    obtain ⟨C,hC,h⟩:=d5PolynomialGaussian_weighted ha b (d5GaussianIterPoly a b n) k
    refine ⟨C,fun x=>?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,d5ComplexGaussian_iteratedDeriv]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (norm_nonneg _)).trans (h x)

private def d5AxisTwistedDolbeault (d:ℤ) (b:ℂ) (f:ℝ×ℝ→ℂ) (w:ℝ×ℝ) : ℂ :=
  d5AxisDolbeault d f w+b*f w

private theorem d5AxisCoeff_add (f g:ℝ×ℝ→ℂ) (n:ℤ) (y:ℝ)
    (hf:Continuous f) (hg:Continuous g) :
    d5AxisCoeff (fun z=>f z+g z) n y=d5AxisCoeff f n y+d5AxisCoeff g n y := by
  unfold d5AxisCoeff
  simp_rw [mul_add]
  have hPhase : Continuous (d5AxisPhase n) := continuous_iff_continuousAt.mpr
    (fun x=>(d5AxisPhase_deriv n x).continuousAt)
  exact intervalIntegral.integral_add
    ((hPhase.mul (hf.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1)
    ((hPhase.mul (hg.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1)

private theorem d5AxisCoeff_const_mul (b:ℂ) (f:ℝ×ℝ→ℂ) (n:ℤ) (y:ℝ) :
    d5AxisCoeff (fun z=>b*f z) n y=b*d5AxisCoeff f n y := by
  unfold d5AxisCoeff
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  ring

/-- Every Fourier coefficient of a genuine closed positive-degree
representative is exactly one shifted complex Gaussian. -/
private theorem d5AxisTwistedKernel_coeff {d:ℤ} {b:ℂ} {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy d f)
    (hzero:d5AxisTwistedDolbeault d b f=0) (r:ℤ) :
    ∀ y,d5AxisCoeff f r y=d5ComplexGaussian (Real.pi*(d:ℝ)) (2*(Real.pi:ℂ)*(r:ℂ)+b)
      y*d5AxisCoeff f r 0 := by
  have hF := d5AxisCoeff_smooth hf r
  apply d5ComplexOscillator_kernel _ _ _ (hF.differentiable (by simp))
  intro y
  have h := congrArg (fun g:ℝ×ℝ→ℂ=>d5AxisCoeff g r y) hzero
  have hSmooth : Continuous (d5AxisDolbeault d f) := by
    unfold d5AxisDolbeault
    exact (((d5AxisDy_smooth hf).continuous).sub (continuous_const.mul (d5AxisDx_smooth hf).continuous)).add
      (by fun_prop)
  have he : d5AxisCoeff (d5AxisTwistedDolbeault d b f) r y=
      d5AxisCoeff (d5AxisDolbeault d f) r y+d5AxisCoeff (fun z=>b*f z) r y :=
    d5AxisCoeff_add _ _ r y hSmooth (continuous_const.mul hf.continuous)
  rw [he,d5AxisCoeff_Dolbeault hf ha,d5AxisCoeff_const_mul] at h
  have h0:d5AxisCoeff (0:ℝ×ℝ→ℂ) r y=0 := by simp [d5AxisCoeff]
  rw [h0] at h
  push_cast
  linear_combination h

/-- A true kernel Gaussian on one residue orbit gives an actual closed
theta function after Fourier synthesis, including the complex parameter. -/
private theorem d5AxisSynth_twisted_kernel (d r:ℤ) (b:ℂ) (g:SchwartzMap ℝ ℂ)
    (hg:∀ x,deriv g x+(2*(Real.pi:ℂ)*((r:ℂ)+(d:ℂ)*(x:ℂ))+b)*g x=0)
    (p:ℝ×ℝ) :
    d5AxisTwistedDolbeault d b (d5AxisSynth d r g 0 0) p=0 := by
  rw [d5AxisTwistedDolbeault,d5AxisDolbeault,d5AxisSynth_dy,d5AxisSynth_dx]
  let c:ℂ := 2*(Real.pi:ℂ)*(d:ℂ)*(p.2:ℂ)
  change d5AxisSynth d r g 0 1 p-Complex.I*d5AxisSynth d r g 1 0 p+
    c*d5AxisSynth d r g 0 0 p+b*d5AxisSynth d r g 0 0 p=0
  unfold d5AxisSynth
  have hsY := (d5Series_summable d r g 0 1 p).of_norm
  have hsX := (d5Series_summable d r g 1 0 p).of_norm
  have hs0 := (d5Series_summable d r g 0 0 p).of_norm
  rw [←tsum_mul_left,←tsum_mul_left,←tsum_mul_left,
    ←Summable.tsum_sub hsY (hsX.mul_left Complex.I),
    ←Summable.tsum_add (hsY.sub (hsX.mul_left Complex.I)) (hs0.mul_left c),
    ←Summable.tsum_add ((hsY.sub (hsX.mul_left Complex.I)).add (hs0.mul_left c)) (hs0.mul_left b)]
  calc
    _ = ∑' k:ℤ, (0:ℂ) := by
      apply tsum_congr
      intro k
      have he := hg (p.2+(k:ℝ))
      simp only [d5SeriesTerm,d5SchwartzDN,SchwartzMap.derivCLM_apply,pow_zero,pow_one,one_mul]
      rw [eq_neg_of_add_eq_zero_left he]
      simp only [c,d5SeriesOmega,Complex.ofReal_add]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    _ = 0 := tsum_zero

end TwistedAxisKernel


section ExactCentralCurveIncidence

private theorem d5CurveModEq_refl (u:ℂ) : d5CurveModEq u u := ⟨0,0,by simp⟩

private theorem d5CurveModEq_symm {u v:ℂ} (h:d5CurveModEq u v) : d5CurveModEq v u := by
  obtain ⟨k,l,h⟩:=h
  exact ⟨-k,-l,by push_cast; linear_combination -h⟩

private theorem d5CurveModEq_trans {u v w:ℂ} (hu:d5CurveModEq u v) (hv:d5CurveModEq v w) :
    d5CurveModEq u w := by
  obtain ⟨k,l,hk⟩:=hu
  obtain ⟨m,n,hm⟩:=hv
  exact ⟨k+m,l+n,by push_cast; linear_combination hk+hm⟩

private theorem d5CurveModEq_add_iff (u v c:ℂ) :
    d5CurveModEq (u+c) (v+c) ↔ d5CurveModEq u v := by
  constructor <;> rintro ⟨k,l,h⟩
  · exact ⟨k,l,by linear_combination h⟩
  · exact ⟨k,l,by linear_combination h⟩

private theorem d5CurveModEq_neg_iff (u v:ℂ) :
    d5CurveModEq (-u) (-v) ↔ d5CurveModEq u v := by
  constructor <;> rintro ⟨k,l,h⟩ <;>
    exact ⟨-k,-l,by push_cast; linear_combination -h⟩

private def d5HalfPoint (r e:Fin 2) : ℂ := ((r.val:ℂ)+(e.val:ℂ)*Complex.I)/2

private theorem d5HalfPoint_self_neg (r e:Fin 2) :
    d5CurveModEq (d5HalfPoint r e) (-d5HalfPoint r e) := by
  refine ⟨(r.val:ℤ),(e.val:ℤ),?_⟩
  unfold d5HalfPoint
  push_cast
  ring

private theorem d5CurveModEq_neg_half (u:ℂ) (r e:Fin 2) :
    d5CurveModEq (-u) (d5HalfPoint r e) ↔ d5CurveModEq u (d5HalfPoint r e) := by
  constructor
  · intro h
    have hh := (d5CurveModEq_neg_iff u (-d5HalfPoint r e)).mp (by simpa using h)
    exact d5CurveModEq_trans hh (d5CurveModEq_symm (d5HalfPoint_self_neg r e))
  · intro h
    have hh := d5CurveModEq_trans h (d5HalfPoint_self_neg r e)
    simpa using (d5CurveModEq_neg_iff u (-d5HalfPoint r e)).mpr hh

private theorem d5HalfPoint_re (r e:Fin 2) : (d5HalfPoint r e).re=(r.val:ℝ)/2 := by
  norm_num [d5HalfPoint,Complex.div_re,Complex.mul_re,Complex.mul_im]

private theorem d5HalfPoint_im (r e:Fin 2) : (d5HalfPoint r e).im=(e.val:ℝ)/2 := by
  norm_num [d5HalfPoint,Complex.div_im,Complex.mul_re,Complex.mul_im]

/-- Distinct half periods give distinct points of the genuine square
elliptic curve. -/
private theorem d5HalfPoint_modEq_iff (r e r' e':Fin 2) :
    d5CurveModEq (d5HalfPoint r e) (d5HalfPoint r' e') ↔ r=r' ∧ e=e' := by
  constructor
  · intro h
    obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩:=(d5CurveModEq_iff _ _).mp h
    rw [d5HalfPoint_re,d5HalfPoint_re] at hk
    rw [d5HalfPoint_im,d5HalfPoint_im] at hl
    have hk' : (r.val:ℤ)-(r'.val:ℤ)=2*k := by
      exact_mod_cast (show (r.val:ℝ)-(r'.val:ℝ)=2*(k:ℝ) by linarith)
    have hl' : (e.val:ℤ)-(e'.val:ℤ)=2*l := by
      exact_mod_cast (show (e.val:ℝ)-(e'.val:ℝ)=2*(l:ℝ) by linarith)
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    exact d5CurveModEq_refl _

private def d5DualRealBit (b:Fin 2×Fin 2×Fin 2) (i:Fin 3) : Fin 2 :=
  ⟨d5DualDeckReal b i,by fin_cases i <;> simp [d5DualDeckReal] <;> omega⟩

private theorem d5DualHalfDeck_bits (b:Fin 2×Fin 2×Fin 2) (i:Fin 3) :
    d5DualHalfDeck b i=d5HalfPoint (d5DualRealBit b i) b.2.2 := rfl

private theorem d5DualRealBit_even (b:Fin 2×Fin 2×Fin 2) :
    ((d5DualRealBit b 0).val+(d5DualRealBit b 1).val+(d5DualRealBit b 2).val)%2=0 := by
  norm_num [d5DualRealBit,d5DualDeckReal]
  omega

private theorem d5DualRealBit_other_eq (b:Fin 2×Fin 2×Fin 2) {i j k:Fin 3}
    (hi:i≠j) (hk:i≠k) (hj:j≠k) (h0:d5DualRealBit b k=0) :
    d5DualRealBit b i=d5DualRealBit b j := by
  have h := d5DualRealBit_even b
  have hz := congrArg Fin.val h0
  apply Fin.ext
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> omega

private theorem d5DualRealBit_construct {i j k:Fin 3} (_hi:i≠j) (hk:i≠k) (hj:j≠k)
    (r e:Fin 2) :
    ∃ b:Fin 2×Fin 2×Fin 2,d5DualRealBit b i=r ∧ d5DualRealBit b j=r ∧
      d5DualRealBit b k=0 ∧ b.2.2=e := by
  let m : Fin 3→Fin 2 := fun u=>if u=k then 0 else r
  let b := (m 0,m 1,e)
  have hm : ∀ u,d5DualRealBit b u=m u := by
    intro u
    fin_cases u
    · rfl
    · rfl
    · apply Fin.ext
      fin_cases k <;> simp [d5DualRealBit,d5DualDeckReal,b,m] <;> omega
  exact ⟨b,by simp [hm,m,hk],by simp [hm,m,hj],by simp [hm,m],rfl⟩

/-- If the relative point difference has the fixed third coordinate
congruent to one imaginary half period, the other two coordinates must
have exactly the same real half bit and that imaginary half bit. This
determines both crossings of each actual intersecting pair. -/
private theorem d5DualPeriod_crossing {p:AbelianCover 3} {i j k:Fin 3}
    (hi:i≠j) (hk:i≠k) (hj:j≠k) (e:Fin 2)
    (hfix:d5CurveModEq (p k) (d5HalfPoint 0 e)) :
    d5NormalizedDualPeriod p ↔
      ∃ r:Fin 2,d5CurveModEq (p i) (d5HalfPoint r e)∧d5CurveModEq (p j) (d5HalfPoint r e) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩:=(d5NormalizedDualPeriod_deck p).mp h
    have hf : d5CurveModEq (d5HalfPoint (d5DualRealBit b k) b.2.2) (d5HalfPoint 0 e) := by
      rw [←d5DualHalfDeck_bits]
      exact d5CurveModEq_trans (d5CurveModEq_symm (hb k)) hfix
    obtain ⟨h0,he⟩:=(d5HalfPoint_modEq_iff _ _ _ _).mp hf
    have hij:=d5DualRealBit_other_eq b hi hk hj h0
    refine ⟨d5DualRealBit b i,?_,?_⟩
    · simpa only [d5DualHalfDeck_bits,he] using hb i
    · simpa only [d5DualHalfDeck_bits,he,←hij] using hb j
  · rintro ⟨r,hr,hs⟩
    obtain ⟨b,hbi,hbj,hbk,hbe⟩:=d5DualRealBit_construct hi hk hj r e
    refine (d5NormalizedDualPeriod_deck p).mpr ⟨b,fun q=>?_⟩
    have hq:q=i∨q=j∨q=k := by
      fin_cases q <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases hq with rfl|rfl|rfl
    · rwa [d5DualHalfDeck_bits,hbi,hbe]
    · rwa [d5DualHalfDeck_bits,hbj,hbe]
    · rwa [d5DualHalfDeck_bits,hbk,hbe]

/-- A quarter difference in a fixed real coordinate cannot be a dual
period. This excludes the parallel and nonadjacent component pairs. -/
private theorem d5DualPeriod_not_quarter {p:AbelianCover 3} (i:Fin 3)
    (h:(p i).re=1/4∨(p i).re=-(1/4)) : ¬ d5NormalizedDualPeriod p := by
  intro hp
  obtain ⟨m,s,hm,hs0,hs1,hc⟩:=(d5NormalizedDualPeriod_iff p).mp hp
  rcases h with h|h
  · have he : 2*m i=1 := by exact_mod_cast (show (2:ℝ)*(m i:ℝ)=1 by linarith [(hc i).1])
    omega
  · have he : 2*m i=-1 := by exact_mod_cast (show (2:ℝ)*(m i:ℝ)= -1 by linarith [(hc i).1])
    omega


end ExactCentralCurveIncidence

section GenuineJetComplex

private theorem d5JetRelativeD_add (j:Fin 3) {f g:AbelianCover 3→d5JetRing}
    {w:AbelianCover 3} (hf:d5JetSmoothAt f w) (hg:d5JetSmoothAt g w) :
    d5JetRelativeD j (fun z=>f z+g z) w=d5JetRelativeD j f w+d5JetRelativeD j g w := by
  apply d5JetCoefficientEquiv.symm.injective
  change d5JetUnpack _=d5JetUnpack _
  simp only [d5JetRelativeD,d5JetUnpack_pack,map_add,Prod.fst_add,Prod.snd_add,
    d5RelativeD_as_const,d5RelativeVelocity_as_const]
  rw [d5ConstDiff_addAt _ _ (hf.1.differentiableAt (by simp)) (hg.1.differentiableAt (by simp)),
    d5ConstDiff_addAt _ _ (hf.2.1.differentiableAt (by simp)) (hg.2.1.differentiableAt (by simp)),
    d5ConstDiff_addAt _ _ (hf.2.2.differentiableAt (by simp)) (hg.2.2.differentiableAt (by simp)),
    d5ConstDiff_addAt _ _ (hf.1.differentiableAt (by simp)) (hg.1.differentiableAt (by simp)),
    d5ConstDiff_addAt _ _ (hf.2.1.differentiableAt (by simp)) (hg.2.1.differentiableAt (by simp))]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

/-- The jets of the genuine holomorphic transitions are horizontal for
the actual moving vertical differential. -/
private theorem d5JetRelativeD_transition {W:Set (PPAVTotalSpace 3)} (hW:IsOpen W)
    {f:PPAVTotalSpace 3→ℂ}
    (hf:ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞ f W)
    {w:AbelianCover 3} (hw:d5GMFamily (0,w)∈W) (j:Fin 3) :
    d5JetRelativeD j (fun z=>d5TaylorJet (fun t=>f (d5PointPath (⟦z⟧:D5X 3) t))) w=0 := by
  have h0 : (0:ℂ)∈(ppavPeriodData 3).base := Metric.mem_ball_self ppavRadius_pos
  have hmem : ∀ᶠ z in 𝓝 w,d5GMFamily (0,z)∈W := by
    have hh := (d5GMChartDomain_open hW).mem_nhds
      (show ((0:ℂ),w)∈d5GMChartDomain W from ⟨h0,hw⟩)
    have hC : ContinuousAt (fun z:AbelianCover 3=>((0:ℂ),z)) w :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (hC.eventually_mem hh).mono fun z hz=>hz.2
  have he0 : (fun z:AbelianCover 3=>f (d5PointPath (⟦z⟧:D5X 3) 0))=d5GMEntry0 f := by
    funext z
    rw [d5GMEntry0,d5GMFamily_path 0 z h0]
  have he1 : (fun z:AbelianCover 3=>deriv (fun t=>f (d5PointPath (⟦z⟧:D5X 3) t)) 0)
      =ᶠ[𝓝 w] d5GMEntry1 f := by
    filter_upwards [hmem] with z hz
    exact (d5GMFamily_entry_first hW hf h0 hz).symm
  have he2 : (fun z:AbelianCover 3=>(1/2:ℂ)*iteratedDeriv 2 (fun t=>f (d5PointPath (⟦z⟧:D5X 3) t)) 0)
      =ᶠ[𝓝 w] d5GMEntry2 f := by
    filter_upwards [hmem] with z hz
    change _=(1/2:ℂ)*fderiv ℝ (fun q:ℂ×AbelianCover 3=>fderiv ℝ
      (fun y:ℂ×AbelianCover 3=>f (d5GMFamily y)) q (1,0)) (0,z) (1,0)
    rw [d5GMFamily_entry_second hW hf h0 hz]
  obtain ⟨hA,hB,hC⟩:=d5GMEntry_jet_closed hW hf hw j
  unfold d5JetRelativeD
  simp only [d5JetUnpack_taylor]
  rw [he0]
  simp only [d5RelativeD_as_const,d5RelativeVelocity_as_const] at hA hB hC ⊢
  rw [d5ConstDiff_congrAt _ _ he1,d5ConstDiff_congrAt _ _ he1,d5ConstDiff_congrAt _ _ he2,hA,hB,hC]
  exact d5JetPackLinear.map_zero

/-- The three moving vertical derivations commute on genuine jets. This
gives square zero on the actual relative Dolbeault complex. -/
private theorem d5JetRelativeD_comm (i j:Fin 3) {f:AbelianCover 3→d5JetRing}
    {w:AbelianCover 3} (hf:d5JetSmoothAt f w) :
    d5JetRelativeD i (d5JetRelativeD j f) w=d5JetRelativeD j (d5JetRelativeD i f) w := by
  let f0 := fun z:AbelianCover 3=>(d5JetUnpack (f z)).1
  let f1 := fun z:AbelianCover 3=>(d5JetUnpack (f z)).2.1
  let f2 := fun z:AbelianCover 3=>(d5JetUnpack (f z)).2.2
  let A (k:Fin 3) := d5ConstDiff (d5RelBasicVector k) (d5RelBasicWeight 0 k)
  let B (k:Fin 3) := d5ConstDiff (d5RelBasicVector k) (d5RelVelocityWeight k)
  have hA (k:Fin 3) {g:AbelianCover 3→ℂ} (hg:ContDiffAt ℝ ∞ g w) :
      ContDiffAt ℝ ∞ (A k g) w := d5ConstDiff_smoothAt _ _ hg
  have hB (k:Fin 3) {g:AbelianCover 3→ℂ} (hg:ContDiffAt ℝ ∞ g w) :
      ContDiffAt ℝ ∞ (B k g) w := d5ConstDiff_smoothAt _ _ hg
  have hAA {g:AbelianCover 3→ℂ} (hg:ContDiffAt ℝ ∞ g w) :
      A i (A j g) w=A j (A i g) w := d5ConstDiff_commAt _ _ _ _ hg
  have hAB (a b:Fin 3) {g:AbelianCover 3→ℂ} (hg:ContDiffAt ℝ ∞ g w) :
      A a (B b g) w=B b (A a g) w := d5ConstDiff_commAt _ _ _ _ hg
  have hBB {g:AbelianCover 3→ℂ} (hg:ContDiffAt ℝ ∞ g w) :
      B i (B j g) w=B j (B i g) w := d5ConstDiff_commAt _ _ _ _ hg
  have hsplitA (k:Fin 3) {u v:AbelianCover 3→ℂ} (hu:ContDiffAt ℝ ∞ u w)
      (hv:ContDiffAt ℝ ∞ v w) : A k (fun z=>u z+v z) w=A k u w+A k v w :=
    d5ConstDiff_addAt _ _ (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))
  have hsplitB (k:Fin 3) {u v:AbelianCover 3→ℂ} (hu:ContDiffAt ℝ ∞ u w)
      (hv:ContDiffAt ℝ ∞ v w) : B k (fun z=>u z+v z) w=B k u w+B k v w :=
    d5ConstDiff_addAt _ _ (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))
  apply d5JetCoefficientEquiv.symm.injective
  change d5JetUnpack _=d5JetUnpack _
  simp only [d5JetRelativeD,d5JetUnpack_pack,d5RelativeD_as_const,d5RelativeVelocity_as_const]
  change (A i (A j f0) w,
    A i (fun z=>A j f1 z+B j f0 z) w+B i (A j f0) w,
    A i (fun z=>A j f2 z+B j f1 z) w+B i (fun z=>A j f1 z+B j f0 z) w)=
    (A j (A i f0) w,
    A j (fun z=>A i f1 z+B i f0 z) w+B j (A i f0) w,
    A j (fun z=>A i f2 z+B i f1 z) w+B j (fun z=>A i f1 z+B i f0 z) w)
  rw [hsplitA i (hA j hf.2.1) (hB j hf.1),hsplitA j (hA i hf.2.1) (hB i hf.1),
    hsplitA i (hA j hf.2.2) (hB j hf.2.1),hsplitA j (hA i hf.2.2) (hB i hf.2.1),
    hsplitB i (hA j hf.2.1) (hB j hf.1),hsplitB j (hA i hf.2.1) (hB i hf.1),
    hAA hf.1,hAA hf.2.1,hAA hf.2.2,hAB i j hf.1,hAB j i hf.1,
    hAB i j hf.2.1,hAB j i hf.2.1,hBB hf.1]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> ring

end GenuineJetComplex

section TruePositiveAxisBasis

open MeasureTheory Function
open scoped SchwartzMap

private theorem d5Phase_orthogonality (m n:ℤ) :
    (∫ x in (0:ℝ)..1,d5AxisPhase n x*d5AxisPhase (-m) x) =
      if n=m then 1 else 0 := by
  let _ : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  have h := congrFun (fourierCoeff_fourier (T:=1) m) n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simp only [one_div,inv_one,one_smul,zero_add,Pi.single_apply] at h
  rw [←h]
  apply intervalIntegral.integral_congr
  intro v hv
  change d5AxisPhase n v*d5AxisPhase (-m) v=fourier (-n) (v:UnitAddCircle) • fourier m (v:UnitAddCircle)
  rw [smul_eq_mul,fourier_coe_apply,fourier_coe_apply,d5AxisPhase,d5AxisPhase]
  push_cast
  ring_nf

/-- Recover the actual unwrapped Fourier coefficient from a synthesized
orbit, using integration of the full absolutely convergent series. -/
private theorem d5AxisSynth_coeff (d r n:ℤ) (g:SchwartzMap ℝ ℂ) (y:ℝ) :
    d5AxisCoeff (d5AxisSynth d r g 0 0) n y =
      ∑' k:ℤ,if n=r+k*d then g (y+(k:ℝ)) else 0 := by
  let F (k:ℤ) (x:ℝ) := (d5AxisPhase n x*d5AxisPhase (-(r+k*d)) x)*g (y+(k:ℝ))
  let μ:=volume.restrict (Set.Ioc (0:ℝ) 1)
  have hfc (k:ℤ) : Continuous (F k) := by
    have hphase (j:ℤ) : Continuous (d5AxisPhase j) :=
      continuous_iff_continuousAt.mpr fun x=>(d5AxisPhase_deriv j x).continuousAt
    unfold F
    exact ((hphase _).mul (hphase _)).mul continuous_const
  have hfi (k:ℤ) : Integrable (F k) μ :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
      ((hfc k).intervalIntegrable 0 1)
  have hn (k:ℤ) (x:ℝ) : ‖F k x‖=‖g (y+(k:ℝ))‖ := by
    simp [F,d5AxisPhase_norm]
  have hsum : Summable (fun k:ℤ=>∫ x,‖F k x‖ ∂μ) := by
    have h := d5Series_summable d r g 0 0 (0,y)
    have hh (k:ℤ) : (∫ x,‖F k x‖ ∂μ)=‖d5SeriesTerm d r g 0 0 k (0,y)‖ := by
      simp only [hn,d5SeriesTerm,d5SchwartzDN,pow_zero,one_mul,norm_mul,d5AxisPhase_norm]
      simp [μ]
    simpa only [hh] using h
  have hf (x:ℝ) : d5AxisPhase n x*d5AxisSynth d r g 0 0 (x,y)=∑' k:ℤ,F k x := by
    unfold d5AxisSynth
    rw [←tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [F,d5SeriesTerm,d5SchwartzDN,pow_zero,one_mul,mul_assoc]
  unfold d5AxisCoeff
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ x,d5AxisPhase n x*d5AxisSynth d r g 0 0 (x,y) ∂μ)=_
  simp_rw [hf]
  rw [←integral_tsum_of_summable_integral_norm hfi hsum]
  apply tsum_congr
  intro k
  change (∫ x in Set.Ioc (0:ℝ) 1,F k x)=_
  rw [←intervalIntegral.integral_of_le zero_le_one]
  unfold F
  rw [intervalIntegral.integral_mul_const,d5Phase_orthogonality]
  split_ifs <;> simp_all

private theorem d5AxisSynth_coeff_residue {d:ℤ} (hd:0<d)
    (r s:Fin d.toNat) (g:SchwartzMap ℝ ℂ) (y:ℝ) :
    d5AxisCoeff (d5AxisSynth d (r.val:ℤ) g 0 0) (s.val:ℤ) y =
      if s=r then g y else 0 := by
  rw [d5AxisSynth_coeff]
  have hdn : (d.toNat:ℤ)=d := Int.toNat_of_nonneg hd.le
  have hr : (r.val:ℤ)<d := by
    calc
      _ < (d.toNat:ℤ) := by exact_mod_cast r.isLt
      _ = d := hdn
  have hs : (s.val:ℤ)<d := by
    calc
      _ < (d.toNat:ℤ) := by exact_mod_cast s.isLt
      _ = d := hdn
  have he (k:ℤ) : (s.val:ℤ)=(r.val:ℤ)+k*d ↔ s=r ∧ k=0 := by
    constructor
    · intro h
      have hk : k=0 := by
        rcases lt_trichotomy k 0 with hk|hk|hk
        · have h1 : k*d≤ -d := by nlinarith [show k≤ -1 by omega]
          omega
        · exact hk
        · have h1 : d≤k*d := by nlinarith [show 1≤k by omega]
          omega
      refine ⟨Fin.ext ?_,hk⟩
      rw [hk,zero_mul,add_zero] at h
      exact_mod_cast h
    · rintro ⟨rfl,rfl⟩
      simp
  simp_rw [he]
  by_cases h:s=r
  · subst s
    simp only [true_and,ite_true]
    rw [tsum_eq_single (0:ℤ)]
    · simp
    · intro k hk
      simp [hk]
  · simp [h]

private def d5AxisKernelBasis {d:ℤ} (hd:0<d) (b:ℂ) (r:Fin d.toNat) :
    ℝ×ℝ→ℂ :=
  d5AxisSynth d (r.val:ℤ) (d5ComplexGaussianSchwartz
    (show 0<Real.pi*(d:ℝ) from mul_pos Real.pi_pos (by exact_mod_cast hd))
    (2*(Real.pi:ℂ)*(r.val:ℂ)+b)) 0 0

private theorem d5AxisKernelBasis_coeff {d:ℤ} (hd:0<d) (b:ℂ) (r s:Fin d.toNat) :
    d5AxisCoeff (d5AxisKernelBasis hd b r) (s.val:ℤ) 0=if s=r then 1 else 0 := by
  rw [d5AxisKernelBasis,d5AxisSynth_coeff_residue hd]
  split_ifs
  · change d5ComplexGaussian _ _ 0=1
    simp [d5ComplexGaussian]
  · rfl

private theorem d5AxisKernelBasis_closed {d:ℤ} (hd:0<d) (b:ℂ) (r:Fin d.toNat) :
    ContDiff ℝ ∞ (d5AxisKernelBasis hd b r) ∧ d5AxisAutomorphy d (d5AxisKernelBasis hd b r) ∧
      d5AxisTwistedDolbeault d b (d5AxisKernelBasis hd b r)=0 := by
  refine ⟨d5AxisSynth_smooth _ _ _ _ _,d5AxisSynth_automorphy _ _ _,?_⟩
  funext p
  apply d5AxisSynth_twisted_kernel
  intro x
  change deriv (d5ComplexGaussian (Real.pi*(d:ℝ)) (2*(Real.pi:ℂ)*(r.val:ℂ)+b)) x+
    _ *d5ComplexGaussian (Real.pi*(d:ℝ)) (2*(Real.pi:ℂ)*(r.val:ℂ)+b) x=0
  rw [(d5ComplexGaussian_derivative _ _ x).deriv]
  push_cast
  ring

/-- All closed positive-degree smooth representatives on the genuine
square elliptic cover are generated by their finite residue coordinates. -/
private theorem d5AxisKernelBasis_span {d:ℤ} (hd:0<d) (b:ℂ) {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy d f) (hz:d5AxisTwistedDolbeault d b f=0) :
    f=fun p=>∑ r:Fin d.toNat,d5AxisCoeff f (r.val:ℤ) 0*d5AxisKernelBasis hd b r p := by
  let _ : NeZero d.toNat := ⟨by omega⟩
  funext p
  rw [d5Axis_fourier_reconstruct hf ha p.1 p.2]
  let F (n:ℤ) := d5AxisPhase (-n) p.1*d5AxisCoeff f n p.2
  have hFS : Summable F := by
    apply Summable.of_norm
    simpa only [F,norm_mul,d5AxisPhase_norm,one_mul] using d5AxisCoeff_summable hf ha p.2
  have hdn : (d.toNat:ℤ)=d := Int.toNat_of_nonneg hd.le
  let e := (Int.divModEquiv d.toNat).symm
  have he (p:ℤ×Fin d.toNat) : e p=(p.2.val:ℤ)+p.1*d := by
    simp [e,Int.divModEquiv_symm_apply,hdn,add_comm]
  have hE' : Summable (F∘(Equiv.prodComm (Fin d.toNat) ℤ).trans e) :=
    ((Equiv.prodComm (Fin d.toNat) ℤ).trans e).summable_iff.mpr hFS
  have hS : Summable (fun q:Fin d.toNat×ℤ=>F ((q.1.val:ℤ)+q.2*d)) := by
    simpa [Function.comp_def,he] using hE'
  calc
    _ = ∑' q:Fin d.toNat×ℤ,F ((q.1.val:ℤ)+q.2*d) := by
      rw [←((Equiv.prodComm (Fin d.toNat) ℤ).trans e).tsum_eq F]
      apply tsum_congr
      intro q
      simp [he]
    _ = ∑ r:Fin d.toNat,∑' k:ℤ,F ((r.val:ℤ)+k*d) := by rw [hS.tsum_prod,tsum_fintype]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      unfold d5AxisKernelBasis d5AxisSynth
      rw [←tsum_mul_left]
      apply tsum_congr
      intro k
      unfold F
      rw [←d5AxisCoeff_shift_int ha,d5AxisTwistedKernel_coeff hf ha hz]
      simp only [d5SeriesTerm,pow_zero,one_mul,d5SchwartzDN]
      change _=d5AxisCoeff f (r.val:ℤ) 0*(d5AxisPhase (-(r.val+k*d)) p.1*
        d5ComplexGaussian (Real.pi*(d:ℝ)) (2*(Real.pi:ℂ)*(r.val:ℂ)+b) (p.2+(k:ℝ)))
      push_cast
      ring

end TruePositiveAxisBasis

section SixActualIncidences

private theorem d5NormalizedDualPeriod_zero : d5NormalizedDualPeriod (0:AbelianCover 3) := by
  intro l
  exact ⟨0,by simp [d5DualPairing]⟩

private theorem d5DualPairing_add (p q:AbelianCover 3) (l:(ppavPeriodData 3).L₀) :
    d5DualPairing (p+q) l=d5DualPairing p l+d5DualPairing q l := by
  simp only [d5DualPairing,Pi.add_apply,Complex.add_re,Complex.add_im]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem d5NormalizedDualPeriod_add {p q:AbelianCover 3}
    (hp:d5NormalizedDualPeriod p) (hq:d5NormalizedDualPeriod q) : d5NormalizedDualPeriod (p+q) := by
  intro l
  obtain ⟨a,ha⟩:=hp l
  obtain ⟨b,hb⟩:=hq l
  exact ⟨a+b,by rw [d5DualPairing_add,ha,hb]; push_cast; ring⟩

private theorem d5NormalizedDualPeriod_neg {p:AbelianCover 3}
    (hp:d5NormalizedDualPeriod p) : d5NormalizedDualPeriod (-p) := by
  intro l
  obtain ⟨a,ha⟩:=hp l
  refine ⟨-a,?_⟩
  have he : d5DualPairing (-p) l= -d5DualPairing p l := by
    simp only [d5DualPairing,Pi.neg_apply,Complex.neg_re,Complex.neg_im,←Finset.sum_neg_distrib]
    congr 1
    funext i
    ring
  rw [he,ha,Int.cast_neg]

private theorem d5NormalizedDualPeriod_add_iff {p q:AbelianCover 3}
    (hq:d5NormalizedDualPeriod q) : d5NormalizedDualPeriod (p+q)↔d5NormalizedDualPeriod p := by
  constructor
  · intro h
    simpa only [add_neg_cancel_right] using d5NormalizedDualPeriod_add h (d5NormalizedDualPeriod_neg hq)
  · exact fun h=>d5NormalizedDualPeriod_add h hq

private theorem d5ProbePointB_add (n:Fin 6) (u v:ℂ) :
    d5ProbePointB n (u+v)=d5ProbePointB n u+Pi.single (d5ProbeDir n) v := by
  funext i
  fin_cases n <;> fin_cases i <;>
    simp [d5ProbePointB,d5ProbeDir]

private def d5NodePlusParameter (n:Fin 6) : ℂ :=
  (d5NodePlusU n:ℂ)+(d5NodePlusV n:ℂ)*Complex.I

private def d5NodeNextParameter (n:Fin 6) : ℂ :=
  (d5NodeNextU n:ℂ)+(d5NodeNextV n:ℂ)*Complex.I

private def d5NodeThird : Fin 6→Fin 3 := ![2,0,1,2,0,1]

private theorem d5ActualGluedNodes (n:Fin 6) :
    d5NormalizedDualPeriod
      (d5ProbePointB n (d5NodePlusParameter n)-
        d5ProbePointB (d5NodeNext n) (d5NodeNextParameter n)) := by
  have h (n:Fin 6) (hn:n≠5) :
      d5ProbePointB n (d5NodePlusParameter n)=
        d5ProbePointB (d5NodeNext n) (d5NodeNextParameter n) := by
    fin_cases n <;> simp_all [d5ProbePointB,d5NodePlusParameter,d5NodeNextParameter,d5NodeNext,
      d5NodePlusU,d5NodePlusV,d5NodeNextU,d5NodeNextV,div_eq_mul_inv,mul_comm]
  by_cases hn:n=5
  · subst n
    apply (d5NormalizedDualPeriod_iff _).mpr
    refine ⟨0,fun _=>1,by simp,by simp,by simp,fun i=>?_⟩
    fin_cases i <;> norm_num [d5ProbePointB,d5NodePlusParameter,d5NodeNextParameter,
      d5NodeNext,d5NodePlusU,d5NodePlusV,d5NodeNextU,d5NodeNextV,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  · rw [h n hn,sub_self]
    exact d5NormalizedDualPeriod_zero

/-- For each actual neighbouring pair exactly the two indicated crossings
occur, one glued by the evaluation relation and one shifted simultaneously
by the real half period. No additional incidence is postulated. -/
private theorem d5ActualNeighbourIncidence (n:Fin 6) (u v:ℂ) :
    d5NormalizedDualPeriod (d5ProbePointB n (d5NodePlusParameter n+u)-
      d5ProbePointB (d5NodeNext n) (d5NodeNextParameter n+v)) ↔
      ∃ r:Fin 2,d5CurveModEq u (d5HalfPoint r 0)∧d5CurveModEq v (d5HalfPoint r 0) := by
  rw [d5ProbePointB_add,d5ProbePointB_add,
    show ∀ a b c d:AbelianCover 3,a+b-(c+d)=(b-d)+(a-c) by intros; abel,
    d5NormalizedDualPeriod_add_iff (d5ActualGluedNodes n)]
  let i:=d5ProbeDir n
  let j:=d5ProbeDir (d5NodeNext n)
  let k:=d5NodeThird n
  let p : AbelianCover 3:=Pi.single i u-Pi.single j v
  have hi:i≠j := by fin_cases n <;> decide
  have hk:i≠k := by fin_cases n <;> decide
  have hj:j≠k := by fin_cases n <;> decide
  have hpi:p i=u := by simp [p,hi]
  have hpj:p j= -v := by simp [p,Ne.symm hi]
  have hpk:p k=0 := by simp [p,Ne.symm hk,Ne.symm hj]
  change d5NormalizedDualPeriod p ↔_
  rw [d5DualPeriod_crossing hi hk hj 0
    (by rw [hpk]; simpa [d5HalfPoint] using d5CurveModEq_refl 0)]
  simp only [hpi,hpj,d5CurveModEq_neg_half]

/-- All the other distinct actual component pairs are disjoint. The
exclusion is in the normalized full dual lattice, not just the product
of three square elliptic curves. -/
private theorem d5ActualNonNeighbourDisjoint (n m:Fin 6) (u v:ℂ)
    (hnm:n≠m) (hn:m≠d5NodeNext n) (hm:n≠d5NodeNext m) :
    ¬d5NormalizedDualPeriod (d5ProbePointB n u-d5ProbePointB m v) := by
  fin_cases n <;> fin_cases m <;> simp_all [d5NodeNext] <;>
    first
    | apply d5DualPeriod_not_quarter 0
      norm_num [d5ProbePointB,Complex.sub_re,Complex.div_re,Complex.div_im]
      done
    | apply d5DualPeriod_not_quarter 1
      norm_num [d5ProbePointB,Complex.sub_re,Complex.div_re,Complex.div_im]
      done
    | apply d5DualPeriod_not_quarter 2
      norm_num [d5ProbePointB,Complex.sub_re,Complex.div_re,Complex.div_im]

end SixActualIncidences

section ActualRectangularCocycle

private def d5RawLabel : PPAVBlockIdx10→Fin 6 :=
  Sum.elim (Sum.elim (Sum.elim (fun _=>0) (fun _=>1))
    (Sum.elim (fun _=>2) (fun _=>3))) (Sum.elim (fun _=>4) (fun _=>5))

private def d5BlockLabel (i:Fin 10) : Fin 6 := d5RawLabel (ppavBlock10Equiv.symm i)

private def d5BlockScale (n:Fin 6) : ℂ := if n=0∨n=3 then 1 else 1/2

private def d5BlockAlpha (n:Fin 6) : ℂ := if n=3 then 1/2 else 0

private def d5RectDegree (n:Fin 6) : ℤ := if n=0∨n=3 then 4 else 2

private theorem d5RectDegree_scale (n:Fin 6) : (d5RectDegree n:ℂ)=4*d5BlockScale n := by
  fin_cases n <;> norm_num [d5RectDegree,d5BlockScale]

private def d5RectJ (n:Fin 6) (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3) : ℂ :=
  Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavPBaseEB n l-
    (Real.pi:ℂ)*d5BlockScale n*(ppavLatticeS l (d5ProbeDir n):ℂ)^2+
    2*(Real.pi:ℂ)*Complex.I*d5BlockScale n*(ppavLatticeS l (d5ProbeDir n):ℂ)*
      (d5BlockAlpha n+z (d5ProbeDir n)))

private theorem d5Block1_diagonal (eb α w:ℂ) (s:ℤ) :
    ppavBlock1 eb α w s=Matrix.diagonal (fun _:Fin 1=>
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*eb-(Real.pi:ℂ)*(s:ℂ)^2+
        2*(Real.pi:ℂ)*Complex.I*(s:ℂ)*(α+w))) := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [ppavBlock1]

private theorem d5Block2_even_diagonal (eb w:ℂ) {m s:ℤ} (hm:m%2=0) (hs:s%2=0) :
    ppavBlock2 eb w m s=Matrix.diagonal (fun _:Fin 2=>
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*eb-((Real.pi:ℂ)/2)*(s:ℂ)^2+
        (Real.pi:ℂ)*Complex.I*(s:ℂ)*w)) := by
  have hpow : (-1:ℂ)^m=1 := by
    obtain ⟨k,rfl⟩ : ∃ k:ℤ,m=2*k := ⟨m/2,by omega⟩
    rw [zpow_mul,show (-1:ℂ)^(2:ℤ)=1 by norm_num,one_zpow]
  have hD : ppavDiagSign m=1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ppavDiagSign,hpow]
  rw [ppavBlock2,hD,ppavPermParity,ite_eq_left hs,Matrix.one_mul]
  ext a b
  by_cases h:a=b
  · subst b
    simp
  · simp [h]

/-- Restriction of the genuine ten-dimensional automorphy matrix to its
even rectangular cover. The six blocks become scalar on each of their
actual one or two coordinates; no diagonalization hypothesis is used. -/
private theorem d5RectJ_raw_diagonal (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3)
    (hm:∀ i,ppavLatticeM l i%2=0) (hs:∀ i,ppavLatticeS l i%2=0) :
    ppavJE10Raw l z=Matrix.diagonal (fun a=>d5RectJ (d5RawLabel a) l z) := by
  have h0 : ppavBlock1 (ppavPBaseEB 0 l) 0 (z 0) (ppavLatticeS l 0)=
      Matrix.diagonal (fun _:Fin 1=>d5RectJ 0 l z) := by
    simpa [d5RectJ,d5BlockScale,d5BlockAlpha,d5ProbeDir] using
      d5Block1_diagonal (ppavPBaseEB 0 l) 0 (z 0) (ppavLatticeS l 0)
  have h1 : ppavBlock2 (ppavPBaseEB 1 l) (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1)=
      Matrix.diagonal (fun _:Fin 2=>d5RectJ 1 l z) := by
    rw [d5Block2_even_diagonal _ _ (hm 1) (hs 1)]
    congr 1
    funext a
    unfold d5RectJ
    norm_num [d5BlockScale,d5BlockAlpha,d5ProbeDir]
    congr 1
    ring
  have h2 : ppavBlock2 (ppavPBaseEB 2 l) (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2)=
      Matrix.diagonal (fun _:Fin 2=>d5RectJ 2 l z) := by
    rw [d5Block2_even_diagonal _ _ (hm 2) (hs 2)]
    congr 1
    funext a
    unfold d5RectJ
    norm_num [d5BlockScale,d5BlockAlpha,d5ProbeDir]
    congr 1
    ring
  have h3 : ppavBlock1 (ppavPBaseEB 3 l) (1/2) (z 0) (ppavLatticeS l 0)=
      Matrix.diagonal (fun _:Fin 1=>d5RectJ 3 l z) := by
    simpa [d5RectJ,d5BlockScale,d5BlockAlpha,d5ProbeDir] using
      d5Block1_diagonal (ppavPBaseEB 3 l) (1/2) (z 0) (ppavLatticeS l 0)
  have h4 : ppavBlock2 (ppavPBaseEB 4 l) (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1)=
      Matrix.diagonal (fun _:Fin 2=>d5RectJ 4 l z) := by
    rw [d5Block2_even_diagonal _ _ (hm 1) (hs 1)]
    congr 1
    funext a
    unfold d5RectJ
    norm_num [d5BlockScale,d5BlockAlpha,d5ProbeDir]
    congr 1
    ring
  have h5 : ppavBlock2 (ppavPBaseEB 5 l) (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2)=
      Matrix.diagonal (fun _:Fin 2=>d5RectJ 5 l z) := by
    rw [d5Block2_even_diagonal _ _ (hm 2) (hs 2)]
    congr 1
    funext a
    unfold d5RectJ
    norm_num [d5BlockScale,d5BlockAlpha,d5ProbeDir]
    congr 1
    ring
  simp only [ppavJE10Raw,h0,h1,h2,h3,h4,h5,Matrix.fromBlocks_diagonal]
  congr 1
  funext a
  rcases a with (((a|a)|(a|a))|(a|a)) <;> rfl

private theorem d5RectJ_diagonal (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3)
    (hm:∀ i,ppavLatticeM l i%2=0) (hs:∀ i,ppavLatticeS l i%2=0) :
    ppavJE10 l z=Matrix.diagonal (fun a=>d5RectJ (d5BlockLabel a) l z) := by
  rw [ppavJE10,d5RectJ_raw_diagonal l z hm hs,Matrix.reindex_apply,Matrix.submatrix_diagonal_equiv]
  rfl

/-- The actual dual row automorphy after twisting by the holomorphic
Poincare character. In particular the central explicit probes have this
property, by the already verified intertwining equation. -/
private def d5CentralDualRow (p:AbelianCover 3) (f:AbelianCover 3→Fin 10→ℂ) : Prop :=
  ∀ l:(ppavPeriodData 3).L₀,∀ z,f (z+ppavZCoord l.val) ᵥ* ppavJE10 l z =
    Complex.exp (-2*(Real.pi:ℂ)*Complex.I*
      ∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ)) • f z

private theorem d5CentralProbeRow (n:Fin 6) (u v:ℝ) :
    d5CentralDualRow (d5ProbePointB n ((u:ℂ)+(v:ℂ)*Complex.I)) (d5ProbeHolRow n u v) :=
  d5ProbeHolRow_intertwine n u v

private theorem d5CentralDualRow_rect {p:AbelianCover 3} {f:AbelianCover 3→Fin 10→ℂ}
    (hf:d5CentralDualRow p f) (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3)
    (hm:∀ i,ppavLatticeM l i%2=0) (hs:∀ i,ppavLatticeS l i%2=0) (a:Fin 10) :
    f (z+ppavZCoord l.val) a=
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))+
        2*(Real.pi:ℂ)*Complex.I*ppavPBaseEB (d5BlockLabel a) l+
        (Real.pi:ℂ)*d5BlockScale (d5BlockLabel a)*(ppavLatticeS l (d5ProbeDir (d5BlockLabel a)):ℂ)^2-
        2*(Real.pi:ℂ)*Complex.I*d5BlockScale (d5BlockLabel a)*
          (ppavLatticeS l (d5ProbeDir (d5BlockLabel a)):ℂ)*
          (d5BlockAlpha (d5BlockLabel a)+z (d5ProbeDir (d5BlockLabel a))))*f z a := by
  have h:=congrFun (hf l z) a
  rw [d5RectJ_diagonal l z hm hs,Matrix.vecMul_diagonal] at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  have hJ : d5RectJ (d5BlockLabel a) l z≠0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hJ
  rw [h]
  unfold d5RectJ
  conv_rhs => rw [mul_right_comm,←Complex.exp_add]
  congr 2
  ring

end ActualRectangularCocycle

section ActualRectangularAutomorphy

private theorem d5Rect_mk_period (m s:Fin 3→ℤ) :
    ∃ l:(ppavPeriodData 3).L₀,
      ppavLatticeM l=2 • m ∧ ppavLatticeS l=2 • s ∧
      ppavZCoord l.val=fun i=>(2:ℂ)*(m i:ℂ)+2*(s i:ℂ)*Complex.I := by
  obtain ⟨l,hM,hS⟩:=d5Gaussian_even_period m s
  refine ⟨l,hM,hS,?_⟩
  funext i
  rw [ppavZCoord_L0,hM,hS]
  norm_num [Pi.smul_apply,nsmul_eq_mul,Int.cast_mul]

private theorem d5Rect_x_period (j:Fin 3) :
    ∃ l:(ppavPeriodData 3).L₀,
      ppavLatticeM l=2 • Pi.single j 1 ∧ ppavLatticeS l=0 ∧
      ppavZCoord l.val=Pi.single j (2:ℂ) := by
  obtain ⟨l,hM,hS,hZ⟩:=d5Rect_mk_period (Pi.single j 1) 0
  refine ⟨l,hM,by simpa using hS,?_⟩
  rw [hZ]
  funext i
  by_cases hi:i=j <;> simp [hi]

private theorem d5Rect_y_period (j:Fin 3) :
    ∃ l:(ppavPeriodData 3).L₀,
      ppavLatticeM l=0 ∧ ppavLatticeS l=2 • Pi.single j 1 ∧
      ppavZCoord l.val=Pi.single j (2*Complex.I) := by
  obtain ⟨l,hM,hS,hZ⟩:=d5Rect_mk_period 0 (Pi.single j 1)
  refine ⟨l,by simpa using hM,hS,?_⟩
  rw [hZ]
  funext i
  by_cases hi:i=j <;> simp [hi]

private def d5RectBaseReal (n:Fin 6) (i:Fin 3) : ℝ := (d5ProbePointB n 0 i).re

private theorem d5Rect_x_eb (n:Fin 6) (j:Fin 3) {l:(ppavPeriodData 3).L₀}
    (hM:ppavLatticeM l=2 • Pi.single j 1) (hS:ppavLatticeS l=0) :
    ∃ k:ℤ,ppavPBaseEB n l=k := by
  refine ⟨if n=5 ∧ j=1 then -1 else 0,?_⟩
  fin_cases n <;> fin_cases j <;> norm_num [ppavPBaseEB,hM,hS,Pi.single_apply,
    Pi.smul_apply,nsmul_eq_mul]

private theorem d5Rect_y_eb (n:Fin 6) (j:Fin 3) {l:(ppavPeriodData 3).L₀}
    (hM:ppavLatticeM l=0) (hS:ppavLatticeS l=2 • Pi.single j 1) :
    ppavPBaseEB n l=2*(d5RectBaseReal n j:ℂ) := by
  fin_cases n <;> fin_cases j <;>
    norm_num [ppavPBaseEB,hM,hS,Pi.single_apply,d5RectBaseReal,d5ProbePointB,
      Pi.smul_apply,nsmul_eq_mul,Complex.div_re,Complex.div_im]

private theorem d5Rect_real_shift {p:AbelianCover 3} {f:AbelianCover 3→Fin 10→ℂ}
    (hf:d5CentralDualRow p f) (j:Fin 3) (z:AbelianCover 3) (a:Fin 10) :
    f (z+Pi.single j (2:ℂ)) a=f z a := by
  obtain ⟨l,hM,hS,hZ⟩:=d5Rect_x_period j
  have hm (i:Fin 3) : ppavLatticeM l i%2=0 := by
    simp only [hM,Pi.smul_apply,nsmul_eq_mul]
    omega
  have hs (i:Fin 3) : ppavLatticeS l i%2=0 := by simp [hS]
  obtain ⟨k,hk⟩:=d5Rect_x_eb (d5BlockLabel a) j hM hS
  have h:=d5CentralDualRow_rect hf l z hm hs a
  rw [hZ,hS,hk] at h
  simp only [Pi.zero_apply,Int.cast_zero,mul_zero,Finset.sum_const_zero,
    zero_mul,zero_add,pow_two,sub_zero,add_zero] at h
  rw [show 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I,one_mul] at h
  exact h

/-- The true Poincare-twisted positive block in normalized coordinates:
an actual imaginary rectangle period gives its degree-4 or degree-2
positive line factor, while transverse directions have only the flat
holomorphic character. -/
private theorem d5Rect_imag_shift {p:AbelianCover 3} {f:AbelianCover 3→Fin 10→ℂ}
    (hf:d5CentralDualRow p f) (j:Fin 3) (z:AbelianCover 3) (a:Fin 10) :
    let n:=d5BlockLabel a
    f (z+Pi.single j (2*Complex.I)) a=
      Complex.exp (-4*(Real.pi:ℂ)*Complex.I*(p j-(d5RectBaseReal n j:ℂ))+
        if j=d5ProbeDir n then
          (Real.pi:ℂ)*(d5RectDegree n:ℂ)-
          (Real.pi:ℂ)*Complex.I*(d5RectDegree n:ℂ)*(d5BlockAlpha n+z j) else 0)*f z a := by
  dsimp only
  obtain ⟨l,hM,hS,hZ⟩:=d5Rect_y_period j
  have hm (i:Fin 3) : ppavLatticeM l i%2=0 := by simp [hM]
  have hs (i:Fin 3) : ppavLatticeS l i%2=0 := by
    simp only [hS,Pi.smul_apply,nsmul_eq_mul]
    omega
  have hc (i:Fin 3) : (ppavLatticeS l i:ℂ)=if i=j then 2 else 0 := by
    by_cases hi:i=j <;> simp [hS,hi,Pi.smul_apply]
  have hP : (∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))=2*p j := by
    rw [Finset.sum_eq_single j]
    · rw [hc,ite_eq_left rfl]; ring
    · intro i hi hij
      rw [hc,ite_eq_right hij,mul_zero]
    · simp
  have h:=d5CentralDualRow_rect hf l z hm hs a
  rw [hZ,hP,d5Rect_y_eb _ j hM hS,hc] at h
  rw [h,d5RectDegree_scale]
  congr 2
  by_cases hj:j=d5ProbeDir (d5BlockLabel a)
  · rw [hj,ite_eq_left rfl,ite_eq_left rfl]
    ring
  · rw [ite_eq_right (Ne.symm hj),ite_eq_right hj]
    ring

private def d5RectY (z:AbelianCover 3) (j:Fin 3) : ℝ := (z j).im/2

private def d5RectX (z:AbelianCover 3) (j:Fin 3) : ℝ := (z j).re/2

private def d5RectGaugeWeight (n:Fin 6) (p:AbelianCover 3) (j:Fin 3) : ℂ :=
  p j-(d5RectBaseReal n j:ℂ)+
    if j=d5ProbeDir n then d5BlockScale n*d5BlockAlpha n else 0

/-- Genuine Gaussian and Poincare gauge on the original even
rectangular cover, with holomorphic parameter p. -/
private def d5RectGauge (n:Fin 6) (p z:AbelianCover 3) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*(d5RectDegree n:ℂ)*(d5RectY z (d5ProbeDir n):ℂ)^2+
    4*(Real.pi:ℂ)*Complex.I*∑ j:Fin 3,d5RectGaugeWeight n p j*(d5RectY z j:ℂ))

private def d5RectRepresentative (p:AbelianCover 3) (f:AbelianCover 3→Fin 10→ℂ)
    (z:AbelianCover 3) (a:Fin 10) : ℂ := d5RectGauge (d5BlockLabel a) p z*f z a

private theorem d5RectY_real_shift (z:AbelianCover 3) (j i:Fin 3) :
    d5RectY (z+Pi.single j (2:ℂ)) i=d5RectY z i := by
  by_cases hi:i=j <;> simp [d5RectY,hi,Complex.add_im]

private theorem d5RectY_imag_shift (z:AbelianCover 3) (j i:Fin 3) :
    d5RectY (z+Pi.single j (2*Complex.I)) i=d5RectY z i+if i=j then 1 else 0 := by
  by_cases hi:i=j
  · simp [d5RectY,hi,Complex.add_im,Complex.mul_im]
    ring
  · simp [d5RectY,hi]

private theorem d5RectRepresentative_real_shift {p:AbelianCover 3} {f:AbelianCover 3→Fin 10→ℂ}
    (hf:d5CentralDualRow p f) (j:Fin 3) (z:AbelianCover 3) (a:Fin 10) :
    d5RectRepresentative p f (z+Pi.single j (2:ℂ)) a=d5RectRepresentative p f z a := by
  simp only [d5RectRepresentative,d5RectGauge,d5RectY_real_shift,d5Rect_real_shift hf]

/-- The above actual gauge gives exactly the unitary scalar positive
axis automorphy and periodic transverse factors. -/
private theorem d5RectRepresentative_imag_shift {p:AbelianCover 3} {f:AbelianCover 3→Fin 10→ℂ}
    (hf:d5CentralDualRow p f) (j:Fin 3) (z:AbelianCover 3) (a:Fin 10) :
    let n:=d5BlockLabel a
    d5RectRepresentative p f (z+Pi.single j (2*Complex.I)) a=
      (if j=d5ProbeDir n then d5AxisPhase (d5RectDegree n) (d5RectX z j) else 1)*
        d5RectRepresentative p f z a := by
  dsimp only
  let n:=d5BlockLabel a
  unfold d5RectRepresentative
  rw [d5Rect_imag_shift hf]
  have hY:=d5RectY_imag_shift z j
  have hsum : (∑ i:Fin 3,d5RectGaugeWeight n p i*(d5RectY (z+Pi.single j (2*Complex.I)) i:ℂ))=
      (∑ i:Fin 3,d5RectGaugeWeight n p i*(d5RectY z i:ℂ))+d5RectGaugeWeight n p j := by
    simp_rw [hY,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hij; simp [hij]
    · simp
  unfold d5RectGauge
  change Complex.exp _*(Complex.exp _*f z a)=_*(Complex.exp _*f z a)
  rw [←mul_assoc,←Complex.exp_add,hsum]
  by_cases hj:j=d5ProbeDir n
  · have hj' : d5ProbeDir n=j:=hj.symm
    simp only [n] at hj hj'
    rw [hj',ite_eq_left rfl,ite_eq_left rfl,←mul_assoc,d5AxisPhase,←Complex.exp_add,hY,ite_eq_left rfl]
    congr 2
    rw [d5RectGaugeWeight,ite_eq_left hj]
    have hz : z j=((z j).re:ℂ)+((z j).im:ℂ)*Complex.I := (Complex.re_add_im _).symm
    rw [hz,d5RectDegree_scale,d5RectY,d5RectX]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hj' : d5ProbeDir n≠j:=Ne.symm hj
    simp only [n] at hj hj'
    rw [ite_eq_right hj,ite_eq_right hj,one_mul,hY,ite_eq_right hj',add_zero]
    congr 2
    rw [d5RectGaugeWeight,ite_eq_right hj]
    ring

end ActualRectangularAutomorphy

section ActualParameterOscillator

open MeasureTheory

variable {P V:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint real-smoothness and holomorphicity of every actual parameter
fiber recover precisely the partial CR condition used for the germ
module. -/
private theorem d5CR_of_fibers {S:Set (P×V)} (hS:IsOpen S) {f:P×V→ℂ}
    (hf:ContDiffOn ℝ ∞ f S)
    (hh:∀ x∈S,DifferentiableAt ℂ (fun p:P=>f (p,x.2)) x.1) :
    d5CRSmooth S f := by
  refine ⟨hf,fun x hx v=>?_⟩
  rcases x with ⟨p,w⟩
  have hD := ((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (fun q:P=>f (q,w))
      ((fderiv ℝ f (p,w)).comp (ContinuousLinearMap.inl ℝ P V)) p :=
    hD.comp p (hasFDerivAt_prodMk_left p w)
  have he := hL.fderiv.symm.trans ((hh (p,w) hx).fderiv_restrictScalars ℝ)
  have h (u:P) : fderiv ℝ f (p,w) (u,0)=fderiv ℂ (fun q:P=>f (q,w)) p u :=
    congrArg (fun L:P→L[ℝ]ℂ=>L u) he
  rw [h,h,map_smul,smul_eq_mul]

/-- Compact integration over another real variable preserves the genuine
jointly smooth, holomorphic-parameter coefficient class with arbitrary
finite-dimensional vertical parameters still present. -/
private theorem d5CompactParameter_vertical_holomorphic [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ V] {U:Set P} {A:Set ℝ} {a b:ℝ}
    (hab:a≤b) (hU:IsOpen U) (hA:IsOpen A) (hAB:Set.Icc a b⊆A)
    {f:P×(V×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set V)×ˢA) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set V)) (fun q=>∫ t in a..b,f (q.1,(q.2,t))) := by
  let G := fun q:(P×V)×ℝ=>f (q.1.1,(q.1.2,q.2))
  have hG : ContDiffOn ℝ ∞ G ((U×ˢ(Set.univ:Set V))×ˢA) :=
    hf.1.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn
      (fun q hq=>⟨hq.1.1,⟨hq.1.2,hq.2⟩⟩)
  apply d5CR_of_fibers (hU.prod isOpen_univ)
    (d5CompactParameter_smooth hab (hU.prod isOpen_univ) hA hAB hG)
  intro q hq
  let H := fun y:P×ℝ=>f (y.1,(q.2,y.2))
  have hH : d5CRSmooth (U×ˢA) H := by
    apply d5CR_of_fibers (hU.prod hA)
    · exact hf.1.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
        (fun y hy=>⟨hy.1,⟨Set.mem_univ _,hy.2⟩⟩)
    · intro y hy
      exact d5CR_parameter_differentiable (hU.prod (isOpen_univ.prod hA)) hf
        (show (y.1,(q.2,y.2))∈U×ˢ(Set.univ:Set V)×ˢA from ⟨hy.1,⟨Set.mem_univ _,hy.2⟩⟩)
  exact ((d5CompactParameter_holomorphic hab hU hA hAB hH).2 q.1 hq.1).differentiableAt
    (hU.mem_nhds hq.1)

private theorem d5OscillatorMoment_compact (a:ℝ) (b:ℂ) (m:ℕ) (f:ℝ→ℂ) (x:ℝ) :
    d5ComplexOscillatorMoment a b m f x=(x:ℂ)*
      ∫ t in (0:ℝ)..1,(((t*x:ℝ):ℂ)-(x:ℂ))^m*d5ComplexOscillatorExp a b x (t*x)*f (t*x) := by
  let K := fun y:ℝ=>((y:ℂ)-(x:ℂ))^m*d5ComplexOscillatorExp a b x y*f y
  have h := intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1) K x
  simp only [zero_mul,one_mul,Complex.real_smul] at h
  exact h.symm

/-- The genuine complex Gaussian oscillator moment is jointly smooth in
all real fiber variables and holomorphic in the full parameter, not
only a family of unrelated pointwise primitives. -/
private theorem d5OscillatorMoment_parameter [FiniteDimensional ℝ P] {U:Set P}
    (hU:IsOpen U) (a:ℝ) {b:P→ℂ} (hb:d5CoeffSmooth U b) (m:ℕ)
    {f:P×ℝ→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q=>d5ComplexOscillatorMoment a (b q.1) m
      (fun y=>f (q.1,y)) q.2) := by
  let T := U×ˢ(Set.univ:Set ℝ)×ˢ(Set.univ:Set ℝ)
  let K := fun q:P×(ℝ×ℝ)=>
    (((q.2.2*q.2.1:ℝ):ℂ)-(q.2.1:ℂ))^m*
      d5ComplexOscillatorExp a (b q.1) q.2.1 (q.2.2*q.2.1)*f (q.1,q.2.2*q.2.1)
  have hS:IsOpen T := hU.prod (isOpen_univ.prod isOpen_univ)
  have hK : d5CRSmooth T K := by
    apply d5CR_of_fibers hS
    · have hx : ContDiff ℝ ∞ (fun q:P×(ℝ×ℝ)=>(q.2.1:ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_snd.fst
      have ht : ContDiff ℝ ∞ (fun q:P×(ℝ×ℝ)=>q.2.2*q.2.1) := contDiff_snd.snd.mul contDiff_snd.fst
      have hy : ContDiff ℝ ∞ (fun q:P×(ℝ×ℝ)=>((q.2.2*q.2.1:ℝ):ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ht
      have hB : ContDiffOn ℝ ∞ (fun q:P×(ℝ×ℝ)=>b q.1) T :=
        hb.1.comp contDiff_fst.contDiffOn (fun q hq=>hq.1)
      have hF : ContDiffOn ℝ ∞ (fun q:P×(ℝ×ℝ)=>f (q.1,q.2.2*q.2.1)) T :=
        hf.1.comp (contDiff_fst.prodMk ht).contDiffOn (fun q hq=>⟨hq.1,Set.mem_univ _⟩)
      unfold K d5ComplexOscillatorExp
      exact (((hy.sub hx).pow m).contDiffOn.mul
        (((contDiffOn_const.mul ((hx.pow 2).sub (hy.pow 2)).contDiffOn).sub
          (hB.mul (hx.sub hy).contDiffOn)).cexp)).mul hF
    · intro q hq
      have hB := (hb.2 q.1 hq.1).differentiableAt (hU.mem_nhds hq.1)
      have hF := d5CR_parameter_differentiable (hU.prod isOpen_univ) hf
        (show (q.1,q.2.2*q.2.1)∈U×ˢ(Set.univ:Set ℝ) from ⟨hq.1,Set.mem_univ _⟩)
      unfold K d5ComplexOscillatorExp
      let x:=q.2.1
      let y:=q.2.2*q.2.1
      have hE : DifferentiableAt ℂ (fun z=>-(a:ℂ)*((x:ℂ)^2-(y:ℂ)^2)-b z*((x:ℂ)-(y:ℂ))) q.1 :=
        (differentiableAt_const _).sub (hB.mul_const _)
      change DifferentiableAt ℂ (fun z=>((y:ℂ)-(x:ℂ))^m*
        Complex.exp (-(a:ℂ)*((x:ℂ)^2-(y:ℂ)^2)-b z*((x:ℂ)-(y:ℂ)))*f (z,y)) q.1
      exact ((differentiableAt_const _).mul hE.cexp).mul hF
  have hI := d5CompactParameter_vertical_holomorphic (V:=ℝ) (a:=0) (b:=1)
    zero_le_one hU isOpen_univ (Set.subset_univ _) hK
  have hx : d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q:P×ℝ=>(q.2:ℂ)) := by
    apply d5CR_of_fibers (hU.prod isOpen_univ)
    · exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
    · intro q hq
      change DifferentiableAt ℂ (fun _:P=>(q.2:ℂ)) q.1
      exact differentiableAt_const _
  apply d5CR_congr (hU.prod isOpen_univ) (d5CR_mul (hU.prod isOpen_univ) hx hI)
  intro q hq
  exact (d5OscillatorMoment_compact a (b q.1) m (fun y=>f (q.1,y)) q.2).symm

/-- The selected primitive used by the positive factor is itself in the
holomorphic parameter coefficient class. -/
private theorem d5OscillatorPrimitive_parameter [FiniteDimensional ℝ P] {U:Set P}
    (hU:IsOpen U) (a:ℝ) {b:P→ℂ} (hb:d5CoeffSmooth U b)
    {f:P×ℝ→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q=>d5ComplexOscillatorPrimitive a (b q.1)
      (fun y=>f (q.1,y)) q.2) := by
  apply d5CR_congr (hU.prod isOpen_univ) (d5OscillatorMoment_parameter hU a hb 0 hf)
  intro q hq
  exact (d5ComplexOscillator_formula a (b q.1) (fun y=>f (q.1,y)) q.2).symm

end ActualParameterOscillator

section ActualRectangularDifferential

/-- The normalized real coordinate derivatives along z_j=2(x_j+i y_j).
Their alternating combination is the actual vertical (0,1) operator. -/
private def d5RectD (j:Fin 3) (f:AbelianCover 3→ℂ) (z:AbelianCover 3) : ℂ :=
  2*(fderiv ℝ f z (Pi.single j Complex.I)-Complex.I*fderiv ℝ f z (Pi.single j 1))

private theorem d5RectD_mul (j:Fin 3) {f g:AbelianCover 3→ℂ} {z:AbelianCover 3}
    (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
    d5RectD j (fun w=>f w*g w) z=f z*d5RectD j g z+g z*d5RectD j f z := by
  unfold d5RectD
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

private theorem d5ZCoord_basis (i:Fin 3) :
    ppavZCoord (Pi.single i 1:AbelianCover 3)=
      ∑ k:Fin 3,(ppavTwoPInt k i:ℝ) • (Pi.single k 1:AbelianCover 3) := by
  funext k
  fin_cases i <;> fin_cases k <;>
    norm_num [ppavZCoord_apply,ppavTwoP,ppavTwoPInt,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      Pi.smul_apply,Complex.real_smul]

private theorem d5ZCoord_omega (j:Fin 3) :
    ppavZCoord (fun i=>ppavOmega 3 0 i j)=
      ∑ k:Fin 3,(ppavTwoQInt k j:ℝ) • (Pi.single k Complex.I:AbelianCover 3) := by
  funext k
  fin_cases j <;> fin_cases k <;>
    norm_num [ppavZCoord_apply,ppavTwoP,ppavTwoPInt,ppavTwoQInt,
      ppavOmega_zero,ppavImBase,ppavImZero,ppavImZero3,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three,Pi.smul_apply,Complex.real_smul] <;> ring

/-- At t=0 the original Gauss–Manin vertical differential becomes the
normalized rectangular differential by the exact invertible marking
matrix 2Q, with the factor of 1/2 coming from z=2(x+i y). -/
private theorem d5RelativeD_rect (j:Fin 3) (f:AbelianCover 3→ℂ) (w:AbelianCover 3)
    (hf:DifferentiableAt ℝ f (ppavZCoord w)) :
    d5RelativeD 0 j (fun z=>f (ppavZCoord z)) w=
      ∑ k:Fin 3,((ppavTwoQInt k j:ℂ)/2)*d5RectD k f (ppavZCoord w) := by
  let D := fderiv ℝ f (ppavZCoord w)
  have hD : fderiv ℝ (fun z=>f (ppavZCoord z)) w=D.comp (ppavZCoord.restrictScalars ℝ) :=
    (hf.hasFDerivAt.comp w (ppavZCoord.restrictScalars ℝ).hasFDerivAt).fderiv
  unfold d5RelativeD d5RectD
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    d5ZCoord_basis,d5ZCoord_omega,map_sum,map_smul,Complex.real_smul]
  fin_cases j <;> norm_num [ppavTwoPInt,ppavTwoQInt,ppavOmega_zero,ppavImBase,
    ppavImZero,ppavImZero3,Fin.sum_univ_three] <;> ring

private def d5RectYLinear (i:Fin 3) : AbelianCover 3→L[ℝ]ℂ :=
  Complex.ofRealCLM.comp ((1/2:ℝ) • (Complex.imCLM.comp
    ((ContinuousLinearMap.proj (R:=ℂ) i).restrictScalars ℝ)))

private theorem d5RectYLinear_apply (i:Fin 3) (z:AbelianCover 3) :
    d5RectYLinear i z=(d5RectY z i:ℂ) := by
  simp [d5RectYLinear,d5RectY,div_eq_mul_inv,mul_comm]

private theorem d5RectYLinear_r (i j:Fin 3) : d5RectYLinear i (Pi.single j 1)=0 := by
  rw [d5RectYLinear_apply]
  by_cases h:i=j <;> simp [d5RectY,h]

private theorem d5RectYLinear_i (i j:Fin 3) : d5RectYLinear i (Pi.single j Complex.I)=
    if i=j then 1/2 else 0 := by
  rw [d5RectYLinear_apply]
  by_cases h:i=j <;> simp [d5RectY,h]

private def d5RectExponent (n:Fin 6) (p z:AbelianCover 3) : ℂ :=
  -(Real.pi:ℂ)*(d5RectDegree n:ℂ)*(d5RectYLinear (d5ProbeDir n) z)^2+
    4*(Real.pi:ℂ)*Complex.I*∑ j:Fin 3,d5RectGaugeWeight n p j*d5RectYLinear j z

private theorem d5RectGauge_as_exp (n:Fin 6) (p:AbelianCover 3) :
    d5RectGauge n p=fun z=>Complex.exp (d5RectExponent n p z) := by
  funext z
  simp only [d5RectGauge,d5RectExponent,d5RectYLinear_apply]

private theorem d5RectExponent_hasFDerivAt (n:Fin 6) (p z:AbelianCover 3) :
    HasFDerivAt (d5RectExponent n p)
      ((-2*(Real.pi:ℂ)*(d5RectDegree n:ℂ)*d5RectYLinear (d5ProbeDir n) z) •
        d5RectYLinear (d5ProbeDir n) +
        (4*(Real.pi:ℂ)*Complex.I) • ∑ j:Fin 3,d5RectGaugeWeight n p j • d5RectYLinear j) z := by
  have hY := (d5RectYLinear (d5ProbeDir n)).hasFDerivAt (x:=z)
  have hS := HasFDerivAt.sum (u:=Finset.univ)
    (fun j (_:j∈Finset.univ)=> (d5RectYLinear j).hasFDerivAt (x:=z) |>.const_smul (d5RectGaugeWeight n p j))
  have h := ((hY.pow 2).const_smul (-(Real.pi:ℂ)*(d5RectDegree n:ℂ))).add
    (hS.const_smul (4*(Real.pi:ℂ)*Complex.I))
  convert h using 1
  · funext w
    simp [d5RectExponent,smul_eq_mul,Finset.sum_apply]
  · ext w
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring

private theorem d5RectGauge_D (n:Fin 6) (p z:AbelianCover 3) (j:Fin 3) :
    d5RectD j (d5RectGauge n p) z=
      ((if j=d5ProbeDir n then -2*(Real.pi:ℂ)*(d5RectDegree n:ℂ)*(d5RectY z j:ℂ) else 0)+
        4*(Real.pi:ℂ)*Complex.I*d5RectGaugeWeight n p j)*d5RectGauge n p z := by
  rw [d5RectGauge_as_exp]
  unfold d5RectD
  rw [((d5RectExponent_hasFDerivAt n p z).cexp).fderiv]
  simp only [_root_.smul_apply,_root_.add_apply,_root_.sum_apply,smul_eq_mul,
    d5RectYLinear_r,d5RectYLinear_i,mul_zero,Finset.sum_const_zero,add_zero,sub_zero]
  have hS : (∑ i:Fin 3,d5RectGaugeWeight n p i*(if i=j then 1/2 else 0))=
      d5RectGaugeWeight n p j/2 := by
    rw [Finset.sum_eq_single j]
    · simp [div_eq_mul_inv]
    · intro i hi hij; simp [hij]
    · simp
  rw [hS,d5RectYLinear_apply]
  by_cases hj:j=d5ProbeDir n
  · rw [←hj,ite_eq_left rfl,ite_eq_left rfl]
    ring
  · rw [ite_eq_right hj,ite_eq_right (Ne.symm hj)]
    ring

/-- Conjugating the genuine scalar vertical differential by the actual
Gaussian/Poincare gauge gives exactly the oscillator on its active
axis and the shifted flat differential on each transverse axis. -/
private theorem d5RectRepresentative_D (p:AbelianCover 3)
    (f:AbelianCover 3→Fin 10→ℂ) (a:Fin 10) (z:AbelianCover 3)
    (hf:DifferentiableAt ℝ (fun w=>f w a) z) (j:Fin 3) :
    let n:=d5BlockLabel a
    d5RectD j (fun w=>d5RectRepresentative p f w a) z+
      ((if j=d5ProbeDir n then 2*(Real.pi:ℂ)*(d5RectDegree n:ℂ)*(d5RectY z j:ℂ) else 0)-
        4*(Real.pi:ℂ)*Complex.I*d5RectGaugeWeight n p j)*d5RectRepresentative p f z a=
      d5RectGauge n p z*d5RectD j (fun w=>f w a) z := by
  dsimp only
  have hG : DifferentiableAt ℝ (d5RectGauge (d5BlockLabel a) p) z := by
    rw [d5RectGauge_as_exp]
    exact ((d5RectExponent_hasFDerivAt _ _ _).cexp).differentiableAt
  unfold d5RectRepresentative
  rw [d5RectD_mul j hG hf,d5RectGauge_D]
  split_ifs <;> ring

end ActualRectangularDifferential

section ActualJetGluingComplex

private theorem d5JetRelativeD_const (j:Fin 3) (c:d5JetRing) (w:AbelianCover 3) :
    d5JetRelativeD j (fun _=>c) w=0 := by
  simp only [d5JetRelativeD,d5RelativeD_as_const,d5RelativeVelocity_as_const,d5ConstDiff,
    fderiv_const_apply,_root_.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  exact d5JetPackLinear.map_zero

private theorem d5JetRelativeD_sum {I:Type*} (s:Finset I) (j:Fin 3)
    (f:I→AbelianCover 3→d5JetRing) {w:AbelianCover 3}
    (hf:∀ i∈s,d5JetSmoothAt (f i) w) :
    d5JetRelativeD j (fun z=>∑ i∈s,f i z) w=∑ i∈s,d5JetRelativeD j (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d5JetRelativeD_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [d5JetRelativeD_add j (hf i (Finset.mem_insert_self _ _))
      (d5JetSmoothAt_sum s f (fun k hk=>hf k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk=>hf k (Finset.mem_insert_of_mem hk))]

private def d5JetVectorD {I:Type*} (j:Fin 3) (f:AbelianCover 3→I→d5JetRing)
    (w:AbelianCover 3) : I→d5JetRing := fun i=>d5JetRelativeD j (fun z=>f z i) w

private def d5JetMatrixD {I J:Type*} (j:Fin 3) (f:AbelianCover 3→Matrix I J d5JetRing)
    (w:AbelianCover 3) : Matrix I J d5JetRing :=
  fun i k=>d5JetRelativeD j (fun z=>f z i k) w

private def d5JetVectorSmoothAt {I:Type*} (f:AbelianCover 3→I→d5JetRing)
    (w:AbelianCover 3) : Prop := ∀ i,d5JetSmoothAt (fun z=>f z i) w

private theorem d5JetVectorD_smooth {I:Type*} (j:Fin 3) {f:AbelianCover 3→I→d5JetRing}
    {w:AbelianCover 3} (hf:d5JetVectorSmoothAt f w) :
    d5JetVectorSmoothAt (d5JetVectorD j f) w := fun i=>d5JetRelativeD_smoothAt j (hf i)

private theorem d5JetVectorD_congr {I:Type*} (j:Fin 3) {f g:AbelianCover 3→I→d5JetRing}
    {w:AbelianCover 3} (h:f=ᶠ[𝓝 w]g) :
    d5JetVectorD j f w=d5JetVectorD j g w := by
  funext i
  exact d5JetRelativeD_congrAt j (h.fun_comp (fun v=>v i))

private theorem d5JetVectorD_comm {I:Type*} (i j:Fin 3)
    {f:AbelianCover 3→I→d5JetRing} {w:AbelianCover 3} (hf:d5JetVectorSmoothAt f w) :
    d5JetVectorD i (d5JetVectorD j f) w=d5JetVectorD j (d5JetVectorD i f) w :=
  funext fun k=>d5JetRelativeD_comm i j (hf k)

private theorem d5JetMatVec_smooth {I J:Type*} [Fintype J]
    {A:AbelianCover 3→Matrix I J d5JetRing} {f:AbelianCover 3→J→d5JetRing}
    {w:AbelianCover 3} (hA:d5JetMatSmoothAt A w) (hf:d5JetVectorSmoothAt f w) :
    d5JetVectorSmoothAt (fun z=>A z *ᵥ f z) w := by
  intro i
  unfold Matrix.mulVec dotProduct
  exact d5JetSmoothAt_sum Finset.univ _ (fun k _=>d5JetSmoothAt_mul (hA i k) (hf k))

private theorem d5JetVectorD_mulVec {I J:Type*} [Fintype J]
    (j:Fin 3) {A:AbelianCover 3→Matrix I J d5JetRing} {f:AbelianCover 3→J→d5JetRing}
    {w:AbelianCover 3} (hA:d5JetMatSmoothAt A w) (hf:d5JetVectorSmoothAt f w) :
    d5JetVectorD j (fun z=>A z *ᵥ f z) w=
      d5JetMatrixD j A w *ᵥ f w+A w *ᵥ d5JetVectorD j f w := by
  funext i
  simp only [d5JetVectorD,d5JetMatrixD,Matrix.mulVec,dotProduct,Pi.add_apply]
  rw [d5JetRelativeD_sum Finset.univ j (fun k z=>A z i k*f z k)
    (fun k _=>d5JetSmoothAt_mul (hA i k) (hf k)),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [d5JetRelativeD_leibniz j (hA i k) (hf k)]
  ring

/-- Genuine jet Čech sections on the central universal cover. Smoothness
is required only on the actual central patch where the frame is valid. -/
private def d5JetCechSection {I K:Type*} [Fintype K] (W:I→Set (AbelianCover 3))
    (J:I→I→AbelianCover 3→Matrix K K d5JetRing)
    (f:I→AbelianCover 3→K→d5JetRing) : Prop :=
  (∀ i w,w∈W i→d5JetVectorSmoothAt (f i) w) ∧
  ∀ i k w,w∈W i∩W k→f i w=J i k w *ᵥ f k w

/-- The true holomorphic-transition differential acts on actual glued
smooth jets, rather than on unrelated coefficient functions. -/
private theorem d5JetCechSection_d {I K:Type*} [Fintype K] (W:I→Set (AbelianCover 3))
    (J:I→I→AbelianCover 3→Matrix K K d5JetRing)
    (hW:∀ i,IsOpen (W i))
    (hJ:∀ i k w,w∈W i∩W k→d5JetMatSmoothAt (J i k) w)
    (hclosed:∀ i k w,w∈W i∩W k→∀ j,d5JetMatrixD j (J i k) w=0)
    {f:I→AbelianCover 3→K→d5JetRing} (hf:d5JetCechSection W J f) (j:Fin 3) :
    d5JetCechSection W J (fun i=>d5JetVectorD j (f i)) := by
  refine ⟨fun i w hw=>d5JetVectorD_smooth j (hf.1 i w hw),?_⟩
  intro i k w hw
  have he : f i=ᶠ[𝓝 w](fun z=>J i k z *ᵥ f k z) :=
    Filter.mem_of_superset (((hW i).inter (hW k)).mem_nhds hw)
      (fun z hz=>hf.2 i k z hz)
  change d5JetVectorD j (f i) w=J i k w *ᵥ d5JetVectorD j (f k) w
  rw [d5JetVectorD_congr j he,d5JetVectorD_mulVec j (hJ i k w hw) (hf.1 k w hw.2),
    hclosed i k w hw j,Matrix.zero_mulVec,zero_add]

private theorem d5ActualCechJet_closed {I:Type*} (W:I→Set (PPAVTotalSpace 3))
    (M:I→I→PPAVTotalSpace 3→Matrix (Fin 4) (Fin 4) ℂ)
    (hW:∀ i,IsOpen (W i))
    (hM:∀ i k a b,ContMDiffOn 𝓘(ℂ,ℂ×AbelianCover 3) 𝓘(ℂ,ℂ) ∞
      (fun y=>M i k y a b) (W i∩W k))
    (i k:I) (w:AbelianCover 3) (hw:d5CentralCoverPoint w∈W i∩W k) (j:Fin 3) :
    d5JetMatrixD j (fun z=>d5MatrixJet (fun t=>M i k (d5PointPath (⟦z⟧:D5X 3) t))) w=0 := by
  ext a b
  change d5JetRelativeD j (fun z=>d5TaylorJet (fun t=>M i k (d5PointPath (⟦z⟧:D5X 3) t) a b)) w=0
  exact d5JetRelativeD_transition ((hW i).inter (hW k)) (hM i k a b)
    (by rwa [←d5CentralCoverPoint_GM]) j

/-- Matrix transport between actual jet and central frames, using their
two-sided pointwise inverse; no choice of a local inverse enters the
differentiation. -/
private theorem d5JetCechSection_transport {I K:Type*} [Fintype K]
    {W:I→Set (AbelianCover 3)} {J C:I→I→AbelianCover 3→Matrix K K d5JetRing}
    {G:I→AbelianCover 3→Matrix K K d5JetRing}
    (hG:∀ i w,w∈W i→d5JetMatSmoothAt (G i) w)
    (hcompat:∀ i k w,w∈W i∩W k→G i w*C i k w=J i k w*G k w)
    {f:I→AbelianCover 3→K→d5JetRing} (hf:d5JetCechSection W C f) :
    d5JetCechSection W J (fun i w=>G i w *ᵥ f i w) := by
  refine ⟨fun i w hw=>d5JetMatVec_smooth (hG i w hw) (hf.1 i w hw),?_⟩
  intro i k w hw
  change G i w *ᵥ f i w=J i k w *ᵥ (G k w *ᵥ f k w)
  rw [hf.2 i k w hw,Matrix.mulVec_mulVec,hcompat i k w hw,←Matrix.mulVec_mulVec]

private theorem d5JetCechSection_inverse_compat {I K:Type*} [Fintype K] [DecidableEq K]
    {W:I→Set (AbelianCover 3)} {J C:I→I→AbelianCover 3→Matrix K K d5JetRing}
    {G Q:I→AbelianCover 3→Matrix K K d5JetRing}
    (hQ:∀ i w,w∈W i→G i w*Q i w=1 ∧ Q i w*G i w=1)
    (hcompat:∀ i k w,w∈W i∩W k→G i w*C i k w=J i k w*G k w) :
    ∀ i k w,w∈W i∩W k→Q i w*J i k w=C i k w*Q k w := by
  intro i k w hw
  have h:=congrArg (fun A=>Q i w*A*Q k w) (hcompat i k w hw)
  calc
    Q i w*J i k w=(Q i w*(J i k w*G k w))*Q k w := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,(hQ k w hw.2).1,Matrix.mul_one]
    _ = (Q i w*(G i w*C i k w))*Q k w := h.symm
    _ = C i k w*Q k w := by rw [←Matrix.mul_assoc,(hQ i w hw.1).2,Matrix.one_mul]

end ActualJetGluingComplex

section ActualTwistedAxisSurjectivity

open scoped SchwartzMap

private theorem d5ComplexOscillator_smooth (a:ℝ) (b:ℂ) (f:ℝ→ℂ) (hf:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (d5ComplexOscillatorPrimitive a b f) := by
  let g:=d5ComplexOscillatorPrimitive a b f
  let L := fun x:ℝ=>2*(a:ℂ)*(x:ℂ)+b
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).add contDiff_const
  have hd (x:ℝ) := d5ComplexOscillator_derivative a b f hf.continuous x
  have hD : Differentiable ℝ g := fun x=>(hd x).differentiableAt
  have he : deriv g=fun x=>f x-L x*g x := funext fun x=>(hd x).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using hD.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨hD,by simp,?_⟩
    rw [he]
    exact (hf.of_le (by simp)).sub ((hL.of_le (by simp)).mul ih)

private theorem d5ComplexLinearFactor_deriv_bound (a:ℝ) (b:ℂ) (m:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ x,‖iteratedDeriv m (fun y:ℝ=>2*(a:ℂ)*(y:ℂ)+b) x‖≤C*(1+|x|) := by
  let L : ℝ→ℂ := fun y=>((2*a*y:ℝ):ℂ)
  have hL : ContDiff ℝ ∞ L := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  obtain ⟨C,hC,h⟩:=d5LinearFactor_deriv_bound a m
  refine ⟨C+‖b‖,by positivity,fun x=>?_⟩
  have he : (fun y:ℝ=>2*(a:ℂ)*(y:ℂ)+b)=(fun y=>L y+b) := by
    funext y
    simp [L]
  rw [he]
  change ‖iteratedDeriv m (L+(fun _:ℝ=>b)) x‖≤_
  rw [iteratedDeriv_add (hL.contDiffAt.of_le (by simp)) contDiffAt_const]
  have hb : ‖iteratedDeriv m (fun _:ℝ=>b) x‖≤‖b‖ := by
    cases m with
    | zero => simp
    | succ m => simp [iteratedDeriv_const]
  calc
    _ ≤ ‖iteratedDeriv m L x‖+‖iteratedDeriv m (fun _:ℝ=>b) x‖ := norm_add_le _ _
    _ ≤ C*(1+|x|)+‖b‖ := add_le_add (h x) hb
    _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg b) (abs_nonneg x)]

/-- The chosen primitive solves the genuinely complex shifted oscillator
and all its derivatives have the required weighted bounds. -/
private theorem d5ComplexOscillator_derivative_weighted {a:ℝ} (ha:0<a) (b:ℂ)
    (f:SchwartzMap ℝ ℂ) (m:ℕ) : d5WeightedDecay (iteratedDeriv m (d5ComplexOscillatorPrimitive a b f)) := by
  let g:=d5ComplexOscillatorPrimitive a b f
  let L (x:ℝ):ℂ:=2*(a:ℂ)*(x:ℂ)+b
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).add contDiff_const
  have hf : ContDiff ℝ ∞ (f:ℝ→ℂ) := f.smooth ⊤
  have hg : ContDiff ℝ ∞ g := d5ComplexOscillator_smooth a b f hf
  have hd : deriv g=fun x=>f x-L x*g x :=
    funext fun x=>(d5ComplexOscillator_derivative a b f hf.continuous x).deriv
  have h0 : d5WeightedDecay g := by
    intro n
    obtain ⟨C,hC,h⟩:=d5Schwartz_weighted f n
    refine ⟨(C*Real.exp (‖b‖^2/(2*a)))*(∫ t:ℝ,d5OscillatorMajorant (a/2) n t),?_,fun x=>?_⟩
    · exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg
        (d5OscillatorMajorant_nonneg (a/2) n))
    · change (1+|x|)^n*‖d5ComplexOscillatorPrimitive a b f x‖≤_
      rw [d5ComplexOscillator_formula]
      simpa only [add_zero] using d5ComplexOscillatorMoment_weighted ha le_rfl 0 n
        f hf.continuous hC h x
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using h0
    | succ m =>
      change d5WeightedDecay (iteratedDeriv (m+1) g)
      rw [iteratedDeriv_succ',hd]
      have hsub : iteratedDeriv m (fun x=>f x-L x*g x) =
          fun x=>iteratedDeriv m f x-iteratedDeriv m (fun x=>L x*g x) x := by
        funext x
        exact iteratedDeriv_sub (hf.contDiffAt.of_le (by simp)) ((hL.mul hg).contDiffAt.of_le (by simp))
      rw [hsub]
      apply d5WeightedDecay_sub (d5Schwartz_derivative_weighted f m)
      have hprod : iteratedDeriv m (fun x=>L x*g x)=
          fun x=>∑ i∈Finset.range (m+1),(m.choose i:ℂ)*iteratedDeriv i L x*iteratedDeriv (m-i) g x := by
        funext x
        change iteratedDeriv m (L*g) x=_
        simpa only [mul_assoc] using iteratedDeriv_mul (hL.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
      rw [hprod]
      apply d5WeightedDecay_sum
      intro i hi
      obtain ⟨C,hC,hb⟩:=d5ComplexLinearFactor_deriv_bound a b i
      have hgi : d5WeightedDecay (iteratedDeriv (m-i) g) := ih (m-i) (by omega)
      have he : (fun x=>(m.choose i:ℂ)*iteratedDeriv i L x*iteratedDeriv (m-i) g x)=
          fun x=>(m.choose i:ℂ)*(iteratedDeriv i L x*iteratedDeriv (m-i) g x) := by funext x; ring
      rw [he]
      exact d5WeightedDecay_const_mul _ (d5WeightedDecay_linearGrowth hC hb hgi)

private def d5ComplexOscillatorSchwartz {a:ℝ} (ha:0<a) (b:ℂ) (f:SchwartzMap ℝ ℂ) :
    SchwartzMap ℝ ℂ :=
  ⟨d5ComplexOscillatorPrimitive a b f,d5ComplexOscillator_smooth a b f (f.smooth ⊤),fun k n=>by
    obtain ⟨C,hC,h⟩:=d5ComplexOscillator_derivative_weighted ha b f n k
    refine ⟨C,fun x=>?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |x|≤1+|x|) k) (norm_nonneg _)).trans (h x)⟩

private theorem d5ComplexOscillatorSchwartz_solve {a:ℝ} (ha:0<a) (b:ℂ) (f:SchwartzMap ℝ ℂ) (x:ℝ) :
    deriv (d5ComplexOscillatorSchwartz ha b f) x+
      (2*(a:ℂ)*(x:ℂ)+b)*(d5ComplexOscillatorSchwartz ha b f) x=f x := by
  change deriv (d5ComplexOscillatorPrimitive a b f) x+
    (2*(a:ℂ)*(x:ℂ)+b)*d5ComplexOscillatorPrimitive a b f x=f x
  rw [(d5ComplexOscillator_derivative a b f (f.smooth ⊤).continuous x).deriv,sub_add_cancel]

end ActualTwistedAxisSurjectivity

section ActualCentralNodeCocycle

private def d5NodePointB (r:Fin 6) : AbelianCover 3 :=
  d5ProbePointB r (d5NodePlusParameter r)

private theorem d5NodeEB_pairing (r:Fin 6) (l:(ppavPeriodData 3).L₀) :
    ppavNodeEB r l=∑ j:Fin 3,(((d5NodePointB r j).re:ℂ)*(ppavLatticeS l j:ℂ)-
      ((d5NodePointB r j).im:ℂ)*(ppavLatticeM l j:ℂ)) := by
  fin_cases r <;>
    norm_num [ppavNodeEB,d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
      Fin.sum_univ_three]
  all_goals ring

/-- Actual finite flat summand of the theta-kernel presentation,
twisted by the same holomorphic Poincare character as the ten rows. -/
private def d5CentralDual6 (p:AbelianCover 3) (f:AbelianCover 3→Fin 6→ℂ) : Prop :=
  ∀ l:(ppavPeriodData 3).L₀,∀ z,f (z+ppavZCoord l.val) ᵥ* ppavJ6 l =
    Complex.exp (-2*(Real.pi:ℂ)*Complex.I*
      ∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ)) • f z

private theorem d5CentralDual6_scalar {p:AbelianCover 3} {f:AbelianCover 3→Fin 6→ℂ}
    (hf:d5CentralDual6 p f) (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3) (r:Fin 6) :
    f (z+ppavZCoord l.val) r=
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))+
        2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l)*f z r := by
  have h:=congrFun (hf l z) r
  rw [ppavJ6,Matrix.vecMul_diagonal] at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l))
  rw [h]
  conv_rhs => rw [mul_right_comm,←Complex.exp_add]
  congr 2
  ring

/-- The actual node row becomes periodic on all of the original
Gaussian lattice by a holomorphic-parameter smooth gauge. -/
private def d5FlatNodeGauge (r:Fin 6) (p z:AbelianCover 3) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*
    ∑ j:Fin 3,((p j-((d5NodePointB r j).re:ℂ))*((z j).im:ℂ)+
      ((d5NodePointB r j).im:ℂ)*((z j).re:ℂ)))

private theorem d5FlatNodeGauge_factor (r:Fin 6) (p z:AbelianCover 3) (l:(ppavPeriodData 3).L₀) :
    d5FlatNodeGauge r p (z+ppavZCoord l.val)*
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))+
        2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l)=d5FlatNodeGauge r p z := by
  unfold d5FlatNodeGauge
  rw [←Complex.exp_add,d5NodeEB_pairing]
  congr 1
  have hR (j:Fin 3) : ((z+ppavZCoord l.val) j).re=(z j).re+(ppavLatticeM l j:ℝ) := by
    rw [Pi.add_apply,ppavZCoord_L0]
    simp [Complex.add_re,Complex.mul_re]
  have hI (j:Fin 3) : ((z+ppavZCoord l.val) j).im=(z j).im+(ppavLatticeS l j:ℝ) := by
    rw [Pi.add_apply,ppavZCoord_L0]
    simp [Complex.add_im,Complex.mul_im]
  simp_rw [hR,hI,Complex.ofReal_add,Complex.ofReal_intCast]
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem d5CentralDual6_periodic {p:AbelianCover 3} {f:AbelianCover 3→Fin 6→ℂ}
    (hf:d5CentralDual6 p f) (r:Fin 6) (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3) :
    d5FlatNodeGauge r p (z+ppavZCoord l.val)*f (z+ppavZCoord l.val) r=
      d5FlatNodeGauge r p z*f z r := by
  rw [d5CentralDual6_scalar hf,←mul_assoc,d5FlatNodeGauge_factor]

/-- The real six-row inclusion is exactly the original theta row
matrix, and respects the same twisted automorphy on the full lattice. -/
private theorem d5CentralDual6_to10 {p:AbelianCover 3} {f:AbelianCover 3→Fin 6→ℂ}
    (hf:d5CentralDual6 p f) : d5CentralDualRow p (fun z=>f z ᵥ* ppavG0 z) := by
  intro l z
  change (f (z+ppavZCoord l.val) ᵥ* ppavG0 (z+ppavZCoord l.val)) ᵥ* ppavJE10 l z=_
  rw [Matrix.vecMul_vecMul,ppavG0_intertwine_JE10,←Matrix.vecMul_vecMul,hf l z,Matrix.smul_vecMul]

private theorem d5RectD_holomorphic (j:Fin 3) {f:AbelianCover 3→ℂ} {z:AbelianCover 3}
    (hf:DifferentiableAt ℂ f z) : d5RectD j f z=0 := by
  unfold d5RectD
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have h : (Pi.single j Complex.I:AbelianCover 3)=Complex.I • Pi.single j 1 := by
    funext k
    by_cases hk:k=j <;> simp [hk,Pi.smul_apply]
  rw [h,map_smul,smul_eq_mul,sub_self,mul_zero]

private theorem d5CentralDual6_map_closed (j:Fin 3) (r:Fin 6) (a:Fin 10) (z:AbelianCover 3) :
    d5RectD j (fun w=>ppavG0 w r a) z=0 :=
  d5RectD_holomorphic j (((contDiff_ppavG0_entry r a).differentiable (by simp)) z)

private theorem d5RectD_sum {I:Type*} (s:Finset I) (j:Fin 3)
    (f:I→AbelianCover 3→ℂ) {z:AbelianCover 3}
    (hf:∀ i∈s,DifferentiableAt ℝ (f i) z) :
    d5RectD j (fun w=>∑ i∈s,f i w) z=∑ i∈s,d5RectD j (f i) z := by
  have hd := (HasFDerivAt.sum (u:=s) (fun i hi=>(hf i hi).hasFDerivAt)).fderiv
  rw [d5RectD,show (fun w=>∑ i∈s,f i w)=∑ i∈s,f i from funext fun w=>by simp,hd]
  simp only [_root_.sum_apply,d5RectD,Finset.mul_sum,←Finset.sum_sub_distrib]

/-- The actual map between central bundles is a chain map in the
normalized vertical differential. -/
private theorem d5CentralDual6_map_D (j:Fin 3) (f:AbelianCover 3→Fin 6→ℂ) (z:AbelianCover 3)
    (hf:∀ r,DifferentiableAt ℝ (fun w=>f w r) z) :
    (fun a=>d5RectD j (fun w=>(f w ᵥ* ppavG0 w) a) z)=
      (fun r=>d5RectD j (fun w=>f w r) z) ᵥ* ppavG0 z := by
  funext a
  simp only [Matrix.vecMul,dotProduct]
  have hG (r:Fin 6) : DifferentiableAt ℝ (fun w=>ppavG0 w r a) z :=
    (((contDiff_ppavG0_entry r a).differentiable (by simp)) z).restrictScalars ℝ
  rw [d5RectD_sum Finset.univ j (fun r w=>f w r*ppavG0 w r a) (fun r _=>(hf r).mul (hG r))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [d5RectD_mul j (hf r) (hG r),d5CentralDual6_map_closed,mul_zero,zero_add,mul_comm]

end ActualCentralNodeCocycle

section ActualCentralDualExactSequence

private def d5LocalTopInverse (yi y:AbelianCover 3) : Matrix (Fin 10) (Fin 6) ℂ :=
  fun a r=>((ppavAugMatrix yi y).det)⁻¹*
    (ppavAugMatrix yi y).adjugate a (ppavAugEquiv (Sum.inl r))

private theorem d5G0_mul_topInverse {yi y:AbelianCover 3}
    (hd:(ppavAugMatrix yi y).det≠0) :
    ppavG0 (ppavZCoord y)*d5LocalTopInverse yi y=1 := by
  let A:=ppavAugMatrix yi y
  let Q : Matrix (Fin 10) (Fin 10) ℂ:=A.det⁻¹ • A.adjugate
  have hAQ : A*Q=1 := by
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hd,one_smul]
  ext r s
  have h:=congrArg (fun B:Matrix (Fin 10) (Fin 10) ℂ=>B (ppavAugEquiv (Sum.inl r))
      (ppavAugEquiv (Sum.inl s))) hAQ
  have he : (1:Matrix (Fin 10) (Fin 10) ℂ) (ppavAugEquiv (Sum.inl r))
      (ppavAugEquiv (Sum.inl s))=(1:Matrix (Fin 6) (Fin 6) ℂ) r s := by
    by_cases hrs:r=s
    · subst s; simp
    · have hne : ppavAugEquiv (Sum.inl r)≠ppavAugEquiv (Sum.inl s) :=
        fun he=>hrs (Sum.inl.inj (ppavAugEquiv.injective he))
      simp [hrs,hne]
  rw [he] at h
  simpa only [A,Q,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,ppavAugMatrix_inl,
    d5LocalTopInverse] using h

private theorem d5CentralRow_decomposition {yi y:AbelianCover 3} (hd:(ppavAugMatrix yi y).det≠0)
    (v:Fin 10→ℂ) :
    v=(v ᵥ* d5LocalTopInverse yi y) ᵥ* ppavG0 (ppavZCoord y)+
      (v ᵥ* ppavLocalFrame yi y) ᵥ* ppavBotProj yi := by
  let A:=ppavAugMatrix yi y
  let Q : Matrix (Fin 10) (Fin 10) ℂ:=A.det⁻¹ • A.adjugate
  have hQA : Q*A=1 := by
    rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ hd,one_smul]
  have he : (v ᵥ* Q) ᵥ* A=v := by rw [Matrix.vecMul_vecMul,hQA,Matrix.vecMul_one]
  have htop (r:Fin 6) : (v ᵥ* Q) (ppavAugEquiv (Sum.inl r))=
      (v ᵥ* d5LocalTopInverse yi y) r := by
    simp [Matrix.vecMul,dotProduct,Q,A,d5LocalTopInverse]
  have hbottom (a:Fin 4) : (v ᵥ* Q) (ppavAugEquiv (Sum.inr a))=
      (v ᵥ* ppavLocalFrame yi y) a := by
    simp [Matrix.vecMul,dotProduct,Q,A,ppavLocalFrame]
  funext a
  calc
    v a= ((v ᵥ* Q) ᵥ* A) a := congrFun he.symm a
    _ = _ := by
      change (∑ i:Fin 10,(v ᵥ* Q) i*A i a)=_
      rw [←ppavAugEquiv.sum_comp,Fintype.sum_sum_type]
      simp only [A,ppavAugMatrix_inl,ppavAugMatrix_inr,htop,hbottom,Pi.add_apply]
      rfl

/-- Local exact sequence of the actual dual theta presentation. The
kernel of evaluation in the augmented kernel frame is exactly the
original six-dimensional row subspace, with a unique lift. -/
private theorem d5CentralDualExact {yi y:AbelianCover 3} (hd:(ppavAugMatrix yi y).det≠0) :
    Function.Injective (fun v:Fin 6→ℂ=>v ᵥ* ppavG0 (ppavZCoord y)) ∧
    Function.Surjective (fun v:Fin 10→ℂ=>v ᵥ* ppavLocalFrame yi y) ∧
    ∀ v:Fin 10→ℂ,(v ᵥ* ppavLocalFrame yi y=0)↔
      ∃! u:Fin 6→ℂ,u ᵥ* ppavG0 (ppavZCoord y)=v := by
  have hinj : Function.Injective (fun v:Fin 6→ℂ=>v ᵥ* ppavG0 (ppavZCoord y)) := by
    intro u v huv
    have h:=congrArg (fun w:Fin 10→ℂ=>w ᵥ* d5LocalTopInverse yi y) huv
    simpa only [Matrix.vecMul_vecMul,d5G0_mul_topInverse hd,Matrix.vecMul_one] using h
  refine ⟨hinj,fun v=>⟨v ᵥ* ppavBotProj yi,by
    change (v ᵥ* ppavBotProj yi) ᵥ* ppavLocalFrame yi y=v
    rw [Matrix.vecMul_vecMul,ppavBotProj_mul_localFrame hd,Matrix.vecMul_one]⟩,fun v=>?_⟩
  constructor
  · intro hz
    have h:=d5CentralRow_decomposition hd v
    rw [hz,Matrix.zero_vecMul,add_zero] at h
    exact ⟨v ᵥ* d5LocalTopInverse yi y,h.symm,fun u hu=>hinj (hu.trans h)⟩
  · rintro ⟨u,hu,_⟩
    rw [← hu,Matrix.vecMul_vecMul,ppavG0_mul_localFrame hd,Matrix.vecMul_zero]

private theorem d5LocalTopInverse_holo {yi y:AbelianCover 3} (hd:(ppavAugMatrix yi y).det≠0)
    (a:Fin 10) (r:Fin 6) :
    ContDiffAt ℂ ∞ (fun w=>d5LocalTopInverse yi w a r) y :=
  ((contDiff_ppavAugMatrix_det yi).contDiffAt.inv hd).mul
    ((contDiff_matrix_adjugate (contDiff_ppavAugMatrix_entry yi) a
      (ppavAugEquiv (Sum.inl r))).contDiffAt)

end ActualCentralDualExactSequence

section ActualMovingDualPeriods

private def d5NormalizedVelocity : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(0:ℂ),0,1;0,0,1;1,1,0]

private theorem d5NormalizedVelocity_exact :
    ppavTwoP*(ppavVelMat 3).map Complex.ofReal =
      d5NormalizedVelocity*(ppavTwoQInt.map Int.cast) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ppavTwoP,ppavTwoPInt,ppavTwoQInt,d5NormalizedVelocity,ppavVelMat,
      ppavVelReal3,Matrix.mul_apply,Fin.sum_univ_three]

/-- The genuine normalized dual periods of the moving family are
m/2+(i I+t S)s/2, not fixed periods from the special central torus. -/
private def d5MovingDualPeriodB (t:ℂ) (a b:Fin 3→ℤ) : AbelianCover 3 :=
  (1/2:ℂ) • ((fun i=>( (ppavTwoPInt *ᵥ a) i:ℂ)) +
    (Complex.I • (1:Matrix (Fin 3) (Fin 3) ℂ)+t • d5NormalizedVelocity) *ᵥ
      (fun i=>((ppavTwoQInt *ᵥ b) i:ℂ)))

/-- The normalized periods are exactly the periods in the actual
Poincare parameterization, under the genuine marking matrix. -/
private theorem d5MovingDualPeriodB_toA {t:ℂ} (ht:t∈(ppavPeriodData 3).base)
    (a b:Fin 3→ℤ) :
    (ppavTwoQInt.transpose.map Int.cast) *ᵥ d5MovingDualPeriodB t a b=
      (fun i=>(a i:ℂ))+ppavOmega 3 t *ᵥ (fun i=>(b i:ℂ)) := by
  funext i
  rw [ppavOmega_of_mem ht]
  fin_cases i <;>
    norm_num [d5MovingDualPeriodB,ppavOmegaLinear,ppavImBase,ppavImZero,ppavImZero3,ppavVelMat,
      ppavVelReal3,ppavTwoPInt,ppavTwoQInt,d5NormalizedVelocity,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three,Matrix.one_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.transpose_apply,Int.cast_add,
      Int.cast_mul] <;> ring

private theorem d5GMPeriod_actual (t:ℂ) (l:(ppavPeriodData 3).L₀) (i:Fin 3) :
    ppavGMTransport 3 t l.val i=(ppavLatticeP l i:ℂ)+
      ∑ j:Fin 3,(ppavLatticeQ l j:ℂ)*ppavOmega 3 t i j := by
  rw [ppavGMTransport_apply]
  change ((l.val i).re:ℂ)+∑ j:Fin 3,
    (((ppavImBaseInv 3 *ᵥ fun m=>(l.val m).im) j:ℝ):ℂ)*ppavOmega 3 t i j=_
  have hR : (l.val i).re=(ppavLatticeP l i:ℝ) := by
    rw [ppavL0_val_eq]
    simp [Fin.sum_univ_three,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [hR,Complex.ofReal_intCast]
  simp_rw [←d5QCoord_apply,d5QCoord_lattice,Complex.ofReal_intCast]

private def d5MovingDualGauge (t:ℂ) (b:Fin 3→ℤ) (w:AbelianCover 3) : ℂ :=
  Complex.exp (-2*(Real.pi:ℂ)*Complex.I*
    ∑ i:Fin 3,(b i:ℂ)*ppavGMTransport 3 t w i)

/-- Multiplication by the genuine holomorphic period gauge realizes
the shift of the full Poincare character by Ω(t)b. -/
private theorem d5MovingDualGauge_lattice (t:ℂ) (b:Fin 3→ℤ) (w:AbelianCover 3)
    (l:(ppavPeriodData 3).L₀) :
    d5MovingDualGauge t b (w+l.val)=
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*
        ∑ j:Fin 3,(ppavOmega 3 t *ᵥ (fun i=>(b i:ℂ))) j*(ppavLatticeQ l j:ℂ))*
        d5MovingDualGauge t b w := by
  unfold d5MovingDualGauge
  rw [map_add]
  simp only [Pi.add_apply,d5GMPeriod_actual,mul_add,Finset.sum_add_distrib]
  have hsym (i j:Fin 3) : ppavOmega 3 t i j=ppavOmega 3 t j i :=
    congrFun (congrFun (ppavOmega_isSymm 3 t).eq j) i
  have hΩ : (∑ i:Fin 3,(b i:ℂ)*(∑ j:Fin 3,(ppavLatticeQ l j:ℂ)*ppavOmega 3 t i j))=
      ∑ j:Fin 3,(ppavOmega 3 t *ᵥ (fun i=>(b i:ℂ))) j*(ppavLatticeQ l j:ℂ) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsym i j]
    ring
  have hZ : Complex.exp (-2*(Real.pi:ℂ)*Complex.I*
      ∑ i:Fin 3,(b i:ℂ)*(ppavLatticeP l i:ℂ))=1 := by
    rw [←show ((∑ i:Fin 3,b i*ppavLatticeP l i:ℤ):ℂ)=
      ∑ i:Fin 3,(b i:ℂ)*(ppavLatticeP l i:ℂ) by push_cast; rfl]
    rw [show -2*(Real.pi:ℂ)*Complex.I*((∑ i:Fin 3,b i*ppavLatticeP l i:ℤ):ℂ)=
      ((-(∑ i:Fin 3,b i*ppavLatticeP l i:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  -- Regroup the exact sums before exponentiating the integral period.
  rw [hΩ]
  rw [show ∀ x y z:ℂ,x+(y+z)=y+(z+x) by intros; ring]
  rw [Complex.exp_add,hZ,one_mul,Complex.exp_add]

/-- The actual gauge is annihilated by the moving relative derivative,
including every t-jet; no fixed-torus quasi-periodicity assumption. -/
private theorem d5MovingDualGauge_closed (t:ℂ) (b:Fin 3→ℤ) (j:Fin 3) (w:AbelianCover 3) :
    d5RelativeD t j (d5MovingDualGauge t b) w=0 := by
  let F := fun z:AbelianCover 3=>Complex.exp (-2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,(b i:ℂ)*z i)
  let L:AbelianCover 3→L[ℂ]ℂ := (-2*(Real.pi:ℂ)*Complex.I) •
    ∑ i:Fin 3,(b i:ℂ) • (ContinuousLinearMap.proj i:AbelianCover 3→L[ℂ]ℂ)
  have hFe : F=(fun z=>Complex.exp (L z)) := by
    funext z
    simp [F,L,smul_eq_mul,_root_.sum_apply]
  have hF : DifferentiableAt ℂ F (ppavGMTransport 3 t w) := by
    rw [hFe]
    exact L.differentiableAt.cexp
  exact d5RelativeD_pullback t j F w hF

end ActualMovingDualPeriods

section ActualPositiveTwistedResolution

open scoped SchwartzMap

private theorem d5AxisSynth_twisted_solve (d r:ℤ) (b:ℂ) (f:ℝ×ℝ→ℂ)
    (g h:SchwartzMap ℝ ℂ) (ha:d5AxisAutomorphy d f)
    (hh:∀ x,h x=d5AxisCoeff f r x)
    (hg:∀ x,deriv g x+(2*(Real.pi:ℂ)*((r:ℂ)+(d:ℂ)*(x:ℂ))+b)*g x=h x)
    (p:ℝ×ℝ) :
    d5AxisTwistedDolbeault d b (d5AxisSynth d r g 0 0) p =
      ∑' k:ℤ,d5AxisPhase (-(r+k*d)) p.1*d5AxisCoeff f (r+k*d) p.2 := by
  rw [d5AxisTwistedDolbeault,d5AxisDolbeault,d5AxisSynth_dy,d5AxisSynth_dx]
  let c:ℂ:=2*(Real.pi:ℂ)*(d:ℂ)*(p.2:ℂ)
  change d5AxisSynth d r g 0 1 p-Complex.I*d5AxisSynth d r g 1 0 p+
    c*d5AxisSynth d r g 0 0 p+b*d5AxisSynth d r g 0 0 p=_
  unfold d5AxisSynth
  have hsY := (d5Series_summable d r g 0 1 p).of_norm
  have hsX := (d5Series_summable d r g 1 0 p).of_norm
  have hs0 := (d5Series_summable d r g 0 0 p).of_norm
  rw [←tsum_mul_left,←tsum_mul_left,←tsum_mul_left,
    ←Summable.tsum_sub hsY (hsX.mul_left Complex.I),
    ←Summable.tsum_add (hsY.sub (hsX.mul_left Complex.I)) (hs0.mul_left c),
    ←Summable.tsum_add ((hsY.sub (hsX.mul_left Complex.I)).add (hs0.mul_left c)) (hs0.mul_left b)]
  apply tsum_congr
  intro k
  have he := hg (p.2+(k:ℝ))
  rw [hh,d5AxisCoeff_shift_int ha] at he
  simp only [d5SeriesTerm,d5SchwartzDN,SchwartzMap.derivCLM_apply,pow_zero,pow_one,one_mul]
  rw [←he]
  simp only [c,d5SeriesOmega,Complex.ofReal_add]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem d5AxisTwistedDolbeault_sum {I:Type*} (d:ℤ) (b:ℂ) (s:Finset I)
    (f:I→ℝ×ℝ→ℂ) (hf:∀ i∈s,ContDiff ℝ ∞ (f i)) (p:ℝ×ℝ) :
    d5AxisTwistedDolbeault d b (fun x=>∑ i∈s,f i x) p =
      ∑ i∈s,d5AxisTwistedDolbeault d b (f i) p := by
  simp only [d5AxisTwistedDolbeault,d5AxisDolbeault_sum d s f hf p,Finset.mul_sum,Finset.sum_add_distrib]

/-- Positive axis exactness for every complex holomorphic dual parameter,
using the actual unrestricted Schwartz primitive and full Fourier series.
This is the scalar geometric factor, not a finite-dimensional proxy. -/
private theorem d5PositiveAxis_twisted_exact (d:ℤ) (hd:0<d) (b:ℂ) (f:ℝ×ℝ→ℂ)
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy d f) :
    ∃ u:ℝ×ℝ→ℂ,ContDiff ℝ ∞ u ∧ d5AxisAutomorphy d u ∧
      d5AxisTwistedDolbeault d b u=f := by
  let _ : NeZero d.toNat := ⟨by omega⟩
  have hH (r:Fin d.toNat) := d5AxisCoeff_unwrapped hd hf ha (r.val:ℤ)
  choose h hh using hH
  have ha0 : 0<Real.pi*(d:ℝ) := mul_pos Real.pi_pos (by exact_mod_cast hd)
  let g (r:Fin d.toNat) := d5ComplexOscillatorSchwartz ha0 (2*(Real.pi:ℂ)*(r.val:ℂ)+b) (h r)
  have hg (r:Fin d.toNat) (x:ℝ) : deriv (g r) x+
      (2*(Real.pi:ℂ)*((r.val:ℂ)+(d:ℂ)*(x:ℂ))+b)*g r x=h r x := by
    have he := d5ComplexOscillatorSchwartz_solve ha0 (2*(Real.pi:ℂ)*(r.val:ℂ)+b) (h r) x
    change deriv (g r) x+_ * g r x=_
    dsimp only [g]
    rw [←he]
    push_cast
    ring
  let u (p:ℝ×ℝ) := ∑ r:Fin d.toNat,d5AxisSynth d (r.val:ℤ) (g r) 0 0 p
  refine ⟨u,ContDiff.sum (fun r _=>d5AxisSynth_smooth _ _ _ _ _),?_,?_⟩
  · constructor
    · intro x y
      unfold u
      apply Finset.sum_congr rfl
      intro r hr
      exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).1 x y
    · intro x y
      unfold u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).2 x y
  · funext p
    unfold u
    rw [d5AxisTwistedDolbeault_sum d b Finset.univ _ (fun r _=>d5AxisSynth_smooth _ _ _ _ _)]
    have hsolve (r:Fin d.toNat) :
        d5AxisTwistedDolbeault d b (d5AxisSynth d (r.val:ℤ) (g r) 0 0) p =
        ∑' k:ℤ,d5AxisPhase (-((r.val:ℤ)+k*d)) p.1*d5AxisCoeff f ((r.val:ℤ)+k*d) p.2 :=
      d5AxisSynth_twisted_solve d (r.val:ℤ) b f (g r) (h r) ha (hh r)
        (by simpa only [Int.cast_natCast] using hg r) p
    simp_rw [hsolve]
    rw [d5Axis_fourier_reconstruct hf ha p.1 p.2]
    let F (n:ℤ):=d5AxisPhase (-n) p.1*d5AxisCoeff f n p.2
    have hFS : Summable F := by
      apply Summable.of_norm
      simpa only [F,norm_mul,d5AxisPhase_norm,one_mul] using d5AxisCoeff_summable hf ha p.2
    have hdn : (d.toNat:ℤ)=d := Int.toNat_of_nonneg hd.le
    let e := (Int.divModEquiv d.toNat).symm
    have he (p:ℤ×Fin d.toNat) : e p=(p.2.val:ℤ)+p.1*d := by
      simp [e,Int.divModEquiv_symm_apply,hdn,add_comm]
    calc
      _ = ∑ r:Fin d.toNat,∑' k:ℤ,F ((r.val:ℤ)+k*d) := rfl
      _ = ∑' q:Fin d.toNat×ℤ,F ((q.1.val:ℤ)+q.2*d) := by
        have hE' : Summable (F∘(Equiv.prodComm (Fin d.toNat) ℤ).trans e) :=
          ((Equiv.prodComm (Fin d.toNat) ℤ).trans e).summable_iff.mpr hFS
        have hS : Summable (fun q:Fin d.toNat×ℤ=>F ((q.1.val:ℤ)+q.2*d)) := by
          simpa [Function.comp_def,he] using hE'
        rw [hS.tsum_prod,tsum_fintype]
      _ = ∑' q:Fin d.toNat×ℤ,F (((Equiv.prodComm (Fin d.toNat) ℤ).trans e) q) := by
        apply tsum_congr
        intro q
        rw [Equiv.trans_apply,he]; rfl
      _ = ∑' n:ℤ,F n := ((Equiv.prodComm (Fin d.toNat) ℤ).trans e).tsum_eq F

end ActualPositiveTwistedResolution

section UniformParameterSchwartzBounds

variable {P V:Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P]
  [IsScalarTower ℝ ℂ P] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsScalarTower ℝ ℂ P] in
/-- The actual jointly smooth holomorphic-parameter functions remain in
that class under every constant directional derivative (including all
mixed base/fiber derivative orders). -/
private theorem d5CR_constDir {S:Set (P×V)} (hS:IsOpen S) {f:P×V→ℂ}
    (hf:d5CRSmooth S f) (u:P×V) :
    d5CRSmooth S (fun x=>fderiv ℝ f x u) := by
  refine ⟨d5CR_dir_smooth hS hf.1 u,fun x hx v=>?_⟩
  have hs := (hf.1.contDiffAt (hS.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  rw [d5CR_dir_derivative hS hf.1 hx,d5CR_dir_derivative hS hf.1 hx,
    hs (Complex.I • v,0) u,hs (v,0) u]
  have he : (fun z:P×V=>fderiv ℝ f z (Complex.I • v,0)) =ᶠ[𝓝 x]
      (fun z=>Complex.I*fderiv ℝ f z (v,0)) :=
    Filter.mem_of_superset (hS.mem_nhds hx) (fun z hz=>hf.2 z hz v)
  have hd : DifferentiableAt ℝ (fun z:P×V=>fderiv ℝ f z (v,0)) x :=
    ((d5CR_dir_smooth hS hf.1 (v,0)).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have h := congrArg (fun L:(P×V)→L[ℝ]ℂ=>L u) he.fderiv_eq
  rw [d5CR_dir_derivative hS hf.1 hx] at h
  change (fderiv ℝ (fderiv ℝ f) x u) (Complex.I • v,0)=
    fderiv ℝ (fun z=>Complex.I • fderiv ℝ f z (v,0)) x u at h
  rw [fderiv_fun_const_smul hd,_root_.smul_apply,smul_eq_mul,
    d5CR_dir_derivative hS hf.1 hx] at h
  exact h

/-- Rapid decay uniformly on every compact subset of the actual complex
dual-parameter domain. -/
private def d5UniformWeighted (U:Set P) (f:P×ℝ→ℂ) : Prop :=
  ∀ K:Set P,IsCompact K→K⊆U→∀ n:ℕ,∃ C:ℝ,0≤C ∧
    ∀ p∈K,∀ x:ℝ,(1+|x|)^n*‖f (p,x)‖≤C

/-- A first derivative in any parameter unit direction admits a uniform
weighted bound on K from the bound on a larger compact set K'. This is
the honest complex Cauchy estimate along parameter lines. It is what
permits the uniform estimates at all parameter differentiations in
Fourier synthesis without choosing unrelated pointwise primitives. -/
private theorem d5UniformWeighted_parameterDerivative [FiniteDimensional ℝ P] {U:Set P}
    (hU:IsOpen U) {f:P×ℝ→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f)
    (h:d5UniformWeighted U f) (K:Set P) (hK:IsCompact K) (hKU:K⊆U) (n:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ p∈K,∀ x:ℝ,∀ u:P,‖u‖≤1 →
      (1+|x|)^n*‖fderiv ℝ f (p,x) (u,0)‖≤C := by
  obtain ⟨R,hR,hRU⟩:=hK.exists_cthickening_subset_open hU hKU
  let K':=Metric.cthickening R K
  obtain ⟨C,hC,hB⟩:=h K' (hK.cthickening (r:=R)) hRU n
  refine ⟨C/R,by positivity,fun p hp x u hu=>?_⟩
  let E:=fun v:ℂ=>f (p+v • u,x)
  have hmem (v:ℂ) (hv:v∈Metric.closedBall (0:ℂ) R) : p+v • u∈K' := by
    apply Metric.closedBall_subset_cthickening hp
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
    have h := Metric.mem_closedBall.mp hv
    rw [dist_zero_right] at h
    calc
      _ ≤ ‖v‖*1:=mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ ≤ R := by simpa using h
  have hD (v:ℂ) (hv:v∈Metric.closedBall (0:ℂ) R) : DifferentiableAt ℂ E v := by
    have hx : (p+v • u,x)∈U×ˢ(Set.univ:Set ℝ) := ⟨hRU (hmem v hv),Set.mem_univ _⟩
    have hh:=d5CR_parameter_differentiable (hU.prod isOpen_univ) hf hx
    have hc : DifferentiableAt ℂ (fun z:ℂ=>p+z • u) v :=
      (differentiableAt_const _).add ((differentiableAt_id).smul_const u)
    change DifferentiableAt ℂ ((fun q:P=>f (q,x)) ∘ (fun y:ℂ=>p+y • u)) v
    exact hh.comp v hc
  have hE : DiffContOnCl ℂ E (Metric.ball 0 R) := by
    refine ⟨fun v hv=>(hD v (Metric.ball_subset_closedBall hv)).differentiableWithinAt,?_⟩
    exact fun v hv=>(hD v (Metric.closure_ball_subset_closedBall hv)).continuousAt.continuousWithinAt
  have hC' (v:ℂ) (hv:v∈Metric.sphere 0 R) : ‖E v‖≤C/(1+|x|)^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    unfold E
    rw [mul_comm]
    exact hB _ (hmem v (Metric.sphere_subset_closedBall hv)) x
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hE hC'
  let A:ℂ→L[ℂ]P := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  have hA : HasFDerivAt (fun v:ℂ=>p+v • u) A 0 := by
    have hh := (A.hasFDerivAt (x:=(0:ℂ))).const_add p
    simpa [A,ContinuousLinearMap.smulRight_apply] using hh
  have hG : HasFDerivAt (fun v:ℂ=>(p+v • u,x))
      ((A.restrictScalars ℝ).prod 0) (0:ℂ) :=
    (hA.restrictScalars ℝ).prodMk (hasFDerivAt_const x 0)
  have hfx : (p,x)∈U×ˢ(Set.univ:Set ℝ) := ⟨hKU hp,Set.mem_univ _⟩
  have hh := ((hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds hfx)).differentiableAt (by simp)).hasFDerivAt
  have hRreal : HasFDerivAt E ((fderiv ℝ f (p,x)).comp ((A.restrictScalars ℝ).prod 0)) 0 := by
    have hG0:(p+(0:ℂ) • u,x)=(p,x) := by simp
    have hd:HasFDerivAt f (fderiv ℝ f (p,x)) (p+(0:ℂ) • u,x) := by simpa only [hG0] using hh
    exact hd.comp 0 hG
  have hE0:=hD 0 (Metric.mem_closedBall_self hR.le)
  have he:=hRreal.fderiv.symm.trans (hE0.fderiv_restrictScalars ℝ)
  have heVal:=congrArg (fun L:ℂ→L[ℝ]ℂ=>L 1) he
  have heq : fderiv ℝ f (p,x) (u,0)=deriv E 0 := by
    change fderiv ℝ f (p,x) ((A.restrictScalars ℝ) 1,0)=deriv E 0 at heVal
    rw [show (A.restrictScalars ℝ) 1=u by simp [A,ContinuousLinearMap.smulRight_apply]] at heVal
    exact heVal
  rw [heq]
  calc
    _ ≤ (1+|x|)^n*(C/(1+|x|)^n/R) :=
      mul_le_mul_of_nonneg_left hest (by positivity)
    _ = C/R := by field_simp

end UniformParameterSchwartzBounds

section NodalJetLaurentComparison

/-- On the punctured first branch, solving the honest cubic jet of
xy=tH+t²G gives the first and second Taylor coefficients without
discarding the derivative of H. Here H and G are already restricted
after eliminating the transverse coordinate by its local equation. -/
private theorem d5NodeBranch_jet_coefficients {x:ℂ} (hx:x≠0)
    (H G:ℂ × ℂ → ℂ) (y:ℂ→ℂ) (hy0:y 0=0) (hy:DifferentiableAt ℂ y 0)
    (hH:DifferentiableAt ℂ (fun z=>H (x,z)) 0)
    (hEq:algebraMap ℂ d5JetRing x*d5TaylorJet y=
      d5JetT*d5TaylorJet (fun t=>H (x,y t))+
      d5JetT^2*d5TaylorJet (fun t=>G (x,y t))) :
    deriv y 0=H (x,0)/x ∧
    (1/2:ℂ)*iteratedDeriv 2 y 0=
      (deriv (fun z=>H (x,z)) 0*H (x,0))/(x^2)+G (x,0)/x := by
  have h1 := congrArg (fun q:d5JetRing=>(d5JetUnpack q).2.1) hEq
  have h2 := congrArg (fun q:d5JetRing=>(d5JetUnpack q).2.2) hEq
  simp only [d5JetUnpack_mul,d5JetUnpack_algMap,d5JetUnpack_taylor,d5JetUnpack_T,
    d5JetTripleMul,map_add,Prod.snd_add,Prod.fst_add,mul_zero,zero_mul,add_zero,zero_add,
    pow_two,hy0] at h1 h2
  have hD : deriv (fun t=>H (x,y t)) 0=deriv (fun z=>H (x,z)) 0*deriv y 0 := by
    have h := (show DifferentiableAt ℂ (fun z=>H (x,z)) (y 0) by rwa [hy0]).hasDerivAt.comp 0 hy.hasDerivAt
    simpa only [Function.comp_def,hy0] using h.deriv
  have hs : deriv y 0=H (x,0)/x := (eq_div_iff hx).mpr (by linear_combination h1)
  refine ⟨hs,?_⟩
  rw [hD,hs] at h2
  field_simp [hx] at h2 ⊢
  linear_combination h2

/-- The transverse equation z=tU+t²V gives the additional second-order
simple-pole numerator U_y H on the first branch. -/
private theorem d5NodeTransverse_jet_coefficients {x:ℂ}
    (U V:ℂ × ℂ → ℂ) (y z:ℂ→ℂ) (hy0:y 0=0) (hy:DifferentiableAt ℂ y 0)
    (hU:DifferentiableAt ℂ (fun y=>U (x,y)) 0)
    (hEq:d5TaylorJet z=d5JetT*d5TaylorJet (fun t=>U (x,y t))+
      d5JetT^2*d5TaylorJet (fun t=>V (x,y t))) :
    deriv z 0=U (x,0) ∧
      (1/2:ℂ)*iteratedDeriv 2 z 0=V (x,0)+deriv (fun y=>U (x,y)) 0*deriv y 0 := by
  have h1 := congrArg (fun q:d5JetRing=>(d5JetUnpack q).2.1) hEq
  have h2 := congrArg (fun q:d5JetRing=>(d5JetUnpack q).2.2) hEq
  simp only [d5JetUnpack_mul,d5JetUnpack_taylor,d5JetUnpack_T,d5JetTripleMul,map_add,
    Prod.snd_add,Prod.fst_add,mul_zero,zero_mul,add_zero,zero_add,pow_two,hy0] at h1 h2
  have hD : deriv (fun t=>U (x,y t)) 0=deriv (fun y=>U (x,y)) 0*deriv y 0 := by
    have h := (show DifferentiableAt ℂ (fun y=>U (x,y)) (y 0) by rwa [hy0]).hasDerivAt.comp 0 hy.hasDerivAt
    simpa only [Function.comp_def,hy0] using h.deriv
  rw [hD] at h2
  exact ⟨by simpa only [one_mul] using h1,by linear_combination h2⟩

/-- Actual Laurent principal parts obtained from analytic numerator
functions, using the native analytic Taylor remainder theorem. -/
private theorem d5Laurent_two_numerators {A B:ℂ→ℂ} (hA:AnalyticAt ℂ A 0) (hB:AnalyticAt ℂ B 0) :
    ∃ g:ℂ→ℂ,AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 0,x≠0 →
      A x/x^2+B x/x=A 0*x⁻¹^2+(deriv A 0+B 0)*x⁻¹+g x := by
  obtain ⟨a,ha,hAe⟩:=hA.exists_eventuallyEq_sum_add_pow_mul 2
  obtain ⟨b,hb,hBe⟩:=hB.exists_eventuallyEq_sum_add_pow_mul 1
  refine ⟨fun x=>a x+b x,ha.add hb,?_⟩
  filter_upwards [hAe,hBe] with x hax hbx hx
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,
    Nat.factorial_one,Nat.cast_one,pow_zero,pow_one,div_one,iteratedDeriv_zero,iteratedDeriv_one,
    smul_eq_mul,one_mul] at hax hbx
  rw [hax,hbx]
  field_simp [hx]
  ring

/-- At a node where first-order smoothing is zero, the diagonal
second-order smoothing residue is the same from both branches. The
local analytic numerators are the two partial derivatives times H,
plus the common G. -/
private theorem d5ZeroFirstSmoothing_commonResidue
    (Hx Hy Ux Uy Gx Gy:ℂ→ℂ)
    (hHx:AnalyticAt ℂ Hx 0) (hHy:AnalyticAt ℂ Hy 0)
    (hUx:AnalyticAt ℂ Ux 0) (hUy:AnalyticAt ℂ Uy 0)
    (hGx:AnalyticAt ℂ Gx 0) (hGy:AnalyticAt ℂ Gy 0)
    (hx0:Hx 0=0) (hy0:Hy 0=0)
    (hUxy:Ux 0=deriv Hy 0) (hUyx:Uy 0=deriv Hx 0)
    (hG: Gx 0=Gy 0) :
    ∃ r:ℂ,∃ gx gy:ℂ→ℂ,AnalyticAt ℂ gx 0∧AnalyticAt ℂ gy 0∧
      (∀ᶠ x in 𝓝 0,x≠0→Ux x*Hx x/x^2+Gx x/x=r*x⁻¹+gx x) ∧
      (∀ᶠ y in 𝓝 0,y≠0→Uy y*Hy y/y^2+Gy y/y=r*y⁻¹+gy y) := by
  obtain ⟨gx,hgx,hex⟩:=d5Laurent_two_numerators (hUx.mul hHx) hGx
  obtain ⟨gy,hgy,hey⟩:=d5Laurent_two_numerators (hUy.mul hHy) hGy
  have hDx : deriv (fun x=>Ux x*Hx x) 0=Ux 0*deriv Hx 0 := by
    rw [deriv_fun_mul hUx.differentiableAt hHx.differentiableAt,hx0,mul_zero,zero_add]
  have hDy : deriv (fun x=>Uy x*Hy x) 0=Uy 0*deriv Hy 0 := by
    rw [deriv_fun_mul hUy.differentiableAt hHy.differentiableAt,hy0,mul_zero,zero_add]
  let r:=deriv Hx 0*deriv Hy 0+Gx 0
  refine ⟨r,gx,gy,hgx,hgy,?_,?_⟩
  · filter_upwards [hex] with x hx hne
    have h:=hx hne
    change Ux x*Hx x/x^2+Gx x/x=Ux 0*Hx 0*x⁻¹^2+(deriv (fun z=>Ux z*Hx z) 0+Gx 0)*x⁻¹+gx x at h
    simpa only [hDx,hx0,mul_zero,zero_mul,zero_add,hUxy,r,mul_comm (deriv Hy 0)] using h
  · filter_upwards [hey] with x hx hne
    have h:=hx hne
    change Uy x*Hy x/x^2+Gy x/x=Uy 0*Hy 0*x⁻¹^2+(deriv (fun z=>Uy z*Hy z) 0+Gy 0)*x⁻¹+gy x at h
    simpa only [hDy,hy0,mul_zero,zero_mul,zero_add,hUyx,←hG,r] using h

/-- The transverse additional second-order residue is exactly H(0)U_y(0),
independent of its analytic regular term. -/
private theorem d5TransverseResidue {H U V:ℂ→ℂ} (hH:AnalyticAt ℂ H 0)
    (hU:AnalyticAt ℂ U 0) (hV:AnalyticAt ℂ V 0) :
    ∃ g:ℂ→ℂ,AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 0,x≠0 →
      V x+U x*H x/x=(U 0*H 0)*x⁻¹+g x := by
  obtain ⟨a,ha,hAe⟩:= (hU.mul hH).exists_eventuallyEq_sum_add_pow_mul 1
  refine ⟨fun x=>V x+a x,hV.add ha,?_⟩
  filter_upwards [hAe] with x hx hne
  simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    iteratedDeriv_zero,smul_eq_mul,one_mul,pow_one] at hx
  change U x*H x=U 0*H 0+x*a x at hx
  rw [hx]
  field_simp [hne]
  ring

end NodalJetLaurentComparison

section ParametricOscillatorDecay

variable {P:Type} [NormedAddCommGroup P]

private theorem d5UniformWeighted_add {U:Set P} {f g:P×ℝ→ℂ}
    (hf:d5UniformWeighted U f) (hg:d5UniformWeighted U g) :
    d5UniformWeighted U (fun z=>f z+g z) := by
  intro K hK hKU n
  obtain ⟨A,hA,ha⟩:=hf K hK hKU n
  obtain ⟨B,hB,hb⟩:=hg K hK hKU n
  refine ⟨A+B,by positivity,fun p hp x=>?_⟩
  calc
    _ ≤ (1+|x|)^n*(‖f (p,x)‖+‖g (p,x)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1+|x|)^n*‖f (p,x)‖+(1+|x|)^n*‖g (p,x)‖ := by ring
    _ ≤ _ := add_le_add (ha p hp x) (hb p hp x)

private theorem d5UniformWeighted_neg {U:Set P} {f:P×ℝ→ℂ}
    (hf:d5UniformWeighted U f) : d5UniformWeighted U (fun z=>-f z) := by
  simpa only [d5UniformWeighted,norm_neg] using hf

private theorem d5UniformWeighted_sub {U:Set P} {f g:P×ℝ→ℂ}
    (hf:d5UniformWeighted U f) (hg:d5UniformWeighted U g) :
    d5UniformWeighted U (fun z=>f z-g z) := by
  simpa only [sub_eq_add_neg] using d5UniformWeighted_add hf (d5UniformWeighted_neg hg)

private theorem d5UniformWeighted_const_mul {U:Set P} {f:P×ℝ→ℂ} (c:ℂ)
    (hf:d5UniformWeighted U f) : d5UniformWeighted U (fun z=>c*f z) := by
  intro K hK hKU n
  obtain ⟨A,hA,h⟩:=hf K hK hKU n
  refine ⟨‖c‖*A,by positivity,fun p hp x=>?_⟩
  rw [norm_mul]
  calc
    _ = ‖c‖*((1+|x|)^n*‖f (p,x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h p hp x) (norm_nonneg _)

private theorem d5UniformWeighted_sum {U:Set P} {I:Type*} (s:Finset I)
    (f:I→P×ℝ→ℂ) (hf:∀ i∈s,d5UniformWeighted U (f i)) :
    d5UniformWeighted U (fun z=>∑ i∈s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K hK hKU n
    exact ⟨0,le_rfl,by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact d5UniformWeighted_add (hf i (Finset.mem_insert_self _ _))
      (ih (fun k hk=>hf k (Finset.mem_insert_of_mem hk)))

private def d5UniformLinearGrowth (U:Set P) (L:P×ℝ→ℂ) : Prop :=
  ∀ K:Set P,IsCompact K→K⊆U→∃ C:ℝ,0≤C∧
    ∀ p∈K,∀ x:ℝ,‖L (p,x)‖≤C*(1+|x|)

private theorem d5UniformWeighted_growth {U:Set P} {L f:P×ℝ→ℂ}
    (hL:d5UniformLinearGrowth U L) (hf:d5UniformWeighted U f) :
    d5UniformWeighted U (fun z=>L z*f z) := by
  intro K hK hKU n
  obtain ⟨A,hA,ha⟩:=hL K hK hKU
  obtain ⟨B,hB,hb⟩:=hf K hK hKU (n+1)
  refine ⟨A*B,by positivity,fun p hp x=>?_⟩
  rw [norm_mul]
  calc
    _ ≤ (1+|x|)^n*(A*(1+|x|)*‖f (p,x)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha p hp x) (norm_nonneg _)) (by positivity)
    _ = A*((1+|x|)^(n+1)*‖f (p,x)‖) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb p hp x) hA

private def d5UniformVerticalSchwartz (U:Set P) (f:P×ℝ→ℂ) : Prop :=
  ∀ m:ℕ,d5UniformWeighted U (fun q=>iteratedDeriv m (fun x=>f (q.1,x)) q.2)

variable [NormedSpace ℝ P] [NormedSpace ℂ P]

private theorem d5CompactParameter_slice_smooth {U:Set P} (_hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) {p:P} (hp:p∈U) :
    ContDiff ℝ ∞ (fun x:ℝ=>f (p,x)) := by
  rw [←contDiffOn_univ]
  exact hf.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x hx=>⟨hp,Set.mem_univ _⟩)

omit [NormedSpace ℝ P] [NormedSpace ℂ P] in
private theorem d5UniformComplexLinearGrowth {U:Set P} (a:ℝ) {b:P→ℂ}
    (hb:ContinuousOn b U) (m:ℕ) :
    d5UniformLinearGrowth U (fun q=>iteratedDeriv m (fun x:ℝ=>2*(a:ℂ)*(x:ℂ)+b q.1) q.2) := by
  intro K hK hKU
  obtain ⟨B,hB⟩:=(hK.image_of_continuousOn (hb.mono hKU)).isBounded.exists_norm_le
  obtain ⟨A,hA,ha⟩:=d5LinearFactor_deriv_bound a m
  let L : ℝ→ℂ := fun y=>((2*a*y:ℝ):ℂ)
  have hL : ContDiff ℝ ∞ L := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  refine ⟨A+max B 0,by positivity,fun p hp x=>?_⟩
  have hbp : ‖b p‖≤max B 0 := (hB _ ⟨p,hp,rfl⟩).trans (le_max_left _ _)
  have he : (fun x:ℝ=>2*(a:ℂ)*(x:ℂ)+b p)=L+(fun _:ℝ=>b p) := by
    funext x
    simp [L]
  change ‖iteratedDeriv m (fun x:ℝ=>2*(a:ℂ)*(x:ℂ)+b p) x‖≤_
  rw [he,iteratedDeriv_add (hL.contDiffAt.of_le (by simp)) contDiffAt_const]
  have hb' : ‖iteratedDeriv m (fun _:ℝ=>b p) x‖≤‖b p‖ := by
    cases m with
    | zero => simp
    | succ m => simp [iteratedDeriv_const]
  calc
    _ ≤ ‖iteratedDeriv m L x‖+‖iteratedDeriv m (fun _:ℝ=>b p) x‖ := norm_add_le _ _
    _ ≤ A*(1+|x|)+max B 0 := add_le_add (ha x) (hb'.trans hbp)
    _ ≤ _ := by nlinarith [mul_nonneg (le_max_right B (0:ℝ)) (abs_nonneg x)]

variable [IsScalarTower ℝ ℂ P]

/-- The analytic oscillator primitive preserves uniform rapid decay of
all vertical derivatives on compact parameter sets. Combined with the
complex Cauchy estimate for parameter directions, this is the needed
uniform analytic control for full Fourier synthesis. -/
private theorem d5OscillatorPrimitive_uniform [FiniteDimensional ℝ P] {U:Set P}
    (hU:IsOpen U) {a:ℝ} (ha:0<a) {b:P→ℂ} (hb:d5CoeffSmooth U b)
    {f:P×ℝ→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f)
    (hF:d5UniformVerticalSchwartz U f) :
    d5UniformVerticalSchwartz U (fun q=>d5ComplexOscillatorPrimitive a (b q.1)
      (fun y=>f (q.1,y)) q.2) := by
  let g:=fun q:P×ℝ=>d5ComplexOscillatorPrimitive a (b q.1) (fun y=>f (q.1,y)) q.2
  have hg:=d5OscillatorPrimitive_parameter hU a hb hf
  let L := fun q:P×ℝ=>2*(a:ℂ)*(q.2:ℂ)+b q.1
  have h0 : d5UniformWeighted U g := by
    intro K hK hKU n
    obtain ⟨C,hC,h⟩:=hF 0 K hK hKU n
    obtain ⟨B,hB⟩:=(hK.image_of_continuousOn (hb.1.continuousOn.mono hKU)).isBounded.exists_norm_le
    refine ⟨(C*Real.exp (B^2/(2*a)))*(∫ t:ℝ,d5OscillatorMajorant (a/2) n t),
      mul_nonneg (by positivity) (MeasureTheory.integral_nonneg (d5OscillatorMajorant_nonneg (a/2) n)),fun p hp x=>?_⟩
    unfold g
    rw [d5ComplexOscillator_formula]
    have hpx (y:ℝ) : (1+|y|)^n*‖f (p,y)‖≤C := by
      simpa only [iteratedDeriv_zero] using h p hp y
    have hW := d5ComplexOscillatorMoment_weighted ha (hB _ ⟨p,hp,rfl⟩) 0 n
      (fun y=>f (p,y)) (d5CompactParameter_slice_smooth hU hf (hKU hp)).continuous hC hpx x
    simpa only [add_zero] using hW
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using h0
    | succ m =>
      have hh : d5UniformWeighted U (fun q=>
          iteratedDeriv m (fun x=>f (q.1,x)-L (q.1,x)*g (q.1,x)) q.2) := by
        -- At every parameter in U the ordinary iterated derivative product
        -- identity applies; the finite combination has uniform weights.
        intro K hK hKU n
        let T := fun q:P×ℝ=>∑ i∈Finset.range (m+1),(m.choose i:ℂ)*
          iteratedDeriv i (fun x=>L (q.1,x)) q.2*
          iteratedDeriv (m-i) (fun x=>g (q.1,x)) q.2
        have hT : d5UniformWeighted U T := by
          apply d5UniformWeighted_sum
          intro i hi
          have hL := d5UniformComplexLinearGrowth a hb.1.continuousOn i
          have hgi:=ih (m-i) (by omega)
          have he : (fun q:P×ℝ=>(m.choose i:ℂ)*iteratedDeriv i (fun x=>L (q.1,x)) q.2*
            iteratedDeriv (m-i) (fun x=>g (q.1,x)) q.2)=
            fun q=>(m.choose i:ℂ)*(iteratedDeriv i (fun x=>L (q.1,x)) q.2*
              iteratedDeriv (m-i) (fun x=>g (q.1,x)) q.2) := by funext q; ring
          rw [he]
          exact d5UniformWeighted_const_mul _ (d5UniformWeighted_growth hL hgi)
        obtain ⟨C,hC,h⟩:=d5UniformWeighted_sub (hF m) hT K hK hKU n
        refine ⟨C,hC,fun p hp x=>?_⟩
        have hfs := d5CompactParameter_slice_smooth hU hf (hKU hp)
        have hgs := d5CompactParameter_slice_smooth hU hg (hKU hp)
        have hLs : ContDiff ℝ ∞ (fun x:ℝ=>L (p,x)) := by
          change ContDiff ℝ ∞ (fun x:ℝ=>2*(a:ℂ)*(x:ℂ)+b p)
          exact (contDiff_const.mul Complex.ofRealCLM.contDiff).add contDiff_const
        change (1+|x|)^n*‖iteratedDeriv m ((fun y=>f (p,y))-(fun y=>L (p,y)*g (p,y))) x‖≤C
        rw [iteratedDeriv_sub (hfs.contDiffAt.of_le (by simp)) ((hLs.mul hgs).contDiffAt.of_le (by simp))]
        have hprod : iteratedDeriv m (fun x=>L (p,x)*g (p,x)) x=T (p,x) := by
          change iteratedDeriv m ((fun y=>L (p,y))*(fun y=>g (p,y))) x=_
          simpa only [T,mul_assoc] using iteratedDeriv_mul
            (hLs.contDiffAt.of_le (by simp)) (hgs.contDiffAt.of_le (by simp))
        rw [hprod]
        exact h p hp x
      intro K hK hKU n
      obtain ⟨C,hC,h⟩:=hh K hK hKU n
      refine ⟨C,hC,fun p hp x=>?_⟩
      have hfs := d5CompactParameter_slice_smooth hU hf (hKU hp)
      have hd : deriv (fun x=>g (p,x))=(fun x=>f (p,x)-L (p,x)*g (p,x)) := by
        funext x
        exact (d5ComplexOscillator_derivative a (b p) (fun y=>f (p,y)) hfs.continuous x).deriv
      change (1+|x|)^n*‖iteratedDeriv (m+1) (fun y=>g (p,y)) x‖≤C
      rw [iteratedDeriv_succ',hd]
      exact h p hp x

end ParametricOscillatorDecay

section GlobalNormalResidueComparison

/-- Two actual normal sections with the same quasiperiod jumps and the
same Laurent residue at their translated node have identical derivatives
away from the lattice. The independent additive constants disappear. -/
private theorem d5NormalSamePole_derivative (L:PeriodPair) (f1 f2 g1 g2:ℂ→ℂ)
    (lam:ℂ) (c:L.lattice→ℂ)
    (hper1:∀ z (l:L.lattice),f1 (z+l.val)=f1 z+c l)
    (hper2:∀ z (l:L.lattice),f2 (z+l.val)=f2 z+c l)
    (ha1:AnalyticOnNhd ℂ f1 (L.lattice:Set ℂ)ᶜ)
    (ha2:AnalyticOnNhd ℂ f2 (L.lattice:Set ℂ)ᶜ)
    (hg1:AnalyticAt ℂ g1 0) (hg2:AnalyticAt ℂ g2 0)
    (hp1:∀ᶠ z in 𝓝 0,z≠0→f1 z=lam/z+g1 z)
    (hp2:∀ᶠ z in 𝓝 0,z≠0→f2 z=lam/z+g2 z) :
    ∀ x,x∉L.lattice→deriv f1 x=deriv f2 x := by
  classical
  let D:ℂ→ℂ := fun z=>if z∈L.lattice then g1 0-g2 0 else f1 z-f2 z
  have hLocal : D=ᶠ[𝓝 0] fun z=>g1 z-g2 z := by
    filter_upwards [hp1,hp2,L.compl_lattice_sdiff_singleton_mem_nhds (0:ℂ)] with z h1 h2 havo
    by_cases hz:z=0
    · subst z
      simp [D]
    · have hn:z∉L.lattice := fun hm=>havo ⟨hm,by simpa using hz⟩
      simp only [D,ite_eq_right hn,h1 hz,h2 hz]
      ring
  have hD0 : AnalyticAt ℂ D 0 := (hg1.sub hg2).congr (hLocal.mono fun z hz=>hz.symm)
  have hperiod (z w:ℂ) (hw:w∈L.lattice) : D (z+w)=D z := by
    let l:L.lattice:=⟨w,hw⟩
    have hm : z+w∈L.lattice↔z∈L.lattice :=
      ⟨fun h=>by simpa using L.lattice.sub_mem h hw,fun h=>L.lattice.add_mem h hw⟩
    simp only [D,hm]
    split_ifs with hz
    · rfl
    · have h1:f1 (z+w)=f1 z+c l:=hper1 z l
      have h2:f2 (z+w)=f2 z+c l:=hper2 z l
      rw [h1,h2]
      ring
  have hD (z:ℂ) : AnalyticAt ℂ D z := by
    by_cases hz:z∈L.lattice
    · have hshift : AnalyticAt ℂ (fun y:ℂ=>y-z) z := by fun_prop
      have h := (show AnalyticAt ℂ D (z-z) by simpa using hD0).comp
        (f:=fun y:ℂ=>y-z) hshift
      apply h.congr
      exact Filter.Eventually.of_forall fun y=>by simpa using (hperiod (y-z) z hz).symm
    · apply ((ha1 z hz).sub (ha2 z hz)).congr
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with y hy
      have hyn : y∉L.lattice:=hy
      simp [D,hyn]
  have hDiff : Differentiable ℂ D := fun z=>(hD z).differentiableAt
  have hCompact := IsZLattice.isCompact_range_of_periodic L.lattice D hDiff.continuous hperiod
  have hconst (z:ℂ) : D z=D 0 :=
    hDiff.apply_eq_apply_of_bounded hCompact.isBounded z 0
  intro x hx
  have he : (fun z=>f1 z-f2 z)=ᶠ[𝓝 x](fun _=>D 0) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with z hz
    have hzn : z∉L.lattice:=hz
    simpa [D,hzn] using hconst z
  have h := he.deriv_eq
  rw [deriv_fun_sub (ha1 x hx).differentiableAt (ha2 x hx).differentiableAt,deriv_const,sub_eq_zero] at h
  exact h

/-- The contour calculation fixes the actual sum of the residues of
any square elliptic normal section, including first-order quasiperiod
jumps and the periodic second-order case. -/
private theorem d5Rect_residue_from_periods {I:Type*} [Fintype I] (a c:ℝ)
    (p:I→ℂ) (hp:Function.Injective p)
    (hInt:∀ i,a<(p i).re∧(p i).re<a+1∧c<(p i).im∧(p i).im<c+1)
    (f:ℂ→ℂ) (r s:I→ℂ) (g:I→ℂ→ℂ) (C D:ℂ)
    (hDiff:∀ z∈Set.Icc a (a+1) ×ℂ Set.Icc c (c+1),z∉Set.range p→DifferentiableAt ℂ f z)
    (hg:∀ i,AnalyticAt ℂ (g i) (p i))
    (hLocal:∀ i,∀ᶠ z in 𝓝 (p i),z≠p i→f z=r i*(z-p i)⁻¹+s i*(z-p i)⁻¹^2+g i z)
    (h1:∀ z,f (z+1)=f z+C) (hI:∀ z,f (z+Complex.I)=f z+D)
    (hbot:ContinuousOn (fun x:ℝ=>f ((x:ℂ)+(c:ℂ)*Complex.I)) (uIcc a (a+1)))
    (hleft:ContinuousOn (fun y:ℝ=>f ((a:ℂ)+(y:ℂ)*Complex.I)) (uIcc c (c+1))) :
    (∑ i,r i)=(-D+Complex.I*C)/(2*(Real.pi:ℂ)*Complex.I) := by
  have hres:=d5Rect_residue_sum a (a+1) c (c+1) (by linarith) (by linarith) p hp hInt
    f r s g hDiff hg hLocal
  have hper:=d5Rect_quasiperiod f a c C D h1 hI hbot hleft
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)).mpr
  linear_combination hres.symm.trans hper

end GlobalNormalResidueComparison

section LocalDirectionalSeries

variable {E I J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I]

private def d5Directional (v:E) (f:E→ℂ) (x:E) : ℂ := fderiv ℝ f x v

private def d5IterDirectional (b:I→E) : List I→(E→ℂ)→E→ℂ
  | [],f=>f
  | i::l,f=>d5IterDirectional b l (d5Directional (b i) f)

/-- Local compact-uniform summability of each successive derivative in
the fixed finite spanning basis. This hypothesis is furnished below
by the actual Fourier decay and parameter estimates. -/
private def d5DirectionalSeriesOK (b:I→E) (S:Set E) (F:J→E→ℂ) : Prop :=
  (∀ k,ContDiffOn ℝ ∞ (F k) S) ∧
  ∀ l:List I,∀ K:Set E,IsCompact K→K⊆S→
    ∃ C:J→ℝ,Summable C ∧ ∀ k,∀ x∈K,‖d5IterDirectional b l (F k) x‖≤C k

omit [FiniteDimensional ℝ E] [Fintype I] in
private theorem d5DirectionalSeries_derivative (b:I→E) {S:Set E} (hS:IsOpen S)
    {F:J→E→ℂ} (hF:d5DirectionalSeriesOK b S F) (i:I) :
    d5DirectionalSeriesOK b S (fun k=>d5Directional (b i) (F k)) := by
  refine ⟨fun k x hx=>?_,fun l K hK hKS=>hF.2 (i::l) K hK hKS⟩
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (F k)) S := (hF.1 k).fderiv_of_isOpen hS (by simp)
  exact (((ContinuousLinearMap.apply ℝ ℂ (b i)).contDiff).comp_contDiffOn hD).contDiffWithinAt hx

private def d5BasisCoordCLM (b:Module.Basis I ℝ E) (i:I) : E→L[ℝ]ℝ :=
  (b.coord i).toContinuousLinearMap

private theorem d5BasisDerivative_rep (b:Module.Basis I ℝ E) (D:E→L[ℝ]ℂ) :
    D=∑ i:I,(d5BasisCoordCLM b i).smulRight (D (b i)) := by
  ext v
  rw [_root_.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply]
  calc
    D v=D (∑ i:I,(b.coord i v) • b i) := by
      congr 1
      exact (b.sum_repr v).symm
    _ = _ := by simp only [map_sum,map_smul,Complex.real_smul,d5BasisCoordCLM,LinearMap.coe_toContinuousLinearMap']

private theorem d5DirectionalSeries_rawFDeriv (b:Module.Basis I ℝ E)
    {S:Set E} (hS:IsOpen S) {F:J→E→ℂ} (hF:d5DirectionalSeriesOK b S F)
    {x:E} (hx:x∈S) :
    Summable (fun k=>fderiv ℝ (F k) x) ∧
      HasFDerivAt (fun y=>∑' k,F k y) (∑' k,fderiv ℝ (F k) x) x := by
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
  let K:=Metric.closedBall x (ε/2)
  let U:=Metric.ball x (ε/2)
  have hε':0<ε/2 := by positivity
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hKS:K⊆S:=fun y hy=>hball (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hy).trans_lt (by linarith)))
  have hUx:x∈U:=Metric.mem_ball_self hε'
  have hUK:U⊆K:=Metric.ball_subset_closedBall
  obtain ⟨u0,hu0,h0⟩:=hF.2 [] K hK hKS
  have hchoose (i:I) := hF.2 [i] K hK hKS
  choose u hu h using hchoose
  let M (k:J):ℝ:=∑ i:I,‖d5BasisCoordCLM b i‖*u i k
  have hM:Summable M:=summable_sum (s:=Finset.univ) (fun i _=>(hu i).mul_left _)
  have hB (k:J) (y:E) (hy:y∈U) :
      ‖fderiv ℝ (F k) y‖≤M k := by
    rw [d5BasisDerivative_rep b (fderiv ℝ (F k) y)]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left (h i k y (hUK hy)) (norm_nonneg _)
  have hDf (k:J) (y:E) (hy:y∈U) :
      HasFDerivAt (F k) (fderiv ℝ (F k) y) y :=
    (((hF.1 k).contDiffAt (hS.mem_nhds (hKS (hUK hy)))).differentiableAt (by simp)).hasFDerivAt
  have hsum0 : Summable (fun k=>F k x) := .of_norm_bounded hu0 (fun k=>h0 k x (hUK hUx))
  have hDsum : Summable (fun k=>fderiv ℝ (F k) x) := .of_norm_bounded hM (fun k=>hB k x hUx)
  have hD := hasFDerivAt_tsum_of_isPreconnected (x₀:=x) (s:=U) hM
    Metric.isOpen_ball (convex_ball _ _).isPreconnected hDf hB hUx hsum0 hUx
  exact ⟨hDsum,hD⟩

private theorem d5DirectionalSeries_hasFDerivAt (b:Module.Basis I ℝ E)
    {S:Set E} (hS:IsOpen S) {F:J→E→ℂ} (hF:d5DirectionalSeriesOK b S F)
    {x:E} (hx:x∈S) :
    HasFDerivAt (fun y=>∑' k,F k y)
      (∑ i:I,(d5BasisCoordCLM b i).smulRight (∑' k,d5Directional (b i) (F k) x)) x := by
  obtain ⟨hDsum,hD⟩:=d5DirectionalSeries_rawFDeriv b hS hF hx
  convert hD using 1
  rw [d5BasisDerivative_rep b (∑' k,fderiv ℝ (F k) x)]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact ((ContinuousLinearMap.apply ℝ ℂ (b i)).map_tsum hDsum).symm

/-- Genuine joint smoothness of the entire locally uniformly convergent
series, obtained recursively from its true finite basis differential.
No finite Fourier truncation is made. -/
private theorem d5DirectionalSeries_smooth (b:Module.Basis I ℝ E)
    {S:Set E} (hS:IsOpen S) {F:J→E→ℂ} (hF:d5DirectionalSeriesOK b S F) :
    ContDiffOn ℝ ∞ (fun x=>∑' k,F k x) S := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact DifferentiableOn.continuousOn fun x hx=>
      (d5DirectionalSeries_hasFDerivAt b hS hF hx).differentiableAt.differentiableWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hS]
    refine ⟨fun x hx=>(d5DirectionalSeries_hasFDerivAt b hS hF hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hs : ContDiffOn ℝ n (fun x=>∑ i:I,(d5BasisCoordCLM b i).smulRight
        (∑' k,d5Directional (b i) (F k) x)) S := by
      apply ContDiffOn.sum
      intro i hi
      exact ((ContinuousLinearMap.smulRightL ℝ E ℂ (d5BasisCoordCLM b i)).contDiff).comp_contDiffOn (ih (d5DirectionalSeries_derivative b hS hF i))
    exact hs.congr fun x hx=>(d5DirectionalSeries_hasFDerivAt b hS hF hx).fderiv

end LocalDirectionalSeries

section ParametricSchwartzDirectional

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private def d5ParamSchwartzClass (U:Set P) (f:P×ℝ→ℂ) : Prop :=
  d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f ∧ d5UniformVerticalSchwartz U f

private def d5VertIter (m:ℕ) (f:P×ℝ→ℂ) : P×ℝ→ℂ :=
  match m with
  | 0=>f
  | n+1=>d5Directional (0,1) (d5VertIter n f)

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5VertIter_cr {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) (m:ℕ) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (d5VertIter m f) := by
  induction m with
  | zero => exact hf
  | succ n ih => exact d5CR_constDir (hU.prod isOpen_univ) ih (0,1)

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5Directional_vertical_eq {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) {p:P} (hp:p∈U) (x:ℝ) :
    d5Directional (0,1) f (p,x)=deriv (fun y=>f (p,y)) x := by
  have hF:=((hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (show (p,x)∈U×ˢ(Set.univ:Set ℝ) from ⟨hp,Set.mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
  have h := (hF.comp x (hasFDerivAt_prodMk_right p x)).fderiv
  have he := congrArg (fun L:ℝ→L[ℝ]ℂ=>L 1) h
  exact he.symm

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5VertIter_eq {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) (m:ℕ) {p:P} (hp:p∈U) (x:ℝ) :
    d5VertIter m f (p,x)=iteratedDeriv m (fun y=>f (p,y)) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change d5Directional (0,1) (d5VertIter m f) (p,x)=_
    rw [d5Directional_vertical_eq hU (d5VertIter_cr hU hf m) hp,
      show (fun y=>d5VertIter m f (p,y))=iteratedDeriv m (fun y=>f (p,y)) from funext ih,
      iteratedDeriv_succ]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5Directional_comm {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) (v w:P×ℝ) {q:P×ℝ}
    (hq:q∈U×ˢ(Set.univ:Set ℝ)) :
    d5Directional v (d5Directional w f) q=d5Directional w (d5Directional v f) q := by
  unfold d5Directional
  rw [d5CR_dir_derivative (hU.prod isOpen_univ) hf.1 hq,
    d5CR_dir_derivative (hU.prod isOpen_univ) hf.1 hq]
  exact (hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)).isSymmSndFDerivAt (by simp) v w

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5VertIter_comm {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) (m:ℕ) (u:P×ℝ) {q:P×ℝ}
    (hq:q∈U×ˢ(Set.univ:Set ℝ)) :
    d5VertIter m (d5Directional u f) q=d5Directional u (d5VertIter m f) q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    change d5Directional (0,1) (d5VertIter m (d5Directional u f)) q=
      d5Directional u (d5Directional (0,1) (d5VertIter m f)) q
    have he : d5VertIter m (d5Directional u f)=ᶠ[𝓝 q]d5Directional u (d5VertIter m f) :=
      Filter.mem_of_superset ((hU.prod isOpen_univ).mem_nhds hq) (fun y hy=>ih hy)
    rw [←d5Directional_comm hU (d5VertIter_cr hU hf m) _ _ hq]
    change (fderiv ℝ (d5VertIter m (d5Directional u f)) q) (0,1)=_
    rw [he.fderiv_eq]
    rfl

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5ParamSchwartz_vertIter {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5ParamSchwartzClass U f) (m:ℕ) :
    d5ParamSchwartzClass U (d5VertIter m f) := by
  refine ⟨d5VertIter_cr hU hf.1 m,?_⟩
  intro n K hK hKU a
  obtain ⟨C,hC,h⟩:=hf.2 (n+m) K hK hKU a
  refine ⟨C,hC,fun p hp x=>?_⟩
  have he : (fun y=>d5VertIter m f (p,y))=iteratedDeriv m (fun y=>f (p,y)) :=
    funext (d5VertIter_eq hU hf.1 m (hKU hp))
  change (1+|x|)^a*‖iteratedDeriv n (fun y=>d5VertIter m f (p,y)) x‖≤C
  rw [he]
  simp_rw [iteratedDeriv_eq_iterate]
  rw [←Function.iterate_add_apply]
  simpa only [iteratedDeriv_eq_iterate] using h p hp x

private theorem d5ParamSchwartz_parameterD {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5ParamSchwartzClass U f) (u:P) :
    d5ParamSchwartzClass U (d5Directional (u,0) f) := by
  have hD : d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (d5Directional (u,0) f) :=
    d5CR_constDir (hU.prod isOpen_univ) hf.1 (u,0)
  refine ⟨hD,?_⟩
  intro m K hK hKU n
  have hfm : d5UniformWeighted U (d5VertIter m f) := by
    intro K' hK' hKU' n'
    obtain ⟨C,hC,h⟩:=hf.2 m K' hK' hKU' n'
    refine ⟨C,hC,fun p hp x=>?_⟩
    rw [d5VertIter_eq hU hf.1 m (hKU' hp)]
    exact h p hp x
  obtain ⟨C,hC,h⟩:=d5UniformWeighted_parameterDerivative hU
    (d5VertIter_cr hU hf.1 m) hfm K hK hKU n
  let R:=1+‖u‖
  let u':P:=R⁻¹ • u
  have hR:0<R := by dsimp [R]; positivity
  have hunit:‖u'‖≤1 := by
    rw [show ‖u'‖=R⁻¹*‖u‖ by rw [show u'=R⁻¹ • u from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]]
    rw [←div_eq_inv_mul,div_le_one hR]
    dsimp [R]
    linarith
  have hscale : (u,(0:ℝ))=R • (u',0) := by
    apply Prod.ext
    · simp [u',smul_smul,ne_of_gt hR]
    · simp
  refine ⟨R*C,by positivity,fun p hp x=>?_⟩
  have hq:(p,x)∈U×ˢ(Set.univ:Set ℝ) := ⟨hKU hp,Set.mem_univ _⟩
  change (1+|x|)^n*‖iteratedDeriv m (fun y=>d5Directional (u,0) f (p,y)) x‖≤_
  have hh:=d5VertIter_eq hU hD m (hKU hp) x
  rw [←hh,d5VertIter_comm hU hf.1 m (u,0) hq]
  unfold d5Directional
  rw [hscale,map_smul,norm_smul,Real.norm_of_nonneg hR.le]
  calc
    _ = R*((1+|x|)^n*‖fderiv ℝ (d5VertIter m f) (p,x) (u',0)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h p hp x u' hunit) hR.le

end ParametricSchwartzDirectional

section DirectionalSeriesLinearity

variable {E I:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem d5Directional_contDiffOn {S:Set E} (hS:IsOpen S) {f:E→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) (v:E) : ContDiffOn ℝ ∞ (d5Directional v f) S := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by simp)
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn hD

private theorem d5IterDirectional_contDiffOn (b:I→E) {S:Set E} (hS:IsOpen S)
    {f:E→ℂ} (hf:ContDiffOn ℝ ∞ f S) (l:List I) :
    ContDiffOn ℝ ∞ (d5IterDirectional b l f) S := by
  induction l generalizing f with
  | nil=> exact hf
  | cons i l ih=>exact ih (d5Directional_contDiffOn hS hf (b i))

private theorem d5IterDirectional_congr (b:I→E) {S:Set E} (hS:IsOpen S)
    (l:List I) {f g:E→ℂ} (h:Set.EqOn f g S) :
    Set.EqOn (d5IterDirectional b l f) (d5IterDirectional b l g) S := by
  induction l generalizing f g with
  | nil=>exact h
  | cons i l ih=>
    apply ih
    intro x hx
    have he : f=ᶠ[𝓝 x]g := Filter.mem_of_superset (hS.mem_nhds hx) h
    unfold d5Directional
    rw [he.fderiv_eq]

private theorem d5IterDirectional_add (b:I→E) {S:Set E} (hS:IsOpen S) (l:List I)
    {f g:E→ℂ} (hf:ContDiffOn ℝ ∞ f S) (hg:ContDiffOn ℝ ∞ g S) :
    Set.EqOn (d5IterDirectional b l (fun x=>f x+g x))
      (fun x=>d5IterDirectional b l f x+d5IterDirectional b l g x) S := by
  induction l generalizing f g with
  | nil=>intro x hx; rfl
  | cons i l ih=>
    have he : Set.EqOn (d5Directional (b i) (fun x=>f x+g x))
        (fun x=>d5Directional (b i) f x+d5Directional (b i) g x) S := by
      intro x hx
      unfold d5Directional
      rw [fderiv_fun_add ((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp))
        ((hg.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)),_root_.add_apply]
    exact (d5IterDirectional_congr b hS l he).trans
      (ih (d5Directional_contDiffOn hS hf _) (d5Directional_contDiffOn hS hg _))

private theorem d5IterDirectional_const_mul (b:I→E) {S:Set E} (hS:IsOpen S)
    (l:List I) (c:ℂ) {f:E→ℂ} (hf:ContDiffOn ℝ ∞ f S) :
    Set.EqOn (d5IterDirectional b l (fun x=>c*f x))
      (fun x=>c*d5IterDirectional b l f x) S := by
  induction l generalizing f with
  | nil=>intro x hx; rfl
  | cons i l ih=>
    have he : Set.EqOn (d5Directional (b i) (fun x=>c*f x))
        (fun x=>c*d5Directional (b i) f x) S := by
      intro x hx
      unfold d5Directional
      rw [fderiv_const_mul ((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)) c,
        _root_.smul_apply,smul_eq_mul]
    exact (d5IterDirectional_congr b hS l he).trans
      (ih (d5Directional_contDiffOn hS hf _))

end DirectionalSeriesLinearity

section ParametricAxisFourierTerms

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private def d5ParamAxisTerm (d r:ℤ) (g:P×ℝ→ℂ) (a b:ℕ) (k:ℤ)
    (q:P×(ℝ×ℝ)) : ℂ :=
  d5SeriesOmega d r k^a*d5AxisPhase (-(r+k*d)) q.2.1*
    d5VertIter b g (q.1,q.2.2+(k:ℝ))

omit [FiniteDimensional ℝ P] in
private theorem d5ParamAxisTerm_cr {U:Set P} (hU:IsOpen U)
    {g:P×ℝ→ℂ} (hg:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ) (k:ℤ) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5ParamAxisTerm d r g a b k) := by
  have hG:=d5VertIter_cr hU hg.1 b
  have hph : ContDiff ℝ ∞ (d5AxisPhase (-(r+k*d))) := by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  let S:=U×ˢ(Set.univ:Set (ℝ×ℝ))
  have hS:IsOpen S := hU.prod isOpen_univ
  have hF : d5CRSmooth S (fun q:P×(ℝ×ℝ)=>d5VertIter b g (q.1,q.2.2+(k:ℝ))) := by
    apply d5CR_of_fibers hS
    · exact hG.1.comp (contDiff_fst.prodMk (contDiff_snd.snd.add contDiff_const)).contDiffOn
        (fun q hq=>⟨hq.1,Set.mem_univ _⟩)
    · intro q hq
      exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hG
        (show (q.1,q.2.2+(k:ℝ))∈U×ˢ(Set.univ:Set ℝ) from ⟨hq.1,Set.mem_univ _⟩)
  have hP : d5CRSmooth S (fun q:P×(ℝ×ℝ)=>d5SeriesOmega d r k^a*d5AxisPhase (-(r+k*d)) q.2.1) := by
    apply d5CR_of_fibers hS
    · exact (contDiff_const.mul (hph.comp contDiff_snd.fst)).contDiffOn
    · intro q hq
      change DifferentiableAt ℂ (fun _:P=>d5SeriesOmega d r k^a*d5AxisPhase (-(r+k*d)) q.2.1) q.1
      exact differentiableAt_const _
  exact d5CR_mul hS hP hF

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
/-- Each true mixed direction differentiates the actual Fourier orbit
into exactly the two differentiated vertical orbits and the parameter
derivative of its Schwartz data. -/
private theorem d5ParamAxisTerm_direction {U:Set P} (hU:IsOpen U)
    {g:P×ℝ→ℂ} (hg:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ) (k:ℤ)
    (q v:P×(ℝ×ℝ)) (hq:q.1∈U) :
    d5Directional v (d5ParamAxisTerm d r g a b k) q=
      (v.2.1:ℂ)*d5ParamAxisTerm d r g (a+1) b k q+
      (v.2.2:ℂ)*d5ParamAxisTerm d r g a (b+1) k q+
      d5ParamAxisTerm d r (d5Directional (v.1,0) g) a b k q := by
  let X:(P×(ℝ×ℝ))→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P (ℝ×ℝ))
  let Y:(P×(ℝ×ℝ))→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P (ℝ×ℝ))
  let A:(P×(ℝ×ℝ))→L[ℝ](P×ℝ):=(ContinuousLinearMap.fst ℝ P (ℝ×ℝ)).prod Y
  let q':P×ℝ:=(q.1,q.2.2+(k:ℝ))
  have hA:HasFDerivAt (fun z:P×(ℝ×ℝ)=>(z.1,z.2.2+(k:ℝ))) A q :=
    (ContinuousLinearMap.fst ℝ P (ℝ×ℝ)).hasFDerivAt.prodMk (Y.hasFDerivAt.add_const (k:ℝ))
  have hG:=d5VertIter_cr hU hg.1 b
  have hGD := ((hG.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (show q'∈U×ˢ(Set.univ:Set ℝ) from ⟨hq,Set.mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
  have h1 := (d5AxisPhase_deriv (-(r+k*d)) q.2.1).hasFDerivAt.comp q X.hasFDerivAt
  have h2 := hGD.comp q hA
  have h := (h1.mul h2).const_mul (d5SeriesOmega d r k^a)
  have he : d5ParamAxisTerm d r g a b k = fun z=>d5SeriesOmega d r k^a*
      (d5AxisPhase (-(r+k*d)) (X z)*d5VertIter b g (z.1,z.2.2+(k:ℝ))) := by
    funext z
    simp [d5ParamAxisTerm,X,mul_assoc]
  have hh := h.fderiv
  change fderiv ℝ (fun z=>d5SeriesOmega d r k^a*
    (d5AxisPhase (-(r+k*d)) (X z)*d5VertIter b g (z.1,z.2.2+(k:ℝ)))) q=_ at hh
  unfold d5Directional
  rw [he,hh]
  simp only [d5ParamAxisTerm,_root_.smul_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,smul_eq_mul,X,Y,A,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',ContinuousLinearMap.prod_apply,
    Function.comp_apply]
  have hsplit : fderiv ℝ (d5VertIter b g) q' (v.1,v.2.2) =
      fderiv ℝ (d5VertIter b g) q' (v.1,0)+
        (v.2.2:ℂ)*fderiv ℝ (d5VertIter b g) q' (0,1) := by
    rw [show (v.1,v.2.2)=((v.1,0):P×ℝ)+v.2.2 • ((0,1):P×ℝ) by simp,
      map_add,map_smul,Complex.real_smul]
  have hcomm := d5VertIter_comm hU hg.1 b (v.1,0)
    (show q'∈U×ˢ(Set.univ:Set ℝ) from ⟨hq,Set.mem_univ _⟩)
  change d5VertIter b (d5Directional (v.1,0) g) q'=
    fderiv ℝ (d5VertIter b g) q' (v.1,0) at hcomm
  change _= (v.2.1:ℂ)*_+ (v.2.2:ℂ)*(d5SeriesOmega d r k^a*
    d5AxisPhase (-(r+k*d)) q.2.1*d5VertIter (b+1) g q')+
    d5SeriesOmega d r k^a*d5AxisPhase (-(r+k*d)) q.2.1*d5VertIter b (d5Directional (v.1,0) g) q'
  rw [hcomm]
  change _=_+_*(d5SeriesOmega d r k^a*d5AxisPhase (-(r+k*d)) q.2.1*
    fderiv ℝ (d5VertIter b g) q' (0,1))+_
  rw [hsplit]
  simp only [d5SeriesOmega,pow_succ,Int.cast_neg,neg_mul]
  ring

end ParametricAxisFourierTerms

section ParametricAxisSeriesBounds

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5ParamAxisTerm_bound {U:Set P} (hU:IsOpen U)
    {g:P×ℝ→ℂ} (hg0:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ)
    (K0:Set P) (hK:IsCompact K0) (hKU:K0⊆U) (R:ℝ) (hR:0≤R) :
    ∃ C:ℝ,0≤C ∧ ∀ k:ℤ,∀ p:P×(ℝ×ℝ),p.1∈K0→|p.2.2|≤R→
      ‖d5ParamAxisTerm d r g a b k p‖≤C*((1+|(k:ℝ)|)^2)⁻¹ := by
  let K : ℝ := 2*Real.pi*(1+|(r:ℝ)|+|(d:ℝ)|)
  have hKpos:0<K := by dsimp [K]; positivity
  obtain ⟨C,hC,hg'⟩:=hg0.2 b K0 hK hKU (a+2)
  have hg (p:P) (hp:p∈K0) (y:ℝ) :
      (1+|y|)^(a+2)*‖d5VertIter b g (p,y)‖≤C := by
    rw [d5VertIter_eq hU hg0.1 b (hKU hp)]
    exact hg' p hp y
  refine ⟨K^a*(1+R)^(a+2)*C,by positivity,fun k p hp hpy=>?_⟩
  have hfreq : ‖d5SeriesOmega d r k‖≤K*(1+|(k:ℝ)|) := by
    have h : ‖d5SeriesOmega d r k‖=
        2*Real.pi*|((r:ℝ)+(k:ℝ)*(d:ℝ))| := by
      rw [d5SeriesOmega,norm_mul,Complex.norm_intCast]
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,
        norm_ofNat,mul_one]
      push_cast
      ring
    rw [h]
    have ht := abs_add_le (r:ℝ) ((k:ℝ)*(d:ℝ))
    rw [abs_mul] at ht
    have hr0 := abs_nonneg (r:ℝ)
    have hd0 := abs_nonneg (d:ℝ)
    have hk0 := abs_nonneg (k:ℝ)
    have hb : |(r:ℝ)|+|(k:ℝ)| * |(d:ℝ)| ≤
        (1+|(r:ℝ)|+|(d:ℝ)|)*(1+|(k:ℝ)|) := by
      nlinarith [mul_nonneg hr0 hk0]
    calc
      _ ≤ 2*Real.pi*(|(r:ℝ)|+|(k:ℝ)| * |(d:ℝ)|) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ 2*Real.pi*((1+|(r:ℝ)|+|(d:ℝ)|)*(1+|(k:ℝ)|)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp [K]; ring
  have htranslate : 1+|(k:ℝ)|≤(1+R)*(1+|p.2.2+(k:ℝ)|) := by
    have h := abs_add_le (p.2.2+(k:ℝ)) (-p.2.2)
    rw [show p.2.2+(k:ℝ)+(-p.2.2)=(k:ℝ) by ring,abs_neg] at h
    nlinarith [hpy,mul_nonneg hR (abs_nonneg (p.2.2+(k:ℝ)))]
  have hf := pow_le_pow_left₀ (norm_nonneg _) hfreq a
  have ht := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|(k:ℝ)|) htranslate (a+2)
  have hpos:0<(1+|(k:ℝ)|)^2 := by positivity
  rw [←div_eq_mul_inv,le_div_iff₀ hpos]
  simp only [d5ParamAxisTerm,norm_mul,norm_pow,d5AxisPhase_norm,mul_one]
  calc
    _ ≤ ((K*(1+|(k:ℝ)|))^a*‖d5VertIter b g (p.1,p.2.2+(k:ℝ))‖)*(1+|(k:ℝ)|)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (norm_nonneg _)) hpos.le
    _ = K^a*((1+|(k:ℝ)|)^(a+2)*‖d5VertIter b g (p.1,p.2.2+(k:ℝ))‖) := by
      rw [mul_pow,pow_add]; ring
    _ ≤ K^a*(((1+R)*(1+|p.2.2+(k:ℝ)|))^(a+2)*‖d5VertIter b g (p.1,p.2.2+(k:ℝ))‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (by positivity)
    _ = K^a*(1+R)^(a+2)*((1+|p.2.2+(k:ℝ)|)^(a+2)*‖d5VertIter b g (p.1,p.2.2+(k:ℝ))‖) := by
      simp only [mul_pow]; ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg p.1 hp _) (by positivity)

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5ParamAxisTerm_compactBound {U:Set P} (hU:IsOpen U)
    {g:P×ℝ→ℂ} (hg:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ)
    (L:Set (P×(ℝ×ℝ))) (hL:IsCompact L) (hLU:L⊆U×ˢ(Set.univ:Set (ℝ×ℝ))) :
    ∃ C:ℤ→ℝ,Summable C ∧ ∀ k,∀ q∈L,‖d5ParamAxisTerm d r g a b k q‖≤C k := by
  let Lp : Set P:=Prod.fst '' L
  have hp:IsCompact Lp:=hL.image continuous_fst
  have hpU:Lp⊆U:=by
    rintro _ ⟨q,hq,rfl⟩
    exact (hLU hq).1
  obtain ⟨R,hR⟩:=hL.isBounded.exists_norm_le
  obtain ⟨C,hC,h⟩:=d5ParamAxisTerm_bound hU hg d r a b Lp hp hpU (max 0 R) (le_max_left _ _)
  refine ⟨fun k=>C*((1+|(k:ℝ)|)^2)⁻¹,d5InvQuadratic_summable.mul_left C,fun k q hq=>?_⟩
  apply h k q ⟨q,hq,rfl⟩
  calc
    _ = ‖q.2.2‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖q.2‖ := norm_snd_le _
    _ ≤ ‖q‖ := norm_snd_le _
    _ ≤ R := hR q hq
    _ ≤ max 0 R := le_max_right _ _

end ParametricAxisSeriesBounds

section ParametricAxisFourierSeries

variable {E I:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def d5DirectionalBound (b:I→E) (l:List I) (K:Set E) (F:ℤ→E→ℂ) : Prop :=
  ∃ C:ℤ→ℝ,Summable C ∧ ∀ k,∀ x∈K,‖d5IterDirectional b l (F k) x‖≤C k

private theorem d5DirectionalBound_congr (b:I→E) (l:List I) {S K:Set E}
    (hS:IsOpen S) (hKS:K⊆S) {F G:ℤ→E→ℂ}
    (h:∀ k,Set.EqOn (F k) (G k) S) (hG:d5DirectionalBound b l K G) :
    d5DirectionalBound b l K F := by
  obtain ⟨C,hC,hbound⟩:=hG
  refine ⟨C,hC,fun k x hx=>?_⟩
  rw [d5IterDirectional_congr b hS l (h k) (hKS hx)]
  exact hbound k x hx

private theorem d5DirectionalBound_add (b:I→E) (l:List I) {S K:Set E}
    (hS:IsOpen S) (hKS:K⊆S) {F G:ℤ→E→ℂ}
    (hf:∀ k,ContDiffOn ℝ ∞ (F k) S) (hg:∀ k,ContDiffOn ℝ ∞ (G k) S)
    (hF:d5DirectionalBound b l K F) (hG:d5DirectionalBound b l K G) :
    d5DirectionalBound b l K (fun k x=>F k x+G k x) := by
  obtain ⟨C,hC,h1⟩:=hF
  obtain ⟨D,hD,h2⟩:=hG
  refine ⟨fun k=>C k+D k,hC.add hD,fun k x hx=>?_⟩
  rw [d5IterDirectional_add b hS l (hf k) (hg k) (hKS hx)]
  exact (norm_add_le _ _).trans (add_le_add (h1 k x hx) (h2 k x hx))

private theorem d5DirectionalBound_mul (b:I→E) (l:List I) {S K:Set E}
    (hS:IsOpen S) (hKS:K⊆S) (c:ℂ) {F:ℤ→E→ℂ}
    (hf:∀ k,ContDiffOn ℝ ∞ (F k) S) (hF:d5DirectionalBound b l K F) :
    d5DirectionalBound b l K (fun k x=>c*F k x) := by
  obtain ⟨C,hC,hbound⟩:=hF
  refine ⟨fun k=>‖c‖*C k,hC.mul_left _,fun k x hx=>?_⟩
  rw [d5IterDirectional_const_mul b hS l c (hf k) (hKS hx),norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound k x hx) (norm_nonneg _)

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private theorem d5ParamAxisTerm_iterBound {U:Set P} (hU:IsOpen U)
    (B:I→P×(ℝ×ℝ)) (l:List I) {K:Set (P×(ℝ×ℝ))} (hK:IsCompact K)
    (hKU:K⊆U×ˢ(Set.univ:Set (ℝ×ℝ))) {g:P×ℝ→ℂ}
    (hg:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ) :
    d5DirectionalBound B l K (d5ParamAxisTerm d r g a b) := by
  induction l generalizing g a b with
  | nil => exact d5ParamAxisTerm_compactBound hU hg d r a b K hK hKU
  | cons i l ih =>
    let S:=U×ˢ(Set.univ:Set (ℝ×ℝ))
    have hS:IsOpen S:=hU.prod isOpen_univ
    let G:=d5Directional ((B i).1,0) g
    have hG:d5ParamSchwartzClass U G:=d5ParamSchwartz_parameterD hU hg _
    let X:=d5ParamAxisTerm d r g (a+1) b
    let Y:=d5ParamAxisTerm d r g a (b+1)
    let Z:=d5ParamAxisTerm d r G a b
    have hX (k:ℤ):ContDiffOn ℝ ∞ (X k) S:=(d5ParamAxisTerm_cr hU hg d r (a+1) b k).1
    have hY (k:ℤ):ContDiffOn ℝ ∞ (Y k) S:=(d5ParamAxisTerm_cr hU hg d r a (b+1) k).1
    have hZ (k:ℤ):ContDiffOn ℝ ∞ (Z k) S:=(d5ParamAxisTerm_cr hU hG d r a b k).1
    have h1:=d5DirectionalBound_mul B l hS hKU ((B i).2.1:ℂ) hX (ih hg (a+1) b)
    have h2:=d5DirectionalBound_mul B l hS hKU ((B i).2.2:ℂ) hY (ih hg a (b+1))
    have h3:=ih hG a b
    have hXY:=d5DirectionalBound_add B l hS hKU
      (fun k=>contDiffOn_const.mul (hX k)) (fun k=>contDiffOn_const.mul (hY k)) h1 h2
    have hXYZ:=d5DirectionalBound_add B l hS hKU
      (fun k=>(contDiffOn_const.mul (hX k)).add (contDiffOn_const.mul (hY k))) hZ hXY h3
    change d5DirectionalBound B l K (fun k=>d5Directional (B i) (d5ParamAxisTerm d r g a b k))
    apply d5DirectionalBound_congr B l hS hKU _ hXYZ
    intro k q hq
    exact d5ParamAxisTerm_direction hU hg d r a b k q (B i) hq.1

private theorem d5ParamAxisTerm_seriesOK {U:Set P} (hU:IsOpen U)
    (B:I→P×(ℝ×ℝ)) {g:P×ℝ→ℂ}
    (hg:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ) :
    d5DirectionalSeriesOK B (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5ParamAxisTerm d r g a b) :=
  ⟨fun k=>(d5ParamAxisTerm_cr hU hg d r a b k).1,
    fun l _K hK hKU=>d5ParamAxisTerm_iterBound hU B l hK hKU hg d r a b⟩

private def d5ParamAxisSynth (d r:ℤ) (g:P×ℝ→ℂ) (a b:ℕ) (q:P×(ℝ×ℝ)) : ℂ :=
  ∑' k:ℤ,d5ParamAxisTerm d r g a b k q

private theorem d5ParamAxisSynth_cr {U:Set P} (hU:IsOpen U)
    {g:P×ℝ→ℂ} (hg:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5ParamAxisSynth d r g a b) := by
  let B:=Module.finBasis ℝ (P×(ℝ×ℝ))
  let S:=U×ˢ(Set.univ:Set (ℝ×ℝ))
  have hS:IsOpen S:=hU.prod isOpen_univ
  have hOK:=d5ParamAxisTerm_seriesOK hU B hg d r a b
  refine ⟨d5DirectionalSeries_smooth B hS hOK,fun q hq v=>?_⟩
  have hD:=d5DirectionalSeries_rawFDeriv B hS hOK hq
  unfold d5ParamAxisSynth
  rw [hD.2.fderiv]
  change (∑' k:ℤ,fderiv ℝ (d5ParamAxisTerm d r g a b k) q) (Complex.I • v,0)=
    Complex.I*(∑' k:ℤ,fderiv ℝ (d5ParamAxisTerm d r g a b k) q) (v,0)
  rw [show (∑' k:ℤ,fderiv ℝ (d5ParamAxisTerm d r g a b k) q) (Complex.I • v,0)=
      ∑' k:ℤ,(fderiv ℝ (d5ParamAxisTerm d r g a b k) q) (Complex.I • v,0) from
        (ContinuousLinearMap.apply ℝ ℂ (Complex.I • v,0)).map_tsum hD.1,
    show (∑' k:ℤ,fderiv ℝ (d5ParamAxisTerm d r g a b k) q) (v,0)=
      ∑' k:ℤ,(fderiv ℝ (d5ParamAxisTerm d r g a b k) q) (v,0) from
        (ContinuousLinearMap.apply ℝ ℂ (v,0)).map_tsum hD.1,←tsum_mul_left]
  apply tsum_congr
  intro k
  exact (d5ParamAxisTerm_cr hU hg d r a b k).2 q hq v

end ParametricAxisFourierSeries

section ParametricAxisFourierUnwrapping

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5CR_slice_smooth {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U:Set P} {f:P×V→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set V)) f)
    {p:P} (hp:p∈U) : ContDiff ℝ ∞ (fun y:V=>f (p,y)) := by
  rw [←contDiffOn_univ]
  exact hf.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun q hq=>⟨hp,hq⟩)

private def d5FamilyAxisD (v:ℝ×ℝ) (f:P×(ℝ×ℝ)→ℂ) : P×(ℝ×ℝ)→ℂ :=
  d5Directional (0,v) f

private def d5FamilyAxisDN (v:ℝ×ℝ) (f:P×(ℝ×ℝ)→ℂ) : ℕ→P×(ℝ×ℝ)→ℂ
  | 0=>f
  | n+1=>d5FamilyAxisD v (d5FamilyAxisDN v f n)

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FamilyAxisDN_cr {U:Set P} (hU:IsOpen U)
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (v:ℝ×ℝ) (n:ℕ) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5FamilyAxisDN v f n) := by
  induction n with
  | zero=>exact hf
  | succ n ih=>exact d5CR_constDir (hU.prod isOpen_univ) ih (0,v)

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FamilyAxisD_slice {U:Set P} (hU:IsOpen U)
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (v:ℝ×ℝ) {p:P} (hp:p∈U) (q:ℝ×ℝ) :
    d5FamilyAxisD v f (p,q)=fderiv ℝ (fun x:ℝ×ℝ=>f (p,x)) q v := by
  have hF:=((hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (show (p,q)∈U×ˢ(Set.univ:Set (ℝ×ℝ)) from ⟨hp,Set.mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
  have h := (hF.comp q (hasFDerivAt_prodMk_right p q)).fderiv
  exact (congrArg (fun L:(ℝ×ℝ)→L[ℝ]ℂ=>L v) h).symm

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FamilyAxisDX_slice {U:Set P} (hU:IsOpen U)
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (n:ℕ) {p:P} (hp:p∈U) :
    (fun q=>d5FamilyAxisDN (1,0) f n (p,q))=d5AxisDxN (fun q=>f (p,q)) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    funext q
    change d5FamilyAxisD (1,0) (d5FamilyAxisDN (1,0) f n) (p,q)=_
    rw [d5FamilyAxisD_slice hU (d5FamilyAxisDN_cr hU hf (1,0) n) (1,0) hp,ih]
    rfl

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FamilyAxisDY_slice {U:Set P} (hU:IsOpen U)
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (n:ℕ) {p:P} (hp:p∈U) :
    (fun q=>d5FamilyAxisDN (0,1) f n (p,q))=d5AxisDyN (fun q=>f (p,q)) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    funext q
    change d5FamilyAxisD (0,1) (d5FamilyAxisDN (0,1) f n) (p,q)=_
    rw [d5FamilyAxisD_slice hU (d5FamilyAxisDN_cr hU hf (0,1) n) (0,1) hp,ih]
    rfl

private def d5ParamAxisCoeff (f:P×(ℝ×ℝ)→ℂ) (n:ℤ) (q:P×ℝ) : ℂ :=
  d5AxisCoeff (fun v=>f (q.1,v)) n q.2

private theorem d5ParamAxisCoeff_cr {U:Set P} (hU:IsOpen U)
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (n:ℤ) : d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (d5ParamAxisCoeff f n) := by
  let A:=U×ˢ(Set.univ:Set ℝ)×ˢ(Set.univ:Set ℝ)
  let H:=fun q:P×(ℝ×ℝ)=>d5AxisPhase n q.2.2*f (q.1,(q.2.2,q.2.1))
  have hA:IsOpen A:=hU.prod (isOpen_univ.prod isOpen_univ)
  have hphase:ContDiff ℝ ∞ (d5AxisPhase n):=by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hH : d5CRSmooth A H := by
    apply d5CR_of_fibers hA
    · exact (hphase.comp contDiff_snd.snd).contDiffOn.mul
        (hf.1.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)).contDiffOn
          (fun q hq=>⟨hq.1,Set.mem_univ _⟩))
    · intro q hq
      change DifferentiableAt ℂ (fun p:P=>d5AxisPhase n q.2.2*f (p,(q.2.2,q.2.1))) q.1
      exact (d5CR_parameter_differentiable (hU.prod isOpen_univ) hf
        (show (q.1,(q.2.2,q.2.1))∈U×ˢ(Set.univ:Set (ℝ×ℝ)) from ⟨hq.1,Set.mem_univ _⟩)).const_mul _
  exact d5CompactParameter_vertical_holomorphic (a:=0) (b:=1) (by norm_num)
    hU isOpen_univ (Set.subset_univ _) hH

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5ParamAxisCoeff_compactBound {U:Set P}
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    {K:Set P} (hK:IsCompact K) (hKU:K⊆U) :
    ∃ C:ℝ,0≤C ∧ ∀ p∈K,∀ n:ℤ,∀ y∈Set.Icc (0:ℝ) 1,‖d5ParamAxisCoeff f n (p,y)‖≤C := by
  let L:=K×ˢ(Set.Icc (0:ℝ) 1)×ˢ(Set.Icc (0:ℝ) 1)
  have hL:IsCompact L:=hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hLU:L⊆U×ˢ(Set.univ:Set (ℝ×ℝ)):=fun q hq=>⟨hKU hq.1,Set.mem_univ _⟩
  obtain ⟨C,hC⟩:=(hL.image_of_continuousOn (hf.1.continuousOn.mono hLU)).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,fun p hp n y hy=>?_⟩
  unfold d5ParamAxisCoeff d5AxisCoeff
  have hbound (x:ℝ) (hx:x∈uIoc 0 1) : ‖d5AxisPhase n x*f (p,(x,y))‖≤max C 0 := by
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    rw [norm_mul,d5AxisPhase_norm,one_mul]
    exact (hC _ ⟨(p,(x,y)),⟨hp,⟨⟨hx.1.le,hx.2⟩,hy⟩⟩,rfl⟩).trans (le_max_left _ _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5ParamAxisCoeff_rapid {U:Set P} (hU:IsOpen U)
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (hp:∀ p∈U,∀ x y,f (p,(x+1,y))=f (p,(x,y))) (r:ℕ)
    {K:Set P} (hK:IsCompact K) (hKU:K⊆U) :
    ∃ C:ℝ,0≤C ∧ ∀ p∈K,∀ n:ℤ,∀ y∈Set.Icc (0:ℝ) 1,
      (1+|(n:ℝ)|)^r*‖d5ParamAxisCoeff f n (p,y)‖≤C := by
  obtain ⟨C0,h0,hC0⟩:=d5ParamAxisCoeff_compactBound hf hK hKU
  obtain ⟨Cr,hr,hCr⟩:=d5ParamAxisCoeff_compactBound
    (d5FamilyAxisDN_cr hU hf (1,0) r) hK hKU
  refine ⟨(2:ℝ)^r*(C0+Cr),by positivity,fun p hpk n y hy=>?_⟩
  change (1+|(n:ℝ)|)^r*‖d5AxisCoeff (fun v=>f (p,v)) n y‖≤_
  by_cases hn:n=0
  · simp only [hn,Int.cast_zero,abs_zero,add_zero,one_pow,one_mul]
    calc
      _ ≤ C0 := hC0 p hpk 0 y hy
      _ ≤ _ := by have h : (1:ℝ)≤2^r := one_le_pow₀ (by norm_num); nlinarith
  · have hnorm : ‖2*(Real.pi:ℂ)*Complex.I*(n:ℂ)‖ = 2*Real.pi*|(n:ℝ)| := by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hn1 : 1≤|(n:ℝ)| := by
      by_cases h:n≥0
      · rw [abs_of_nonneg (by exact_mod_cast h)]
        exact_mod_cast (show 1≤n by omega)
      · rw [abs_of_nonpos (by exact_mod_cast (show n≤0 by omega))]
        exact_mod_cast (show 1≤-n by omega)
    have hfreq : (1+|(n:ℝ)|)^r≤(2:ℝ)^r*(2*Real.pi*|(n:ℝ)|)^r := by
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (show 0≤Real.pi-1 by linarith [Real.one_le_pi_div_two]) (abs_nonneg (n:ℝ))]
    have hh := hCr p hpk n y hy
    change ‖d5AxisCoeff (fun v=>d5FamilyAxisDN (1,0) f r (p,v)) n y‖≤Cr at hh
    rw [d5FamilyAxisDX_slice hU hf r (hKU hpk),
      d5AxisCoeff_dxN (d5CR_slice_smooth hf (hKU hpk)) (hp p (hKU hpk)), norm_mul,norm_pow,hnorm] at hh
    calc
      _ ≤ (2:ℝ)^r*(2*Real.pi*|(n:ℝ)|)^r*‖d5AxisCoeff (fun v=>f (p,v)) n y‖ :=
        mul_le_mul_of_nonneg_right hfreq (norm_nonneg _)
      _ = (2:ℝ)^r*((2*Real.pi*|(n:ℝ)|)^r*‖d5AxisCoeff (fun v=>f (p,v)) n y‖) := by ring
      _ ≤ (2:ℝ)^r*Cr := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by gcongr; linarith

/-- The compact-uniform Schwartz decay of the actual coefficient family,
not merely separate pointwise Schwartz maps. -/
private theorem d5ParamAxisCoeff_unwrapped {U:Set P} (hU:IsOpen U)
    {d:ℤ} (hd:0<d) {f:P×(ℝ×ℝ)→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (ha:∀ p∈U,d5AxisAutomorphy d (fun q=>f (p,q))) (n:ℤ) :
    d5ParamSchwartzClass U (d5ParamAxisCoeff f n) := by
  refine ⟨d5ParamAxisCoeff_cr hU hf n,?_⟩
  intro r K hK hKU k
  have hF:=d5FamilyAxisDN_cr hU hf (0,1) r
  have hP (p:P) (hp:p∈U) : ∀ x y,
      d5FamilyAxisDN (0,1) f r (p,(x+1,y))=d5FamilyAxisDN (0,1) f r (p,(x,y)) := by
    intro x y
    have h:=d5FamilyAxisDY_slice hU hf r hp
    exact (congrFun h (x+1,y)).trans
      (((d5AxisDyN_automorphy (d5CR_slice_smooth hf hp) (ha p hp) r).1 x y).trans
        (congrFun h (x,y)).symm)
  obtain ⟨C,hC,h⟩:=d5ParamAxisCoeff_rapid hU hF hP k hK hKU
  refine ⟨(3+|(n:ℝ)|)^k*C,by positivity,fun p hp y=>?_⟩
  change (1+|y|)^k*‖iteratedDeriv r (d5AxisCoeff (fun v=>f (p,v)) n) y‖≤_
  rw [d5AxisCoeff_dyN (d5CR_slice_smooth hf (hKU hp))]
  let a:ℤ := ⌊y⌋
  let u:ℝ := y-(a:ℝ)
  have hu : u∈Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le y),by
      have hfloor:=Int.lt_floor_add_one y
      change y-(⌊y⌋:ℝ)≤1
      linarith⟩
  have hy : y=u+(a:ℝ) := by dsimp [u]; ring
  have hn : 1≤(d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  have hab : |(a:ℝ)|≤|(n:ℝ)|+|((n+a*d:ℤ):ℝ)| := by
    have htriangle := abs_add_le ((n+a*d:ℤ):ℝ) (-(n:ℝ))
    push_cast at htriangle
    have h : ((n:ℝ)+(a:ℝ)*(d:ℝ))+(-(n:ℝ))=(a:ℝ)*(d:ℝ) := by ring
    rw [h,abs_mul,abs_of_nonneg (by linarith : (0:ℝ)≤(d:ℝ)),abs_neg] at htriangle
    push_cast
    nlinarith [mul_nonneg (abs_nonneg (a:ℝ)) (show 0≤(d:ℝ)-1 by linarith)]
  have hyb : 1+|y|≤(3+|(n:ℝ)|)*(1+|((n+a*d:ℤ):ℝ)|) := by
    have htriangle := abs_add_le u (a:ℝ)
    rw [←hy,abs_of_nonneg hu.1] at htriangle
    calc
      1+|y|≤1+(u+|(a:ℝ)|) := add_le_add_right htriangle 1
      _≤1+(1+(|(n:ℝ)|+|((n+a*d:ℤ):ℝ)|)) := add_le_add_right (add_le_add hu.2 hab) 1
      _≤_ := by nlinarith [mul_nonneg (abs_nonneg (n:ℝ)) (abs_nonneg (((n+a*d:ℤ):ℝ))), abs_nonneg (((n+a*d:ℤ):ℝ))]
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|y|) hyb k
  have hcoeff : d5AxisCoeff (d5AxisDyN (fun v=>f (p,v)) r) n y=
    d5AxisCoeff (d5AxisDyN (fun v=>f (p,v)) r) (n+a*d) u := hy.symm ▸
      d5AxisCoeff_shift_int (d5AxisDyN_automorphy (d5CR_slice_smooth hf (hKU hp)) (ha p (hKU hp)) r) n a u
  rw [hcoeff]
  calc
    _ ≤ ((3+|(n:ℝ)|)*(1+|((n+a*d:ℤ):ℝ)|))^k*
      ‖d5AxisCoeff (d5AxisDyN (fun v=>f (p,v)) r) (n+a*d) u‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (3+|(n:ℝ)|)^k*((1+|((n+a*d:ℤ):ℝ)|)^k*
      ‖d5AxisCoeff (d5AxisDyN (fun v=>f (p,v)) r) (n+a*d) u‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := by
      have h0:=h p hp (n+a*d) u hu
      change (1+|((n+a*d:ℤ):ℝ)|)^k*
        ‖d5AxisCoeff (fun v=>d5FamilyAxisDN (0,1) f r (p,v)) (n+a*d) u‖≤C at h0
      rw [d5FamilyAxisDY_slice hU hf r (hKU hp)] at h0
      exact mul_le_mul_of_nonneg_left h0 (by positivity)

end ParametricAxisFourierUnwrapping

section GenuineParametricPositiveResolution

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private def d5ParamSchwartz_slice {U:Set P} {g:P×ℝ→ℂ}
    (hg:d5ParamSchwartzClass U g) {p:P} (hp:p∈U) : SchwartzMap ℝ ℂ :=
  ⟨fun y=>g (p,y),d5CR_slice_smooth hg.1 hp,fun k r=>by
    obtain ⟨C,hC,h⟩:=hg.2 r {p} (isCompact_singleton) (Set.singleton_subset_iff.mpr hp) k
    refine ⟨C,fun y=>?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |y|≤1+|y|) k) (norm_nonneg _)).trans
      (h p (Set.mem_singleton _) y)⟩

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5ParamAxisSynth_slice {U:Set P} (hU:IsOpen U)
    {g:P×ℝ→ℂ} (hg:d5ParamSchwartzClass U g) (d r:ℤ) (a b:ℕ)
    {p:P} (hp:p∈U) :
    (fun q=>d5ParamAxisSynth d r g a b (p,q))=
      d5AxisSynth d r (d5ParamSchwartz_slice hg hp) a b := by
  funext q
  unfold d5ParamAxisSynth d5AxisSynth
  apply tsum_congr
  intro k
  simp only [d5ParamAxisTerm,d5SeriesTerm,d5SchwartzDN_apply,d5VertIter_eq hU hg.1 b hp]
  rfl

/-- Simultaneous holomorphic-parameter surjectivity, with the actual
primitive chosen to have zero initial Fourier coefficients. This is the
chain contraction needed for locally varying dual parameters. -/
private theorem d5ParamPositiveAxis_twisted_exact {U:Set P} (hU:IsOpen U)
    (d:ℤ) (hd:0<d) {b:P→ℂ} (hb:d5CoeffSmooth U b) {f:P×(ℝ×ℝ)→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (ha:∀ p∈U,d5AxisAutomorphy d (fun q=>f (p,q))) :
    ∃ u:P×(ℝ×ℝ)→ℂ,d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) u ∧
      ∀ p∈U,d5AxisAutomorphy d (fun q=>u (p,q)) ∧
        d5AxisTwistedDolbeault d (b p) (fun q=>u (p,q))=(fun q=>f (p,q)) ∧
        ∀ s:Fin d.toNat,d5AxisCoeff (fun q=>u (p,q)) (s.val:ℤ) 0=0 := by
  let _ : NeZero d.toNat := ⟨by omega⟩
  let F (r:Fin d.toNat):P×ℝ→ℂ:=d5ParamAxisCoeff f (r.val:ℤ)
  have hF (r:Fin d.toNat):d5ParamSchwartzClass U (F r):=d5ParamAxisCoeff_unwrapped hU hd hf ha _
  have ha0 : 0<Real.pi*(d:ℝ) := mul_pos Real.pi_pos (by exact_mod_cast hd)
  let B (r:Fin d.toNat) (p:P) : ℂ:=2*(Real.pi:ℂ)*(r.val:ℂ)+b p
  have hB (r:Fin d.toNat):d5CoeffSmooth U (B r):=
    ⟨contDiffOn_const.add hb.1,(differentiableOn_const _).add hb.2⟩
  let G (r:Fin d.toNat) (q:P×ℝ) : ℂ:=
    d5ComplexOscillatorPrimitive (Real.pi*(d:ℝ)) (B r q.1) (fun y=>F r (q.1,y)) q.2
  have hG (r:Fin d.toNat):d5ParamSchwartzClass U (G r):=
    ⟨d5OscillatorPrimitive_parameter hU _ (hB r) (hF r).1,
      d5OscillatorPrimitive_uniform hU ha0 (hB r) (hF r).1 (hF r).2⟩
  let u (q:P×(ℝ×ℝ)):=∑ r:Fin d.toNat,d5ParamAxisSynth d (r.val:ℤ) (G r) 0 0 q
  have hu:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) u := by
    have h (s:Finset (Fin d.toNat)) :
        d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ)))
          (fun q=>∑ r∈s,d5ParamAxisSynth d (r.val:ℤ) (G r) 0 0 q) := by
      classical
      induction s using Finset.induction_on with
      | empty=>simpa using d5CR_const (U×ˢ(Set.univ:Set (ℝ×ℝ))) 0
      | insert r s hrs ih=>
        simp only [Finset.sum_insert hrs]
        exact d5CR_add (hU.prod isOpen_univ) (d5ParamAxisSynth_cr hU (hG r) d (r.val:ℤ) 0 0) ih
    exact h Finset.univ
  refine ⟨u,hu,fun p hp=>?_⟩
  let h (r:Fin d.toNat):SchwartzMap ℝ ℂ :=d5ParamSchwartz_slice (hF r) hp
  let g (r:Fin d.toNat):SchwartzMap ℝ ℂ :=d5ComplexOscillatorSchwartz ha0 (B r p) (h r)
  have hh (r:Fin d.toNat) (x:ℝ):h r x=d5AxisCoeff (fun v=>f (p,v)) (r.val:ℤ) x:=rfl
  have hg (r:Fin d.toNat) (x:ℝ):deriv (g r) x+
      (2*(Real.pi:ℂ)*((r.val:ℂ)+(d:ℂ)*(x:ℂ))+b p)*g r x=h r x := by
    have he:=d5ComplexOscillatorSchwartz_solve ha0 (B r p) (h r) x
    change deriv (g r) x+_*g r x=_
    dsimp only [g]
    rw [←he]
    simp only [B]
    push_cast
    ring
  have hslice (r:Fin d.toNat):d5ParamSchwartz_slice (hG r) hp=g r := by
    ext x
    rfl
  have huSlice:(fun q=>u (p,q))=fun q=>∑ r:Fin d.toNat,d5AxisSynth d (r.val:ℤ) (g r) 0 0 q := by
    funext q
    unfold u
    apply Finset.sum_congr rfl
    intro r hr
    rw [congrFun (d5ParamAxisSynth_slice hU (hG r) d (r.val:ℤ) 0 0 hp) q,hslice]
  rw [huSlice]
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro x y
      apply Finset.sum_congr rfl
      intro r hr
      exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).1 x y
    · intro x y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).2 x y
  · funext q
    rw [d5AxisTwistedDolbeault_sum d (b p) Finset.univ _ (fun r _=>d5AxisSynth_smooth _ _ _ _ _)]
    have hsolve (r:Fin d.toNat) :
        d5AxisTwistedDolbeault d (b p) (d5AxisSynth d (r.val:ℤ) (g r) 0 0) q =
        ∑' k:ℤ,d5AxisPhase (-((r.val:ℤ)+k*d)) q.1*d5AxisCoeff (fun v=>f (p,v)) ((r.val:ℤ)+k*d) q.2 :=
      d5AxisSynth_twisted_solve d (r.val:ℤ) (b p) (fun v=>f (p,v)) (g r) (h r) (ha p hp) (hh r)
        (by simpa only [Int.cast_natCast] using hg r) q
    simp_rw [hsolve]
    rw [d5Axis_fourier_reconstruct (d5CR_slice_smooth hf hp) (ha p hp) q.1 q.2]
    let A (n:ℤ):=d5AxisPhase (-n) q.1*d5AxisCoeff (fun v=>f (p,v)) n q.2
    have hAS : Summable A := by
      apply Summable.of_norm
      simpa only [A,norm_mul,d5AxisPhase_norm,one_mul] using
        d5AxisCoeff_summable (d5CR_slice_smooth hf hp) (ha p hp) q.2
    have hdn : (d.toNat:ℤ)=d := Int.toNat_of_nonneg hd.le
    let e := (Int.divModEquiv d.toNat).symm
    have he (p:ℤ×Fin d.toNat) : e p=(p.2.val:ℤ)+p.1*d := by
      simp [e,Int.divModEquiv_symm_apply,hdn,add_comm]
    calc
      _ = ∑ r:Fin d.toNat,∑' k:ℤ,A ((r.val:ℤ)+k*d) := rfl
      _ = ∑' q:Fin d.toNat×ℤ,A ((q.1.val:ℤ)+q.2*d) := by
        have hE' : Summable (A∘(Equiv.prodComm (Fin d.toNat) ℤ).trans e) :=
          ((Equiv.prodComm (Fin d.toNat) ℤ).trans e).summable_iff.mpr hAS
        have hS : Summable (fun q:Fin d.toNat×ℤ=>A ((q.1.val:ℤ)+q.2*d)) := by
          simpa [Function.comp_def,he] using hE'
        rw [hS.tsum_prod,tsum_fintype]
      _ = ∑' q:Fin d.toNat×ℤ,A (((Equiv.prodComm (Fin d.toNat) ℤ).trans e) q) := by
        apply tsum_congr
        intro q
        rw [Equiv.trans_apply,he]; rfl
      _ = ∑' n:ℤ,A n := ((Equiv.prodComm (Fin d.toNat) ℤ).trans e).tsum_eq A
  · intro s
    unfold d5AxisCoeff
    simp only [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro r hr
      change d5AxisCoeff (d5AxisSynth d (r.val:ℤ) (g r) 0 0) (s.val:ℤ) 0=0
      rw [d5AxisSynth_coeff_residue hd]
      have hz:g r 0=0:=by
        change d5ComplexOscillatorPrimitive (Real.pi*(d:ℝ)) (B r p) (h r) 0=0
        simp [d5ComplexOscillatorPrimitive]
      split_ifs <;> simp [hz]
    · intro r hr
      apply Continuous.intervalIntegrable
      exact (continuous_iff_continuousAt.mpr fun x=>(d5AxisPhase_deriv _ x).continuousAt).mul
        ((d5AxisSynth_smooth d (r.val:ℤ) (g r) 0 0).continuous.comp (continuous_id.prodMk continuous_const))

end GenuineParametricPositiveResolution

section IndexedParameterDecay

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

/-- Uniform rapid decay in the actual Fourier mode, with the other
vertical direction remaining unrestricted and periodic. -/
private def d5UniformIndexedWeighted (U:Set P) (f:ℤ→P×ℝ→ℂ) : Prop :=
  ∀ K:Set P,IsCompact K→K⊆U→∀ n:ℕ,∃ C:ℝ,0≤C ∧
    ∀ k:ℤ,∀ p∈K,∀ y:ℝ,(1+|(k:ℝ)|)^n*‖f k (p,y)‖≤C

private def d5IndexedSchwartzClass (U:Set P) (f:ℤ→P×ℝ→ℂ) : Prop :=
  (∀ k,d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (f k)) ∧
  ∀ m:ℕ,d5UniformIndexedWeighted U (fun k q=>iteratedDeriv m (fun y=>f k (q.1,y)) q.2)

private theorem d5UniformIndexed_parameterDerivative {U:Set P}
    (hU:IsOpen U) {f:ℤ→P×ℝ→ℂ}
    (hf:∀ k,d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (f k))
    (h:d5UniformIndexedWeighted U f) (K:Set P) (hK:IsCompact K) (hKU:K⊆U) (n:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ k:ℤ,∀ p∈K,∀ x:ℝ,∀ u:P,‖u‖≤1 →
      (1+|(k:ℝ)|)^n*‖fderiv ℝ (f k) (p,x) (u,0)‖≤C := by
  obtain ⟨R,hR,hRU⟩:=hK.exists_cthickening_subset_open hU hKU
  let K':=Metric.cthickening R K
  obtain ⟨C,hC,hB⟩:=h K' (hK.cthickening (r:=R)) hRU n
  refine ⟨C/R,by positivity,fun k p hp x u hu=>?_⟩
  let E:=fun v:ℂ=>f k (p+v • u,x)
  have hmem (v:ℂ) (hv:v∈Metric.closedBall (0:ℂ) R) : p+v • u∈K' := by
    apply Metric.closedBall_subset_cthickening hp
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
    have h := Metric.mem_closedBall.mp hv
    rw [dist_zero_right] at h
    calc
      _ ≤ ‖v‖*1:=mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ ≤ R := by simpa using h
  have hD (v:ℂ) (hv:v∈Metric.closedBall (0:ℂ) R) : DifferentiableAt ℂ E v := by
    have hx : (p+v • u,x)∈U×ˢ(Set.univ:Set ℝ) := ⟨hRU (hmem v hv),Set.mem_univ _⟩
    have hh:=d5CR_parameter_differentiable (hU.prod isOpen_univ) (hf k) hx
    have hc : DifferentiableAt ℂ (fun z:ℂ=>p+z • u) v :=
      (differentiableAt_const _).add ((differentiableAt_id).smul_const u)
    change DifferentiableAt ℂ ((fun q:P=>f k (q,x)) ∘ (fun y:ℂ=>p+y • u)) v
    exact hh.comp v hc
  have hE : DiffContOnCl ℂ E (Metric.ball 0 R) := by
    refine ⟨fun v hv=>(hD v (Metric.ball_subset_closedBall hv)).differentiableWithinAt,?_⟩
    exact fun v hv=>(hD v (Metric.closure_ball_subset_closedBall hv)).continuousAt.continuousWithinAt
  have hC' (v:ℂ) (hv:v∈Metric.sphere 0 R) : ‖E v‖≤C/(1+|(k:ℝ)|)^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    unfold E
    rw [mul_comm]
    exact hB k _ (hmem v (Metric.sphere_subset_closedBall hv)) x
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hE hC'
  let A:ℂ→L[ℂ]P := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  have hA : HasFDerivAt (fun v:ℂ=>p+v • u) A 0 := by
    have hh := (A.hasFDerivAt (x:=(0:ℂ))).const_add p
    simpa [A,ContinuousLinearMap.smulRight_apply] using hh
  have hG : HasFDerivAt (fun v:ℂ=>(p+v • u,x))
      ((A.restrictScalars ℝ).prod 0) (0:ℂ) :=
    (hA.restrictScalars ℝ).prodMk (hasFDerivAt_const x 0)
  have hfx : (p,x)∈U×ˢ(Set.univ:Set ℝ) := ⟨hKU hp,Set.mem_univ _⟩
  have hh := (((hf k).1.contDiffAt ((hU.prod isOpen_univ).mem_nhds hfx)).differentiableAt (by simp)).hasFDerivAt
  have hRreal : HasFDerivAt E ((fderiv ℝ (f k) (p,x)).comp ((A.restrictScalars ℝ).prod 0)) 0 := by
    have hG0:(p+(0:ℂ) • u,x)=(p,x) := by simp
    have hd:HasFDerivAt (f k) (fderiv ℝ (f k) (p,x)) (p+(0:ℂ) • u,x) := by simpa only [hG0] using hh
    exact hd.comp 0 hG
  have hE0:=hD 0 (Metric.mem_closedBall_self hR.le)
  have he:=hRreal.fderiv.symm.trans (hE0.fderiv_restrictScalars ℝ)
  have heVal:=congrArg (fun L:ℂ→L[ℝ]ℂ=>L 1) he
  have heq : fderiv ℝ (f k) (p,x) (u,0)=deriv E 0 := by
    change fderiv ℝ (f k) (p,x) ((A.restrictScalars ℝ) 1,0)=deriv E 0 at heVal
    rw [show (A.restrictScalars ℝ) 1=u by simp [A,ContinuousLinearMap.smulRight_apply]] at heVal
    exact heVal
  rw [heq]
  calc
    _ ≤ (1+|(k:ℝ)|)^n*(C/(1+|(k:ℝ)|)^n/R) :=
      mul_le_mul_of_nonneg_left hest (by positivity)
    _ = C/R := by field_simp

private theorem d5IndexedSchwartz_parameterD {U:Set P} (hU:IsOpen U)
    {f:ℤ→P×ℝ→ℂ} (hf:d5IndexedSchwartzClass U f) (u:P) :
    d5IndexedSchwartzClass U (fun k=>d5Directional (u,0) (f k)) := by
  have hD (k:ℤ):d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (d5Directional (u,0) (f k)):=
    d5CR_constDir (hU.prod isOpen_univ) (hf.1 k) (u,0)
  refine ⟨hD,?_⟩
  intro m K hK hKU n
  have hfm : d5UniformIndexedWeighted U (fun k=>d5VertIter m (f k)) := by
    intro K' hK' hKU' n'
    obtain ⟨C,hC,h⟩:=hf.2 m K' hK' hKU' n'
    refine ⟨C,hC,fun k p hp x=>?_⟩
    change (1+|(k:ℝ)|)^n'*‖d5VertIter m (f k) (p,x)‖≤C
    rw [d5VertIter_eq hU (hf.1 k) m (hKU' hp)]
    exact h k p hp x
  obtain ⟨C,hC,h⟩:=d5UniformIndexed_parameterDerivative hU
    (fun k=>d5VertIter_cr hU (hf.1 k) m) hfm K hK hKU n
  let R:=1+‖u‖
  let u':P:=R⁻¹ • u
  have hR:0<R := by dsimp [R]; positivity
  have hunit:‖u'‖≤1 := by
    rw [show ‖u'‖=R⁻¹*‖u‖ by rw [show u'=R⁻¹ • u from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]]
    rw [←div_eq_inv_mul,div_le_one hR]
    dsimp [R]
    linarith
  have hscale : (u,(0:ℝ))=R • (u',0) := by
    apply Prod.ext
    · simp [u',smul_smul,ne_of_gt hR]
    · simp
  refine ⟨R*C,by positivity,fun k p hp x=>?_⟩
  have hq:(p,x)∈U×ˢ(Set.univ:Set ℝ) := ⟨hKU hp,Set.mem_univ _⟩
  change (1+|(k:ℝ)|)^n*‖iteratedDeriv m (fun y=>d5Directional (u,0) (f k) (p,y)) x‖≤_
  have hh:=d5VertIter_eq hU (hD k) m (hKU hp) x
  rw [←hh,d5VertIter_comm hU (hf.1 k) m (u,0) hq]
  unfold d5Directional
  rw [hscale,map_smul,norm_smul,Real.norm_of_nonneg hR.le]
  calc
    _ = R*((1+|(k:ℝ)|)^n*‖fderiv ℝ (d5VertIter m (f k)) (p,x) (u',0)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h k p hp x u' hunit) hR.le

end IndexedParameterDecay

section FlatParametricFourierInput

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

/-- The whole Fourier coefficient family of a doubly periodic function
has locally uniform rapid decay in its first mode, in every vertical
derivative. -/
private theorem d5FlatInput_indexedSchwartz {U:Set P} (hU:IsOpen U)
    {f:P×(ℝ×ℝ)→ℂ} (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (ha:∀ p∈U,d5AxisAutomorphy 0 (fun q=>f (p,q))) :
    d5IndexedSchwartzClass U (d5ParamAxisCoeff f) := by
  refine ⟨fun k=>d5ParamAxisCoeff_cr hU hf k,?_⟩
  intro r K hK hKU n
  have hF:=d5FamilyAxisDN_cr hU hf (0,1) r
  have hP (p:P) (hp:p∈U) : ∀ x y,
      d5FamilyAxisDN (0,1) f r (p,(x+1,y))=d5FamilyAxisDN (0,1) f r (p,(x,y)) := by
    intro x y
    have h:=d5FamilyAxisDY_slice hU hf r hp
    exact (congrFun h (x+1,y)).trans
      (((d5AxisDyN_automorphy (d5CR_slice_smooth hf hp) (ha p hp) r).1 x y).trans
        (congrFun h (x,y)).symm)
  obtain ⟨C,hC,h⟩:=d5ParamAxisCoeff_rapid hU hF hP n hK hKU
  refine ⟨C,hC,fun k p hp y=>?_⟩
  change (1+|(k:ℝ)|)^n*‖iteratedDeriv r (d5AxisCoeff (fun v=>f (p,v)) k) y‖≤_
  rw [d5AxisCoeff_dyN (d5CR_slice_smooth hf (hKU hp))]
  let a:ℤ:=⌊y⌋
  let u:ℝ:=y-(a:ℝ)
  have hu:u∈Set.Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le y),by
    have hfloor:=Int.lt_floor_add_one y
    change y-(⌊y⌋:ℝ)≤1
    linarith⟩
  have hy:y=u+(a:ℝ):=by dsimp [u]; ring
  have hper := d5AxisCoeff_shift_int (d5AxisDyN_automorphy
    (d5CR_slice_smooth hf (hKU hp)) (ha p (hKU hp)) r) k a u
  rw [←hy,mul_zero,add_zero] at hper
  rw [hper]
  have hh:=h p hp k u hu
  change (1+|(k:ℝ)|)^n*‖d5AxisCoeff (fun v=>d5FamilyAxisDN (0,1) f r (p,v)) k u‖≤C at hh
  rw [d5FamilyAxisDY_slice hU hf r (hKU hp)] at hh
  exact hh

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatInput_periodic {U:Set P} {f:P×(ℝ×ℝ)→ℂ}
    (ha:∀ p∈U,d5AxisAutomorphy 0 (fun q=>f (p,q))) :
    ∀ k:ℤ,∀ p∈U,∀ y:ℝ,d5ParamAxisCoeff f k (p,y+1)=d5ParamAxisCoeff f k (p,y) := by
  intro k p hp y
  exact (d5AxisCoeff_shift (ha p hp) k y).trans (by simp [d5ParamAxisCoeff])

end FlatParametricFourierInput

section FlatPeriodicConvolution

open MeasureTheory intervalIntegral

private def d5PeriodicConvolution (e:ℝ) (K f:ℝ→ℂ) (y:ℝ) : ℂ :=
  (e:ℂ)*∫ t in (0:ℝ)..1,K t*f (y-e*t)

private theorem d5PeriodicConvolution_smooth (e:ℝ) {K f:ℝ→ℂ}
    (hK:ContDiff ℝ ∞ K) (hf:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (d5PeriodicConvolution e K f) := by
  rw [←contDiffOn_univ]
  unfold d5PeriodicConvolution
  apply contDiffOn_const.mul
  apply d5CompactParameter_smooth (a:=0) (b:=1)
    (f:=fun q:ℝ×ℝ=>K q.2*f (q.1-e*q.2)) (by norm_num)
    isOpen_univ isOpen_univ (Set.subset_univ _)
  exact ((hK.comp contDiff_snd).mul
    (hf.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd)))).contDiffOn

private theorem d5PeriodicConvolution_deriv (e:ℝ) {K f:ℝ→ℂ}
    (hK:ContDiff ℝ ∞ K) (hf:ContDiff ℝ ∞ f) (y:ℝ) :
    deriv (d5PeriodicConvolution e K f) y=d5PeriodicConvolution e K (deriv f) y := by
  let F:=fun q:ℝ×ℝ=>K q.2*f (q.1-e*q.2)
  have hF:ContDiff ℝ ∞ F:=
    (hK.comp contDiff_snd).mul (hf.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd)))
  let D := d5PartialIntegralDeriv F
  have hD : ContDiffOn ℝ ∞ D ((Set.univ:Set ℝ)×ˢ(Set.univ:Set ℝ)) :=
    d5PartialIntegralDeriv_smooth isOpen_univ isOpen_univ hF.contDiffOn
  have hi : IntervalIntegrable (fun t:ℝ=>D (y,t)) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht=>⟨Set.mem_univ _,Set.mem_univ _⟩)
  have hder := d5CompactParameter_hasFDerivAt (S:=(Set.univ:Set ℝ)) (A:=(Set.univ:Set ℝ))
    (a:=0) (b:=1) (by norm_num) isOpen_univ isOpen_univ (Set.subset_univ _) hF.contDiffOn
    (Set.mem_univ y)
  have h0:HasDerivAt (d5PeriodicConvolution e K f) ((e:ℂ)*(∫ t in (0:ℝ)..1,D (y,t)) 1) y:=
    hder.hasDerivAt.const_mul _
  rw [h0.deriv,d5PeriodicConvolution]
  have he := ((ContinuousLinearMap.apply ℝ ℂ (1:ℝ)).intervalIntegral_comp_comm hi).symm
  change (∫ t in (0:ℝ)..1,D (y,t)) 1=∫ t in (0:ℝ)..1,D (y,t) 1 at he
  rw [he]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have h1 : HasDerivAt (fun x:ℝ=>F (x,t)) (D (y,t) 1) y := by
    exact (((hF.differentiable (by simp) (y,t)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y t))).hasDerivAt
  have h2 : HasDerivAt (fun x:ℝ=>F (x,t)) (K t*deriv f (y-e*t)) y := by
    have hh:=((hf.differentiable (by simp) (y-e*t)).hasDerivAt.scomp y
        ((hasDerivAt_id y).sub_const (e*t))).const_mul (K t)
    simpa [F,Function.comp_def,Complex.real_smul] using hh
  exact h1.unique h2

private theorem d5IteratedDeriv_smooth {f:ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (m:ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero=>exact hf
  | succ m ih=>rw [iteratedDeriv_succ]; exact ContDiff.deriv' (n:=∞) (by simpa using ih)

private theorem d5PeriodicConvolution_derivN (e:ℝ) {K f:ℝ→ℂ}
    (hK:ContDiff ℝ ∞ K) (hf:ContDiff ℝ ∞ f) (m:ℕ) :
    iteratedDeriv m (d5PeriodicConvolution e K f)=
      d5PeriodicConvolution e K (iteratedDeriv m f) := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext y
    exact d5PeriodicConvolution_deriv e hK (d5IteratedDeriv_smooth hf m) y

private theorem d5PeriodicConvolution_periodic (e:ℝ) (K:ℝ→ℂ) {f:ℝ→ℂ}
    (hf:Function.Periodic f 1) : Function.Periodic (d5PeriodicConvolution e K f) 1 := by
  intro y
  unfold d5PeriodicConvolution
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change K t*f (y+1-e*t)=K t*f (y-e*t)
  rw [show y+1-e*t=y-e*t+1 by ring,hf]

private theorem d5PeriodicConvolution_ode (e:ℝ) (he:e=1∨e= -1) (a c:ℂ)
    {K f:ℝ→ℂ} (hK:ContDiff ℝ ∞ K) (hf:ContDiff ℝ ∞ f)
    (hper:Function.Periodic f 1) (hKbd:K 0-K 1=1)
    (hKode:∀ t,deriv K t+(e:ℂ)*a*K t=c) (y:ℝ) :
    deriv (d5PeriodicConvolution e K f) y+a*d5PeriodicConvolution e K f y=
      f y+c*(∫ t in (0:ℝ)..1,f t) := by
  let v:=fun t:ℝ=>f (y-e*t)
  let v':=fun t:ℝ=>-(e:ℂ)*deriv f (y-e*t)
  have hvc:ContDiff ℝ ∞ v:=hf.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hv' (t:ℝ):HasDerivAt v (v' t) t := by
    have hh : HasDerivAt (fun t:ℝ=>y-e*t) (-e) t:=
      (hasDerivAt_const_mul (x:=t) e).const_sub y
    simpa [v,v',Function.comp_def,Complex.real_smul,mul_comm] using
      ((hf.differentiable (by simp) (y-e*t)).hasDerivAt.scomp t hh)
  have hvc':Continuous v':=continuous_const.mul ((hf.continuous_deriv (by simp)).comp
    (continuous_const.sub (continuous_const.mul continuous_id)))
  have hKc':Continuous (deriv K):=hK.continuous_deriv (by simp)
  have hIB:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hK.continuous.continuousOn hvc.continuous.continuousOn
    (fun t _=>(hK.differentiable (by simp) t).hasDerivAt) (fun t _=>hv' t)
    (hKc'.intervalIntegrable 0 1) (hvc'.intervalIntegrable 0 1)
  have hV0:v 0=f y:=by simp [v]
  have hV1:v 1=f y:=by
    rcases he with rfl|rfl
    · simpa [v] using (hper (y-1)).symm
    · simpa [v] using hper y
  have hIV:(∫ t in (0:ℝ)..1,v t)=∫ t in (0:ℝ)..1,f t := by
    rcases he with rfl|rfl
    · simp only [v,one_mul]
      rw [intervalIntegral.integral_comp_sub_left]
      simpa using hper.intervalIntegral_add_eq (y-1) 0
    · simp only [v,neg_one_mul,sub_neg_eq_add]
      simp only [add_comm y]
      rw [intervalIntegral.integral_comp_add_right]
      simpa [add_comm] using hper.intervalIntegral_add_eq y 0
  have hleft : (∫ t in (0:ℝ)..1,K t*v' t)=
      -((e:ℂ)*(∫ t in (0:ℝ)..1,K t*deriv f (y-e*t))) := by
    rw [←neg_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    simp [v']
    ring
  rw [hleft,hV0,hV1] at hIB
  have hsum : (∫ t in (0:ℝ)..1,deriv K t*v t)+
      a*((e:ℂ)*(∫ t in (0:ℝ)..1,K t*v t)) =
      c*(∫ t in (0:ℝ)..1,v t) := by
    rw [←mul_assoc,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro t ht
      change deriv K t*v t+a*(e:ℂ)*(K t*v t)=c*v t
      calc
        _=(deriv K t+(e:ℂ)*a*K t)*v t:=by ring
        _=_:=by rw [hKode]
    · exact (hKc'.mul hvc.continuous).intervalIntegrable 0 1
    · exact (continuous_const.mul (hK.continuous.mul hvc.continuous)).intervalIntegrable 0 1
  rw [d5PeriodicConvolution_deriv e hK hf,d5PeriodicConvolution,d5PeriodicConvolution]
  change _+a*((e:ℂ)*(∫ t in (0:ℝ)..1,K t*v t))=_
  have hbd := congrArg (fun z:ℂ=>z*f y) hKbd
  rw [sub_mul,one_mul] at hbd
  rw [hIV] at hsum
  linear_combination -hIB+hsum+hbd

end FlatPeriodicConvolution

section FlatModeKernels

open MeasureTheory intervalIntegral

private def d5FlatKernelIntegral (b:ℂ) (t:ℝ) : ℂ :=
  ∫ s in (0:ℝ)..t,Complex.exp (-b*(s:ℂ))

private theorem d5FlatKernelIntegral_compact (b:ℂ) (t:ℝ) :
    d5FlatKernelIntegral b t=(t:ℂ)*∫ s in (0:ℝ)..1,Complex.exp (-b*((s*t:ℝ):ℂ)) := by
  simpa only [d5FlatKernelIntegral,zero_mul,one_mul,Complex.real_smul] using
    (intervalIntegral.smul_integral_comp_mul_right
      (a:=0) (b:=1) (fun s:ℝ=>Complex.exp (-b*(s:ℂ))) t).symm

private theorem d5FlatKernelIntegral_deriv (b:ℂ) (t:ℝ) :
    HasDerivAt (d5FlatKernelIntegral b) (Complex.exp (-b*(t:ℂ))) t := by
  have hc : Continuous (fun s:ℝ=>Complex.exp (-b*(s:ℂ))):=by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem d5FlatKernelIntegral_identity (b:ℂ) (t:ℝ) :
    b*d5FlatKernelIntegral b t=1-Complex.exp (-b*(t:ℂ)) := by
  have hs (x:ℝ) : HasDerivAt (fun s:ℝ=>Complex.exp (-b*(s:ℂ)))
      (-b*Complex.exp (-b*(x:ℂ))) x:=by
    have hR:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 x:=by simpa [id] using (hasDerivAt_id x).ofReal_comp
    simpa only [mul_one,mul_comm] using (hR.const_mul (-b)).cexp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=t) (fun x _=>hs x)
    ((show Continuous (fun x:ℝ=>-b*Complex.exp (-b*(x:ℂ))) by fun_prop).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero] at h
  unfold d5FlatKernelIntegral
  linear_combination -h

private theorem d5FlatKernelIntegral_1_ne {b:ℂ} (hb:|b.im|<2*Real.pi) :
    d5FlatKernelIntegral b 1≠0 := by
  intro h
  by_cases hz:b=0
  · subst b
    simp [d5FlatKernelIntegral] at h
  have hh:=d5FlatKernelIntegral_identity b 1
  rw [h,mul_zero,Complex.ofReal_one,mul_one] at hh
  obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hh.symm).symm
  have hi : -b.im=(n:ℝ)*(2*Real.pi) := by
    have hh:=congrArg Complex.im hn
    simpa [Complex.mul_im,Complex.mul_re] using hh
  have hn0:n=0:=by
    by_contra hn0
    have hn1:1≤|(n:ℝ)|:=by
      rcases le_total 0 n with hpos|hneg
      · rw [abs_of_nonneg (by exact_mod_cast hpos)]
        exact_mod_cast (show 1≤n by omega)
      · rw [abs_of_nonpos (by exact_mod_cast hneg)]
        exact_mod_cast (show 1≤-n by omega)
    have hab:=congrArg abs hi
    rw [abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)] at hab
    nlinarith [mul_nonneg (show 0≤|(n:ℝ)|-1 by linarith) (show 0≤2*Real.pi by positivity)]
  exact hz (by simpa [hn0] using hn)

private def d5FlatZeroKernel (b:ℂ) (t:ℝ) : ℂ :=
  -d5FlatKernelIntegral b t/d5FlatKernelIntegral b 1

private theorem d5FlatZeroKernel_deriv (b:ℂ) (t:ℝ) :
    HasDerivAt (d5FlatZeroKernel b) (-Complex.exp (-b*(t:ℂ))/d5FlatKernelIntegral b 1) t :=
  (d5FlatKernelIntegral_deriv b t).neg.div_const _

private theorem d5FlatZeroKernel_end (b:ℂ) (hb:d5FlatKernelIntegral b 1≠0) :
    d5FlatZeroKernel b 0-d5FlatZeroKernel b 1=1 := by
  have h0:d5FlatKernelIntegral b 0=0:=by simp [d5FlatKernelIntegral]
  rw [d5FlatZeroKernel,d5FlatZeroKernel,h0,neg_zero,zero_div,neg_div,div_self hb]
  ring

private theorem d5FlatZeroKernel_ode (b:ℂ) (hb:d5FlatKernelIntegral b 1≠0) (t:ℝ) :
    deriv (d5FlatZeroKernel b) t+b*d5FlatZeroKernel b t= -1/d5FlatKernelIntegral b 1 := by
  rw [(d5FlatZeroKernel_deriv b t).deriv,d5FlatZeroKernel]
  have h:=d5FlatKernelIntegral_identity b t
  field_simp
  simp only [neg_mul] at h ⊢
  linear_combination -h

private def d5FlatNonzeroKernel (a:ℂ) (t:ℝ) : ℂ :=
  Complex.exp (-a*(t:ℂ))/(1-Complex.exp (-a))

private theorem d5FlatNonzeroKernel_denom {a:ℂ} (ha:0<a.re) :
    1-Complex.exp (-a)≠0 := by
  intro h
  have hh:‖Complex.exp (-a)‖=1:=by rw [←sub_eq_zero.mp h,norm_one]
  rw [Complex.norm_exp,Complex.neg_re] at hh
  have hl:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  linarith

private theorem d5FlatNonzeroKernel_deriv (a:ℂ) (t:ℝ) :
    HasDerivAt (d5FlatNonzeroKernel a) (-a*d5FlatNonzeroKernel a t) t := by
  have hR:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 t:=by simpa [id] using (hasDerivAt_id t).ofReal_comp
  have h:=((hR.const_mul (-a)).cexp).div_const (1-Complex.exp (-a))
  unfold d5FlatNonzeroKernel
  convert h using 1
  simp only [mul_one,mul_div_assoc]
  ring

private theorem d5FlatNonzeroKernel_end (a:ℂ) (ha:0<a.re) :
    d5FlatNonzeroKernel a 0-d5FlatNonzeroKernel a 1=1 := by
  simp only [d5FlatNonzeroKernel,Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.ofReal_one,mul_one]
  rw [←sub_div,div_self (d5FlatNonzeroKernel_denom ha)]

private theorem d5FlatNonzeroKernel_ode (a:ℂ) (t:ℝ) :
    deriv (d5FlatNonzeroKernel a) t+a*d5FlatNonzeroKernel a t=0 := by
  rw [(d5FlatNonzeroKernel_deriv a t).deriv]
  ring

private theorem d5FlatNonzeroKernel_bound {a:ℂ} {δ:ℝ} (hδ:0<δ) (ha:δ≤a.re)
    {t:ℝ} (ht:0≤t) :
    ‖d5FlatNonzeroKernel a t‖≤(1-Real.exp (-δ))⁻¹ := by
  have hden:0<1-Real.exp (-δ):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  have hD:1-Real.exp (-δ)≤‖1-Complex.exp (-a)‖ := by
    have h := norm_sub_norm_le (1:ℂ) (Complex.exp (-a))
    rw [norm_one,Complex.norm_exp,Complex.neg_re] at h
    have he:=Real.exp_le_exp.mpr (neg_le_neg ha)
    linarith
  have hN:‖Complex.exp (-a*(t:ℂ))‖≤1 := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  unfold d5FlatNonzeroKernel
  rw [norm_div,←one_div]
  exact (div_le_div_of_nonneg_right hN (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by norm_num) hden hD)

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private theorem d5FlatKernelIntegral_parameter {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q=>d5FlatKernelIntegral (b q.1) q.2) := by
  let H:=fun q:P×(ℝ×ℝ)=>Complex.exp (-b q.1*((q.2.2*q.2.1:ℝ):ℂ))
  let S:=U×ˢ(Set.univ:Set ℝ)×ˢ(Set.univ:Set ℝ)
  have hS:IsOpen S:=hU.prod (isOpen_univ.prod isOpen_univ)
  have hH:d5CRSmooth S H:=by
    apply d5CR_of_fibers hS
    · exact ((hb.1.comp contDiffOn_fst (fun q hq=>hq.1)).neg.mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.snd.mul contDiff_snd.fst)).contDiffOn)).cexp
    · intro q hq
      change DifferentiableAt ℂ (fun p:P=>Complex.exp (-b p*((q.2.2*q.2.1:ℝ):ℂ))) q.1
      exact (((hb.2 q.1 hq.1).differentiableAt (hU.mem_nhds hq.1)).neg.mul_const _).cexp
  have hI:=d5CompactParameter_vertical_holomorphic (a:=0) (b:=1) (by norm_num)
    hU isOpen_univ (Set.subset_univ _) hH
  have hT:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q:P×ℝ=>(q.2:ℂ)):=by
    apply d5CR_of_fibers (hU.prod isOpen_univ) ((Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn)
    intro q hq
    change DifferentiableAt ℂ (fun _:P=>(q.2:ℂ)) q.1
    exact differentiableAt_const _
  apply d5CR_congr (hU.prod isOpen_univ) (d5CR_mul (hU.prod isOpen_univ) hT hI)
  intro q hq
  exact (d5FlatKernelIntegral_compact (b q.1) q.2).symm

private theorem d5FlatKernelA_parameter {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) :
    d5CoeffSmooth U (fun p=>d5FlatKernelIntegral (b p) 1) := by
  have h:=d5FlatKernelIntegral_parameter hU hb
  refine ⟨h.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp=>⟨hp,Set.mem_univ _⟩),
    fun p hp=>(d5CR_parameter_differentiable (hU.prod isOpen_univ) h
      (show (p,(1:ℝ))∈U×ˢ(Set.univ:Set ℝ) from ⟨hp,Set.mem_univ _⟩)).differentiableWithinAt⟩

private theorem d5FlatZeroKernel_parameter {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hn:∀ p∈U,d5FlatKernelIntegral (b p) 1≠0) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q=>d5FlatZeroKernel (b q.1) q.2) := by
  have hA:=d5FlatKernelA_parameter hU hb
  have hAi:d5CoeffSmooth U (fun p=> (d5FlatKernelIntegral (b p) 1)⁻¹):=
    ⟨hA.1.inv hn,hA.2.inv hn⟩
  have hI:=d5FlatKernelIntegral_parameter hU hb
  have hN:=d5CR_neg (hU.prod isOpen_univ) hI
  simpa only [d5FlatZeroKernel,div_eq_mul_inv] using
    d5CR_mul (hU.prod isOpen_univ) hN
      (d5CR_parameter_scalar (V:=ℝ) hU hAi)

omit [FiniteDimensional ℝ P] in
private theorem d5FlatNonzeroKernel_parameter {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hn:∀ p∈U,0<(b p).re) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q=>d5FlatNonzeroKernel (b q.1) q.2) := by
  let A:=fun p:P=>1-Complex.exp (-(b p))
  have hA:d5CoeffSmooth U A:=⟨contDiffOn_const.sub hb.1.neg.cexp,
    (differentiableOn_const _).sub hb.2.neg.cexp⟩
  have hAn (p:P) (hp:p∈U):A p≠0:=d5FlatNonzeroKernel_denom (hn p hp)
  have hAi:d5CoeffSmooth U (fun p=> (A p)⁻¹):=⟨hA.1.inv hAn,hA.2.inv hAn⟩
  have hE:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q:P×ℝ=>Complex.exp (-b q.1*(q.2:ℂ))) := by
    apply d5CR_of_fibers (hU.prod isOpen_univ)
    · exact ((hb.1.comp contDiffOn_fst (fun q hq=>hq.1)).neg.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn).cexp
    · intro q hq
      change DifferentiableAt ℂ (fun p:P=>Complex.exp (-b p*(q.2:ℂ))) q.1
      exact (((hb.2 q.1 hq.1).differentiableAt (hU.mem_nhds hq.1)).neg.mul_const _).cexp
  exact d5CR_mul (hU.prod isOpen_univ) hE (d5CR_parameter_scalar (V:=ℝ) hU hAi)

end FlatModeKernels

section FlatParameterConvolution

open MeasureTheory intervalIntegral

private theorem d5PeriodicConvolution_mean (e:ℝ) {K f:ℝ→ℂ}
    (hK:Continuous K) (hf:Continuous f) (hper:Function.Periodic f 1) :
    (∫ y in (0:ℝ)..1,d5PeriodicConvolution e K f y)=
      (e:ℂ)*(∫ t in (0:ℝ)..1,K t)*(∫ y in (0:ℝ)..1,f y) := by
  let F:=fun y t:ℝ=>K t*f (y-e*t)
  have hF:Continuous (Function.uncurry F):=(hK.comp continuous_snd).mul
    (hf.comp (continuous_fst.sub (continuous_const.mul continuous_snd)))
  have hInt : IntegrableOn (Function.uncurry F) (uIoc 0 1×ˢuIoc 0 1) := by
    apply (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono (by rw [uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
      (by rw [uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
  simp only [d5PeriodicConvolution]
  rw [intervalIntegral.integral_const_mul]
  change (e:ℂ)*(∫ y in (0:ℝ)..1,∫ t in (0:ℝ)..1,F y t)=_
  rw [intervalIntegral_intervalIntegral_swap hInt,mul_assoc]
  congr 1
  rw [←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t ht
  change (∫ y in (0:ℝ)..1,K t*f (y-e*t))=K t*(∫ y in (0:ℝ)..1,f y)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right]
  congr 1
  simpa [sub_eq_add_neg,add_comm] using hper.intervalIntegral_add_eq (-e*t) 0

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private theorem d5ParamPeriodicConvolution_cr {U:Set P} (hU:IsOpen U) (e:ℝ)
    {K f:P×ℝ→ℂ} (hK:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) K)
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q=>d5PeriodicConvolution e
      (fun t=>K (q.1,t)) (fun y=>f (q.1,y)) q.2) := by
  let S:=U×ˢ(Set.univ:Set ℝ)×ˢ(Set.univ:Set ℝ)
  let H:=fun q:P×(ℝ×ℝ)=>K (q.1,q.2.2)*f (q.1,q.2.1-e*q.2.2)
  have hS:IsOpen S:=hU.prod (isOpen_univ.prod isOpen_univ)
  have hH:d5CRSmooth S H:=by
    apply d5CR_of_fibers hS
    · exact (hK.1.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
        (fun q hq=>⟨hq.1,Set.mem_univ _⟩)).mul
        (hf.1.comp (contDiff_fst.prodMk (contDiff_snd.fst.sub (contDiff_const.mul contDiff_snd.snd))).contDiffOn
          (fun q hq=>⟨hq.1,Set.mem_univ _⟩))
    · intro q hq
      exact (d5CR_parameter_differentiable (hU.prod isOpen_univ) hK
        (show (q.1,q.2.2)∈U×ˢ(Set.univ:Set ℝ) from ⟨hq.1,Set.mem_univ _⟩)).mul
        (d5CR_parameter_differentiable (hU.prod isOpen_univ) hf
          (show (q.1,q.2.1-e*q.2.2)∈U×ˢ(Set.univ:Set ℝ) from ⟨hq.1,Set.mem_univ _⟩))
  have hI:=d5CompactParameter_vertical_holomorphic (a:=0) (b:=1) (by norm_num)
    hU isOpen_univ (Set.subset_univ _) hH
  exact d5CR_mul (hU.prod isOpen_univ) (d5CR_const _ _) hI

private def d5FlatMean (f:P×ℝ→ℂ) (p:P) : ℂ :=∫ y in (0:ℝ)..1,f (p,y)

private theorem d5FlatMean_coeff {U:Set P} (hU:IsOpen U) {f:P×ℝ→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) f) :
    d5CoeffSmooth U (d5FlatMean f) :=
  d5CompactParameter_holomorphic (a:=0) (b:=1) (by norm_num) hU isOpen_univ (Set.subset_univ _) hf

private def d5FlatCenteredInput (f:ℤ→P×ℝ→ℂ) (k:ℤ) (q:P×ℝ) : ℂ :=
  if k=0 then f 0 q-d5FlatMean (f 0) q.1 else f k q

private theorem d5FlatCenteredInput_class {U:Set P} (hU:IsOpen U)
    {f:ℤ→P×ℝ→ℂ} (hf:d5IndexedSchwartzClass U f) :
    d5IndexedSchwartzClass U (d5FlatCenteredInput f) := by
  have hM:=d5FlatMean_coeff hU (hf.1 0)
  refine ⟨fun k=>?_,?_⟩
  · by_cases hk:k=0
    · subst k
      rw [show d5FlatCenteredInput f 0=(fun q=>f 0 q-d5FlatMean (f 0) q.1) from
        funext fun q=>by simp [d5FlatCenteredInput]]
      simpa only [sub_eq_add_neg] using
        d5CR_add (hU.prod isOpen_univ) (hf.1 0)
          (d5CR_neg (hU.prod isOpen_univ) (d5CR_parameter_scalar (V:=ℝ) hU hM))
    · rw [show d5FlatCenteredInput f k=f k from funext fun q=>by simp [d5FlatCenteredInput,hk]]
      exact hf.1 k
  intro m L hL hLU n
  obtain ⟨C,hC,h⟩:=hf.2 m L hL hLU n
  obtain ⟨C0,hC0,h0⟩:=hf.2 0 L hL hLU 0
  refine ⟨C+C0,by positivity,fun k p hp y=>?_⟩
  have hpk:=hLU hp
  by_cases hk:k=0
  · subst k
    change (1+|((0:ℤ):ℝ)|)^n*‖iteratedDeriv m (fun y=>d5FlatCenteredInput f 0 (p,y)) y‖≤_
    simp only [d5FlatCenteredInput,ite_true,Int.cast_zero,abs_zero,add_zero,one_pow,one_mul]
    by_cases hm:m=0
    · subst m
      simp only [iteratedDeriv_zero]
      have hh : ‖d5FlatMean (f 0) p‖≤C0:=by
        unfold d5FlatMean
        have hbound (x:ℝ) (hx:x∈uIoc 0 1):‖f 0 (p,x)‖≤C0:=by
          simpa only [pow_zero,one_mul,iteratedDeriv_zero] using h0 0 p hp x
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have he : ‖f 0 (p,y)‖≤C:=by simpa using h 0 p hp y
      exact (norm_sub_le _ _).trans (add_le_add he hh)
    · rw [iteratedDeriv_fun_sub ((d5CR_slice_smooth (hf.1 0) hpk).contDiffAt.of_le (by simp))
        contDiffAt_const]
      simp only [iteratedDeriv_const,ite_eq_right hm,sub_zero]
      have he:=h 0 p hp y
      simp only [Int.cast_zero,abs_zero,add_zero,one_pow,one_mul] at he
      exact he.trans (le_add_of_nonneg_right hC0)
  · change (1+|(k:ℝ)|)^n*‖iteratedDeriv m (fun y=>d5FlatCenteredInput f k (p,y)) y‖≤_
    simp only [d5FlatCenteredInput,ite_eq_right hk]
    exact (h k p hp y).trans (le_add_of_nonneg_right hC0)

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatCenteredInput_meanZero {U:Set P}
    {f:ℤ→P×ℝ→ℂ} (hf:d5IndexedSchwartzClass U f) {p:P} (hp:p∈U) :
    d5FlatMean (d5FlatCenteredInput f 0) p=0 := by
  unfold d5FlatMean
  simp only [d5FlatCenteredInput,ite_true]
  rw [intervalIntegral.integral_sub ((d5CR_slice_smooth (hf.1 0) hp).continuous.intervalIntegrable _ _)
    (intervalIntegrable_const)]
  simp [d5FlatMean]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatCenteredInput_periodic {U:Set P} {f:ℤ→P×ℝ→ℂ}
    (hf:∀ k,∀ p∈U,Function.Periodic (fun y=>f k (p,y)) 1) :
    ∀ k,∀ p∈U,Function.Periodic (fun y=>d5FlatCenteredInput f k (p,y)) 1 := by
  intro k p hp y
  by_cases hk:k=0
  · subst k
    simp only [d5FlatCenteredInput,ite_true,hf 0 p hp y]
  · simp only [d5FlatCenteredInput,ite_eq_right hk,hf k p hp y]

end FlatParameterConvolution

section FlatModeOperator

open MeasureTheory intervalIntegral

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private def d5FlatModeSign (k:ℤ) : ℝ := if 0≤k then 1 else -1

private theorem d5FlatModeSign_eq (k:ℤ) : d5FlatModeSign k=1∨d5FlatModeSign k= -1 := by
  unfold d5FlatModeSign
  split_ifs <;> simp

private def d5FlatModeFrequency (b:ℂ) (k:ℤ) : ℂ := 2*(Real.pi:ℂ)*(k:ℂ)+b

private theorem d5FlatModeFrequency_re {b:ℂ} (hb:|b.re|<3*Real.pi/2) {k:ℤ} (hk:k≠0) :
    Real.pi/2≤((d5FlatModeSign k:ℂ)*d5FlatModeFrequency b k).re := by
  have hp:=Real.pi_pos
  have hbr:=abs_lt.mp hb
  by_cases h:0≤k
  · have h1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
    simp [d5FlatModeSign,h,d5FlatModeFrequency,Complex.mul_re,Complex.mul_im]
    nlinarith [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) Real.pi_pos.le]
  · have h1:(k:ℝ)≤ -1:=by exact_mod_cast (show k≤ -1 by omega)
    simp [d5FlatModeSign,h,d5FlatModeFrequency,Complex.mul_re,Complex.mul_im]
    nlinarith [mul_nonneg (show 0≤ -(k:ℝ)-1 by linarith) Real.pi_pos.le]

private def d5FlatModeKernel (b:P→ℂ) (k:ℤ) (q:P×ℝ) : ℂ :=
  if k=0 then d5FlatZeroKernel (b q.1) q.2 else
    d5FlatNonzeroKernel ((d5FlatModeSign k:ℂ)*d5FlatModeFrequency (b q.1) k) q.2

private theorem d5FlatModeKernel_cr {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hbre:∀ p∈U,|(b p).re|<3*Real.pi/2)
    (hbim:∀ p∈U,|(b p).im|<2*Real.pi) (k:ℤ) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (d5FlatModeKernel b k) := by
  by_cases hk:k=0
  · rw [show d5FlatModeKernel b k=(fun q=>d5FlatZeroKernel (b q.1) q.2) from
      funext fun q=>by simp [d5FlatModeKernel,hk]]
    exact d5FlatZeroKernel_parameter hU hb (fun p hp=>d5FlatKernelIntegral_1_ne (hbim p hp))
  · let A:=fun p:P=>(d5FlatModeSign k:ℂ)*d5FlatModeFrequency (b p) k
    have hA:d5CoeffSmooth U A:=⟨contDiffOn_const.mul (contDiffOn_const.add hb.1),
      (differentiableOn_const _).mul ((differentiableOn_const _).add hb.2)⟩
    have ha (p:P) (hp:p∈U):0<(A p).re :=
      (by positivity : 0<Real.pi/2).trans_le (d5FlatModeFrequency_re (hbre p hp) hk)
    rw [show d5FlatModeKernel b k=(fun q=>d5FlatNonzeroKernel (A q.1) q.2) from
      funext fun q=>by simp [d5FlatModeKernel,hk,A]]
    exact d5FlatNonzeroKernel_parameter hU hA ha

private theorem d5FlatModeKernel_uniform {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hbre:∀ p∈U,|(b p).re|<3*Real.pi/2)
    (hbim:∀ p∈U,|(b p).im|<2*Real.pi) {L:Set P} (hL:IsCompact L) (hLU:L⊆U) :
    ∃ C:ℝ,0≤C ∧ ∀ k:ℤ,∀ p∈L,∀ t∈Set.Icc (0:ℝ) 1,‖d5FlatModeKernel b k (p,t)‖≤C := by
  have h0:=d5FlatModeKernel_cr hU hb hbre hbim 0
  have hK:IsCompact (L×ˢSet.Icc (0:ℝ) 1):=hL.prod isCompact_Icc
  have hKU:L×ˢSet.Icc (0:ℝ) 1⊆U×ˢ(Set.univ:Set ℝ):=fun q hq=>⟨hLU hq.1,Set.mem_univ _⟩
  obtain ⟨C,hC⟩:=(hK.image_of_continuousOn (h0.1.continuousOn.mono hKU)).isBounded.exists_norm_le
  let D:ℝ:=(1-Real.exp (-(Real.pi/2)))⁻¹
  refine ⟨max (max C D) 0,le_max_right _ _,fun k p hp t ht=>?_⟩
  by_cases hk:k=0
  · subst k
    exact (hC _ ⟨(p,t),⟨hp,ht⟩,rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hB:=d5FlatNonzeroKernel_bound (δ:=Real.pi/2) (by positivity)
      (d5FlatModeFrequency_re (hbre p (hLU hp)) hk) ht.1
    simp only [d5FlatModeKernel,ite_eq_right hk]
    exact hB.trans ((le_max_right C D).trans (le_max_left _ _))

private def d5FlatModeSolution (b:P→ℂ) (f:ℤ→P×ℝ→ℂ) (k:ℤ) (q:P×ℝ) : ℂ :=
  d5PeriodicConvolution (d5FlatModeSign k) (fun t=>d5FlatModeKernel b k (q.1,t))
    (fun y=>d5FlatCenteredInput f k (q.1,y)) q.2

private theorem d5FlatModeSolution_class {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hbre:∀ p∈U,|(b p).re|<3*Real.pi/2)
    (hbim:∀ p∈U,|(b p).im|<2*Real.pi)
    {f:ℤ→P×ℝ→ℂ} (hf:d5IndexedSchwartzClass U f) :
    d5IndexedSchwartzClass U (d5FlatModeSolution b f) := by
  have hc:=d5FlatCenteredInput_class hU hf
  have hK (k:ℤ):d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (d5FlatModeKernel b k):=
    d5FlatModeKernel_cr hU hb hbre hbim k
  refine ⟨fun k=>d5ParamPeriodicConvolution_cr hU _ (hK k) (hc.1 k),?_⟩
  intro m L hL hLU n
  obtain ⟨C,hC,h⟩:=hc.2 m L hL hLU n
  obtain ⟨D,hD,hDbd⟩:=d5FlatModeKernel_uniform hU hb hbre hbim hL hLU
  refine ⟨D*C,by positivity,fun k p hp y=>?_⟩
  let e:=d5FlatModeSign k
  let K:=fun t:ℝ=>d5FlatModeKernel b k (p,t)
  let g:=fun t:ℝ=>d5FlatCenteredInput f k (p,t)
  change (1+|(k:ℝ)|)^n*‖iteratedDeriv m (d5PeriodicConvolution e K g) y‖≤_
  rw [d5PeriodicConvolution_derivN e (d5CR_slice_smooth (hK k) (hLU hp))
    (d5CR_slice_smooth (hc.1 k) (hLU hp)) m]
  have he:‖(e:ℂ)‖=1:=by rcases d5FlatModeSign_eq k with h|h <;> simp [e,h]
  unfold d5PeriodicConvolution
  rw [norm_mul,he,one_mul]
  have hW:0<(1+|(k:ℝ)|)^n:=by positivity
  have hbound (t:ℝ) (ht:t∈uIoc 0 1):‖K t*iteratedDeriv m g (y-e*t)‖≤D*C/(1+|(k:ℝ)|)^n:=by
    rw [uIoc_of_le zero_le_one] at ht
    have h1:=hDbd k p hp t ⟨ht.1.le,ht.2⟩
    have h2:‖iteratedDeriv m g (y-e*t)‖≤C/(1+|(k:ℝ)|)^n:=
      (le_div_iff₀ hW).mpr (by simpa only [mul_comm] using h k p hp (y-e*t))
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul h1 h2 (norm_nonneg _) hD
  have hest := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have he' : ‖∫ t in (0:ℝ)..1,K t*iteratedDeriv m g (y-e*t)‖≤D*C/(1+|(k:ℝ)|)^n:=by
    simpa using hest
  simpa only [mul_comm] using (le_div_iff₀ hW).mp he'

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatModeSolution_periodic {U:Set P} {b:P→ℂ}
    {f:ℤ→P×ℝ→ℂ} (hf:∀ k,∀ p∈U,Function.Periodic (fun y=>f k (p,y)) 1)
    (k:ℤ) {p:P} (hp:p∈U) : Function.Periodic (fun y=>d5FlatModeSolution b f k (p,y)) 1 := by
  change Function.Periodic (d5PeriodicConvolution (d5FlatModeSign k)
    (fun t=>d5FlatModeKernel b k (p,t)) (fun y=>d5FlatCenteredInput f k (p,y))) 1
  exact d5PeriodicConvolution_periodic _ _ (d5FlatCenteredInput_periodic hf k p hp)

private theorem d5FlatModeSolution_ode {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hbre:∀ p∈U,|(b p).re|<3*Real.pi/2)
    (hbim:∀ p∈U,|(b p).im|<2*Real.pi)
    {f:ℤ→P×ℝ→ℂ} (hf:d5IndexedSchwartzClass U f)
    (hper:∀ k,∀ p∈U,Function.Periodic (fun y=>f k (p,y)) 1)
    (k:ℤ) {p:P} (hp:p∈U) (y:ℝ) :
    deriv (fun y=>d5FlatModeSolution b f k (p,y)) y+
      d5FlatModeFrequency (b p) k*d5FlatModeSolution b f k (p,y)=
      d5FlatCenteredInput f k (p,y) := by
  have hK:=d5CR_slice_smooth (d5FlatModeKernel_cr hU hb hbre hbim k) hp
  have hg:=d5CR_slice_smooth ((d5FlatCenteredInput_class hU hf).1 k) hp
  have hgper:=d5FlatCenteredInput_periodic hper k p hp
  by_cases hk:k=0
  · subst k
    have hn:=d5FlatKernelIntegral_1_ne (hbim p hp)
    have hbd := d5FlatZeroKernel_end (b p) hn
    have he : d5FlatModeSign 0=1:=by simp [d5FlatModeSign]
    have hF : d5FlatModeFrequency (b p) 0=b p:=by simp [d5FlatModeFrequency]
    have hKernel :(fun t:ℝ=>d5FlatModeKernel b 0 (p,t))=d5FlatZeroKernel (b p):=by
      funext t; simp [d5FlatModeKernel]
    have hSol : (fun y=>d5FlatModeSolution b f 0 (p,y))=
      d5PeriodicConvolution 1 (d5FlatZeroKernel (b p)) (fun y=>d5FlatCenteredInput f 0 (p,y)):=by
      funext y; rw [d5FlatModeSolution,he,hKernel]
    rw [hF,hSol]
    change _+b p*d5PeriodicConvolution 1 (d5FlatZeroKernel (b p)) (fun y=>d5FlatCenteredInput f 0 (p,y)) y=_
    rw [hKernel] at hK
    have hODE:=d5PeriodicConvolution_ode 1 (Or.inl rfl) (b p) (-1/d5FlatKernelIntegral (b p) 1)
      hK hg hgper hbd (fun t=>by simpa only [Complex.ofReal_one,one_mul] using d5FlatZeroKernel_ode (b p) hn t) y
    rw [show (∫ t in (0:ℝ)..1,d5FlatCenteredInput f 0 (p,t))=0 from d5FlatCenteredInput_meanZero hf hp,
      mul_zero,add_zero] at hODE
    exact hODE
  · let e:=d5FlatModeSign k
    let a:=d5FlatModeFrequency (b p) k
    have ha:0<((e:ℂ)*a).re:=(by positivity : 0<Real.pi/2).trans_le
      (d5FlatModeFrequency_re (hbre p hp) hk)
    have hKernel:(fun t:ℝ=>d5FlatModeKernel b k (p,t))=d5FlatNonzeroKernel ((e:ℂ)*a):=by
      funext t; simp [d5FlatModeKernel,hk,e,a]
    rw [hKernel] at hK
    have hSol:(fun y=>d5FlatModeSolution b f k (p,y))=
      d5PeriodicConvolution e (d5FlatNonzeroKernel ((e:ℂ)*a)) (fun y=>d5FlatCenteredInput f k (p,y)):=by
      funext y; rw [d5FlatModeSolution,hKernel]
    rw [hSol,congrFun hSol y]
    change _+a*d5PeriodicConvolution e (d5FlatNonzeroKernel ((e:ℂ)*a)) (fun y=>d5FlatCenteredInput f k (p,y)) y=_
    simpa only [zero_mul,add_zero] using
      d5PeriodicConvolution_ode e (d5FlatModeSign_eq k) a 0 hK hg hgper
        (d5FlatNonzeroKernel_end ((e:ℂ)*a) ha) (d5FlatNonzeroKernel_ode ((e:ℂ)*a)) y

private theorem d5FlatModeSolution_meanZero {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hbre:∀ p∈U,|(b p).re|<3*Real.pi/2)
    (hbim:∀ p∈U,|(b p).im|<2*Real.pi)
    {f:ℤ→P×ℝ→ℂ} (hf:d5IndexedSchwartzClass U f)
    (hper:∀ k,∀ p∈U,Function.Periodic (fun y=>f k (p,y)) 1)
    {p:P} (hp:p∈U) : d5FlatMean (d5FlatModeSolution b f 0) p=0 := by
  unfold d5FlatMean d5FlatModeSolution
  rw [d5PeriodicConvolution_mean _
    (d5CR_slice_smooth (d5FlatModeKernel_cr hU hb hbre hbim 0) hp).continuous
    (d5CR_slice_smooth ((d5FlatCenteredInput_class hU hf).1 0) hp).continuous
    (d5FlatCenteredInput_periodic hper 0 p hp)]
  rw [show (∫ y in (0:ℝ)..1,d5FlatCenteredInput f 0 (p,y))=0 from d5FlatCenteredInput_meanZero hf hp,
    mul_zero]

end FlatModeOperator

section FlatFourierSynthesisTerms
variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private def d5FlatTerm (g:ℤ→P×ℝ→ℂ) (a b:ℕ) (k:ℤ)
    (q:P×(ℝ×ℝ)) : ℂ :=
  d5SeriesOmega 1 0 k^a*d5AxisPhase (-k) q.2.1*
    d5VertIter b (g k) (q.1,q.2.2)

omit [FiniteDimensional ℝ P] in
private theorem d5FlatTerm_cr {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ) (k:ℤ) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5FlatTerm g a b k) := by
  have hG:=d5VertIter_cr hU (hg.1 k) b
  have hph : ContDiff ℝ ∞ (d5AxisPhase (-k)) := by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  let S:=U×ˢ(Set.univ:Set (ℝ×ℝ))
  have hS:IsOpen S := hU.prod isOpen_univ
  have hF : d5CRSmooth S (fun q:P×(ℝ×ℝ)=>d5VertIter b (g k) (q.1,q.2.2)) := by
    apply d5CR_of_fibers hS
    · exact hG.1.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
        (fun q hq=>⟨hq.1,Set.mem_univ _⟩)
    · intro q hq
      exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hG
        (show (q.1,q.2.2)∈U×ˢ(Set.univ:Set ℝ) from ⟨hq.1,Set.mem_univ _⟩)
  have hP : d5CRSmooth S (fun q:P×(ℝ×ℝ)=>d5SeriesOmega 1 0 k^a*d5AxisPhase (-k) q.2.1) := by
    apply d5CR_of_fibers hS
    · exact (contDiff_const.mul (hph.comp contDiff_snd.fst)).contDiffOn
    · intro q hq
      change DifferentiableAt ℂ (fun _:P=>d5SeriesOmega 1 0 k^a*d5AxisPhase (-k) q.2.1) q.1
      exact differentiableAt_const _
  exact d5CR_mul hS hP hF

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
/-- Each true mixed direction differentiates the actual Fourier orbit
into exactly the two differentiated vertical orbits and the parameter
derivative of its Schwartz data. -/
private theorem d5FlatTerm_direction {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ) (k:ℤ)
    (q v:P×(ℝ×ℝ)) (hq:q.1∈U) :
    d5Directional v (d5FlatTerm g a b k) q=
      (v.2.1:ℂ)*d5FlatTerm g (a+1) b k q+
      (v.2.2:ℂ)*d5FlatTerm g a (b+1) k q+
      d5FlatTerm (fun k=>d5Directional (v.1,0) (g k)) a b k q := by
  let X:(P×(ℝ×ℝ))→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P (ℝ×ℝ))
  let Y:(P×(ℝ×ℝ))→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P (ℝ×ℝ))
  let A:(P×(ℝ×ℝ))→L[ℝ](P×ℝ):=(ContinuousLinearMap.fst ℝ P (ℝ×ℝ)).prod Y
  let q':P×ℝ:=(q.1,q.2.2)
  have hA:HasFDerivAt (fun z:P×(ℝ×ℝ)=>(z.1,z.2.2)) A q :=
    (ContinuousLinearMap.fst ℝ P (ℝ×ℝ)).hasFDerivAt.prodMk Y.hasFDerivAt
  have hG:=d5VertIter_cr hU (hg.1 k) b
  have hGD := ((hG.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (show q'∈U×ˢ(Set.univ:Set ℝ) from ⟨hq,Set.mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
  have h1 := (d5AxisPhase_deriv (-k) q.2.1).hasFDerivAt.comp q X.hasFDerivAt
  have h2 := hGD.comp q hA
  have h := (h1.mul h2).const_mul (d5SeriesOmega 1 0 k^a)
  have he : d5FlatTerm g a b k = fun z=>d5SeriesOmega 1 0 k^a*
      (d5AxisPhase (-k) (X z)*d5VertIter b (g k) (z.1,z.2.2)) := by
    funext z
    simp [d5FlatTerm,X,mul_assoc]
  have hh := h.fderiv
  change fderiv ℝ (fun z=>d5SeriesOmega 1 0 k^a*
    (d5AxisPhase (-k) (X z)*d5VertIter b (g k) (z.1,z.2.2))) q=_ at hh
  unfold d5Directional
  rw [he,hh]
  simp only [d5FlatTerm,_root_.smul_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,smul_eq_mul,X,Y,A,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',ContinuousLinearMap.prod_apply,
    Function.comp_apply]
  have hsplit : fderiv ℝ (d5VertIter b (g k)) q' (v.1,v.2.2) =
      fderiv ℝ (d5VertIter b (g k)) q' (v.1,0)+
        (v.2.2:ℂ)*fderiv ℝ (d5VertIter b (g k)) q' (0,1) := by
    rw [show (v.1,v.2.2)=((v.1,0):P×ℝ)+v.2.2 • ((0,1):P×ℝ) by simp,
      map_add,map_smul,Complex.real_smul]
  have hcomm := d5VertIter_comm hU (hg.1 k) b (v.1,0)
    (show q'∈U×ˢ(Set.univ:Set ℝ) from ⟨hq,Set.mem_univ _⟩)
  change d5VertIter b (d5Directional (v.1,0) (g k)) q'=
    fderiv ℝ (d5VertIter b (g k)) q' (v.1,0) at hcomm
  change _= (v.2.1:ℂ)*_+ (v.2.2:ℂ)*(d5SeriesOmega 1 0 k^a*
    d5AxisPhase (-k) q.2.1*d5VertIter (b+1) (g k) q')+
    d5SeriesOmega 1 0 k^a*d5AxisPhase (-k) q.2.1*d5VertIter b (d5Directional (v.1,0) (g k)) q'
  rw [hcomm]
  change _=_+_*(d5SeriesOmega 1 0 k^a*d5AxisPhase (-k) q.2.1*
    fderiv ℝ (d5VertIter b (g k)) q' (0,1))+_
  rw [hsplit]
  simp only [d5SeriesOmega,pow_succ,Int.cast_neg,neg_mul,mul_one,zero_add]
  ring

end FlatFourierSynthesisTerms

section FlatFourierSynthesisBounds

variable {P I:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatTerm_compactBound {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ)
    (L:Set (P×(ℝ×ℝ))) (hL:IsCompact L) (hLU:L⊆U×ˢ(Set.univ:Set (ℝ×ℝ))) :
    ∃ C:ℤ→ℝ,Summable C ∧ ∀ k,∀ q∈L,‖d5FlatTerm g a b k q‖≤C k := by
  let Lp : Set P:=Prod.fst '' L
  have hp:IsCompact Lp:=hL.image continuous_fst
  have hpU:Lp⊆U:=by
    rintro _ ⟨q,hq,rfl⟩
    exact (hLU hq).1
  obtain ⟨C,hC,h⟩:=hg.2 b Lp hp hpU (a+2)
  refine ⟨fun k=>(2*Real.pi)^a*C*((1+|(k:ℝ)|)^2)⁻¹,
    d5InvQuadratic_summable.mul_left _,fun k q hq=>?_⟩
  have hO:‖d5SeriesOmega 1 0 k‖=2*Real.pi*|(k:ℝ)|:=by
    rw [d5SeriesOmega]
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hO' : ‖d5SeriesOmega 1 0 k‖≤2*Real.pi*(1+|(k:ℝ)|):=by
    rw [hO]
    gcongr
    linarith
  have hpow:=pow_le_pow_left₀ (norm_nonneg _) hO' a
  have hq' : q.1∈Lp:=⟨q,hq,rfl⟩
  have hG:=h k q.1 hq' q.2.2
  have hG' : (1+|(k:ℝ)|)^(a+2)*‖d5VertIter b (g k) (q.1,q.2.2)‖≤C:=by
    rw [d5VertIter_eq hU (hg.1 k) b (hpU hq')]
    exact hG
  change ‖d5FlatTerm g a b k q‖≤(2*Real.pi)^a*C*((1+|(k:ℝ)|)^2)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  simp only [d5FlatTerm,norm_mul,norm_pow,d5AxisPhase_norm,mul_one]
  calc
    _≤ ((2*Real.pi*(1+|(k:ℝ)|))^a*‖d5VertIter b (g k) (q.1,q.2.2)‖)*
      (1+|(k:ℝ)|)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (by positivity)
    _ = (2*Real.pi)^a*((1+|(k:ℝ)|)^(a+2)*‖d5VertIter b (g k) (q.1,q.2.2)‖) := by
      rw [mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG' (by positivity)

private theorem d5FlatTerm_iterBound {U:Set P} (hU:IsOpen U)
    (B:I→P×(ℝ×ℝ)) (l:List I) {K:Set (P×(ℝ×ℝ))} (hK:IsCompact K)
    (hKU:K⊆U×ˢ(Set.univ:Set (ℝ×ℝ))) {g:ℤ→P×ℝ→ℂ}
    (hg:d5IndexedSchwartzClass U g) (a b:ℕ) :
    d5DirectionalBound B l K (d5FlatTerm g a b) := by
  induction l generalizing g a b with
  | nil => exact d5FlatTerm_compactBound hU hg a b K hK hKU
  | cons i l ih =>
    let S:=U×ˢ(Set.univ:Set (ℝ×ℝ))
    have hS:IsOpen S:=hU.prod isOpen_univ
    let G:=fun k=>d5Directional ((B i).1,0) (g k)
    have hG:d5IndexedSchwartzClass U G:=d5IndexedSchwartz_parameterD hU hg _
    let X:=d5FlatTerm g (a+1) b
    let Y:=d5FlatTerm g a (b+1)
    let Z:=d5FlatTerm G a b
    have hX (k:ℤ):ContDiffOn ℝ ∞ (X k) S:=(d5FlatTerm_cr hU hg (a+1) b k).1
    have hY (k:ℤ):ContDiffOn ℝ ∞ (Y k) S:=(d5FlatTerm_cr hU hg a (b+1) k).1
    have hZ (k:ℤ):ContDiffOn ℝ ∞ (Z k) S:=(d5FlatTerm_cr hU hG a b k).1
    have h1:=d5DirectionalBound_mul B l hS hKU ((B i).2.1:ℂ) hX (ih hg (a+1) b)
    have h2:=d5DirectionalBound_mul B l hS hKU ((B i).2.2:ℂ) hY (ih hg a (b+1))
    have h3:=ih hG a b
    have hXY:=d5DirectionalBound_add B l hS hKU
      (fun k=>contDiffOn_const.mul (hX k)) (fun k=>contDiffOn_const.mul (hY k)) h1 h2
    have hXYZ:=d5DirectionalBound_add B l hS hKU
      (fun k=>(contDiffOn_const.mul (hX k)).add (contDiffOn_const.mul (hY k))) hZ hXY h3
    change d5DirectionalBound B l K (fun k=>d5Directional (B i) (d5FlatTerm g a b k))
    apply d5DirectionalBound_congr B l hS hKU _ hXYZ
    intro k q hq
    exact d5FlatTerm_direction hU hg a b k q (B i) hq.1

private theorem d5FlatTerm_seriesOK {U:Set P} (hU:IsOpen U)
    (B:I→P×(ℝ×ℝ)) {g:ℤ→P×ℝ→ℂ}
    (hg:d5IndexedSchwartzClass U g) (a b:ℕ) :
    d5DirectionalSeriesOK B (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5FlatTerm g a b) :=
  ⟨fun k=>(d5FlatTerm_cr hU hg a b k).1,
    fun l _K hK hKU=>d5FlatTerm_iterBound hU B l hK hKU hg a b⟩

private def d5FlatSynth (g:ℤ→P×ℝ→ℂ) (a b:ℕ) (q:P×(ℝ×ℝ)) : ℂ :=
  ∑' k:ℤ,d5FlatTerm g a b k q

private theorem d5FlatSynth_cr {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5FlatSynth g a b) := by
  let B:=Module.finBasis ℝ (P×(ℝ×ℝ))
  let S:=U×ˢ(Set.univ:Set (ℝ×ℝ))
  have hS:IsOpen S:=hU.prod isOpen_univ
  have hOK:=d5FlatTerm_seriesOK hU B hg a b
  refine ⟨d5DirectionalSeries_smooth B hS hOK,fun q hq v=>?_⟩
  have hD:=d5DirectionalSeries_rawFDeriv B hS hOK hq
  unfold d5FlatSynth
  rw [hD.2.fderiv]
  change (∑' k:ℤ,fderiv ℝ (d5FlatTerm g a b k) q) (Complex.I • v,0)=
    Complex.I*(∑' k:ℤ,fderiv ℝ (d5FlatTerm g a b k) q) (v,0)
  rw [show (∑' k:ℤ,fderiv ℝ (d5FlatTerm g a b k) q) (Complex.I • v,0)=
      ∑' k:ℤ,(fderiv ℝ (d5FlatTerm g a b k) q) (Complex.I • v,0) from
        (ContinuousLinearMap.apply ℝ ℂ (Complex.I • v,0)).map_tsum hD.1,
    show (∑' k:ℤ,fderiv ℝ (d5FlatTerm g a b k) q) (v,0)=
      ∑' k:ℤ,(fderiv ℝ (d5FlatTerm g a b k) q) (v,0) from
        (ContinuousLinearMap.apply ℝ ℂ (v,0)).map_tsum hD.1,←tsum_mul_left]
  apply tsum_congr
  intro k
  exact (d5FlatTerm_cr hU hg a b k).2 q hq v

end FlatFourierSynthesisBounds

section FlatFourierOperator

open MeasureTheory intervalIntegral

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatTerm_summable {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ)
    {q:P×(ℝ×ℝ)} (hq:q.1∈U) :
    Summable (fun k=>‖d5FlatTerm g a b k q‖) := by
  obtain ⟨C,hC,h⟩:=d5FlatTerm_compactBound hU hg a b {q} isCompact_singleton
    (Set.singleton_subset_iff.mpr ⟨hq,Set.mem_univ _⟩)
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>h k q (Set.mem_singleton _)) hC

omit [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5VertIter_zero (m:ℕ) : d5VertIter m (0:P×ℝ→ℂ)=0 := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    change d5Directional (0,1) (d5VertIter m (0:P×ℝ→ℂ))=_
    rw [ih]
    funext x
    simp [d5Directional]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatTerm_dirX {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ) (k:ℤ)
    {q:P×(ℝ×ℝ)} (hq:q.1∈U) :
    d5FamilyAxisD (1,0) (d5FlatTerm g a b k) q=d5FlatTerm g (a+1) b k q := by
  rw [d5FamilyAxisD,d5FlatTerm_direction hU hg a b k q (0,(1,0)) hq]
  have hZ : (fun k:ℤ=>d5Directional ((0:P),0) (g k))=fun _=>0:=by
    funext k x
    change fderiv ℝ (g k) x (0:P×ℝ)=0
    exact map_zero _
  rw [hZ]
  simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,add_zero]
  simp [d5FlatTerm,d5VertIter_zero]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatTerm_dirY {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ) (k:ℤ)
    {q:P×(ℝ×ℝ)} (hq:q.1∈U) :
    d5FamilyAxisD (0,1) (d5FlatTerm g a b k) q=d5FlatTerm g a (b+1) k q := by
  rw [d5FamilyAxisD,d5FlatTerm_direction hU hg a b k q (0,(0,1)) hq]
  have hZ : (fun k:ℤ=>d5Directional ((0:P),0) (g k))=fun _=>0:=by
    funext k x
    change fderiv ℝ (g k) x (0:P×ℝ)=0
    exact map_zero _
  rw [hZ]
  simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,zero_add]
  simp [d5FlatTerm,d5VertIter_zero]

private theorem d5FlatSynth_direction_sum {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ)
    {q:P×(ℝ×ℝ)} (hq:q.1∈U) (v:P×(ℝ×ℝ)) :
    d5Directional v (d5FlatSynth g a b) q=∑' k,d5Directional v (d5FlatTerm g a b k) q := by
  let B:=Module.finBasis ℝ (P×(ℝ×ℝ))
  have hD:=d5DirectionalSeries_rawFDeriv B (hU.prod isOpen_univ)
    (d5FlatTerm_seriesOK hU B hg a b) (show q∈U×ˢ(Set.univ:Set (ℝ×ℝ)) from ⟨hq,Set.mem_univ _⟩)
  unfold d5Directional d5FlatSynth
  rw [hD.2.fderiv]
  exact (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hD.1

private theorem d5FlatSynth_dx {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ) {p:P} (hp:p∈U) (q:ℝ×ℝ) :
    d5AxisDx (fun q=>d5FlatSynth g a b (p,q)) q=d5FlatSynth g (a+1) b (p,q) := by
  change fderiv ℝ (fun q=>d5FlatSynth g a b (p,q)) q (1,0)=_
  rw [←d5FamilyAxisD_slice hU (d5FlatSynth_cr hU hg a b) (1,0) hp]
  unfold d5FamilyAxisD
  rw [d5FlatSynth_direction_sum hU hg a b hp]
  apply tsum_congr
  intro k
  exact d5FlatTerm_dirX hU hg a b k hp

private theorem d5FlatSynth_dy {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) (a b:ℕ) {p:P} (hp:p∈U) (q:ℝ×ℝ) :
    d5AxisDy (fun q=>d5FlatSynth g a b (p,q)) q=d5FlatSynth g a (b+1) (p,q) := by
  change fderiv ℝ (fun q=>d5FlatSynth g a b (p,q)) q (0,1)=_
  rw [←d5FamilyAxisD_slice hU (d5FlatSynth_cr hU hg a b) (0,1) hp]
  unfold d5FamilyAxisD
  rw [d5FlatSynth_direction_sum hU hg a b hp]
  apply tsum_congr
  intro k
  exact d5FlatTerm_dirY hU hg a b k hp

omit [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatSynth_automorphy {U:Set P} {g:ℤ→P×ℝ→ℂ}
    (hper:∀ k,∀ p∈U,Function.Periodic (fun y=>g k (p,y)) 1) {p:P} (hp:p∈U) :
    d5AxisAutomorphy 0 (fun q=>d5FlatSynth g 0 0 (p,q)) := by
  have hphase (n:ℤ) (x:ℝ) : d5AxisPhase n (x+1)=d5AxisPhase n x := by
    unfold d5AxisPhase
    push_cast
    rw [mul_add,Complex.exp_add]
    change _*d5AxisPhase n 1=_
    rw [d5AxisPhase_one,mul_one]
  constructor
  · intro x y
    unfold d5FlatSynth
    apply tsum_congr
    intro k
    simp only [d5FlatTerm,pow_zero,one_mul,hphase]
  · intro x y
    change (∑' k:ℤ,d5FlatTerm g 0 0 k (p,(x,y+1)))=Complex.exp
      (-2*(Real.pi:ℂ)*Complex.I*((0:ℤ):ℂ)*(x:ℂ))*(∑' k:ℤ,d5FlatTerm g 0 0 k (p,(x,y)))
    simp only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
    apply tsum_congr
    intro k
    simp only [d5FlatTerm,pow_zero,one_mul,d5VertIter,hper k p hp y]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatSynth_coeff {U:Set P} (hU:IsOpen U)
    {g:ℤ→P×ℝ→ℂ} (hg:d5IndexedSchwartzClass U g) {p:P} (hp:p∈U)
    (n:ℤ) (y:ℝ) :
    d5AxisCoeff (fun q=>d5FlatSynth g 0 0 (p,q)) n y=g n (p,y) := by
  let F (k:ℤ) (x:ℝ) := (d5AxisPhase n x*d5AxisPhase (-k) x)*g k (p,y)
  let μ:=volume.restrict (Set.Ioc (0:ℝ) 1)
  have hfc (k:ℤ) : Continuous (F k) := by
    have hphase (j:ℤ) : Continuous (d5AxisPhase j) := by
      exact continuous_iff_continuousAt.mpr fun x=>(d5AxisPhase_deriv j x).continuousAt
    exact ((hphase _).mul (hphase _)).mul continuous_const
  have hfi (k:ℤ) : Integrable (F k) μ :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp ((hfc k).intervalIntegrable 0 1)
  have hn (k:ℤ) (x:ℝ) : ‖F k x‖=‖g k (p,y)‖ := by simp [F,d5AxisPhase_norm]
  have hsum : Summable (fun k:ℤ=>∫ x,‖F k x‖ ∂μ) := by
    have h:=d5FlatTerm_summable hU hg 0 0 (q:=(p,(0,y))) hp
    have hh (k:ℤ):(∫ x,‖F k x‖ ∂μ)=‖d5FlatTerm g 0 0 k (p,(0,y))‖:=by
      simp only [hn,d5FlatTerm,pow_zero,one_mul,d5VertIter,norm_mul,d5AxisPhase_norm]
      simp [μ]
    simpa only [hh] using h
  have hf (x:ℝ):d5AxisPhase n x*d5FlatSynth g 0 0 (p,(x,y))=∑' k:ℤ,F k x:=by
    unfold d5FlatSynth
    rw [←tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [F,d5FlatTerm,pow_zero,one_mul,d5VertIter,mul_assoc]
  unfold d5AxisCoeff
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ x,d5AxisPhase n x*d5FlatSynth g 0 0 (p,(x,y)) ∂μ)=_
  simp_rw [hf]
  rw [←integral_tsum_of_summable_integral_norm hfi hsum]
  rw [tsum_eq_single n]
  · change (∫ x in Set.Ioc (0:ℝ) 1,F n x)=_
    rw [←intervalIntegral.integral_of_le zero_le_one]
    unfold F
    rw [intervalIntegral.integral_mul_const,d5Phase_orthogonality]
    simp
  · intro k hk
    change (∫ x in Set.Ioc (0:ℝ) 1,F k x)=0
    rw [←intervalIntegral.integral_of_le zero_le_one]
    unfold F
    rw [intervalIntegral.integral_mul_const,d5Phase_orthogonality]
    simp [hk.symm]

end FlatFourierOperator

section FlatAxisContraction

open MeasureTheory intervalIntegral

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

private def d5FlatAxisProject (f:P×(ℝ×ℝ)→ℂ) (p:P) : ℂ:=
  d5FlatMean (d5ParamAxisCoeff f 0) p

private def d5FlatAxisSolve (b:P→ℂ) (f:P×(ℝ×ℝ)→ℂ) : P×(ℝ×ℝ)→ℂ :=
  d5FlatSynth (d5FlatModeSolution b (d5ParamAxisCoeff f)) 0 0

/-- The actual relative differential of a flat rectangle is contracted
to multiplication by the scalar holomorphic character on constants.
There is no singular inverse of the resonant zero mode. -/
private theorem d5FlatAxisSolve_exact {U:Set P} (hU:IsOpen U) {b:P→ℂ}
    (hb:d5CoeffSmooth U b) (hbre:∀ p∈U,|(b p).re|<3*Real.pi/2)
    (hbim:∀ p∈U,|(b p).im|<2*Real.pi)
    {f:P×(ℝ×ℝ)→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (ha:∀ p∈U,d5AxisAutomorphy 0 (fun q=>f (p,q))) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5FlatAxisSolve b f) ∧
      ∀ p∈U,d5AxisAutomorphy 0 (fun q=>d5FlatAxisSolve b f (p,q)) ∧
        (∀ q:ℝ×ℝ,d5AxisTwistedDolbeault 0 (b p) (fun q=>d5FlatAxisSolve b f (p,q)) q=
          f (p,q)-d5FlatAxisProject f p) ∧ d5FlatAxisProject (d5FlatAxisSolve b f) p=0 := by
  let F:=d5ParamAxisCoeff f
  have hF:d5IndexedSchwartzClass U F:=d5FlatInput_indexedSchwartz hU hf ha
  have hFper (k:ℤ) (p:P) (hp:p∈U):Function.Periodic (fun y=>F k (p,y)) 1:=
    d5FlatInput_periodic ha k p hp
  let g:=d5FlatModeSolution b F
  have hg:d5IndexedSchwartzClass U g:=d5FlatModeSolution_class hU hb hbre hbim hF
  have hgper (k:ℤ) (p:P) (hp:p∈U):Function.Periodic (fun y=>g k (p,y)) 1:=
    d5FlatModeSolution_periodic hFper k hp
  refine ⟨d5FlatSynth_cr hU hg 0 0,fun p hp=>⟨d5FlatSynth_automorphy hgper hp,?_,?_⟩⟩
  · intro q
    change d5AxisTwistedDolbeault 0 (b p) (fun q=>d5FlatSynth g 0 0 (p,q)) q=_
    rw [d5AxisTwistedDolbeault,d5AxisDolbeault,d5FlatSynth_dy hU hg 0 0 hp,
      d5FlatSynth_dx hU hg 0 0 hp]
    simp only [Int.cast_zero,mul_zero,zero_mul,add_zero]
    unfold d5FlatSynth
    have hY:Summable (fun k:ℤ=>d5FlatTerm g 0 1 k (p,q)):=
      (d5FlatTerm_summable hU hg 0 1 hp).of_norm
    have hX:Summable (fun k:ℤ=>d5FlatTerm g 1 0 k (p,q)):=
      (d5FlatTerm_summable hU hg 1 0 hp).of_norm
    have h0:Summable (fun k:ℤ=>d5FlatTerm g 0 0 k (p,q)):=
      (d5FlatTerm_summable hU hg 0 0 hp).of_norm
    rw [←tsum_mul_left,←tsum_mul_left,←Summable.tsum_sub hY (hX.mul_left Complex.I),
      ←Summable.tsum_add (hY.sub (hX.mul_left Complex.I)) (h0.mul_left (b p))]
    have hterm (k:ℤ):d5FlatTerm g 0 1 k (p,q)-Complex.I*d5FlatTerm g 1 0 k (p,q)+
        b p*d5FlatTerm g 0 0 k (p,q)=d5AxisPhase (-k) q.1*d5FlatCenteredInput F k (p,q.2) := by
      have hODE:=d5FlatModeSolution_ode hU hb hbre hbim hF hFper k hp q.2
      change deriv (fun y=>g k (p,y)) q.2+d5FlatModeFrequency (b p) k*g k (p,q.2)=_ at hODE
      rw [←hODE]
      simp only [d5FlatTerm,pow_zero,one_mul,pow_one,d5VertIter,
        d5Directional_vertical_eq hU (hg.1 k) hp,d5FlatModeFrequency,d5SeriesOmega,
        mul_one,zero_add]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp_rw [hterm]
    let A:=fun k:ℤ=>d5AxisPhase (-k) q.1*F k (p,q.2)
    let M:=d5FlatAxisProject f p
    let B:=fun k:ℤ=>if k=0 then M else 0
    have hA:Summable A:=by
      apply Summable.of_norm
      simpa only [A,F,d5ParamAxisCoeff,norm_mul,d5AxisPhase_norm,one_mul] using
        d5AxisCoeff_summable (d5CR_slice_smooth hf hp) (ha p hp) q.2
    have hB:Summable B:=summable_of_ne_finset_zero (s:={0}) (fun k hk=>by
      have hk':k≠0:=by simpa using hk
      simp [B,hk'])
    have he (k:ℤ):d5AxisPhase (-k) q.1*d5FlatCenteredInput F k (p,q.2)=A k-B k:=by
      by_cases hk:k=0
      · subst k
        simp [A,B,M,F,d5FlatCenteredInput,d5FlatAxisProject,d5AxisPhase]
      · simp [A,B,d5FlatCenteredInput,hk]
    simp_rw [he]
    rw [Summable.tsum_sub hA hB]
    have hAeq:(∑' k:ℤ,A k)=f (p,q):=
      (d5Axis_fourier_reconstruct (d5CR_slice_smooth hf hp) (ha p hp) q.1 q.2).symm
    have hBeq:(∑' k:ℤ,B k)=M:=by
      rw [tsum_eq_single 0]
      · simp [B]
      · intro k hk; simp [B,hk]
    rw [hAeq,hBeq]
  · unfold d5FlatAxisProject d5FlatMean
    have he (y:ℝ):d5ParamAxisCoeff (d5FlatAxisSolve b f) 0 (p,y)=g 0 (p,y):=
      d5FlatSynth_coeff hU hg hp 0 y
    simp_rw [he]
    exact d5FlatModeSolution_meanZero hU hb hbre hbim hF hFper hp

end FlatAxisContraction

section SpectatorFourierGeneral

open MeasureTheory intervalIntegral

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def d5Dirs : List E→(E→ℂ)→E→ℂ:=d5IterDirectional id

private def d5ModeRapid {J:Type} (W:J→ℝ) (S:Set E) (F:J→E→ℂ) : Prop :=
  (∀ j,ContDiffOn ℝ ∞ (F j) S) ∧
  ∀ l:List E,∀ K:Set E,IsCompact K→K⊆S→∀ n:ℕ,∃ C:ℝ,0≤C ∧
    ∀ j,∀ x∈K,(W j)^n*‖d5Dirs l (F j) x‖≤C

omit [FiniteDimensional ℝ E] in
private theorem d5ModeRapid_dir {J:Type} {W:J→ℝ} {S:Set E} (hS:IsOpen S)
    {F:J→E→ℂ} (hF:d5ModeRapid W S F) (v:E) :
    d5ModeRapid W S (fun j=>d5Directional v (F j)) := by
  exact ⟨fun j=>d5Directional_contDiffOn hS (hF.1 j) v,
    fun l K hK hKS n=>hF.2 (v::l) K hK hKS n⟩

omit [FiniteDimensional ℝ E] in
private theorem d5ModeRapid_unit {S:Set E} (hS:IsOpen S) {f:E→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) : d5ModeRapid (fun _:Unit=>1) S (fun _=>f) := by
  refine ⟨fun _=>hf,fun l K hK hKS n=>?_⟩
  have hc:=d5IterDirectional_contDiffOn id hS hf l
  obtain ⟨C,hC⟩:=(hK.image_of_continuousOn (hc.continuousOn.mono hKS)).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,fun _ x hx=>?_⟩
  simp only [one_pow,one_mul]
  exact (hC _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)

omit [FiniteDimensional ℝ E] in
private theorem d5Dirs_append (l l':List E) (f:E→ℂ) :
    d5Dirs (l++l') f=d5Dirs l' (d5Dirs l f) := by
  induction l generalizing f with
  | nil=>rfl
  | cons v l ih=>exact ih (d5Directional v f)

private theorem d5Integral_dirs_one {S:Set E} (hS:IsOpen S) {f:E×ℝ→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ))) (v:E) {x:E} (hx:x∈S) :
    d5Directional v (fun z=>∫ t in (0:ℝ)..1,f (z,t)) x=
      ∫ t in (0:ℝ)..1,d5Directional (v,0) f (x,t) := by
  let D:=d5PartialIntegralDeriv f
  have hD:=d5PartialIntegralDeriv_smooth hS isOpen_univ hf
  have hc : ContinuousOn (fun t:ℝ=>D (x,t)) (Set.Icc (0:ℝ) 1):=
    hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht=>⟨hx,Set.mem_univ _⟩)
  have hi:=hc.intervalIntegrable_of_Icc zero_le_one (μ:=volume)
  have h:= (d5CompactParameter_hasFDerivAt (a:=0) (b:=1) zero_le_one hS isOpen_univ
    (Set.subset_univ _) hf hx).fderiv
  unfold d5Directional
  rw [h]
  have he:=((ContinuousLinearMap.apply ℝ ℂ v).intervalIntegral_comp_comm hi).symm
  change (∫ t in (0:ℝ)..1,D (x,t)) v=∫ t in (0:ℝ)..1,D (x,t) v at he
  rw [he]
  rfl

private def d5ParamFourierCoeff (f:E×ℝ→ℂ) (k:ℤ) (p:E) : ℂ :=
  ∫ t in (0:ℝ)..1,d5AxisPhase k t*f (p,t)

private theorem d5ParamFourierCoeff_smooth {S:Set E} (hS:IsOpen S) {f:E×ℝ→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ))) (k:ℤ) :
    ContDiffOn ℝ ∞ (d5ParamFourierCoeff f k) S := by
  have hphase:ContDiff ℝ ∞ (d5AxisPhase k):=by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact d5CompactParameter_smooth (a:=0) (b:=1) (f:=fun q=>d5AxisPhase k q.2*f q)
    zero_le_one hS isOpen_univ (Set.subset_univ _)
      (((hphase.comp contDiff_snd).contDiffOn).mul hf)

private theorem d5ParamFourierCoeff_dir {S:Set E} (hS:IsOpen S) {f:E×ℝ→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ))) (k:ℤ) (v:E) :
    Set.EqOn (d5Directional v (d5ParamFourierCoeff f k))
      (d5ParamFourierCoeff (d5Directional (v,0) f) k) S := by
  intro p hp
  have hphase:ContDiff ℝ ∞ (d5AxisPhase k):=by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  let A:=fun q:E×ℝ=>d5AxisPhase k q.2*f q
  have hA:ContDiffOn ℝ ∞ A (S×ˢ(Set.univ:Set ℝ)):=
    ((hphase.comp contDiff_snd).contDiffOn).mul hf
  have he := d5Integral_dirs_one hS hA v hp
  change d5Directional v (d5ParamFourierCoeff f k) p=_ at he
  rw [he]
  unfold d5ParamFourierCoeff
  apply intervalIntegral.integral_congr
  intro t ht
  let q:E×ℝ:=(p,t)
  have hq:q∈S×ˢ(Set.univ:Set ℝ):=⟨hp,Set.mem_univ _⟩
  have hF:=((hf.contDiffAt ((hS.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hP:HasFDerivAt (fun q:E×ℝ=>d5AxisPhase k q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*d5AxisPhase k t)).comp
          (ContinuousLinearMap.snd ℝ E ℝ)) q :=
    by
      have hh:HasFDerivAt (d5AxisPhase k) (ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*d5AxisPhase k t)) q.2:=(d5AxisPhase_deriv k t).hasFDerivAt
      exact hh.comp q (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
  have h := congrArg (fun L:(E×ℝ)→L[ℝ]ℂ=>L (v,0)) (hP.mul hF).fderiv
  change d5Directional (v,0) A q = _ at h
  change d5Directional (v,0) A q=d5AxisPhase k t*d5Directional (v,0) f q
  rw [h]
  simp only [d5Directional,_root_.add_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd',ContinuousLinearMap.toSpanSingleton_apply,
    zero_smul,mul_zero,add_zero]
  rfl

private theorem d5ParamFourierCoeff_dirs {S:Set E} (hS:IsOpen S) {f:E×ℝ→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ))) (k:ℤ) (l:List E) :
    Set.EqOn (d5Dirs l (d5ParamFourierCoeff f k))
      (d5ParamFourierCoeff (d5Dirs (l.map fun v=>(v,(0:ℝ))) f) k) S := by
  induction l generalizing f with
  | nil=>exact fun x hx=>rfl
  | cons v l ih=>
    change Set.EqOn (d5Dirs l (d5Directional v (d5ParamFourierCoeff f k)))
      (d5ParamFourierCoeff (d5Dirs (l.map fun v=>(v,(0:ℝ))) (d5Directional (v,0) f)) k) S
    exact (d5IterDirectional_congr id hS l (d5ParamFourierCoeff_dir hS hf k v)).trans
      (ih (d5Directional_contDiffOn (hS.prod isOpen_univ) hf (v,0)))

omit [FiniteDimensional ℝ E] in
private theorem d5Directional_periodic {S:Set E} (hS:IsOpen S) {f:E×ℝ→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ)))
    (hper:∀ p∈S,∀ t:ℝ,f (p,t+1)=f (p,t)) (v:E×ℝ) :
    ∀ p∈S,∀ t:ℝ,d5Directional v f (p,t+1)=d5Directional v f (p,t) := by
  intro p hp t
  let q:E×ℝ:=(p,t)
  have hq:q∈S×ˢ(Set.univ:Set ℝ):=⟨hp,Set.mem_univ _⟩
  have hq':(p,t+1)∈S×ˢ(Set.univ:Set ℝ):=⟨hp,Set.mem_univ _⟩
  have h1:=((hf.contDiffAt ((hS.prod isOpen_univ).mem_nhds hq')).differentiableAt (by simp)).hasFDerivAt
  have h2:=((hf.contDiffAt ((hS.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have htrans:HasFDerivAt (fun z:E×ℝ=>z+((0:E),1)) (ContinuousLinearMap.id ℝ (E×ℝ)) q:=
    (ContinuousLinearMap.id ℝ (E×ℝ)).hasFDerivAt.add_const _
  have hqeq:q+((0:E),1)=(p,t+1):=by simp [q]
  have h1a:HasFDerivAt f (fderiv ℝ f (p,t+1)) (q+((0:E),1)):=hqeq.symm ▸ h1
  have h1':HasFDerivAt (fun z:E×ℝ=>f (z+((0:E),1))) (fderiv ℝ f (p,t+1)) q:=by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using h1a.comp q htrans
  have he:(fun z:E×ℝ=>f (z+((0:E),1)))=ᶠ[𝓝 q]f:=
    Filter.mem_of_superset ((hS.prod isOpen_univ).mem_nhds hq)
      (fun z hz=>by
        change f (z+((0:E),1))=f z
        rw [show z+((0:E),1)=(z.1,z.2+1) by ext <;> simp]
        exact hper z.1 hz.1 z.2)
  have h0:=h1'.congr_of_eventuallyEq he.symm
  exact congrArg (fun L:(E×ℝ)→L[ℝ]ℂ=>L v) (h0.unique h2)

omit [FiniteDimensional ℝ E] in
private theorem d5Dirs_periodic {S:Set E} (hS:IsOpen S) {f:E×ℝ→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ)))
    (hper:∀ p∈S,∀ t:ℝ,f (p,t+1)=f (p,t)) (l:List (E×ℝ)) :
    ∀ p∈S,∀ t:ℝ,d5Dirs l f (p,t+1)=d5Dirs l f (p,t) := by
  induction l generalizing f with
  | nil=>exact hper
  | cons v l ih=>
    exact ih (d5Directional_contDiffOn (hS.prod isOpen_univ) hf v)
      (d5Directional_periodic hS hf hper v)

omit [FiniteDimensional ℝ E] in
private theorem d5ParamFourierCoeff_verticalDeriv {S:Set E} (hS:IsOpen S)
    {f:E×ℝ→ℂ} (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ)))
    (hper:∀ p∈S,∀ t:ℝ,f (p,t+1)=f (p,t)) (k:ℤ) {p:E} (hp:p∈S) :
    d5ParamFourierCoeff (d5Directional (0,1) f) k p=
      (2*(Real.pi:ℂ)*Complex.I*(k:ℂ))*d5ParamFourierCoeff f k p := by
  let c:ℂ:= -2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
  have hphase:Continuous (d5AxisPhase k):=
    continuous_iff_continuousAt.mpr fun t=>(d5AxisPhase_deriv k t).continuousAt
  have hF : ContDiff ℝ ∞ (fun t:ℝ=>f (p,t)):=by
    rw [←contDiffOn_univ]
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun t ht=>⟨hp,ht⟩)
  have hF' (t:ℝ) : HasDerivAt (fun t:ℝ=>f (p,t)) (d5Directional (0,1) f (p,t)) t:=by
    have hq:(p,t)∈S×ˢ(Set.univ:Set ℝ):=⟨hp,Set.mem_univ _⟩
    exact (((hf.contDiffAt ((hS.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp
      t (hasFDerivAt_prodMk_right p t)).hasDerivAt
  have hc:Continuous (fun t:ℝ=>d5Directional (0,1) f (p,t)):=by
    rw [←continuousOn_univ]
    exact ((d5Directional_contDiffOn (hS.prod isOpen_univ) hf (0,1)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hp,ht⟩))
  have hIBP:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=1) hphase.continuousOn hF.continuous.continuousOn
    (fun t _=>d5AxisPhase_deriv k t) (fun t _=>hF' t)
    ((continuous_const.mul hphase).continuousOn.intervalIntegrable) (hc.continuousOn.intervalIntegrable)
  have hh:f (p,1)=f (p,0):=by simpa using hper p hp 0
  rw [d5AxisPhase_one,d5AxisPhase_zero,one_mul,one_mul,hh,sub_self,zero_sub] at hIBP
  change d5ParamFourierCoeff (d5Directional (0,1) f) k p =
    -(∫ t in (0:ℝ)..1,(c*d5AxisPhase k t)*f (p,t)) at hIBP
  rw [hIBP]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul,d5ParamFourierCoeff]
  simp [c,neg_mul]
  ring

omit [FiniteDimensional ℝ E] in
private theorem d5ParamFourierCoeff_verticalDerivN {S:Set E} (hS:IsOpen S) {f:E×ℝ→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set ℝ)))
    (hper:∀ p∈S,∀ t:ℝ,f (p,t+1)=f (p,t)) (k:ℤ) {p:E} (hp:p∈S) (m:ℕ) :
    d5ParamFourierCoeff (d5Dirs (List.replicate m (0,1)) f) k p=
      (2*(Real.pi:ℂ)*Complex.I*(k:ℂ))^m*d5ParamFourierCoeff f k p := by
  induction m generalizing f with
  | zero=>simp [d5Dirs,d5IterDirectional]
  | succ m ih=>
    change d5ParamFourierCoeff (d5Dirs (List.replicate m (0,1)) (d5Directional (0,1) f)) k p=_
    rw [ih (d5Directional_contDiffOn (hS.prod isOpen_univ) hf (0,1))
      (d5Directional_periodic hS hf hper (0,1)),
      d5ParamFourierCoeff_verticalDeriv hS hf hper k hp,pow_succ]
    ring

end SpectatorFourierGeneral

section SpectatorFourierRapid

open MeasureTheory intervalIntegral

variable {E J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem d5WeightedCoeff_bound (W:J→ℝ) (hW:∀ j,0<W j)
    {F:J→E×ℝ→ℂ} {K:Set E} {C:ℝ} (n:ℕ)
    (h:∀ j,∀ p∈K,∀ t∈Set.Icc (0:ℝ) 1,(W j)^n*‖F j (p,t)‖≤C) :
    ∀ j,∀ p∈K,∀ k:ℤ,(W j)^n*‖d5ParamFourierCoeff (F j) k p‖≤C := by
  intro j p hp k
  have hw:0<(W j)^n:=pow_pos (hW j) _
  have hbound (t:ℝ) (ht:t∈uIoc 0 1):‖d5AxisPhase k t*F j (p,t)‖≤C/(W j)^n:=by
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul,d5AxisPhase_norm,one_mul]
    exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using h j p hp t ⟨ht.1.le,ht.2⟩)
  have hh:‖d5ParamFourierCoeff (F j) k p‖≤C/(W j)^n:=by
    unfold d5ParamFourierCoeff
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [mul_comm] using (le_div_iff₀ hw).mp hh

private theorem d5ModeRapid_fourier {W:J→ℝ} (hW:∀ j,0<W j)
    {S:Set E} (hS:IsOpen S) {F:J→E×ℝ→ℂ}
    (hF:d5ModeRapid W (S×ˢ(Set.univ:Set ℝ)) F)
    (hper:∀ j,∀ p∈S,∀ t:ℝ,F j (p,t+1)=F j (p,t)) :
    d5ModeRapid (fun j:J×ℤ=>W j.1*(1+|(j.2:ℝ)|)) S
      (fun j=>d5ParamFourierCoeff (F j.1) j.2) := by
  refine ⟨fun j=>d5ParamFourierCoeff_smooth hS (hF.1 j.1) j.2,?_⟩
  intro l K hK hKS n
  let R:=K×ˢSet.Icc (0:ℝ) 1
  have hR:IsCompact R:=hK.prod isCompact_Icc
  have hRS:R⊆S×ˢ(Set.univ:Set ℝ):=fun q hq=>⟨hKS hq.1,Set.mem_univ _⟩
  let L:=l.map (fun v:E=>(v,(0:ℝ)))
  let G:=fun j=>d5Dirs L (F j)
  have hg (j:J):ContDiffOn ℝ ∞ (G j) (S×ˢ(Set.univ:Set ℝ)):=
    d5IterDirectional_contDiffOn id (hS.prod isOpen_univ) (hF.1 j) L
  have hgper (j:J):∀ p∈S,∀ t:ℝ,G j (p,t+1)=G j (p,t):=
    d5Dirs_periodic hS (hF.1 j) (hper j) L
  obtain ⟨C,hC,h⟩:=hF.2 L R hR hRS n
  obtain ⟨D,hD,h'⟩:=hF.2 (L++List.replicate n (0,1)) R hR hRS n
  have h0:=d5WeightedCoeff_bound W hW n (fun j p hp t ht=>h j (p,t) ⟨hp,ht⟩)
  have h1 := d5WeightedCoeff_bound W hW n (F:=fun j=>d5Dirs (List.replicate n (0,1)) (G j))
    (K:=K) (C:=D) (fun j p hp t ht=>by
      have h'' := h' j (p,t) ⟨hp,ht⟩
      rw [d5Dirs_append] at h''
      exact h'')
  refine ⟨(2:ℝ)^n*(C+D),by positivity,fun jk p hp=>?_⟩
  rcases jk with ⟨j,k⟩
  change (W j*(1+|(k:ℝ)|))^n*‖d5Dirs l (d5ParamFourierCoeff (F j) k) p‖≤_
  rw [d5ParamFourierCoeff_dirs hS (hF.1 j) k l (hKS hp)]
  change (W j*(1+|(k:ℝ)|))^n*‖d5ParamFourierCoeff (G j) k p‖≤_
  by_cases hk:k=0
  · subst k
    simp only [Int.cast_zero,abs_zero,add_zero,mul_one]
    calc
      _≤C:=h0 j p hp 0
      _≤_:=by have h2:(1:ℝ)≤2^n:=one_le_pow₀ (by norm_num); nlinarith
  · have hnorm : ‖2*(Real.pi:ℂ)*Complex.I*(k:ℂ)‖=2*Real.pi*|(k:ℝ)|:=by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hk1:1≤|(k:ℝ)|:=by
      by_cases h:k≥0
      · rw [abs_of_nonneg (by exact_mod_cast h)]
        exact_mod_cast (show 1≤k by omega)
      · rw [abs_of_nonpos (by exact_mod_cast (show k≤0 by omega))]
        exact_mod_cast (show 1≤-k by omega)
    have hf:(1+|(k:ℝ)|)^n≤(2:ℝ)^n*(2*Real.pi*|(k:ℝ)|)^n:=by
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (show 0≤Real.pi-1 by linarith [Real.one_le_pi_div_two]) (abs_nonneg (k:ℝ))]
    have hh:=h1 j p hp k
    rw [d5ParamFourierCoeff_verticalDerivN hS (hg j) (hgper j) k (hKS hp),
      norm_mul,norm_pow,hnorm] at hh
    calc
      _= (1+|(k:ℝ)|)^n*((W j)^n*‖d5ParamFourierCoeff (G j) k p‖):=by rw [mul_pow]; ring
      _≤ ((2:ℝ)^n*(2*Real.pi*|(k:ℝ)|)^n)*((W j)^n*‖d5ParamFourierCoeff (G j) k p‖):=
        mul_le_mul_of_nonneg_right hf (mul_nonneg (pow_nonneg (hW j).le _) (norm_nonneg _))
      _=(2:ℝ)^n*((W j)^n*((2*Real.pi*|(k:ℝ)|)^n*‖d5ParamFourierCoeff (G j) k p‖)):=by ring
      _≤ (2:ℝ)^n*D :=mul_le_mul_of_nonneg_left hh (by positivity)
      _≤_ :=by gcongr; linarith

end SpectatorFourierRapid

section SpectatorModeProduct

variable {E J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def d5ModeModerate (W:J→ℝ) (S:Set E) (F:J→E→ℂ) : Prop :=
  (∀ j,ContDiffOn ℝ ∞ (F j) S) ∧
  ∀ l:List E,∀ K:Set E,IsCompact K→K⊆S→∃ (C:ℝ) (n:ℕ),0≤C ∧
    ∀ j,∀ x∈K,‖d5Dirs l (F j) x‖≤C*(W j)^n

omit [FiniteDimensional ℝ E] in
private theorem d5ModeModerate_dir {W:J→ℝ} {S:Set E} (hS:IsOpen S)
    {F:J→E→ℂ} (hF:d5ModeModerate W S F) (v:E) :
    d5ModeModerate W S (fun j=>d5Directional v (F j)) :=
  ⟨fun j=>d5Directional_contDiffOn hS (hF.1 j) v,
    fun l K hK hKS=>hF.2 (v::l) K hK hKS⟩

omit [FiniteDimensional ℝ E] in
private theorem d5Directional_mul {S:Set E} (hS:IsOpen S) {f g:E→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) (hg:ContDiffOn ℝ ∞ g S) (v:E) :
    Set.EqOn (d5Directional v (fun x=>f x*g x))
      (fun x=>d5Directional v f x*g x+f x*d5Directional v g x) S := by
  intro x hx
  unfold d5Directional
  rw [fderiv_fun_mul ((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp))]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- Product of a rapid family and a family of at most polynomial
growth, with every derivative included. -/
private theorem d5ModeRapid_mulModerate {W:J→ℝ} (hW:∀ j,0≤W j)
    {S:Set E} (hS:IsOpen S) {F G:J→E→ℂ}
    (hF:d5ModeRapid W S F) (hG:d5ModeModerate W S G) :
    d5ModeRapid W S (fun j x=>F j x*G j x) := by
  refine ⟨fun j=>(hF.1 j).mul (hG.1 j),?_⟩
  intro l
  induction l generalizing F G with
  | nil=>
    intro K hK hKS n
    obtain ⟨C,m,hC,h⟩:=hG.2 [] K hK hKS
    obtain ⟨D,hD,h'⟩:=hF.2 [] K hK hKS (n+m)
    refine ⟨C*D,mul_nonneg hC hD,fun j x hx=>?_⟩
    change (W j)^n*‖F j x*G j x‖≤C*D
    rw [norm_mul]
    calc
      _≤(W j)^n*(‖F j x‖*(C*(W j)^m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j x hx) (norm_nonneg _))
          (pow_nonneg (hW _) _)
      _=C*((W j)^(n+m)*‖F j x‖):=by rw [pow_add]; ring
      _≤_:=mul_le_mul_of_nonneg_left (h' j x hx) hC
  | cons v l ih=>
    intro K hK hKS n
    have hFd:=d5ModeRapid_dir hS hF v
    have hGd:=d5ModeModerate_dir hS hG v
    obtain ⟨C,hC,h⟩:=ih hFd hG K hK hKS n
    obtain ⟨D,hD,h'⟩:=ih hF hGd K hK hKS n
    refine ⟨C+D,by positivity,fun j x hx=>?_⟩
    have he := d5IterDirectional_congr id hS l (d5Directional_mul hS (hF.1 j) (hG.1 j) v)
      (hKS hx)
    change (W j)^n*‖d5Dirs l (d5Directional v (fun x=>F j x*G j x)) x‖≤_
    change d5Dirs l (d5Directional v (fun x=>F j x*G j x)) x=
      d5Dirs l (fun x=>d5Directional v (F j) x*G j x+F j x*d5Directional v (G j) x) x at he
    have hAdd := d5IterDirectional_add id hS l
      ((hFd.1 j).mul (hG.1 j)) ((hF.1 j).mul (hGd.1 j)) (hKS hx)
    change d5Dirs l (fun x=>d5Directional v (F j) x*G j x+F j x*d5Directional v (G j) x) x=
      d5Dirs l (fun x=>d5Directional v (F j) x*G j x) x+
        d5Dirs l (fun x=>F j x*d5Directional v (G j) x) x at hAdd
    rw [he,hAdd]
    calc
      _≤(W j)^n*(‖d5Dirs l (fun x=>d5Directional v (F j) x*G j x) x‖+
          ‖d5Dirs l (fun x=>F j x*d5Directional v (G j) x) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (hW _) _)
      _≤_:=by rw [mul_add]; exact add_le_add (h j x hx) (h' j x hx)

variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
private theorem d5Dirs_slice {S:Set E} {O:Set (E×V)} (hS:IsOpen S) (hO:IsOpen O)
    {F:E×V→ℂ} (hF:ContDiffOn ℝ ∞ F O) (v:V) (hv:∀ p∈S,(p,v)∈O)
    (l:List E) :
    Set.EqOn (d5Dirs l (fun p=>F (p,v)))
      (fun p=>d5Dirs (l.map fun w=>(w,(0:V))) F (p,v)) S := by
  induction l generalizing F with
  | nil=>exact fun p hp=>rfl
  | cons w l ih=>
    have he:Set.EqOn (d5Directional w (fun p=>F (p,v)))
        (fun p=>d5Directional (w,0) F (p,v)) S := by
      intro p hp
      have h:=((hF.contDiffAt (hO.mem_nhds (hv p hp))).differentiableAt (by simp)).hasFDerivAt
      exact congrArg (fun L:E→L[ℝ]ℂ=>L w) (h.comp p (hasFDerivAt_prodMk_left p v)).fderiv
    change Set.EqOn (d5Dirs l (d5Directional w (fun p=>F (p,v)))) _ S
    exact (d5IterDirectional_congr id hS l he).trans
      (ih (d5Directional_contDiffOn hO hF (w,(0:V))))

omit [FiniteDimensional ℝ E] in
private theorem d5ModeRapid_fst {W:J→ℝ} {S:Set E} (hS:IsOpen S)
    {F:J→E→ℂ} (hF:d5ModeRapid W S F) :
    d5ModeRapid W (S×ˢ(Set.univ:Set V)) (fun j q=>F j q.1) := by
  refine ⟨fun j=>(hF.1 j).comp contDiffOn_fst (fun q hq=>hq.1),?_⟩
  intro l K hK hKS n
  let L:=Prod.fst '' K
  have hL:IsCompact L:=hK.image continuous_fst
  have hLS:L⊆S:=by
    rintro _ ⟨q,hq,rfl⟩
    exact (hKS hq).1
  obtain ⟨C,hC,h⟩:=hF.2 (l.map Prod.fst) L hL hLS n
  refine ⟨C,hC,fun j q hq=>?_⟩
  have he (l:List (E×V)) {f:E→ℂ} (hf:ContDiffOn ℝ ∞ f S) :
      Set.EqOn (d5Dirs l (fun q:E×V=>f q.1))
        (fun q=>d5Dirs (l.map Prod.fst) f q.1) (S×ˢ(Set.univ:Set V)) := by
    induction l generalizing f with
    | nil=>exact fun q hq=>rfl
    | cons v l ih=>
      have h0:Set.EqOn (d5Directional v (fun q:E×V=>f q.1))
          (fun q=>d5Directional v.1 f q.1) (S×ˢ(Set.univ:Set V)) := by
        intro q hq
        have hh:=((hf.contDiffAt (hS.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
        exact congrArg (fun L:(E×V)→L[ℝ]ℂ=>L v)
          (hh.comp q (ContinuousLinearMap.fst ℝ E V).hasFDerivAt).fderiv
      change Set.EqOn (d5Dirs l (d5Directional v (fun q:E×V=>f q.1))) _ _
      exact (d5IterDirectional_congr id (hS.prod isOpen_univ) l h0).trans
        (ih (d5Directional_contDiffOn hS hf v.1))
  rw [he l (hF.1 j) (hKS hq)]
  exact h j q.1 ⟨q,hq,rfl⟩

end SpectatorModeProduct

section SpectatorDoubleFourier

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def d5DoubleWeight (j:ℤ×ℤ) : ℝ := (1+|(j.1:ℝ)|)*(1+|(j.2:ℝ)|)

private theorem d5DoubleWeight_pos (j:ℤ×ℤ) : 0<d5DoubleWeight j := by unfold d5DoubleWeight; positivity

private def d5DoubleCoeff (f:E×(ℝ×ℝ)→ℂ) (j:ℤ×ℤ) (p:E) : ℂ :=
  d5ParamFourierCoeff (fun q:E×ℝ=>d5AxisCoeff (fun z=>f (q.1,z)) j.1 q.2) j.2 p

private theorem d5DoubleCoeff_rapid {S:Set E} (hS:IsOpen S)
    {f:E×(ℝ×ℝ)→ℂ} (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (hper:∀ p∈S,d5AxisAutomorphy 0 (fun q=>f (p,q))) :
    d5ModeRapid d5DoubleWeight S (d5DoubleCoeff f) := by
  let G:=fun q:(E×ℝ)×ℝ=>f (q.1.1,(q.2,q.1.2))
  let S':=S×ˢ(Set.univ:Set ℝ)
  have hS':IsOpen S':=hS.prod isOpen_univ
  have hG:ContDiffOn ℝ ∞ G (S'×ˢ(Set.univ:Set ℝ)):=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
      (fun q hq=>⟨hq.1.1,Set.mem_univ _⟩)
  have hG0:=d5ModeRapid_unit (hS'.prod isOpen_univ) hG
  have hGper (j:Unit) (p:E×ℝ) (hp:p∈S') (t:ℝ):G (p,t+1)=G (p,t):=
    (hper p.1 hp.1).1 t p.2
  have hA:=d5ModeRapid_fourier (W:=fun _:Unit=>1) (fun _=>zero_lt_one) hS' hG0 hGper
  let A (j:ℤ) (q:E×ℝ) :=d5AxisCoeff (fun z=>f (q.1,z)) j q.2
  have hAR:d5ModeRapid (fun k:ℤ=>1+|(k:ℝ)|) S' A := by
    refine ⟨fun j=>hA.1 ((),j),fun l K hK hKS n=>?_⟩
    obtain ⟨C,hC,h⟩:=hA.2 l K hK hKS n
    refine ⟨C,hC,fun j p hp=>?_⟩
    have he : d5ParamFourierCoeff G j=A j := by funext q; rfl
    have hh:=h ((),j) p hp
    change (1*(1+|(j:ℝ)|))^n*‖d5Dirs l (d5ParamFourierCoeff G j) p‖≤C at hh
    simpa only [he,one_mul] using hh
  have hAper (j:ℤ) (p:E) (hp:p∈S) (t:ℝ):A j (p,t+1)=A j (p,t):=
    d5FlatInput_periodic hper j p hp t
  have h:=d5ModeRapid_fourier (W:=fun k:ℤ=>1+|(k:ℝ)|) (fun _=>by positivity) hS hAR hAper
  exact h

end SpectatorDoubleFourier

section SpectatorDoubleMultiplier

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def d5DoubleModeLinear (j:ℤ×ℤ) : ℂ := 2*(Real.pi:ℂ)*((j.1:ℂ)+Complex.I*(j.2:ℂ))

private def d5DoubleModeRadius (j:ℤ×ℤ) : ℝ :=1+|(j.1:ℝ)|+|(j.2:ℝ)|

private theorem d5DoubleModeRadius_pos (j:ℤ×ℤ):0<d5DoubleModeRadius j:=by unfold d5DoubleModeRadius; positivity

private theorem d5DoubleModeLinear_norm_le (j:ℤ×ℤ) :
    ‖d5DoubleModeLinear j‖≤2*Real.pi*d5DoubleModeRadius j:=by
  unfold d5DoubleModeLinear d5DoubleModeRadius
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h:=norm_add_le (j.1:ℂ) (Complex.I*(j.2:ℂ))
  simp only [Complex.norm_intCast,norm_mul,Complex.norm_I,one_mul] at h
  linarith

private theorem d5DoubleMode_gap {b:ℂ} (hb:‖b‖<3*Real.pi/2) {j:ℤ×ℤ} (hj:j≠0) :
    Real.pi/6*d5DoubleModeRadius j≤‖d5DoubleModeLinear j+b‖ := by
  let M:=max |(j.1:ℝ)| |(j.2:ℝ)|
  have h1 : 1≤M:=by
    have hnonzero : j.1≠0∨j.2≠0:=by
      by_contra h
      push Not at h
      apply hj
      exact Prod.ext h.1 h.2
    have hm (k:ℤ) (hk:k≠0):1≤|(k:ℝ)|:=by
      rcases le_total 0 k with h|h
      · rw [abs_of_nonneg (by exact_mod_cast h)]
        exact_mod_cast (show 1≤k by omega)
      · rw [abs_of_nonpos (by exact_mod_cast h)]
        exact_mod_cast (show 1≤-k by omega)
    exact hnonzero.elim (fun h=>(hm j.1 h).trans (le_max_left _ _))
      (fun h=>(hm j.2 h).trans (le_max_right _ _))
  have hmax : M≤‖(j.1:ℂ)+Complex.I*(j.2:ℂ)‖:=by
    apply max_le
    · simpa [Complex.add_re,Complex.mul_re] using Complex.abs_re_le_norm ((j.1:ℂ)+Complex.I*(j.2:ℂ))
    · simpa [Complex.add_im,Complex.mul_im] using Complex.abs_im_le_norm ((j.1:ℂ)+Complex.I*(j.2:ℂ))
  have hR:d5DoubleModeRadius j≤3*M:=by
    unfold d5DoubleModeRadius
    have hleft:=le_max_left |(j.1:ℝ)| |(j.2:ℝ)|
    have hright:=le_max_right |(j.1:ℝ)| |(j.2:ℝ)|
    linarith
  have hL : 2*Real.pi*M≤‖d5DoubleModeLinear j‖:=by
    unfold d5DoubleModeLinear
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hmax (by positivity)
  have htriangle := norm_add_le (d5DoubleModeLinear j+b) (-b)
  rw [add_neg_cancel_right,norm_neg] at htriangle
  calc
    _≤(Real.pi/6)*(3*M):=mul_le_mul_of_nonneg_left hR (by positivity)
    _≤2*Real.pi*M-‖b‖:=by nlinarith [mul_nonneg (show 0≤M-1 by linarith) Real.pi_pos.le]
    _≤_:=by linarith

private theorem d5DoubleMode_ne {b:ℂ} (hb:‖b‖<3*Real.pi/2) {j:ℤ×ℤ} (hj:j≠0) :
    d5DoubleModeLinear j+b≠0 := by
  have hpos:0<Real.pi/6*d5DoubleModeRadius j:=mul_pos (by positivity) (d5DoubleModeRadius_pos _)
  exact norm_pos_iff.mp (hpos.trans_le (d5DoubleMode_gap hb hj))

private def d5DoubleModeNormalized (j:ℤ×ℤ) : ℂ×ℝ :=
  (d5DoubleModeLinear j/(d5DoubleModeRadius j:ℂ),(d5DoubleModeRadius j)⁻¹)

private theorem d5DoubleModeNormalized_eq (j:ℤ×ℤ) (b:ℂ) :
    (d5DoubleModeNormalized j).1+((d5DoubleModeNormalized j).2:ℂ)*b=
      (d5DoubleModeLinear j+b)/(d5DoubleModeRadius j:ℂ) := by
  simp only [d5DoubleModeNormalized,Complex.ofReal_inv]
  simp only [div_eq_mul_inv]
  ring

private theorem d5DoubleModeNormalized_gap {b:ℂ} (hb:‖b‖<3*Real.pi/2) {j:ℤ×ℤ} (hj:j≠0) :
    Real.pi/6≤‖(d5DoubleModeNormalized j).1+((d5DoubleModeNormalized j).2:ℂ)*b‖ := by
  rw [d5DoubleModeNormalized_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (d5DoubleModeRadius_pos _),le_div_iff₀ (d5DoubleModeRadius_pos _)]
  exact d5DoubleMode_gap hb hj

private theorem d5DoubleModeNormalized_bounded :
    Bornology.IsBounded (Set.range d5DoubleModeNormalized) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2*Real.pi+1,?_⟩
  rintro _ ⟨j,rfl⟩
  rw [Prod.norm_def]
  apply max_le
  · change ‖d5DoubleModeLinear j/(d5DoubleModeRadius j:ℂ)‖≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (d5DoubleModeRadius_pos _)]
    exact ((div_le_iff₀ (d5DoubleModeRadius_pos _)).mpr (d5DoubleModeLinear_norm_le _)).trans (by linarith)
  · change ‖(d5DoubleModeRadius j)⁻¹‖≤_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (d5DoubleModeRadius_pos _).le)]
    have h:1≤d5DoubleModeRadius j:=by unfold d5DoubleModeRadius; linarith [abs_nonneg (j.1:ℝ),abs_nonneg (j.2:ℝ)]
    exact ((inv_le_one₀ (d5DoubleModeRadius_pos _)).mpr h).trans (by linarith [Real.pi_pos])

private def d5DoubleMultiplier (b:E→ℂ) (j:ℤ×ℤ) (p:E) : ℂ :=
  if j=0 then 0 else (d5DoubleModeLinear j+b p)⁻¹

omit [FiniteDimensional ℝ E] in
private theorem d5Dirs_zero (l:List E) : d5Dirs l (0:E→ℂ)=0 := by
  induction l with
  | nil=>rfl
  | cons v l ih=>
    change d5Dirs l (d5Directional v (0:E→ℂ))=_
    rw [show d5Directional v (0:E→ℂ)=0 from funext fun x=>by simp [d5Directional],ih]

omit [FiniteDimensional ℝ E] in
private theorem d5DoubleMultiplier_moderate {S:Set E} (hS:IsOpen S)
    {b:E→ℂ} (hb:ContDiffOn ℝ ∞ b S) (hb':∀ p∈S,‖b p‖<3*Real.pi/2) :
    d5ModeModerate d5DoubleWeight S (d5DoubleMultiplier b) := by
  classical
  let T:=closure (d5DoubleModeNormalized '' ({0}ᶜ:Set (ℤ×ℤ)))
  have hT:IsCompact T:=(d5DoubleModeNormalized_bounded.subset (Set.image_subset_range _ _)).isCompact_closure
  have hgap (p:E) (hp:p∈S) (z:ℂ×ℝ) (hz:z∈T) :
      Real.pi/6≤‖z.1+(z.2:ℂ)*b p‖ := by
    have hc:IsClosed {z:ℂ×ℝ | Real.pi/6≤‖z.1+(z.2:ℂ)*b p‖}:=
      isClosed_le continuous_const ((continuous_fst.add
        ((Complex.ofRealCLM.continuous.comp continuous_snd).mul continuous_const)).norm)
    apply closure_minimal _ hc hz
    rintro _ ⟨j,hj,rfl⟩
    exact d5DoubleModeNormalized_gap (hb' p hp) (by simpa using hj)
  let A:=fun q:E×(ℂ×ℝ)=>q.2.1+(q.2.2:ℂ)*b q.1
  let S':=S×ˢ(Set.univ:Set (ℂ×ℝ))
  let O:=S'∩A⁻¹'({0}ᶜ:Set ℂ)
  have hS':IsOpen S':=hS.prod isOpen_univ
  have hA:ContDiffOn ℝ ∞ A S':=
    contDiff_snd.fst.contDiffOn.add
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).contDiffOn).mul
        (hb.comp contDiffOn_fst (fun q hq=>hq.1)))
  have hO:IsOpen O:=hA.continuousOn.isOpen_inter_preimage hS' isOpen_compl_singleton
  let H:=fun q:E×(ℂ×ℝ)=>(q.2.2:ℂ)/A q
  have hnum:ContDiffOn ℝ ∞ (fun q:E×(ℂ×ℝ)=>(q.2.2:ℂ)) O:=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).contDiffOn
  have hAn (q:E×(ℂ×ℝ)) (hq:q∈O):A q≠0:=hq.2
  have hAi:ContDiffOn ℝ ∞ (fun q=> (A q)⁻¹) O:=(hA.mono Set.inter_subset_left).inv hAn
  have hH:ContDiffOn ℝ ∞ H O:=by simpa only [H,div_eq_mul_inv] using hnum.mul hAi
  have hOT (p:E) (hp:p∈S) (z:ℂ×ℝ) (hz:z∈T) : (p,z)∈O:=by
    refine ⟨⟨hp,Set.mem_univ _⟩,?_⟩
    have hpos:(0:ℝ)<‖z.1+(z.2:ℂ)*b p‖:=(by positivity :0<Real.pi/6).trans_le (hgap p hp z hz)
    exact norm_pos_iff.mp hpos
  have hNormT (j:ℤ×ℤ) (hj:j≠0):d5DoubleModeNormalized j∈T:=
    subset_closure ⟨j,hj,rfl⟩
  have hHe (j:ℤ×ℤ) (hj:j≠0) (p:E) (hp:p∈S):
      H (p,d5DoubleModeNormalized j)=d5DoubleMultiplier b j p:=by
    unfold H A d5DoubleMultiplier
    rw [ite_eq_right hj,d5DoubleModeNormalized_eq]
    simp only [d5DoubleModeNormalized,Complex.ofReal_inv]
    have hR:(d5DoubleModeRadius j:ℂ)≠0:=by exact_mod_cast (d5DoubleModeRadius_pos j).ne'
    have hL:=d5DoubleMode_ne (hb' p hp) hj
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    field_simp
  have hs (j:ℤ×ℤ) : ContDiffOn ℝ ∞ (d5DoubleMultiplier b j) S:=by
    by_cases hj:j=0
    · subst j
      rw [show d5DoubleMultiplier b 0=(fun _:E=>0) from funext fun p=>by simp [d5DoubleMultiplier]]
      exact contDiffOn_const
    · exact (hH.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun p hp=>hOT p hp _ (hNormT j hj))).congr (fun p hp=>(hHe j hj p hp).symm)
  refine ⟨hs,?_⟩
  intro l K hK hKS
  let L:=l.map (fun v=>(v,(0:ℂ×ℝ)))
  have hKT:IsCompact (K×ˢT):=hK.prod hT
  have hKO:K×ˢT⊆O:=fun q hq=>hOT q.1 (hKS hq.1) q.2 hq.2
  have hD:=d5IterDirectional_contDiffOn id hO hH L
  obtain ⟨C,hC⟩:=(hKT.image_of_continuousOn (hD.continuousOn.mono hKO)).isBounded.exists_norm_le
  refine ⟨max C 0,0,le_max_right _ _,fun j p hp=>?_⟩
  simp only [pow_zero,mul_one]
  by_cases hj:j=0
  · subst j
    rw [show d5DoubleMultiplier b 0=(fun _:E=>0) from funext fun p=>by simp [d5DoubleMultiplier]]
    change ‖d5Dirs l (0:E→ℂ) p‖≤_
    rw [d5Dirs_zero]
    simp
  · have he:=d5IterDirectional_congr id hS l (fun p hp=>(hHe j hj p hp).symm) (hKS hp)
    change d5Dirs l (d5DoubleMultiplier b j) p=d5Dirs l (fun p=>H (p,d5DoubleModeNormalized j)) p at he
    rw [he,d5Dirs_slice hS hO hH (d5DoubleModeNormalized j)
      (fun p hp=>hOT p hp _ (hNormT j hj)) l (hKS hp)]
    exact (hC _ ⟨(p,d5DoubleModeNormalized j),⟨hp,hNormT j hj⟩,rfl⟩).trans (le_max_left _ _)

end SpectatorDoubleMultiplier

section SpectatorDoubleSynthesis

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def d5DoublePhase (j:ℤ×ℤ) (q:E×(ℝ×ℝ)) : ℂ :=
  d5AxisPhase (-j.1) q.2.1*d5AxisPhase (-j.2) q.2.2

omit [FiniteDimensional ℝ E] in
private theorem d5DoublePhase_smooth (j:ℤ×ℤ):ContDiff ℝ ∞ (d5DoublePhase (E:=E) j) := by
  have h (k:ℤ):ContDiff ℝ ∞ (d5AxisPhase k):=by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact ((h (-j.1)).comp contDiff_snd.fst).mul ((h (-j.2)).comp contDiff_snd.snd)

private def d5DoublePhaseSlope (j:ℤ×ℤ) (v:E×(ℝ×ℝ)) : ℂ :=
  2*(Real.pi:ℂ)*Complex.I*((j.1:ℂ)*(v.2.1:ℂ)+(j.2:ℂ)*(v.2.2:ℂ))

omit [FiniteDimensional ℝ E] in
private theorem d5DoublePhase_dir (j:ℤ×ℤ) (v q:E×(ℝ×ℝ)) :
    d5Directional v (d5DoublePhase j) q=d5DoublePhaseSlope j v*d5DoublePhase j q := by
  let X:(E×(ℝ×ℝ))→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ×ℝ))
  let Y:(E×(ℝ×ℝ))→L[ℝ]ℝ:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ×ℝ))
  have h1:HasFDerivAt (fun z:E×(ℝ×ℝ)=>d5AxisPhase (-j.1) (X z))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*((-j.1:ℤ):ℂ)*d5AxisPhase (-j.1) q.2.1)).comp X) q :=
    by
      have hh:HasFDerivAt (d5AxisPhase (-j.1)) (ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*((-j.1:ℤ):ℂ)*d5AxisPhase (-j.1) q.2.1)) (X q):=
        (d5AxisPhase_deriv (-j.1) q.2.1).hasFDerivAt
      exact hh.comp q X.hasFDerivAt
  have h2:HasFDerivAt (fun z:E×(ℝ×ℝ)=>d5AxisPhase (-j.2) (Y z))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*((-j.2:ℤ):ℂ)*d5AxisPhase (-j.2) q.2.2)).comp Y) q :=
    by
      have hh:HasFDerivAt (d5AxisPhase (-j.2)) (ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*((-j.2:ℤ):ℂ)*d5AxisPhase (-j.2) q.2.2)) (Y q):=
        (d5AxisPhase_deriv (-j.2) q.2.2).hasFDerivAt
      exact hh.comp q Y.hasFDerivAt
  have h:=congrArg (fun L:(E×(ℝ×ℝ))→L[ℝ]ℂ=>L v) (h1.mul h2).fderiv
  change d5Directional v (d5DoublePhase j) q=_ at h
  rw [h]
  simp only [d5DoublePhase,d5DoublePhaseSlope,X,Y,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Int.cast_neg]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem d5DoublePhaseSlope_bound (j:ℤ×ℤ) (v:E×(ℝ×ℝ)) :
    ‖d5DoublePhaseSlope j v‖≤(2*Real.pi*(|v.2.1|+|v.2.2|))*d5DoubleWeight j := by
  have hm:|(j.1:ℝ)|≤d5DoubleWeight j:=by
    unfold d5DoubleWeight
    calc
      _≤1+|(j.1:ℝ)|:=by linarith
      _=(1+|(j.1:ℝ)|)*1:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (j.2:ℝ)]) (by positivity)
  have hn:|(j.2:ℝ)|≤d5DoubleWeight j:=by
    unfold d5DoubleWeight
    calc
      _≤1+|(j.2:ℝ)|:=by linarith
      _=1*(1+|(j.2:ℝ)|):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (j.1:ℝ)]) (by positivity)
  unfold d5DoublePhaseSlope
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one]
  have h:=norm_add_le ((j.1:ℂ)*(v.2.1:ℂ)) ((j.2:ℂ)*(v.2.2:ℂ))
  rw [norm_mul,norm_mul,Complex.norm_intCast,Complex.norm_intCast,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at h
  calc
    _≤2*Real.pi*(|(j.1:ℝ)| * |v.2.1|+|(j.2:ℝ)| * |v.2.2|):=mul_le_mul_of_nonneg_left h (by positivity)
    _≤2*Real.pi*(d5DoubleWeight j * |v.2.1|+d5DoubleWeight j * |v.2.2|):=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hn (abs_nonneg _))) (by positivity)
    _=_:=by ring

omit [FiniteDimensional ℝ E] in
private theorem d5DoublePhase_moderate :
    d5ModeModerate d5DoubleWeight (Set.univ:Set (E×(ℝ×ℝ))) (d5DoublePhase (E:=E)) := by
  refine ⟨fun j=>(d5DoublePhase_smooth j).contDiffOn,?_⟩
  intro l
  induction l with
  | nil=>
    intro K hK hKU
    refine ⟨1,0,by norm_num,fun j q hq=>?_⟩
    change ‖d5DoublePhase j q‖≤_
    simp [d5DoublePhase,d5AxisPhase_norm]
  | cons v l ih=>
    intro K hK hKU
    obtain ⟨C,n,hC,h⟩:=ih K hK hKU
    let D:=2*Real.pi*(|v.2.1|+|v.2.2|)
    refine ⟨D*C,n+1,by positivity,fun j q hq=>?_⟩
    have he:=d5IterDirectional_congr id isOpen_univ l
      (f:=d5Directional v (d5DoublePhase j))
      (g:=fun q=>d5DoublePhaseSlope j v*d5DoublePhase j q)
      (fun q _=>d5DoublePhase_dir j v q) (Set.mem_univ q)
    change ‖d5IterDirectional id l (d5Directional v (d5DoublePhase j)) q‖≤_
    rw [he,d5IterDirectional_const_mul id isOpen_univ l (d5DoublePhaseSlope j v)
      (d5DoublePhase_smooth j).contDiffOn (Set.mem_univ q),norm_mul]
    calc
      _≤(D*d5DoubleWeight j)*(C*(d5DoubleWeight j)^n):=
        mul_le_mul (d5DoublePhaseSlope_bound j v) (h j q hq) (norm_nonneg _) (by
          exact mul_nonneg (by positivity) (d5DoubleWeight_pos _).le)
      _=_:=by rw [pow_succ]; ring

omit [FiniteDimensional ℝ E] in
private theorem d5DoublePhase_moderateOn (S:Set (E×(ℝ×ℝ))) :
    d5ModeModerate d5DoubleWeight S (d5DoublePhase (E:=E)) :=
  ⟨fun j=>(d5DoublePhase_smooth j).contDiffOn,
    fun l K hK _=>d5DoublePhase_moderate.2 l K hK (Set.subset_univ _)⟩

set_option maxHeartbeats 600000 in
private theorem d5DoubleWeight_summable : Summable (fun j:ℤ×ℤ=>(d5DoubleWeight j^2)⁻¹) := by
  let A:=fun k:ℤ=>((1+|(k:ℝ)|)^2)⁻¹
  have hA:Summable A:=d5InvQuadratic_summable
  have hnon : (0:(ℤ×ℤ)→ℝ)≤fun j=>A j.1*A j.2:=fun j=>by change 0≤A j.1*A j.2; unfold A; positivity
  have hprod:Summable (fun j:ℤ×ℤ=>A j.1*A j.2):=by
    apply (summable_prod_of_nonneg (f:=fun j:ℤ×ℤ=>A j.1*A j.2) hnon).mpr
    refine ⟨?_,?_⟩
    · intro j
      change Summable (fun y:ℤ=>A j*A y)
      exact hA.mul_left _
    · change Summable (fun x:ℤ=>∑' y:ℤ,A x*A y)
      have he:(fun x:ℤ=>∑' y:ℤ,A x*A y)=fun x=>A x*(∑' y:ℤ,A y):=
        funext fun x=>tsum_mul_left
      rw [he]
      exact hA.mul_right _
  have he:(fun j:ℤ×ℤ=>(d5DoubleWeight j^2)⁻¹)=(fun j:ℤ×ℤ=>A j.1*A j.2):=by
    funext j
    simp only [d5DoubleWeight,mul_pow,mul_inv_rev,A]
    rw [mul_comm]
  rw [he]
  exact hprod

omit [FiniteDimensional ℝ E] in
private theorem d5Dirs_map {I:Type} (B:I→E) (l:List I) (f:E→ℂ) :
    d5IterDirectional B l f=d5Dirs (l.map B) f := by
  induction l generalizing f with
  | nil=>rfl
  | cons i l ih=>exact ih (d5Directional (B i) f)

omit [FiniteDimensional ℝ E] in
private theorem d5ModeRapid_seriesOK {S:Set E} {F:(ℤ×ℤ)→E→ℂ}
    (hF:d5ModeRapid d5DoubleWeight S F) {I:Type} (B:I→E) :
    d5DirectionalSeriesOK B S F := by
  refine ⟨hF.1,fun l K hK hKS=>?_⟩
  obtain ⟨C,hC,h⟩:=hF.2 (l.map B) K hK hKS 2
  refine ⟨fun j=>C*(d5DoubleWeight j^2)⁻¹,d5DoubleWeight_summable.mul_left C,fun j q hq=>?_⟩
  rw [d5Dirs_map]
  change ‖d5Dirs (l.map B) (F j) q‖≤C*(d5DoubleWeight j^2)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (d5DoubleWeight_pos _) 2)]
  simpa only [mul_comm] using h j q hq

private def d5DoubleSynth (c:(ℤ×ℤ)→E→ℂ) (q:E×(ℝ×ℝ)) : ℂ:=
  ∑' j:ℤ×ℤ,d5DoublePhase j q*c j q.1

private theorem d5DoubleSynth_smooth {S:Set E} (hS:IsOpen S)
    {c:(ℤ×ℤ)→E→ℂ} (hc:d5ModeRapid d5DoubleWeight S c) :
    ContDiffOn ℝ ∞ (d5DoubleSynth c) (S×ˢ(Set.univ:Set (ℝ×ℝ))) := by
  let B:=Module.finBasis ℝ (E×(ℝ×ℝ))
  have h := d5ModeRapid_mulModerate (fun j=>(d5DoubleWeight_pos j).le)
    (hS.prod isOpen_univ) (d5ModeRapid_fst hS (V:=ℝ×ℝ) hc)
      (d5DoublePhase_moderateOn (S×ˢ(Set.univ:Set (ℝ×ℝ))))
  have he : (fun q:E×(ℝ×ℝ)=>∑' j:ℤ×ℤ,c j q.1*d5DoublePhase j q)=d5DoubleSynth c := by
    funext q
    apply tsum_congr
    intro j
    exact mul_comm _ _
  rw [←he]
  exact d5DirectionalSeries_smooth B (hS.prod isOpen_univ) (d5ModeRapid_seriesOK h B)

end SpectatorDoubleSynthesis

section SpectatorDoubleReconstruction

open MeasureTheory intervalIntegral

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem d5DoubleCoeff_summable {S:Set E} (hS:IsOpen S)
    {f:E×(ℝ×ℝ)→ℂ} (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (hper:∀ p∈S,d5AxisAutomorphy 0 (fun q=>f (p,q))) {p:E} (hp:p∈S) :
    Summable (fun j=>‖d5DoubleCoeff f j p‖) := by
  have hR:=d5DoubleCoeff_rapid hS hf hper
  obtain ⟨C,hC,h⟩:=hR.2 [] {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) 2
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (d5DoubleWeight_summable.mul_left C)
  intro j
  change ‖d5DoubleCoeff f j p‖≤C*(d5DoubleWeight j^2)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (d5DoubleWeight_pos _) 2)]
  simpa only [d5Dirs,d5IterDirectional,mul_comm] using h j p (Set.mem_singleton _)

private theorem d5DoubleCoeff_reconstruct {S:Set E} (hS:IsOpen S)
    {f:E×(ℝ×ℝ)→ℂ} (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (hper:∀ p∈S,d5AxisAutomorphy 0 (fun q=>f (p,q))) {p:E} (hp:p∈S) (q:ℝ×ℝ) :
    f (p,q)=d5DoubleSynth (d5DoubleCoeff f) (p,q) := by
  have hF:ContDiff ℝ ∞ (fun q:ℝ×ℝ=>f (p,q)):=by
    rw [←contDiffOn_univ]
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun q hq=>⟨hp,hq⟩)
  let A (m:ℤ) := d5AxisCoeff (fun q=>f (p,q)) m
  have hA (m:ℤ):A m q.2=∑' n:ℤ,d5AxisPhase (-n) q.2*d5DoubleCoeff f (m,n) p:=by
    let G:=fun z:ℝ×ℝ=>A m z.1
    have hG:ContDiff ℝ ∞ G:=(d5AxisCoeff_smooth hF m).comp contDiff_fst
    have hGper:d5AxisAutomorphy 0 G:=by
      constructor
      · intro x y
        exact d5FlatInput_periodic hper m p hp x
      · intro x y
        simp [G]
    have he:=d5Axis_fourier_reconstruct hG hGper q.2 0
    change A m q.2=∑' n:ℤ,d5AxisPhase (-n) q.2*d5AxisCoeff G n 0 at he
    exact he
  let F:=fun j:ℤ×ℤ=>d5DoublePhase j (p,q)*d5DoubleCoeff f j p
  have hSsum:Summable F:=by
    apply Summable.of_norm
    simpa only [F,d5DoublePhase,norm_mul,d5AxisPhase_norm,one_mul] using
      d5DoubleCoeff_summable hS hf hper hp
  calc
    _=∑' m:ℤ,d5AxisPhase (-m) q.1*A m q.2:=d5Axis_fourier_reconstruct hF (hper p hp) q.1 q.2
    _=∑' m:ℤ,∑' n:ℤ,F (m,n):=by
      apply tsum_congr
      intro m
      rw [hA,←tsum_mul_left]
      apply tsum_congr
      intro n
      simp [F,d5DoublePhase,mul_assoc]
    _=∑' j:ℤ×ℤ,F j:=hSsum.tsum_prod.symm
    _=d5DoubleSynth (d5DoubleCoeff f) (p,q):=rfl

end SpectatorDoubleReconstruction

section SpectatorModalIdentity

open MeasureTheory intervalIntegral

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

omit [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P] in
private theorem d5FlatCenteredCoeff {f:ℤ→P×ℝ→ℂ} {U:Set P}
    (hf:d5IndexedSchwartzClass U f) {p:P} (hp:p∈U) (j:ℤ×ℤ) (hj:j≠0) :
    d5ParamFourierCoeff (d5FlatCenteredInput f j.1) j.2 p=d5ParamFourierCoeff (f j.1) j.2 p := by
  by_cases hm:j.1=0
  · have hn:j.2≠0:=fun h=>hj (Prod.ext hm h)
    unfold d5ParamFourierCoeff
    simp only [d5FlatCenteredInput,hm,ite_true,mul_sub]
    have hphase:Continuous (d5AxisPhase j.2):=
      continuous_iff_continuousAt.mpr fun t=>(d5AxisPhase_deriv j.2 t).continuousAt
    have hsub:=intervalIntegral.integral_sub
      (a:=0) (b:=1) (μ:=volume)
      (hphase.mul (d5CR_slice_smooth (hf.1 0) hp).continuous).continuousOn.intervalIntegrable
      (hphase.mul (continuous_const (y:=d5FlatMean (f 0) p))).continuousOn.intervalIntegrable
    change (∫ t in (0:ℝ)..1,d5AxisPhase j.2 t*f 0 (p,t)-
      d5AxisPhase j.2 t*d5FlatMean (f 0) p) =
      (∫ t in (0:ℝ)..1,d5AxisPhase j.2 t*f 0 (p,t))-
      (∫ t in (0:ℝ)..1,d5AxisPhase j.2 t*d5FlatMean (f 0) p) at hsub
    rw [hsub,intervalIntegral.integral_mul_const]
    have he:=d5Phase_orthogonality 0 j.2
    simp only [neg_zero,show d5AxisPhase 0=(fun _=>1) by funext t; simp [d5AxisPhase],
      mul_one,ite_eq_right hn] at he
    rw [he,zero_mul,sub_zero]
  · rw [show d5FlatCenteredInput f j.1=f j.1 from funext fun q=>by simp [d5FlatCenteredInput,hm]]

private theorem d5FlatMode_doubleCoeff_ode {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hbre:∀ p∈U,|(b p).re|<3*Real.pi/2)
    (hbim:∀ p∈U,|(b p).im|<2*Real.pi)
    {F:ℤ→P×ℝ→ℂ} (hf:d5IndexedSchwartzClass U F)
    (hper:∀ k,∀ p∈U,Function.Periodic (fun y=>F k (p,y)) 1)
    {p:P} (hp:p∈U) (j:ℤ×ℤ) :
    (d5DoubleModeLinear j+b p)*d5ParamFourierCoeff (d5FlatModeSolution b F j.1) j.2 p=
      d5ParamFourierCoeff (d5FlatCenteredInput F j.1) j.2 p := by
  let g:=d5FlatModeSolution b F j.1
  have hg:= (d5FlatModeSolution_class hU hb hbre hbim hf).1 j.1
  have hgper (p:P) (hp:p∈U):Function.Periodic (fun y=>g (p,y)) 1:=
    d5FlatModeSolution_periodic (b:=b) hper j.1 (p:=p) hp
  have hphase:Continuous (d5AxisPhase j.2):=
    continuous_iff_continuousAt.mpr fun t=>(d5AxisPhase_deriv j.2 t).continuousAt
  have hVert:Continuous (fun t:ℝ=>d5Directional (0,1) g (p,t)):=
    (d5CR_slice_smooth (d5CR_constDir (hU.prod isOpen_univ) hg (0,1)) hp).continuous
  have hG:Continuous (fun t:ℝ=>g (p,t)):=(d5CR_slice_smooth hg hp).continuous
  let a:=d5FlatModeFrequency (b p) j.1
  have hInt : d5ParamFourierCoeff (d5FlatCenteredInput F j.1) j.2 p =
      d5ParamFourierCoeff (d5Directional (0,1) g) j.2 p+a*d5ParamFourierCoeff g j.2 p := by
    unfold d5ParamFourierCoeff
    rw [←intervalIntegral.integral_const_mul]
    have hadd := intervalIntegral.integral_add (a:=0) (b:=1) (μ:=volume)
      (hphase.mul hVert).continuousOn.intervalIntegrable
        ((continuous_const (y:=a)).mul (hphase.mul hG)).continuousOn.intervalIntegrable
    change (∫ t in (0:ℝ)..1,d5AxisPhase j.2 t*d5Directional (0,1) g (p,t)+
      a*(d5AxisPhase j.2 t*g (p,t)))=
      (∫ t in (0:ℝ)..1,d5AxisPhase j.2 t*d5Directional (0,1) g (p,t))+
        (∫ t in (0:ℝ)..1,a*(d5AxisPhase j.2 t*g (p,t))) at hadd
    rw [←hadd]
    apply intervalIntegral.integral_congr
    intro t ht
    have he:=d5FlatModeSolution_ode hU hb hbre hbim hf hper j.1 hp t
    change deriv (fun y=>g (p,y)) t+a*g (p,t)=_ at he
    rw [←d5Directional_vertical_eq hU hg hp] at he
    change d5AxisPhase j.2 t*d5FlatCenteredInput F j.1 (p,t)=
      d5AxisPhase j.2 t*d5Directional (0,1) g (p,t)+a*(d5AxisPhase j.2 t*g (p,t))
    rw [←he]
    ring
  rw [hInt,d5ParamFourierCoeff_verticalDeriv hU hg.1
    (fun p hp t=>hgper p hp t) j.2 hp]
  change _=(2*(Real.pi:ℂ)*Complex.I*(j.2:ℂ))*d5ParamFourierCoeff g j.2 p+
    a*d5ParamFourierCoeff g j.2 p
  simp only [a,d5FlatModeFrequency,d5DoubleModeLinear]
  ring

private theorem d5FlatAxisSolve_spectralCoeff {U:Set P} (hU:IsOpen U) {b:P→ℂ}
    (hb:d5CoeffSmooth U b) (hbn:∀ p∈U,‖b p‖<3*Real.pi/2)
    {f:P×(ℝ×ℝ)→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f)
    (ha:∀ p∈U,d5AxisAutomorphy 0 (fun q=>f (p,q))) {p:P} (hp:p∈U) (j:ℤ×ℤ) :
    d5DoubleCoeff (d5FlatAxisSolve b f) j p =
      d5DoubleMultiplier b j p*d5DoubleCoeff f j p := by
  have hbre (p:P) (hp:p∈U):|(b p).re|<3*Real.pi/2:=(Complex.abs_re_le_norm _).trans_lt (hbn p hp)
  have hbim (p:P) (hp:p∈U):|(b p).im|<2*Real.pi:=
    ((Complex.abs_im_le_norm _).trans_lt (hbn p hp)).trans (by linarith [Real.pi_pos])
  let F:=d5ParamAxisCoeff f
  have hF:d5IndexedSchwartzClass U F:=d5FlatInput_indexedSchwartz hU hf ha
  have hFper (k:ℤ) (p:P) (hp:p∈U):Function.Periodic (fun y=>F k (p,y)) 1:=
    d5FlatInput_periodic ha k p hp
  let g:=d5FlatModeSolution b F
  have hg:d5IndexedSchwartzClass U g:=d5FlatModeSolution_class hU hb hbre hbim hF
  have he : d5DoubleCoeff (d5FlatAxisSolve b f) j p=d5ParamFourierCoeff (g j.1) j.2 p := by
    unfold d5DoubleCoeff d5ParamFourierCoeff
    apply intervalIntegral.integral_congr
    intro y hy
    change d5AxisPhase j.2 y*d5AxisCoeff (fun q=>d5FlatSynth g 0 0 (p,q)) j.1 y=
      d5AxisPhase j.2 y*g j.1 (p,y)
    rw [d5FlatSynth_coeff hU hg hp]
  rw [he]
  by_cases hj:j=0
  · subst j
    have h0:=d5FlatModeSolution_meanZero hU hb hbre hbim hF hFper hp
    change d5FlatMean (g 0) p=0 at h0
    simpa [d5ParamFourierCoeff,d5FlatMean,d5AxisPhase,d5DoubleMultiplier] using h0
  · have hL:=d5DoubleMode_ne (hbn p hp) hj
    have hh:=d5FlatMode_doubleCoeff_ode hU hb hbre hbim hF hFper hp j
    rw [d5FlatCenteredCoeff hF hp j hj] at hh
    change (d5DoubleModeLinear j+b p)*d5ParamFourierCoeff (g j.1) j.2 p=
      d5DoubleCoeff f j p at hh
    rw [d5DoubleMultiplier,ite_eq_right hj,←hh,←mul_assoc,inv_mul_cancel₀ hL,one_mul]

end SpectatorModalIdentity

section RealSpectatorFlatResolution

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The same pointwise flat-rectangle inverse is jointly smooth in
arbitrary real spectator variables. The double Fourier multiplier
argument is what supplies joint regularity, not a separate smooth
choice for each spectator value. -/
private theorem d5FlatAxisSolve_spectral {S:Set E} (_hS:IsOpen S)
    {b:E→ℂ} (_hb:ContDiffOn ℝ ∞ b S) (hbn:∀ p∈S,‖b p‖<3*Real.pi/2)
    {f:E×(ℝ×ℝ)→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (ha:∀ p∈S,d5AxisAutomorphy 0 (fun q=>f (p,q))) :
    Set.EqOn (d5FlatAxisSolve b f)
      (d5DoubleSynth (fun j p=>d5DoubleMultiplier b j p*d5DoubleCoeff f j p))
        (S×ˢ(Set.univ:Set (ℝ×ℝ))) := by
  intro q hq
  let p:=q.1
  have hp:p∈S:=hq.1
  let F:=fun z:ℂ×(ℝ×ℝ)=>f (p,z.2)
  let B:=fun _:ℂ=>b p
  have hF0:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>f (p,z)):=by
    rw [←contDiffOn_univ]
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun q hq=>⟨hp,hq⟩)
  have hF:d5CRSmooth ((Set.univ:Set ℂ)×ˢ(Set.univ:Set (ℝ×ℝ))) F := by
    apply d5CR_of_fibers (isOpen_univ.prod isOpen_univ) (hF0.comp contDiff_snd).contDiffOn
    intro z hz
    change DifferentiableAt ℂ (fun _:ℂ=>f (p,z.2)) z.1
    exact differentiableAt_const _
  have hB:d5CoeffSmooth (Set.univ:Set ℂ) B:=⟨contDiffOn_const,differentiableOn_const _⟩
  have hBre (z:ℂ) (hz:z∈(Set.univ:Set ℂ)):|(B z).re|<3*Real.pi/2:=
    (Complex.abs_re_le_norm _).trans_lt (hbn p hp)
  have hBim (z:ℂ) (hz:z∈(Set.univ:Set ℂ)):|(B z).im|<2*Real.pi:=
    ((Complex.abs_im_le_norm _).trans_lt (hbn p hp)).trans (by linarith [Real.pi_pos])
  have hBn (z:ℂ) (hz:z∈(Set.univ:Set ℂ)):‖B z‖<3*Real.pi/2:=hbn p hp
  have hFa (z:ℂ) (hz:z∈(Set.univ:Set ℂ)):d5AxisAutomorphy 0 (fun q=>F (z,q)):=ha p hp
  have hu:=d5FlatAxisSolve_exact isOpen_univ hB hBre hBim hF hFa
  have hRec:=d5DoubleCoeff_reconstruct isOpen_univ hu.1.1
    (fun z hz=>(hu.2 z hz).1) (p:=(0:ℂ)) (Set.mem_univ _) q.2
  have he : d5FlatAxisSolve B F ((0:ℂ),q.2)=d5FlatAxisSolve b f q:=by
    rcases q with ⟨x,y⟩
    rfl
  rw [he] at hRec
  rw [hRec]
  apply tsum_congr
  intro j
  have hC:=d5FlatAxisSolve_spectralCoeff isOpen_univ hB hBn hF hFa
    (p:=(0:ℂ)) (Set.mem_univ _) j
  change d5DoublePhase j ((0:ℂ),q.2)*d5DoubleCoeff (d5FlatAxisSolve B F) j 0=
    d5DoublePhase j q*(d5DoubleMultiplier b j q.1*d5DoubleCoeff f j q.1)
  rw [hC]
  rfl

private theorem d5FlatAxisSolve_realSmooth {S:Set E} (hS:IsOpen S)
    {b:E→ℂ} (hb:ContDiffOn ℝ ∞ b S) (hbn:∀ p∈S,‖b p‖<3*Real.pi/2)
    {f:E×(ℝ×ℝ)→ℂ}
    (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (ha:∀ p∈S,d5AxisAutomorphy 0 (fun q=>f (p,q))) :
    ContDiffOn ℝ ∞ (d5FlatAxisSolve b f) (S×ˢ(Set.univ:Set (ℝ×ℝ))) := by
  have hR:=d5DoubleCoeff_rapid hS hf ha
  have hm:=d5DoubleMultiplier_moderate hS hb hbn
  have hC:d5ModeRapid d5DoubleWeight S (fun j p=>d5DoubleMultiplier b j p*d5DoubleCoeff f j p) := by
    have h:=d5ModeRapid_mulModerate (fun j=>(d5DoubleWeight_pos j).le) hS hR hm
    rw [show (fun j p=>d5DoubleMultiplier b j p*d5DoubleCoeff f j p)=
      (fun j p=>d5DoubleCoeff f j p*d5DoubleMultiplier b j p) from funext fun j=>funext fun p=>mul_comm _ _]
    exact h
  exact (d5DoubleSynth_smooth hS hC).congr (d5FlatAxisSolve_spectral hS hb hbn hf ha)

variable {P W:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private def d5FlatSpectatorSolve (b:P→ℂ) (f:P×(W×(ℝ×ℝ))→ℂ) (q:P×(W×(ℝ×ℝ))) : ℂ :=
  d5FlatAxisSolve (fun p:P×W=>b p.1) (fun z:(P×W)×(ℝ×ℝ)=>f (z.1.1,(z.1.2,z.2)))
    ((q.1,q.2.1),q.2.2)

private theorem d5FlatSpectatorSolve_cr {U:Set P} (hU:IsOpen U)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (hbn:∀ p∈U,‖b p‖<3*Real.pi/2)
    {f:P×(W×(ℝ×ℝ))→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (W×(ℝ×ℝ)))) f)
    (ha:∀ p∈U,∀ w:W,d5AxisAutomorphy 0 (fun q=>f (p,(w,q)))) :
    d5CRSmooth (U×ˢ(Set.univ:Set (W×(ℝ×ℝ)))) (d5FlatSpectatorSolve b f) := by
  let U':=U×ˢ(Set.univ:Set W)
  let B:=fun p:P×W=>b p.1
  let F:=fun z:(P×W)×(ℝ×ℝ)=>f (z.1.1,(z.1.2,z.2))
  have hU':IsOpen U':=hU.prod isOpen_univ
  have hB:ContDiffOn ℝ ∞ B U':=hb.1.comp contDiffOn_fst (fun q hq=>hq.1)
  have hBn (p:P×W) (hp:p∈U'):‖B p‖<3*Real.pi/2:=hbn p.1 hp.1
  have hF:ContDiffOn ℝ ∞ F (U'×ˢ(Set.univ:Set (ℝ×ℝ))) :=
    hf.1.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn
      (fun q hq=>⟨hq.1.1,Set.mem_univ _⟩)
  have hFa (p:P×W) (hp:p∈U'):d5AxisAutomorphy 0 (fun q=>F (p,q)):=ha p.1 hp.1 p.2
  have hUsolve:=d5FlatAxisSolve_realSmooth hU' hB hBn hF hFa
  apply d5CR_of_fibers (hU.prod isOpen_univ)
    (hUsolve.comp ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd).contDiffOn
      (fun q hq=>⟨⟨hq.1,Set.mem_univ _⟩,Set.mem_univ _⟩))
  intro q hq
  let G:=fun z:P×(ℝ×ℝ)=>f (z.1,(q.2.1,z.2))
  have hG:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) G:=by
    apply d5CR_of_fibers (hU.prod isOpen_univ)
      (hf.1.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
        (fun z hz=>⟨hz.1,Set.mem_univ _⟩))
    intro z hz
    exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hf
      (show (z.1,(q.2.1,z.2))∈U×ˢ(Set.univ:Set (W×(ℝ×ℝ))) from ⟨hz.1,Set.mem_univ _⟩)
  have hga (p:P) (hp:p∈U):d5AxisAutomorphy 0 (fun z=>G (p,z)):=ha p hp q.2.1
  have hBre (p:P) (hp:p∈U):|(b p).re|<3*Real.pi/2:=(Complex.abs_re_le_norm _).trans_lt (hbn p hp)
  have hBim (p:P) (hp:p∈U):|(b p).im|<2*Real.pi:=
    ((Complex.abs_im_le_norm _).trans_lt (hbn p hp)).trans (by linarith [Real.pi_pos])
  have hgsolve:=d5FlatAxisSolve_exact hU hb hBre hBim hG hga
  exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hgsolve.1
    (show (q.1,q.2.2)∈U×ˢ(Set.univ:Set (ℝ×ℝ)) from ⟨hq.1,Set.mem_univ _⟩)

end RealSpectatorFlatResolution

section FlatAxisUniqueness

open MeasureTheory intervalIntegral

private theorem d5FlatAxis_kernel {b:ℂ} (hb:‖b‖<3*Real.pi/2)
    {f:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy 0 f)
    (hz:d5AxisTwistedDolbeault 0 b f=0)
    (hmean:(∫ y in (0:ℝ)..1,d5AxisCoeff f 0 y)=0) : f=0 := by
  have h (r:ℤ):d5AxisCoeff f r 0=0:=by
    by_contra hc
    have hker:=d5AxisTwistedKernel_coeff hf ha hz r
    have hper:=d5AxisCoeff_shift_int ha r 1 0
    simp only [Int.cast_one,zero_add,mul_zero,add_zero] at hper
    have h1:=hker 1
    rw [hper] at h1
    have he:Complex.exp (-(2*(Real.pi:ℂ)*(r:ℂ)+b))=1:=by
      apply mul_right_cancel₀ hc
      simpa [d5ComplexGaussian] using h1.symm
    obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp he
    have hL:d5DoubleModeLinear (r,n)+b=0:=by
      unfold d5DoubleModeLinear
      linear_combination -hn
    have hrn:(r,n)=(0:ℤ×ℤ):=by
      by_contra hne
      exact d5DoubleMode_ne hb hne hL
    have hr:r=0:=congrArg Prod.fst hrn
    have hnn:n=0:=congrArg Prod.snd hrn
    subst r
    subst n
    have hb0:b=0:=by simpa [d5DoubleModeLinear] using hL
    have hconst (y:ℝ):d5AxisCoeff f 0 y=d5AxisCoeff f 0 0:=by
      simpa [d5ComplexGaussian,hb0] using hker y
    simp_rw [hconst] at hmean
    exact hc (by simpa using hmean)
  funext q
  rw [d5Axis_fourier_reconstruct hf ha q.1 q.2]
  have hcoeff (r:ℤ):d5AxisCoeff f r q.2=0:=by
    rw [d5AxisTwistedKernel_coeff hf ha hz r q.2,h r,mul_zero]
  simp_rw [hcoeff,mul_zero]
  simp

private theorem d5FlatAxisDiff_sub (b:ℂ) {f g:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) :
    d5AxisTwistedDolbeault 0 b (fun q=>f q-g q)=
      (fun q=>d5AxisTwistedDolbeault 0 b f q-d5AxisTwistedDolbeault 0 b g q) := by
  funext q
  unfold d5AxisTwistedDolbeault d5AxisDolbeault d5AxisDx d5AxisDy
  rw [fderiv_fun_sub (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]
  simp only [_root_.sub_apply]
  ring

private theorem d5FlatAxisMean_sub {f g:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) :
    (∫ y in (0:ℝ)..1,d5AxisCoeff (fun q=>f q-g q) 0 y)=
      (∫ y in (0:ℝ)..1,d5AxisCoeff f 0 y)-(∫ y in (0:ℝ)..1,d5AxisCoeff g 0 y) := by
  have he (y:ℝ):d5AxisCoeff (fun q=>f q-g q) 0 y=d5AxisCoeff f 0 y-d5AxisCoeff g 0 y:=by
    unfold d5AxisCoeff
    have h1:IntervalIntegrable (fun t:ℝ=>d5AxisPhase 0 t*f (t,y)) volume 0 1:=
      ((continuous_iff_continuousAt.mpr fun x=>(d5AxisPhase_deriv 0 x).continuousAt).mul
        (hf.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have h2:IntervalIntegrable (fun t:ℝ=>d5AxisPhase 0 t*g (t,y)) volume 0 1:=
      ((continuous_iff_continuousAt.mpr fun x=>(d5AxisPhase_deriv 0 x).continuousAt).mul
        (hg.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub h1 h2
  simp_rw [he]
  exact intervalIntegral.integral_sub ((d5AxisCoeff_smooth hf 0).continuous.intervalIntegrable _ _)
    ((d5AxisCoeff_smooth hg 0).continuous.intervalIntegrable _ _)

/-- The chosen normalization is a true unique solution to the flat
relative equation. This proves its linearity and commutation with
other independent relative coordinates once joint smoothness is known. -/
private theorem d5FlatAxis_unique {b:ℂ} (hb:‖b‖<3*Real.pi/2)
    {f g:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (hfa:d5AxisAutomorphy 0 f) (hga:d5AxisAutomorphy 0 g)
    (he:d5AxisTwistedDolbeault 0 b f=d5AxisTwistedDolbeault 0 b g)
    (hmean:(∫ y in (0:ℝ)..1,d5AxisCoeff f 0 y)=(∫ y in (0:ℝ)..1,d5AxisCoeff g 0 y)) :
    f=g := by
  have hz : d5AxisTwistedDolbeault 0 b (fun q=>f q-g q)=0:=by
    rw [d5FlatAxisDiff_sub b hf hg,he]
    funext q; simp
  have ha:d5AxisAutomorphy 0 (fun q=>f q-g q):=by
    constructor
    · intro x y
      change f (x+1,y)-g (x+1,y)=f (x,y)-g (x,y)
      rw [hfa.1,hga.1]
    · intro x y
      have h1:=hfa.2 x y
      have h2:=hga.2 x y
      simp only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at h1 h2 ⊢
      rw [h1,h2]
  have h0:=d5FlatAxis_kernel hb (hf.sub hg) ha hz (by rw [d5FlatAxisMean_sub hf hg,hmean,sub_self])
  funext q
  exact sub_eq_zero.mp (congrFun h0 q)

end FlatAxisUniqueness

section FlatAxisSliceLinear

open MeasureTheory intervalIntegral

private def d5FlatScalarMean (f:ℝ×ℝ→ℂ) : ℂ :=
  ∫ y in (0:ℝ)..1,d5AxisCoeff f 0 y

private theorem d5FlatScalarMean_add {f g:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) :
    d5FlatScalarMean (fun q=>f q+g q)=d5FlatScalarMean f+d5FlatScalarMean g := by
  unfold d5FlatScalarMean
  simp_rw [d5AxisCoeff_add f g 0 _ hf.continuous hg.continuous]
  exact intervalIntegral.integral_add ((d5AxisCoeff_smooth hf 0).continuous.intervalIntegrable _ _)
    ((d5AxisCoeff_smooth hg 0).continuous.intervalIntegrable _ _)

private theorem d5FlatScalarMean_mul (c:ℂ) (f:ℝ×ℝ→ℂ) :
    d5FlatScalarMean (fun q=>c*f q)=c*d5FlatScalarMean f := by
  unfold d5FlatScalarMean
  simp_rw [d5AxisCoeff_const_mul]
  exact intervalIntegral.integral_const_mul _ _

private theorem d5FlatScalarMean_const (c:ℂ) : d5FlatScalarMean (fun _:ℝ×ℝ=>c)=c := by
  simp [d5FlatScalarMean,d5AxisCoeff,d5AxisPhase]

private theorem d5FlatAxisDiff_add (b:ℂ) {f g:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) :
    d5AxisTwistedDolbeault 0 b (fun q=>f q+g q)=
      (fun q=>d5AxisTwistedDolbeault 0 b f q+d5AxisTwistedDolbeault 0 b g q) := by
  funext q
  unfold d5AxisTwistedDolbeault d5AxisDolbeault d5AxisDx d5AxisDy
  rw [fderiv_fun_add (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]
  simp only [_root_.add_apply]
  ring

private theorem d5FlatAxisDiff_mul (b c:ℂ) {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) :
    d5AxisTwistedDolbeault 0 b (fun q=>c*f q)=(fun q=>c*d5AxisTwistedDolbeault 0 b f q) := by
  funext q
  unfold d5AxisTwistedDolbeault d5AxisDolbeault d5AxisDx d5AxisDy
  rw [fderiv_const_mul (hf.differentiable (by simp) q) c]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

private theorem d5FlatAxisDiff_const (b c:ℂ) :
    d5AxisTwistedDolbeault 0 b (fun _:ℝ×ℝ=>c)=fun _=>b*c := by
  funext q
  simp [d5AxisTwistedDolbeault,d5AxisDolbeault,d5AxisDx,d5AxisDy]

private theorem d5FlatAxisDiff_smooth (b:ℂ) {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (d5AxisTwistedDolbeault 0 b f) := by
  unfold d5AxisTwistedDolbeault d5AxisDolbeault
  simp only [Int.cast_zero,mul_zero,zero_mul,add_zero]
  exact ((d5AxisDy_smooth hf).sub (contDiff_const.mul (d5AxisDx_smooth hf))).add (contDiff_const.mul hf)

private theorem d5FlatAxisDiff_periodic (b:ℂ) {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy 0 f) :
    d5AxisAutomorphy 0 (d5AxisTwistedDolbeault 0 b f) := by
  have hx := d5AxisDxN_periodic hf ha.1 1
  have hy := d5AxisDyN_automorphy hf ha 1
  have hxY (x y:ℝ):d5AxisDx f (x,y+1)=d5AxisDx f (x,y):=by
    have h1:=d5AxisDx_deriv (hf.differentiable (by simp)) x (y+1)
    rw [show (fun t:ℝ=>f (t,y+1))=(fun t:ℝ=>f (t,y)) from funext fun t=>by simpa using ha.2 t y] at h1
    exact h1.unique (d5AxisDx_deriv (hf.differentiable (by simp)) x y)
  constructor
  · intro x y
    have hX:d5AxisDx f (x+1,y)=d5AxisDx f (x,y):=hx x y
    have hY:d5AxisDy f (x+1,y)=d5AxisDy f (x,y):=hy.1 x y
    simp [d5AxisTwistedDolbeault,d5AxisDolbeault,hX,hY,ha.1]
  · intro x y
    have hY:d5AxisDy f (x,y+1)=d5AxisDy f (x,y):=by simpa [d5AxisDyN] using hy.2 x y
    have hF:f (x,y+1)=f (x,y):=by simpa using ha.2 x y
    simp [d5AxisTwistedDolbeault,d5AxisDolbeault,hxY,hY,hF]

private theorem d5FlatAxisDiff_mean (b:ℂ) {f:ℝ×ℝ→ℂ}
    (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy 0 f) :
    d5FlatScalarMean (d5AxisTwistedDolbeault 0 b f)=b*d5FlatScalarMean f := by
  let F:=d5AxisCoeff f 0
  have hS:ContDiff ℝ ∞ F:=d5AxisCoeff_smooth hf 0
  have hS' : Continuous (deriv F):=hS.continuous_deriv (by simp)
  have he (y:ℝ):d5AxisCoeff (d5AxisTwistedDolbeault 0 b f) 0 y=deriv F y+b*F y:=by
    rw [show d5AxisCoeff (d5AxisTwistedDolbeault 0 b f) 0 y=
      d5AxisCoeff (d5AxisDolbeault 0 f) 0 y+d5AxisCoeff (fun z=>b*f z) 0 y from
      d5AxisCoeff_add _ _ 0 y (by unfold d5AxisDolbeault; exact (((d5AxisDy_smooth hf).continuous).sub (continuous_const.mul (d5AxisDx_smooth hf).continuous)).add (by fun_prop)) (continuous_const.mul hf.continuous)]
    rw [d5AxisCoeff_Dolbeault hf ha,d5AxisCoeff_const_mul]
    simp [F]
  unfold d5FlatScalarMean
  simp_rw [he]
  have hadd:=intervalIntegral.integral_add (μ:=volume) (a:=0) (b:=1)
    (hS'.intervalIntegrable 0 1)
    (((continuous_const (y:=b)).mul hS.continuous).intervalIntegrable 0 1)
  change (∫ y in (0:ℝ)..1,deriv F y+b*F y)=
    (∫ y in (0:ℝ)..1,deriv F y)+(∫ y in (0:ℝ)..1,b*F y) at hadd
  rw [hadd,intervalIntegral.integral_const_mul]
  have hp:F 1=F 0:=by
    have h:=d5AxisCoeff_shift_int ha 0 1 0
    simpa [F] using h
  have hd:=intervalIntegral.integral_deriv_eq_sub (f:=F) (a:=0) (b:=1)
    (fun t _=>hS.differentiable (by simp) t) (hS'.intervalIntegrable 0 1)
  rw [hd,hp,sub_self,zero_add]

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem d5FlatAxisSolve_slice_exact (b:E→ℂ) (f:E×(ℝ×ℝ)→ℂ) (p:E)
    (hbn:‖b p‖<3*Real.pi/2) (hf:ContDiff ℝ ∞ (fun q:ℝ×ℝ=>f (p,q)))
    (ha:d5AxisAutomorphy 0 (fun q=>f (p,q))) :
    ContDiff ℝ ∞ (fun q=>d5FlatAxisSolve b f (p,q)) ∧
    d5AxisAutomorphy 0 (fun q=>d5FlatAxisSolve b f (p,q)) ∧
    d5AxisTwistedDolbeault 0 (b p) (fun q=>d5FlatAxisSolve b f (p,q))=
      (fun q=>f (p,q)-d5FlatAxisProject f p) ∧
    d5FlatAxisProject (d5FlatAxisSolve b f) p=0 := by
  let F:=fun z:ℂ×(ℝ×ℝ)=>f (p,z.2)
  let B:=fun _:ℂ=>b p
  have hF:d5CRSmooth ((Set.univ:Set ℂ)×ˢ(Set.univ:Set (ℝ×ℝ))) F:=by
    apply d5CR_of_fibers (isOpen_univ.prod isOpen_univ) (hf.comp contDiff_snd).contDiffOn
    intro z hz
    change DifferentiableAt ℂ (fun _:ℂ=>f (p,z.2)) z.1
    exact differentiableAt_const _
  have hB:d5CoeffSmooth (Set.univ:Set ℂ) B:=⟨contDiffOn_const,differentiableOn_const _⟩
  have hBre (z:ℂ) (hz:z∈(Set.univ:Set ℂ)):|(B z).re|<3*Real.pi/2:=
    (Complex.abs_re_le_norm _).trans_lt hbn
  have hBim (z:ℂ) (hz:z∈(Set.univ:Set ℂ)):|(B z).im|<2*Real.pi:=
    ((Complex.abs_im_le_norm _).trans_lt hbn).trans (by linarith [Real.pi_pos])
  have hu:=d5FlatAxisSolve_exact isOpen_univ hB hBre hBim hF (fun z hz=>ha)
  have h0:=hu.2 0 (Set.mem_univ _)
  exact ⟨d5CR_slice_smooth hu.1 (Set.mem_univ (0:ℂ)),h0.1,funext h0.2.1,h0.2.2⟩

end FlatAxisSliceLinear

section FlatScalarNormalized

private def d5FlatScalarSolve (b:ℂ) (f:ℝ×ℝ→ℂ) : ℝ×ℝ→ℂ :=
  fun q=>d5FlatAxisSolve (fun _:ℂ=>b) (fun z:ℂ×(ℝ×ℝ)=>f z.2) (0,q)

private theorem d5FlatScalarSolve_exact {b:ℂ} (hb:‖b‖<3*Real.pi/2)
    {f:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy 0 f) :
    ContDiff ℝ ∞ (d5FlatScalarSolve b f) ∧ d5AxisAutomorphy 0 (d5FlatScalarSolve b f) ∧
      d5AxisTwistedDolbeault 0 b (d5FlatScalarSolve b f)=(fun q=>f q-d5FlatScalarMean f) ∧
      d5FlatScalarMean (d5FlatScalarSolve b f)=0 := by
  exact d5FlatAxisSolve_slice_exact (fun _:ℂ=>b) (fun z:ℂ×(ℝ×ℝ)=>f z.2) 0 hb hf ha

private theorem d5FlatScalarSolve_add {b:ℂ} (hb:‖b‖<3*Real.pi/2)
    {f g:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (hfa:d5AxisAutomorphy 0 f) (hga:d5AxisAutomorphy 0 g) :
    d5FlatScalarSolve b (fun q=>f q+g q)=fun q=>d5FlatScalarSolve b f q+d5FlatScalarSolve b g q := by
  have hga' : d5AxisAutomorphy 0 (fun q=>f q+g q) := by
    constructor
    · intro x y; change f (x+1,y)+g (x+1,y)=f (x,y)+g (x,y); rw [hfa.1,hga.1]
    · intro x y
      have h1:=hfa.2 x y
      have h2:=hga.2 x y
      simp only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at h1 h2 ⊢
      rw [h1,h2]
  obtain ⟨hfS,hpf,hDf,hmf⟩:=d5FlatScalarSolve_exact hb hf hfa
  obtain ⟨hgS,hpg,hDg,hmg⟩:=d5FlatScalarSolve_exact hb hg hga
  obtain ⟨hs,hpa,hDa,hma⟩:=d5FlatScalarSolve_exact hb (hf.add hg) hga'
  have hpc:d5AxisAutomorphy 0 (fun q=>d5FlatScalarSolve b f q+d5FlatScalarSolve b g q) := by
    constructor
    · intro x y; change d5FlatScalarSolve b f (x+1,y)+d5FlatScalarSolve b g (x+1,y)=d5FlatScalarSolve b f (x,y)+d5FlatScalarSolve b g (x,y); rw [hpf.1,hpg.1]
    · intro x y
      have h1:=hpf.2 x y
      have h2:=hpg.2 x y
      simp only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at h1 h2 ⊢
      rw [h1,h2]
  apply d5FlatAxis_unique hb hs (hfS.add hgS) hpa hpc
  · rw [hDa,d5FlatAxisDiff_add b hfS hgS,hDf,hDg,d5FlatScalarMean_add hf hg]
    funext q
    ring
  · change d5FlatScalarMean (d5FlatScalarSolve b (fun q=>f q+g q))=
      d5FlatScalarMean (fun q=>d5FlatScalarSolve b f q+d5FlatScalarSolve b g q)
    rw [hma,d5FlatScalarMean_add hfS hgS,hmf,hmg,zero_add]

private theorem d5FlatScalarSolve_mul {b:ℂ} (hb:‖b‖<3*Real.pi/2) (c:ℂ)
    {f:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy 0 f) :
    d5FlatScalarSolve b (fun q=>c*f q)=fun q=>c*d5FlatScalarSolve b f q := by
  have ha' : d5AxisAutomorphy 0 (fun q=>c*f q) := by
    constructor
    · intro x y; dsimp only; rw [ha.1]
    · intro x y
      have h1:=ha.2 x y
      simp only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at h1 ⊢
      rw [h1]
  obtain ⟨hfS,hpf,hDf,hmf⟩:=d5FlatScalarSolve_exact hb hf ha
  obtain ⟨hcS,hpc,hDc,hmc⟩:=d5FlatScalarSolve_exact hb (contDiff_const.mul hf) ha'
  have hp':d5AxisAutomorphy 0 (fun q=>c*d5FlatScalarSolve b f q) := by
    constructor
    · intro x y; dsimp only; rw [hpf.1]
    · intro x y
      have h1:=hpf.2 x y
      simp only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at h1 ⊢
      rw [h1]
  apply d5FlatAxis_unique hb hcS (contDiff_const.mul hfS) hpc hp'
  · rw [hDc,d5FlatAxisDiff_mul b c hfS,hDf,d5FlatScalarMean_mul]
    funext q
    ring
  · change d5FlatScalarMean (d5FlatScalarSolve b (fun q=>c*f q))=
      d5FlatScalarMean (fun q=>c*d5FlatScalarSolve b f q)
    rw [hmc,d5FlatScalarMean_mul,hmf,mul_zero]

private theorem d5FlatScalarSolve_left {b:ℂ} (hb:‖b‖<3*Real.pi/2)
    {f:ℝ×ℝ→ℂ} (hf:ContDiff ℝ ∞ f) (ha:d5AxisAutomorphy 0 f) :
    d5FlatScalarSolve b (d5AxisTwistedDolbeault 0 b f)=(fun q=>f q-d5FlatScalarMean f) := by
  have hDf:=d5FlatAxisDiff_smooth b hf
  have hdpa:=d5FlatAxisDiff_periodic b hf ha
  obtain ⟨hs,hsa,hd,hm⟩:=d5FlatScalarSolve_exact hb hDf hdpa
  have hpa:d5AxisAutomorphy 0 (fun q=>f q-d5FlatScalarMean f) := by
    constructor
    · intro x y; dsimp only; rw [ha.1]
    · intro x y
      have h1:=ha.2 x y
      simp only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at h1 ⊢
      rw [h1]
  apply d5FlatAxis_unique hb hs (hf.sub contDiff_const) hsa hpa
  · rw [hd,d5FlatAxisDiff_mean b hf ha,
      d5FlatAxisDiff_sub b hf contDiff_const,d5FlatAxisDiff_const]
  · change d5FlatScalarMean (d5FlatScalarSolve b (d5AxisTwistedDolbeault 0 b f))=
      d5FlatScalarMean (fun q=>f q-d5FlatScalarMean f)
    rw [hm]
    change 0=(∫ y in (0:ℝ)..1,d5AxisCoeff (fun q=>f q-d5FlatScalarMean f) 0 y)
    rw [d5FlatAxisMean_sub hf contDiff_const]
    change 0=d5FlatScalarMean f-d5FlatScalarMean (fun _=>d5FlatScalarMean f)
    rw [d5FlatScalarMean_const,sub_self]

end FlatScalarNormalized

section ActualOperatorKoszul

variable {R M:Type} [Ring R] [AddCommGroup M] [Module R M]

private def d5OpKoszul0 (X Y Z:M→ₗ[R]M) : M→ₗ[R](M×M×M) where
  toFun a:=(X a,Y a,Z a)
  map_add' a b:=by simp
  map_smul' r a:=by simp

private def d5OpKoszul1 (X Y Z:M→ₗ[R]M) : (M×M×M)→ₗ[R](M×M×M) where
  toFun a:=(X a.2.1-Y a.1,X a.2.2-Z a.1,Y a.2.2-Z a.2.1)
  map_add' a b:=by ext <;> simp <;> abel
  map_smul' r a:=by simp [smul_sub]

private def d5OpKoszul2 (X Y Z:M→ₗ[R]M) : (M×M×M)→ₗ[R]M where
  toFun a:=X a.2.2-Y a.2.1+Z a.1
  map_add' a b:=by simp; abel
  map_smul' r a:=by simp [smul_sub,smul_add]

private theorem d5OpKoszul_sq (X Y Z:M→ₗ[R]M)
    (hXY:∀ x,X (Y x)=Y (X x)) (hXZ:∀ x,X (Z x)=Z (X x)) (hYZ:∀ x,Y (Z x)=Z (Y x)) :
    (∀ x,d5OpKoszul1 X Y Z (d5OpKoszul0 X Y Z x)=0) ∧
      ∀ x,d5OpKoszul2 X Y Z (d5OpKoszul1 X Y Z x)=0 := by
  constructor
  · intro x
    apply Prod.ext
    · simp [d5OpKoszul0,d5OpKoszul1,hXY]
    · apply Prod.ext <;> simp [d5OpKoszul0,d5OpKoszul1,hXZ,hYZ]
  · intro x
    simp only [d5OpKoszul1,d5OpKoszul2,LinearMap.coe_mk,AddHom.coe_mk,map_sub]
    rw [hXY,hXZ,hYZ]
    abel

private def d5OpKoszulH1 (S:M→ₗ[R]M) : (M×M×M)→ₗ[R]M where
  toFun a:=S a.1
  map_add' a b:=by simp
  map_smul' r a:=by simp

private def d5OpKoszulH2 (S:M→ₗ[R]M) : (M×M×M)→ₗ[R](M×M×M) where
  toFun a:=(0,S a.1,S a.2.1)
  map_add' a b:=by simp
  map_smul' r a:=by simp

private def d5OpKoszulH3 (S:M→ₗ[R]M) : M→ₗ[R](M×M×M) where
  toFun a:=(0,0,S a)
  map_add' a b:=by simp
  map_smul' r a:=by simp

private def d5OpKoszulP1 (P Q:M→ₗ[R]M) : (M×M×M)→ₗ[R](M×M×M) where
  toFun a:=(Q a.1,P a.2.1,P a.2.2)
  map_add' a b:=by simp
  map_smul' r a:=by simp

private def d5OpKoszulP2 (P Q:M→ₗ[R]M) : (M×M×M)→ₗ[R](M×M×M) where
  toFun a:=(Q a.1,Q a.2.1,P a.2.2)
  map_add' a b:=by simp
  map_smul' r a:=by simp

/-- Contracting the first actual relative coordinate commutes with the
remaining differential operators. The two degree projections differ
for a positive line (P onto its genuine kernel, Q=0), and coincide for
a flat character (P=Q onto constants). All four degrees are covered
by this exact chain-homotopy identity. -/
private theorem d5OpKoszul_homotopy (X Y Z S P Q:M→ₗ[R]M)
    (hSX:∀ x,S (X x)=x-P x) (hXS:∀ x,X (S x)=x-Q x)
    (hSY:∀ x,S (Y x)=Y (S x)) (hSZ:∀ x,S (Z x)=Z (S x)) :
    (∀ a,d5OpKoszulH1 S (d5OpKoszul0 X Y Z a)=a-P a) ∧
    (∀ a,d5OpKoszulH2 S (d5OpKoszul1 X Y Z a)+d5OpKoszul0 X Y Z (d5OpKoszulH1 S a)=
      a-d5OpKoszulP1 P Q a) ∧
    (∀ a,d5OpKoszulH3 S (d5OpKoszul2 X Y Z a)+d5OpKoszul1 X Y Z (d5OpKoszulH2 S a)=
      a-d5OpKoszulP2 P Q a) ∧
    (∀ a,d5OpKoszul2 X Y Z (d5OpKoszulH3 S a)=a-Q a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    exact hSX a
  · intro a
    apply Prod.ext
    · simp [d5OpKoszulH2,d5OpKoszul0,d5OpKoszulH1,d5OpKoszulP1,hXS]
    · apply Prod.ext <;>
        simp [d5OpKoszulH2,d5OpKoszul1,d5OpKoszul0,d5OpKoszulH1,d5OpKoszulP1,hSX,hSY,hSZ,map_sub]
  · intro a
    apply Prod.ext
    · simp [d5OpKoszulH3,d5OpKoszul1,d5OpKoszulH2,d5OpKoszulP2,hXS]
    · apply Prod.ext
      · simp [d5OpKoszulH3,d5OpKoszul1,d5OpKoszulH2,d5OpKoszulP2,hXS]
      · simp [d5OpKoszulH3,d5OpKoszul2,d5OpKoszul1,d5OpKoszulH2,d5OpKoszulP2,
          hSX,hSY,hSZ,map_sub,map_add]
  · intro a
    simp [d5OpKoszul2,d5OpKoszulH3,hXS]

end ActualOperatorKoszul

section ActualAxisGeometry

private def d5AxisInsert (j:Fin 3) (z:AbelianCover 3) (q:ℝ×ℝ) : AbelianCover 3 :=
  z+Pi.single j (2*((q.1:ℂ)+Complex.I*(q.2:ℂ))-z j)

private def d5AxisPair (j:Fin 3) (z:AbelianCover 3) : ℝ×ℝ :=
  (d5RectX z j,d5RectY z j)

private theorem d5AxisInsert_apply (j k:Fin 3) (z:AbelianCover 3) (q:ℝ×ℝ) :
    d5AxisInsert j z q k=if k=j then 2*((q.1:ℂ)+Complex.I*(q.2:ℂ)) else z k := by
  by_cases h:k=j
  · subst k
    simp [d5AxisInsert]
  · simp [d5AxisInsert,h]

private theorem d5AxisPair_insert (j:Fin 3) (z:AbelianCover 3) (q:ℝ×ℝ) :
    d5AxisPair j (d5AxisInsert j z q)=q := by
  apply Prod.ext <;> simp [d5AxisPair,d5RectX,d5RectY,d5AxisInsert_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im]

private theorem d5AxisInsert_pair (j:Fin 3) (z:AbelianCover 3) :
    d5AxisInsert j z (d5AxisPair j z)=z := by
  ext k
  rw [d5AxisInsert_apply]
  by_cases h:k=j
  · subst k
    simp only [ite_true,d5AxisPair,d5RectX,d5RectY]
    rw [Complex.ofReal_div,Complex.ofReal_div]
    calc
      _ = ((z j).re:ℂ)+((z j).im:ℂ)*Complex.I := by
        norm_num only [Complex.ofReal_ofNat]
        ring
      _=z j:=Complex.re_add_im _
  · simp [h]

private theorem d5AxisInsert_insert (j:Fin 3) (z:AbelianCover 3) (q r:ℝ×ℝ) :
    d5AxisInsert j (d5AxisInsert j z q) r=d5AxisInsert j z r := by
  ext k
  by_cases h:k=j <;> simp [d5AxisInsert_apply,h]

private theorem d5AxisInsert_shiftX (j:Fin 3) (z:AbelianCover 3) (x y:ℝ) :
    d5AxisInsert j z (x+1,y)=d5AxisInsert j z (x,y)+Pi.single j (2:ℂ) := by
  ext k
  by_cases h:k=j
  · subst k
    simp [d5AxisInsert_apply,Complex.ofReal_add]
    ring
  · simp [d5AxisInsert_apply,h]

private theorem d5AxisInsert_shiftY (j:Fin 3) (z:AbelianCover 3) (x y:ℝ) :
    d5AxisInsert j z (x,y+1)=d5AxisInsert j z (x,y)+Pi.single j (2*Complex.I) := by
  ext k
  by_cases h:k=j
  · subst k
    simp [d5AxisInsert_apply,Complex.ofReal_add]
    ring
  · simp [d5AxisInsert_apply,h]

private theorem d5AxisInsert_otherShift (j k:Fin 3) (hjk:k≠j) (z:AbelianCover 3)
    (q:ℝ×ℝ) (a:ℂ) :
    d5AxisInsert j (z+Pi.single k a) q=d5AxisInsert j z q+Pi.single k a := by
  ext i
  by_cases h:i=j
  · subst i
    simp [d5AxisInsert_apply,Ne.symm hjk]
  · simp [d5AxisInsert_apply,h]

private def d5AxisPairCLM (j:Fin 3) : AbelianCover 3→L[ℝ](ℝ×ℝ) :=
  ((1/2:ℝ) • (Complex.reCLM.comp ((ContinuousLinearMap.proj (R:=ℂ) j).restrictScalars ℝ))).prod
    ((1/2:ℝ) • (Complex.imCLM.comp ((ContinuousLinearMap.proj (R:=ℂ) j).restrictScalars ℝ)))

private theorem d5AxisPairCLM_apply (j:Fin 3) (z:AbelianCover 3) :
    d5AxisPairCLM j z=d5AxisPair j z := by
  ext <;> simp [d5AxisPairCLM,d5AxisPair,d5RectX,d5RectY,div_eq_mul_inv,mul_comm]

private def d5AxisComplexCLM : (ℝ×ℝ)→L[ℝ]ℂ :=
  (2:ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)+
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

private def d5AxisInsertCLM (j:Fin 3) : (AbelianCover 3×(ℝ×ℝ))→L[ℝ]AbelianCover 3 :=
  ContinuousLinearMap.fst ℝ (AbelianCover 3) (ℝ×ℝ)+
    (ContinuousLinearMap.single (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).comp
      (d5AxisComplexCLM.comp (ContinuousLinearMap.snd ℝ (AbelianCover 3) (ℝ×ℝ))-
        ((ContinuousLinearMap.proj (R:=ℂ) j).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ (AbelianCover 3) (ℝ×ℝ)))

private theorem d5AxisInsertCLM_apply (j:Fin 3) (q:AbelianCover 3×(ℝ×ℝ)) :
    d5AxisInsertCLM j q=d5AxisInsert j q.1 q.2 := by
  ext k
  by_cases h:k=j <;> simp [d5AxisInsertCLM,d5AxisComplexCLM,d5AxisInsert,smul_eq_mul,
    ContinuousLinearMap.single_apply,h]
  ring

private def d5AxisSliceDerivativeCLM (j:Fin 3) : (ℝ×ℝ)→L[ℝ]AbelianCover 3 :=
  (ContinuousLinearMap.single (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).comp d5AxisComplexCLM

private theorem d5AxisInsert_slice_derivative (j:Fin 3) (z:AbelianCover 3) (q:ℝ×ℝ) :
    HasFDerivAt (d5AxisInsert j z) (d5AxisSliceDerivativeCLM j) q := by
  let a:=z-Pi.single j (z j)
  have he:d5AxisInsert j z=fun q=>a+d5AxisSliceDerivativeCLM j q:=by
    funext q
    ext k
    by_cases h:k=j <;> simp [a,d5AxisInsert_apply,h,d5AxisSliceDerivativeCLM,d5AxisComplexCLM,
      ContinuousLinearMap.single_apply,smul_eq_mul]
    all_goals ring
  rw [he]
  exact (d5AxisSliceDerivativeCLM j).hasFDerivAt.const_add a

private theorem d5AxisSliceDerivativeCLM_x (j:Fin 3) :
    d5AxisSliceDerivativeCLM j (1,0)=(2:ℝ) • (Pi.single j (1:ℂ):AbelianCover 3) := by
  ext k
  by_cases h:k=j <;> simp [d5AxisSliceDerivativeCLM,d5AxisComplexCLM,h,ContinuousLinearMap.single_apply,
    Complex.real_smul,smul_eq_mul]

private theorem d5AxisSliceDerivativeCLM_y (j:Fin 3) :
    d5AxisSliceDerivativeCLM j (0,1)=(2:ℝ) • (Pi.single j Complex.I:AbelianCover 3) := by
  ext k
  by_cases h:k=j <;> simp [d5AxisSliceDerivativeCLM,d5AxisComplexCLM,h,ContinuousLinearMap.single_apply,
    Complex.real_smul,smul_eq_mul,two_mul]

/-- The normalized vertical derivative in the genuine rectangular
coordinates agrees exactly with the scalar axis operator. -/
private theorem d5RectD_slice (j:Fin 3) (z:AbelianCover 3) (f:AbelianCover 3→ℂ)
    {q:ℝ×ℝ} (hf:DifferentiableAt ℝ f (d5AxisInsert j z q)) :
    d5AxisDolbeault 0 (fun q=>f (d5AxisInsert j z q)) q=d5RectD j f (d5AxisInsert j z q) := by
  have hh: fderiv ℝ (fun q=>f (d5AxisInsert j z q)) q=
      (fderiv ℝ f (d5AxisInsert j z q)).comp (d5AxisSliceDerivativeCLM j):=
    (hf.hasFDerivAt.comp q (d5AxisInsert_slice_derivative j z q)).fderiv
  unfold d5AxisDolbeault d5AxisDx d5AxisDy d5RectD
  rw [hh]
  simp only [ContinuousLinearMap.comp_apply,d5AxisSliceDerivativeCLM_x,d5AxisSliceDerivativeCLM_y,
    map_smul,Complex.real_smul,Int.cast_zero,mul_zero,zero_mul,add_zero]
  norm_num only [Complex.ofReal_ofNat]
  ring

end ActualAxisGeometry

section FlatAxisSpectatorCommutation

open MeasureTheory intervalIntegral

variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem d5Directional_compCLM (A:E→L[ℝ]F) {f:F→ℂ} {x:E}
    (hf:DifferentiableAt ℝ f (A x)) (v:E) :
    d5Directional v (fun x=>f (A x)) x=d5Directional (A v) f (A x) := by
  exact congrArg (fun D:E→L[ℝ]ℂ=>D v) (hf.hasFDerivAt.comp x A.hasFDerivAt).fderiv

private theorem d5Directional_translation {S:Set E} (hS:IsOpen S) {f:E→ℂ}
    (hf:ContDiffOn ℝ ∞ f S) (a:E)
    (ha:∀ x∈S,x+a∈S) (hper:∀ x∈S,f (x+a)=f x) (v:E) {x:E} (hx:x∈S) :
    d5Directional v f (x+a)=d5Directional v f x := by
  have h1:=((hf.contDiffAt (hS.mem_nhds (ha x hx))).differentiableAt (by simp)).hasFDerivAt
  have h2:=((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have htrans:HasFDerivAt (fun z:E=>z+a) (ContinuousLinearMap.id ℝ E) x:=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt.add_const a
  have h1':HasFDerivAt (fun z:E=>f (z+a)) (fderiv ℝ f (x+a)) x:=by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using h1.comp x htrans
  have he:(fun z:E=>f (z+a))=ᶠ[𝓝 x]f:=
    Filter.mem_of_superset (hS.mem_nhds hx) (fun z hz=>hper z hz)
  exact congrArg (fun D:E→L[ℝ]ℂ=>D v) ((h1'.congr_of_eventuallyEq he.symm).unique h2)

private theorem d5Directional_axis_periodic {S:Set E} (hS:IsOpen S)
    {f:E×(ℝ×ℝ)→ℂ} (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (ha:∀ p∈S,d5AxisAutomorphy 0 (fun q=>f (p,q))) (v:E×(ℝ×ℝ)) :
    ∀ p∈S,d5AxisAutomorphy 0 (fun q=>d5Directional v f (p,q)) := by
  intro p hp
  constructor
  · intro x y
    have he:=d5Directional_translation (hS.prod isOpen_univ) hf ((0:E),((1:ℝ),(0:ℝ)))
      (fun q hq=>⟨by simpa using hq.1,Set.mem_univ _⟩)
      (fun q hq=>by
        change f (q.1+0,(q.2.1+1,q.2.2+0))=f q
        simpa only [add_zero] using (ha q.1 hq.1).1 q.2.1 q.2.2) v
      (show (p,(x,y))∈S×ˢ(Set.univ:Set (ℝ×ℝ)) from ⟨hp,Set.mem_univ _⟩)
    simpa using he
  · intro x y
    have he:=d5Directional_translation (hS.prod isOpen_univ) hf ((0:E),((0:ℝ),(1:ℝ)))
      (fun q hq=>⟨by simpa using hq.1,Set.mem_univ _⟩)
      (fun q hq=>by
        change f (q.1+0,(q.2.1+0,q.2.2+1))=f q
        simpa [add_zero] using (ha q.1 hq.1).2 q.2.1 q.2.2) v
      (show (p,(x,y))∈S×ˢ(Set.univ:Set (ℝ×ℝ)) from ⟨hp,Set.mem_univ _⟩)
    simpa using he

private def d5AxisPermCLM : ((E×ℝ)×ℝ)→L[ℝ](E×(ℝ×ℝ)) :=
  ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E×ℝ) ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (E×ℝ) ℝ).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E×ℝ) ℝ)))

private theorem d5AxisPermCLM_apply (z:(E×ℝ)×ℝ) :
    d5AxisPermCLM z=(z.1.1,(z.2,z.1.2)) := rfl

variable [FiniteDimensional ℝ E]

/-- Differentiation of the actual two successive compact Fourier
integrals in an arbitrary (possibly real-spectator) parameter. -/
private theorem d5DoubleCoeff_dir {S:Set E} (hS:IsOpen S)
    {f:E×(ℝ×ℝ)→ℂ} (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (j:ℤ×ℤ) (v:E) :
    Set.EqOn (d5Directional v (d5DoubleCoeff f j))
      (d5DoubleCoeff (d5Directional (v,0) f) j) S := by
  let G:=fun q:(E×ℝ)×ℝ=>f (q.1.1,(q.2,q.1.2))
  let S':=S×ˢ(Set.univ:Set ℝ)
  have hS':IsOpen S':=hS.prod isOpen_univ
  have hG:ContDiffOn ℝ ∞ G (S'×ˢ(Set.univ:Set ℝ)):=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
      (fun q hq=>⟨hq.1.1,Set.mem_univ _⟩)
  have hA:=d5ParamFourierCoeff_smooth hS' hG j.1
  intro p hp
  change d5Directional v (d5ParamFourierCoeff (d5ParamFourierCoeff G j.1) j.2) p=_
  rw [d5ParamFourierCoeff_dir hS hA j.2 v hp]
  unfold d5ParamFourierCoeff d5DoubleCoeff
  apply intervalIntegral.integral_congr
  intro y hy
  change d5AxisPhase j.2 y*d5Directional (v,0) (d5ParamFourierCoeff G j.1) (p,y)=_
  congr 1
  have he:=d5ParamFourierCoeff_dir hS' hG j.1 (v,0)
    (show (p,y)∈S' from ⟨hp,Set.mem_univ _⟩)
  rw [he]
  unfold d5ParamFourierCoeff d5AxisCoeff
  apply intervalIntegral.integral_congr
  intro x hx
  change d5AxisPhase j.1 x*d5Directional ((v,0),0) G ((p,y),x)=
    d5AxisPhase j.1 x*d5Directional (v,0) f (p,(x,y))
  congr 1
  have hd: DifferentiableAt ℝ f (d5AxisPermCLM ((p,y),x)) := by
    apply (hf.contDiffAt ((hS.prod isOpen_univ).mem_nhds _)).differentiableAt (by simp)
    exact ⟨hp,Set.mem_univ _⟩
  exact d5Directional_compCLM d5AxisPermCLM hd ((v,0),0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem d5DoubleCoeff_zero (f:E×(ℝ×ℝ)→ℂ) (p:E) :
    d5DoubleCoeff f 0 p=d5FlatAxisProject f p := by
  unfold d5DoubleCoeff d5ParamFourierCoeff d5FlatAxisProject d5FlatMean d5ParamAxisCoeff
  simp [d5AxisPhase]

private theorem d5FlatAxisProject_dir {S:Set E} (hS:IsOpen S)
    {f:E×(ℝ×ℝ)→ℂ} (hf:ContDiffOn ℝ ∞ f (S×ˢ(Set.univ:Set (ℝ×ℝ))))
    (v:E) : Set.EqOn (d5Directional v (d5FlatAxisProject f))
      (d5FlatAxisProject (d5Directional (v,0) f)) S := by
  have h1:d5DoubleCoeff f (0,0)=d5FlatAxisProject f:=funext (d5DoubleCoeff_zero f)
  have h2:d5DoubleCoeff (d5Directional (v,0) f) (0,0)=
      d5FlatAxisProject (d5Directional (v,0) f):=funext (d5DoubleCoeff_zero _)
  rw [←h1,←h2]
  exact d5DoubleCoeff_dir hS hf (0,0) v

/-- Compact-uniform decay gives termwise differentiation in every
spectator direction, with all Fourier modes retained. -/
private theorem d5DoubleSynth_param_dir {S:Set E} (hS:IsOpen S)
    {c:(ℤ×ℤ)→E→ℂ} (hc:d5ModeRapid d5DoubleWeight S c) (v:E) {q:E×(ℝ×ℝ)}
    (hq:q∈S×ˢ(Set.univ:Set (ℝ×ℝ))) :
    d5Directional (v,0) (d5DoubleSynth c) q=
      d5DoubleSynth (fun j=>d5Directional v (c j)) q := by
  let U:=S×ˢ(Set.univ:Set (ℝ×ℝ))
  let B:=Module.finBasis ℝ (E×(ℝ×ℝ))
  let H:=fun j (z:E×(ℝ×ℝ))=>c j z.1*d5DoublePhase j z
  have hR:d5ModeRapid d5DoubleWeight U H:=
    d5ModeRapid_mulModerate (fun j=>(d5DoubleWeight_pos j).le)
      (hS.prod isOpen_univ) (d5ModeRapid_fst hS (V:=ℝ×ℝ) hc)
      (d5DoublePhase_moderateOn U)
  have he:(fun z:E×(ℝ×ℝ)=>∑' j,H j z)=d5DoubleSynth c:=by
    funext z
    apply tsum_congr
    intro j
    exact mul_comm _ _
  obtain ⟨hds,hD⟩:=d5DirectionalSeries_rawFDeriv B (hS.prod isOpen_univ)
    (d5ModeRapid_seriesOK hR B) hq
  unfold d5Directional
  rw [←he,hD.fderiv]
  rw [show (∑' j,fderiv ℝ (H j) q) (v,0)=∑' j,(fderiv ℝ (H j) q) (v,0) from
    (ContinuousLinearMap.apply ℝ ℂ (v,0)).map_tsum hds]
  unfold d5DoubleSynth
  apply tsum_congr
  intro j
  have h1:ContDiffOn ℝ ∞ (fun z:E×(ℝ×ℝ)=>c j z.1) U:=
    (hc.1 j).comp contDiffOn_fst (fun z hz=>hz.1)
  have hd:=d5Directional_mul (hS.prod isOpen_univ) h1
    (d5DoublePhase_smooth j).contDiffOn (v,0) hq
  change d5Directional (v,0) (H j) q=_ at hd
  change d5Directional (v,0) (H j) q=_
  rw [hd]
  change d5Directional (v,0) (fun z:E×(ℝ×ℝ)=>c j z.1) q*d5DoublePhase j q+
    c j q.1*d5Directional (v,0) (d5DoublePhase j) q=_
  rw [d5DoublePhase_dir]
  have hz:d5DoublePhaseSlope j (v,(0:ℝ×ℝ))=0:=by simp [d5DoublePhaseSlope]
  rw [hz,zero_mul,mul_zero,add_zero]
  have heq:=d5Directional_compCLM (ContinuousLinearMap.fst ℝ E (ℝ×ℝ))
    (((hc.1 j).contDiffAt (hS.mem_nhds hq.1)).differentiableAt (by simp)) (v,0)
  change d5Directional (v,0) (fun z:E×(ℝ×ℝ)=>c j z.1) q=d5Directional v (c j) q.1 at heq
  rw [heq]
  exact mul_comm _ _

end FlatAxisSpectatorCommutation

section FlatSpectatorCommutation

variable {E W:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The real spectator derivatives commute with the normalized inverse:
a single globally defined inverse is used, rather than unrelated
solutions chosen for individual parameter values. -/
private theorem d5FlatSpectatorAxis_dir {S:Set E} (hS:IsOpen S)
    {b:E→ℂ} (hb:ContDiffOn ℝ ∞ b S) (hbn:∀ p∈S,‖b p‖<3*Real.pi/2)
    {f:(E×W)×(ℝ×ℝ)→ℂ}
    (hf:ContDiffOn ℝ ∞ f ((S×ˢ(Set.univ:Set W))×ˢ(Set.univ:Set (ℝ×ℝ))))
    (ha:∀ p∈S,∀ w:W,d5AxisAutomorphy 0 (fun q=>f ((p,w),q))) (v:W)
    {q:(E×W)×(ℝ×ℝ)} (hq:q.1.1∈S) :
    d5Directional ((0,v),0) (d5FlatAxisSolve (fun p:E×W=>b p.1) f) q =
      d5FlatAxisSolve (fun p:E×W=>b p.1) (d5Directional ((0,v),0) f) q := by
  let U:=S×ˢ(Set.univ:Set W)
  let V:=U×ˢ(Set.univ:Set (ℝ×ℝ))
  let B:=fun p:E×W=>b p.1
  let w:E×W:=(0,v)
  let F:=d5Directional (w,0) f
  have hU:IsOpen U:=hS.prod isOpen_univ
  have hV:IsOpen V:=hU.prod isOpen_univ
  have hq':q∈V:=⟨⟨hq,Set.mem_univ _⟩,Set.mem_univ _⟩
  have hB:ContDiffOn ℝ ∞ B U:=hb.comp contDiffOn_fst (fun p hp=>hp.1)
  have hBn (p:E×W) (hp:p∈U):‖B p‖<3*Real.pi/2:=hbn p.1 hp.1
  have hp (p:E×W) (hp:p∈U):d5AxisAutomorphy 0 (fun q=>f (p,q)):=ha p.1 hp.1 p.2
  have hF:ContDiffOn ℝ ∞ F V:=d5Directional_contDiffOn hV hf (w,0)
  have hFa (p:E×W) (hp':p∈U):d5AxisAutomorphy 0 (fun q=>F (p,q)):=
    d5Directional_axis_periodic hU hf hp (w,0) p hp'
  let c:=fun j (p:E×W)=>d5DoubleMultiplier B j p*d5DoubleCoeff f j p
  have hc:d5ModeRapid d5DoubleWeight U c:=by
    have H:=d5ModeRapid_mulModerate (fun j=>(d5DoubleWeight_pos j).le) hU
      (d5DoubleCoeff_rapid hU hf hp) (d5DoubleMultiplier_moderate hU hB hBn)
    have he:c=(fun j p=>d5DoubleCoeff f j p*d5DoubleMultiplier B j p):=
      funext fun j=>funext fun p=>mul_comm _ _
    rw [he]
    exact H
  have he:=d5FlatAxisSolve_spectral hU hB hBn hf hp
  have heF:=d5FlatAxisSolve_spectral hU hB hBn hF hFa hq'
  change d5Directional (w,0) (d5FlatAxisSolve B f) q=d5FlatAxisSolve B F q
  have hh:=d5IterDirectional_congr id hV [(w,0)] he hq'
  change d5Directional (w,0) (d5FlatAxisSolve B f) q=
    d5Directional (w,0) (d5DoubleSynth c) q at hh
  rw [hh,d5DoubleSynth_param_dir hU hc w hq',heF]
  unfold d5DoubleSynth
  apply tsum_congr
  intro j
  congr 1
  have hmult:= (d5DoubleMultiplier_moderate hU hB hBn).1 j
  have hcoeff:= (d5DoubleCoeff_rapid hU hf hp).1 j
  have hd:=d5Directional_mul hU hmult hcoeff w hq'.1
  change d5Directional w (c j) q.1=_ at hd
  change d5Directional w (c j) q.1=d5DoubleMultiplier B j q.1*d5DoubleCoeff F j q.1
  rw [hd]
  change d5Directional w (d5DoubleMultiplier B j) q.1*d5DoubleCoeff f j q.1+
    d5DoubleMultiplier B j q.1*d5Directional w (d5DoubleCoeff f j) q.1=_
  rw [d5DoubleCoeff_dir hU hf j w hq'.1]
  have hm:d5DoubleMultiplier B j=fun p:E×W=>d5DoubleMultiplier b j p.1:=rfl
  have hms:ContDiffOn ℝ ∞ (d5DoubleMultiplier b j) S:=
    (d5DoubleMultiplier_moderate hS hb hbn).1 j
  have hz:d5Directional w (d5DoubleMultiplier B j) q.1=0:=by
    rw [hm]
    have h:=d5Directional_compCLM (ContinuousLinearMap.fst ℝ E W)
      ((hms.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)) w
    change d5Directional w (fun p:E×W=>d5DoubleMultiplier b j p.1) q.1=
      d5Directional w.1 (d5DoubleMultiplier b j) q.1.1 at h
    rw [h]
    simp [d5Directional,w]
  rw [hz,zero_mul,zero_add]

end FlatSpectatorCommutation

section ActualRectangularFlatAxis

private def d5RectPeriods (d:Fin 3→ℤ) (f:AbelianCover 3→ℂ) : Prop :=
  (∀ (j:Fin 3) z,f (z+Pi.single j (2:ℂ))=f z) ∧
  ∀ (j:Fin 3) z,f (z+Pi.single j (2*Complex.I))=d5AxisPhase (d j) (d5RectX z j)*f z

private theorem d5RectPeriods_slice {d:Fin 3→ℤ} {f:AbelianCover 3→ℂ}
    (hf:d5RectPeriods d f) (j:Fin 3) (z:AbelianCover 3) :
    d5AxisAutomorphy (d j) (fun q=>f (d5AxisInsert j z q)) := by
  constructor
  · intro x y
    change f (d5AxisInsert j z (x+1,y))=_
    rw [d5AxisInsert_shiftX,hf.1]
  · intro x y
    change f (d5AxisInsert j z (x,y+1))=_
    rw [d5AxisInsert_shiftY,hf.2]
    change d5AxisPhase (d j) (d5RectX (d5AxisInsert j z (x,y)) j)*f (d5AxisInsert j z (x,y))=
      d5AxisPhase (d j) x*f (d5AxisInsert j z (x,y))
    have h:=congrArg Prod.fst (d5AxisPair_insert j z (x,y))
    exact congrArg (fun a:ℝ=>d5AxisPhase (d j) a*f (d5AxisInsert j z (x,y))) h

private def d5RectFlatSolve (j:Fin 3) (b:AbelianCover 3→ℂ)
    (f:AbelianCover 3×AbelianCover 3→ℂ) (p:AbelianCover 3×AbelianCover 3) : ℂ :=
  d5FlatScalarSolve (b p.1) (fun q=>f (p.1,d5AxisInsert j p.2 q)) (d5AxisPair j p.2)

private def d5RectFlatProject (j:Fin 3) (f:AbelianCover 3×AbelianCover 3→ℂ)
    (p:AbelianCover 3×AbelianCover 3) : ℂ :=
  d5FlatScalarMean (fun q=>f (p.1,d5AxisInsert j p.2 q))

private theorem d5RectFlatSolve_slice (j:Fin 3) (b:AbelianCover 3→ℂ)
    (f:AbelianCover 3×AbelianCover 3→ℂ) (p z:AbelianCover 3) :
    (fun q=>d5RectFlatSolve j b f (p,d5AxisInsert j z q))=
      d5FlatScalarSolve (b p) (fun q=>f (p,d5AxisInsert j z q)) := by
  funext q
  unfold d5RectFlatSolve
  simp_rw [d5AxisInsert_insert,d5AxisPair_insert]

private theorem d5RectFlatProject_slice (j:Fin 3) (f:AbelianCover 3×AbelianCover 3→ℂ)
    (p z:AbelianCover 3) (q:ℝ×ℝ) :
    d5RectFlatProject j f (p,d5AxisInsert j z q)=d5RectFlatProject j f (p,z) := by
  unfold d5RectFlatProject
  simp_rw [d5AxisInsert_insert]

private def d5RectFlatFamilyCLM (j:Fin 3) :
    (AbelianCover 3×(AbelianCover 3×(ℝ×ℝ))) →L[ℝ] (AbelianCover 3×AbelianCover 3) :=
  (ContinuousLinearMap.fst ℝ (AbelianCover 3) (AbelianCover 3×(ℝ×ℝ))).prod
    ((d5AxisInsertCLM j).comp (ContinuousLinearMap.snd ℝ (AbelianCover 3) (AbelianCover 3×(ℝ×ℝ))))

private theorem d5RectFlatFamilyCLM_apply (j:Fin 3)
    (x:AbelianCover 3×(AbelianCover 3×(ℝ×ℝ))) :
    d5RectFlatFamilyCLM j x=(x.1,d5AxisInsert j x.2.1 x.2.2) := by
  simp [d5RectFlatFamilyCLM,d5AxisInsertCLM_apply]

private def d5RectFlatEvalCLM (j:Fin 3) :
    (AbelianCover 3×AbelianCover 3) →L[ℝ] (AbelianCover 3×(AbelianCover 3×(ℝ×ℝ))) :=
  (ContinuousLinearMap.fst ℝ (AbelianCover 3) (AbelianCover 3)).prod
    ((ContinuousLinearMap.snd ℝ (AbelianCover 3) (AbelianCover 3)).prod
      ((d5AxisPairCLM j).comp (ContinuousLinearMap.snd ℝ (AbelianCover 3) (AbelianCover 3))))

private theorem d5RectFlatEvalCLM_apply (j:Fin 3) (x:AbelianCover 3×AbelianCover 3) :
    d5RectFlatEvalCLM j x=(x.1,(x.2,d5AxisPair j x.2)) := by
  simp [d5RectFlatEvalCLM,d5AxisPairCLM_apply]

private theorem d5RectFlatSolve_cr {U:Set (AbelianCover 3)} (hU:IsOpen U)
    (j:Fin 3) {b:AbelianCover 3→ℂ} (hb:d5CoeffSmooth U b)
    (hbn:∀ p∈U,‖b p‖<3*Real.pi/2)
    {f:AbelianCover 3×AbelianCover 3→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) f)
    (ha:∀ p∈U,∀ z:AbelianCover 3,d5AxisAutomorphy 0 (fun q=>f (p,d5AxisInsert j z q))) :
    d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) (d5RectFlatSolve j b f) := by
  let F:=fun x:AbelianCover 3×(AbelianCover 3×(ℝ×ℝ))=>f (d5RectFlatFamilyCLM j x)
  have hF:d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3×(ℝ×ℝ)))) F:=by
    apply d5CR_of_fibers (hU.prod isOpen_univ)
      (hf.1.comp (d5RectFlatFamilyCLM j).contDiff.contDiffOn (fun x hx=>⟨hx.1,Set.mem_univ _⟩))
    intro x hx
    have h:=d5CR_parameter_differentiable (hU.prod isOpen_univ) hf
      (show (x.1,d5AxisInsert j x.2.1 x.2.2)∈U×ˢ(Set.univ:Set (AbelianCover 3)) from ⟨hx.1,Set.mem_univ _⟩)
    simpa only [Function.comp_def,F,d5RectFlatFamilyCLM_apply] using h
  have hfa (p:AbelianCover 3) (hp:p∈U) (z:AbelianCover 3):
      d5AxisAutomorphy 0 (fun q=>F (p,(z,q))) := by
    simpa only [F,d5RectFlatFamilyCLM_apply] using ha p hp z
  have hs:=d5FlatSpectatorSolve_cr hU hb hbn hF hfa
  have he:(fun x:AbelianCover 3×AbelianCover 3=>d5FlatSpectatorSolve b F (d5RectFlatEvalCLM j x))=
      d5RectFlatSolve j b f := by
    funext x
    simp only [d5RectFlatEvalCLM_apply,d5RectFlatSolve,d5FlatSpectatorSolve,F,d5RectFlatFamilyCLM_apply]
    rfl
  rw [←he]
  apply d5CR_of_fibers (hU.prod isOpen_univ)
    (hs.1.comp (d5RectFlatEvalCLM j).contDiff.contDiffOn (fun x hx=>⟨hx.1,Set.mem_univ _⟩))
  intro x hx
  have h:=d5CR_parameter_differentiable (hU.prod isOpen_univ) hs
    (show (x.1,(x.2,d5AxisPair j x.2))∈U×ˢ(Set.univ:Set (AbelianCover 3×(ℝ×ℝ))) from ⟨hx.1,Set.mem_univ _⟩)
  simpa only [Function.comp_def,d5RectFlatEvalCLM_apply] using h

private theorem d5RectFlatProject_cr {U:Set (AbelianCover 3)} (hU:IsOpen U)
    (j:Fin 3) {f:AbelianCover 3×AbelianCover 3→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) (d5RectFlatProject j f) := by
  let F:=fun q:(AbelianCover 3×AbelianCover 3)×(ℝ×ℝ)=>f (q.1.1,d5AxisInsert j q.1.2 q.2)
  let S:=U×ˢ(Set.univ:Set (AbelianCover 3))
  have hS:IsOpen S:=hU.prod isOpen_univ
  let G:=fun q:((AbelianCover 3×AbelianCover 3)×ℝ)×ℝ=>F (q.1.1,(q.2,q.1.2))
  have hF:ContDiffOn ℝ ∞ F (S×ˢ(Set.univ:Set (ℝ×ℝ))):=by
    have hL:ContDiff ℝ ∞ (fun q:(AbelianCover 3×AbelianCover 3)×(ℝ×ℝ)=>
        (q.1.1,d5AxisInsertCLM j (q.1.2,q.2))):=
      contDiff_fst.fst.prodMk ((d5AxisInsertCLM j).contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd))
    have h:=hf.1.comp (s:=S×ˢ(Set.univ:Set (ℝ×ℝ))) hL.contDiffOn
      (fun q hq=>⟨hq.1.1,Set.mem_univ _⟩)
    simpa only [Function.comp_def,F,d5AxisInsertCLM_apply] using h
  have hG:ContDiffOn ℝ ∞ G ((S×ˢ(Set.univ:Set ℝ))×ˢ(Set.univ:Set ℝ)):=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
      (fun q hq=>⟨hq.1.1,Set.mem_univ _⟩)
  have h :=d5ParamFourierCoeff_smooth hS
    (d5ParamFourierCoeff_smooth (hS.prod isOpen_univ) hG 0) 0
  apply d5CR_of_fibers hS
  · have he:d5ParamFourierCoeff (d5ParamFourierCoeff G 0) 0=d5RectFlatProject j f:=by
      funext x
      unfold d5ParamFourierCoeff d5RectFlatProject d5FlatScalarMean d5AxisCoeff
      simp [G,F,d5AxisPhase]
    rw [←he]
    exact h
  · intro x hx
    let A:=fun q:AbelianCover 3×(ℝ×ℝ)=>f (q.1,d5AxisInsert j x.2 q.2)
    have hA:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) A:=by
      apply d5CR_of_fibers (hU.prod isOpen_univ)
      · have hL:ContDiff ℝ ∞ (fun q:AbelianCover 3×(ℝ×ℝ)=>
            (q.1,d5AxisInsertCLM j (x.2,q.2))):=
          contDiff_fst.prodMk ((d5AxisInsertCLM j).contDiff.comp (contDiff_const.prodMk contDiff_snd))
        have h:=hf.1.comp (s:=U×ˢ(Set.univ:Set (ℝ×ℝ))) hL.contDiffOn
          (fun q hq=>⟨hq.1,Set.mem_univ _⟩)
        simpa only [Function.comp_def,A,d5AxisInsertCLM_apply] using h
      · intro q hq
        exact d5CR_parameter_differentiable hS hf
          (show (q.1,d5AxisInsert j x.2 q.2)∈S from ⟨hq.1,Set.mem_univ _⟩)
    have hM:=d5ParamAxisCoeff_cr hU hA 0
    have hmean:=d5FlatMean_coeff hU hM
    exact (hmean.2 x.1 hx.1).differentiableAt (hU.mem_nhds hx.1)

end ActualRectangularFlatAxis

section ActualRectangularFlatInverse

private def d5RectFamilyD (d:Fin 3→ℤ) (b:Fin 3→AbelianCover 3→ℂ) (j:Fin 3)
    (f:AbelianCover 3×AbelianCover 3→ℂ) (x:AbelianCover 3×AbelianCover 3) : ℂ :=
  d5RectD j (fun z=>f (x.1,z)) x.2+
    (2*(Real.pi:ℂ)*(d j:ℂ)*(d5RectY x.2 j:ℂ)+b j x.1)*f x

private theorem d5RectFamilyD_slice (d:Fin 3→ℤ) (b:Fin 3→AbelianCover 3→ℂ) (j:Fin 3)
    {f:AbelianCover 3×AbelianCover 3→ℂ} {p z:AbelianCover 3}
    (hf:ContDiff ℝ ∞ (fun w=>f (p,w))) :
    d5AxisTwistedDolbeault (d j) (b j p) (fun q=>f (p,d5AxisInsert j z q))=
      (fun q=>d5RectFamilyD d b j f (p,d5AxisInsert j z q)) := by
  funext q
  have hd:=d5RectD_slice j z (fun w=>f (p,w)) (q:=q) (hf.differentiable (by simp) _)
  unfold d5AxisTwistedDolbeault d5RectFamilyD
  have he:d5AxisDolbeault (d j) (fun q=>f (p,d5AxisInsert j z q)) q=
      d5AxisDolbeault 0 (fun q=>f (p,d5AxisInsert j z q)) q+
        2*(Real.pi:ℂ)*(d j:ℂ)*(q.2:ℂ)*f (p,d5AxisInsert j z q):=by
    unfold d5AxisDolbeault
    simp
  rw [he,hd]
  have hq:d5RectY (d5AxisInsert j z q) j=q.2:=congrArg Prod.snd (d5AxisPair_insert j z q)
  rw [hq]
  ring

private theorem d5RectFlatSlice_smooth {f:AbelianCover 3×AbelianCover 3→ℂ} {p:AbelianCover 3}
    (hf:ContDiff ℝ ∞ (fun z=>f (p,z))) (j:Fin 3) (z:AbelianCover 3) :
    ContDiff ℝ ∞ (fun q=>f (p,d5AxisInsert j z q)) := by
  have hh:ContDiff ℝ ∞ (fun q:ℝ×ℝ=>d5AxisInsertCLM j (z,q)):=
    (d5AxisInsertCLM j).contDiff.comp (contDiff_const.prodMk contDiff_id)
  simpa only [Function.comp_def,d5AxisInsertCLM_apply] using hf.comp hh

/-- Exact two-sided normalized contraction in the actual rectangular
coordinates, with the true (0,1)-differential, not a model operator. -/
private theorem d5RectFlat_inverse {U:Set (AbelianCover 3)} (hU:IsOpen U)
    (d:Fin 3→ℤ) (b:Fin 3→AbelianCover 3→ℂ) (j:Fin 3) (hj:d j=0)
    (hb:d5CoeffSmooth U (b j)) (hbn:∀ p∈U,‖b j p‖<3*Real.pi/2)
    {f:AbelianCover 3×AbelianCover 3→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) f)
    (ha:∀ p∈U,d5RectPeriods d (fun z=>f (p,z))) :
    let S:=d5RectFlatSolve j (b j)
    let P:=d5RectFlatProject j
    (∀ x∈U×ˢ(Set.univ:Set (AbelianCover 3)),d5RectFamilyD d b j (S f) x=f x-P f x) ∧
    ∀ x∈U×ˢ(Set.univ:Set (AbelianCover 3)),S (d5RectFamilyD d b j f) x=f x-P f x := by
  dsimp only
  have hfa (p:AbelianCover 3) (hp:p∈U) (z:AbelianCover 3) :
      d5AxisAutomorphy 0 (fun q=>f (p,d5AxisInsert j z q)) := by
    simpa only [hj] using d5RectPeriods_slice (ha p hp) j z
  have hS:=d5RectFlatSolve_cr hU j hb hbn hf hfa
  constructor
  · rintro ⟨p,z⟩ hx
    let q:=d5AxisPair j z
    have hsd:=d5RectFamilyD_slice d b j
      (f:=d5RectFlatSolve j (b j) f) (p:=p) (z:=z) (d5CR_slice_smooth hS hx.1)
    rw [hj,d5RectFlatSolve_slice] at hsd
    have he:=congrFun hsd q
    have h0: d5AxisTwistedDolbeault 0 (b j p)
        (d5FlatScalarSolve (b j p) (fun q=>f (p,d5AxisInsert j z q)))=
          (fun q=>f (p,d5AxisInsert j z q)-d5RectFlatProject j f (p,z)):=
      (d5FlatScalarSolve_exact (hbn p hx.1) (d5RectFlatSlice_smooth (d5CR_slice_smooth hf hx.1) j z)
        (hfa p hx.1 z)).2.2.1
    rw [h0] at he
    simpa only [q,d5AxisInsert_pair] using he.symm
  · rintro ⟨p,z⟩ hx
    unfold d5RectFlatSolve
    have hd:=d5RectFamilyD_slice d b j (f:=f) (p:=p) (z:=z) (d5CR_slice_smooth hf hx.1)
    rw [hj] at hd
    rw [←hd,d5FlatScalarSolve_left (hbn p hx.1)
      (d5RectFlatSlice_smooth (d5CR_slice_smooth hf hx.1) j z) (hfa p hx.1 z)]
    simp only [d5AxisInsert_pair,d5RectFlatProject]

private theorem d5RectFlatSolve_smul (j:Fin 3) (b:AbelianCover 3→ℂ) (c:ℂ)
    {f:AbelianCover 3×AbelianCover 3→ℂ} {p z:AbelianCover 3}
    (hb:‖b p‖<3*Real.pi/2)
    (hf:ContDiff ℝ ∞ (fun q=>f (p,d5AxisInsert j z q)))
    (ha:d5AxisAutomorphy 0 (fun q=>f (p,d5AxisInsert j z q))) :
    d5RectFlatSolve j b (fun x=>c*f x) (p,z)=c*d5RectFlatSolve j b f (p,z) := by
  unfold d5RectFlatSolve
  rw [d5FlatScalarSolve_mul hb c hf ha]

private theorem d5RectFlatSolve_add (j:Fin 3) (b:AbelianCover 3→ℂ)
    {f g:AbelianCover 3×AbelianCover 3→ℂ} {p z:AbelianCover 3}
    (hb:‖b p‖<3*Real.pi/2)
    (hf:ContDiff ℝ ∞ (fun q=>f (p,d5AxisInsert j z q)))
    (hg:ContDiff ℝ ∞ (fun q=>g (p,d5AxisInsert j z q)))
    (ha:d5AxisAutomorphy 0 (fun q=>f (p,d5AxisInsert j z q)))
    (hga:d5AxisAutomorphy 0 (fun q=>g (p,d5AxisInsert j z q))) :
    d5RectFlatSolve j b (fun x=>f x+g x) (p,z)=
      d5RectFlatSolve j b f (p,z)+d5RectFlatSolve j b g (p,z) := by
  unfold d5RectFlatSolve
  rw [d5FlatScalarSolve_add hb hf hg ha hga]

end ActualRectangularFlatInverse

section RectangularProjectPeriods

private theorem d5AxisPair_otherShift (j k:Fin 3) (hjk:k≠j)
    (z:AbelianCover 3) (a:ℂ) :
    d5AxisPair j (z+Pi.single k a)=d5AxisPair j z := by
  simp [d5AxisPair,d5RectX,d5RectY,Ne.symm hjk]

private theorem d5RectX_insert_other (j k:Fin 3) (hjk:k≠j) (z:AbelianCover 3) (q:ℝ×ℝ) :
    d5RectX (d5AxisInsert j z q) k=d5RectX z k := by
  simp [d5RectX,d5AxisInsert_apply,hjk]

private theorem d5RectY_insert_other (j k:Fin 3) (hjk:k≠j) (z:AbelianCover 3) (q:ℝ×ℝ) :
    d5RectY (d5AxisInsert j z q) k=d5RectY z k := by
  simp [d5RectY,d5AxisInsert_apply,hjk]

set_option maxHeartbeats 400000 in
private theorem d5RectFlatSolve_preserves {d:Fin 3→ℤ} {b:AbelianCover 3→ℂ}
    (j:Fin 3) (hj:d j=0) {f:AbelianCover 3×AbelianCover 3→ℂ} {p:AbelianCover 3}
    (hb:‖b p‖<3*Real.pi/2) (hf:ContDiff ℝ ∞ (fun z=>f (p,z)))
    (ha:d5RectPeriods d (fun z=>f (p,z))) :
    d5RectPeriods d (fun z=>d5RectFlatSolve j b f (p,z)) := by
  have hfa (z:AbelianCover 3):d5AxisAutomorphy 0 (fun q=>f (p,d5AxisInsert j z q)):=by
    simpa only [hj] using d5RectPeriods_slice ha j z
  have hs (z:AbelianCover 3):d5AxisAutomorphy 0 (d5FlatScalarSolve (b p) (fun q=>f (p,d5AxisInsert j z q))):=
    (d5FlatScalarSolve_exact hb (d5RectFlatSlice_smooth hf j z) (hfa z)).2.1
  constructor
  · intro k z
    by_cases h:k=j
    · subst k
      let q:=d5AxisPair j z
      have he:d5AxisInsert j z q=z:=d5AxisInsert_pair j z
      have hq:=d5AxisInsert_shiftX j z q.1 q.2
      change d5AxisInsert j z (q.1+1,q.2)=d5AxisInsert j z q+Pi.single j (2:ℂ) at hq
      rw [he] at hq
      simp only []
      rw [←hq]
      have h1:=congrFun (d5RectFlatSolve_slice j b f p z) (q.1+1,q.2)
      have h2:=congrFun (d5RectFlatSolve_slice j b f p z) q
      rw [he] at h2
      exact h1.trans (((hs z).1 q.1 q.2).trans h2.symm)
    · simp only []
      unfold d5RectFlatSolve
      rw [d5AxisPair_otherShift j k h]
      have he:(fun q=>f (p,d5AxisInsert j (z+Pi.single k (2:ℂ)) q))=
          (fun q=>f (p,d5AxisInsert j z q)):=by
        funext q
        rw [d5AxisInsert_otherShift j k h]
        exact ha.1 k (d5AxisInsert j z q)
      rw [he]
  · intro k z
    by_cases h:k=j
    · subst k
      let q:=d5AxisPair j z
      have he:d5AxisInsert j z q=z:=d5AxisInsert_pair j z
      have hq:=d5AxisInsert_shiftY j z q.1 q.2
      change d5AxisInsert j z (q.1,q.2+1)=d5AxisInsert j z q+Pi.single j (2*Complex.I) at hq
      rw [he] at hq
      simp only []
      rw [hj]
      simp only [d5AxisPhase,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
      rw [←hq]
      have h1:=congrFun (d5RectFlatSolve_slice j b f p z) (q.1,q.2+1)
      have h2:=congrFun (d5RectFlatSolve_slice j b f p z) q
      rw [he] at h2
      have h3: d5FlatScalarSolve (b p) (fun q=>f (p,d5AxisInsert j z q)) (q.1,q.2+1)=
          d5FlatScalarSolve (b p) (fun q=>f (p,d5AxisInsert j z q)) q:=by
        simpa using (hs z).2 q.1 q.2
      exact h1.trans (h3.trans h2.symm)
    · simp only []
      unfold d5RectFlatSolve
      rw [d5AxisPair_otherShift j k h]
      have he:(fun q=>f (p,d5AxisInsert j (z+Pi.single k (2*Complex.I)) q))=
          (fun q=>d5AxisPhase (d k) (d5RectX z k)*f (p,d5AxisInsert j z q)):=by
        funext q
        rw [d5AxisInsert_otherShift j k h]
        have hh:=ha.2 k (d5AxisInsert j z q)
        simpa only [d5RectX_insert_other j k h] using hh
      rw [he,d5FlatScalarSolve_mul hb _ (d5RectFlatSlice_smooth hf j z) (hfa z)]

set_option maxHeartbeats 400000 in
private theorem d5RectFlatProject_preserves {d:Fin 3→ℤ}
    (j:Fin 3) (hj:d j=0) {f:AbelianCover 3×AbelianCover 3→ℂ} {p:AbelianCover 3}
    (ha:d5RectPeriods d (fun z=>f (p,z))) :
    d5RectPeriods d (fun z=>d5RectFlatProject j f (p,z)) := by
  constructor
  · intro k z
    by_cases h:k=j
    · subst k
      let q:=d5AxisPair j z
      have hq:=d5AxisInsert_shiftX j z q.1 q.2
      change d5AxisInsert j z (q.1+1,q.2)=d5AxisInsert j z q+Pi.single j (2:ℂ) at hq
      rw [d5AxisInsert_pair] at hq
      simp only []
      rw [←hq,d5RectFlatProject_slice]
    · simp only []
      unfold d5RectFlatProject
      congr 1
      funext q
      rw [d5AxisInsert_otherShift j k h]
      exact ha.1 k (d5AxisInsert j z q)
  · intro k z
    by_cases h:k=j
    · subst k
      let q:=d5AxisPair j z
      have hq:=d5AxisInsert_shiftY j z q.1 q.2
      change d5AxisInsert j z (q.1,q.2+1)=d5AxisInsert j z q+Pi.single j (2*Complex.I) at hq
      rw [d5AxisInsert_pair] at hq
      simp only []
      rw [hj]
      simp only [d5AxisPhase,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
      rw [←hq,d5RectFlatProject_slice]
    · simp only []
      unfold d5RectFlatProject
      have he:(fun q=>f (p,d5AxisInsert j (z+Pi.single k (2*Complex.I)) q))=
          (fun q=>d5AxisPhase (d k) (d5RectX z k)*f (p,d5AxisInsert j z q)):=by
        funext q
        rw [d5AxisInsert_otherShift j k h]
        simpa only [d5RectX_insert_other j k h] using ha.2 k (d5AxisInsert j z q)
      rw [he,d5FlatScalarMean_mul]

private theorem d5RectFlatProject_idem (j:Fin 3) (f:AbelianCover 3×AbelianCover 3→ℂ) :
    d5RectFlatProject j (d5RectFlatProject j f)=d5RectFlatProject j f := by
  funext x
  rcases x with ⟨p,z⟩
  unfold d5RectFlatProject
  have he:(fun q=>d5FlatScalarMean (fun r=>f (p,d5AxisInsert j (d5AxisInsert j z q) r)))=
      (fun _=>d5FlatScalarMean (fun q=>f (p,d5AxisInsert j z q))) := by
    funext q
    simp_rw [d5AxisInsert_insert]
  rw [he,d5FlatScalarMean_const]

end RectangularProjectPeriods

section ActualRectangularCommutation

private def d5RectFlatRCLM (j:Fin 3) :
    ((AbelianCover 3×AbelianCover 3)×(ℝ×ℝ))→L[ℝ](AbelianCover 3×AbelianCover 3) :=
  ((ContinuousLinearMap.fst ℝ (AbelianCover 3) (AbelianCover 3)).comp
    (ContinuousLinearMap.fst ℝ (AbelianCover 3×AbelianCover 3) (ℝ×ℝ))).prod
    ((d5AxisInsertCLM j).comp
      (((ContinuousLinearMap.snd ℝ (AbelianCover 3) (AbelianCover 3)).comp
        (ContinuousLinearMap.fst ℝ (AbelianCover 3×AbelianCover 3) (ℝ×ℝ))).prod
          (ContinuousLinearMap.snd ℝ (AbelianCover 3×AbelianCover 3) (ℝ×ℝ))))

private theorem d5RectFlatRCLM_apply (j:Fin 3)
    (q:(AbelianCover 3×AbelianCover 3)×(ℝ×ℝ)) :
    d5RectFlatRCLM j q=(q.1.1,d5AxisInsert j q.1.2 q.2) := by
  simp [d5RectFlatRCLM,d5AxisInsertCLM_apply]

private def d5RectFlatREval (j:Fin 3) :
    (AbelianCover 3×AbelianCover 3)→L[ℝ]((AbelianCover 3×AbelianCover 3)×(ℝ×ℝ)) :=
  (ContinuousLinearMap.id ℝ (AbelianCover 3×AbelianCover 3)).prod
    ((d5AxisPairCLM j).comp (ContinuousLinearMap.snd ℝ (AbelianCover 3) (AbelianCover 3)))

private theorem d5RectFlatREval_apply (j:Fin 3) (x:AbelianCover 3×AbelianCover 3) :
    d5RectFlatREval j x=(x,d5AxisPair j x.2) := by
  simp [d5RectFlatREval,d5AxisPairCLM_apply]

private theorem d5RectFlatREval_dir (j:Fin 3) (v:AbelianCover 3) (hv:v j=0) :
    d5RectFlatREval j (0,v)=((0,v),0) := by
  rw [d5RectFlatREval_apply]
  congr 1
  simp [d5AxisPair,d5RectX,d5RectY,hv]

private theorem d5RectFlatRCLM_dir (j:Fin 3) (v:AbelianCover 3) (hv:v j=0) :
    d5RectFlatRCLM j ((0,v),0)=(0,v) := by
  rw [d5RectFlatRCLM_apply]
  congr 1
  ext i
  by_cases hi:i=j
  · subst i
    simp [d5AxisInsert_apply,hv]
  · simp [d5AxisInsert_apply,hi]

private theorem d5RectFlatSolve_dir {U:Set (AbelianCover 3)} (hU:IsOpen U)
    (j:Fin 3) {b:AbelianCover 3→ℂ} (hb:d5CoeffSmooth U b)
    (hbn:∀ p∈U,‖b p‖<3*Real.pi/2)
    {f:AbelianCover 3×AbelianCover 3→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) f)
    (ha:∀ p∈U,∀ z:AbelianCover 3,d5AxisAutomorphy 0 (fun q=>f (p,d5AxisInsert j z q)))
    (v:AbelianCover 3) (hv:v j=0) {x:AbelianCover 3×AbelianCover 3} (hx:x.1∈U) :
    d5Directional (0,v) (d5RectFlatSolve j b f) x=
      d5RectFlatSolve j b (d5Directional (0,v) f) x := by
  let S:=U×ˢ(Set.univ:Set (AbelianCover 3))
  let T:=S×ˢ(Set.univ:Set (ℝ×ℝ))
  have hS:IsOpen S:=hU.prod isOpen_univ
  let F:=fun q:((AbelianCover 3×AbelianCover 3)×(ℝ×ℝ))=>f (d5RectFlatRCLM j q)
  let B:=fun p:AbelianCover 3×AbelianCover 3=>b p.1
  let H:=d5FlatAxisSolve B F
  let L:=d5RectFlatREval j
  have hF:ContDiffOn ℝ ∞ F T:=
    hf.1.comp (d5RectFlatRCLM j).contDiff.contDiffOn (fun q hq=>⟨hq.1.1,Set.mem_univ _⟩)
  have hB:ContDiffOn ℝ ∞ B S:=hb.1.comp contDiffOn_fst (fun q hq=>hq.1)
  have hBn (p:AbelianCover 3×AbelianCover 3) (hp:p∈S):‖B p‖<3*Real.pi/2:=hbn p.1 hp.1
  have hFa (p:AbelianCover 3×AbelianCover 3) (hp:p∈S):d5AxisAutomorphy 0 (fun q=>F (p,q)):=by
    simpa only [F,d5RectFlatRCLM_apply] using ha p.1 hp.1 p.2
  have hH:=d5FlatAxisSolve_realSmooth hS hB hBn hF hFa
  have hLx:L x∈T:=by
    rw [show L x=(x,d5AxisPair j x.2) from d5RectFlatREval_apply j x]
    exact ⟨⟨hx,Set.mem_univ _⟩,Set.mem_univ _⟩
  have he:d5RectFlatSolve j b f=fun x=>H (L x):=by
    funext y
    simp only [d5RectFlatSolve,H,L,d5RectFlatREval_apply,F,d5RectFlatRCLM_apply,B]
    rfl
  rw [he,d5Directional_compCLM L ((hH.contDiffAt ((hS.prod isOpen_univ).mem_nhds hLx)).differentiableAt (by simp))]
  rw [show L (0,v)=((0,v),0) from d5RectFlatREval_dir j v hv]
  have h0:=d5FlatSpectatorAxis_dir (W:=AbelianCover 3) hU hb.1 hbn hF
    (fun p hp z=>hFa (p,z) ⟨hp,Set.mem_univ _⟩) v
    (show (L x).1.1∈U from hx)
  change d5Directional ((0,v),0) H (L x)=_ at h0
  rw [h0]
  let G:=d5Directional (0,v) f
  have hG (q:ℝ×ℝ):d5Directional ((0,v),0) F (x,q)=G (x.1,d5AxisInsert j x.2 q):=by
    have hd:DifferentiableAt ℝ f (d5RectFlatRCLM j (x,q)):=
      (hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
        (show d5RectFlatRCLM j (x,q)∈S from ⟨hx,Set.mem_univ _⟩))).differentiableAt (by simp)
    have hh:=d5Directional_compCLM (d5RectFlatRCLM j) hd ((0,v),0)
    simpa only [F,G,d5RectFlatRCLM_apply,d5RectFlatRCLM_dir j v hv] using hh
  rw [show L x=(x,d5AxisPair j x.2) from d5RectFlatREval_apply j x]
  change d5FlatScalarSolve (b x.1) (fun q=>d5Directional ((0,v),0) F (x,q)) (d5AxisPair j x.2)=
    d5FlatScalarSolve (b x.1) (fun q=>G (x.1,d5AxisInsert j x.2 q)) (d5AxisPair j x.2)
  rw [show (fun q=>d5Directional ((0,v),0) F (x,q))=
    (fun q=>G (x.1,d5AxisInsert j x.2 q)) from funext hG]

private theorem d5RectFlatProject_dir {U:Set (AbelianCover 3)} (hU:IsOpen U)
    (j:Fin 3) {f:AbelianCover 3×AbelianCover 3→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) f)
    (v:AbelianCover 3) (hv:v j=0) {x:AbelianCover 3×AbelianCover 3} (hx:x.1∈U) :
    d5Directional (0,v) (d5RectFlatProject j f) x=
      d5RectFlatProject j (d5Directional (0,v) f) x := by
  let S:=U×ˢ(Set.univ:Set (AbelianCover 3))
  let T:=S×ˢ(Set.univ:Set (ℝ×ℝ))
  have hS:IsOpen S:=hU.prod isOpen_univ
  let F:=fun q:((AbelianCover 3×AbelianCover 3)×(ℝ×ℝ))=>f (d5RectFlatRCLM j q)
  have hF:ContDiffOn ℝ ∞ F T:=
    hf.1.comp (d5RectFlatRCLM j).contDiff.contDiffOn (fun q hq=>⟨hq.1.1,Set.mem_univ _⟩)
  have he:d5RectFlatProject j f=d5FlatAxisProject F:=by
    funext y
    simp only [d5RectFlatProject,d5FlatAxisProject,d5FlatScalarMean,d5FlatMean,d5ParamAxisCoeff,
      F,d5RectFlatRCLM_apply]
  rw [he,d5FlatAxisProject_dir hS hF (0,v) (show x∈S from ⟨hx,Set.mem_univ _⟩)]
  let G:=d5Directional (0,v) f
  have hG (q:ℝ×ℝ):d5Directional ((0,v),0) F (x,q)=G (x.1,d5AxisInsert j x.2 q):=by
    have hd:DifferentiableAt ℝ f (d5RectFlatRCLM j (x,q)):=
      (hf.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
        (show d5RectFlatRCLM j (x,q)∈S from ⟨hx,Set.mem_univ _⟩))).differentiableAt (by simp)
    have hh:=d5Directional_compCLM (d5RectFlatRCLM j) hd ((0,v),0)
    simpa only [F,G,d5RectFlatRCLM_apply,d5RectFlatRCLM_dir j v hv] using hh
  change d5FlatScalarMean (fun q=>d5Directional ((0,v),0) F (x,q))=
    d5FlatScalarMean (fun q=>G (x.1,d5AxisInsert j x.2 q))
  rw [show (fun q=>d5Directional ((0,v),0) F (x,q))=
    (fun q=>G (x.1,d5AxisInsert j x.2 q)) from funext hG]

end ActualRectangularCommutation

section ActualRectangularOperator

private theorem d5RectFamilyD_dirs (d:Fin 3→ℤ) (b:Fin 3→AbelianCover 3→ℂ) (j:Fin 3)
    {f:AbelianCover 3×AbelianCover 3→ℂ} {x:AbelianCover 3×AbelianCover 3}
    (hf:DifferentiableAt ℝ f x) :
    d5RectFamilyD d b j f x=
      2*(d5Directional (0,Pi.single j Complex.I) f x-
        Complex.I*d5Directional (0,Pi.single j (1:ℂ)) f x)+
      (2*(Real.pi:ℂ)*(d j:ℂ)*(d5RectY x.2 j:ℂ)+b j x.1)*f x := by
  have h: fderiv ℝ (fun z=>f (x.1,z)) x.2=
      (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ (AbelianCover 3) (AbelianCover 3)) :=
    (hf.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
  unfold d5RectFamilyD d5RectD d5Directional
  rw [h]
  rfl

private theorem d5RectFamilyD_cr {U:Set (AbelianCover 3)} (hU:IsOpen U)
    (d:Fin 3→ℤ) (b:Fin 3→AbelianCover 3→ℂ) (j:Fin 3) (hb:d5CoeffSmooth U (b j))
    {f:AbelianCover 3×AbelianCover 3→ℂ}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set (AbelianCover 3))) (d5RectFamilyD d b j f) := by
  let S:=U×ˢ(Set.univ:Set (AbelianCover 3))
  have hS:IsOpen S:=hU.prod isOpen_univ
  have hI:=d5CR_constDir hS hf (0,Pi.single j Complex.I)
  have hR:=d5CR_constDir hS hf (0,Pi.single j (1:ℂ))
  have hD:=d5CR_mul hS (d5CR_const S 2)
    (d5CR_add hS hI (d5CR_neg hS (d5CR_mul hS (d5CR_const S Complex.I) hR)))
  have hY:d5CRSmooth S (fun x:AbelianCover 3×AbelianCover 3=>(d5RectY x.2 j:ℂ)):=by
    apply d5CR_of_fibers hS
    · simpa only [Function.comp_def,d5RectYLinear_apply] using
        ((d5RectYLinear j).contDiff.comp contDiff_snd).contDiffOn (s:=S)
    · intro x hx
      change DifferentiableAt ℂ (fun _:AbelianCover 3=>(d5RectY x.2 j:ℂ)) x.1
      exact differentiableAt_const _
  have hP:=d5CR_add hS (d5CR_mul hS (d5CR_const S (2*(Real.pi:ℂ)*(d j:ℂ))) hY)
    (d5CR_parameter_scalar (V:=AbelianCover 3) hU hb)
  have h:=d5CR_add hS hD (d5CR_mul hS hP hf)
  apply d5CR_congr hS h
  intro x hx
  rw [d5RectFamilyD_dirs d b j ((hf.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp))]
  rfl

private theorem d5RectD_translate (j:Fin 3) (f:AbelianCover 3→ℂ) (z a:AbelianCover 3)
    (hf:DifferentiableAt ℝ f (z+a)) :
    d5RectD j f (z+a)=d5RectD j (fun w=>f (w+a)) z := by
  have hT:= (ContinuousLinearMap.id ℝ (AbelianCover 3)).hasFDerivAt.add_const a (x:=z)
  have h:HasFDerivAt (fun w=>f (w+a)) (fderiv ℝ f (z+a)) z:=by
    simpa only [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_apply,Function.comp_def] using hf.hasFDerivAt.comp z hT
  simp only [d5RectD,h.fderiv]

private def d5RectXCLM (j:Fin 3) : AbelianCover 3→L[ℝ]ℝ :=
  (1/2:ℝ) • Complex.reCLM.comp ((ContinuousLinearMap.proj (R:=ℂ) j).restrictScalars ℝ)

private theorem d5RectXCLM_apply (j:Fin 3) (z:AbelianCover 3) :
    d5RectXCLM j z=d5RectX z j := by
  simp [d5RectXCLM,d5RectX,div_eq_mul_inv,mul_comm]

private theorem d5RectPhase_smooth (k:Fin 3) (d:ℤ) :
    ContDiff ℝ ∞ (fun z:AbelianCover 3=>d5AxisPhase d (d5RectX z k)) := by
  have h:ContDiff ℝ ∞ (d5AxisPhase d):=by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  simpa only [Function.comp_def,d5RectXCLM_apply] using h.comp (d5RectXCLM k).contDiff

private theorem d5RectPhase_D (j k:Fin 3) (d:ℤ) (z:AbelianCover 3) :
    d5RectD j (fun w=>d5AxisPhase d (d5RectX w k)) z=
      -(if j=k then 2*(Real.pi:ℂ)*(d:ℂ) else 0)*d5AxisPhase d (d5RectX z k) := by
  let X:=d5RectXCLM k
  have hf:HasFDerivAt (d5AxisPhase d)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*(d:ℂ)*d5AxisPhase d (X z))) (X z):=
    (d5AxisPhase_deriv d (X z)).hasFDerivAt
  have h:=hf.comp z X.hasFDerivAt
  have hD:HasFDerivAt (fun w=>d5AxisPhase d (d5RectX w k))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*(d:ℂ)*d5AxisPhase d (X z))).comp X) z:=by
    simpa only [Function.comp_def,d5RectXCLM_apply,X] using h
  unfold d5RectD
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,X,d5RectXCLM_apply]
  by_cases hj:j=k
  · subst k
    simp [d5RectX]
    ring_nf
    simp [Complex.I_sq]
  · simp [d5RectX,hj,Ne.symm hj]

/-- All the original rectangular multipliers survive the genuine
coupled relative (0,1)-operator; the derivative of the positive
automorphy cancels its connection potential exactly. -/
private theorem d5RectFamilyD_preserves (d:Fin 3→ℤ) (b:Fin 3→AbelianCover 3→ℂ)
    (j:Fin 3) {f:AbelianCover 3×AbelianCover 3→ℂ} {p:AbelianCover 3}
    (hf:ContDiff ℝ ∞ (fun z=>f (p,z))) (ha:d5RectPeriods d (fun z=>f (p,z))) :
    d5RectPeriods d (fun z=>d5RectFamilyD d b j f (p,z)) := by
  constructor
  · intro k z
    change d5RectFamilyD d b j f (p,z+Pi.single k (2:ℂ))=d5RectFamilyD d b j f (p,z)
    unfold d5RectFamilyD
    rw [d5RectD_translate j (fun z=>f (p,z)) z _ (hf.differentiable (by simp) _)]
    rw [show (fun w=>f (p,w+Pi.single k (2:ℂ)))=(fun w=>f (p,w)) from funext (ha.1 k)]
    rw [d5RectY_real_shift]
    have he:=ha.1 k z
    change f (p,z+Pi.single k (2:ℂ))=f (p,z) at he
    rw [he]
  · intro k z
    change d5RectFamilyD d b j f (p,z+Pi.single k (2*Complex.I))=
      d5AxisPhase (d k) (d5RectX z k)*d5RectFamilyD d b j f (p,z)
    unfold d5RectFamilyD
    rw [d5RectD_translate j (fun z=>f (p,z)) z _ (hf.differentiable (by simp) _)]
    rw [show (fun w=>f (p,w+Pi.single k (2*Complex.I)))=
      (fun w=>d5AxisPhase (d k) (d5RectX w k)*f (p,w)) from funext (ha.2 k)]
    rw [d5RectD_mul j ((d5RectPhase_smooth k (d k)).differentiable (by simp) z)
      (hf.differentiable (by simp) z),d5RectPhase_D,d5RectY_imag_shift]
    have he:=ha.2 k z
    change f (p,z+Pi.single k (2*Complex.I))=d5AxisPhase (d k) (d5RectX z k)*f (p,z) at he
    rw [he]
    by_cases h:j=k
    · subst k
      simp only [ite_true,Complex.ofReal_add,Complex.ofReal_one]
      ring
    · simp only [h,ite_false,add_zero,neg_zero,zero_mul]
      ring

end ActualRectangularOperator

section ActualRectangularGermSections

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private local instance d5RectGermAction (p:PV) : Module (d5CoeffGerm p) (Germ (𝓝 p) (PV→ℂ)) :=
  Module.compHom _ (d5CoeffGermRing p).subtype

private def d5RectFamilyOK (U:Set PV) (d:Fin 3→ℤ) (f:RF) : Prop :=
  d5CRSmooth (U×ˢ(Set.univ:Set PV)) f ∧ ∀ p∈U,d5RectPeriods d (fun z=>f (p,z))

private theorem d5RectFamilyOK_mono {U V:Set PV} {d:Fin 3→ℤ} {f:RF}
    (hf:d5RectFamilyOK V d f) (h:U⊆V) : d5RectFamilyOK U d f :=
  ⟨d5CR_mono hf.1 (fun _ hx=>⟨h hx.1,hx.2⟩),fun p hp=>hf.2 p (h hp)⟩

private theorem d5RectPeriods_add {d:Fin 3→ℤ} {f g:PV→ℂ}
    (hf:d5RectPeriods d f) (hg:d5RectPeriods d g) :
    d5RectPeriods d (fun z=>f z+g z) := by
  refine ⟨?_,?_⟩
  · intro j z
    change f (z+Pi.single j (2:ℂ))+g (z+Pi.single j (2:ℂ))=f z+g z
    rw [hf.1,hg.1]
  · intro j z
    change f (z+Pi.single j (2*Complex.I))+g (z+Pi.single j (2*Complex.I))=
      d5AxisPhase (d j) (d5RectX z j)*(f z+g z)
    rw [hf.2,hg.2,mul_add]

private theorem d5RectPeriods_smul {d:Fin 3→ℤ} {f:PV→ℂ}
    (hf:d5RectPeriods d f) (a:ℂ) :
    d5RectPeriods d (fun z=>a*f z) := by
  refine ⟨?_,?_⟩
  · intro j z
    change a*f (z+Pi.single j (2:ℂ))=a*f z
    rw [hf.1]
  · intro j z
    change a*f (z+Pi.single j (2*Complex.I))=d5AxisPhase (d j) (d5RectX z j)*(a*f z)
    rw [hf.2]
    ring

private theorem d5RectFamilyOK_add {U:Set PV} (hU:IsOpen U) {d:Fin 3→ℤ}
    {f g:RF} (hf:d5RectFamilyOK U d f) (hg:d5RectFamilyOK U d g) :
    d5RectFamilyOK U d (fun x=>f x+g x) :=
  ⟨d5CR_add (hU.prod isOpen_univ) hf.1 hg.1,fun p hp=>d5RectPeriods_add (hf.2 p hp) (hg.2 p hp)⟩

private theorem d5RectFamilyOK_smul {U:Set PV} (hU:IsOpen U) {d:Fin 3→ℤ}
    {a:PV→ℂ} (ha:d5CoeffSmooth U a) {f:RF} (hf:d5RectFamilyOK U d f) :
    d5RectFamilyOK U d (fun x=>a x.1*f x) :=
  ⟨d5CR_mul (hU.prod isOpen_univ) (d5CR_parameter_scalar hU ha) hf.1,
    fun p hp=>d5RectPeriods_smul (hf.2 p hp) (a p)⟩

/-- Germs of actual automorphic smooth sections of the scalar
rectangular line, with holomorphic dependence on the dual point. -/
private def d5RectSectionGerm (d:Fin 3→ℤ) (p:PV) :
    Submodule (d5CoeffGerm p) (Germ (𝓝 p) (PV→ℂ)) where
  carrier:={g|∃ f:PV→PV→ℂ,(f:Germ (𝓝 p) (PV→ℂ))=g ∧
    ∃ U:Set PV,IsOpen U ∧ p∈U ∧ d5RectFamilyOK U d (fun x=>f x.1 x.2)}
  zero_mem':=by
    refine ⟨0,rfl,Set.univ,isOpen_univ,Set.mem_univ _,d5CR_const _ 0,?_⟩
    intro q hq
    constructor <;> simp
  add_mem':=by
    rintro _ _ ⟨f,rfl,U,hU,hp,hf⟩ ⟨g,rfl,V,hV,hq,hg⟩
    exact ⟨f+g,rfl,U∩V,hU.inter hV,⟨hp,hq⟩,d5RectFamilyOK_add (hU.inter hV)
      (d5RectFamilyOK_mono hf Set.inter_subset_left) (d5RectFamilyOK_mono hg Set.inter_subset_right)⟩
  smul_mem':=by
    rintro a _ ⟨f,rfl,U,hU,hp,hf⟩
    obtain ⟨b,hb,V,hV,hq,hb'⟩:=a.property
    refine ⟨fun q z=>b q*f q z,?_,V∩U,hV.inter hU,⟨hq,hp⟩,
      d5RectFamilyOK_smul (hV.inter hU)
        ⟨hb'.1.mono Set.inter_subset_left,hb'.2.mono Set.inter_subset_left⟩
        (d5RectFamilyOK_mono hf Set.inter_subset_right)⟩
    change ((fun q z=>b q*f q z):Germ (𝓝 p) (PV→ℂ))=a.val • (f:Germ (𝓝 p) (PV→ℂ))
    rw [←hb]
    rfl

/-- Every slice-local operator on the real covering functions respects
the actual germ relation; the same operator, not a choice of individual
representatives, induces the linear map on holomorphic sections. -/
private def d5RectGermMap (p:PV) (A:RF→RF)
    (hloc:∀ (f g:RF) (q:PV),(∀ z,f (q,z)=g (q,z))→∀ z,A f (q,z)=A g (q,z)) :
    Germ (𝓝 p) (PV→ℂ)→Germ (𝓝 p) (PV→ℂ) :=
  Germ.map' (fun f q z=>A (fun x=>f x.1 x.2) (q,z)) (by
    intro f g h
    filter_upwards [h] with q hq
    funext z
    exact hloc (fun x=>f x.1 x.2) (fun x=>g x.1 x.2) q (fun z=>congrFun hq z) z)

private def d5RectGermLinear (d:Fin 3→ℤ) (p:PV) (A:RF→RF)
    (hloc:∀ (f g:RF) (q:PV),(∀ z,f (q,z)=g (q,z))→∀ z,A f (q,z)=A g (q,z))
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀)
    (hpres:∀ {U:Set PV},IsOpen U→U⊆U₀→∀ {f:RF},d5RectFamilyOK U d f→d5RectFamilyOK U d (A f))
    (hadd:∀ {U:Set PV},IsOpen U→U⊆U₀→∀ {f g:RF},d5RectFamilyOK U d f→d5RectFamilyOK U d g→
      Set.EqOn (A (fun x=>f x+g x)) (fun x=>A f x+A g x) (U×ˢ(Set.univ:Set PV)))
    (hsmul:∀ {U:Set PV},IsOpen U→U⊆U₀→∀ {a:PV→ℂ},d5CoeffSmooth U a→∀ {f:RF},d5RectFamilyOK U d f→
      Set.EqOn (A (fun x=>a x.1*f x)) (fun x=>a x.1*A f x) (U×ˢ(Set.univ:Set PV))) :
    ↥(d5RectSectionGerm d p)→ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d p) where
  toFun g:=⟨d5RectGermMap p A hloc g.val,by
    obtain ⟨f,hf,U,hU,hp,hs⟩:=g.property
    refine ⟨fun q z=>A (fun x=>f x.1 x.2) (q,z),?_,U∩U₀,hU.inter hU₀,⟨hp,hp₀⟩,
      hpres (hU.inter hU₀) Set.inter_subset_right (d5RectFamilyOK_mono hs Set.inter_subset_left)⟩
    rw [←hf]
    rfl⟩
  map_add':=by
    rintro ⟨f,hf⟩ ⟨g,hg⟩
    obtain ⟨F,rfl,U,hU,hp,hF⟩:=hf
    obtain ⟨G,rfl,V,hV,hq,hG⟩:=hg
    apply Subtype.ext
    change ((fun q z=>A (fun x=>F x.1 x.2+G x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))=
      ((fun q z=>A (fun x=>F x.1 x.2) (q,z)+A (fun x=>G x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [(hU.inter (hV.inter hU₀)).mem_nhds ⟨hp,hq,hp₀⟩] with q hq'
    funext z
    exact hadd (hU.inter (hV.inter hU₀)) (fun q hq=>hq.2.2)
      (d5RectFamilyOK_mono hF (fun q hq=>hq.1))
      (d5RectFamilyOK_mono hG (fun q hq=>hq.2.1)) ⟨hq',Set.mem_univ z⟩
  map_smul':=by
    rintro ⟨a,ha⟩ ⟨f,hf⟩
    obtain ⟨b,rfl,V,hV,hq,hb⟩:=ha
    obtain ⟨F,rfl,U,hU,hp,hF⟩:=hf
    apply Subtype.ext
    change ((fun q z=>A (fun x=>b x.1*F x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))=
      ((fun q z=>b q*A (fun x=>F x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [(hU.inter (hV.inter hU₀)).mem_nhds ⟨hp,hq,hp₀⟩] with q hq'
    funext z
    exact hsmul (hU.inter (hV.inter hU₀)) (fun q hq=>hq.2.2)
      ⟨hb.1.mono (fun q hq=>hq.2.1),hb.2.mono (fun q hq=>hq.2.1)⟩
      (d5RectFamilyOK_mono hF (fun q hq=>hq.1)) ⟨hq',Set.mem_univ z⟩

end ActualRectangularGermSections

section GenuineFlatCharacterTranslation

private theorem d5NearestMode (a:ℝ) : ∃ m:ℤ, |a+2*Real.pi*(m:ℝ)|≤Real.pi := by
  let r:ℝ:= -a/(2*Real.pi)+1/2
  let m:ℤ:=⌊r⌋
  have h1:(m:ℝ)≤r:=Int.floor_le r
  have h2:r<(m:ℝ)+1:=Int.lt_floor_add_one r
  have hπ:0<2*Real.pi:=by positivity
  have hR:r*(2*Real.pi)= -a+Real.pi:=by
    dsimp [r]
    field_simp [Real.pi_ne_zero]
  have hu:=mul_le_mul_of_nonneg_right h1 hπ.le
  have hl:=mul_lt_mul_of_pos_right h2 hπ
  rw [hR] at hu hl
  refine ⟨m,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith

/-- Every actual character has a locally small representative modulo
the full two-dimensional integral Fourier lattice. This uses the square
torus' Euclidean norm, not separate bounds that could miss the corners. -/
private theorem d5FlatCharacter_small (b:ℂ) : ∃ j:ℤ×ℤ,‖d5DoubleModeLinear j+b‖<3*Real.pi/2 := by
  obtain ⟨m,hm⟩:=d5NearestMode b.re
  obtain ⟨n,hn⟩:=d5NearestMode b.im
  let z:=d5DoubleModeLinear (m,n)+b
  have hr:z.re=b.re+2*Real.pi*(m:ℝ):=by
    simp [z,d5DoubleModeLinear,Complex.add_re,Complex.mul_re,Complex.mul_im]
    ring
  have hi:z.im=b.im+2*Real.pi*(n:ℝ):=by
    simp [z,d5DoubleModeLinear,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re]
    ring
  have hmr:|z.re|≤Real.pi:=hr.symm ▸ hm
  have hni:|z.im|≤Real.pi:=hi.symm ▸ hn
  have hr2:z.re^2≤Real.pi^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hmr 2
  have hi2:z.im^2≤Real.pi^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hni 2
  have hsq:=Complex.sq_norm_sub_sq_re z
  refine ⟨(m,n),?_⟩
  change ‖z‖<3*Real.pi/2
  nlinarith [norm_nonneg z,Real.pi_pos,sq_pos_of_pos Real.pi_pos]

private def d5RectCharacter (j:Fin 3) (m:ℤ×ℤ) (z:AbelianCover 3) : ℂ :=
  d5AxisPhase (-m.1) (d5RectX z j)*d5AxisPhase (-m.2) (d5RectY z j)

private theorem d5AxisPhase_parameter_add (m:ℤ) (x y:ℝ) :
    d5AxisPhase m (x+y)=d5AxisPhase m x*d5AxisPhase m y := by
  unfold d5AxisPhase
  rw [←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

private theorem d5RectX_real_shift (z:AbelianCover 3) (j k:Fin 3) :
    d5RectX (z+Pi.single k (2:ℂ)) j=d5RectX z j+if j=k then 1 else 0 := by
  by_cases h:j=k
  · simp [d5RectX,h,Complex.add_re]
    ring
  · simp [d5RectX,h]

private theorem d5RectX_imag_shift (z:AbelianCover 3) (j k:Fin 3) :
    d5RectX (z+Pi.single k (2*Complex.I)) j=d5RectX z j := by
  by_cases h:j=k <;> simp [d5RectX,h,Complex.add_re,Complex.mul_re]

private theorem d5RectCharacter_periods (j:Fin 3) (m:ℤ×ℤ) :
    d5RectPeriods (fun _=>0) (d5RectCharacter j m) := by
  constructor
  · intro k z
    unfold d5RectCharacter
    rw [d5RectX_real_shift,d5RectY_real_shift]
    by_cases h:j=k <;> simp [h,d5AxisPhase_parameter_add,d5AxisPhase_one]
  · intro k z
    unfold d5RectCharacter
    rw [d5RectX_imag_shift,d5RectY_imag_shift]
    have h0:d5AxisPhase 0 (d5RectX z k)=1:=by simp [d5AxisPhase]
    rw [h0,one_mul]
    by_cases h:j=k <;> simp [h,d5AxisPhase_parameter_add,d5AxisPhase_one]

private theorem d5RectCharacter_inverse (j:Fin 3) (m:ℤ×ℤ) (z:AbelianCover 3) :
    d5RectCharacter j m z*d5RectCharacter j (-m) z=1 := by
  unfold d5RectCharacter
  simp only [Prod.fst_neg,Prod.snd_neg,neg_neg]
  rw [mul_mul_mul_comm,d5AxisPhase_add,d5AxisPhase_add,neg_add_cancel,neg_add_cancel]
  simp [d5AxisPhase]

private theorem d5RectPhaseY_smooth (j:Fin 3) (m:ℤ) :
    ContDiff ℝ ∞ (fun z:AbelianCover 3=>d5AxisPhase m (d5RectY z j)) := by
  have h:ContDiff ℝ ∞ (d5AxisPhase m):=by
    unfold d5AxisPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_snd',d5AxisPairCLM_apply,d5AxisPair] using
    h.comp (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (d5AxisPairCLM j)).contDiff)

private theorem d5RectPhaseY_D (j k:Fin 3) (d:ℤ) (z:AbelianCover 3) :
    d5RectD j (fun w=>d5AxisPhase d (d5RectY w k)) z=
      -(if j=k then 2*(Real.pi:ℂ)*Complex.I*(d:ℂ) else 0)*d5AxisPhase d (d5RectY z k) := by
  let Y:AbelianCover 3→L[ℝ]ℝ:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (d5AxisPairCLM k)
  have hY (w:AbelianCover 3):Y w=d5RectY w k:=by
    simp [Y,d5AxisPairCLM_apply,d5AxisPair]
  have hf:HasFDerivAt (d5AxisPhase d)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*(d:ℂ)*d5AxisPhase d (Y z))) (Y z):=
    (d5AxisPhase_deriv d (Y z)).hasFDerivAt
  have h:=hf.comp z Y.hasFDerivAt
  have hD:HasFDerivAt (fun w=>d5AxisPhase d (d5RectY w k))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-2*(Real.pi:ℂ)*Complex.I*(d:ℂ)*d5AxisPhase d (Y z))).comp Y) z:=by
    simpa only [Function.comp_def,hY] using h
  unfold d5RectD
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,hY]
  by_cases hj:j=k
  · subst k
    simp [d5RectY]
  · simp [d5RectY,hj,Ne.symm hj]

private theorem d5RectCharacter_D (j k:Fin 3) (m:ℤ×ℤ) (z:AbelianCover 3) :
    d5RectD k (d5RectCharacter j m) z=
      (if k=j then d5DoubleModeLinear m else 0)*d5RectCharacter j m z := by
  unfold d5RectCharacter
  rw [d5RectD_mul k ((d5RectPhase_smooth j (-m.1)).differentiable (by simp) z)
    ((d5RectPhaseY_smooth j (-m.2)).differentiable (by simp) z), d5RectPhase_D,d5RectPhaseY_D]
  unfold d5DoubleModeLinear
  by_cases h:k=j <;> simp only [h,ite_true,ite_false,Int.cast_neg,neg_zero,zero_mul] <;> ring

/-- Multiplication by the literal integral character intertwines the
original actual vertical operator with its nearest small character. -/
private theorem d5RectCharacter_intertwines (d:Fin 3→ℤ) (b:Fin 3→AbelianCover 3→ℂ)
    (j k:Fin 3) (m:ℤ×ℤ) {f:AbelianCover 3×AbelianCover 3→ℂ}
    {p z:AbelianCover 3} (hf:DifferentiableAt ℝ (fun z=>f (p,z)) z) :
    d5RectFamilyD d b k (fun x=>d5RectCharacter j m x.2*f x) (p,z)=
      d5RectCharacter j m z*d5RectFamilyD d
        (fun k p=>b k p+(if k=j then d5DoubleModeLinear m else 0)) k f (p,z) := by
  have hχ:DifferentiableAt ℝ (d5RectCharacter j m) z:=
    ((d5RectPhase_smooth j (-m.1)).mul (d5RectPhaseY_smooth j (-m.2))).differentiable (by simp) z
  unfold d5RectFamilyD
  rw [d5RectD_mul k hχ hf,d5RectCharacter_D]
  ring

end GenuineFlatCharacterTranslation

section ActualRectangularGermMaps

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private theorem d5RectFamilyD_local (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3)
    (f g:RF) (q:PV) (h:∀ z,f (q,z)=g (q,z)) (z:PV) :
    d5RectFamilyD d b j f (q,z)=d5RectFamilyD d b j g (q,z) := by
  unfold d5RectFamilyD
  dsimp only
  rw [show (fun z=>f (q,z))=(fun z=>g (q,z)) from funext h,h z]

private theorem d5RectFlatSolve_local (j:Fin 3) (b:PV→ℂ) (f g:RF) (q:PV)
    (h:∀ z,f (q,z)=g (q,z)) (z:PV) :
    d5RectFlatSolve j b f (q,z)=d5RectFlatSolve j b g (q,z) := by
  unfold d5RectFlatSolve
  rw [show (fun r=>f (q,d5AxisInsert j z r))=(fun r=>g (q,d5AxisInsert j z r)) from
    funext fun r=>h (d5AxisInsert j z r)]

private theorem d5RectFlatProject_local (j:Fin 3) (f g:RF) (q:PV)
    (h:∀ z,f (q,z)=g (q,z)) (z:PV) :
    d5RectFlatProject j f (q,z)=d5RectFlatProject j g (q,z) := by
  unfold d5RectFlatProject
  rw [show (fun r=>f (q,d5AxisInsert j z r))=(fun r=>g (q,d5AxisInsert j z r)) from
    funext fun r=>h (d5AxisInsert j z r)]

private theorem d5RectFamilyD_add (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3)
    {f g:RF} {p z:PV} (hf:DifferentiableAt ℝ (fun z=>f (p,z)) z)
    (hg:DifferentiableAt ℝ (fun z=>g (p,z)) z) :
    d5RectFamilyD d b j (fun x=>f x+g x) (p,z)=
      d5RectFamilyD d b j f (p,z)+d5RectFamilyD d b j g (p,z) := by
  unfold d5RectFamilyD d5RectD
  dsimp only
  rw [fderiv_fun_add hf hg]
  simp only [_root_.add_apply]
  ring

private theorem d5RectFamilyD_const_mul (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3)
    (a:ℂ) {f:RF} {p z:PV} (hf:DifferentiableAt ℝ (fun z=>f (p,z)) z) :
    d5RectFamilyD d b j (fun x=>a*f x) (p,z)=a*d5RectFamilyD d b j f (p,z) := by
  unfold d5RectFamilyD d5RectD
  dsimp only
  have hh:fderiv ℝ (fun z=>a*f (p,z)) z=a • fderiv ℝ (fun z=>f (p,z)) z:=
    (hf.hasFDerivAt.const_smul a).fderiv
  rw [hh]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

private theorem d5RectFamilyD_smul (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3)
    (a:PV→ℂ) {f:RF} {p z:PV} (hf:DifferentiableAt ℝ (fun z=>f (p,z)) z) :
    d5RectFamilyD d b j (fun x=>a x.1*f x) (p,z)=a p*d5RectFamilyD d b j f (p,z) := by
  exact d5RectFamilyD_const_mul d b j (a p) hf

private def d5RectGermD (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3) (p:PV)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j)) :
    ↥(d5RectSectionGerm d p)→ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d p) :=
  d5RectGermLinear d p (d5RectFamilyD d b j) (d5RectFamilyD_local d b j) U₀ hU₀ hp₀
    (by
      intro U hU hUsub f hf
      exact ⟨d5RectFamilyD_cr hU d b j ⟨hb.1.mono hUsub,hb.2.mono hUsub⟩ hf.1,
        fun q hq=>d5RectFamilyD_preserves d b j (d5CR_slice_smooth hf.1 hq) (hf.2 q hq)⟩)
    (by
      intro U hU hUsub f g hf hg x hx
      exact d5RectFamilyD_add d b j
        ((d5CR_slice_smooth hf.1 hx.1).differentiable (by simp) x.2)
        ((d5CR_slice_smooth hg.1 hx.1).differentiable (by simp) x.2))
    (by
      intro U hU hUsub a ha f hf x hx
      exact d5RectFamilyD_smul d b j a ((d5CR_slice_smooth hf.1 hx.1).differentiable (by simp) x.2))

private def d5RectGermS (d:Fin 3→ℤ) (j:Fin 3) (hj:d j=0) (b:PV→ℂ)
    (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ b)
    (hbn:∀ q∈U₀,‖b q‖<3*Real.pi/2) :
    ↥(d5RectSectionGerm d p)→ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d p) :=
  d5RectGermLinear d p (d5RectFlatSolve j b) (d5RectFlatSolve_local j b) U₀ hU₀ hp₀
    (by
      intro U hU hUsub f hf
      refine ⟨d5RectFlatSolve_cr hU j ⟨hb.1.mono hUsub,hb.2.mono hUsub⟩
        (fun q hq=>hbn q (hUsub hq)) hf.1 ?_,?_⟩
      · intro q hq z
        simpa only [hj] using d5RectPeriods_slice (hf.2 q hq) j z
      · intro q hq
        exact d5RectFlatSolve_preserves j hj (hbn q (hUsub hq)) (d5CR_slice_smooth hf.1 hq) (hf.2 q hq))
    (by
      intro U hU hUsub f g hf hg x hx
      apply d5RectFlatSolve_add j b (hbn x.1 (hUsub hx.1))
        (d5RectFlatSlice_smooth (d5CR_slice_smooth hf.1 hx.1) j x.2)
        (d5RectFlatSlice_smooth (d5CR_slice_smooth hg.1 hx.1) j x.2)
      · simpa only [hj] using d5RectPeriods_slice (hf.2 x.1 hx.1) j x.2
      · simpa only [hj] using d5RectPeriods_slice (hg.2 x.1 hx.1) j x.2)
    (by
      intro U hU hUsub a ha f hf x hx
      have hfa:d5AxisAutomorphy 0 (fun q=>f (x.1,d5AxisInsert j x.2 q)):=by
        simpa only [hj] using d5RectPeriods_slice (hf.2 x.1 hx.1) j x.2
      exact d5RectFlatSolve_smul j b (a x.1) (hbn x.1 (hUsub hx.1))
        (d5RectFlatSlice_smooth (d5CR_slice_smooth hf.1 hx.1) j x.2) hfa)

private def d5RectGermP (d:Fin 3→ℤ) (j:Fin 3) (hj:d j=0) (p:PV) :
    ↥(d5RectSectionGerm d p)→ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d p) :=
  d5RectGermLinear d p (d5RectFlatProject j) (d5RectFlatProject_local j)
    Set.univ isOpen_univ (Set.mem_univ _)
    (by
      intro U hU hsub f hf
      exact ⟨d5RectFlatProject_cr hU j hf.1,fun q hq=>d5RectFlatProject_preserves j hj (hf.2 q hq)⟩)
    (by
      intro U hU hsub f g hf hg x hx
      unfold d5RectFlatProject
      exact d5FlatScalarMean_add (d5RectFlatSlice_smooth (d5CR_slice_smooth hf.1 hx.1) j x.2)
        (d5RectFlatSlice_smooth (d5CR_slice_smooth hg.1 hx.1) j x.2))
    (by
      intro U hU hsub a ha f hf x hx
      unfold d5RectFlatProject
      exact d5FlatScalarMean_mul (a x.1) (fun q=>f (x.1,d5AxisInsert j x.2 q)))

end ActualRectangularGermMaps

section ActualCohomologyRetraction

variable {R A B C A' B' C':Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

private def d5CohomCycleMap (g:B→ₗ[R]C) (g':B'→ₗ[R]C') (β:B→ₗ[R]B') (γ:C→ₗ[R]C')
    (h:∀ z,g' (β z)=γ (g z)) : LinearMap.ker g→ₗ[R]LinearMap.ker g' :=
  (β.comp (LinearMap.ker g).subtype).codRestrict _ (fun z=>by
    change g' (β z.val)=0
    rw [h,z.property,map_zero])

private def d5CohomMap (f:A→ₗ[R]B) (g:B→ₗ[R]C) (hs:∀ z,g (f z)=0)
    (f':A'→ₗ[R]B') (g':B'→ₗ[R]C') (hs':∀ z,g' (f' z)=0)
    (α:A→ₗ[R]A') (β:B→ₗ[R]B') (γ:C→ₗ[R]C')
    (h1:∀ z,f' (α z)=β (f z)) (h2:∀ z,g' (β z)=γ (g z)) :
    d5CohomModule f g hs→ₗ[R]d5CohomModule f' g' hs' := by
  refine (d5Boundaries f g hs).mapQ (d5Boundaries f' g' hs') (d5CohomCycleMap g g' β γ h2) ?_
  intro z hz
  obtain ⟨a,ha⟩:=hz
  refine ⟨α a,Subtype.ext ?_⟩
  change f' (α a)=β z.val
  rw [h1]
  exact congrArg β (congrArg Subtype.val ha)

private theorem d5CohomMap_mk (f:A→ₗ[R]B) (g:B→ₗ[R]C) (hs:∀ z,g (f z)=0)
    (f':A'→ₗ[R]B') (g':B'→ₗ[R]C') (hs':∀ z,g' (f' z)=0)
    (α:A→ₗ[R]A') (β:B→ₗ[R]B') (γ:C→ₗ[R]C')
    (h1:∀ z,f' (α z)=β (f z)) (h2:∀ z,g' (β z)=γ (g z)) (z:LinearMap.ker g) :
    d5CohomMap f g hs f' g' hs' α β γ h1 h2 (Submodule.Quotient.mk z)=
      Submodule.Quotient.mk (d5CohomCycleMap g g' β γ h2 z) := rfl

/-- The actual quotient of cycles by boundaries is preserved under
a chain retraction and a genuine chain homotopy. In particular no
identification of a Dolbeault cohomology module with a prescribed
finite module can be inferred merely from a dimension count. -/
private def d5CohomRetractEquiv (f:A→ₗ[R]B) (g:B→ₗ[R]C) (hs:∀ z,g (f z)=0)
    (f':A'→ₗ[R]B') (g':B'→ₗ[R]C') (hs':∀ z,g' (f' z)=0)
    (α:A→ₗ[R]A') (β:B→ₗ[R]B') (γ:C→ₗ[R]C')
    (α':A'→ₗ[R]A) (β':B'→ₗ[R]B) (γ':C'→ₗ[R]C)
    (h1:∀ z,f' (α z)=β (f z)) (h2:∀ z,g' (β z)=γ (g z))
    (h1':∀ z,f (α' z)=β' (f' z)) (h2':∀ z,g (β' z)=γ' (g' z))
    (hret:∀ z,β (β' z)=z)
    (hhom:∀ z,g z=0→∃ a:A,f a=z-β' (β z)) :
    d5CohomModule f g hs≃ₗ[R]d5CohomModule f' g' hs' := by
  let F:=d5CohomMap f g hs f' g' hs' α β γ h1 h2
  let G:=d5CohomMap f' g' hs' f g hs α' β' γ' h1' h2'
  refine { toLinearMap:=F,invFun:=G,left_inv:=?_,right_inv:=?_ }
  · intro q
    obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
    change G (F (Submodule.Quotient.mk z))=_
    dsimp only [F,G]
    rw [d5CohomMap_mk,d5CohomMap_mk]
    let w:=d5CohomCycleMap g' g β' γ' h2' (d5CohomCycleMap g g' β γ h2 z)
    change (Submodule.Quotient.mk w:d5CohomModule f g hs)=Submodule.Quotient.mk z
    have he:(Submodule.Quotient.mk (z-w):d5CohomModule f g hs)=0:=
      (d5Cohom_mk_zero_iff f g hs (z-w)).mpr (hhom z.val z.property)
    rw [Submodule.Quotient.mk_sub] at he
    exact (sub_eq_zero.mp he).symm
  · intro q
    obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
    change F (G (Submodule.Quotient.mk z))=_
    dsimp only [F,G]
    rw [d5CohomMap_mk,d5CohomMap_mk]
    congr 1
    apply Subtype.ext
    exact hret z.val

private theorem d5Cohom_exact_iff_subsingleton (f:A→ₗ[R]B) (g:B→ₗ[R]C)
    (hs:∀ z,g (f z)=0) :
    Function.Exact f g ↔ Subsingleton (d5CohomModule f g hs) := by
  constructor
  · intro he
    constructor
    intro q q'
    obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
    obtain ⟨w,rfl⟩:=Submodule.Quotient.mk_surjective _ q'
    have h (v:LinearMap.ker g):(Submodule.Quotient.mk v:d5CohomModule f g hs)=0:=
      (d5Cohom_mk_zero_iff f g hs v).mpr ((he v.val).mp v.property)
    rw [h,h]
  · intro he z
    refine ⟨fun hz=>?_,?_⟩
    · let v:LinearMap.ker g:=⟨z,hz⟩
      exact (d5Cohom_mk_zero_iff f g hs v).mp (he.elim _ 0)
    · rintro ⟨a,rfl⟩
      exact hs a

private def d5Cohom_firstEquiv (f f':A→ₗ[R]B) (g:B→ₗ[R]C)
    (h:f=f') (hs:∀ z,g (f z)=0) (hs':∀ z,g (f' z)=0) :
    d5CohomModule f g hs≃ₗ[R]d5CohomModule f' g hs' := by
  subst f'
  exact LinearEquiv.refl _ _

end ActualCohomologyRetraction

section ActualCommutingDolbeaultDirections

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private def d5RectL (j:Fin 3) (f:RF) (x:PV×PV) : ℂ :=
  2*(d5Directional (0,Pi.single j Complex.I) f x-
    Complex.I*d5Directional (0,Pi.single j (1:ℂ)) f x)

private def d5RectV (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3) (x:PV×PV) : ℂ :=
  2*(Real.pi:ℂ)*(d j:ℂ)*(d5RectY x.2 j:ℂ)+b j x.1

private theorem d5RectFamilyD_LV (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3)
    {f:RF} {x:PV×PV} (hf:DifferentiableAt ℝ f x) :
    d5RectFamilyD d b j f x=d5RectL j f x+d5RectV d b j x*f x :=
  d5RectFamilyD_dirs d b j hf

private theorem d5RectL_congr {U:Set PV} (hU:IsOpen U) {f g:RF}
    (h:Set.EqOn f g (U×ˢ(Set.univ:Set PV))) (j:Fin 3) {x:PV×PV} (hx:x.1∈U) :
    d5RectL j f x=d5RectL j g x := by
  have he:f=ᶠ[𝓝 x]g:=Filter.mem_of_superset
    ((hU.prod isOpen_univ).mem_nhds (show x∈U×ˢ(Set.univ:Set PV) from ⟨hx,Set.mem_univ _⟩)) h
  unfold d5RectL d5Directional
  rw [he.fderiv_eq]

private theorem d5RectL_cr {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f:RF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set PV)) (d5RectL j f) := by
  let S:=U×ˢ(Set.univ:Set PV)
  have hS:IsOpen S:=hU.prod isOpen_univ
  have hI:=d5CR_constDir hS hf (0,Pi.single j Complex.I)
  have hR:=d5CR_constDir hS hf (0,Pi.single j (1:ℂ))
  exact d5CR_mul hS (d5CR_const S 2)
    (d5CR_add hS hI (d5CR_neg hS (d5CR_mul hS (d5CR_const S Complex.I) hR)))

private theorem d5RectV_cr {U:Set PV} (hU:IsOpen U) (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ)
    (j:Fin 3) (hb:d5CoeffSmooth U (b j)) :
    d5CRSmooth (U×ˢ(Set.univ:Set PV)) (d5RectV d b j) := by
  let S:=U×ˢ(Set.univ:Set PV)
  have hY:d5CRSmooth S (fun x:PV×PV=>(d5RectY x.2 j:ℂ)):=by
    apply d5CR_of_fibers (hU.prod isOpen_univ)
    · simpa only [Function.comp_def,d5RectYLinear_apply] using
        ((d5RectYLinear j).contDiff.comp contDiff_snd).contDiffOn (s:=S)
    · intro x hx
      change DifferentiableAt ℂ (fun _:PV=>(d5RectY x.2 j:ℂ)) x.1
      exact differentiableAt_const _
  exact d5CR_add (hU.prod isOpen_univ)
    (d5CR_mul (hU.prod isOpen_univ) (d5CR_const S (2*(Real.pi:ℂ)*(d j:ℂ))) hY)
    (d5CR_parameter_scalar (V:=PV) hU hb)

private theorem d5RectL_add (j:Fin 3) {f g:RF} {x:PV×PV}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
    d5RectL j (fun x=>f x+g x) x=d5RectL j f x+d5RectL j g x := by
  unfold d5RectL d5Directional
  rw [fderiv_fun_add hf hg]
  simp only [_root_.add_apply]
  ring

private theorem d5RectL_mul (j:Fin 3) {f g:RF} {x:PV×PV}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
    d5RectL j (fun x=>f x*g x) x=f x*d5RectL j g x+g x*d5RectL j f x := by
  unfold d5RectL d5Directional
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

private theorem d5Directional_symmetric {U:Set PV} (hU:IsOpen U) {f:RF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) (u v:PV×PV) {x:PV×PV} (hx:x.1∈U) :
    d5Directional u (d5Directional v f) x=d5Directional v (d5Directional u f) x := by
  have hS:=hU.prod (isOpen_univ (X:=PV))
  have hx':x∈U×ˢ(Set.univ:Set PV):=⟨hx,Set.mem_univ _⟩
  unfold d5Directional
  rw [d5CR_dir_derivative hS hf.1 hx',d5CR_dir_derivative hS hf.1 hx']
  exact (hf.1.contDiffAt (hS.mem_nhds hx')).isSymmSndFDerivAt (by simp) u v

private theorem d5Directional_rectL {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f:RF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) (u:PV×PV) {x:PV×PV} (hx:x.1∈U) :
    d5Directional u (d5RectL j f) x=d5RectL j (d5Directional u f) x := by
  have hS:=hU.prod (isOpen_univ (X:=PV))
  have hx':x∈U×ˢ(Set.univ:Set PV):=⟨hx,Set.mem_univ _⟩
  let F:=d5Directional (0,Pi.single j Complex.I) f
  let G:=d5Directional (0,Pi.single j (1:ℂ)) f
  have hF:DifferentiableAt ℝ F x:=
    ((d5Directional_contDiffOn hS hf.1 _).contDiffAt (hS.mem_nhds hx')).differentiableAt (by simp)
  have hG:DifferentiableAt ℝ G x:=
    ((d5Directional_contDiffOn hS hf.1 _).contDiffAt (hS.mem_nhds hx')).differentiableAt (by simp)
  have hd:HasFDerivAt (fun x=>2*(F x-Complex.I*G x))
      ((2:ℂ) • (fderiv ℝ F x-Complex.I • fderiv ℝ G x)) x:=by
    have hh:=(hF.hasFDerivAt.sub (hG.hasFDerivAt.const_smul Complex.I)).const_smul (2:ℂ)
    rw [show (2:ℂ) • (F-Complex.I • G)=(fun x=>2*(F x-Complex.I*G x)) from
      funext fun q=>by simp [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]] at hh
    exact hh
  have h:=congrArg (fun L:(PV×PV)→L[ℝ]ℂ=>L u) hd.fderiv
  change d5Directional u (d5RectL j f) x=_ at h
  rw [h]
  simp only [_root_.smul_apply,_root_.sub_apply,smul_eq_mul]
  change 2*(d5Directional u F x-Complex.I*d5Directional u G x)=_
  rw [show d5Directional u F x=d5Directional (0,Pi.single j Complex.I) (d5Directional u f) x from
    d5Directional_symmetric hU hf u _ hx,
    show d5Directional u G x=d5Directional (0,Pi.single j (1:ℂ)) (d5Directional u f) x from
      d5Directional_symmetric hU hf u _ hx]
  rfl

private theorem d5RectL_comm {U:Set PV} (hU:IsOpen U) (j k:Fin 3) {f:RF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) {x:PV×PV} (hx:x.1∈U) :
    d5RectL j (d5RectL k f) x=d5RectL k (d5RectL j f) x := by
  unfold d5RectL
  change 2*(d5Directional (0,Pi.single j Complex.I) (d5RectL k f) x-
      Complex.I*d5Directional (0,Pi.single j (1:ℂ)) (d5RectL k f) x)=
    2*(d5Directional (0,Pi.single k Complex.I) (d5RectL j f) x-
      Complex.I*d5Directional (0,Pi.single k (1:ℂ)) (d5RectL j f) x)
  rw [d5Directional_rectL hU k hf _ hx,d5Directional_rectL hU k hf _ hx,
    d5Directional_rectL hU j hf _ hx,d5Directional_rectL hU j hf _ hx]
  unfold d5RectL
  simp only [d5Directional_symmetric hU hf (0,Pi.single j Complex.I)
      (0,Pi.single k Complex.I) hx,
    d5Directional_symmetric hU hf (0,Pi.single j Complex.I)
      (0,Pi.single k (1:ℂ)) hx,
    d5Directional_symmetric hU hf (0,Pi.single j (1:ℂ))
      (0,Pi.single k Complex.I) hx,
    d5Directional_symmetric hU hf (0,Pi.single j (1:ℂ))
      (0,Pi.single k (1:ℂ)) hx]
  ring

private theorem d5RectL_V_zero {U:Set PV} (hU:IsOpen U) (d:Fin 3→ℤ)
    (b:Fin 3→PV→ℂ) (j k:Fin 3) (hjk:j≠k) (hb:d5CoeffSmooth U (b k))
    {x:PV×PV} (hx:x.1∈U) : d5RectL j (d5RectV d b k) x=0 := by
  let Y:PV×PV→L[ℝ]ℂ:=(d5RectYLinear k).comp (ContinuousLinearMap.snd ℝ PV PV)
  have hY (q:PV×PV):Y q=(d5RectY q.2 k:ℂ):=by simp [Y,d5RectYLinear_apply]
  have hB:=d5CR_parameter_scalar (V:=PV) hU hb
  have hB':DifferentiableAt ℝ (fun q:PV×PV=>b k q.1) x:=
    (hB.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show x∈U×ˢ(Set.univ:Set PV) from ⟨hx,Set.mem_univ _⟩))).differentiableAt (by simp)
  have hd:HasFDerivAt (d5RectV d b k)
      ((2*(Real.pi:ℂ)*(d k:ℂ)) • Y+fderiv ℝ (fun q:PV×PV=>b k q.1) x) x:=by
    have h:HasFDerivAt (fun q:PV×PV=>2*(Real.pi:ℂ)*(d k:ℂ)*Y q+b k q.1)
        ((2*(Real.pi:ℂ)*(d k:ℂ)) • Y+fderiv ℝ (fun q:PV×PV=>b k q.1) x) x:=
      (Y.hasFDerivAt.const_smul (2*(Real.pi:ℂ)*(d k:ℂ))).add hB'.hasFDerivAt
    rw [show d5RectV d b k=(fun q:PV×PV=>2*(Real.pi:ℂ)*(d k:ℂ)*(d5RectY q.2 k:ℂ)+b k q.1) from rfl]
    simpa only [hY] using h
  unfold d5RectL d5Directional
  rw [hd.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Y,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd',d5RectYLinear_r,d5RectYLinear_i,Ne.symm hjk,ite_false,mul_zero,
    zero_add,d5CR_scalar_vertical hU hb hx,sub_zero]

/-- The actual three commuting relative Dolbeault components on the
rectangular cover, using the symmetric second real derivative and
independence of the three oscillator potentials. -/
private theorem d5RectFamilyD_comm {U:Set PV} (hU:IsOpen U) (d:Fin 3→ℤ)
    (b:Fin 3→PV→ℂ) (j k:Fin 3) (hjk:j≠k) (hb:∀ i,d5CoeffSmooth U (b i))
    {f:RF} (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) {x:PV×PV} (hx:x.1∈U) :
    d5RectFamilyD d b j (d5RectFamilyD d b k f) x=
      d5RectFamilyD d b k (d5RectFamilyD d b j f) x := by
  let S:=U×ˢ(Set.univ:Set PV)
  have hS:IsOpen S:=hU.prod isOpen_univ
  have hx':x∈S:=⟨hx,Set.mem_univ _⟩
  have hd (a:RF) (ha:d5CRSmooth S a):DifferentiableAt ℝ a x:=
    (ha.1.contDiffAt (hS.mem_nhds hx')).differentiableAt (by simp)
  have he (i:Fin 3):Set.EqOn (d5RectFamilyD d b i f)
      (fun x=>d5RectL i f x+d5RectV d b i x*f x) S:=by
    intro y hy
    exact d5RectFamilyD_LV d b i ((hf.1.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp))
  rw [d5RectFamilyD_LV d b j (hd _ (d5RectFamilyD_cr hU d b k (hb k) hf)),
    d5RectFamilyD_LV d b k (hd _ (d5RectFamilyD_cr hU d b j (hb j) hf)),
    d5RectL_congr hU (he k) j hx,d5RectL_congr hU (he j) k hx,he k hx',he j hx']
  rw [d5RectL_add j (hd _ (d5RectL_cr hU k hf))
    (hd _ (d5CR_mul hS (d5RectV_cr hU d b k (hb k)) hf)),
    d5RectL_add k (hd _ (d5RectL_cr hU j hf))
    (hd _ (d5CR_mul hS (d5RectV_cr hU d b j (hb j)) hf)),
    d5RectL_mul j (hd _ (d5RectV_cr hU d b k (hb k))) (hd _ hf),
    d5RectL_mul k (hd _ (d5RectV_cr hU d b j (hb j))) (hd _ hf),
    d5RectL_V_zero hU d b j k hjk (hb k) hx,
    d5RectL_V_zero hU d b k j (Ne.symm hjk) (hb j) hx,
    d5RectL_comm hU j k hf hx]
  ring

end ActualCommutingDolbeaultDirections

section ActualFlatCommutingOperators

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private def d5RectFlatOK (U:Set PV) (j:Fin 3) (f:RF) : Prop :=
  d5CRSmooth (U×ˢ(Set.univ:Set PV)) f ∧
  ∀ p∈U,∀ z:PV,d5AxisAutomorphy 0 (fun q=>f (p,d5AxisInsert j z q))

private theorem d5RectFlatOK_add {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f g:RF}
    (hf:d5RectFlatOK U j f) (hg:d5RectFlatOK U j g) :
    d5RectFlatOK U j (fun x=>f x+g x) := by
  refine ⟨d5CR_add (hU.prod isOpen_univ) hf.1 hg.1,?_⟩
  intro p hp z
  constructor
  · intro x y
    change f (p,d5AxisInsert j z (x+1,y))+g (p,d5AxisInsert j z (x+1,y))=_
    have h1:f (p,d5AxisInsert j z (x+1,y))=f (p,d5AxisInsert j z (x,y)):=(hf.2 p hp z).1 x y
    have h2:g (p,d5AxisInsert j z (x+1,y))=g (p,d5AxisInsert j z (x,y)):=(hg.2 p hp z).1 x y
    rw [h1,h2]
  · intro x y
    have h1: f (p,d5AxisInsert j z (x,y+1))=f (p,d5AxisInsert j z (x,y)):=by
      simpa using (hf.2 p hp z).2 x y
    have h2: g (p,d5AxisInsert j z (x,y+1))=g (p,d5AxisInsert j z (x,y)):=by
      simpa using (hg.2 p hp z).2 x y
    change f (p,d5AxisInsert j z (x,y+1))+g (p,d5AxisInsert j z (x,y+1))=_
    rw [h1,h2]
    simp

private theorem d5RectFlatOK_mul {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f:RF}
    (hf:d5RectFlatOK U j f) {c:RF}
    (hc:d5CRSmooth (U×ˢ(Set.univ:Set PV)) c)
    (hconst:∀ p∈U,∀ (z:PV) q,c (p,d5AxisInsert j z q)=c (p,z)) :
    d5RectFlatOK U j (fun x=>c x*f x) := by
  refine ⟨d5CR_mul (hU.prod isOpen_univ) hc hf.1,?_⟩
  intro p hp z
  constructor
  · intro x y
    change c (p,d5AxisInsert j z (x+1,y))*f (p,d5AxisInsert j z (x+1,y))=_
    have h1:f (p,d5AxisInsert j z (x+1,y))=f (p,d5AxisInsert j z (x,y)):=(hf.2 p hp z).1 x y
    change _=c (p,d5AxisInsert j z (x,y))*f (p,d5AxisInsert j z (x,y))
    rw [hconst p hp z _,h1,hconst p hp z _]
  · intro x y
    have h1: f (p,d5AxisInsert j z (x,y+1))=f (p,d5AxisInsert j z (x,y)):=by
      simpa using (hf.2 p hp z).2 x y
    change c (p,d5AxisInsert j z (x,y+1))*f (p,d5AxisInsert j z (x,y+1))=_
    rw [hconst p hp z _,h1]
    change _=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((0:ℤ):ℂ)*(x:ℂ))*
      (c (p,d5AxisInsert j z (x,y))*f (p,d5AxisInsert j z (x,y)))
    rw [hconst p hp z _]
    simp

private theorem d5RectFlatOK_const_mul {U:Set PV} (hU:IsOpen U) (j:Fin 3) (a:ℂ) {f:RF}
    (hf:d5RectFlatOK U j f) : d5RectFlatOK U j (fun x=>a*f x) :=
  d5RectFlatOK_mul hU j hf (d5CR_const _ a) (fun _ _ _ _=>rfl)

private theorem d5RectFlatOK_period_global {U:Set PV} (j:Fin 3) {f:RF}
    (hf:d5RectFlatOK U j f) (p:PV) (hp:p∈U) (z:PV) :
    f (p,z+Pi.single j (2:ℂ))=f (p,z) ∧
    f (p,z+Pi.single j (2*Complex.I))=f (p,z) := by
  let q:=d5AxisPair j z
  have he:d5AxisInsert j z q=z:=d5AxisInsert_pair j z
  have hX:=d5AxisInsert_shiftX j z q.1 q.2
  have hY:=d5AxisInsert_shiftY j z q.1 q.2
  change d5AxisInsert j z (q.1+1,q.2)=d5AxisInsert j z q+Pi.single j (2:ℂ) at hX
  change d5AxisInsert j z (q.1,q.2+1)=d5AxisInsert j z q+Pi.single j (2*Complex.I) at hY
  rw [he] at hX hY
  constructor
  · rw [←hX]
    have hh: f (p,d5AxisInsert j z (q.1+1,q.2))=f (p,d5AxisInsert j z q):=(hf.2 p hp z).1 q.1 q.2
    rw [he] at hh
    exact hh
  · rw [←hY]
    have hh: f (p,d5AxisInsert j z (q.1,q.2+1))=f (p,d5AxisInsert j z q):=by
      simpa using (hf.2 p hp z).2 q.1 q.2
    rw [he] at hh
    exact hh

private theorem d5RectFlatOK_dir {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f:RF}
    (hf:d5RectFlatOK U j f) (v:PV×PV) :
    d5RectFlatOK U j (d5Directional v f) := by
  let S:=U×ˢ(Set.univ:Set PV)
  have hS:IsOpen S:=hU.prod isOpen_univ
  refine ⟨d5CR_constDir hS hf.1 v,?_⟩
  intro p hp z
  constructor
  · intro x y
    change d5Directional v f (p,d5AxisInsert j z (x+1,y))=_
    rw [d5AxisInsert_shiftX]
    have hh:=d5Directional_translation hS hf.1.1 ((0:PV),Pi.single j (2:ℂ))
      (fun q hq=>⟨by simpa using hq.1,Set.mem_univ _⟩)
      (fun q hq=>by
        change f (q.1+0,q.2+Pi.single j (2:ℂ))=f q
        rw [add_zero]
        exact (d5RectFlatOK_period_global j hf q.1 hq.1 q.2).1)
      v (show (p,d5AxisInsert j z (x,y))∈S from ⟨hp,Set.mem_univ _⟩)
    simpa only [Prod.mk_add_mk,zero_add,add_zero] using hh
  · intro x y
    change d5Directional v f (p,d5AxisInsert j z (x,y+1))=_
    rw [d5AxisInsert_shiftY]
    have hh:=d5Directional_translation hS hf.1.1 ((0:PV),Pi.single j (2*Complex.I))
      (fun q hq=>⟨by simpa using hq.1,Set.mem_univ _⟩)
      (fun q hq=>by
        change f (q.1+0,q.2+Pi.single j (2*Complex.I))=f q
        rw [add_zero]
        exact (d5RectFlatOK_period_global j hf q.1 hq.1 q.2).2)
      v (show (p,d5AxisInsert j z (x,y))∈S from ⟨hp,Set.mem_univ _⟩)
    have hh':d5Directional v f (p,d5AxisInsert j z (x,y)+Pi.single j (2*Complex.I))=
        d5Directional v f (p,d5AxisInsert j z (x,y)):=by
      simpa only [Prod.mk_add_mk,zero_add,add_zero] using hh
    rw [hh']
    simp

private theorem d5RectFlatOK_of_family {U:Set PV} {d:Fin 3→ℤ} (j:Fin 3) (hj:d j=0)
    {f:RF} (hf:d5RectFamilyOK U d f) : d5RectFlatOK U j f :=
  ⟨hf.1,fun p hp z=>by simpa only [hj] using d5RectPeriods_slice (hf.2 p hp) j z⟩

/-- Any normalized slice-local linear contraction that commutes with
genuine spectator derivatives commutes with the entire other-axis
relative differential, including its oscillator potential. -/
private theorem d5RectAxisOperator_commD {U:Set PV} (hU:IsOpen U) (d:Fin 3→ℤ)
    (b:Fin 3→PV→ℂ) (j k:Fin 3) (hjk:k≠j) (hb:d5CoeffSmooth U (b k)) (A:RF→RF)
    (hloc:∀ (f g:RF) (p z:PV),(∀ q,f (p,d5AxisInsert j z q)=g (p,d5AxisInsert j z q))→A f (p,z)=A g (p,z))
    (hcr:∀ {f:RF},d5RectFlatOK U j f→d5CRSmooth (U×ˢ(Set.univ:Set PV)) (A f))
    (ha:∀ {f g:RF},d5RectFlatOK U j f→d5RectFlatOK U j g→∀ {x:PV×PV},x.1∈U→A (fun y=>f y+g y) x=A f x+A g x)
    (hc:∀ (c:ℂ) {f:RF},d5RectFlatOK U j f→∀ {x:PV×PV},x.1∈U→A (fun y=>c*f y) x=c*A f x)
    (hdir:∀ {f:RF},d5RectFlatOK U j f→∀ (v:PV),v j=0→∀ {x:PV×PV},x.1∈U→
      d5Directional (0,v) (A f) x=A (d5Directional (0,v) f) x)
    {f:RF} (hf:d5RectFlatOK U j f) {x:PV×PV} (hx:x.1∈U) :
    A (d5RectFamilyD d b k f) x=d5RectFamilyD d b k (A f) x := by
  let F:=d5Directional (0,Pi.single k Complex.I) f
  let G:=d5Directional (0,Pi.single k (1:ℂ)) f
  let H:=fun y=>d5RectV d b k y*f y
  let L:=fun y=>2*(F y+(-Complex.I)*G y)
  have hF:d5RectFlatOK U j F:=d5RectFlatOK_dir hU j hf _
  have hG:d5RectFlatOK U j G:=d5RectFlatOK_dir hU j hf _
  have hV:=d5RectV_cr hU d b k hb
  have hVconst (p:PV) (hp:p∈U) (z:PV) (q:ℝ×ℝ):
      d5RectV d b k (p,d5AxisInsert j z q)=d5RectV d b k (p,z):=by
    unfold d5RectV
    rw [d5RectY_insert_other j k hjk]
  have hH:d5RectFlatOK U j H:=d5RectFlatOK_mul hU j hf hV hVconst
  have hG':d5RectFlatOK U j (fun y=>-Complex.I*G y):=d5RectFlatOK_const_mul hU j (-Complex.I) hG
  have hF':d5RectFlatOK U j (fun y=>F y+(-Complex.I)*G y):=d5RectFlatOK_add hU j hF hG'
  have hL:d5RectFlatOK U j L:=d5RectFlatOK_const_mul hU j 2 hF'
  have he:A (d5RectFamilyD d b k f) x=A (fun y=>L y+H y) x:=by
    rcases x with ⟨p,z⟩
    apply hloc
    intro q
    rw [d5RectFamilyD_LV d b k
      ((hf.1.1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
        (show (p,d5AxisInsert j z q)∈U×ˢ(Set.univ:Set PV) from ⟨hx,Set.mem_univ _⟩))).differentiableAt (by simp))]
    unfold L H F G d5RectL
    ring
  rw [he,ha hL hH hx]
  have hLA:A L x=2*(A F x+(-Complex.I)*A G x):=by
    unfold L
    rw [hc 2 hF' hx,ha hF hG' hx,hc (-Complex.I) hG hx]
  have hHA:A H x=d5RectV d b k x*A f x:=by
    have hh:A H x=A (fun y=>d5RectV d b k x*f y) x:=by
      rcases x with ⟨p,z⟩
      apply hloc
      intro q
      simp only [H,hVconst p hx z q]
    rw [hh,hc _ hf hx]
  rw [hLA,hHA,d5RectFamilyD_LV d b k
    (((hcr hf).1.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show x∈U×ˢ(Set.univ:Set PV) from ⟨hx,Set.mem_univ _⟩))).differentiableAt (by simp))]
  unfold d5RectL
  rw [hdir hf (Pi.single k Complex.I) (by simp [Ne.symm hjk]) hx,
    hdir hf (Pi.single k (1:ℂ)) (by simp [Ne.symm hjk]) hx]
  change 2*(A F x+-Complex.I*A G x)+d5RectV d b k x*A f x=
      2*(A F x-Complex.I*A G x)+d5RectV d b k x*A f x
  ring

end ActualFlatCommutingOperators

section ActualFlatGermHomotopy

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private theorem d5RectFlatSolve_commD {U:Set PV} (hU:IsOpen U) (d:Fin 3→ℤ)
    (b:Fin 3→PV→ℂ) (j k:Fin 3) (hjk:k≠j) (hb:d5CoeffSmooth U (b j))
    (hbn:∀ p∈U,‖b j p‖<3*Real.pi/2) (hbk:d5CoeffSmooth U (b k))
    {f:RF} (hf:d5RectFlatOK U j f) {x:PV×PV} (hx:x.1∈U) :
    d5RectFlatSolve j (b j) (d5RectFamilyD d b k f) x=
      d5RectFamilyD d b k (d5RectFlatSolve j (b j) f) x := by
  apply d5RectAxisOperator_commD hU d b j k hjk hbk (d5RectFlatSolve j (b j)) ?_ ?_ ?_ ?_ ?_ hf hx
  · intro f g p z h
    unfold d5RectFlatSolve
    rw [funext h]
  · intro f hf
    exact d5RectFlatSolve_cr hU j hb hbn hf.1 hf.2
  · intro f g hf hg x hx
    exact d5RectFlatSolve_add j (b j) (hbn x.1 hx)
      (d5RectFlatSlice_smooth (d5CR_slice_smooth hf.1 hx) j x.2)
      (d5RectFlatSlice_smooth (d5CR_slice_smooth hg.1 hx) j x.2)
      (hf.2 x.1 hx x.2) (hg.2 x.1 hx x.2)
  · intro c f hf x hx
    exact d5RectFlatSolve_smul j (b j) c (hbn x.1 hx)
      (d5RectFlatSlice_smooth (d5CR_slice_smooth hf.1 hx) j x.2) (hf.2 x.1 hx x.2)
  · intro f hf v hv x hx
    exact d5RectFlatSolve_dir hU j hb hbn hf.1 hf.2 v hv hx

private theorem d5RectFlatProject_commD {U:Set PV} (hU:IsOpen U) (d:Fin 3→ℤ)
    (b:Fin 3→PV→ℂ) (j k:Fin 3) (hjk:k≠j) (hbk:d5CoeffSmooth U (b k))
    {f:RF} (hf:d5RectFlatOK U j f) {x:PV×PV} (hx:x.1∈U) :
    d5RectFlatProject j (d5RectFamilyD d b k f) x=
      d5RectFamilyD d b k (d5RectFlatProject j f) x := by
  apply d5RectAxisOperator_commD hU d b j k hjk hbk (d5RectFlatProject j) ?_ ?_ ?_ ?_ ?_ hf hx
  · intro f g p z h
    unfold d5RectFlatProject
    rw [funext h]
  · intro f hf
    exact d5RectFlatProject_cr hU j hf.1
  · intro f g hf hg x hx
    unfold d5RectFlatProject
    exact d5FlatScalarMean_add
      (d5RectFlatSlice_smooth (d5CR_slice_smooth hf.1 hx) j x.2)
      (d5RectFlatSlice_smooth (d5CR_slice_smooth hg.1 hx) j x.2)
  · intro c f hf x hx
    unfold d5RectFlatProject
    exact d5FlatScalarMean_mul c (fun q=>f (x.1,d5AxisInsert j x.2 q))
  · intro f hf v hv x hx
    exact d5RectFlatProject_dir hU j hf.1 v hv hx

private theorem d5RectGermD_comm (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j k:Fin 3) (hjk:j≠k)
    (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:∀ i,d5CoeffSmooth U₀ (b i))
    (g:d5RectSectionGerm d p) :
    d5RectGermD d b j p U₀ hU₀ hp₀ (hb j) (d5RectGermD d b k p U₀ hU₀ hp₀ (hb k) g)=
      d5RectGermD d b k p U₀ hU₀ hp₀ (hb k) (d5RectGermD d b j p U₀ hU₀ hp₀ (hb j) g) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFamilyD d b j (d5RectFamilyD d b k (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectFamilyD d b k (d5RectFamilyD d b j (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [(hU.inter hU₀).mem_nhds ⟨hp,hp₀⟩] with q hq
  funext z
  exact d5RectFamilyD_comm (hU.inter hU₀) d b j k hjk
    (fun i=>⟨(hb i).1.mono Set.inter_subset_right,(hb i).2.mono Set.inter_subset_right⟩)
    (d5CR_mono hf.1 (fun x hx=>⟨hx.1.1,hx.2⟩)) hq

private theorem d5RectGermS_D_comm (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j k:Fin 3) (hj:d j=0) (hjk:k≠j)
    (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:∀ i,d5CoeffSmooth U₀ (b i))
    (hbn:∀ q∈U₀,‖b j q‖<3*Real.pi/2) (g:d5RectSectionGerm d p) :
    d5RectGermS d j hj (b j) p U₀ hU₀ hp₀ (hb j) hbn
        (d5RectGermD d b k p U₀ hU₀ hp₀ (hb k) g)=
      d5RectGermD d b k p U₀ hU₀ hp₀ (hb k)
        (d5RectGermS d j hj (b j) p U₀ hU₀ hp₀ (hb j) hbn g) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFlatSolve j (b j) (d5RectFamilyD d b k (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectFamilyD d b k (d5RectFlatSolve j (b j) (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [(hU.inter hU₀).mem_nhds ⟨hp,hp₀⟩] with q hq
  funext z
  exact d5RectFlatSolve_commD (hU.inter hU₀) d b j k hjk
    ⟨(hb j).1.mono Set.inter_subset_right,(hb j).2.mono Set.inter_subset_right⟩
    (fun q hq=>hbn q hq.2)
    ⟨(hb k).1.mono Set.inter_subset_right,(hb k).2.mono Set.inter_subset_right⟩
    (d5RectFlatOK_of_family j hj (d5RectFamilyOK_mono hf Set.inter_subset_left)) hq

private theorem d5RectGermP_D_comm (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j k:Fin 3) (hj:d j=0) (hjk:k≠j)
    (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b k))
    (g:d5RectSectionGerm d p) :
    d5RectGermP d j hj p (d5RectGermD d b k p U₀ hU₀ hp₀ hb g)=
      d5RectGermD d b k p U₀ hU₀ hp₀ hb (d5RectGermP d j hj p g) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFlatProject j (d5RectFamilyD d b k (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectFamilyD d b k (d5RectFlatProject j (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [(hU.inter hU₀).mem_nhds ⟨hp,hp₀⟩] with q hq
  funext z
  exact d5RectFlatProject_commD (hU.inter hU₀) d b j k hjk
    ⟨hb.1.mono Set.inter_subset_right,hb.2.mono Set.inter_subset_right⟩
    (d5RectFlatOK_of_family j hj (d5RectFamilyOK_mono hf Set.inter_subset_left)) hq

private theorem d5RectGermS_inverse (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3) (hj:d j=0)
    (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (hbn:∀ q∈U₀,‖b j q‖<3*Real.pi/2) :
    let D:=d5RectGermD d b j p U₀ hU₀ hp₀ hb
    let S:=d5RectGermS d j hj (b j) p U₀ hU₀ hp₀ hb hbn
    let P:=d5RectGermP d j hj p
    (∀ g,S (D g)=g-P g) ∧ ∀ g,D (S g)=g-P g := by
  dsimp only
  constructor
  · intro g
    obtain ⟨g,hg⟩:=g
    obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
    apply Subtype.ext
    change ((fun q z=>d5RectFlatSolve j (b j) (d5RectFamilyD d b j (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
      ((fun q z=>f q z-d5RectFlatProject j (fun x=>f x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [(hU.inter hU₀).mem_nhds ⟨hp,hp₀⟩] with q hq
    funext z
    exact (d5RectFlat_inverse (hU.inter hU₀) d b j hj
      ⟨hb.1.mono Set.inter_subset_right,hb.2.mono Set.inter_subset_right⟩ (fun q hq=>hbn q hq.2)
      (d5CR_mono hf.1 (fun x hx=>⟨hx.1.1,hx.2⟩)) (fun q hq=>hf.2 q hq.1)).2
      (q,z) ⟨hq,Set.mem_univ _⟩
  · intro g
    obtain ⟨g,hg⟩:=g
    obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
    apply Subtype.ext
    change ((fun q z=>d5RectFamilyD d b j (d5RectFlatSolve j (b j) (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
      ((fun q z=>f q z-d5RectFlatProject j (fun x=>f x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [(hU.inter hU₀).mem_nhds ⟨hp,hp₀⟩] with q hq
    funext z
    exact (d5RectFlat_inverse (hU.inter hU₀) d b j hj
      ⟨hb.1.mono Set.inter_subset_right,hb.2.mono Set.inter_subset_right⟩ (fun q hq=>hbn q hq.2)
      (d5CR_mono hf.1 (fun x hx=>⟨hx.1.1,hx.2⟩)) (fun q hq=>hf.2 q hq.1)).1
      (q,z) ⟨hq,Set.mem_univ _⟩

private theorem d5RectGermP_idem (d:Fin 3→ℤ) (j:Fin 3) (hj:d j=0) (p:PV)
    (g:d5RectSectionGerm d p) :
    d5RectGermP d j hj p (d5RectGermP d j hj p g)=d5RectGermP d j hj p g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFlatProject j (d5RectFlatProject j (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectFlatProject j (fun x=>f x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))
  rw [d5RectFlatProject_idem]

end ActualFlatGermHomotopy

section KoszulRetractionOnFixedSubmodule

variable {R M N:Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private def d5FixedSubmodule (P:M→ₗ[R]M) : Submodule R M where
  carrier:={x|P x=x}
  zero_mem':=map_zero _
  add_mem':=by intro a b ha hb; change P (a+b)=a+b; rw [map_add,ha,hb]
  smul_mem':=by intro a x hx; change P (a • x)=a • x; rw [map_smul,hx]

private def d5FixedProject (P:M→ₗ[R]M) (hP:∀ x,P (P x)=P x) :
    M→ₗ[R]d5FixedSubmodule P :=
  P.codRestrict _ hP

private def d5FixedRestrict (P X:M→ₗ[R]M) (hPX:∀ x,P (X x)=X (P x)) :
    ↥(d5FixedSubmodule P)→ₗ[R]↥(d5FixedSubmodule P) :=
  (X.comp (d5FixedSubmodule P).subtype).codRestrict _ (fun x=>by
    change P (X x.val)=X x.val
    rw [hPX,x.property])

private def d5TripleMap (T:M→ₗ[R]N) : (M×M×M)→ₗ[R](N×N×N) where
  toFun x:=(T x.1,T x.2.1,T x.2.2)
  map_add' x y:=by simp
  map_smul' a x:=by simp

private theorem d5OpKoszul_natural (X Y Z:M→ₗ[R]M) (X' Y' Z':N→ₗ[R]N) (T:M→ₗ[R]N)
    (hX:∀ x,X' (T x)=T (X x)) (hY:∀ x,Y' (T x)=T (Y x)) (hZ:∀ x,Z' (T x)=T (Z x)) :
    (∀ x,d5OpKoszul0 X' Y' Z' (T x)=d5TripleMap T (d5OpKoszul0 X Y Z x)) ∧
    (∀ x,d5OpKoszul1 X' Y' Z' (d5TripleMap T x)=d5TripleMap T (d5OpKoszul1 X Y Z x)) ∧
    ∀ x,d5OpKoszul2 X' Y' Z' (d5TripleMap T x)=T (d5OpKoszul2 X Y Z x) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp [d5OpKoszul0,d5TripleMap,hX,hY,hZ]
  · intro x
    simp [d5OpKoszul1,d5TripleMap,hX,hY,hZ]
  · intro x
    simp [d5OpKoszul2,d5TripleMap,hX,hY,hZ]

private theorem d5HomotopyProjection_comm_same (X S P:M→ₗ[R]M)
    (hSX:∀ x,S (X x)=x-P x) (hXS:∀ x,X (S x)=x-P x) :
    ∀ x,P (X x)=X (P x) := by
  intro x
  have h:=congrArg X (hSX x)
  rw [map_sub,hXS] at h
  exact sub_right_inj.mp h

/-- Flat contraction of one coordinate replaces the actual three-term
germ Koszul complex by the complex on fixed normalized means. This is
an isomorphism of the genuine middle cohomology quotient, not just an
equality of dimensions. -/
private def d5KoszulFlatRetractH2 (X Y Z S P:M→ₗ[R]M)
    (hXY:∀ x,X (Y x)=Y (X x)) (hXZ:∀ x,X (Z x)=Z (X x)) (hYZ:∀ x,Y (Z x)=Z (Y x))
    (hP:∀ x,P (P x)=P x) (hPY:∀ x,P (Y x)=Y (P x)) (hPZ:∀ x,P (Z x)=Z (P x))
    (hSX:∀ x,S (X x)=x-P x) (hXS:∀ x,X (S x)=x-P x)
    (hSY:∀ x,S (Y x)=Y (S x)) (hSZ:∀ x,S (Z x)=Z (S x)) :
    let hPX:=d5HomotopyProjection_comm_same X S P hSX hXS
    let X':=d5FixedRestrict P X hPX
    let Y':=d5FixedRestrict P Y hPY
    let Z':=d5FixedRestrict P Z hPZ
    let hXY':∀ x,X' (Y' x)=Y' (X' x):=fun x=>Subtype.ext (hXY x.val)
    let hXZ':∀ x,X' (Z' x)=Z' (X' x):=fun x=>Subtype.ext (hXZ x.val)
    let hYZ':∀ x,Y' (Z' x)=Z' (Y' x):=fun x=>Subtype.ext (hYZ x.val)
    d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z) (d5OpKoszul_sq X Y Z hXY hXZ hYZ).2≃ₗ[R]
      d5CohomModule (d5OpKoszul1 X' Y' Z') (d5OpKoszul2 X' Y' Z') (d5OpKoszul_sq X' Y' Z' hXY' hXZ' hYZ').2 := by
  dsimp only
  let hPX:=d5HomotopyProjection_comm_same X S P hSX hXS
  let X':=d5FixedRestrict P X hPX
  let Y':=d5FixedRestrict P Y hPY
  let Z':=d5FixedRestrict P Z hPZ
  let T:=d5FixedProject P hP
  let I:= (d5FixedSubmodule P).subtype
  have hTX (x:M):X' (T x)=T (X x):=Subtype.ext (hPX x).symm
  have hTY (x:M):Y' (T x)=T (Y x):=Subtype.ext (hPY x).symm
  have hTZ (x:M):Z' (T x)=T (Z x):=Subtype.ext (hPZ x).symm
  have hIX (x:d5FixedSubmodule P):X (I x)=I (X' x):=rfl
  have hIY (x:d5FixedSubmodule P):Y (I x)=I (Y' x):=rfl
  have hIZ (x:d5FixedSubmodule P):Z (I x)=I (Z' x):=rfl
  have hN:=d5OpKoszul_natural X Y Z X' Y' Z' T hTX hTY hTZ
  have hNI:=d5OpKoszul_natural X' Y' Z' X Y Z I hIX hIY hIZ
  apply d5CohomRetractEquiv _ _ _ _ _ _
    (d5TripleMap T) (d5TripleMap T) T (d5TripleMap I) (d5TripleMap I) I
    hN.2.1 hN.2.2 hNI.2.1 hNI.2.2
  · intro z
    apply Prod.ext
    · exact Subtype.ext z.1.property
    · apply Prod.ext
      · exact Subtype.ext z.2.1.property
      · exact Subtype.ext z.2.2.property
  · intro z hz
    refine ⟨d5OpKoszulH2 S z,?_⟩
    have h:=(d5OpKoszul_homotopy X Y Z S P P hSX hXS hSY hSZ).2.2.1 z
    rw [hz,map_zero,zero_add] at h
    exact h

private theorem d5KoszulFlatRetractH3_exact (X Y Z S P:M→ₗ[R]M)
    (hP:∀ x,P (P x)=P x) (hPY:∀ x,P (Y x)=Y (P x)) (hPZ:∀ x,P (Z x)=Z (P x))
    (hSX:∀ x,S (X x)=x-P x) (hXS:∀ x,X (S x)=x-P x)
    (hSY:∀ x,S (Y x)=Y (S x)) (hSZ:∀ x,S (Z x)=Z (S x))
    (hsurj:Function.Surjective (d5OpKoszul2 (d5FixedRestrict P X (d5HomotopyProjection_comm_same X S P hSX hXS))
      (d5FixedRestrict P Y hPY) (d5FixedRestrict P Z hPZ))) :
    Function.Surjective (d5OpKoszul2 X Y Z) := by
  let hPX:=d5HomotopyProjection_comm_same X S P hSX hXS
  let X':=d5FixedRestrict P X hPX
  let Y':=d5FixedRestrict P Y hPY
  let Z':=d5FixedRestrict P Z hPZ
  let I:↥(d5FixedSubmodule P)→ₗ[R]M:=(d5FixedSubmodule P).subtype
  intro z
  obtain ⟨w,hw⟩:=hsurj (d5FixedProject P hP z)
  refine ⟨d5OpKoszulH3 S z+d5TripleMap I w,?_⟩
  rw [map_add,(d5OpKoszul_homotopy X Y Z S P P hSX hXS hSY hSZ).2.2.2]
  have h:= (d5OpKoszul_natural X' Y' Z' X Y Z I (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)).2.2 w
  rw [h,hw]
  change z-P z+P z=z
  exact sub_add_cancel _ _

end KoszulRetractionOnFixedSubmodule

section ActualIndependentAxisProjections

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private def d5RectIndependent (j:Fin 3) (f:RF) : Prop :=
  ∀ (p z:PV) (q:ℝ×ℝ),f (p,d5AxisInsert j z q)=f (p,z)

private theorem d5AxisInsert_comm (j k:Fin 3) (hjk:j≠k) (z:PV) (q r:ℝ×ℝ) :
    d5AxisInsert j (d5AxisInsert k z r) q=d5AxisInsert k (d5AxisInsert j z q) r := by
  ext i
  by_cases hi:i=j
  · subst i
    simp [d5AxisInsert_apply,hjk]
  · by_cases hk:i=k
    · subst i
      simp [d5AxisInsert_apply,Ne.symm hjk]
    · simp [d5AxisInsert_apply,hi,hk]

private theorem d5AxisPair_insert_other (j k:Fin 3) (hjk:j≠k) (z:PV) (q:ℝ×ℝ) :
    d5AxisPair j (d5AxisInsert k z q)=d5AxisPair j z := by
  simp [d5AxisPair,d5RectX,d5RectY,d5AxisInsert_apply,hjk]

private theorem d5RectFlatProject_indep (j:Fin 3) (f:RF) :
    d5RectIndependent j (d5RectFlatProject j f) :=
  fun p z q=>d5RectFlatProject_slice j f p z q

private theorem d5RectFlatProject_eq_of_indep (j:Fin 3) {f:RF} (hf:d5RectIndependent j f) :
    d5RectFlatProject j f=f := by
  funext x
  rcases x with ⟨p,z⟩
  unfold d5RectFlatProject
  rw [show (fun q=>f (p,d5AxisInsert j z q))=(fun _=>f (p,z)) from funext (hf p z),
    d5FlatScalarMean_const]

private theorem d5RectFlatSolve_keep_indep (j k:Fin 3) (hjk:j≠k) (b:PV→ℂ)
    {f:RF} (hf:d5RectIndependent k f) :
    d5RectIndependent k (d5RectFlatSolve j b f) := by
  intro p z q
  unfold d5RectFlatSolve
  rw [d5AxisPair_insert_other j k hjk]
  have he:(fun r=>f (p,d5AxisInsert j (d5AxisInsert k z q) r))=
      (fun r=>f (p,d5AxisInsert j z r)):=by
    funext r
    rw [d5AxisInsert_comm j k hjk,hf]
  rw [he]

private theorem d5RectFlatProject_keep_indep (j k:Fin 3) (hjk:j≠k)
    {f:RF} (hf:d5RectIndependent k f) :
    d5RectIndependent k (d5RectFlatProject j f) := by
  intro p z q
  unfold d5RectFlatProject
  have he:(fun r=>f (p,d5AxisInsert j (d5AxisInsert k z q) r))=
      (fun r=>f (p,d5AxisInsert j z r)):=by
    funext r
    rw [d5AxisInsert_comm j k hjk,hf]
  rw [he]

private theorem d5RectFlatSolve_project_fixed (j k:Fin 3) (hjk:j≠k) (b:PV→ℂ) (f:RF) :
    d5RectFlatProject k (d5RectFlatSolve j b (d5RectFlatProject k f))=
      d5RectFlatSolve j b (d5RectFlatProject k f) :=
  d5RectFlatProject_eq_of_indep k
    (d5RectFlatSolve_keep_indep j k hjk b (d5RectFlatProject_indep k f))

private theorem d5RectFlatProject_project_fixed (j k:Fin 3) (hjk:j≠k) (f:RF) :
    d5RectFlatProject k (d5RectFlatProject j (d5RectFlatProject k f))=
      d5RectFlatProject j (d5RectFlatProject k f) :=
  d5RectFlatProject_eq_of_indep k
    (d5RectFlatProject_keep_indep j k hjk (d5RectFlatProject_indep k f))

private theorem d5RectGermS_preserves_fixed (d:Fin 3→ℤ) (j k:Fin 3) (hj:d j=0) (hk:d k=0)
    (hjk:j≠k) (b:PV→ℂ) (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀)
    (hb:d5CoeffSmooth U₀ b) (hbn:∀ q∈U₀,‖b q‖<3*Real.pi/2) (g:d5RectSectionGerm d p) :
    let S:=d5RectGermS d j hj b p U₀ hU₀ hp₀ hb hbn
    let P:=d5RectGermP d k hk p
    P (S (P g))=S (P g) := by
  dsimp only
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFlatProject k (d5RectFlatSolve j b (d5RectFlatProject k (fun x=>f x.1 x.2))) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectFlatSolve j b (d5RectFlatProject k (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))
  rw [d5RectFlatSolve_project_fixed j k hjk]

private theorem d5RectGermP_preserves_fixed (d:Fin 3→ℤ) (j k:Fin 3) (hj:d j=0) (hk:d k=0)
    (hjk:j≠k) (p:PV) (g:d5RectSectionGerm d p) :
    let Q:=d5RectGermP d j hj p
    let P:=d5RectGermP d k hk p
    P (Q (P g))=Q (P g) := by
  dsimp only
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFlatProject k (d5RectFlatProject j (d5RectFlatProject k (fun x=>f x.1 x.2))) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectFlatProject j (d5RectFlatProject k (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))
  rw [d5RectFlatProject_project_fixed j k hjk]

private theorem d5RectFamilyD_on_mean {U:Set PV} (hU:IsOpen U) (d:Fin 3→ℤ)
    (b:Fin 3→PV→ℂ) (j:Fin 3) (hj:d j=0) {f:RF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) {p z:PV} (hp:p∈U) :
    d5RectFamilyD d b j (d5RectFlatProject j f) (p,z)=b j p*d5RectFlatProject j f (p,z) := by
  let q:=d5AxisPair j z
  have hF:=d5RectFlatProject_cr hU j hf
  have he:=d5RectFamilyD_slice d b j (f:=d5RectFlatProject j f) (p:=p) (z:=z)
    (d5CR_slice_smooth hF hp)
  rw [hj] at he
  have hh:=congrFun he q
  have hconst:(fun q=>d5RectFlatProject j f (p,d5AxisInsert j z q))=
      (fun _=>d5RectFlatProject j f (p,z)):=funext (d5RectFlatProject_slice j f p z)
  rw [hconst,d5FlatAxisDiff_const] at hh
  simpa only [q,d5AxisInsert_pair] using hh.symm

private theorem d5RectGermD_on_mean (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3) (hj:d j=0)
    (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (g:d5RectSectionGerm d p) :
    let B:d5CoeffGerm p:=⟨(b j:Germ (𝓝 p) ℂ),⟨b j,rfl,U₀,hU₀,hp₀,hb⟩⟩
    let P:=d5RectGermP d j hj p
    d5RectGermD d b j p U₀ hU₀ hp₀ hb (P g)=B • P g := by
  dsimp only
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFamilyD d b j (d5RectFlatProject j (fun x=>f x.1 x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>b j q*d5RectFlatProject j (fun x=>f x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  exact d5RectFamilyD_on_mean hU d b j hj hf.1 hq

end ActualIndependentAxisProjections

section GenuineParametricPositiveKernelBasis

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
private theorem d5ParamGaussian_cr {U:Set P} (hU:IsOpen U) (a:ℝ)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) :
    d5CRSmooth (U×ˢ(Set.univ:Set ℝ)) (fun q=>d5ComplexGaussian a (b q.1) q.2) := by
  let S:=U×ˢ(Set.univ:Set ℝ)
  have hS:IsOpen S:=hU.prod isOpen_univ
  have hR:ContDiff ℝ ∞ (fun q:P×ℝ=>(q.2:ℂ)):=Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hB:ContDiffOn ℝ ∞ (fun q:P×ℝ=>b q.1) S:=
    hb.1.comp (contDiff_fst.contDiffOn (s:=S)) (fun q hq=>hq.1)
  apply d5CR_of_fibers hS
  · unfold d5ComplexGaussian
    have hA:ContDiffOn ℝ ∞ (fun q:P×ℝ=>-(a:ℂ)*(q.2:ℂ)^2) S:=
      contDiffOn_const.mul (hR.pow 2).contDiffOn
    exact (hA.sub (hB.mul hR.contDiffOn)).cexp
  · intro q hq
    have hd:= (hb.2 q.1 hq.1).differentiableAt (hU.mem_nhds hq.1)
    change DifferentiableAt ℂ (fun p:P=>Complex.exp (-(a:ℂ)*(q.2:ℂ)^2-b p*(q.2:ℂ))) q.1
    have h1:DifferentiableAt ℂ (fun _:P=>-(a:ℂ)*(q.2:ℂ)^2) q.1:=differentiableAt_const _
    have h2:DifferentiableAt ℂ (fun _:P=>(q.2:ℂ)) q.1:=differentiableAt_const _
    exact (h1.sub (hd.mul h2)).cexp

omit [FiniteDimensional ℝ P] in
/-- The actual homogeneous Gaussian kernel has uniform Schwartz
bounds on every compact set of complex flat parameters, in every
vertical derivative order. The proof uses the same affine oscillator
recurrence and Gaussian bound as the inhomogeneous primitive. -/
private theorem d5ParamGaussian_uniform {U:Set P} (hU:IsOpen U) {a:ℝ} (ha:0<a)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) :
    d5UniformVerticalSchwartz U (fun q=>d5ComplexGaussian a (b q.1) q.2) := by
  let g:=fun q:P×ℝ=>d5ComplexGaussian a (b q.1) q.2
  let L:=fun q:P×ℝ=>2*(a:ℂ)*(q.2:ℂ)+b q.1
  have hg:=d5ParamGaussian_cr hU a hb
  have h0:d5UniformWeighted U g:=by
    intro K hK hKU n
    obtain ⟨B,hB⟩:=(hK.image_of_continuousOn (hb.1.continuousOn.mono hKU)).isBounded.exists_norm_le
    obtain ⟨C,hC,h⟩:=d5Gaussian_weighted (show 0<a/2 by positivity) n
    refine ⟨Real.exp (B^2/(2*a))*C,by positivity,fun p hp x=>?_⟩
    have hh:=h x
    have he:‖d5Gaussian (a/2) x‖=Real.exp (-(a/2)*x^2):=by
      change ‖((Real.exp (-(a/2)*x^2)):ℂ)‖=_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [he] at hh
    calc
      _≤(1+|x|)^n*(Real.exp (B^2/(2*a))*Real.exp (-(a/2)*x^2)):=
        mul_le_mul_of_nonneg_left (d5ComplexGaussian_norm ha (hB _ ⟨p,hp,rfl⟩) x) (by positivity)
      _=Real.exp (B^2/(2*a))*((1+|x|)^n*Real.exp (-(a/2)*x^2)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hh (by positivity)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih=>
    cases m with
    | zero=>simpa only [iteratedDeriv_zero] using h0
    | succ m=>
      let T:=fun q:P×ℝ=>∑ i∈Finset.range (m+1),(m.choose i:ℂ)*
        iteratedDeriv i (fun x=>L (q.1,x)) q.2*
        iteratedDeriv (m-i) (fun x=>g (q.1,x)) q.2
      have hT:d5UniformWeighted U T:=by
        apply d5UniformWeighted_sum
        intro i hi
        have hL:=d5UniformComplexLinearGrowth a hb.1.continuousOn i
        have hgi:=ih (m-i) (by omega)
        have he:(fun q:P×ℝ=>(m.choose i:ℂ)*iteratedDeriv i (fun x=>L (q.1,x)) q.2*
            iteratedDeriv (m-i) (fun x=>g (q.1,x)) q.2)=
          (fun q=>(m.choose i:ℂ)*(iteratedDeriv i (fun x=>L (q.1,x)) q.2*
            iteratedDeriv (m-i) (fun x=>g (q.1,x)) q.2)):=by funext q; ring
        rw [he]
        exact d5UniformWeighted_const_mul _ (d5UniformWeighted_growth hL hgi)
      intro K hK hKU n
      obtain ⟨C,hC,h⟩:=hT K hK hKU n
      refine ⟨C,hC,fun p hp x=>?_⟩
      have hgs:=d5ComplexGaussian_smooth a (b p)
      have hLs:ContDiff ℝ ∞ (fun x:ℝ=>L (p,x)):=by
        change ContDiff ℝ ∞ (fun x:ℝ=>2*(a:ℂ)*(x:ℂ)+b p)
        exact (contDiff_const.mul Complex.ofRealCLM.contDiff).add contDiff_const
      have hprod:iteratedDeriv m (fun x=>L (p,x)*g (p,x)) x=T (p,x):=by
        change iteratedDeriv m ((fun y=>L (p,y))*(fun y=>g (p,y))) x=_
        simpa only [T,mul_assoc] using iteratedDeriv_mul
          (hLs.contDiffAt.of_le (by simp)) (hgs.contDiffAt.of_le (by simp))
      have hd:deriv (fun x=>g (p,x))=(fun x=>-(L (p,x)*g (p,x))):=by
        funext x
        rw [show deriv (fun x=>g (p,x)) x=-(2*(a:ℂ)*(x:ℂ)+b p)*g (p,x) from
          (d5ComplexGaussian_derivative a (b p) x).deriv]
        dsimp only [L]
        ring
      change (1+|x|)^n*‖iteratedDeriv (m+1) (fun x=>g (p,x)) x‖≤C
      rw [iteratedDeriv_succ',hd]
      change (1+|x|)^n*‖iteratedDeriv m (-(fun x=>L (p,x)*g (p,x))) x‖≤C
      rw [iteratedDeriv_neg,hprod,norm_neg]
      exact h p hp x

omit [FiniteDimensional ℝ P] in
private theorem d5ParamGaussian_class {U:Set P} (hU:IsOpen U) {a:ℝ} (ha:0<a)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) :
    d5ParamSchwartzClass U (fun q=>d5ComplexGaussian a (b q.1) q.2) :=
  ⟨d5ParamGaussian_cr hU a hb,d5ParamGaussian_uniform hU ha hb⟩

private def d5ParamKernelBasis (d:ℤ) (b:P→ℂ) (r:Fin d.toNat) (q:P×(ℝ×ℝ)) : ℂ :=
  d5ParamAxisSynth d (r.val:ℤ)
    (fun q:P×ℝ=>d5ComplexGaussian (Real.pi*(d:ℝ)) (2*(Real.pi:ℂ)*(r.val:ℂ)+b q.1) q.2) 0 0 q

private theorem d5ParamKernelBasis_cr {U:Set P} (hU:IsOpen U) (d:ℤ) (hd:0<d)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (r:Fin d.toNat) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5ParamKernelBasis d b r) := by
  have hB:d5CoeffSmooth U (fun p=>2*(Real.pi:ℂ)*(r.val:ℂ)+b p):=
    ⟨contDiffOn_const.add hb.1,(differentiableOn_const _).add hb.2⟩
  exact d5ParamAxisSynth_cr hU (d5ParamGaussian_class hU
    (mul_pos Real.pi_pos (by exact_mod_cast hd)) hB) d (r.val:ℤ) 0 0

omit [FiniteDimensional ℝ P] in
private theorem d5ParamKernelBasis_slice {U:Set P} (hU:IsOpen U) (d:ℤ) (hd:0<d)
    {b:P→ℂ} (hb:d5CoeffSmooth U b) (r:Fin d.toNat) {p:P} (hp:p∈U) :
    (fun q=>d5ParamKernelBasis d b r (p,q))=d5AxisKernelBasis hd (b p) r := by
  have hB:d5CoeffSmooth U (fun p=>2*(Real.pi:ℂ)*(r.val:ℂ)+b p):=
    ⟨contDiffOn_const.add hb.1,(differentiableOn_const _).add hb.2⟩
  have hg:=d5ParamGaussian_class hU (mul_pos Real.pi_pos (show (0:ℝ)<(d:ℝ) by exact_mod_cast hd)) hB
  have he:=d5ParamAxisSynth_slice hU hg d (r.val:ℤ) 0 0 hp
  have hs:d5ParamSchwartz_slice hg hp=d5ComplexGaussianSchwartz
      (show 0<Real.pi*(d:ℝ) from mul_pos Real.pi_pos (by exact_mod_cast hd))
      (2*(Real.pi:ℂ)*(r.val:ℂ)+b p) := by
    ext x
    rfl
  rw [hs] at he
  exact he

end GenuineParametricPositiveKernelBasis

section PositiveAxisKoszulRetraction

variable {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]

private def d5KoszulSwap1 : (M×M×M)→ₗ[R](M×M×M) where
  toFun x:=(x.2.1,x.1,x.2.2)
  map_add' x y:=by simp
  map_smul' a x:=by simp

private def d5KoszulSwap2 : (M×M×M)→ₗ[R](M×M×M) where
  toFun x:=(-x.1,x.2.2,x.2.1)
  map_add' x y:=by simp; abel
  map_smul' a x:=by simp

private theorem d5KoszulSwap1_2 (X Y Z:M→ₗ[R]M) (x:M×M×M) :
    d5OpKoszul1 Y X Z (d5KoszulSwap1 (R:=R) x)=d5KoszulSwap2 (R:=R) (d5OpKoszul1 X Y Z x) := by
  apply Prod.ext
  · change Y x.1-X x.2.1=-(X x.2.1-Y x.1)
    abel
  · rfl

private theorem d5KoszulSwap2_3 (X Y Z:M→ₗ[R]M) (x:M×M×M) :
    d5OpKoszul2 Y X Z (d5KoszulSwap2 (R:=R) x)=(-LinearMap.id:M→ₗ[R]M) (d5OpKoszul2 X Y Z x) := by
  change Y x.2.1-X x.2.2+Z (-x.1)=-(X x.2.2-Y x.2.1+Z x.1)
  rw [map_neg]
  abel

private def d5KoszulSwapH2 (X Y Z:M→ₗ[R]M)
    (hXY:∀ x,X (Y x)=Y (X x)) (hXZ:∀ x,X (Z x)=Z (X x)) (hYZ:∀ x,Y (Z x)=Z (Y x)) :
    d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z) (d5OpKoszul_sq X Y Z hXY hXZ hYZ).2≃ₗ[R]
      d5CohomModule (d5OpKoszul1 Y X Z) (d5OpKoszul2 Y X Z)
        (d5OpKoszul_sq Y X Z (fun x=>(hXY x).symm) hYZ hXZ).2 :=
  d5CohomRetractEquiv _ _ _ _ _ _ d5KoszulSwap1 d5KoszulSwap2 (-LinearMap.id)
    d5KoszulSwap1 d5KoszulSwap2 (-LinearMap.id)
    (d5KoszulSwap1_2 X Y Z) (d5KoszulSwap2_3 X Y Z)
    (d5KoszulSwap1_2 Y X Z) (d5KoszulSwap2_3 Y X Z)
    (fun x=>by ext <;> simp [d5KoszulSwap2])
    (fun x hx=>⟨0,by simp [d5KoszulSwap2]⟩)

private def d5RestrictedOfPreserved (P X:M→ₗ[R]M) (h:∀ x,P (X (P x))=X (P x)) :
    ↥(d5FixedSubmodule P)→ₗ[R]↥(d5FixedSubmodule P) :=
  (X.comp (d5FixedSubmodule P).subtype).codRestrict _ (fun x=>by
    change P (X x.val)=X x.val
    have he:=h x.val
    rw [x.property] at he
    exact he)

private def d5PositiveProjection (X S:M→ₗ[R]M) (hXS:∀ x,X (S x)=x) :
    M→ₗ[R]LinearMap.ker X :=
  (LinearMap.id-S.comp X).codRestrict _ (fun x=>by
    change X (x-S (X x))=0
    rw [map_sub,hXS,sub_self])

private def d5KernelRestrict (X Y:M→ₗ[R]M) (hXY:∀ x,X (Y x)=Y (X x)) :
    LinearMap.ker X→ₗ[R]LinearMap.ker X :=
  (Y.comp (LinearMap.ker X).subtype).codRestrict _ (fun x=>by
    change X (Y x.val)=0
    rw [hXY,x.property,map_zero])

private def d5PositiveCohomDiff (X Y Z:M→ₗ[R]M)
    (hXY:∀ x,X (Y x)=Y (X x)) (hXZ:∀ x,X (Z x)=Z (X x)) :
    (LinearMap.ker X×LinearMap.ker X)→ₗ[R]LinearMap.ker X where
  toFun x:=d5KernelRestrict X Y hXY x.2-d5KernelRestrict X Z hXZ x.1
  map_add' x y:=by simp; abel
  map_smul' a x:=by simp [smul_sub]

/-- Surjective positive-axis contraction removes its exterior direction
entirely, leaving the true two-transverse scalar Koszul complex on its
holomorphic kernel. -/
private def d5PositiveKoszulH2 (X Y Z S:M→ₗ[R]M)
    (hXY:∀ x,X (Y x)=Y (X x)) (hXZ:∀ x,X (Z x)=Z (X x)) (hYZ:∀ x,Y (Z x)=Z (Y x))
    (hXS:∀ x,X (S x)=x) (hSY:∀ x,S (Y x)=Y (S x)) (hSZ:∀ x,S (Z x)=Z (S x)) :
    d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z)
      (d5OpKoszul_sq X Y Z hXY hXZ hYZ).2≃ₗ[R]
      d5CohomModule (d5PositiveCohomDiff X Y Z hXY hXZ)
        (0:LinearMap.ker X→ₗ[R]M) (fun _=>rfl) := by
  let P:=d5PositiveProjection X S hXS
  let I:LinearMap.ker X→ₗ[R]M:=(LinearMap.ker X).subtype
  let α:(M×M×M)→ₗ[R](LinearMap.ker X×LinearMap.ker X):=
    { toFun:=fun x=>(P x.2.1,P x.2.2),map_add':=by simp,map_smul':=by simp }
  let β:(M×M×M)→ₗ[R]LinearMap.ker X:=
    { toFun:=fun x=>P x.2.2,map_add':=by simp,map_smul':=by simp }
  let α':(LinearMap.ker X×LinearMap.ker X)→ₗ[R](M×M×M):=
    { toFun:=fun x=>(0,I x.1,I x.2),map_add':=by simp,map_smul':=by simp }
  let β':LinearMap.ker X→ₗ[R](M×M×M):=
    { toFun:=fun x=>(0,0,I x),map_add':=by simp,map_smul':=by simp }
  have hPY (x:M):P (Y x)=d5KernelRestrict X Y hXY (P x):=by
    apply Subtype.ext
    change Y x-S (X (Y x))=Y (x-S (X x))
    rw [hXY,hSY,map_sub]
  have hPZ (x:M):P (Z x)=d5KernelRestrict X Z hXZ (P x):=by
    apply Subtype.ext
    change Z x-S (X (Z x))=Z (x-S (X x))
    rw [hXZ,hSZ,map_sub]
  apply d5CohomRetractEquiv _ _ _ _ _ _ α β (0:M→ₗ[R]M) α' β' (0:M→ₗ[R]M)
  · intro x
    change d5KernelRestrict X Y hXY (P x.2.2)-d5KernelRestrict X Z hXZ (P x.2.1)=P (Y x.2.2-Z x.2.1)
    rw [map_sub,hPY,hPZ]
  · intro x
    simp
  · intro x
    apply Prod.ext
    · change X x.1.val-Y 0=0
      rw [x.1.property,map_zero,sub_zero]
    · apply Prod.ext
      · change X x.2.val-Z 0=0
        rw [x.2.property,map_zero,sub_zero]
      · rfl
  · intro x
    change X x.val-Y 0+Z 0=0
    rw [x.property,map_zero,map_zero,sub_zero,add_zero]
  · intro x
    apply Subtype.ext
    change x.val-S (X x.val)=x.val
    rw [x.property,map_zero,sub_zero]
  · intro x hx
    refine ⟨d5OpKoszulH2 S x,?_⟩
    have hSX (z:M):S (X z)=z-((LinearMap.id:M→ₗ[R]M)-S.comp X) z:=by
      change S (X z)=z-(z-S (X z))
      abel
    have hXS' (z:M):X (S z)=z-(0:M→ₗ[R]M) z:=by simp [hXS]
    have h:= (d5OpKoszul_homotopy X Y Z S (LinearMap.id-S.comp X) 0 hSX hXS' hSY hSZ).2.2.1 x
    rw [hx,map_zero,zero_add] at h
    exact h

end PositiveAxisKoszulRetraction

section ActualPositiveAxisReduction

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ
local notation "AF" => PV×(ℝ×ℝ)→ℂ

private def d5RectAxisLift (j:Fin 3) (f:AF) (x:PV×PV):ℂ:=f (x.1,d5AxisPair j x.2)

private def d5RectAxisRestrict (j:Fin 3) (f:RF) (x:PV×(ℝ×ℝ)):ℂ:=f (x.1,d5AxisInsert j 0 x.2)

private theorem d5RectAxisLift_cr {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f:AF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set PV)) (d5RectAxisLift j f) := by
  have hL:ContDiff ℝ ∞ (fun x:PV×PV=>(x.1,d5AxisPair j x.2)):=by
    simpa only [Function.comp_def,d5AxisPairCLM_apply] using
      (contDiff_fst.prodMk ((d5AxisPairCLM j).contDiff.comp contDiff_snd))
  apply d5CR_of_fibers (hU.prod isOpen_univ)
    (hf.1.comp hL.contDiffOn (fun x hx=>⟨hx.1,Set.mem_univ _⟩))
  intro x hx
  exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hf
    (show (x.1,d5AxisPair j x.2)∈U×ˢ(Set.univ:Set (ℝ×ℝ)) from ⟨hx.1,Set.mem_univ _⟩)

private theorem d5RectAxisRestrict_cr {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f:RF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set (ℝ×ℝ))) (d5RectAxisRestrict j f) := by
  have hL:ContDiff ℝ ∞ (fun x:PV×(ℝ×ℝ)=>(x.1,d5AxisInsert j 0 x.2)):=by
    simpa only [Function.comp_def,d5AxisInsertCLM_apply] using
      (contDiff_fst.prodMk ((d5AxisInsertCLM j).contDiff.comp (contDiff_const.prodMk contDiff_snd)))
  apply d5CR_of_fibers (hU.prod isOpen_univ)
    (hf.1.comp hL.contDiffOn (fun x hx=>⟨hx.1,Set.mem_univ _⟩))
  intro x hx
  exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hf
    (show (x.1,d5AxisInsert j 0 x.2)∈U×ˢ(Set.univ:Set PV) from ⟨hx.1,Set.mem_univ _⟩)

private theorem d5RectAxisLift_indep (j k:Fin 3) (hjk:j≠k) (f:AF) :
    d5RectIndependent k (d5RectAxisLift j f) := by
  intro p z q
  unfold d5RectAxisLift
  rw [d5AxisPair_insert_other j k hjk]

private theorem d5RectAxisLift_slice (j:Fin 3) (f:AF) (p z:PV) :
    (fun q=>d5RectAxisLift j f (p,d5AxisInsert j z q))=(fun q=>f (p,q)) := by
  funext q
  unfold d5RectAxisLift
  rw [d5AxisPair_insert]

private theorem d5RectAxisLift_restrict_actual (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) {f:RF} {p z:PV}
    (hk:∀ z q,f (p,d5AxisInsert k z q)=f (p,z))
    (hl:∀ z q,f (p,d5AxisInsert l z q)=f (p,z)) :
    d5RectAxisLift j (d5RectAxisRestrict j f) (p,z)=f (p,z) := by
  have he:d5AxisInsert j 0 (d5AxisPair j z)=d5AxisInsert k (d5AxisInsert l z 0) 0:=by
    ext i
    by_cases hi:i=j
    · subst i
      have heq:=congrFun (d5AxisInsert_pair j z) j
      simp only [d5AxisInsert_apply,ite_true] at heq ⊢
      simp only [hjk,hjl,ite_false]
      exact heq
    · by_cases hik:i=k
      · subst i
        simp [d5AxisInsert_apply,Ne.symm hjk]
      · have hil:i=l:=by
          have hi' := Fin.val_injective.ne hi
          have hik' := Fin.val_injective.ne hik
          have hjk' := Fin.val_injective.ne hjk
          have hjl' := Fin.val_injective.ne hjl
          have hkl' := Fin.val_injective.ne hkl
          apply Fin.ext
          omega
        subst i
        simp [d5AxisInsert_apply,Ne.symm hjl,Ne.symm hkl]
  unfold d5RectAxisLift d5RectAxisRestrict
  rw [he,hk,hl]

private theorem d5RectAxisLift_periods (d:Fin 3→ℤ) (j:Fin 3)
    (hflat:∀ k,k≠j→d k=0) {f:AF} {p:PV}
    (ha:d5AxisAutomorphy (d j) (fun q=>f (p,q))) :
    d5RectPeriods d (fun z=>d5RectAxisLift j f (p,z)) := by
  constructor
  · intro k z
    by_cases h:k=j
    · subst k
      let q:=d5AxisPair j z
      have he:d5AxisPair j (z+Pi.single j (2:ℂ))=(q.1+1,q.2):=by
        unfold q d5AxisPair
        rw [d5RectX_real_shift,d5RectY_real_shift]
        simp
      simp only [d5RectAxisLift]
      rw [he]
      exact ha.1 q.1 q.2
    · simp only [d5RectAxisLift]
      rw [d5AxisPair_otherShift j k h]
  · intro k z
    by_cases h:k=j
    · subst k
      let q:=d5AxisPair j z
      have he:d5AxisPair j (z+Pi.single j (2*Complex.I))=(q.1,q.2+1):=by
        unfold q d5AxisPair
        rw [d5RectX_imag_shift,d5RectY_imag_shift]
        simp
      simp only [d5RectAxisLift]
      rw [he]
      exact ha.2 q.1 q.2
    · simp only [d5RectAxisLift]
      rw [d5AxisPair_otherShift j k h,hflat k h]
      simp [d5AxisPhase]

private theorem d5RectAxisLift_D (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3)
    {f:AF} {p:PV} (hf:ContDiff ℝ ∞ (fun q=>f (p,q))) (z:PV) :
    d5RectFamilyD d b j (d5RectAxisLift j f) (p,z)=
       d5AxisTwistedDolbeault (d j) (b j p) (fun q=>f (p,q)) (d5AxisPair j z) := by
  have hL:ContDiff ℝ ∞ (fun w=>d5RectAxisLift j f (p,w)):=by
    simpa only [d5RectAxisLift,Function.comp_def,d5AxisPairCLM_apply] using hf.comp (d5AxisPairCLM j).contDiff
  have he:=d5RectFamilyD_slice d b j (f:=d5RectAxisLift j f) (p:=p) (z:=z) hL
  rw [d5RectAxisLift_slice] at he
  have hh:=congrFun he (d5AxisPair j z)
  simpa only [d5AxisInsert_pair] using hh.symm

private theorem d5RectPositiveSolve_actual {U:Set PV} (hU:IsOpen U)
    (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (hb:d5CoeffSmooth U (b j)) {f:RF} (hf:d5RectFamilyOK U d f)
    (hk:∀ p∈U,∀ z q,f (p,d5AxisInsert k z q)=f (p,z))
    (hl:∀ p∈U,∀ z q,f (p,d5AxisInsert l z q)=f (p,z)) :
    ∃ u:RF,d5RectFamilyOK U d u ∧ d5RectIndependent k u ∧ d5RectIndependent l u ∧
      (∀ p∈U,∀ z,d5RectFamilyD d b j u (p,z)=f (p,z)) ∧
      ∀ p∈U,∀ r:Fin (d j).toNat,d5AxisCoeff (fun q=>u (p,d5AxisInsert j 0 q)) (r.val:ℤ) 0=0 := by
  let F:=d5RectAxisRestrict j f
  have hF:=d5RectAxisRestrict_cr hU j hf.1
  have hFa (p:PV) (hp:p∈U):d5AxisAutomorphy (d j) (fun q=>F (p,q)):=
    d5RectPeriods_slice (hf.2 p hp) j 0
  obtain ⟨u,hu,hua⟩:=d5ParamPositiveAxis_twisted_exact hU (d j) hd hb hF hFa
  refine ⟨d5RectAxisLift j u,⟨d5RectAxisLift_cr hU j hu,fun p hp=>
    d5RectAxisLift_periods d j hflat (hua p hp).1⟩,
    d5RectAxisLift_indep j k hjk u,d5RectAxisLift_indep j l hjl u,?_,?_⟩
  · intro p hp z
    rw [d5RectAxisLift_D d b j (d5CR_slice_smooth hu hp), (hua p hp).2.1]
    exact d5RectAxisLift_restrict_actual j k l hjk hjl hkl (hk p hp) (hl p hp)
  · intro p hp r
    rw [d5RectAxisLift_slice]
    exact (hua p hp).2.2 r

private def d5RectPositiveBasis (j:Fin 3) (d:ℤ) (b:PV→ℂ) (r:Fin d.toNat) : RF :=
  d5RectAxisLift j (d5ParamKernelBasis d b r)

private theorem d5RectPositiveBasis_spec {U:Set PV} (hU:IsOpen U)
    (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j:Fin 3)
    (hd:0<d j) (hflat:∀ k,k≠j→d k=0) (hb:d5CoeffSmooth U (b j)) (r:Fin (d j).toNat) :
    d5RectFamilyOK U d (d5RectPositiveBasis j (d j) (b j) r) ∧
      (∀ k,k≠j→d5RectIndependent k (d5RectPositiveBasis j (d j) (b j) r)) ∧
      (∀ p∈U,∀ z,d5RectFamilyD d b j (d5RectPositiveBasis j (d j) (b j) r) (p,z)=0) ∧
      ∀ p∈U,∀ s:Fin (d j).toNat,
        d5AxisCoeff (fun q=>d5RectPositiveBasis j (d j) (b j) r (p,d5AxisInsert j 0 q)) (s.val:ℤ) 0=
          if s=r then 1 else 0 := by
  let F:=d5ParamKernelBasis (d j) (b j) r
  have hF:=d5ParamKernelBasis_cr hU (d j) hd hb r
  have he (p:PV) (hp:p∈U):(fun q=>F (p,q))=d5AxisKernelBasis hd (b j p) r:=
    d5ParamKernelBasis_slice hU (d j) hd hb r hp
  refine ⟨⟨d5RectAxisLift_cr hU j hF,?_⟩,fun k hk=>d5RectAxisLift_indep j k (Ne.symm hk) F,?_,?_⟩
  · intro p hp
    apply d5RectAxisLift_periods d j hflat
    rw [he p hp]
    exact (d5AxisKernelBasis_closed hd (b j p) r).2.1
  · intro p hp z
    unfold d5RectPositiveBasis
    rw [d5RectAxisLift_D d b j (d5CR_slice_smooth hF hp),he p hp,(d5AxisKernelBasis_closed hd (b j p) r).2.2]
    rfl
  · intro p hp s
    unfold d5RectPositiveBasis
    rw [d5RectAxisLift_slice,he p hp,d5AxisKernelBasis_coeff]

private def d5RectPositiveCoeff (j:Fin 3) (f:RF) (r:ℤ) (p:PV) : ℂ :=
  d5AxisCoeff (fun q=>f (p,d5AxisInsert j 0 q)) r 0

private theorem d5RectPositiveCoeff_cr {U:Set PV} (hU:IsOpen U) (j:Fin 3) {f:RF}
    (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) (r:ℤ) :
    d5CoeffSmooth U (d5RectPositiveCoeff j f r) := by
  have h:=d5ParamAxisCoeff_cr hU (d5RectAxisRestrict_cr hU j hf) r
  refine ⟨h.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun p hp=>⟨hp,Set.mem_univ _⟩),fun p hp=>?_⟩
  exact (d5CR_parameter_differentiable (hU.prod isOpen_univ) h
    (show (p,(0:ℝ))∈U×ˢ(Set.univ:Set ℝ) from ⟨hp,Set.mem_univ _⟩)).differentiableWithinAt

private theorem d5RectPositiveKernel_expansion {U:Set PV} (hU:IsOpen U)
    (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hb:d5CoeffSmooth U (b j)) {f:RF} (hf:d5RectFamilyOK U d f)
    (hk:∀ p∈U,∀ z q,f (p,d5AxisInsert k z q)=f (p,z))
    (hl:∀ p∈U,∀ z q,f (p,d5AxisInsert l z q)=f (p,z))
    (hz:∀ p∈U,∀ z,d5RectFamilyD d b j f (p,z)=0) :
    ∀ p∈U,∀ z,f (p,z)=∑ r:Fin (d j).toNat,
      d5RectPositiveCoeff j f (r.val:ℤ) p*d5RectPositiveBasis j (d j) (b j) r (p,z) := by
  intro p hp z
  let F:=d5RectAxisRestrict j f
  have hF:=d5RectAxisRestrict_cr hU j hf.1
  have hFa:d5AxisAutomorphy (d j) (fun q=>F (p,q)):=d5RectPeriods_slice (hf.2 p hp) j 0
  have hFz:d5AxisTwistedDolbeault (d j) (b j p) (fun q=>F (p,q))=0:=by
    rw [show (fun q=>F (p,q))=(fun q=>f (p,d5AxisInsert j 0 q)) from rfl,
      d5RectFamilyD_slice d b j (d5CR_slice_smooth hf.1 hp)]
    funext q
    exact hz p hp _
  have he:=d5AxisKernelBasis_span hd (b j p) (d5CR_slice_smooth hF hp) hFa hFz
  rw [←d5RectAxisLift_restrict_actual j k l hjk hjl hkl (hk p hp) (hl p hp)]
  change F (p,d5AxisPair j z)=_
  have hh:F (p,d5AxisPair j z)=_:=congrFun he (d5AxisPair j z)
  rw [hh]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show d5RectPositiveBasis j (d j) (b j) r (p,z)=
      d5AxisKernelBasis hd (b j p) r (d5AxisPair j z) from
    congrFun (d5ParamKernelBasis_slice hU (d j) hd hb r hp) (d5AxisPair j z)]
  rfl

end ActualPositiveAxisReduction

section ActualPositiveGermFixedAxes

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private def d5RectDoubleFixed (d:Fin 3→ℤ) (p:PV) (k l:Fin 3) (hk:d k=0) (hl:d l=0) :
    Submodule (d5CoeffGerm p) ↥(d5RectSectionGerm d p) :=
  d5FixedSubmodule (d5RectGermP d k hk p) ⊓ d5FixedSubmodule (d5RectGermP d l hl p)

private theorem d5RectGermFixed_rep (d:Fin 3→ℤ) (p:PV) (k l:Fin 3)
    (hk:d k=0) (hl:d l=0)
    (g:d5RectDoubleFixed d p k l hk hl) :
    ∃ f:RF,((fun q z=>f (q,z)):Germ (𝓝 p) (PV→ℂ))=g.val.val ∧
    ∃ U:Set PV,IsOpen U ∧ p∈U ∧ d5RectFamilyOK U d f ∧
      (∀ p∈U,∀ z q,f (p,d5AxisInsert k z q)=f (p,z)) ∧
      ∀ p∈U,∀ z q,f (p,d5AxisInsert l z q)=f (p,z) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨g,hs⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hs
  let F:RF:=fun x=>f x.1 x.2
  let G:↥(d5RectSectionGerm d p):=⟨(f:Germ (𝓝 p) (PV→ℂ)),⟨f,rfl,U,hU,hp,hf⟩⟩
  have hK := congrArg Subtype.val (show d5RectGermP d k hk p G=G from hg.1)
  have hL := congrArg Subtype.val (show d5RectGermP d l hl p G=G from hg.2)
  change ((fun q z=>d5RectFlatProject k F (q,z)):Germ (𝓝 p) (PV→ℂ))=f at hK
  change ((fun q z=>d5RectFlatProject l F (q,z)):Germ (𝓝 p) (PV→ℂ))=f at hL
  obtain ⟨K,hK,hKo,hKp⟩:=mem_nhds_iff.mp (Germ.coe_eq.mp hK)
  obtain ⟨L,hL,hLo,hLp⟩:=mem_nhds_iff.mp (Germ.coe_eq.mp hL)
  refine ⟨F,rfl,U∩(K∩L),hU.inter (hKo.inter hLo),⟨hp,hKp,hLp⟩,
    d5RectFamilyOK_mono hf Set.inter_subset_left,?_,?_⟩
  · intro q hq z r
    have H (z:PV):d5RectFlatProject k F (q,z)=F (q,z):=congrFun (hK hq.2.1) z
    rw [←H (d5AxisInsert k z r),d5RectFlatProject_slice,H]
  · intro q hq z r
    have H (z:PV):d5RectFlatProject l F (q,z)=F (q,z):=congrFun (hL hq.2.2) z
    rw [←H (d5AxisInsert l z r),d5RectFlatProject_slice,H]

private def d5RectGermFromFamily (d:Fin 3→ℤ) (p:PV) {U:Set PV} (hU:IsOpen U) (hp:p∈U)
    (f:RF) (hf:d5RectFamilyOK U d f) : ↥(d5RectSectionGerm d p) :=
  ⟨(fun q z=>f (q,z):Germ (𝓝 p) (PV→ℂ)),⟨fun q z=>f (q,z),rfl,U,hU,hp,by
    convert hf using 1⟩⟩

private theorem d5RectGermFromFamily_fixed (d:Fin 3→ℤ) (p:PV) (k:Fin 3) (hk:d k=0)
    {U:Set PV} (hU:IsOpen U) (hp:p∈U) (f:RF) (hf:d5RectFamilyOK U d f)
    (h:∀ q∈U,∀ z r,f (q,d5AxisInsert k z r)=f (q,z)) :
    d5RectGermP d k hk p (d5RectGermFromFamily d p hU hp f hf)=d5RectGermFromFamily d p hU hp f hf := by
  apply Subtype.ext
  change ((fun q z=>d5RectFlatProject k (fun x=>f (x.1,x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>f (q,z)):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  unfold d5RectFlatProject
  change d5FlatScalarMean (fun r=>f (q,d5AxisInsert k z r))=f (q,z)
  rw [show (fun r=>f (q,d5AxisInsert k z r))=(fun _=>f (q,z)) from funext (h q hq z),
    d5FlatScalarMean_const]

private def d5RectDoubleGermD (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j)) :
    ↥(d5RectDoubleFixed d p k l hk hl)→ₗ[d5CoeffGerm p]↥(d5RectDoubleFixed d p k l hk hl) :=
  ((d5RectGermD d b j p U₀ hU₀ hp₀ hb).comp (d5RectDoubleFixed d p k l hk hl).subtype).codRestrict _
    (fun x=>by
      refine ⟨?_,?_⟩
      · change d5RectGermP d k hk p (d5RectGermD d b j p U₀ hU₀ hp₀ hb x.val)=
          d5RectGermD d b j p U₀ hU₀ hp₀ hb x.val
        rw [d5RectGermP_D_comm d b k j hk hjk p U₀ hU₀ hp₀ hb,
          (show d5RectGermP d k hk p x.val=x.val from x.property.1)]
      · change d5RectGermP d l hl p (d5RectGermD d b j p U₀ hU₀ hp₀ hb x.val)=
          d5RectGermD d b j p U₀ hU₀ hp₀ hb x.val
        rw [d5RectGermP_D_comm d b l j hl hjl p U₀ hU₀ hp₀ hb,
          (show d5RectGermP d l hl p x.val=x.val from x.property.2)])

private def d5RectPositiveCoeffMap (p:PV) (j:Fin 3) (r:ℤ) :
    Germ (𝓝 p) (PV→ℂ)→Germ (𝓝 p) ℂ :=
  Germ.map' (fun f q=>d5AxisCoeff (fun z=>f q (d5AxisInsert j 0 z)) r 0) (by
    intro f g h
    filter_upwards [h] with q hq
    rw [hq])

private def d5RectPositiveCoeffLinear (d:Fin 3→ℤ) (p:PV) (j:Fin 3) (r:ℤ) :
    ↥(d5RectSectionGerm d p)→ₗ[d5CoeffGerm p] d5CoeffGerm p where
  toFun g:=⟨d5RectPositiveCoeffMap p j r g.val,by
    obtain ⟨f,hf,U,hU,hp,hs⟩:=g.property
    refine ⟨d5RectPositiveCoeff j (fun x=>f x.1 x.2) r,?_,U,hU,hp,
      d5RectPositiveCoeff_cr hU j hs.1 r⟩
    rw [←hf]
    rfl⟩
  map_add':=by
    rintro ⟨g,hg⟩ ⟨v,hv⟩
    obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
    obtain ⟨F,rfl,V,hV,hq,hF⟩:=hv
    apply Subtype.ext
    change ((fun q=>d5AxisCoeff (fun z=>f q (d5AxisInsert j 0 z)+F q (d5AxisInsert j 0 z)) r 0):
      Germ (𝓝 p) ℂ)=
      ((fun q=>d5AxisCoeff (fun z=>f q (d5AxisInsert j 0 z)) r 0+
        d5AxisCoeff (fun z=>F q (d5AxisInsert j 0 z)) r 0):Germ (𝓝 p) ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards [hU.mem_nhds hp,hV.mem_nhds hq] with q hu hv
    exact d5AxisCoeff_add _ _ r 0
      (d5RectFlatSlice_smooth (f:=fun x=>f x.1 x.2) (p:=q) (d5CR_slice_smooth hf.1 hu) j 0).continuous
      (d5RectFlatSlice_smooth (f:=fun x=>F x.1 x.2) (p:=q) (d5CR_slice_smooth hF.1 hv) j 0).continuous
  map_smul':=by
    rintro ⟨a,ha⟩ ⟨g,hg⟩
    obtain ⟨b,rfl,V,hV,hq,hb⟩:=ha
    obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
    apply Subtype.ext
    change ((fun q=>d5AxisCoeff (fun z=>b q*f q (d5AxisInsert j 0 z)) r 0):Germ (𝓝 p) ℂ)=
      ((fun q=>b q*d5AxisCoeff (fun z=>f q (d5AxisInsert j 0 z)) r 0):Germ (𝓝 p) ℂ)
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun q=> d5AxisCoeff_const_mul (b q) _ r 0)

private def d5RectDoubleCoeff (d:Fin 3→ℤ) (p:PV) (j k l:Fin 3) (hk:d k=0) (hl:d l=0) :
    ↥(d5RectDoubleFixed d p k l hk hl)→ₗ[d5CoeffGerm p]
      (Fin (d j).toNat→d5CoeffGerm p) where
  toFun g r:=d5RectPositiveCoeffLinear d p j (r.val:ℤ) g.val
  map_add' x y:=by funext r; simp
  map_smul' a x:=by funext r; simp

end ActualPositiveGermFixedAxes

section ActualPositiveGermInverse

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private theorem d5RectDoubleD_normal_surj (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (g:d5RectDoubleFixed d p k l hk hl) :
    ∃ w:d5RectDoubleFixed d p k l hk hl,
      d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb w=g ∧
      d5RectDoubleCoeff d p j k l hk hl w=0 := by
  obtain ⟨f,hrep,U,hU,hp,hf,hfk,hfl⟩:=d5RectGermFixed_rep d p k l hk hl g
  let V:=U∩U₀
  have hV:IsOpen V:=hU.inter hU₀
  have hpV:p∈V:=⟨hp,hp₀⟩
  have hb':d5CoeffSmooth V (b j):=⟨hb.1.mono Set.inter_subset_right,hb.2.mono Set.inter_subset_right⟩
  obtain ⟨u,hu,huk,hul,hD,hC⟩:=d5RectPositiveSolve_actual hV d b j k l hjk hjl hkl hd hflat hb'
    (d5RectFamilyOK_mono hf Set.inter_subset_left) (fun q hq=>hfk q hq.1) (fun q hq=>hfl q hq.1)
  let w₀:=d5RectGermFromFamily d p hV hpV u hu
  let w:d5RectDoubleFixed d p k l hk hl:=⟨w₀,⟨
    d5RectGermFromFamily_fixed d p k hk hV hpV u hu (fun q _=>huk q),
    d5RectGermFromFamily_fixed d p l hl hV hpV u hu (fun q _=>hul q)⟩⟩
  refine ⟨w,?_,?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change ((fun q z=>d5RectFamilyD d b j (fun x=>u (x.1,x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=g.val.val
    rw [←hrep]
    apply Germ.coe_eq.mpr
    filter_upwards [hV.mem_nhds hpV] with q hq
    funext z
    have he:(fun x:PV×PV=>u (x.1,x.2))=u:=by funext x; cases x; rfl
    rw [he]
    exact hD q hq z
  · funext r
    apply Subtype.ext
    change ((fun q=>d5AxisCoeff (fun z=>u (q,d5AxisInsert j 0 z)) (r.val:ℤ) 0):Germ (𝓝 p) ℂ)=0
    apply Germ.coe_eq.mpr
    filter_upwards [hV.mem_nhds hpV] with q hq
    exact hC q hq r

private theorem d5RectDoubleD_normal_kernel (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (g:d5RectDoubleFixed d p k l hk hl)
    (hD:d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb g=0)
    (hC:d5RectDoubleCoeff d p j k l hk hl g=0) : g=0 := by
  obtain ⟨f,hrep,U,hU,hp,hf,hfk,hfl⟩:=d5RectGermFixed_rep d p k l hk hl g
  have hD':=congrArg (fun x:↥(d5RectDoubleFixed d p k l hk hl)=>x.val.val) hD
  change d5RectGermMap p (d5RectFamilyD d b j) (d5RectFamilyD_local d b j) g.val.val=0 at hD'
  rw [←hrep] at hD'
  change ((fun q z=>d5RectFamilyD d b j (fun x=>f (x.1,x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=0 at hD'
  have he:(fun x:PV×PV=>f (x.1,x.2))=f:=by funext x; cases x; rfl
  rw [he] at hD'
  obtain ⟨T,hT,hTo,hTp⟩:=mem_nhds_iff.mp (Germ.coe_eq.mp hD')
  let V:=U∩(U₀∩T)
  have hV:IsOpen V:=hU.inter (hU₀.inter hTo)
  have hpV:p∈V:=⟨hp,hp₀,hTp⟩
  have hb':d5CoeffSmooth V (b j):=
    ⟨hb.1.mono (fun q hq=>hq.2.1),hb.2.mono (fun q hq=>hq.2.1)⟩
  have hD0 (q:PV) (hq:q∈V) (z:PV):d5RectFamilyD d b j f (q,z)=0:=
    congrFun (hT hq.2.2) z
  have hC0 (r:Fin (d j).toNat):
      ∀ᶠ q in 𝓝 p,d5RectPositiveCoeff j f (r.val:ℤ) q=0:=by
    have hr:=congrArg (fun x:Fin (d j).toNat→d5CoeffGerm p=>(x r).val) hC
    change d5RectPositiveCoeffMap p j (r.val:ℤ) g.val.val=0 at hr
    rw [←hrep] at hr
    change ((fun q=>d5RectPositiveCoeff j f (r.val:ℤ) q):Germ (𝓝 p) ℂ)=0 at hr
    exact Germ.coe_eq.mp hr
  have hC_all:∀ᶠ q in 𝓝 p,∀ r:Fin (d j).toNat,d5RectPositiveCoeff j f (r.val:ℤ) q=0:=
    Filter.eventually_all.mpr hC0
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val=0
  rw [←hrep]
  apply Germ.coe_eq.mpr
  filter_upwards [hV.mem_nhds hpV,hC_all] with q hq hCq
  funext z
  rw [d5RectPositiveKernel_expansion hV d b j k l hjk hjl hkl hd hb'
    (d5RectFamilyOK_mono hf Set.inter_subset_left) (fun q hq=>hfk q hq.1) (fun q hq=>hfl q hq.1)
    hD0 q hq z]
  simp [hCq]

private theorem d5RectDoubleD_normal_bijective (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j)) :
    Function.Bijective ((d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb).comp
      (LinearMap.ker (d5RectDoubleCoeff d p j k l hk hl)).subtype) := by
  let D:=d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb
  let C:=d5RectDoubleCoeff d p j k l hk hl
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply d5RectDoubleD_normal_kernel d b p j k l hk hl hjk hjl hkl hd U₀ hU₀ hp₀ hb (x.val-y.val)
    · change D (x.val-y.val)=0
      rw [map_sub D x.val y.val]
      exact sub_eq_zero.mpr hxy
    · change C (x.val-y.val)=0
      rw [map_sub C x.val y.val,show C x.val=0 from x.property,show C y.val=0 from y.property,sub_self]
  · intro g
    obtain ⟨w,hwD,hwC⟩:=d5RectDoubleD_normal_surj d b p j k l hk hl hjk hjl hkl hd hflat
      U₀ hU₀ hp₀ hb g
    exact ⟨⟨w,hwC⟩,hwD⟩

/-- The normalized genuine positive-axis primitive is now a linear
right inverse over the full native holomorphic germ ring, because
the initial Fourier coefficients impose uniqueness. -/
private def d5RectDoublePositiveS (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j)) :
    ↥(d5RectDoubleFixed d p k l hk hl)→ₗ[d5CoeffGerm p]↥(d5RectDoubleFixed d p k l hk hl) :=
  (LinearMap.ker (d5RectDoubleCoeff d p j k l hk hl)).subtype.comp
    (LinearEquiv.ofBijective _ (d5RectDoubleD_normal_bijective d b p j k l hk hl hjk hjl hkl hd hflat U₀ hU₀ hp₀ hb)).symm.toLinearMap

private theorem d5RectDoublePositiveS_right (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (g:d5RectDoubleFixed d p k l hk hl) :
    d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb
        (d5RectDoublePositiveS d b p j k l hk hl hjk hjl hkl hd hflat U₀ hU₀ hp₀ hb g)=g :=
  (LinearEquiv.ofBijective _ (d5RectDoubleD_normal_bijective d b p j k l hk hl hjk hjl hkl hd hflat U₀ hU₀ hp₀ hb)).apply_symm_apply g

end ActualPositiveGermInverse

section ActualPositiveGermBasis

local notation "PV" => AbelianCover 3

private def d5RectDoublePositiveBasis (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (r:Fin (d j).toNat) : ↥(d5RectDoubleFixed d p k l hk hl) := by
  let f:=d5RectPositiveBasis j (d j) (b j) r
  have hf:=d5RectPositiveBasis_spec hU₀ d b j hd hflat hb r
  let g:=d5RectGermFromFamily d p hU₀ hp₀ f hf.1
  exact ⟨g,⟨d5RectGermFromFamily_fixed d p k hk hU₀ hp₀ f hf.1 (fun q _=>hf.2.1 k (Ne.symm hjk) q),
    d5RectGermFromFamily_fixed d p l hl hU₀ hp₀ f hf.1 (fun q _=>hf.2.1 l (Ne.symm hjl) q)⟩⟩

private theorem d5RectDoublePositiveBasis_D (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (r:Fin (d j).toNat) :
    d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb
      (d5RectDoublePositiveBasis d b p j k l hk hl hjk hjl hd hflat U₀ hU₀ hp₀ hb r)=0 := by
  apply Subtype.ext
  apply Subtype.ext
  let f:=d5RectPositiveBasis j (d j) (b j) r
  change ((fun q z=>d5RectFamilyD d b j (fun x=>f (x.1,x.2)) (q,z)):Germ (𝓝 p) (PV→ℂ))=0
  have he:(fun x:PV×PV=>f (x.1,x.2))=f:=by funext x; cases x; rfl
  rw [he]
  apply Germ.coe_eq.mpr
  filter_upwards [hU₀.mem_nhds hp₀] with q hq
  funext z
  exact (d5RectPositiveBasis_spec hU₀ d b j hd hflat hb r).2.2.1 q hq z

private theorem d5RectDoublePositiveBasis_coeff (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (r s:Fin (d j).toNat) :
    d5RectDoubleCoeff d p j k l hk hl
      (d5RectDoublePositiveBasis d b p j k l hk hl hjk hjl hd hflat U₀ hU₀ hp₀ hb r) s=
        if s=r then 1 else 0 := by
  let f:=d5RectPositiveBasis j (d j) (b j) r
  have h0:= (d5RectPositiveBasis_spec hU₀ d b j hd hflat hb r).2.2.2
  by_cases h:s=r
  · rw [ite_eq_left h]
    apply Subtype.ext
    change ((fun q=>d5RectPositiveCoeff j f (s.val:ℤ) q):Germ (𝓝 p) ℂ)=1
    apply Germ.coe_eq.mpr
    filter_upwards [hU₀.mem_nhds hp₀] with q hq
    simpa [d5RectPositiveCoeff,f,h] using h0 q hq s
  · rw [ite_eq_right h]
    apply Subtype.ext
    change ((fun q=>d5RectPositiveCoeff j f (s.val:ℤ) q):Germ (𝓝 p) ℂ)=0
    apply Germ.coe_eq.mpr
    filter_upwards [hU₀.mem_nhds hp₀] with q hq
    simpa [d5RectPositiveCoeff,f,h] using h0 q hq s

/-- Exact finite rank of the actual parametric positive holomorphic
kernel: the residue coefficients give a linear equivalence with the
finite free module over the native germ ring, with an explicit Gaussian
theta family supplying the inverse basis. -/
private def d5RectDoublePositiveKernelEquiv (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j)) :
    ↥(LinearMap.ker (d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb))≃ₗ[d5CoeffGerm p]
      (Fin (d j).toNat→d5CoeffGerm p) := by
  let D:=d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ hb
  let C:=d5RectDoubleCoeff d p j k l hk hl
  let B:=d5RectDoublePositiveBasis d b p j k l hk hl hjk hjl hd hflat U₀ hU₀ hp₀ hb
  apply LinearEquiv.ofBijective (C.comp (LinearMap.ker D).subtype)
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply d5RectDoubleD_normal_kernel d b p j k l hk hl hjk hjl hkl hd U₀ hU₀ hp₀ hb (x.val-y.val)
    · change D (x.val-y.val)=0
      rw [map_sub D x.val y.val,show D x.val=0 from x.property,show D y.val=0 from y.property,sub_self]
    · change C (x.val-y.val)=0
      rw [map_sub C x.val y.val]
      exact sub_eq_zero.mpr hxy
  · intro a
    let w:=∑ r:Fin (d j).toNat,a r • B r
    have hD:D w=0:=by
      unfold w
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro r hr
      rw [map_smul]
      have he:D (B r)=0:=d5RectDoublePositiveBasis_D d b p j k l hk hl hjk hjl hd hflat U₀ hU₀ hp₀ hb r
      rw [he,smul_zero]
    refine ⟨⟨w,hD⟩,?_⟩
    change C w=a
    funext s
    rw [show C w=∑ r:Fin (d j).toNat,a r • C (B r) by simp [w,map_sum,map_smul]]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hC (r:Fin (d j).toNat):C (B r) s=if s=r then 1 else 0:=
      d5RectDoublePositiveBasis_coeff d b p j k l hk hl hjk hjl hd hflat U₀ hU₀ hp₀ hb r s
    simp_rw [hC]
    rw [Finset.sum_eq_single s]
    · simp
    · intro r hr hrs
      simp [Ne.symm hrs]
    · simp

end ActualPositiveGermBasis

section TwoFlatAxisCohomology

variable {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]

private def d5KoszulH2Y (S:M→ₗ[R]M) : (M×M×M)→ₗ[R](M×M×M) where
  toFun x:=(-S x.1,0,S x.2.2)
  map_add' x y:=by simp; abel
  map_smul' a x:=by simp

private def d5KoszulH3Y (S:M→ₗ[R]M) : M→ₗ[R](M×M×M) where
  toFun x:=(0,-S x,0)
  map_add' x y:=by simp; abel
  map_smul' a x:=by simp

private def d5KoszulH2Z (S:M→ₗ[R]M) : (M×M×M)→ₗ[R](M×M×M) where
  toFun x:=(-S x.2.1,-S x.2.2,0)
  map_add' x y:=by simp; constructor <;> abel
  map_smul' a x:=by simp

private def d5KoszulH3Z (S:M→ₗ[R]M) : M→ₗ[R](M×M×M) where
  toFun x:=(S x,0,0)
  map_add' x y:=by simp
  map_smul' a x:=by simp

private theorem d5KoszulFlatHomotopyY (X Y Z S P:M→ₗ[R]M)
    (hSY:∀ x,S (Y x)=x-P x) (hYS:∀ x,Y (S x)=x-P x)
    (hSX:∀ x,S (X x)=X (S x)) (hSZ:∀ x,S (Z x)=Z (S x)) :
    (∀ x,d5KoszulH3Y S (d5OpKoszul2 X Y Z x)+d5OpKoszul1 X Y Z (d5KoszulH2Y S x)=
      x-d5TripleMap P x) ∧
    ∀ x,d5OpKoszul2 X Y Z (d5KoszulH3Y S x)=x-P x := by
  constructor
  · intro x
    apply Prod.ext
    · simp [d5KoszulH3Y,d5KoszulH2Y,d5OpKoszul1,d5TripleMap,map_neg,hYS]
    · apply Prod.ext
      · simp [d5KoszulH3Y,d5KoszulH2Y,d5OpKoszul1,d5OpKoszul2,d5TripleMap,map_neg,map_sub,map_add,hSY,hSX,hSZ]
        abel
      · simp [d5KoszulH3Y,d5KoszulH2Y,d5OpKoszul1,d5TripleMap,hYS]
  · intro x
    simp [d5KoszulH3Y,d5OpKoszul2,hYS]

private theorem d5KoszulFlatHomotopyZ (X Y Z T Q:M→ₗ[R]M)
    (hTZ:∀ x,T (Z x)=x-Q x) (hZT:∀ x,Z (T x)=x-Q x)
    (hTX:∀ x,T (X x)=X (T x)) (hTY:∀ x,T (Y x)=Y (T x)) :
    (∀ x,d5KoszulH3Z T (d5OpKoszul2 X Y Z x)+d5OpKoszul1 X Y Z (d5KoszulH2Z T x)=
      x-d5TripleMap Q x) ∧
    ∀ x,d5OpKoszul2 X Y Z (d5KoszulH3Z T x)=x-Q x := by
  constructor
  · intro x
    apply Prod.ext
    · simp [d5KoszulH3Z,d5KoszulH2Z,d5OpKoszul1,d5OpKoszul2,d5TripleMap,map_neg,map_sub,map_add,hTZ,hTX,hTY]
      abel
    · apply Prod.ext <;> simp [d5KoszulH3Z,d5KoszulH2Z,d5OpKoszul1,d5TripleMap,hZT]
  · intro x
    simp [d5KoszulH3Z,d5OpKoszul2,hZT]

private def d5JointFixed (P Q:M→ₗ[R]M) : Submodule R M :=
  d5FixedSubmodule P ⊓ d5FixedSubmodule Q

private def d5JointProject (P Q:M→ₗ[R]M) (hQ:∀ x,Q (Q x)=Q x)
    (hPQ:∀ x,P (Q (P x))=Q (P x)) : M→ₗ[R]d5JointFixed P Q :=
  (Q.comp P).codRestrict _ (fun x=>⟨hPQ x,hQ (P x)⟩)

private def d5JointRestrict (P Q X:M→ₗ[R]M)
    (hPX:∀ x,P (X x)=X (P x)) (hQX:∀ x,Q (X x)=X (Q x)) :
    ↥(d5JointFixed P Q)→ₗ[R]↥(d5JointFixed P Q) :=
  (X.comp (d5JointFixed P Q).subtype).codRestrict _ (fun x=>by
    refine ⟨?_,?_⟩
    · change P (X x.val)=X x.val
      rw [hPX,show P x.val=x.val from x.property.1]
    · change Q (X x.val)=X x.val
      rw [hQX,show Q x.val=x.val from x.property.2])

/-- Both transverse flat homotopies act on the actual relative Koszul
complex. Their composition retracts directly to the joint fixed
submodule, without assuming their chosen inverse kernels commute. -/
private def d5KoszulTwoFlatH2 (X Y Z S T P Q:M→ₗ[R]M)
    (hXY:∀ x,X (Y x)=Y (X x)) (hXZ:∀ x,X (Z x)=Z (X x)) (hYZ:∀ x,Y (Z x)=Z (Y x))
    (hQ:∀ x,Q (Q x)=Q x) (hPQ:∀ x,P (Q (P x))=Q (P x))
    (hPX:∀ x,P (X x)=X (P x)) (hPY:∀ x,P (Y x)=Y (P x)) (hPZ:∀ x,P (Z x)=Z (P x))
    (hQX:∀ x,Q (X x)=X (Q x)) (hQY:∀ x,Q (Y x)=Y (Q x)) (hQZ:∀ x,Q (Z x)=Z (Q x))
    (hSY:∀ x,S (Y x)=x-P x) (hYS:∀ x,Y (S x)=x-P x)
    (hSX:∀ x,S (X x)=X (S x)) (hSZ:∀ x,S (Z x)=Z (S x))
    (hTZ:∀ x,T (Z x)=x-Q x) (hZT:∀ x,Z (T x)=x-Q x)
    (hTX:∀ x,T (X x)=X (T x)) (hTY:∀ x,T (Y x)=Y (T x)) :
    let X':=d5JointRestrict P Q X hPX hQX
    let Y':=d5JointRestrict P Q Y hPY hQY
    let Z':=d5JointRestrict P Q Z hPZ hQZ
    let hXY':∀ x,X' (Y' x)=Y' (X' x):=fun x=>Subtype.ext (hXY x.val)
    let hXZ':∀ x,X' (Z' x)=Z' (X' x):=fun x=>Subtype.ext (hXZ x.val)
    let hYZ':∀ x,Y' (Z' x)=Z' (Y' x):=fun x=>Subtype.ext (hYZ x.val)
    d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z) (d5OpKoszul_sq X Y Z hXY hXZ hYZ).2≃ₗ[R]
      d5CohomModule (d5OpKoszul1 X' Y' Z') (d5OpKoszul2 X' Y' Z') (d5OpKoszul_sq X' Y' Z' hXY' hXZ' hYZ').2 := by
  dsimp only
  let X':=d5JointRestrict P Q X hPX hQX
  let Y':=d5JointRestrict P Q Y hPY hQY
  let Z':=d5JointRestrict P Q Z hPZ hQZ
  let F:=d5JointProject P Q hQ hPQ
  let I:↥(d5JointFixed P Q)→ₗ[R]M:=(d5JointFixed P Q).subtype
  have hFX (x:M):X' (F x)=F (X x):=Subtype.ext (by
    change X (Q (P x))=Q (P (X x))
    rw [hPX,hQX])
  have hFY (x:M):Y' (F x)=F (Y x):=Subtype.ext (by
    change Y (Q (P x))=Q (P (Y x))
    rw [hPY,hQY])
  have hFZ (x:M):Z' (F x)=F (Z x):=Subtype.ext (by
    change Z (Q (P x))=Q (P (Z x))
    rw [hPZ,hQZ])
  have hN:=d5OpKoszul_natural X Y Z X' Y' Z' F hFX hFY hFZ
  have hNI:=d5OpKoszul_natural X' Y' Z' X Y Z I (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
  apply d5CohomRetractEquiv _ _ _ _ _ _
    (d5TripleMap F) (d5TripleMap F) F (d5TripleMap I) (d5TripleMap I) I
    hN.2.1 hN.2.2 hNI.2.1 hNI.2.2
  · intro x
    have h (z:d5JointFixed P Q):F (I z)=z:=Subtype.ext (by
      change Q (P z.val)=z.val
      rw [show P z.val=z.val from z.property.1,show Q z.val=z.val from z.property.2])
    exact Prod.ext (h x.1) (Prod.ext (h x.2.1) (h x.2.2))
  · intro x hx
    let v:=d5TripleMap P x
    have hv:d5OpKoszul2 X Y Z v=0:=by
      have h:=(d5OpKoszul_natural X Y Z X Y Z P (fun x=>(hPX x).symm)
        (fun x=>(hPY x).symm) (fun x=>(hPZ x).symm)).2.2 x
      rw [hx,map_zero] at h
      exact h
    have h1:=(d5KoszulFlatHomotopyY X Y Z S P hSY hYS hSX hSZ).1 x
    rw [hx,map_zero,zero_add] at h1
    have h2:=(d5KoszulFlatHomotopyZ X Y Z T Q hTZ hZT hTX hTY).1 v
    rw [hv,map_zero,zero_add] at h2
    refine ⟨d5KoszulH2Y S x+d5KoszulH2Z T v,?_⟩
    rw [map_add,h1,h2]
    change x-v+(v-d5TripleMap Q v)=x-d5TripleMap Q v
    abel

end TwoFlatAxisCohomology

section ActualScalarPairCohomology

variable {R K M I:Type} [CommRing R] [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]

private def d5ScalarPairDiff (a b:R) : (K×K)→ₗ[R]K where
  toFun x:=a • x.2-b • x.1
  map_add' x y:=by simp [smul_add]; abel
  map_smul' c x:=by simp [smul_sub,smul_smul,mul_comm]

private def d5ScalarPairQuotMap (a b:R) (E:K≃ₗ[R](I→R)) :
    K→ₗ[R](I→R ⧸ (Ideal.span {a,b}:Submodule R R)) where
  toFun z i:=Submodule.Quotient.mk (E z i)
  map_add' z w:=by funext i; simp
  map_smul' c z:=by
    funext i
    change (Submodule.Quotient.mk (E (c • z) i):R⧸(Ideal.span {a,b}:Submodule R R))=
      c • Submodule.Quotient.mk (E z i)
    rw [map_smul]
    exact Submodule.Quotient.mk_smul (Ideal.span {a,b}:Submodule R R) c (E z i)

private theorem d5ScalarPairQuotMap_surj (a b:R) (E:K≃ₗ[R](I→R)) :
    Function.Surjective (d5ScalarPairQuotMap a b E) := by
  intro q
  choose r hr using fun i=>Submodule.Quotient.mk_surjective (Ideal.span {a,b}:Submodule R R) (q i)
  refine ⟨E.symm r,?_⟩
  funext i
  change (Submodule.Quotient.mk (E (E.symm r) i):R⧸(Ideal.span {a,b}:Submodule R R))=q i
  rw [E.apply_symm_apply]
  exact hr i

private theorem d5ScalarPair_range_ker (a b:R) (E:K≃ₗ[R](I→R)) :
    LinearMap.range (d5ScalarPairDiff (K:=K) a b)=LinearMap.ker (d5ScalarPairQuotMap a b E) := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    change d5ScalarPairQuotMap a b E (d5ScalarPairDiff a b w)=0
    funext i
    change (Submodule.Quotient.mk (E (a • w.2-b • w.1) i):R⧸(Ideal.span {a,b}:Submodule R R))=0
    rw [Submodule.Quotient.mk_eq_zero,map_sub,map_smul,map_smul]
    change a*E w.2 i-b*E w.1 i∈Ideal.span {a,b}
    apply sub_mem
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · intro hz
    have h (i:I):E z i∈(Ideal.span {a,b}:Submodule R R):=by
      have he:=congrFun hz i
      change (Submodule.Quotient.mk (E z i):R⧸(Ideal.span {a,b}:Submodule R R))=0 at he
      exact (Submodule.Quotient.mk_eq_zero (Ideal.span {a,b}:Submodule R R)).mp he
    have hr (i:I):∃ w:R×R,d5KoszulPair1 a b w=E z i:=by
      have h':E z i∈LinearMap.range (d5KoszulPair1 a b):=by
        rw [d5KoszulPair_range]
        exact h i
      exact h'
    choose w hw using hr
    refine ⟨(E.symm (fun i=>(w i).1),E.symm (fun i=>(w i).2)),?_⟩
    apply E.injective
    funext i
    change E (a • E.symm (fun i=>(w i).2)-b • E.symm (fun i=>(w i).1)) i=E z i
    rw [map_sub,map_smul,map_smul,E.apply_symm_apply,E.apply_symm_apply]
    exact hw i

/-- Top-degree pair Koszul cohomology on the genuine finite free
positive kernel is the product of the actual scalar coordinate
quotients. No Hilbert-series or dimension surrogate is used. -/
private def d5ScalarPairH2_quotient (a b:R) (E:K≃ₗ[R](I→R)) :
    d5CohomModule (d5ScalarPairDiff (K:=K) a b) (0:K→ₗ[R]M) (fun _=>rfl)≃ₗ[R]
      (I→R ⧸ (Ideal.span {a,b}:Submodule R R)) := by
  let D:=d5ScalarPairDiff (K:=K) a b
  let G:=d5ScalarPairQuotMap a b E
  let F:=G.comp (LinearMap.ker (0:K→ₗ[R]M)).subtype
  have hF:Function.Surjective F:=by
    intro q
    obtain ⟨z,hz⟩:=d5ScalarPairQuotMap_surj a b E q
    exact ⟨⟨z,rfl⟩,hz⟩
  have hker:d5Boundaries D (0:K→ₗ[R]M) (fun _=>rfl)=LinearMap.ker F:=by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw⟩:=hz
      change G z.val=0
      have hh:D w=z.val:=congrArg Subtype.val hw
      rw [←hh]
      have h:D w∈LinearMap.range D:=⟨w,rfl⟩
      rw [d5ScalarPair_range_ker a b E] at h
      exact h
    · intro hz
      have h:z.val∈LinearMap.ker G:=hz
      rw [←d5ScalarPair_range_ker a b E] at h
      obtain ⟨w,hw⟩:=h
      exact ⟨w,Subtype.ext hw⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective F hF)

end ActualScalarPairCohomology

section ActualPositiveRectangularCohomology

local notation "PV" => AbelianCover 3

private def d5RectCoeffScalar (p:PV) (U:Set PV) (hU:IsOpen U) (hp:p∈U)
    (b:PV→ℂ) (hb:d5CoeffSmooth U b) : d5CoeffGerm p :=
  ⟨(b:Germ (𝓝 p) ℂ),⟨b,rfl,U,hU,hp,hb⟩⟩

set_option maxHeartbeats 650000 in
/-- Actual relative degree-two cohomology of a positive scalar
rectangular line with two transverse locally shifted flat characters.
The multiplicity is the literal positive-degree theta kernel, and
the transverse quotient involves the two honest affine holomorphic
coefficient germs. -/
private def d5RectPositiveH2 (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ) (p:PV)
    (j k l:Fin 3) (hk:d k=0) (hl:d l=0) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (hd:0<d j) (hflat:∀ i,i≠j→d i=0)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:∀ i,d5CoeffSmooth U₀ (b i))
    (hbk:∀ q∈U₀,‖b k q‖<3*Real.pi/2) (hbl:∀ q∈U₀,‖b l q‖<3*Real.pi/2) :
    let X:=d5RectGermD d b j p U₀ hU₀ hp₀ (hb j)
    let Y:=d5RectGermD d b k p U₀ hU₀ hp₀ (hb k)
    let Z:=d5RectGermD d b l p U₀ hU₀ hp₀ (hb l)
    let Bk:=d5RectCoeffScalar p U₀ hU₀ hp₀ (b k) (hb k)
    let Bl:=d5RectCoeffScalar p U₀ hU₀ hp₀ (b l) (hb l)
    d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z)
      (d5OpKoszul_sq X Y Z
        (d5RectGermD_comm d b j k hjk p U₀ hU₀ hp₀ hb)
        (d5RectGermD_comm d b j l hjl p U₀ hU₀ hp₀ hb)
        (d5RectGermD_comm d b k l hkl p U₀ hU₀ hp₀ hb)).2≃ₗ[d5CoeffGerm p]
      (Fin (d j).toNat→d5CoeffGerm p ⧸ (Ideal.span {Bk,Bl}:Submodule (d5CoeffGerm p) (d5CoeffGerm p))) := by
  dsimp only
  let X:=d5RectGermD d b j p U₀ hU₀ hp₀ (hb j)
  let Y:=d5RectGermD d b k p U₀ hU₀ hp₀ (hb k)
  let Z:=d5RectGermD d b l p U₀ hU₀ hp₀ (hb l)
  let P:=d5RectGermP d k hk p
  let Q:=d5RectGermP d l hl p
  let S:=d5RectGermS d k hk (b k) p U₀ hU₀ hp₀ (hb k) hbk
  let T:=d5RectGermS d l hl (b l) p U₀ hU₀ hp₀ (hb l) hbl
  let Bk:=d5RectCoeffScalar p U₀ hU₀ hp₀ (b k) (hb k)
  let Bl:=d5RectCoeffScalar p U₀ hU₀ hp₀ (b l) (hb l)
  have hXY:=d5RectGermD_comm d b j k hjk p U₀ hU₀ hp₀ hb
  have hXZ:=d5RectGermD_comm d b j l hjl p U₀ hU₀ hp₀ hb
  have hYZ:=d5RectGermD_comm d b k l hkl p U₀ hU₀ hp₀ hb
  have hSY:= (d5RectGermS_inverse d b k hk p U₀ hU₀ hp₀ (hb k) hbk).1
  have hYS:= (d5RectGermS_inverse d b k hk p U₀ hU₀ hp₀ (hb k) hbk).2
  have hTZ:= (d5RectGermS_inverse d b l hl p U₀ hU₀ hp₀ (hb l) hbl).1
  have hZT:= (d5RectGermS_inverse d b l hl p U₀ hU₀ hp₀ (hb l) hbl).2
  have hPY:=d5HomotopyProjection_comm_same Y S P hSY hYS
  have hQZ:=d5HomotopyProjection_comm_same Z T Q hTZ hZT
  have hPX:=d5RectGermP_D_comm d b k j hk hjk p U₀ hU₀ hp₀ (hb j)
  have hPZ:=d5RectGermP_D_comm d b k l hk (Ne.symm hkl) p U₀ hU₀ hp₀ (hb l)
  have hQX:=d5RectGermP_D_comm d b l j hl hjl p U₀ hU₀ hp₀ (hb j)
  have hQY:=d5RectGermP_D_comm d b l k hl hkl p U₀ hU₀ hp₀ (hb k)
  have hSX:=d5RectGermS_D_comm d b k j hk hjk p U₀ hU₀ hp₀ hb hbk
  have hSZ:=d5RectGermS_D_comm d b k l hk (Ne.symm hkl) p U₀ hU₀ hp₀ hb hbk
  have hTX:=d5RectGermS_D_comm d b l j hl hjl p U₀ hU₀ hp₀ hb hbl
  have hTY:=d5RectGermS_D_comm d b l k hl hkl p U₀ hU₀ hp₀ hb hbl
  have hQ:=d5RectGermP_idem d l hl p
  have hPQ:=d5RectGermP_preserves_fixed d l k hl hk (Ne.symm hkl) p
  let e₁:=d5KoszulTwoFlatH2 X Y Z S T P Q hXY hXZ hYZ hQ hPQ
    hPX hPY hPZ hQX hQY hQZ hSY hYS hSX hSZ hTZ hZT hTX hTY
  let M₂:=↥(d5RectDoubleFixed d p k l hk hl)
  letI : AddCommGroup M₂:=inferInstanceAs (AddCommGroup ↥(d5RectDoubleFixed d p k l hk hl))
  letI : Module (d5CoeffGerm p) M₂:=inferInstanceAs (Module (d5CoeffGerm p) ↥(d5RectDoubleFixed d p k l hk hl))
  let X':M₂→ₗ[d5CoeffGerm p]M₂:=d5JointRestrict P Q X hPX hQX
  let Y':M₂→ₗ[d5CoeffGerm p]M₂:=d5JointRestrict P Q Y hPY hQY
  let Z':M₂→ₗ[d5CoeffGerm p]M₂:=d5JointRestrict P Q Z hPZ hQZ
  let S':=d5RectDoublePositiveS d b p j k l hk hl hjk hjl hkl hd hflat U₀ hU₀ hp₀ (hb j)
  have hY' (x:M₂):Y' x=Bk • x:=by
    apply Subtype.ext
    change Y x.val=Bk • x.val
    have he:=d5RectGermD_on_mean d b k hk p U₀ hU₀ hp₀ (hb k) x.val
    change Y (P x.val)=Bk • P x.val at he
    rw [show P x.val=x.val from x.property.1] at he
    exact he
  have hZ' (x:M₂):Z' x=Bl • x:=by
    apply Subtype.ext
    change Z x.val=Bl • x.val
    have he:=d5RectGermD_on_mean d b l hl p U₀ hU₀ hp₀ (hb l) x.val
    change Z (Q x.val)=Bl • Q x.val at he
    rw [show Q x.val=x.val from x.property.2] at he
    exact he
  have hX':X'=d5RectDoubleGermD d b p j k l hk hl hjk hjl U₀ hU₀ hp₀ (hb j):=rfl
  have hXY' (x:d5RectDoubleFixed d p k l hk hl):X' (Y' x)=Y' (X' x):=Subtype.ext (hXY x.val)
  have hXZ' (x:d5RectDoubleFixed d p k l hk hl):X' (Z' x)=Z' (X' x):=Subtype.ext (hXZ x.val)
  have hYZ' (x:d5RectDoubleFixed d p k l hk hl):Y' (Z' x)=Z' (Y' x):=Subtype.ext (hYZ x.val)
  have hXS' (x:d5RectDoubleFixed d p k l hk hl):X' (S' x)=x:=by
    rw [hX']
    exact d5RectDoublePositiveS_right d b p j k l hk hl hjk hjl hkl hd hflat U₀ hU₀ hp₀ (hb j) x
  have hSY' (x:d5RectDoubleFixed d p k l hk hl):S' (Y' x)=Y' (S' x):=by
    rw [hY' x,hY' (S' x)]
    exact map_smul S' Bk x
  have hSZ' (x:d5RectDoubleFixed d p k l hk hl):S' (Z' x)=Z' (S' x):=by
    rw [hZ' x,hZ' (S' x)]
    exact map_smul S' Bl x
  let e₂:=d5PositiveKoszulH2 (R:=d5CoeffGerm p) (M:=M₂) X' Y' Z' S' hXY' hXZ' hYZ' hXS' hSY' hSZ'
  have hf:d5PositiveCohomDiff (R:=d5CoeffGerm p) (M:=M₂) X' Y' Z' hXY' hXZ'=
      d5ScalarPairDiff (R:=d5CoeffGerm p) (K:=↥(LinearMap.ker X')) Bk Bl:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change Y' x.2.val-Z' x.1.val=Bk • x.2.val-Bl • x.1.val
    rw [hY',hZ']
  have e₃:↥(LinearMap.ker X')≃ₗ[d5CoeffGerm p](Fin (d j).toNat→d5CoeffGerm p):=by
    rw [hX']
    exact d5RectDoublePositiveKernelEquiv d b p j k l hk hl hjk hjl hkl hd hflat U₀ hU₀ hp₀ (hb j)
  let e₄:=d5ScalarPairH2_quotient (M:=↥(d5RectDoubleFixed d p k l hk hl)) Bk Bl e₃
  have e₂':d5CohomModule (d5OpKoszul1 X' Y' Z') (d5OpKoszul2 X' Y' Z')
      (d5OpKoszul_sq X' Y' Z' hXY' hXZ' hYZ').2≃ₗ[d5CoeffGerm p]
      d5CohomModule (d5ScalarPairDiff (K:=↥(LinearMap.ker X')) Bk Bl)
        (0:LinearMap.ker X'→ₗ[d5CoeffGerm p]↥(d5RectDoubleFixed d p k l hk hl)) (fun _=>rfl):=by
    exact e₂.trans (d5Cohom_firstEquiv _ _ _ hf (fun _=>rfl) (fun _=>rfl))
  exact e₁.trans (e₂'.trans e₄)

end ActualPositiveRectangularCohomology

section ThreeFlatAxisCohomology

variable {R M N:Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Retraction of all three actual flat-coordinate complexes to the
joint normalized means. No nonzero transverse modes or higher
cohomology classes are discarded without an explicit homotopy. -/
private def d5KoszulThreeFlatH2 (X Y Z S T V P Q W:M→ₗ[R]M)
    (hXY:∀ x,X (Y x)=Y (X x)) (hXZ:∀ x,X (Z x)=Z (X x)) (hYZ:∀ x,Y (Z x)=Z (Y x))
    (X' Y' Z':N→ₗ[R]N) (hXY':∀ x,X' (Y' x)=Y' (X' x))
    (hXZ':∀ x,X' (Z' x)=Z' (X' x)) (hYZ':∀ x,Y' (Z' x)=Z' (Y' x))
    (A:M→ₗ[R]N) (I:N→ₗ[R]M)
    (hAX:∀ x,X' (A x)=A (X x)) (hAY:∀ x,Y' (A x)=A (Y x)) (hAZ:∀ x,Z' (A x)=A (Z x))
    (hIX:∀ x,X (I x)=I (X' x)) (hIY:∀ x,Y (I x)=I (Y' x)) (hIZ:∀ x,Z (I x)=I (Z' x))
    (hret:∀ x,A (I x)=x) (hcomp:∀ x,I (A x)=W (Q (P x)))
    (hPX:∀ x,P (X x)=X (P x)) (hPY:∀ x,P (Y x)=Y (P x)) (hPZ:∀ x,P (Z x)=Z (P x))
    (hQX:∀ x,Q (X x)=X (Q x)) (hQY:∀ x,Q (Y x)=Y (Q x)) (hQZ:∀ x,Q (Z x)=Z (Q x))
    (hSX:∀ x,S (X x)=x-P x) (hXS:∀ x,X (S x)=x-P x)
    (hSY:∀ x,S (Y x)=Y (S x)) (hSZ:∀ x,S (Z x)=Z (S x))
    (hTY:∀ x,T (Y x)=x-Q x) (hYT:∀ x,Y (T x)=x-Q x)
    (hTX:∀ x,T (X x)=X (T x)) (hTZ:∀ x,T (Z x)=Z (T x))
    (hVZ:∀ x,V (Z x)=x-W x) (hZV:∀ x,Z (V x)=x-W x)
    (hVX:∀ x,V (X x)=X (V x)) (hVY:∀ x,V (Y x)=Y (V x)) :
    d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z) (d5OpKoszul_sq X Y Z hXY hXZ hYZ).2≃ₗ[R]
      d5CohomModule (d5OpKoszul1 X' Y' Z') (d5OpKoszul2 X' Y' Z') (d5OpKoszul_sq X' Y' Z' hXY' hXZ' hYZ').2 := by
  have hN:=d5OpKoszul_natural X Y Z X' Y' Z' A hAX hAY hAZ
  have hNI:=d5OpKoszul_natural X' Y' Z' X Y Z I hIX hIY hIZ
  apply d5CohomRetractEquiv _ _ _ _ _ _ (d5TripleMap A) (d5TripleMap A) A
    (d5TripleMap I) (d5TripleMap I) I hN.2.1 hN.2.2 hNI.2.1 hNI.2.2
  · intro z
    exact Prod.ext (hret z.1) (Prod.ext (hret z.2.1) (hret z.2.2))
  · intro z hz
    let u:=d5TripleMap P z
    let v:=d5TripleMap Q u
    have hu:d5OpKoszul2 X Y Z u=0:=by
      have h:=(d5OpKoszul_natural X Y Z X Y Z P (fun x=>(hPX x).symm)
        (fun x=>(hPY x).symm) (fun x=>(hPZ x).symm)).2.2 z
      rw [hz,map_zero] at h
      exact h
    have hv:d5OpKoszul2 X Y Z v=0:=by
      have h:=(d5OpKoszul_natural X Y Z X Y Z Q (fun x=>(hQX x).symm)
        (fun x=>(hQY x).symm) (fun x=>(hQZ x).symm)).2.2 u
      rw [hu,map_zero] at h
      exact h
    have h1:=(d5OpKoszul_homotopy X Y Z S P P hSX hXS hSY hSZ).2.2.1 z
    rw [hz,map_zero,zero_add] at h1
    have h2:=(d5KoszulFlatHomotopyY X Y Z T Q hTY hYT hTX hTZ).1 u
    rw [hu,map_zero,zero_add] at h2
    have h3:=(d5KoszulFlatHomotopyZ X Y Z V W hVZ hZV hVX hVY).1 v
    rw [hv,map_zero,zero_add] at h3
    refine ⟨d5OpKoszulH2 S z+d5KoszulH2Y T u+d5KoszulH2Z V v,?_⟩
    rw [map_add,map_add,h1,h2,h3]
    have he:d5TripleMap I (d5TripleMap A z)=d5TripleMap W v:=
      Prod.ext (hcomp z.1) (Prod.ext (hcomp z.2.1) (hcomp z.2.2))
    rw [he]
    change z-u+(u-v)+(v-d5TripleMap W v)=z-d5TripleMap W v
    abel

private def d5KoszulThreeFlatH3 (X Y Z S T V P Q W:M→ₗ[R]M)
    (X' Y' Z':N→ₗ[R]N)
    (A:M→ₗ[R]N) (I:N→ₗ[R]M)
    (hAX:∀ x,X' (A x)=A (X x)) (hAY:∀ x,Y' (A x)=A (Y x)) (hAZ:∀ x,Z' (A x)=A (Z x))
    (hIX:∀ x,X (I x)=I (X' x)) (hIY:∀ x,Y (I x)=I (Y' x)) (hIZ:∀ x,Z (I x)=I (Z' x))
    (hret:∀ x,A (I x)=x) (hcomp:∀ x,I (A x)=W (Q (P x)))
    (hSX:∀ x,S (X x)=x-P x) (hXS:∀ x,X (S x)=x-P x)
    (hSY:∀ x,S (Y x)=Y (S x)) (hSZ:∀ x,S (Z x)=Z (S x))
    (hTY:∀ x,T (Y x)=x-Q x) (hYT:∀ x,Y (T x)=x-Q x)
    (hTX:∀ x,T (X x)=X (T x)) (hTZ:∀ x,T (Z x)=Z (T x))
    (hVZ:∀ x,V (Z x)=x-W x) (hZV:∀ x,Z (V x)=x-W x)
    (hVX:∀ x,V (X x)=X (V x)) (hVY:∀ x,V (Y x)=Y (V x)) :
    d5CohomModule (d5OpKoszul2 X Y Z) (0:M→ₗ[R]M) (fun _=>rfl)≃ₗ[R]
      d5CohomModule (d5OpKoszul2 X' Y' Z') (0:N→ₗ[R]N) (fun _=>rfl) := by
  have hN:=d5OpKoszul_natural X Y Z X' Y' Z' A hAX hAY hAZ
  have hNI:=d5OpKoszul_natural X' Y' Z' X Y Z I hIX hIY hIZ
  apply d5CohomRetractEquiv (d5OpKoszul2 X Y Z) (0:M→ₗ[R]M) (fun _=>rfl)
    (d5OpKoszul2 X' Y' Z') (0:N→ₗ[R]N) (fun _=>rfl) (d5TripleMap A) A (0:M→ₗ[R]N)
    (d5TripleMap I) I (0:N→ₗ[R]M) hN.2.2 (fun _=>rfl) hNI.2.2 (fun _=>rfl) hret
  intro z hz
  refine ⟨d5OpKoszulH3 S z+d5KoszulH3Y T (P z)+d5KoszulH3Z V (Q (P z)),?_⟩
  rw [map_add,map_add,(d5OpKoszul_homotopy X Y Z S P P hSX hXS hSY hSZ).2.2.2,
    (d5KoszulFlatHomotopyY X Y Z T Q hTY hYT hTX hTZ).2,
    (d5KoszulFlatHomotopyZ X Y Z V W hVZ hZV hVX hVY).2,hcomp]
  abel

end ThreeFlatAxisCohomology

section ActualFlatConstantGerms

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ
local notation "d₀" => (fun _:Fin 3=>(0:ℤ))

private def d5RectConstMap (p:PV) : Germ (𝓝 p) ℂ→Germ (𝓝 p) (PV→ℂ) :=
  Germ.map' (fun f q (_:PV)=>f q) (by
    intro f g h
    filter_upwards [h] with q hq
    simp [hq])

private def d5RectConst (p:PV) : d5CoeffGerm p→ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d₀ p) where
  toFun a:=⟨d5RectConstMap p a.val,by
    obtain ⟨f,hf,U,hU,hp,hs⟩:=a.property
    refine ⟨fun q (_:PV)=>f q,?_,U,hU,hp,d5CR_parameter_scalar hU hs,?_⟩
    · rw [←hf]
      rfl
    · intro q hq
      constructor <;> simp [d5AxisPhase]⟩
  map_add':=by
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨f,rfl,_⟩:=ha
    obtain ⟨g,rfl,_⟩:=hb
    exact Subtype.ext rfl
  map_smul':=by
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨f,rfl,_⟩:=ha
    obtain ⟨g,rfl,_⟩:=hb
    exact Subtype.ext rfl

private def d5RectEvalMap (p:PV) : Germ (𝓝 p) (PV→ℂ)→Germ (𝓝 p) ℂ :=
  Germ.map' (fun f q=>f q 0) (by
    intro f g h
    filter_upwards [h] with q hq
    exact congrFun hq 0)

private def d5RectEval (d:Fin 3→ℤ) (p:PV) : ↥(d5RectSectionGerm d p)→ₗ[d5CoeffGerm p] d5CoeffGerm p where
  toFun g:=⟨d5RectEvalMap p g.val,by
    obtain ⟨f,hf,U,hU,hp,hs⟩:=g.property
    refine ⟨fun q=>f q 0,?_,U,hU,hp,?_,?_⟩
    · rw [←hf]
      rfl
    · exact hs.1.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun q hq=>⟨hq,Set.mem_univ _⟩)
    · intro q hq
      exact (d5CR_parameter_differentiable (hU.prod isOpen_univ) hs.1
        (show (q,(0:PV))∈U×ˢ(Set.univ:Set PV) from ⟨hq,Set.mem_univ _⟩)).differentiableWithinAt⟩
  map_add':=by
    rintro ⟨g,hg⟩ ⟨v,hv⟩
    obtain ⟨f,rfl,_⟩:=hg
    obtain ⟨F,rfl,_⟩:=hv
    exact Subtype.ext rfl
  map_smul':=by
    rintro ⟨a,ha⟩ ⟨g,hg⟩
    obtain ⟨b,rfl,_⟩:=ha
    obtain ⟨f,rfl,_⟩:=hg
    exact Subtype.ext rfl

private theorem d5RectEval_const (p:PV) (a:d5CoeffGerm p) :
    d5RectEval d₀ p (d5RectConst p a)=a := by
  rcases a with ⟨a,ha⟩
  obtain ⟨f,rfl,_⟩:=ha
  exact Subtype.ext rfl

private theorem d5RectGermP_const (p:PV) (j:Fin 3) (a:d5CoeffGerm p) :
    d5RectGermP d₀ j rfl p (d5RectConst p a)=d5RectConst p a := by
  rcases a with ⟨a,ha⟩
  obtain ⟨f,rfl,_⟩:=ha
  apply Subtype.ext
  change ((fun q z=>d5RectFlatProject j (fun x=>f x.1) (q,z)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q (_:PV)=>f q):Germ (𝓝 p) (PV→ℂ))
  rw [d5RectFlatProject_eq_of_indep j (fun _ _ _=>rfl)]

private def d5RectAllMean (f:RF) : RF :=
  d5RectFlatProject 2 (d5RectFlatProject 1 (d5RectFlatProject 0 f))

private theorem d5RectAllMean_constant (f:RF) (q z:PV) :
    d5RectAllMean f (q,z)=d5RectAllMean f (q,0) := by
  let F:=d5RectAllMean f
  have h0:d5RectIndependent 0 F:=
    d5RectFlatProject_keep_indep 2 0 (by decide)
      (d5RectFlatProject_keep_indep 1 0 (by decide) (d5RectFlatProject_indep 0 f))
  have h1:d5RectIndependent 1 F:=
    d5RectFlatProject_keep_indep 2 1 (by decide) (d5RectFlatProject_indep 1 (d5RectFlatProject 0 f))
  have h2:d5RectIndependent 2 F:=d5RectFlatProject_indep 2 _
  have he:d5AxisInsert 2 (d5AxisInsert 1 (d5AxisInsert 0 z 0) 0) 0=0:=by
    ext i
    fin_cases i <;> simp [d5AxisInsert_apply]
  have hh:=h2 q (d5AxisInsert 1 (d5AxisInsert 0 z 0) 0) 0
  rw [he,h1,h0] at hh
  exact hh.symm

private def d5RectAllMeanGerm (p:PV) : ↥(d5RectSectionGerm d₀ p)→ₗ[d5CoeffGerm p] d5CoeffGerm p :=
  (d5RectEval d₀ p).comp ((d5RectGermP d₀ 2 rfl p).comp
    ((d5RectGermP d₀ 1 rfl p).comp (d5RectGermP d₀ 0 rfl p)))

private theorem d5RectAllMeanGerm_const (p:PV) (a:d5CoeffGerm p) :
    d5RectAllMeanGerm p (d5RectConst p a)=a := by
  unfold d5RectAllMeanGerm
  simp only [LinearMap.comp_apply,d5RectGermP_const,d5RectEval_const]

private theorem d5RectAllMeanGerm_composition (p:PV) (g:d5RectSectionGerm d₀ p) :
    d5RectConst p (d5RectAllMeanGerm p g)=
      d5RectGermP d₀ 2 rfl p (d5RectGermP d₀ 1 rfl p (d5RectGermP d₀ 0 rfl p g)) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,_⟩:=hg
  apply Subtype.ext
  change ((fun q (_:PV)=>d5RectAllMean (fun x=>f x.1 x.2) (q,0)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectAllMean (fun x=>f x.1 x.2) (q,z)):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall (fun q=>funext fun z=>(d5RectAllMean_constant _ q z).symm)

private theorem d5RectGermD_const (b:Fin 3→PV→ℂ) (p:PV) (j:Fin 3)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j))
    (a:d5CoeffGerm p) :
    d5RectGermD d₀ b j p U₀ hU₀ hp₀ hb (d5RectConst p a)=
      d5RectConst p (d5RectCoeffScalar p U₀ hU₀ hp₀ (b j) hb*a) := by
  have h:=d5RectGermD_on_mean d₀ b j rfl p U₀ hU₀ hp₀ hb (d5RectConst p a)
  change d5RectGermD d₀ b j p U₀ hU₀ hp₀ hb
      (d5RectGermP d₀ j rfl p (d5RectConst p a))=
    d5RectCoeffScalar p U₀ hU₀ hp₀ (b j) hb • d5RectGermP d₀ j rfl p (d5RectConst p a) at h
  rw [d5RectGermP_const,←map_smul] at h
  exact h

end ActualFlatConstantGerms

section ActualFlatRectangularCohomology

variable {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]

private def d5ScalarOp (a:R) : R→ₗ[R]R := a • LinearMap.id

private theorem d5ScalarOp_apply (a x:R):d5ScalarOp a x=a*x:=rfl

private theorem d5ScalarOp_comm (a b:R) (x:R) :
    d5ScalarOp a (d5ScalarOp b x)=d5ScalarOp b (d5ScalarOp a x):=by
  simp only [d5ScalarOp_apply]
  ring

private theorem d5ScalarTriple1 (a b c:R) :
    d5OpKoszul1 (d5ScalarOp a) (d5ScalarOp b) (d5ScalarOp c)=d5KoszulTriple1 a b c:=by
  ext <;> rfl

private theorem d5ScalarTriple2 (a b c:R) :
    d5OpKoszul2 (d5ScalarOp a) (d5ScalarOp b) (d5ScalarOp c)=d5KoszulTriple2 a b c:=by
  ext <;> rfl

private def d5ScalarTripleH3_quotient (a b c:R) :
    d5CohomModule (d5KoszulTriple2 a b c) (0:R→ₗ[R]M) (fun _=>rfl)≃ₗ[R]
      R ⧸ (Ideal.span {a,b,c}:Submodule R R) := by
  let D:=d5KoszulTriple2 a b c
  let J:Submodule R R:=Ideal.span {a,b,c}
  let F:=J.mkQ.comp (LinearMap.ker (0:R→ₗ[R]M)).subtype
  have hF:Function.Surjective F:=by
    intro q
    obtain ⟨z,hz⟩:=Submodule.Quotient.mk_surjective J q
    exact ⟨⟨z,rfl⟩,hz⟩
  have hk:d5Boundaries D (0:R→ₗ[R]M) (fun _=>rfl)=LinearMap.ker F:=by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw⟩:=hz
      change (Submodule.Quotient.mk z.val:R⧸J)=0
      rw [Submodule.Quotient.mk_eq_zero]
      have h:z.val∈LinearMap.range D:=⟨w,congrArg Subtype.val hw⟩
      rw [d5KoszulTriple_range] at h
      exact h
    · intro hz
      change (Submodule.Quotient.mk z.val:R⧸J)=0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      have h:z.val∈LinearMap.range D:=by
        rw [d5KoszulTriple_range]
        exact hz
      obtain ⟨w,hw⟩:=h
      exact ⟨w,Subtype.ext hw⟩
  exact (Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivOfSurjective F hF)

local notation "PV" => AbelianCover 3
local notation "d₀" => (fun _:Fin 3=>(0:ℤ))

/-- The locally shifted flat rectangular line has the genuine
three-coordinate Koszul cohomology over the holomorphic parameter germ
ring, and top cohomology is exactly its coordinate-ideal quotient. -/
private def d5RectAllFlatCohom (b:Fin 3→PV→ℂ) (p:PV)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:∀ i,d5CoeffSmooth U₀ (b i))
    (hbn:∀ i,∀ q∈U₀,‖b i q‖<3*Real.pi/2) :
    let X:=d5RectGermD d₀ b 0 p U₀ hU₀ hp₀ (hb 0)
    let Y:=d5RectGermD d₀ b 1 p U₀ hU₀ hp₀ (hb 1)
    let Z:=d5RectGermD d₀ b 2 p U₀ hU₀ hp₀ (hb 2)
    let a:=d5RectCoeffScalar p U₀ hU₀ hp₀ (b 0) (hb 0)
    let c:=d5RectCoeffScalar p U₀ hU₀ hp₀ (b 1) (hb 1)
    let e:=d5RectCoeffScalar p U₀ hU₀ hp₀ (b 2) (hb 2)
    (d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z)
      (d5OpKoszul_sq X Y Z
        (d5RectGermD_comm d₀ b 0 1 (by decide) p U₀ hU₀ hp₀ hb)
        (d5RectGermD_comm d₀ b 0 2 (by decide) p U₀ hU₀ hp₀ hb)
        (d5RectGermD_comm d₀ b 1 2 (by decide) p U₀ hU₀ hp₀ hb)).2≃ₗ[d5CoeffGerm p]
      d5CohomModule (d5OpKoszul1 (d5ScalarOp a) (d5ScalarOp c) (d5ScalarOp e))
        (d5OpKoszul2 (d5ScalarOp a) (d5ScalarOp c) (d5ScalarOp e))
        (d5OpKoszul_sq _ _ _ (d5ScalarOp_comm a c) (d5ScalarOp_comm a e) (d5ScalarOp_comm c e)).2) ×
    (d5CohomModule (d5OpKoszul2 X Y Z)
      (0:↥(d5RectSectionGerm d₀ p)→ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d₀ p)) (fun _=>rfl)≃ₗ[d5CoeffGerm p]
      d5CoeffGerm p ⧸(Ideal.span {a,c,e}:Submodule (d5CoeffGerm p) (d5CoeffGerm p))) := by
  dsimp only
  let D:=fun i:Fin 3=>d5RectGermD d₀ b i p U₀ hU₀ hp₀ (hb i)
  let S:=fun i:Fin 3=>d5RectGermS d₀ i rfl (b i) p U₀ hU₀ hp₀ (hb i) (hbn i)
  let P:=fun i:Fin 3=>d5RectGermP d₀ i rfl p
  let B:=fun i:Fin 3=>d5RectCoeffScalar p U₀ hU₀ hp₀ (b i) (hb i)
  let A:=d5RectAllMeanGerm p
  let I:=d5RectConst p
  have hSD (i:Fin 3):∀ g,S i (D i g)=g-P i g:=
    (d5RectGermS_inverse d₀ b i rfl p U₀ hU₀ hp₀ (hb i) (hbn i)).1
  have hDS (i:Fin 3):∀ g,D i (S i g)=g-P i g:=
    (d5RectGermS_inverse d₀ b i rfl p U₀ hU₀ hp₀ (hb i) (hbn i)).2
  have hPD (i j:Fin 3) (g:d5RectSectionGerm d₀ p):P i (D j g)=D j (P i g):=by
    by_cases h:j=i
    · subst j
      exact d5HomotopyProjection_comm_same (D i) (S i) (P i) (hSD i) (hDS i) g
    · exact d5RectGermP_D_comm d₀ b i j rfl h p U₀ hU₀ hp₀ (hb j) g
  have hSD' (i j:Fin 3) (h:j≠i) (g:d5RectSectionGerm d₀ p):S i (D j g)=D j (S i g):=
    d5RectGermS_D_comm d₀ b i j rfl h p U₀ hU₀ hp₀ hb (hbn i) g
  have hI (j:Fin 3) (a:d5CoeffGerm p):D j (I a)=I (d5ScalarOp (B j) a):=
    d5RectGermD_const b p j U₀ hU₀ hp₀ (hb j) a
  have hret (a:d5CoeffGerm p):A (I a)=a:=d5RectAllMeanGerm_const p a
  have hcomp (g:d5RectSectionGerm d₀ p):I (A g)=P 2 (P 1 (P 0 g)):=
    d5RectAllMeanGerm_composition p g
  have hA (j:Fin 3) (g:d5RectSectionGerm d₀ p):d5ScalarOp (B j) (A g)=A (D j g):=by
    apply (show Function.Injective I from (show Function.LeftInverse A I from hret).injective)
    rw [←hI j,hcomp,hcomp,hPD 0 j,hPD 1 j,hPD 2 j]
  have e₂:=d5KoszulThreeFlatH2 (D 0) (D 1) (D 2) (S 0) (S 1) (S 2) (P 0) (P 1) (P 2)
    (d5RectGermD_comm d₀ b 0 1 (by decide) p U₀ hU₀ hp₀ hb)
    (d5RectGermD_comm d₀ b 0 2 (by decide) p U₀ hU₀ hp₀ hb)
    (d5RectGermD_comm d₀ b 1 2 (by decide) p U₀ hU₀ hp₀ hb)
    (d5ScalarOp (B 0)) (d5ScalarOp (B 1)) (d5ScalarOp (B 2))
    (d5ScalarOp_comm (B 0) (B 1)) (d5ScalarOp_comm (B 0) (B 2)) (d5ScalarOp_comm (B 1) (B 2))
    A I (hA 0) (hA 1) (hA 2) (hI 0) (hI 1) (hI 2) hret hcomp
    (hPD 0 0) (hPD 0 1) (hPD 0 2) (hPD 1 0) (hPD 1 1) (hPD 1 2)
    (hSD 0) (hDS 0) (hSD' 0 1 (by decide)) (hSD' 0 2 (by decide))
    (hSD 1) (hDS 1) (hSD' 1 0 (by decide)) (hSD' 1 2 (by decide))
    (hSD 2) (hDS 2) (hSD' 2 0 (by decide)) (hSD' 2 1 (by decide))
  have e₃:=d5KoszulThreeFlatH3 (D 0) (D 1) (D 2) (S 0) (S 1) (S 2) (P 0) (P 1) (P 2)
    (d5ScalarOp (B 0)) (d5ScalarOp (B 1)) (d5ScalarOp (B 2))
    A I (hA 0) (hA 1) (hA 2) (hI 0) (hI 1) (hI 2) hret hcomp
    (hSD 0) (hDS 0) (hSD' 0 1 (by decide)) (hSD' 0 2 (by decide))
    (hSD 1) (hDS 1) (hSD' 1 0 (by decide)) (hSD' 1 2 (by decide))
    (hSD 2) (hDS 2) (hSD' 2 0 (by decide)) (hSD' 2 1 (by decide))
  have e₃':d5CohomModule (d5OpKoszul2 (d5ScalarOp (B 0)) (d5ScalarOp (B 1)) (d5ScalarOp (B 2)))
      (0:d5CoeffGerm p→ₗ[d5CoeffGerm p]d5CoeffGerm p) (fun _=>rfl)≃ₗ[d5CoeffGerm p]
      d5CoeffGerm p⧸(Ideal.span {B 0,B 1,B 2}:Submodule (d5CoeffGerm p) (d5CoeffGerm p)):=by
    rw [d5ScalarTriple2]
    exact d5ScalarTripleH3_quotient (B 0) (B 1) (B 2)
  exact ⟨e₂,e₃.trans e₃'⟩

end ActualFlatRectangularCohomology

section ActualCharacterGermEquivalence

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private theorem d5RectCharacter_smooth (j:Fin 3) (m:ℤ×ℤ) :
    ContDiff ℝ ∞ (d5RectCharacter j m) :=
  (d5RectPhase_smooth j (-m.1)).mul (d5RectPhaseY_smooth j (-m.2))

private theorem d5RectCharacter_cr (U:Set PV) (hU:IsOpen U) (j:Fin 3) (m:ℤ×ℤ) :
    d5CRSmooth (U×ˢ(Set.univ:Set PV)) (fun q=>d5RectCharacter j m q.2) := by
  apply d5CR_of_fibers (hU.prod isOpen_univ)
    (((d5RectCharacter_smooth j m).comp contDiff_snd).contDiffOn)
  intro q hq
  change DifferentiableAt ℂ (fun _:PV=>d5RectCharacter j m q.2) q.1
  exact differentiableAt_const _

private theorem d5RectCharacter_preserves (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ)
    {f:PV→ℂ} (hf:d5RectPeriods d f) : d5RectPeriods d (fun z=>d5RectCharacter j m z*f z) := by
  have hχ:=d5RectCharacter_periods j m
  constructor
  · intro k z
    change d5RectCharacter j m (z+Pi.single k (2:ℂ))*f (z+Pi.single k (2:ℂ))=_
    rw [hχ.1,hf.1]
  · intro k z
    have h1:d5RectCharacter j m (z+Pi.single k (2*Complex.I))=d5RectCharacter j m z:=by
      simpa [d5AxisPhase] using hχ.2 k z
    change d5RectCharacter j m (z+Pi.single k (2*Complex.I))*f (z+Pi.single k (2*Complex.I))=_
    rw [h1,hf.2]
    ring

private def d5RectGermCharacter (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ) (p:PV) :
    ↥(d5RectSectionGerm d p)→ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d p) :=
  d5RectGermLinear d p (fun f x=>d5RectCharacter j m x.2*f x)
    (fun f g q h z=>by simp only [h z]) Set.univ isOpen_univ (Set.mem_univ _)
    (by
      intro U hU hsub f hf
      exact ⟨d5CR_mul (hU.prod isOpen_univ) (d5RectCharacter_cr U hU j m) hf.1,
        fun p hp=>d5RectCharacter_preserves d j m (hf.2 p hp)⟩)
    (by
      intro U hU hsub f g hf hg x hx
      dsimp only
      ring)
    (by
      intro U hU hsub a ha f hf x hx
      dsimp only
      ring)

private theorem d5RectGermCharacter_inverse (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ) (p:PV)
    (g:d5RectSectionGerm d p) :
    d5RectGermCharacter d j m p (d5RectGermCharacter d j (-m) p g)=g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,_⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectCharacter j m z*(d5RectCharacter j (-m) z*f q z)):
      Germ (𝓝 p) (PV→ℂ))=(f:Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall (fun q=>funext fun z=>by
    change d5RectCharacter j m z*(d5RectCharacter j (-m) z*f q z)=f q z
    rw [←mul_assoc,d5RectCharacter_inverse,one_mul])

private def d5RectGermCharacterEquiv (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ) (p:PV) :
    ↥(d5RectSectionGerm d p)≃ₗ[d5CoeffGerm p]↥(d5RectSectionGerm d p) where
  toLinearMap:=d5RectGermCharacter d j m p
  invFun:=d5RectGermCharacter d j (-m) p
  left_inv:=by
    intro g
    change d5RectGermCharacter d j (-m) p (d5RectGermCharacter d j m p g)=g
    simpa only [neg_neg] using d5RectGermCharacter_inverse d j (-m) p g
  right_inv:=d5RectGermCharacter_inverse d j m p

private def d5RectShiftWeight (b:Fin 3→PV→ℂ) (j:Fin 3) (m:ℤ×ℤ) (k:Fin 3) (p:PV):ℂ :=
  b k p+if k=j then d5DoubleModeLinear m else 0

private theorem d5RectShiftWeight_smooth {U:Set PV} (b:Fin 3→PV→ℂ)
    (j:Fin 3) (m:ℤ×ℤ) (k:Fin 3) (hb:d5CoeffSmooth U (b k)) :
    d5CoeffSmooth U (d5RectShiftWeight b j m k) :=
  ⟨hb.1.add contDiffOn_const,hb.2.add (differentiableOn_const _)⟩

private theorem d5RectGermCharacter_intertwines (d:Fin 3→ℤ) (b:Fin 3→PV→ℂ)
    (j k:Fin 3) (m:ℤ×ℤ) (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀)
    (hb:d5CoeffSmooth U₀ (b k)) (g:d5RectSectionGerm d p) :
    d5RectGermD d b k p U₀ hU₀ hp₀ hb (d5RectGermCharacter d j m p g)=
      d5RectGermCharacter d j m p
        (d5RectGermD d (d5RectShiftWeight b j m) k p U₀ hU₀ hp₀
          (d5RectShiftWeight_smooth b j m k hb) g) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFamilyD d b k (fun x=>d5RectCharacter j m x.2*f x.1 x.2) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectCharacter j m z*d5RectFamilyD d (d5RectShiftWeight b j m) k (fun x=>f x.1 x.2) (q,z)):
      Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  exact d5RectCharacter_intertwines d b j k m
    ((d5CR_slice_smooth hf.1 hq).differentiable (by simp) z)

private theorem d5RectShift_small_near {U:Set PV} (hU:IsOpen U)
    (b:Fin 3→PV→ℂ) (j:Fin 3) (p:PV) (hp:p∈U) (hb:d5CoeffSmooth U (b j)) :
    ∃ m:ℤ×ℤ,∃ V:Set PV,IsOpen V ∧ p∈V ∧ V⊆U ∧
      ∀ q∈V,‖d5RectShiftWeight b j m j q‖<3*Real.pi/2 := by
  obtain ⟨m,hm⟩:=d5FlatCharacter_small (b j p)
  let B:=d5RectShiftWeight b j m j
  have hB:d5CoeffSmooth U B:=d5RectShiftWeight_smooth b j m j hb
  have hsmall:‖B p‖<3*Real.pi/2:=by simpa [B,d5RectShiftWeight,add_comm] using hm
  have hcont:ContinuousAt B p:=(hB.1.contDiffAt (hU.mem_nhds hp)).continuousAt
  have hev:∀ᶠ q in 𝓝 p,‖B q‖<3*Real.pi/2:=
    hcont.norm (Iio_mem_nhds hsmall)
  obtain ⟨V,hV,hVo,hVp⟩:=mem_nhds_iff.mp (hev.and (hU.mem_nhds hp))
  exact ⟨m,V,hVo,hVp,fun q hq=>(hV hq).2,fun q hq=>(hV hq).1⟩

end ActualCharacterGermEquivalence



section ActualCentralDeckMultiplier

private theorem d5RectY_lattice (z:AbelianCover 3) (l:(ppavPeriodData 3).L₀) (j:Fin 3) :
    d5RectY (z+ppavZCoord l.val) j=d5RectY z j+(ppavLatticeS l j:ℝ)/2 := by
  unfold d5RectY
  rw [Pi.add_apply,ppavZCoord_L0]
  simp [Complex.add_im,Complex.mul_im]
  ring

private theorem d5RectX_lattice (z:AbelianCover 3) (l:(ppavPeriodData 3).L₀) (j:Fin 3) :
    d5RectX (z+ppavZCoord l.val) j=d5RectX z j+(ppavLatticeM l j:ℝ)/2 := by
  unfold d5RectX
  rw [Pi.add_apply,ppavZCoord_L0]
  simp [Complex.add_re,Complex.mul_re]
  ring

private theorem d5PBaseEB_pairing (n:Fin 6) (l:(ppavPeriodData 3).L₀) :
    ppavPBaseEB n l=
      ∑ i:Fin 3,(((d5ProbePointB n 0 i).re:ℂ)*(ppavLatticeS l i:ℂ)-
        ((d5ProbePointB n 0 i).im:ℂ)*(ppavLatticeM l i:ℂ)) := by
  simpa [d5ProbeEB] using d5ProbeEB_gaussian n 0 0 l

private def d5RectDeckConstant (n:Fin 6) (l:(ppavPeriodData 3).L₀) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*
    ∑ i:Fin 3,((d5ProbePointB n 0 i).im:ℂ)*(ppavLatticeM l i:ℂ))

private def d5RectDeckScalar (n:Fin 6) (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3) : ℂ :=
  d5RectDeckConstant n l*
    Complex.exp ((Real.pi:ℂ)*Complex.I*(d5RectDegree n:ℂ)*(ppavLatticeS l (d5ProbeDir n):ℂ)*
      (d5RectX z (d5ProbeDir n):ℂ))

private theorem d5RectDeckConstant_ne (n:Fin 6) (l:(ppavPeriodData 3).L₀) :
    d5RectDeckConstant n l≠0 := Complex.exp_ne_zero _

/-- Exact gauge-conjugate multiplier of the real original lattice
translation on every scalar block of the ten-row presentation. The
holomorphic parameter cancels completely; only the actual base
character and the positive-axis half-period phase remain. -/
private theorem d5RectDeckScalar_formula (n:Fin 6) (p z:AbelianCover 3)
    (l:(ppavPeriodData 3).L₀) :
    d5RectGauge n p z*
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))*
        d5RectJ n l z=
      d5RectDeckScalar n l z*d5RectGauge n p (z+ppavZCoord l.val) := by
  let j:=d5ProbeDir n
  have hsum:(∑ i:Fin 3,d5RectGaugeWeight n p i*(d5RectY (z+ppavZCoord l.val) i:ℂ))=
      (∑ i:Fin 3,d5RectGaugeWeight n p i*(d5RectY z i:ℂ))+
      (∑ i:Fin 3,d5RectGaugeWeight n p i*(ppavLatticeS l i:ℂ))/2:=by
    calc
      _ = ∑ i:Fin 3,(d5RectGaugeWeight n p i*(d5RectY z i:ℂ)+
          d5RectGaugeWeight n p i*(ppavLatticeS l i:ℂ)/2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [d5RectY_lattice]
        push_cast
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_div]
  have hW:(∑ i:Fin 3,d5RectGaugeWeight n p i*(ppavLatticeS l i:ℂ))=
      (∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))-
      (∑ i:Fin 3,(d5RectBaseReal n i:ℂ)*(ppavLatticeS l i:ℂ))+
      d5BlockScale n*d5BlockAlpha n*(ppavLatticeS l j:ℂ):=by
    unfold d5RectGaugeWeight
    simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro i hi hij
      have hne:i≠d5ProbeDir n:=hij
      simp [hne]
    · simp
  have hEB:ppavPBaseEB n l=
      (∑ i:Fin 3,(d5RectBaseReal n i:ℂ)*(ppavLatticeS l i:ℂ))-
      (∑ i:Fin 3,((d5ProbePointB n 0 i).im:ℂ)*(ppavLatticeM l i:ℂ)):=by
    simpa only [d5RectBaseReal,Finset.sum_sub_distrib] using d5PBaseEB_pairing n l
  have hZ:z j=((z j).re:ℂ)+((z j).im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
  unfold d5RectDeckScalar d5RectDeckConstant d5RectGauge d5RectJ
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  rw [hsum,hW,hEB,d5RectY_lattice]
  simp only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  rw [show d5ProbeDir n=j from rfl,hZ,d5RectDegree_scale]
  unfold d5RectY d5RectX
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem d5RectDeckConstant_simple (n:Fin 6) (l:(ppavPeriodData 3).L₀) :
    d5RectDeckConstant n l=
      if n=5 then (-1:ℂ)^(ppavLatticeM l 1) else 1 := by
  fin_cases n <;> simp [d5RectDeckConstant,d5ProbePointB,Fin.sum_univ_three]
  rw [show (2*(Real.pi:ℂ)*Complex.I*(2⁻¹*(ppavLatticeM l 1:ℂ)))=
      (ppavLatticeM l 1:ℂ)*((Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_int_mul,Complex.exp_pi_mul_I]

private theorem d5RectDeckScalar_phase (n:Fin 6) (l:(ppavPeriodData 3).L₀) (z:AbelianCover 3) :
    d5RectDeckScalar n l z=
      d5RectDeckConstant n l *
        d5AxisPhase (-(d5RectDegree n/2)*ppavLatticeS l (d5ProbeDir n)) (d5RectX z (d5ProbeDir n)) := by
  unfold d5RectDeckScalar d5AxisPhase
  congr 1
  congr 1
  have hd:((d5RectDegree n/2:ℤ):ℂ)=(d5RectDegree n:ℂ)/2:=by
    fin_cases n <;> norm_num [d5RectDegree]
  push_cast
  rw [hd]
  ring

end ActualCentralDeckMultiplier

section CharacterChainEquivalence

variable {R A B C A' B' C' : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
    [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

/-- Explicit chain equivalences induce isomorphisms of actual
cycle-boundary quotients. -/
private def d5CohomChainEquiv (f:A→ₗ[R]B) (g:B→ₗ[R]C) (hs:∀ x,g (f x)=0)
    (f':A'→ₗ[R]B') (g':B'→ₗ[R]C') (hs':∀ x,g' (f' x)=0)
    (a:A≃ₗ[R]A') (b:B≃ₗ[R]B') (c:C≃ₗ[R]C')
    (hf:∀ x,f' (a x)=b (f x)) (hg:∀ x,g' (b x)=c (g x)) :
    d5CohomModule f g hs≃ₗ[R]d5CohomModule f' g' hs' :=
  d5CohomRetractEquiv f g hs f' g' hs' a.toLinearMap b.toLinearMap c.toLinearMap
    a.symm.toLinearMap b.symm.toLinearMap c.symm.toLinearMap hf hg
    (fun x=>b.injective (by
      change b (f (a.symm x))=b (b.symm (f' x))
      rw [←hf,a.apply_symm_apply,b.apply_symm_apply]))
    (fun x=>c.injective (by
      change c (g (b.symm x))=c (c.symm (g' x))
      rw [←hg,b.apply_symm_apply,c.apply_symm_apply]))
    b.apply_symm_apply
    (fun x _=>⟨0,by simp⟩)

variable {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

private def d5TripleEquiv (e:M≃ₗ[R]N) : (M×M×M)≃ₗ[R](N×N×N) :=
  e.prodCongr (e.prodCongr e)

private theorem d5TripleEquiv_map (e:M≃ₗ[R]N) :
    (d5TripleEquiv e).toLinearMap=d5TripleMap e.toLinearMap := rfl

private def d5KoszulChainEquivH2 (X Y Z:M→ₗ[R]M) (X' Y' Z':N→ₗ[R]N)
    (h:∀ v,d5OpKoszul2 X Y Z (d5OpKoszul1 X Y Z v)=0)
    (h':∀ v,d5OpKoszul2 X' Y' Z' (d5OpKoszul1 X' Y' Z' v)=0)
    (e:M≃ₗ[R]N) (hx:∀ v,X' (e v)=e (X v))
    (hy:∀ v,Y' (e v)=e (Y v)) (hz:∀ v,Z' (e v)=e (Z v)) :
    d5CohomModule (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z) h≃ₗ[R]
      d5CohomModule (d5OpKoszul1 X' Y' Z') (d5OpKoszul2 X' Y' Z') h' :=
  d5CohomChainEquiv _ _ h _ _ h' (d5TripleEquiv e) (d5TripleEquiv e) e
    (d5OpKoszul_natural X Y Z X' Y' Z' e hx hy hz).2.1
    (d5OpKoszul_natural X Y Z X' Y' Z' e hx hy hz).2.2

private def d5KoszulChainEquivH3 (X Y Z:M→ₗ[R]M) (X' Y' Z':N→ₗ[R]N)
    (e:M≃ₗ[R]N) (hx:∀ v,X' (e v)=e (X v))
    (hy:∀ v,Y' (e v)=e (Y v)) (hz:∀ v,Z' (e v)=e (Z v)) :
    d5CohomModule (d5OpKoszul2 X Y Z) (0:M→ₗ[R]M) (fun _=>rfl)≃ₗ[R]
      d5CohomModule (d5OpKoszul2 X' Y' Z') (0:N→ₗ[R]N) (fun _=>rfl) :=
  d5CohomChainEquiv _ _ _ _ _ _ (d5TripleEquiv e) e e
    (d5OpKoszul_natural X Y Z X' Y' Z' e hx hy hz).2.2 (fun v=>by simp)

end CharacterChainEquivalence


section FixedCohomology

variable {R A B C:Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

private def d5FixedBetween (P:A→ₗ[R]A) (Q:B→ₗ[R]B) (f:A→ₗ[R]B)
    (h:∀ x,Q (f x)=f (P x)) :
    ↥(d5FixedSubmodule P)→ₗ[R]↥(d5FixedSubmodule Q) :=
  (f.comp (d5FixedSubmodule P).subtype).codRestrict _ (fun x=>by
    change Q (f x.val)=f x.val
    rw [h,x.property])

private theorem d5FixedBetween_sq (f:A→ₗ[R]B) (g:B→ₗ[R]C) (hs:∀ x,g (f x)=0)
    (P:A→ₗ[R]A) (Q:B→ₗ[R]B) (W:C→ₗ[R]C)
    (hf:∀ x,Q (f x)=f (P x)) (hg:∀ x,W (g x)=g (Q x)) :
    ∀ x,d5FixedBetween Q W g hg (d5FixedBetween P Q f hf x)=0 :=
  fun x=>Subtype.ext (hs x.val)

/-- Fixed cohomology for a genuine chain idempotent (e.g. the average
of the finite deck translations). Invariants are taken in the
actual cochain modules and in the actual quotient of closed
cochains by exact cochains. -/
private def d5FixedCohomEquiv (f:A→ₗ[R]B) (g:B→ₗ[R]C) (hs:∀ x,g (f x)=0)
    (P:A→ₗ[R]A) (Q:B→ₗ[R]B) (W:C→ₗ[R]C)
    (hP:∀ x,P (P x)=P x) (hQ:∀ x,Q (Q x)=Q x) (hW:∀ x,W (W x)=W x)
    (hf:∀ x,Q (f x)=f (P x)) (hg:∀ x,W (g x)=g (Q x)) :
    d5CohomModule (d5FixedBetween P Q f hf) (d5FixedBetween Q W g hg)
      (d5FixedBetween_sq f g hs P Q W hf hg)≃ₗ[R]
      ↥(d5FixedSubmodule (d5CohomMap f g hs f g hs P Q W
        (fun x=>(hf x).symm) (fun x=>(hg x).symm))) := by
  let f₀:=d5FixedBetween P Q f hf
  let g₀:=d5FixedBetween Q W g hg
  let hs₀:=d5FixedBetween_sq f g hs P Q W hf hg
  let T:=d5CohomMap f g hs f g hs P Q W
    (fun x=>(hf x).symm) (fun x=>(hg x).symm)
  let I:=d5CohomMap f₀ g₀ hs₀ f g hs
    (d5FixedSubmodule P).subtype (d5FixedSubmodule Q).subtype (d5FixedSubmodule W).subtype
    (fun _=>rfl) (fun _=>rfl)
  let A':=d5CohomMap f g hs f₀ g₀ hs₀
    (d5FixedProject P hP) (d5FixedProject Q hQ) (d5FixedProject W hW)
    (fun x=>Subtype.ext (hf x).symm) (fun x=>Subtype.ext (hg x).symm)
  have hAI (x:d5CohomModule f₀ g₀ hs₀):A' (I x)=x:=by
    obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk
      (d5CohomCycleMap g g₀ (d5FixedProject Q hQ) (d5FixedProject W hW)
        (fun x=>Subtype.ext (hg x).symm)
        (d5CohomCycleMap g₀ g (d5FixedSubmodule Q).subtype (d5FixedSubmodule W).subtype
          (fun _=>rfl) z)):d5CohomModule f₀ g₀ hs₀)=Submodule.Quotient.mk z
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact z.val.property
  have hIA (x:d5CohomModule f g hs):I (A' x)=T x:=by
    obtain ⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk
      (d5CohomCycleMap g₀ g (d5FixedSubmodule Q).subtype (d5FixedSubmodule W).subtype
        (fun _=>rfl)
        (d5CohomCycleMap g g₀ (d5FixedProject Q hQ) (d5FixedProject W hW)
          (fun x=>Subtype.ext (hg x).symm) z)):d5CohomModule f g hs)=
      Submodule.Quotient.mk (d5CohomCycleMap g g Q W (fun x=>(hg x).symm) z)
    rfl
  have hT (x:d5CohomModule f₀ g₀ hs₀):T (I x)=I x:=by rw [←hIA,hAI]
  refine { toLinearMap := I.codRestrict (d5FixedSubmodule T) hT
           invFun := fun x=>A' x.val
           left_inv := hAI
           right_inv := ?_ }
  intro x
  apply Subtype.ext
  exact (hIA x.val).trans x.property

end FixedCohomology


section TripleDeckAverage

variable {R M N:Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private def d5InvolutionMean (c:R) (T:M→ₗ[R]M) : M→ₗ[R]M :=
  c • (LinearMap.id+T)

private theorem d5InvolutionMean_apply (c:R) (T:M→ₗ[R]M) (x:M) :
    d5InvolutionMean c T x=c • (x+T x) := rfl

private theorem d5InvolutionMean_fixed (c:R) (T:M→ₗ[R]M) (hT:∀ x,T (T x)=x)
    (x:M) : T (d5InvolutionMean c T x)=d5InvolutionMean c T x := by
  rw [d5InvolutionMean_apply,map_smul,map_add,hT,add_comm (T x)]

private theorem d5InvolutionMean_of_fixed (c:R) (hc:c+c=1) (T:M→ₗ[R]M)
    {x:M} (hx:T x=x) : d5InvolutionMean c T x=x := by
  rw [d5InvolutionMean_apply,hx,smul_add,←add_smul,hc,one_smul]

private theorem d5InvolutionMean_comm (c:R) (T U:M→ₗ[R]M)
    (h:∀ x,T (U x)=U (T x)) (x:M) :
    T (d5InvolutionMean c U x)=d5InvolutionMean c U (T x) := by
  simp only [d5InvolutionMean_apply,map_smul,map_add,h]

private def d5ThreeDeckMean (c:R) (T U V:M→ₗ[R]M) : M→ₗ[R]M :=
  (d5InvolutionMean c T).comp ((d5InvolutionMean c U).comp (d5InvolutionMean c V))

private theorem d5ThreeDeckMean_fixed (c:R) (T U V:M→ₗ[R]M)
    (hT:∀ x,T (T x)=x) (hU:∀ x,U (U x)=x) (hV:∀ x,V (V x)=x)
    (hUT:∀ x,U (T x)=T (U x)) (hVT:∀ x,V (T x)=T (V x))
    (hVU:∀ x,V (U x)=U (V x)) (x:M) :
    let y:=d5ThreeDeckMean c T U V x
    T y=y ∧ U y=y ∧ V y=y := by
  dsimp only [d5ThreeDeckMean,LinearMap.comp_apply]
  refine ⟨d5InvolutionMean_fixed c T hT _,?_,?_⟩
  · rw [d5InvolutionMean_comm c U T hUT,d5InvolutionMean_fixed c U hU]
  · rw [d5InvolutionMean_comm c V T hVT,d5InvolutionMean_comm c V U hVU,
      d5InvolutionMean_fixed c V hV]

private theorem d5ThreeDeckMean_of_fixed (c:R) (hc:c+c=1) (T U V:M→ₗ[R]M)
    {x:M} (hT:T x=x) (hU:U x=x) (hV:V x=x) : d5ThreeDeckMean c T U V x=x := by
  dsimp only [d5ThreeDeckMean,LinearMap.comp_apply]
  rw [d5InvolutionMean_of_fixed c hc V hV,d5InvolutionMean_of_fixed c hc U hU,
    d5InvolutionMean_of_fixed c hc T hT]

private theorem d5ThreeDeckMean_idem (c:R) (hc:c+c=1) (T U V:M→ₗ[R]M)
    (hT:∀ x,T (T x)=x) (hU:∀ x,U (U x)=x) (hV:∀ x,V (V x)=x)
    (hUT:∀ x,U (T x)=T (U x)) (hVT:∀ x,V (T x)=T (V x))
    (hVU:∀ x,V (U x)=U (V x)) (x:M) :
    d5ThreeDeckMean c T U V (d5ThreeDeckMean c T U V x)=d5ThreeDeckMean c T U V x := by
  obtain ⟨h₁,h₂,h₃⟩:=d5ThreeDeckMean_fixed c T U V hT hU hV hUT hVT hVU x
  exact d5ThreeDeckMean_of_fixed c hc T U V h₁ h₂ h₃

private theorem d5ThreeDeckMean_fixed_iff (c:R) (hc:c+c=1) (T U V:M→ₗ[R]M)
    (hT:∀ x,T (T x)=x) (hU:∀ x,U (U x)=x) (hV:∀ x,V (V x)=x)
    (hUT:∀ x,U (T x)=T (U x)) (hVT:∀ x,V (T x)=T (V x))
    (hVU:∀ x,V (U x)=U (V x)) (x:M) :
    d5ThreeDeckMean c T U V x=x ↔ T x=x ∧ U x=x ∧ V x=x := by
  constructor
  · intro h
    simpa only [h] using d5ThreeDeckMean_fixed c T U V hT hU hV hUT hVT hVU x
  · rintro ⟨h₁,h₂,h₃⟩
    exact d5ThreeDeckMean_of_fixed c hc T U V h₁ h₂ h₃

private theorem d5InvolutionMean_natural (c:R) (T:M→ₗ[R]M) (T':N→ₗ[R]N)
    (f:M→ₗ[R]N) (h:∀ x,T' (f x)=f (T x)) (x:M) :
    d5InvolutionMean c T' (f x)=f (d5InvolutionMean c T x) := by
  simp only [d5InvolutionMean_apply,map_smul,map_add,h]

private theorem d5ThreeDeckMean_natural (c:R) (T U V:M→ₗ[R]M)
    (T' U' V':N→ₗ[R]N) (f:M→ₗ[R]N)
    (hT:∀ x,T' (f x)=f (T x)) (hU:∀ x,U' (f x)=f (U x))
    (hV:∀ x,V' (f x)=f (V x)) (x:M) :
    d5ThreeDeckMean c T' U' V' (f x)=f (d5ThreeDeckMean c T U V x) := by
  dsimp only [d5ThreeDeckMean,LinearMap.comp_apply]
  rw [d5InvolutionMean_natural c V V' f hV,d5InvolutionMean_natural c U U' f hU,
    d5InvolutionMean_natural c T T' f hT]

end TripleDeckAverage


section ActualRectangularDeckOperators

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private def d5RectBlockDegree (n:Fin 6) (i:Fin 3) : ℤ :=
  if i=d5ProbeDir n then d5RectDegree n else 0

private theorem d5RectDegree_even (n:Fin 6) :
    d5RectDegree n=2*(d5RectDegree n/2) := by
  fin_cases n <;> norm_num [d5RectDegree]

private theorem d5RectBlockDegree_half (n:Fin 6) (j:Fin 3) (m:ℤ) :
    d5AxisPhase (d5RectBlockDegree n j) ((m:ℝ)/2)=1 := by
  unfold d5RectBlockDegree
  by_cases h:j=d5ProbeDir n
  · rw [ite_eq_left h,d5AxisPhase]
    have hd:((d5RectDegree n:ℤ):ℂ)=2*((d5RectDegree n/2:ℤ):ℂ):=by
      exact_mod_cast d5RectDegree_even n
    push_cast
    rw [hd,show -2*(Real.pi:ℂ)*Complex.I*(2*((d5RectDegree n/2:ℤ):ℂ))*((m:ℂ)/2)=
       ((-(d5RectDegree n/2)*m:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast;ring,
      Complex.exp_int_mul_two_pi_mul_I]
  · simp [h,d5AxisPhase]

private theorem d5RectDeckScalar_smooth (n:Fin 6) (l:(ppavPeriodData 3).L₀) :
    ContDiff ℝ ∞ (d5RectDeckScalar n l) := by
  rw [show d5RectDeckScalar n l=(fun z=>d5RectDeckConstant n l*
    d5AxisPhase (-(d5RectDegree n/2)*ppavLatticeS l (d5ProbeDir n)) (d5RectX z (d5ProbeDir n))) from
    funext (d5RectDeckScalar_phase n l)]
  exact contDiff_const.mul (d5RectPhase_smooth _ _)

private theorem d5RectDeckScalar_x (n:Fin 6) (l:(ppavPeriodData 3).L₀) (k:Fin 3) (z:PV) :
    d5RectDeckScalar n l (z+Pi.single k (2:ℂ))=d5RectDeckScalar n l z := by
  rw [d5RectDeckScalar_phase,d5RectDeckScalar_phase,d5RectX_real_shift]
  by_cases h:d5ProbeDir n=k <;> simp [h,d5AxisPhase_parameter_add,d5AxisPhase_one]

private theorem d5RectDeckScalar_y (n:Fin 6) (l:(ppavPeriodData 3).L₀) (k:Fin 3) (z:PV) :
    d5RectDeckScalar n l (z+Pi.single k (2*Complex.I))=d5RectDeckScalar n l z := by
  rw [d5RectDeckScalar_phase,d5RectDeckScalar_phase,d5RectX_imag_shift]

/-- The scalar part of a genuine original-lattice deck translation
after conjugation by the positive-row Gaussian/Poincare gauge. -/
private def d5RectDeckTransform (n:Fin 6) (l:(ppavPeriodData 3).L₀) (f:RF) (x:PV×PV) : ℂ :=
  d5RectDeckScalar n l x.2*f (x.1,x.2+ppavZCoord l.val)

private theorem d5RectDeckTransform_periods (n:Fin 6) (l:(ppavPeriodData 3).L₀)
    {f:PV→ℂ} (hf:d5RectPeriods (d5RectBlockDegree n) f) :
    d5RectPeriods (d5RectBlockDegree n) (fun z=>d5RectDeckScalar n l z*f (z+ppavZCoord l.val)) := by
  let a:=ppavZCoord l.val
  constructor
  · intro k z
    change d5RectDeckScalar n l (z+Pi.single k (2:ℂ))*f (z+Pi.single k (2:ℂ)+a)=
      d5RectDeckScalar n l z*f (z+a)
    rw [d5RectDeckScalar_x,show z+Pi.single k (2:ℂ)+a=(z+a)+Pi.single k (2:ℂ) by abel,hf.1]
  · intro k z
    change d5RectDeckScalar n l (z+Pi.single k (2*Complex.I))*f (z+Pi.single k (2*Complex.I)+a)=
      d5AxisPhase (d5RectBlockDegree n k) (d5RectX z k)*
        (d5RectDeckScalar n l z*f (z+a))
    rw [d5RectDeckScalar_y,show z+Pi.single k (2*Complex.I)+a=(z+a)+Pi.single k (2*Complex.I) by abel,hf.2]
    have hX:d5RectX (z+a) k=d5RectX z k+(ppavLatticeM l k:ℝ)/2:=d5RectX_lattice z l k
    rw [hX,d5AxisPhase_parameter_add,d5RectBlockDegree_half,mul_one]
    ring

private theorem d5RectDeckTransform_cr {U:Set PV} (hU:IsOpen U) (n:Fin 6)
    (l:(ppavPeriodData 3).L₀) {f:RF} (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set PV)) (d5RectDeckTransform n l f) := by
  let a:=ppavZCoord l.val
  let T:PV×PV→PV×PV:=fun x=>(x.1,x.2+a)
  have hT:ContDiff ℝ ∞ T:=contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hg:d5CRSmooth (U×ˢ(Set.univ:Set PV)) (fun x:PV×PV=>f (T x)):=by
    apply d5CR_of_fibers (hU.prod isOpen_univ) (hf.1.comp hT.contDiffOn fun x hx=>⟨hx.1,Set.mem_univ _⟩)
    intro x hx
    change DifferentiableAt ℂ (fun p:PV=>f (p,x.2+a)) x.1
    exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hf (w:=x.2+a) ⟨hx.1,Set.mem_univ _⟩
  have hS:d5CRSmooth (U×ˢ(Set.univ:Set PV)) (fun x:PV×PV=>d5RectDeckScalar n l x.2):=by
    apply d5CR_of_fibers (hU.prod isOpen_univ) (((d5RectDeckScalar_smooth n l).comp contDiff_snd).contDiffOn)
    intro x hx
    change DifferentiableAt ℂ (fun _:PV=>d5RectDeckScalar n l x.2) x.1
    exact differentiableAt_const _
  exact d5CR_mul (hU.prod isOpen_univ) hS hg

private theorem d5RectDeckScalar_D (n:Fin 6) (l:(ppavPeriodData 3).L₀) (k:Fin 3) (z:PV) :
    d5RectD k (d5RectDeckScalar n l) z=
      (Real.pi:ℂ)*(d5RectBlockDegree n k:ℂ)*(ppavLatticeS l k:ℂ)*d5RectDeckScalar n l z := by
  rw [show d5RectDeckScalar n l=(fun z=>d5RectDeckConstant n l*
    d5AxisPhase (-(d5RectDegree n/2)*ppavLatticeS l (d5ProbeDir n)) (d5RectX z (d5ProbeDir n))) from
    funext (d5RectDeckScalar_phase n l)]
  rw [d5RectD_mul k (differentiableAt_const _)
    ((d5RectPhase_smooth _ _).differentiable (by simp) z),d5RectPhase_D]
  have hc:d5RectD k (fun _:PV=>d5RectDeckConstant n l) z=0:=by simp [d5RectD]
  rw [hc,mul_zero,add_zero]
  by_cases h:k=d5ProbeDir n
  · rw [d5RectBlockDegree,ite_eq_left h,ite_eq_left h]
    rw [h]
    have hd:((d5RectDegree n/2:ℤ):ℂ)=(d5RectDegree n:ℂ)/2:=by
      fin_cases n <;> norm_num [d5RectDegree]
    push_cast
    rw [hd]
    ring
  · simp [d5RectBlockDegree,h]

private theorem d5RectDeckTransform_D (n:Fin 6) (l:(ppavPeriodData 3).L₀)
    (b:Fin 3→PV→ℂ) (k:Fin 3) {f:RF} {p z:PV}
    (hf:DifferentiableAt ℝ (fun z=>f (p,z)) (z+ppavZCoord l.val)) :
    d5RectFamilyD (d5RectBlockDegree n) b k (d5RectDeckTransform n l f) (p,z)=
      d5RectDeckTransform n l (d5RectFamilyD (d5RectBlockDegree n) b k f) (p,z) := by
  let a:=ppavZCoord l.val
  have hft:DifferentiableAt ℝ (fun w=>f (p,w+a)) z:=
    show DifferentiableAt ℝ ((fun w:PV=>f (p,w)) ∘ (fun w:PV=>w+a)) z from
      hf.comp z (differentiableAt_id.add_const a)
  simp only [d5RectFamilyD,d5RectDeckTransform]
  rw [d5RectD_mul k ((d5RectDeckScalar_smooth n l).differentiable (by simp) z) hft,
    ←d5RectD_translate k (fun w=>f (p,w)) z a hf,d5RectDeckScalar_D,d5RectY_lattice]
  push_cast
  ring

private def d5RectGermDeck (n:Fin 6) (l:(ppavPeriodData 3).L₀) (p:PV) :
    ↥(d5RectSectionGerm (d5RectBlockDegree n) p)→ₗ[d5CoeffGerm p]
      ↥(d5RectSectionGerm (d5RectBlockDegree n) p) :=
  d5RectGermLinear (d5RectBlockDegree n) p (d5RectDeckTransform n l)
    (fun f g q h z=>by simp only [d5RectDeckTransform,h _])
    Set.univ isOpen_univ (Set.mem_univ _)
    (by
      intro U hU _ f hf
      exact ⟨d5RectDeckTransform_cr hU n l hf.1,fun q hq=>d5RectDeckTransform_periods n l (hf.2 q hq)⟩)
    (by intro U hU _ f g hf hg x hx; simp [d5RectDeckTransform,mul_add])
    (by intro U hU _ a ha f hf x hx; simp [d5RectDeckTransform];ring)

private theorem d5RectGermDeck_comm (n:Fin 6) (l:(ppavPeriodData 3).L₀)
    (b:Fin 3→PV→ℂ) (k:Fin 3) (p:PV) (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀)
    (hb:d5CoeffSmooth U₀ (b k)) (g:d5RectSectionGerm (d5RectBlockDegree n) p) :
    let D:=d5RectGermD (d5RectBlockDegree n) b k p U₀ hU₀ hp₀ hb
    D (d5RectGermDeck n l p g)=d5RectGermDeck n l p (D g) := by
  dsimp only
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFamilyD (d5RectBlockDegree n) b k (d5RectDeckTransform n l (fun x=>f x.1 x.2)) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectDeckTransform n l (d5RectFamilyD (d5RectBlockDegree n) b k (fun x=>f x.1 x.2)) (q,z)):
      Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  exact d5RectDeckTransform_D n l b k
    ((d5CR_slice_smooth hf.1 hq).differentiable (by simp) _)

end ActualRectangularDeckOperators


section ActualDeckGroupLaw

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private theorem d5RectLatticeShift_add (l k:(ppavPeriodData 3).L₀) :
    ppavZCoord (l+k).val=ppavZCoord l.val+ppavZCoord k.val := by
  funext j
  simp only [ppavZCoord_L0,ppavLatticeM_add,ppavLatticeS_add,Pi.add_apply,Int.cast_add]
  ring

private theorem d5RectDeckConstant_add (n:Fin 6) (l k:(ppavPeriodData 3).L₀) :
    d5RectDeckConstant n (l+k)=d5RectDeckConstant n l*d5RectDeckConstant n k := by
  unfold d5RectDeckConstant
  rw [←Complex.exp_add]
  congr 1
  simp only [ppavLatticeM_add,Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]

private def d5RectDeckSign (n:Fin 6) (l k:(ppavPeriodData 3).L₀) : ℂ :=
  (-1:ℂ)^((d5RectDegree n/2)*ppavLatticeS k (d5ProbeDir n)*ppavLatticeM l (d5ProbeDir n))

private theorem d5RectDeckSign_sq (n:Fin 6) (l k:(ppavPeriodData 3).L₀) :
    d5RectDeckSign n l k*d5RectDeckSign n l k=1 := by
  unfold d5RectDeckSign
  rw [←zpow_add₀ (by norm_num:(-1:ℂ)≠0),←two_mul,zpow_mul]
  norm_num

private theorem d5RectDeckScalar_cocycle (n:Fin 6) (l k:(ppavPeriodData 3).L₀) (z:PV) :
    d5RectDeckScalar n l z*d5RectDeckScalar n k (z+ppavZCoord l.val)=
      d5RectDeckSign n l k*d5RectDeckScalar n (l+k) z := by
  let j:=d5ProbeDir n
  let q:=d5RectDegree n
  have hd:(q:ℂ)=2*((q/2:ℤ):ℂ):=by exact_mod_cast d5RectDegree_even n
  have hsign :
      d5RectDeckSign n l k=
        Complex.exp ((Real.pi:ℂ)*Complex.I*(q:ℂ)*(ppavLatticeS k j:ℂ)*
          (ppavLatticeM l j:ℂ)/2) := by
    unfold d5RectDeckSign
    rw [←Complex.exp_pi_mul_I,←Complex.exp_int_mul]
    congr 1
    change (((q/2)*ppavLatticeS k j*ppavLatticeM l j:ℤ):ℂ)*((Real.pi:ℂ)*Complex.I)=_
    push_cast
    rw [hd]
    ring
  unfold d5RectDeckScalar
  rw [d5RectDeckConstant_add,d5RectX_lattice,hsign,ppavLatticeS_add,Pi.add_apply]
  simp only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_ofNat,Int.cast_add]
  calc
    _ = (d5RectDeckConstant n l*d5RectDeckConstant n k)*
        Complex.exp ((Real.pi:ℂ)*Complex.I*(q:ℂ)*(ppavLatticeS l j:ℂ)*(d5RectX z j:ℂ)+
          (Real.pi:ℂ)*Complex.I*(q:ℂ)*(ppavLatticeS k j:ℂ)*
            ((d5RectX z j:ℂ)+(ppavLatticeM l j:ℂ)/2)) := by rw [Complex.exp_add];ring
    _ = (d5RectDeckConstant n l*d5RectDeckConstant n k)*
        Complex.exp ((Real.pi:ℂ)*Complex.I*(q:ℂ)*(ppavLatticeS k j:ℂ)*(ppavLatticeM l j:ℂ)/2+
          (Real.pi:ℂ)*Complex.I*(q:ℂ)*((ppavLatticeS l j:ℂ)+(ppavLatticeS k j:ℂ))*(d5RectX z j:ℂ)) := by
      congr 1
      congr 1
      ring
    _ = _ := by rw [Complex.exp_add];ring

private theorem d5RectDeckTransform_comp (n:Fin 6) (l k:(ppavPeriodData 3).L₀) (f:RF) (x:PV×PV) :
    d5RectDeckTransform n l (d5RectDeckTransform n k f) x=
      d5RectDeckSign n l k*d5RectDeckTransform n (l+k) f x := by
  rcases x with ⟨p,z⟩
  simp only [d5RectDeckTransform]
  rw [←mul_assoc,d5RectDeckScalar_cocycle,d5RectLatticeShift_add,add_assoc]
  ring

private def d5RectConstScalar (p:PV) (c:ℂ) : d5CoeffGerm p :=
  ⟨((fun _:PV=>c):Germ (𝓝 p) ℂ),⟨_,rfl,Set.univ,isOpen_univ,Set.mem_univ _,
    contDiffOn_const,differentiableOn_const _⟩⟩

private theorem d5RectConstScalar_add (p:PV) (c c':ℂ) :
    d5RectConstScalar p (c+c')=d5RectConstScalar p c+d5RectConstScalar p c' := rfl

private theorem d5RectConstScalar_mul (p:PV) (c c':ℂ) :
    d5RectConstScalar p (c*c')=d5RectConstScalar p c*d5RectConstScalar p c' := rfl

private theorem d5RectConstScalar_one (p:PV) : d5RectConstScalar p 1=1 := rfl

private theorem d5RectConstScalar_zero (p:PV) : d5RectConstScalar p 0=0 := rfl

private def d5RectConstScalarHom (p:PV) : ℂ→+*d5CoeffGerm p where
  toFun:=d5RectConstScalar p
  map_zero':=d5RectConstScalar_zero p
  map_one':=d5RectConstScalar_one p
  map_add':=d5RectConstScalar_add p
  map_mul':=d5RectConstScalar_mul p

private theorem d5RectGermDeck_comp (n:Fin 6) (l k:(ppavPeriodData 3).L₀) (p:PV)
    (g:d5RectSectionGerm (d5RectBlockDegree n) p) :
    d5RectGermDeck n l p (d5RectGermDeck n k p g)=
      d5RectConstScalar p (d5RectDeckSign n l k) • d5RectGermDeck n (l+k) p g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectDeckTransform n l (d5RectDeckTransform n k (fun x=>f x.1 x.2)) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5RectDeckSign n l k*d5RectDeckTransform n (l+k) (fun x=>f x.1 x.2) (q,z)):
      Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro q
  funext z
  exact d5RectDeckTransform_comp n l k _ _

end ActualDeckGroupLaw


private abbrev d5CentralLattice := ↥((ppavPeriodData 3).L₀)

section OriginalLatticeGenerators

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice

private def d5LatticeMHom : LL→+ (Fin 3→ℤ) where
  toFun:=ppavLatticeM
  map_zero':=ppavLatticeM_zero
  map_add':=ppavLatticeM_add

private def d5LatticeSHom : LL→+ (Fin 3→ℤ) where
  toFun:=ppavLatticeS
  map_zero':=ppavLatticeS_zero
  map_add':=ppavLatticeS_add

private theorem d5Gaussian_coords_inj {l k:LL} (hM:ppavLatticeM l=ppavLatticeM k)
    (hS:ppavLatticeS l=ppavLatticeS k) : l=k := by
  have h:ppavZCoord l.val=ppavZCoord k.val:=by
    funext j
    simp only [ppavZCoord_L0,hM,hS]
  have h0:=congrFun h 0
  have h1:=congrFun h 1
  have h2:=congrFun h 2
  simp only [ppavZCoord_apply,ppavTwoP,ppavTwoPInt,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    Matrix.map_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  apply Subtype.ext
  funext j
  fin_cases j
  · exact h0
  · change l.val 1=k.val 1
    linear_combination h1-h0
  · change l.val 2=k.val 2
    linear_combination (h2-h1+h0)/2

private def d5LatticeEvenX (j:Fin 3) : LL := Classical.choose (d5Gaussian_even_period (Pi.single j 1) 0)
private def d5LatticeEvenY (j:Fin 3) : LL := Classical.choose (d5Gaussian_even_period 0 (Pi.single j 1))

private theorem d5LatticeEvenX_coords (j:Fin 3) :
    ppavLatticeM (d5LatticeEvenX j)=2 • Pi.single j 1 ∧ ppavLatticeS (d5LatticeEvenX j)=0 := by
  simpa [d5LatticeEvenX] using Classical.choose_spec (d5Gaussian_even_period (Pi.single j 1) 0)

private theorem d5LatticeEvenY_coords (j:Fin 3) :
    ppavLatticeM (d5LatticeEvenY j)=0 ∧ ppavLatticeS (d5LatticeEvenY j)=2 • Pi.single j 1 := by
  simpa [d5LatticeEvenY] using Classical.choose_spec (d5Gaussian_even_period 0 (Pi.single j 1))

private theorem d5LatticeEvenX_shift (j:Fin 3) : ppavZCoord (d5LatticeEvenX j).val=Pi.single j (2:ℂ) := by
  funext i
  rw [ppavZCoord_L0,(d5LatticeEvenX_coords j).1,(d5LatticeEvenX_coords j).2]
  by_cases h:i=j <;> simp [h]

private theorem d5LatticeEvenY_shift (j:Fin 3) : ppavZCoord (d5LatticeEvenY j).val=Pi.single j (2*Complex.I) := by
  funext i
  rw [ppavZCoord_L0,(d5LatticeEvenY_coords j).1,(d5LatticeEvenY_coords j).2]
  by_cases h:i=j <;> simp [h]

private theorem d5LatticeHalfX0_exists :
    ∃ l:LL,ppavLatticeM l=![1,0,1] ∧ ppavLatticeS l=0 :=
  (d5Gaussian_lattice_iff _ _).mpr (by decide)
private theorem d5LatticeHalfX1_exists :
    ∃ l:LL,ppavLatticeM l=![0,1,1] ∧ ppavLatticeS l=0 :=
  (d5Gaussian_lattice_iff _ _).mpr (by decide)
private theorem d5LatticeHalfY_exists :
    ∃ l:LL,ppavLatticeM l=0 ∧ ppavLatticeS l=fun _=>1 :=
  (d5Gaussian_lattice_iff _ _).mpr (by decide)

private def d5LatticeHalfX0 : LL:=Classical.choose d5LatticeHalfX0_exists
private def d5LatticeHalfX1 : LL:=Classical.choose d5LatticeHalfX1_exists
private def d5LatticeHalfY : LL:=Classical.choose d5LatticeHalfY_exists

private theorem d5LatticeHalfX0_coords :
    ppavLatticeM d5LatticeHalfX0=![1,0,1] ∧ ppavLatticeS d5LatticeHalfX0=0 :=
  Classical.choose_spec d5LatticeHalfX0_exists
private theorem d5LatticeHalfX1_coords :
    ppavLatticeM d5LatticeHalfX1=![0,1,1] ∧ ppavLatticeS d5LatticeHalfX1=0 :=
  Classical.choose_spec d5LatticeHalfX1_exists
private theorem d5LatticeHalfY_coords :
    ppavLatticeM d5LatticeHalfY=0 ∧ ppavLatticeS d5LatticeHalfY=fun _=>1 :=
  Classical.choose_spec d5LatticeHalfY_exists

private theorem d5LatticeM_zsmul (k:ℤ) (l:LL) : ppavLatticeM (k • l)=k • ppavLatticeM l :=
  map_zsmul d5LatticeMHom k l
private theorem d5LatticeS_zsmul (k:ℤ) (l:LL) : ppavLatticeS (k • l)=k • ppavLatticeS l :=
  map_zsmul d5LatticeSHom k l
private theorem d5LatticeM_sum {ι:Type*} (s:Finset ι) (l:ι→LL) :
    ppavLatticeM (∑ i∈s,l i)=∑ i∈s,ppavLatticeM (l i) :=
  map_sum d5LatticeMHom l s
private theorem d5LatticeS_sum {ι:Type*} (s:Finset ι) (l:ι→LL) :
    ppavLatticeS (∑ i∈s,l i)=∑ i∈s,ppavLatticeS (l i) :=
  map_sum d5LatticeSHom l s
private theorem d5LatticeM_sub (l k:LL) : ppavLatticeM (l-k)=ppavLatticeM l-ppavLatticeM k :=
  map_sub d5LatticeMHom l k
private theorem d5LatticeS_sub (l k:LL) : ppavLatticeS (l-k)=ppavLatticeS l-ppavLatticeS k :=
  map_sub d5LatticeSHom l k

private theorem d5LatticeEven_mem (H:AddSubgroup LL)
    (hX:∀ j,d5LatticeEvenX j∈H) (hY:∀ j,d5LatticeEvenY j∈H)
    (l:LL) (hm:∀ j,ppavLatticeM l j%2=0) (hs:∀ j,ppavLatticeS l j%2=0) : l∈H := by
  let a:=fun j=>ppavLatticeM l j/2
  let b:=fun j=>ppavLatticeS l j/2
  let q:LL:=(∑ j:Fin 3,a j • d5LatticeEvenX j)+(∑ j:Fin 3,b j • d5LatticeEvenY j)
  have hq:q∈H:=H.add_mem (H.sum_mem fun j _=>H.zsmul_mem (hX j) (a j))
    (H.sum_mem fun j _=>H.zsmul_mem (hY j) (b j))
  have hM:ppavLatticeM q=ppavLatticeM l:=by
    unfold q
    rw [ppavLatticeM_add,d5LatticeM_sum,d5LatticeM_sum]
    simp_rw [d5LatticeM_zsmul,(d5LatticeEvenX_coords _).1,(d5LatticeEvenY_coords _).1]
    funext j
    simp only [Pi.add_apply,Finset.sum_apply,zsmul_eq_mul,Pi.zero_apply,mul_zero,
      Finset.sum_const_zero,add_zero,nsmul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [a]
      have:=hm j
      omega
    · intro i hi hij
      simp [Ne.symm hij]
    · simp
  have hS:ppavLatticeS q=ppavLatticeS l:=by
    unfold q
    rw [ppavLatticeS_add,d5LatticeS_sum,d5LatticeS_sum]
    simp_rw [d5LatticeS_zsmul,(d5LatticeEvenX_coords _).2,(d5LatticeEvenY_coords _).2]
    funext j
    simp only [Pi.add_apply,Finset.sum_apply,zsmul_eq_mul,Pi.zero_apply,mul_zero,
      Finset.sum_const_zero,zero_add,nsmul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [b]
      have:=hs j
      omega
    · intro i hi hij
      simp [Ne.symm hij]
    · simp
  rw [←d5Gaussian_coords_inj hM hS]
  exact hq

/-- These nine explicitly identified vectors generate the original
Gaussian lattice. The six doubled vectors are the rectangular cover;
the other three generate the quotient of order eight. -/
private theorem d5LatticeAll_mem (H:AddSubgroup LL)
    (hX:∀ j,d5LatticeEvenX j∈H) (hY:∀ j,d5LatticeEvenY j∈H)
    (h0:d5LatticeHalfX0∈H) (h1:d5LatticeHalfX1∈H) (h2:d5LatticeHalfY∈H) (l:LL) : l∈H := by
  let a:=ppavLatticeM l 0%2
  let b:=ppavLatticeM l 1%2
  let c:=ppavLatticeS l 2%2
  let q:=a • d5LatticeHalfX0+b • d5LatticeHalfX1+c • d5LatticeHalfY
  have hq:q∈H:=H.add_mem (H.add_mem (H.zsmul_mem h0 a) (H.zsmul_mem h1 b)) (H.zsmul_mem h2 c)
  have hl:=(d5Gaussian_lattice_iff _ _).mp ⟨l,rfl,rfl⟩
  have heM:∀ j,ppavLatticeM (l-q) j%2=0:=by
    intro j
    unfold q
    rw [d5LatticeM_sub,ppavLatticeM_add,ppavLatticeM_add]
    simp_rw [d5LatticeM_zsmul,d5LatticeHalfX0_coords.1,d5LatticeHalfX1_coords.1,d5LatticeHalfY_coords.1]
    fin_cases j <;> simp [a,b,c]
    all_goals omega
  have heS:∀ j,ppavLatticeS (l-q) j%2=0:=by
    intro j
    unfold q
    rw [d5LatticeS_sub,ppavLatticeS_add,ppavLatticeS_add]
    simp_rw [d5LatticeS_zsmul,d5LatticeHalfX0_coords.2,d5LatticeHalfX1_coords.2,d5LatticeHalfY_coords.2]
    fin_cases j <;> simp [a,b,c]
    all_goals omega
  have hh:=d5LatticeEven_mem H hX hY (l-q) heM heS
  exact sub_add_cancel l q ▸ H.add_mem hh hq

end OriginalLatticeGenerators


section GenuineDeckRepresentations

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
private abbrev d5BlockSection (n:Fin 6) (p:PV) := ↥(d5RectSectionGerm (d5RectBlockDegree n) p)

private theorem d5RectDeckScalar_evenX (n:Fin 6) (j:Fin 3) (z:PV) :
    d5RectDeckScalar n (d5LatticeEvenX j) z=1 := by
  rw [d5RectDeckScalar_phase,d5RectDeckConstant_simple,(d5LatticeEvenX_coords j).1,
    (d5LatticeEvenX_coords j).2]
  by_cases h:j=1 <;> simp [h,Pi.smul_apply,d5AxisPhase]

private theorem d5RectDeckScalar_evenY (n:Fin 6) (j:Fin 3) (z:PV) :
    d5RectDeckScalar n (d5LatticeEvenY j) z=
      d5AxisPhase (-(d5RectBlockDegree n j)) (d5RectX z j) := by
  rw [d5RectDeckScalar_phase,d5RectDeckConstant_simple,(d5LatticeEvenY_coords j).1,
    (d5LatticeEvenY_coords j).2]
  simp only [Pi.zero_apply,zpow_zero,ite_self,one_mul]
  by_cases h:j=d5ProbeDir n
  · subst j
    simp only [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one,d5RectBlockDegree,ite_true]
    congr 1
    have:=d5RectDegree_even n
    omega
  · have h':d5ProbeDir n≠j:=Ne.symm h
    simp [h',h,d5RectBlockDegree,d5AxisPhase]

private theorem d5RectGermDeck_evenX (n:Fin 6) (j:Fin 3) (p:PV) (g:d5BlockSection n p) :
    d5RectGermDeck n (d5LatticeEvenX j) p g=g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectDeckTransform n (d5LatticeEvenX j) (fun x=>f x.1 x.2) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=((f:PV→PV→ℂ):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  rw [d5RectDeckTransform,d5RectDeckScalar_evenX,one_mul,d5LatticeEvenX_shift]
  exact (hf.2 q hq).1 j z

private theorem d5RectGermDeck_evenY (n:Fin 6) (j:Fin 3) (p:PV) (g:d5BlockSection n p) :
    d5RectGermDeck n (d5LatticeEvenY j) p g=g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectDeckTransform n (d5LatticeEvenY j) (fun x=>f x.1 x.2) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=((f:PV→PV→ℂ):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  rw [d5RectDeckTransform,d5RectDeckScalar_evenY,d5LatticeEvenY_shift]
  change d5AxisPhase (-(d5RectBlockDegree n j)) (d5RectX z j)*f q (z+Pi.single j (2*Complex.I))=f q z
  have he: f q (z+Pi.single j (2*Complex.I))=
      d5AxisPhase (d5RectBlockDegree n j) (d5RectX z j)*f q z:=(hf.2 q hq).2 j z
  rw [he,←mul_assoc,d5AxisPhase_add,neg_add_cancel]
  simp [d5AxisPhase]

private theorem d5RectGermDeck_zero (n:Fin 6) (p:PV) (g:d5BlockSection n p) :
    d5RectGermDeck n 0 p g=g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectDeckTransform n 0 (fun x=>f x.1 x.2) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=((f:PV→PV→ℂ):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro q
  funext z
  simp [d5RectDeckTransform,d5RectDeckScalar,d5RectDeckConstant,ppavZCoord]

private theorem d5RectDeckSign_degree4 {n:Fin 6} (h:d5RectDegree n=4) (l k:LL) :
    d5RectDeckSign n l k=1 := by
  unfold d5RectDeckSign
  rw [h]
  rw [show (4:ℤ)/2*ppavLatticeS k (d5ProbeDir n)*ppavLatticeM l (d5ProbeDir n)=
    2*(ppavLatticeS k (d5ProbeDir n)*ppavLatticeM l (d5ProbeDir n)) by ring,
    zpow_mul]
  norm_num

private theorem d5RectGermDeck_add_degree4 {n:Fin 6} (h:d5RectDegree n=4)
    (l k:LL) (p:PV) (g:d5BlockSection n p) :
    d5RectGermDeck n l p (d5RectGermDeck n k p g)=d5RectGermDeck n (l+k) p g := by
  rw [d5RectGermDeck_comp,d5RectDeckSign_degree4 h,d5RectConstScalar_one,one_smul]

private def d5RectParity (n:Fin 6) (l:LL) (p:PV) : d5CoeffGerm p :=
  d5RectConstScalar p ((-1:ℂ)^(ppavLatticeM l (d5ProbeDir n)))

private theorem d5RectParity_add (n:Fin 6) (l k:LL) (p:PV) :
    d5RectParity n (l+k) p=d5RectParity n l p*d5RectParity n k p := by
  unfold d5RectParity
  rw [ppavLatticeM_add,Pi.add_apply,zpow_add₀ (by norm_num:(-1:ℂ)≠0),d5RectConstScalar_mul]

private theorem d5RectParity_sq (n:Fin 6) (l:LL) (p:PV) :
    d5RectParity n l p*d5RectParity n l p=1 := by
  unfold d5RectParity
  rw [←d5RectConstScalar_mul,←zpow_add₀ (by norm_num:(-1:ℂ)≠0),←two_mul,zpow_mul]
  norm_num [d5RectConstScalar_one]

private theorem d5RectParity_even (n:Fin 6) (l:LL) (p:PV)
    (h:ppavLatticeM l (d5ProbeDir n)%2=0) : d5RectParity n l p=1 := by
  unfold d5RectParity
  rw [show ppavLatticeM l (d5ProbeDir n)=2*(ppavLatticeM l (d5ProbeDir n)/2) by omega,zpow_mul]
  norm_num [d5RectConstScalar_one]

private theorem d5RectDeckSign_degree2 {n:Fin 6} (hd:d5RectDegree n=2) (l k:LL) (p:PV) :
    d5RectConstScalar p (d5RectDeckSign n l k)=
      if ppavLatticeS k (d5ProbeDir n)%2=0 then 1 else d5RectParity n l p := by
  unfold d5RectDeckSign
  rw [hd]
  simp only [Int.reduceDiv,one_mul]
  let m:=ppavLatticeM l (d5ProbeDir n)
  let s:=ppavLatticeS k (d5ProbeDir n)
  change d5RectConstScalar p ((-1:ℂ)^(s*m))=
    if s%2=0 then 1 else d5RectConstScalar p ((-1:ℂ)^m)
  by_cases h:s%2=0
  · rw [ite_eq_left h,show s*m=2*((s/2)*m) by rw [←mul_assoc];congr 1;omega,zpow_mul]
    norm_num [d5RectConstScalar_one]
  · rw [ite_eq_right h,show s*m=2*((s/2)*m)+m by
      have hs:s=2*(s/2)+1:=by omega
      calc s*m=(2*(s/2)+1)*m:=congrArg (·*m) hs
        _=_:=by ring,zpow_add₀ (by norm_num:(-1:ℂ)≠0),zpow_mul]
    norm_num

/-- Actual row action of the two-dimensional blocks. The sign matrix
acts before the parity permutation, as in the original theta cocycle. -/
private def d5RectPairDeck (n:Fin 6) (l:LL) (p:PV) :
    (d5BlockSection n p×d5BlockSection n p)→ₗ[d5CoeffGerm p](d5BlockSection n p×d5BlockSection n p) where
  toFun x:=
    if ppavLatticeS l (d5ProbeDir n)%2=0 then
      (d5RectGermDeck n l p x.1,d5RectParity n l p • d5RectGermDeck n l p x.2)
    else (d5RectParity n l p • d5RectGermDeck n l p x.2,d5RectGermDeck n l p x.1)
  map_add' x y:=by
    split <;> simp [map_add,smul_add]
  map_smul' a x:=by
    split <;> simp [map_smul,smul_smul,mul_comm]

private theorem d5RectPairDeck_add {n:Fin 6} (hd:d5RectDegree n=2)
    (l k:LL) (p:PV) (x:d5BlockSection n p×d5BlockSection n p) :
    d5RectPairDeck n l p (d5RectPairDeck n k p x)=d5RectPairDeck n (l+k) p x := by
  have hD (g:d5BlockSection n p):d5RectGermDeck n l p (d5RectGermDeck n k p g)=
      (if ppavLatticeS k (d5ProbeDir n)%2=0 then 1 else d5RectParity n l p) •
        d5RectGermDeck n (l+k) p g:=by rw [d5RectGermDeck_comp,d5RectDeckSign_degree2 hd]
  have hS:ppavLatticeS (l+k) (d5ProbeDir n)=
      ppavLatticeS l (d5ProbeDir n)+ppavLatticeS k (d5ProbeDir n):=by rw [ppavLatticeS_add,Pi.add_apply]
  have hh:=d5RectParity_sq n l p
  by_cases hL:ppavLatticeS l (d5ProbeDir n)%2=0 <;> by_cases hK:ppavLatticeS k (d5ProbeDir n)%2=0
  · have hLK:ppavLatticeS (l+k) (d5ProbeDir n)%2=0:=by omega
    simp [d5RectPairDeck,hL,hK,hLK,hD,d5RectParity_add,smul_smul]
  · have hLK:ppavLatticeS (l+k) (d5ProbeDir n)%2≠0:=by omega
    simp [d5RectPairDeck,hL,hK,hLK,hD,d5RectParity_add,smul_smul,hh,mul_comm]
  · have hLK:ppavLatticeS (l+k) (d5ProbeDir n)%2≠0:=by omega
    simp [d5RectPairDeck,hL,hK,hLK,hD,d5RectParity_add,smul_smul]
  · have hLK:ppavLatticeS (l+k) (d5ProbeDir n)%2=0:=by omega
    simp [d5RectPairDeck,hL,hK,hLK,hD,d5RectParity_add,smul_smul,hh,mul_comm]

private theorem d5RectPairDeck_zero (n:Fin 6) (p:PV) (x:d5BlockSection n p×d5BlockSection n p) :
    d5RectPairDeck n 0 p x=x := by
  simp [d5RectPairDeck,d5RectGermDeck_zero,d5RectParity,d5RectConstScalar_one]

private theorem d5RectPairDeck_evenX (n:Fin 6) (j:Fin 3) (p:PV) (x:d5BlockSection n p×d5BlockSection n p) :
    d5RectPairDeck n (d5LatticeEvenX j) p x=x := by
  have hM:ppavLatticeM (d5LatticeEvenX j) (d5ProbeDir n)%2=0:=by
    rw [(d5LatticeEvenX_coords j).1]
    simp [Pi.smul_apply]
  simp [d5RectPairDeck,(d5LatticeEvenX_coords j).2,d5RectParity_even n _ p hM,d5RectGermDeck_evenX]

private theorem d5RectPairDeck_evenY (n:Fin 6) (j:Fin 3) (p:PV) (x:d5BlockSection n p×d5BlockSection n p) :
    d5RectPairDeck n (d5LatticeEvenY j) p x=x := by
  have hS:ppavLatticeS (d5LatticeEvenY j) (d5ProbeDir n)%2=0:=by
    rw [(d5LatticeEvenY_coords j).2]
    simp [Pi.smul_apply]
  have hM:ppavLatticeM (d5LatticeEvenY j) (d5ProbeDir n)%2=0:=by
    simp [(d5LatticeEvenY_coords j).1]
  simp [d5RectPairDeck,hS,d5RectParity_even n _ p hM,d5RectGermDeck_evenY]

end GenuineDeckRepresentations


section ActualFiniteDeckDescent

local notation "LL" => d5CentralLattice
variable {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]

private def d5DeckStabilizer (T:LL→M→ₗ[R]M) (h0:∀ x,T 0 x=x)
    (hadd:∀ l k x,T l (T k x)=T (l+k) x) (x:M) : AddSubgroup LL where
  carrier:={l|T l x=x}
  zero_mem':=h0 x
  add_mem':=by
    intro a b ha hb
    change T a x=x at ha
    change T b x=x at hb
    change T (a+b) x=x
    rw [←hadd,hb,ha]
  neg_mem':=by
    intro a ha
    change T a x=x at ha
    change T (-a) x=x
    calc
      T (-a) x=T (-a) (T a x):=congrArg (T (-a)) ha.symm
      _=T (-a+a) x:=hadd _ _ _
      _=x:=by rw [neg_add_cancel,h0]

private theorem d5DeckEven_trivial (T:LL→M→ₗ[R]M) (h0:∀ x,T 0 x=x)
    (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (hX:∀ j x,T (d5LatticeEvenX j) x=x) (hY:∀ j x,T (d5LatticeEvenY j) x=x)
    (l:LL) (hm:∀ j,ppavLatticeM l j%2=0) (hs:∀ j,ppavLatticeS l j%2=0) (x:M) :
    T l x=x :=
  d5LatticeEven_mem (d5DeckStabilizer T h0 hadd x) (fun j=>hX j x) (fun j=>hY j x) l hm hs

private theorem d5Deck_involution (T:LL→M→ₗ[R]M) (h0:∀ x,T 0 x=x)
    (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (hX:∀ j x,T (d5LatticeEvenX j) x=x) (hY:∀ j x,T (d5LatticeEvenY j) x=x)
    (l:LL) (x:M) : T l (T l x)=x := by
  rw [hadd]
  apply d5DeckEven_trivial T h0 hadd hX hY
  · intro j
    rw [ppavLatticeM_add,Pi.add_apply]
    omega
  · intro j
    rw [ppavLatticeS_add,Pi.add_apply]
    omega

private theorem d5Deck_comm (T:LL→M→ₗ[R]M) (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (l k:LL) (x:M) : T l (T k x)=T k (T l x) := by rw [hadd,hadd,add_comm l k]

private def d5GaussianDeckMean (c:R) (T:LL→M→ₗ[R]M) : M→ₗ[R]M :=
  d5ThreeDeckMean c (T d5LatticeHalfX0) (T d5LatticeHalfX1) (T d5LatticeHalfY)

private theorem d5GaussianDeckMean_fixed_iff (c:R) (hc:c+c=1) (T:LL→M→ₗ[R]M)
    (h0:∀ x,T 0 x=x) (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (hX:∀ j x,T (d5LatticeEvenX j) x=x) (hY:∀ j x,T (d5LatticeEvenY j) x=x) (x:M) :
    d5GaussianDeckMean c T x=x ↔ ∀ l,T l x=x := by
  unfold d5GaussianDeckMean
  rw [d5ThreeDeckMean_fixed_iff c hc _ _ _
    (d5Deck_involution T h0 hadd hX hY _) (d5Deck_involution T h0 hadd hX hY _)
    (d5Deck_involution T h0 hadd hX hY _) (d5Deck_comm T hadd _ _)
    (d5Deck_comm T hadd _ _) (d5Deck_comm T hadd _ _)]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ l
    exact d5LatticeAll_mem (d5DeckStabilizer T h0 hadd x) (fun j=>hX j x) (fun j=>hY j x)
      h₁ h₂ h₃ l
  · intro h
    exact ⟨h _,h _,h _⟩

private theorem d5GaussianDeckMean_idem (c:R) (hc:c+c=1) (T:LL→M→ₗ[R]M)
    (h0:∀ x,T 0 x=x) (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (hX:∀ j x,T (d5LatticeEvenX j) x=x) (hY:∀ j x,T (d5LatticeEvenY j) x=x) (x:M) :
    d5GaussianDeckMean c T (d5GaussianDeckMean c T x)=d5GaussianDeckMean c T x :=
  d5ThreeDeckMean_idem c hc _ _ _
    (d5Deck_involution T h0 hadd hX hY _) (d5Deck_involution T h0 hadd hX hY _)
    (d5Deck_involution T h0 hadd hX hY _) (d5Deck_comm T hadd _ _)
    (d5Deck_comm T hadd _ _) (d5Deck_comm T hadd _ _) x

private theorem d5GaussianDeckMean_comm (c:R) (T:LL→M→ₗ[R]M) (D:M→ₗ[R]M)
    (hD:∀ l x,T l (D x)=D (T l x)) (x:M) :
    d5GaussianDeckMean c T (D x)=D (d5GaussianDeckMean c T x) :=
  d5ThreeDeckMean_natural c _ _ _ _ _ _ D (hD _) (hD _) (hD _) x

private def d5GaussianDeckTripleMean (c:R) (T:LL→M→ₗ[R]M) :
    (M×M×M)→ₗ[R](M×M×M) :=
  d5TripleMap (d5GaussianDeckMean c T)

private theorem d5GaussianDeckTripleMean_idem (c:R) (hc:c+c=1) (T:LL→M→ₗ[R]M)
    (h0:∀ x,T 0 x=x) (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (hX:∀ j x,T (d5LatticeEvenX j) x=x) (hY:∀ j x,T (d5LatticeEvenY j) x=x) (x:M×M×M) :
    d5GaussianDeckTripleMean c T (d5GaussianDeckTripleMean c T x)=d5GaussianDeckTripleMean c T x := by
  simp [d5GaussianDeckTripleMean,d5TripleMap,d5GaussianDeckMean_idem c hc T h0 hadd hX hY]

private theorem d5GaussianDeckTripleMean_fixed_iff (c:R) (hc:c+c=1) (T:LL→M→ₗ[R]M)
    (h0:∀ x,T 0 x=x) (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (hX:∀ j x,T (d5LatticeEvenX j) x=x) (hY:∀ j x,T (d5LatticeEvenY j) x=x) (x:M×M×M) :
    d5GaussianDeckTripleMean c T x=x ↔
      (∀ l,T l x.1=x.1) ∧ (∀ l,T l x.2.1=x.2.1) ∧ (∀ l,T l x.2.2=x.2.2) := by
  change (d5GaussianDeckMean c T x.1,d5GaussianDeckMean c T x.2.1,d5GaussianDeckMean c T x.2.2)=x ↔ _
  rcases x with ⟨x,y,z⟩
  simp only [Prod.mk.injEq,d5GaussianDeckMean_fixed_iff c hc T h0 hadd hX hY]

private def d5GaussianDeckCohomH2 (c:R) (hc:c+c=1) (T:LL→M→ₗ[R]M)
    (h0:∀ x,T 0 x=x) (hadd:∀ l k x,T l (T k x)=T (l+k) x)
    (hX:∀ j x,T (d5LatticeEvenX j) x=x) (hY:∀ j x,T (d5LatticeEvenY j) x=x)
    (X Y Z:M→ₗ[R]M) (hs:∀ x,d5OpKoszul2 X Y Z (d5OpKoszul1 X Y Z x)=0)
    (hXT:∀ l x,T l (X x)=X (T l x)) (hYT:∀ l x,T l (Y x)=Y (T l x))
    (hZT:∀ l x,T l (Z x)=Z (T l x)) :=
  let P:=d5GaussianDeckMean c T
  let Q:=d5GaussianDeckTripleMean c T
  let hP:=d5GaussianDeckMean_idem c hc T h0 hadd hX hY
  let hQ:=d5GaussianDeckTripleMean_idem c hc T h0 hadd hX hY
  let hn:=d5OpKoszul_natural X Y Z X Y Z P
    (fun x=>(d5GaussianDeckMean_comm c T X hXT x).symm)
    (fun x=>(d5GaussianDeckMean_comm c T Y hYT x).symm)
    (fun x=>(d5GaussianDeckMean_comm c T Z hZT x).symm)
  d5FixedCohomEquiv (d5OpKoszul1 X Y Z) (d5OpKoszul2 X Y Z) hs Q Q P
    hQ hQ hP (fun x=>(hn.2.1 x).symm) (fun x=>(hn.2.2 x).symm)

end ActualFiniteDeckDescent


section ActualDeckCoefficientFormula

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

private theorem d5AxisCoeff_translate_x {d:ℤ} {f:ℝ×ℝ→ℂ} (ha:d5AxisAutomorphy d f)
    (n:ℤ) (a y:ℝ) :
    d5AxisCoeff (fun q=>f (q.1+a,q.2)) n y=d5AxisPhase n (-a)*d5AxisCoeff f n y := by
  let g:ℝ→ℂ:=fun x=>d5AxisPhase n x*f (x,y)
  have hg:Function.Periodic g 1:=by
    intro x
    simp only [g,d5AxisPhase_parameter_add,d5AxisPhase_one,mul_one,ha.1]
  unfold d5AxisCoeff
  calc
    _ = ∫ x:ℝ in 0..1,d5AxisPhase n (-a)*g (x+a) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only [g]
      rw [←mul_assoc,←d5AxisPhase_parameter_add]
      rw [show -a+(x+a)=x by ring]
    _ = d5AxisPhase n (-a)*(∫ x:ℝ in 0..1,g (x+a)) := by rw [intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right]
      congr 1
      change (∫ x:ℝ in 0+a..1+a,g x)=(∫ x:ℝ in 0..1,g x)
      simpa [add_comm] using hg.intervalIntegral_add_eq a 0

private theorem d5AxisCoeff_phase_shift (f:ℝ×ℝ→ℂ) (n k:ℤ) (y:ℝ) :
    d5AxisCoeff (fun q=>d5AxisPhase k q.1*f q) n y=d5AxisCoeff f (n+k) y := by
  unfold d5AxisCoeff
  apply intervalIntegral.integral_congr
  intro x hx
  change d5AxisPhase n x*(d5AxisPhase k x*f (x,y))=d5AxisPhase (n+k) x*f (x,y)
  rw [←mul_assoc,d5AxisPhase_add]

private theorem d5AxisCoeff_translate_xy {d:ℤ} {f:ℝ×ℝ→ℂ} (ha:d5AxisAutomorphy d f)
    (n k:ℤ) (a t y:ℝ) :
    d5AxisCoeff (fun q=>d5AxisPhase k q.1*f (q.1+a,q.2+t)) n y=
      d5AxisPhase (n+k) (-a)*d5AxisCoeff f (n+k) (y+t) := by
  rw [d5AxisCoeff_phase_shift]
  let F:ℝ×ℝ→ℂ:=fun q=>f (q.1+a,q.2)
  change d5AxisCoeff (fun q=>F (q.1,q.2+t)) (n+k) y=_
  have h:d5AxisCoeff (fun q=>F (q.1,q.2+t)) (n+k) y=d5AxisCoeff F (n+k) (y+t):=rfl
  rw [h,d5AxisCoeff_translate_x ha]

private theorem d5AxisPair_lattice (j:Fin 3) (z:PV) (l:d5CentralLattice) :
    d5AxisPair j (z+ppavZCoord l.val) =
      ((d5AxisPair j z).1+(ppavLatticeM l j:ℝ)/2,
       (d5AxisPair j z).2+(ppavLatticeS l j:ℝ)/2) := by
  change (d5RectX (z+ppavZCoord l.val) j,d5RectY (z+ppavZCoord l.val) j)=_
  exact Prod.ext (d5RectX_lattice z l j) (d5RectY_lattice z l j)

private theorem d5RectDeckPositiveCoeff (n:Fin 6) (l:d5CentralLattice)
    (F:PV×(ℝ×ℝ)→ℂ) (p:PV) (r:ℤ)
    (ha:d5AxisAutomorphy (d5RectDegree n) (fun q=>F (p,q))) :
    let j:=d5ProbeDir n
    let t:=r-(d5RectDegree n/2)*ppavLatticeS l j
    d5RectPositiveCoeff j (d5RectDeckTransform n l (d5RectAxisLift j F)) r p=
      d5RectDeckConstant n l*d5AxisPhase t (-(ppavLatticeM l j:ℝ)/2)*
        d5AxisCoeff (fun q=>F (p,q)) t ((ppavLatticeS l j:ℝ)/2) := by
  dsimp only
  let j:=d5ProbeDir n
  let m:=ppavLatticeM l j
  let s:=ppavLatticeS l j
  let k:=-(d5RectDegree n/2)*s
  have hF :
      (fun q:ℝ×ℝ=>d5RectDeckTransform n l (d5RectAxisLift j F) (p,d5AxisInsert j 0 q))=
      fun q=>d5RectDeckConstant n l*(d5AxisPhase k q.1*F (p,(q.1+(m:ℝ)/2,q.2+(s:ℝ)/2))) := by
    funext q
    simp only [d5RectDeckTransform,d5RectDeckScalar_phase,d5RectAxisLift,j,m,s,k]
    rw [d5AxisPair_lattice,d5AxisPair_insert]
    have hx:d5RectX (d5AxisInsert j 0 q) j=q.1:=congrArg Prod.fst (d5AxisPair_insert j 0 q)
    rw [hx]
    ring
  unfold d5RectPositiveCoeff
  rw [hF,d5AxisCoeff_const_mul,d5AxisCoeff_translate_xy ha]
  have ht:r+k=r-(d5RectDegree n/2)*s:=by unfold k;ring
  rw [ht]
  dsimp only [j,m,s]
  simp only [zero_add]
  ring

private theorem d5RectCharacter_lattice (j:Fin 3) (m:ℤ×ℤ) (z:PV) (l:d5CentralLattice) :
    d5RectCharacter j m (z+ppavZCoord l.val)=
      (d5AxisPhase (-m.1) ((ppavLatticeM l j:ℝ)/2)*
        d5AxisPhase (-m.2) ((ppavLatticeS l j:ℝ)/2))*d5RectCharacter j m z := by
  unfold d5RectCharacter
  rw [d5RectX_lattice,d5RectY_lattice,d5AxisPhase_parameter_add,d5AxisPhase_parameter_add]
  ring

private def d5DeckCharacterFactor (j:Fin 3) (m:ℤ×ℤ) (l:d5CentralLattice) : ℂ :=
  d5AxisPhase (-m.1) ((ppavLatticeM l j:ℝ)/2)*
    d5AxisPhase (-m.2) ((ppavLatticeS l j:ℝ)/2)

private theorem d5RectGermDeck_character (n:Fin 6) (l:d5CentralLattice)
    (j:Fin 3) (m:ℤ×ℤ) (p:PV) (g:d5BlockSection n p) :
    d5RectGermDeck n l p (d5RectGermCharacter (d5RectBlockDegree n) j m p g)=
      d5RectConstScalar p (d5DeckCharacterFactor j m l) •
        d5RectGermCharacter (d5RectBlockDegree n) j m p (d5RectGermDeck n l p g) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectDeckTransform n l (fun x=>d5RectCharacter j m x.2*f x.1 x.2) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5DeckCharacterFactor j m l*(d5RectCharacter j m z*
      d5RectDeckTransform n l (fun x=>f x.1 x.2) (q,z))):Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro q
  funext z
  simp only [d5RectDeckTransform,d5RectCharacter_lattice,d5DeckCharacterFactor]
  ring

end ActualDeckCoefficientFormula


section OriginalThetaBlockDescent

local notation "PV" => AbelianCover 3

private def d5RectPoincareInv (p:PV) (l:d5CentralLattice) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))

private def d5RectPoincareChar (p:PV) (l:d5CentralLattice) : ℂ :=
  Complex.exp (-2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))

private theorem d5RectPoincare_product (p:PV) (l:d5CentralLattice) :
    d5RectPoincareInv p l*d5RectPoincareChar p l=1 := by
  unfold d5RectPoincareInv d5RectPoincareChar
  rw [←Complex.exp_add,show 2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))+
    -2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))=0 by ring,Complex.exp_zero]

private theorem d5RectGauge_ne (n:Fin 6) (p z:PV) : d5RectGauge n p z≠0 := Complex.exp_ne_zero _

private theorem d5RectBlock1_scalar {n:Fin 6} (hd:d5RectDegree n=4) (l:d5CentralLattice) (z:PV) :
    ppavBlock1 (ppavPBaseEB n l) (d5BlockAlpha n) (z (d5ProbeDir n))
      (ppavLatticeS l (d5ProbeDir n))=Matrix.diagonal (fun _:Fin 1=>d5RectJ n l z) := by
  have hn:n=0∨n=3:=by
    by_contra h
    simp [d5RectDegree,h] at hd
  have h:d5BlockScale n=1:=by simp [d5BlockScale,hn]
  rw [d5Block1_diagonal]
  congr 1
  funext a
  rw [d5RectJ,h]
  congr 1
  ring

private theorem d5RectBlock2_scalar {n:Fin 6} (hd:d5RectDegree n=2) (l:d5CentralLattice) (z:PV) :
    ppavBlock2 (ppavPBaseEB n l) (z (d5ProbeDir n)) (ppavLatticeM l (d5ProbeDir n))
      (ppavLatticeS l (d5ProbeDir n))=
      d5RectJ n l z • (ppavDiagSign (ppavLatticeM l (d5ProbeDir n))*
        ppavPermParity (ppavLatticeS l (d5ProbeDir n))) := by
  have hn:¬(n=0∨n=3):=by
    intro h
    simp [d5RectDegree,h] at hd
  have hs:d5BlockScale n=1/2:=by simp [d5BlockScale,hn]
  have ha:d5BlockAlpha n=0:=by simp [d5BlockAlpha,show n≠3 from fun h=>hn (Or.inr h)]
  rw [ppavBlock2,d5RectJ,hs,ha]
  congr 2
  ring

private theorem d5RectBlock2_vecMul (m s:ℤ) (r:Fin 2→ℂ) :
    r ᵥ* (ppavDiagSign m*ppavPermParity s)=
      if s%2=0 then ![r 0,(-1:ℂ)^m*r 1] else ![(-1:ℂ)^m*r 1,r 0] := by
  rw [←Matrix.vecMul_vecMul,ppavPermParity]
  by_cases h:s%2=0
  · simp only [h,ite_true,Matrix.vecMul_one]
    funext a
    fin_cases a
    · change (r ᵥ* ppavDiagSign m) 0=r 0
      simp [ppavDiagSign,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    · change (r ᵥ* ppavDiagSign m) 1=(-1:ℂ)^m*r 1
      simp [ppavDiagSign,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_comm]
  · simp only [h,ite_false]
    funext a
    fin_cases a
    · change ((r ᵥ* ppavDiagSign m) ᵥ* !![(0:ℂ),1;1,0]) 0=(-1:ℂ)^m*r 1
      simp [ppavDiagSign,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_comm]
    · change ((r ᵥ* ppavDiagSign m) ᵥ* !![(0:ℂ),1;1,0]) 1=r 0
      simp [ppavDiagSign,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

/-- Conjugation of the original rank-one block, without replacing
the Appell--Humbert cocycle by a model. -/
private theorem d5RectBlock1_conjugate {n:Fin 6} (hd:d5RectDegree n=4)
    (p z:PV) (l:d5CentralLattice) (f:PV→Fin 1→ℂ) :
    d5RectGauge n p z*d5RectPoincareInv p l*
      ((f (z+ppavZCoord l.val) ᵥ* ppavBlock1 (ppavPBaseEB n l) (d5BlockAlpha n)
        (z (d5ProbeDir n)) (ppavLatticeS l (d5ProbeDir n))) 0)=
      d5RectDeckScalar n l z*(d5RectGauge n p (z+ppavZCoord l.val)*f (z+ppavZCoord l.val) 0) := by
  rw [d5RectBlock1_scalar hd,Matrix.vecMul_diagonal]
  calc
    _ = (d5RectGauge n p z*d5RectPoincareInv p l*d5RectJ n l z)*f (z+ppavZCoord l.val) 0:=by ring
    _ = _ := by rw [d5RectPoincareInv,d5RectDeckScalar_formula];ring

/-- The two-dimensional original blocks have exactly the scalar
deck multiplier and the sign/permutation row action, not a
fictitious pair of independent invariant characters. -/
private theorem d5RectBlock2_conjugate {n:Fin 6} (hd:d5RectDegree n=2)
    (p z:PV) (l:d5CentralLattice) (f:PV→Fin 2→ℂ) :
    (fun a=>d5RectGauge n p z*d5RectPoincareInv p l*
      ((f (z+ppavZCoord l.val) ᵥ* ppavBlock2 (ppavPBaseEB n l) (z (d5ProbeDir n))
        (ppavLatticeM l (d5ProbeDir n)) (ppavLatticeS l (d5ProbeDir n))) a))=
      if ppavLatticeS l (d5ProbeDir n)%2=0 then
        ![d5RectDeckScalar n l z*(d5RectGauge n p (z+ppavZCoord l.val)*f (z+ppavZCoord l.val) 0),
          (-1:ℂ)^(ppavLatticeM l (d5ProbeDir n))*
            (d5RectDeckScalar n l z*(d5RectGauge n p (z+ppavZCoord l.val)*f (z+ppavZCoord l.val) 1))]
      else
        ![(-1:ℂ)^(ppavLatticeM l (d5ProbeDir n))*
            (d5RectDeckScalar n l z*(d5RectGauge n p (z+ppavZCoord l.val)*f (z+ppavZCoord l.val) 1)),
          d5RectDeckScalar n l z*(d5RectGauge n p (z+ppavZCoord l.val)*f (z+ppavZCoord l.val) 0)] := by
  rw [d5RectBlock2_scalar hd,Matrix.vecMul_smul,d5RectBlock2_vecMul]
  have hG:=d5RectDeckScalar_formula n p z l
  change d5RectGauge n p z*d5RectPoincareInv p l*d5RectJ n l z=_ at hG
  let J:=d5RectJ n l z
  let G:=d5RectGauge n p z
  let G' :=d5RectGauge n p (z+ppavZCoord l.val)
  let Q:=d5RectDeckScalar n l z
  let a₀:=f (z+ppavZCoord l.val) 0
  let a₁:=f (z+ppavZCoord l.val) 1
  let m:=(-1:ℂ)^(ppavLatticeM l (d5ProbeDir n))
  by_cases h:ppavLatticeS l (d5ProbeDir n)%2=0
  · simp only [h,ite_true,Pi.smul_apply,smul_eq_mul]
    funext a
    fin_cases a
    · change G*d5RectPoincareInv p l*(J*a₀)=Q*(G'*a₀)
      rw [←mul_assoc,hG];ring
    · change G*d5RectPoincareInv p l*(J*(m*a₁))=m*(Q*(G'*a₁))
      rw [←mul_assoc,hG];ring
  · simp only [h,ite_false,Pi.smul_apply,smul_eq_mul]
    funext a
    fin_cases a
    · change G*d5RectPoincareInv p l*(J*(m*a₁))=m*(Q*(G'*a₁))
      rw [←mul_assoc,hG];ring
    · change G*d5RectPoincareInv p l*(J*a₀)=Q*(G'*a₀)
      rw [←mul_assoc,hG];ring

private theorem d5CentralDualRow_raw (p:PV) (f:PV→PPAVBlockIdx10→ℂ) :
    d5CentralDualRow p (fun z=>f z ∘ ppavBlock10Equiv.symm) ↔
      ∀ l:d5CentralLattice,∀ z,f (z+ppavZCoord l.val) ᵥ* ppavJE10Raw l z=
        d5RectPoincareChar p l • f z := by
  constructor
  · intro h l z
    funext a
    have h₀:= congrFun (h l z) (ppavBlock10Equiv a)
    rw [Matrix.vecMul,dotProduct,←ppavBlock10Equiv.sum_comp] at h₀
    simpa only [Function.comp_apply,ppavJE10,Matrix.reindex_apply,Matrix.submatrix_apply,
      Equiv.symm_apply_apply,Matrix.vecMul,dotProduct,Pi.smul_apply,d5RectPoincareChar] using h₀
  · intro h l z
    funext a
    have h₀:=congrFun (h l z) (ppavBlock10Equiv.symm a)
    rw [Matrix.vecMul,dotProduct,←ppavBlock10Equiv.sum_comp]
    simpa only [Function.comp_apply,ppavJE10,Matrix.reindex_apply,Matrix.submatrix_apply,
      Equiv.symm_apply_apply,Matrix.vecMul,dotProduct,Pi.smul_apply,d5RectPoincareChar] using h₀

end OriginalThetaBlockDescent


section GenuineFlatNodeGaugeOperator

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ
local notation "d₀" => (fun _:Fin 3=>(0:ℤ))

private def d5RectXLinear (j:Fin 3) : PV→L[ℝ]ℂ :=
  Complex.ofRealCLM.comp (d5RectXCLM j)

private theorem d5RectXLinear_apply (j:Fin 3) (z:PV) :
    d5RectXLinear j z=(d5RectX z j:ℂ) := by simp [d5RectXLinear,d5RectXCLM_apply]

private theorem d5RectXLinear_r (i j:Fin 3) :
    d5RectXLinear i (Pi.single j (1:ℂ))=if i=j then 1/2 else 0 := by
  rw [d5RectXLinear_apply]
  by_cases h:i=j <;> simp [d5RectX,h]

private theorem d5RectXLinear_i (i j:Fin 3) :
    d5RectXLinear i (Pi.single j Complex.I)=0 := by
  rw [d5RectXLinear_apply]
  by_cases h:i=j <;> simp [d5RectX,h]

private def d5NodeExponentLin (r:Fin 6) (p:PV) : PV→L[ℝ]ℂ :=
  (4*(Real.pi:ℂ)*Complex.I) •
    ∑ j:Fin 3,((p j-((d5NodePointB r j).re:ℂ)) • d5RectYLinear j+
      ((d5NodePointB r j).im:ℂ) • d5RectXLinear j)

private theorem d5FlatNodeGauge_as_exp (r:Fin 6) (p:PV) :
    d5FlatNodeGauge r p=(fun z=>Complex.exp (d5NodeExponentLin r p z)) := by
  funext z
  unfold d5FlatNodeGauge d5NodeExponentLin
  congr 1
  simp only [_root_.sum_apply,_root_.smul_apply,_root_.add_apply,
    smul_eq_mul,d5RectYLinear_apply,d5RectXLinear_apply,d5RectX,d5RectY]
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem d5FlatNodeGauge_smooth (r:Fin 6) (p:PV) :
    ContDiff ℝ ∞ (d5FlatNodeGauge r p) := by
  rw [d5FlatNodeGauge_as_exp]
  exact (d5NodeExponentLin r p).contDiff.cexp

private theorem d5FlatNodeGauge_D (r:Fin 6) (p z:PV) (j:Fin 3) :
    d5RectD j (d5FlatNodeGauge r p) z=
      4*(Real.pi:ℂ)*Complex.I*(p j-d5NodePointB r j)*d5FlatNodeGauge r p z := by
  rw [d5FlatNodeGauge_as_exp]
  let L:=d5NodeExponentLin r p
  change d5RectD j (fun w=>Complex.exp (L w)) z=
    4*(Real.pi:ℂ)*Complex.I*(p j-d5NodePointB r j)*Complex.exp (L z)
  unfold d5RectD
  rw [(L.hasFDerivAt.cexp).fderiv]
  have hY:L (Pi.single j Complex.I)=
      4*(Real.pi:ℂ)*Complex.I*((p j-((d5NodePointB r j).re:ℂ))/2):=by
    unfold L d5NodeExponentLin
    simp only [_root_.sum_apply,_root_.smul_apply,_root_.add_apply,smul_eq_mul,
      d5RectYLinear_i,d5RectXLinear_i,mul_zero,add_zero]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [div_eq_mul_inv]
    · intro i hi hij; simp [hij]
    · simp
  have hX:L (Pi.single j (1:ℂ))=
      4*(Real.pi:ℂ)*Complex.I*(((d5NodePointB r j).im:ℂ)/2):=by
    unfold L d5NodeExponentLin
    simp only [_root_.sum_apply,_root_.smul_apply,_root_.add_apply,smul_eq_mul,
      d5RectYLinear_r,d5RectXLinear_r,mul_zero,zero_add]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [div_eq_mul_inv]
    · intro i hi hij; simp [hij]
    · simp
  simp only [_root_.smul_apply,smul_eq_mul,hX,hY]
  have he:p j-d5NodePointB r j=p j-(((d5NodePointB r j).re:ℂ)+((d5NodePointB r j).im:ℂ)*Complex.I):=by
    rw [Complex.re_add_im]
  rw [he]
  ring

private def d5NodeFlatWeight (r:Fin 6) (j:Fin 3) (p:PV) : ℂ :=
  -4*(Real.pi:ℂ)*Complex.I*(p j-d5NodePointB r j)

private theorem d5NodeFlatWeight_smooth (r:Fin 6) (j:Fin 3) :
    d5CoeffSmooth Set.univ (d5NodeFlatWeight r j) := by
  unfold d5CoeffSmooth d5NodeFlatWeight
  let h:PV→L[ℂ]ℂ:=ContinuousLinearMap.proj (R:=ℂ) j
  exact ⟨contDiff_const.mul ((h.restrictScalars ℝ).contDiff.sub contDiff_const) |>.contDiffOn,
    ((differentiable_const _).mul (h.differentiable.sub (differentiable_const _))).differentiableOn⟩

/-- The six flat rows give the actual three-component flat complex
with an affine dual parameter. -/
private theorem d5FlatNodeGauge_conjugates (r:Fin 6) (p z:PV) (j:Fin 3)
    {f:PV→ℂ} (hf:DifferentiableAt ℝ f z) :
    d5RectD j (fun w=>d5FlatNodeGauge r p w*f w) z+
        d5NodeFlatWeight r j p*(d5FlatNodeGauge r p z*f z)=
      d5FlatNodeGauge r p z*d5RectD j f z := by
  rw [d5RectD_mul j ((d5FlatNodeGauge_smooth r p).differentiable (by simp) z) hf,
    d5FlatNodeGauge_D,d5NodeFlatWeight]
  ring

private theorem d5FlatNodeGauge_nonzero (r:Fin 6) (p z:PV) : d5FlatNodeGauge r p z≠0 :=
  Complex.exp_ne_zero _

private theorem d5FlatNodeGauge_periodic_iff (r:Fin 6) (p:PV) (f:PV→ℂ) :
    (∀ l:d5CentralLattice,∀ z,d5FlatNodeGauge r p (z+ppavZCoord l.val)*f (z+ppavZCoord l.val)=
      d5FlatNodeGauge r p z*f z) ↔
    ∀ l:d5CentralLattice,∀ z,f (z+ppavZCoord l.val)=
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))+
        2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l)*f z := by
  constructor
  · intro h l z
    apply mul_left_cancel₀ (d5FlatNodeGauge_nonzero r p (z+ppavZCoord l.val))
    rw [h,←mul_assoc,d5FlatNodeGauge_factor]
  · intro h l z
    rw [h,←mul_assoc,d5FlatNodeGauge_factor]

end GenuineFlatNodeGaugeOperator


section ActualThetaCohomologyDescent

local notation "PV" => AbelianCover 3

private def d5BlockWeight (n:Fin 6) (j:Fin 3) (p:PV) : ℂ :=
  -4*(Real.pi:ℂ)*Complex.I*d5RectGaugeWeight n p j

private theorem d5BlockWeight_smooth (n:Fin 6) (j:Fin 3) :
    d5CoeffSmooth Set.univ (d5BlockWeight n j) := by
  let h:PV→L[ℂ]ℂ:=ContinuousLinearMap.proj (R:=ℂ) j
  unfold d5BlockWeight d5RectGaugeWeight
  let c:ℂ:=-(d5RectBaseReal n j:ℂ)+if j=d5ProbeDir n then d5BlockScale n*d5BlockAlpha n else 0
  have he:(fun p:PV=>-4*(Real.pi:ℂ)*Complex.I*
      (p j-(d5RectBaseReal n j:ℂ)+if j=d5ProbeDir n then d5BlockScale n*d5BlockAlpha n else 0))=
      fun p=>-4*(Real.pi:ℂ)*Complex.I*(h p+c):=by
    funext p
    change _ = -4*(Real.pi:ℂ)*Complex.I*(p j+c)
    unfold c
    ring
  rw [he]
  exact ⟨(contDiff_const.mul ((h.restrictScalars ℝ).contDiff.add contDiff_const)).contDiffOn,
    ((differentiable_const _).mul (h.differentiable.add (differentiable_const _))).differentiableOn⟩

private theorem d5BlockRepresentative_D (n:Fin 6) (p z:PV) (j:Fin 3)
    {f:PV→Fin 10→ℂ} (a:Fin 10) (hn:d5BlockLabel a=n)
    (hf:DifferentiableAt ℝ (fun w=>f w a) z) :
    d5RectFamilyD (d5RectBlockDegree n) (d5BlockWeight n) j
      (fun x=>d5RectGauge n x.1 x.2*f x.2 a) (p,z)=
      d5RectGauge n p z*d5RectD j (fun w=>f w a) z := by
  have h:=d5RectRepresentative_D p f a z hf j
  dsimp only at h
  simp only [d5RectRepresentative,hn] at h
  unfold d5RectFamilyD d5BlockWeight d5RectBlockDegree
  dsimp only
  by_cases hj:j=d5ProbeDir n <;> simp only [hj,ite_true,ite_false,Int.cast_zero] at h ⊢ <;>
    convert h using 1 <;> ring

private def d5BlockGermD (n:Fin 6) (p:PV) (j:Fin 3) :
    d5BlockSection n p→ₗ[d5CoeffGerm p]d5BlockSection n p :=
  d5RectGermD (d5RectBlockDegree n) (d5BlockWeight n) j p Set.univ isOpen_univ (Set.mem_univ _)
    (d5BlockWeight_smooth n j)

private theorem d5BlockGermD_comm (n:Fin 6) (p:PV) (j k:Fin 3) (hjk:j≠k)
    (g:d5BlockSection n p) :
    d5BlockGermD n p j (d5BlockGermD n p k g)=d5BlockGermD n p k (d5BlockGermD n p j g) :=
  d5RectGermD_comm (d5RectBlockDegree n) (d5BlockWeight n) j k hjk p _ isOpen_univ (Set.mem_univ _)
    (d5BlockWeight_smooth n) g

private theorem d5BlockGermD_deck (n:Fin 6) (p:PV) (j:Fin 3) (l:d5CentralLattice)
    (g:d5BlockSection n p) :
    d5RectGermDeck n l p (d5BlockGermD n p j g)=d5BlockGermD n p j (d5RectGermDeck n l p g) :=
  (d5RectGermDeck_comm n l (d5BlockWeight n) j p _ isOpen_univ (Set.mem_univ _)
    (d5BlockWeight_smooth n j) g).symm

private def d5PairMap {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
    (D:M→ₗ[R]M) : (M×M)→ₗ[R](M×M) where
  toFun x:=(D x.1,D x.2)
  map_add' x y:=by simp
  map_smul' a x:=by simp

private def d5BlockPairD (n:Fin 6) (p:PV) (j:Fin 3) :
    (d5BlockSection n p×d5BlockSection n p)→ₗ[d5CoeffGerm p](d5BlockSection n p×d5BlockSection n p) :=
  d5PairMap (d5BlockGermD n p j)

private theorem d5BlockPairD_comm (n:Fin 6) (p:PV) (j k:Fin 3) (hjk:j≠k)
    (g:d5BlockSection n p×d5BlockSection n p) :
    d5BlockPairD n p j (d5BlockPairD n p k g)=d5BlockPairD n p k (d5BlockPairD n p j g) :=
  Prod.ext (d5BlockGermD_comm n p j k hjk g.1) (d5BlockGermD_comm n p j k hjk g.2)

private theorem d5BlockPairD_deck (n:Fin 6) (p:PV) (j:Fin 3) (l:d5CentralLattice)
    (g:d5BlockSection n p×d5BlockSection n p) :
    d5RectPairDeck n l p (d5BlockPairD n p j g)=d5BlockPairD n p j (d5RectPairDeck n l p g) := by
  by_cases h:ppavLatticeS l (d5ProbeDir n)%2=0 <;>
    simp [d5RectPairDeck,d5BlockPairD,d5PairMap,h,map_smul,d5BlockGermD_deck]

private def d5RectHalfScalar (p:PV) : d5CoeffGerm p := d5RectConstScalar p (1/2)

private theorem d5RectHalfScalar_add (p:PV) : d5RectHalfScalar p+d5RectHalfScalar p=1 := by
  unfold d5RectHalfScalar
  rw [←d5RectConstScalar_add,show (1:ℂ)/2+1/2=1 by norm_num,d5RectConstScalar_one]

/-- On the real rank-one theta block, the actual H² of the original
lattice periodic sections is the fixed H² of the rectangular cover,
via the invariant subcomplex of the three vertical derivatives. -/
private def d5Block1CohomH2 {n:Fin 6} (hd:d5RectDegree n=4) (p:PV) :=
  d5GaussianDeckCohomH2 (d5RectHalfScalar p) (d5RectHalfScalar_add p)
    (fun l=>d5RectGermDeck n l p) (d5RectGermDeck_zero n p)
    (fun l k=>d5RectGermDeck_add_degree4 hd l k p)
    (fun j=>d5RectGermDeck_evenX n j p) (fun j=>d5RectGermDeck_evenY n j p)
    (d5BlockGermD n p 0) (d5BlockGermD n p 1) (d5BlockGermD n p 2)
    (d5OpKoszul_sq _ _ _ (d5BlockGermD_comm n p 0 1 (by decide))
      (d5BlockGermD_comm n p 0 2 (by decide)) (d5BlockGermD_comm n p 1 2 (by decide))).2
    (d5BlockGermD_deck n p 0) (d5BlockGermD_deck n p 1) (d5BlockGermD_deck n p 2)

/-- The original rank-two block uses the genuine sign-swapped deck
invariants, not two scalar H² modules treated as invariant. -/
private def d5Block2CohomH2 {n:Fin 6} (hd:d5RectDegree n=2) (p:PV) :=
  d5GaussianDeckCohomH2 (d5RectHalfScalar p) (d5RectHalfScalar_add p)
    (fun l=>d5RectPairDeck n l p) (d5RectPairDeck_zero n p)
    (fun l k=>d5RectPairDeck_add hd l k p)
    (fun j=>d5RectPairDeck_evenX n j p) (fun j=>d5RectPairDeck_evenY n j p)
    (d5BlockPairD n p 0) (d5BlockPairD n p 1) (d5BlockPairD n p 2)
    (d5OpKoszul_sq _ _ _ (d5BlockPairD_comm n p 0 1 (by decide))
      (d5BlockPairD_comm n p 0 2 (by decide)) (d5BlockPairD_comm n p 1 2 (by decide))).2
    (d5BlockPairD_deck n p 0) (d5BlockPairD_deck n p 1) (d5BlockPairD_deck n p 2)

end ActualThetaCohomologyDescent


section ActualFlatRowDeckDescent

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ
local notation "d₀" => (fun _:Fin 3=>(0:ℤ))

private def d5FlatDeckTranslate (l:d5CentralLattice) (f:RF) (x:PV×PV) : ℂ :=
  f (x.1,x.2+ppavZCoord l.val)

private theorem d5FlatDeckTranslate_cr {U:Set PV} (hU:IsOpen U) (l:d5CentralLattice)
    {f:RF} (hf:d5CRSmooth (U×ˢ(Set.univ:Set PV)) f) :
    d5CRSmooth (U×ˢ(Set.univ:Set PV)) (d5FlatDeckTranslate l f) := by
  let a:=ppavZCoord l.val
  let T:PV×PV→PV×PV:=fun x=>(x.1,x.2+a)
  have hT:ContDiff ℝ ∞ T:=contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  apply d5CR_of_fibers (hU.prod isOpen_univ)
    (hf.1.comp hT.contDiffOn (fun x hx=>⟨hx.1,Set.mem_univ _⟩))
  intro x hx
  change DifferentiableAt ℂ (fun p:PV=>f (p,x.2+a)) x.1
  exact d5CR_parameter_differentiable (hU.prod isOpen_univ) hf (w:=x.2+a) ⟨hx.1,Set.mem_univ _⟩

private theorem d5FlatDeckTranslate_periods (l:d5CentralLattice) {f:PV→ℂ}
    (hf:d5RectPeriods d₀ f) :
    d5RectPeriods d₀ (fun z=>f (z+ppavZCoord l.val)) := by
  let a:=ppavZCoord l.val
  constructor
  · intro j z
    change f (z+Pi.single j (2:ℂ)+a)=f (z+a)
    rw [show z+Pi.single j (2:ℂ)+a=(z+a)+Pi.single j (2:ℂ) by abel,hf.1]
  · intro j z
    change f (z+Pi.single j (2*Complex.I)+a)=d5AxisPhase 0 (d5RectX z j)*f (z+a)
    rw [show z+Pi.single j (2*Complex.I)+a=(z+a)+Pi.single j (2*Complex.I) by abel,hf.2]
    simp [d5AxisPhase]

private abbrev d5FlatSection (p:PV) := ↥(d5RectSectionGerm d₀ p)

private def d5FlatGermDeck (p:PV) (l:d5CentralLattice) :
    d5FlatSection p→ₗ[d5CoeffGerm p]d5FlatSection p :=
  d5RectGermLinear d₀ p (d5FlatDeckTranslate l)
    (fun f g q h z=>h _) Set.univ isOpen_univ (Set.mem_univ _)
    (by
      intro U hU _ f hf
      exact ⟨d5FlatDeckTranslate_cr hU l hf.1,fun q hq=>d5FlatDeckTranslate_periods l (hf.2 q hq)⟩)
    (by intro U hU hs f g hf hg x hx; rfl) (by intro U hU hs a ha f hf x hx; rfl)

private theorem d5FlatGermDeck_add (p:PV) (l k:d5CentralLattice) (g:d5FlatSection p) :
    d5FlatGermDeck p l (d5FlatGermDeck p k g)=d5FlatGermDeck p (l+k) g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>f q (z+ppavZCoord l.val+ppavZCoord k.val)):Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>f q (z+ppavZCoord (l+k).val)):Germ (𝓝 p) (PV→ℂ))
  simp_rw [d5RectLatticeShift_add,add_assoc]

private theorem d5FlatGermDeck_zero (p:PV) (g:d5FlatSection p) :
    d5FlatGermDeck p 0 g=g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>f q (z+ppavZCoord (0:d5CentralLattice).val)):Germ (𝓝 p) (PV→ℂ))=
    (f:Germ (𝓝 p) (PV→ℂ))
  simp

private theorem d5FlatGermDeck_evenX (p:PV) (j:Fin 3) (g:d5FlatSection p) :
    d5FlatGermDeck p (d5LatticeEvenX j) g=g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>f q (z+ppavZCoord (d5LatticeEvenX j).val)):Germ (𝓝 p) (PV→ℂ))=
    (f:Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  rw [d5LatticeEvenX_shift]
  exact (hf.2 q hq).1 j z

private theorem d5FlatGermDeck_evenY (p:PV) (j:Fin 3) (g:d5FlatSection p) :
    d5FlatGermDeck p (d5LatticeEvenY j) g=g := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>f q (z+ppavZCoord (d5LatticeEvenY j).val)):Germ (𝓝 p) (PV→ℂ))=
    (f:Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  rw [d5LatticeEvenY_shift]
  have he:= (hf.2 q hq).2 j z
  simpa [d5AxisPhase] using he

private theorem d5FlatDeckTranslate_D (l:d5CentralLattice) (b:Fin 3→PV→ℂ) (j:Fin 3)
    {f:RF} {q z:PV} (hf:DifferentiableAt ℝ (fun z=>f (q,z)) (z+ppavZCoord l.val)) :
    d5RectFamilyD d₀ b j (d5FlatDeckTranslate l f) (q,z)=
      d5FlatDeckTranslate l (d5RectFamilyD d₀ b j f) (q,z) := by
  simp only [d5RectFamilyD,d5FlatDeckTranslate,Int.cast_zero,mul_zero,zero_mul,zero_add]
  rw [←d5RectD_translate j (fun z=>f (q,z)) z _ hf]

private theorem d5FlatGermDeck_comm (p:PV) (l:d5CentralLattice) (b:Fin 3→PV→ℂ) (j:Fin 3)
    (U₀:Set PV) (hU₀:IsOpen U₀) (hp₀:p∈U₀) (hb:d5CoeffSmooth U₀ (b j)) (g:d5FlatSection p) :
    let D:=d5RectGermD d₀ b j p U₀ hU₀ hp₀ hb
    D (d5FlatGermDeck p l g)=d5FlatGermDeck p l (D g) := by
  dsimp only
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectFamilyD d₀ b j (d5FlatDeckTranslate l (fun x=>f x.1 x.2)) (q,z)):
      Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5FlatDeckTranslate l (d5RectFamilyD d₀ b j (fun x=>f x.1 x.2)) (q,z)):
      Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hp] with q hq
  funext z
  exact d5FlatDeckTranslate_D l b j ((d5CR_slice_smooth hf.1 hq).differentiable (by simp) _)

private theorem d5FlatGermDeck_character (p:PV) (l:d5CentralLattice)
    (j:Fin 3) (m:ℤ×ℤ) (g:d5FlatSection p) :
    d5FlatGermDeck p l (d5RectGermCharacter d₀ j m p g)=
      d5RectConstScalar p (d5DeckCharacterFactor j m l) •
        d5RectGermCharacter d₀ j m p (d5FlatGermDeck p l g) := by
  obtain ⟨g,hg⟩:=g
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=hg
  apply Subtype.ext
  change ((fun q z=>d5RectCharacter j m (z+ppavZCoord l.val)*f q (z+ppavZCoord l.val)):
      Germ (𝓝 p) (PV→ℂ))=
    ((fun q z=>d5DeckCharacterFactor j m l*(d5RectCharacter j m z*f q (z+ppavZCoord l.val))):
      Germ (𝓝 p) (PV→ℂ))
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro q
  funext z
  change d5RectCharacter j m (z+ppavZCoord l.val)*f q (z+ppavZCoord l.val)=
    d5DeckCharacterFactor j m l*(d5RectCharacter j m z*f q (z+ppavZCoord l.val))
  rw [d5RectCharacter_lattice,d5DeckCharacterFactor]
  ring

private theorem d5FlatGermDeck_const (p:PV) (l:d5CentralLattice) (a:d5CoeffGerm p) :
    d5FlatGermDeck p l (d5RectConst p a)=d5RectConst p a := by
  obtain ⟨a,ha⟩:=a
  obtain ⟨f,rfl,U,hU,hp,hf⟩:=ha
  apply Subtype.ext
  rfl

end ActualFlatRowDeckDescent


end
end TruthMines.Results.WeakSemiregularityObstruction

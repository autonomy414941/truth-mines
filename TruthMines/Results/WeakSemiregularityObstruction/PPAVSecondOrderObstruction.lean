module

public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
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
    simpa only [M,LinearMap.toMatrix'_apply] using hi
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
    rw [hh.deriv,p,L.deriv_weierstrassP,d5Weierstrass_deriv_half L ha2]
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
    <;> ring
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
    simp only [f,hm,hp, mul_comm (p (z+a)-e)]
    rw [or_comm (a := z+a ∈ L.lattice)]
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
    convert hh using 1 <;> simp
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
    convert d5Square_re_notMem (x := x+1/2) (by linarith) (by linarith) 0 using 1 <;> simp [a]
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
    have hh0 : p z * p (z+a) = 0 := by simpa [he,p,a] using hh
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
    convert d5Square_re_notMem (x := y+1/2) (by linarith [hy.1]) (by linarith [hy.2]) 0 using 1 <;> simp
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
  simp only [d5CrossDisp,dif_pos h]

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
    apply Subtype.ext
    rw [d5CrossDisp_val _ _ _ _ hy.1 hy.2,d5CrossDisp_val _ _ _ _ hi hj]
    change f y-k y = f x-k x
    rw [h]
    abel
  let w := ppavChartLift hg i (ppavTorusSlice hg x)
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
  change (ppavMatrixToCLM4
    (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter (le_refl 3) j)
      (d5CrossDisp hg i j x) (ppavChartLift hg i (ppavTorusSlice hg y)))
      (Pi.single b 1)) a = d5CrossTransition hg i j y a b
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
    rw [dif_pos h]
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
    have h := congrArg Matrix.det (htw w hw)
    rw [Matrix.det_mul,Matrix.det_smul,Fintype.card_fin,
      hMdet α β w hw.1,hMdet β γ w ⟨hw.1.2,hw.2⟩,hMdet α γ w ⟨hw.1.1,hw.2⟩,
      mul_one,one_mul] at h
    exact h.symm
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
    exact smul_left_cancel₀ hNon (heq.trans (one_smul ℂ _).symm)
  have ht1 := ppavFourthRoot_eq_one_of_preconnected (htriples α β γ) twist htwCont htwPow hx' htwOne y hy
  exact (htw y hy).trans (by rw [ht1,one_smul])

end CechUntwisting



section GoodBalls

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Submodule ℤ V) [DiscreteTopology L]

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
      linarith [hr i₀]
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
  rw [ppavFiberInclusion_of_mem d5BaseZero.property]
  congr 1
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
  change ppavTotalHomeomorphProd 3 ((ppavAnalyticTotalSpace 3).ι 0 x) ∈ _ ↔ _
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


end
end TruthMines.Results.WeakSemiregularityObstruction

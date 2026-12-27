module

public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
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
  ext v j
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
  change (f (t y)).2 i = (f.continuousLinearMapAt ℂ (b y)
    (φ y (e.symmL ℂ y v))) i
  unfold t
  rw [hsFrame y hy₁]
  exact (congrFun (f.continuousLinearMapAt_apply_of_mem ℂ hy₂ _) i).symm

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
  exact (d5FrameInverse_entry b φ e f hy₁ hy₂ i j).symm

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
  letI := hWt
  letI := hWf
  letI := hWa
  letI := hWm
  letI := hWfb
  letI := hWvb
  letI := hWsm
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
        (fun z => (e β).coordChangeL ℂ (e α) z) y := contMDiffAt_coordChangeL hβ ha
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
    simpa only [d5FrameInverse,LinearMap.toMatrix'_apply,frames] using hs
  · intro α β x hx
    have ha : b x ∈ (e α).baseSet := (hmem α (b x)).1 hx.1
    have hβ : b x ∈ (e β).baseSet := (hmem β (b x)).1 hx.2
    rw [one_smul,show (T.ι 0 x : Y) = (b x).val by rfl,hΦ]
    unfold M frames
    rw [Matrix.toLin'_toMatrix']
    ext v
    change (φ x).symm ((e β).symmL ℂ (b x) v) =
      (φ x).symm ((e α).symmL ℂ (b x) ((e β).coordChangeL ℂ (e α) (b x) v))
    congr 1
    rw [(e β).coordChangeL_apply (e α) ⟨hβ,ha⟩,(e α).symmL_apply ha,
      (e α).symm_apply_apply_mk ha,(e β).symmL_apply hβ]

end
end TruthMines.Results.WeakSemiregularityObstruction

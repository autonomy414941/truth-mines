module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveMaterialCauchy
import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanRoughForms
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coercive material factorization of the genuine mixed principal part

Recover the displacement from flux and velocity using the augmented stiffness
inverse. The resulting phase law is a triangular congruence of this inverse and
the inertia, so no smallness assumption on the mixed coefficient is introduced.
-/
set_option autoImplicit false
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped Topology
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

section Inverse
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem equiv_of_lower (A : X →L[ℝ] X) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c*‖x‖^2 ≤ inner ℝ (A x) x) :
    ∃ e : X ≃L[ℝ] X, e.toContinuousLinearMap = A := by
  let a := (innerSL ℝ).comp A
  have ha : IsCoercive a := by
    refine ⟨c,hc,fun x => ?_⟩
    change c*‖x‖*‖x‖ ≤ inner ℝ (A x) x
    simpa only [pow_two,mul_assoc] using h x
  let e := ha.continuousLinearEquivOfBilin
  refine ⟨e, ?_⟩
  ext x
  apply ext_inner_right ℝ
  intro y
  exact ha.continuousLinearEquivOfBilin_apply x y

theorem inverse_material (A : ℝ → X →L[ℝ] X) {s t c : ℝ} (st : s < t)
    (hc : 0 < c) (cA : ContDiff ℝ 1 A)
    (low : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (A r x) x)
    (sym : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (A r x) y = inner ℝ (A r y) x) :
    ∃ F : ℝ → X →L[ℝ] X, ContDiff ℝ 1 F ∧
      (∀ r ∈ Icc s t, ∀ x, F r (A r x) = x ∧ A r (F r x) = x) ∧
      (∀ r ∈ Icc s t, ∀ x y, inner ℝ (F r x) y = inner ℝ (F r y) x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc s t, ∀ x, δ*‖x‖^2 ≤ inner ℝ (F r x) x := by
  let G := fun r => (A r).inverse
  have dif : ContDiffOn ℝ 1 G (Icc s t) := by
    intro r hr
    obtain ⟨e,he⟩ := equiv_of_lower (A r) hc (low r hr)
    have hI : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (A r) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact (hI.comp r cA.contDiffAt).contDiffWithinAt
  obtain ⟨F,cF,hF,_⟩ := EuclideanWave.Rough.exists_c1_extension_Icc st dif
  have inv (r) (hr : r ∈ Icc s t) (x : X) : F r (A r x) = x ∧ A r (F r x) = x := by
    obtain ⟨e,he⟩ := equiv_of_lower (A r) hc (low r hr)
    rw [hF hr, show G r = e.symm.toContinuousLinearMap by simp [G,←he,ContinuousLinearMap.inverse_equiv], ←he]
    exact ⟨e.symm_apply_apply _,e.apply_symm_apply _⟩
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ r ∈ Icc s t, ‖A r‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn cA.continuous.continuousOn
  let K := max C 1
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨F,cF,inv,?_,c/K^2,div_pos hc (sq_pos_of_pos hk),?_⟩
  · intro r hr x y
    calc
      _ = inner ℝ (F r x) (A r (F r y)) := by rw [(inv r hr y).2]
      _ = inner ℝ (A r (F r y)) (F r x) := real_inner_comm _ _
      _ = inner ℝ (A r (F r x)) (F r y) := sym r hr _ _
      _ = inner ℝ (F r y) x := by rw [(inv r hr x).2]; exact real_inner_comm _ _
  · intro r hr x
    let v := F r x
    have hnorm : ‖x‖ ≤ K*‖v‖ := by
      calc
        _ = ‖A r v‖ := congrArg norm (inv r hr x).2.symm
        _ ≤ ‖A r‖ * ‖v‖ := (A r).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hC r hr).trans (le_max_left _ _)) (norm_nonneg _)
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk.le (norm_nonneg _))).2 hnorm
    rw [mul_pow] at hs
    have w : ‖x‖^2/K^2 ≤ ‖v‖^2 := (div_le_iff₀ (sq_pos_of_pos hk)).2 (by simpa only [mul_comm (‖v‖^2)] using hs)
    calc
      _ = c*(‖x‖^2/K^2) := by ring
      _ ≤ c*‖v‖^2 := mul_le_mul_of_nonneg_left w hc.le
      _ ≤ inner ℝ (A r v) v := low r hr v
      _ = _ := by rw [(inv r hr x).2]; exact real_inner_comm _ _


end Inverse

set_option backward.isDefEq.respectTransparency false
variable {V H X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

def packMap (p : X →L[ℝ] V) (q : X →L[ℝ] H) : X →L[ℝ] Phase V H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp (p.prod q)

omit [CompleteSpace V] [CompleteSpace H] in
theorem pack_c1 {p : ℝ → X →L[ℝ] V} {q : ℝ → X →L[ℝ] H}
    (cp : ContDiff ℝ 1 p) (cq : ContDiff ℝ 1 q) : ContDiff ℝ 1 (fun r => packMap (p r) (q r)) := by
  let l := (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap
  let i := l.comp (ContinuousLinearMap.inl ℝ V H)
  let j := l.comp (ContinuousLinearMap.inr ℝ V H)
  have eq (r : ℝ) : packMap (p r) (q r) = i.comp (p r) + j.comp (q r) := by
    ext x
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
    change (p r x,q r x) = (p r x,0)+(0,q r x)
    simp
  simp_rw [funext eq]
  exact (contDiff_const.clm_comp cp).add (contDiff_const.clm_comp cq)

def shear (C : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  packMap (WithLp.fstL 2 ℝ V H + C.adjoint.comp (WithLp.sndL 2 ℝ V H)) (WithLp.sndL 2 ℝ V H)

def unshear (C : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  packMap (WithLp.fstL 2 ℝ V H - C.adjoint.comp (WithLp.sndL 2 ℝ V H)) (WithLp.sndL 2 ℝ V H)

theorem unshear_shear (C : V →L[ℝ] H) (z : Phase V H) : unshear C (shear C z) = z := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  change (z.ofLp.1 + C.adjoint z.ofLp.2 - C.adjoint z.ofLp.2, z.ofLp.2) = z.ofLp
  rw [add_sub_cancel_right]

private theorem adjoint_c1 {C : ℝ → V →L[ℝ] H} (cC : ContDiff ℝ 1 C) :
    ContDiff ℝ 1 (fun r => (C r).adjoint) := by
  let e : (V →L[ℝ] H) ≃ₗᵢ[ℝ] (H →L[ℝ] V) := ContinuousLinearMap.adjoint
  exact e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp cC

theorem unshear_c1 {C : ℝ → V →L[ℝ] H} (cC : ContDiff ℝ 1 C) :
    ContDiff ℝ 1 (fun r => unshear (C r)) :=
  pack_c1 (contDiff_const.sub ((adjoint_c1 cC).clm_comp contDiff_const)) contDiff_const

def recover (F : V →L[ℝ] V) (C : V →L[ℝ] H) : Phase V H →L[ℝ] V :=
  F.comp (WithLp.fstL 2 ℝ V H + C.adjoint.comp (WithLp.sndL 2 ℝ V H))

private theorem recover_c1 {F : ℝ → V →L[ℝ] V} {C : ℝ → V →L[ℝ] H}
    (cF : ContDiff ℝ 1 F) (cC : ContDiff ℝ 1 C) : ContDiff ℝ 1 (fun r => recover (F r) (C r)) :=
  cF.clm_comp (contDiff_const.add ((adjoint_c1 cC).clm_comp contDiff_const))

def material (F : V →L[ℝ] V) (M : H →L[ℝ] H) (C : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  packMap (recover F C) (C.comp (recover F C) + M.comp (WithLp.sndL 2 ℝ V H))

theorem material_c1 {F : ℝ → V →L[ℝ] V} {M : ℝ → H →L[ℝ] H} {C : ℝ → V →L[ℝ] H}
    (cF : ContDiff ℝ 1 F) (cM : ContDiff ℝ 1 M) (cC : ContDiff ℝ 1 C) :
    ContDiff ℝ 1 (fun r => material (F r) (M r) (C r)) := by
  have cu : ContDiff ℝ 1 (fun r => recover (F r) (C r)) :=
    recover_c1 cF cC
  exact pack_c1 cu ((cC.clm_comp cu).add (cM.clm_comp contDiff_const))

theorem material_pair (F : V →L[ℝ] V) (M : H →L[ℝ] H) (C : V →L[ℝ] H) (x y : Phase V H) :
    inner ℝ (material F M C x) y =
      inner ℝ (F (shear C x).ofLp.1) (shear C y).ofLp.1 + inner ℝ (M x.ofLp.2) y.ofLp.2 := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (recover F C x) y.ofLp.1 + inner ℝ (C (recover F C x) + M x.ofLp.2) y.ofLp.2 =
    inner ℝ (recover F C x) (y.ofLp.1 + C.adjoint y.ofLp.2) + inner ℝ (M x.ofLp.2) y.ofLp.2
  rw [inner_add_left,inner_add_right,C.adjoint_inner_right]; ring

theorem material_symm (F : V →L[ℝ] V) (M : H →L[ℝ] H) (C : V →L[ℝ] H)
    (hF : ∀ x y, inner ℝ (F x) y = inner ℝ (F y) x)
    (hM : ∀ x y, inner ℝ (M x) y = inner ℝ (M y) x) (x y : Phase V H) :
    inner ℝ (material F M C x) y = inner ℝ (material F M C y) x := by
  rw [material_pair, material_pair, hF (shear C x).ofLp.1 (shear C y).ofLp.1, hM x.ofLp.2 y.ofLp.2]

theorem material_uniform_lower (F : ℝ → V →L[ℝ] V) (M : ℝ → H →L[ℝ] H) (C : ℝ → V →L[ℝ] H)
    {s t a b : ℝ} (cC : ContDiff ℝ 1 C) (ha : 0 < a) (hb : 0 < b)
    (hF : ∀ r ∈ Icc s t, ∀ x, a*‖x‖^2 ≤ inner ℝ (F r x) x)
    (hM : ∀ r ∈ Icc s t, ∀ w, b*‖w‖^2 ≤ inner ℝ (M r w) w) :
    ∃ c : ℝ, 0<c ∧ ∀ r ∈ Icc s t, ∀ x : Phase V H,
      c*‖x‖^2 ≤ inner ℝ (material (F r) (M r) (C r) x) x := by
  let : NormedAddCommGroup (Phase V H →L[ℝ] Phase V H) := ContinuousLinearMap.toNormedAddCommGroup
  have cU : Continuous (fun r => unshear (C r)) := (unshear_c1 cC).continuous
  have cn : Continuous (fun r => ‖unshear (C r)‖) := cU.norm
  obtain ⟨r₀,_,hmax⟩ := (isCompact_uIcc (a := s) (b := t)).exists_isMaxOn nonempty_uIcc cn.continuousOn
  let U := ‖unshear (C r₀)‖
  have hU (r : ℝ) (hr : r ∈ Icc s t) : ‖unshear (C r)‖ ≤ U := hmax (Icc_subset_uIcc hr)
  let K := max U 1
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  refine ⟨δ/K^2, div_pos hδ (sq_pos_of_pos hk),?_⟩
  intro r hr x
  let z := shear (C r) x
  have bound : ‖x‖ ≤ K * ‖z‖ := by
    calc
      _ = ‖unshear (C r) z‖ := by rw [unshear_shear]
      _ ≤ ‖unshear (C r)‖*‖z‖ := (unshear (C r)).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hU r hr).trans (le_max_left _ _)) (norm_nonneg _)
  have bs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk.le (norm_nonneg _))).2 bound
  rw [mul_pow] at bs
  have ratio : ‖x‖^2/K^2 ≤ ‖z‖^2 :=
    (div_le_iff₀ (sq_pos_of_pos hk)).2 (by simpa only [mul_comm (‖z‖^2)] using bs)
  calc
    _ = δ*(‖x‖^2/K^2) := by ring
    _ ≤ δ*‖z‖^2 := mul_le_mul_of_nonneg_left ratio hδ.le
    _ = δ*‖z.ofLp.1‖^2 + δ*‖z.ofLp.2‖^2 := by rw [WithLp.prod_norm_sq_eq_of_L2,mul_add]; rfl
    _ ≤ inner ℝ (F r z.ofLp.1) z.ofLp.1 + inner ℝ (M r z.ofLp.2) z.ofLp.2 :=
      add_le_add ((mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg _)).trans (hF r hr _))
        ((mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg _)).trans (hM r hr _))
    _ = _ := (material_pair _ _ _ x x).symm


/-- The canonical velocity/flux coordinates used in the time L² material equation. -/
def encode (A : V →L[ℝ] V) (C : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  packMap (A.comp (WithLp.fstL 2 ℝ V H) - C.adjoint.comp (WithLp.sndL 2 ℝ V H)) (WithLp.sndL 2 ℝ V H)

def decode (F : V →L[ℝ] V) (C : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  packMap (recover F C) (WithLp.sndL 2 ℝ V H)

def incoming (M : H →L[ℝ] H) (C : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  packMap (WithLp.fstL 2 ℝ V H)
    (C.comp (WithLp.fstL 2 ℝ V H) + M.comp (WithLp.sndL 2 ℝ V H))

def compensate (J : V →L[ℝ] H) (F : V →L[ℝ] V) (C : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  packMap 0 (J.comp (recover F C))

theorem material_encode (A F : V →L[ℝ] V) (M : H →L[ℝ] H) (C : V →L[ℝ] H)
    (inv : ∀ u, F (A u)=u) (x : Phase V H) :
    material F M C (encode A C x)=incoming M C x := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  change (F (A x.ofLp.1-C.adjoint x.ofLp.2+C.adjoint x.ofLp.2),
    C (F (A x.ofLp.1-C.adjoint x.ofLp.2+C.adjoint x.ofLp.2))+M x.ofLp.2) =
      (x.ofLp.1,C x.ofLp.1+M x.ofLp.2)
  simp only [sub_add_cancel,inv]

theorem encode_decode (A F : V →L[ℝ] V) (C : V →L[ℝ] H)
    (inv : ∀ u, A (F u)=u) (x : Phase V H) : encode A C (decode F C x)=x := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  change (A (F (x.ofLp.1+C.adjoint x.ofLp.2))-C.adjoint x.ofLp.2,x.ofLp.2)=x.ofLp
  rw [inv,add_sub_cancel_right]

theorem decode_encode (A F : V →L[ℝ] V) (C : V →L[ℝ] H)
    (inv : ∀ u, F (A u)=u) (x : Phase V H) : decode F C (encode A C x)=x := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  change (F (A x.ofLp.1-C.adjoint x.ofLp.2+C.adjoint x.ofLp.2),x.ofLp.2)=x.ofLp
  rw [sub_add_cancel,inv]

omit [CompleteSpace V] [CompleteSpace H] in
theorem incoming_injective (M : H →L[ℝ] H) (im : Function.Injective M) (C : V →L[ℝ] H) :
    Function.Injective (incoming M C) := by
  intro x y eq
  have e := congrArg (fun q : Phase V H => q.ofLp.1) eq
  change x.ofLp.1=y.ofLp.1 at e
  have e₂ := congrArg (fun q : Phase V H => q.ofLp.2) eq
  change C x.ofLp.1+M x.ofLp.2=C y.ofLp.1+M y.ofLp.2 at e₂
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  rw [e] at e₂
  exact Prod.ext e (im (add_left_cancel e₂))

theorem physical_diagonal (A F : V →L[ℝ] V) (M : H →L[ℝ] H) (C : V →L[ℝ] H)
    (inv : ∀ u, F (A u)=u) (x : Phase V H) :
    inner ℝ (material F M C (encode A C x)) (encode A C x) =
      inner ℝ (A x.ofLp.1) x.ofLp.1 + inner ℝ (M x.ofLp.2) x.ofLp.2 := by
  rw [material_encode _ _ _ _ inv,WithLp.prod_inner_apply]
  change inner ℝ x.ofLp.1 (A x.ofLp.1-C.adjoint x.ofLp.2)+inner ℝ (C x.ofLp.1+M x.ofLp.2) x.ofLp.2=_
  rw [inner_sub_right,inner_add_left,C.adjoint_inner_right,real_inner_comm x.ofLp.1 (A x.ofLp.1)]
  ring


theorem encode_c1 {A : ℝ → V →L[ℝ] V} {C : ℝ → V →L[ℝ] H}
    (cA : ContDiff ℝ 1 A) (cC : ContDiff ℝ 1 C) : ContDiff ℝ 1 (fun r => encode (A r) (C r)) :=
  pack_c1 ((cA.clm_comp contDiff_const).sub ((adjoint_c1 cC).clm_comp contDiff_const)) contDiff_const

theorem decode_c1 {F : ℝ → V →L[ℝ] V} {C : ℝ → V →L[ℝ] H}
    (cF : ContDiff ℝ 1 F) (cC : ContDiff ℝ 1 C) : ContDiff ℝ 1 (fun r => decode (F r) (C r)) :=
  pack_c1 (recover_c1 cF cC) contDiff_const

theorem compensate_c1 (J : V →L[ℝ] H) {F : ℝ → V →L[ℝ] V} {C : ℝ → V →L[ℝ] H}
    (cF : ContDiff ℝ 1 F) (cC : ContDiff ℝ 1 C) :
    ContDiff ℝ 1 (fun r => compensate J (F r) (C r)) :=
  pack_c1 contDiff_const (contDiff_const.clm_comp (recover_c1 cF cC))

/-- Differentiate the material law at a *fixed physical displacement and velocity*,
never the unknown trajectory. This identifies the sign of the physical shift work. -/
theorem physical_material_derivative (A F : ℝ→V→L[ℝ]V) (M : ℝ→H→L[ℝ]H) (C : ℝ→V→L[ℝ]H)
    (cA : ContDiff ℝ 1 A) (cF : ContDiff ℝ 1 F) (cM : ContDiff ℝ 1 M) (cC : ContDiff ℝ 1 C)
    {s t r : ℝ} (hr : r∈Ioo s t) (inv : ∀ q∈Icc s t, ∀ u, F q (A q u)=u)
    (sf : ∀ u v, inner ℝ (F r u) v=inner ℝ (F r v) u)
    (sm : ∀ u v, inner ℝ (M r u) v=inner ℝ (M r v) u) (x : Phase V H) :
    let Z := encode (A r) (C r) x
    inner ℝ (deriv (fun q => material (F q) (M q) (C q)) r Z) Z =
      -inner ℝ (deriv A r x.ofLp.1) x.ofLp.1 + 2*inner ℝ (deriv C r x.ofLp.1) x.ofLp.2 +
        inner ℝ (deriv M r x.ofLp.2) x.ofLp.2 := by
  let u := x.ofLp.1
  let w := x.ofLp.2
  let P := (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap
  let Z := fun q => encode (A q) (C q) x
  let B := fun q => material (F q) (M q) (C q)
  let Y := fun q => incoming (M q) (C q) x
  let dz := P (deriv A r u-(deriv C r).adjoint w,0)
  let dy := P (0,deriv C r u+deriv M r w)
  have dA := (contDiff_one_iff_deriv.mp cA).1 r
  have dC := (contDiff_one_iff_deriv.mp cC).1 r
  have dM := (contDiff_one_iff_deriv.mp cM).1 r
  let adj : (V→L[ℝ]H) ≃ₗᵢ[ℝ] (H→L[ℝ]V) := ContinuousLinearMap.adjoint
  have adjD : HasDerivAt (fun q => (C q).adjoint) (deriv C r).adjoint r :=
    adj.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r dC.hasDerivAt
  have z' : HasDerivAt Z dz r := by
    have d₁ : HasDerivAt (fun q => A q u-(C q).adjoint w) (deriv A r u-(deriv C r).adjoint w) r := by
      simpa only [map_zero,add_zero] using (dA.hasDerivAt.clm_apply (hasDerivAt_const r u)).fun_sub
        (adjD.clm_apply (hasDerivAt_const r w))
    exact P.hasFDerivAt.comp_hasDerivAt r (d₁.prodMk (hasDerivAt_const r w))
  have y' : HasDerivAt Y dy r := by
    have d₂ : HasDerivAt (fun q => C q u+M q w) (deriv C r u+deriv M r w) r := by
      simpa only [map_zero,add_zero] using (dC.hasDerivAt.clm_apply (hasDerivAt_const r u)).fun_add
        (dM.hasDerivAt.clm_apply (hasDerivAt_const r w))
    exact P.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r u).prodMk d₂)
  have loc : (fun q => B q (Z q)) =ᶠ[𝓝 r] Y := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
    exact material_encode _ _ _ _ (inv q (Ioo_subset_Icc_self hq)) x
  have b' : HasDerivAt B (deriv B r) r := ((contDiff_one_iff_deriv.mp (material_c1 cF cM cC)).1 r).hasDerivAt
  have idn := (b'.clm_apply z').unique (y'.congr_of_eventuallyEq loc)
  have sym := material_symm (F r) (M r) (C r) sf sm dz (Z r)
  have bx : B r (Z r)=Y r := material_encode _ _ _ _ (inv r (Ioo_subset_Icc_self hr)) x
  have inn := congrArg (fun p : Phase V H => inner ℝ p (Z r)) idn
  change inner ℝ (deriv B r (Z r)+B r dz) (Z r)=inner ℝ dy (Z r) at inn
  rw [inner_add_left,sym,bx] at inn
  have lp : inner ℝ (Y r) dz=inner ℝ u (deriv A r u-(deriv C r).adjoint w) := by
    rw [WithLp.prod_inner_apply]; change inner ℝ u (deriv A r u-(deriv C r).adjoint w)+inner ℝ (C r u+M r w) (0:H)=_; simp
  have rp : inner ℝ dy (Z r)=inner ℝ (deriv C r u+deriv M r w) w := by
    rw [WithLp.prod_inner_apply]; change inner ℝ (0:V) (A r u-(C r).adjoint w)+inner ℝ (deriv C r u+deriv M r w) w=_; simp
  rw [lp,rp,inner_sub_right,inner_add_left,(deriv C r).adjoint_inner_right,real_inner_comm (deriv A r u) u] at inn
  change inner ℝ (deriv B r (Z r)) (Z r)=_
  linarith only [inn]

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

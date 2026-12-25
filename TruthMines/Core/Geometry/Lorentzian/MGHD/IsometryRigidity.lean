module

public import TruthMines.Core.Geometry.Lorentzian.AffineGermRigidity
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Tactic.Linarith

/-!
# Intrinsic Lorentzian isometry germ rigidity and vacuum invariance

In arbitrary finite dimension, a smooth local isometry between
Lorentzian manifolds preserves their unique Levi-Civita connections
and Ricci tensors. Consequently:
1. A Lorentzian manifold covered by open sets each locally isometric to
   a vacuum manifold is itself vacuum (`isVacuum_of_open_cover`).
2. Two smooth local isometries agreeing in value and differential at one
   point agree on a neighborhood (`localIsometry_agrees_of_first_jet`),
   reusing `AffineGerm.affine_maps_agree_of_first_jet`, and hence
   throughout any connected open overlap
   (`localIsometry_agrees_on_preconnected`).
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter
open scoped ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section

variable {E M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "I₀" => 𝓘(ℝ, E)

/-- Pushforward of a tangent vector field along a partial homeomorphism `e`. -/
def pushField (e : OpenPartialHomeomorph M N) (Y : PseudoRiemannianMetric.TangentField I₀ M)
    (q : N) : TangentSpace I₀ q :=
  mfderiv I₀ I₀ e (e.symm q) (Y (e.symm q))

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
theorem pushField_apply_source {e : OpenPartialHomeomorph M N}
    (Y : PseudoRiemannianMetric.TangentField I₀ M)
    {x : M} (hx : x ∈ e.source) :
    pushField e Y (e x) = mfderiv I₀ I₀ e x (Y x) := by
  have h : ∀ y : M, y = x → mfderiv I₀ I₀ e y (Y y) = mfderiv I₀ I₀ e x (Y x) := by
    rintro _ rfl; rfl
  exact h (e.symm (e x)) (e.left_inv hx)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem pushField_mdiffAt
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    {Y : PseudoRiemannianMetric.TangentField I₀ M} {p : M} (hp : p ∈ e.source)
    (hY : MDiffAt (T% Y) p) :
    MDiffAt (T% (pushField e Y)) (e p) := by
  have ht : e p ∈ e.target := e.map_source hp
  have hs_symm : ContMDiffAt I₀ I₀ ∞ (e.symm : N → M) (e p) :=
    iso.2.1.contMDiffAt (e.open_target.mem_nhds ht)
  have hYp : MDiffAt (T% Y) (e.symm (e p)) := by simpa [e.left_inv hp] using hY
  have hcomp : MDiffAt (fun q => TotalSpace.mk' E (e.symm q) (Y (e.symm q))) (e p) :=
    hYp.comp (e p) (hs_symm.mdifferentiableAt (by simp))
  have htmap : MDifferentiableAt (I₀).tangent (I₀).tangent (tangentMap I₀ I₀ (e : M → N))
      ⟨e.symm (e p), Y (e.symm (e p))⟩ :=
    ((iso.1.contMDiffAt (e.open_source.mem_nhds (by simpa [e.left_inv hp] using hp))).contMDiffAt_tangentMap
      (by simp) : ContMDiffAt (I₀).tangent (I₀).tangent ∞ (tangentMap I₀ I₀ (e : M → N)) _).mdifferentiableAt (by simp)
  have hres := htmap.comp (e p) hcomp
  have heq : (T% (pushField e Y)) =ᶠ[𝓝 (e p)]
      (fun q => tangentMap I₀ I₀ (e : M → N) ⟨e.symm q, Y (e.symm q)⟩) := by
    filter_upwards [e.open_target.mem_nhds ht] with q hq
    exact TotalSpace.ext (e.right_inv hq).symm HEq.rfl
  exact hres.congr_of_eventuallyEq heq

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem pushField_contMDiffOn
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    {Y : PseudoRiemannianMetric.TangentField I₀ M} {U : Set M}
    (hU : IsOpen U) (hsub : U ⊆ e.source) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[e '' U] ∞ (T% (pushField e Y)) := by
  intro q hq
  obtain ⟨p, hpU, rfl⟩ := hq
  have hp : p ∈ e.source := hsub hpU
  have ht : e p ∈ e.target := e.map_source hp
  have hs_symm : ContMDiffAt I₀ I₀ ∞ (e.symm : N → M) (e p) :=
    iso.2.1.contMDiffAt (e.open_target.mem_nhds ht)
  have hYp : ContMDiffAt I₀ (I₀).tangent ∞ (T% Y) (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact (hY p hpU).contMDiffAt (hU.mem_nhds hpU)
  have hcomp : ContMDiffAt I₀ (I₀).tangent ∞
      (fun r => TotalSpace.mk' E (e.symm r) (Y (e.symm r))) (e p) :=
    hYp.comp (e p) hs_symm
  have htmap : ContMDiffAt (I₀).tangent (I₀).tangent ∞ (tangentMap I₀ I₀ (e : M → N))
      ⟨e.symm (e p), Y (e.symm (e p))⟩ :=
    (iso.1.contMDiffAt (e.open_source.mem_nhds (by simpa [e.left_inv hp] using hp))).contMDiffAt_tangentMap
      (by simp)
  have hres := htmap.comp (e p) hcomp
  have heq : (T% (pushField e Y)) =ᶠ[𝓝 (e p)]
      (fun r => tangentMap I₀ I₀ (e : M → N) ⟨e.symm r, Y (e.symm r)⟩) := by
    filter_upwards [e.open_target.mem_nhds ht] with r hr
    exact TotalSpace.ext (e.right_inv hr).symm HEq.rfl
  exact (hres.congr_of_eventuallyEq heq).contMDiffWithinAt



/-- A smooth local isometry preserves the unique Levi-Civita connection
on differentiable vector fields (arbitrary finite dimension). -/
theorem localIsometry_preserves_connection
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (DM : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (DN : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hGM : G.toPseudoRiemannianMetric.Compatible DM) (htM : DM.torsion = 0)
    (hHN : H.toPseudoRiemannianMetric.Compatible DN) (htN : DN.torsion = 0)
    {p : M} (hp : p ∈ e.source) (Y : PseudoRiemannianMetric.TangentField I₀ M)
    (hY : MDiffAt (T% Y) p) (v : TangentSpace I₀ p) :
    mfderiv I₀ I₀ e p (DM Y p v) =
      DN (pushField e Y) (e p) (mfderiv I₀ I₀ e p v) := by
  have hd : e.MDifferentiable I₀ I₀ :=
    ⟨iso.1.mdifferentiableOn (by simp), iso.2.1.mdifferentiableOn (by simp)⟩
  have hrate (A B C : PseudoRiemannianMetric.TangentField I₀ M)
      (hB : MDiffAt (T% B) p) (hC : MDiffAt (T% C) p) :
      H.toPseudoRiemannianMetric.metricRate (pushField e A) (pushField e B) (pushField e C) (e p) =
        G.toPseudoRiemannianMetric.metricRate A B C p := by
    have hcomp_eq :
        H.toPseudoRiemannianMetric.pairField (pushField e B) (pushField e C) ∘ (e : M → N) =ᶠ[𝓝 p]
          G.toPseudoRiemannianMetric.pairField B C := by
      filter_upwards [e.open_source.mem_nhds hp] with x hx
      change H.form (e x) (pushField e B (e x)) (pushField e C (e x)) = G.form x (B x) (C x)
      rw [pushField_apply_source B hx,
          pushField_apply_source C hx]
      exact iso.2.2 x hx (B x) (C x)
    have hpB := pushField_mdiffAt iso hp hB
    have hpC := pushField_mdiffAt iso hp hC
    have hmp := H.toPseudoRiemannianMetric.pairField_mdifferentiableAt _ _ (e p) hpB hpC
    have hmeq : mfderiv I₀ 𝓘(ℝ, ℝ)
        (H.toPseudoRiemannianMetric.pairField (pushField e B) (pushField e C) ∘ (e : M → N)) p =
        tangentSpaceCast 𝓘(ℝ, ℝ) (G.toPseudoRiemannianMetric.pairField B C p)
          ((H.toPseudoRiemannianMetric.pairField (pushField e B) (pushField e C) ∘ (e : M → N)) p) ∘L
          mfderiv I₀ 𝓘(ℝ, ℝ) (G.toPseudoRiemannianMetric.pairField B C) p :=
      hcomp_eq.mfderiv_eq
    unfold PseudoRiemannianMetric.metricRate
    rw [pushField_apply_source A hp,
        ← mfderiv_comp_apply p hmp (hd.mdifferentiableAt hp) (A p), hmeq]
    have hpt : (H.toPseudoRiemannianMetric.pairField (pushField e B) (pushField e C) ∘ (e : M → N)) p =
        G.toPseudoRiemannianMetric.pairField B C p := hcomp_eq.self_of_nhds
    simp [tangentSpaceCast]

  have hlie (A B : PseudoRiemannianMetric.TangentField I₀ M)
      (hA : MDiffAt (T% A) p) (hB : MDiffAt (T% B) p) :
      VectorField.mlieBracket I₀ (pushField e A) (pushField e B) (e p) =
        mfderiv I₀ I₀ e p (VectorField.mlieBracket I₀ A B p) := by
    let : IsManifold I₀ (minSmoothness ℝ 2) M := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₀ 2 M)
    let : IsManifold I₀ (minSmoothness ℝ 2) N := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₀ 2 N)
    have hnat := VectorField.mpullback_mlieBracketWithin (I := I₀) (I' := I₀)
      (n := minSmoothness ℝ 2) (f := (e : M → N)) (s := univ) (t := univ)
      (V := pushField e A) (W := pushField e B)
      (pushField_mdiffAt iso hp hA).mdifferentiableWithinAt
      (pushField_mdiffAt iso hp hB).mdifferentiableWithinAt
      uniqueMDiffOn_univ
      ((iso.1.contMDiffAt (e.open_source.mem_nhds hp)).of_le (by simp))
      (mem_univ p) le_rfl (by simp)
    have hpull_eq (F : PseudoRiemannianMetric.TangentField I₀ M) :
        VectorField.mpullback I₀ I₀ (e : M → N) (pushField e F) =ᶠ[𝓝 p] F := by
      filter_upwards [e.open_source.mem_nhds hp] with x hx
      change (mfderiv I₀ I₀ e x).inverse (pushField e F (e x)) = F x
      rw [pushField_apply_source F hx]
      have hinv : (mfderiv I₀ I₀ e x).IsInvertible := ⟨hd.mfderiv hx, rfl⟩
      exact hinv.inverse_apply_self (F x)
    have hmb := (hpull_eq A).mlieBracket_vectorField_eq (hpull_eq B) (I := I₀)
    have heq : VectorField.mlieBracket I₀ A B p =
        (mfderiv I₀ I₀ e p).inverse
          (VectorField.mlieBracket I₀ (pushField e A) (pushField e B) (e p)) := by
      rw [VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_univ] at hnat
      exact hmb.symm.trans hnat.symm
    rw [heq]
    have hinvp : (mfderiv I₀ I₀ e p).IsInvertible := ⟨hd.mfderiv hp, rfl⟩
    exact (hinvp.self_apply_inverse _).symm
  apply H.toPseudoRiemannianMetric.eq_of_form_eq
  intro w
  let X := FiberBundle.extend E v
  let Z := FiberBundle.extend E ((mfderiv I₀ I₀ e p).inverse w)
  have hX : MDiffAt (T% X) p := FiberBundle.mdifferentiableAt_extend I₀ E v
  have hZ : MDiffAt (T% Z) p := FiberBundle.mdifferentiableAt_extend I₀ E _
  have hXp : pushField e X (e p) = mfderiv I₀ I₀ e p v := by
    rw [pushField_apply_source X hp]; simp [X]
  have hZp : pushField e Z (e p) = w := by
    rw [pushField_apply_source Z hp]
    simp only [Z, FiberBundle.extend_apply_self]
    have hinvp : (mfderiv I₀ I₀ e p).IsInvertible := ⟨hd.mfderiv hp, rfl⟩
    exact hinvp.self_apply_inverse w
  have kM := G.toPseudoRiemannianMetric.koszul DM hGM htM p X Y Z hX hY hZ
  have kN := H.toPseudoRiemannianMetric.koszul DN hHN htN (e p)
    (pushField e X) (pushField e Y) (pushField e Z)
    (pushField_mdiffAt iso hp hX) (pushField_mdiffAt iso hp hY) (pushField_mdiffAt iso hp hZ)
  rw [hrate X Y Z hY hZ, hrate Y Z X hZ hX, hrate Z X Y hX hY,
      hlie Y Z hY hZ, hlie X Z hX hZ, hlie X Y hX hY,
      hXp, hZp, pushField_apply_source Y hp,
      iso.2.2 p hp _ _, iso.2.2 p hp _ _] at kN
  have hLHS : 2 * H.form (e p) (mfderiv I₀ I₀ e p (DM Y p v)) w =
      2 * G.form p (DM Y p (X p)) (Z p) := by
    rw [← hZp, pushField_apply_source Z hp, iso.2.2 p hp]
    simp [X]
  have hsame1 : H.form (e p) (mfderiv I₀ I₀ e p (VectorField.mlieBracket I₀ Y Z p))
      (mfderiv I₀ I₀ e p v) = G.form p (VectorField.mlieBracket I₀ Y Z p) (X p) := by
    rw [iso.2.2 p hp]; simp [X]
  have hsame2 : H.form (e p) (mfderiv I₀ I₀ e p (VectorField.mlieBracket I₀ X Z p))
      (pushField e Y (e p)) = G.form p (VectorField.mlieBracket I₀ X Z p) (Y p) := by
    rw [pushField_apply_source Y hp, iso.2.2 p hp]
  have hsame3 : H.form (e p) (mfderiv I₀ I₀ e p (VectorField.mlieBracket I₀ X Y p)) w =
      G.form p (VectorField.mlieBracket I₀ X Y p) (Z p) := by
    rw [← hZp, pushField_apply_source Z hp, iso.2.2 p hp]
  have hXp0 : X p = v := FiberBundle.extend_apply_self E v
  rw [hXp0] at kM hsame1 hLHS
  linarith

/-- A smooth local isometry preserves the intrinsic curvature tensor. -/
theorem localIsometry_preserves_curvature
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (DM : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (DN : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hGM : G.toPseudoRiemannianMetric.Compatible DM) (htM : DM.torsion = 0)
    (hsM : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ DM.toFun U)
    (hHN : H.toPseudoRiemannianMetric.Compatible DN) (htN : DN.torsion = 0)
    (hsN : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ DN.toFun U)
    {p : M} (hp : p ∈ e.source) (u v w : TangentSpace I₀ p) :
    CurvatureOperator.curvatureTensor DN hsN htN (e p)
      (mfderiv I₀ I₀ e p u) (mfderiv I₀ I₀ e p v) (mfderiv I₀ I₀ e p w) =
    mfderiv I₀ I₀ e p (CurvatureOperator.curvatureTensor DM hsM htM p u v w) := by
  have hd : e.MDifferentiable I₀ I₀ :=
    ⟨iso.1.mdifferentiableOn (by simp), iso.2.1.mdifferentiableOn (by simp)⟩
  obtain ⟨A, oA, hpA, hX, hY, hZ⟩ :
      ∃ A : Set M, IsOpen A ∧ p ∈ A ∧ CMDiff[A] ∞ (T% (FiberBundle.extend E u)) ∧
        CMDiff[A] ∞ (T% (FiberBundle.extend E v)) ∧ CMDiff[A] ∞ (T% (FiberBundle.extend E w)) := by
    have hev (t : TangentSpace I₀ p) :
        ∀ᶠ q in 𝓝 p, ContMDiffAt I₀ (I₀).tangent ∞ (fun z => TotalSpace.mk' E z (FiberBundle.extend E t z)) q := by
      obtain ⟨s, hs, hσ⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I₀ E t
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hs)] with q hq
      exact (hσ q (interior_subset hq)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq)
    obtain ⟨A, hsub, oA, hpA⟩ := mem_nhds_iff.mp ((hev u).and ((hev v).and (hev w)))
    exact ⟨A, oA, hpA, fun _ hq => (hsub hq).1.contMDiffWithinAt,
      fun _ hq => (hsub hq).2.1.contMDiffWithinAt, fun _ hq => (hsub hq).2.2.contMDiffWithinAt⟩
  let U := A ∩ e.source
  have oU : IsOpen U := oA.inter e.open_source
  have hpU : p ∈ U := ⟨hpA, hp⟩
  let X := FiberBundle.extend E u
  let Y := FiberBundle.extend E v
  let Z := FiberBundle.extend E w
  have hXe : CMDiff[U] ∞ (T% X) := hX.mono inter_subset_left
  have hYe : CMDiff[U] ∞ (T% Y) := hY.mono inter_subset_left
  have hZe : CMDiff[U] ∞ (T% Z) := hZ.mono inter_subset_left
  have oeU : IsOpen (e '' U) := e.isOpen_image_of_subset_source oU inter_subset_right
  have hpeU : e p ∈ e '' U := ⟨p, hpU, rfl⟩
  have hcurvM := CurvatureOperator.curvatureTensor_apply DM hsM htM oU hpU X Y Z hXe hYe hZe
  have hcurvN := CurvatureOperator.curvatureTensor_apply DN hsN htN oeU hpeU
    (pushField e X) (pushField e Y) (pushField e Z)
    (pushField_contMDiffOn iso oU inter_subset_right hXe)
    (pushField_contMDiffOn iso oU inter_subset_right hYe)
    (pushField_contMDiffOn iso oU inter_subset_right hZe)
  have hpush_at (F : PseudoRiemannianMetric.TangentField I₀ M) :
      pushField e F (e p) = mfderiv I₀ I₀ e p (F p) :=
    pushField_apply_source F hp
  rw [show X p = u by simp [X], show Y p = v by simp [Y], show Z p = w by simp [Z]] at hcurvM
  rw [hpush_at X, hpush_at Y, hpush_at Z,
      show X p = u by simp [X], show Y p = v by simp [Y], show Z p = w by simp [Z]] at hcurvN
  have hcov_eq (F₁ F₂ : PseudoRiemannianMetric.TangentField I₀ M)
      (hF₂ : CMDiff[U] ∞ (T% F₂)) :
      (fun q => DN (pushField e F₂) q (pushField e F₁ q)) =ᶠ[𝓝 (e p)]
        pushField e (fun x => DM F₂ x (F₁ x)) := by
    filter_upwards [oeU.mem_nhds hpeU] with q hq
    obtain ⟨x, hxU, rfl⟩ := hq
    have hx : x ∈ e.source := hxU.2
    rw [pushField_apply_source F₁ hx,
        pushField_apply_source (fun y => DM F₂ y (F₁ y)) hx]
    exact (localIsometry_preserves_connection iso DM DN hGM htM hHN htN hx F₂
      ((hF₂ x hxU).contMDiffAt (oU.mem_nhds hxU) |>.mdifferentiableAt (by simp)) (F₁ x)).symm
  have hstep (F₁ F₂ F₃ : PseudoRiemannianMetric.TangentField I₀ M)
      (hF₁ : CMDiff[U] ∞ (T% F₁)) (hF₂ : CMDiff[U] ∞ (T% F₂)) (hF₃ : CMDiff[U] ∞ (T% F₃)) :
      DN (fun q => DN (pushField e F₃) q (pushField e F₂ q)) (e p) (pushField e F₁ (e p)) =
        mfderiv I₀ I₀ e p (DM (fun x => DM F₃ x (F₂ x)) p (F₁ p)) := by
    have hsm_M : MDiffAt (T% (fun x => DM F₃ x (F₂ x))) p :=
      (CurvatureOperator.covAction_mdifferentiable DM oU (hsM U oU) hpU F₃ hF₃).clm_bundle_apply
        ((hF₂ p hpU).contMDiffAt (oU.mem_nhds hpU) |>.mdifferentiableAt (by simp))
    have hcongr : DN (fun q => DN (pushField e F₃) q (pushField e F₂ q)) (e p) =
        DN (pushField e (fun x => DM F₃ x (F₂ x))) (e p) := by
      have heq := hcov_eq F₂ F₃ hF₃
      have hmd1 : MDiffAt (T% (fun q => DN (pushField e F₃) q (pushField e F₂ q))) (e p) :=
        (CurvatureOperator.covAction_mdifferentiable DN oeU (hsN (e '' U) oeU) hpeU (pushField e F₃)
          (pushField_contMDiffOn iso oU inter_subset_right hF₃)).clm_bundle_apply
          (pushField_mdiffAt iso hp ((hF₂ p hpU).contMDiffAt (oU.mem_nhds hpU) |>.mdifferentiableAt (by simp)))
      have hmd2 : MDiffAt (T% (pushField e (fun x => DM F₃ x (F₂ x)))) (e p) :=
        pushField_mdiffAt iso hp hsm_M
      exact DN.isCovariantDerivativeOn.congr_of_eventuallyEq hmd1 hmd2 Filter.univ_mem heq
    rw [hcongr, hpush_at F₁]
    exact (localIsometry_preserves_connection iso DM DN hGM htM hHN htN hp _ hsm_M (F₁ p)).symm
  have hlie_term :
      DN (pushField e Z) (e p) (VectorField.mlieBracket I₀ (pushField e X) (pushField e Y) (e p)) =
        mfderiv I₀ I₀ e p (DM Z p (VectorField.mlieBracket I₀ X Y p)) := by
    have hXp := (hXe p hpU).contMDiffAt (oU.mem_nhds hpU) |>.mdifferentiableAt (by simp)
    have hYp := (hYe p hpU).contMDiffAt (oU.mem_nhds hpU) |>.mdifferentiableAt (by simp)
    have hZp := (hZe p hpU).contMDiffAt (oU.mem_nhds hpU) |>.mdifferentiableAt (by simp)
    let : IsManifold I₀ (minSmoothness ℝ 2) M := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₀ 2 M)
    let : IsManifold I₀ (minSmoothness ℝ 2) N := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₀ 2 N)
    have hnat := VectorField.mpullback_mlieBracketWithin (I := I₀) (I' := I₀)
      (n := minSmoothness ℝ 2) (f := (e : M → N)) (s := univ) (t := univ)
      (V := pushField e X) (W := pushField e Y)
      (pushField_mdiffAt iso hp hXp).mdifferentiableWithinAt
      (pushField_mdiffAt iso hp hYp).mdifferentiableWithinAt
      uniqueMDiffOn_univ
      ((iso.1.contMDiffAt (e.open_source.mem_nhds hp)).of_le (by simp))
      (mem_univ p) le_rfl (by simp)
    have hpull_eq (F : PseudoRiemannianMetric.TangentField I₀ M) :
        VectorField.mpullback I₀ I₀ (e : M → N) (pushField e F) =ᶠ[𝓝 p] F := by
      filter_upwards [e.open_source.mem_nhds hp] with x hx
      change (mfderiv I₀ I₀ e x).inverse (pushField e F (e x)) = F x
      rw [pushField_apply_source F hx]
      have hinv : (mfderiv I₀ I₀ e x).IsInvertible := ⟨hd.mfderiv hx, rfl⟩
      exact hinv.inverse_apply_self (F x)
    have hlie : VectorField.mlieBracket I₀ (pushField e X) (pushField e Y) (e p) =
        mfderiv I₀ I₀ e p (VectorField.mlieBracket I₀ X Y p) := by
      rw [VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_univ] at hnat
      have heq := ((hpull_eq X).mlieBracket_vectorField_eq (hpull_eq Y) (I := I₀)).symm.trans hnat.symm
      rw [heq]
      have hinvp : (mfderiv I₀ I₀ e p).IsInvertible := ⟨hd.mfderiv hp, rfl⟩
      exact (hinvp.self_apply_inverse _).symm
    rw [hlie]
    exact (localIsometry_preserves_connection iso DM DN hGM htM hHN htN hp Z hZp _).symm
  rw [hcurvN, hcurvM]
  unfold CurvatureOperator.curvature CurvatureOperator.along
  simp only [Pi.sub_apply]
  rw [hstep X Y Z hXe hYe hZe, hstep Y X Z hYe hXe hZe, hlie_term]
  simp [map_sub]

/-- A smooth local isometry preserves the bilinear Ricci tensor. -/
theorem localIsometry_preserves_ricci
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (DM : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (DN : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hGM : G.toPseudoRiemannianMetric.Compatible DM) (htM : DM.torsion = 0)
    (hsM : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ DM.toFun U)
    (hHN : H.toPseudoRiemannianMetric.Compatible DN) (htN : DN.torsion = 0)
    (hsN : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ DN.toFun U)
    {p : M} (hp : p ∈ e.source) (u v : TangentSpace I₀ p) :
    CurvatureOperator.ricciTensor DN hsN htN (e p)
      (mfderiv I₀ I₀ e p u) (mfderiv I₀ I₀ e p v) =
    CurvatureOperator.ricciTensor DM hsM htM p u v := by
  have hd : e.MDifferentiable I₀ I₀ :=
    ⟨iso.1.mdifferentiableOn (by simp), iso.2.1.mdifferentiableOn (by simp)⟩
  let L : TangentSpace I₀ p ≃ₗ[ℝ] TangentSpace I₀ (e p) := (hd.mfderiv hp).toLinearEquiv
  have hconj :
      ((((CurvatureOperator.curvatureTensor DN hsN htN (e p)).flip (mfderiv I₀ I₀ e p v)).flip
          (mfderiv I₀ I₀ e p u)).toLinearMap) =
        L.conj (((CurvatureOperator.curvatureTensor DM hsM htM p).flip v).flip u).toLinearMap := by
    apply LinearMap.ext
    intro w
    change CurvatureOperator.curvatureTensor DN hsN htN (e p) w
        (mfderiv I₀ I₀ e p v) (mfderiv I₀ I₀ e p u) =
      L (CurvatureOperator.curvatureTensor DM hsM htM p (L.symm w) v u)
    have hw : w = mfderiv I₀ I₀ e p (L.symm w) := (L.apply_symm_apply w).symm
    conv_lhs => rw [hw]
    exact localIsometry_preserves_curvature iso DM DN hGM htM hsM hHN htN hsN hp (L.symm w) v u
  change LinearMap.trace ℝ (TangentSpace I₀ (e p))
      ((((CurvatureOperator.curvatureTensor DN hsN htN (e p)).flip (mfderiv I₀ I₀ e p v)).flip
        (mfderiv I₀ I₀ e p u)).toLinearMap) =
    LinearMap.trace ℝ (TangentSpace I₀ p)
      ((((CurvatureOperator.curvatureTensor DM hsM htM p).flip v).flip u).toLinearMap)
  rw [hconj, LinearMap.trace_conj']

/-- A Lorentzian manifold covered by open sets each locally isometric to a
vacuum Lorentzian manifold is itself vacuum. -/
theorem isVacuum_of_open_cover {G : LorentzianMetric I₀ M}
    (hcover : ∀ p : M, ∃ (N' : Type*) (_ : TopologicalSpace N') (_ : ChartedSpace E N')
      (_ : IsManifold I₀ ∞ N') (H' : LorentzianMetric I₀ N') (e : OpenPartialHomeomorph M N'),
      p ∈ e.source ∧ G.IsLocalIsometry H' e ∧ H'.IsVacuum) :
    G.IsVacuum := by
  obtain ⟨DM, hGM, htM⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  have hsM := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth DM hGM htM
  refine ⟨DM, hGM, htM, hsM, fun p => ?_⟩
  obtain ⟨N', _, _, _, H', e, hp, iso, DN, hHN, htN, hsN, hricN⟩ := hcover p
  have hd : e.MDifferentiable I₀ I₀ :=
    ⟨iso.1.mdifferentiableOn (by simp), iso.2.1.mdifferentiableOn (by simp)⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h := localIsometry_preserves_ricci iso DM DN hGM htM hsM hHN htN hsN hp u v
  rw [hricN (e p)] at h
  exact h.symm

/-- Global invariance of `IsVacuum` under a surjective smooth Lorentzian isometry. -/
theorem isVacuum_of_isometry {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e) (he : e.source = univ)
    (hvac : H.IsVacuum) : G.IsVacuum :=
  isVacuum_of_open_cover fun p => ⟨N, inferInstance, inferInstance, inferInstance, H, e,
    he.symm ▸ mem_univ p, iso, hvac⟩

/-- Chart-level affine map equation for a smooth local isometry. -/
private theorem chart_isometry_second_deriv
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (DM : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (DN : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hGM : G.toPseudoRiemannianMetric.Compatible DM) (htM : DM.torsion = 0)
    (hHN : H.toPseudoRiemannianMetric.Compatible DN) (htN : DN.torsion = 0)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (c' : OpenPartialHomeomorph N E) (hc' : c' ∈ IsManifold.maximalAtlas I₀ ∞ N)
    {y : E} (hy : y ∈ c.target) (hye : c.symm y ∈ e.source) (hyc' : e (c.symm y) ∈ c'.source)
    (v w : E) :
    let φ : E → E := (c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)
    let ΓM : E → E →L[ℝ] E →L[ℝ] E := fun z =>
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) c DM (c.symm z)
    let ΓN : E → E →L[ℝ] E →L[ℝ] E := fun z =>
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN (c'.symm z)
    fderiv ℝ (fderiv ℝ φ) y v w =
      fderiv ℝ φ y (ΓM y v w) - ΓN (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  intro φ ΓM ΓN
  let p := c.symm y
  have hp : p ∈ c.source := c.map_target hy
  let q := e p
  have hq : q ∈ c'.source := hyc'
  have hz : c' q ∈ c'.target := c'.map_source hq
  have hφy : φ y = c' q := rfl
  let Fv : PseudoRiemannianMetric.TangentField I₀ M := AtlasChart.field c v
  let Fw : PseudoRiemannianMetric.TangentField I₀ M := AtlasChart.field c w
  have hFv_sm : MDiffAt (T% Fv) p :=
    (AtlasChart.field_smooth c hc v hp).mdifferentiableAt (by simp)
  have hconn := localIsometry_preserves_connection iso DM DN hGM htM hHN htN hye Fv hFv_sm (Fw p)
  -- Apply `mvfderiv I₀ c' q` to both sides
  have hLHS : mvfderiv I₀ c' q (mfderiv I₀ I₀ e p (DM Fv p (Fw p))) =
      fderiv ℝ φ y (ΓM y v w) := by
    have hDM : DM Fv p (Fw p) = AtlasChart.field c (ΓM y v w) p := by
      apply (AtlasChart.deriv_invertible c hc hp).injective
      rw [AtlasChart.push_field c hc _ hp]
      exact (AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc DM hp v w).symm
    rw [hDM]
    have hd_c : MDifferentiableAt I₀ I₀ (c.symm : E → M) y :=
      (contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
    have hd_e : MDifferentiableAt I₀ I₀ (e : M → N) p :=
      (iso.1.contMDiffAt (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
    have hd_c' : MDifferentiableAt I₀ I₀ (c' : N → E) q :=
      (contMDiffAt_of_mem_maximalAtlas hc' hq).mdifferentiableAt (by simp)
    have hch : fderiv ℝ φ y = (mfderiv I₀ I₀ c' q).comp
        ((mfderiv I₀ I₀ e p).comp (mfderiv I₀ I₀ c.symm y)) := by
      have hfd : fderiv ℝ φ y = mfderiv I₀ I₀ φ y :=
        (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E) (f := φ) (x := y)).symm
      rw [hfd]
      refine (mfderiv_comp y (hd_c'.comp p hd_e) hd_c).trans ?_
      have hcc : mfderiv I₀ I₀ ((c' : N → E) ∘ (e : M → N)) p =
          (mfderiv I₀ I₀ c' q).comp (mfderiv I₀ I₀ e p) := mfderiv_comp p hd_c' hd_e
      exact congrArg (fun L => L.comp (mfderiv I₀ I₀ c.symm y)) hcc
    rw [hch]
    change mvfderiv I₀ c' q (mfderiv I₀ I₀ e p (AtlasChart.field c (ΓM y v w) p)) =
      mvfderiv I₀ c' q (mfderiv I₀ I₀ e p (mfderiv I₀ I₀ c.symm y (ΓM y v w)))
    congr 2
    apply (AtlasChart.deriv_invertible c hc hp).injective
    rw [AtlasChart.push_field c hc _ hp]
    have hid : ((c : M → E) ∘ (c.symm : E → M)) =ᶠ[𝓝 y] _root_.id :=
      Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => c.right_inv hz
    have hcomp : mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) y (ΓM y v w) =
        mfderiv I₀ I₀ c p (mfderiv I₀ I₀ c.symm y (ΓM y v w)) :=
      mfderiv_comp_apply y ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp))
        hd_c (ΓM y v w)
    have hmeq : mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) y (ΓM y v w) = ΓM y v w := by
      have hfd1 : mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) y =
          fderiv ℝ ((c : M → E) ∘ (c.symm : E → M)) y :=
        mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E)
      have hfd2 : fderiv ℝ ((c : M → E) ∘ (c.symm : E → M)) y = fderiv ℝ _root_.id y :=
        hid.fderiv_eq
      change mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) y (ΓM y v w) = ΓM y v w
      rw [hfd1, hfd2, fderiv_id]; rfl
    exact hmeq.symm.trans hcomp
  have hRHS : mvfderiv I₀ c' q (DN (pushField e Fv) q (mfderiv I₀ I₀ e p (Fw p))) =
      fderiv ℝ (fderiv ℝ φ) y v w + ΓN (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
    have hsym := AtlasChart.connection_eq_chart_symbol (Module.finBasis ℝ E) c' hc' DN hq
      (pushField e Fv) (pushField_mdiffAt iso hye hFv_sm)
    have heval := congrArg (fun L => L (mfderiv I₀ I₀ e p (Fw p))) hsym
    have hpush_f (u : E) : mfderiv I₀ I₀ e p (AtlasChart.field c u p) =
        (mfderiv I₀ I₀ c' q).inverse (fderiv ℝ φ y u) := by
      have hd_c : MDifferentiableAt I₀ I₀ (c.symm : E → M) y :=
        (contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
      have hd_e : MDifferentiableAt I₀ I₀ (e : M → N) p :=
        (iso.1.contMDiffAt (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
      have hd_c' : MDifferentiableAt I₀ I₀ (c' : N → E) q :=
        (contMDiffAt_of_mem_maximalAtlas hc' hq).mdifferentiableAt (by simp)
      have hfu : mfderiv I₀ I₀ c.symm y u = AtlasChart.field c u p := by
        apply (AtlasChart.deriv_invertible c hc hp).injective
        rw [AtlasChart.push_field c hc _ hp]
        have hid : ((c : M → E) ∘ (c.symm : E → M)) =ᶠ[𝓝 y] _root_.id :=
          Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => c.right_inv hz
        have hcomp := (mfderiv_comp_apply y
          ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)) hd_c u).symm
        have hfd1 : mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) y =
            fderiv ℝ ((c : M → E) ∘ (c.symm : E → M)) y :=
          mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E)
        have hmeq : mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) y u = u := by
          rw [hfd1, hid.fderiv_eq, fderiv_id]; rfl
        exact hcomp.trans hmeq
      apply (AtlasChart.deriv_invertible c' hc' hq).injective
      rw [(AtlasChart.deriv_invertible c' hc' hq).self_apply_inverse, ← hfu]
      have hfd : fderiv ℝ φ y = mfderiv I₀ I₀ φ y :=
        (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E) (f := φ) (x := y)).symm
      rw [hfd]
      exact ((mfderiv_comp_apply y (hd_c'.comp p hd_e) hd_c u).trans
        (mfderiv_comp_apply p hd_c' hd_e _)).symm
    have hcomp_val : (fun z => mvfderiv I₀ c' z (pushField e Fv z)) ∘ (e : M → N) ∘ (c.symm : E → M) =ᶠ[𝓝 y]
        (fun t => fderiv ℝ φ t v) := by
      have hopen : ∀ᶠ t in 𝓝 y, t ∈ c.target ∧ c.symm t ∈ e.source ∧ e (c.symm t) ∈ c'.source := by
        have h1 := c.open_target.mem_nhds hy
        have hc_t := (contMDiffAt_symm_of_mem_maximalAtlas hc hy).continuousAt.tendsto
        have h2 := hc_t (e.open_source.mem_nhds hye)
        have he_t := ((iso.1.contMDiffAt (e.open_source.mem_nhds hye)).continuousAt.tendsto).comp hc_t
        have h3 := he_t (c'.open_source.mem_nhds hq)
        exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
      filter_upwards [hopen] with t ⟨ht, hte, htc'⟩
      change mvfderiv I₀ c' (e (c.symm t)) (pushField e Fv (e (c.symm t))) = fderiv ℝ φ t v
      rw [pushField_apply_source Fv hte]
      have hd_ct : MDifferentiableAt I₀ I₀ (c.symm : E → M) t :=
        (contMDiffAt_symm_of_mem_maximalAtlas hc ht).mdifferentiableAt (by simp)
      have hd_et : MDifferentiableAt I₀ I₀ (e : M → N) (c.symm t) :=
        (iso.1.contMDiffAt (e.open_source.mem_nhds hte)).mdifferentiableAt (by simp)
      have hd_c't : MDifferentiableAt I₀ I₀ (c' : N → E) (e (c.symm t)) :=
        (contMDiffAt_of_mem_maximalAtlas hc' htc').mdifferentiableAt (by simp)
      have hft : mfderiv I₀ I₀ c.symm t v = Fv (c.symm t) := by
        apply (AtlasChart.deriv_invertible c hc (c.map_target ht)).injective
        rw [AtlasChart.push_field c hc _ (c.map_target ht)]
        have hid : ((c : M → E) ∘ (c.symm : E → M)) =ᶠ[𝓝 t] _root_.id :=
          Filter.mem_of_superset (c.open_target.mem_nhds ht) fun s hs => c.right_inv hs
        have hcomp := (mfderiv_comp_apply t
          ((contMDiffAt_of_mem_maximalAtlas hc (c.map_target ht)).mdifferentiableAt (by simp)) hd_ct v).symm
        have hfd1 : mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) t =
            fderiv ℝ ((c : M → E) ∘ (c.symm : E → M)) t :=
          mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E)
        have hmeq : mfderiv I₀ I₀ ((c : M → E) ∘ (c.symm : E → M)) t v = v := by
          rw [hfd1, hid.fderiv_eq, fderiv_id]; rfl
        exact hcomp.trans hmeq
      rw [← hft]
      have hfd : fderiv ℝ φ t = mfderiv I₀ I₀ φ t :=
        (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E) (f := φ) (x := t)).symm
      rw [hfd]
      exact ((mfderiv_comp_apply t (hd_c't.comp (c.symm t) hd_et) hd_ct v).trans
        (mfderiv_comp_apply (c.symm t) hd_c't hd_et _)).symm
    have hφ_sm : ContDiffAt ℝ ∞ φ y :=
      (((contMDiffAt_of_mem_maximalAtlas hc' hq).comp p
        (iso.1.contMDiffAt (e.open_source.mem_nhds hye))).comp y
        (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt
    have hD_sm : DifferentiableAt ℝ (fun t => fderiv ℝ φ t v) y :=
      ((hφ_sm.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const v)
    have he_inv : ContMDiffAt I₀ I₀ ∞ (e.symm : N → M) q :=
      iso.2.1.contMDiffAt (e.open_target.mem_nhds (e.map_source hye))
    have hc_fwd : ContMDiffAt I₀ I₀ ∞ (c : M → E) p :=
      contMDiffAt_of_mem_maximalAtlas hc hp
    have he_inv_q : e.symm q = p := e.left_inv hye
    have he_t_p : Tendsto (e.symm : N → M) (𝓝 q) (𝓝 p) := by
      simpa [he_inv_q] using he_inv.continuousAt.tendsto
    have hce_t : Tendsto ((c : M → E) ∘ (e.symm : N → M)) (𝓝 q) (𝓝 y) := by
      have h2 : Tendsto (c : M → E) (𝓝 p) (𝓝 (c p)) := hc_fwd.continuousAt.tendsto
      simpa [p, c.right_inv hy] using h2.comp he_t_p
    have hback : (fun z => mvfderiv I₀ c' z (pushField e Fv z)) =ᶠ[𝓝 q]
        (fun t => fderiv ℝ φ t v) ∘ ((c : M → E) ∘ (e.symm : N → M)) := by
      have h1 := e.open_target.mem_nhds (e.map_source hye)
      have h2 : ∀ᶠ z in 𝓝 q, e.symm z ∈ c.source := he_t_p (c.open_source.mem_nhds hp)
      filter_upwards [h1, h2, hce_t hcomp_val] with z hze hzc hzval
      have hsub : e (c.symm (c (e.symm z))) = z := by
        rw [c.left_inv hzc, e.right_inv hze]
      have hcongr : ∀ w : N, w = z → mvfderiv I₀ c' w (pushField e Fv w) = fderiv ℝ φ (c (e.symm z)) v →
          mvfderiv I₀ c' z (pushField e Fv z) = fderiv ℝ φ (c (e.symm z)) v := by
        rintro _ rfl h; exact h
      exact hcongr _ hsub hzval
    have hc_eq : ContMDiffAt I₀ I₀ ∞ (c : M → E) (e.symm q) := by
      rw [he_inv_q]; exact hc_fwd
    have hce_md : MDifferentiableAt I₀ I₀ ((c : M → E) ∘ (e.symm : N → M)) q :=
      (hc_eq.comp q he_inv).mdifferentiableAt (by simp)
    have hcy_ce0 : ((c : M → E) ∘ (e.symm : N → M)) q = y := by
      change c (e.symm q) = y; rw [he_inv_q, c.right_inv hy]
    have hD_sm_at : MDifferentiableAt I₀ I₀ (fun t => fderiv ℝ φ t v) (((c : M → E) ∘ (e.symm : N → M)) q) := by
      rw [hcy_ce0]; exact hD_sm.mdifferentiableAt
    have hG_sm : MDifferentiableAt I₀ I₀ (fun z => mvfderiv I₀ c' z (pushField e Fv z)) q :=
      (hD_sm_at.comp q hce_md).congr_of_eventuallyEq hback
    have hfw_push : mfderiv I₀ I₀ e p (Fw p) =
        (mfderiv I₀ I₀ c' q).inverse (fderiv ℝ φ y w) := hpush_f w
    have hd_G_eval : mvfderiv I₀ (fun z => mvfderiv I₀ c' z (pushField e Fv z)) q
        (mfderiv I₀ I₀ e p (Fw p)) = fderiv ℝ (fderiv ℝ φ) y v w := by
      have hcy_ce : (c : M → E) (e.symm q) = y := by
        simp [q, e.left_inv hye, p, c.right_inv hy]
      have h1 : mvfderiv I₀ (fun z => mvfderiv I₀ c' z (pushField e Fv z)) q
          (mfderiv I₀ I₀ e p (Fw p)) =
          mfderiv I₀ I₀ ((fun t => fderiv ℝ φ t v) ∘ ((c : M → E) ∘ (e.symm : N → M))) q
            (mfderiv I₀ I₀ e p (Fw p)) := by
        have hfd : mfderiv I₀ I₀ (fun z => mvfderiv I₀ c' z (pushField e Fv z)) q =
            mfderiv I₀ I₀ ((fun t => fderiv ℝ φ t v) ∘ ((c : M → E) ∘ (e.symm : N → M))) q :=
          Filter.EventuallyEq.mfderiv_eq (I := I₀) (I' := I₀) hback
        exact congrArg (fun L => L (mfderiv I₀ I₀ e p (Fw p))) hfd
      have h2 : mfderiv I₀ I₀ ((fun t => fderiv ℝ φ t v) ∘ ((c : M → E) ∘ (e.symm : N → M))) q
          (mfderiv I₀ I₀ e p (Fw p)) =
          fderiv ℝ (fun t => fderiv ℝ φ t v) y
            (mfderiv I₀ I₀ ((c : M → E) ∘ (e.symm : N → M)) q (mfderiv I₀ I₀ e p (Fw p))) := by
        have hd1 : MDifferentiableAt I₀ I₀ (fun t => fderiv ℝ φ t v) (((c : M → E) ∘ (e.symm : N → M)) q) := by
          change MDifferentiableAt I₀ I₀ _ (c (e.symm q)); rw [hcy_ce]; exact hD_sm.mdifferentiableAt
        have hcomp := mfderiv_comp_apply q hd1 hce_md (mfderiv I₀ I₀ e p (Fw p))
        have hpt : ((c : M → E) ∘ (e.symm : N → M)) q = y := hcy_ce
        rw [hcomp, hpt]
        have heq_fd : mfderiv I₀ I₀ (fun t => fderiv ℝ φ t v) y =
            fderiv ℝ (fun t => fderiv ℝ φ t v) y :=
          mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E) (f := fun t => fderiv ℝ φ t v) (x := y)
        change mfderiv I₀ I₀ (fun t => fderiv ℝ φ t v) y
          (mfderiv I₀ I₀ ((c : M → E) ∘ (e.symm : N → M)) q (mfderiv I₀ I₀ e p (Fw p))) = _
        exact congrArg (fun L : E →L[ℝ] E => L _) heq_fd
      have hce_e : ((c : M → E) ∘ (e.symm : N → M)) ∘ (e : M → N) =ᶠ[𝓝 p] (c : M → E) :=
        Filter.mem_of_superset (e.open_source.mem_nhds hye) fun x hx => by
          simp [Function.comp_def, e.left_inv hx]
      have h3 : mfderiv I₀ I₀ ((c : M → E) ∘ (e.symm : N → M)) q (mfderiv I₀ I₀ e p (Fw p)) = w := by
        have hd_e : MDifferentiableAt I₀ I₀ (e : M → N) p :=
          (iso.1.contMDiffAt (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
        have hcomp : mfderiv I₀ I₀ (((c : M → E) ∘ (e.symm : N → M)) ∘ (e : M → N)) p (Fw p) =
            mfderiv I₀ I₀ ((c : M → E) ∘ (e.symm : N → M)) q (mfderiv I₀ I₀ e p (Fw p)) :=
          mfderiv_comp_apply p hce_md hd_e (Fw p)
        have heq_f := congrArg (fun L => L (Fw p)) (Filter.EventuallyEq.mfderiv_eq (I := I₀) (I' := I₀) hce_e)
        have hcast : ∀ {a b : E} (hab : a = b) (z : E), tangentSpaceCast I₀ a b z = z := by
          rintro _ _ rfl _; rfl
        have hpt : c p = ((c : M → E) ∘ (e.symm : N → M)) (e p) := (hce_e.self_of_nhds).symm
        rw [← hcomp, heq_f]
        exact (hcast hpt _).trans (AtlasChart.push_field c hc w hp)
      have h4 : fderiv ℝ (fun t => fderiv ℝ φ t v) y w = fderiv ℝ (fderiv ℝ φ) y w v := by
        have hfd := ((hφ_sm.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
        have hclm := (hfd.clm_apply (hasFDerivAt_const v y)).fderiv
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using congrArg (fun L => L w) hclm
      have h5 : fderiv ℝ (fderiv ℝ φ) y w v = fderiv ℝ (fderiv ℝ φ) y v w :=
        (hφ_sm.isSymmSndFDerivAt (by simp)).eq w v
      rw [h1, h2, h3, h4, h5]
    rw [heval]
    have hcoeff : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN (c'.symm (φ y)) =
        ΓN (φ y) := rfl
    have h_inv_apply (u : E) :
        mvfderiv I₀ c' q ((mfderiv I₀ I₀ c' q).inverse u) = u :=
      (AtlasChart.deriv_invertible c' hc' hq).self_apply_inverse u
    have hG_eq : mvfderiv I₀ c' q
        (AtlasConnection.connectionFromCoefficients c'
          (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN) (pushField e Fv) q
          (mfderiv I₀ I₀ e p (Fw p))) =
        mvfderiv I₀ (fun z => mvfderiv I₀ c' z (pushField e Fv z)) q (mfderiv I₀ I₀ e p (Fw p)) +
        ΓN (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
      change mvfderiv I₀ c' q ((mfderiv I₀ I₀ c' q).inverse
        (mvfderiv I₀ (AtlasConnection.coordinateVelocity c' (pushField e Fv)) q (mfderiv I₀ I₀ e p (Fw p)) +
          AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN q
            (AtlasConnection.coordinateVelocity c' (pushField e Fv) q)
            (mvfderiv I₀ c' q (mfderiv I₀ I₀ e p (Fw p))))) = _
      rw [h_inv_apply]
      change mvfderiv I₀ (fun z => mvfderiv I₀ c' z (pushField e Fv z)) q (mfderiv I₀ I₀ e p (Fw p)) +
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN q
          (mvfderiv I₀ c' q (pushField e Fv q))
          (mvfderiv I₀ c' q (mfderiv I₀ I₀ e p (Fw p))) = _
      rw [pushField_apply_source Fv hye, hpush_f v, hfw_push, h_inv_apply, h_inv_apply, hφy]
      change _ + AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN q _ _ =
        _ + AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN (c'.symm (c' q)) _ _
      rw [c'.left_inv hq]
    rw [hG_eq, hd_G_eval]
  have happlied := congrArg (mvfderiv I₀ c' q) hconn
  rw [hLHS, hRHS] at happlied
  exact eq_sub_of_add_eq happlied.symm

/-- Two smooth local isometries agreeing in value and differential at a point
agree on an open neighborhood of that point (arbitrary finite dimension). -/
theorem localIsometry_agrees_of_first_jet
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e₁ e₂ : OpenPartialHomeomorph M N}
    (iso₁ : G.IsLocalIsometry H e₁) (iso₂ : G.IsLocalIsometry H e₂)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source)
    (heq : e₁ p = e₂ p)
    (hd : mfderiv I₀ I₀ e₁ p = heq ▸ mfderiv I₀ I₀ e₂ p) :
    (e₁ : M → N) =ᶠ[𝓝 p] (e₂ : M → N) := by
  obtain ⟨DM, hGM, htM⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  obtain ⟨DN, hHN, htN⟩ := AtlasConnection.existsCompatibleTorsionFree H.toPseudoRiemannianMetric
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpc : p ∈ c.source := mem_chart_source E p
  let c' := chartAt E (e₁ p)
  have hc' : c' ∈ IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas (e₁ p)
  have hqc' : e₁ p ∈ c'.source := mem_chart_source E (e₁ p)
  let y := c p
  have hy : y ∈ c.target := c.map_source hpc
  let φ₁ : E → E := (c' : N → E) ∘ (e₁ : M → N) ∘ (c.symm : E → M)
  let φ₂ : E → E := (c' : N → E) ∘ (e₂ : M → N) ∘ (c.symm : E → M)
  let ΓM : E → E →L[ℝ] E →L[ℝ] E := fun z =>
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c DM (c.symm z)
  let ΓN : E → E →L[ℝ] E →L[ℝ] E := fun z =>
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DN (c'.symm z)
  have hsm_M : ContDiffAt ℝ 1 ΓM y :=
    ((AtlasChart.metricSymbol_smooth G.toPseudoRiemannianMetric DM hGM htM c hc).contDiffAt
      (c.open_target.mem_nhds hy)).of_le (by simp)
  have hsm_N : ContDiffAt ℝ 1 ΓN (φ₁ y) := by
    have hz : φ₁ y ∈ c'.target := by
      change c' (e₁ (c.symm (c p))) ∈ c'.target
      rw [c.left_inv hpc]
      exact c'.map_source hqc'
    exact ((AtlasChart.metricSymbol_smooth H.toPseudoRiemannianMetric DN hHN htN c' hc').contDiffAt
      (c'.open_target.mem_nhds hz)).of_le (by simp)
  have hφ_eq : φ₁ y = φ₂ y := by
    change c' (e₁ (c.symm (c p))) = c' (e₂ (c.symm (c p)))
    rw [c.left_inv hpc, heq]
  have hφ_d : fderiv ℝ φ₁ y = fderiv ℝ φ₂ y := by
    have hd_c : MDifferentiableAt I₀ I₀ (c.symm : E → M) y :=
      (contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
    have hcy : c.symm y = p := c.left_inv hpc
    have hch (e : OpenPartialHomeomorph M N) (iso : G.IsLocalIsometry H e)
        (hp : p ∈ e.source) (hq : e p ∈ c'.source) :
        fderiv ℝ ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) y =
          (mfderiv I₀ I₀ c' (e p)).comp ((mfderiv I₀ I₀ e p).comp (hcy ▸ mfderiv I₀ I₀ c.symm y)) := by
      have hfd : fderiv ℝ ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) y =
          mfderiv I₀ I₀ ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) y :=
        (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := E)
          (f := (c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) (x := y)).symm
      have hd_e : MDifferentiableAt I₀ I₀ (e : M → N) (c.symm y) := by
        rw [hcy]; exact (iso.1.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
      have hd_c' : MDifferentiableAt I₀ I₀ (c' : N → E) (e (c.symm y)) := by
        rw [hcy]; exact (contMDiffAt_of_mem_maximalAtlas hc' hq).mdifferentiableAt (by simp)
      have hres := (mfderiv_comp y (hd_c'.comp (c.symm y) hd_e) hd_c).trans
        (by rw [mfderiv_comp (c.symm y) hd_c' hd_e])
      have haux : ∀ (z : M) (hz : z = p) (L : TangentSpace I₀ y →L[ℝ] TangentSpace I₀ z),
          (mfderiv I₀ I₀ c' (e z)).comp ((mfderiv I₀ I₀ e z).comp L) =
            (mfderiv I₀ I₀ c' (e p)).comp ((mfderiv I₀ I₀ e p).comp (hz ▸ L)) := by
        rintro _ rfl _; rfl
      exact hfd.trans (hres.trans (haux (c.symm y) hcy (mfderiv I₀ I₀ c.symm y)))
    have hcomp_eq : ∀ {q₁ q₂ : N} (hq : q₁ = q₂)
        (L₁ : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ q₁)
        (L₂ : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ q₂),
        L₁ = hq ▸ L₂ →
        (mfderiv I₀ I₀ c' q₁).comp (L₁.comp (hcy ▸ mfderiv I₀ I₀ c.symm y)) =
          (mfderiv I₀ I₀ c' q₂).comp (L₂.comp (hcy ▸ mfderiv I₀ I₀ c.symm y)) := by
      rintro _ _ rfl _ _ rfl; rfl
    rw [hch e₁ iso₁ hp₁ hqc', hch e₂ iso₂ hp₂ (heq ▸ hqc')]
    exact hcomp_eq heq (mfderiv I₀ I₀ e₁ p) (mfderiv I₀ I₀ e₂ p) hd
  have haf (e : OpenPartialHomeomorph M N) (iso : G.IsLocalIsometry H e)
      (hp : p ∈ e.source) (hq : e p ∈ c'.source) :
      ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) z ∧
        ∀ v w : E, fderiv ℝ (fderiv ℝ ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M))) z v w =
          fderiv ℝ ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) z (ΓM z v w) -
          ΓN (c' (e (c.symm z)))
            (fderiv ℝ ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) z v)
            (fderiv ℝ ((c' : N → E) ∘ (e : M → N) ∘ (c.symm : E → M)) z w) := by
    have hcy : c.symm y = p := c.left_inv hpc
    have hc_t : Tendsto (c.symm : E → M) (𝓝 y) (𝓝 p) :=
      hcy ▸ (contMDiffAt_symm_of_mem_maximalAtlas hc hy).continuousAt.tendsto
    have he_t := ((iso.1.contMDiffAt (e.open_source.mem_nhds hp)).continuousAt.tendsto).comp hc_t
    have hnear := Filter.inter_mem (c.open_target.mem_nhds hy)
      (Filter.inter_mem (hc_t (e.open_source.mem_nhds hp))
        (he_t (c'.open_source.mem_nhds hq)))
    filter_upwards [hnear] with z ⟨hz, hze, hzc'⟩
    refine ⟨(((contMDiffAt_of_mem_maximalAtlas hc' hzc').comp (c.symm z)
      (iso.1.contMDiffAt (e.open_source.mem_nhds hze))).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hc hz)).contDiffAt.of_le (by simp), ?_⟩
    exact chart_isometry_second_deriv iso DM DN hGM htM hHN htN c hc c' hc' hz hze hzc'
  have hjet := AffineGerm.affine_maps_agree_of_first_jet hsm_M hsm_N hφ_eq hφ_d
    (haf e₁ iso₁ hp₁ hqc') (haf e₂ iso₂ hp₂ (heq ▸ hqc'))
  have hc_fwd := (contMDiffAt_of_mem_maximalAtlas hc hpc).continuousAt.tendsto
  have hback : ∀ᶠ x in 𝓝 p, x ∈ c.source ∧ x ∈ e₁.source ∧ x ∈ e₂.source ∧
      e₁ x ∈ c'.source ∧ e₂ x ∈ c'.source ∧ φ₁ (c x) = φ₂ (c x) := by
    refine Filter.inter_mem (c.open_source.mem_nhds hpc)
      (Filter.inter_mem (e₁.open_source.mem_nhds hp₁)
        (Filter.inter_mem (e₂.open_source.mem_nhds hp₂)
          (Filter.inter_mem ((iso₁.1.contMDiffAt (e₁.open_source.mem_nhds hp₁)).continuousAt.tendsto
            (c'.open_source.mem_nhds hqc'))
            (Filter.inter_mem ((iso₂.1.contMDiffAt (e₂.open_source.mem_nhds hp₂)).continuousAt.tendsto
              (c'.open_source.mem_nhds (heq ▸ hqc')))
              (hc_fwd (hjet.mono fun _ hz => congrArg Prod.fst hz))))))
  filter_upwards [hback] with x ⟨hxc, _, _, hxc'₁, hxc'₂, heqx⟩
  have : c' (e₁ x) = c' (e₂ x) := by simpa [φ₁, φ₂, c.left_inv hxc] using heqx
  exact c'.injOn hxc'₁ hxc'₂ this

/-- Two smooth local isometries agreeing in value and differential at one point
of a preconnected open subset of their common source agree everywhere on it. -/
theorem localIsometry_agrees_on_preconnected [T2Space N]
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e₁ e₂ : OpenPartialHomeomorph M N}
    (iso₁ : G.IsLocalIsometry H e₁) (iso₂ : G.IsLocalIsometry H e₂)
    {U : Set M} (oU : IsOpen U) (pU : IsPreconnected U)
    (sub₁ : U ⊆ e₁.source) (sub₂ : U ⊆ e₂.source)
    {p : M} (hp : p ∈ U) (heq : e₁ p = e₂ p)
    (hd : mfderiv I₀ I₀ e₁ p = heq ▸ mfderiv I₀ I₀ e₂ p) :
    EqOn (e₁ : M → N) (e₂ : M → N) U := by
  let A : Set M := {x ∈ U | ∃ h : e₁ x = e₂ x, mfderiv I₀ I₀ e₁ x = h ▸ mfderiv I₀ I₀ e₂ x}
  let B : Set M := U \ A
  have oA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, hx, hdx⟩
    have hgerm := localIsometry_agrees_of_first_jet iso₁ iso₂ (sub₁ hxU) (sub₂ hxU) hx hdx
    filter_upwards [oU.mem_nhds hxU, eventually_eventually_nhds.mpr hgerm] with z hzU hgz
    refine ⟨hzU, hgz.self_of_nhds, ?_⟩
    have hgz' : (e₁ : M → N) =ᶠ[𝓝 z] (e₂ : M → N) := hgz
    have hmf := hgz'.mfderiv_eq (I := I₀) (I' := I₀)
    have haux : ∀ {q₁ q₂ : N} (hq : q₁ = q₂)
        (L₁ : TangentSpace I₀ z →L[ℝ] TangentSpace I₀ q₁)
        (L₂ : TangentSpace I₀ z →L[ℝ] TangentSpace I₀ q₂),
        L₁ = (tangentSpaceCast I₀ q₂ q₁ : TangentSpace I₀ q₂ →L[ℝ] TangentSpace I₀ q₁).comp L₂ → L₁ = hq ▸ L₂ := by
      rintro _ _ rfl _ _ h; exact h.trans (ContinuousLinearMap.ext fun _ => rfl)
    exact haux hgz'.self_of_nhds (mfderiv I₀ I₀ e₁ z) (mfderiv I₀ I₀ e₂ z) hmf
  have oB : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, hxnot⟩
    by_cases hval : e₁ x = e₂ x
    · -- Since `x ∉ A`, their differentials differ; by continuity of tangent maps, they stay distinct.
      have hdne : mfderiv I₀ I₀ e₁ x ≠ hval ▸ mfderiv I₀ I₀ e₂ x := fun h => hxnot ⟨hxU, hval, h⟩
      have hne_vec : ∃ v : TangentSpace I₀ x,
          mfderiv I₀ I₀ e₁ x v ≠ (hval ▸ mfderiv I₀ I₀ e₂ x) v := by
        by_contra! hall
        exact hdne (ContinuousLinearMap.ext hall)
      obtain ⟨v, hv⟩ := hne_vec
      let c := chartAt E x
      have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas x
      have hxc : x ∈ c.source := mem_chart_source E x
      let V : (z : M) → TangentSpace I₀ z := AtlasChart.field c (mvfderiv I₀ c x v)
      have hVx : V x = v := by
        apply (AtlasChart.deriv_invertible c hc hxc).injective
        exact AtlasChart.push_field c hc (mvfderiv I₀ c x v) hxc
      have hV_cont : ContinuousAt (fun z => TotalSpace.mk' E z (V z)) x :=
        (AtlasChart.field_smooth c hc (mvfderiv I₀ c x v) hxc).continuousAt
      have ht₁ : ContinuousAt (fun z => tangentMap I₀ I₀ (e₁ : M → N) ⟨z, V z⟩) x :=
        ((iso₁.1.contMDiffAt (e₁.open_source.mem_nhds (sub₁ hxU))).continuousAt_tangentMap
          (by simp)).comp hV_cont
      have ht₂ : ContinuousAt (fun z => tangentMap I₀ I₀ (e₂ : M → N) ⟨z, V z⟩) x :=
        ((iso₂.1.contMDiffAt (e₂.open_source.mem_nhds (sub₂ hxU))).continuousAt_tangentMap
          (by simp)).comp hV_cont
      have htm_eq : ∀ {q₁ q₂ : N} (hq : q₁ = q₂)
          (L₁ : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ q₁)
          (L₂ : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ q₂),
          (⟨q₁, L₁ (V x)⟩ : TangentBundle I₀ N) = ⟨q₂, L₂ (V x)⟩ → L₁ (V x) = (hq ▸ L₂) (V x) := by
        rintro _ _ rfl _ _ h; exact congrArg TotalSpace.snd h
      have hne_tb : tangentMap I₀ I₀ (e₁ : M → N) ⟨x, V x⟩ ≠
          tangentMap I₀ I₀ (e₂ : M → N) ⟨x, V x⟩ := fun he =>
        hv (hVx ▸ htm_eq hval (mfderiv I₀ I₀ e₁ x) (mfderiv I₀ I₀ e₂ x) he)
      let c' := chartAt E (e₁ x)
      have hc' : c' ∈ IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas (e₁ x)
      have hq' : e₁ x ∈ c'.source := mem_chart_source E (e₁ x)
      have hq'₂ : e₂ x ∈ c'.source := hval ▸ hq'

      have hπ_cont : ∀ (e : OpenPartialHomeomorph M N) (iso : G.IsLocalIsometry H e)
          (hx_e : x ∈ e.source) (hxe' : e x ∈ c'.source),
          ContinuousAt (fun z => mvfderiv I₀ c' (e z) (mfderiv I₀ I₀ e z (V z))) x := fun e iso hx_e hxe' => by
        have htm : ContinuousAt (fun z => tangentMap I₀ I₀ (e : M → N) ⟨z, V z⟩) x :=
          ((iso.1.contMDiffAt (e.open_source.mem_nhds hx_e)).continuousAt_tangentMap (by simp)).comp hV_cont
        have hc_tm : ContinuousAt (tangentMap I₀ I₀ (c' : N → E)) (tangentMap I₀ I₀ (e : M → N) ⟨x, V x⟩) :=
          (contMDiffAt_of_mem_maximalAtlas hc' hxe').continuousAt_tangentMap (by simp)
        have hsnd : ContinuousAt (fun tb : TangentBundle I₀ E => tb.2)
            (tangentMap I₀ I₀ (c' : N → E) (tangentMap I₀ I₀ (e : M → N) ⟨x, V x⟩)) :=
          (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E I₀).continuous.continuousAt
        let F : TangentBundle I₀ N → E := fun tb => (tangentMap I₀ I₀ (c' : N → E) tb).2
        let g : M → TangentBundle I₀ N := fun z => tangentMap I₀ I₀ (e : M → N) ⟨z, V z⟩
        exact (show ContinuousAt F (g x) from hsnd.comp hc_tm).comp (show ContinuousAt g x from htm)
      have hne_E : mvfderiv I₀ c' (e₁ x) (mfderiv I₀ I₀ e₁ x (V x)) ≠
          mvfderiv I₀ c' (e₂ x) (mfderiv I₀ I₀ e₂ x (V x)) := by
        intro heqE
        have hsame : ∀ {q₁ q₂ : N} (hq : q₁ = q₂) (hq1 : q₁ ∈ c'.source)
            (L₁ : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ q₁)
            (L₂ : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ q₂),
            mvfderiv I₀ c' q₁ (L₁ (V x)) = mvfderiv I₀ c' q₂ (L₂ (V x)) →
            L₁ (V x) = (hq ▸ L₂) (V x) := by
          rintro _ _ rfl hq1 _ _ h
          exact (AtlasChart.deriv_invertible c' hc' hq1).injective h
        exact hv (hVx ▸ hsame hval hq' (mfderiv I₀ I₀ e₁ x) (mfderiv I₀ I₀ e₂ x) heqE)
      clear hne_tb ht₁ ht₂ htm_eq
      have hpc₁ := hπ_cont e₁ iso₁ (sub₁ hxU) hq'
      have hpc₂ := hπ_cont e₂ iso₂ (sub₂ hxU) hq'₂
      have hev_ne : ∀ᶠ z in 𝓝 x, mvfderiv I₀ c' (e₁ z) (mfderiv I₀ I₀ e₁ z (V z)) ≠
          mvfderiv I₀ c' (e₂ z) (mfderiv I₀ I₀ e₂ z (V z)) := by
        obtain ⟨O₁, O₂, hO₁, hO₂, hm₁, hm₂, hdisj⟩ := t2_separation hne_E
        filter_upwards [hpc₁ (hO₁.mem_nhds hm₁), hpc₂ (hO₂.mem_nhds hm₂)] with z h1 h2 he
        exact Set.disjoint_left.mp hdisj h1 (by change mvfderiv I₀ c' (e₁ z) (mfderiv I₀ I₀ e₁ z (V z)) ∈ O₂; rw [he]; exact h2)
      filter_upwards [oU.mem_nhds hxU, hev_ne] with z hzU hnez
      refine ⟨hzU, fun ⟨_, hzval, hzhd⟩ => hnez ?_⟩
      have hsame' : ∀ {q₁ q₂ : N} (hq : q₁ = q₂)
          (L₁ : TangentSpace I₀ z →L[ℝ] TangentSpace I₀ q₁)
          (L₂ : TangentSpace I₀ z →L[ℝ] TangentSpace I₀ q₂),
          L₁ = hq ▸ L₂ → mvfderiv I₀ c' q₁ (L₁ (V z)) = mvfderiv I₀ c' q₂ (L₂ (V z)) := by
        rintro _ _ rfl _ _ rfl; rfl
      exact hsame' hzval (mfderiv I₀ I₀ e₁ z) (mfderiv I₀ I₀ e₂ z) hzhd
    · obtain ⟨O₁, O₂, hO₁, hO₂, hm₁, hm₂, hdisj⟩ := t2_separation hval
      have hc₁ := (iso₁.1.contMDiffAt (e₁.open_source.mem_nhds (sub₁ hxU))).continuousAt
      have hc₂ := (iso₂.1.contMDiffAt (e₂.open_source.mem_nhds (sub₂ hxU))).continuousAt
      filter_upwards [oU.mem_nhds hxU, hc₁ (hO₁.mem_nhds hm₁), hc₂ (hO₂.mem_nhds hm₂)] with z hzU h1 h2
      exact ⟨hzU, fun ⟨_, hzval, _⟩ => Set.disjoint_left.mp hdisj h1 (hzval ▸ h2)⟩
  have hcov : U ⊆ A ∪ B := fun x hx => by
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hdisj : ¬ (U ∩ (A ∩ B)).Nonempty := by
    rintro ⟨_, _, ha, _, hna⟩
    exact hna ha
  have hne : (U ∩ A).Nonempty := ⟨p, hp, hp, heq, hd⟩
  have hBempty : ¬ (U ∩ B).Nonempty := fun hBne => hdisj (pU A B oA oB hcov hne hBne)
  intro x hx
  by_contra hne_x
  exact hBempty ⟨x, hx, hx, fun ⟨_, hxval, _⟩ => hne_x hxval⟩

end

end TruthMines.Core.Geometry.Lorentzian.MGHD

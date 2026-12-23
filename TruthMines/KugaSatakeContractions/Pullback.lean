module

public import TruthMines.KugaSatakeContractions.Simplicity
public import TruthMines.KugaSatakeContractions.EvenCoefficients

/-!
# Pullback along a general Hodge isomorphism

After rotating the target frame, pulling back the target polarization gives
aligned frames. The isometry from the pullback induces rational Hodge maps
of weight one, inverse to one another.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

def pull (r : QuadraticForm ℚ W) (f : V ≃ₗ[ℚ] W) :
    (r.comp f.toLinearMap).IsometryEquiv r where
  __ := f
  map_app' _ := rfl

theorem real_isometry_value (f : q.IsometryEquiv r) (x : Space V) :
    realForm r ((LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv) x) = realForm q x := by
  have e : (realForm r).comp ((LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv)).toLinearMap = realForm q := by
    apply baseChange_ext
    intro v
    change realForm r ((LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv) (1 ⊗ₜ[ℚ] v)) = realForm q (inc v)
    rw [LinearEquiv.baseChange_tmul]
    change realForm r (inc (f v)) = realForm q (inc v)
    rw [realForm_inc, realForm_inc, f.map_app]
  exact DFunLike.congr_fun e x

def realLift (f : q.IsometryEquiv r) : (realForm q).IsometryEquiv (realForm r) where
  __ := (LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv)
  map_app' := real_isometry_value f

theorem realLift_inc (f : q.IsometryEquiv r) (v : V) :
    realLift f (inc v) = inc (f v) :=
  LinearEquiv.baseChange_tmul ℚ ℝ V W (e := f.toLinearEquiv) 1 v

theorem isometry_tensor (f : q.IsometryEquiv r) (d : W) (x : V) (c : even q) :
    Spin.kappa q (f.symm d) x c = (Spin.evenEquiv f).symm
      (Spin.kappa r d (f x) (Spin.evenEquiv f c)) := by
  have he := Spin.natural f (f.symm d) x c
  rw [f.apply_symm_apply, Spin.evenEquiv_symm] at he
  exact he.symm

end Descent

end KS

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

theorem realize_isometry (f : q.IsometryEquiv r) (c : even q) :
    Spin.evenEquiv (realLift f) (realize q c) = realize r (Spin.evenEquiv f c) := by
  have e : ((Spin.evenEquiv (realLift f)).toAlgHom.restrictScalars ℚ).comp (realize q) =
      (realize r).comp (Spin.evenEquiv f).toAlgHom := by
    ext x y : 4
    change Spin.evenEquiv (realLift f) (realize q ((even.ι q).bilin x y)) =
      realize r (Spin.evenEquiv f ((even.ι q).bilin x y))
    rw [realize_pair, Spin.evenEquiv_ι, Spin.evenEquiv_ι, realLift_inc, realLift_inc, realize_pair]
  exact DFunLike.congr_fun e c

def forward (f : q.IsometryEquiv r)
    (h : Spin.evenEquiv (realLift f) P.volume = T.volume) : HodgeHom P T where
  rational := (Spin.evenEquiv f).toLinearMap
  realMap := (Spin.evenEquiv (realLift f)).toLinearMap
  agrees := realize_isometry f
  intertwines c := by
    change Spin.evenEquiv (realLift f) (P.volume * c) =
      T.volume * Spin.evenEquiv (realLift f) c
    rw [map_mul, h]

def inverse (f : q.IsometryEquiv r)
    (h : Spin.evenEquiv (realLift f) P.volume = T.volume) : HodgeHom T P where
  rational := (Spin.evenEquiv f).symm.toLinearMap
  realMap := (Spin.evenEquiv (realLift f)).symm.toLinearMap
  agrees c := by
    apply (Spin.evenEquiv (realLift f)).injective
    change Spin.evenEquiv (realLift f) ((Spin.evenEquiv (realLift f)).symm (realize r c)) =
      Spin.evenEquiv (realLift f) (realize q ((Spin.evenEquiv f).symm c))
    rw [AlgEquiv.apply_symm_apply, realize_isometry, AlgEquiv.apply_symm_apply]
  intertwines c := by
    change (Spin.evenEquiv (realLift f)).symm (T.volume * c) =
      P.volume * (Spin.evenEquiv (realLift f)).symm c
    rw [map_mul, ← h, AlgEquiv.symm_apply_apply]

variable {X : Type*} [AddCommGroup X] [Module ℚ X]
  {s : QuadraticForm ℚ X} {B : Frame (realForm s)}

def compose (L : HodgeHom T B) (F : HodgeHom P T) : HodgeHom P B where
  rational := L.rational.comp F.rational
  realMap := L.realMap.comp F.realMap
  agrees c := by rw [LinearMap.comp_apply, LinearMap.comp_apply, F.agrees, L.agrees]
  intertwines c := by rw [LinearMap.comp_apply, LinearMap.comp_apply, F.intertwines, L.intertwines]

theorem project_hom (F : HodgeHom P T) (φ : Coeff) (x : even (realForm q)) :
    project r φ (F.realMap x) = F.rational (project q φ x) := by
  induction x using induction_even with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | pure a c => rw [map_smul, F.agrees, project_pure, project_pure, map_smul]

theorem hom_commutes (F : HodgeHom P T) : Commutes P T F.rational := by
  intro φ c
  have h := congrArg (project r φ) (F.intertwines (realize q c))
  rw [project_hom, Frame.J_apply, Frame.J_apply, F.agrees, project_right, project_right] at h
  exact h

end Descent

end KS

namespace KS

open CliffordAlgebra

section Real

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {q : QuadraticForm ℝ U} {r : QuadraticForm ℝ Z}

namespace Frame

variable {q' : QuadraticForm ℝ U} {P : Frame q} {T : Frame r}

theorem align_isometry (g : q'.IsometryEquiv r) (h : P.Morphism T g.toLinearEquiv.toLinearMap)
    (ht : T.NegativeComplement) :
    ∃ B : Frame q', Nonempty (P.Aligned B) ∧ B.NegativeComplement ∧
      Spin.evenEquiv g B.volume = T.volume := by
  have gi : Function.Injective g := g.injective
  obtain ⟨a, b, hx, hy⟩ := h.1
  change g P.x = a • T.x + b • T.y at hx
  change g P.y = (-b) • T.x + a • T.y at hy
  have hn : 0 < a ^ 2 + b ^ 2 := by
    by_contra! he
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    have hz : P.x = 0 := by
      apply gi
      rw [hx, ha, hb, zero_smul, zero_smul, add_zero, map_zero]
    have := P.first
    rw [hz, map_zero] at this
    exact zero_ne_one this
  let s := (Real.sqrt (a ^ 2 + b ^ 2))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hn)
  have hu : (s * a) ^ 2 + (s * b) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, ← mul_add]
    unfold s
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  let R := T.turn (s * a) (s * b) hu
  refine ⟨R.push g.symm, ⟨⟨s, hs, ?_, ?_, ?_⟩⟩, push_index (turn_index ht hu) g.symm, ?_⟩
  · change g.symm ((s * a) • T.x + (s * b) • T.y) = _
    apply gi
    rw [g.apply_symm_apply, map_smul, hx, smul_add, smul_smul, smul_smul]
  · change g.symm ((-(s * b)) • T.x + (s * a) • T.y) = _
    apply gi
    rw [g.apply_symm_apply, map_smul, hy, smul_add, smul_smul, smul_smul, mul_neg]
  · intro z ex ey
    obtain ⟨e₁, e₂⟩ := h.2 z ex ey
    change QuadraticMap.polar q' (g.symm R.x) z = 0 ∧ QuadraticMap.polar q' (g.symm R.y) z = 0
    rw [push_polar, push_polar]
    exact T.turn_perp hu (g z) e₁ e₂
  · rw [← volume_push, Spin.evenEquiv_symm, AlgEquiv.apply_symm_apply]
    exact T.turn_volume hu

end Frame

end Real

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

theorem align_pull (f : V ≃ₗ[ℚ] W) (h : HodgeMap P T f.toLinearMap)
    (ht : T.NegativeComplement) :
    ∃ B : Frame (realForm (r.comp f.toLinearMap)), Nonempty (P.Aligned B) ∧ B.NegativeComplement ∧
      Spin.evenEquiv (realLift (pull r f)) B.volume = T.volume :=
  Frame.align_isometry (P := P) (realLift (pull r f)) h ht

end Descent

end KS

end TruthMines.KugaSatakeContractions

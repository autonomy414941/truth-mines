module

public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskCalculus
public import TruthMines.Results.SubextremalKerrHorizonGluing.TestedOperators

/-!
# Differentiation of moving evaluation on a stereographic disk
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Disk


open Superposition ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false

variable {s : ℕ}

def slope (s : ℕ) (b : Bool) :
    (SphereH s →L[ℝ] ℝ) →L[ℝ] Pt2 →L[ℝ] SphereH (s+1) →L[ℝ] ℝ :=
  ((smulRightL ℝ Pt2 _ (fst ℝ ℝ ℝ)).comp
    ((compL ℝ _ _ ℝ).flip (angular s b true))) +
  ((smulRightL ℝ Pt2 _ (snd ℝ ℝ ℝ)).comp
    ((compL ℝ _ _ ℝ).flip (angular s b false)))

lemma eval_incl {r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (b : Bool)
    (p : Pt2) (u : SphereH s) :
    eval hr b p (sphereIncl s r hrs u) = eval (hr.trans hrs) b p u := by
  have h : (eval hr b p).comp (sphereIncl s r hrs) = eval (hr.trans hrs) b p := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    simp
  exact DFunLike.congr_fun h u

lemma slope_spec (hs : 2 ≤ s) (b : Bool) (p : Pt2) (hp : p ∈ stereoDisk2 4)
    (u : SphereH (s+1)) :
    HasFDerivAt (fun q => eval (s := s+1) (by omega) b q u)
      ((slope s b (eval hs b p)).flip u) p := by
  have h := (contDiffOn_evalChartH_stereoDisk2_four (k := 1) (s := s+1)
    (by omega) u b).contDiffAt ((isOpen 4).mem_nhds hp)
  have e : fderiv ℝ (evalChartH (s+1) (by omega) u b) p =
      (slope s b (eval hs b p)).flip u := by
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_pt2_apply]
    change _ = v.1 * eval hs b p (angular s b true u) +
      v.2 * eval hs b p (angular s b false u)
    rw [eval_angular _ _ _ _ hp, eval_angular _ _ _ _ hp]
    rfl
  simp only [eval_apply, ← e]
  exact (h.differentiableAt (by simp)).hasFDerivAt

lemma bound_map {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : W →L[ℝ] Z)
    {g : Pt2 → W} (h : ∀ p, ‖g p‖ ≤ sphereSupConst) :
    ∃ C : ℝ, ∀ p, ‖L (g p)‖ ≤ C :=
  ⟨‖L‖ * sphereSupConst, fun p => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h p) (norm_nonneg _))⟩

lemma smooth_map {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : W →L[ℝ] Z)
    {g : Pt2 → W} {k : WithTop ℕ∞} (h : ContDiffOn ℝ k g (stereoDisk2 4)) :
    ContDiffOn ℝ k (fun p => L (g p)) (stereoDisk2 4) :=
  L.contDiff.comp_contDiffOn h

section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Pt2 → V →L[ℝ] ℝ}
    (L : W →L[ℝ] Pt2 →L[ℝ] V →L[ℝ] ℝ) {g : Pt2 → W}
    (hd : ∀ p ∈ stereoDisk2 4, ∀ u : V, HasFDerivAt (fun q => f q u) ((L (g p)).flip u) p)

include hd

lemma bounded_to_continuous (h : ∀ p, ‖g p‖ ≤ sphereSupConst) :
    ContinuousOn f (stereoDisk2 4) :=
  (bound_map (Z := Pt2 →L[ℝ] V →L[ℝ] ℝ) L h).elim fun C hC =>
    Parametric.continuous_tested (D := fun p => L (g p)) hd (isOpen 4)
      (C := C) (fun p _ => hC p)

lemma smooth_succ {k : ℕ} (h : ContDiffOn ℝ (k : WithTop ℕ∞) g (stereoDisk2 4)) :
    ContDiffOn ℝ ((k+1 : ℕ) : WithTop ℕ∞) f (stereoDisk2 4) := by
  have hc := smooth_map (Z := Pt2 →L[ℝ] V →L[ℝ] ℝ) L h
  have hd' {x : Pt2} (hx : x ∈ stereoDisk2 4) :=
    Parametric.derivative_tested (D := fun p => L (g p)) hd (isOpen 4) hc.continuousOn hx
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen 4)]
  exact ⟨fun x hx => (hd' hx).differentiableAt.differentiableWithinAt, by simp,
    hc.congr fun x hx => (hd' hx).fderiv⟩

end

lemma norm_eval (hs : 2 ≤ s) (b : Bool) (p : Pt2) :
    ‖eval hs b p‖ ≤ sphereSupConst := by
  apply opNorm_le_bound _ sphereSupConst_nonneg
  intro u
  rw [Real.norm_eq_abs, eval_apply]
  exact abs_evalChartH_le_sphereSupConst hs u b p

lemma eval_continuous_step (hs : 2 ≤ s) (b : Bool) :
    ContinuousOn (eval (s := s+1) (by omega) b) (stereoDisk2 4) :=
  bounded_to_continuous (V := SphereH (s+1)) (W := SphereH s →L[ℝ] ℝ)
    (f := eval (s := s+1) (by omega) b) (slope s b) (g := eval hs b)
    (slope_spec hs b) (norm_eval hs b)

lemma eval_step {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Pt2 → V →L[ℝ] ℝ) (g : Pt2 → Z →L[ℝ] ℝ)
    (L : (Z →L[ℝ] ℝ) →L[ℝ] Pt2 →L[ℝ] V →L[ℝ] ℝ)
    (hd : ∀ p ∈ stereoDisk2 4, ∀ u : V, HasFDerivAt (fun q => f q u) ((L (g p)).flip u) p)
    (k : ℕ) (ih : ContDiffOn ℝ (k : WithTop ℕ∞) g (stereoDisk2 4)) :
    ContDiffOn ℝ ((k+1 : ℕ) : WithTop ℕ∞) f (stereoDisk2 4) :=
  smooth_succ (V := V) (W := Z →L[ℝ] ℝ) (f := f) L (g := g) (k := k) hd ih

lemma eval_smooth_step (hs : 2 ≤ s) (b : Bool) (k : ℕ)
    (ih : ContDiffOn ℝ (k : WithTop ℕ∞) (eval hs b) (stereoDisk2 4)) :
    ContDiffOn ℝ ((k+1 : ℕ) : WithTop ℕ∞) (eval (s := s+1) (by omega) b) (stereoDisk2 4) :=
  eval_step (V := SphereH (s+1)) (Z := SphereH s)
    (eval (s := s+1) (by omega) b) (eval hs b) (slope s b) (slope_spec hs b) k ih

theorem smooth_eval (k : ℕ) (hs : k + 3 ≤ s) (b : Bool) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (eval (s := s) (by omega) b) (stereoDisk2 4) := by
  induction k generalizing s with
  | zero =>
    cases s with
    | zero => omega
    | succ s =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact eval_continuous_step (by omega) b
  | succ k ih =>
    cases s with
    | zero => omega
    | succ s => exact eval_smooth_step (by omega) b k (ih (by omega))

end TruthMines.SubextremalKerrHorizonGluing.Disk

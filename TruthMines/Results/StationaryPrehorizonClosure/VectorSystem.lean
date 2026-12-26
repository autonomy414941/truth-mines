module

public import TruthMines.Results.StationaryPrehorizonClosure.LocalBounds
public import TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # The horizontal first-order system in a finite-dimensional Hilbert space -/

open Asymptotics
open scoped RealInnerProductSpace

def rot : DataSpace →L[ℝ] DataSpace := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

lemma rot_apply (z : DataSpace) : rot z = Complex.I • z := rfl

lemma rot_norm (v : DataSpace) : ‖rot v‖ = ‖v‖ := by
  simp [rot_apply, norm_smul]

lemma rot_rot (v : DataSpace) : rot (rot v) = -v := by
  rw [rot_apply, rot_apply, smul_smul, Complex.I_mul_I, neg_smul, one_smul]

lemma rot_skew : HorizontalDisk.IsSkew rot := by
  intro x y
  have he : ∀ w v, ⟪rot w, rot v⟫ = ⟪w, v⟫ := by
    intro w v
    have hz := rot_norm (w + v)
    rw [map_add] at hz
    have ht := congrArg (fun r : ℝ => r^2) hz
    simp only [norm_add_sq_real, rot_norm] at ht
    linarith
  have hi := he x (rot y)
  rw [rot_rot, inner_neg_right, real_inner_comm y (rot x)] at hi
  exact hi.symm

def realAt (i : Ix) : DataSpace →L[ℝ] ℝ :=
  Complex.reCLM.comp (PiLp.proj 2 (fun _ : Ix => ℂ) i)

def imagAt (i : Ix) : DataSpace →L[ℝ] ℝ :=
  Complex.imCLM.comp (PiLp.proj 2 (fun _ : Ix => ℂ) i)

theorem realAt_rot (i : Ix) (v : DataSpace) : realAt i (rot v) = -imagAt i v := by
  change (Complex.I * v i).re = -(v i).im
  simp

theorem imagAt_rot (i : Ix) (v : DataSpace) : imagAt i (rot v) = realAt i v := by
  change (Complex.I * v i).im = (v i).re
  simp

theorem norm_le_sum_coord (v : DataSpace) :
    ‖v‖ ≤ ∑ i, (‖realAt i v‖ + ‖imagAt i v‖) := by
  apply le_trans (b := ∑ i, ‖v i‖)
  · rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg (fun i _ => norm_nonneg _), ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)
  exact Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (v i)

lemma vec_bound {M D : Type*} [NormedAddCommGroup D]
    {f : M → DataSpace} {b : M → D} {l : Filter M}
    (hr : ∀ i, (fun x => realAt i (f x)) =O[l] b)
    (hi : ∀ i, (fun x => imagAt i (f x)) =O[l] b) : f =O[l] b := by
  have ht (i : Ix) := (hr i).norm_left.add (hi i).norm_left
  have hs : (fun x => ∑ i, (‖realAt i (f x)‖ + ‖imagAt i (f x)‖)) =O[l] b := by
    simp only [Fin.sum_univ_four]
    exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
  refine (isBigO_of_le l ?_).trans hs
  intro x
  exact (norm_le_sum_coord (f x)).trans (le_abs_self _)

def action (L : Rows) (F : Vec4 → DataSpace) (p : Vec4) :=
  ∑ i, L i p • fderiv ℝ F p (basisVec4 i.succ)

def system (g : Sym2Field4) (k : ℝ) (p : Vec4) :=
  action (reL g) (state g k) p + rot (action (imL g) (state g k) p)

lemma projection_action {F : Vec4 → DataSpace} {p : Vec4}
    (hf : DifferentiableAt ℝ F p) (L : Rows) (φ : DataSpace →L[ℝ] ℝ) :
    φ (action L F p) = act L (fun q => φ (F q)) p := by
  unfold act action dot part pderiv4
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change φ (L i p • _) = L i p * fderiv ℝ (φ ∘ F) p (basisVec4 i.succ)
  rw [map_smul, (φ.hasFDerivAt.comp p hf.hasFDerivAt).fderiv]
  rfl

lemma real_action {F : Vec4 → DataSpace} {p : Vec4} (hf : DifferentiableAt ℝ F p)
    (L : Rows) (i : Ix) : realAt i (action L F p) = act L (fun q => realAt i (F q)) p :=
  projection_action hf L _

def complexify (a b : ℝ) : ℂ := ⟨a,b⟩

lemma smoothComplex {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {p : M} {a b : M → ℝ}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun x => complexify (a x) (b x)) p := by
  have he (x : M) : complexify (a x) (b x) =
      Complex.ofRealCLM (a x) + Complex.ofRealCLM (b x) * Complex.I := by
    exact (Complex.re_add_im (complexify (a x) (b x))).symm
  simp_rw [he]
  fun_prop

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4}

namespace Stationary
variable (h : Stationary g U)
include h

theorem smoothMass (hp : p ∈ U) (k : ℝ) : ContDiffAt ℝ ∞ (mass g) (k,p) := by
  have hs : ∀ f : Vec4 → ℝ, ContDiffAt ℝ ∞ f p → ContDiffAt ℝ ∞ (fun z : Base => f z.2) (k,p) := by
    intro f hf
    exact hf.comp (k,p) (contDiffAt_snd : ContDiffAt ℝ ∞ (@Prod.snd ℝ Vec4) (k,p))
  apply (contDiffAt_piLp 2).mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    change ContDiffAt ℝ ∞ (fun z : Base => Complex.ofRealCLM (X g z.2)) (k,p)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp (k,p) (hs (X g) (h.smoothα hp 0))
  | succ i =>
    change ContDiffAt ℝ ∞ (fun z : Base => complexify (P g z.1 i z.2) (W g i z.2)) (k,p)
    exact smoothComplex ((hs (Xd g i.succ) (h.smoothPart hp i.succ 0)).add
      (contDiffAt_fst.mul (hs _ (h.smoothα hp i.succ)))) (hs _ (h.smoothW hp i))

theorem smoothState (hp : p ∈ U) (k : ℝ) : ContDiffAt ℝ ∞ (state g k) p :=
  (h.smoothMass hp k).comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem system_re (hp : p ∈ U) (k : ℝ) (i : Jx) :
    realAt i.succ (system g k p) =
    act (reL g) (P g k i) p - act (imL g) (W g i) p := by
  have hd := (h.smoothState hp k).differentiableAt (by simp)
  unfold system
  rw [map_add, realAt_rot, projection_action hd, projection_action hd, sub_eq_add_neg]
  rfl

theorem system_im (hp : p ∈ U) (k : ℝ) (i : Jx) :
    imagAt i.succ (system g k p) =
    act (reL g) (W g i) p + act (imL g) (P g k i) p := by
  have hd := (h.smoothState hp k).differentiableAt (by simp)
  unfold system
  rw [map_add, imagAt_rot, projection_action hd, projection_action hd]
  rfl


theorem system_X (hp : p ∈ U) (k : ℝ) :
    realAt 0 (system g k p) = u g 1 p + shift g p * u g 2 p ∧
    imagAt 0 (system g k p) = scale g p * u g 2 p := by
  have hd := (h.smoothState hp k).differentiableAt (by simp)
  have hr : (fun q => realAt 0 (state g k q)) = X g := rfl
  have hi : (fun q => imagAt 0 (state g k q)) = (fun _ => (0:ℝ)) := rfl
  have hz : ∀ L : Rows, act L (fun _ => 0) p = 0 := by
    intro L
    simp [act, dot, part, pderiv4]
  unfold system
  rw [map_add, map_add, imagAt_rot, realAt_rot, projection_action hd,
    projection_action hd, projection_action hd, projection_action hd, hr, hi, hz, hz,
    neg_zero, add_zero, zero_add]
  unfold act
  rw [dot_reL, dot_imL]
  exact ⟨rfl,rfl⟩

theorem boundSystem (hr : Regular g U p) (k : ℝ) :
    (fun z : Base => system g z.1 z.2) =O[𝓝 (k,p)] mass g := by
  apply vec_bound
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine ((h.boundU hr k 0).add
        (mul_base (h.smoothShift hr).continuousAt (h.boundU hr k 1))).congr' ?_ .rfl
      filter_upwards [h.base_nhds hr k] with y hy using (h.system_X hy.mem y.1).1.symm
    | succ i =>
      refine (h.bound_real hr k i).congr' ?_ .rfl
      filter_upwards [h.base_nhds hr k] with y hy using (h.system_re hy.mem y.1 i).symm
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine (mul_base (h.smoothScale hr).continuousAt (h.boundU hr k 1)).congr' ?_ .rfl
      filter_upwards [h.base_nhds hr k] with y hy using (h.system_X hy.mem y.1).2.symm
    | succ i =>
      refine (h.bound_imag hr k i).congr' ?_ .rfl
      filter_upwards [h.base_nhds hr k] with y hy using (h.system_im hy.mem y.1 i).symm

theorem system_zero_of_zero (hr : Regular g U p) {k : ℝ}
    (hz : state g k p = 0) : system g k p = 0 := by
  obtain ⟨_,he⟩ := (h.boundSystem hr k).bound
  have hy : mass g (k,p) = 0 := hz
  simpa [hy] using he.self_of_nhds

end Stationary

theorem action_reL (g : Sym2Field4) (F : Vec4 → DataSpace) (p : Vec4) :
    action (reL g) F p = fderiv ℝ F p (H g 1 p) +
      shift g p • fderiv ℝ F p (H g 2 p) := by
  simp [action, reL, Fin.sum_univ_three, H, map_add, map_smul]
  module

theorem action_imL (g : Sym2Field4) (F : Vec4 → DataSpace) (p : Vec4) :
    action (imL g) F p = scale g p • fderiv ℝ F p (H g 2 p) := by
  simp [action, imL, Fin.sum_univ_three, H, map_add, map_smul]
  module

theorem system_eq (g : Sym2Field4) (k : ℝ) (p : Vec4) :
    system g k p = fderiv ℝ (state g k) p (H g 1 p) +
      shift g p • fderiv ℝ (state g k) p (H g 2 p) +
      scale g p • rot (fderiv ℝ (state g k) p (H g 2 p)) := by
  rw [system, action_reL, action_imL, map_smul]

end TruthMines.Results.StationaryPrehorizonClosure

module

public import TruthMines.Results.WeylBlackLens.Statement.Fields
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The area trace and commutator identities in the interior
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

def flux (w : Weyl) (a : Fin 2) : Plane → Mat := ![w.U,w.V] a

def logRate (w : Weyl) (a : Fin 2) (q : Plane) := q.1⁻¹ • w.flux a q

def dg (w : Weyl) (a : Fin 2) (q : Plane) := w.logRate a q * w.g q

theorem interior (S : Finset ℝ) (hp : 0 < p.1) : smoothPoint S p :=
  ⟨hp.le,fun he => (hp.ne' he).elim⟩

theorem nearby (hp : 0 < p.1) : ∀ᶠ q in 𝓝 p, 0 < q.1 :=
  continuous_fst.continuousAt.eventually (lt_mem_nhds hp)

theorem Chart.unit (h : w.Chart S) (hp : 0 < p.1) : IsUnit (w.g p).det := by
  rw [h.area p hp,isUnit_iff_ne_zero]
  have ht : 0 < p.1^2 := by positivity
  exact div_ne_zero (neg_ne_zero.mpr ht.ne') (by norm_num)

theorem Chart.diff_g (h : w.Chart S) (hp : 0 < p.1) : DifferentiableAt ℝ w.g p :=
  (h.gram p hp).differentiableAt

theorem Chart.diff_flux (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    DifferentiableAt ℝ (w.flux a) p := by
  fin_cases a
  · exact (h.Ujet p (interior S hp)).differentiableAt
  · exact (h.Vjet p (interior S hp)).differentiableAt

theorem Chart.diff_log (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    DifferentiableAt ℝ (w.logRate a) p :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).differentiableAt.inv hp.ne').smul (h.diff_flux hp a)

theorem Chart.diff_dg (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    DifferentiableAt ℝ (w.dg a) p := (h.diff_log hp a).mul (h.diff_g hp)

theorem Chart.gram_rate (h : w.Chart S) (hp : 0 < p.1) :
    HasFDerivAt w.g (jet (w.dg 0 p) (w.dg 1 p)) p := by
  simp only [dg,logRate,smul_mul_assoc]
  exact h.gram p hp

theorem jet_dir (Y X : Mat) (a : Fin 2) : jet Y X (dir a) = ![Y,X] a := by
  fin_cases a <;> simp [dir,jet]

theorem Chart.rate_g (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    fderiv ℝ w.g p (dir a) = w.dg a p := by
  rw [(h.gram_rate hp).fderiv,jet_dir]
  fin_cases a <;> rfl

theorem Chart.rate_dg (h : w.Chart S) (hp : 0 < p.1) (a b : Fin 2) :
    fderiv ℝ (w.dg b) p (dir a) =
      w.logRate b p * w.dg a p + fderiv ℝ (w.logRate b) p (dir a) * w.g p := by
  unfold dg
  rw [fderiv_fun_mul' (h.diff_log hp b) (h.diff_g hp),_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,h.rate_g hp]
  rfl

theorem Chart.diff_jet (h : w.Chart S) (hp : 0 < p.1) :
    DifferentiableAt ℝ (fun q => jet (w.dg 0 q) (w.dg 1 q)) p := by
  let Y := ContinuousLinearMap.smulRightL ℝ Plane Mat (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let X := ContinuousLinearMap.smulRightL ℝ Plane Mat (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (Y.differentiableAt.comp p (h.diff_dg hp 0)).add
    (X.differentiableAt.comp p (h.diff_dg hp 1))

theorem Chart.interchange (h : w.Chart S) (hp : 0 < p.1) :
    fderiv ℝ (w.dg 1) p (dir 0) = fderiv ℝ (w.dg 0) p (dir 1) := by
  let J := fun q => jet (w.dg 0 q) (w.dg 1 q)
  have hd : DifferentiableAt ℝ J p := h.diff_jet hp
  have hs := second_derivative_symmetric_of_eventually_of_real
    ((nearby hp).mono fun q hq => h.gram_rate hq) hd.hasFDerivAt (dir 0) (dir 1)
  have he (a : Fin 2) : (fun q => J q (dir a)) = w.dg a := by
    funext q
    dsimp only [J]
    rw [jet_dir]
    fin_cases a <;> rfl
  rw [← he 0,← he 1,fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using! hs

end Weyl

/-! ## Jacobi's formula along normalized Gram paths and the exact traces -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

def entry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)

theorem entry_rate {f : Plane → Mat} (hf : DifferentiableAt ℝ f p) (i j : Fin 3) (v : Plane) :
    fderiv ℝ (fun q => f q i j) p v = fderiv ℝ f p v i j := by
  exact congrArg (fun m : Plane →L[ℝ] ℝ => m v)
    (((entry i j).hasFDerivAt.comp p hf.hasFDerivAt).fderiv)

theorem diff_entry {f : Plane → Mat} (hf : DifferentiableAt ℝ f p) (i j : Fin 3) :
    DifferentiableAt ℝ (fun q => f q i j) p := (entry i j).differentiableAt.comp p hf

theorem det_rate {f : ℝ → Mat} {M : Mat} (h : HasDerivAt f M 0) (he : f 0 = 1) :
    HasDerivAt (fun t => (f t).det) M.trace 0 := by
  have hj (i j : Fin 3) : HasDerivAt (fun t => f t i j) (M i j) 0 :=
    (entry i j).hasFDerivAt.comp_hasDerivAt 0 h
  have t (a b c : Fin 3) := ((hj 0 a).fun_mul (hj 1 b)).fun_mul (hj 2 c)
  have ht := (((((t 0 1 2).sub (t 0 2 1)).sub (t 1 0 2)).add (t 1 2 0)).add
    (t 2 0 1)).sub (t 2 1 0)
  simpa [det_fin_three,he,Matrix.one_apply,Matrix.trace,Fin.sum_univ_succ,add_assoc] using! ht

theorem shift_diff (p v : Plane) : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p

theorem Chart.trace_log (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    (w.logRate a p).trace = 2*(dir a).1/p.1 := by
  let path := fun t : ℝ => p + t • dir a
  have e : path 0 = p := by simp [path]
  have hs : HasDerivAt path (dir a) 0 := shift_diff _ _
  have hu : HasFDerivAt w.g (fderiv ℝ w.g p) (path 0) := by
    rw [e]; exact (h.diff_g hp).hasFDerivAt
  have hg := (hu.comp_hasDerivAt 0 hs).mul_const (w.g p)⁻¹
  rw [h.rate_g hp,dg,mul_assoc,mul_nonsing_inv _ (h.unit hp),mul_one] at hg
  have ht := det_rate hg (by simp [e,mul_nonsing_inv _ (h.unit hp)])
  have hy : HasDerivAt (fun t => (path t).1) (dir a).1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := path 0)).comp_hasDerivAt 0 hs
  have hr := (((hy.pow 2).neg.div_const 4).mul_const (w.g p)⁻¹.det)
  have he := ht.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [hs.continuousAt.eventually (nearby (by rw [e]; exact hp))] with t hq
    simp only [Function.comp_apply,det_mul,h.area _ hq]
    rfl))
  rw [he,e,det_nonsing_inv,Ring.inverse_eq_inv,h.area _ hp]
  norm_num
  field_simp

end Weyl

/-! ## The right-current identity follows from the mixed partials -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

theorem inv_rate {f : Plane → ℝ} (hd : DifferentiableAt ℝ f p) (hn : f p ≠ 0)
    (v : Plane) : fderiv ℝ (fun x => (f x)⁻¹) p v = (-(f p ^ 2)⁻¹) * fderiv ℝ f p v := by
  erw [((hasDerivAt_inv hn).comp_hasFDerivAt p hd.hasFDerivAt).fderiv]
  simp

theorem Chart.rate_log (h : w.Chart S) (hp : 0 < p.1) (a b : Fin 2) :
    fderiv ℝ (w.logRate b) p (dir a) =
      p.1⁻¹ • fderiv ℝ (w.flux b) p (dir a) + (-(p.1^2)⁻¹*(dir a).1) • w.flux b p := by
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  unfold logRate
  rw [fderiv_fun_smul (c := fun q : Plane => q.1⁻¹) (hd.differentiableAt.inv hp.ne') (h.diff_flux hp b)]
  rw [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    inv_rate hd.differentiableAt hp.ne',hd.fderiv]
  rfl

theorem Chart.ddy_dgx (h : w.Chart S) (hp : 0 < p.1) :
    fderiv ℝ (w.dg 1) p (dir 0) =
    (p.1⁻¹ • w.Vy p + (p.1^2)⁻¹ • (w.V p * w.U p - w.V p)) * w.g p := by
  rw [h.rate_dg hp,h.rate_log hp]
  simp only [dg,logRate,flux,cons_val_zero,cons_val_one,(h.Vjet p (interior S hp)).fderiv,
    jet_dir]
  simp only [dir,cons_val_zero,smul_mul_assoc,mul_smul_comm,← mul_assoc,add_mul,sub_mul]
  match_scalars <;> field_simp

theorem Chart.ddx_dgy (h : w.Chart S) (hp : 0 < p.1) :
    fderiv ℝ (w.dg 0) p (dir 1) =
    (p.1⁻¹ • w.Ux p + (p.1^2)⁻¹ • (w.U p * w.V p)) * w.g p := by
  rw [h.rate_dg hp,h.rate_log hp]
  simp only [dg,logRate,flux,cons_val_zero,cons_val_one,(h.Ujet p (interior S hp)).fderiv,
    jet_dir]
  simp only [dir,cons_val_zero,cons_val_one,smul_mul_assoc,mul_smul_comm,← mul_assoc,add_mul]
  match_scalars <;> field_simp
  ring

theorem Chart.current (h : w.Chart S) (p : Plane) (hp : 0 < p.1) :
    p.1 • (w.Vy p - w.Ux p) = w.V p + (w.U p * w.V p - w.V p * w.U p) := by
  have he := h.interchange hp
  rw [h.ddy_dgx hp,h.ddx_dgy hp] at he
  have ht := congrArg (fun M => M * (w.g p)⁻¹) he
  simp only [mul_assoc,mul_nonsing_inv _ (h.unit hp),mul_one] at ht
  have hh := congrArg (fun M => p.1^2 • M) ht
  simp only [smul_add,smul_smul,sq,mul_inv_cancel₀ (mul_ne_zero hp.ne' hp.ne'),
    mul_inv_cancel_right₀ hp.ne',one_smul] at hh
  rw [smul_sub]
  exact sub_eq_iff_eq_add.mpr (by rw [eq_sub_of_add_eq hh]; abel)

end Weyl

end

end TruthMines.Results.WeylBlackLens

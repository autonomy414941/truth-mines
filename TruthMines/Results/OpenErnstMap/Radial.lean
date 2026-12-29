module

public import TruthMines.Results.OpenErnstMap.Curvature
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Integrate the first error on horizontal radial lifts -/

def scalarProjection (a : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    a • (Complex.ofRealCLM.comp Complex.imCLM)

lemma scalar_projection (a z : ℂ) :
    scalarProjection a z = discrepancyTerm a z := rfl

def moment (a b : ℂ) (k : ℕ) (w : Plane) :=
  Complex.ofReal (b * lin a w ^ k).im

def primitive (a b : ℂ) (k : ℕ) (l : ℝ) (w : Plane) :=
  lin a w * moment a b k w * (l / (k+2 : ℂ))

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}
  {k : ℕ} {a b : ℂ}

lemma lin_mul (a : ℂ) (t : ℝ) (w : Plane) : lin a (t • w) = t * lin a w := by
  simp [lin]
  ring

lemma homogeneous_deriv {f : Plane → ℂ} (hs : ContDiff ℝ ∞ f)
    (hh : ∀ (t : ℝ) w, f (t • w) = (t:ℂ) ^ (k+1) * f w) (w : Plane) :
    along w f w = (k+1:ℂ) * f w := by
  have ht := segment_deriv (F := f) w (s := 1) (hs.differentiable (by simp) _)
  have he := (((hasDerivAt_id' (1 : ℝ)).pow (k+1)).smul_const (f w))
  simp only [one_smul,hh] at ht
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,one_pow,mul_one,
    Pi.pow_apply,Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one] at he
  exact ht.unique he

lemma smooth_primitive (a b : ℂ) (k : ℕ) (l : ℝ) :
    ContDiff ℝ ∞ (primitive a b k l) := by
  have hm : ContDiff ℝ ∞ (moment a b k) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp
      (contDiff_const.mul ((lin_smooth a).pow k)))
  exact ((lin_smooth a).mul hm).mul contDiff_const

lemma primitive_radial (w : Plane) (l : ℝ) :
    along w (primitive a b k l) w + primitive a b k l w =
      lin a w * moment a b k w * l := by
  have h (t : ℝ) (v : Plane) : primitive a b k l (t • v) =
      (t:ℂ) ^ (k+1) * primitive a b k l v := by
    have he : b * lin a (t • v) ^ k = ((t^k:ℝ) : ℂ) * (b * lin a v ^ k) := by
      rw [lin_mul,Complex.ofReal_pow,mul_pow]
      ring
    rw [primitive, moment, he, lin_mul, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul,add_zero,Complex.ofReal_mul,Complex.ofReal_pow,pow_succ]
    unfold primitive moment
    ring
  rw [homogeneous_deriv (smooth_primitive _ _ _ _) h w]
  have hn : (k:ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k+2 ≠ 0)
  unfold primitive
  field_simp
  ring

namespace Late
variable (h : Late g U ψ p Z k)
include h

lemma projected_error (a : ℂ) :
    ∀ᶠ w in 𝓝 (0:Plane), along w (scalarProjection a ∘ error g p Z) w +
      scalarProjection a (error g p Z w) =
        lin a w * diskCurl g p (heightAt Z p) w := by
  filter_upwards [near_slice (h.second_eq h.lift h.base 0), h.model.defect_smooth]
    with w hw hd
  let z := (onDisk g Z).second ((0,p),w)
  have he : along w (scalarProjection a ∘ error g p Z) w +
      scalarProjection a (error g p Z w) = scalarProjection a z := by
    change along w (scalarProjection a ∘ error g p Z) w + _ =
      scalarProjection a (along w (error g p Z) w + error g p Z w)
    have hf : DifferentiableAt ℝ (error g p Z) w := hd.differentiableAt (by simp)
    rw [map_add,along,((scalarProjection a).hasFDerivAt.comp w hf.hasFDerivAt).fderiv]
    rfl
  rw [he, scalar_projection,discrepancyTerm,show z.re = _ from hw.1,
    show z.im = _ from hw.2,lin]
  simp only [Complex.ofReal_neg,Complex.ofReal_mul]
  ring

lemma error_leading (hb : Order (k+1) (fun w =>
    frozenComponent g p Z 2 w - b * lin (symb g p) w ^ k)) :
    Order (k+2) (fun w => discrepancyTerm (symb g p) (error g p Z w) -
      primitive (symb g p) b k (weight g p) w) := by
  let a := symb g p
  have hf : DiscSmooth (scalarProjection a ∘ error g p Z) :=
    h.model.defect_smooth.mono fun w hw => (scalarProjection a).contDiff.contDiffAt.comp w hw
  have hp := smooth_primitive a b k (weight g p)
  have hl : Order 1 (lin a) :=
    one_of_zero (Eventually.of_forall fun _ => (lin_smooth a).contDiffAt) (by simp [lin])
  have hc := order_mul hl (mapped (h.disk_curl hb) Complex.ofRealCLM)
  rw [show 1+(k+1) = k+2 by omega] at hc
  change Order _ (fun w => (scalarProjection a ∘ error g p Z) w - primitive a b k _ w)
  apply euler_order (hf.mono fun _ hw => (hw.sub hp.contDiffAt).differentiableAt (by simp))
  refine hc.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hf,h.projected_error a] with w hw he
  change _ = along w
    (fun v => (scalarProjection a ∘ error g p Z) v - primitive a b k (weight g p) v) w + _
  rw [along_sub (hw.differentiableAt (by simp)) (hp.differentiable (by simp) _)]
  simp only [Function.comp_apply] at he ⊢
  rw [sub_add_sub_comm,he,primitive_radial]
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_sub,Complex.ofReal_mul,moment,a]
  ring

end Late

end TruthMines.Results.OpenErnstMap
end

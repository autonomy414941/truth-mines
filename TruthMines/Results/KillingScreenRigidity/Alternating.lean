module

public import TruthMines.Results.KillingScreenRigidity.Statement
public import TruthMines.DegenerateErgoregionKillingExtension.TwistPotentialAndCircularity4
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.DegenerateErgoregionKillingExtension (leviCivita4 sum_leviCivita4_mul_four_eq_det)

namespace TruthMines.Results.KillingScreenRigidity

/-! # Alternating contraction in a moving frame -/

abbrev Idx := Fin 4
abbrev Mat := Matrix Idx Idx ℝ

def evaluate (a v : Vec4) : ℝ := ∑ i, v i * a i
def lower (M : Mat) (v : Vec4) : Vec4 := fun i => ∑ j, M i j * v j

theorem eval_lower (M : Mat) (u v : Vec4) :
    evaluate (lower M v) u = bilinForm4 M u v := by
  simp only [evaluate, lower, bilinForm4, Finset.mul_sum, mul_assoc]

theorem sym_pair {M : Mat} (h : M.IsSymm) (u v : Vec4) :
    bilinForm4 M u v = bilinForm4 M v u := by
  unfold bilinForm4
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.apply i j]
    ring

def alt (a b : Vec4) (F : Mat) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, leviCivita4 i j k l * a i * b j * F k l

def gram (S M : Mat) : Mat := S * M * S.transpose

theorem gram_apply (S M : Mat) (i j : Idx) :
    gram S M i j = bilinForm4 M (S i) (S j) := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, bilinForm4]
  rw [Finset.sum_comm]

theorem gram_det (S M : Mat) : (gram S M).det = S.det ^ 2 * M.det := by
  rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

def components (S : Mat) (a : Vec4) : Vec4 := fun i => evaluate a (S i)

private theorem swap_inner (F : Idx → Idx → Idx → Idx → Idx → Idx → Idx → Idx → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, ∑ c, ∑ d, F i j k l a b c d) =
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l a b c d) := by
  let prod := fun (x y : (Idx × (Idx × (Idx × Idx)))) =>
    F x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2
  simpa only [Fintype.sum_prod_type, prod] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := prod))

private theorem four_products (f g : Idx → ℝ) (a : Idx → Idx → ℝ) (s : ℝ) :
    s * (∑ i, f i) * (∑ j, g j) * (∑ k, ∑ l, a k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, s * f i * g j * a k l := by
  rw [Finset.mul_sum (a := s), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum (a := s * f i), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum]

theorem alt_frame (S : Mat) (a b : Vec4) (F : Mat) :
    alt (components S a) (components S b) (gram S F) = S.det * alt a b F := by
  have he : ∀ i j k l, leviCivita4 i j k l * components S a i *
      components S b j * gram S F k l =
      ∑ u, ∑ v, ∑ c, ∑ d,
        S.transpose u i * S.transpose v j * S.transpose c k * S.transpose d l *
          leviCivita4 i j k l * (a u * b v * F c d) := by
    intro i j k l
    rw [gram_apply, components, components, evaluate, evaluate, bilinForm4, four_products]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  unfold alt
  simp_rw [he]
  rw [swap_inner]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have h := congrArg (fun z : ℝ => z * (a u * b v * F c d))
    (sum_leviCivita4_mul_four_eq_det S.transpose u v c d)
  simp only [Finset.sum_mul, Matrix.det_transpose] at h
  exact h.trans (by ring)

def wedge (F : Mat) (u v : Vec4) : ℝ := bilinForm4 F u v - bilinForm4 F v u

def frame (T V W Z : Vec4) : Mat := Matrix.of ![T,V,W,Z]

@[simp] theorem frame_0 (T V W Z : Vec4) : frame T V W Z 0 = T := rfl
@[simp] theorem frame_1 (T V W Z : Vec4) : frame T V W Z 1 = V := rfl
@[simp] theorem frame_2 (T V W Z : Vec4) : frame T V W Z 2 = W := rfl
@[simp] theorem frame_3 (T V W Z : Vec4) : frame T V W Z 3 = Z := rfl

theorem alt_eq (a b : Vec4) (F : Mat) :
    alt a b F =
      (a 0 * b 1 - a 1 * b 0) * (F 2 3 - F 3 2) -
      (a 0 * b 2 - a 2 * b 0) * (F 1 3 - F 3 1) +
      (a 0 * b 3 - a 3 * b 0) * (F 1 2 - F 2 1) +
      (a 1 * b 2 - a 2 * b 1) * (F 0 3 - F 3 0) -
      (a 1 * b 3 - a 3 * b 1) * (F 0 2 - F 2 0) +
      (a 2 * b 3 - a 3 * b 2) * (F 0 1 - F 1 0) := by
  norm_num [alt, Fin.sum_univ_four, leviCivita4]
  ring

variable {M : Mat} {T V W Z : Vec4} {X L H c u v w : ℝ}

/-- Pairings in the order (Killing, radial, angular, transverse). -/
structure Adapted (M : Mat) (T V W Z : Vec4) (X L H c u v w : ℝ) : Prop where
  sym : M.IsSymm
  tt : bilinForm4 M T T = X
  tv : bilinForm4 M T V = 0
  tw : bilinForm4 M T W = L
  tz : bilinForm4 M T Z = c
  vv : bilinForm4 M V V = 1
  vw : bilinForm4 M V W = 0
  vz : bilinForm4 M V Z = v
  ww : bilinForm4 M W W = H
  wz : bilinForm4 M W Z = u
  zz : bilinForm4 M Z Z = w

namespace Adapted
variable (h : Adapted M T V W Z X L H c u v w)
include h

theorem matrix :
    gram (frame T V W Z) M = !![X,0,L,c; 0,1,0,v; L,0,H,u; c,v,u,w] := by
  ext i j
  rw [gram_apply]
  fin_cases i <;> fin_cases j <;>
    simp [h.tt,h.tv,h.tw,h.tz,h.vv,h.vw,h.vz,h.ww,h.wz,h.zz,
      sym_pair h.sym V T,sym_pair h.sym W T,sym_pair h.sym Z T,
      sym_pair h.sym W V,sym_pair h.sym Z V,sym_pair h.sym Z W]

theorem det :
    (frame T V W Z).det ^ 2 * (-M.det) * H =
      (H * c - L * u)^2 + (L^2 - H * X) * (H * (w - v^2) - u^2) := by
  rw [mul_neg, ← gram_det, h.matrix, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

theorem twist (F : Mat) :
    -(frame T V W Z).det * alt (lower M W) (lower M T) F =
      (H * c - L * u) * wedge F V T + (L^2 - H * X) * wedge F V Z -
      (L * c - u * X) * wedge F V W := by
  rw [neg_mul, ← alt_frame, alt_eq]
  simp only [components, eval_lower, gram_apply, frame_0, frame_1, frame_2, frame_3]
  rw [sym_pair h.sym V T, sym_pair h.sym W T, sym_pair h.sym Z T, sym_pair h.sym Z W,
    h.tt,h.tv,h.tw,h.tz,h.vw,h.ww,h.wz]
  unfold wedge
  ring

end Adapted

end TruthMines.Results.KillingScreenRigidity
end

module

public import TruthMines.Results.WeylBlackLens.AxisLimits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Propagation of the time direction through every exterior axis
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

theorem time_dot (v : Vec) : v ⬝ᵥ time = v 0 := by
  simp [time,dotProduct,Fin.sum_univ_succ]

theorem Rod.axis_time {j : Rod} (h : j.n 0 = 0) (i k : ℝ) :
    j.X i k *ᵥ time = -time ∧ j.back i k *ᵥ time = -time := by
  simp [X,back,add_mulVec,neg_mulVec,vecMulVec_mulVec,time_dot,h]

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {d : End} {i j : ℝ}

theorem noncentral (H : Exterior w c e) (d : End) (hi : e.h < i) :
    d.height e.h i ≠ 0 := by
  cases d <;> simp only [End.height] <;> linarith [H.horizon.length]

theorem turn_time (H : Exterior w c e) (hi : i ∈ d.sites e)
    (he : e.h < i) (k : ℝ) : c.turn d (d.height e.h i) k *ᵥ time = time := by
  have ha := H.axes d
  obtain ⟨t,ht,hp⟩ := ha.preceding he
  have hn : (c.beside d (d.height e.h i)).n 0 = 0 := by rw [ha.direction _ hi]; rfl
  have hg : (c.beside d.other (d.height e.h i)).n 0 = 0 := by
    rw [← ha.segment _ ht _ hi hp,ha.direction _ ht]
    rfl
  rw [Line.turn,Collar.jump,ite_eq_right (H.noncentral d he),mul_one,← mulVec_mulVec,
    (Rod.axis_time hg _ _).1,mulVec_neg,(Rod.axis_time hn _ _).2,neg_neg]

theorem fixed_time (H : Exterior w c e) (d : End) (hl : e.h ≤ i) (k : ℝ) :
    c.walk d (d.side (cuts e) (d.height e.h i)) k *ᵥ time = time := by
  suffices hh : ∀ T ⊆ d.side (cuts e) (d.height e.h i), c.walk d T k *ᵥ time = time from
    hh _ (Finset.Subset.refl _)
  intro T hT
  induction T using End.induction d with
  | h₀ => simp
  | step j T ho ih =>
    obtain ⟨hj,hsub⟩ := Finset.insert_subset_iff.mp hT
    obtain ⟨hi,ht⟩ := H.outer_site hl hj
    rw [(Line.walk_add ho c k).1,← mulVec_mulVec,ih hsub]
    simpa only [End.height_twice] using H.turn_time hi (hl.trans_lt ht) k

end Exterior

end

/-! ## Time cofactor at the opposite end -/

namespace Line

variable {w : Weyl} {c : Line} {S : Finset ℝ} {k : ℝ}

theorem adjugate_pair (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    J * c.matrix d.other S k * J = -(c.matrix d S k).adjugate := by
  have he := congrArg (fun M => (c.matrix d S k).adjugate * M) (opposite h hk d)
  rw [← mul_assoc,adjugate_mul,matrix_det h hk,neg_smul,one_smul,neg_mul,
    one_mul,mul_one] at he
  simpa only [neg_neg] using congrArg Neg.neg he

theorem time_cofactor (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    c.matrix d.other S k 0 0 = -(c.matrix d S k).adjugate 0 0 := by
  simpa [J,mul_apply,vecMul,dotProduct,Fin.sum_univ_succ] using congrArg (fun M : Mat => M 0 0)
    (adjugate_pair h hk d)

theorem signed_view (M : Mat) : toInverse (End.right.view M) = J * M * J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [toInverse,End.view,End.labels,J,mul_apply,vecMul,dotProduct,Fin.sum_univ_succ]

end Line

theorem det_shift (M : Mat) (a : ℝ) :
    (M - a • vecMulVec time time).det = M.det - a*M.adjugate 0 0 := by
  simp [det_fin_three,adjugate_fin_three,time]
  ring

theorem shift_fixed {Y V F : Mat} (h : F = Y * V * Yᵀ) (hd : Y.det = 1)
    (hv : Y *ᵥ time = time) (a : ℝ) :
    (F - a • vecMulVec time time).det = (V - a • vecMulVec time time).det := by
  have he : F - a • vecMulVec time time = Y * (V - a • vecMulVec time time) * Yᵀ := by
    rw [h,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,dyad_congr,hv]
  rw [he,det_mul,det_mul,det_transpose,hd,mul_one,one_mul]

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {x : ℝ}

theorem paired (h : Exterior w c e) (hx : x ∉ e.A.poles e.h e.B) :
    (spectral c e .left x).det = -1 ∧
    toInverse (spectral c e .right (e.h-x)) = -(spectral c e .left x).adjugate := by
  have hk := mt (End.left.locate e x).mp hx
  refine ⟨Line.matrix_det h.regular hk .left,?_⟩
  rw [spectral,Line.signed_view]
  exact Line.adjugate_pair h.regular hk .left

theorem shifted (h : Exterior w c e) (d : End)
    (hx : d.height e.h x ∉ cuts e) (a : ℝ) :
    (c.matrix d (cuts e) (d.height e.h x) - a • vecMulVec time time).det =
      a*spectral c e d.other (e.h-x) 0 0 - 1 := by
  rw [det_shift,Line.matrix_det h.regular hx,spectral,End.height_flip,End.view,
    submatrix_apply,End.time_label,Line.time_cofactor h.regular hx]
  ring

end Exterior

end

end TruthMines.Results.WeylBlackLens

import TruthMines.PlanarPhoton.Kernel

/-!
# Adjoint and reciprocity identities for the integral operators
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

namespace Sq

theorem op_congr {k l : Kernel} (e : k = l) (hk : Sq k) (hl : Sq l) : op hk = op hl := by
  subst l
  rfl

variable {k : Kernel} (hk : Sq k)
include hk

theorem form_int (g f : H) :
    Integrable (fun p : ℝ × ℝ => k p.1 p.2 * (g p.1 * f p.2)) square :=
  hk.integrable_mul (mixed_mem (Lp.memLp g) (Lp.memLp f))

theorem form (g f : H) :
    ⟪op hk f,g⟫_ℝ = ∫ p, k p.1 p.2 * (g p.1 * f p.2) ∂square := by
  rw [inner_int, integral_prod _ (form_int hk g f)]
  apply integral_congr_ae
  filter_upwards [op_apply hk f] with x hx
  rw [hx, action, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

theorem adj (f g : H) : ⟪op hk f,g⟫_ℝ = ⟪f, op (transpose hk) g⟫_ℝ := by
  rw [form hk, real_inner_comm _ f, form (transpose hk), integral_prod _ (form_int hk g f),
    integral_prod_symm _ (form_int (transpose hk) f g)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun _ => by ring)

end Sq

def oneVec : H := (memLp_const (μ := unit) (p := 2) (1:ℝ)).toLp _

theorem one_val : ⇑oneVec =ᵐ[unit] fun _ => (1:ℝ) :=
  (memLp_const _).coeFn_toLp

theorem one_inner (f : H) : ⟪f,oneVec⟫_ℝ = ∫ s, f s ∂unit := by
  rw [inner_int]
  apply integral_congr_ae
  filter_upwards [one_val] with s hs
  rw [hs, mul_one]

theorem one_one : ⟪oneVec,oneVec⟫_ℝ = 1 := by
  rw [one_inner, integral_congr_ae one_val]
  simp

/-- Subtract the mean. -/
def center : H →L[ℝ] H := ContinuousLinearMap.id ℝ H -
  (innerSL ℝ oneVec).smulRight oneVec

theorem center_apply (f : H) : center f = f - ⟪f,oneVec⟫_ℝ • oneVec := by
  simp only [center, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm oneVec f]

theorem center_symm (f g : H) : ⟪center f, g⟫_ℝ = ⟪f, center g⟫_ℝ := by
  rw [center_apply, center_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm g oneVec, mul_comm ⟪f,oneVec⟫_ℝ]

theorem center_zero (f : H) : ⟪center f,oneVec⟫_ℝ = 0 := by
  rw [center_apply, inner_sub_left, real_inner_smul_left, one_one, mul_one, sub_self]

theorem center_id {f : H} (h : ⟪f,oneVec⟫_ℝ = 0) : center f = f := by
  rw [center_apply, h, zero_smul, sub_zero]

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)

def K (h : Curve z) := Sq.op (k := angle z) h.angle_mem
def KT (h : Curve z) := Sq.op (Sq.transpose (k := angle z) h.angle_mem)
def L (h : Curve z) := Sq.op (k := logChord z) h.log_mem

include h

theorem adj (f g : H) : ⟪h.K f,g⟫_ℝ = ⟪f,h.KT g⟫_ℝ :=
  Sq.adj (k := angle z) h.angle_mem f g

theorem L_symm (f g : H) : ⟪h.L f,g⟫_ℝ = ⟪f,h.L g⟫_ℝ := by
  have he : (fun x y => logChord z y x) = logChord z := by
    funext x y
    rw [logChord, logChord, norm_sub_rev]
  have eq : Sq.op (Sq.transpose (k := logChord z) h.log_mem) = h.L := by
    exact Sq.op_congr he _ _
  have ha := Sq.adj (k := logChord z) h.log_mem f g
  rw [eq] at ha
  exact ha

theorem K_one {c : ℝ} (hc : ∀ x ∈ Ioc (0:ℝ) 1, (∫ s, angle z x s ∂unit) = c) :
    h.K oneVec = c • oneVec := by
  apply Lp.ext
  filter_upwards [Sq.op_apply (k := angle z) h.angle_mem oneVec, Lp.coeFn_smul c oneVec,
    one_val, in_unit] with x hk hs ho hx
  unfold K
  rw [hk, hs, Pi.smul_apply, ho, smul_eq_mul, mul_one, ← hc x hx]
  apply integral_congr_ae
  filter_upwards [one_val] with y hy
  rw [hy, mul_one]

theorem operator_reciprocity (f : H) : h.K (h.L f) = h.L (h.KT f) := by
  apply Lp.ext
  filter_upwards [in_unit, h.log_row_mem, Sq.op_apply (k := angle z) h.angle_mem (h.L f),
    Sq.op_apply (k := logChord z) h.log_mem (h.KT f)] with x hx lx hk hl
  have ax := h.angle_row_mem hx
  let a := ax.toLp _
  let b := lx.toLp _
  have aux : h.L a = h.K b := by
    apply Lp.ext
    filter_upwards [in_unit, h.log_row_mem, Sq.op_apply (k := logChord z) h.log_mem a,
      Sq.op_apply (k := angle z) h.angle_mem b] with y hy ly l k
    unfold K L
    rw [l,k]
    refine Eq.trans ?_ ((h.reciprocity hx hy lx ly).trans ?_)
    · apply integral_congr_ae
      filter_upwards [ax.coeFn_toLp] with s hs
      simp only [a, hs, mul_comm]
    · apply integral_congr_ae
      filter_upwards [lx.coeFn_toLp] with s hs
      simp only [b, hs]
  change Sq.op (k := angle z) h.angle_mem (h.L f) x =
    Sq.op (k := logChord z) h.log_mem (h.KT f) x
  rw [hk,hl,Sq.action,Sq.action,← inner_toLp ax, ← inner_toLp lx, ← h.L_symm]
  exact (congrArg (fun u : H => ⟪u,f⟫_ℝ) aux).trans (h.adj b f)

end Curve

end TruthMines.PlanarPhoton

module

public import TruthMines.Results.ZetaMultiplicity.TraceClass
public import TruthMines.Results.ZetaMultiplicity.RankTwo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The square map on PGL₂

The class of A + I, for A in SL₂ with trace different from −2, squares
to the class of A. This parametrizes the projective matrices of nonzero
trace. Matrices of trace zero square to the identity projectively.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F]

private theorem scalar_mul_val (g : GL (Fin 2) F) (u : Fˣ) :
    (g * GeneralLinearGroup.scalar _ u).val = (u:F) • g.val := by
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem card_PGL₂ (F : Type) [Field F] [Fintype F] :
    Nat.card PGL(2,F) = Nat.card SL(2,F) := by
  have ha : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := F)) := by
    intro a b he
    have hh := congrArg (fun u : GL (Fin 2) F => u.val 0 0) he
    exact Units.ext (by simpa using hh)
  have he := Subgroup.card_ker_mul_card_of_surjective
    (ProjGenLinGroup.mk_surjective (n := Fin 2) (R := F))
  rw [ProjGenLinGroup.ker_mk, GeneralLinearGroup.center_eq_range_scalar,
    ← Nat.card_congr (MonoidHom.ofInjective ha).toEquiv,← card_SL_mul_card_units,
    mul_comm] at he
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he

private theorem scale_equiv {g h : GL (Fin 2) F} :
    ProjGenLinGroup.mk g = ProjGenLinGroup.mk h ↔ ∃ u : Fˣ, (u:F) • g.val = h.val := by
  simp only [ProjGenLinGroup.mk_eq_mk_iff, Units.ext_iff, scalar_mul_val]

private theorem det_plus (a : SL(2,F)) :
    (a.val + 1).det = a.val.trace + 2 := by
  have h := a.property
  rw [det_fin_two] at h
  simp [det_fin_two,trace_fin_two]
  linear_combination h

private theorem trace_plus (a : SL(2,F)) :
    (a.val + 1).trace = a.val.trace + 2 := by simp

private def plus (a : SL(2,F)) (ha : a.val.trace ≠ -2) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (a.val + 1)
    (by rw [det_plus]; exact mt eq_neg_of_add_eq_zero_left ha)

private def root (a : SL(2,F)) (ha : a.val.trace ≠ -2) : PGL(2,F) :=
  ProjGenLinGroup.mk (plus a ha)

private theorem cayley (g : Matrix (Fin 2) (Fin 2) F) :
    g*g + g.det • (1 : Matrix (Fin 2) (Fin 2) F) = g.trace • g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,det_fin_two] <;> ring

private theorem root_square (a : SL(2,F)) (ha : a.val.trace ≠ -2) :
    project F a = root a ha * root a ha := by
  rw [root,← map_mul]
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL a) = _
  apply scale_equiv.mpr
  refine ⟨Units.mk0 (a.val.trace+2) (mt eq_neg_of_add_eq_zero_left ha),?_⟩
  change (a.val.trace+2) • a.val = (a.val+1)*(a.val+1)
  have hc := cayley a.val
  rw [a.property,one_smul] at hc
  rw [add_mul,mul_add,mul_one,one_mul,add_smul,two_smul,← hc]
  abel

private theorem root_inj {a b : SL(2,F)} {ha : a.val.trace ≠ -2} {hb : b.val.trace ≠ -2}
    (he : root a ha = root b hb) : a = b := by
  obtain ⟨u,hu⟩ := scale_equiv.mp he
  change (u:F) • (a.val + 1) = b.val + 1 at hu
  have hd := congrArg Matrix.det hu
  have ht := congrArg Matrix.trace hu
  rw [det_smul,det_plus,det_plus,Fintype.card_fin] at hd
  rw [trace_smul,smul_eq_mul,trace_plus,trace_plus] at ht
  have hh : (u:F) = 1 := by
    have hn : a.val.trace+2 ≠ 0 := mt eq_neg_of_add_eq_zero_left ha
    apply mul_right_cancel₀ (mul_ne_zero u.ne_zero hn)
    rw [one_mul,← mul_assoc,← sq,hd,ht]
  rw [hh,one_smul] at hu
  exact Subtype.ext (add_right_cancel hu)

private theorem root_surj (x : PGL(2,F)) (hx : x*x ≠ 1) :
    ∃ (a : SL(2,F)) (ha : a.val.trace ≠ -2), root a ha = x := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  have hd := g.det_ne_zero
  have hc := cayley g.val
  have ht : g.val.trace ≠ 0 := by
    intro ht
    apply hx
    rw [← map_mul,← ProjGenLinGroup.mk_one]
    symm
    refine scale_equiv.mpr ⟨Units.mk0 _ (neg_ne_zero.mpr hd),?_⟩
    change (-g.val.det) • (1 : Matrix (Fin 2) (Fin 2) F) = g.val * g.val
    rw [ht,zero_smul] at hc
    rw [neg_smul,← eq_neg_of_add_eq_zero_left hc]
  let a : SL(2,F) := ⟨g.val.det⁻¹ • (g.val * g.val),by
    rw [det_smul,Fintype.card_fin,det_mul]
    field_simp⟩
  have he : (g.val.trace / g.val.det) • g.val = a.val + 1 := by
    rw [div_eq_inv_mul,← smul_smul,← hc,smul_add,inv_smul_smul₀ hd]
  have ha : a.val.trace ≠ -2 := by
    have hh := congrArg Matrix.det he
    rw [det_smul,det_plus] at hh
    intro he'
    rw [he',neg_add_cancel] at hh
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero ht hd)) hd hh
  refine ⟨a,ha,?_⟩
  symm
  exact scale_equiv.mpr ⟨Units.mk0 _ (div_ne_zero ht hd),he⟩

theorem projective_square_sum [Fintype F] [Fintype PGL(2,F)]
    (v : PGL(2,F) → ℝ) :
    ∑ a : SL(2,F) with a.val.trace ≠ -2, (v (project F a) - v 1) =
      ∑ g : PGL(2,F), (v (g*g) - v 1) := by
  refine sum_bij_ne_zero (fun a ha _ => root a (mem_filter.mp ha).2)
    (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => root_inj) ?_ ?_
  · intro x _ hx
    obtain ⟨a,ha,rfl⟩ := root_surj x (by intro h; rw [h,sub_self] at hx; exact hx rfl)
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,by rw [root_square a ha]; exact hx,rfl⟩
  · intro a ha _
    rw [root_square a (mem_filter.mp ha).2]

end TruthMines.ZetaMultiplicity.Odd

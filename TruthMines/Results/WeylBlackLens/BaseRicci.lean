module

public import TruthMines.Results.WeylBlackLens.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ricci in the base and mixed directions of the Weyl metric
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {A : Plane → ℝ}

def dα (A : Plane → ℝ) (p : Plane) (i j : Fin 2) :=
  fderiv ℝ (α A j) p (dir i)

def divα (A : Plane → ℝ) (p : Plane) := dα A p 0 0 + dα A p 1 1

theorem Conformal.diff_gradient (ha : Conformal A p) :
    DifferentiableAt ℝ (fderiv ℝ A) p :=
  (ha.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem Conformal.diff_baseRate (ha : Conformal A p) (a : Fin 2) :
    DifferentiableAt ℝ (baseRate A a) p :=
  ha.diff_gradient.clm_apply (differentiableAt_const _)

theorem Conformal.diff_α (ha : Conformal A p) (a : Fin 2) :
    DifferentiableAt ℝ (α A a) p :=
  ((ha.diff.const_mul 2).inv (mul_ne_zero (by norm_num) ha.pos.ne')).mul (ha.diff_baseRate a)

theorem Conformal.dα_formula (ha : Conformal A p) (i j : Fin 2) :
    dα A p i j =
      (2*A p)⁻¹ * fderiv ℝ (fderiv ℝ A) p (dir i) (dir j) -
      2*((2*A p)^2)⁻¹ * baseRate A i p * baseRate A j p := by
  have hn := mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) ha.pos.ne'
  have hi : DifferentiableAt ℝ (fun q => (2*A q)⁻¹) p := (ha.diff.const_mul 2).inv hn
  unfold dα α
  rw [fderiv_fun_mul hi (ha.diff_baseRate j),_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,inv_rate (ha.diff.const_mul 2) hn,fderiv_const_mul ha.diff]
  unfold baseRate
  rw [fderiv_clm_apply ha.diff_gradient (differentiableAt_const _)]
  simp
  ring

theorem Conformal.dα_comm (ha : Conformal A p) (i j : Fin 2) : dα A p i j = dα A p j i := by
  have hs := ha.smooth.isSymmSndFDerivAt (by simp)
  rw [ha.dα_formula,ha.dα_formula,hs.eq (dir i) (dir j)]
  ring

theorem Conformal.diff_symbol (ha : Conformal A p) (a b c : Fin 2) :
    DifferentiableAt ℝ (fun q => baseSymbol A q a b c) p :=
  (((ha.diff_α b).mul_const _).add ((ha.diff_α c).mul_const _)).sub
    ((ha.diff_α a).mul_const _)

theorem Conformal.d_symbol (ha : Conformal A p) (a b c : Fin 2) :
    fderiv ℝ (fun q => baseSymbol A q a b c) p (dir a) =
      dα A p a b * δ c a + dα A p a c * δ b a - dα A p a a * δ b c := by
  unfold baseSymbol dα
  rw [fderiv_fun_sub (((ha.diff_α b).mul_const _).fun_add ((ha.diff_α c).mul_const _))
    ((ha.diff_α a).mul_const _)]
  rw [fderiv_fun_add ((ha.diff_α b).mul_const _) ((ha.diff_α c).mul_const _)]
  simp [fderiv_mul_const (ha.diff_α _),mul_comm]

end Weyl

/-! ## The differentiated trace and the conformal divergence in the transverse Ricci block -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {A : Plane → ℝ}

theorem Chart.diff_trace_term (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (a : Slot) (i : Fin 2) : DifferentiableAt ℝ (fun q => w.Γ A q a a (.inl i)) p := by
  cases a with
  | inl a => exact ha.diff_symbol a a i
  | inr a => exact (diff_entry (h.diff_log hp i) a a).const_mul _

theorem Chart.trace_change (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (i j : Fin 2) :
    (∑ a, rate (.inl j) (fun q => w.Γ A q a a (.inl i)) p) =
      2*dα A p j i - (dir i).1*(dir j).1 / p.1^2 := by
  have ht : (fun q => w.connectionTrace A q (.inl i)) =ᶠ[𝓝 p]
      (fun q => 2*α A i q + (dir i).1 * q.1⁻¹) := by
    filter_upwards [nearby hp] with q hq
    rw [h.connect_base hq,div_eq_mul_inv]
  have he := ht.fderiv_eq (𝕜 := ℝ)
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hn : DifferentiableAt ℝ (fun q : Plane => q.1⁻¹) p :=
    hd.differentiableAt.inv hp.ne'
  have hs : ∀ a ∈ (Finset.univ : Finset Slot),
      DifferentiableAt ℝ (fun q => w.Γ A q a a (.inl i)) p :=
    fun a _ => h.diff_trace_term hp ha a i
  unfold connectionTrace at he
  rw [fderiv_fun_sum hs,fderiv_fun_add ((ha.diff_α i).const_mul _) (hn.const_mul _),
    fderiv_const_mul (ha.diff_α i),fderiv_const_mul hn] at he
  simp only [rate,← _root_.sum_apply,he,_root_.add_apply,_root_.smul_apply,
    inv_rate hd.differentiableAt hp.ne',hd.fderiv,
    show ContinuousLinearMap.fst ℝ ℝ ℝ (dir j) = (dir j).1 from rfl,
    smul_eq_mul,dα]
  ring

theorem Conformal.d_sum (ha : Conformal A p) (i j : Fin 2) :
    (∑ a, fderiv ℝ (fun q => baseSymbol A q a j i) p (dir a)) =
      2*dα A p j i - divα A p * δ i j := by
  simp only [ha.d_symbol,Fin.sum_univ_two,divα]
  fin_cases i <;> fin_cases j <;> simp [δ,Matrix.one_apply,ha.dα_comm 0 1]
  all_goals ring

theorem Chart.derivative_terms (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (i j : Fin 2) :
    (∑ a, rate a (fun q => w.Γ A q a (.inl j) (.inl i)) p) -
      (∑ a, rate (.inl j) (fun q => w.Γ A q a a (.inl i)) p) =
      -divα A p * δ i j + (dir i).1*(dir j).1 / p.1^2 := by
  rw [h.trace_change hp ha,Fintype.sum_sum_type]
  simp only [rate,Γ,Finset.sum_const_zero,add_zero,ha.d_sum]
  ring

end Weyl

/-! ## Ricci curvature of the transverse block -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {A : Plane → ℝ}

theorem cyclic_quadratic (w : Weyl) (p : Plane) (i j : Fin 2) :
    (∑ a, ∑ k, 1/2 * w.logRate j p k a * (1/2 * w.logRate i p a k)) =
      (w.flux i p * w.flux j p).trace / (4*p.1^2) := by
  rw [div_eq_mul_inv _ (4*p.1^2),Matrix.trace,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [diag_apply,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [logRate,Matrix.smul_apply,smul_eq_mul]
  ring

theorem base_quadratic (A : Plane → ℝ) (p : Plane) (i j : Fin 2) :
    (∑ k, (2*α A k p + (dir k).1/p.1) * baseSymbol A p k j i) -
    (∑ a, ∑ k, baseSymbol A p a j k * baseSymbol A p k a i) =
      baseSymbol A p 0 j i / p.1 := by
  fin_cases i <;> fin_cases j <;>
    simp [baseSymbol,δ,Fin.sum_univ_two,Matrix.one_apply,dir] <;> ring

theorem Chart.quadratic_terms (h : w.Chart S) (hp : 0 < p.1) (A : Plane → ℝ)
    (i j : Fin 2) :
    (∑ k, w.connectionTrace A p k * w.Γ A p k (.inl j) (.inl i)) -
    (∑ a, ∑ k, w.Γ A p a (.inl j) k * w.Γ A p k a (.inl i)) =
      baseSymbol A p 0 j i / p.1 - (w.flux i p * w.flux j p).trace / (4*p.1^2) := by
  simp only [Fintype.sum_sum_type,Γ,mul_zero,Finset.sum_const_zero,add_zero,zero_add,
    h.connect_base hp,cyclic_quadratic]
  rw [← sub_sub,base_quadratic]

theorem Chart.base_ricci (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p) (i j : Fin 2) :
    w.ricci A p (.inl i) (.inl j) =
      -divα A p * δ i j + (dir i).1*(dir j).1 / p.1^2 +
        baseSymbol A p 0 j i / p.1 - (w.flux i p * w.flux j p).trace / (4*p.1^2) := by
  rw [h.ricci_sum hp ha,h.derivative_terms hp ha,add_sub_assoc,h.quadratic_terms hp,add_sub_assoc]

end Weyl

/-! ## Sufficient scalar tests for all transverse Ricci components -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {A : Plane → ℝ}

theorem Chart.vanish (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (hd : w.Uy p + w.Vx p = 0)
    (ht : 8*p.1^2*divα A p = 4 - (w.U p * w.U p).trace - (w.V p * w.V p).trace)
    (hy : 8*p.1*α A 0 p = -4 + (w.U p * w.U p).trace - (w.V p * w.V p).trace)
    (hx : 4*p.1*α A 1 p = (w.U p * w.V p).trace)
    (i j : Slot) : w.ricci A p i j = 0 := by
  cases i with
  | inr i =>
    cases j with
    | inr j => simp [h.cyclic_ricci hp ha,hd]
    | inl j => exact h.ricci_right hp ha j i
  | inl i =>
    cases j with
    | inr j => exact h.ricci_left hp ha i j
    | inl j =>
      rw [h.base_ricci hp ha]
      have hd' := (eq_div_iff (show 8*p.1^2 ≠ 0 by positivity)).mpr
        ((mul_comm _ _).trans ht)
      have hy' := (eq_div_iff (show 8*p.1 ≠ 0 by positivity)).mpr
        ((mul_comm _ _).trans hy)
      have hx' := (eq_div_iff (show 4*p.1 ≠ 0 by positivity)).mpr
        ((mul_comm _ _).trans hx)
      fin_cases i <;> fin_cases j <;>
        simp [baseSymbol,dir,δ,Matrix.one_apply,flux,hd',hy',hx',trace_mul_comm (w.V p) (w.U p)] <;>
        field_simp <;> ring

end Weyl

end

end TruthMines.Results.WeylBlackLens

module

public import TruthMines.Results.WeylBlackLens.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cyclic Ricci block implies divergence of the currents is zero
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

def cyclicPart (w : Weyl) (A : Plane → ℝ) (p : Plane) (a : Fin 2) (i j : Fin 3) :=
  rate (.inl a) (fun q => w.normalSymbol A a q j i) p +
  w.connectionTrace A p (.inl a) * w.normalSymbol A a p j i -
  (∑ k, w.normalSymbol A a p j k * (1/2 * w.logRate a p i k)) -
  ∑ k, 1/2 * w.logRate a p j k * w.normalSymbol A a p k i

theorem Chart.cyclic_sum (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (i j : Fin 3) :
    w.ricci A p (.inr i) (.inr j) = ∑ a, w.cyclicPart A p a i j := by
  rw [h.ricci_sum hp ha]
  simp only [cyclicPart,Finset.sum_sub_distrib,Finset.sum_add_distrib,Fintype.sum_sum_type,
    Γ,rate,mul_zero,Finset.sum_const_zero,sub_zero,add_zero,zero_add]
  rw [Finset.sum_comm (f := fun k a => 1/2 * w.logRate a p j k * w.normalSymbol A a p k i)]
  ring

theorem Chart.cross_first (h : w.Chart S) (hp : 0 < p.1) (A : Plane → ℝ)
    (a : Fin 2) (i j : Fin 3) :
    (∑ k, w.normalSymbol A a p j k * (1/2 * w.logRate a p i k)) =
      1/2 * (-(2*A p)⁻¹) * (w.logRate a p * w.dg a p) j i := by
  rw [← h.symmetric_square hp a,transpose_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hs : w.dg a p j k = w.dg a p k j :=
    congrArg (fun m : Mat => m k j) (h.symmetric_dg hp a)
  rw [normalSymbol,Matrix.smul_apply,smul_eq_mul,hs]
  ring

theorem cross_second (w : Weyl) (p : Plane) (A : Plane → ℝ) (a : Fin 2) (i j : Fin 3) :
    (∑ k, 1/2 * w.logRate a p j k * w.normalSymbol A a p k i) =
      1/2 * (-(2*A p)⁻¹) * (w.logRate a p * w.dg a p) j i := by
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [normalSymbol,Matrix.smul_apply,smul_eq_mul]
  ring

theorem Chart.cyclic_terms (h : w.Chart S) (hp : 0 < p.1) (A : Plane → ℝ)
    (a : Fin 2) (i j : Fin 3) :
    w.cyclicPart A p a i j =
      rate (.inl a) (fun q => w.normalSymbol A a q j i) p +
      (2*α A a p + (dir a).1/p.1) * (-(2*A p)⁻¹) * w.dg a p j i -
      (-(2*A p)⁻¹) * (w.logRate a p * w.dg a p) j i := by
  rw [cyclicPart,h.connect_base hp,h.cross_first hp,cross_second]
  simp only [normalSymbol,Matrix.smul_apply,smul_eq_mul]
  ring

end Weyl

/-! ## Cancellation of the conformal factor and of the quadratic terms -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {A : Plane → ℝ}

theorem Conformal.normal_diff (ha : Conformal A p) :
    DifferentiableAt ℝ (fun q => -(2*A q)⁻¹) p :=
  ((ha.diff.const_mul 2).inv (mul_ne_zero (by norm_num) ha.pos.ne')).neg

theorem Conformal.normal_rate (ha : Conformal A p) (a : Fin 2) :
    fderiv ℝ (fun q => -(2*A q)⁻¹) p (dir a) = -2*α A a p * (-(2*A p)⁻¹) := by
  have hn := mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) ha.pos.ne'
  rw [fderiv_fun_neg,_root_.neg_apply,inv_rate (ha.diff.const_mul 2) hn,
    fderiv_const_mul ha.diff,_root_.smul_apply,smul_eq_mul,α,baseRate]
  ring

theorem Chart.normal_rate (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (a : Fin 2) (i j : Fin 3) :
    rate (.inl a) (fun q => w.normalSymbol A a q i j) p =
      (-(2*A p)⁻¹) * fderiv ℝ (w.dg a) p (dir a) i j +
      (-2*α A a p * (-(2*A p)⁻¹)) * w.dg a p i j := by
  simp only [rate,normalSymbol,Matrix.smul_apply,smul_eq_mul]
  rw [fderiv_fun_mul ha.normal_diff (diff_entry (h.diff_dg hp a) i j),
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,ha.normal_rate,
    entry_rate (h.diff_dg hp a),smul_eq_mul,smul_eq_mul,mul_comm (w.dg a p i j)]

theorem Chart.cyclic_cancel (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (a : Fin 2) (i j : Fin 3) :
    w.cyclicPart A p a i j =
      (-(2*A p)⁻¹) * ((fderiv ℝ (w.logRate a) p (dir a) * w.g p) j i +
        (dir a).1/p.1 * w.dg a p j i) := by
  rw [h.cyclic_terms hp,h.normal_rate hp ha,h.rate_dg hp,Matrix.add_apply]
  ring

theorem Chart.cyclic_part (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (a : Fin 2) (i j : Fin 3) :
    w.cyclicPart A p a i j =
      (-(2*A p)⁻¹) * p.1⁻¹ * (fderiv ℝ (w.flux a) p (dir a) * w.g p) j i := by
  rw [h.cyclic_cancel hp ha,h.rate_log hp,dg,logRate]
  simp only [add_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Exact identity, with the cyclic indices in transpose order because
our currents multiply on the left of the Gram matrix. -/
theorem Chart.cyclic_ricci (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (i j : Fin 3) :
    w.ricci A p (.inr i) (.inr j) =
      (-(2*A p)⁻¹) * p.1⁻¹ * ((w.Uy p + w.Vx p) * w.g p) j i := by
  rw [h.cyclic_sum hp ha,Fin.sum_univ_two,h.cyclic_part hp ha,h.cyclic_part hp ha]
  simp only [flux,cons_val_zero,cons_val_one,(h.Ujet p (interior S hp)).fderiv,
    (h.Vjet p (interior S hp)).fderiv,jet_dir,add_mul,Matrix.add_apply,mul_add]

theorem Vacuum.divergence (h : w.Vacuum S) (p : Plane) (hp : 0 < p.1) :
    w.Uy p + w.Vx p = 0 := by
  obtain ⟨A,he⟩ := h.einstein
  obtain ⟨ha,hc,hr⟩ := he p hp
  have ht : (w.Uy p + w.Vx p) * w.g p = 0 := by
    ext i j
    have hz := hr (.inr j) (.inr i)
    rw [h.cyclic_ricci hp ⟨ha,hc⟩] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by positivity))) (inv_ne_zero hp.ne'))
  have heq := congrArg (fun M => M * (w.g p)⁻¹) ht
  simpa only [mul_assoc,mul_nonsing_inv _ (h.unit hp),mul_one,zero_mul] using! heq

end Weyl

end

end TruthMines.Results.WeylBlackLens

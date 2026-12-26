module

public import TruthMines.Results.ExponentialSubspace.Jets
public import TruthMines.Core.Algebra.Polynomial.WronskianOrders
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite gauge transformation

Multiply the translated polynomial matrix by a Taylor polynomial for exp(XA)
in dual coordinates. Up to the truncation order, the transformed rows are
successive derivatives of its first row. No exponential enters the determinant
degree bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Polynomial Finset Module
open scoped Nat

variable {V : Type} [AddCommGroup V] [Module ℚ V] {N h : ℕ} {p : ℕ → V}

def trunc (L : ℕ) (u : ℕ → ℚ) : ℚ[X] :=
  ∑ n ∈ range (L+1), C (u n / n !) * X ^ n

lemma trunc_coeff (L : ℕ) (u : ℕ → ℚ) (n : ℕ) :
    (trunc L u).coeff n = if n ≤ L then u n / n ! else 0 := by
  simp [trunc, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite]

lemma trunc_degree (L : ℕ) (u : ℕ → ℚ) : (trunc L u).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [trunc_coeff, ite_eq_right (by omega)]

lemma Bounded.trunc_coeff (hp : Bounded N p) (f : Dual ℚ V) (n : ℕ) :
    (trunc N (f ∘ p)).coeff n = f (p n) / n ! := by
  rw [ExponentialSubspace.trunc_coeff]
  split
  · rfl
  · next h => simp [hp n (lt_of_not_ge h)]

lemma trunc_eval (N : ℕ) (p : ℕ → V) (f : Dual ℚ V) (a : ℚ) :
    (trunc N (f ∘ p)).eval a = f (value N a p) := by
  simp only [trunc, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Function.comp_apply, value_apply, map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma fact_identity {m k : ℕ} (hm : m ≤ k) :
    (k.choose m : ℚ) / k ! = (m ! : ℚ)⁻¹ * ((k-m)! : ℚ)⁻¹ := by
  have hu (i : ℕ) : (i ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have he : (k.choose m : ℚ) * m ! * (k-m)! = k ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  field_simp [hu]
  linarith

lemma Bounded.taylor_coeff (hp : Bounded N p) (f : Dual ℚ V) (a : ℚ) (k : ℕ) :
    (taylor a (trunc N (f ∘ p))).coeff k = f (value N a ((shift ^ k) p)) / k ! := by
  have hb : Bounded N ((shift ^ k) p) := fun n hn => by
    rw [pow_shift, hp _ (by omega)]
  have he : hasseDeriv k (trunc N (f ∘ p)) =
      C ((k ! : ℚ)⁻¹) * trunc N (f ∘ (shift ^ k) p) := by
    ext n
    rw [hasseDeriv_coeff, hp.trunc_coeff, coeff_C_mul, hb.trunc_coeff, pow_shift]
    have h := fact_identity (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at h
    rw [← mul_div_assoc, mul_comm, mul_div_assoc, h]
    ring
  rw [Polynomial.taylor_coeff, he, eval_mul, eval_C, trunc_eval, div_eq_mul_inv, mul_comm]

def wrMatrix (A : End ℚ V) (N : ℕ) (p : ℕ → V) (f : Basis (Fin h) ℚ (Dual ℚ V)) :
    Matrix (Fin h) (Fin h) ℚ[X] :=
  Matrix.of fun i j => trunc N (f j ∘ (D A ^ i.val) p)

def gauge (A : End ℚ V) (L : ℕ) (f : Basis (Fin h) ℚ (Dual ℚ V)) (g : Fin h → Dual ℚ V) :
    Matrix (Fin h) (Fin h) ℚ[X] :=
  Matrix.of fun i j => trunc L fun n => f.repr ((g j).comp (A ^ n)) i

lemma gauge_unit (A : End ℚ V) (L : ℕ) (f g : Basis (Fin h) ℚ (Dual ℚ V)) :
    (gauge A L f g).det.eval 0 ≠ 0 := by
  have he : (gauge A L f g).map (evalRingHom (0 : ℚ)) = f.toMatrix g := by
    ext i j
    change eval (0 : ℚ) _ = _
    rw [← coeff_zero_eq_eval_zero]
    simp [gauge, trunc_coeff, Basis.toMatrix_apply]
    rfl
  change evalRingHom (0 : ℚ) _ ≠ 0
  rw [RingHom.map_det]
  change ((gauge A L f g).map (evalRingHom (0 : ℚ))).det ≠ 0
  rw [he, ← Basis.det_apply]
  exact (f.isUnit_det g).ne_zero

lemma eval_repr (f : Basis (Fin h) ℚ (Dual ℚ V)) (y : Dual ℚ V) (v : V) :
    ∑ i, f.repr y i * f i v = y v := by
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
    DFunLike.congr_fun (f.sum_repr y) v

/-- The transformation formula at any rational point. -/
lemma gauge_coeff (A : End ℚ V) (hp : Bounded N p) (a : ℚ) (L : ℕ)
    (f : Basis (Fin h) ℚ (Dual ℚ V)) (g : Fin h → Dual ℚ V) (i j : Fin h)
    (k : ℕ) (hk : k ≤ L) :
    (((wrMatrix A N p f).map (taylor a) * gauge A L f g) i j).coeff k =
      g j (value N a ((D A ^ (k + i.val)) p)) / k ! := by
  let q := (D A ^ i.val) p
  have hq : Bounded N q := hp.pow A _
  rw [Matrix.mul_apply, finsetSum_coeff, pow_add, End.mul_apply]
  simp only [Matrix.map_apply, wrMatrix, gauge, Matrix.of_apply, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm, value_D_pow, map_sum, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (mem_range.mp hm)
  have he := eval_repr f ((g j).comp (A ^ (k-m))) (value N a ((shift ^ m) q))
  rw [LinearMap.comp_apply] at he
  rw [map_smul, smul_eq_mul, ← he, mul_sum, sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [hq.taylor_coeff, trunc_coeff, ite_eq_left (by omega : k-m ≤ L)]
  rw [mul_comm (k.choose m : ℚ), mul_div_assoc, fact_identity hmk]
  ring

lemma wr_degree (A : End ℚ V) (N : ℕ) (p : ℕ → V) (f : Basis (Fin h) ℚ (Dual ℚ V)) :
    (wrMatrix A N p f).det.natDegree ≤ h*N := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, wrMatrix A N p f (σ i) i).natDegree ≤ h*N := by
    refine (natDegree_prod_le univ _).trans ?_
    have he := sum_le_card_nsmul univ
      (fun i => (wrMatrix A N p f (σ i) i).natDegree) N (fun i _ => trunc_degree N _)
    simpa using he
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rwa [hs, Units.neg_smul, one_smul, natDegree_neg]

end TruthMines.ExponentialSubspace

module

public import TruthMines.Results.PairedPartitions.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {V : Type} [Fintype V]

/-- Unnormalized real inner product. -/
def ip (f g : V → ℝ) : ℝ := ∑ v, f v * g v

lemma ip_comm (f g : V → ℝ) : ip f g = ip g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

@[simp] lemma ip_zeroL (g : V → ℝ) : ip 0 g = 0 := by simp [ip]

@[simp] lemma ip_zeroR (f : V → ℝ) : ip f 0 = 0 := by simp [ip]

lemma ip_addL (f g h : V → ℝ) : ip (f + g) h = ip f h + ip g h := by
  simp [ip, add_mul, sum_add_distrib]

lemma ip_addR (f g h : V → ℝ) : ip f (g + h) = ip f g + ip f h := by
  simp [ip, mul_add, sum_add_distrib]

lemma ip_subL (f g h : V → ℝ) : ip (f - g) h = ip f h - ip g h := by
  simp [ip, sub_mul, sum_sub_distrib]

lemma ip_subR (f g h : V → ℝ) : ip f (g - h) = ip f g - ip f h := by
  simp [ip, mul_sub, sum_sub_distrib]

lemma ip_smulL (a : ℝ) (f g : V → ℝ) : ip (a • f) g = a * ip f g := by
  simp [ip, mul_sum, mul_assoc]

lemma ip_smulR (a : ℝ) (f g : V → ℝ) : ip f (a • g) = a * ip f g := by
  rw [ip_comm, ip_smulL, ip_comm g f]

lemma ip_nonneg (f : V → ℝ) : 0 ≤ ip f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma ip_vanish {f : V → ℝ} (h : ip f f = 0) : f = 0 := by
  funext v
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun (i : V) _ => mul_self_nonneg (f i))).mp h v (mem_univ v))

lemma ip_square (f g : V → ℝ) (c : ℝ) :
    0 ≤ ip f f - 2*c*ip f g + c^2*ip g g := by
  have h := ip_nonneg (f - c • g)
  rw [ip_subL, ip_subR, ip_subR, ip_smulR, ip_smulL, ip_smulL, ip_smulR, ip_comm g f] at h
  linarith only [h]

/-- An action of the additive group of the field of five elements. -/
structure Cycle (U : Type) where
  act : P → U → U
  zero : ∀ v, act 0 v = v
  add : ∀ a b v, act a (act b v) = act (a + b) v

namespace Cycle

variable (X : Cycle V)

def perm (a : P) : Equiv.Perm V where
  toFun := X.act a
  invFun := X.act (-a)
  left_inv v := by rw [X.add, neg_add_cancel, X.zero]
  right_inv v := by rw [X.add, add_neg_cancel, X.zero]

def av : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f v := (∑ a, f (X.act a v)) / 5
  map_add' f g := by funext v; simp [sum_add_distrib, add_div]
  map_smul' c f := by funext v; simp [← mul_sum, mul_div_assoc]

omit [Fintype V] in
lemma av_apply (f : V → ℝ) (v : V) :
    X.av f v = (∑ a, f (X.act a v)) / 5 := rfl

omit [Fintype V] in
lemma av_shift (f : V → ℝ) (a : P) (v : V) : X.av f (X.act a v) = X.av f v := by
  rw [av_apply, av_apply]
  exact congrArg (· / 5 : ℝ → ℝ)
    (Fintype.sum_equiv (Equiv.addRight a) _ _ (fun b => congrArg f (X.add b a v)))

omit [Fintype V] in
lemma av_fixed {f : V → ℝ} (h : ∀ a v, f (X.act a v) = f v) : X.av f = f := by
  funext v
  simp [av_apply, h, P, ZMod.card]

omit [Fintype V] in
@[simp] lemma av_av (f : V → ℝ) : X.av (X.av f) = X.av f := X.av_fixed (X.av_shift f)

lemma av_symm (f g : V → ℝ) : ip (X.av f) g = ip f (X.av g) := by
  simp only [ip, av_apply, div_mul_eq_mul_div, ← mul_div_assoc, sum_mul, mul_sum, ← sum_div]
  rw [sum_comm, sum_comm (s := (univ : Finset V)) (t := (univ : Finset P))]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg P) _ _ fun a => ?_
  refine Fintype.sum_equiv (X.perm a) _ _ fun v => ?_
  change _ = f (X.act a v) * g (X.act (-a) (X.act a v))
  rw [X.add, neg_add_cancel, X.zero]

lemma av_norm (f : V → ℝ) : ip (X.av f) (X.av f) = ip f (X.av f) := by
  rw [av_symm, av_av]

def err : (V → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.id - X.av

omit [Fintype V] in
lemma err_apply (f : V → ℝ) : X.err f = f - X.av f := rfl

lemma err_norm (f : V → ℝ) : ip (X.err f) (X.err f) = ip f (X.err f) := by
  rw [err_apply, ip_subL, ip_subR (X.av f), X.av_norm, ip_comm (X.av f) f]
  ring

lemma err_symm (f g : V → ℝ) : ip (X.err f) g = ip f (X.err g) := by
  rw [err_apply, err_apply, ip_subL, ip_subR, av_symm]

end Cycle

end TruthMines.Results.PairedPartitions

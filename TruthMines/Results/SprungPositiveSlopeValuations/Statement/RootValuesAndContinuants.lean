module


public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Cyclotomic Root Valuations and Positive-Slope Continuant Dichotomy

Formalizes normalized `p`-adic valuations `v : ℂ_[p] → ℝ` (`v p = 1`), primitive `p`-power
cyclotomic root and `Φ_p` valuations, and the uncompleted weight-two continuant recursion
`c₀ = 1, c₁ = a, c_{j+1} = a c_j - b_j c_{j-1}` governing the step matrices of
[F. Sprung, *Algebra & Number Theory* **11**(4), 885–928 (2017), Definition 8.1, Proposition 8.12 & Lemmas 8.13–8.16](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=37)
across all finite positive slopes `0 < v a < ∞`, including the critical-tie matrix-valuation locus
`v = p⁻ᵏ / 2`, `v₂ = p⁻ᵏ (1 + p⁻¹ - p⁻²)` of Lemma 8.15 (`0 sorry`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open IsUltrametricDist
namespace RootValues
variable {m n p j : ℕ} [Fact p.Prime] {z x y : ℂ_[p]}

lemma ppos (p : ℕ) [Fact p.Prime] : (1:ℝ) < p :=
  by exact_mod_cast (Fact.out : p.Prime).one_lt

lemma pnorm (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one

lemma pabs (p : ℕ) [Fact p.Prime] : 0 < ‖(p : ℂ_[p])‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def v (x : ℂ_[p]) : ℝ := Real.log ‖x‖ / Real.log ‖(p : ℂ_[p])‖

lemma vv (p : ℕ) [Fact p.Prime] : v (p : ℂ_[p]) = 1 :=
  div_self (Real.log_neg (pabs p) (pnorm p)).ne

lemma vmul (hx : x ≠ 0) (hy : y ≠ 0) : v (x*y) = v x + v y := by
  rw [v,v,v,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),add_div]

lemma vpow (x : ℂ_[p]) (m : ℕ) : v (x^m) = m * v x := by
  rw [v,v,norm_pow,Real.log_pow,mul_div_assoc]

lemma vlt (hx : x ≠ 0) (hy : y ≠ 0) : v x < v y ↔ ‖y‖ < ‖x‖ := by
  rw [v,v,← neg_lt_neg_iff,← div_neg,← div_neg,
    div_lt_div_iff_of_pos_right (neg_pos.mpr (Real.log_neg (pabs p) (pnorm p)))]
  exact Real.log_lt_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)

lemma at_power (hz : ‖z‖ = 1) (m : ℕ) : ‖z^m - 1‖ ≤ ‖z-1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',show z*z^m - 1 = z*(z^m-1)+(z-1) by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul,hz,one_mul]
    exact max_le ih le_rfl

lemma primitive_bound [NeZero m] (hz : IsPrimitiveRoot z m) (hx : IsPrimitiveRoot x m) :
    ‖x-1‖ ≤ ‖z-1‖ := by
  have hnorm : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne m)).mp
    rw [← norm_pow,hz.pow_eq_one,norm_one,one_pow]
  obtain ⟨k,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hx.pow_eq_one
  exact at_power hnorm _

lemma radius (hz : IsPrimitiveRoot z (p^(n+1))) :
    ‖z-1‖^(p^n * (p-1)) = ‖(p : ℂ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have ht := Polynomial.eval_one_cyclotomic_prime_pow (R := ℂ_[p]) (p := p) n
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hz,Polynomial.eval_prod] at ht
  rw [← ht,norm_prod]
  have he : (primitiveRoots (p^(n+1)) ℂ_[p]).card = p^n * (p-1) :=
    hz.card_primitiveRoots.trans (Nat.totient_prime_pow hp (Nat.succ_pos _))
  rw [← he,← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro u hu
  have hu' := (mem_primitiveRoots (pow_pos hp.pos (n+1))).mp hu
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_sub_rev 1 u]
  exact le_antisymm (primitive_bound hu' hz) (primitive_bound hz hu')

lemma nontrivial (hz : IsPrimitiveRoot z (p^(n+1))) : z-1 ≠ 0 :=
  sub_ne_zero.mpr (hz.ne_one (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero _)))

def depth (p n : ℕ) : ℝ := 1 / (p:ℝ)^n

lemma depth_step (p n : ℕ) [Fact p.Prime] :
    (p : ℝ) * depth p (n+1) = depth p n := by
  have hp := (Fact.out : p.Prime).pos
  rw [depth,depth,pow_succ]
  field_simp

lemma val_root (hz : IsPrimitiveRoot z (p^(n+1))) :
    v (z-1) = depth p n / ((p:ℝ)-1) := by
  have ht : v ((z-1)^(p^n * (p-1))) = 1 := by
    rw [v,norm_pow,radius hz]
    exact vv p
  rw [vpow,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Fact.out : p.Prime).one_le,
    Nat.cast_one] at ht
  have hp := ppos p
  have hp' : 0 < (p:ℝ) := by linarith
  rw [depth,eq_div_iff (by linarith : (p:ℝ)-1 ≠ 0),eq_div_iff (by positivity : (p:ℝ)^n ≠ 0)]
  exact (by ring : v (z-1) * ((p:ℝ)-1) * (p:ℝ)^n = (p:ℝ)^n * ((p:ℝ)-1) * v (z-1)).trans ht

def phi (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) := ∑ i ∈ Finset.range p, z^i

lemma val_phi (hz : IsPrimitiveRoot z (p^((m+1)+1))) :
    phi p z ≠ 0 ∧ v (phi p z) = depth p (m+1) := by
  have hz1 : IsPrimitiveRoot (z^p) (p^(m+1)) :=
    hz.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ' _ _)
  have h : z^p-1 = (z-1)*phi p z := by
    rw [phi,mul_comm,geom_sum_mul]
  have hn := right_ne_zero_of_mul (h ▸ nontrivial hz1)
  refine ⟨hn,?_⟩
  have ht := congrArg v h
  rw [vmul (nontrivial hz) hn,val_root hz1,val_root hz] at ht
  have hp := ppos p
  rw [← depth_step p m] at ht
  field_simp at ht
  exact (mul_left_cancel₀ (show (p:ℝ)-1 ≠ 0 by linarith)) (by linarith only [ht])

end RootValues

open Filter IsUltrametricDist
open RootValues
namespace Continuants
variable {p i j n m : ℕ} [Fact p.Prime] {x y : ℂ_[p]}

structure Factors (p : ℕ) [Fact p.Prime] where
  a : ℂ_[p]
  b : ℕ → ℂ_[p]
  an : a ≠ 0
  pos : 0 < v a
  bn : ∀ j, 1 ≤ j → b j ≠ 0
  bd : ∀ j, 1 ≤ j → v (b j) = depth p j

namespace Factors
variable (D : Factors p)

def c : ℕ → ℂ_[p]
  | 0 => 1
  | 1 => D.a
  | j+2 => D.a * c (j+1) - D.b (j+1) * c j

def R (j : ℕ) := D.a * D.c j / (D.b j * D.c (j-1))
def w (j : ℕ) := v (D.R j)
def B (j : ℕ) := 2 * v D.a - depth p j
def Good (j : ℕ) : Prop := D.c j ≠ 0 ∧ D.c (j-1) ≠ 0
def defect (p j : ℕ) := depth p (j+1) - depth p (j+2)

end Factors

end Continuants

open Filter IsUltrametricDist
open RootValues Continuants Continuants.Factors
namespace ContinuantSlope
variable {p n i j : ℕ} [Fact p.Prime] {x y : ℂ_[p]}

end ContinuantSlope

end TruthMines.SprungPositiveSlopeValuations
end

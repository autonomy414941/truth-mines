module

public import TruthMines.Results.GraphMean.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A collision of quantized Taylor coefficients

There are 10000 s⁶ independent bits in a pattern. We keep 400 s⁴
coefficients to exponential precision using at most 7 s² nats each.
Only the approximate coefficients must agree.
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

def width (s : ℕ) := 100*s^3
def depth (s : ℕ) := 20*s^2
def radius (s : ℕ) : ℝ := 1/(100*s)
def bins (s : ℕ) := ⌈exp (6*(s:ℝ)^2)⌉₊
abbrev Record (s : ℕ) := Square (depth s) → Fin (bins s)

namespace Window

variable (h : Window n s)
include h

lemma room : 3*s^4 + 2*width s ≤ n := by
  have hh : 2*width s ≤ s^4 := by
    rw [width,← mul_assoc,show 2*100 = 200 by decide,pow_succ' s 3]
    exact Nat.mul_le_mul_right _ h.large
  have := h.lower
  omega

lemma width_le : width s ≤ n := by have := h.room; omega

lemma radius_pos : 0 < radius s := by have := h.pos; unfold radius; positivity

lemma small : radius s ≤ 1 := by
  have := h.pos
  rw [radius,div_le_iff₀ (by positivity)]
  linarith [h.one]

lemma weight_budget (P : Pattern (width s)) (i j : ℕ) :
    moment P (radius s) i j ≤ exp (3*(s:ℝ)^2) := by
  have hs := h.pos
  have he : 2*(width s:ℝ)*radius s = 2*(s:ℝ)^2 := by
    simp only [width,radius,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    field_simp
  have hb : (width s:ℝ)^2 ≤ exp s :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h.width_le) 2).trans h.square_le
  refine (moment_bound P h.radius_pos.le i j).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [h.sq]

lemma record_count : Fintype.card (Record s) < Fintype.card (Pattern (width s)) := by
  have hs := h.pos
  have hh : (bins s:ℝ) ≤ exp (7*(s:ℝ)^2) := by
    have hu := Nat.ceil_lt_add_one (exp_pos (6*(s:ℝ)^2)).le
    rw [show 7*(s:ℝ)^2 = 6*(s:ℝ)^2+(s:ℝ)^2 by ring,exp_add]
    have he : 2 ≤ exp ((s:ℝ)^2) := by linarith [h.one,h.sq,add_one_le_exp ((s:ℝ)^2)]
    have ht : 1 ≤ exp (6*(s:ℝ)^2) := one_le_exp_iff.mpr (by positivity)
    unfold bins
    nlinarith
  simp only [Record,Pattern,Square,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool]
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have ht : exp (1/2) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith [log_two_gt_d9]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hh _) ?_
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le ht _)
  rw [← exp_nat_mul,← exp_nat_mul,exp_lt_exp]
  simp only [depth,width,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith [show 0 < (s:ℝ)^6 by positivity]

def record (h : Window n s) (P : Pattern (width s)) : Record s :=
  fun i => ⟨⌊exp (2*(s:ℝ)^2) * moment P (radius s) i.1.val i.2.val⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (exp_pos _).le
      (moment_nonneg P h.radius_pos.le _ _))).mpr
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.weight_budget P _ _) (exp_pos _).le) ?_
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    rw [← exp_add,exp_lt_exp]
    have := h.pos
    linarith [show 0 < (s:ℝ)^2 by positivity]⟩

lemma collision :
    ∃ P Q : Pattern (width s), P ≠ Q ∧ ∀ i < depth s, ∀ j < depth s,
      |moment P (radius s) i j - moment Q (radius s) i j| ≤ exp (-(2*(s:ℝ)^2)) := by
  obtain ⟨P,Q,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt h.record h.record_count
  refine ⟨P,Q,hne,fun i hi j hj => ?_⟩
  have hh := congrArg Fin.val (congrFun he (⟨i,hi⟩,⟨j,hj⟩))
  let a := exp (2*(s:ℝ)^2)
  let x := moment P (radius s) i j
  let y := moment Q (radius s) i j
  change ⌊a*x⌋₊ = ⌊a*y⌋₊ at hh
  have ha : 0 < a := exp_pos _
  have hx : 0 ≤ x := moment_nonneg P h.radius_pos.le i j
  have hy : 0 ≤ y := moment_nonneg Q h.radius_pos.le i j
  rw [exp_neg,← one_div,le_div_iff₀ ha,mul_comm,← abs_of_pos ha,← abs_mul]
  change |a*(x-y)| ≤ 1
  have hx' := Nat.lt_floor_add_one (a*x)
  have hy' := Nat.lt_floor_add_one (a*y)
  have hx'' := Nat.floor_le (mul_nonneg ha.le hx)
  have hy'' := Nat.floor_le (mul_nonneg ha.le hy)
  rw [hh] at hx' hx''
  rw [abs_le]
  constructor <;> linarith

end Window

end

end TruthMines.Results.GraphMean

import TruthMines.Results.SymmetricTensor.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# A quadrature example at every triple of degrees

The calculation uses only the statement, the elementary trigonometric
identities and finite sums. All trace inequalities hold with equality
in absolute value. The actual target w + 7 has a zero in the growth
disk, while the normalized companion functions are all constant.
-/

noncomputable section

namespace TruthMines.Results.SymmetricTensor.Quadrature

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk Metric Finset Real

variable {q : ℕ}

def angle (j : Fin q) := (j.val : ℝ) * π / q
def val (j : Fin q) := 2*cos (angle j)
def wt (j : Fin q) := 2*sin (angle j)^2/q
def mask (n : ℕ) (j : Fin q) := -cos ((n+2:ℝ)*angle j)

private lemma character (a : ℝ) (n : ℕ) :
    V (2*cos a) n * sin a = sin ((n+1:ℝ)*a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V]
  | one => norm_num [V,sin_two_mul]; ring
  | more n h₁ h₂ =>
    rw [V,sub_mul,mul_assoc,h₁,h₂]
    push_cast
    rw [show ((n:ℝ)+2+1)*a = (((n:ℝ)+1+1)*a)+a by ring]
    have e := two_mul_sin_mul_cos (((n:ℝ)+1+1)*a) a
    rw [show ((n:ℝ)+1+1)*a-a = (n+1:ℝ)*a by ring] at e
    linarith only [e]

private lemma zero_cos {j : ℕ} (hj : 0 < j) (hq : j < q) :
    (∑ i : Fin q, cos (2*j*angle i)) = 0 := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hj.trans hq
  let d := (j:ℝ)*π/q
  have hd : 0 < d := by unfold d; positivity
  have hl : d < π := by
    rw [show d=(j:ℝ)*π/q from rfl,div_lt_iff₀ hp,mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hq) pi_pos
  have hs := sin_pos_of_pos_of_lt_pi hd hl
  apply mul_left_cancel₀ (show (2:ℝ)*sin d ≠ 0 by positivity)
  rw [mul_zero,mul_sum]
  let g := fun i : ℕ => sin ((2*i-1:ℝ)*d)
  have h (i : Fin q) : 2*sin d*cos (2*j*angle i) = g (i.val+1) - g i.val := by
    have h' := two_mul_sin_mul_cos d (2*j*angle i)
    rw [show d-2*j*angle i = -((2*i.val-1:ℝ)*d) by unfold d angle; ring,
      show d+2*j*angle i = (2*((i.val:ℝ)+1)-1)*d by unfold d angle; ring,
      sin_neg] at h'
    unfold g
    push_cast
    linarith only [h']
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1)-g i),sum_range_sub]
  unfold g
  rw [show (2*(q:ℝ)-1)*d = -d+j*(2*π) by unfold d; field_simp; ring,sin_add_nat_mul_two_pi]
  simp

private lemma cos_mean {j : ℕ} (hq : j < q) :
    (∑ i : Fin q, cos (2*j*angle i)) = if j=0 then (q:ℝ) else 0 := by
  by_cases h : j=0
  · simp [h]
  rw [ite_eq_right h]
  exact zero_cos (Nat.pos_of_ne_zero h) hq

private lemma diff (n : ℕ) (j : Fin q) :
    wt j * V (val j) n =
      (cos ((n:ℝ)*angle j) - cos ((n+2:ℝ)*angle j)) * (q:ℝ)⁻¹ := by
  unfold wt val
  rw [cos_sub_cos,show ((n:ℝ)*angle j+(n+2:ℝ)*angle j)/2 = (n+1:ℝ)*angle j by ring,
    show ((n:ℝ)*angle j-(n+2:ℝ)*angle j)/2 = -angle j by ring, sin_neg,← character]
  ring

private lemma even {j : ℕ} (hq : j+1 < q) :
    ∑ i : Fin q, wt i * V (val i) (2*j) = if j=0 then 1 else 0 := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  simp_rw [diff]
  rw [← sum_mul,sum_sub_distrib]
  push_cast
  have hh := cos_mean hq
  push_cast at hh
  rw [show 2*(j:ℝ)+2=2*((j:ℝ)+1) by ring,hh,cos_mean (show j < q by omega)]
  simp only [sub_zero]
  split <;> simp [hp.ne']

private lemma prob (hq : 1 < q) : ∑ i : Fin q, wt i = 1 := by
  simpa [V] using even (j := 0) hq

private lemma square {n : ℕ} (hq : n+1 < q) :
    ∑ i : Fin q, wt i * (V (val i) n)^2 = 1 := by
  have e (i : Fin q) : wt i * V (val i) n ^ 2 =
      (1-cos (2*(n+1:ℝ)*angle i)) * (q:ℝ)⁻¹ := by
    unfold wt val
    rw [mul_assoc 2, cos_two_mul',← character]
    have hh := sin_sq_add_cos_sq ((n+1:ℝ)*angle i)
    rw [← character] at hh
    have hp := congrArg (fun t => t * (q:ℝ)⁻¹) hh
    rw [div_eq_mul_inv]
    linarith only [hp]
  have hh := zero_cos (Nat.succ_pos n) hq
  push_cast at hh
  have hp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  simp_rw [e]
  rw [← sum_mul,sum_sub_distrib,hh]
  simp [hp.ne']

private lemma tested {n : ℕ} (hq : n+2 < q) :
    ∑ i : Fin q, wt i * (mask n i * V (val i) n) = 1/2 := by
  have e (i : Fin q) :
      wt i * (mask n i * V (val i) n) =
        (wt i - wt i * V (val i) (2*(n+1))) * (1/2) := by
    have eq := two_mul_sin_mul_cos ((n+1:ℝ)*angle i) ((n+2:ℝ)*angle i)
    rw [show (n+1:ℝ)*angle i-(n+2:ℝ)*angle i = -angle i by ring,sin_neg,
      show (n+1:ℝ)*angle i+(n+2:ℝ)*angle i = (((2*(n+1) : ℕ):ℝ)+1)*angle i by
        push_cast; ring,← character,← character] at eq
    unfold wt val mask
    have hh := congrArg (fun t => (sin (angle i)/(q:ℝ))*t) eq
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  simp_rw [e]
  rw [← sum_mul,sum_sub_distrib,prob (by omega),even (by omega)]
  norm_num

private lemma adjoint (hq : 2 < q) : ∑ i : Fin q, wt i * ((val i)^2-1) = 0 := by
  have h := even (q := q) (j := 1) hq
  norm_num [V,← sq] at h
  exact h

abbrev Point (q : ℕ) := Fin q × Fin q × Fin q
abbrev Index (q : ℕ) := Point q × Bool

def mass (i : Point q) := wt i.1 * wt i.2.1 * wt i.2.2
def T (m n l : ℕ) (i : Point q) :=
  V (val i.1) m * V (val i.2.1) n * V (val i.2.2) l
def R (m n l : ℕ) (i : Point q) :=
  8*mask m i.1*mask n i.2.1*mask l i.2.2

def X (i : Index q) := val i.1.1
def Y (i : Index q) := val i.1.2.1
def Z (i : Index q) := val i.1.2.2

def trace (m n l : ℕ) (j : Index q) := if j.2 then -T m n l j.1 else T m n l j.1
def μ (m n l : ℕ) (u : ℝ) (j : Index q) :=
  mass j.1 / 2 * (1/u + (if j.2 then R m n l j.1 else -R m n l j.1)/(u+7))

private lemma triple (f g h : Fin q → ℝ) :
    (∑ i : Point q, mass i * (f i.1*g i.2.1*h i.2.2)) =
      (∑ i, wt i*f i)*(∑ i, wt i*g i)*(∑ i, wt i*h i) := by
  rw [Fintype.sum_prod_type,mul_assoc,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold mass
  ring

private lemma signed_moment {m n l : ℕ} (hm : m+2<q) (hn : n+2<q) (hl : l+2<q) :
    ∑ i : Point q, mass i * (R m n l i * T m n l i) = 1 := by
  have he := triple (q := q)
    (fun i => mask m i*V (val i) m)
    (fun i => mask n i*V (val i) n)
    (fun i => mask l i*V (val i) l)
  rw [tested hm,tested hn,tested hl] at he
  have e (i : Point q) : mass i * (R m n l i * T m n l i) =
      8 * (mass i * (mask m i.1*V (val i.1) m *
        (mask n i.2.1*V (val i.2.1) n) * (mask l i.2.2*V (val i.2.2) l))) := by
    unfold T R
    ring
  simp_rw [e]
  rw [← mul_sum,he]
  norm_num

private lemma tensor_square {n l : ℕ} (hn : n+1 < q) (hl : l+1 < q) :
    (∑ i : Point q, mass i * (V (val i.2.1) n^2 * V (val i.2.2) l^2)) = 1 := by
  have h := triple (q := q) (fun _ => 1)
    (fun i => V (val i) n^2) (fun i => V (val i) l^2)
  simp only [one_mul,mul_one,prob (by omega : 1 < q),square hn,square hl] at h
  exact h

private lemma first {k : ℕ} (hk : k+1 < q) :
    (∑ i : Point q, mass i * V (val i.1) (2*k)) = if k=0 then 1 else 0 := by
  have h := triple (q := q) (fun i => V (val i) (2*k)) (fun _ => 1) (fun _ => 1)
  simp only [mul_one,prob (by omega : 1 < q),even hk] at h
  exact h

private lemma other (k : ℕ) (hq : 2 < q) :
    (∑ i : Point q, mass i * ((val i.2.1^2 + val i.2.2^2 - 2) * V (val i.1) (2*k))) = 0 := by
  let f := fun i : Fin q => V (val i) (2*k)
  let g := fun i : Fin q => val i ^ 2 - 1
  have h₁ := triple f g (fun _ => 1)
  have h₂ := triple f (fun _ => 1) g
  have hadj : ∑ i, wt i * g i = 0 := adjoint hq
  rw [hadj,mul_zero,zero_mul] at h₁
  rw [hadj,mul_zero] at h₂
  have hh := congrArg₂ (· + ·) h₁ h₂
  rw [add_zero,← sum_add_distrib] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i _
  unfold f g
  ring

private lemma size (m n l : ℕ) (i : Index q) :
    trace m n l i ^ 2 = P m X i * Q n l Y Z i := by
  unfold trace P Q X Y Z T
  split <;> ring

private lemma nonnegative (m n l : ℕ) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (i : Index q) : 0 ≤ μ m n l u i := by
  have h (s : ℕ) (j : Fin q) : |mask s j| ≤ 1 := by
    rw [mask,abs_neg]; exact abs_cos_le_one _
  have hr : |R m n l i.1| ≤ 8 := by
    unfold R
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    calc
      _ ≤ (8:ℝ) * 1 * 1 * 1 := by gcongr <;> apply h
      _ = 8 := by norm_num
  unfold μ
  refine mul_nonneg (by unfold mass wt; positivity) ?_
  have he : -(if i.2 then R m n l i.1 else -R m n l i.1) ≤ 8 := by
    split <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  rw [← neg_le_iff_add_nonneg',← neg_div,div_le_div_iff₀ hu (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he hu.le]

def target (w : ℂ) := w+7

private lemma target_reg {L : ℝ} (hl : 2 ≤ L) : Regular L target := by
  have de (w : ℂ) : HasDerivAt target 1 w := (hasDerivAt_id' w).add_const 7
  refine ⟨fun z _ => (de z).differentiableAt.differentiableWithinAt,?_,?_⟩
  · intro w _ h hw
    have h' := congrArg Complex.re hw
    norm_num [target] at h'
    linarith
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  have e : target w = w-1+8 := by unfold target; ring
  have e' : target 1 = 8 := by unfold target; ring
  rw [e,e']
  apply (norm_add_le _ _).trans
  norm_num
  linarith [Real.add_one_le_exp L]

private lemma reg {L : ℝ} (hl : 0 ≤ L) : Regular L (fun _ => 1) := by
  refine ⟨differentiableOn_const _,fun _ _ _ => one_ne_zero,fun _ _ => ?_⟩
  rw [norm_one,mul_one]
  linarith [Real.add_one_le_exp L]

private lemma target_rep {m n l : ℕ} (hm : m+2<q) (hn : n+2<q) (hl : l+2<q)
    {L : ℝ} (hl' : 2 ≤ L) :
    Represents L (μ (q := q) m n l) (trace m n l) 0 target := by
  refine ⟨target_reg hl',fun u _ _ => ?_⟩
  have de : HasDerivAt target 1 u := (hasDerivAt_id' _).add_const 7
  have e : (deriv target (u : ℂ) / target u).re = 1/(u+7) := by
    rw [de.deriv]
    unfold target
    norm_cast
  rw [e,zero_div]
  have ss : (∑ j : Index q, μ m n l u j * trace m n l j) = 0-1/(u+7) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j : Point q, (-1/(u+7)) * (mass j * (R m n l j * T m n l j)) := by
        apply sum_congr rfl
        intro j _
        simp only [Fintype.sum_bool, μ, trace, Bool.false_eq_true, ite_true, ite_false]
        ring
      _ = _ := by rw [← Finset.mul_sum,signed_moment hm hn hl]; ring
  rw [← ss]
  exact hasSum_fintype _

private lemma comp {m n l : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {W : Index q → ℝ} {r : ℝ} (g : Point q → ℝ)
    (hW : ∀ j, W j = g j.1) (hr : ∑ j, mass j * g j = r) :
    Companion L (μ m n l) W r := by
  refine ⟨fun _ => 1,reg hL,fun u _ _ => ?_⟩
  simp only [deriv_const',zero_div,Complex.zero_re,sub_zero]
  have ss : (∑ j, μ m n l u j * W j) = r/u := by
    rw [Fintype.sum_prod_type,← hr,div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [Fintype.sum_bool,μ,hW,Bool.false_eq_true,ite_true,ite_false]
    ring
  rw [← ss]
  exact hasSum_fintype _

/-- A nonconstant target, for arbitrary degrees. The trace upper
bound is attained in absolute value at every single index. -/
theorem realized (m n l : ℕ) (hq : 2*m+n+l+11 < q) :
    System m n l (2*((m:ℝ)+1)) (μ (q := q) m n l) X Y Z (trace m n l) target ∧
    (∀ j : Index q, trace m n l j ^ 2 = P m X j * Q n l Y Z j) ∧
    target (-7) = 0 := by
  refine ⟨⟨nonnegative m n l, fun j => (size m n l j).le,
    target_rep (by omega) (by omega) (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) m]),
    comp (by positivity) (fun i => V (val i.2.1) n ^ 2 * V (val i.2.2) l ^ 2) (fun _ => rfl)
      (tensor_square (by omega) (by omega)),
    fun k hk => comp (by positivity) (fun i => V (val i.1) (2*k)) (fun _ => rfl)
      (first (by omega)),
    fun k _ => comp (by positivity) (fun i => (val i.2.1 ^ 2 + val i.2.2 ^ 2 - 2) *
      V (val i.1) (2*k)) (fun _ => rfl) (other k (by omega))⟩,
    size m n l,by norm_num [target]⟩


end TruthMines.Results.SymmetricTensor.Quadrature

import TruthMines.Results.Fourfold.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Independent examples of the two trace systems

Both examples have target w + 5, with a zero in the disk of the
hypotheses. The sign bit varies the target logarithmic derivative
without changing any companion measure. The first example uses
the first four Catalan moments. The second uses the squared traces
of two conjugate icosahedral representations. These examples test
consistency of Theorem 3 independently of the transfer theorems.
-/

noncomputable section

namespace TruthMines.Results.Fourfold.Examples

open Metric TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

def target (w : ℂ) := w + 5

private lemma target_regular : Regular 2 target := by
  have de (w : ℂ) : HasDerivAt target 1 w := (hasDerivAt_id' w).add_const 5
  refine ⟨fun z _ => (de z).differentiableAt.differentiableWithinAt,?_,?_⟩
  · intro w _ h hw
    have h' := congrArg Complex.re hw
    norm_num [target] at h'
    linarith
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  have e : target w = w-1+6 := by unfold target; ring
  have e' : target 1 = 6 := by unfold target; ring
  rw [e,e']
  apply (norm_add_le _ _).trans
  norm_num
  linarith [Real.add_one_le_exp 2]

private lemma unit_regular : Regular 2 (fun _ => 1) := by
  refine ⟨differentiableOn_const _,fun _ _ _ => one_ne_zero,fun _ _ => ?_⟩
  rw [norm_one,mul_one]
  linarith [Real.add_one_le_exp 2]

variable {α : Type} [Fintype α]

def weight (p : α → ℝ) (k : ℝ) (u : ℝ) (i : α × Bool) :=
  p i.1 / 2 * (1/u + (if i.2 then k else -k)/(u+5))

def signed (T : α → ℝ) (i : α × Bool) := if i.2 then -T i.1 else T i.1

def liftTrace (X : Fin 4 → α → ℝ) (i : Fin 4) (j : α × Bool) := X i j.1

variable {p T : α → ℝ} {k : ℝ}

omit [Fintype α] in
private lemma weight_nn (hp : ∀ j, 0 ≤ p j) (hk : 0 ≤ k) (hk' : k ≤ 6)
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (j : α × Bool) : 0 ≤ weight p k u j := by
  unfold weight
  refine mul_nonneg (div_nonneg (hp _) (by norm_num)) ?_
  split
  · positivity
  rw [neg_div]
  have le : k/(u+5) ≤ 1/u := by
    rw [div_le_div_iff₀ (by positivity) hu]
    linarith [mul_le_mul_of_nonneg_right hk' hu.le]
  linarith

private lemma target_rep (hk : k * ∑ j, p j * T j = 1) :
    Represents 2 (weight p k) (signed T) 0 target := by
  refine ⟨target_regular,fun u _ _ => ?_⟩
  have de : HasDerivAt target 1 u := (hasDerivAt_id' _).add_const 5
  have e : (deriv target (u : ℂ) / target u).re = 1/(u+5) := by
    rw [de.deriv]
    unfold target
    norm_cast
  rw [e,zero_div]
  have ss : (∑ j, weight p k u j * signed T j) = 0-1/(u+5) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, (-k/(u+5)) * (p j * T j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Fintype.sum_bool, weight, signed, Bool.false_eq_true, ite_true, ite_false]
        ring
      _ = _ := by
        rw [← Finset.mul_sum,div_mul_eq_mul_div,neg_mul,hk]
        ring
  rw [← ss]
  exact hasSum_fintype _

private lemma comp {Y : α × Bool → ℝ} {r : ℝ} (U : α → ℝ)
    (hY : ∀ j, Y j = U j.1) (hr : ∑ j, p j * U j = r) :
    Companion 2 (weight p k) Y r := by
  refine ⟨fun _ => 1,unit_regular,fun u _ _ => ?_⟩
  simp only [deriv_const',zero_div,Complex.zero_re,sub_zero]
  have ss : (∑ j, weight p k u j * Y j) = r/u := by
    rw [Fintype.sum_prod_type,← hr,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fintype.sum_bool,weight,hY, Bool.false_eq_true, ite_true, ite_false]
    ring
  rw [← ss]
  exact hasSum_fintype _

omit [Fintype α] in
private lemma signed_sq {X : Fin 4 → α → ℝ}
    (ht : ∀ j, T j ^ 2 ≤ X 0 j*X 1 j*X 2 j*X 3 j) (j : α × Bool) :
    signed T j ^ 2 ≤ liftTrace X 0 j * liftTrace X 1 j * liftTrace X 2 j * liftTrace X 3 j := by
  unfold signed liftTrace
  split
  · rw [neg_sq]; exact ht _
  exact ht _

namespace Independent

abbrev Ω := Fin 4 → Fin 3

def mass : Fin 3 → ℝ := ![1/3,1/2,1/6]
def val : Fin 3 → ℝ := ![0,1,3]
def useT : Fin 3 → ℝ := ![0,1,1]
def μ (s : Ω) := ∏ i, mass (s i)
def X (i : Fin 4) (s : Ω) := val (s i)
def T₀ (s : Ω) := ∏ i, useT (s i)

private lemma factorize (g : Fin 4 → Fin 3 → ℝ) :
    (∑ s, μ s * ∏ i, g i (s i)) = ∏ i, ∑ j, mass j * g i j := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

private lemma single (i : Fin 4) (g : Fin 3 → ℝ) :
    (∑ s, μ s * g (s i)) = ∑ j, mass j * g j := by
  have hh := factorize (fun a j => if a = i then g j else 1)
  have e (s : Ω) : (∏ a, if a = i then g (s a) else 1) = g (s i) :=
    Fintype.prod_ite_eq' i (fun a => g (s a))
  simp only [e] at hh
  rw [hh]
  have r (a : Fin 4) :
      (∑ j, mass j * (if a=i then g j else 1)) =
        if a=i then (∑ j, mass j*g j) else 1 := by
    by_cases h : a=i
    · simp [h]
    · norm_num [h,Fin.sum_univ_three,mass]
  simp only [r]
  exact Fintype.prod_ite_eq' i (fun _ => ∑ j, mass j*g j)

private lemma two (i k : Fin 4) (hne : i ≠ k) (g h : Fin 3 → ℝ) :
    (∑ s, μ s * (g (s i) * h (s k))) =
      (∑ j, mass j*g j) * (∑ j, mass j*h j) := by
  have hh := factorize (fun a j => (if a=i then g j else 1)*(if a=k then h j else 1))
  have e (s : Ω) : (∏ a, if a=i then g (s a) else 1) = g (s i) :=
    Fintype.prod_ite_eq' i (fun a => g (s a))
  have e' (s : Ω) : (∏ a, if a=k then h (s a) else 1) = h (s k) :=
    Fintype.prod_ite_eq' k (fun a => h (s a))
  simp only [Finset.prod_mul_distrib,e,e'] at hh
  rw [hh]
  have r (a : Fin 4) :
      (∑ j, mass j * ((if a=i then g j else 1)*(if a=k then h j else 1))) =
        (if a=i then (∑ j, mass j*g j) else 1) *
        (if a=k then (∑ j, mass j*h j) else 1) := by
    by_cases hi : a=i
    · simp [hi,hne]
    by_cases hk : a=k
    · simp [hk,hne.symm]
    norm_num [hi,hk,Fin.sum_univ_three,mass]
  simp only [r,Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (Fintype.prod_ite_eq' i (fun _ => ∑ j, mass j*g j))
    (Fintype.prod_ite_eq' k (fun _ => ∑ j, mass j*h j))

private lemma T_sq (s : Ω) : T₀ s ^ 2 ≤ X 0 s * X 1 s * X 2 s * X 3 s := by
  rw [T₀,← Finset.prod_pow,← Fin.prod_univ_four (X · s)]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro i _
  unfold X
  generalize s i = j
  fin_cases j <;> norm_num [val,useT]

private lemma prob : 81/16 * ∑ s, μ s * T₀ s = 1 := by
  unfold T₀
  rw [factorize (fun _ => useT)]
  norm_num [Fin.sum_univ_three,Fin.prod_univ_four,mass,useT]

private lemma pos (s : Ω) : 0 ≤ μ s := by
  apply Finset.prod_nonneg
  intro i _
  generalize s i = j
  fin_cases j <;> norm_num [mass]

private def A (j : Fin 3) := val j - 1
private def B (j : Fin 3) := val j ^ 2 - 3 * val j + 1

/-- Four independent copies of the distribution with moments 1,1,2,5,14. -/
theorem realized : System 2 (weight μ (81/16)) (liftTrace X) (signed T₀) target ∧
    Separate 2 (weight μ (81/16)) (liftTrace X) ∧ target (-5) = 0 := by
  have sep : Separate 2 (weight μ (81/16)) (liftTrace X) := by
    refine ⟨fun i => comp (fun s => B (s i)) (fun _ => rfl) ?_,
      fun i k => comp (fun s => A (s i)*B (s k)) (fun _ => rfl) ?_,
      fun i k h => comp (fun s => B (s i)*B (s k)) (fun _ => rfl) ?_,
      fun i => comp (fun s => B (s i)*B (s i)) (fun _ => rfl) ?_⟩
    · rw [single i B]
      norm_num [Fin.sum_univ_three,B,val,mass]
    · by_cases hi : i=k
      · subst k
        rw [single i (fun j => A j*B j)]
        norm_num [Fin.sum_univ_three,A,B,val,mass]
      rw [two i k hi A B]
      norm_num [Fin.sum_univ_three,A,B,val,mass]
    · rw [two i k (ne_of_lt h) B B]
      norm_num [Fin.sum_univ_three,B,val,mass]
    · rw [single i (fun j => B j*B j)]
      norm_num [Fin.sum_univ_three,B,val,mass]
  refine ⟨⟨weight_nn pos (by norm_num) (by norm_num),?_,signed_sq T_sq,
    target_rep prob,comp (fun _ => 1) (fun _ => rfl) ?_,
    fun i => comp (fun s => A (s i)) (fun _ => rfl) ?_,
    fun i k h => comp (fun s => A (s i)*A (s k)) (fun _ => rfl) ?_,
    Or.inl sep⟩,sep,by norm_num [target]⟩
  · intro i j
    unfold liftTrace X
    generalize j.1 i = k
    fin_cases k <;> norm_num [val]
  · rw [single 0 (fun _ => 1)]
    norm_num [Fin.sum_univ_three,mass]
  · rw [single i A]
    norm_num [Fin.sum_univ_three,A,val,mass]
  · rw [two i k (ne_of_lt h) A A]
    norm_num [Fin.sum_univ_three,A,val,mass]

end Independent

namespace Icosahedral

def μ : Fin 5 → ℝ := ![1/60,15/60,20/60,12/60,12/60]
def r := (3+Real.sqrt 5)/2
def s := (3-Real.sqrt 5)/2

def row : Fin 5 → ℝ := ![4,0,1,r,s]
def row' : Fin 5 → ℝ := ![4,0,1,s,r]
def X : Fin 4 → Fin 5 → ℝ := ![row,row',1,1]
def T₀ : Fin 5 → ℝ := ![1,0,1,1,1]

private lemma sum_roots : r+s=3 := by unfold r s; ring
private lemma prod_roots : r*s=1 := by
  unfold r s
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private lemma bounds : 0 ≤ r ∧ 0 ≤ s := by
  unfold r s
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]⟩

private lemma pos (j : Fin 5) : 0 ≤ μ j := by fin_cases j <;> norm_num [μ]
private lemma nn (i : Fin 4) (j : Fin 5) : 0 ≤ X i j := by
  have ⟨hr,hs⟩ := bounds
  fin_cases i <;> fin_cases j <;> norm_num [X,row,row'] <;> assumption

private lemma T_sq (j : Fin 5) : T₀ j ^ 2 ≤ X 0 j * X 1 j * X 2 j * X 3 j := by
  fin_cases j <;> norm_num [T₀,X,row,row'] <;> linarith only [prod_roots]

private lemma prob : 4/3 * ∑ j, μ j * T₀ j = 1 := by
  norm_num [Fin.sum_univ_five,μ,T₀]

private def A (i : Fin 4) (j : Fin 5) := X i j-1
private def B (i : Fin 4) (j : Fin 5) := X i j ^ 2 - 3 * X i j + 1
private def C : Fin 5 → ℝ := ![5,1,-1,0,0]

private lemma br : r^2-3*r+1=0 := by
  nlinarith only [congrArg (fun t => t*r) sum_roots,prod_roots]
private lemma bs : s^2-3*s+1=0 := by
  nlinarith only [congrArg (fun t => t*s) sum_roots,prod_roots]

private lemma table (i : Fin 4) (hi : i ≤ 1) (j : Fin 5) : B i j = C j := by
  fin_cases i <;> norm_num at hi <;> fin_cases j <;>
    norm_num [B,X,C,row,row'] <;> linarith only [br,bs]

private lemma table' (i : Fin 4) (hi : i ≤ 1) (j : Fin 5) :
    fourth (doubled (X i)) j = ![(5 : ℝ),5,-1,0,0] j := by
  have e : (r-2)^2=s := by linarith only [sum_roots,br]
  have e' : (s-2)^2=r := by linarith only [sum_roots,bs]
  fin_cases i <;> norm_num at hi <;> fin_cases j <;>
    norm_num [fourth,doubled,X,row,row',e,e'] <;> linarith only [br,bs]

private lemma valueA (i : Fin 4) : ∑ j, μ j * A i j = 0 := by
  fin_cases i <;> norm_num [Fin.sum_univ_five,μ,A,X,row,row'] <;> linarith only [sum_roots]

private lemma valueAA (i k : Fin 4) (h : i < k) : ∑ j, μ j * (A i j * A k j) = 0 := by
  fin_cases i <;> fin_cases k <;> norm_num at h <;>
    norm_num [Fin.sum_univ_five,μ,A,X,row,row']
  linarith only [sum_roots,prod_roots]

private lemma valueC (i : Fin 4) (hi : i ≤ 1) : ∑ j, μ j * ((A i j-1)*C j) = 0 := by
  fin_cases i <;> norm_num at hi <;> norm_num [Fin.sum_univ_five,μ,A,X,row,row',C]

/-- The coincident case, with the first two rows distinct on both
order-five classes. The paired values are interchanged by doubling. -/
theorem realized : System 2 (weight μ (4/3)) (liftTrace X) (signed T₀) target ∧
    Coincident 2 (weight μ (4/3)) (liftTrace X) ∧
    liftTrace X 0 ≠ liftTrace X 1 ∧ target (-5) = 0 := by
  have eq : Coincident 2 (weight μ (4/3)) (liftTrace X) := by
    refine ⟨funext (fun j => ?_),funext (fun j => ?_), fun i hi => ⟨?_,?_⟩⟩
    · exact (table 0 (by decide) j.1).trans (table 1 (by decide) j.1).symm
    · exact (table' 0 (by decide) j.1).trans (table' 1 (by decide) j.1).symm
    · refine comp (fun j => C j*C j) (fun j => ?_) ?_
      · exact congrArg₂ (·*·) (table i hi j.1) (table i hi j.1)
      norm_num [Fin.sum_univ_five,μ,C]
    · exact comp (fun j => (A i j-1)*C j)
        (fun j => congrArg (fun t => (A i j.1-1)*t) (table i hi j.1)) (valueC i hi)
  refine ⟨⟨weight_nn pos (by norm_num) (by norm_num),fun i j => nn i j.1,signed_sq T_sq,
    target_rep prob,comp (fun _ => 1) (fun _ => rfl) ?_,
    fun i => comp (A i) (fun _ => rfl) (valueA i),
    fun i k h => comp (fun j => A i j*A k j) (fun _ => rfl) (valueAA i k h),
    Or.inr eq⟩,eq,?_,by norm_num [target]⟩
  · norm_num [Fin.sum_univ_five,μ]
  intro he
  have e : r=s := congrFun he (3,true)
  unfold r s at e
  linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]

end Icosahedral


end TruthMines.Results.Fourfold.Examples

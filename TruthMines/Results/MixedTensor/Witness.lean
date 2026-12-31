module

public import TruthMines.Results.MixedTensor.Statement
public import TruthMines.Results.MixedTensor.WitnessQuadrature
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Non-vacuity on seven mixed tensor rows

The positive singular component has total weight exactly `1/u` and
uses genuinely different, fourth-power-coincident first and second trace
rows. A separate six-atom perturbation has positive mass and realizes the
nonconstant target `w + 7`, with a zero inside the modeled disk (not in
the forbidden interval). These are finite analytic witnesses, not claims
to construct automorphic representations.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor.Witness

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset Metric


abbrev Label := WitnessQuadrature.Node ⊕ (Fin 3 × Bool)
def bump (k : MixedKind) : Fin 3 → ℝ :=
  match k with
  | .tripleCubic _ => ![1/4,0,-1/4]
  | .tripleQuartic _ => ![-1/4,1/2,-1/4]
  | _ => fun _ => -1/6

def sg (z : Bool) : ℝ := if z then 1 else -1
def level (i : Fin 3) : ℝ := (i.val : ℝ)+3
def mu (k : MixedKind) (u : ℝ) : Label → ℝ
  | .inl p => WitnessQuadrature.mass p/u
  | .inr (a,z) => 1 + sg z * bump k a/(u+7)
def X (i : Fin 4) : Label → ℝ
  | .inl p => WitnessQuadrature.row i p
  | .inr (a,_) => level a
def T : Label → ℝ
  | .inl _ => 0
  | .inr (_,z) => sg z

def inc (k : MixedKind) (i : Fin k.arity) : Fin 4 :=
  ⟨i.val, by apply lt_of_lt_of_le i.isLt; cases k <;> simp [MixedKind.arity]⟩
def rows (k : MixedKind) (i : Fin k.arity) : Label → ℝ := X (inc k i)
def target (w : ℂ) := w+7

private theorem pos (k : MixedKind) {u : ℝ} (hu : 0 < u) (p : Label) :
    0 ≤ mu k u p := by
  rcases p with p | ⟨a,z⟩
  · exact div_nonneg (WitnessQuadrature.mass_nonneg _) hu.le
  · cases k <;> cases z <;> fin_cases a <;> simp [mu,sg,bump] <;>
      field_simp [show (0:ℝ)<u+7 by linarith] <;> linarith

private theorem nonnegative (i : Fin 4) (p : Label) : 0 ≤ X i p := by
  cases p with
  | inl p => exact WitnessQuadrature.row_nonneg _ _
  | inr p => dsimp [X,level]; positivity

private theorem log_regular (C : ℝ) (hC : |C| ≤ 1000) :
    Regular 12000 (fun w : ℂ => Complex.exp (-(C:ℂ)*w)) := by
  refine ⟨by fun_prop, fun w _ _ => Complex.exp_ne_zero _, ?_⟩
  intro w hw
  have h₁ : |w.re-1| ≤ 12 := by
    calc |w.re-1| = |(w-1).re| := by simp
         _ ≤ ‖w-1‖ := Complex.abs_re_le_norm _
         _ ≤ 12 := by simpa [dist_eq_norm] using hw
  have hh := mul_le_mul hC h₁ (abs_nonneg _) (by norm_num : (0:ℝ)≤1000)
  simp only [Complex.norm_exp, mul_one, ← Real.exp_add, Real.exp_le_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero]
  have h := neg_abs_le (C*(w.re-1))
  rw [abs_mul] at h
  linarith

private theorem comp (k : MixedKind) (Y : Label → ℝ) (F : WitnessQuadrature.Node → ℝ)
    (G : Fin 3 → ℝ) (r : ℝ) (hF : ∀ p, Y (.inl p) = F p)
    (hG : ∀ a z, Y (.inr (a,z)) = G a) (h₀ : WitnessQuadrature.E F = r)
    (hb : |2*∑ a, G a| ≤ 1000) : Companion 12000 (mu k) Y r := by
  let C : ℝ := 2*∑ a, G a
  let f := fun w : ℂ => Complex.exp (-(C:ℂ)*w)
  refine ⟨f,log_regular C hb, fun u _ _ => ?_⟩
  have der : HasDerivAt f (-(C:ℂ)*f u) (u:ℂ) := by
    simpa [f,mul_comm] using (((hasDerivAt_id (u:ℂ)).const_mul (-(C:ℂ))).cexp)
  have ld : (deriv f (u:ℂ)/f u).re = -C := by
    rw [der.deriv,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]; simp
  have hf : (∑ p : WitnessQuadrature.Node, (WitnessQuadrature.mass p/u)*Y (.inl p)) = r/u := by
    rw [← h₀, WitnessQuadrature.E, Finset.sum_div]; apply sum_congr rfl
    intro j _; rw [hF]; ring
  have hg : (∑ p : Fin 3 × Bool, mu k u (.inr p)*Y (.inr p)) = C := by
    rw [Fintype.sum_prod_type]; change _ = 2 * ∑ a, G a
    rw [mul_sum]; apply sum_congr rfl; intro a _
    simp only [Fintype.sum_bool,mu,sg,hG,ite_true,Bool.false_eq_true,ite_false]; ring
  have h : (∑ p, mu k u p*Y p) = r/u - (deriv f (u:ℂ)/f u).re := by
    rw [Fintype.sum_sum_type,ld, hg]; change (∑ p : WitnessQuadrature.Node, WitnessQuadrature.mass p/u*Y (.inl p))+C = _
    rw [hf]; ring
  rw [← h]; exact hasSum_fintype _

/-- The coincident honest rows are different already on a positive-weight node. -/
theorem rows_distinct : X 0 ≠ X 1 := by
  intro h
  have hh := congrFun h (.inl (3,0,0))
  change WitnessQuadrature.plus = WitnessQuadrature.minus at hh
  unfold WitnessQuadrature.plus WitnessQuadrature.minus at hh
  linarith [Real.sqrt_pos.mpr (by norm_num : 0 < (5:ℝ))]

/-- The unperturbed block supplies a genuine unit pole, not a vacuous zero measure. -/
theorem singular_mass (k : MixedKind) (u : ℝ) :
    ∑ p : WitnessQuadrature.Node, mu k u (.inl p) = 1/u := by
  have h := WitnessQuadrature.total
  change (∑ p, WitnessQuadrature.mass p * (1:ℝ)) = 1 at h
  simp only [mul_one] at h
  change (∑ p, WitnessQuadrature.mass p/u) = 1/u
  rw [← Finset.sum_div,h]

private theorem equiv_X : CoincidentPair (X 0) (X 1) := by
  have h := WitnessQuadrature.pair_coincident
  constructor <;> funext j <;> cases j with
  | inl p => first | exact congrFun h.1 p | exact congrFun h.2 p
  | inr p => rfl

local macro "bumpbound" : tactic => `(tactic| norm_num [Fin.sum_univ_three,level,adj,fourth])

private theorem base_four (k : MixedKind) : BaseSystem 12000 (mu k) X := by
  refine ⟨fun _ h _ j => pos _ h j, nonnegative, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comp k 1 1 (fun _ => 1) 1 (fun _ => rfl) (fun _ _ => rfl) WitnessQuadrature.total (by bumpbound)
  · intro i
    exact comp k _ _ (fun a => level a-1) _ (fun _ => rfl) (fun _ _ => rfl)
      (WitnessQuadrature.mean_adj i) (by bumpbound)
  · intro i
    exact comp k _ _ (fourth level) _ (fun _ => rfl) (fun _ _ => rfl)
      (WitnessQuadrature.mean_fourth i) (by bumpbound)
  · intro i
    exact comp k _ _ (fun a => fourth level a * fourth level a) _ (fun _ => rfl)
      (fun _ _ => rfl) (WitnessQuadrature.mean_square i) (by bumpbound)
  · intro i
    exact comp k _ _ (fun a => (level a-1-1)*fourth level a) _ (fun _ => rfl)
      (fun _ _ => rfl) (WitnessQuadrature.mean_quot i) (by bumpbound)
  · intro i j
    exact comp k _ _ (fun a => (level a-1)*fourth level a) _ (fun _ => rfl)
      (fun _ _ => rfl) (WitnessQuadrature.mean_adj_fourth i j) (by bumpbound)
  · intro i j hij
    exact comp k _ _ (fun a => (level a-1)*(level a-1)) _ (fun _ => rfl)
      (fun _ _ => rfl) (WitnessQuadrature.mean_adj_adj i j hij) (by bumpbound)
  · intro i j hij
    by_cases he : i=0 ∧ j=1
    · obtain ⟨rfl,rfl⟩ := he; exact Or.inr equiv_X
    · exact Or.inl (comp k _ _ (fun a => fourth level a * fourth level a) _
        (fun _ => rfl) (fun _ _ => rfl) (WitnessQuadrature.mean_fourth_fourth i j hij he) (by bumpbound))

private theorem base (k : MixedKind) : BaseSystem 12000 (mu k) (rows k) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := base_four k
  exact ⟨h₀,fun i => h₁ _,h₂,fun i => h₃ _,fun i => h₄ _,fun i => h₅ _,
    fun i => h₆ _, fun i q => h₇ _ _,fun i q h => h₈ (inc k i) (inc k q) h,
    fun i q h => h₉ (inc k i) (inc k q) h⟩

private theorem signed_sum (k : MixedKind) {u : ℝ} (Y : Label → ℝ) (G : Fin 3 → ℝ)
    (hF : ∀ p, Y (.inl p) = 0) (hG : ∀ a z, Y (.inr (a,z)) = sg z * G a) :
    ∑ j, mu k u j * Y j = (2 * ∑ a, bump k a * G a)/(u+7) := by
  rw [Fintype.sum_sum_type]
  simp only [hF,mul_zero,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type,mul_sum,Finset.sum_div]
  apply sum_congr rfl; intro a _
  simp only [Fintype.sum_bool,mu,sg,hG,ite_true,Bool.false_eq_true,ite_false]; ring

private theorem comp_signed (k : MixedKind) (Y : Label → ℝ) (G : Fin 3 → ℝ)
    (hF : ∀ p, Y (.inl p) = 0) (hG : ∀ a z, Y (.inr (a,z)) = sg z * G a)
    (h₀ : (∑ a, bump k a * G a) = 0) : Companion 12000 (mu k) Y 0 := by
  refine ⟨fun _ => 1, ⟨differentiableOn_const _, fun _ _ _ => one_ne_zero,
    fun _ _ => by simp⟩,fun u _ _ => ?_⟩
  have h := signed_sum (u:=u) k Y G hF hG
  rw [h₀, mul_zero, zero_div] at h
  have H := hasSum_fintype (fun j => mu k u j*Y j)
  rw [h] at H
  simpa using H

private theorem extra (k : MixedKind) : k.extra 12000 (mu k) (rows k) T := by
  cases k with
  | twoQuarticCoincident => exact equiv_X
  | tripleCubic r =>
    exact comp_signed _ T (fun _ => 1) (fun _ => rfl) (fun _ _ => by simp [T])
      (by norm_num [Fin.sum_univ_three,bump])
  | tripleQuartic r =>
    exact ⟨comp_signed _ T (fun _ => 1) (fun _ => rfl) (fun _ _ => by simp [T])
      (by norm_num [Fin.sum_univ_three,bump]),
      comp_signed _ _ (fun a => level a-1) (fun _ => by simp [T])
        (fun a z => by simp [T,rows,X,adj]; ring) (by norm_num [Fin.sum_univ_three,bump,level])⟩
  | fourMixed _ => trivial

private theorem trace_bound (k : MixedKind) (j : Label) :
    T j ^ 2 ≤ k.boundTrace (rows k) j := by
  rcases j with p | ⟨a,z⟩
  · cases k with
    | twoQuarticCoincident =>
      have h0 := nonnegative 0 (.inl p); have h1 := nonnegative 1 (.inl p)
      simp [T,MixedKind.boundTrace]; positivity
    | tripleCubic r | tripleQuartic r | fourMixed r =>
      cases r <;> simp only [T,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        MixedKind.boundTrace,FactorType.sqTrace,rows] <;>
        repeat' first | exact sq_nonneg _ | exact nonnegative _ _ | apply mul_nonneg
  · cases k with
    | twoQuarticCoincident => fin_cases a <;> cases z <;> norm_num [T,sg,MixedKind.boundTrace,rows,X,adj,fourth,level]
    | tripleCubic r | tripleQuartic r | fourMixed r =>
      cases r <;> fin_cases a <;> cases z <;>
        norm_num [T,sg,MixedKind.boundTrace,FactorType.sqTrace,rows,X,adj,fourth,level]

private def multiplier : MixedKind → Fin 3 → ℝ
  | .tripleCubic _, a => level a-2
  | .tripleQuartic _, a => fourth level a
  | _, _ => 1

private theorem represents_target (k : MixedKind) :
    Represents 12000 (mu k) (k.targetTrace (rows k) T) 0 target := by
  have der (w : ℂ) : HasDerivAt target 1 w := (hasDerivAt_id' w).add_const 7
  refine ⟨⟨fun w _ => (der w).differentiableAt.differentiableWithinAt, ?_, ?_⟩, ?_⟩
  · intro w _ hw e; have := congrArg Complex.re e; norm_num [target] at this; linarith
  · intro w hw
    have h : ‖w-1‖ ≤ 12 := by simpa [dist_eq_norm] using hw
    have eq : target w = (w-1)+8 := by unfold target; ring
    rw [eq]; apply (norm_add_le _ _).trans
    norm_num [target]
    linarith [Real.add_one_le_exp 12000]
  · intro u _ _
    have h := signed_sum (u:=u) k (k.targetTrace (rows k) T) (multiplier k)
      (by intro p; cases k <;> simp [MixedKind.targetTrace,T])
      (by intro a z; cases k <;> simp [MixedKind.targetTrace,multiplier,rows,X,T,adj,fourth] <;> ring)
    have prob : 2 * ∑ a, bump k a * multiplier k a = -1 := by
      cases k <;> norm_num [Fin.sum_univ_three,bump,multiplier,level,fourth]
    have ld : (deriv target (u:ℂ) /target u).re = 1/(u+7) := by
      rw [(der _).deriv]; unfold target; norm_cast
    rw [prob] at h
    have H := hasSum_fintype (fun j => mu k u j*k.targetTrace (rows k) T j)
    rw [h] at H
    simpa only [zero_div, ld, zero_sub, neg_div] using H

/-- Every row has a genuine positive quadrature and the same nonconstant
target. Its zero at −7 is outside the asserted interval. -/
theorem realized (k : MixedKind) :
    MixedSystem k 12000 (mu k) (rows k) T target ∧ target (-7) = 0 ∧ target 0 ≠ 0 :=
  ⟨⟨base k, trace_bound k, extra k, represents_target k⟩, by norm_num [target], by norm_num [target]⟩

end TruthMines.Results.MixedTensor.Witness

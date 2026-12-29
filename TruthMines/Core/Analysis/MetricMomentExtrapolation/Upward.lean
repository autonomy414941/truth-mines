/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.MetricMomentExtrapolation.Cuts
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace TruthMines.Core.Analysis.MetricMomentExtrapolation

open Finset

variable {ι : Type} [Fintype ι]

private theorem holder_mean_power {w f g : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) {q : ℝ} (hq : 1 < q) :
    mean w (fun i => f i * g i ^ (q-1)) ≤
      (mean w (fun i => f i^q))^(1/q) * (mean w (fun i => g i^q))^((q-1)/q) := by
  let p := q / (q-1)
  have hqp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by unfold p; positivity
  have hdiv : 1/p = (q-1)/q := by
    dsimp [p]; field_simp
  have hadd : 1/q + 1/p = 1 := by rw [hdiv]; field_simp; ring
  have hmul : (q-1)*p = q := by dsimp [p]; field_simp
  let u i := w i ^ (1/q) * f i
  let v i := w i ^ (1/p) * g i ^ (q-1)
  have hu i : 0 ≤ u i := by dsimp [u]; positivity [hw i, hf i]
  have hv i : 0 ≤ v i := by dsimp [v]; positivity [hw i, hg i]
  have huv (i : ι) : u i * v i = w i * (f i * g i^(q-1)) := by
    calc
      u i * v i = (w i ^ (1/q) * w i ^ (1/p)) * (f i * g i^(q-1)) := by unfold u v; ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (hw i) (by positivity : 0 ≤ 1/q)
          (by positivity : 0 ≤ 1/p), hadd, Real.rpow_one]
  have huq (i : ι) : u i^q = w i * f i^q := by
    rw [show u i = w i^(1/q)*f i from rfl,
      Real.mul_rpow (Real.rpow_nonneg (hw i) _) (hf i),
      ← Real.rpow_mul (hw i), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hvp (i : ι) : v i^p = w i * g i^q := by
    rw [show v i = w i^(1/p)*g i^(q-1) from rfl,
      Real.mul_rpow (Real.rpow_nonneg (hw i) _) (Real.rpow_nonneg (hg i) _),
      ← Real.rpow_mul (hw i), one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (hg i), hmul]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hqp (fun i _ => hu i) (fun i _ => hv i)
  simp_rw [huv,huq,hvp,hdiv] at h
  exact h

private def signedPower (q x : ℝ) : ℝ := if 0 ≤ x then x^q else -(-x)^q

private theorem nonneg_power_superadditive {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) : a^q+b^q ≤ (a+b)^q := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.add_rpow_le_rpow_add a b hq

private theorem positive_power_diff_lower {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hq : 1 ≤ q) : (a-b)^q ≤ a^q-b^q := by
  have h := nonneg_power_superadditive (sub_nonneg.mpr hba) hb hq
  rw [sub_add_cancel] at h
  linarith

private theorem positive_power_diff_upper {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hq : 1 < q) : a^q - b^q ≤ q * (a-b) * a^(q-1) := by
  have ha : 0 ≤ a := hb.trans hba
  let p := q / (q-1)
  have hp : 0 < p := by dsimp [p]; positivity
  have hqp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := by linarith
  have hmul : (q-1)*p = q := by dsimp [p]; field_simp
  have h := Real.young_inequality_of_nonneg hb (Real.rpow_nonneg ha (q-1)) hqp
  rw [← Real.rpow_mul ha, hmul] at h
  have hdiv : 1/p = (q-1)/q := by dsimp [p]; field_simp
  have h' := mul_le_mul_of_nonneg_left h hq0.le
  have he : q * (b^q / q + a^q / p) = b^q + (q-1)*a^q := by
    calc
      q * (b^q / q + a^q / p) = q * (b^q / q + a^q * (1/p)) := by ring
      _ = _ := by rw [hdiv]; field_simp
  rw [he] at h'
  have hpow : a^q = a * a^(q-1) := by
    calc
      a^q = a^(1+(q-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add_of_nonneg ha zero_le_one (by linarith), Real.rpow_one]
  nlinarith only [h',hpow,congrArg (fun z : ℝ => q*z) hpow]

private theorem signed_lower {a b q : ℝ} (hq : 1 ≤ q) :
    |a-b|^q ≤ (2:ℝ)^(q-1)*|signedPower q a-signedPower q b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (signedPower q a) (signedPower q b)]
    exact this (le_of_not_ge hba)
  have h2 : 1 ≤ (2:ℝ)^(q-1) := by
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have h0 := Real.rpow_nonneg (sub_nonneg.mpr hba) q
  rw [abs_of_nonneg (sub_nonneg.mpr hba)]
  by_cases hb : 0 ≤ b
  · have ha := hb.trans hba
    have h := positive_power_diff_lower hb hba hq
    simp only [signedPower, ite_eq_left ha, ite_eq_left hb]
    rw [abs_of_nonneg (h0.trans h)]
    exact h.trans (le_mul_of_one_le_left (h0.trans h) h2)
  · have hb' := le_of_lt (lt_of_not_ge hb)
    by_cases ha : 0 ≤ a
    · have h := rpow_add_bound ha (neg_nonneg.mpr hb') hq
      simp only [signedPower, ite_eq_left ha, ite_eq_right hb, sub_neg_eq_add]
      rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg (neg_nonneg.mpr hb') _))]
      simpa [sub_eq_add_neg] using h
    · have ha' := neg_nonneg.mpr (le_of_lt (lt_of_not_ge ha))
      have hh : -a ≤ -b := by linarith
      have h := positive_power_diff_lower ha' hh hq
      rw [show -b - -a = a-b by ring] at h
      simp only [signedPower, ite_eq_right ha, ite_eq_right hb]
      rw [show -(-a)^q - -(-b)^q = (-b)^q-(-a)^q by ring,
        abs_of_nonneg (h0.trans h)]
      exact h.trans (le_mul_of_one_le_left (h0.trans h) h2)

private theorem signed_upper {a b q : ℝ} (hq : 1 < q) :
    |signedPower q a-signedPower q b| ≤
      q * |a-b| * (|a|+|b|)^(q-1) := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm (signedPower q a) (signedPower q b), abs_sub_comm a b, add_comm |a| |b|]
    exact this (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr hba)]
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q-1 := by linarith
  by_cases hb : 0 ≤ b
  · have ha := hb.trans hba
    have h := positive_power_diff_upper hb hba hq
    simp only [signedPower, ite_eq_left ha, ite_eq_left hb, abs_of_nonneg ha, abs_of_nonneg hb]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hq0))]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha (by linarith) hq1)
      (mul_nonneg hq0 (sub_nonneg.mpr hba)))
  · have hb' := neg_nonneg.mpr (le_of_lt (lt_of_not_ge hb))
    by_cases ha : 0 ≤ a
    · simp only [signedPower, ite_eq_left ha, ite_eq_right hb, sub_neg_eq_add, abs_of_nonneg ha,
        abs_of_neg (lt_of_not_ge hb)]
      rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb' _))]
      have h := nonneg_power_superadditive ha hb' hq.le
      have he : (a + -b)^q = (a-b)*(a + -b)^(q-1) := by
        calc
          (a + -b)^q = (a + -b)^(1+(q-1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add_of_nonneg (add_nonneg ha hb') zero_le_one hq1,
                          Real.rpow_one]; ring
      rw [he] at h
      exact h.trans (by
        calc
          (a-b)*(a + -b)^(q-1) ≤ q*((a-b)*(a + -b)^(q-1)) :=
            le_mul_of_one_le_left (by positivity [sub_nonneg.mpr hba,add_nonneg ha hb']) hq.le
          _ = _ := by ring)
    · have ha' := neg_nonneg.mpr (le_of_lt (lt_of_not_ge ha))
      have hh : -a ≤ -b := by linarith
      have h := positive_power_diff_upper ha' hh hq
      rw [show -b - -a = a-b by ring] at h
      simp only [signedPower, ite_eq_right ha, ite_eq_right hb, abs_of_neg (lt_of_not_ge ha),
        abs_of_neg (lt_of_not_ge hb)]
      rw [show -(-a)^q - -(-b)^q = (-b)^q-(-a)^q by ring,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha' hh hq0))]
      exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb' (by linarith) hq1)
        (mul_nonneg hq0 (sub_nonneg.mpr hba)))

variable {n : ℕ} {A : Fin n → Fin n → ℝ} {C : ℝ}

private theorem step_holder {f g : Fin n → Fin n → ℝ} (hA : SymmetricStochastic A)
    (hf : ∀ i j, 0 ≤ f i j) (hg : ∀ i j, 0 ≤ g i j) {q : ℝ} (hq : 1 < q) :
    stepMean A (fun i j => f i j * g i j ^ (q-1)) ≤
      (stepMean A (fun i j => f i j^q))^(1/q) *
        (stepMean A (fun i j => g i j^q))^((q-1)/q) := by
  simp_rw [step_eq_mean]
  exact holder_mean_power (w := stepWeight A)
    (f := fun ij : Fin n × Fin n => f ij.1 ij.2)
    (g := fun ij : Fin n × Fin n => g ij.1 ij.2)
    (fun ij => by unfold stepWeight; positivity [hA.nonneg ij.1 ij.2])
    (fun ij => hf ij.1 ij.2) (fun ij => hg ij.1 ij.2) hq

def scalarConst (q : ℝ) : ℝ := (2:ℝ)^(2*q-2)*q

/-- Centered scalar moment estimate obtained directly from the first-moment
cut bound; its constant has no dependence on the graph. -/
theorem centered_scalar (hn : 0 < n) (hA : SymmetricStochastic A) (hC : 0 ≤ C)
    (hS : ScalarBound A C) (f : Fin n → ℝ) {q : ℝ} (hq : 1 ≤ q) :
    vertexMean (fun i => |f i - vertexMean f|^q) ≤
      (scalarConst q)^q * C^q * stepMean A (fun i j => |f i-f j|^q) := by
  let g (i : Fin n) := f i - vertexMean f
  let V := vertexMean (fun i => |g i|^q)
  let E := stepMean A (fun i j => |g i-g j|^q)
  have hb : ∀ i, g i = vertexMean (fun j => f i-f j) := by
    intro i; rw [vertex_sub,vertex_const hn]
  have hV : V ≤ pairMean (fun i j => |g i-g j|^q) := by
    rw [vertex_pair]
    apply vertex_mono
    intro i
    have h := abs_vertex_le hn (fun j => f i-f j)
    rw [← hb i] at h
    exact (Real.rpow_le_rpow (abs_nonneg _) h (by linarith)).trans (by
      have hj := vertex_jensen hn (f := fun j => |f i-f j|) (fun j => abs_nonneg _) hq
      simpa [g,show ∀ j, f i-vertexMean f-(f j-vertexMean f) = f i-f j from fun j => by ring] using hj)
  have hV0 : 0 ≤ V := vertex_nonneg (fun i => Real.rpow_nonneg (abs_nonneg _) _)
  have hE0 : 0 ≤ E := step_nonneg hA (fun i j => Real.rpow_nonneg (abs_nonneg _) _)
  have hdiff : ∀ i j, g i-g j = f i-f j := by intro i j; dsimp [g]; ring
  change V ≤ (scalarConst q)^q * C^q * stepMean A (fun i j => |f i-f j|^q)
  simp_rw [← hdiff]
  change V ≤ (scalarConst q)^q * C^q * E
  rcases eq_or_lt_of_le hq with rfl|hq'
  · simp [scalarConst] at hV ⊢
    exact hV.trans (by simpa [E] using hS g)
  by_cases hz : V = 0
  · rw [hz]; unfold scalarConst; positivity
  have hVpos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hz)
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ (q-1)/q := by positivity
  let B := stepMean A (fun i j => (|g i|+|g j|)^q)
  have hB : B ≤ (2:ℝ)^q * V := by
    calc
      B ≤ stepMean A (fun i j => (2:ℝ)^(q-1)*(|g i|^q+|g j|^q)) :=
        step_mono hA (fun i j => rpow_add_bound (abs_nonneg _) (abs_nonneg _) hq)
      _ = (2:ℝ)^q * V := by
        rw [step_mul_const,step_add,step_fst hA,step_snd hA]
        change (2:ℝ)^(q-1)*(V+V) = (2:ℝ)^q*V
        rw [show (2:ℝ)^q = (2:ℝ)^(q-1)*2 by
          calc
            (2:ℝ)^q = (2:ℝ)^((q-1)+1) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add (by norm_num : 0 < (2:ℝ)),Real.rpow_one]]
        ring
  have hB0 : 0 ≤ B := step_nonneg hA (fun i j => Real.rpow_nonneg (by positivity) _)
  have h : V ≤ scalarConst q * C * E^(1/q) * V^((q-1)/q) := by
    calc
      V ≤ pairMean (fun i j => |g i-g j|^q) := hV
      _ ≤ pairMean (fun i j => (2:ℝ)^(q-1)*|signedPower q (g i)-signedPower q (g j)|) :=
        pair_mono (fun i j => signed_lower hq)
      _ = (2:ℝ)^(q-1)*pairMean (fun i j => |signedPower q (g i)-signedPower q (g j)|) :=
        pair_mul_const _ _
      _ ≤ (2:ℝ)^(q-1)*(C*stepMean A (fun i j => |signedPower q (g i)-signedPower q (g j)|)) :=
        mul_le_mul_of_nonneg_left (hS (fun i => signedPower q (g i))) (by positivity)
      _ ≤ (2:ℝ)^(q-1)*(C*stepMean A (fun i j => q* (|g i-g j| * (|g i|+|g j|)^(q-1)))) := by
        gcongr
        exact step_mono hA (fun i j => by simpa [mul_assoc] using signed_upper (a := g i) (b := g j) hq')
      _ = (2:ℝ)^(q-1)*(C*(q*stepMean A (fun i j => |g i-g j| * (|g i|+|g j|)^(q-1)))) := by rw [step_mul_const]
      _ ≤ (2:ℝ)^(q-1)*(C*(q*(E^(1/q)*B^((q-1)/q)))) := by
        gcongr
        exact step_holder hA (fun i j => abs_nonneg _) (fun i j => by positivity) hq'
      _ ≤ (2:ℝ)^(q-1)*(C*(q*(E^(1/q)*((2:ℝ)^q * V)^((q-1)/q)))) := by
        gcongr
      _ = _ := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^q) hV0,
          ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
        have he : q*((q-1)/q) = q-1 := by field_simp
        rw [he,scalarConst,show 2*q-2 = (q-1)+(q-1) by ring,
          Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        ring
  have hvp : 0 < V^((q-1)/q) := Real.rpow_pos_of_pos hVpos _
  have hroot : V^(1/q) ≤ scalarConst q*C*E^(1/q) := by
    apply (mul_le_mul_iff_of_pos_right hvp).mp
    rw [← Real.rpow_add hVpos,show 1/q+(q-1)/q=1 by field_simp; ring,Real.rpow_one]
    simpa [mul_assoc] using h
  have hroot' := Real.rpow_le_rpow (Real.rpow_nonneg hV0 _) hroot hq0.le
  rw [← Real.rpow_mul hV0,one_div_mul_cancel hq0.ne',Real.rpow_one,
    Real.mul_rpow (by positivity [show 0 ≤ scalarConst q from by unfold scalarConst; positivity])
      (Real.rpow_nonneg hE0 _),
    Real.mul_rpow (by unfold scalarConst; positivity) hC,
    ← Real.rpow_mul hE0,one_div_mul_cancel hq0.ne',Real.rpow_one] at hroot'
  exact hroot'

/-- A first-moment Poincaré bound controls every higher moment uniformly
on arbitrary metric targets, using two applications of scalar extrapolation
to radial distance functions. -/
theorem upward_extrapolation (hn : 0 < n) (hA : SymmetricStochastic A)
    (hC : 0 ≤ C) {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq : 1 ≤ q)
    (h : Poincare A X 1 C) : Poincare A X q (upConst q * C^q) := by
  intro x
  have hq0 : 0 < q := by linarith
  by_cases hz : ∀ i j : Fin n, dist (x i) (x j) = 0
  · simp [hz,Real.zero_rpow hq0.ne',pairMean,stepMean]
  push Not at hz
  obtain ⟨a,b,hab⟩ := hz
  have hS := scalar_of_poincare (by norm_num : 0 < (1:ℝ)) hA hC h (x a) (x b)
    (lt_of_le_of_ne dist_nonneg (Ne.symm hab))
  let d (i j : Fin n) := dist (x i) (x j)
  let M (i : Fin n) := vertexMean (d i)
  let μ := vertexMean M
  let E := stepMean A (fun i j => d i j^q)
  let B := scalarConst q ^ q * C^q * E
  have hd (i j : Fin n) : 0 ≤ d i j := dist_nonneg
  have hμ0 : 0 ≤ μ := vertex_nonneg (fun i => vertex_nonneg (hd i))
  have hE0 : 0 ≤ E := step_nonneg hA (fun i j => Real.rpow_nonneg (hd i j) _)
  have hsc : 0 ≤ scalarConst q := by unfold scalarConst; positivity
  have hB0 : 0 ≤ B := by unfold B; positivity
  have hlip (i j k : Fin n) : |d i j-d i k| ≤ d j k := by
    unfold d
    simpa only [dist_comm (x i) (x j),dist_comm (x i) (x k)] using abs_dist_sub_le (x j) (x k) (x i)
  have hMlip (i j : Fin n) : |M i-M j| ≤ d i j := by
    unfold M
    rw [← vertex_sub]
    refine (abs_vertex_le hn _).trans ?_
    rw [← vertex_const hn (d i j)]
    exact vertex_mono (fun k => by
      simpa only [d,dist_comm (x k) (x i),dist_comm (x k) (x j)] using hlip k i j)
  have hrad (i : Fin n) : vertexMean (fun j => |d i j-M i|^q) ≤ B := by
    refine (centered_scalar hn hA hC hS (d i) hq).trans ?_
    unfold B E
    gcongr
    exact step_mono hA (fun j k => Real.rpow_le_rpow (abs_nonneg _) (hlip i j k) hq0.le)
  have hmrad : vertexMean (fun i => |M i-μ|^q) ≤ B := by
    refine (centered_scalar hn hA hC hS M hq).trans ?_
    unfold B E
    gcongr
    exact step_mono hA (fun i j => Real.rpow_le_rpow (abs_nonneg _) (hMlip i j) hq0.le)
  have hpairrad : pairMean (fun i j => |d i j-M i|^q) ≤ B := by
    rw [vertex_pair,← vertex_const hn B]
    exact vertex_mono hrad
  have hμ : μ ≤ C * stepMean A d := by
    have hh := h x
    simp only [Real.rpow_one] at hh
    rw [vertex_pair] at hh
    exact hh
  have hμq : μ^q ≤ C^q * E := by
    refine (Real.rpow_le_rpow hμ0 hμ hq0.le).trans ?_
    rw [Real.mul_rpow hC (step_nonneg hA hd)]
    gcongr
    exact step_jensen hn hA hd hq
  change pairMean (fun i j => d i j^q) ≤ (upConst q*C^q)*E
  calc
    _ ≤ pairMean (fun i j => (3:ℝ)^(q-1) *
      (|d i j-M i|^q+|M i-μ|^q+μ^q)) := by
        apply pair_mono
        intro i j
        have h1 := le_abs_self (d i j-M i)
        have h2 := le_abs_self (M i-μ)
        exact (Real.rpow_le_rpow (hd i j) (show d i j ≤ |d i j-M i|+|M i-μ|+μ by linarith)
          hq0.le).trans (rpow_three_bound (abs_nonneg _) (abs_nonneg _) hμ0 hq)
    _ = (3:ℝ)^(q-1) * (pairMean (fun i j => |d i j-M i|^q)+
      vertexMean (fun i => |M i-μ|^q)+μ^q) := by
        rw [pair_mul_const,pair_add,pair_add,pair_fst hn,pair_const hn]
    _ ≤ (3:ℝ)^(q-1) * (B+B+C^q*E) := by
        gcongr
    _ = _ := by unfold B upConst scalarConst; ring

end TruthMines.Core.Analysis.MetricMomentExtrapolation

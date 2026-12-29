/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.MetricMomentExtrapolation.Cuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Integral.Bochner.Set

public noncomputable section

namespace TruthMines.Core.Analysis.MetricMomentExtrapolation

open Finset Set MeasureTheory

variable {X : Type*} [PseudoMetricSpace X]

def truncatePoint (o a : X) (R : ℝ) : X := if dist a o ≤ R then a else o

theorem trunc_moment_eq (o a b : X) {q : ℝ} (hq : 0 < q) (R : ℝ) :
    dist (truncatePoint o a R) (truncatePoint o b R)^q =
      (Ici (max (dist a o) (dist b o))).indicator (fun _ => dist a b ^ q) R +
      (min (dist a o) (dist b o))^q * gapIndicator (dist a o) (dist b o) R := by
  by_cases ha : dist a o ≤ R <;> by_cases hb : dist b o ≤ R
  · simp [truncatePoint,ha,hb,Set.indicator, Set.mem_Ici, gap_eq_abs]
  · have hab : dist a o ≤ dist b o := ha.trans (le_of_lt (lt_of_not_ge hb))
    simp [truncatePoint,ha,hb,Set.indicator,Set.mem_Ici,min_eq_left hab,gap_eq_abs]
  · have hba : dist b o ≤ dist a o := hb.trans (le_of_lt (lt_of_not_ge ha))
    simp [truncatePoint,ha,hb,Set.indicator,Set.mem_Ici,min_eq_right hba,
      gap_eq_abs,dist_comm o b]
  · simp [truncatePoint,ha,hb,Set.indicator,Set.mem_Ici,
      Real.zero_rpow hq.ne',gap_eq_abs]

theorem trunc_integrable (o a b : X) {q : ℝ} (hq : 0 < q) (l u : ℝ) :
    Integrable (fun R => dist (truncatePoint o a R) (truncatePoint o b R)^q)
      (thresholdMeasure l u) := by
  simp_rw [trunc_moment_eq o a b hq]
  exact ((integrable_const _).indicator measurableSet_Ici).add
    ((gap_integrable l u (dist a o) (dist b o)).const_mul _)

private theorem trunc_point_bound (o a b : X) {q μ R : ℝ} (hq : 1 ≤ q)
    (hμ : 0 < μ) (hR : R ∈ Ioc (2*μ) (3*μ)) :
    dist (truncatePoint o a R) (truncatePoint o b R)^q ≤
      (6*μ)^(q-1)*dist a b + (3*μ)^q*gapIndicator (dist a o) (dist b o) R := by
  have hq0 : 0 < q := by linarith
  have hbase : 0 ≤ (6*μ)^(q-1)*dist a b := by positivity
  by_cases ha : dist a o ≤ R <;> by_cases hb : dist b o ≤ R
  · have hd : dist a b ≤ 6*μ := by
      linarith [dist_triangle a o b, dist_comm o b, hR.2]
    simp only [truncatePoint,ite_eq_left ha,ite_eq_left hb,gap_eq_abs,sub_self,abs_zero,mul_zero,add_zero]
    calc
      dist a b^q = (dist a b)^(q-1)*dist a b := by
        calc
          dist a b^q = dist a b^((q-1)+1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add_of_nonneg dist_nonneg (by linarith) zero_le_one,
                          Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hd (by linarith)) dist_nonneg
  · simp only [truncatePoint,ite_eq_left ha,ite_eq_right hb,gap_eq_abs,sub_zero,abs_one,mul_one]
    have ht : dist a o ≤ 3*μ := ha.trans hR.2
    exact (Real.rpow_le_rpow dist_nonneg ht hq0.le).trans (le_add_of_nonneg_left hbase)
  · simp only [truncatePoint,ite_eq_right ha,ite_eq_left hb,gap_eq_abs,zero_sub,abs_neg,abs_one,mul_one]
    rw [dist_comm o b]
    exact (Real.rpow_le_rpow dist_nonneg (hb.trans hR.2) hq0.le).trans (le_add_of_nonneg_left hbase)
  · simp [truncatePoint,ha,hb,gap_eq_abs,Real.zero_rpow hq0.ne',hbase]

/-- Integration of a single common cut-off radius. Across the two radii
the jump occurs only on an interval of length bounded by the original
distance. This step uses no geodesic interpolation in the target. -/
theorem trunc_integral_bound (o a b : X) {q μ : ℝ} (hq : 1 ≤ q) (hμ : 0 < μ) :
    (∫ R, dist (truncatePoint o a R) (truncatePoint o b R)^q
      ∂thresholdMeasure (2*μ) (3*μ)) ≤
      (((6:ℝ)^(q-1)+(3:ℝ)^q)*μ^q) * dist a b := by
  let ν := thresholdMeasure (2*μ) (3*μ)
  let f R := dist (truncatePoint o a R) (truncatePoint o b R)^q
  let k := (6*μ)^(q-1)*dist a b
  let c := (3*μ)^q
  have hi : Integrable (gapIndicator (dist a o) (dist b o)) ν := gap_integrable _ _ _ _
  have hf : Integrable f ν := trunc_integrable o a b (by linarith) _ _
  have hb : ∀ᵐ R ∂ν, f R ≤ k + c*gapIndicator (dist a o) (dist b o) R := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (2*μ) (3*μ)) measurableSet_Ioc] with R hR
    exact trunc_point_bound o a b hq hμ hR
  have h := integral_mono_ae hf ((integrable_const k).add (hi.const_mul c)) hb
  have hν : ν.real Set.univ = μ := by
    dsimp [ν]
    rw [thresholdMass (by linarith : 2*μ ≤ 3*μ)]
    ring
  change (∫ R, f R ∂ν) ≤ ∫ R, k + c * gapIndicator (dist a o) (dist b o) R ∂ν at h
  rw [integral_add (integrable_const k) (hi.const_mul c),integral_const,integral_const_mul,hν,smul_eq_mul] at h
  have hg := (gap_integral_le (2*μ) (3*μ) (dist a o) (dist b o)).trans (abs_dist_sub_le a b o)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hh := h.trans (add_le_add (le_refl (μ*k)) (mul_le_mul_of_nonneg_left hg hc))
  change (∫ R, f R ∂ν) ≤ _
  refine hh.trans_eq ?_
  unfold c k
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤6) hμ.le,
    Real.mul_rpow (by norm_num : (0:ℝ)≤3) hμ.le,
    show μ^q = μ * μ^(q-1) by
      calc
        μ^q = μ^(1+(q-1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hμ,Real.rpow_one]]
  ring

variable {n : ℕ} {A : Fin n → Fin n → ℝ} {C : ℝ}

/-- Downward first moment by a coupled random-radius truncation. -/
theorem downward_extrapolation (hn : 0 < n) (hA : SymmetricStochastic A)
    (hC : 0 ≤ C) {q : ℝ} (hq : 1 ≤ q)
    (h : Poincare A X q C) : Poincare A X 1 (downConst q*C) := by
  intro x
  let d (i j : Fin n) := dist (x i) (x j)
  let μ := pairMean d
  let E := stepMean A d
  have hd (i j : Fin n) : 0 ≤ d i j := dist_nonneg
  have hμ0 : 0 ≤ μ := pair_nonneg hd
  have hE0 : 0 ≤ E := step_nonneg hA hd
  have hdconst : 0 ≤ downConst q := le_trans (by norm_num) (le_max_left _ _)
  simp only [Real.rpow_one]
  change μ ≤ downConst q*C*E
  by_cases hμ : μ = 0
  · rw [hμ]; positivity
  have hμp : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ)
  have hne : ∃ i j, 0 < d i j := by
    by_contra! hz
    have zz (i j : Fin n) : d i j = 0 := le_antisymm (hz i j) (hd i j)
    exact hμ (by simp [μ,zz,pairMean])
  obtain ⟨a,b,hab⟩ := hne
  have hS := scalar_of_poincare (by linarith : 0 < q) hA hC h (x a) (x b) hab
  let M (o : Fin n) := vertexMean (fun i => d i o)
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨o,_,ho⟩ := (univ : Finset (Fin n)).exists_min_image M hu
  let r (i : Fin n) := d i o
  let m := vertexMean r
  have hm : m ≤ μ := by
    rw [show m = vertexMean (fun _ : Fin n => m) from (vertex_const hn m).symm]
    dsimp [μ]
    rw [← pair_swap d,vertex_pair]
    exact vertex_mono (fun i => ho i (mem_univ _))
  let S := pairMean (fun i j => |r i - r j|)
  have hrad (i j : Fin n) : |r i-r j| ≤ d i j := abs_dist_sub_le (x i) (x j) (x o)
  have hSle : S ≤ C*E := (hS r).trans (mul_le_mul_of_nonneg_left (step_mono hA hrad) hC)
  by_cases hbig : μ/8 ≤ S
  · calc
      μ ≤ 8*C*E := by linarith only [hbig,hSle]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (le_max_left (8:ℝ) ((4/3:ℝ)^q*((6:ℝ)^(q-1)+3^q))) (mul_nonneg hC hE0)
        simpa [downConst,mul_assoc] using hh
  have hs : S < μ/8 := lt_of_not_ge hbig
  let y (R : ℝ) (i : Fin n) := truncatePoint (x o) (x i) R
  have havg (R : ℝ) (hR : R ∈ Ioc (2*μ) (3*μ)) :
      vertexMean (fun i => dist (x i) (y R i)) ≤ S := by
    have hmv (i : Fin n) : dist (x i) (y R i) ≤ |r i-m|+(r i-m) := by
      by_cases hi : r i ≤ R
      · have hx : y R i = x i := by simp [y,truncatePoint,show dist (x i) (x o) ≤ R from hi]
        rw [hx,dist_self]
        linarith [neg_abs_le (r i-m)]
      · have hx : y R i = x o := by simp [y,truncatePoint,show ¬ dist (x i) (x o) ≤ R from hi]
        rw [hx]
        change r i ≤ |r i-m|+(r i-m)
        have hh : m ≤ r i := by linarith [hR.1,lt_of_not_ge hi]
        rw [abs_of_nonneg (sub_nonneg.mpr hh)]
        linarith [hR.1,lt_of_not_ge hi]
    refine (vertex_mono hmv).trans ?_
    rw [vertex_add,vertex_sub,vertex_const hn,show vertexMean r = m from rfl,sub_self,add_zero]
    unfold S
    rw [vertex_pair]
    apply vertex_mono
    intro i
    have hh := abs_vertex_le hn (fun j => r i-r j)
    rwa [vertex_sub,vertex_const hn] at hh
  have hmean (R : ℝ) (hR : R ∈ Ioc (2*μ) (3*μ)) :
      3*μ/4 ≤ pairMean (fun i j => dist (y R i) (y R j)) := by
    have hD (i j : Fin n) : d i j ≤ dist (x i) (y R i) +
        dist (y R i) (y R j) + dist (x j) (y R j) := by
      linarith [dist_triangle (x i) (y R i) (x j),
        dist_triangle (y R i) (y R j) (x j),dist_comm (y R j) (x j)]
    have hh := pair_mono hD
    rw [pair_add,pair_add,pair_fst hn,pair_snd hn] at hh
    linarith only [hh,havg R hR,hs,show pairMean d = μ from rfl]
  let f (i j : Fin n) (R : ℝ) := dist (y R i) (y R j)^q
  have hpoint (R : ℝ) (hR : R ∈ Ioc (2*μ) (3*μ)) :
      (3*μ/4)^q ≤ C * stepMean A (fun i j => f i j R) := by
    refine (Real.rpow_le_rpow (by positivity) (hmean R hR) (by linarith)).trans ?_
    exact (pair_jensen hn (fun _ _ => dist_nonneg) hq).trans (h (y R))
  let ν := thresholdMeasure (2*μ) (3*μ)
  have hf (i j : Fin n) : Integrable (f i j) ν :=
    trunc_integrable (x o) (x i) (x j) (by linarith) _ _
  have hb : ∀ᵐ R ∂ν, (3*μ/4)^q ≤ C*stepMean A (fun i j => f i j R) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (2*μ) (3*μ)) measurableSet_Ioc] with R hR
    exact hpoint R hR
  have hh := integral_mono_ae (integrable_const _) ((integrable_step A f hf).const_mul C) hb
  have hν : ν.real Set.univ = μ := by dsimp [ν]; rw [thresholdMass (by linarith : 2*μ ≤ 3*μ)]; ring
  rw [integral_const,hν,smul_eq_mul,integral_const_mul,integral_step A f hf] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    (step_mono hA (fun i j => trunc_integral_bound (x o) (x i) (x j) hq hμp)) hC)
  rw [step_mul_const] at hh'
  have hμq : 0 < μ^q := Real.rpow_pos_of_pos hμp _
  have hfactor : (3*μ/4)^q = (3/4:ℝ)^q * μ^q := by
    rw [show 3*μ/4 = (3/4:ℝ)*μ by ring,Real.mul_rpow (by norm_num) hμ0]
  rw [hfactor,show stepMean A d = E from rfl] at hh'
  have hh'' : (3/4:ℝ)^q * μ ≤ C*((6:ℝ)^(q-1)+3^q)*E := by
    apply (mul_le_mul_iff_of_pos_right hμq).mp
    nlinarith only [hh']
  have hr : 0 < (3/4:ℝ)^q := Real.rpow_pos_of_pos (by norm_num) _
  have hrec : (3/4:ℝ)^q*(4/3:ℝ)^q=1 := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num : 0 ≤ (4/3:ℝ)),
      show (3/4:ℝ)*(4/3)=1 by norm_num, Real.one_rpow]
  have hx : μ ≤ ((4/3:ℝ)^q*((6:ℝ)^(q-1)+3^q))*C*E := by
    apply (mul_le_mul_iff_of_pos_left hr).mp
    calc
      (3/4:ℝ)^q*μ ≤ C*((6:ℝ)^(q-1)+3^q)*E := hh''
      _ = _ := by
        calc
          _ = ((3/4:ℝ)^q*(4/3:ℝ)^q)*(C*((6:ℝ)^(q-1)+3^q)*E) := by rw [hrec,one_mul]
          _ = _ := by ring
  exact hx.trans (by
    unfold downConst
    gcongr
    exact le_max_right _ _)

end TruthMines.Core.Analysis.MetricMomentExtrapolation

module

public import TruthMines.Results.HybridDensity.Window
public import TruthMines.Results.TwistClusters.Kernel

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Lengths, the reflected exponent and the contraction factor -/

open HybridDensity.LogFree Filter
open scoped Topology

def conductorExponent (d : ℕ) (ν : ℝ) := d * (1+ν) / 2

structure Lengths (d : ℕ) (τ κ : ℝ) where
  P : Cutoff
  ν : ℝ
  D : ℝ
  inner : κ < P.a
  reach : τ < ν
  gap : P.b + conductorExponent d ν < D
  short : D < 2

variable {d k m : ℕ} {τ κ ν D Q H : ℝ} {P : Cutoff}

theorem lengths_exist (hd : 2 ≤ d) (hκ : 0 < κ) (h : κ < 2 - d * (1+τ)/2) :
    Nonempty (Lengths d τ κ) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  let ν := τ + (2-d*(1+τ)/2-b)/d
  have hν : τ < ν := lt_add_of_pos_right _ (div_pos (by linarith) hp)
  have hν' : b + conductorExponent d ν < 2 := by
    unfold conductorExponent ν
    rw [← add_assoc,mul_add (d:ℝ) (1+τ),mul_div_cancel₀ _ hp.ne']
    linarith
  obtain ⟨D,hD,hD'⟩ := exists_between hν'
  exact ⟨⟨⟨a,b,hκ.trans ha,hb⟩,ν,D,ha,hν,hD,hD'⟩⟩

theorem Lengths.positive (p : Lengths d τ κ) (hτ : 0 ≤ τ) : 0 < p.D := by
  have := hτ.trans p.reach.le
  have h : 0 ≤ conductorExponent d p.ν := by unfold conductorExponent; positivity
  linarith [p.gap,p.P.pos,p.P.lt]

def reflectionCost (d : ℕ) (ν R H : ℝ) :=
  R * 3^d * Real.exp (conductorExponent d ν * H)

def translationCost (P : Cutoff) (m : ℕ) (H : ℝ) :=
  2^m * (1+H)^m * Real.exp (P.b*H)

def smoothingFactor (k : ℕ) (D H : ℝ) :=
  Smooth.constant k * Real.exp (-D*H)

private theorem decay {a : ℝ} (ha : 0 < a) (C : ℝ) (m : ℕ) :
    Tendsto (fun H : ℝ => C * (1+H)^m * Real.exp (-a*H)) atTop (𝓝 0) := by
  have ht : Tendsto (fun H : ℝ => a * (1+H)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id).const_mul_atTop ha
  have hd := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp ht).const_mul
    (C / a^m * Real.exp a)
  rw [mul_zero] at hd
  apply hd.congr
  intro H
  simp only [Function.comp_apply,mul_pow]
  rw [show -a * H = a + -(a * (1+H)) by ring,Real.exp_add]
  field_simp

theorem choose_width (p : Lengths d τ κ) (k m : ℕ) (R : ℝ) :
    ∃ H : ℝ, 0 < H ∧ 1/H ≤ 2-p.D ∧
      smoothingFactor k p.D H * (reflectionCost d p.ν R H * translationCost p.P m H) ≤ 1/2 := by
  let a := p.D - (p.P.b + conductorExponent d p.ν)
  have ha : 0 < a := sub_pos.mpr p.gap
  let C := Smooth.constant k * (R * 3^d * 2^m)
  have h := (decay ha C m).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨H,h0,hH,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (1/(2-p.D))).and h)).exists
  have hD := sub_pos.mpr p.short
  refine ⟨H,h0,(div_le_iff₀ h0).mpr (by rw [mul_comm];exact (div_le_iff₀ hD).mp hH),?_⟩
  refine le_trans ?_ hh
  unfold smoothingFactor reflectionCost translationCost C a
  rw [show -(p.D-(p.P.b+conductorExponent d p.ν))*H =
      -p.D*H+(conductorExponent d p.ν*H+p.P.b*H) by ring,Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

def alpha (H Q : ℝ) := H / Real.log Q

def abscissa (H Q : ℝ) := 1/2 + alpha H Q / 2

structure Scale (H Q : ℝ) : Prop where
  large : 2 ≤ Q
  pos : 0 < H
  small : alpha H Q ≤ 1/2

namespace Scale

theorem eventually (hH : 0 < H) : ∀ᶠ Q : ℝ in atTop, Scale H Q := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*H))] with Q hQ hL
  exact ⟨hQ,hH,(div_le_iff₀ (show 0 < Real.log Q by linarith)).mpr (by linarith)⟩

theorem log (h : Scale H Q) : 0 < Real.log Q := Real.log_pos (by linarith [h.large])

theorem step (h : Scale H Q) : 0 < alpha H Q := div_pos h.pos h.log

theorem cancel (h : Scale H Q) : alpha H Q * Real.log Q = H := div_mul_cancel₀ _ h.log.ne'

theorem room (h : Scale H Q) (hD : 1/H ≤ 2-D) :
    Real.exp (D*Real.log Q + 1/alpha H Q) ≤ Q^2 := by
  rw [show Q^2 = Real.exp (2 * Real.log Q) by rw [two_mul,Real.exp_add,sq,Real.exp_log
    (by linarith [h.large] : 0 < Q)]]
  apply Real.exp_le_exp.mpr
  have he : 1 / alpha H Q = 1 / H * Real.log Q := by rw [alpha,div_div_eq_mul_div];ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hD h.log.le]

end Scale

end TruthMines.Results.TwistClusters

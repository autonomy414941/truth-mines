module

public import TruthMines.Results.CirclePolarization.Transport
public import TruthMines.Results.CirclePolarization.FiberJensen
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Slope

/-!
# One integrability test for all configurations

A negative secant slope of a concave function would force a negative linear
tail, inconsistent with integrability against the one-pole law. Thus we can
subtract a common lower bound and dominate each branch by the whole
nonnegative sum, to which conditional Jensen applies.
-/

@[expose] public section

open Filter MeasureTheory Set Real Finset

noncomputable section

namespace TruthMines.CirclePolarization

variable {c : ℝ} {φ : ℝ → ℝ}

/-- The one-pole law written in the level coordinate. -/
def model (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := φ (c ^ 2 + t ^ 2) * (c / (c ^ 2 + t ^ 2))

theorem model_change (hc : 0 < c) (φ : ℝ → ℝ) :
    (IntervalIntegrable (fun y => φ (c ^ 2 / sin y ^ 2)) volume 0 π ↔ Integrable (model c φ)) ∧
    (∫ y in (0 : ℝ)..π, φ (c ^ 2 / sin y ^ 2)) = ∫ t, model c φ t := by
  let a : Fin 1 → ℝ := fun _ => 0
  let w : Fin 1 → ℝ := fun _ => c
  have ha : Cyclic a := ⟨fun i j h => (h.ne (Subsingleton.elim i j)).elim,
    fun _ => lt_add_of_pos_right _ pi_pos⟩
  have hw : ∀ i, 0 < w i := fun _ => hc
  have hb : Balanced w a := by
    intro i
    simp [force, a, cot_eq_cos_div_sin]
  have hm : mass w = c := by simp [mass, w]
  have he : branch w a (fun y => φ (potential w a y)) 0 = model c φ := by
    funext t
    have H := ha.fiber hw t
    have Hd := H.density hw
    rw [Fin.sum_univ_one, hm] at Hd
    dsimp only [branch, model]
    rw [hb.potential_eq ha.separated (H.regular 0), H.level, hm, ← Hd, ← mul_div_assoc, mul_one]
  have H := ha.substitute hw (fun y => φ (potential w a y)) 0
  rw [he, node_cast, show (0 : Fin 1).succ = Fin.last 1 from rfl, node_last] at H
  simpa [potential, a, w] using And.intro H.1.symm H.2.symm

private lemma model_constant (hc : 0 < c) (b : ℝ) : Integrable (model c (fun _ => b)) :=
  (model_change hc _).1.mp intervalIntegrable_const

private lemma monotone_of_integrable (hc : 0 < c) (hφ : ConcaveOn ℝ (Ioi 0) φ)
    (hi : Integrable (model c φ)) : MonotoneOn φ (Ioi 0) := by
  intro x hx y hy hxy
  by_contra! h
  have hxy' := hxy.lt_of_ne (fun he => h.ne (congrArg φ he.symm))
  let k := (φ x - φ y) / (y - x)
  have hk : 0 < k := div_pos (sub_pos.mpr h) (sub_pos.mpr hxy')
  let b := φ y + k * y
  have htail (t : ℝ) (ht : t ∈ Ioi (y + 1)) :
      k * c ≤ model c (fun _ => b) t - model c φ t := by
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    have hty : y < c ^ 2 + t ^ 2 := by
      have hy' : 0 < y := hy
      change y + 1 < t at ht
      nlinarith [sq_nonneg c]
    have hs := hφ.slope_anti_adjacent hx (mem_Ioi.mpr hpos) hxy' hty
    rw [show (φ y - φ x) / (y - x) = -k by unfold k; ring,
      div_le_iff₀ (sub_pos.mpr hty)] at hs
    calc
      _ = k * (c ^ 2 + t ^ 2) * (c / (c ^ 2 + t ^ 2)) := by field_simp
      _ ≤ (b - φ (c ^ 2 + t ^ 2)) * (c / (c ^ 2 + t ^ 2)) :=
        mul_le_mul_of_nonneg_right (by unfold b; linarith) (div_pos hc hpos).le
      _ = _ := by simp only [model, sub_mul]
  have hconst : IntegrableOn (fun _ => k * c) (Ioi (y + 1)) := by
    apply Integrable.mono' ((model_constant hc b).sub hi).integrableOn aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_of_nonneg (mul_pos hk hc).le]
    exact htail t ht
  simpa [hk.ne', hc.ne', Real.volume_Ioi] using (integrableOn_const_iff (by finiteness)).mp hconst

variable {n : ℕ} [NeZero n] {a w : Fin n → ℝ}

private lemma Cyclic.measurable_branch (ha : Cyclic a) (hw : ∀ i, 0 < w i)
    (hφ : ConcaveOn ℝ (Ioi 0) φ) (i : Fin n) :
    Measurable (branch w a (fun y => φ (potential w a y)) i) := by
  have hr : StrictMono (root w a i) := by
    intro x y h
    apply ((ha.gap_strict hw i).lt_iff_lt (ha.root_spec hw i x).1 (ha.root_spec hw i y).1).mp
    rwa [(ha.root_spec hw i x).2, (ha.root_spec hw i y).2]
  have hm := hr.monotone.measurable
  have hp : Measurable (fun t => potential w a (root w a i t)) := by unfold potential; fun_prop
  have hs : Measurable (fun t => slope w a (root w a i t)) := by unfold slope; fun_prop
  have hmem (t : ℝ) : potential w a (root w a i t) ∈ Set.Ioi (0 : ℝ) :=
    potential_pos hw ((ha.fiber hw t).regular i)
  exact ((hφ.continuousOn isOpen_Ioi).domRestrict.measurable.comp (hp.codRestrict hmem)).div hs

private lemma potential_lower {y : ℝ} (hy : Regular a y) :
    w 0 ^ 2 ≤ potential w a y := by
  calc
    _ ≤ w 0 ^ 2 / sin (y - a 0) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_ne_zero (hy 0))]
      exact mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one _)
    _ ≤ _ := single_le_sum (f := fun i => w i ^ 2 / sin (y - a i) ^ 2)
      (fun i _ => by positivity) (mem_univ 0)

theorem Cyclic.integrable (ha : Cyclic a) (hw : ∀ i, 0 < w i)
    (hφ : ConcaveOn ℝ (Ioi 0) φ)
    (hi : IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π) :
    IntervalIntegrable (fun y => φ (potential w a y)) volume (a 0) (a 0 + π) := by
  have hc := mass_pos hw
  have hmodel := (model_change hc φ).1.mp hi
  have hmono := monotone_of_integrable hc hφ hmodel
  let L := φ (w 0 ^ 2)
  let F := branch w a (fun y => φ (potential w a y))
  let G := branch w a (fun _ => L)
  have hn (t : ℝ) (i : Fin n) : 0 ≤ F i t - G i t := by
    have hr := (ha.fiber hw t).regular i
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (hmono (mem_Ioi.mpr (sq_pos_of_pos (hw 0))) (mem_Ioi.mpr (potential_pos hw hr))
        (potential_lower hr)) (slope_pos hw hr).le)
  have hle (t : ℝ) : ∑ i, (F i t - G i t) ≤ model (mass w) φ t - model (mass w) (fun _ => L) t := by
    rw [sum_sub_distrib]
    apply sub_le_sub ((ha.fiber hw t).concave hw ha.separated hφ)
    unfold model G branch
    rw [← (ha.fiber hw t).density hw, mul_sum]
    simp only [← mul_div_assoc, mul_one, le_refl]
  rw [ha.integrable_iff hw]
  intro i
  have hG : Integrable (G i) := (ha.integrable_iff hw).mp intervalIntegrable_const i
  have H : Integrable (F i - G i) := by
    apply (hmodel.sub (model_constant hc L)).mono'
      ((ha.measurable_branch hw hφ i).aestronglyMeasurable.sub hG.aestronglyMeasurable)
    refine Eventually.of_forall fun t => ?_
    change ‖F i t - G i t‖ ≤ _
    rw [norm_of_nonneg (hn t i)]
    exact (single_le_sum (fun j _ => hn t j) (mem_univ i)).trans (hle t)
  simpa only [sub_add_cancel] using H.add hG

end TruthMines.CirclePolarization

module

public import TruthMines.Results.WeakNullPatchEnergy.Weights
public import TruthMines.Results.WeakNullPatchEnergy.AngularFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Divergence structure of the two unperturbed tidal components -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {p : Event} {C H M : ℝ} {i j : Plane}

/-- An interior divergence plus a quadratically bounded bulk term. -/
def Decomposes (g : Optical) (R : Event → ℝ) : Prop :=
  ∃ (M : ℝ) (P : Event → ℝ), 0 < M ∧ ∀ p ∈ interior slab,
    ContDiffAt ℝ ∞ R p ∧ ContDiffAt ℝ ∞ P p ∧
    |P p| ≤ M * g.size p ∧ |R p - advect g P p| ≤ M * (1 + g.size p ^ 2)

lemma Decomposes.add {R S : Event → ℝ} (hR : Decomposes g R) (hS : Decomposes g S)
    (hg : g.regular) : Decomposes g (fun p => R p + S p) := by
  obtain ⟨A,P,hA,hP⟩ := hR
  obtain ⟨B,T,hB,hT⟩ := hS
  refine ⟨A+B, fun p => P p + T p, by positivity, ?_⟩
  intro z hz
  obtain ⟨hR,hp,hp1,hp2⟩ := hP z hz
  obtain ⟨hS,ht,ht1,ht2⟩ := hT z hz
  have hr := hg z (interior_subset hz)
  refine ⟨hR.add hS, hp.add ht, ?_, ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp1 ht1)
  have hd := hp.differentiableAt (by simp)
  have he := ht.differentiableAt (by simp)
  have hD : advect g (fun p => P p + T p) z = advect g P z + advect g T z := by
    rw [advect_eq hr (hd.fun_add he), advect_eq hr hd, advect_eq hr he,
      (hd.hasFDerivAt.fun_add he.hasFDerivAt).fderiv,add_apply]
    ring
  rw [hD, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hp2 ht2)

lemma curvature_smooth (h : g.RegularAt p) (i j : Plane) :
    ContDiffAt ℝ ∞ (fun z => (g.curvature z (g.L z) (ang i) (ang j)).2.2) p := by
  have hL : ContDiffAt ℝ ∞ (L g) p :=
    contDiffAt_const.prodMk (h.shift.prodMk contDiffAt_const)
  have hd := h.christ.fderiv_right (m := ∞) (by simp)
  have h₁ := (hd.clm_apply hL).clm_apply (contDiffAt_const (c := ang i))
  have h₂ := (hd.clm_apply (contDiffAt_const (c := ang i))).clm_apply hL
  have h₃ := h.christ.clm_apply hL
  have h₄ := h.christ.clm_apply (contDiffAt_const (c := ang i))
  exact ((((h₁.clm_apply contDiffAt_const).sub (h₂.clm_apply contDiffAt_const)).add
    (h₃.clm_apply (h₄.clm_apply contDiffAt_const))).sub
    (h₄.clm_apply (h₃.clm_apply contDiffAt_const))).snd.snd

private def bulkConst (C M : ℝ) := M * (4*C + 8*C^2) + 2*M + 2*C*M

private lemma product_error {s f f' q q' R b : ℝ} (hs : 0 ≤ s)
    (hc : 0 < C) (hM : 0 < M)
    (hf : |f| ≤ M) (hf' : |f'| ≤ M*(1+s)) (hq : |q| ≤ s)
    (hR : |R - q'| ≤ (4*C+8*C^2)*(1+s^2)) (hb : |b| ≤ 2*C) :
    |f * R - (f*q' + q*f' + b*(f*q))| ≤ bulkConst C M * (1+s^2) := by
  have hx : s ≤ 1 + s^2 := by nlinarith [sq_nonneg (s - 1)]
  have h1 : |f*(R-q')| ≤ M*(4*C+8*C^2)*(1+s^2) := by
    rw [abs_mul,mul_assoc M]
    exact mul_le_mul hf hR (abs_nonneg _) hM.le
  have h2 : |q*f'| ≤ 2*M*(1+s^2) := by
    rw [abs_mul]
    refine (mul_le_mul hq hf' (abs_nonneg _) hs).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hx hM.le, hM]
  have h3 : |b*(f*q)| ≤ 2*C*M*(1+s^2) := by
    rw [abs_mul,abs_mul, mul_assoc (2*C)]
    exact mul_le_mul hb (mul_le_mul hf (hq.trans hx) (abs_nonneg _) hM.le)
      (by positivity) (by positivity)
  rw [show f*R - (f*q' + q*f' + b*(f*q)) = f*(R-q') - q*f' - b*(f*q) by ring]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3
    ).trans_eq (by unfold bulkConst; ring))

lemma weighted_decomposition (hg : g.admissible)
    (hi : i ∈ ({ex,ey} : Set Plane)) (hj : j ∈ ({ex,ey} : Set Plane))
    {f : Entries → ℝ} (hf : ∀ z ∈ rangeOfCuts, ContDiffAt ℝ ∞ f z) :
    Decomposes g (fun z => f (entries g z) *
      (g.curvature z (g.L z) (ang i) (ang j)).2.2) := by
  obtain ⟨hreg,hnull,_,C,h,hc,_,_,_,hbd,_⟩ := hg
  obtain ⟨M,hM,hfM⟩ := weight_bounds C hc hf
  have hc0 := zero_lt_one.trans_le hc
  have hpos : 0 < bulkConst C M := by unfold bulkConst; positivity
  let F := f ∘ entries g
  let q := fun p => g.Q p i j
  refine ⟨M + bulkConst C M,fun z => F z * q z, by positivity,?_⟩
  intro z hz
  have hr := hreg z (interior_subset hz)
  have hb := hbd z (interior_subset hz)
  obtain ⟨h1,h2⟩ := hfM _ _ _ hreg hz hb
  have ht : ContDiffAt ℝ ∞ F z := (hf _ (entries_mem hb)).comp _ (entries_smooth hr)
  have hq : ContDiffAt ℝ ∞ q z := hr.q_smooth i j
  have hq' := axis_Q hr hi hj
  refine ⟨ht.mul (curvature_smooth hr i j),ht.mul hq,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul (h1.trans (le_add_of_nonneg_right hpos.le)) hq' (abs_nonneg _)
      (by positivity)
  have hF := ht.differentiableAt (by simp)
  have hQ := hq.differentiableAt (by simp)
  rw [advect_eq hr (hF.fun_mul hQ), (hF.hasFDerivAt.fun_mul hQ.hasFDerivAt).fderiv,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact (product_error (size_nonneg _ _) hc0 hM h1 h2 hq'
    (curvature_lower_order hreg hnull hz hb hc hi hj) (div_bound hb)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM.le) (by positivity))

lemma tidal_decomposes (hg : g.admissible) (i : Fin 2) : Decomposes g (g.tidal i) := by
  have hx : ex ∈ ({ex,ey} : Set Plane) := by simp
  have hy : ey ∈ ({ex,ey} : Set Plane) := by simp
  by_cases h : i = 0
  · have h0 := weighted_decomposition hg hx hx smooth_weight₀
    convert h0 using 1
    funext z
    simp [tidal,h,weight₀,entries,area,mul_assoc]
  have h1 := weighted_decomposition hg hx hx smooth_weight₁
  have h2 := weighted_decomposition hg hx hy (f := fun _ => -4)
    (fun _ _ => contDiffAt_const)
  convert h1.add h2 hg.1 using 1
  funext z
  simp [tidal,h,weight₁,entries]
  ring

end TruthMines.Results.WeakNullPatchEnergy

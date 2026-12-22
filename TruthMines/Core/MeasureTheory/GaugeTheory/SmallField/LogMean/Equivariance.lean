/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.LogMean.FixedPoint
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Group

/-!
# Intrinsic local means and their symmetries

The mean is independent of any center admitting the small cloud. The
same mean has the two-sided, inversion and permutation symmetries of the
classical exponential barycenter. The product estimate counts every
transported factor in the original trace-zero chart.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LogMean

open scoped Matrix.Norms.L2Operator Real Matrix BigOperators ContinuousFunctionalCalculus
open NormedSpace Set Matrix

local notation "Mat" => (fun N : ℕ => Matrix (Fin N) (Fin N) ℂ)
local notation "sunUnitary" => CompactGraph.sunUnitaryInclusion _


private theorem small_geom_le {r : ℝ} (hr : 0 ≤ r) (hsmall : r ≤ 1/16) :
    r/(1-r) ≤ (16/15)*r := by
  apply (div_le_iff₀ (by linarith : 0 < 1-r)).2
  calc
    _ = ((16/15)*r)*(15/16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem sun_relative_near {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    {C u v : SUN N} (hu : sunLogWithin ρ C u) (hv : sunLogWithin (4*ρ) C v) :
    ‖((v⁻¹*u : SUN N) : Mat N)-1‖ ≤ 7*ρ := by
  obtain ⟨X,hXs,hXt,hXr,hX⟩ := hv
  obtain ⟨Y,hYs,hYt,hYr,hY⟩ := hu
  have hx : isSkewTraceless X := ⟨hXs,hXt⟩
  have hy : isSkewTraceless Y := ⟨hYs,hYt⟩
  rw [group_relative_exp hx hy hX hY]
  obtain ⟨hR,_,hs,hm,_⟩ := local_constants hρ hsmall
  have h := sunExpPair_near (isSkewTraceless_neg hx) hy hR (by linarith : ρ < 1)
    (by simpa using hXr) hYr (t := 1) (by norm_num)
  rw [sunExpPair_val,one_smul,one_smul] at h
  linarith

/-- Enlarging the radius preserves membership in the same chart. -/
theorem sunLogWithin_mono {N : ℕ} {ρ σ : ℝ} {u v : SUN N} (hr : ρ ≤ σ)
    (hu : sunLogWithin ρ u v) : sunLogWithin σ u v := by
  rcases hu with ⟨a,hs,ht,hn,hv⟩
  exact ⟨a,hs,ht,hn.trans hr,hv⟩

private abbrev sunAd {N : ℕ} (g : SUN N) := Unitary.conjStarAlgAut ℂ (Mat N) (sunUnitary g)

private theorem sunAd_apply {N : ℕ} (g : SUN N) (X : Mat N) :
    sunAd g X = (g : Mat N)*X*((g⁻¹ : SUN N) : Mat N) := rfl

private theorem sunAd_norm {N : ℕ} (g : SUN N) (X : Mat N) :
    ‖sunAd g X‖ = ‖X‖ := by
  change ‖(sunUnitary g : Mat N)*X*(sunUnitary (g⁻¹) : Mat N)‖ = ‖X‖
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

private theorem continuous_sunAd {N : ℕ} (g : SUN N) : Continuous (sunAd g) := by
  change Continuous (fun X : Mat N => sunAd g X)
  simp only [sunAd_apply]
  fun_prop

private theorem sunAd_lie {N : ℕ} (g : SUN N) {X : Mat N} (hx : isSkewTraceless X) :
    isSkewTraceless (sunAd g X) := by
  refine ⟨by rw [← map_star,hx.1,map_neg],?_⟩
  rw [sunAd_apply,Matrix.trace_mul_comm,← mul_assoc]
  have h : ((g⁻¹ : SUN N) : Mat N)*(g : Mat N) = 1 :=
    congrArg (fun v : SUN N => (v : Mat N)) (inv_mul_cancel g)
  rw [h,one_mul,hx.2]

private theorem sunAd_exp {N : ℕ} (g : SUN N) (X : Mat N) :
    sunAd g (exp X) = exp (sunAd g X) := by
  let q := Unitary.toUnits (sunUnitary g)
  have hg : IsUnit (g : Mat N) := ⟨q,rfl⟩
  have hi : ((g⁻¹ : SUN N) : Mat N) = (g : Mat N)⁻¹ := Matrix.coe_units_inv q
  rw [sunAd_apply,sunAd_apply,hi,Matrix.exp_conj _ _ hg]

private theorem sunAd_val {N : ℕ} (g u : SUN N) :
    sunAd g (u : Mat N) = ((g*u*g⁻¹ : SUN N) : Mat N) := rfl

private theorem sunAd_log {N : ℕ} (g u : SUN N) (hu : ‖(u : Mat N)-1‖ < 2) :
    sunAd g (cfc Complex.log (u : Mat N)) = cfc Complex.log (sunAd g (u : Mat N)) := by
  have hc : ContinuousOn Complex.log (spectrum ℂ (u : Mat N)) := by
    have hS := (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two (sunUnitary u).2).2 hu
    exact fun z hz => (continuousAt_clog (hS hz)).continuousWithinAt
  have hnormal : IsStarNormal (u : Mat N) := isStarNormal_of_mem_unitary (sunUnitary u).2
  have hnormal' : IsStarNormal (sunAd g (u : Mat N)) := by
    rw [sunAd_val]
    exact isStarNormal_of_mem_unitary (sunUnitary (g*u*g⁻¹)).2
  exact StarAlgHomClass.map_cfc (sunAd g) Complex.log (u : Mat N) hc (continuous_sunAd g) hnormal hnormal'

private theorem sun_log_inv {N : ℕ} [NeZero N] (u : SUN N) (hu : ‖(u : Mat N)-1‖ ≤ 1/2) :
    cfc Complex.log ((u⁻¹ : SUN N) : Mat N) = -cfc Complex.log (u : Mat N) := by
  let L := cfc Complex.log (u : Mat N)
  have hsmall : ‖(u : Mat N)-1‖ < 2 := hu.trans_lt (by norm_num)
  have hstar := star_cfc_log_of_unitary (sunUnitary u) hsmall
  have hexp := exp_cfc_log_of_unitary (sunUnitary u) hsmall
  change star L = -L at hstar
  change exp L = (u : Mat N) at hexp
  have hin : ‖L‖ < Real.pi := by
    have h := norm_unitary_log_le_geometric (sunUnitary u) (r := 1/2) (by norm_num) hu
    change ‖L‖ ≤ _ at h
    norm_num at h
    linarith [Real.pi_gt_three]
  have hneg : ((u⁻¹ : SUN N) : Mat N) = exp (-L) := by
    change star (u : Mat N) = exp (-L)
    rw [← hexp, ← hstar]
    exact (Matrix.exp_conjTranspose L).symm
  rw [hneg]
  exact cfc_log_exp_of_skew (by rw [star_neg,hstar]) (by simpa using hin)

/-- Two-sided group multiplication takes the translated small chart to
the corresponding translated chart, without changing the radius. -/
theorem sunLogWithin_mul_mul {N : ℕ} {ρ : ℝ} {C u : SUN N} (g h : SUN N)
    (hu : sunLogWithin ρ C u) :
    sunLogWithin ρ (g*C*h) (g*u*h) := by
  obtain ⟨A,hs,ht,hr,ha⟩ := hu
  have hl := sunAd_lie h⁻¹ (show isSkewTraceless A from ⟨hs,ht⟩)
  refine ⟨sunAd h⁻¹ A,hl.1,hl.2,by simpa only [sunAd_norm] using hr,?_⟩
  have he : (g*C*h)⁻¹*(g*u*h) = h⁻¹*(C⁻¹*u)*h := by group
  rw [he,← sunAd_exp,← ha,sunAd_val,inv_inv]

/-- The local identity chart is also preserved under inversion. -/
theorem sunLogWithin_inv {N : ℕ} {ρ : ℝ} {C u : SUN N}
    (hu : sunLogWithin ρ C u) : sunLogWithin ρ C⁻¹ u⁻¹ := by
  obtain ⟨A,hs,ht,hr,ha⟩ := hu
  have hA : isSkewTraceless A := ⟨hs,ht⟩
  have hconj := sunAd_lie C (isSkewTraceless_neg hA)
  refine ⟨sunAd C (-A),hconj.1,hconj.2,by simpa only [sunAd_norm,norm_neg] using hr,?_⟩
  have hu' : C⁻¹*u = sunOfSkew A hs ht 1 := Subtype.ext (by rw [ha,sunOfSkew_val,one_smul])
  have he : (C⁻¹)⁻¹*u⁻¹ = C*(C⁻¹*u)⁻¹*C⁻¹ := by group
  rw [he,← sunAd_exp]
  have he' : (((C⁻¹*u)⁻¹ : SUN N) : Mat N) = exp (-A) := by
    rw [hu']
    exact sunOfSkew_inv_val A hA
  rw [← he',sunAd_val]

private theorem norm_sun_inv_sub_one {N : ℕ} (u : SUN N) :
    ‖((u⁻¹ : SUN N) : Mat N)-1‖ = ‖(u : Mat N)-1‖ := by
  change ‖star (u : Mat N)-1‖ = _
  simpa only [star_sub,star_one] using norm_star ((u : Mat N)-1)

/-- The native residual transports under a simultaneous left and right
change of frame. -/
theorem sunFederbushResidual_mul_mul {N : ℕ} {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    {C v : SUN N} (u : ι → SUN N) (w : ι → ℝ)
    (hu : ∀ i, sunLogWithin ρ C (u i)) (hv : sunLogWithin (4*ρ) C v) (g h : SUN N) :
    sunFederbushResidual w (fun i => g*u i*h) (g*v*h) =
      ((h⁻¹ : SUN N) : Mat N)*sunFederbushResidual w u v*(h : Mat N) := by
  have hlog i : cfc Complex.log ((((g*v*h)⁻¹*(g*u i*h) : SUN N) : Mat N)) =
      sunAd h⁻¹ (cfc Complex.log ((v⁻¹*u i : SUN N) : Mat N)) := by
    have hh := sun_relative_near hρ hsmall (hu i) hv
    have he : (g*v*h)⁻¹*(g*u i*h) = h⁻¹*(v⁻¹*u i)*h := by group
    rw [he]
    have hl := (sunAd_log h⁻¹ (v⁻¹*u i) (hh.trans_lt (by linarith))).symm
    simpa only [sunAd_val,inv_inv] using hl
  simp only [sunFederbushResidual, hlog,sunAd_apply,inv_inv,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

/-- The signed and conjugated form in (0.10) of Bałaban's CMP 109 article. -/
theorem sunFederbushResidual_published {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) {C v : SUN N}
    (u : ι → SUN N) (w : ι → ℝ)
    (hu : ∀ i, sunLogWithin ρ C (u i)) (hv : sunLogWithin (4*ρ) C v) :
    (∑ i, w i • cfc Complex.log ((v*(u i)⁻¹ : SUN N) : Mat N)) =
      -((v : Mat N)*sunFederbushResidual w u v*((v⁻¹ : SUN N) : Mat N)) := by
  have hlog i : cfc Complex.log ((v*(u i)⁻¹ : SUN N) : Mat N) =
      -sunAd v (cfc Complex.log ((v⁻¹*u i : SUN N) : Mat N)) := by
    have hh := sun_relative_near hρ hsmall (hu i) hv
    have hhalf : ‖((v⁻¹*u i : SUN N) : Mat N)-1‖ ≤ 1/2 := hh.trans (by linarith)
    have hnear : ‖(((v⁻¹*u i)⁻¹ : SUN N) : Mat N)-1‖ < 2 := by
      rw [norm_sun_inv_sub_one]
      exact hh.trans_lt (by linarith)
    have he : v*(u i)⁻¹ = v*(v⁻¹*u i)⁻¹*v⁻¹ := by group
    rw [he,← sunAd_val,← sunAd_log _ _ hnear,sun_log_inv _ hhalf,map_neg]
  simp only [sunFederbushResidual, hlog, sunAd_apply, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,smul_neg,Finset.sum_neg_distrib]

/-- Covariance under independent gauge changes at the two endpoints. -/
theorem sunLogMean_mul_mul {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (C : SUN N) (u : ι → SUN N) (hu : ∀ i, sunLogWithin ρ C (u i)) (g h : SUN N) :
    g*sunLogMean hρ hsmall w hw hsum C u hu*h =
      sunLogMean hρ hsmall w hw hsum (g*C*h) (fun i => g*u i*h)
        (fun i => sunLogWithin_mul_mul g h (hu i)) := by
  obtain ⟨hnear,hzero,-⟩ := sunLogMean_spec hρ hsmall w hw hsum C u hu
  obtain ⟨-, -, -, huniq⟩ := sunLogMean_spec hρ hsmall w hw hsum (g*C*h)
    (fun i => g*u i*h) (fun i => sunLogWithin_mul_mul g h (hu i))
  have hlarge := sunLogWithin_mono (show (5/4)*ρ ≤ 4*ρ by linarith) hnear
  refine huniq _ (sunLogWithin_mul_mul g h hlarge) ?_
  rw [sunFederbushResidual_mul_mul hρ hsmall u w hu hlarge g h,hzero,mul_zero,zero_mul]

theorem sunLogMean_inv {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (C : SUN N) (u : ι → SUN N) (hu : ∀ i, sunLogWithin ρ C (u i)) :
    (sunLogMean hρ hsmall w hw hsum C u hu)⁻¹ =
      sunLogMean hρ hsmall w hw hsum C⁻¹ (fun i => (u i)⁻¹)
        (fun i => sunLogWithin_inv (hu i)) := by
  obtain ⟨hnear,hzero,-⟩ := sunLogMean_spec hρ hsmall w hw hsum C u hu
  obtain ⟨-, -, -, huniq⟩ := sunLogMean_spec hρ hsmall w hw hsum C⁻¹
    (fun i => (u i)⁻¹) (fun i => sunLogWithin_inv (hu i))
  have hlarge := sunLogWithin_mono (show (5/4)*ρ ≤ 4*ρ by linarith) hnear
  refine huniq _ (sunLogWithin_inv hlarge) ?_
  unfold sunFederbushResidual
  simp only [inv_inv]
  rw [sunFederbushResidual_published hρ hsmall u w hu hlarge,hzero,mul_zero,zero_mul,neg_zero]

theorem sunLogMean_reindex {N : ℕ} [NeZero N]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (C : SUN N) (u : ι → SUN N) (hu : ∀ i, sunLogWithin ρ C (u i)) :
    sunLogMean hρ hsmall w hw hsum C u hu =
      sunLogMean hρ hsmall (w ∘ e) (fun k => hw (e k)) ((e.sum_comp w).trans hsum)
        C (u ∘ e) (fun k => hu (e k)) := by
  obtain ⟨hnear,hzero,-⟩ := sunLogMean_spec hρ hsmall w hw hsum C u hu
  obtain ⟨-, -, -, huniq⟩ := sunLogMean_spec hρ hsmall (w ∘ e) (fun k => hw (e k))
    ((e.sum_comp w).trans hsum) C (u ∘ e) (fun k => hu (e k))
  refine huniq _ (sunLogWithin_mono (by linarith) hnear) ?_
  exact (e.sum_comp _).trans hzero

private theorem norm_sun_list_prod_sub_one_le {N : ℕ} (l : List (SUN N)) :
    ‖(l.prod : Mat N)-1‖ ≤ (l.map (fun u : SUN N => ‖(u : Mat N)-1‖)).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    change ‖(u : Mat N)*(l.prod : Mat N)-1‖ ≤ ‖(u : Mat N)-1‖ + _
    calc
      _ = ‖((u : Mat N)-1)*(l.prod : Mat N) + ((l.prod : Mat N)-1)‖ := by
        congr 1
        noncomm_ring
      _ ≤ ‖((u : Mat N)-1)*(l.prod : Mat N)‖ + ‖(l.prod : Mat N)-1‖ := norm_add_le _ _
      _ ≤ _ := by
        change ‖((u : Mat N)-1)*(sunUnitary l.prod : Mat N)‖ + ‖(l.prod : Mat N)-1‖ ≤ _
        rw [CStarRing.norm_mul_coe_unitary]
        exact add_le_add le_rfl ih

private theorem continuous_sun_prod_curves {N : ℕ} (l : List (ℝ → SUN N))
    (hl : ∀ f ∈ l, Continuous f) : Continuous (fun t => (l.map (fun f => f t)).prod) := by
  induction l with
  | nil => exact continuous_const
  | cons f l ih =>
    exact (hl f (by simp)).mul (ih fun g hg => hl g (by simp [hg]))

private theorem sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℝ)
    (r : ℝ) (h : ∀ a ∈ l, f a ≤ r) : (l.map f).sum ≤ (l.length : ℝ)*r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith

private theorem sunLogWithin_product_majorant {N : ℕ} {ε R : ℝ} (hε1 : ε < 1)
    (l : List (SUN N)) (hl : ∀ u ∈ l, sunLogWithin ε 1 u)
    (hR : (l.length : ℝ)*(ε/(1-ε)) ≤ R) (hR1 : R < 1) :
    sunLogWithin (R/(1-R)) 1 l.prod := by
  classical
  have hc (u : {v // v ∈ l}) :
      ∃ A : Mat N, isSkewTraceless A ∧ ‖A‖ ≤ ε ∧ (u.val : Mat N) = exp A := by
    obtain ⟨A,hs,ht,hn,he⟩ := hl u.val u.property
    exact ⟨A,⟨hs,ht⟩,hn,by simpa only [inv_one,one_mul] using he⟩
  choose a ha han hav using hc
  have hStar (u : {v // v ∈ l}) : star (a u) = -a u := (ha u).1
  have hTrace (u : {v // v ∈ l}) : (a u).trace = 0 := (ha u).2
  let paths : List (ℝ → SUN N) := l.attach.map (fun u => sunOfSkew (a u) (hStar u) (hTrace u))
  let P (t : ℝ) : SUN N := (paths.map (fun f => f t)).prod
  have hPc : Continuous P := by
    apply continuous_sun_prod_curves
    intro f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    exact continuous_sunOfSkew _ _ _
  have hPzero : P 0 = 1 := by
    have h (u : {v // v ∈ l}) : sunOfSkew (a u) (hStar u) (hTrace u) 0 = 1 :=
      Subtype.ext (by simp [sunOfSkew_val])
    change ((l.attach.map (fun u => sunOfSkew (a u) (hStar u) (hTrace u))).map
      (fun f => f 0)).prod = 1
    rw [List.map_map]
    have hh : ((fun f : ℝ → SUN N => f 0) ∘ (fun u => sunOfSkew (a u) (hStar u) (hTrace u))) =
      fun _ => (1 : SUN N) := funext h
    rw [hh,List.prod_map_one]
  have hPone : P 1 = l.prod := by
    have h (u : {v // v ∈ l}) : sunOfSkew (a u) (hStar u) (hTrace u) 1 = u.val :=
      Subtype.ext (by simpa only [sunOfSkew_val,one_smul] using (hav u).symm)
    change ((l.attach.map (fun u => sunOfSkew (a u) (hStar u) (hTrace u))).map
      (fun f => f 1)).prod = l.prod
    rw [List.map_map]
    have hh : ((fun f : ℝ → SUN N => f 1) ∘ (fun u => sunOfSkew (a u) (hStar u) (hTrace u))) =
      Subtype.val := funext h
    rw [hh,List.attach_map_subtype_val]
  have hPnorm (t : ℝ) (ht : t ∈ Icc 0 1) : ‖(P t : Mat N)-1‖ ≤ R := by
    let V := paths.map (fun f => f t)
    have hV (u : SUN N) (hu : u ∈ V) : ‖(u : Mat N)-1‖ ≤ ε/(1-ε) := by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
      rw [sunOfSkew_val]
      exact norm_exp_sub_one_le_geometric hε1 (norm_time_smul_le _ (han v) ht)
    calc
      ‖(V.prod : Mat N)-1‖ ≤ (V.map (fun u : SUN N => ‖(u : Mat N)-1‖)).sum :=
        norm_sun_list_prod_sub_one_le V
      _ ≤ (V.length : ℝ)*(ε/(1-ε)) := sum_map_le_length_mul V (fun u : SUN N => ‖(u : Mat N)-1‖) _ hV
      _ = (l.length : ℝ)*(ε/(1-ε)) := by simp only [V,paths,List.length_map,List.length_attach]
      _ ≤ R := hR
  have hr2 (t : ℝ) (ht : t ∈ Icc 0 1) : ‖(P t : Mat N)-1‖ < 2 :=
    (hPnorm t ht).trans_lt (by linarith)
  let X := cfc Complex.log (l.prod : Mat N)
  have hprod : ‖(l.prod : Mat N)-1‖ ≤ R := by simpa only [hPone] using hPnorm 1 (by norm_num)
  have hs : star X = -X :=
    star_cfc_log_of_unitary (sunUnitary l.prod) (hprod.trans_lt (by linarith))
  have ht : X.trace = 0 := by
    simpa only [X,hPone] using trace_cfc_log_eq_zero_of_sun_path P hPzero hPc.continuousOn hr2
  have hn : ‖X‖ ≤ R/(1-R) := norm_unitary_log_le_geometric (sunUnitary l.prod) hR1 hprod
  refine ⟨X,hs,ht,hn,?_⟩
  simp only [inv_one,one_mul]
  exact (exp_cfc_log_of_unitary (sunUnitary l.prod) (hprod.trans_lt (by linarith))).symm



/-- Small-field chart composition for an ordered product of transported
curvatures. The estimate counts occurrences and uses the original
principal logarithm, even in arbitrarily large rank. -/
theorem sunLogWithin_product {N : ℕ} {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1/16)
    (l : List (SUN N)) (hl : ∀ u ∈ l, sunLogWithin ε 1 u)
    (hlen : (l.length : ℝ)*ε ≤ ρ/2) : sunLogWithin ρ 1 l.prod := by
  let R := (8/15)*ρ
  have hR : (l.length : ℝ)*(ε/(1-ε)) ≤ R := by
    calc
      _ ≤ (l.length : ℝ)*((16/15)*ε) := mul_le_mul_of_nonneg_left (small_geom_le hε hεsmall) (by positivity)
      _ = (16/15)*((l.length : ℝ)*ε) := by ring
      _ ≤ (16/15)*(ρ/2) := mul_le_mul_of_nonneg_left hlen (by norm_num)
      _ = R := by unfold R; ring
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hR₁ : R ≤ 1/16 := by dsimp [R]; linarith
  have hR₂ : R < 1 := by linarith
  have h := sunLogWithin_product_majorant (R := R) (by linarith) l hl hR hR₂
  refine sunLogWithin_mono ((small_geom_le hR₀ hR₁).trans ?_) h
  dsimp [R]
  nlinarith

private theorem small_geom_sharp {r : ℝ} (hr : 0 ≤ r) (hsmall : r ≤ 1/33) :
    r/(1-r) ≤ (33/32)*r := by
  apply (div_le_iff₀ (by linarith : 0 < 1-r)).2
  calc
    _ = ((33/32)*r)*(32/33) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The mean is independent of the chart center whenever both centers
admit the whole rho-cloud. The centers need not be samples. -/
theorem sunLogMean_rebase {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (C D : SUN N) (u : ι → SUN N)
    (hC : ∀ i, sunLogWithin ρ C (u i)) (hD : ∀ i, sunLogWithin ρ D (u i)) :
    sunLogMean hρ hsmall w hw hsum D u hD = sunLogMean hρ hsmall w hw hsum C u hC := by
  classical
  obtain ⟨i⟩ : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · let _ : IsEmpty ι := h
      simp at hsum
    · exact h
  let V := sunLogMean hρ hsmall w hw hsum D u hD
  let ε := (5/4)*ρ
  let R := (495/128)*ρ
  let W : List (SUN N) := [C⁻¹*u i,(D⁻¹*u i)⁻¹,D⁻¹*V]
  have hv := sunLogMean_spec hρ hsmall w hw hsum D u hD
  have hu := sunLogMean_spec hρ hsmall w hw hsum C u hC
  have hRel {σ : ℝ} {A B : SUN N} (hb : sunLogWithin σ A B) :
      sunLogWithin σ 1 (A⁻¹*B) := by
    simpa only [mul_one,inv_mul_cancel] using sunLogWithin_mul_mul A⁻¹ (1 : SUN N) hb
  have he : ρ ≤ ε := by dsimp [ε]; linarith
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1/33 := by dsimp [ε]; linarith
  have hW (U : SUN N) (hU : U ∈ W) : sunLogWithin ε 1 U := by
    simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hU
    rcases hU with rfl | rfl | rfl
    · exact sunLogWithin_mono he (hRel (hC i))
    · simpa only [inv_one] using sunLogWithin_inv (sunLogWithin_mono he (hRel (hD i)))
    · exact hRel hv.1
  have hR : (W.length : ℝ)*(ε/(1-ε)) ≤ R := by
    have h := small_geom_sharp hε0 hε1
    simp only [W,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by dsimp [R,ε]; ring_nf; rfl)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R ≤ 1/33 := by dsimp [R]; linarith
  have hRchart := sunLogWithin_product_majorant (by linarith) W hW hR (by linarith)
  have hR4 : R/(1-R) ≤ 4*ρ := (small_geom_sharp hR0 hR1).trans (by dsimp [R]; linarith)
  have hProd : W.prod = C⁻¹*V := by
    simp only [W,List.prod_cons,List.prod_nil,mul_one]
    group
  have hCchart : sunLogWithin (4*ρ) C V := by
    have h := sunLogWithin_mul_mul C (1 : SUN N) (sunLogWithin_mono hR4 hRchart)
    simpa [hProd, ← mul_assoc] using h
  exact hu.2.2.2 V hCchart hv.2.1

end TruthMines.Core.MeasureTheory.GaugeTheory.LogMean

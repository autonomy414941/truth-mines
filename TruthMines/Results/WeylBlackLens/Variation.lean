module

public import TruthMines.Results.WeylBlackLens.Transport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Radial differentiation of angular transport
-/

public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Metric

variable {r T : ℝ}

private theorem slope_limit {f d : ℝ → ℝ → E} {s : Set ℝ} {t : ℝ}
    (hd : ∀ᶠ q in 𝓝 r ×ˢ 𝓝[s] t, HasDerivAt (fun p => f p q.2) (d q.1 q.2) q.1)
    (hc : Tendsto (fun q : ℝ × ℝ => d q.1 q.2) (𝓝 r ×ˢ 𝓝[s] t) (𝓝 (d r t))) :
    Tendsto (fun q : ℝ × ℝ => slope (fun p => f p q.2) r q.1)
      (𝓝[≠] r ×ˢ 𝓝[s] t) (𝓝 (d r t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,ha,b,hb,hx⟩ := eventually_prod_iff.mp (hd.and
    (Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε)))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (show {x | a x} ∈ 𝓝 r from ha)
  refine eventually_prod_iff.mpr ⟨fun p => p ∈ ball r δ ∧ p ≠ r, ?_,b,hb,?_⟩
  · exact (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds r hδ)).and
      self_mem_nhdsWithin
  rintro p ⟨hp,hpr⟩ u hu
  let D := d r t
  let F (x : ℝ) := f x u - (x-r) • D
  have derivF (x) (h : x ∈ ball r δ) :
      HasDerivWithinAt F (d x u-D) (ball r δ) x := by
    have hv := (hx (hδ' h) hu).1
    have hj := hv.sub (((hasDerivAt_id' x).sub_const r).smul_const D)
    simpa only [one_smul] using! hj.hasDerivWithinAt (s := ball r δ)
  have hnorm (x) (h : x ∈ ball r δ) : ‖d x u-D‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (hx (hδ' h) hu).2.le
  have hmv := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    derivF hnorm (mem_ball_self hδ) hp
  have he : slope (fun p => f p u) r p - D = (p-r)⁻¹ • (F p - F r) := by
    simp only [slope_def_module,F,sub_self,zero_smul,sub_zero]
    rw [sub_right_comm (f p u),smul_sub _ (f p u - f r u),inv_smul_smul₀ (sub_ne_zero.mpr hpr)]
  change dist (slope (fun p => f p u) r p) D < ε
  rw [dist_eq_norm,he,norm_smul,norm_inv,inv_mul_lt_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr hpr)),mul_comm ‖p-r‖]
  exact hmv.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hpr)))

/-- Radial compatibility of two linear equations on an angular arc.
Only a neighbourhood of the given radius is needed. -/
structure Flat (A B : ℝ → ℝ → E →L[ℝ] E) (r T : ℝ) : Prop where
  ang : ContinuousOn (A r) (Icc 0 T)
  rad : ContinuousOn (B r) (Icc 0 T)
  limit : ∀ t ∈ Icc 0 T, Tendsto (fun q : ℝ × ℝ => A q.1 q.2)
      (𝓝 r ×ˢ 𝓝[Icc 0 T] t) (𝓝 (A r t))
  compat : ∃ D : ℝ → ℝ → E →L[ℝ] E,
    (∀ t ∈ Icc 0 T, ∀ᶠ q in 𝓝 r ×ˢ 𝓝[Icc 0 T] t,
      HasDerivAt (fun p => A p q.2) (D q.1 q.2) q.1) ∧
    (∀ t ∈ Icc 0 T, Tendsto (fun q : ℝ × ℝ => D q.1 q.2)
      (𝓝 r ×ˢ 𝓝[Icc 0 T] t) (𝓝 (D r t))) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (B r)
      (D r t + (A r t).comp (B r t) - (B r t).comp (A r t)) (Ici t) t

variable {A B : ℝ → ℝ → E →L[ℝ] E} {u : ℝ → ℝ → E}

theorem Flat.derivative (h : Flat A B r T) (hT : 0 ≤ T)
    (hu : ∀ᶠ p in 𝓝 r, Along (A p) 0 T (u p))
    (hi : HasDerivAt (fun p => u p 0) (B r 0 (u r 0)) r) :
    HasDerivAt (fun p => u p T) (B r T (u r T)) r := by
  have hr := hu.self_of_nhds
  let v (t : ℝ) := B r t (u r t)
  let z (p t : ℝ) := slope (fun p => u p t) r p - v t
  let l := 𝓝[≠] r
  have ha (t) (ht : t ∈ Icc 0 T) := (h.limit t ht).mono_left
    (Filter.prod_mono_left _ (show l ≤ 𝓝 r from nhdsWithin_le_nhds))
  obtain ⟨K,hK,hb⟩ := bound h.ang ha
  obtain ⟨D,hd,hc,he⟩ := h.compat
  let err (p t : ℝ) := (slope (fun p => A p t) r p - D r t) (u r t) +
    (A p t - A r t) (v t)
  have hv : ContinuousOn v (Icc 0 T) := h.rad.clm_apply hr.cont
  rw [hasDerivAt_iff_tendsto_slope]
  suffices hh : Tendsto (fun p => z p T) l (𝓝 0) by
    simpa only [z,sub_add_cancel,zero_add] using hh.add_const (v T)
  refine residual (u := z) (e := err) hK hT ?_ ?_ ?_ hb ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds hu] with p hp
    exact (((hp.cont.sub hr.cont).const_smul _).sub hv)
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds hu] with p hp t ht
    have hdv := (he t ht).clm_apply (hr.rate t ht)
    have hdz := (((hp.rate t ht).sub (hr.rate t ht)).const_smul (p-r)⁻¹).sub hdv
    dsimp only [z,err,v,slope_def_module]
    simp only [map_sub,map_smul,sub_apply,smul_apply,add_apply,ContinuousLinearMap.comp_apply] at *
    convert hdz using 1
    module
  · simpa only [z,v,sub_self] using (hasDerivAt_iff_tendsto_slope.mp hi).sub_const (B r 0 (u r 0))
  · intro t ht
    have hs := slope_limit (hd t ht) (hc t ht)
    have htnd : Tendsto (fun q : ℝ × ℝ => (r,q.2)) (l ×ˢ 𝓝[Icc 0 T] t)
        (𝓝 r ×ˢ 𝓝[Icc 0 T] t) := tendsto_const_nhds.prodMk tendsto_snd
    have hu' := (hr.cont t ht).tendsto.comp (tendsto_snd (f := l))
    have hv' := (hv t ht).tendsto.comp (tendsto_snd (f := l))
    simpa [err] using! (eval_limit (hs.sub ((hc t ht).comp htnd)) hu').add
      (eval_limit ((ha t ht).sub ((h.limit t ht).comp htnd)) hv')

end Flow

/-! ## Propagating the paired Gram matrix through any finite number of corners -/

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {a b : ℝ} {v : ℝ → E} {R : ℝ → E →L[ℝ] E}

private theorem noCut (hab : a ≤ b) (hc : ContinuousOn v (Icc a b)) (ha : v a = 0)
    {K : ℝ} (hK : ∀ t ∈ Icc a b, ‖R t‖ ≤ K)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt v (R t (v t)) t) : v b = 0 := by
  rcases hab.eq_or_lt with rfl | hl
  · exact ha
  have hh : Tendsto (fun t => ‖v t‖ * Real.exp (K * (b-t))) (𝓝[>] a) (𝓝 0) := by
    have ht : Tendsto id (𝓝[>] a) (𝓝[Icc a b] a) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
        Icc_mem_nhdsGT hl⟩
    have h' : Tendsto (fun t => Real.exp (K * (b-t))) (𝓝[>] a)
        (𝓝 (Real.exp (K * (b-a)))) := by
      apply ContinuousWithinAt.tendsto
      exact Continuous.continuousWithinAt (by fun_prop)
    simpa [ha] using (((hc a ⟨le_rfl,hab⟩).tendsto.comp ht).norm.mul h')
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsGT hl] with t ht
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1.le le_rfl
  rw [← gronwallBound_ε0]
  refine norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun s => R s (v s))
    (hc.mono hsub) (fun s hs =>
      (hd s ⟨ht.1.trans_le hs.1,hs.2⟩).hasDerivWithinAt) le_rfl ?_ b (right_mem_Icc.mpr ht.2.le)
  intro s hs
  rw [add_zero]
  exact ((R s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK _ (hsub ⟨hs.1,hs.2.le⟩))
    (norm_nonneg _))

/-- Only boundedness is needed at the exceptional radii.
The one-sided limits of the connection can be different. -/
theorem through (S : Finset ℝ) (hab : a ≤ b) (hc : ContinuousOn v (Icc a b)) (ha : v a = 0)
    {K : ℝ} (hK : ∀ t ∈ Icc a b, ‖R t‖ ≤ K)
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt v (R t (v t)) t) : v b = 0 := by
  induction S using Finset.induction_on generalizing a b with
  | empty => exact noCut hab hc ha hK fun t h => hd t h (Finset.notMem_empty t)
  | @insert x S _ ih =>
    have step {u w : ℝ} (h₁ : a ≤ u) (h₂ : u ≤ w) (h₃ : w ≤ b)
        (hx : x ∉ Ioo u w) (hu : v u = 0) : v w = 0 := by
      have sub := Icc_subset_Icc h₁ h₃
      apply ih h₂ (hc.mono sub) hu (fun t h => hK t (sub h))
      intro t ht hn
      exact hd t ⟨h₁.trans_lt ht.1,ht.2.trans_le h₃⟩
        (by simp only [Finset.mem_insert,not_or]; exact ⟨fun e => hx (e ▸ ht),hn⟩)
    by_cases hx : x ∈ Ioo a b
    · exact step hx.1.le hx.2.le le_rfl (left_notMem_Ioo)
        (step le_rfl hx.1.le hx.2.le (right_notMem_Ioo) ha)
    exact step le_rfl hab le_rfl hx ha

variable {A : ℝ → ℝ → E →L[ℝ] E} {S : Finset ℝ} {g : ℝ → E}

/-- A continuous family of angular equations has continuous terminal trace. -/
theorem family [CompleteSpace E]
    (hc : ∀ r > 0, ∀ t ∈ Icc (0:ℝ) 1,
      Tendsto (fun q : ℝ × ℝ => A q.1 q.2) (𝓝 r ×ˢ 𝓝[Icc 0 1] t) (𝓝 (A r t)))
    (hi : ∀ r > 0, ContinuousAt g r) :
    ∃ u : ℝ → ℝ → E, (∀ r > 0, Along (A r) 0 1 (u r)) ∧ (∀ r > 0, u r 0 = g r) ∧
    ContinuousOn (fun r => u r 1) (Ioi 0) := by
  have ha (r : ℝ) (hr : 0 < r) : ContinuousOn (A r) (Icc 0 1) := by
    intro t ht
    exact (hc r hr t ht).comp (tendsto_const_nhds.prodMk tendsto_id)
  have sol (r : ℝ) : ∃ u, 0 < r → Along (A r) 0 1 u ∧ u 0 = g r := by
    by_cases hr : 0 < r
    · obtain ⟨u,hu⟩ := solve zero_le_one (ha r hr) (g r)
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun hh => (hr hh).elim⟩
  choose u hu using sol
  have he (r : ℝ) (hr : 0 < r) :
      (fun x => u x 0) =ᶠ[𝓝 r] g := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (hu x hx).2
  have hs (r : ℝ) (hr : 0 < r) : ∀ᶠ x in 𝓝 r, Along (A x) 0 1 (u x) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (hu x hx).1
  refine ⟨u,fun r hr => (hu r hr).1,fun r hr => (hu r hr).2,fun r hr => ?_⟩
  apply ContinuousAt.continuousWithinAt
  apply stability zero_le_one (ha r hr) (hc r hr) (hs r hr) (hu r hr).1
  rw [(hu r hr).2]
  exact (hi r hr).tendsto.congr' (he r hr).symm

/-- Match an explicit boundary solution from a single radius onwards. -/
theorem matching {u v : ℝ → E}
    (h : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K, ∀ t ∈ Icc a b, ‖R t‖ ≤ K)
    (hu : ContinuousOn u (Ioi 0)) (hv : ContinuousOn v (Ioi 0))
    (h₁ : ∀ r > 0, r ∉ S → HasDerivAt u (R r (u r)) r)
    (h₂ : ∀ r > 0, r ∉ S → HasDerivAt v (R r (v r)) r)
    (ha : 0 < a) (he : u a = v a) (hab : a ≤ b) : u b = v b := by
  have hs : Icc a b ⊆ Ioi 0 := fun _ ht => ha.trans_le ht.1
  obtain ⟨K,hK⟩ := h a b ha hab
  apply sub_eq_zero.mp
  apply through (R := R) S hab ((hu.sub hv).mono hs) (sub_eq_zero.mpr he) hK
  intro r hr hn
  rw [Pi.sub_apply,map_sub]
  exact (h₁ r (ha.trans hr.1) hn).sub (h₂ r (ha.trans hr.1) hn)

end Flow

end

end TruthMines.Results.WeylBlackLens

import TruthMines.BoussinesqPlaneBlowup.TwoPointSolution
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Linear initial value problems on a fixed interval

Existence of solutions of `x' = A(t) x + f(t)` on `[0, L]` in a Banach space. Applied to spaces of
continuous functions of a parameter, it gives solutions that depend continuously on the parameter.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TruthMines.BoussinesqPlaneBlowup.Ray

section Linear

/-- A continuous function on `[0, L]` as a continuous map. -/
def onTime {F : Type*} [TopologicalSpace F] {L : ℝ} (f : ℝ → F) (hf : ContinuousOn f (Icc 0 L)) :
    C(Time L, F) := ⟨(Icc 0 L).domRestrict f, hf.domRestrict⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Linear initial value problems have solutions on the whole interval. -/
theorem exists_linear_ode {L : ℝ} (hL : 0 < L) {A : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hA : ContinuousOn A (Icc 0 L)) (hf : ContinuousOn f (Icc 0 L)) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) L, HasDerivWithinAt x (A t (x t) + f t) (Icc 0 L) t := by
  set A' := onTime A hA with hA'
  set V : C(Time L, E) →L[ℝ] C(Time L, E) := (primitive hL).comp (applyTime L A') with hV
  set S : C(Time L, E) →L[ℝ] C(Time L, E) := ContinuousLinearMap.id ℝ C(Time L, E) - V with hS
  have hSa : ∀ h, S h = h - V h := fun h => rfl
  set C : ℝ := ‖A'‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h : C(Time L, E),
      ‖h‖ ≤ (⟨Real.exp (C * L), (Real.exp_pos _).le⟩ : ℝ≥0) *
        ‖(1 - s) • h + s • S h‖ := by
    intro s hs h
    set z : C(Time L, E) := s • V h with hz
    set g : C(Time L, E) := (1 - s) • h + s • S h with hg
    have hh : h = g + z := by
      rw [hg, hz, hSa]
      module
    have hzd : IsTimeDeriv hL z (s • applyTime L A' h) :=
      fun t ht => (isTimeDeriv_primitive hL (applyTime L A' h) t ht).const_smul s
    have hz0 : ‖lift hL z 0‖ ≤ 0 := by
      rw [lift_of_mem hL z ⟨le_rfl, hL.le⟩]
      have : z ⟨0, le_rfl, hL.le⟩ = 0 := by
        simp [hz, hV, primitive_apply]
      rw [this, norm_zero]
    have hzb : ∀ t ∈ Ico (0 : ℝ) L, ‖lift hL (s • applyTime L A' h) t‖ ≤
        C * ‖lift hL z t‖ + C * ‖g‖ := by
      intro t ht
      have ht' : t ∈ Icc 0 L := Ico_subset_Icc_self ht
      rw [lift_of_mem hL _ ht', lift_of_mem hL _ ht']
      set r : Time L := ⟨t, ht'⟩
      have h1 : ‖h r‖ ≤ ‖z r‖ + ‖g‖ := by
        have h2 : h r = g r + z r := by rw [← ContinuousMap.add_apply, ← hh]
        rw [h2, add_comm]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (g.norm_coe_le_norm r))
      calc ‖(s • applyTime L A' h) r‖ = |s| * ‖A' r (h r)‖ := norm_smul _ _
        _ ≤ 1 * (‖A' r‖ * ‖h r‖) := by
          gcongr
          · exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
          · exact (A' r).le_opNorm _
        _ ≤ C * (‖z r‖ + ‖g‖) := by
          rw [one_mul]
          gcongr
          exact (A'.norm_coe_le_norm r).trans (by linarith)
        _ = _ := by ring
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (continuous_lift hL z).continuousOn
      (fun t ht => (hzd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) hz0 hzb
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro r
    have h3 := hgr r r.2
    rw [lift_coe, gronwallBound_of_K_ne_0 hC0.ne'] at h3
    simp only [zero_mul, zero_add, sub_zero, mul_div_cancel_left₀ _ hC0.ne'] at h3
    have h4 : h r = g r + z r := by rw [← ContinuousMap.add_apply, ← hh]
    have h5 : Real.exp (C * r) ≤ Real.exp (C * L) := by
      gcongr; exact r.2.2
    calc ‖h r‖ ≤ ‖g r‖ + ‖z r‖ := by rw [h4]; exact norm_add_le _ _
      _ ≤ ‖g‖ + ‖g‖ * (Real.exp (C * r) - 1) := add_le_add (g.norm_coe_le_norm r) h3
      _ = Real.exp (C * r) * ‖g‖ := by ring
      _ ≤ _ := by
        change _ ≤ Real.exp (C * L) * ‖g‖
        gcongr
  obtain ⟨e, he, -⟩ := exists_equiv_of_segment _ key
  set y : C(Time L, E) := constTime L x₀ + primitive hL (onTime f hf) with hy
  set h := e.symm y with hh
  have h1 : h = constTime L x₀ + primitive hL (onTime f hf) + primitive hL (applyTime L A' h) := by
    have h2 : (e : C(Time L, E) →L[ℝ] C(Time L, E)) h = y := e.apply_symm_apply y
    rw [he] at h2
    have h3 : h - V h = y := by rw [← hSa]; exact h2
    rw [← hy, ← h3, hV]
    simp
  have h4 : IsTimeDeriv hL h (0 + onTime f hf + applyTime L A' h) := by
    have h5 := ((isTimeDeriv_constTime hL x₀).add (isTimeDeriv_primitive hL (onTime f hf))).add
      (isTimeDeriv_primitive hL (applyTime L A' h))
    rwa [← h1] at h5
  refine ⟨lift hL h, ?_, fun t ht => ?_⟩
  · rw [lift_of_mem hL _ ⟨le_rfl, hL.le⟩, h1]
    simp [primitive_apply, constTime]
  · refine (h4 t ht).congr_deriv ?_
    rw [lift_of_mem hL _ ht, lift_of_mem hL _ ht]
    change 0 + f t + A t (h ⟨t, ht⟩) = _
    abel

end Linear

section Param

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

omit [CompactSpace I] in
/-- A jointly continuous function as a curve in the space of functions of the parameter. -/
theorem exists_curry {L : ℝ} (hL : 0 < L) {A : I → ℝ → ℝ}
    (hA : ContinuousOn (fun p : I × ℝ => A p.1 p.2) (univ ×ˢ Icc 0 L)) :
    ∃ a : ℝ → C(I, ℝ), Continuous a ∧ ∀ t ∈ Icc 0 L, ∀ i, a t i = A i t := by
  have h1 : Continuous fun p : ℝ × I => A p.2 (projIcc 0 L hL.le p.1) := by
    have h2 : Continuous fun p : ℝ × I => (p.2, ((projIcc 0 L hL.le p.1 : Icc 0 L) : ℝ)) :=
      continuous_snd.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))
    exact hA.comp_continuous h2 fun p => ⟨mem_univ _, (projIcc 0 L hL.le p.1).2⟩
  refine ⟨ContinuousMap.curry ⟨_, h1⟩, ContinuousMap.continuous _, fun t ht i => ?_⟩
  change A i (projIcc 0 L hL.le t) = A i t
  rw [projIcc_of_mem hL.le ht]

/-- First-order systems with a parameter: the solution is jointly continuous. -/
theorem exists_param_system {L : ℝ} (hL : 0 < L) {A B F : I → ℝ → ℝ}
    (hA : ContinuousOn (fun p : I × ℝ => A p.1 p.2) (univ ×ˢ Icc 0 L))
    (hB : ContinuousOn (fun p : I × ℝ => B p.1 p.2) (univ ×ˢ Icc 0 L))
    (hF : ContinuousOn (fun p : I × ℝ => F p.1 p.2) (univ ×ˢ Icc 0 L)) (x₀ y₀ : ℝ) :
    ∃ u v : I → ℝ → ℝ, ContinuousOn (fun p : I × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 L) ∧
      ContinuousOn (fun p : I × ℝ => v p.1 p.2) (univ ×ˢ Icc 0 L) ∧
      ∀ i, u i 0 = x₀ ∧ v i 0 = y₀ ∧ ∀ t ∈ Icc 0 L,
        HasDerivWithinAt (u i) (B i t * v i t) (Icc 0 L) t ∧
          HasDerivWithinAt (v i) (A i t * u i t + F i t) (Icc 0 L) t := by
  obtain ⟨a, ca, ha⟩ := exists_curry hL hA
  obtain ⟨b, cb, hb⟩ := exists_curry hL hB
  obtain ⟨f, cf, hf⟩ := exists_curry hL hF
  let M : C(I, ℝ) →L[ℝ] C(I, ℝ) →L[ℝ] C(I, ℝ) := ContinuousLinearMap.mul ℝ C(I, ℝ)
  let T : ℝ → (C(I, ℝ) × C(I, ℝ)) →L[ℝ] (C(I, ℝ) × C(I, ℝ)) := fun t =>
    (ContinuousLinearMap.inl ℝ C(I, ℝ) C(I, ℝ)).comp
        ((M (b t)).comp (ContinuousLinearMap.snd ℝ C(I, ℝ) C(I, ℝ))) +
      (ContinuousLinearMap.inr ℝ C(I, ℝ) C(I, ℝ)).comp
        ((M (a t)).comp (ContinuousLinearMap.fst ℝ C(I, ℝ) C(I, ℝ)))
  have cT : Continuous T := by
    have h1 : Continuous fun t => (M (b t)).comp
        (ContinuousLinearMap.snd ℝ C(I, ℝ) C(I, ℝ)) :=
      (M.continuous.comp cb).clm_comp continuous_const
    have h2 : Continuous fun t => (M (a t)).comp
        (ContinuousLinearMap.fst ℝ C(I, ℝ) C(I, ℝ)) :=
      (M.continuous.comp ca).clm_comp continuous_const
    exact (continuous_const.clm_comp h1).add (continuous_const.clm_comp h2)
  obtain ⟨x, hx0, hx⟩ := exists_linear_ode hL cT.continuousOn
    (f := fun t => ((0, f t) : C(I, ℝ) × C(I, ℝ))) (continuous_const.prodMk cf).continuousOn
    ((ContinuousMap.const I x₀, ContinuousMap.const I y₀) : C(I, ℝ) × C(I, ℝ))
  have hxc : ContinuousOn x (Icc 0 L) := fun t ht => (hx t ht).continuousWithinAt
  have hev : ∀ (P : C(I, ℝ) × C(I, ℝ) →L[ℝ] C(I, ℝ)),
      ContinuousOn (fun p : I × ℝ => P (x p.2) p.1) (univ ×ˢ Icc 0 L) := fun P => by
    have h1 : ContinuousOn (fun p : I × ℝ => (P (x p.2), p.1)) (univ ×ˢ Icc 0 L) :=
      (P.continuous.comp_continuousOn (hxc.comp continuousOn_snd fun p hp => hp.2)).prodMk
        continuousOn_fst
    exact (continuous_eval (F := C(I, ℝ)) (X := I) (Y := ℝ)).comp_continuousOn h1
  refine ⟨fun i t => (x t).1 i, fun i t => (x t).2 i, hev (ContinuousLinearMap.fst ℝ _ _),
    hev (ContinuousLinearMap.snd ℝ _ _), fun i => ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩⟩
  · change (x 0).1 i = x₀; rw [hx0]; rfl
  · change (x 0).2 i = y₀; rw [hx0]; rfl
  · have h1 := (((ContinuousMap.evalCLM ℝ i).comp
      (ContinuousLinearMap.fst ℝ C(I, ℝ) C(I, ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht))
    refine h1.congr_deriv ?_
    change (b t i * (x t).2 i + 0) + 0 = _
    rw [hb t ht, add_zero, add_zero]
  · have h1 := (((ContinuousMap.evalCLM ℝ i).comp
      (ContinuousLinearMap.snd ℝ C(I, ℝ) C(I, ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht))
    refine h1.congr_deriv ?_
    change (0 + a t i * (x t).1 i) + f t i = _
    rw [ha t ht, hf t ht, zero_add]

end Param

section SecondOrder

variable {L : ℝ} {m q f : ℝ → ℝ}

/-- Second-order linear initial value problems `(m u')' = q u + f`. -/
theorem exists_second_order (hL : 0 < L) (hm : ContinuousOn m (Icc 0 L))
    (hq : ContinuousOn q (Icc 0 L)) (hf : ContinuousOn f (Icc 0 L)) (hm0 : ∀ t ∈ Icc 0 L, 0 < m t)
    (u₀ u₁ : ℝ) :
    ∃ u u' : ℝ → ℝ, u 0 = u₀ ∧ u' 0 = u₁ ∧ ContinuousOn u' (Icc 0 L) ∧ ∀ t ∈ Icc 0 L,
      HasDerivWithinAt u (u' t) (Icc 0 L) t ∧
        HasDerivWithinAt (fun s => m s * u' s) (q t * u t + f t) (Icc 0 L) t := by
  have lft : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 L) →
      ContinuousOn (fun p : Unit × ℝ => g p.2) (univ ×ˢ Icc 0 L) := fun hg =>
    hg.comp continuousOn_snd fun p hp => hp.2
  obtain ⟨u, v, -, -, h⟩ := exists_param_system (I := Unit) hL (A := fun _ => q)
    (B := fun _ t => (m t)⁻¹) (F := fun _ => f) (lft hq)
    (lft (hm.inv₀ fun t ht => (hm0 t ht).ne')) (lft hf) u₀ (m 0 * u₁)
  obtain ⟨h0, h1, h2⟩ := h ()
  have cv : ContinuousOn (v ()) (Icc 0 L) := fun t ht => (h2 t ht).2.continuousWithinAt
  have e : ∀ t ∈ Icc 0 L, m t * ((m t)⁻¹ * v () t) = v () t := fun t ht => by
    rw [← mul_assoc, mul_inv_cancel₀ (hm0 t ht).ne', one_mul]
  refine ⟨u (), fun t => (m t)⁻¹ * v () t, h0, ?_, (hm.inv₀ fun t ht => (hm0 t ht).ne').mul cv,
    fun t ht => ⟨(h2 t ht).1, (h2 t ht).2.congr e (e t ht)⟩⟩
  change (m 0)⁻¹ * v () 0 = u₁
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (hm0 0 ⟨le_rfl, hL.le⟩).ne', one_mul]

/-- Uniqueness for second-order linear initial value problems. -/
theorem second_order_unique (hm : ContinuousOn m (Icc 0 L))
    (hq : ContinuousOn q (Icc 0 L)) (hm0 : ∀ t ∈ Icc 0 L, 0 < m t)
    {u u' w w' : ℝ → ℝ} (h0 : u 0 = w 0) (h0' : u' 0 = w' 0)
    (hu : ∀ t ∈ Icc 0 L, HasDerivWithinAt u (u' t) (Icc 0 L) t ∧
      HasDerivWithinAt (fun s => m s * u' s) (q t * u t + f t) (Icc 0 L) t)
    (hw : ∀ t ∈ Icc 0 L, HasDerivWithinAt w (w' t) (Icc 0 L) t ∧
      HasDerivWithinAt (fun s => m s * w' s) (q t * w t + f t) (Icc 0 L) t) :
    ∀ t ∈ Icc 0 L, u t = w t ∧ u' t = w' t := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.inv₀ fun t ht => (hm0 t ht).ne')
  set z : ℝ → ℝ × ℝ := fun t => (u t - w t, m t * u' t - m t * w' t) with hz
  have hd : ∀ t ∈ Icc 0 L, HasDerivWithinAt z (u' t - w' t, q t * (u t - w t)) (Icc 0 L) t :=
    fun t ht => by
      have h1 := (hu t ht).1.sub (hw t ht).1
      have h2 : HasDerivWithinAt (fun s => m s * u' s - m s * w' s) (q t * (u t - w t))
          (Icc 0 L) t := ((hu t ht).2.sub (hw t ht).2).congr_deriv (by ring)
      exact h1.prodMk h2
  have hb : ∀ t ∈ Ico 0 L, ‖(u' t - w' t, q t * (u t - w t))‖ ≤ (|C₁| + |C₂|) * ‖z t‖ + 0 := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have h1 : ‖u t - w t‖ ≤ ‖z t‖ := norm_fst_le (z t)
    have h2 : ‖m t * u' t - m t * w' t‖ ≤ ‖z t‖ := norm_snd_le (z t)
    have h3 : u' t - w' t = (m t)⁻¹ * (m t * u' t - m t * w' t) := by
      rw [← mul_sub, ← mul_assoc, inv_mul_cancel₀ (hm0 t ht').ne', one_mul]
    have e1 : ‖u' t - w' t‖ ≤ |C₂| * ‖z t‖ := by
      rw [h3, norm_mul]
      exact mul_le_mul ((hC₂ t ht').trans (le_abs_self _)) h2 (norm_nonneg _) (abs_nonneg _)
    have e2 : ‖q t * (u t - w t)‖ ≤ |C₁| * ‖z t‖ := by
      rw [norm_mul]
      exact mul_le_mul ((hC₁ t ht').trans (le_abs_self _)) h1 (norm_nonneg _) (abs_nonneg _)
    rw [Prod.norm_def, add_zero, add_mul]
    refine max_le (e1.trans ?_) (e2.trans ?_)
    · exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (δ := 0) (by simp [hz, h0, h0']) hb
  intro t ht
  have h1 := hg t ht
  rw [gronwallBound_ε0, zero_mul] at h1
  have h2 : z t = 0 := norm_le_zero_iff.mp h1
  have h3 : u t - w t = 0 := congrArg Prod.fst h2
  have h4 : m t * u' t - m t * w' t = 0 := congrArg Prod.snd h2
  refine ⟨sub_eq_zero.mp h3, ?_⟩
  exact mul_left_cancel₀ (hm0 t ht).ne' (sub_eq_zero.mp h4)

end SecondOrder

end TruthMines.BoussinesqPlaneBlowup.Ray

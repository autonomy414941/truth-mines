module

public import Scratch15.Glue
public import Mathlib.Tactic.FieldSimp

/-! Recover the residue of a prescribed meromorphic logarithmic derivative
as the integer order of any single-valued meromorphic extension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set

namespace Projection.Monodromy

variable {L M Q : ℂ → ℂ} {c z b : ℂ}

theorem Principal.limit (h : Principal Q z b) :
    Tendsto (fun w => (w-z)*Q w) (𝓝[≠] z) (𝓝 b) := by
  obtain ⟨f, hf, he⟩ := h
  have ht : ContinuousAt (fun w => b + (w-z)*f w) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hf.continuousAt)
  have hlim : Tendsto (fun w => b + (w-z)*f w) (𝓝[≠] z) (𝓝 b) := by
    simpa using (ht.continuousWithinAt (s := {z}ᶜ)).tendsto
  refine hlim.congr' ?_
  filter_upwards [he, self_mem_nhdsWithin] with w hw hw'
  have hn : w-z ≠ 0 := sub_ne_zero.mpr hw'
  rw [hw, mul_add, mul_div_cancel₀ _ hn]

theorem Principal.unique {d : ℂ} (h : Principal Q z b) (h' : Principal Q z d) : b = d :=
  tendsto_nhds_unique h.limit h'.limit

theorem order_principal (hm : MeromorphicAt M z) {n : ℤ} (hn : meromorphicOrderAt M z = n) :
    Principal (logDeriv M) z n := by
  obtain ⟨f,hf,hf1,hg⟩ := (meromorphicOrderAt_eq_int_iff hm).mp hn
  refine ⟨logDeriv f, hf.deriv.div hf hf1, ?_⟩
  have h' : M =ᶠ[𝓝[≠] z] (fun w => (w-z)^n*f w) := hg
  filter_upwards [logDeriv_congr_nhdsNE h', self_mem_nhdsWithin,
    hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hf.continuousAt.eventually_ne hf1).filter_mono nhdsWithin_le_nhds] with w he hw hwf hwn
  have hZ : w-z ≠ 0 := sub_ne_zero.mpr hw
  have hd : DifferentiableAt ℂ (fun v => v-z) w := by fun_prop
  rw [he, logDeriv_fun_mul (f:=fun v => (v-z)^n) (g:=f) w (zpow_ne_zero _ hZ)
    hwn (hd.zpow (.inl hZ)) hwf.differentiableAt, logDeriv_fun_zpow hd]
  simp [logDeriv_apply, div_eq_mul_inv]

theorem global_order (hm : Meromorphic M) (hl : AnalyticAt ℂ L c) (hn : L c ≠ 0)
    (he : L =ᶠ[𝓝 c] M) (hq : Meromorphic Q) (hd : logDeriv L =ᶠ[𝓝 c] Q)
    (z : ℂ) : ∃ n : ℤ, meromorphicOrderAt M z = n ∧ Principal Q z n := by
  have h0 : meromorphicOrderAt M c ≠ ⊤ := by
    intro h
    obtain ⟨w, hw, hw', hw''⟩ := ((meromorphicOrderAt_eq_top_iff.mp h).and
      ((he.and (hl.continuousAt.eventually_ne hn)).filter_mono nhdsWithin_le_nhds)).exists
    exact hw'' (hw'.trans hw)
  have hz := (meromorphicOn_univ.mpr hm).meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ c) (mem_univ z) h0
  have hp : Q =ᶠ[𝓝[≠] z] logDeriv M := punctured_agreement
    (meromorphicOn_univ.mpr hq) (meromorphicOn_univ.mpr hm.logDeriv)
    isPreconnected_univ (mem_univ c) (mem_univ z)
    ((hd.symm.trans (logDeriv_congr_nhds he)).filter_mono nhdsWithin_le_nhds)
  cases ho : meromorphicOrderAt M z with
  | top => exact (hz ho).elim
  | coe n =>
    obtain ⟨f, hf, he'⟩ := order_principal (hm z) ho
    exact ⟨n, rfl, f, hf, hp.trans he'⟩

theorem integral_iff (hl : AnalyticAt ℂ L c) (hn : L c ≠ 0)
    (hq : Meromorphic Q) (hd : logDeriv L =ᶠ[𝓝 c] Q) :
    IntegralParts Q ↔ ∃ M, Meromorphic M ∧ L =ᶠ[𝓝 c] M := by
  constructor
  · intro h
    obtain ⟨F,hF,hL⟩ := h.integrate hl hn hd
    exact ⟨F, meromorphicOn_univ.mp hF.meromorphicOn, hL⟩
  · rintro ⟨F,hF,hL⟩ z
    obtain ⟨n,_,hp⟩ := global_order hF hl hn hL hq hd z
    exact ⟨n, hp⟩

end Projection.Monodromy

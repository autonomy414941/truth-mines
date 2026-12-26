module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseMoment

/-!
# Germs of fields with stationary background and prescribed response
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-- Killing weight of the background, on a neighborhood of the orbit. -/
def Stationary (κ : ℝ) (o : Vec4) (d : ℝ) (F : Family) (f : Vec4 → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT, F 0 (boost κ t z) = Real.exp (d*t) * f z

/-- The frequency shift μ is shared by the entire linearized system.
The weight d is additive under tensor products. -/
structure Pair (κ μ : ℝ) (o : Vec4) (n : ℕ) (d : ℝ) (F : Family)
    (f u : Vec4 → ℝ) : Prop where
  reg : Regular κ o n F
  base : Stationary κ o d F f
  signal : moment κ (d+μ) F =ᶠ[𝓝 o] u

variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma Regular.lower (h : Regular κ o n F) (hm : m ≤ n) : Regular κ o m F :=
  fun t ht => (h t ht).of_le (by norm_cast; omega)

lemma Stationary.at_zero (h : Stationary κ o d F f) : F 0 =ᶠ[𝓝 o] f := by
  filter_upwards [h] with z hz
  simpa using hz 0 (by norm_num [spanT,uIcc])

namespace Pair

lemma reindex (h : Pair κ μ o n d F f u) (he : d = e) : Pair κ μ o n e F f u :=
  he ▸ h

lemma lower (h : Pair κ μ o n d F f u) (hm : m ≤ n) : Pair κ μ o m d F f u :=
  ⟨h.reg.lower hm,h.base,h.signal⟩

lemma congr (h : Pair κ μ o n d F f u) (hf : f =ᶠ[𝓝 o] g) (hu : u =ᶠ[𝓝 o] v) :
    Pair κ μ o n d F g v := by
  refine ⟨h.reg,?_,h.signal.trans hu⟩
  filter_upwards [h.base,hf] with z hz he
  exact fun t ht => by rw [hz t ht,he]

lemma response (h : Pair κ μ o n d F f u) (hu : ∀ z, u z = v z) :
    Pair κ μ o n d F f v :=
  h.congr .rfl (Eventually.of_forall hu)

lemma deriv (h : Pair κ μ o (n+1) d F f u) (i : Fin 4) :
    Pair κ μ o n (d + rate κ i) (pd i F) (pderiv4 i f) (pderiv4 i u) := by
  refine ⟨fun t ht => pd_smooth i (by simpa using h.reg t ht),?_,?_⟩
  · filter_upwards [h.reg.near,eventually_eventually_nhds.mpr h.base] with z hr hb
    intro t ht
    have he : (fun w => F 0 (boost κ t w)) =ᶠ[𝓝 z] fun w => Real.exp (d*t) * f w :=
      hb.mono fun _ hw => hw t ht
    have hd : DifferentiableAt ℝ (F 0) (boost κ t z) :=
      (hr.diff ht).comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
    have h0 : DifferentiableAt ℝ (F 0) z := by
      have h0 : (0 : ℝ) ∈ spanT := by norm_num [spanT,uIcc]
      simpa only [boost_zero] using (show DifferentiableAt ℝ (F 0) (boost κ 0 z)
        from (hr.diff h0).comp _ ((differentiableAt_const _).prodMk differentiableAt_id))
    have hdf := h0.congr_of_eventuallyEq (Stationary.at_zero hb).symm
    have he' := congrArg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 i)) he.fderiv_eq
    change pderiv4 i (fun w => F 0 (boost κ t w)) z =
      pderiv4 i (fun w => Real.exp (d*t) * f w) z at he'
    rw [partial_boost _ _ _ _ hd,pderiv4_const_mul hdf] at he'
    apply mul_left_cancel₀ (Real.exp_pos (-rate κ i*t)).ne'
    change Real.exp _ * pderiv4 i (F 0) (boost κ t z) = _
    rw [he',← mul_assoc,← Real.exp_add,show -rate κ i*t + (d+rate κ i)*t = d*t by ring]
  · filter_upwards [h.reg.near,eventually_eventually_nhds.mpr h.signal] with z hr hs
    change moment κ (d+μ) F =ᶠ[𝓝 z] u at hs
    rw [show d+rate κ i+μ = d+μ+rate κ i by ring,← moment_pd _ _ hr]
    exact congrArg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 i)) hs.fderiv_eq

end Pair


end TruthMines.SubextremalKerrHorizonGluing.Pulse

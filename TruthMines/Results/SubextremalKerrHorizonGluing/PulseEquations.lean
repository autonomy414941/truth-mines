module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseDivision
public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingOrbit

/-!
# Variation identities on the characteristic face
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

def Along (κ : ℝ) (o : Vec4) (F G : Family) : Prop :=
  ∀ᶠ z in 𝓝 o, z 0 = 0 → ∀ t ∈ spanT, ∀ᶠ x in 𝓝 (0 : ℝ),
    F x (boost κ t z) = G x (boost κ t z)

def Closed (κ : ℝ) (o : Vec4) (F : Family) : Prop :=
  ∀ᶠ z in 𝓝 o, z 0 = 0 → variation F (boost κ (-(1/4)) z) = 0 ∧
    variation F (boost κ (1/4) z) = 0

def Projected (κ : ℝ) (o : Vec4) (F : Family) : Prop :=
  ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT, ∀ᶠ x in 𝓝 (0 : ℝ),
    F x (boost κ t z) = F x (projH4 (boost κ t z))

lemma Along.of_strip (h : Center o)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), ∀ w ∈ cylH4 (1/2) (3/2), w 0 = 0 → F x w = G x w) :
    Along κ o F G := by
  filter_upwards [h.near] with z hz h₀ t ht
  exact he.mono fun _ hx => hx _ (orbit_mem κ hz.1 ht) (by simp [boost_apply,h₀])

lemma Regular.same (h : Regular κ o n F) (k : Regular κ o m G) (he : Along κ o F G)
    (a : ℝ) : ∀ᶠ z in 𝓝 o, z 0 = 0 → moment κ a F z = moment κ a G z := by
  filter_upwards [h.near,k.near,he] with z hf hg hfg h₀
  unfold moment
  apply intervalIntegral.integral_congr
  intro t ht
  unfold trace
  have hd := (variation_spec (hg.diff ht)).congr_of_eventuallyEq
    (show (fun x => F x (boost κ t z)) =ᶠ[𝓝 (0:ℝ)] fun x => G x (boost κ t z) from hfg h₀ t ht)
  rw [(variation_spec (hf.diff ht)).unique hd]

lemma Pair.identify (h : Pair κ μ o n d F f u) (k : Pair κ μ o m d G g v)
    (he : Along κ o F G) : ∀ᶠ z in 𝓝 o, z 0 = 0 → u z = v z := by
  filter_upwards [h.signal,k.signal,h.reg.same k.reg he (d+μ)] with z hu hv hz h₀
  exact hu.symm.trans ((hz h₀).trans hv)

lemma Pair.extend (h : Pair κ μ o n d F f u) (h₀ : o 0 = 0) (hp : Projected κ o F)
    (hv : ∀ᶠ z in 𝓝 o, z 0 = 0 → u z = v z) :
    Pair κ μ o n d F f (fun z => v (projH4 z)) := by
  have hc : Tendsto projH4 (𝓝 o) (𝓝 o) := by
    have ht : Tendsto projH4 (𝓝 o) (𝓝 (projH4 o)) := projH4CLM.continuous.continuousAt
    rwa [projH4_eq_self h₀] at ht
  refine ⟨h.reg,h.base,?_⟩
  filter_upwards [hp,h.reg.near,hc.eventually h.reg.near,hc.eventually hv,hc.eventually h.signal]
    with z he hf hg hz hs
  rw [← hz (projH4_zero z),← hs,moment,moment]
  apply intervalIntegral.integral_congr
  intro t ht
  have he' : (fun x => F x (boost κ t z)) =ᶠ[𝓝 (0:ℝ)] fun x => F x (boost κ t (projH4 z)) := by
    rw [← boost_proj]
    exact he t ht
  unfold trace
  rw [(variation_spec (hf.diff ht)).unique ((variation_spec (hg.diff ht)).congr_of_eventuallyEq he')]

lemma Pair.transport (h : Pair κ μ o (n+1) d F f u) (k : Pair κ μ o m d G g v)
    (he : Along κ o (pd 1 F) G) (hc : Closed κ o F) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 → (d+μ) * u z = v z := by
  have hp := (h.deriv 1).reindex (e := d) (by simp [rate])
  filter_upwards [h.reg.near,h.signal,hc,hp.reg.same k.reg he (d+μ),k.signal]
    with z hr hu hz hq hv h₀
  rw [← hu,← hv,← hq h₀,bulk (d+μ) hr h₀ (hz h₀).1 (hz h₀).2]

lemma Pair.extract (h : Pair κ μ o (n+1) d F f u) (k : Pair κ μ o m d G g v)
    (he : Along κ o (pd 1 F) G) (hr : d+μ = 0) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 → variation F (boost κ (1/4) z) =
      variation F (boost κ (-(1/4)) z) + v z := by
  have hp := (h.deriv 1).reindex (e := d) (by simp [rate])
  filter_upwards [h.reg.near,hp.reg.same k.reg he 0,k.signal] with z hz hq hv h₀
  rw [hr] at hv
  rw [terminal hz h₀,hq h₀,hv]


end TruthMines.SubextremalKerrHorizonGluing.Pulse

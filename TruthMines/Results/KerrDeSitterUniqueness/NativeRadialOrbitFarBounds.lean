/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitWeightedCoarea
import Mathlib.Tactic

/-! # Truncated far-field angular potentials

Restricting to the complement of the lifted ball only improves cap
growth. The lower distance can therefore be replaced by the maximum
of the actual meridional distance and the truncation radius. This
is the far-field part of the elementary angular kernel estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem inverse_kernel_far_bound {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[SFinite μ](D:Ω→ℝ)(hDm:Measurable D)
    {d τ C:ℝ}(hτ:0<τ)(hC:0≤C)(m k:ℕ)(hk:0<k)
    (hD:∀ᵐ z ∂μ,d≤D z)
    (hcap:∀t>0,μ {z|D z<t}≤ENNReal.ofReal (C*t^m)):
    (∫⁻ z in {z|τ≤D z},ENNReal.ofReal ((D z^(m+k))⁻¹) ∂μ)≤
      ENNReal.ofReal (C*(1+((m+k:ℕ):ℝ)/k)*((max d τ)^k)⁻¹):=by
  let ν:=μ.restrict {z|τ≤D z}
  let e:=max d τ
  have he:0<e:=hτ.trans_le (le_max_right _ _)
  have hsep:∀ᵐ z ∂ν,e≤D z:=by
    filter_upwards [hD.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (measurableSet_le measurable_const hDm)] with z hz hτz
    exact max_le hz hτz
  let Q:=fun z=>max e (D z)
  have hQm:Measurable Q:=measurable_const.max hDm
  have hEQ:Q=ᵐ[ν] D:=by filter_upwards [hsep] with z hz;exact max_eq_right hz
  have hg(t:ℝ)(ht:0<t):ν {z|Q z<t}≤ENNReal.ofReal (C*t^m):=
    ((Measure.restrict_le_self _).trans (measure_mono (show {z|Q z<t}⊆{z|D z<t} by
      intro z hz; exact (le_max_right e (D z)).trans_lt hz))).trans (hcap t ht)
  have hbound(s:ℝ)(hs:e≤s):
      (∫⁻ z in {z|Q z<s},ENNReal.ofReal ((Q z^(m+k))⁻¹) ∂ν)≤
        ENNReal.ofReal (C*(1+((m+k:ℕ):ℝ)/k)*(e^k)⁻¹):=
    inverse_kernel_positive_power_bound ν Q hQm he hs hC m k hk (fun _=>le_max_left _ _) hg
  let S:=fun n:ℕ=>{z|Q z<e+(n:ℝ)+1}
  have hmono:Monotone S:=by
    intro n N hn z hz
    have hcast:(n:ℝ)≤N:=by exact_mod_cast hn
    change Q z<e+(n:ℝ)+1 at hz
    change Q z<e+(N:ℝ)+1
    exact hz.trans_le (by linarith)
  have hm(n:ℕ):MeasurableSet (S n):=measurableSet_lt hQm measurable_const
  let f:=fun z=>ENNReal.ofReal ((Q z^(m+k))⁻¹)
  let g:=fun n=>(S n).indicator f
  have hfm:Measurable f:=(hQm.pow_const _).inv.ennreal_ofReal
  have hgmono:Monotone g:=by
    intro n N hn z
    unfold g
    by_cases hz:z∈S n
    · rw [indicator_of_mem hz,indicator_of_mem (hmono hn hz)]
    · rw [indicator_of_notMem hz];exact bot_le
  have hfg(z:Ω):f z=⨆n,g n z:=by
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (Q z-e)
      have hz:z∈S n:=by change Q z<e+(n:ℝ)+1;linarith
      exact (le_of_eq (indicator_of_mem hz f).symm).trans (le_iSup (fun N=>g N z) n)
    · apply iSup_le
      intro n
      exact indicator_le_self' (fun _ _=>bot_le) _
  change (∫⁻ z,ENNReal.ofReal ((D z^(m+k))⁻¹) ∂ν)≤_
  have H:∀ᵐ z ∂ν,ENNReal.ofReal ((D z^(m+k))⁻¹)=ENNReal.ofReal ((Q z^(m+k))⁻¹):=by
    filter_upwards [hEQ] with z hz;rw [hz]
  rw [lintegral_congr_ae H]
  change (∫⁻ z,f z ∂ν)≤_
  simp_rw [hfg]
  rw [lintegral_iSup (fun n=>hfm.indicator (hm n)) hgmono]
  apply iSup_le
  intro n
  rw [lintegral_indicator (hm n)]
  exact hbound _ (by linarith [Nat.cast_nonneg (α:=ℝ) n])

/-- Far-field bound for the actual product orbit; the geometric cap
powers are those of the actual surface or signed measures. -/
theorem product_orbit_far_kernel {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    [SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν]
    (a:A)(b:B)(m n k:ℕ)(hk:0<k){C D d τ:ℝ}(hC:0≤C)(hD:0≤D)(hτ:0<τ)
    (hμ:∀s>0,μ {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀s>0,ν {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n))
    (hsep:∀ᵐ z ∂μ.prod ν,d≤orbitProductDistance a b z):
    (∫⁻ z in {z|τ≤orbitProductDistance a b z},
      ENNReal.ofReal ((orbitProductDistance a b z^(m+n+k))⁻¹) ∂μ.prod ν)≤
      ENNReal.ofReal ((C*D)*(1+((m+n+k:ℕ):ℝ)/k)*((max d τ)^k)⁻¹):=
  inverse_kernel_far_bound (μ.prod ν) (orbitProductDistance a b)
    (orbitProductDistance_continuous a b).measurable hτ (mul_nonneg hC hD)
    (m+n) k hk hsep (product_orbit_growth μ ν a b m n hC hD hμ hν)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

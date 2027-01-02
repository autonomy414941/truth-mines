/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitCoarea
import Mathlib.Tactic

/-! # Unweighted two-coordinate majorants for actual radial potentials

The angular cap estimate is combined with the exact coarea formula.
The coincident orbit is retained as an infinite pointwise majorant;
it is a null singleton in the subsequent flat two-coordinate integral.
No weighted singular-integral theorem is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def meridionalDistance (a b r t:ℝ):ℝ:=Real.sqrt ((a-r)^2+(b-t)^2)

theorem meridionalDistance_nonneg (a b r t:ℝ):0≤meridionalDistance a b r t:=Real.sqrt_nonneg _

/-- A radial projection (or a signed one-dimensional coordinate) is
a contraction, so meridional distance is a lower bound on distance
in the lifted Euclidean product. -/
theorem meridionalDistance_le {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    (u:A→ℝ)(v:B→ℝ)(a:A)(b:B)(z:A×B)
    (hu:|u a-u z.1|≤‖a-z.1‖)(hv:|v b-v z.2|≤‖b-z.2‖):
    meridionalDistance (u a) (v b) (u z.1) (v z.2)≤orbitProductDistance a b z:=by
  unfold meridionalDistance orbitProductDistance
  apply Real.sqrt_le_sqrt
  have h1:=pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h2:=pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h1 h2
  exact add_le_add h1 h2

/-- The actual radius maps on the two measured orbits yield a constant
separation bound almost everywhere. -/
theorem product_orbit_ae_separation {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    [SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν]
    (u:A→ℝ)(v:B→ℝ)(hum:Measurable u)(hvm:Measurable v)
    (a:A)(b:B)(r t:ℝ)
    (hu:∀x,|u a-u x|≤‖a-x‖)(hv:∀y,|v b-v y|≤‖b-y‖)
    (hur:∀ᵐ x ∂μ,u x=r)(hvt:∀ᵐ y ∂ν,v y=t):
    ∀ᵐ z ∂μ.prod ν,meridionalDistance (u a) (v b) r t≤orbitProductDistance a b z:=by
  have H:(∀ᵐ z ∂μ.prod ν,u z.1=r ∧ v z.2=t):=by
    have hm:MeasurableSet {z:A×B | u z.1=r ∧ v z.2=t}:=
      (measurableSet_eq_fun (hum.comp measurable_fst) (measurable_const : Measurable (fun _ : A×B=>r))).inter
      (measurableSet_eq_fun (hvm.comp measurable_snd) (measurable_const : Measurable (fun _ : A×B=>t)))
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [hur] with x hx
    filter_upwards [hvt] with y hy
    exact ⟨hx,hy⟩
  filter_upwards [H] with z hz
  rw [←hz.1,←hz.2]
  exact meridionalDistance_le u v a b z (hu _) (hv _)

/-- Critical logarithm and positive inverse powers. A possible coincident
meridional radius is assigned the extended value infinity, not a false
pointwise bound at that orbit. -/
def orbitPotentialMajorant (m k:ℕ)(C R d:ℝ):ℝ≥0∞:=
  if R≤d then 0 else if d=0 then ⊤ else
    if k=0 then ENNReal.ofReal (C*(1+(m:ℝ)*Real.log (R/d))) else
      ENNReal.ofReal (C*(1+((m+k:ℕ):ℝ)/k)*(d^k)⁻¹)

theorem orbitPotentialMajorant_measurable (m k:ℕ)(C R:ℝ):
    Measurable (orbitPotentialMajorant m k C R):=by
  unfold orbitPotentialMajorant
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  split_ifs <;> fun_prop

theorem product_orbit_kernel_majorant {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    [SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν]
    (a:A)(b:B)(m n k:ℕ){C D d R:ℝ}(hC:0≤C)(hD:0≤D)(hd:0≤d)
    (hμ:∀s>0,μ {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀s>0,ν {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n))
    (hsep:∀ᵐ z ∂μ.prod ν,d≤orbitProductDistance a b z):
    (∫⁻ z in {z|orbitProductDistance a b z<R},
      ENNReal.ofReal ((orbitProductDistance a b z^(m+n+k))⁻¹) ∂μ.prod ν)≤
      orbitPotentialMajorant (m+n) k (C*D) R d:=by
  by_cases hR:R≤d
  · unfold orbitPotentialMajorant
    rw [ite_eq_left hR]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (measurableSet_lt
      (orbitProductDistance_continuous a b).measurable measurable_const),
      hsep.filter_mono (ae_mono Measure.restrict_le_self)] with z hz hdx
    exfalso
    exact (not_lt_of_ge (hR.trans hdx)) hz
  have hds:d<R:=lt_of_not_ge hR
  by_cases hd0:d=0
  · rw [orbitPotentialMajorant,ite_eq_right hR,ite_eq_left hd0]
    exact le_top
  have hdp:0<d:=lt_of_le_of_ne hd (Ne.symm hd0)
  by_cases hk:k=0
  · subst k
    simpa [orbitPotentialMajorant,hR,hd0] using
      product_orbit_critical_kernel μ ν a b m n hC hD hdp hds.le hμ hν hsep
  · simpa [orbitPotentialMajorant,hR,hd0,hk] using
      product_orbit_power_kernel μ ν a b m n k (Nat.pos_of_ne_zero hk) hC hD hdp hds.le hμ hν hsep

/-- Incorporate any nonnegative measurable two-coordinate source,
constant along the angular orbit almost everywhere. -/
theorem product_orbit_source_majorant {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    [SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν]
    (u:A→ℝ)(v:B→ℝ)(hum:Measurable u)(hvm:Measurable v)
    (a:A)(b:B)(r t:ℝ)
    (hu:∀x,|u a-u x|≤‖a-x‖)(hv:∀y,|v b-v y|≤‖b-y‖)
    (hur:∀ᵐ x ∂μ,u x=r)(hvt:∀ᵐ y ∂ν,v y=t)
    (m n k:ℕ){C D R:ℝ}(hC:0≤C)(hD:0≤D)
    (hμ:∀s>0,μ {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀s>0,ν {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n))
    (f:ℝ×ℝ→ℝ≥0∞):
    (∫⁻ z in {z|orbitProductDistance a b z<R},
      ENNReal.ofReal ((orbitProductDistance a b z^(m+n+k))⁻¹)*f (u z.1,v z.2) ∂μ.prod ν)≤
      orbitPotentialMajorant (m+n) k (C*D) R (meridionalDistance (u a) (v b) r t)*f (r,t):=by
  let P:=orbitProductDistance a b
  let E:Set (A×B):={z|P z<R}
  have H:(∀ᵐ z ∂μ.prod ν,u z.1=r ∧ v z.2=t):=by
    have hm:MeasurableSet {z:A×B | u z.1=r ∧ v z.2=t}:=
      (measurableSet_eq_fun (hum.comp measurable_fst) (measurable_const : Measurable (fun _ : A×B=>r))).inter
      (measurableSet_eq_fun (hvm.comp measurable_snd) (measurable_const : Measurable (fun _ : A×B=>t)))
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [hur] with x hx
    filter_upwards [hvt] with y hy
    exact ⟨hx,hy⟩
  have K:∀ᵐ z ∂(μ.prod ν).restrict E,
      ENNReal.ofReal ((P z^(m+n+k))⁻¹)*f (u z.1,v z.2)=
      ENNReal.ofReal ((P z^(m+n+k))⁻¹)*f (r,t):=by
    filter_upwards [H.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    rw [hz.1,hz.2]
  have hPm:Measurable (fun z=>ENNReal.ofReal ((P z^(m+n+k))⁻¹)):=by
    exact (Measurable.inv (Measurable.pow_const (orbitProductDistance_continuous a b).measurable _)).ennreal_ofReal
  change (∫⁻ z in E,ENNReal.ofReal ((P z^(m+n+k))⁻¹)*f (u z.1,v z.2) ∂μ.prod ν)≤_
  rw [lintegral_congr_ae K,lintegral_mul_const _ hPm]
  gcongr
  exact product_orbit_kernel_majorant μ ν a b m n k hC hD
    (meridionalDistance_nonneg _ _ _ _) hμ hν
    (product_orbit_ae_separation μ ν u v hum hvm a b r t hu hv hur hvt)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

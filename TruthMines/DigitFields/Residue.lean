module

public import TruthMines.DigitFields.Growth
public import TruthMines.Core.RingTheory.Valuation.Specialization

/-!
# Subexponential classes and their residue field

The first quotient only discards errors negligible to every order.
The second one discards all errors with strictly negative rate.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open IsLocalRing
variable [Sampling] {x : Limit} {u : ℝ}

theorem exists_level (h : x ≠ 0) : ∃ u, Level u x := by
  obtain ⟨f,rfl⟩ := samplingScale.residue_surjective ℝ x
  have hn := mt (samplingScale.residue_eq_zero ℝ f).mpr h
  obtain ⟨a,_,ha⟩ := samplingScale.not_tiny_iff.mp hn
  obtain ⟨b,_,hb⟩ := samplingScale.mild_iff.mp
    (show samplingScale.Mild f.val from f.property)
  let t (n : ℕ) := log ‖f.val n‖ / n
  have he := samplingScale.ne_zero_of_not_tiny hn
  have hh : ∀ᶠ n in along, t n ∈ Set.Icc (-a) b := by
    filter_upwards [ha,hb,he,scale_tendsto.eventually (eventually_gt_atTop 0)]
      with n h₁ h₂ h₃ h₄
    exact ⟨(le_div_iff₀ h₄).mpr ((le_log_iff_exp_le (norm_pos_iff.mpr h₃)).mpr h₁),
      (div_le_iff₀ h₄).mpr ((log_le_iff_le_exp (norm_pos_iff.mpr h₃)).mpr h₂)⟩
  obtain ⟨u,_,hu⟩ := isCompact_Icc.ultrafilter_le_nhds (Sampling.filter.map t)
    (s := Set.Icc (-a) b) (by rw [Ultrafilter.coe_map,le_principal_iff]; exact hh)
  rw [Ultrafilter.coe_map] at hu
  exact ⟨u,level_of_lim he hu⟩

theorem level_value {f : ℕ → ℚ} (hf : Moderate f) (hn : atScale f ≠ 0) :
    Level (rate realPlace f) (value f) := by
  obtain ⟨u,hu⟩ := exists_level (mt (value_eq_zero hf).mp hn)
  have he (r : ℝ) : Small r (value f) ↔ rate realPlace f < r := by
    rw [value_small hf]
    exact ⟨fun h => h.2 hn,fun h => ⟨hf,fun _ => h⟩⟩
  have h : u = rate realPlace f := le_antisymm
    (le_of_not_gt fun h => hu.not_small ((he _).mpr h))
    (le_of_not_gt fun h => lt_irrefl _ ((he _).mp (hu.upper _ h)))
  exact h ▸ hu

theorem level_zero_iff (hx : x ≠ 0) :
    Level 0 x ↔ AtMost 0 x ∧ AtMost 0 x⁻¹ :=
  ⟨fun h => ⟨h.upper,by simpa using h.lower⟩,fun h => ⟨hx,h.1,by simpa using h.2⟩⟩

def finiteRing : ValuationSubring Limit where
  carrier := {x | AtMost 0 x}
  zero_mem' := fun r _ => Small.zero r
  one_mem' := level_one.upper
  add_mem' hx hy := fun _ h => (hx _ h).add (hy _ h)
  neg_mem' hx := fun _ h => (hx _ h).neg
  mul_mem' hx hy := by simpa using AtMost.mul hx hy
  mem_or_inv_mem' x := by
    obtain rfl|hne := eq_or_ne x 0
    · exact .inl fun r _ => Small.zero r
    obtain ⟨u,h⟩ := exists_level hne
    rcases le_total u 0 with hu|hu
    · exact .inl fun _ h' => h.upper _ (hu.trans_lt h')
    · exact .inr fun _ h' => h.lower _ ((neg_nonpos.mpr hu).trans_lt h')

abbrev Leading := ResidueField finiteRing
abbrev reduce := residue finiteRing

theorem mem_finiteRing : x ∈ finiteRing ↔ AtMost 0 x := Iff.rfl

theorem Level.unit (hx : Level 0 x) : x ∈ finiteRing ∧ x⁻¹ ∈ finiteRing :=
  (level_zero_iff hx.ne).mp hx

theorem reduce_ne {x : finiteRing} : reduce x ≠ 0 ↔ Level 0 x.val := by
  rw [ne_eq,reduce,residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or,not_or,not_not]
  exact ⟨fun h => (level_zero_iff h.1).mpr ⟨x.2,h.2⟩,fun h => ⟨h.ne,h.unit.2⟩⟩

theorem reduce_zero {x : finiteRing} : reduce x = 0 ↔ Small 0 x.val := by
  refine ⟨fun h => ?_,fun h => by_contra fun hn => (reduce_ne.mp hn).not_small h⟩
  by_contra hs
  have hn : x.val ≠ 0 := fun h => hs (h.symm ▸ Small.zero _)
  obtain ⟨u,hu⟩ := exists_level hn
  have he : u = 0 := le_antisymm
    (le_of_not_gt fun ht => hu.not_small ((mem_finiteRing.mp x.2) _ ht))
    (le_of_not_gt fun ht => hs (hu.upper _ ht))
  exact reduce_ne.mpr (he ▸ hu) h

end TruthMines.DigitFields

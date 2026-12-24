module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.RootControl

/-!
# Splitting a contact, in the unnormalized reflection coordinate
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

theorem mirror_opens {a : ℂ} (ha : a ≠ 0) {R S : ℂ × ℂ → ℂ} {j m : ℂ → ℂ}
    (e : OldChart R S) (n : Normalizer a R S j m) :
    ∀ᶠ r : ℂ in 𝓝[≠] 0, ∀ {P Q c}, Variation P Q c r → Opens c a R m P Q := by
  obtain ⟨f,g,u,he⟩ := mirror_units ha e n
  obtain ⟨H,hH⟩ := scalar_lift u.analytic
  have ht : Tendsto (fun r : ℂ => r • Z) (𝓝 0) (𝓝 0) := by
    simpa using! (continuousAt_id (x:=(0:ℂ))).tendsto.smul (tendsto_const_nhds (x:=Z))
  have hv := ht.eventually (eventually_eventually_nhds.mpr
    (shrink_disk (he.and u.multiplier.eventually_analyticAt)))
  filter_upwards [self_mem_nhdsWithin,hH.filter_mono nhdsWithin_le_nhds,
    hv.filter_mono nhdsWithin_le_nhds] with r hr hH' hv' P Q c h
  change r ≠ 0 at hr
  have hp : Tendsto P (𝓝 0) (𝓝 (r • Z)) := by
    simpa only [h.initP] using h.hP.continuousAt.tendsto
  obtain ⟨x,hx,ho⟩ := h.mirror_separation hH' hr u.nonzero
  refine ⟨_,ho,?_⟩
  filter_upwards [prepared_splits hx,hp.eventually hH'.2,hp.eventually hv'] with b hb hH'' hb' hn
  have hb'' := hb hn
  let v := fun z => g (extend (P b).val z) * r^2
  refine (equivalent_mul (u:=v) (fun z hz =>
    (((hb' z).2).comp (at_disk _ hz)).mul analyticAt_const)
    (fun z _ => mul_ne_zero (hb' z).1.1 (pow_ne_zero _ hr)) ?_).branches hb''
  intro z _
  rw [branchEquation,(hb' z).1.2]
  change _ = g (extend (P b).val z) * r^2 *
    ((r^2)⁻¹ * (extend (P b).val z*extend (P b).val z +
      (H (P b)).val (clip z)*extend (Q b).val z))
  rw [hH'',mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hr),pow_two]
  rfl

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist

module

public import TruthMines.Core.Geometry.Hodge.Pure.Tate

/-!
# Canonical projectors for Hodge coniveau

The polarizable pure rational Hodge category is semisimple. Its coniveau
filtration therefore has canonical projectors: the sum of some whole
isotypic components has a unique complement as a Hodge substructure.
We prove this without classifying the simple objects. Strictness kills
the difference between the two maps in the naturality square. As a
consequence, intersection with a coniveau step distributes over
arbitrary sums of sub-Hodge structures, including overlapping sums.

These are rational Hodge projectors. No assertion about algebraic cycles
inducing them is part of the statement.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open LinearMap

namespace TruthMines.Core.Geometry.Hodge

namespace PureHodge

variable {V U T : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable [AddCommGroup T] [Module ℚ T]
variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] [FiniteDimensional ℚ T] {w : ℤ}
variable {H : PureHodge V w} {K : PureHodge U w} {L : PureHodge T w}


variable {f g : V →ₗ[ℚ] U} {d : ℤ}

theorem IsMorphism.comp {u : U →ₗ[ℚ] T} (hu : K.IsMorphism L u)
    (hf : H.IsMorphism K f) : H.IsMorphism L (u ∘ₗ f) := by
  intro p z
  rw [baseChange_comp, comp_apply, comp_apply, hf, hu]

theorem IsMorphism.sub (hf : H.IsMorphism K f) (hg : H.IsMorphism K g) :
    H.IsMorphism K (f - g) := by
  intro p z
  rw [baseChange_sub, sub_apply, sub_apply, hf, hg, map_sub]

theorem isMorphism_id (H : PureHodge V w) : H.IsMorphism H LinearMap.id := by
  intro p z
  rw [baseChange_id, id_apply, id_apply]

/-- A projection along a Hodge complement preserves the Hodge decomposition. -/
theorem IsSub.projection {W W' : Submodule ℚ V} (hW : H.IsSub W) (hW' : H.IsSub W')
    (hc : IsCompl W W') : H.IsMorphism H (W.projection W' hc) := by
  let p := W.projection W' hc
  have hr : p.range = W := Submodule.range_projection hc
  have hk : p.ker = W' := Submodule.ker_projection hc
  have hi : p ∘ₗ p = p := by
    apply LinearMap.ext
    intro x
    have hx : p x ∈ W := hr ▸ mem_range_self p x
    exact Submodule.projection_apply_of_mem_left hc hx
  have hi' (z : ℂ ⊗[ℚ] V) : p.baseChange ℂ (p.baseChange ℂ z) = p.baseChange ℂ z := by
    rw [← comp_apply, ← baseChange_comp, hi]
  intro i z
  change p.baseChange ℂ _ = H.proj i (p.baseChange ℂ _)
  have hz : z - p.baseChange ℂ z ∈ W'.baseChange ℂ := by
    rw [← hk, complexification_ker, mem_ker, map_sub, hi', sub_self]
  have hleft := hW' i _ hz
  rw [← hk, complexification_ker, mem_ker, map_sub, map_sub, sub_eq_zero] at hleft
  rw [hleft]
  have hp : p.baseChange ℂ z ∈ W.baseChange ℂ := by
    rw [← hr, complexification_range]
    exact mem_range_self _ _
  have hm := hW i _ hp
  rw [← hr, complexification_range] at hm
  obtain ⟨x, he⟩ := hm
  rw [← he, hi']

/-- A morphism into the specified step vanishing on that step is zero. -/
theorem IsMorphism.eq_zero_of_range_le (hf : H.IsMorphism K f) (hH : H.Polarizable)
    (hr : f.range ≤ K.coniveau d) (hk : H.coniveau d ≤ f.ker) : f = 0 := by
  apply LinearMap.ext
  intro x
  have hx : f x ∈ (H.coniveau d).map f := by
    rw [hf.map_coniveau hH, inf_eq_left.mpr hr]
    exact mem_range_self _ _
  obtain ⟨z, hz, he⟩ := hx
  exact he.symm.trans (mem_ker.mp (hk hz))

/-- A rational Hodge endomorphism projecting to the largest rational
sub-Hodge structure in the band of Hodge coniveau at least d. -/
structure IsConiveauProjection (H : PureHodge V w) (d : ℤ) (p : V →ₗ[ℚ] V) : Prop where
  morphism : H.IsMorphism H p
  mem : ∀ x, p x ∈ H.coniveau d
  fix : ∀ ⦃x⦄, x ∈ H.coniveau d → p x = x

theorem Polarizable.exists_coniveauProjection (hH : H.Polarizable) (d : ℤ) :
    ∃ p, H.IsConiveauProjection d p := by
  obtain ⟨W, hW, hc⟩ := hH.exists_isCompl (H.isSub_coniveau d)
  refine ⟨_, (H.isSub_coniveau d).projection hW hc, ?_, ?_⟩
  · intro x
    have h := mem_range_self ((H.coniveau d).projection W hc) x
    rwa [Submodule.range_projection] at h
  · intro x hx
    exact Submodule.projection_apply_of_mem_left hc hx

namespace IsConiveauProjection

variable {p p' : V →ₗ[ℚ] V} {q : U →ₗ[ℚ] U}

theorem range (hp : H.IsConiveauProjection d p) : p.range = H.coniveau d := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact hp.mem _
  · intro x hx
    exact ⟨x, hp.fix hx⟩

theorem idempotent (hp : H.IsConiveauProjection d p) : p ∘ₗ p = p := by
  exact LinearMap.ext fun x => hp.fix (hp.mem x)

/-- Naturality across all pure Hodge morphisms of the given weight. -/
theorem natural (hp : H.IsConiveauProjection d p) (hq : K.IsConiveauProjection d q)
    (hH : H.Polarizable) (hf : H.IsMorphism K f) : q ∘ₗ f = f ∘ₗ p := by
  apply sub_eq_zero.mp
  apply ((hq.morphism.comp hf).sub (hf.comp hp.morphism)).eq_zero_of_range_le hH (d := d)
  · rintro _ ⟨x, rfl⟩
    exact Submodule.sub_mem _ (hq.mem _) (hf.map_coniveau_le d ⟨p x, hp.mem _, rfl⟩)
  · intro x hx
    rw [mem_ker, sub_apply, comp_apply, comp_apply, hp.fix hx,
      hq.fix (hf.map_coniveau_le d ⟨x, hx, rfl⟩), sub_self]

theorem unique (hp : H.IsConiveauProjection d p) (hp' : H.IsConiveauProjection d p')
    (hH : H.Polarizable) : p = p' := by
  exact hp'.natural hp hH H.isMorphism_id

/-- Projection onto an isotypic sum preserves every sub-Hodge structure. -/
theorem map_eq_inf (hp : H.IsConiveauProjection d p) (hH : H.Polarizable)
    {W : Submodule ℚ V} (hW : H.IsSub W) : W.map p = W ⊓ H.coniveau d := by
  obtain ⟨W', hW', hc⟩ := hH.exists_isCompl hW
  let t := W.projection W' hc
  have hpt : p ∘ₗ t = t ∘ₗ p := hp.natural hp hH (hW.projection hW' hc)
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, hp.mem x⟩
    have htx : t x = x := Submodule.projection_apply_of_mem_left hc hx
    have he := LinearMap.congr_fun hpt x
    rw [comp_apply, comp_apply, htx] at he
    have hr : t.range = W := Submodule.range_projection hc
    rw [← hr]
    exact ⟨_, he.symm⟩
  · exact fun x hx => ⟨x, hx.1, hp.fix hx.2⟩

end IsConiveauProjection

theorem Polarizable.existsUnique_coniveauProjection (hH : H.Polarizable) (d : ℤ) :
    ∃! p, H.IsConiveauProjection d p := by
  obtain ⟨p, hp⟩ := hH.exists_coniveauProjection d
  exact ⟨p, hp, fun _ hp' => hp'.unique hp hH⟩

/-- Intersection with a fixed coniveau step distributes over arbitrary
sums of sub-Hodge structures, without an independence assumption. -/
theorem Polarizable.iSup_inf_coniveau (hH : H.Polarizable) {ι : Sort*}
    {W : ι → Submodule ℚ V} (hW : ∀ i, H.IsSub (W i)) (d : ℤ) :
    (⨆ i, W i) ⊓ H.coniveau d = ⨆ i, W i ⊓ H.coniveau d := by
  obtain ⟨p, hp⟩ := hH.exists_coniveauProjection d
  rw [← hp.map_eq_inf hH (isSub_iSup hW), Submodule.map_iSup]
  exact iSup_congr fun i => hp.map_eq_inf hH (hW i)

end PureHodge

end TruthMines.Core.Geometry.Hodge

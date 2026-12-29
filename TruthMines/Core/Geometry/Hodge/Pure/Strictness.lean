module

public import TruthMines.Core.Geometry.Hodge.Pure.Coniveau
public import TruthMines.Core.Geometry.Hodge.Pure.Polarization

/-!
# Strictness for Hodge coniveau

A morphism from a polarizable pure rational Hodge structure maps its
coniveau step onto the intersection of its image with the corresponding
step of the target. No polarization of the target is required. We also
prove that a surjection splits over the rationals by a Hodge morphism.

The lift is obtained on the complement to the kernel. This is the
linear algebra used when applying semisimplicity to a Gysin map. The
diagonal statement is C. Voisin, *Hodge and generalized Hodge conjectures,
coniveau and algebraic cycles* (2025), Corollary 2.12.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate TensorProduct
open LinearMap

namespace TruthMines.Core.Geometry.Hodge

namespace PureHodge

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] {w : ℤ}
variable {H : PureHodge V w} {K : PureHodge U w}

variable {f : V →ₗ[ℚ] U} {T : Submodule ℚ V}

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
/-- The kernel after complexification meets a complexified complement trivially. -/
theorem eq_zero_of_mem_complement (hT : IsCompl f.ker T)
    {z : ℂ ⊗[ℚ] V} (hz : z ∈ T.baseChange ℂ) (h : f.baseChange ℂ z = 0) : z = 0 := by
  have hker : z ∈ f.ker.baseChange ℂ := by rwa [complexification_ker, mem_ker]
  have hboth : z ∈ f.ker.baseChange ℂ ⊓ T.baseChange ℂ := ⟨hker, hz⟩
  rw [← complexification_inf, hT.inf_eq_bot, Submodule.baseChange_bot] at hboth
  exact hboth

namespace IsMorphism

theorem inBand_on_complement (hf : H.IsMorphism K f) (hs : H.IsSub T)
    (hT : IsCompl f.ker T) (c : ℤ) : H.InBand c (T ⊓ (K.coniveau c).comap f) := by
  intro p hp z hz
  rw [complexification_inf, complexification_comap] at hz
  apply eq_zero_of_mem_complement hT (hs p z hz.1)
  rw [hf]
  exact K.inBand_coniveau c p hp _ hz.2

/-- Strictness for the largest rational Hodge substructures of bounded type. -/
theorem map_coniveau (hf : H.IsMorphism K f) (hH : H.Polarizable) (c : ℤ) :
    (H.coniveau c).map f = f.range ⊓ K.coniveau c := by
  refine le_antisymm (le_inf ?_ (hf.map_coniveau_le c)) ?_
  · rintro _ ⟨x, _, rfl⟩
    exact mem_range_self _ _
  · obtain ⟨T, hs, hT⟩ := hH.exists_isCompl hf.ker
    have hle : T ⊓ (K.coniveau c).comap f ≤ H.coniveau c :=
      le_coniveau (hs.inf (hf.comap (K.isSub_coniveau c))) (hf.inBand_on_complement hs hT c)
    rintro y ⟨⟨x, rfl⟩, hx⟩
    have hmem : x ∈ f.ker ⊔ T := by
      rw [hT.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hmem
    have he : f (u + v) = f v := by rw [map_add, mem_ker.mp hu, zero_add]
    rw [he] at hx
    exact ⟨v, hle ⟨hv, hx⟩, he.symm⟩

theorem map_coniveau_of_surjective (hf : H.IsMorphism K f) (hH : H.Polarizable)
    (h : Function.Surjective f) (c : ℤ) : (H.coniveau c).map f = K.coniveau c := by
  rw [hf.map_coniveau hH, range_eq_top.mpr h, top_inf_eq]

/-- Every rational Hodge class in the target of a surjection has a rational
Hodge class lifting it when the source is polarizable. -/
theorem exists_hodge_class_preimage (hf : H.IsMorphism K f) (hH : H.Polarizable)
    (h : Function.Surjective f) {c : ℤ} (hw : w = 2 * c) {y : U}
    (hy : K.proj c ((1 : ℂ) ⊗ₜ[ℚ] y) = (1 : ℂ) ⊗ₜ[ℚ] y) :
    ∃ x : V, H.proj c ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] x ∧ f x = y := by
  have hmem := (K.mem_coniveau_diagonal_iff hw y).mpr hy
  rw [← hf.map_coniveau_of_surjective hH h c] at hmem
  obtain ⟨x, hx, he⟩ := hmem
  exact ⟨x, (H.mem_coniveau_diagonal_iff hw x).mp hx, he⟩

/-- Splitting a surjective morphism from a polarizable source in the Hodge category. -/
theorem exists_rightInverse (hf : H.IsMorphism K f) (hH : H.Polarizable)
    (h : Function.Surjective f) : ∃ g : U →ₗ[ℚ] V, K.IsMorphism H g ∧ f ∘ₗ g = LinearMap.id := by
  obtain ⟨T, hs, hT⟩ := hH.exists_isCompl hf.ker
  obtain ⟨s, hfs⟩ := exists_rightInverse_of_surjective f (range_eq_top.mpr h)
  let g := T.projection f.ker hT.symm ∘ₗ s
  have hg : f ∘ₗ g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hsub := mem_ker.mp (Submodule.sub_projection_mem hT.symm (s x))
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.symm.trans (LinearMap.congr_fun hfs x)
  have hfg (z : ℂ ⊗[ℚ] U) : f.baseChange ℂ (g.baseChange ℂ z) = z := by
    rw [← comp_apply, ← baseChange_comp, hg, baseChange_id, id_apply]
  have hgz (z : ℂ ⊗[ℚ] U) : g.baseChange ℂ z ∈ T.baseChange ℂ := by
    have hr : g.range ≤ T := by
      dsimp [g]
      rw [range_comp]
      rintro _ ⟨x, _, rfl⟩
      have hx := mem_range_self (T.projection f.ker hT.symm) x
      rwa [Submodule.range_projection] at hx
    apply Submodule.baseChange_mono ℂ hr
    rw [complexification_range]
    exact mem_range_self _ _
  refine ⟨g, ?_, hg⟩
  intro p z
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_complement hT (Submodule.sub_mem _ (hgz _) (hs p _ (hgz z)))
  rw [map_sub, hf, hfg, hfg, sub_self]

end IsMorphism

end PureHodge

end TruthMines.Core.Geometry.Hodge

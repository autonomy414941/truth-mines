/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.RingTheory.Length

/-! # Length additivity for multiplication by a local equation

For a possibly nonreduced or reducible curve, component lengths must count
embedded and vertical factors correctly. The one-element Koszul complex in a
short exact sequence gives a six-term sequence. Its alternating length
identity is valid even before imposing the finite-length hypotheses.
-/

@[expose] public noncomputable section
open Function LinearMap Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v w t i j k
variable {R : Type u} [CommRing R]
variable {A : Type v} {B : Type w} {C : Type t} {D : Type i} {E : Type j} {F : Type k}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

private theorem length_middle_range (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Exact f g) :
    length R B = length R f.range + length R g.range := by
  apply length_eq_add_of_exact f.range.subtype g.rangeRestrict
    f.range.injective_subtype g.surjective_rangeRestrict
  rw [LinearMap.exact_iff,LinearMap.ker_rangeRestrict,Submodule.range_subtype,
    ← LinearMap.exact_iff]
  exact h

private theorem six_term_length (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (i : D →ₗ[R] E) (j : E →ₗ[R] F) (hf : Injective f) (hfg : Exact f g)
    (hgh : Exact g h) (hhi : Exact h i) (hij : Exact i j) (hj : Surjective j) :
    length R A + length R C + length R E = length R B + length R D + length R F := by
  have eA : length R A = length R f.range := (LinearEquiv.ofInjective f hf).length_eq
  have eF : length R F = length R j.range := by rw [range_eq_top.mpr hj, length_top]
  rw [eA,eF,length_middle_range f g hfg,length_middle_range g h hgh,
    length_middle_range h i hhi,length_middle_range i j hij]
  ac_rfl

variable (a : R)
private abbrev mulEnd (M : Type v) [AddCommGroup M] [Module R M] : M →ₗ[R] M :=
  a • LinearMap.id

/-- The annihilator of a scalar acting on the given module. -/
abbrev scalarKernel (M : Type v) [AddCommGroup M] [Module R M] : Submodule R M :=
  (a • (LinearMap.id : M →ₗ[R] M)).ker

/-- The reduction of a module modulo the chosen local equation. -/
abbrev scalarQuotient (M : Type v) [AddCommGroup M] [Module R M] :=
  M ⧸ (a • (LinearMap.id : M →ₗ[R] M)).range

private def kmap (f : A →ₗ[R] B) : scalarKernel a A →ₗ[R] scalarKernel a B :=
  (f.comp (scalarKernel a A).subtype).codRestrict _ fun x ↦ by
    change a • f x = 0
    rw [← map_smul]
    exact (congrArg f x.property).trans f.map_zero

private def qmap (f : A →ₗ[R] B) : scalarQuotient a A →ₗ[R] scalarQuotient a B :=
  Submodule.mapQ _ _ f (by
    rintro x ⟨y,rfl⟩
    exact ⟨f y,(f.map_smul a y).symm⟩)

private lemma kmap_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Injective f) (hfg : Exact f g) :
    Exact (kmap a f) (kmap a g) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (hfg x).mp (congrArg Subtype.val hx)
    have hz : a • y = 0 := hf (by rw [map_smul,hy,f.map_zero]; exact x.property)
    exact ⟨⟨y,hz⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (hfg.apply_apply_eq_zero _)

private lemma qmap_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hg : Surjective g) (hfg : Exact f g) :
    Exact (qmap a f) (qmap a g) := by
  intro x
  obtain ⟨b,rfl⟩ := (mulEnd a B).range.mkQ_surjective x
  constructor
  · intro hx
    change (mulEnd a C).range.mkQ (g b) = 0 at hx
    obtain ⟨c,hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨b',rfl⟩ := hg c
    have hzero : g (b - a • b') = 0 := by
      rw [map_sub,map_smul,sub_eq_zero]
      exact hc.symm
    obtain ⟨d,hd⟩ := (hfg _).mp hzero
    refine ⟨(mulEnd a A).range.mkQ d, ?_⟩
    change (mulEnd a B).range.mkQ (f d) = (mulEnd a B).range.mkQ b
    rw [hd,map_sub]
    have hz : (mulEnd a B).range.mkQ (a • b') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨b',rfl⟩
    rw [hz,sub_zero]
  · rintro ⟨z,hz⟩
    obtain ⟨d,rfl⟩ := (mulEnd a A).range.mkQ_surjective z
    rw [← hz]
    change (mulEnd a C).range.mkQ (g (f d)) = 0
    rw [hfg.apply_apply_eq_zero, map_zero]

/-- Alternating length identity for the kernel and quotient of multiplication
by a scalar on a short exact sequence of arbitrary modules. -/
theorem scalarEuler_length_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Injective f)
    (hg : Surjective g) (hfg : Exact f g) :
    length R (scalarKernel a A) + length R (scalarKernel a C) + length R (scalarQuotient a B) =
      length R (scalarKernel a B) + length R (scalarQuotient a A) + length R (scalarQuotient a C) := by
  have h₁ : f.comp (mulEnd a A) = (mulEnd a B).comp f := LinearMap.ext (f.map_smul a)
  have h₂ : g.comp (mulEnd a B) = (mulEnd a C).comp g := LinearMap.ext (g.map_smul a)
  let d := SnakeLemma.δ' (mulEnd a A) (mulEnd a B) (mulEnd a C) f g hfg f g hfg h₁ h₂
    (scalarKernel a C).subtype (mulEnd a C).exact_subtype_ker_map
    (mulEnd a A).range.mkQ (mulEnd a A).exact_map_mkQ_range hg hf
  apply six_term_length (kmap a f) (kmap a g) d (qmap a f) (qmap a g)
  · intro x y h; exact Subtype.ext (hf (congrArg Subtype.val h))
  · exact kmap_exact a f g hf hfg
  · apply SnakeLemma.exact_δ'_right <;>
      first | exact (mulEnd a B).exact_subtype_ker_map | rfl | exact Submodule.injective_subtype _
  · apply SnakeLemma.exact_δ'_left <;>
      first | exact (mulEnd a B).exact_map_mkQ_range | rfl | exact Submodule.mkQ_surjective _
  · exact qmap_exact a f g hg hfg
  · intro z
    obtain ⟨c,rfl⟩ := (mulEnd a C).range.mkQ_surjective z
    obtain ⟨b,rfl⟩ := hg c
    exact ⟨(mulEnd a B).range.mkQ b,rfl⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

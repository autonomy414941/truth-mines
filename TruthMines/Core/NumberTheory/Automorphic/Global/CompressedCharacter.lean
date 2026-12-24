/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Schur's argument on a compressed subspace of an irreducible Hilbert
realization. No finite-dimensionality of a single-place fixed space is needed. -/

@[expose] public noncomputable section

set_option autoImplicit false
open scoped InnerProductSpace

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- Compress a bounded group action to a closed subspace using its genuine
orthogonal projection. A single compressed translate need not preserve products. -/
def orbitCompression (ρ : G →* (E →L[ℂ] E)) (F : Submodule ℂ E) [CompleteSpace F] (g : G) :
    F →L[ℂ] F := F.orthogonalProjectionOnto.comp ((ρ g).comp F.subtypeL)

omit [CompleteSpace E] in
private theorem exists_compressed_coefficient_ne_zero
    (ρ : G →* (E →L[ℂ] E)) (F : Submodule ℂ E) [CompleteSpace F]
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ g x)).topologicalClosure = ⊤)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : G, inner ℂ y (orbitCompression ρ F g x) ≠ 0 := by
  by_contra! h
  let L := innerSL ℂ (y : E)
  have hle : Submodule.span ℂ (Set.range fun g : G => ρ g (x : E)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change inner ℂ (y : E) (ρ g (x : E)) = 0
    simpa only [orbitCompression, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      F.inner_orthogonalProjectionOnto_eq_of_mem_left] using h g
  have htop := Submodule.topologicalClosure_minimal _ hle L.isClosed_ker
  rw [hρ _ (fun hh => hx (Subtype.ext hh))] at htop
  have hz := htop (Submodule.mem_top (R := ℂ) (x := (y : E)))
  change inner ℂ (y : E) (y : E) = 0 at hz
  exact hy (Subtype.ext (inner_self_eq_zero.mp hz))

private theorem cfc_ne_zero_of_mem {A : Type*} [CStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) (f : ℝ → ℝ) (hf : Continuous f)
    {x : ℝ} (hx : x ∈ spectrum ℝ a) (hn : f x ≠ 0) : cfc f a ≠ 0 := by
  intro h
  have h' : cfc f a = cfc (0 : ℝ → ℝ) a := h.trans (cfc_zero ℝ a).symm
  exact hn ((eqOn_of_cfc_eq_cfc h' hf.continuousOn continuousOn_const ha) hx)

private theorem scalar_of_full_compressed_commutant
    {A I : Type*} [CStarAlgebra A] [Nontrivial A] (T : I → A)
    (faithful : ∀ B C : A, IsSelfAdjoint C → (∀ i, Commute C (T i)) → C * B = 0 →
      B = 0 ∨ C = 0)
    (a : A) (ha : IsSelfAdjoint a) (hc : ∀ i, Commute a (T i)) :
    ∃ c : ℝ, a = algebraMap ℂ A (c : ℂ) := by
  have heq (s t : ℝ) (hs : s ∈ spectrum ℝ a) (ht : t ∈ spectrum ℝ a) : ¬ s < t := by
    intro hst
    let m := (s + t) / 2
    let f := fun x : ℝ => max (m - x) 0
    let k := fun x : ℝ => max (x - m) 0
    have hsm : s < m := by dsimp [m]; linarith
    have hmt : m < t := by dsimp [m]; linarith
    have hf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
    have hk : Continuous k := (continuous_id.sub continuous_const).max continuous_const
    have hB : cfc f a ≠ 0 := cfc_ne_zero_of_mem (A := A) (a := a) (x := s) ha f hf hs
      (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hsm) (le_max_left _ _)))
    have hC : cfc k a ≠ 0 := cfc_ne_zero_of_mem (A := A) (a := a) (x := t) ha k hk ht
      (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hmt) (le_max_left _ _)))
    have hprod : cfc k a * cfc f a = 0 := by
      rw [← cfc_mul k f a hk.continuousOn hf.continuousOn]
      have hfk : (fun x => k x * f x) = (0 : ℝ → ℝ) := by
        funext x
        by_cases hxm : x ≤ m
        · simp [k, max_eq_right (sub_nonpos.mpr hxm)]
        · simp [f, max_eq_right (sub_nonpos.mpr (le_of_not_ge hxm))]
      rw [hfk, cfc_zero]
    have hsa : IsSelfAdjoint (cfc k a) := cfc_predicate k a
    exact (faithful _ _ hsa (fun i => (hc i).cfc_real k) hprod).elim hB hC
  obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) a ha
  have hsub : spectrum ℝ a ⊆ {r} := fun x hx =>
    le_antisymm (not_lt.mp (heq r x hr hx)) (not_lt.mp (heq x r hx hr))
  exact ⟨r, (CFC.eq_algebraMap_of_spectrum_subset_singleton a r hsub ha).trans
    (IsScalarTower.algebraMap_apply ℝ ℂ A r)⟩

omit [CompleteSpace E] in
/-- A self-adjoint operator commuting with all compressed translates is scalar.
The irreducibility assumption is exactly density of the linear span of each
nonzero vector's orbit. -/
theorem compressed_selfAdjoint_eq_scalar
    (ρ : G →* (E →L[ℂ] E)) (F : Submodule ℂ E) [CompleteSpace F] [Nontrivial F]
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ g x)).topologicalClosure = ⊤)
    (a : F →L[ℂ] F) (ha : IsSelfAdjoint a)
    (hc : ∀ g, Commute a (orbitCompression ρ F g)) :
    ∃ c : ℝ, a = algebraMap ℂ (F →L[ℂ] F) (c : ℂ) := by
  apply scalar_of_full_compressed_commutant (orbitCompression ρ F) _ a ha hc
  intro B C hsa hcomm hprod
  by_contra! hn
  obtain ⟨hB,hC⟩ := hn
  have hB' : ∃ u : F, B u ≠ 0 := by
    by_contra! h
    exact hB (ContinuousLinearMap.ext h)
  have hC' : ∃ v : F, C v ≠ 0 := by
    by_contra! h
    exact hC (ContinuousLinearMap.ext h)
  obtain ⟨u, hu⟩ := hB'
  obtain ⟨v, hv⟩ := hC'
  obtain ⟨g, hg⟩ := exists_compressed_coefficient_ne_zero ρ F hρ hu hv
  have hcomp := DFunLike.congr_fun (hcomm g).eq (B u)
  have hp0 := DFunLike.congr_fun hprod u
  change C (B u) = 0 at hp0
  change C (orbitCompression ρ F g (B u)) = orbitCompression ρ F g (C (B u)) at hcomp
  apply hg
  calc
    inner ℂ (C v) (orbitCompression ρ F g (B u)) =
        inner ℂ v (C (orbitCompression ρ F g (B u))) :=
      hsa.isSymmetric v (orbitCompression ρ F g (B u))
    _ = 0 := by rw [hcomp, hp0, map_zero, inner_zero_right]

/-- The adjoint of a compressed unitary translate is the compression of its inverse. -/
theorem star_orbitCompression (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (F : Submodule ℂ E) [CompleteSpace F] (g : G) :
    star (orbitCompression ρ F g) = orbitCompression ρ F g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, orbitCompression, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, F.adjoint_subtypeL, F.adjoint_orthogonalProjectionOnto, hu]
  rfl

open scoped ComplexStarModule

private theorem complex_scalar_of_selfAdjoint_scalar
    {A I : Type*} [CStarAlgebra A] (T : I → A)
    (self : ∀ b : A, IsSelfAdjoint b → (∀ i, Commute b (T i)) →
      ∃ r : ℝ, b = algebraMap ℂ A (r : ℂ))
    (a : A) (ha : ∀ i, Commute a (T i)) (has : ∀ i, Commute (star a) (T i)) :
    ∃ z : ℂ, a = algebraMap ℂ A z := by
  have hRe (i : I) : Commute (ℜ a : A) (T i) := by
    rw [realPart_apply_coe]
    exact ((ha i).add_left (has i)).smul_left _
  have hIm (i : I) : Commute (ℑ a : A) (T i) := by
    rw [imaginaryPart_apply_coe]
    exact (((ha i).sub_left (has i)).smul_left _).smul_left _
  obtain ⟨r, hr⟩ := self (ℜ a : A) (ℜ a).property hRe
  obtain ⟨s, hs⟩ := self (ℑ a : A) (ℑ a).property hIm
  refine ⟨(r : ℂ) + Complex.I * (s : ℂ), ?_⟩
  calc
    a = (ℜ a : A) + Complex.I • (ℑ a : A) := (realPart_add_I_smul_imaginaryPart a).symm
    _ = _ := by rw [hr, hs, map_add, map_mul, Algebra.smul_def]

/-- Complex Schur lemma for any nonzero closed compression of an irreducible unitary
Hilbert representation, without a finite-dimensionality assumption on the subspace. -/
theorem compressed_eq_scalar
    (ρ : G →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (F : Submodule ℂ E) [CompleteSpace F] [Nontrivial F]
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ g x)).topologicalClosure = ⊤)
    (a : F →L[ℂ] F) (hc : ∀ g, Commute a (orbitCompression ρ F g)) :
    ∃ c : ℂ, a = algebraMap ℂ (F →L[ℂ] F) c := by
  apply complex_scalar_of_selfAdjoint_scalar (orbitCompression ρ F)
    (compressed_selfAdjoint_eq_scalar ρ F hρ) a hc
  intro g
  simpa only [star_orbitCompression ρ hu F, inv_inv] using (hc g⁻¹).star_star

end TruthMines.Core.NumberTheory.Automorphic.Global

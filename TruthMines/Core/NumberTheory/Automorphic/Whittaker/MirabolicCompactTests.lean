module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicUnipotent
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicTopology

/-!
# Genuine compact Whittaker tests on the mirabolic Levi

For the mirabolic in rank n+1 its quotient by upper unipotents has the
same compact support condition as the rank-n GL quotient. The function
space here uses the actual matrix groups and the project's standard
simple-root character.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

section UniformSmoothness

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]

/-- Support covered by a compact set of representatives modulo the left subgroup. -/
def HasCompactSupportModulo {W : Type*} [Zero W] (φ : H →* G) (f : G → W) : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ u : H, ∃ c ∈ C, g = φ u * c

namespace HasCompactSupportModulo

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {φ : H →* G} {f g : G → W}

omit [IsTopologicalGroup G] [Module ℂ W] in
theorem zero (φ : H →* G) : HasCompactSupportModulo φ (0 : G → W) :=
  ⟨∅, isCompact_empty, fun _ hx => (hx rfl).elim⟩

omit [IsTopologicalGroup G] [Module ℂ W] in
theorem add (hf : HasCompactSupportModulo φ f) (hg : HasCompactSupportModulo φ g) :
    HasCompactSupportModulo φ (f + g) := by
  classical
  obtain ⟨C, hC, hfc⟩ := hf
  obtain ⟨D, hD, hgc⟩ := hg
  refine ⟨C ∪ D, hC.union hD, fun p hp => ?_⟩
  change f p + g p ≠ 0 at hp
  by_cases hfp : f p = 0
  · have hgp : g p ≠ 0 := by simpa only [hfp, zero_add] using hp
    obtain ⟨u, c, hc, he⟩ := hgc p hgp
    exact ⟨u, c, Set.mem_union_right C hc, he⟩
  · obtain ⟨u, c, hc, he⟩ := hfc p hfp
    exact ⟨u, c, Set.mem_union_left D hc, he⟩

omit [IsTopologicalGroup G] in
theorem smul (a : ℂ) (hf : HasCompactSupportModulo φ f) :
    HasCompactSupportModulo φ (a • f) := by
  obtain ⟨C, hC, hs⟩ := hf
  refine ⟨C, hC, fun p hp => hs p fun he => hp ?_⟩
  change a • f p = 0
  rw [he, smul_zero]

omit [Module ℂ W] in
theorem rightTranslate (g : G) (hf : HasCompactSupportModulo φ f) :
    HasCompactSupportModulo φ (fun p => f (p * g)) := by
  obtain ⟨C, hC, hs⟩ := hf
  refine ⟨(fun c => c * g⁻¹) '' C, hC.image (continuous_id.mul_const g⁻¹), fun p hp => ?_⟩
  obtain ⟨u, c, hc, he⟩ := hs (p * g) hp
  refine ⟨u, c * g⁻¹, ⟨c, hc, rfl⟩, ?_⟩
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using congrArg (fun y : G => y * g⁻¹) he

end HasCompactSupportModulo

/-- Locally constant covariant functions with compact support modulo the
left subgroup have a common right neighborhood fixing the whole function. -/
theorem exists_covariant_compact_right_neighborhood {W : Type*} [Zero W]
    (φ : H →* G) (act : H → W → W) (f : G → W) (hf : IsLocallyConstant f)
    (hcov : ∀ u g, f (φ u * g) = act u (f g))
    {C : Set G} (hC : IsCompact C)
    (hcover : ∀ g, f g ≠ 0 → ∃ u : H, ∃ c ∈ C, g = φ u * c) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g k, k ∈ U → f (g * k) = f g := by
  let S : Set (G × G) := {p | f (p.1 * p.2) = f p.1}
  have hs : IsOpen S := by
    have hl : IsLocallyConstant (fun p : G × G => f (p.1 * p.2) = f p.1) :=
      (hf.comp_continuous (continuous_fst.mul continuous_snd)).comp₂
        (hf.comp_continuous continuous_fst) (· = ·)
    have he : S = {p : G × G | (f (p.1 * p.2) = f p.1) = True} := by
      ext p
      change (f (p.1 * p.2) = f p.1) ↔ ((f (p.1 * p.2) = f p.1) = True)
      exact ⟨fun h => propext (iff_true_intro h), fun h => Eq.mpr h trivial⟩
    rw [he]
    exact (hl.isClopen_fiber True).2
  have hprod : C ×ˢ ({1} : Set G) ⊆ S := by
    rintro ⟨g, k⟩ ⟨hg, hk⟩
    have hk' : k = 1 := hk
    subst k
    change f (g * 1) = f g
    simp
  obtain ⟨W, U, _, hU, hWC, hU1, hsub⟩ :=
    generalized_tube_lemma hC (isCompact_singleton (x := (1 : G))) hs hprod
  have hnonzero (g k : G) (hg : f g ≠ 0) (hk : k ∈ U) : f (g * k) = f g := by
    obtain ⟨u, c, hc, rfl⟩ := hcover g hg
    have he : ((c, k) : G × G) ∈ S := hsub ⟨hWC hc, hk⟩
    change f (c * k) = f c at he
    rw [mul_assoc, hcov, he, hcov]
  refine ⟨U ∩ Inv.inv ⁻¹' U, hU.inter (hU.preimage continuous_inv), ?_, ?_⟩
  · have h1 := hU1 (Set.mem_singleton (1 : G))
    exact ⟨h1, by simpa only [Set.mem_preimage, inv_one] using h1⟩
  · intro g k hk
    by_cases hg : f g = 0
    · by_cases hgk : f (g * k) = 0
      · exact hgk.trans hg.symm
      · have he := hnonzero (g * k) k⁻¹ hgk hk.2
        simpa only [mul_assoc, mul_inv_cancel, mul_one] using he.symm
    · exact hnonzero g k hg hk.1

end UniformSmoothness

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)

/-- Genuine compactly supported smooth Whittaker tests in the Levi coordinate. -/
def IsMirabolicCompactTest (f : Gn n Fv → ℂ) : Prop :=
  IsLocallyConstant f ∧
    (∀ (u : Gn.N n Fv) g, f (u.val * g) = (upperUnipotentWhittakerCharacter v n u).val * f g) ∧
    ∃ C : Set (Gn n Fv), IsCompact C ∧
      ∀ g, f g ≠ 0 → ∃ u : Gn.N n Fv, ∃ c ∈ C, g = u.val * c

theorem IsMirabolicCompactTest.exists_right_neighborhood {f : Gn n Fv → ℂ}
    (hf : IsMirabolicCompactTest v f) :
    ∃ U : Set (Gn n Fv), IsOpen U ∧ (1 : Gn n Fv) ∈ U ∧
      ∀ g k, k ∈ U → f (g * k) = f g := by
  obtain ⟨hloc, hcov, C, hC, hsupp⟩ := hf
  exact exists_covariant_compact_right_neighborhood (Gn.N n Fv).subtype
    (fun u z => (upperUnipotentWhittakerCharacter v n u).val * z) f hloc hcov hC hsupp

section Realization

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Covariance of a linear functional for the standard upper unipotent
embedding in the actual mirabolic. -/
def IsMirabolicWhittakerFunctional (ρ : Representation ℂ (mirabolicSubgroup (n + 1) Fv) V)
    (l : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (u : Gn.N (n + 1) Fv) w,
    l (ρ (mirabolicUnipotentInclusion n Fv u) w) =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w

/-- Whittaker evaluation in the block diagonal Levi coordinate:
the smaller GL is embedded into the actual mirabolic group. -/
noncomputable def mirabolicWhittakerEvaluation (ρ : Representation ℂ (mirabolicSubgroup (n + 1) Fv) V)
    (l : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] (Gn n Fv → ℂ) :=
  LinearMap.pi (fun A => l ∘ₗ ρ (mirabolicLevi n Fv A))

@[simp] theorem mirabolicWhittakerEvaluation_apply (ρ : Representation ℂ (mirabolicSubgroup (n + 1) Fv) V)
    (l : V →ₗ[ℂ] ℂ) (w : V) (A : Gn n Fv) :
    mirabolicWhittakerEvaluation v ρ l w A = l (ρ (mirabolicLevi n Fv A) w) :=
  rfl

/-- Full compact-test realization target on each actual finite-place mirabolic group. -/
def MirabolicCompactTestRealization (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] : Prop :=
  ∀ (ρ : Representation ℂ (mirabolicSubgroup (n + 1) Fv) V), IsSmooth ρ →
    ∀ l : V →ₗ[ℂ] ℂ, l ≠ 0 → IsMirabolicWhittakerFunctional v ρ l →
      ∀ f : Gn n Fv → ℂ, IsMirabolicCompactTest v f →
        ∃ w, mirabolicWhittakerEvaluation v ρ l w = f

end Realization

end TruthMines.Core.NumberTheory.Automorphic.Whittaker

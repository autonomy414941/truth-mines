module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Locality
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.VacuumUniqueness
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.SpectralTestIntegration
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.Separability

/-!
# The classical scalar Wightman reconstruction theorem

From the genuine tempered Wightman distributions and their usual
positivity, covariance, locality, spectrum and cluster conditions, the
neutral scalar field is reconstructed on its vacuum Hilbert space.
This theorem is the distribution-to-field reconstruction, not the
separate Euclidean-to-Minkowski analytic continuation or the construction
of a Yang--Mills scaling limit.
-/

@[expose] public section

set_option autoImplicit false

open scoped SchwartzMap FourierTransform Topology
open Filter Set MeasureTheory TopologicalSpace

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

variable {W : DistributionFamily} (d : Axioms W)

private theorem realize_wordVector :
    realize (fun x => (wordVector (positivity d) x : Hilbert (positivity d))) =
      quantize (positivity d) := by
  apply Finsupp.lhom_ext
  intro x a
  rw [realize_single]
  have e : Finsupp.single x a = a • basis x := by simp [basis]
  rw [e, map_smul]
  rfl

/-- Unitary uniqueness for any other cyclic realization of the same
full-test distribution kernel. For a competing scalar theory on this
full-test algebra, take `v` to be each jointly smeared word applied to
its vacuum; the common distributions specify the Gram matrix. Equality
on all finite polynomials identifies their domains and left field actions. -/
theorem reconstruction_unitary_unique {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (v : Word → K)
    (hDense : DenseRange (realize v))
    (hGram : ∀ x y, inner ℂ (v x) (v y) = kernel W x y) :
    ∃! U : Hilbert (positivity d) ≃ₗᵢ[ℂ] K,
      (∀ p : Polynomial, U (quantize (positivity d) p) = realize v p) ∧
      U (vacuum (positivity d) : Hilbert (positivity d)) = v vacuumWord ∧
      (∀ x : Word, ∀ p : Polynomial,
        U (field (positivity d) x (domainVector (positivity d) p) : Hilbert (positivity d)) =
          realize v (leftMultiply x p)) ∧
      (∀ g : Poincare, ∀ p : Polynomial,
        U (unitary d g (quantize (positivity d) p)) = realize v (actPolynomial g p)) := by
  let u := fun x : Word => (wordVector (positivity d) x : Hilbert (positivity d))
  have hu : DenseRange (realize u) := by
    change DenseRange (realize (fun x => (wordVector (positivity d) x : Hilbert (positivity d))))
    rw [realize_wordVector d]
    exact denseRange_quantize (positivity d)
  have hG (x y : Word) : inner ℂ (v x) (v y) = inner ℂ (u x) (u y) :=
    (hGram x y).trans (kernel_wordVector (positivity d) x y).symm
  obtain ⟨V,hV⟩ := CyclicSpectrum.exists_gram_equivalence u v hu hG
  have htop : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    have e : (realize v).range = Submodule.span ℂ (Set.range v) :=
      Finsupp.range_linearCombination _
    apply top_unique
    intro x _
    change x ∈ closure ((Submodule.span ℂ (Set.range v)) : Set K)
    rw [← e]
    exact hDense x
  let U := V.trans (LinearIsometryEquiv.ofTop _ _ htop)
  have hb (x : Word) : U (quantize (positivity d) (basis x)) = v x := hV x
  have hp (p : Polynomial) : U (quantize (positivity d) p) = realize v p := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp,hq]
    | single x a =>
        have he : Finsupp.single x a = a • basis x := by simp [basis]
        rw [he, map_smul, map_smul, map_smul, hb]
        simp [basis]
  have hVac : U (vacuum (positivity d) : Hilbert (positivity d)) = v vacuumWord := hb vacuumWord
  have hField (x : Word) (p : Polynomial) :
      U (field (positivity d) x (domainVector (positivity d) p) : Hilbert (positivity d)) =
        realize v (leftMultiply x p) := by rw [field_domainVector, domainVector_coe, hp]
  have hAction (g : Poincare) (p : Polynomial) :
      U (unitary d g (quantize (positivity d) p)) = realize v (actPolynomial g p) := by
    rw [unitary_quantize, hp]
  refine ⟨U,⟨hp,hVac,hField,hAction⟩,?_⟩
  intro Y hY
  apply LinearIsometryEquiv.ext
  intro z
  exact (denseRange_quantize (positivity d)).induction_on
    (p := fun z => Y z = U z) z (isClosed_eq Y.continuous U.continuous)
    (fun p => (hY.1 p).trans (hp p).symm)

/-- The reconstructed Hilbert space is separable, using countably many
degrees of genuine finite-dimensional Schwartz test spaces. -/
theorem hilbert_separable : SeparableSpace (Hilbert (positivity d)) := by
  letI (n : ℕ) : SeparableSpace (Test n) :=
    TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.schwartz_separable
  let S (n : ℕ) := Set.range (testVector (positivity d) n)
  have hS (n : ℕ) : TopologicalSpace.IsSeparable (S n) :=
    isSeparable_range (testVector (positivity d) n).continuous
  have hU : TopologicalSpace.IsSeparable (⋃ n, S n) :=
    TopologicalSpace.IsSeparable.iUnion hS
  let u := fun x : Word => (wordVector (positivity d) x : Hilbert (positivity d))
  have hs : TopologicalSpace.IsSeparable (Set.range u) := hU.mono (by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨x.degree, x.test, rfl⟩)
  have hp : TopologicalSpace.IsSeparable (Submodule.span ℂ (Set.range u) : Set (Hilbert (positivity d))) :=
    hs.span
  have hr : (realize u).range = Submodule.span ℂ (Set.range u) :=
    Finsupp.range_linearCombination _
  have hd : Dense (Submodule.span ℂ (Set.range u) : Set (Hilbert (positivity d))) := by
    rw [← hr]
    change DenseRange (realize u)
    change DenseRange (realize (fun x => (wordVector (positivity d) x : Hilbert (positivity d))))
    rw [realize_wordVector d]
    exact denseRange_quantize (positivity d)
  exact hd.isSeparable_iff.mp hp

/-- Matrix-element continuity, field locality and the forward-light-cone
condition of the actual canonical scalar field representation, together
with its cyclic and unique invariant vacuum. -/
structure Reconstructed (d : Axioms W) : Prop where
  vacuum_norm : ‖(vacuum (positivity d) : Hilbert (positivity d))‖ = 1
  separable : SeparableSpace (Hilbert (positivity d))
  common_dense_domain : Dense (Domain (positivity d) : Set (Hilbert (positivity d)))
  cyclic : (generatedSector (positivity d)).topologicalClosure = ⊤
  full_distribution : ∀ x : Word,
    inner ℂ (vacuum (positivity d) : Hilbert (positivity d))
      (field (positivity d) x (vacuum (positivity d)) : Hilbert (positivity d)) = evaluate W x
  products : ∀ x y : Word, (field (positivity d) x).comp (field (positivity d) y) =
    field (positivity d) (x.tensor y)
  field_adjoint : ∀ (x : Word) (u v : Domain (positivity d)),
    inner ℂ (field (positivity d) x u : Hilbert (positivity d)) (v : Hilbert (positivity d)) =
      inner ℂ (u : Hilbert (positivity d)) (field (positivity d) x.adjoint v : Hilbert (positivity d))
  smearing_add : ∀ (n : ℕ) (f g : Test n), field (positivity d) ⟨n,f+g⟩ = field (positivity d) ⟨n,f⟩ + field (positivity d) ⟨n,g⟩
  smearing_smul : ∀ (n : ℕ) (c : ℂ) (f : Test n), field (positivity d) ⟨n,c • f⟩ = c • field (positivity d) ⟨n,f⟩
  smearing_continuous : ∀ (n : ℕ) (v : Domain (positivity d)),
    Continuous (fun f : Test n => (field (positivity d) ⟨n,f⟩ v : Hilbert (positivity d)))
  poincare_action : ∀ g h z, unitary d g (unitary d h z) = unitary d (g.comp h) z
  poincare_identity : ∀ z, unitary d Poincare.identity z = z
  poincare_inverse : ∀ g z, unitary d g (unitary d g.inverse z) = z
  poincare_continuous : ∀ z : Hilbert (positivity d), Continuous (fun g : Poincare => unitary d g z)
  vacuum_invariant : ∀ g, unitary d g (vacuum (positivity d) : Hilbert (positivity d)) =
      (vacuum (positivity d) : Hilbert (positivity d))
  covariance : ∀ g x (v : Domain (positivity d)), unitaryDomain d g (field (positivity d) x v) =
      field (positivity d) (x.act g) (unitaryDomain d g v)
  locality : ∀ f g : Test 1, SpacelikeSeparated f g →
    (smearedField (positivity d) f).comp (smearedField (positivity d) g) =
      (smearedField (positivity d) g).comp (smearedField (positivity d) f)
  spectrum_test_integrable : ∀ (m n : ℕ) (f : Test (m+n)) (g : 𝓢(Euclidean4,ℂ)),
    Integrable (fun a : Euclidean4 => W (m+n) (suffixTranslation m n a f) * (𝓕 g) a)
  spectrum : ∀ (g : 𝓢(Euclidean4,ℂ)), tsupport (g : Euclidean4 → ℂ) ⊆ forwardConeᶜ →
    spectralIntegral d g = 0
  unique_vacuum : ∀ z : Hilbert (positivity d),
    (∀ a : Euclidean4, unitary d (Poincare.translate a) z = z) →
      ∃ c : ℂ, z = c • (vacuum (positivity d) : Hilbert (positivity d))

/-- The scalar Wightman reconstruction theorem, on actual Schwartz
distributions. All field assertions are on the single invariant dense
domain; no claim that a field extends as a bounded operator is made. -/
theorem wightman_reconstruction (d : Axioms W) : Reconstructed d where
  vacuum_norm := Wightman.vacuum_norm (positivity d)
  separable := hilbert_separable d
  common_dense_domain := domain_dense (positivity d)
  cyclic := vacuum_cyclic (positivity d)
  full_distribution := vacuum_expectation (positivity d)
  products := field_tensor (positivity d)
  field_adjoint := Wightman.field_adjoint (positivity d)
  smearing_add := fun _ => field_add_test (positivity d)
  smearing_smul := fun _ => field_smul_test (positivity d)
  smearing_continuous := field_test_continuous (positivity d)
  poincare_action := unitary_comp d
  poincare_identity := unitary_identity d
  poincare_inverse := unitary_inverse d
  poincare_continuous := unitary_strong_continuous d
  vacuum_invariant := unitary_vacuum d
  covariance := field_covariance d
  locality := spacelike_commutativity d
  spectrum_test_integrable := suffix_spectrum_pairing_integrable W
  spectrum := forward_spectrum d
  unique_vacuum := invariant_vacuum_unique d

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

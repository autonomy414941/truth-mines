module

public import TruthMines.LatticeSpectralCondition.TwoPoint

/-!
# Restriction to at most three spatial dimensions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open scoped ComplexOrder
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {d : ℕ}

abbrev Box (d : ℕ) := unitInterval × (Fin d → Circle)

/-- Spatial restriction of energy and the momentum character. -/
def project (e : Fin d ↪ Fin 3) (p : SpectralBox) : Box d := (p.1, p.2 ∘ e)

theorem project_continuous (e : Fin d ↪ Fin 3) : Continuous (project e) :=
  continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (e i)).comp continuous_snd)

theorem project_support (e : Fin d ↪ Fin 3) (ν : Measure SpectralBox) :
    (ν.map (project e)).support ⊆ project e '' ν.support := by
  have hc := (project_continuous e).isClosedMap ν.support Measure.isClosed_support
  apply Measure.support_subset_of_isClosed hc
  apply (ae_map_iff (project_continuous e).aemeasurable hc.measurableSet).mpr
  exact Filter.mem_of_superset Measure.support_mem_ae (fun x hx => ⟨x, hx, rfl⟩)

def mode (n : ℕ) (a : Fin d → ℤ) (p : Box d) : ℂ :=
  (p.1.val : ℂ) ^ n * ((∏ i, p.2 i ^ a i : Circle) : ℂ)

theorem mode_continuous (n : ℕ) (a : Fin d → ℤ) : Continuous (mode n a) := by
  have hu : Continuous fun p : Box d => ∏ i, p.2 i ^ a i :=
    continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_snd).zpow _
  exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).pow n).mul
    (continuous_subtype_val.comp hu)

theorem mode_project (e : Fin d ↪ Fin 3) (n : ℕ) (a : Fin d → ℤ) (p : SpectralBox) :
    mode n a (project e p) = kernel n (Function.extend e a 0) p := by
  have hp : (∏ i, p.2 i ^ Function.extend e a 0 i) = ∏ j, p.2 (e j) ^ a j := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)) ?_,
      Finset.prod_image e.injective.injOn]
    · simp only [e.injective.extend_apply]
    · intro i _ hi
      rw [Function.extend_apply' _ _ _ (by simpa using hi)]
      simp
  rw [kernel, ContinuousMap.mul_apply, ContinuousMap.pow_apply, character_apply, hp]
  rfl

theorem Reflected.extend (e : Fin d ↪ Fin 3) {f : ℕ → (Fin d → ℤ) → ℂ}
    (hf : Reflected f) : Reflected (fun n a => f n (a ∘ e)) := by
  let g : Index → ℕ × (Fin d → ℤ) := fun x => (x.1, x.2 ∘ e)
  exact ⟨hf.site.submatrix g, hf.shifted.submatrix g, hf.bounded⟩

theorem project_tilt (e : Fin d ↪ Fin 3) (i : Fin d) (n : ℕ) (a : Fin 3 → ℤ) :
    ((tilt (e i) n a).1, (tilt (e i) n a).2 ∘ e) = tilt i n (a ∘ e) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = i
  · subst j; simp [tilt]
  · simp [tilt, h, e.injective.ne h]

/-- In particular, this gives the two-spatial-dimensional case of the
lattice energy question in the three-dimensional setting of Sokal (1982).
The representing measure and every reflection test use the original
dimension. No reflection condition in a padded direction is needed. -/
theorem spectral_condition_le_three (hd : d ≤ 3) (G : ℤ × (Fin d → ℤ) → ℂ)
    (ht : Reflected (fun n a => G (n,a)))
    (hr : ∀ i : Fin d, Reflected (fun n a => G (tilt i n a))) :
    ∃ ν : FiniteMeasure (Box d),
      (∀ n a, (∫ p, mode n a p ∂(ν : Measure (Box d))) = G (n,a)) ∧
      ∀ p ∈ (ν : Measure (Box d)).support,
        (∀ i, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
        (halfEnergy p.1.val ≤ 1/8 →
          (1 - 5 * halfEnergy p.1.val ^ 2)^d *
            (∑ i, ‖1 - (p.2 i : ℂ)‖ ^ 2) ≤ 4 * halfEnergy p.1.val ^ 2) := by
  let e : Fin d ↪ Fin 3 := Fin.castLEEmb hd
  let G' : ℤ × (Fin 3 → ℤ) → ℂ := fun p => G (p.1, p.2 ∘ e)
  have hg : ∀ i ∈ Finset.univ.image e, Reflected (fun n a => G' (tilt i n a)) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simp only [G', project_tilt]
    exact (hr j).extend e
  obtain ⟨μ, hμ, _, hs⟩ := two_point_spectral_condition G' _ (ht.extend e) hg
  refine ⟨μ.map (project e), ?_, ?_⟩
  · intro n a
    rw [FiniteMeasure.toMeasure_map, integral_map (project_continuous e).aemeasurable
      (mode_continuous n a).aestronglyMeasurable]
    simp_rw [mode_project]
    rw [hμ n (Function.extend e a 0)]
    have he : Function.extend e a 0 ∘ e = a := funext (e.injective.extend_apply a 0)
    exact congrArg (fun t => G (n,t)) he
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := project_support e (μ : Measure _) hp
    obtain ⟨h1, h2⟩ := hs x hx
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin,
      Finset.sum_image e.injective.injOn] at h2
    exact ⟨fun i => h1 (e i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)), h2⟩

end TruthMines.LatticeSpectralCondition

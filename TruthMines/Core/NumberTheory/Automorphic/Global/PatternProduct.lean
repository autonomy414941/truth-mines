/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerColumns
public import TruthMines.Core.GroupTheory.SplitKernelCoordinates
import TruthMines.Core.MeasureTheory.SemidirectHaar
import Mathlib.Tactic.Group

/-!
# Normalized Fubini for split adelic parabolic radicals

The decomposition takes place inside the actual matrix group. Its section and
projection are rational, so the product of the chosen exact rational domains
serves as a domain of the larger radical with precisely its canonical Haar
normalization.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix MeasureTheory NumberField Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.GroupTheory
open TruthMines.Core.MeasureTheory

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

/-- Disjoint root patterns describing the kernel and a splitting of a
coordinate projection, with the full matrix multiplication rule. -/
structure PatternSplit (p a b : Pattern n) : Prop where
  split (i j : Fin n) : p.lt i j ↔ a.lt i j ∨ b.lt i j
  disjoint (i j : Fin n) : a.lt i j → ¬ b.lt i j
  between (i j k : Fin n) : b.lt i j → p.lt i k → p.lt k j → b.lt i k ∧ b.lt k j

namespace PatternSplit

variable {p a b : Pattern n} (h : PatternSplit p a b)

include h in
theorem left_le (i j : Fin n) (hij : a.lt i j) : p.lt i j :=
  (h.split i j).mpr (.inl hij)

include h in
theorem right_le (i j : Fin n) (hij : b.lt i j) : p.lt i j :=
  (h.split i j).mpr (.inr hij)

/-- Projection onto the second root subgroup. -/
def project (R : Type*) [CommRing R] : p.grp R →* b.grp R :=
  retainPatternHom p b h.right_le h.between

/-- The canonical section of the root-coordinate projection. -/
def lift (R : Type*) [CommRing R] : b.grp R →* p.grp R :=
  patternInclusion b p h.right_le

theorem project_lift (R : Type*) [CommRing R] :
    Function.RightInverse (h.lift R) (h.project R) :=
  retainPatternHom_rightInverse p b h.right_le h.between

theorem mem_project_ker {R : Type*} [CommRing R] (g : p.grp R) :
    g ∈ (h.project R).ker ↔ a.Fits g.val.val :=
  mem_retainPatternHom_ker_iff_Fits p b a h.right_le h.between h.split h.disjoint g

theorem continuous_project : Continuous (h.project (Adele K)) := by
  let e := (PatternUnipotent.homeomorphCoords b K).symm
  change Continuous (fun g : p.grp (Adele K) =>
    e (fun i => g.val i.1.1 i.1.2))
  apply e.continuous.comp
  refine continuous_pi fun i => ?_
  have hval : Continuous (fun g : p.grp (Adele K) =>
      (g.val.val : Matrix (Fin n) (Fin n) (Adele K))) :=
    (Units.continuous_val : Continuous (fun g : AdelicGL n K => g.val)).comp continuous_subtype_val
  exact (continuous_apply i.1.2).comp ((continuous_apply i.1.1).comp hval)

theorem continuous_lift : Continuous (h.lift (Adele K)) := by
  change Continuous (fun g : b.grp (Adele K) =>
    (⟨g.val, (h.lift (Adele K) g).property⟩ : p.grp (Adele K)))
  exact continuous_subtype_val.subtype_mk _

/-- The kernel is the exact first root subgroup, with its subspace topology. -/
def kernelHomeomorph : a.grp (Adele K) ≃ₜ (h.project (Adele K)).ker where
  toFun x := ⟨patternInclusion a p h.left_le x, (h.mem_project_ker _).mpr x.property⟩
  invFun y := ⟨y.val.val, (h.mem_project_ker y.val).mp y.property⟩
  left_inv _x := Subtype.ext rfl
  right_inv _y := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Ordered product coordinates attached to the two genuine adelic root
subgroups. -/
def blockHomeomorph : (a.grp (Adele K) × b.grp (Adele K)) ≃ₜ p.grp (Adele K) :=
  ((h.kernelHomeomorph (K := K)).prodCongr (Homeomorph.refl _)).trans
    (splitKernelHomeomorph (h.project (Adele K)) (h.lift (Adele K))
      (h.project_lift (Adele K)) h.continuous_project h.continuous_lift)

@[simp] theorem blockHomeomorph_val (x : a.grp (Adele K)) (y : b.grp (Adele K)) :
    (h.blockHomeomorph (K := K) (x, y)).val = x.val * y.val := rfl

/-- Conjugation by the second block in the actual matrix group. -/
def blockTwist (y : b.grp (Adele K)) (x : a.grp (Adele K)) : a.grp (Adele K) :=
  (h.kernelHomeomorph (K := K)).symm
    (splitKernelTwist (h.project (Adele K)) (h.lift (Adele K)) y
      (h.kernelHomeomorph (K := K) x))

theorem blockHomeomorph_mul (x : a.grp (Adele K)) (y : b.grp (Adele K))
    (x' : a.grp (Adele K)) (y' : b.grp (Adele K)) :
    h.blockHomeomorph (x, y) * h.blockHomeomorph (x', y') =
      h.blockHomeomorph (x * h.blockTwist y x', y * y') := by
  apply Subtype.ext
  change (x.val * y.val) * (x'.val * y'.val) =
    (x.val * (y.val * x'.val * y.val⁻¹)) * (y.val * y'.val)
  group

theorem project_blockHomeomorph (x : a.grp (Adele K)) (y : b.grp (Adele K)) :
    h.project (Adele K) (h.blockHomeomorph (x, y)) = y := by
  change h.project (Adele K) (patternInclusion a p h.left_le x * h.lift (Adele K) y) = y
  have hx := (h.mem_project_ker (patternInclusion a p h.left_le x)).mpr x.property
  rw [map_mul, MonoidHom.mem_ker.mp hx, h.project_lift (Adele K), one_mul]

theorem project_rational (u : p.grp (Adele K))
    (hu : u ∈ PatternUnipotent.rationalSubgroup p K) :
    h.project (Adele K) u ∈ PatternUnipotent.rationalSubgroup b K := by
  rw [mem_patternRational_iff_ambient_rational] at hu ⊢
  obtain ⟨q, hq⟩ := hu
  refine ⟨(retainPatternGL b q).val, ?_⟩
  change Gn.map (algebraMap K (Adele K)) (retainPatternGL b q).val =
    (retainPatternGL b u.val).val
  rw [retainPatternGL_map]
  exact congrArg (fun x : AdelicGL n K => (retainPatternGL b x).val) hq

theorem blockHomeomorph_rational (x : a.grp (Adele K)) (y : b.grp (Adele K)) :
    h.blockHomeomorph (x, y) ∈ PatternUnipotent.rationalSubgroup p K ↔
      x ∈ PatternUnipotent.rationalSubgroup a K ∧ y ∈ PatternUnipotent.rationalSubgroup b K := by
  constructor
  · intro hxy
    have hy := h.project_rational _ hxy
    rw [h.project_blockHomeomorph] at hy
    refine ⟨?_, hy⟩
    rw [mem_patternRational_iff_ambient_rational] at hxy hy ⊢
    rw [h.blockHomeomorph_val] at hxy
    simpa only [mul_inv_cancel_right] using (rationalGL n K).range.mul_mem hxy
      ((rationalGL n K).range.inv_mem hy)
  · rintro ⟨hx, hy⟩
    rw [mem_patternRational_iff_ambient_rational] at hx hy ⊢
    rw [h.blockHomeomorph_val]
    exact (rationalGL n K).range.mul_mem hx hy

/-- The chosen exact rational domain is contained in a compact subset of
the actual root subgroup. -/
theorem exists_compact_fundamentalDomain_superset (q : Pattern n) :
    ∃ C : Set (q.grp (Adele K)), IsCompact C ∧
      PatternUnipotent.fundamentalDomain q K ⊆ C := by
  obtain ⟨S, hS, hDS⟩ := (exists_compact_exact_adele_domain K).choose_spec.2.1
  let e := PatternUnipotent.homeomorphCoords q K
  refine ⟨e ⁻¹' (Set.pi Set.univ fun _ => S),
    e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => hS), ?_⟩
  exact fun x hx i hi => hDS (hx i hi)

instance patternGrpSecondCountable (q : Pattern n) : SecondCountableTopology (q.grp (Adele K)) :=
  (PatternUnipotent.homeomorphCoords q K).secondCountableTopology

instance patternGrpLocallyCompact (q : Pattern n) : LocallyCompactSpace (q.grp (Adele K)) := by
  let e := PatternUnipotent.homeomorphCoords q K
  apply e.isEmbedding.isInducing.locallyCompactSpace
  rw [e.surjective.range_eq]
  exact isClosed_univ.isLocallyClosed

/-- Normalized quotient Fubini across a split of a standard parabolic
radical. Right Haar coordinates and the period's left rational invariance
are used separately. -/
theorem setIntegral_fundamentalDomain (f : p.grp (Adele K) → ℂ) (hf : Continuous f)
    (hRat : ∀ (z : PatternUnipotent.rationalSubgroup p K) (u : p.grp (Adele K)),
      f (z.val * u) = f u) :
    (∫ u in PatternUnipotent.fundamentalDomain p K,
        f u ∂PatternUnipotent.adelicHaar p K) =
      ∫ y in PatternUnipotent.fundamentalDomain b K,
        ∫ x in PatternUnipotent.fundamentalDomain a K,
          f (h.blockHomeomorph (x, y)) ∂PatternUnipotent.adelicHaar a K
        ∂PatternUnipotent.adelicHaar b K := by
  let DA := PatternUnipotent.fundamentalDomain a K
  let DB := PatternUnipotent.fundamentalDomain b K
  let μA := PatternUnipotent.adelicHaar a K
  let μB := PatternUnipotent.adelicHaar b K
  let ν := PatternUnipotent.adelicHaar p K
  let e := h.blockHomeomorph (K := K)
  have hA : MeasurableSet DA := PatternUnipotent.measurableSet_fundamentalDomain a K
  have hB : MeasurableSet DB := PatternUnipotent.measurableSet_fundamentalDomain b K
  have hE : MeasurableSet (e '' (DA ×ˢ DB)) :=
    e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (hA.prod hB)
  have hu := (exists_compact_exact_adele_domain K).choose_spec.2.2
  have hD : IsFundamentalDomain (PatternUnipotent.rationalSubgroup p K)
      (e '' (DA ×ˢ DB)) ν :=
    .mk' hE.nullMeasurableSet (exactFundamentalDomain_semidirect_product e.toMeasurableEquiv
      h.blockTwist h.blockHomeomorph_mul _ _ _ h.blockHomeomorph_rational DA DB
      (PatternUnipotent.existsUnique_rationalTranslate_domainOfSet a hu)
      (PatternUnipotent.existsUnique_rationalTranslate_domainOfSet b hu))
  have hμ : Measure.map e (μA.prod μB) = ν :=
    map_prod_semidirect_eq_normalizedHaar e h.blockTwist h.blockHomeomorph_mul μA μB ν
      (PatternUnipotent.adelicHaar_fundamentalDomain_eq_one a
        (PatternUnipotent.isFundamentalDomain_fundamentalDomain a K))
      (PatternUnipotent.adelicHaar_fundamentalDomain_eq_one b
        (PatternUnipotent.isFundamentalDomain_fundamentalDomain b K))
      (PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p hD)
  have hInt : IntegrableOn (fun z => f (e z)) (DA ×ˢ DB) (μA.prod μB) := by
    obtain ⟨CA, hCA, ha⟩ := exists_compact_fundamentalDomain_superset (K := K) a
    obtain ⟨CB, hCB, hb⟩ := exists_compact_fundamentalDomain_superset (K := K) b
    exact ((hf.comp e.continuous).continuousOn.integrableOn_compact (hCA.prod hCB)).mono_set
      (Set.prod_mono ha hb)
  refine ((PatternUnipotent.isFundamentalDomain_fundamentalDomain p K).setIntegral_eq hD hRat).trans ?_
  exact setIntegral_semidirect_fubini e μA μB ν hμ DA DB f hInt

end PatternSplit

/-- Splitting off the leftmost nontrivial column. -/
theorem afterColumns_singleColumn_split (n r : ℕ) :
    PatternSplit (afterColumns n r) (afterColumns n (r + 1)) (singleColumn n r) where
  split := afterColumns_step r
  disjoint i j ha hb := by
    have h1 := ((afterColumns_lt (r + 1) i j).mp ha).2
    have h2 := ((singleColumn_lt r i j).mp hb).2
    omega
  between i j k hb hik hkj := by
    have h1 := ((singleColumn_lt r i j).mp hb).2
    have h2 := ((afterColumns_lt r i k).mp hik).2
    have h3 : k.val < j.val := ((afterColumns_lt r k j).mp hkj).1
    omega

/-- Splitting off the entire lower-right block, with the genuine maximal
parabolic radical as the kernel. -/
theorem afterColumns_tail_split (n r : ℕ) :
    PatternSplit (afterColumns n r) (maximalParabolicPattern n r) (tailUnipotent n r) where
  split i j := by
    rw [maximalParabolicPattern_lt]
    exact afterColumns_block_split r i j
  disjoint i j ha hb := by
    have h1 := ((maximalParabolicPattern_lt i j).mp ha).1
    have h2 := ((tailUnipotent_lt r i j).mp hb).1
    omega
  between i j k hb hik hkj := by
    obtain ⟨hi, _⟩ := (tailUnipotent_lt r i j).mp hb
    obtain ⟨hik', _⟩ := (afterColumns_lt r i k).mp hik
    obtain ⟨hkj', _⟩ := (afterColumns_lt r k j).mp hkj
    exact ⟨(tailUnipotent_lt r i k).mpr ⟨hi, hik'⟩,
      (tailUnipotent_lt r k j).mpr ⟨hi.trans hik'.le, hkj'⟩⟩

end TruthMines.Core.NumberTheory.Automorphic.Global

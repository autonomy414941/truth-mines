module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.FiniteSupport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.FiniteChoice
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.InfiniteGauge
public import TruthMines.Core.NumberTheory.Arith.Place.Product
public import Mathlib.Probability.ProductMeasure
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# The corrected product gauge on the topological adelic elliptic group

Conrad, "Néron models, Tamagawa factors, and Tate-Shafarevich," §6:
formula (6.1) is the raw product gauge, and (6.2) and Definition 6.3 give
the classical discriminant normalization in dimension one. The local
indices in the volume formula are the actual smooth-reduction indices
of minimal Weierstrass equations. This does not identify schematic
component groups or prove a BSD leading-coefficient identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped Classical ENNReal BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

section ProductHaar
variable {ι : Type*} (G : ι → Type*) [∀ i, AddGroup (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)]
  [∀ i, BorelSpace (G i)] [BorelSpace (∀ i, G i)] [∀ i, CompactSpace (G i)]
  [∀ i, IsTopologicalAddGroup (G i)]
  (ν : ∀ i, Measure (G i)) [∀ i, IsProbabilityMeasure (ν i)]
  [∀ i, (ν i).IsAddLeftInvariant]

private theorem infinitePi_isHaar : (Measure.infinitePi ν).IsAddHaarMeasure := by
  let : (Measure.infinitePi ν).IsAddLeftInvariant := ⟨fun a ↦ by
    have h (i : ι) : Measurable fun x : G i ↦ a i + x :=
      (continuous_const.add continuous_id).measurable
    change (Measure.infinitePi ν).map (fun x i ↦ a i + x i) = _
    rw [Measure.infinitePi_map_pi ν h]
    congr 1
    funext i
    exact (inferInstance : (ν i).IsAddLeftInvariant).map_add_left_eq_self (a i)⟩
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
    (by simp) (by simp) (by simp)

end ProductHaar

variable {K : Type*} [Field K] [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- The local measure contributed to the product: infinite differential
gauge, or finite differential gauge divided by the local Euler mass. -/
def adelicLocalFactor (v : Place K) : Measure (NativeCompletionPoint W v) :=
  match v with
  | .inf z => infiniteLocalGauge W z
  | .fin z => finiteGaugeAt W z

theorem adelicLocalFactor_isHaar (v : Place K) : (adelicLocalFactor W v).IsAddHaarMeasure := by
  cases v with
  | inf z => exact infiniteLocalGauge_isAddHaarMeasure W z
  | fin z => exact finiteGaugeAt_isAddHaarMeasure W z

/-- The finite positive local volume contributed by a place. -/
def adelicLocalMass (v : Place K) : ℝ≥0∞ := adelicLocalFactor W v univ

theorem adelicLocalMass_pos_finite (v : Place K) :
    0 < adelicLocalMass W v ∧ adelicLocalMass W v < ∞ := by
  let : (adelicLocalFactor W v).IsAddHaarMeasure := adelicLocalFactor_isHaar W v
  exact ⟨isOpen_univ.measure_pos _ univ_nonempty, isCompact_univ.measure_lt_top⟩

/-- The local volumes are one off a finite set. The product below therefore
uses the finite support of the actual factors, with no default value. -/
theorem adelicLocalMass_finiteSupport : Function.HasFiniteMulSupport (adelicLocalMass W) :=
  eventually_cofinite.mp (Place.eventually_iff_fin.mpr (finiteGaugeAt_eventually_univ_eq_one W))

/-- The normalized invariant probability on the actual local point group. -/
def adelicLocalProbability (v : Place K) : Measure (NativeCompletionPoint W v) :=
  (adelicLocalMass W v)⁻¹ • adelicLocalFactor W v

instance (v : Place K) : IsProbabilityMeasure (adelicLocalProbability W v) := by
  have h := adelicLocalMass_pos_finite W v
  exact ⟨by rw [adelicLocalProbability, Measure.smul_apply, smul_eq_mul,
    ← adelicLocalMass, ENNReal.inv_mul_cancel h.1.ne' h.2.ne]⟩

instance (v : Place K) : (adelicLocalProbability W v).IsAddHaarMeasure := by
  let : (adelicLocalFactor W v).IsAddHaarMeasure := adelicLocalFactor_isHaar W v
  have h := adelicLocalMass_pos_finite W v
  exact Measure.IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr h.2.ne)
    (ENNReal.inv_ne_top.mpr h.1.ne')

/-- The unrestricted product of the Euler-corrected local gauges, before
the number-field discriminant normalization. -/
def adelicRawGauge : Measure (NativeAdelicPoint W) :=
  (∏ᶠ v : Place K, adelicLocalMass W v) • Measure.infinitePi (adelicLocalProbability W)

private theorem finprod_ennreal_pos_finite {ι : Type*} (f : ι → ℝ≥0∞)
    (hs : Function.HasFiniteMulSupport f) (hf : ∀ i, 0 < f i ∧ f i < ∞) :
    0 < ∏ᶠ i, f i ∧ (∏ᶠ i, f i) < ∞ := by
  classical
  rw [finprod_eq_prod f hs]
  have H (s : Finset ι) : (∏ i ∈ s, f i) ≠ 0 ∧ (∏ i ∈ s, f i) ≠ ∞ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact ⟨mul_ne_zero (hf a).1.ne' ih.1, ENNReal.mul_ne_top (hf a).2.ne ih.2⟩
  exact ⟨pos_iff_ne_zero.mpr (H _).1, lt_top_iff_ne_top.mpr (H _).2⟩

/-- The product (6.1) is Haar for the adelic product topology. -/
theorem adelicRawGauge_isHaar : (adelicRawGauge W).IsAddHaarMeasure := by
  let : (Measure.infinitePi (adelicLocalProbability W)).IsAddHaarMeasure :=
    infinitePi_isHaar _ _
  have hp := finprod_ennreal_pos_finite (adelicLocalMass W) (adelicLocalMass_finiteSupport W)
    (adelicLocalMass_pos_finite W)
  exact Measure.IsAddHaarMeasure.smul _ hp.1.ne' hp.2.ne

theorem adelicRawGauge_univ : adelicRawGauge W univ = ∏ᶠ v : Place K, adelicLocalMass W v := by
  rw [adelicRawGauge, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- A finite-coordinate box has the product of the specified local masses
times the product of the unrestricted remaining local masses. -/
theorem adelicRawGauge_box (s : Finset (Place K))
    (t : ∀ v, Set (NativeCompletionPoint W v)) (ht : ∀ v ∈ s, MeasurableSet (t v)) :
    adelicRawGauge W (Set.pi s t) =
      (∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, adelicLocalMass W v) *
        ∏ v ∈ s, adelicLocalFactor W v (t v) := by
  classical
  let m := adelicLocalMass W
  have hm := adelicLocalMass_finiteSupport W
  have hs : (∏ᶠ v, m v) = (∏ v ∈ s, m v) * ∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, m v := by
    rw [← finprod_mem_univ m, ← union_compl_self (↑s : Set (Place K)),
      finprod_mem_union' disjoint_compl_right (hm.inter_of_right _) (hm.inter_of_right _),
      finprod_mem_coe_finset]
  have hi : (∏ v ∈ s, m v) * ∏ v ∈ s, (m v)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have h := adelicLocalMass_pos_finite W v
    exact ENNReal.mul_inv_cancel h.1.ne' h.2.ne
  rw [adelicRawGauge, Measure.smul_apply, smul_eq_mul, Measure.infinitePi_pi _ ht]
  simp only [adelicLocalProbability, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]
  change (∏ᶠ v, m v) * ((∏ v ∈ s, (m v)⁻¹) * ∏ v ∈ s, adelicLocalFactor W v (t v)) = _
  rw [hs]
  calc
    _ = ((∏ v ∈ s, m v) * ∏ v ∈ s, (m v)⁻¹) *
        ((∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, m v) * ∏ v ∈ s, adelicLocalFactor W v (t v)) := by
      ac_rfl
    _ = _ := by rw [hi, one_mul]

/-- The dimension-one prefactor in Conrad's (6.2), using the classical
number-field discriminant convention. Its identification with the actual
additive quotient covolume appears in Adelic/HaarNormalization.lean. -/
def adelicDiscriminantFactor (K : Type*) [Field K] [NumberField K] : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|))⁻¹

private theorem adelicDiscriminantFactor_pos_finite :
    0 < adelicDiscriminantFactor K ∧ adelicDiscriminantFactor K < ∞ := by
  have hD : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  have hR := Real.sqrt_pos_of_pos (abs_pos.mpr hD)
  refine ⟨ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top, ENNReal.inv_lt_top.mpr ?_⟩
  exact ENNReal.ofReal_pos.mpr hR

/-- The discriminant-normalized adelic Tamagawa measure. -/
def adelicTamagawaMeasure : Measure (NativeAdelicPoint W) :=
  adelicDiscriminantFactor K • adelicRawGauge W

theorem adelicTamagawaMeasure_isHaar : (adelicTamagawaMeasure W).IsAddHaarMeasure := by
  let : (adelicRawGauge W).IsAddHaarMeasure := adelicRawGauge_isHaar W
  have hf := adelicDiscriminantFactor_pos_finite (K := K)
  exact Measure.IsAddHaarMeasure.smul _ hf.1.ne' hf.2.ne

theorem adelicTamagawaMeasure_box (s : Finset (Place K))
    (t : ∀ v, Set (NativeCompletionPoint W v)) (ht : ∀ v ∈ s, MeasurableSet (t v)) :
    adelicTamagawaMeasure W (Set.pi s t) =
      adelicDiscriminantFactor K *
        ((∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, adelicLocalMass W v) *
          ∏ v ∈ s, adelicLocalFactor W v (t v)) := by
  rw [adelicTamagawaMeasure, Measure.smul_apply, smul_eq_mul, adelicRawGauge_box W s t ht]

/-- The dimension-one volume: archimedean factor times the corrected finite
factors, with the precise discriminant prefactor. -/
theorem adelicTamagawaMeasure_univ :
    adelicTamagawaMeasure W univ =
      adelicDiscriminantFactor K *
        ((∏ v : InfinitePlace K, infiniteLocalGauge W v univ) *
          ∏ᶠ z : FinPlace K, finiteGaugeAt W z univ) := by
  rw [adelicTamagawaMeasure, Measure.smul_apply, smul_eq_mul, adelicRawGauge_univ,
    Place.finprod_split (adelicLocalMass_finiteSupport W)]
  rfl

/-- Every minimal equation yields the same actual finite factor in the
adelic construction. -/
theorem adelicLocalFactor_fin_eq_of_minimalizing (z : FinPlace K) :
    letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
    let w : PPlace K z.resPrime.val := ⟨z,rfl⟩
    ∀ C : MinimalizingHeightChangeAtPPlace w W,
      adelicLocalFactor W (Place.fin z) = finiteLocalGauge w W C := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let w : PPlace K z.resPrime.val := ⟨z,rfl⟩
  change ∀ C : MinimalizingHeightChangeAtPPlace w W,
    adelicLocalFactor W (Place.fin z) = finiteLocalGauge w W C
  intro C
  exact finiteLocalGauge_independent w W (gaugeMinimalizingChangeAt w W) C

/-- The minimal-Weierstrass form of Conrad's (6.3): the archimedean
period product, smooth-reduction component indices and absolute local
differential factors are separate; all the finite products have certified
finite multiplicative support. -/
theorem adelicTamagawaVolume_formula :
    adelicTamagawaMeasure W univ =
      adelicDiscriminantFactor K *
        ((∏ v : InfinitePlace K, infiniteLocalGauge W v univ) *
          ((∏ᶠ z : FinPlace K, (finiteGaugeIndex W z : ℝ≥0∞)) *
            ∏ᶠ z : FinPlace K, finiteGaugeScale W z)) := by
  rw [adelicTamagawaMeasure_univ]
  have h : (∏ᶠ z : FinPlace K, finiteGaugeAt W z univ) =
      ∏ᶠ z : FinPlace K, (finiteGaugeIndex W z : ℝ≥0∞) * finiteGaugeScale W z :=
    finprod_congr (finiteGaugeAt_univ_eq_index_mul_scale W)
  rw [h, finprod_mul_distrib (finiteGaugeIndex_finiteSupport W) (finiteGaugeScale_finiteSupport W)]

/-- For a model minimal at every finite place there is no differential
factor at all. The statement requires no existence of a globally minimal
equation over a number field. -/
theorem adelicTamagawaVolume_of_everywhereMinimal
    (h : ∀ z : FinPlace K, (W.baseChange (Place.fin z).Completion).IsMinimal
      (integers (Place.fin z).Completion)) :
    adelicTamagawaMeasure W univ =
      adelicDiscriminantFactor K *
        ((∏ v : InfinitePlace K, infiniteLocalGauge W v univ) *
          ∏ᶠ z : FinPlace K, (finiteGaugeIndex W z : ℝ≥0∞)) := by
  rw [adelicTamagawaVolume_formula]
  simp [finiteGaugeScale_eq_one_of_isMinimal W _ (h _)]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

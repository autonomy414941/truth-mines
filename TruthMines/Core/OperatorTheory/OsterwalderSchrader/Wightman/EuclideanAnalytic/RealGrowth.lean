module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantitativeDensity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeGrowthGeometry
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.FactorialGrowthBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic

private theorem native_real_density_budget_eq_checked (n p : ℕ) (A b R τ : ℝ)
    (hτ : 0<τ) (hS : Summable intWeight) :
    explicitRealDensityBudget n p A b R τ =
      TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.budget n p A b R τ (∑' z : ℤ, intWeight z)
        (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.seedDegreeFactor n p (∑' z : ℤ, intWeight z)) := by
  have hI : explicitInverseBudget n τ R = TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.I n R τ := by
    unfold explicitInverseBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.I TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.K
    have hp : (((n*4:ℕ):ℝ)+1) ≠ 0 := by positivity
    field_simp [hτ.ne',hp] <;> ring
  unfold explicitRealDensityBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.budget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.L
  rw [hI]
  unfold degreeCutCeiling TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.ceil cutNumericalCoefficient
    TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.cut physicalModeBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.mode cutMaskJet
    TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.mask packedJetCoefficient TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.pack
    explicitSeedFactor TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic.seedDegreeFactor
  rw [grid_weight_factorizes hS]

private theorem canonical_density_point_le {F : ScalarFamily}
    {n : ℕ} {x : Eucl (n*4)} (hx : x ∈ canonicalChronological n)
    {u : Eucl (n*4) → ℂ} (hu : ContinuousOn u (canonicalChronological n))
    (hU : ∀ f : 𝓢(Eucl (n*4),ℂ), HasCompactSupport (f : Eucl (n*4) → ℂ) →
      tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n →
      canonicalAbsoluteDistribution F n f = ∫ y, u y*f y)
    {V : Set (Eucl (n*4))} {g : Eucl (n*4)→ℂ} (hV : IsOpen V) (hxV : x∈V)
    (hg : Continuous g) {B : ℝ} (hB : ‖g x‖≤B)
    (hr : ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ V →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y) : ‖u x‖≤B := by
  have he : EqOn u g (canonicalChronological n ∩ V) :=
    continuous_representatives_eqOn ((canonicalChronological_isOpen n).inter hV)
      (hu.mono inter_subset_left) hg.continuousOn (fun f hc hf =>
        (hU f hc (hf.trans inter_subset_left)).symm.trans (hr f (hf.trans inter_subset_right)))
  rw [he ⟨hx,hxV⟩]
  exact hB

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealRelativePacket

def relativeActualGrowthFactor {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap) : ℝ :=
  (1+‖x‖)*(1+∑ i,t i)*(1+∑ i,(t i)⁻¹)

private theorem relativeActualGrowthFactor_ge_one {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ht : ∀ i,0<t i) : 1≤relativeActualGrowthFactor t x := by
  unfold relativeActualGrowthFactor
  have ht0 : 0≤∑ i,t i := Finset.sum_nonneg fun i _ => (ht i).le
  have ht1 : 0≤∑ i,(t i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (ht i).le
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right ht0))
    (le_add_of_nonneg_right ht1)

private theorem exact_factorial_succ_bound {C H : ℝ} (hC : 0≤C) (hH : 1≤H)
    {k : ℕ} (hk : 1≤k) (B d : ℕ) :
    C^(k+1)*((k+1).factorial:ℝ)^B*H^(d*(k+1)) ≤
      C*(C*(2:ℝ)^B)^k*(k.factorial:ℝ)^B*H^((2*d)*k) := by
  have hs : ((k:ℝ)+1) ≤ (2:ℝ)^k := by exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self
  have hF : ((k+1).factorial:ℝ) ≤ (2:ℝ)^k*(k.factorial:ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have he : d*(k+1) ≤ (2*d)*k := calc
    _ ≤ d*(k+k) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  calc
    _ ≤ C^(k+1)*((2:ℝ)^k*(k.factorial:ℝ))^B*H^((2*d)*k) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hF _) (by positivity))
        (pow_le_pow_right₀ hH he) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_succ C k,mul_pow,← pow_mul, Nat.mul_comm k B,pow_mul,mul_pow]
      ring

/-- The genuine OS II (4.5) bound with one degree-linear exponent and
one factorial coefficient sequence. This applies to every continuous
relative density representing the given distribution on compact
chronological tests; no particular point representative is assumed. -/
theorem corrected_OS_relative_real_growth {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (M B : ℕ) (A C : ℝ), 0<M ∧ 0<A ∧ 0<C ∧
      ∀ (k : ℕ) (g : Eucl (k*4) → ℂ), ContinuousOn g (relativeChronological k) →
        (∀ f : Test (k+1), HasCompactSupport (f : Tuples (k+1) → ℂ) →
          tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x} →
          F (k+1) (fun _ => PUnit.unit) f = ∫ x : Tuples (k+1),
            g (canonicalAbsoluteCoords k (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x) →
        ∀ (t : Fin k → ℝ) (x : Fin k → SpatialGap), (∀ i,0<t i) →
          ‖g (canonicalAbsoluteCoords k (relativeIncrement t x))‖ ≤
            A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor t x)^(M*k) := by
  classical
  let hs := TruthMines.Core.Analysis.summable_integerFourierWeight
  obtain ⟨p,A,b,hA,hb,hBound⟩ := corrected_OS_canonical_quantitative_density h hs
  choose u hu hU using fun n => canonical_OS_all_compact_density h n
  let S := ∑' z : ℤ, intWeight z
  have hS0 : 0≤S := tsum_nonneg (fun z => TruthMines.Core.Analysis.integerFourierWeight_nonneg z)
  obtain ⟨C,hC,hRaw⟩ := RealGeometryArithmetic.raw_budget_factorial_relative p hA.le hb hS0
  let t₀ : Fin 0 → ℝ := fun _ => 0
  let x₀ : Fin 0 → SpatialGap := fun _ => 0
  let κ := ‖relativeDensity (u 1) (canonicalAbsoluteCoords 0 (relativeIncrement t₀ x₀))‖
  let B := 24*p+157+4+2*⌈b⌉₊
  let d := 5*p+16
  have hA₀ : 0 < max C κ := hC.trans_le (le_max_left _ _)
  refine ⟨2*d,B,max C κ,C*(2:ℝ)^B,by dsimp [d]; omega,hA₀,by positivity,?_⟩
  intro k g hg hG t x ht
  have hRep (f : Test (k+1)) (hc : HasCompactSupport (f : Tuples (k+1) → ℂ))
      (hcs : tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x}) :
      F (k+1) (fun _ => PUnit.unit) f = ∫ x : Tuples (k+1),
        relativeDensity (u (k+1)) (canonicalAbsoluteCoords k
          (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x := by
    rw [canonical_OS_density_absolute_test (hU (k+1)) f hc hcs]
    apply integral_congr_ae
    filter_upwards [] with X
    by_cases hX : X∈tsupport (f : Tuples (k+1) → ℂ)
    · rw [canonical_density_relative h (hu (k+1)).continuousOn (hU (k+1)) (hcs hX)]
    · simp only [image_eq_zero_of_notMem_tsupport hX,mul_zero]
  have hDom : canonicalAbsoluteCoords k (relativeIncrement t x) ∈ relativeChronological k := by
    apply (relativeChronological_iff _).mpr
    rw [ContinuousLinearEquiv.symm_apply_apply]
    intro i
    simpa [relativeIncrement] using ht i
  have he := relative_density_unique hg (relativeDensity_analytic (hu (k+1))).continuousOn
    (fun f hc hs => (hG f hc hs).symm.trans (hRep f hc hs)) hDom
  rw [he]
  by_cases hk : k=0
  · subst k
    have ht0 : t=t₀ := by funext j; exact Fin.elim0 j
    have hx0 : x=x₀ := by funext j; exact Fin.elim0 j
    subst t
    subst x
    simpa only [pow_zero,Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using
      (le_max_right C κ)
  · have hk' : 1≤k := by omega
    let R := (∑ i,t i)+(k:ℝ)*‖x‖
    let X : Tuples (k+1) := positiveAbsoluteLift k (relativeIncrement t x)
    let τ := gapFloor t
    let H := relativeActualGrowthFactor t x
    obtain ⟨hτ,ht1,hR,hX,hGap,hW⟩ := relative_actual_packet_geometry t x ht
    change (1+R)/τ ≤ ((k:ℝ)+1)*H at hW
    have hH : 1≤H := relativeActualGrowthFactor_ge_one t x ht
    have hW' : RealGeometryArithmetic.W R τ ≤ RealGeometryArithmetic.Q (k+1)*H := by
      apply hW.trans
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hH)
      unfold RealGeometryArithmetic.Q
      push_cast
      linarith
    obtain ⟨V,v,hV,hXV,hvc,hva,hVB,hVRep⟩ :=
      hBound (show 2≤k+1 by omega) X (τ := τ) (R := R) hτ ht1 hR hX hGap
    have hAbs : canonicalAbsoluteCoords (k+1) X ∈ canonicalChronological (k+1) := by
      change strictChronological ((canonicalAbsoluteCoords (k+1)).symm
        (canonicalAbsoluteCoords (k+1) X))
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact positiveAbsoluteLift_strict _ (fun i => by simpa [relativeIncrement] using ht i)
    have hval : relativeDensity (u (k+1)) (canonicalAbsoluteCoords k (relativeIncrement t x)) =
        u (k+1) (canonicalAbsoluteCoords (k+1) X) := by
      unfold relativeDensity
      change u (k+1) (canonicalAbsoluteCoords (k+1)
        (positiveAbsoluteLift k ((canonicalAbsoluteCoords k).symm
          (canonicalAbsoluteCoords k (relativeIncrement t x))))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [hval]
    have hVal := canonical_density_point_le hAbs (hu (k+1)).continuousOn (hU (k+1))
      hV hXV hvc hVB hVRep
    have hR' := hRaw (k+1) (Nat.succ_pos k) hτ ht1 hR hH hW'
    rw [native_real_density_budget_eq_checked (k+1) p A b R τ hτ hs] at hVal
    have hFin := exact_factorial_succ_bound hC.le hH hk' B d
    exact (hVal.trans hR').trans (hFin.trans (by
      gcongr
      exact le_max_left _ _))

/-- The primitive collision-flat OS distributions satisfy (TE0), for
each of their genuine A0 relative densities and all chronological
spacetime gaps. The constants are uniform over all degrees. -/
theorem primitive_OS_TE0 {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) :
    ∃ (M B : ℕ) (A C : ℝ), 0<M ∧ 0<A ∧ 0<C ∧
      ∀ (k : ℕ) (g : Eucl (k*4) → ℂ), ContinuousOn g (relativeChronological k) →
        (∀ (f : Test (k+1)), HasCompactSupport (f : Tuples (k+1) → ℂ) →
          ∀ hs : tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x},
          S (k+1) ⟨f,collisionFlat_of_chronological_support f hs⟩ =
            ∫ x : Tuples (k+1), g (canonicalAbsoluteCoords k
              (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x) →
        ∀ (t : Fin k → ℝ) (x : Fin k → SpatialGap), (∀ i,0<t i) →
          ‖g (canonicalAbsoluteCoords k (relativeIncrement t x))‖ ≤
            A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor t x)^(M*k) := by
  obtain ⟨F,hF,h⟩ := hS.exists_tempered_extension
  obtain ⟨M,B,A,C,hM,hA,hC,hBound⟩ := corrected_OS_relative_real_growth h
  refine ⟨M,B,A,C,hM,hA,hC,fun k g hg hG => hBound k g hg ?_⟩
  intro f hc hs
  rw [hF (k+1) (fun _ => PUnit.unit) ⟨f,collisionFlat_of_chronological_support f hs⟩]
  exact hG f hc hs

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.NumberFieldSmoothReduction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaHaar

/-!
# Compact topology and Borel structure on finite-place elliptic points

The genuine local point group is metrized by the norm of the formal parameter
of the difference on the identity disc, with distance one across distinct
disc cosets. The translated formal charts give finite compact coverage and
identify its Borel structure with that of the actual Weierstrass coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open scoped Padic Classical

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K

omit [Fact (Nat.Prime p)] in
private theorem nativeZ_norm_lt_one_of_identity (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (h : nativeProjectiveSpecializesInfinity W P) :
    ‖nativeZ W P‖ < 1 := by
  cases P with
  | zero => simp [nativeZ]
  | some x y he =>
    have hh := reduces_infinity_affine_iff.mp ((nativeProjectiveSpecializesInfinity_iff W _).mp h)
    simp only [nativeZ, norm_neg, norm_div]
    exact (div_lt_one (by linarith only [hh.1])).mpr hh.2

omit [Fact (Nat.Prime p)] in
private theorem nativeZ_eq_zero_of_identity_imp (W : WeierstrassCurve K) [W.IsIntegral O]
    (P : W.toAffine.Point) (h : nativeProjectiveSpecializesInfinity W P)
    (hZ : nativeZ W P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y he =>
    have hy := (reduces_infinity_affine_iff.mp ((nativeProjectiveSpecializesInfinity_iff W _).mp h)).1
    have hy₀ : y ≠ 0 := norm_pos_iff.mp (by linarith)
    change -(x / y) = 0 at hZ
    have hx : x = 0 := (div_eq_zero_iff.mp (neg_eq_zero.mp hZ)).resolve_right hy₀
    have hW := normIntegral_of_isIntegral W
    exact ((not_le_of_gt hy) (norm_y_le_one_of_integral_x W hW he.1 (by simp [hx]))).elim

def finitePlacePointDist (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (P Q : W.toAffine.Point) : ℝ :=
  if P - Q ∈ placeNativeFormalDisc v W then ‖nativeZ W (P - Q)‖ else 1

private theorem finitePlacePointDist_le_one (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (P Q : W.toAffine.Point) : finitePlacePointDist v W P Q ≤ 1 := by
  unfold finitePlacePointDist
  split
  · exact (nativeZ_norm_lt_one_of_identity v W _ (by assumption)).le
  · exact le_rfl

private theorem nativeFormalDisc_isometry (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (T B C : W.toAffine.Point)
    (hT : T ∈ placeNativeFormalDisc v W) (hB : B ∈ placeNativeFormalDisc v W)
    (hC : C ∈ placeNativeFormalDisc v W) :
    ‖nativeZ W (T + B) - nativeZ W (T + C)‖ = ‖nativeZ W B - nativeZ W C‖ :=
  (nativeFormalDisc_add_isometry_of_algClosed
    (IsAlgClosed.lift : K →ₐ[ℚ_[p]] ℂ_[p]).toRingHom
    (v.norm_algHom (IsAlgClosed.lift : K →ₐ[ℚ_[p]] ℂ_[p])) W).2.2 T B C hT hB hC

private theorem finitePlacePointDist_add_left (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (T P Q : W.toAffine.Point) :
    finitePlacePointDist v W (T + P) (T + Q) = finitePlacePointDist v W P Q := by
  unfold finitePlacePointDist
  rw [show T + P - (T + Q) = P - Q by abel]

theorem finitePlacePointDist_self (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (P : W.toAffine.Point) : finitePlacePointDist v W P P = 0 := by
  unfold finitePlacePointDist
  rw [sub_self, ite_eq_left (placeNativeFormalDisc v W).zero_mem]
  simp [nativeZ]

theorem finitePlacePointDist_comm (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (P Q : W.toAffine.Point) : finitePlacePointDist v W P Q = finitePlacePointDist v W Q P := by
  let H := placeNativeFormalDisc v W
  have hS : Q - P = -(P - Q) := by abel
  by_cases h : P - Q ∈ H
  · have h' : Q - P ∈ H := hS ▸ H.neg_mem h
    unfold finitePlacePointDist
    rw [ite_eq_left h, ite_eq_left h', hS]
    have he := nativeFormalDisc_isometry v W (-(P-Q)) (P-Q) 0 (H.neg_mem h) h H.zero_mem
    have h0 : nativeZ W 0 = 0 := rfl
    rw [neg_add_cancel, add_zero, h0, zero_sub, sub_zero, norm_neg] at he
    exact he.symm
  · have h' : Q - P ∉ H := by
      intro hh
      have hn := H.neg_mem hh
      rw [show -(Q-P) = P-Q by abel] at hn
      exact h hn
    unfold finitePlacePointDist
    rw [ite_eq_right h, ite_eq_right h']

theorem finitePlacePointDist_ultrametric (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (P Q R : W.toAffine.Point) :
    finitePlacePointDist v W P R ≤ max (finitePlacePointDist v W P Q) (finitePlacePointDist v W Q R) := by
  let H := placeNativeFormalDisc v W
  by_cases hA : P - Q ∈ H
  · by_cases hB : Q - R ∈ H
    · have hsum : (P - Q) + (Q - R) = P - R := by abel
      have hS : P - R ∈ H := hsum ▸ H.add_mem hA hB
      unfold finitePlacePointDist
      rw [ite_eq_left hS, ite_eq_left hA, ite_eq_left hB]
      have he := nativeFormalDisc_isometry v W (P-Q) (Q-R) 0 hA hB H.zero_mem
      have h0 : nativeZ W 0 = 0 := rfl
      rw [hsum, add_zero, h0, sub_zero] at he
      have hh := IsUltrametricDist.norm_add_le_max (nativeZ W (P - R) - nativeZ W (P-Q))
        (nativeZ W (P-Q))
      rw [sub_add_cancel, he, max_comm] at hh
      exact hh
    · have hq : finitePlacePointDist v W Q R = 1 := ite_eq_right hB
      rw [hq]
      exact (finitePlacePointDist_le_one v W P R).trans (le_max_right ..)
  · unfold finitePlacePointDist
    rw [ite_eq_right hA]
    exact (finitePlacePointDist_le_one v W P R).trans (le_max_left ..)

theorem finitePlacePointDist_eq_zero (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    {P Q : W.toAffine.Point} (h : finitePlacePointDist v W P Q = 0) : P = Q := by
  unfold finitePlacePointDist at h
  split at h
  · exact sub_eq_zero.mp (nativeZ_eq_zero_of_identity_imp v W _
      (by assumption) (norm_eq_zero.mp h))
  · norm_num at h

@[instance_reducible]
def finitePlacePointMetric (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O] :
    MetricSpace W.toAffine.Point where
  dist := finitePlacePointDist v W
  dist_self := finitePlacePointDist_self v W
  dist_comm := finitePlacePointDist_comm v W
  dist_triangle P Q R := (finitePlacePointDist_ultrametric v W P Q R).trans
    (max_le_add_of_nonneg (by unfold finitePlacePointDist; split <;> positivity)
      (by unfold finitePlacePointDist; split <;> positivity))
  eq_of_dist_eq_zero := finitePlacePointDist_eq_zero v W

theorem finitePlacePointMetric_topologicalGroup (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] :
    letI : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
    IsTopologicalAddGroup W.toAffine.Point := by
  let : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
  have hadd : LipschitzWith 1 (fun x : W.toAffine.Point × W.toAffine.Point ↦ x.1 + x.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    change finitePlacePointDist v W (x.1 + x.2) (y.1 + y.2) ≤
      max (finitePlacePointDist v W x.1 y.1) (finitePlacePointDist v W x.2 y.2)
    apply (finitePlacePointDist_ultrametric v W _ (y.1 + x.2) _).trans
    have h₁ := finitePlacePointDist_add_left v W x.2 x.1 y.1
    rw [add_comm x.2 x.1, add_comm x.2 y.1] at h₁
    rw [h₁, finitePlacePointDist_add_left v W y.1 x.2 y.2]
  have hneg : Isometry (fun x : W.toAffine.Point ↦ -x) := by
    apply Isometry.of_dist_eq
    intro P Q
    change finitePlacePointDist v W (-P) (-Q) = finitePlacePointDist v W P Q
    have h := finitePlacePointDist_add_left v W (P+Q) (-P) (-Q)
    rw [show P+Q+(-P) = Q by abel, show P+Q+(-Q) = P by abel] at h
    exact h.symm.trans (finitePlacePointDist_comm v W Q P)
  let : ContinuousAdd W.toAffine.Point := ⟨hadd.continuous⟩
  let : ContinuousNeg W.toAffine.Point := ⟨hneg.continuous⟩
  exact ⟨⟩

private def finitePlaceIdentityChart (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) :
    W.toAffine.Point :=
  (nativeSmoothFiberAtlas W 0 t).val

private theorem finitePlaceIdentityChart_mem (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) :
    finitePlaceIdentityChart v W t ∈ placeNativeFormalDisc v W :=
  (nativeSmoothSpecializes_zero_iff W _).mp (nativeSmoothFiberAtlas W 0 t).property

private theorem finitePlaceIdentityChart_range (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    Set.range (finitePlaceIdentityChart v W) = (placeNativeFormalDisc v W : Set W.toAffine.Point) := by
  ext P
  constructor
  · rintro ⟨t, rfl⟩
    exact finitePlaceIdentityChart_mem v W t
  · intro hP
    let Q : NativeSmoothFiber W 0 := ⟨P, (nativeSmoothSpecializes_zero_iff W _).mpr hP⟩
    exact ⟨(nativeSmoothFiberAtlas W 0).symm Q,
      congrArg Subtype.val ((nativeSmoothFiberAtlas W 0).apply_symm_apply Q)⟩

private theorem finitePlaceIdentityChart_parameter (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) :
    nativeZ W (finitePlaceIdentityChart v W t) = (t.val : K) := by
  have h := nativeSmoothFiberParameter_atlas_inv W 0 (nativeSmoothFiberAtlas W 0 t)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private theorem finitePlaceIdentityChart_isometry (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    letI : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
    Isometry (finitePlaceIdentityChart v W) := by
  let : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
  let H := placeNativeFormalDisc v W
  let chart := finitePlaceIdentityChart v W
  have hchart := finitePlaceIdentityChart_mem v W
  have hpara (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) :
      nativeZ W (chart t) = (t.val : K) := finitePlaceIdentityChart_parameter v W t
  apply Isometry.of_dist_eq
  intro s t
  change finitePlacePointDist v W (chart s) (chart t) = dist s.val t.val
  unfold finitePlacePointDist
  rw [ite_eq_left (H.sub_mem (hchart s) (hchart t))]
  have h := nativeFormalDisc_isometry v W (-chart t) (chart s) (chart t)
    (H.neg_mem (hchart t)) (hchart s) (hchart t)
  have hz : nativeZ W 0 = 0 := rfl
  rw [show -chart t + chart s = chart s - chart t by
    rw [sub_eq_add_neg, add_comm], neg_add_cancel, hz, sub_zero, hpara, hpara] at h
  exact h.trans (dist_eq_norm s.val t.val).symm

/-- The usual formal parameter is an isometry on the actual identity disc. -/
theorem finitePlaceFormalDisc_nativeZ_isometry (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    letI : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
    Isometry (fun P : placeNativeFormalDisc v W ↦ nativeZ W P.val) := by
  let : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
  apply Isometry.of_dist_eq
  intro P Q
  have hp : P.val ∈ Set.range (finitePlaceIdentityChart v W) := by
    rw [finitePlaceIdentityChart_range v W]
    exact P.property
  have hq : Q.val ∈ Set.range (finitePlaceIdentityChart v W) := by
    rw [finitePlaceIdentityChart_range v W]
    exact Q.property
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  change dist (nativeZ W P.val) (nativeZ W Q.val) = dist P.val Q.val
  rw [← hs, ← ht, finitePlaceIdentityChart_parameter v W s, finitePlaceIdentityChart_parameter v W t]
  exact ((finitePlaceIdentityChart_isometry v W).dist_eq s t).symm

private theorem finitePlaceIdentityChart_compactSpace (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    CompactSpace {t : O // t ∈ nativeSmoothFiberChartSet W 0} := by
  have hB : nativeSmoothFiberChartSet W 0 = Metric.ball (0 : O) 1 := by
    ext t
    change t ∈ (IsLocalRing.maximalIdeal O : Set O) ↔ _
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    rw [← (residue_eq_zero_iff_norm (x := t)), IsLocalRing.residue_eq_zero_iff]
    rfl
  apply isCompact_iff_compactSpace.mp
  rw [hB]
  exact (IsUltrametricDist.isClosed_ball (0 : O) 1).isCompact

private def finitePlaceTranslatedChart (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (q : W.toAffine.Point ⧸ placeNativeFormalDisc v W)
    (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) : W.toAffine.Point :=
  q.out + finitePlaceIdentityChart v W t

private theorem finitePlaceTranslatedChart_cover (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (P : W.toAffine.Point) :
    ∃ q t, finitePlaceTranslatedChart v W q t = P := by
  let π := QuotientAddGroup.mk' (placeNativeFormalDisc v W)
  have hq : π (π P).out = π P := Quotient.out_eq' _
  have hdiff : P - (π P).out ∈ placeNativeFormalDisc v W :=
    QuotientAddGroup.eq_iff_sub_mem.mp hq.symm
  have hdiff' : P - (π P).out ∈ Set.range (finitePlaceIdentityChart v W) :=
    (finitePlaceIdentityChart_range v W).symm ▸ hdiff
  obtain ⟨t, he⟩ := hdiff'
  refine ⟨π P, t, ?_⟩
  change (π P).out + finitePlaceIdentityChart v W t = P
  rw [he, add_comm, sub_add_cancel]

private theorem finitePlaceTranslatedChart_isometry (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (q : W.toAffine.Point ⧸ placeNativeFormalDisc v W) :
    letI : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
    Isometry (finitePlaceTranslatedChart v W q) := by
  let : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
  apply Isometry.of_dist_eq
  intro x y
  let chart := finitePlaceIdentityChart v W
  change finitePlacePointDist v W (q.out + chart x) (q.out + chart y) = dist x y
  rw [finitePlacePointDist_add_left v W]
  exact (finitePlaceIdentityChart_isometry v W).dist_eq x y

/-- The genuine finite-place point group with its identity-disc metric is compact. -/
theorem finitePlacePointMetric_compact (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    letI : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
    CompactSpace W.toAffine.Point := by
  let : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
  let : Finite (W.toAffine.Point ⧸ placeNativeFormalDisc v W) :=
    nativeInftyCoset_finiteQuotient W _ (fun _ h ↦ h)
  let : CompactSpace {t : O // t ∈ nativeSmoothFiberChartSet W 0} :=
    finitePlaceIdentityChart_compactSpace v W
  have hall : (⋃ q, Set.range (finitePlaceTranslatedChart v W q)) = Set.univ := by
    ext P
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact finitePlaceTranslatedChart_cover v W P
  exact ⟨hall ▸ isCompact_iUnion
    (fun q ↦ isCompact_range (finitePlaceTranslatedChart_isometry v W q).continuous)⟩

open MeasureTheory

/-- The ambient coordinate Borel structure agrees with the genuine compact group metric. -/
theorem finitePlacePointMetric_borel_eq_ambient (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    letI : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
    borel W.toAffine.Point = nativePointAmbientBorel W := by
  let : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
  let H := placeNativeFormalDisc v W
  let B := nativeSmoothFiberChartSet W 0
  let : CompactSpace {t : O // t ∈ B} := finitePlaceIdentityChart_compactSpace v W
  let : Finite (W.toAffine.Point ⧸ H) := nativeInftyCoset_finiteQuotient W H (fun _ h ↦ h)
  let F := finitePlaceTranslatedChart v W
  let : MeasurableSpace O := borel O
  let : BorelSpace O := ⟨rfl⟩
  have hBorel (q : W.toAffine.Point ⧸ H) :
      @MeasurableEmbedding _ W.toAffine.Point inferInstance (borel W.toAffine.Point) (F q) := by
    let : MeasurableSpace W.toAffine.Point := borel _
    let : BorelSpace W.toAffine.Point := ⟨rfl⟩
    exact (finitePlaceTranslatedChart_isometry v W q).isClosedEmbedding.measurableEmbedding
  have hAmbient (q : W.toAffine.Point ⧸ H) :
      @MeasurableEmbedding _ W.toAffine.Point inferInstance (nativePointAmbientBorel W) (F q) := by
    let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    let e : W.toAffine.Point ≃ᵐ W.toAffine.Point :=
      ⟨Equiv.addLeft q.out, measurable_nativePointAmbientTranslate W q.out,
        measurable_nativePointAmbientTranslate W (-q.out)⟩
    have hchartMeas : MeasurableEmbedding (finitePlaceIdentityChart v W) := by
      let Goal (m : MeasurableSpace O) : Prop :=
        letI : MeasurableSpace O := m
        MeasurableEmbedding (fun t : {t : O // t ∈ B} ↦ (nativeSmoothFiberAtlas W 0 t).val)
      change Goal (borel O)
      rw [borel_comap]
      exact nativeSmoothFiberAtlas_ambient_measurableEmbedding W 0
    exact e.measurableEmbedding.comp hchartMeas
  ext s
  have hs : s = ⋃ q, F q '' (F q ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,t,ht⟩ := finitePlaceTranslatedChart_cover v W x
      refine Set.mem_iUnion.mpr ⟨q,t, ?_, ht⟩
      change finitePlaceTranslatedChart v W q t ∈ s
      rwa [ht]
    · intro hx
      obtain ⟨q,t,ht,rfl⟩ := Set.mem_iUnion.mp hx
      exact ht
  constructor
  · intro h
    let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    have hm (q) : @MeasurableSet _ inferInstance (F q ⁻¹' s) :=
      @MeasurableEmbedding.measurable _ _ inferInstance (borel W.toAffine.Point) _ (hBorel q) s h
    have hUnion : MeasurableSet (⋃ q, F q '' (F q ⁻¹' s)) :=
      MeasurableSet.iUnion fun q ↦ (hAmbient q).measurableSet_image' (hm q)
    rwa [← hs] at hUnion
  · intro h
    let : MeasurableSpace W.toAffine.Point := borel W.toAffine.Point
    have hm (q) : @MeasurableSet _ inferInstance (F q ⁻¹' s) :=
      @MeasurableEmbedding.measurable _ _ inferInstance (nativePointAmbientBorel W) _ (hAmbient q) s h
    have hUnion : MeasurableSet (⋃ q, F q '' (F q ⁻¹' s)) :=
      MeasurableSet.iUnion fun q ↦ (hBorel q).measurableSet_image' (hm q)
    rwa [← hs] at hUnion


end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end

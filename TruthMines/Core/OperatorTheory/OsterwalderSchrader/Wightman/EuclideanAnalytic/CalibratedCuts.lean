module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CalibratedMasks

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

def cutMaskJet (m p : ℕ) (τ : ℝ) : ℝ :=
  max 1 (32*((m*4:ℕ):ℝ)*(((m*4:ℕ):ℝ)+1)*(((m+m)*p:ℕ)+1:ℝ)/(τ/4))

/-- E0' mode cost of the actual calibrated positive-time cutoff. -/
def physicalCutModeBudget (m p : ℕ) (A b R τ : ℝ) : ℝ :=
  physicalModeBudget p m A b (3*R+1) (cutMaskJet m p τ)

def cutFourierBudget (m n p : ℕ) (A b R τ : ℝ)
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) : ℝ :=
  let j := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
  let k := ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖
  let B₁ := physicalCutModeBudget m p A b R τ
  let B₂ := physicalCutModeBudget n p A b R τ
  ((B₁*(1+j*k)^(m*p))*(B₂*(1+j*k)^(n*p))) *
    (∑' j : KVec ((m+n)*4), ∏ i, intWeight (j i))

/-- An actual uniform-order estimate in every suffix direction, on the
same nonseparated E0' test distribution, with calibrated cutoff data. -/
theorem corrected_E0_rotated_suffix_calibrated {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {m n : ℕ} (X : Tuples ((m+1)+(n+1))) (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
      (hQ : LinearMap.det Q.toLinearEquiv.toLinearMap = 1) {τ R : ℝ}
      (hτ : 0 < τ) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j, i < j → τ ≤ (Q (X j)) 0-(Q (X i)) 0),
      ∃ (a : Euclidean4) (s : ℝ)
        (L : Eucl (((m+1)+(n+1))*4) ≃L[ℝ] Eucl (((m+1)+(n+1))*4))
        (α : Eucl (((m+1)+(n+1))*4)),
        τ/4 ≤ s ∧ ‖a‖ ≤ R ∧ s ≤ R/2 ∧
        (∀ x, L x = (τ/4) • x) ∧ ‖L.symm.toContinuousLinearMap‖ ≤ (τ/4)⁻¹ ∧
        ∀ (φ : Test ((m+1)+(n+1))) (j : ℕ),
          tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ Metric.closedBall X (τ/256) →
          tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ {x | strictChronological x} →
          let v := slotRotation ((m+1)+(n+1)) Q.symm (shiftSecondBlock (m+1) (n+1) 1)
          let f₀ := affinePull (L.trans (cutCoordEquiv _).symm) ((cutCoordEquiv _).symm α)
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat _).symm
                (chartTest (m+1) (n+1) Q a s φ))
          (tsupport (f₀ : Eucl (((m+1)+(n+1))*4) → ℂ) ⊆ TruthMines.Core.Geometry.openUnitCube (((m+1)+(n+1))*4)) ∧
          ‖F ((m+1)+(n+1)) (fun _ => PUnit.unit)
              (((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ)‖ ≤
            j.factorial * (cutFourierBudget (m+1) (n+1) p A b R τ L *
              weightedTorusCost f₀ ((m+1)*p+(n+1)*p)) / (s/2)^j := by
  obtain ⟨p,A,b,_,hA,hb,hExact⟩ := corrected_quantized_mode_explicit h
  refine ⟨p,A,b,hA,hb,?_⟩
  intro m n X Q hQ τ R hτ hR hX hGap
  obtain ⟨a,s,hs,hsR,ha,hY,hL₁,hL₂,hR₁,hR₂⟩ := calibrated_rotated_cut_center Q X hτ hR hX hGap
  let Y := chartPoint (m := m+1) (n := n+1) Q a s X
  let N₁ := ((m+1)+(m+1))*p
  let N₂ := ((n+1)+(n+1))*p
  let K := Metric.closedBall Y ((τ/4)/64)
  obtain ⟨l,r,L,α,hl,hr,hlS,hrS,hlJ,hrJ,hplateau,hScale,hInv,hCell⟩ :=
    calibrated_physical_cut_geometry Y (show 0 < τ/4 by positivity) hL₁ hL₂ hR₁ hR₂ N₁ N₂
  let J := chartPoint (m := m+1) (n := n+1) Q a s
  let KX := Metric.closedBall X (τ/256)
  have hlocal : J '' KX ⊆ K := by
    rintro y ⟨x,hx,rfl⟩
    change dist (J x) (J X) ≤ (τ/4)/64
    dsimp only [J]
    rw [chartPoint_dist_preserved,show (τ/4)/64 = τ/256 by ring]
    exact Metric.mem_closedBall.mp hx
  have hll (x : Tuples (m+1)) (hx : x ∈ tsupport (l : Tuples (m+1) → ℂ)) :
      ‖x‖ ≤ 3*R+1 := by
    have hd := Metric.mem_closedBall.mp (hlS hx)
    rw [dist_eq_norm] at hd
    have hy : ‖cutL Y‖ ≤ (5/2:ℝ)*R := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change ‖timeFlip (Y (Fin.castAdd (n+1) i.rev))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact hY _
    have hh := norm_add_le (x-cutL Y) (cutL Y)
    rw [sub_add_cancel] at hh
    linarith
  have hrr (x : Tuples (n+1)) (hx : x ∈ tsupport (r : Tuples (n+1) → ℂ)) :
      ‖x‖ ≤ 3*R+1 := by
    have hd := Metric.mem_closedBall.mp (hrS hx)
    rw [dist_eq_norm] at hd
    have hy : ‖cutR Y‖ ≤ (5/2:ℝ)*R := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      exact hY _
    have hh := norm_add_le (x-cutR Y) (cutR Y)
    rw [sub_add_cancel] at hh
    linarith
  have hRad : 1 ≤ 3*R+1 := by linarith
  have hJet (k : ℕ) : 1 ≤ cutMaskJet k p τ := le_max_left _ _
  have hBoundL (j : ℕ) (hj : j ≤ N₁) (x : Tuples (m+1)) :
      ‖iteratedFDeriv ℝ j (l : Tuples (m+1) → ℂ) x‖ ≤ (cutMaskJet (m+1) p τ)^j := by
    refine (hlJ j hj x).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact le_max_right _ _
  have hBoundR (j : ℕ) (hj : j ≤ N₂) (x : Tuples (n+1)) :
      ‖iteratedFDeriv ℝ j (r : Tuples (n+1) → ℂ) x‖ ≤ (cutMaskJet (n+1) p τ)^j := by
    refine (hrJ j hj x).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact le_max_right _ _
  have hPL := quantitative_mode_envelope_from_E0 h (@hExact) l hl (3*R+1) _ hRad (hJet _) hll hBoundL
  have hPR := quantitative_mode_envelope_from_E0 h (@hExact) r hr (3*R+1) _ hRad (hJet _) hrr hBoundR
  have hE := compact_physical_gap_explicit h.reflectedTimeData K l r hl hr hplateau L α hCell
    ((m+1)*p) ((n+1)*p) (physicalModeBudget p (m+1) A b (3*R+1) (cutMaskJet (m+1) p τ))
    (physicalModeBudget p (n+1) A b (3*R+1) (cutMaskJet (n+1) p τ))
    (by unfold physicalModeBudget cutMaskJet; positivity) (by unfold physicalModeBudget cutMaskJet; positivity) hPL hPR
  refine ⟨a,s,L,α,hs,ha,hsR,hScale,hInv,?_⟩
  intro φ j hφ hφord v f₀
  let ψ := chartTest (m+1) (n+1) Q a s φ
  have hψ : tsupport (ψ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ K :=
    (chartTest_tsupport_subset Q a s (isCompact_closedBall _ _) φ hφ).trans hlocal
  refine ⟨?_,?_⟩
  · have hcell : IsClosed {x | L x + α ∈ canonicalAbsoluteCoords ((m+1)+(n+1)) '' K} :=
      ((isCompact_closedBall _ _).image (canonicalAbsoluteCoords _).continuous).isClosed.preimage
        (L.continuous.add continuous_const)
    have he : (f₀ : Eucl (((m+1)+(n+1))*4) → ℂ) =
        fun x => ψ ((canonicalAbsoluteCoords _).symm (L x+α)) := by
      funext x
      simp only [f₀, affinePull_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, ContinuousLinearEquiv.trans_apply, map_add]
      rfl
    have hin : Function.support (f₀ : Eucl (((m+1)+(n+1))*4) → ℂ) ⊆
        {x | L x + α ∈ canonicalAbsoluteCoords ((m+1)+(n+1)) '' K} := by
      intro x hx
      change L x+α ∈ canonicalAbsoluteCoords _ '' K
      refine ⟨_, hψ (subset_tsupport _ ?_), (canonicalAbsoluteCoords _).apply_symm_apply _⟩
      change f₀ x ≠ 0 at hx
      have hh := congrFun he x
      rwa [hh] at hx
    refine (closure_minimal hin hcell).trans ?_
    intro x hx
    apply hCell
    obtain ⟨y, hy, heq⟩ := hx
    exact ⟨y,Or.inl hy,heq⟩
  · obtain ⟨H,hHol,_,hReal,hB⟩ := hE ψ hψ
    let D := F ((m+1)+(n+1)) (fun _ => PUnit.unit)
    let u := shiftSecondBlock (m+1) (n+1) 1
    have hre (t : ℝ) (ht : 0 < t) : H (t:ℂ) = D (ψ.compSubConstCLM ℂ (t•u)) := by
      let t' : ℝ≥0 := ⟨t, ht.le⟩
      change H (realComplex t') = _
      rw [hReal, jointAdvance]
      change D (ψ.compSubConstCLM ℂ (shiftSecondBlock (m+1) (n+1) t)) = _
      rw [physical_shift_eq_smul]
    have hbs := complex_cut_derivative_bounds_tested D ψ u hHol hre hB
      (show 0 < s/2 by linarith) (show s/2 < s by linarith) j
    rw [← physical_shift_eq_smul, show u = shiftSecondBlock (m+1) (n+1) 1 from rfl,
      chartTest_direction_powers, chartTest_advances_to_centered] at hbs
    let φj := ((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ
    have hφj : tsupport (φj : Tuples ((m+1)+(n+1)) → ℂ) ⊆ {x | strictChronological x} := by
      dsimp only [φj]
      rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
      exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hφord
    have hf := collisionFlat_of_chronological_support φj hφj
    change ‖F _ (fun _ => PUnit.unit) φj‖ ≤ _
    rw [h.rotations _ _ φj hf Q.symm (det_rotation_symm hQ),
      h.translations _ _ (rotateTest _ Q.symm φj) (collisionFlat_rotation hf Q.symm) (-a)]
    exact hbs

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut

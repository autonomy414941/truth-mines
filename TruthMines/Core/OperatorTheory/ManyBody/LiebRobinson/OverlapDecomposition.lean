module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition.Quantitative

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MetricSpace ι]
  {d : ι → ℕ} {a b : ℝ}

/-- Haah–Hastings–Kothari–Low overlap decomposition for physical finite-volume
interactions, with an explicit degree-uniform bound from the true LR rate. -/
theorem physical_overlap_decomposition (Φ : Interaction d a b) (G : SimpleGraph ι)
    [DecidableRel G.Adj] (D J₀ : ℝ) :
    a ≤ b → (∀ i, 0 < d i) → 1 ≤ D → 0 ≤ J₀ →
    (∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D) →
    (∀ i j, G.Adj i j → dist i j ≤ 1) →
    (∀ r ∈ Icc a b, ∀ i, Φ.pairStrength i i r ≤ J₀) →
    (∀ r ∈ Icc a b, ∀ (Z : Finset ι) (i j : ι), i ∈ Z → j ∈ Z → i ≠ j →
        ¬G.Adj i j → Φ.term Z r = 0) →
    ∀ (A B C : Finset ι), Disjoint A B → Disjoint (A ∪ B) C →
      ∃ UAB UB UBC UABC : ℝ → ℝ → SpinOp d,
        IsPropagator (restrictRegion Φ (A ∪ B)) UAB ∧
        IsPropagator (restrictRegion Φ B) UB ∧
        IsPropagator (restrictRegion Φ (B ∪ C)) UBC ∧
        IsPropagator (restrictRegion Φ (A ∪ B ∪ C)) UABC ∧
        (∀ v w, v ∈ Icc a b → w ∈ Icc a b →
          SupportedOn (A ∪ B) (UAB v w) ∧ SupportedOn B (UB v w) ∧
          SupportedOn (B ∪ C) (UBC v w) ∧ SupportedOn (A ∪ B ∪ C) (UABC v w)) ∧
        ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b → s ≤ t →
          ∀ R : ℝ, 0 ≤ R → (∀ x ∈ A, ∀ y ∈ C, R ≤ dist x y) →
            let T := t - s
            ‖UAB t s * star (UB t s) * UBC t s - UABC t s‖ ≤
              (2 + (D + 1) * J₀ * T * Real.exp (24 * J₀ * D * Real.exp 1 * T)) *
                Real.exp (2 - R) *
                  (∫ r in s..t, ∑ Z ∈ boundarySupports (A ∪ B) C, ‖Φ.term Z r‖) := by
  intro hab hd hD hJ₀ hDeg hDist hBudget hLocal A B C _ hDisj
  let ΦAB := restrictRegion Φ (A ∪ B)
  let ΦB := restrictRegion Φ B
  let ΦBC := restrictRegion Φ (B ∪ C)
  let ΦABC := restrictRegion Φ (A ∪ B ∪ C)
  have hBudgetB (u : ℝ) (hu : u ∈ Icc a b) (i : ι) : ΦB.pairStrength i i u ≤ J₀ :=
    (restrictRegion_pairStrength_le Φ B i i u).trans (hBudget u hu i)
  have hLocalB (u : ℝ) (hu : u ∈ Icc a b) (Z : Finset ι) (i j : ι)
      (hi : i ∈ Z) (hj : j ∈ Z) (hij : i ≠ j) (hn : ¬G.Adj i j) :
      ΦB.term Z u = 0 := by
    simp only [ΦB, restrictRegion, hLocal u hu Z i j hi hj hij hn, ite_self]
  obtain ⟨K₀, hK₀, hRow, hKpos, hConv, hRate⟩ :=
    CorrelationLightCone.nearest_neighbor_rate G ΦB D 1 J₀ hD (by norm_num)
      hJ₀ hDeg hDist hBudgetB hLocalB
  let K := fun x y => Real.exp (-(1 : ℝ) * dist x y) * K₀ x y
  have hK (i j : ι) : 0 < K i j ∧ K i j = K j i := by
    refine ⟨hKpos i j, ?_⟩
    dsimp only [K]
    rw [dist_comm i j, (hK₀ i j).2]
  obtain ⟨UB, hUB, hLR⟩ := ΦB.finite_volume_lieb_robinson hab hd K 12 (by norm_num) hK hConv
  obtain ⟨UAB, hUAB, _⟩ := ΦAB.exists_propagator hab
  obtain ⟨UBC, hUBC, _⟩ := ΦBC.exists_propagator hab
  obtain ⟨UABC, hUABC, _⟩ := ΦABC.exists_propagator hab
  have hSupport (X : Finset ι) (U : ℝ → ℝ → SpinOp d)
      (hU : IsPropagator (restrictRegion Φ X) U) {v w : ℝ}
      (hv : v ∈ Icc a b) (hw : w ∈ Icc a b) : SupportedOn X (U v w) := by
    obtain ⟨V, hV, _, hVsupport⟩ := Φ.exists_internal_propagator hab hd X
    have hGen : (restrictRegion Φ X).hamiltonian = Φ.internal X :=
      funext (restrictRegion_hamiltonian Φ X)
    have hV' : IsPropagator (restrictRegion Φ X) V := by
      change IsMatrixPropagator ((restrictRegion Φ X).hamiltonian) a b V
      rw [hGen]
      exact hV
    rw [propagator_eq_of_same_generator hU hV'
      (restrictRegion Φ X).isHermitian_hamiltonian hw hv]
    exact hVsupport v w
  refine ⟨UAB, UB, UBC, UABC, hUAB, hUB, hUBC, hUABC, ?_, ?_⟩
  · exact fun v w hv hw => ⟨hSupport (A ∪ B) UAB hUAB hv hw, hSupport B UB hUB hv hw,
      hSupport (B ∪ C) UBC hUBC hv hw, hSupport (A ∪ B ∪ C) UABC hUABC hv hw⟩
  intro t s ht hs hst R _ hsep
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  let T := t - s
  let E := Real.exp (2 - R)
  let amp := (D + 1) * J₀ * T * Real.exp (24 * J₀ * D * Real.exp 1 * T)
  let W : ℝ → SpinOp d := fun r => UAB r s * star (UB r s)
  let rightGen : ℝ → SpinOp d := fun r => ΦBC.hamiltonian r - ΦB.hamiltonian r
  let defect : ℝ → SpinOp d := fun r =>
    ΦABC.hamiltonian r - (ΦAB.hamiltonian r + W r * rightGen r * star (W r))
  let budget := fun r => ∑ Z ∈ boundarySupports (A ∪ B) C, ‖Φ.term Z r‖
  change ‖W t * UBC t s - UABC t s‖ ≤ (2 + amp) * E * (∫ r in s..t, budget r)
  have hamp : 0 ≤ amp := by
    have hT : 0 ≤ T := sub_nonneg.mpr hst
    have hDp : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 1).trans hD
    dsimp only [amp]
    positivity
  have hWu (r : ℝ) (hr : r ∈ Icc a b) : W r ∈ Matrix.unitaryGroup (SpinWord d) ℂ :=
    (Matrix.unitaryGroup (SpinWord d) ℂ).mul_mem
      (hUAB.unitary r hr s hs) (Unitary.star_mem (hUB.unitary r hr s hs))
  have hDef : ‖W t * UBC t s - UABC t s‖ ≤ ∫ r in s..t, ‖defect r‖ :=
    overlap_evolution_error_le hUAB hUB hUBC hUABC ΦAB.continuousOn_hamiltonian
      ΦB.continuousOn_hamiltonian ΦBC.continuousOn_hamiltonian ΦABC.continuousOn_hamiltonian
      ΦB.isHermitian_hamiltonian ΦABC.isHermitian_hamiltonian hs ht hst
  have hBCdis : Disjoint B C := Finset.disjoint_left.mpr fun z hz hzC =>
    (Finset.disjoint_left.mp hDisj) (Finset.mem_union_right A hz) hzC
  have hFixed (r : ℝ) (hr : r ∈ Icc a b) (Z : Finset ι) (hZ : Z ⊆ C) :
      W r * Φ.term Z r * star (W r) = Φ.term Z r := by
    let O := Φ.term Z r
    have hO : SupportedOn C O := (Φ.supported_term Z r hr).mono hZ
    have hComAB (u : ℝ) (hu : u ∈ Icc a b) : Commute (ΦAB.hamiltonian u) O := by
      change Commute ((restrictRegion Φ (A ∪ B)).hamiltonian u) O
      rw [restrictRegion_hamiltonian]
      exact (Φ.supportedOn_internal (A ∪ B) u hu).commute hO hDisj
    have hComB (u : ℝ) (hu : u ∈ Icc a b) : Commute (ΦB.hamiltonian u) O := by
      change Commute ((restrictRegion Φ B).hamiltonian u) O
      rw [restrictRegion_hamiltonian]
      exact (Φ.supportedOn_internal B u hu).commute hO hBCdis
    have h₁ := propagator_commutes_of_generator_commutes hUAB ΦAB.isHermitian_hamiltonian
      O hComAB hs hr
    have h₂ := propagator_commutes_of_generator_commutes hUB ΦB.isHermitian_hamiltonian
      O hComB hs hr
    have h₂star : Commute (star (UB r s)) O := by
      have h := congrArg star h₂.eq
      rw [star_mul, star_mul, show star O = O from Φ.isHermitian_term Z r hr] at h
      exact h.symm
    have hW : W r * O = O * W r := (h₁.mul_left h₂star).eq
    change W r * O * star (W r) = O
    rw [hW, mul_assoc, Unitary.mul_star_self_of_mem (hWu r hr), mul_one]
  have hPoint (r : ℝ) (hr : r ∈ Icc s t) : ‖defect r‖ ≤ (2 + amp) * E * budget r := by
    have hra : r ∈ Icc a b := hsub hr
    let p := ∑ Z ∈ directSupports A B C, ‖Φ.term Z r‖
    let q := ∑ Z ∈ boundarySupports B C, ‖Φ.term Z r‖
    let er := ∑ Z ∈ directSupports A B C, Φ.term Z r
    let ec := ∑ Z ∈ boundarySupports B C, (W r * Φ.term Z r * star (W r) - Φ.term Z r)
    have hpart : budget r = q + p := boundary_budget_split Φ hDisj r
    have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hbudget : 0 ≤ budget r := hpart ▸ add_nonneg hq hp
    have hdir : ΦABC.hamiltonian r - (ΦAB.hamiltonian r + rightGen r) = er :=
      direct_hamiltonian_difference Φ hDisj r
    have hcross : W r * rightGen r * star (W r) - rightGen r = ec :=
      crossing_conjugation_difference Φ B C (W r) r (hFixed r hra)
    have hEq : defect r = er - ec := by
      rw [← hdir, ← hcross]
      dsimp only [defect]
      abel
    by_cases hNear : R ≤ 2
    · have hnormDir : ‖er‖ ≤ p := norm_sum_le _ _
      have hnormCross : ‖ec‖ ≤ 2 * q := by
        refine (norm_sum_le _ _).trans ?_
        dsimp only [q]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro Z _
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_reverse_unitary_conjugate (hWu r hra), two_mul]
      have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hNear)
      calc
        _ ≤ ‖er‖ + ‖ec‖ := hEq ▸ norm_sub_le _ _
        _ ≤ p + 2 * q := add_le_add hnormDir hnormCross
        _ ≤ 2 * budget r := by rw [hpart]; linarith
        _ ≤ (2 + amp) * E * budget r :=
          mul_le_mul_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 + amp)])
            hbudget
    · have hFar : 2 < R := lt_of_not_ge hNear
      have her : er = 0 := Finset.sum_eq_zero fun Z hz =>
        direct_term_eq_zero Φ G hDist (hLocal r hra Z) hsep hFar hz
      have hcrossTerm (Z : Finset ι) (hz : Z ∈ boundarySupports B C) :
          ‖W r * Φ.term Z r * star (W r) - Φ.term Z r‖ ≤ amp * E * ‖Φ.term Z r‖ := by
        let O := Φ.term Z r
        let S : ℝ → SpinOp d := fun u => heisenberg UB u r (ΦAB.hamiltonian u - ΦB.hamiltonian u)
        let P := (D + 1) * J₀ * Real.exp (24 * J₀ * D * Real.exp 1 * T) * E * ‖O‖
        have hRel : ‖W r * O * star (W r) - O‖ ≤ ∫ u in s..r, ‖⁅S u, O⁆‖ :=
          relative_conj_error_le hUAB hUB ΦAB.continuousOn_hamiltonian ΦB.continuousOn_hamiltonian
            ΦAB.isHermitian_hamiltonian ΦB.isHermitian_hamiltonian O hs hra hr.1
        have hQr : ContinuousOn (fun u => UB u r) (Icc s r) := by
          intro u hu
          exact ((hUB.hasDerivWithinAt r hra u (Icc_subset_Icc hs.1 hra.2 hu)).mono
            (Icc_subset_Icc hs.1 hra.2)).continuousWithinAt
        have hSc : ContinuousOn S (Icc s r) :=
          (hQr.star.mul ((ΦAB.continuousOn_hamiltonian.sub ΦB.continuousOn_hamiltonian).mono
            (Icc_subset_Icc hs.1 hra.2))).mul hQr
        have hNormc : ContinuousOn (fun u => ‖⁅S u, O⁆‖) (Icc s r) :=
          ((hSc.mul continuousOn_const).sub (continuousOn_const.mul hSc)).norm
        have hBound (u : ℝ) (hu : u ∈ Icc s r) : ‖⁅S u, O⁆‖ ≤ P :=
          left_commutator_decay Φ G hFar hD hJ₀ hDeg hDist hBudget hLocal hsep hz
            K₀ hK₀ hRow UB hRate hLR hs ht hr hu
        have hInt : (∫ u in s..r, ‖⁅S u, O⁆‖) ≤ (∫ _u in s..r, P) :=
          intervalIntegral.integral_mono_on hr.1 (hNormc.intervalIntegrable_of_Icc hr.1)
            intervalIntegrable_const hBound
        have hP : 0 ≤ P := by
          have hDp : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 1).trans hD
          dsimp only [P, E]
          positivity
        calc
          _ ≤ (∫ _u in s..r, P) := hRel.trans hInt
          _ = (r - s) * P := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ T * P := mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 s) hP
          _ = _ := by dsimp only [P, O, amp]; ring
      have hnormCross : ‖ec‖ ≤ amp * E * q := by
        refine (norm_sum_le _ _).trans ?_
        dsimp only [q]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hcrossTerm
      rw [hEq, her, zero_sub, norm_neg]
      calc
        _ ≤ amp * E * q := hnormCross
        _ ≤ amp * E * budget r := mul_le_mul_of_nonneg_left
          (by rw [hpart]; linarith) (mul_nonneg hamp (Real.exp_pos _).le)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hbudget
  have hUABc : ContinuousOn (fun r => UAB r s) (Icc s t) := by
    intro r hr
    exact ((hUAB.hasDerivWithinAt s hs r (hsub hr)).mono hsub).continuousWithinAt
  have hUBc : ContinuousOn (fun r => UB r s) (Icc s t) := by
    intro r hr
    exact ((hUB.hasDerivWithinAt s hs r (hsub hr)).mono hsub).continuousWithinAt
  have hWc : ContinuousOn W (Icc s t) := hUABc.mul hUBc.star
  have hRightc : ContinuousOn rightGen (Icc s t) :=
    (ΦBC.continuousOn_hamiltonian.sub ΦB.continuousOn_hamiltonian).mono hsub
  have hDefc : ContinuousOn defect (Icc s t) :=
    (ΦABC.continuousOn_hamiltonian.mono hsub).sub
      ((ΦAB.continuousOn_hamiltonian.mono hsub).add ((hWc.mul hRightc).mul hWc.star))
  have hBudgetc : ContinuousOn budget (Icc s t) :=
    continuousOn_finsetSum _ fun Z _ => ((Φ.continuousOn_term Z).mono hsub).norm
  have hBc : ContinuousOn (fun r => (2 + amp) * E * budget r) (Icc s t) :=
    continuousOn_const.mul hBudgetc
  refine hDef.trans ((intervalIntegral.integral_mono_on hst
    (hDefc.norm.intervalIntegrable_of_Icc hst) (hBc.intervalIntegrable_of_Icc hst) hPoint).trans_eq ?_)
  exact intervalIntegral.integral_const_mul _ _

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

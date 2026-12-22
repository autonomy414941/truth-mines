module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition.Spatial
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition.Evolution

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace ι]
  {d : ι → ℕ} {a b : ℝ}

/-- The interaction-picture commutator used in the overlap argument is
controlled by the graph degree and the per-site interaction budget. -/
theorem left_commutator_decay
    (Φ : Interaction d a b) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {A B C Z : Finset ι} {R D J₀ : ℝ} (hR : 2 < R) (hD : 1 ≤ D) (hJ₀ : 0 ≤ J₀)
    (hDeg : ∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D)
    (hDist : ∀ i j, G.Adj i j → dist i j ≤ 1)
    (hBudget : ∀ u ∈ Icc a b, ∀ i, Φ.pairStrength i i u ≤ J₀)
    (hLocal : ∀ u ∈ Icc a b, ∀ (Y : Finset ι) (i j : ι), i ∈ Y → j ∈ Y → i ≠ j →
      ¬G.Adj i j → Φ.term Y u = 0)
    (hsep : ∀ x ∈ A, ∀ y ∈ C, R ≤ dist x y) (hZ : Z ∈ boundarySupports B C)
    (K₀ : ι → ι → ℝ) (hK₀ : ∀ i j, 0 < K₀ i j ∧ K₀ i j = K₀ j i)
    (hRow : ∀ i, ∑ j, K₀ i j ≤ 6) (UB : ℝ → ℝ → SpinOp d)
    (hRate : let K := fun x y => Real.exp (-(1 : ℝ) * dist x y) * K₀ x y
      ∀ v ∈ Icc a b, (restrictRegion Φ B).finiteRate K v ≤ J₀ * D * Real.exp 1)
    (hLR : let K := fun x y => Real.exp (-(1 : ℝ) * dist x y) * K₀ x y
      ∀ v w, v ∈ Icc a b → w ∈ Icc a b →
        ∀ (X Y : Finset ι), Disjoint X Y →
          ∀ (M N : SpinOp d), SupportedOn X M → SupportedOn Y N →
            ‖⁅heisenberg UB v w M, N⁆‖ ≤
              2 * ‖M‖ * ‖N‖ / 12 *
                (growth 12 ((restrictRegion Φ B).finiteRate K) (min w v) (max w v) - 1) *
                min (pairWeight K ((restrictRegion Φ B).boundary X) Y)
                  (pairWeight K X ((restrictRegion Φ B).boundary Y)))
    {s t r u : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hr : r ∈ Icc s t) (hu : u ∈ Icc s r) :
    ‖⁅heisenberg UB u r
        ((restrictRegion Φ (A ∪ B)).hamiltonian u - (restrictRegion Φ B).hamiltonian u),
        Φ.term Z r⁆‖ ≤
      (D + 1) * J₀ * Real.exp (24 * J₀ * D * Real.exp 1 * (t - s)) *
        Real.exp (2 - R) * ‖Φ.term Z r‖ := by
  by_cases hZn : Φ.term Z r = 0
  · simp [hZn, Ring.lie_def]
  let Ψ := restrictRegion Φ B
  let K := fun x y => Real.exp (-(1 : ℝ) * dist x y) * K₀ x y
  let I := leftSupports A B
  let O := Φ.term Z r
  let E := Real.exp (24 * J₀ * D * Real.exp 1 * (t - s))
  let c := (2 * ‖O‖ / 12) * E
  have hK (x y : ι) : 0 < K x y := mul_pos (Real.exp_pos _) (hK₀ x y).1
  have hSym (x y : ι) : K x y = K y x := by
    rw [show K x y = Real.exp (-(1 : ℝ) * dist x y) * K₀ x y from rfl,
      show K y x = Real.exp (-(1 : ℝ) * dist y x) * K₀ y x from rfl, dist_comm x y,
      (hK₀ x y).2]
  have hra : r ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 hr
  have hua : u ∈ Icc a b := Icc_subset_Icc hs.1 hra.2 hu
  have hsub : Icc u r ⊆ Icc a b := Icc_subset_Icc hua.1 hra.2
  have hCont : ContinuousOn (Ψ.finiteRate K) (Icc u r) :=
    (Ψ.finiteRate_continuousOn K hK).mono hsub
  have hInt : (∫ v in u..r, Ψ.finiteRate K v) ≤ (r - u) * (J₀ * D * Real.exp 1) := by
    have h : (∫ v in u..r, Ψ.finiteRate K v) ≤ (∫ _v in u..r, J₀ * D * Real.exp 1) :=
      intervalIntegral.integral_mono_on hu.2 (hCont.intervalIntegrable_of_Icc hu.2)
        intervalIntegrable_const (fun v hv => hRate v (hsub hv))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hJDE : 0 ≤ J₀ * D * Real.exp 1 := by
    exact mul_nonneg (mul_nonneg hJ₀ ((by norm_num : (0 : ℝ) ≤ 1).trans hD)) (Real.exp_pos _).le
  have hExpo : growth 12 (Ψ.finiteRate K) u r - 1 ≤ E := by
    refine (sub_le_self _ (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
    calc
      2 * 12 * (∫ v in u..r, Ψ.finiteRate K v) ≤ 2 * 12 * ((r - u) * (J₀ * D * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left hInt (by norm_num)
      _ ≤ 2 * 12 * ((t - s) * (J₀ * D * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [hu.1, hr.2]) hJDE) (by norm_num)
      _ = _ := by ring
  have hS (Y : Finset ι) (hY : Y ∈ I) (hYn : Φ.term Y u ≠ 0) :
      ∀ z ∈ Z, ∀ y ∈ Y, R - 2 ≤ dist z y :=
    left_right_term_separated Φ G hDist (fun w T hw => hLocal w hw T) hra hua hsep hY hZ hYn hZn
  have hc : 0 ≤ c := by dsimp only [c, E]; positivity
  have hw₀ (X Y : Finset ι) : 0 ≤ pairWeight K X Y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => (hK x y).le
  have hw (Y : Finset ι) :
      min (pairWeight K (Ψ.boundary Y) Z) (pairWeight K Y (Ψ.boundary Z)) ≤
        pairWeight K Z Y := by
    refine (min_le_left _ _).trans ?_
    calc
      _ ≤ pairWeight K Y Z := Finset.sum_le_sum_of_subset_of_nonneg (Ψ.boundary_subset Y)
        (fun y _ _ => Finset.sum_nonneg fun z _ => (hK y z).le)
      _ = _ := by
        unfold pairWeight
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => hSym y z
  have hTerm (Y : Finset ι) (hY : Y ∈ I) :
      ‖⁅heisenberg UB u r (Φ.term Y u), O⁆‖ ≤ c * (‖Φ.term Y u‖ * pairWeight K Z Y) := by
    by_cases hYn : Φ.term Y u = 0
    · simp [hYn, heisenberg, Ring.lie_def]
    · have hdYZ : Disjoint Y Z := Finset.disjoint_left.mpr fun y hy hz => by
        have h := hS Y hY hYn y hz y hy
        rw [dist_self] at h
        linarith
      have h := hLR u r hua hra Y Z hdYZ (Φ.term Y u) O
        (Φ.supported_term Y u hua) (Φ.supported_term Z r hra)
      rw [min_eq_right hu.2, max_eq_left hu.2] at h
      let m := min (pairWeight K (Ψ.boundary Y) Z) (pairWeight K Y (Ψ.boundary Z))
      let σ := 2 * ‖Φ.term Y u‖ * ‖O‖ / 12
      have hm : 0 ≤ m := le_min (hw₀ _ _) (hw₀ _ _)
      have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
      calc
        _ ≤ σ * (growth 12 (Ψ.finiteRate K) u r - 1) * m := h
        _ ≤ σ * E * m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpo hσ) hm
        _ ≤ σ * E * pairWeight K Z Y :=
          mul_le_mul_of_nonneg_left (hw Y) (mul_nonneg hσ (Real.exp_pos _).le)
        _ = _ := by dsimp only [σ, c]; ring
  obtain ⟨_, hNotB, _⟩ := mem_boundarySupports.mp hZ
  obtain ⟨z, hz, _⟩ := Finset.not_subset.mp hNotB
  have hcard : (Z.card : ℝ) ≤ D + 1 :=
    nonzero_term_card_le Φ G hDeg (hLocal r hra Z) hZn ⟨z, hz⟩
  have hW := attenuated_termWeight_le Φ K₀ I Z u R (fun z y => (hK₀ z y).1.le)
    hRow hJ₀ (hBudget u hua) hS
  change _ ≤ (D + 1) * J₀ * E * Real.exp (2 - R) * ‖O‖
  have hEq : ⁅heisenberg UB u r
      ((restrictRegion Φ (A ∪ B)).hamiltonian u - (restrictRegion Φ B).hamiltonian u), O⁆ =
      ∑ Y ∈ I, ⁅heisenberg UB u r (Φ.term Y u), O⁆ := by
    rw [left_hamiltonian_difference Φ A B u, heisenberg_sum]
    simp only [I, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  change ‖⁅heisenberg UB u r
    ((restrictRegion Φ (A ∪ B)).hamiltonian u - (restrictRegion Φ B).hamiltonian u), O⁆‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ∑ Y ∈ I, ‖⁅heisenberg UB u r (Φ.term Y u), O⁆‖ := norm_sum_le _ _
    _ ≤ ∑ Y ∈ I, c * (‖Φ.term Y u‖ * pairWeight K Z Y) := Finset.sum_le_sum hTerm
    _ = c * ∑ Y ∈ I, ‖Φ.term Y u‖ * pairWeight K Z Y := (Finset.mul_sum _ _ _).symm
    _ ≤ c * (Real.exp (2 - R) * ((Z.card : ℝ) * 6 * J₀)) := mul_le_mul_of_nonneg_left hW hc
    _ ≤ c * (Real.exp (2 - R) * ((D + 1) * 6 * J₀)) := by
      gcongr
    _ = _ := by dsimp only [c]; ring

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerScaleLimit

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWGrowthCoordinateComparison

private theorem axis_coordinate_eq {n : ℕ} (a b : Fin n × Fin 4) :
    coordinateAxis a b.1 b.2=if b=a then 1 else 0 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨p,q⟩
  by_cases h : p=i
  · subst p
    simp [coordinateAxis,EuclideanSpace.single, PiLp.single_apply]
  · have hc : (p,q)≠(i,j) := fun h' => h (congrArg Prod.fst h')
    simp [coordinateAxis,Function.update_of_ne h,hc]

private theorem coordinate_decompose {n : ℕ} (v : Fin n→Euclidean4) :
    v=∑ a : Fin n × Fin 4,v a.1 a.2 • coordinateAxis a := by
  classical
  ext i j
  simp only [Finset.sum_apply,Pi.smul_apply]
  change v i j = PiLp.projₗ (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4 => ℝ) j (∑ a : Fin n × Fin 4, v a.1 a.2 • coordinateAxis a i)
  rw [map_sum]
  change v i j=∑ a : Fin n × Fin 4,v a.1 a.2 * coordinateAxis a i j
  rw [Finset.sum_eq_single (i,j)]
  · simp [axis_coordinate_eq (b:=(i,j))]
  · intro a ha h
    rw [axis_coordinate_eq a (i,j),if_neg (Ne.symm h),mul_zero]
  · simp

/-- A coordinate-wise bound on the mixed derivative determines its
Fréchet operator norm, with the exact dimension-to-the-order factor. -/
theorem derivative_norm_osWeight_bound {n s b : ℕ} (f : Test n) (hb : b ≤ s)
    (x : Fin n→Euclidean4) :
    osWeight s x*‖iteratedFDeriv ℝ b (f : (Fin n→Euclidean4)→ℂ) x‖ ≤
      (4*(n:ℝ))^b*osGrowthNorm s f := by
  classical
  let T := iteratedFDeriv ℝ b (f : (Fin n→Euclidean4)→ℂ) x
  let M := osGrowthNorm s f/osWeight s x
  have hw : 0 < osWeight s x := by
    unfold osWeight
    exact pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have hM : 0 ≤ M := div_nonneg (osGrowthNorm_nonneg _ _) hw.le
  have hAxis (r : Fin b→Fin n × Fin 4) : ‖T (fun i=>coordinateAxis (r i))‖ ≤ M := by
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    exact osGrowthNorm_ge_weightedDerivative f hb x r
  have hOp : ‖T‖ ≤ (4*(n:ℝ))^b*M := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    let g (i : Fin b) (a : Fin n × Fin 4) := v i a.1 a.2 • coordinateAxis a
    have e : T v = ∑ r : Fin b→Fin n×Fin 4,
        (∏ i : Fin b,v i (r i).1 (r i).2) • T (fun i=>coordinateAxis (r i)) := by
      have hv : v=fun i=>∑ a,g i a := funext fun i=>coordinate_decompose (v i)
      conv_lhs => rw [hv]
      rw [show T (fun i=>∑ a,g i a) = ∑ r : Fin b→Fin n×Fin 4,T (fun i=>g i (r i)) from
        T.toMultilinearMap.map_sum g]
      apply Finset.sum_congr rfl
      intro r hr
      exact T.toMultilinearMap.map_smul_univ _ _
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have hTerm (r : Fin b→Fin n×Fin 4) :
        ‖(∏ i : Fin b,v i (r i).1 (r i).2) • T (fun i=>coordinateAxis (r i))‖ ≤
          (∏ i : Fin b,‖v i‖)*M := by
      rw [norm_smul,norm_prod]
      apply mul_le_mul _ (hAxis r) (norm_nonneg _) (by positivity)
      apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>?_ )
      exact (PiLp.norm_apply_le (v i (r i).1) (r i).2).trans (norm_le_pi_norm (v i) (r i).1)
    refine (Finset.sum_le_sum fun r _=>hTerm r).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (n:ℝ)*4=4*(n:ℝ) by ring]
    ring
  change osWeight s x*‖T‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hOp hw.le).trans_eq ?_
  dsimp [M]
  field_simp

private theorem norm_pow_le_osWeight {n a s : ℕ} (h : a ≤ s) (x : Fin n→Euclidean4) :
    ‖x‖^a ≤ osWeight s x := by
  let y := Real.sqrt (1+∑ i : Fin n,‖x i‖^2)
  have hy : 1 ≤ y := by
    dsimp [y]
    apply (Real.le_sqrt zero_le_one (by positivity)).2
    nlinarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>(sq_nonneg ‖x i‖))]
  have hB : ‖x‖ ≤ y := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hy)).2
    intro i
    dsimp [y]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    linarith [Finset.single_le_sum (f:=fun i : Fin n=>‖x i‖^2)
      (fun j _=>sq_nonneg ‖x j‖) (Finset.mem_univ i)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hB a).trans (pow_le_pow_right₀ hy h)

theorem Schwartz_seminorm_from_os_growth {n s a b : ℕ} (ha : a ≤ s) (hb : b ≤ s) (f : Test n) :
    SchwartzMap.seminorm ℂ a b f ≤ (4*(n:ℝ))^b*osGrowthNorm s f := by
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity [osGrowthNorm_nonneg s f])
  intro x
  exact (mul_le_mul_of_nonneg_right (norm_pow_le_osWeight ha x) (norm_nonneg _)).trans
    (derivative_norm_osWeight_bound f hb x)

#print axioms Schwartz_seminorm_from_os_growth
end OSWGrowthCoordinateComparison

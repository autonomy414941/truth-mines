module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Scalar Schwinger functions in a scaling limit

The growth weight and derivative order are those of Osterwalder--Schrader II,
(2.1) and (4.1). Reflection positivity specifies a genuine Hermitian
semidefinite form; the physical test space uses the existing OS radical
completion independently of a measured realization. No Wightman
reconstruction is asserted in this module.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology ContDiff SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
variable {I L : Type*} {l : Filter I} [l.NeBot]
variable {S : I → Family L} {F : Family L}

theorem vacuum_normalization_passes (h : PointwiseScaleConvergence S l F)
    (h0 : ∀ (w : Fin 0 → L) (f : Test 0), ∀ᶠ i in l, S i 0 w f = f 0) :
    ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0 :=
  fun w f => tendsto_nhds_unique (eval_limit h 0 w f)
    (tendsto_const_nhds.congr' ((h0 w f).mono fun _ hi => hi.symm))


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- A unit coordinate axis in the real spacetime coordinates of an ordered tuple. -/
noncomputable def coordinateAxis {n : ℕ} (a : Fin n × Fin 4) : Fin n → Euclidean4 :=
  Function.update 0 a.1 (EuclideanSpace.single a.2 1)

theorem norm_coordinateAxis_le {n : ℕ} (a : Fin n × Fin 4) : ‖coordinateAxis a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases h : j = a.1
  · subst j
    simp [coordinateAxis, EuclideanSpace.single, PiLp.norm_single]
  · simp [coordinateAxis, Function.update_of_ne h]

private theorem norm_coordinateDeriv_le {n j : ℕ} (f : Test n)
    (x : Fin n → Euclidean4) (w : Fin j → Fin n × Fin 4) :
    ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x (fun i => coordinateAxis (w i))‖ ≤
      ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x‖ := by
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin j => (1 : ℝ))
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_coordinateAxis_le _))

/-- The polynomial weight of OS II (2.1): the square root of one plus the
sum of squares of all Euclidean coordinates, to the selected order. -/
noncomputable def osWeight {n : ℕ} (k : ℕ) (x : Fin n → Euclidean4) : ℝ :=
  Real.sqrt (1 + ∑ a : Fin n, ‖x a‖ ^ 2) ^ k

private theorem osWeight_le {n : ℕ} (k : ℕ) (x : Fin n → Euclidean4) :
    osWeight k x ≤ (1 + (n : ℝ)) ^ k * (max 1 ‖x‖) ^ k := by
  let r := max (1 : ℝ) ‖x‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsum : (∑ a : Fin n, ‖x a‖ ^ 2) ≤ (n : ℝ) * r ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, r ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans (le_max_right _ _)) _
      _ = _ := by simp [nsmul_eq_mul]
  have hR : Real.sqrt (1 + ∑ a : Fin n, ‖x a‖ ^ 2) ≤ (1 + (n : ℝ)) * r := by
    apply (Real.sqrt_le_left (mul_nonneg (by positivity) hr0)).2
    calc
      _ ≤ 1 + (n : ℝ) * r ^ 2 := add_le_add_right hsum 1
      _ ≤ (1 + (n : ℝ)) * r ^ 2 := by
        have h₁ : 1 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hr 2
        nlinarith
      _ ≤ ((1 + (n : ℝ)) * r) ^ 2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
        nlinarith
  unfold osWeight
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR _

/-- A concrete presentation of the OS II (2.1) norm on all field tuples,
with coordinate derivatives represented by words of length up to k. For a
smooth test, the value is independent of the ordering of repeated mixed
partials. The order-zero derivative is included. -/
noncomputable def osGrowthNorm {n : ℕ} (k : ℕ) (f : Test n) : ℝ :=
  sSup {r : ℝ | ∃ (j : ℕ), j ≤ k ∧ ∃ (x : Fin n → Euclidean4)
    (w : Fin j → Fin n × Fin 4), r =
      osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
        (fun i => coordinateAxis (w i))‖}

private theorem osGrowthValues_bdd {n : ℕ} (k : ℕ) (f : Test n) :
    BddAbove {r : ℝ | ∃ (j : ℕ), j ≤ k ∧ ∃ (x : Fin n → Euclidean4)
      (w : Fin j → Fin n × Fin 4), r =
        osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
          (fun i => coordinateAxis (w i))‖} := by
  let M (j : ℕ) := (1 + (n : ℝ)) ^ k *
    (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ k j f)
  refine ⟨∑ j ∈ Finset.range (k + 1), M j, ?_⟩
  rintro r ⟨j, hj, x, w, rfl⟩
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => by positivity : ∀ a ∈ Finset.range (k + 1), 0 ≤ M a)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hw : 0 ≤ osWeight k x := pow_nonneg (Real.sqrt_nonneg _) _
  refine (mul_le_mul_of_nonneg_left (norm_coordinateDeriv_le f x w) hw).trans ?_
  refine (mul_le_mul_of_nonneg_right (osWeight_le k x) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  dsimp only [M]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hx : ‖x‖ ≤ 1
  · rw [max_eq_left hx, one_pow, one_mul]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x).trans
      (le_add_of_nonneg_right (apply_nonneg _ _))
  · rw [max_eq_right (le_of_not_ge hx)]
    exact (SchwartzMap.le_seminorm ℂ k j f x).trans
      (le_add_of_nonneg_left (apply_nonneg _ _))

/-- A check on the supremum in the definition: every weighted coordinate
derivative is bounded by this finite norm. -/
theorem osGrowthNorm_ge_weightedDerivative {n j k : ℕ} (f : Test n)
    (hj : j ≤ k) (x : Fin n → Euclidean4) (w : Fin j → Fin n × Fin 4) :
    osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
      (fun i => coordinateAxis (w i))‖ ≤ osGrowthNorm k f :=
  le_csSup (osGrowthValues_bdd k f) ⟨j, hj, x, w, rfl⟩

theorem max_one_norm_pow_le_osWeight {n : ℕ} (k : ℕ) (x : Fin n → Euclidean4) :
    (max 1 ‖x‖) ^ k ≤ osWeight k x := by
  let u := 1 + ∑ j : Fin n, ‖x j‖ ^ 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h₁ : 1 ≤ Real.sqrt u := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hu]
    have hp : 0 ≤ ∑ j : Fin n, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [u]
    nlinarith
  have h₂ : ‖x‖ ≤ Real.sqrt u := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hu]
    have hj : ‖x j‖ ^ 2 ≤ ∑ k : Fin n, ‖x k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ j)
    dsimp [u]
    linarith
  exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le h₁ h₂) _

private theorem osWeight_displaced_le {n : ℕ} (k : ℕ) (x a : Fin n → Euclidean4) :
    osWeight k x ≤ ((1 + (n : ℝ)) ^ k * (1 + ‖a‖) ^ k) *
      osWeight k (x - a) := by
  let r := max (1 : ℝ) ‖x - a‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have ha₀ : 0 ≤ ‖a‖ := norm_nonneg _
  have hA : 1 ≤ (1 + ‖a‖) * r := by nlinarith [mul_nonneg ha₀ hr₀]
  have hB : ‖x‖ ≤ (1 + ‖a‖) * r := by
    have hx : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - a) a
    calc
      _ ≤ ‖x - a‖ + ‖a‖ := hx
      _ ≤ r + ‖a‖ := add_le_add (show ‖x - a‖ ≤ r from le_max_right _ _) le_rfl
      _ ≤ (1 + ‖a‖) * r := by
        have hmul : 0 ≤ ‖a‖ * (r - 1) := mul_nonneg ha₀ (sub_nonneg.mpr hr)
        nlinarith only [hmul]
  have hh := pow_le_pow_left₀ (zero_le_one.trans (le_max_left 1 ‖x‖)) (max_le hA hB) k
  calc
    _ ≤ (1 + (n : ℝ)) ^ k * (max 1 ‖x‖) ^ k := osWeight_le k x
    _ ≤ (1 + (n : ℝ)) ^ k * ((1 + ‖a‖) * r) ^ k := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((1 + (n : ℝ)) ^ k * (1 + ‖a‖) ^ k) * r ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_one_norm_pow_le_osWeight k (x-a)) (by positivity)

/-- The same OS II coordinate norm grows at most polynomially under an
arbitrary translation of the joint Schwartz argument. -/
theorem osGrowthNorm_translate_le {n : ℕ} (k : ℕ) (f : Test n) (a : Fin n → Euclidean4) :
    osGrowthNorm k (f.compSubConstCLM ℂ a) ≤
      ((1 + (n : ℝ)) ^ k * (1 + ‖a‖) ^ k) * osGrowthNorm k f := by
  change sSup _ ≤ _
  apply csSup_le
  · exact ⟨_, 0, Nat.zero_le k, 0, Fin.elim0, rfl⟩
  · rintro v ⟨j, hj, x, w, rfl⟩
    have he : (f.compSubConstCLM ℂ a : (Fin n → Euclidean4) → ℂ) =
        fun z => f (z - a) := by
      funext z
      rfl
    rw [he, iteratedFDeriv_comp_sub]
    calc
      _ ≤ (((1 + (n : ℝ)) ^ k * (1 + ‖a‖) ^ k) * osWeight k (x-a)) *
          ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) (x - a)
            (fun i => coordinateAxis (w i))‖ :=
        mul_le_mul_of_nonneg_right (osWeight_displaced_le k x a) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (osGrowthNorm_ge_weightedDerivative f hj (x-a) w) (by positivity)

theorem osGrowthNorm_nonneg {n : ℕ} (k : ℕ) (f : Test n) : 0 ≤ osGrowthNorm k f := by
  apply le_trans _ (osGrowthNorm_ge_weightedDerivative f (Nat.zero_le k) 0 Fin.elim0)
  exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)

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
private theorem derivative_norm_osWeight_bound {n s b : ℕ} (f : Test n) (hb : b ≤ s)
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
    ‖x‖^a ≤ osWeight s x :=
  ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖x‖) a).trans
    (pow_le_pow_right₀ (le_max_left 1 ‖x‖) h)).trans
    (max_one_norm_pow_le_osWeight s x)

/-- The original OS II coordinate-growth norm bounds every ordinary
Schwartz seminorm of derivative and polynomial-weight order at most s. -/
theorem schwartz_seminorm_from_os_growth {n s a b : ℕ} (ha : a ≤ s) (hb : b ≤ s) (f : Test n) :
    SchwartzMap.seminorm ℂ a b f ≤ (4*(n:ℝ))^b*osGrowthNorm s f := by
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity [osGrowthNorm_nonneg s f])
  intro x
  exact (mul_le_mul_of_nonneg_right (norm_pow_le_osWeight ha x) (norm_nonneg _)).trans
    (derivative_norm_osWeight_bound f hb x)


theorem linear_growth_passes {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (s : ℕ) (A b : ℝ)
    (hbd : ∀ n w (f : Test n), ∀ᶠ i in l, ‖S i n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f) :
    ∀ n w (f : Test n), ‖F n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f := by
  intro n w f
  exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp (eval_limit h n w f))
    tendsto_const_nhds (hbd n w f)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- One genuine ordered positive-time scalar Schwinger test, at arbitrary arity. -/
structure PositiveWord (L : Type*) where
  degree : ℕ
  labels : Fin degree → L
  test : Test degree
  future : PositiveOrdered test

/-- In the first (adjoint) factor, reverse labels along with the slots of
the test. The positive second factor is left unchanged. -/
def reflectedLabels {L : Type*} (x y : PositiveWord L) : Fin (x.degree + y.degree) → L :=
  Fin.append (x.labels ∘ Fin.revPerm) y.labels

theorem reflectedLabels_eq_comp {L : Type*} (x y : PositiveWord L) :
    reflectedLabels x y = Fin.append x.labels y.labels ∘ reverseFirstBlock x.degree y.degree := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [reflectedLabels, Function.comp_def]
  · intro i
    simp [reflectedLabels, Function.comp_def]

/-- The connected reflected Schwinger pair in E4 of OS I, evaluated at
a whole-block displacement. The axiom takes a fixed nonzero spatial ray. -/
noncomputable def reflectedSpatialClusterMoment {L : Type*} (F : Family L)
    (x y : PositiveWord L) (a : Euclidean4) : ℂ :=
  F (x.degree + y.degree) (reflectedLabels x y)
      (reflectedTestPair timeFlip x.test (translationTest y.degree a y.test)) -
    F x.degree (x.labels ∘ Fin.revPerm) (reflectedAdjoint timeFlip x.test) *
      F y.degree y.labels y.test

/-- Spatial E4 passes on each nonzero ray under the corresponding common
vanishing envelope for the pair of reflected cutoff tests. -/
theorem spatial_clustering_passes {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (x y : PositiveWord L) (a : Euclidean4) (bound : ℝ → ℝ)
    (hbound₀ : Tendsto bound atTop (𝓝 0))
    (hbd : ∀ r : ℝ, ∀ᶠ i in l, ‖reflectedSpatialClusterMoment (S i) x y (r • a)‖ ≤ bound r) :
    Tendsto (fun r : ℝ => reflectedSpatialClusterMoment F x y (r • a)) atTop (𝓝 0) := by
  have hFinal (r : ℝ) : ‖reflectedSpatialClusterMoment F x y (r • a)‖ ≤ bound r := by
    have hh : Tendsto (fun i => reflectedSpatialClusterMoment (S i) x y (r • a)) l
        (𝓝 (reflectedSpatialClusterMoment F x y (r • a))) :=
      (eval_limit h (x.degree + y.degree) (reflectedLabels x y)
        (reflectedTestPair timeFlip x.test (translationTest y.degree (r • a) y.test))).sub
        ((eval_limit h x.degree (x.labels ∘ Fin.revPerm)
          (reflectedAdjoint timeFlip x.test)).mul (eval_limit h y.degree y.labels y.test))
    exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp hh) tendsto_const_nhds (hbd r)
  rw [Metric.tendsto_nhds]
  intro ε heps
  filter_upwards [(Metric.tendsto_nhds.mp hbound₀) ε heps] with r hε
  rw [Real.dist_eq, sub_zero] at hε
  rw [dist_eq_norm, sub_zero]
  exact (hFinal r).trans_lt ((le_abs_self _).trans_lt hε)

/-- Finite formal sums of such test generators. Linearity relations among
tests are annihilated by the physical form and hence by OS quantization. -/
abbrev TestPolynomial (L : Type*) := PositiveWord L →₀ ℂ

noncomputable def realizePolynomial {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) : TestPolynomial L →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ v

theorem realizePolynomial_single {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) (x : PositiveWord L) (a : ℂ) :
    realizePolynomial v (Finsupp.single x a) = a • v x :=
  Finsupp.linearCombination_single ℂ a x

noncomputable def schwingerKernel {L : Type*} (F : Family L)
    (x y : PositiveWord L) : ℂ :=
  F (x.degree + y.degree) (reflectedLabels x y) (reflectedTestPair timeFlip x.test y.test)

/-- The Schwinger form is conjugate linear in its first test polynomial and
linear in the second. Its entries are actual reflected Schwartz products. -/
noncomputable def schwingerPair {L : Type*} (F : Family L) (p q : TestPolynomial L) : ℂ :=
  star (realizePolynomial (fun x => star (realizePolynomial (schwingerKernel F x) q)) p)

theorem schwingerPair_eq_sum {L : Type*} (F : Family L) (p q : TestPolynomial L) :
    schwingerPair F p q =
      p.sum (fun x a => q.sum (fun y b => star a * b * schwingerKernel F x y)) := by
  classical
  simp only [schwingerPair, realizePolynomial, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul, star_sum, star_mul, star_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- OS reflection positivity on the full positive-time test algebra.
The first block is conjugated, reflected and reversed exactly as in OS I
E2, with simultaneous label reversal. No permutation symmetry is needed.
Hermiticity is explicit: nonnegativity of real parts alone would not
exclude a nonreal diagonal, such as 1+i. -/
structure ReflectionPositiveSchwinger {L : Type*} (F : Family L) : Prop where
  hermitian : ∀ p q : TestPolynomial L, star (schwingerPair F q p) = schwingerPair F p q
  nonnegative : ∀ p : TestPolynomial L, 0 ≤ (schwingerPair F p p).re

theorem ReflectionPositiveSchwinger.real_diagonal {L : Type*} {F : Family L}
    (h : ReflectionPositiveSchwinger F) (p : TestPolynomial L) :
    (schwingerPair F p p).im = 0 := by
  have he := congrArg Complex.im (h.hermitian p p)
  rw [Complex.star_def, Complex.conj_im] at he
  linarith

theorem schwingerKernel_tendsto {I L : Type*} {l : Filter I}
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (x y : PositiveWord L) :
    Tendsto (fun i => schwingerKernel (S i) x y) l (𝓝 (schwingerKernel F x y)) :=
  eval_limit h _ _ _

/-- Evaluation of a polynomial pairing on a Hilbert realization. -/
theorem realizePolynomial_inner_sum {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : PositiveWord L → H) (p q : TestPolynomial L) :
    inner ℂ (realizePolynomial v p) (realizePolynomial v q) =
      p.sum (fun x a => q.sum (fun y b => star a * b * inner ℂ (v x) (v y))) := by
  classical
  simp only [realizePolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm (s := q.support) (t := p.support)]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  change q y * (star (p x) * inner ℂ (v x) (v y)) = star (p x) * q y * inner ℂ (v x) (v y)
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open UniformSpace
open scoped NNReal

/-- Translate the test (rather than its argument) in the future time direction. -/
noncomputable def timeVector (t : ℝ) : Euclidean4 := EuclideanSpace.single 0 t

@[simp] theorem timeVector_time (t : ℝ) : timeVector t 0 = t := by
  simp [timeVector, EuclideanSpace.single]

theorem translationTest_future {n : ℕ} (t : ℝ≥0) {f : Test n} (hf : PositiveOrdered f) :
    PositiveOrdered (translationTest n (-timeVector t) f) := by
  intro x hx
  let e : Fin n → Euclidean4 := fun _ => timeVector t
  have he : (translationTest n (-timeVector t) f : (Fin n → Euclidean4) → ℂ) =
      fun y => f (y - e) := by
    funext y
    rw [translationTest_apply]
    apply congrArg f
    funext j
    change y j + -timeVector t = y j - timeVector t
    rw [sub_eq_add_neg]
  have ht (j : Fin n) : ((x - e) j) 0 = (x j) 0 - (t : ℝ) := by
    change (x j - timeVector t) 0 = _
    simp
  have hb : ¬ PositiveTimeChamber (x - e) := by
    intro hc
    apply hx
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · have hh := hc.1 j
      rw [ht j] at hh
      exact lt_of_le_of_lt t.property (sub_pos.mp hh)
    · have hh := hc.2 hjk
      change ((x - e) j) 0 < ((x - e) k) 0 at hh
      rw [ht j, ht k] at hh
      change (x j) 0 < (x k) 0
      linarith
  refine ⟨?_, fun k => ?_⟩
  · exact (congrFun he x).trans (hf (x - e) hb).1
  · rw [he, iteratedFDeriv_comp_sub]
    exact (hf (x - e) hb).2 k

noncomputable def advanceWord {L : Type*} (t : ℝ≥0) (f : PositiveWord L) : PositiveWord L where
  degree := f.degree
  labels := f.labels
  test := translationTest f.degree (-timeVector t) f.test
  future := translationTest_future t f.future

/-- The scalar one on the empty tuple. -/
noncomputable def vacuumTest : Test 0 where
  toFun := fun _ => 1
  smooth' := contDiff_const
  decay' k j := by
    let z : Fin 0 → Euclidean4 := 0
    refine ⟨‖z‖ ^ k * ‖iteratedFDeriv ℝ j (fun _ : Fin 0 → Euclidean4 => (1 : ℂ)) z‖, ?_⟩
    intro x
    rw [Subsingleton.elim x z]

@[simp] theorem vacuumTest_apply (x : Fin 0 → Euclidean4) : vacuumTest x = 1 := rfl

noncomputable def vacuumWord (L : Type*) : PositiveWord L where
  degree := 0
  labels := Fin.elim0
  test := vacuumTest
  future := fun _ h => (h ⟨fun j => Fin.elim0 j, fun {j} => Fin.elim0 j⟩).elim

theorem vacuumKernel_of_normalization {L : Type*} (F : Family L)
    (h : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0) :
    schwingerKernel F (vacuumWord L) (vacuumWord L) = 1 := by
  simp only [schwingerKernel, vacuumWord]
  exact (h (Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0)
    (reflectedTestPair timeFlip vacuumTest vacuumTest)).trans (by
      exact (reflectedTestPair_apply timeFlip vacuumTest vacuumTest
        (0 : Fin (0 + 0) → Euclidean4)).trans (by simp))

theorem advanceWord_vacuum {L : Type*} (t : ℝ≥0) : advanceWord t (vacuumWord L) = vacuumWord L := by
  have ht : translationTest 0 (-timeVector t) vacuumTest = vacuumTest := by
    ext x
    simp
  have hh (f g : Test 0) (hf : PositiveOrdered f) (hg : PositiveOrdered g) (he : f = g) :
      (PositiveWord.mk 0 (Fin.elim0 : Fin 0 → L) f hf) = PositiveWord.mk 0 Fin.elim0 g hg := by
    subst g
    rfl
  exact hh _ _ _ _ ht

theorem realizePolynomial_map {L V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (A : V →ₗ[ℂ] W) (v : PositiveWord L → V) (p : TestPolynomial L) :
    A (realizePolynomial v p) = realizePolynomial (fun x => A (v x)) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a => rw [realizePolynomial_single, realizePolynomial_single, map_smul]

noncomputable def advancePolynomial {L : Type*} (t : ℝ≥0) :
    TestPolynomial L →ₗ[ℂ] TestPolynomial L :=
  realizePolynomial (fun x => Finsupp.single (advanceWord t x) 1)

theorem realizePolynomial_advance {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) (t : ℝ≥0) (p : TestPolynomial L) :
    realizePolynomial v (advancePolynomial t p) =
      realizePolynomial (fun x => v (advanceWord t x)) p := by
  rw [advancePolynomial, realizePolynomial_map]
  simp_rw [realizePolynomial_single, one_smul]

/-- The canonical Schwinger form does not require a measured realization.
Use `FormDomain.PhysicalHilbert` for the completed radical quotient. -/
@[instance_reducible] noncomputable def schwingerForm {L : Type*} (F : Family L)
    (h : ReflectionPositiveSchwinger F) : PreInnerProductSpace.Core ℂ (TestPolynomial L) where
  inner := schwingerPair F
  conj_inner_symm p q := h.hermitian p q
  re_inner_nonneg p := h.nonnegative p
  add_left p q r := by
    simp only [schwingerPair, map_add, star_add]
  smul_left p q c := by
    simp only [schwingerPair, map_smul, smul_eq_mul, star_mul]
    change star (realizePolynomial (fun x => star (realizePolynomial (schwingerKernel F x) q)) p) *
      star c = star c * _
    ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- Genuine scalar Euclidean Schwinger data, with the OS II growth bound.
These conditions do not assert Wightman reconstruction in Lean. For several
scalar labels the same distributions are tested after simultaneously
permuting the labels and the spacetime slots. -/
structure ScalarOsterwalderSchrader {L : Type*} (F : Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n w (f : Test n), ‖F n w f‖ ≤ A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f
  translations : ∀ n (w : Fin n → L) (f : Test n) (a : Euclidean4),
    F n w f = F n w (translationTest n a f)
  rotations : ∀ n (w : Fin n → L) (f : Test n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 → F n w f = F n w (rotateTest n R f)
  reflected : ReflectionPositiveSchwinger F
  permutations : ∀ n (w : Fin n → L) (f : Test n) (p : Equiv.Perm (Fin n)),
    F n w f = F n (w ∘ p) (permutationTest n p f)
  clustering : ∀ (x y : PositiveWord L) (a : Euclidean4), a 0 = 0 → a ≠ 0 →
    Tendsto (fun r : ℝ => reflectedSpatialClusterMoment F x y (r • a)) atTop (𝓝 0)

/-- The data needed for the classical OS time construction: normalization,
one finite-order bound for each distribution on the full Schwartz space,
translation covariance and positivity for the classical reversed adjoint.
Neither permutation symmetry, the cluster axiom E4 nor a measured
realization is used by the time construction. -/
structure ScalarOSTimeData {L : Type*} (F : Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0
  order_bound : ∀ n (w : Fin n → L), ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ f : Test n, ‖F n w f‖ ≤ C * osGrowthNorm k f
  translations : ∀ n (w : Fin n → L) (f : Test n) (a : Euclidean4),
    F n w f = F n w (translationTest n a f)
  reflected : ReflectionPositiveSchwinger F

/-- OS II linear growth provides the fixed-order bounds for OS time
quantization, without using clustering or rotations. -/
theorem ScalarOsterwalderSchrader.timeData {L : Type*} {F : Family L}
    (h : ScalarOsterwalderSchrader F) : ScalarOSTimeData F where
  normalized := h.normalized
  order_bound := by
    intro n w
    obtain ⟨s, A, b, _, hA, _, hb⟩ := h.linear_growth
    exact ⟨n * s, A * (n.factorial : ℝ) ^ b,
      mul_nonneg hA.le (Real.rpow_nonneg (Nat.cast_nonneg _) _), hb n w⟩
  translations := h.translations
  reflected := h.reflected

/-- Exact uniform estimates and asymptotically restored symmetries of the
cutoffs. Pointwise distributional convergence itself is not asserted to
provide these estimates, nontriviality, or a limiting law. -/
structure ScalarSchwingerScaleEstimates {I L : Type*} (l : Filter I)
    (S : I → Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), ∀ᶠ i in l, S i 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n w (f : Test n), ∀ᶠ i in l, ‖S i n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f
  translations : ∀ n (w : Fin n → L) (f : Test n) (a : Euclidean4),
    Tendsto (fun i => S i n w f - S i n w (translationTest n a f)) l (𝓝 0)
  rotations : ∀ n (w : Fin n → L) (f : Test n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 →
      Tendsto (fun i => S i n w f - S i n w (rotateTest n R f)) l (𝓝 0)
  permutations : ScalePermutationInvariant l S
  clustering : ∀ (x y : PositiveWord L) (a : Euclidean4), a 0 = 0 → a ≠ 0 →
    ∃ bound : ℝ → ℝ, Tendsto bound atTop (𝓝 0) ∧
      ∀ r : ℝ, ∀ᶠ i in l, ‖reflectedSpatialClusterMoment (S i) x y (r • a)‖ ≤ bound r

/-- Full scalar Schwinger axioms on the limiting distributions. Reflection
positivity is supplied independently by the actual reflected lattice tests. -/
theorem scalar_OS_of_scale_estimates {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (hlim : PointwiseScaleConvergence S l F)
    (h : ScalarSchwingerScaleEstimates l S) (hpos : ReflectionPositiveSchwinger F) :
    ScalarOsterwalderSchrader F where
  normalized := vacuum_normalization_passes hlim h.normalized
  linear_growth := by
    obtain ⟨s, A, b, hs, hA, hb, hbd⟩ := h.linear_growth
    exact ⟨s, A, b, hs, hA, hb, linear_growth_passes hlim s A b hbd⟩
  translations := translation_recovery hlim h.translations
  rotations := fun n w f R hR => symmetry_defect_passes hlim w w f _
    (h.rotations n w f R hR)
  reflected := hpos
  permutations := manifestPermutation_passes hlim h.permutations
  clustering := by
    intro x y a ha ha'
    obtain ⟨bound, h₀, hbd⟩ := h.clustering x y a ha ha'
    exact spatial_clustering_passes hlim x y a bound h₀ hbd

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

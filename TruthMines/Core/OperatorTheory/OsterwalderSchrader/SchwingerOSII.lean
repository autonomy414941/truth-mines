
module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTimeSemigroup
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff SchwartzMap Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

abbrev ScalarFamily := Family (PUnit : Type)
abbrev SpatialGap := EuclideanSpace ℝ (Fin 3)

/-- OS II restricts the original Euclidean distributions to tests whose
entire jet vanishes at every coincident pair of complete spacetime slots. -/
def CollisionFlat {n : ℕ} (f : Test n) : Prop :=
  ∀ x : Fin n → Euclidean4, (∃ i j : Fin n, i ≠ j ∧ x i = x j) →
    f x = 0 ∧ ∀ r : ℕ, iteratedFDeriv ℝ r (f : (Fin n → Euclidean4) → ℂ) x = 0

private abbrev Slots (n : ℕ) := Fin n → Euclidean4

private noncomputable def reflectedSlots (m n : ℕ) : Slots (m+n) →L[ℝ] Slots m :=
  ContinuousLinearMap.pi fun i =>
    timeFlip.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (Fin.castAdd n i.rev))

private def forwardSlots (m n : ℕ) : Slots (m+n) →L[ℝ] Slots n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd m j)

private theorem reflectedSlots_apply {m n : ℕ} (x : Slots (m+n)) (i : Fin m) :
    reflectedSlots m n x i = timeFlip (x (Fin.castAdd n i.rev)) := rfl

private theorem forwardSlots_apply {m n : ℕ} (x : Slots (m+n)) (j : Fin n) :
    forwardSlots m n x j = x (Fin.natAdd m j) := rfl

private theorem cut_chambers_disjoint_at_collision {m n : ℕ} {x : Slots (m + n)}
    (hcoll : ∃ i j : Fin (m+n), i ≠ j ∧ x i = x j) :
    ¬ (PositiveTimeChamber (reflectedSlots m n x : Slots m) ∧
      PositiveTimeChamber (forwardSlots m n x : Slots n)) := by
  rintro ⟨hL, hR⟩
  have cross (i : Fin m) (j : Fin n) (e : x (Fin.castAdd n i) = x (Fin.natAdd m j)) :
      False := by
    have hl : 0 < -(x (Fin.castAdd n i) 0) := by
      simpa only [reflectedSlots_apply, Fin.rev_rev, timeFlip_apply, eq_self, ite_true] using hL.1 i.rev
    have hr : 0 < x (Fin.natAdd m j) 0 := hR.1 j
    rw [e] at hl
    linarith
  have h : ∀ i j : Fin (m+n), i ≠ j → x i = x j → False := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j hn he
        have hij : i.rev = j.rev := hL.2.injective (by
          simp only [reflectedSlots_apply, Fin.rev_rev, he])
        have eh := congrArg Fin.rev hij
        simp only [Fin.rev_rev] at eh
        exact hn (congrArg (Fin.castAdd n) eh)
      · intro j _ he
        exact cross i j he
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j _ he
        exact cross j i he.symm
      · intro j hn he
        have e : i = j := hR.2.injective (congrArg (fun z : Euclidean4 => z 0) he)
        exact hn (congrArg (Fin.natAdd m) e)
  obtain ⟨i, j, hij, he⟩ := hcoll
  exact h i j hij he

/-- Approaching a collision from any side, the actual test entering the
positive OS form vanishes with its whole jet, including across the reflection plane. -/
theorem reflectedTestPair_collisionFlat {m n : ℕ} {f : Test m} {g : Test n}
    (hf : PositiveOrdered f) (hg : PositiveOrdered g) :
    CollisionFlat (reflectedTestPair timeFlip f g) := by
  intro x hx
  let u : Slots (m+n) → ℂ := (f : Slots m → ℂ) ∘ reflectedSlots m n
  let a : Slots (m+n) → ℂ := Complex.conjCLE.toContinuousLinearMap ∘ u
  let b : Slots (m+n) → ℂ := (g : Slots n → ℂ) ∘ forwardSlots m n
  have hu : ContDiff ℝ (∞ : ℕ∞ω) u := f.smooth'.comp (reflectedSlots m n).contDiff
  have ha : ContDiff ℝ (∞ : ℕ∞ω) a := Complex.conjCLE.toContinuousLinearMap.contDiff.comp hu
  have hb : ContDiff ℝ (∞ : ℕ∞ω) b := g.smooth'.comp (forwardSlots m n).contDiff
  have hfg : (reflectedTestPair timeFlip f g : Slots (m+n) → ℂ) =
      fun y => a y • b y := by
    funext y
    rw [reflectedTestPair_apply]
    change _ = star (f (reflectedSlots m n y)) * g (forwardSlots m n y)
    rfl
  have vanish :
      (a x = 0 ∧ ∀ r, iteratedFDeriv ℝ r a x = 0) ∨
      (b x = 0 ∧ ∀ r, iteratedFDeriv ℝ r b x = 0) := by
    by_cases hl : PositiveTimeChamber (reflectedSlots m n x : Slots m)
    · have hr : ¬ PositiveTimeChamber (forwardSlots m n x : Slots n) := fun hr =>
        cut_chambers_disjoint_at_collision hx ⟨hl, hr⟩
      obtain ⟨h0, hd⟩ := hg (forwardSlots m n x) hr
      right
      refine ⟨?_, fun r => ?_⟩
      · exact h0
      · dsimp only [b]
        rw [(forwardSlots m n).iteratedFDeriv_comp_right
          (f := (g : Slots n → ℂ)) g.smooth' x (i := r) (by simp), hd]
        ext y
        simp
    · obtain ⟨h0, hd⟩ := hf (reflectedSlots m n x) hl
      left
      refine ⟨?_, fun r => ?_⟩
      · change star (f (reflectedSlots m n x)) = 0
        rw [h0, star_zero]
      · dsimp only [a]
        rw [Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hu.contDiffAt
          (by simp)]
        dsimp only [u]
        rw [(reflectedSlots m n).iteratedFDeriv_comp_right
          (f := (f : Slots m → ℂ)) f.smooth' x (i := r) (by simp), hd]
        ext y
        simp
  rw [hfg]
  rcases vanish with ⟨h0, hd⟩ | ⟨h0, hd⟩
  · refine ⟨by simp [h0], fun r => norm_eq_zero.mp ?_⟩
    apply le_antisymm
    · simpa only [hd, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero] using
        (norm_iteratedFDeriv_smul_le ha hb x (n := r) (by simp))
    · positivity
  · refine ⟨by simp [h0], fun r => norm_eq_zero.mp ?_⟩
    apply le_antisymm
    · simpa only [hd, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero] using
        (norm_iteratedFDeriv_smul_le ha hb x (n := r) (by simp))
    · positivity


/-- The assumptions needed before constructing the Euclidean
real and complex time kernels, namely OS II E0-prime, E1 and E2.
Permutation symmetry and clustering only enter the later Wightman step. -/
structure ScalarOSAnalyticInput (F : ScalarFamily) : Prop where
  normalized : ∀ (w : Fin 0 → PUnit) (f : Test 0), F 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
      ‖F n w f‖ ≤ A * (n.factorial : ℝ)^b * osGrowthNorm (n*s) f
  translations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ a : Euclidean4, F n w f = F n w (translationTest n a f)
  rotations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 → F n w f = F n w (rotateTest n R f)
  reflected : ReflectionPositiveSchwinger F

/-- The standard corrected scalar OS assumptions on the collision-flat
subspace, represented by a full Schwartz family. No result is asserted
on particular contact terms and no analytic continuation is an axiom. -/
structure CorrectedScalarOSAxioms (F : ScalarFamily) : Prop where
  normalized : ∀ (w : Fin 0 → PUnit) (f : Test 0), F 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
      ‖F n w f‖ ≤ A * (n.factorial : ℝ)^b * osGrowthNorm (n*s) f
  translations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ a : Euclidean4, F n w f = F n w (translationTest n a f)
  rotations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 → F n w f = F n w (rotateTest n R f)
  reflected : ReflectionPositiveSchwinger F
  permutations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ p : Equiv.Perm (Fin n), F n w f = F n (w ∘ p) (permutationTest n p f)
  clustering : ∀ (x y : PositiveWord PUnit) (a : Euclidean4), a 0 = 0 → a ≠ 0 →
    Tendsto (fun r : ℝ => reflectedSpatialClusterMoment F x y (r • a)) atTop (𝓝 0)

/-- The already implemented common continuum OS input can be passed to the
classical version without an additional full-test growth obligation. -/
theorem ScalarOsterwalderSchrader.correctedAxioms {F : ScalarFamily}
    (h : ScalarOsterwalderSchrader F) : CorrectedScalarOSAxioms F := by
  refine ⟨h.normalized, ?_,fun n w f _ => h.translations n w f,
    fun n w f _ => h.rotations n w f,h.reflected,fun n w f _ => h.permutations n w f,h.clustering⟩
  obtain ⟨s,A,b,hs,hA,hb,hbound⟩ := h.linear_growth
  exact ⟨s,A,b,hs,hA,hb,fun n w f _ => hbound n w f⟩

private theorem coordinateAxis_eval {n : ℕ} (a : Fin n × Fin 4) (j : Fin n) (i : Fin 4) :
    coordinateAxis a j i = if a = (j,i) then 1 else 0 := by
  obtain ⟨l,k⟩ := a
  by_cases h : l = j
  · subst l
    by_cases h' : k = i
    · subst k; simp [coordinateAxis, EuclideanSpace.single]
    · simp [coordinateAxis, EuclideanSpace.single, h', Ne.symm h']
  · simp [coordinateAxis, Function.update_of_ne (Ne.symm h), h]

private theorem coord_decompose {n : ℕ} (x : Slots n) :
    (∑ a : Fin n × Fin 4, (x a.1 a.2) • coordinateAxis a) = x := by
  classical
  ext j i
  let L : Euclidean4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
  change L ((∑ a : Fin n × Fin 4, (x a.1 a.2) • coordinateAxis a) j) = L (x j)
  rw [Finset.sum_apply, map_sum]
  change (∑ a : Fin n × Fin 4, x a.1 a.2 * coordinateAxis a j i) = x j i
  rw [Finset.sum_eq_single (j,i)]
  · rw [coordinateAxis_eval, ite_eq_left rfl, mul_one]
  · intro b _ hb; rw [coordinateAxis_eval, ite_eq_right hb, mul_zero]
  · simp

private theorem norm_pow_le_osWeight {n k R : ℕ} (hk : k ≤ R) (x : Slots n) :
    ‖x‖^k ≤ osWeight R x := by
  let t := 1+∑ j : Fin n, ‖x j‖^2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : 1 ≤ Real.sqrt t := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ht]
    have hn : 0 ≤ ∑ j : Fin n, ‖x j‖^2 := Finset.sum_nonneg fun _ _ => by positivity
    dsimp only [t]
    nlinarith
  have hx : ‖x‖ ≤ Real.sqrt t := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ht]
    have hj : ‖x j‖^2 ≤ ∑ i : Fin n, ‖x i‖^2 :=
      Finset.single_le_sum (f := fun i : Fin n => ‖x i‖^2) (fun i _ => sq_nonneg (‖x i‖))
        (Finset.mem_univ j)
    dsimp only [t]; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hs hk)

private theorem coord_abs_le {n : ℕ} (x : Slots n) (a : Fin n × Fin 4) :
    |x a.1 a.2| ≤ ‖x‖ :=
  (PiLp.norm_apply_le (x a.1) a.2).trans (norm_le_pi_norm x a.1)

/-- The ordinary Schwartz seminorm is bounded by the genuine OS coordinate
norm, by expanding each Fréchet derivative in the spacetime coordinates. -/
private theorem schwartz_seminorm_le_osGrowth {n k j R : ℕ}
    (hk : k ≤ R) (hj : j ≤ R) (f : Test n) :
    SchwartzMap.seminorm ℂ k j f ≤ ((n*4:ℕ):ℝ)^j * osGrowthNorm R f := by
  classical
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by
    exact mul_nonneg (by positivity) (osGrowthNorm_nonneg _ _))
  intro x
  let M := iteratedFDeriv ℝ j (f : Slots n → ℂ) x
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Slots n) ℂ := (‖x‖^k) • M
  have hT : ‖T‖ = ‖x‖^k * ‖M‖ := by
    rw [show T = (‖x‖^k) • M from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
  change ‖x‖^k * ‖M‖ ≤ _
  rw [← hT]
  apply ContinuousMultilinearMap.opNorm_le_bound (by
    exact mul_nonneg (by positivity) (osGrowthNorm_nonneg _ _))
  intro z
  have hsingle (a : Fin j → Fin n × Fin 4) :
      ‖T (fun i => coordinateAxis (a i))‖ ≤ osGrowthNorm R f := by
    change ‖(‖x‖^k) • M (fun i => coordinateAxis (a i))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (norm_pow_le_osWeight hk x) (norm_nonneg _)).trans
      (osGrowthNorm_ge_weightedDerivative f hj x a)
  have hsum : T z =
      ∑ a : Fin j → Fin n × Fin 4, (∏ i, z i (a i).1 (a i).2) •
        T (fun i => coordinateAxis (a i)) := by
    have hz : z = fun i => ∑ a, (z i a.1 a.2) • coordinateAxis a :=
      funext (fun i => (coord_decompose (z i)).symm)
    conv_lhs => rw [hz]
    rw [show T (fun i => ∑ a, (z i a.1 a.2) • coordinateAxis a) =
        ∑ a : Fin j → Fin n × Fin 4, T (fun i => (z i (a i).1 (a i).2) • coordinateAxis (a i)) from
          T.toMultilinearMap.map_sum _]
    apply Finset.sum_congr rfl
    intro a _
    exact T.toMultilinearMap.map_smul_univ _ _
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin j → Fin n × Fin 4, (∏ i, ‖z i‖) * osGrowthNorm R f := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, norm_prod]
      refine mul_le_mul ?_ (hsingle a) (norm_nonneg _) (by positivity)
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => coord_abs_le (z i) (a i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      ring

/-- Any individual tempered Schwinger distribution satisfies the finite-order
input of intrinsic OS time quantization. This does not extend the linear
all-degree bound off the original collision-flat class. -/
private theorem tempered_schwinger_order {L : Type*} (F : Family L) (n : ℕ) (w : Fin n → L) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : Test n, ‖F n w f‖ ≤ C * osGrowthNorm k f := by
  classical
  let T : Test n →L[ℂ] ℂ := F n w
  let P := (normSeminorm ℂ ℂ).comp T.toLinearMap
  obtain ⟨s,C,_,hs⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ _ ℂ) P
    (continuous_norm.comp T.continuous)
  let R := max (s.sup Prod.fst) (s.sup Prod.snd)
  refine ⟨R, (C:ℝ)*∑ j ∈ s, ((n*4:ℕ):ℝ)^j.2, by positivity, fun f => ?_⟩
  have hv : ‖T f‖ ≤ (C:ℝ) * ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 f := by
    have h' := hs f
    change P f ≤ (C:ℝ) * (∑ j ∈ s, schwartzSeminormFamily ℂ (Slots n) ℂ j) f at h'
    have hsum : (∑ j ∈ s, schwartzSeminormFamily ℂ (Slots n) ℂ j) f =
        ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 f := by
      clear hs h'
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => simp [Finset.sum_insert,hj,schwartzSeminormFamily]
    rw [hsum] at h'
    exact h'
  change ‖T f‖ ≤ _
  calc
    _ ≤ _ := hv
    _ ≤ (C:ℝ) * ∑ j ∈ s, ((n*4:ℕ):ℝ)^j.2 * osGrowthNorm R f := by
      apply mul_le_mul_of_nonneg_left _ C.property
      apply Finset.sum_le_sum
      intro j hj
      apply schwartz_seminorm_le_osGrowth
      · exact (Finset.le_sup (f := Prod.fst) hj).trans (le_max_left _ _)
      · exact (Finset.le_sup (f := Prod.snd) hj).trans (le_max_right _ _)
    _ = _ := by rw [← Finset.sum_mul,mul_assoc]

/-- Corrected OS axioms construct the original time semigroup without
assuming any covariance of a tempered representative on contact terms. -/
theorem ScalarOSAnalyticInput.reflectedTimeData {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) : ReflectedOSTimeData F where
  normalized := h.normalized
  order_bound := tempered_schwinger_order F
  translations p q a := h.translations _ (reflectedLabels p q)
    (reflectedTestPair timeFlip p.test q.test)
    (reflectedTestPair_collisionFlat p.future q.future) a
  reflected := h.reflected

/-- Forget only the extra hypotheses used beyond the analytic OS construction. -/
theorem CorrectedScalarOSAxioms.analyticInput {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) : ScalarOSAnalyticInput F :=
  ⟨h.normalized,h.linear_growth,h.translations,h.rotations,h.reflected⟩

/-- Corrected OS axioms construct the original time semigroup without
assuming any covariance of a tempered representative on contact terms. -/
theorem CorrectedScalarOSAxioms.reflectedTimeData {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) : ReflectedOSTimeData F :=
  h.analyticInput.reflectedTimeData


def ChronologicalFlat {n : ℕ} (f : Test n) : Prop :=
  ∀ x : Fin n → Euclidean4, ¬ StrictMono (fun i => x i 0) →
    f x = 0 ∧ ∀ r : ℕ, iteratedFDeriv ℝ r (f : (Fin n → Euclidean4) → ℂ) x = 0

def timeGaps {k : ℕ} (x : Fin (k+1) → Euclidean4) : Fin k → ℂ :=
  fun i => ((x i.succ 0-x i.castSucc 0:ℝ):ℂ)

def spaceGaps {k : ℕ} (x : Fin (k+1) → Euclidean4) : Fin k → SpatialGap :=
  fun i => WithLp.toLp 2 fun j : Fin 3 => x i.succ j.succ-x i.castSucc j.succ

def positiveProductTube (k : ℕ) : Set (Fin k → ℂ) :=
  {z | ∀ j, 0 < (z j).re}

/-- Output of OS II Theorems 4.1–4.3, before taking Minkowski boundary
values. The value must represent the original full nonseparated ordered
Schwinger distribution, and its exponent is linear in the number of gaps. -/
structure TemperedSchwingerTimeTube (F : ScalarFamily) where
  eval : (k : ℕ) → (Fin k → ℂ) → (Fin k → SpatialGap) → ℂ
  time_hol : ∀ k x, DifferentiableOn ℂ (fun z => eval k z x) (positiveProductTube k)
  joint_cont : ∀ k, ContinuousOn (fun p : (Fin k → ℂ) × (Fin k → SpatialGap) =>
    eval k p.1 p.2) (positiveProductTube k ×ˢ (univ : Set (Fin k → SpatialGap)))
  original_distribution : ∀ k (f : Test (k+1)), ChronologicalFlat f →
    Integrable (fun x : Fin (k+1) → Euclidean4 => eval k (timeGaps x) (spaceGaps x)*f x) ∧
    F (k+1) (fun _ => PUnit.unit) f =
      ∫ x : Fin (k+1) → Euclidean4, eval k (timeGaps x) (spaceGaps x) * f x
  linear_tube_growth : ∃ (M : ℕ) (A B : ℝ), 0 < M ∧ 0 < A ∧ 0 < B ∧
    ∀ k z, z ∈ positiveProductTube k → ∀ x,
      ‖eval k z x‖ ≤ A * Real.exp (B*(k:ℝ)^2) *
        (((1+‖x‖) * (1+∑ j, ‖z j‖) * (1+∑ j, (z j).re⁻¹))^(M*k))

/-- Precise unproved target for the integrated first analytic stage of
classical OS-to-Wightman reconstruction. -/
def corrected_OSII_tempered_time_tube_statement : Prop :=
  ∀ (F : ScalarFamily), CorrectedScalarOSAxioms F → Nonempty (TemperedSchwingerTimeTube F)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

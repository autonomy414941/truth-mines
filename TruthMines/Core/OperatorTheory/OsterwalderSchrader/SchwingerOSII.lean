
module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTimeSemigroup
import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff SchwartzMap Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

abbrev ScalarFamily := Family (PUnit : Type)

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

private theorem cut_chambers_disjoint_at_collision {m n : ℕ} {x : Slots (m + n)}
    (hcoll : ∃ i j : Fin (m+n), i ≠ j ∧ x i = x j) :
    ¬ (PositiveTimeChamber (reflectedSlots m n x : Slots m) ∧
      PositiveTimeChamber (forwardSlots m n x : Slots n)) := by
  rintro ⟨hL, hR⟩
  have cross (i : Fin m) (j : Fin n) (e : x (Fin.castAdd n i) = x (Fin.natAdd m j)) :
      False := by
    have hl : 0 < -(x (Fin.castAdd n i) 0) := by
      have hp := hL.1 i.rev
      change 0 < timeFlip (x (Fin.castAdd n i.rev.rev)) 0 at hp
      simpa only [Fin.rev_rev,timeFlip_apply,eq_self,ite_true] using hp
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
          change timeFlip (x (Fin.castAdd n i.rev.rev)) 0 =
            timeFlip (x (Fin.castAdd n j.rev.rev)) 0
          simp only [Fin.rev_rev,he])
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

/-- Opposite strict chronological blocks have no coincident spacetime
slots in their actual reflected joint test. -/
theorem collisionFree_reflected_chambers {m n : ℕ} {x : Fin (m+n) → Euclidean4}
    (hL : PositiveTimeChamber (fun i : Fin m => timeFlip (x (Fin.castAdd n i.rev))))
    (hR : PositiveTimeChamber (fun j : Fin n => x (Fin.natAdd m j))) :
    ¬ (∃ i j : Fin (m+n), i ≠ j ∧ x i = x j) :=
  fun h => cut_chambers_disjoint_at_collision h ⟨hL,hR⟩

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


/-- The actual collision-flat test subspace of OS II. The ambient Schwartz
topology induces its topology, so extension uses the locally convex
Hahn–Banach theorem rather than assigning arbitrary contact terms. -/
def collisionFlatSpace (n : ℕ) : Submodule ℂ (Test n) where
  carrier := {f | CollisionFlat f}
  zero_mem' := by
    intro x hx
    simp
  add_mem' := by
    intro f g hf hg x hx
    obtain ⟨hf0,hfd⟩ := hf x hx
    obtain ⟨hg0,hgd⟩ := hg x hx
    refine ⟨by simp [hf0,hg0], fun r => ?_⟩
    change iteratedFDeriv ℝ r ((f : Slots n → ℂ) + (g : Slots n → ℂ)) x = 0
    have hf' : ContDiffAt ℝ (r : ℕ∞ω) (f : Slots n → ℂ) x :=
      (f.smooth'.of_le (by simp)).contDiffAt
    have hg' : ContDiffAt ℝ (r : ℕ∞ω) (g : Slots n → ℂ) x :=
      (g.smooth'.of_le (by simp)).contDiffAt
    rw [iteratedFDeriv_add_apply hf' hg', hfd,hgd,add_zero]
  smul_mem' := by
    intro c f hf x hx
    obtain ⟨hf0,hfd⟩ := hf x hx
    refine ⟨by simp [hf0], fun r => ?_⟩
    change iteratedFDeriv ℝ r (c • (f : Slots n → ℂ)) x = 0
    have hf' : ContDiffAt ℝ (r : ℕ∞ω) (f : Slots n → ℂ) x :=
      (f.smooth'.of_le (by simp)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply (a := c) hf', hfd,smul_zero]

theorem collisionFlat_translation {n : ℕ} {f : Test n}
    (hf : CollisionFlat f) (a : Euclidean4) : CollisionFlat (translationTest n a f) := by
  intro x hx
  let c : Slots n := fun _ => a
  obtain ⟨i,j,hij,he⟩ := hx
  have hy : ∃ i j : Fin n, i ≠ j ∧ (x+c) i = (x+c) j :=
    ⟨i,j,hij,by simpa [c] using congrArg (fun y : Euclidean4 => y+a) he⟩
  obtain ⟨h0,hd⟩ := hf (x+c) hy
  have e : (translationTest n a f : Slots n → ℂ) = fun y => f (y+c) := by
    funext y
    rw [translationTest_apply]
    rfl
  rw [e]
  exact ⟨h0,fun r => (iteratedFDeriv_comp_add_right r c x).trans (hd r)⟩

theorem collisionFlat_rotation {n : ℕ} {f : Test n}
    (hf : CollisionFlat f) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) :
    CollisionFlat (rotateTest n R f) := by
  intro x hx
  let A : Slots n →L[ℝ] Slots n :=
    ContinuousLinearMap.pi fun j => R.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj j)
  obtain ⟨i,j,hij,he⟩ := hx
  have hy : ∃ i j : Fin n, i ≠ j ∧ (A x) i = (A x) j :=
    ⟨i,j,hij,by change R (x i) = R (x j); rw [he]⟩
  obtain ⟨h0,hd⟩ := hf (A x) hy
  have e : (rotateTest n R f : Slots n → ℂ) = (f : Slots n → ℂ) ∘ A := by
    funext y
    rw [rotateTest_apply]
    rfl
  rw [e]
  refine ⟨h0,fun r => ?_⟩
  rw [A.iteratedFDeriv_comp_right (f := (f : Slots n → ℂ)) f.smooth' x
    (i:=r) (by simp),hd]
  ext v
  simp

/-- Scalar corrected Euclidean distributions on their original domains. -/
abbrev FlatScalarFamily := ∀ n : ℕ, StrongDual ℂ (collisionFlatSpace n)

noncomputable def flatPair (S : FlatScalarFamily)
    (p q : TestPolynomial (PUnit : Type)) : ℂ :=
  p.sum (fun x a => q.sum (fun y b =>
    star a * b * S (x.degree+y.degree)
      ⟨reflectedTestPair timeFlip x.test y.test, reflectedTestPair_collisionFlat x.future y.future⟩))

/-- Primitive E0-prime, E1, E2 on the original collision-flat domain.
No extension, analytic family or positive-time Hilbert space is part
of these hypotheses. -/
structure FlatScalarOSAnalyticInput (S : FlatScalarFamily) : Prop where
  normalized : ∀ f : collisionFlatSpace 0, S 0 f = f.val 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n (f : collisionFlatSpace n),
      ‖S n f‖ ≤ A * (n.factorial : ℝ)^b * osGrowthNorm (n*s) f.val
  translations : ∀ n (f : collisionFlatSpace n) (a : Euclidean4),
    S n f = S n ⟨translationTest n a f.val, collisionFlat_translation f.property a⟩
  rotations : ∀ n (f : collisionFlatSpace n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 →
      S n f = S n ⟨rotateTest n R f.val, collisionFlat_rotation f.property R⟩
  hermitian : ∀ p q : TestPolynomial (PUnit : Type), star (flatPair S q p) = flatPair S p q
  nonnegative : ∀ p : TestPolynomial (PUnit : Type), 0 ≤ (flatPair S p p).re

/-- Every primitive corrected Schwinger family has genuine ambient tempered
representatives. The three analytic-input axioms hold on those
representatives without any extra control over contact terms. -/
theorem FlatScalarOSAnalyticInput.exists_tempered_extension {S : FlatScalarFamily}
    (h : FlatScalarOSAnalyticInput S) :
    ∃ F : ScalarFamily, (∀ n w (f : collisionFlatSpace n), F n w f.val = S n f) ∧
      ScalarOSAnalyticInput F := by
  have hpoly (n : ℕ) : PolynormableSpace ℂ (Test n) :=
    (schwartz_withSeminorms ℂ (Slots n) ℂ).toPolynormableSpace
  have extn (n : ℕ) : ∃ g : StrongDual ℂ (Test n),
      ∀ f : collisionFlatSpace n, g f.val = S n f :=
    StrongDual.exists_extension (collisionFlatSpace n) (S n)
  choose g hg using extn
  let F : ScalarFamily := fun n _ => (g n).toPointwiseConvergenceCLM _ _ _ _
  have he (n : ℕ) (w : Fin n → PUnit) (f : collisionFlatSpace n) :
      F n w f.val = S n f := hg n f
  have hpair (p q : TestPolynomial (PUnit : Type)) : schwingerPair F p q = flatPair S p q := by
    rw [schwingerPair_eq_sum,flatPair]
    apply Finsupp.sum_congr
    intro x hx
    apply Finsupp.sum_congr
    intro y hy
    change star (p x) * q y *
      F (x.degree+y.degree) (reflectedLabels x y) (reflectedTestPair timeFlip x.test y.test) = _
    rw [he _ (reflectedLabels x y) ⟨_,reflectedTestPair_collisionFlat x.future y.future⟩]
  refine ⟨F,he,⟨?_,?_,?_,?_,⟨?_,?_⟩⟩⟩
  · intro w f
    have hf : CollisionFlat f := by
      intro x hx
      obtain ⟨i,_,_⟩ := hx
      exact Fin.elim0 i
    rw [he _ w ⟨f,hf⟩]
    exact h.normalized ⟨f,hf⟩
  · obtain ⟨s,A,b,hs,hA,hb,H⟩ := h.linear_growth
    refine ⟨s,A,b,hs,hA,hb,fun n w f hf => ?_⟩
    rw [he _ w ⟨f,hf⟩]
    exact H n ⟨f,hf⟩
  · intro n w f hf a
    rw [he _ w ⟨f,hf⟩,he _ w ⟨_,collisionFlat_translation hf a⟩]
    exact h.translations n ⟨f,hf⟩ a
  · intro n w f hf R hR
    rw [he _ w ⟨f,hf⟩,he _ w ⟨_,collisionFlat_rotation hf R⟩]
    exact h.rotations n ⟨f,hf⟩ R hR
  · intro p q
    rw [hpair q p,hpair p q]
    exact h.hermitian p q
  · intro p
    rw [hpair]
    exact h.nonnegative p

/-- The pure vacuum is a genuine corrected Schwinger family: arity zero
is evaluation on the empty tuple, every nonempty arity vanishes. -/
private def flatVacuum : FlatScalarFamily :=
  fun n => if n = 0 then
    ((BoundedContinuousFunction.evalCLM ℂ (0 : Slots n)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Slots n) ℂ)).comp
      (collisionFlatSpace n).subtypeL
  else 0

private theorem flatVacuum_apply (n : ℕ) (f : collisionFlatSpace n) :
    flatVacuum n f = if n = 0 then f.val 0 else 0 := by
  by_cases h : n = 0 <;> simp [flatVacuum,h]

/-- The primitive corrected input is inhabited by the normalized
vacuum family, not a vacuous system of analytic assumptions. -/
theorem primitive_OS_input_inhabited :
    ∃ S : FlatScalarFamily, FlatScalarOSAnalyticInput S := by
  let v (x : PositiveWord (PUnit : Type)) : ℂ := if x.degree = 0 then x.test 0 else 0
  have hK (x y : PositiveWord (PUnit : Type)) :
      flatVacuum (x.degree+y.degree)
        ⟨reflectedTestPair timeFlip x.test y.test,reflectedTestPair_collisionFlat x.future y.future⟩ =
      inner ℂ (v x) (v y) := by
    rw [flatVacuum_apply]
    by_cases hx : x.degree=0
    · by_cases hy : y.degree=0
      · simp only [ite_true,v,hx,hy,reflectedTestPair_apply]
        rw [show (fun i => timeFlip ((0 : Slots (x.degree+y.degree)) (Fin.castAdd y.degree i.rev))) =
            (0 : Slots x.degree) from funext (fun i => Fin.elim0 (Fin.cast hx i)),show
            (fun j => (0 : Slots (x.degree+y.degree)) (Fin.natAdd x.degree j)) =
            (0 : Slots y.degree) from funext (fun j => Fin.elim0 (Fin.cast hy j))]
        rw [RCLike.inner_apply']
        rfl
      · simp [v,hx,hy]
    · simp [v,hx]
  have hp (p q : TestPolynomial (PUnit : Type)) :
      flatPair flatVacuum p q = inner ℂ (realizePolynomial v p) (realizePolynomial v q) := by
    rw [realizePolynomial_inner_sum, flatPair]
    apply Finsupp.sum_congr
    intro x _
    apply Finsupp.sum_congr
    intro y _
    rw [hK]
  refine ⟨flatVacuum,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro f
    simp [flatVacuum_apply]
  · refine ⟨1,1,0,by norm_num,by norm_num,by norm_num,fun n f => ?_⟩
    rw [flatVacuum_apply]
    by_cases hn : n=0
    · subst n
      simpa [osWeight,iteratedFDeriv_zero_apply] using
        osGrowthNorm_ge_weightedDerivative f.val (le_rfl : 0≤0)
          (0 : Slots 0) (Fin.elim0 : Fin 0 → Fin 0 × Fin 4)
    · simpa [hn] using osGrowthNorm_nonneg (n*1) f.val
  · intro n f a
    simp only [flatVacuum_apply]
    by_cases hn : n=0
    · subst n
      simpa only [ite_true,translationTest_apply] using
        congrArg f.val (Subsingleton.elim (0 : Slots 0) (fun j => (0 : Slots 0) j+a))
    · simp [hn]
  · intro n f R hR
    simp only [flatVacuum_apply]
    by_cases hn : n=0
    · subst n
      simpa only [ite_true,rotateTest_apply] using
        congrArg f.val (Subsingleton.elim (0 : Slots 0) (fun j => R ((0 : Slots 0) j)))
    · simp [hn]
  · intro p q
    rw [hp q p,hp p q]
    exact inner_conj_symm _ _
  · intro p
    rw [hp]
    exact inner_self_nonneg (𝕜 := ℂ) (x := realizePolynomial v p)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

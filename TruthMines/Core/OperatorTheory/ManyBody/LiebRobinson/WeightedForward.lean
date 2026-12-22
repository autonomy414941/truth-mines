module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SpatialWeights
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ScalarComparison

/-!
# Weighted comparison and the forward-time boundary estimate

The estimate is proved first for arbitrary supports by comparison with a
scalar supersolution. A last boundary-only Duhamel step removes the interior
of the first observable's support.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

private noncomputable def profile (K : ι → ι → ℝ) (C g : ℝ) (X Y : Finset ι) : ℝ :=
  overlapIndicator X Y + (g - 1) / C * pairWeight K X Y

omit [Fintype ι] in
private theorem profile_nonneg {K : ι → ι → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    {C g : ℝ} (hC : 0 < C) (hg : 1 ≤ g) (X Y : Finset ι) :
    0 ≤ profile K C g X Y := by
  unfold profile
  apply add_nonneg
  · unfold overlapIndicator
    split <;> positivity
  · exact mul_nonneg (div_nonneg (sub_nonneg.mpr hg) hC.le) <|
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hK x y

private theorem weightedProfile_le (Φ : Interaction d a b) (r : ℝ)
    (I : Finset (Finset ι)) (E Y : Finset ι) (K : ι → ι → ℝ) (p C g : ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hp : 0 ≤ p) (hC : 0 < C) (hg : 1 ≤ g)
    (hConv : ∀ x y, ∑ z, K x z * K z y ≤ C * K x y)
    (hPair : ∀ x y, Φ.pairStrength x y r ≤ p * K x y)
    (hTouch : ∀ Z ∈ I, 0 < ‖Φ.term Z r‖ → (Z ∩ E).Nonempty) :
    (∑ Z ∈ I, ‖Φ.term Z r‖ * profile K C g Z Y) ≤ p * pairWeight K E Y * g := by
  let q := (g - 1) / C
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hg) hC.le
  have h₁ := Φ.weighted_overlap_le r I E Y K p hPair hTouch
  have h₂ := Φ.weighted_continuation_le r I E Y K p C hK hp hConv hPair hTouch
  calc
    _ = (∑ Z ∈ I, ‖Φ.term Z r‖ * overlapIndicator Z Y) +
        q * ∑ Z ∈ I, ‖Φ.term Z r‖ * pairWeight K Z Y := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Z _
      unfold profile q
      ring
    _ ≤ p * pairWeight K E Y + q * (p * C * pairWeight K E Y) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hq)
    _ = _ := by
      unfold q
      field_simp [ne_of_gt hC]
      ring

private theorem Interaction.exists_surfaceMass_bound (Φ : Interaction d a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc a b, ∀ X,
      (∑ Z ∈ surface X, ‖Φ.term Z r‖) ≤ M := by
  classical
  let S := (Finset.univ : Finset ι).powerset
  have hc : ContinuousOn (fun r => ∑ Z ∈ S, ‖Φ.term Z r‖) (Icc a b) :=
    continuousOn_finsetSum _ fun Z _ => (Φ.continuousOn_term Z).norm
  let T : C(Icc a b, ℝ) := ⟨fun r => ∑ Z ∈ S, ‖Φ.term Z r‖,
    continuousOn_iff_continuous_domRestrict.mp hc⟩
  refine ⟨‖T‖, norm_nonneg _, fun r hr X => ?_⟩
  calc
    _ ≤ ∑ Z ∈ S, ‖Φ.term Z r‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      exact fun _ _ _ => norm_nonneg _
    _ ≤ ‖T ⟨r, hr⟩‖ := le_abs_self _
    _ ≤ ‖T‖ := ContinuousMap.norm_coe_le_norm T ⟨r, hr⟩

private theorem surface_pos_touches (Φ : Interaction d a b) {r : ℝ}
    (hr : r ∈ Icc a b) (X : Finset ι) {Z : Finset ι} (hZ : Z ∈ surface X)
    (hw : 0 < ‖Φ.term Z r‖) : (Z ∩ X).Nonempty := by
  obtain ⟨x, hx⟩ := Φ.surface_touches_boundary hZ hr hw
  obtain ⟨hxZ, hxB⟩ := Finset.mem_inter.mp hx
  exact ⟨x, Finset.mem_inter.mpr ⟨hxZ, Φ.boundary_subset X hxB⟩⟩

private theorem recurrence_with_majorant (Φ : Interaction d a b) (hab : a ≤ b)
    (hd : ∀ i, 0 < d i) {U : ℝ → ℝ → SpinOp d} (hU : IsPropagator Φ U)
    (hUc : ∀ s, Continuous (fun t => U t s)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {X Y : Finset ι} {A B : SpinOp d} (hA : SupportedOn X A) (hB : SupportedOn Y B)
    {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc s t))
    (hz : ∀ r ∈ Icc s t,
      (∑ Z ∈ surface X, ‖⁅heisenberg U r s (Φ.term Z r), B⁆‖) ≤ 2 * ‖B‖ * z r) :
    ‖⁅heisenberg U t s A, B⁆‖ ≤
      2 * ‖A‖ * ‖B‖ * (overlapIndicator X Y + 2 * ∫ r in s..t, z r) := by
  let W := fun r => ∑ Z ∈ surface X, ‖⁅heisenberg U r s (Φ.term Z r), B⁆‖
  have hBc : ContinuousOn (fun _ : ℝ => B) (Icc a b) := continuousOn_const
  have hWc : ContinuousOn W (Icc s t) := by
    apply ContinuousOn.mono _ (Icc_subset_Icc hs.1 ht.2)
    refine continuousOn_finsetSum _ fun Z _ => ?_
    have h₁ : ContinuousOn (fun r => heisenberg U r s (Φ.term Z r)) (Icc a b) :=
      ((hUc s).star.continuousOn.mul (Φ.continuousOn_term Z)).mul (hUc s).continuousOn
    change ContinuousOn (fun r => ‖heisenberg U r s (Φ.term Z r) * B -
      B * heisenberg U r s (Φ.term Z r)‖) (Icc a b)
    exact ((h₁.mul hBc).sub (hBc.mul h₁)).norm
  have hc : ContinuousOn (fun r => 2 * ‖B‖ * z r) (Icc s t) := continuousOn_const.mul hzc
  have hInt : (∫ r in s..t, W r) ≤ 2 * ‖B‖ * ∫ r in s..t, z r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hst (hWc.intervalIntegrable_of_Icc hst)
      (hc.intervalIntegrable_of_Icc hst) hz
  calc
    _ ≤ 2 * ‖A‖ * ‖B‖ * overlapIndicator X Y + 2 * ‖A‖ * ∫ r in s..t, W r :=
      Φ.boundary_duhamel hab hd hU hUc hs ht hst hA hB
    _ ≤ 2 * ‖A‖ * ‖B‖ * overlapIndicator X Y + 2 * ‖A‖ * (2 * ‖B‖ * ∫ r in s..t, z r) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hInt (by positivity))
    _ = _ := by ring

private theorem forward_profile (Φ : Interaction d a b) (hab : a ≤ b)
    (hd : ∀ i, 0 < d i) {U : ℝ → ℝ → SpinOp d} (hU : IsPropagator Φ U)
    (hUc : ∀ s, Continuous (fun t => U t s)) (K : ι → ι → ℝ) (C : ℝ) (p : ℝ → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hC : 0 < C) (hp : ContinuousOn p (Icc a b))
    (hConv : ∀ x y, ∑ z, K x z * K z y ≤ C * K x y)
    (hRate : ∀ r ∈ Icc a b, 0 ≤ p r ∧ ∀ x y, Φ.pairStrength x y r ≤ p r * K x y)
    {s : ℝ} (hs : s ∈ Icc a b) {Y : Finset ι} {B : SpinOp d} (hB : SupportedOn Y B) :
    ∀ t ∈ Icc a b, s ≤ t → ∀ X (A : SpinOp d), SupportedOn X A →
      ‖⁅heisenberg U t s A, B⁆‖ ≤
        2 * ‖A‖ * ‖B‖ * profile K C (growth C p s t) X Y := by
  obtain ⟨M, hM, hMass⟩ := Φ.exists_surfaceMass_bound
  have hg (t : ℝ) (ht : t ∈ Icc a b) (hst : s ≤ t) : 1 ≤ growth C p s t :=
    one_le_growth C hC.le hst fun r hr => (hRate r (Icc_subset_Icc hs.1 ht.2 hr)).1
  have hind (n : ℕ) : ∀ t ∈ Icc a b, s ≤ t → ∀ X (A : SpinOp d), SupportedOn X A →
      ‖⁅heisenberg U t s A, B⁆‖ ≤
        2 * ‖A‖ * ‖B‖ * (profile K C (growth C p s t) X Y + factorialRemainder M s n t) := by
    induction n with
    | zero =>
      intro t ht hst X A _
      have hA' : ‖heisenberg U t s A‖ = ‖A‖ :=
        norm_unitary_conjugate (hU.unitary t ht s hs) A
      rw [factorialRemainder_zero]
      calc
        _ ≤ 2 * ‖heisenberg U t s A‖ * ‖B‖ := norm_commutator_le _ _
        _ = 2 * ‖A‖ * ‖B‖ * 1 := by rw [hA', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (profile_nonneg hK hC (hg t ht hst) X Y)) (by positivity)
    | succ n ih =>
      intro t ht hst X A hA
      let W := pairWeight K X Y
      let z := fun r => W * (p r * growth C p s r) + M * factorialRemainder M s n r
      have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      have h₁c : ContinuousOn (fun r => W * (p r * growth C p s r)) (Icc s t) :=
        (continuousOn_const.mul (hp.mul (continuousOn_growth hab C hp hs))).mono hsub
      have h₂c : ContinuousOn (fun r => M * factorialRemainder M s n r) (Icc s t) :=
        continuousOn_const.mul (continuous_factorialRemainder M s n).continuousOn
      have hz (r : ℝ) (hr : r ∈ Icc s t) :
          (∑ Z ∈ surface X, ‖⁅heisenberg U r s (Φ.term Z r), B⁆‖) ≤
            2 * ‖B‖ * z r := by
        have hr' := hsub hr
        have hP := weightedProfile_le Φ r (surface X) X Y K (p r) C (growth C p s r)
          hK (hRate r hr').1 hC (hg r hr' hr.1) hConv (hRate r hr').2
          (fun Z hZ hw => surface_pos_touches Φ hr' X hZ hw)
        have hR :
            (∑ Z ∈ surface X, ‖Φ.term Z r‖ * factorialRemainder M s n r) ≤
              M * factorialRemainder M s n r := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hMass r hr' X)
            (factorialRemainder_nonneg hM hr.1 n)
        calc
          _ ≤ ∑ Z ∈ surface X, 2 * ‖Φ.term Z r‖ * ‖B‖ *
              (profile K C (growth C p s r) Z Y + factorialRemainder M s n r) :=
            Finset.sum_le_sum fun Z _ =>
              ih r hr' hr.1 Z (Φ.term Z r) (Φ.supported_term Z r hr')
          _ = 2 * ‖B‖ * (
                (∑ Z ∈ surface X, ‖Φ.term Z r‖ * profile K C (growth C p s r) Z Y) +
                  ∑ Z ∈ surface X, ‖Φ.term Z r‖ * factorialRemainder M s n r) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun Z _ => by ring
          _ ≤ 2 * ‖B‖ * (p r * W * growth C p s r + M * factorialRemainder M s n r) :=
            mul_le_mul_of_nonneg_left (add_le_add hP hR) (by positivity)
          _ = _ := by dsimp [z]; ring
      have hrec := recurrence_with_majorant Φ hab hd hU hUc hs ht hst hA hB (z := z) (h₁c.add h₂c) hz
      have hInt : 2 * (∫ r in s..t, z r) =
          (growth C p s t - 1) / C * W + factorialRemainder M s (n + 1) t := by
        unfold z
        rw [intervalIntegral.integral_add (h₁c.intervalIntegrable_of_Icc hst)
            (h₂c.intervalIntegrable_of_Icc hst),
          intervalIntegral.integral_const_mul W,
          integral_rate_mul_growth hab C hC hp hs ht, mul_add, integral_factorialRemainder_succ]
        field_simp [ne_of_gt hC]
      rw [hInt] at hrec
      simpa [profile, W, add_assoc] using hrec
  intro t ht hst X A hA
  have hlim :
      Tendsto (fun n => 2 * ‖A‖ * ‖B‖ *
        (profile K C (growth C p s t) X Y + factorialRemainder M s n t)) atTop
        (𝓝 (2 * ‖A‖ * ‖B‖ * profile K C (growth C p s t) X Y)) := by
    simpa only [add_zero] using tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_factorialRemainder M s t))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hind n t ht hst X A hA)

/-- The first-boundary Lieb–Robinson estimate, for forward time. -/
theorem Interaction.forward_boundary_estimate (Φ : Interaction d a b) (hab : a ≤ b)
    (hd : ∀ i, 0 < d i) {U : ℝ → ℝ → SpinOp d} (hU : IsPropagator Φ U)
    (hUc : ∀ s, Continuous (fun t => U t s)) (K : ι → ι → ℝ) (C : ℝ) (p : ℝ → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hC : 0 < C) (hp : ContinuousOn p (Icc a b))
    (hConv : ∀ x y, ∑ z, K x z * K z y ≤ C * K x y)
    (hRate : ∀ r ∈ Icc a b, 0 ≤ p r ∧ ∀ x y, Φ.pairStrength x y r ≤ p r * K x y)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {X Y : Finset ι} (hXY : Disjoint X Y) {A B : SpinOp d}
    (hA : SupportedOn X A) (hB : SupportedOn Y B) :
    ‖⁅heisenberg U t s A, B⁆‖ ≤
      2 * ‖A‖ * ‖B‖ / C * (growth C p s t - 1) * pairWeight K (Φ.boundary X) Y := by
  let W := pairWeight K (Φ.boundary X) Y
  let z := fun r => W * (p r * growth C p s r)
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hzc : ContinuousOn z (Icc s t) :=
    (continuousOn_const.mul (hp.mul (continuousOn_growth hab C hp hs))).mono hsub
  have hprof := forward_profile Φ hab hd hU hUc K C p hK hC hp hConv hRate hs hB
  have hstep (r : ℝ) (hr : r ∈ Icc s t) :
      (∑ Z ∈ surface X, ‖⁅heisenberg U r s (Φ.term Z r), B⁆‖) ≤
        2 * ‖B‖ * z r := by
    have hr' := hsub hr
    have hg : 1 ≤ growth C p s r :=
      one_le_growth C hC.le hr.1 fun u hu =>
        (hRate u ⟨hs.1.trans hu.1, hu.2.trans hr'.2⟩).1
    calc
      _ ≤ ∑ Z ∈ surface X, 2 * ‖Φ.term Z r‖ * ‖B‖ * profile K C (growth C p s r) Z Y :=
        Finset.sum_le_sum fun Z _ =>
          hprof r hr' hr.1 Z (Φ.term Z r) (Φ.supported_term Z r hr')
      _ = 2 * ‖B‖ * (∑ Z ∈ surface X, ‖Φ.term Z r‖ * profile K C (growth C p s r) Z Y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Z _ => by ring
      _ ≤ 2 * ‖B‖ * (p r * W * growth C p s r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact weightedProfile_le Φ r (surface X) (Φ.boundary X) Y K (p r) C
          (growth C p s r) hK (hRate r hr').1 hC hg hConv (hRate r hr').2
          (fun Z hZ hw => Φ.surface_touches_boundary hZ hr' hw)
      _ = _ := by dsimp [z]; ring
  have hrec := recurrence_with_majorant Φ hab hd hU hUc hs ht hst hA hB hzc hstep
  unfold overlapIndicator at hrec
  rw [ite_eq_left hXY, zero_add] at hrec
  have hInt : (∫ r in s..t, z r) = W * ((growth C p s t - 1) / (2 * C)) := by
    unfold z
    rw [intervalIntegral.integral_const_mul, integral_rate_mul_growth hab C hC hp hs ht]
  rw [hInt] at hrec
  refine hrec.trans_eq ?_
  dsimp [W]
  field_simp [ne_of_gt hC]

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

module

public import TruthMines.Results.RepeatedFrameMinimizers.RowRounding
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Monotonicity in the two multiplicity counts

At fixed quotient `k`, write `a = d - r` and `b = r`. If a configuration beats the
balanced basis then so does its orthogonal sum with any number of new axes of
multiplicities `k` and `k+1`. Thus the optimality sets shrink in the product order
on `(a,b)`. Amplifying a strict improvement by orthogonal sums reduces exact quotient
invariance to an asymptotic energy bound at equal counts.
-/

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {d D N M k : ℕ}

private theorem orthogonal_sum {p : ℝ} (hp : 0 < p)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} {Y : Fin M → EuclideanSpace 𝕜 (Fin D)}
    (hX : IsUnitConfig X) (hY : IsUnitConfig Y) :
    ∃ Z : Fin (N + M) → EuclideanSpace 𝕜 (Fin (d + D)), IsUnitConfig Z ∧
      framePotential p Z = framePotential p X + framePotential p Y := by
  let e : Fin (N + M) ≃ Fin N ⊕ Fin M := finSumFinEquiv.symm
  let U := (((EuclideanSpace.basisFun (Fin d) 𝕜).prod
    (EuclideanSpace.basisFun (Fin D) 𝕜)).reindex finSumFinEquiv).repr
  let Z : Fin N ⊕ Fin M → WithLp 2 (EuclideanSpace 𝕜 (Fin d) × EuclideanSpace 𝕜 (Fin D)) :=
    Sum.elim (fun i ↦ WithLp.toLp 2 (X i, 0)) (fun j ↦ WithLp.toLp 2 (0, Y j))
  refine ⟨fun i ↦ U (Z (e i)), ?_, ?_⟩
  · intro i
    rw [U.norm_map]
    rcases e i with i | i
    · simp [Z, hX i]
    · simp [Z, hY i]
  · unfold framePotential
    simp_rw [U.inner_map_map]
    rw [e.sum_comp (fun a ↦ ∑ j, ‖⟪Z a, Z (e j)⟫_𝕜‖ ^ p)]
    simp_rw [fun a ↦ e.sum_comp (fun b ↦ ‖⟪Z a, Z b⟫_𝕜‖ ^ p)]
    simp [Fintype.sum_sum_type, Z, WithLp.prod_inner_apply, Real.zero_rpow hp.ne']

/-- Optimality on a larger orthogonal sum forces optimality on either summand
when the two cardinalities belong to the same closed quotient interval. -/
theorem balancedMinimizes_of_padding (hd : 0 < d) (hD : 0 < D)
    (hl : k * d ≤ N) (hu : N ≤ (k + 1) * d) (hl' : k * D ≤ M) (hu' : M ≤ (k + 1) * D)
    {p : ℝ} (hp : 0 < p) (h : balancedMinimizes 𝕜 (d + D) (N + M) p) :
    balancedMinimizes 𝕜 d N p := by
  intro X hX
  have hY := isBalancedRepeatedBasis_canonical 𝕜 (N := M) hD
  obtain ⟨Z, hZ, he⟩ := orthogonal_sum hp hX (isUnitConfig_of_isBalancedRepeatedBasis hY)
  have hz := h Z hZ
  rw [he, framePotential_of_isBalancedRepeatedBasis hD hp hY,
      balancedEnergy_linear hD hl' hu',
      balancedEnergy_linear (Nat.add_pos_left hd D)
        (show k * (d + D) ≤ N + M by rw [mul_add]; omega)
        (by rw [mul_add]; omega)] at hz
  rw [balancedEnergy_linear hd hl hu]
  push_cast at hz
  linarith

/-- Adding light or heavy axes can only decrease the range of minimizing exponents.
Here `a,b` count axes occurring `k,k+1` times, respectively. -/
theorem optimalitySet_antitone_counts (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    {a b A B : ℕ} (hd : 0 < a + b) (ha : a ≤ A) (hb : b ≤ B) :
    optimalitySet 𝕜 (A + B) (k * (A + B) + B) ⊆
      optimalitySet 𝕜 (a + b) (k * (a + b) + b) := by
  intro p hp
  by_cases he : a + b = A + B
  · obtain rfl : A = a := by omega
    obtain rfl : B = b := by omega
    exact hp
  let D := A + B - (a + b)
  have hD : 0 < D := by unfold D; omega
  have hs : a + b + D = A + B := by unfold D; omega
  have hm : k * (a + b) + b + (k * D + (B - b)) = k * (A + B) + B := by
    conv_rhs => rw [← hs, mul_add]
    omega
  refine ⟨hp.1, hp.2.1, balancedMinimizes_of_padding hd hD (k := k)
    (by omega) (by rw [add_mul, one_mul]; omega)
    (M := k * D + (B - b)) (by omega) (by rw [add_mul, one_mul]; unfold D; omega) hp.1 ?_⟩
  rw [hm, hs]
  exact hp.2.2

/-- The transition exponent is attained for every `N ≥ d > 0`. -/
theorem transitionExponent_mem (𝕜 : Type*) [RCLike 𝕜] (hd : 0 < d) (hk : 0 < k)
    (hl : k * d ≤ N) (hu : N ≤ (k + 1) * d) :
    transitionExponent 𝕜 d N ∈ optimalitySet 𝕜 d N := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let q := 2 * (k : ℝ) / (k + 1)
  have hq : 0 < q := by unfold q; positivity
  have hqmem : q ∈ optimalitySet 𝕜 d N := by
    refine ⟨hq, (div_le_iff₀ (by positivity)).mpr (by linarith), fun X hX ↦ ?_⟩
    exact (repeated_basis_optimality_of_quotient_aux hd hk hl hu hq le_rfl hX).1
  have hne : (optimalitySet 𝕜 d N).Nonempty := ⟨_, hqmem⟩
  have hbdd : BddAbove (optimalitySet 𝕜 d N) := ⟨2, fun _ h ↦ h.2.1⟩
  let t := transitionExponent 𝕜 d N
  have ht : 0 < t := hq.trans_le (le_csSup hbdd hqmem)
  refine ⟨ht, csSup_le hne fun _ h ↦ h.2.1, fun X hX ↦ ?_⟩
  by_contra! h
  have hc : ContinuousAt (fun p : ℝ ↦ framePotential p X) t :=
    (framePotential_continuousOn X).continuousAt (Ioi_mem_nhds ht)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (gt_mem_nhds h))
  obtain ⟨p, hp, hp'⟩ := exists_lt_of_lt_csSup hne (show t - ε < t by linarith)
  have hpt : p ≤ t := le_csSup hbdd hp
  exact (hp.2.2 X hX).not_gt (hball (show dist p t < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))

/-- The planar threshold is the largest possible at fixed quotient. -/
theorem transitionExponent_le_planar (𝕜 : Type*) [RCLike 𝕜]
    (hk : 0 < k) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    transitionExponent 𝕜 (a + b) (k * (a + b) + b) ≤ transitionExponent 𝕜 2 (2 * k + 1) := by
  have hsub := optimalitySet_antitone_counts 𝕜 k (by decide : 0 < 1 + 1) ha hb
  rw [show 1 + 1 = 2 by rfl, mul_comm k 2] at hsub
  exact le_csSup (show BddAbove (optimalitySet 𝕜 2 (2 * k + 1)) from ⟨2, fun _ h ↦ h.2.1⟩)
    (hsub (transitionExponent_mem 𝕜 (by omega) hk (by omega) (by rw [add_mul, one_mul]; omega)))

/-- For fixed `k`, quotient-only dependence reduces exactly to testing the planar
endpoint on arbitrarily large balanced pairs of multiplicity counts. -/
theorem quotient_invariance_iff_cofinal_midpoints (𝕜 : Type*) [RCLike 𝕜] (hk : 0 < k) :
    (∀ a b : ℕ, 0 < a → 0 < b →
      transitionExponent 𝕜 (a + b) (k * (a + b) + b) = transitionExponent 𝕜 2 (2 * k + 1)) ↔
    (∀ n : ℕ, ∃ m : ℕ, n < m ∧
      balancedMinimizes 𝕜 (2 * m) ((2 * k + 1) * m) (transitionExponent 𝕜 2 (2 * k + 1))) := by
  constructor
  · intro h n
    let m := n + 1
    have hm : 0 < m := Nat.succ_pos _
    have ht := transitionExponent_mem 𝕜 (show 0 < m + m by omega) hk
      (N := k * (m + m) + m) (by omega) (by rw [add_mul, one_mul]; omega)
    rw [h m m hm hm, show k * (m + m) + m = (2 * k + 1) * m by ring, ← two_mul] at ht
    exact ⟨m, by omega, ht.2.2⟩
  · intro h a b ha hb
    refine le_antisymm (transitionExponent_le_planar 𝕜 hk ha hb) ?_
    obtain ⟨m, hm, ht⟩ := h (a + b)
    have hplan := transitionExponent_mem 𝕜 (by decide : 0 < 2) hk (N := 2 * k + 1)
      (by omega) (by omega)
    have hsub := optimalitySet_antitone_counts 𝕜 k (show 0 < a + b by omega)
      (show a ≤ m by omega) (show b ≤ m by omega)
    rw [show k * (m + m) + m = (2 * k + 1) * m by ring, ← two_mul] at hsub
    exact le_csSup (show BddAbove (optimalitySet 𝕜 (a+b) (k*(a+b)+b)) from
      ⟨2, fun _ h ↦ h.2.1⟩) (hsub ⟨hplan.1, hplan.2.1, ht⟩)

private lemma midpoint_energy {m : ℕ} (hm : 0 < m) (k : ℕ) :
    balancedEnergy (2 * m) ((2 * k + 1) * m) =
      (2 * (k : ℝ) ^ 2 + 2 * k + 1) * m := by
  rw [balancedEnergy_linear (k := k) (by omega) (by nlinarith) (by nlinarith)]
  push_cast
  ring

/-- A fixed improvement at one midpoint gives improvements growing linearly in the size
at every larger midpoint. Use orthogonal copies and fill any remainder with a balanced basis. -/
private theorem amplify_midpoint {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 < p)
    {X : Fin ((2 * k + 1) * m) → EuclideanSpace 𝕜 (Fin (2 * m))} (hX : IsUnitConfig X)
    {δ : ℝ} (hδ : 0 < δ)
    (hx : framePotential p X + δ * m ≤ balancedEnergy (2 * m) ((2 * k + 1) * m))
    (M : ℕ) (hM : 0 < M) :
    ∃ Y : Fin ((2 * k + 1) * M) → EuclideanSpace 𝕜 (Fin (2 * M)), IsUnitConfig Y ∧
      framePotential p Y + δ * (M - (m : ℝ)) ≤ balancedEnergy (2 * M) ((2 * k + 1) * M) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h : M ≤ m
    · have hY := isBalancedRepeatedBasis_canonical 𝕜 (N := (2 * k + 1) * M)
        (show 0 < 2 * M by omega)
      refine ⟨_, isUnitConfig_of_isBalancedRepeatedBasis hY, ?_⟩
      rw [framePotential_of_isBalancedRepeatedBasis (by omega) hp hY]
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr (by exact_mod_cast h)))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    have hn : 0 < n := by omega
    obtain ⟨Y, hY, hy⟩ := ih n (by omega) hn
    obtain ⟨Z, hZ, he⟩ := orthogonal_sum hp hX hY
    rw [midpoint_energy hM, mul_add 2 m n, mul_add (2 * k + 1) m n]
    refine ⟨Z, hZ, ?_⟩
    rw [he]
    rw [midpoint_energy hm] at hx
    rw [midpoint_energy hn] at hy
    push_cast
    linarith

/-- Exact quotient invariance is equivalent to an asymptotic lower bound at just the
planar exponent and the single ratio `k + 1/2`. For each positive tolerance per pair of
axes it suffices to find arbitrarily large sizes satisfying that tolerance. -/
theorem quotient_invariance_iff_asymptotic_midpoints_aux (𝕜 : Type*) [RCLike 𝕜] (hk : 0 < k) :
    (∀ a b : ℕ, 0 < a → 0 < b →
      transitionExponent 𝕜 (a + b) (k * (a + b) + b) = transitionExponent 𝕜 2 (2 * k + 1)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ m : ℕ, n < m ∧
      ∀ X : Fin ((2 * k + 1) * m) → EuclideanSpace 𝕜 (Fin (2 * m)), IsUnitConfig X →
        balancedEnergy (2 * m) ((2 * k + 1) * m) ≤
          framePotential (transitionExponent 𝕜 2 (2 * k + 1)) X + ε * m) := by
  rw [quotient_invariance_iff_cofinal_midpoints 𝕜 hk]
  constructor
  · intro h ε hε n
    obtain ⟨m, hm, ht⟩ := h n
    exact ⟨m, hm, fun X hX ↦ (ht X hX).trans (le_add_of_nonneg_right (by positivity))⟩
  intro h n
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m, by omega, ?_⟩
  intro X hX
  by_contra! hlt
  let p := transitionExponent 𝕜 2 (2 * k + 1)
  have hp : 0 < p := (transitionExponent_mem 𝕜 (by decide : 0 < 2) hk
    (N := 2 * k + 1) (by omega) (by omega)).1
  let δ := (balancedEnergy (2 * m) ((2 * k + 1) * m) - framePotential p X) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hm'
  have hx : framePotential p X + δ * m ≤ balancedEnergy (2 * m) ((2 * k + 1) * m) := by
    unfold δ
    rw [div_mul_cancel₀ _ hm'.ne']
    linarith
  obtain ⟨M, hM, hbound⟩ := h (δ / 2) (by positivity) (2 * m)
  obtain ⟨Y, hY, hy⟩ := amplify_midpoint hm hp hX hδ hx M (by omega)
  have hM' : 2 * (m : ℝ) < M := by exact_mod_cast hM
  have hbad := hy.trans (hbound Y hY)
  linarith only [hbad, mul_lt_mul_of_pos_left hM' hδ]

end TruthMines.Results.RepeatedFrameMinimizers

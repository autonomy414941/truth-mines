module

public import TruthMines.Core.RingTheory.LocalHomological.RateMean

@[expose] public section

namespace TruthMines.Core.RingTheory.LocalHomological

open Filter
open scoped Topology

/-- Exponentially discounted forward-shift envelope. This replaces any
bounded neighboring-Betti-ratio hypothesis: the envelope has a bounded
neighboring ratio by construction. -/
noncomputable def envelope (b : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  r^n * ∑' k : ℕ, (1/2 : ℝ)^k * normalized b r (n+k)

theorem envelope_summable {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) (n : ℕ) :
    Summable (fun k : ℕ => (1/2 : ℝ)^k * normalized b r (n+k)) := by
  obtain ⟨C,hC,hCb⟩ := hg (3/2) (by norm_num)
  have hs : Summable (fun k : ℕ => (C*(3/2 : ℝ)^n)*(3/4 : ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
    (normalized_nonneg hb hr.le _)) (fun k => ?_) hs
  calc
    _ ≤ (1/2 : ℝ)^k * (C*(3/2 : ℝ)^(n+k)) :=
      mul_le_mul_of_nonneg_left (hCb _) (by positivity)
    _ = _ := by rw [pow_add, show (3/4:ℝ) = (1/2)*(3/2) by norm_num, mul_pow]; ring

theorem normalized_envelope {b : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (n : ℕ) :
    normalized (envelope b r) r n =
      ∑' k : ℕ, (1/2 : ℝ)^k * normalized b r (n+k) := by
  unfold normalized envelope
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')

theorem envelope_dominates {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) (n : ℕ) :
    b n ≤ envelope b r n := by
  have h := (envelope_summable hb hr hg n).le_tsum 0
    (fun k _ => mul_nonneg (by positivity) (normalized_nonneg hb hr.le _))
  simp only [pow_zero, one_mul, Nat.add_zero] at h
  unfold envelope
  calc
    b n = r^n * normalized b r n := by unfold normalized; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le _)

theorem envelope_pos {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r : ℝ} (hr : 0 < r) (hg : SubexpUpper (normalized b r)) (n : ℕ) :
    0 < envelope b r n := (hb n).trans_le (envelope_dominates (fun j => (hb j).le) hr hg n)

theorem normalized_envelope_dominates {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) (n : ℕ) :
    normalized b r n ≤ normalized (envelope b r) r n :=
  div_le_div_of_nonneg_right (envelope_dominates hb hr hg n) (pow_nonneg hr.le _)

theorem envelope_SubexpUpper {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) :
    SubexpUpper (normalized (envelope b r) r) := by
  intro γ hγ
  let δ := min γ (3/2)
  have hδ : 1 < δ := lt_min hγ (by norm_num)
  have hδγ : δ ≤ γ := min_le_left ..
  have hδ2 : δ/2 < 1 := by
    have : δ ≤ 3/2 := min_le_right ..
    linarith
  obtain ⟨C,hC,hCb⟩ := hg δ hδ
  let S := ∑' k : ℕ, (δ/2)^k
  have hS : 0 ≤ S := tsum_nonneg (fun k => pow_nonneg (by positivity) _)
  refine ⟨C*S, mul_nonneg hC hS, fun n => ?_⟩
  rw [normalized_envelope hr]
  have hs := summable_geometric_of_lt_one (by positivity : 0 ≤ δ/2) hδ2
  calc
    _ ≤ ∑' k : ℕ, (C*δ^n)*(δ/2)^k := by
      apply (envelope_summable hb hr hg n).tsum_mono (hs.mul_left _)
      intro k
      calc
        _ ≤ (1/2 : ℝ)^k * (C*δ^(n+k)) :=
          mul_le_mul_of_nonneg_left (hCb _) (by positivity)
        _ = _ := by
          change (1/2:ℝ)^k * (C*δ^(n+k)) = (C*δ^n)*(δ/2)^k
          rw [pow_add, show δ/2 = (1/2:ℝ)*δ by ring, mul_pow]
          ring
    _ = (C*δ^n)*S := tsum_mul_left
    _ = (C*S)*δ^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hδγ _) (mul_nonneg hC hS)

theorem envelope_UnboundedMoment {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) {q : ℕ}
    (hu : UnboundedMoment (normalized b r) q) :
    UnboundedMoment (normalized (envelope b r) r) q := by
  intro C hC
  obtain ⟨N,hN⟩ := hu C hC
  exact ⟨N,hN.trans_le (normalized_envelope_dominates hb hr hg N)⟩

/-- The envelope recurrence gives its bounded neighboring ratio and the
normalization of the mean on the original Betti sequence. -/
theorem envelope_recursion {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) (n : ℕ) :
    envelope b r n = b n + (1/(2*r))*envelope b r (n+1) := by
  have hs := envelope_summable hb hr hg n
  have hsplit := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.add_zero] at hsplit
  have htail : (∑' k : ℕ, (1/2 : ℝ)^(k+1) * normalized b r (n+(k+1))) =
      (1/2 : ℝ) * (∑' k : ℕ, (1/2 : ℝ)^k * normalized b r (n+1+k)) := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    have hidx : n+(k+1) = n+1+k := by omega
    rw [hidx, pow_succ' (1/2:ℝ), mul_assoc]
  rw [htail] at hsplit
  unfold envelope
  rw [← hsplit]
  unfold normalized
  rw [pow_succ r n]
  field_simp [hr.ne']

theorem envelope_shift_le {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) (n : ℕ) :
    envelope b r (n+1) ≤ (2*r)*envelope b r n := by
  have h := envelope_recursion hb hr hg n
  have h' : envelope b r n ≥ (1/(2*r))*envelope b r (n+1) := by linarith [hb n]
  have h'' := mul_le_mul_of_nonneg_left h' (show 0≤2*r by positivity)
  calc
    envelope b r (n+1) = (2*r)*((1/(2*r))*envelope b r (n+1)) := by field_simp
    _ ≤ _ := h''

namespace Controlled

theorem envelope_base {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r)) :
    Controlled (envelope b r) b :=
  ⟨1, zero_le_one, fun n => by simpa [abs_of_nonneg (hb n)] using envelope_dominates hb hr hg n⟩

theorem envelope_shift {b f : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r))
    (hf : Controlled (envelope b r) f) : Controlled (envelope b r) (fun n => f (n+1)) := by
  obtain ⟨C,hC,hCf⟩ := hf
  refine ⟨C*(2*r), by positivity, fun n => ?_⟩
  calc
    _ ≤ C*envelope b r (n+1) := hCf _
    _ ≤ C*((2*r)*envelope b r n) :=
      mul_le_mul_of_nonneg_left (envelope_shift_le hb hr hg n) hC
    _ = _ := by ring

end Controlled

theorem envelope_mean_normalization {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r))
    (A : RateMean (envelope b r) r) : A.value b = 1/2 := by
  let B := envelope b r
  have hB : ∀ n, 0 ≤ B n := fun n => (envelope_pos hb hr hg n).le
  have hbase : Controlled B b := Controlled.envelope_base (fun n => (hb n).le) hr hg
  have hself : Controlled B B := Controlled.self hB
  have hshift : Controlled B (fun n => B (n+1)) :=
    Controlled.envelope_shift (fun n => (hb n).le) hr hg hself
  have heq : B = b + (1/(2*r)) • (fun n => B (n+1)) := by
    funext n
    exact envelope_recursion (fun n => (hb n).le) hr hg n
  have h := congrArg A.value heq
  rw [A.self hB, A.add hbase (hshift.smul _), A.smul hshift,
    A.shift hself hshift hB hr.le, A.self hB] at h
  have he : (1/(2*r))*r = 1/2 := by field_simp
  simp only [mul_one] at h
  rw [he] at h
  linarith

/-- Rescaling the envelope mean gives normalization on the original
positive sequence, with every finite iterate of its forward shift in the
controlled domain. -/
noncomputable def bettiMean {b : ℕ → ℝ} {r : ℝ}
    (A : RateMean (envelope b r) r) (f : ℕ → ℝ) : ℝ := 2*A.value f

theorem bettiMean_self {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r))
    (A : RateMean (envelope b r) r) : bettiMean A b = 1 := by
  rw [bettiMean, envelope_mean_normalization hb hr hg A]
  norm_num

end TruthMines.Core.RingTheory.LocalHomological

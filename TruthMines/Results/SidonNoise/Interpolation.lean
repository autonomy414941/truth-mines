module

public import TruthMines.Results.SidonNoise.Dilation

/-!
# Harmonic interpolation and supporting lines for the target bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

variable {q : ℕ} {D E K J a t b : ℝ}

theorem log_mix {U V L : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : 0 < U)
    (hv : 0 < V) (hl : 0 < L) (h : a*U + (1-a)*V ≤ L) :
    a * log U + (1-a) * log V ≤ log L := by
  have he (z : ℝ) (hz : 0 < z) : (log z - log L)*L ≤ z - L := by
    have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hz hl)) hl.le
    rw [log_div hz.ne' hl.ne', sub_mul (z/L), div_mul_cancel₀ _ hl.ne', one_mul] at hh
    exact hh
  apply le_of_mul_le_mul_right _ hl
  linarith [mul_le_mul_of_nonneg_left (he U hu) ha,
    mul_le_mul_of_nonneg_left (he V hv) (sub_nonneg.mpr ha')]

theorem harmonic {D E t : ℝ} (hd : 0 < D) (h1 : D ≤ t) (h2 : t ≤ E) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a * D⁻¹ + (1-a) * E⁻¹ = t⁻¹ := by
  have ht := hd.trans_le h1
  have he := ht.trans_le h2
  rcases (h1.trans h2).eq_or_lt with h|h
  · have hh := h1.antisymm (h2.trans_eq h.symm)
    exact ⟨1,by norm_num,le_rfl,by rw [hh]; ring⟩
  have hp := sub_pos.mpr ((inv_lt_inv₀ he hd).mpr h)
  refine ⟨(t⁻¹-E⁻¹)/(D⁻¹-E⁻¹), div_nonneg
    (sub_nonneg.mpr ((inv_le_inv₀ he ht).mpr h2)) hp.le,
    (div_le_one hp).mpr (sub_le_sub ((inv_le_inv₀ ht hd).mpr h1) le_rfl), ?_⟩
  have e := div_mul_cancel₀ (t⁻¹-E⁻¹) hp.ne'
  linarith

def size (q : ℕ) : ℝ := (q:ℝ) + 0.9 * √(q:ℝ) - 0.5

def target (q : ℕ) : ℝ := √(size q)

theorem size_lower (hq : 2 ≤ q) : 2 ≤ size q := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have he : 1 ≤ √(q:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  unfold size
  linarith

theorem size_pos (hq : 2 ≤ q) : 0 < size q := by linarith [size_lower hq]

theorem target_sq (hq : 2 ≤ q) : target q ^ 2 = size q := sq_sqrt (size_pos hq).le

theorem target_le (hq : 2 ≤ q) : target q ≤ √(q:ℝ) + 0.45 := by
  apply sqrt_le_iff.mpr
  unfold size
  exact ⟨by positivity,by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]⟩

theorem size_log (hq : 2 ≤ q) : log (size q) / 2 ≤ log (target q) := by
  rw [← target_sq hq, log_pow]
  push_cast
  linarith

theorem headroom (hq : 2 ≤ q) :
    (q:ℝ) - 1 + 0.095 + 0.9 * target q + 0.28 * (target q)⁻¹ ≤ size q := by
  let e := √(q:ℝ) + 0.45
  let t := target q
  have ht : 0 < t := sqrt_pos.mpr (size_pos hq)
  have he : e^2 - t^2 = 0.7025 := by
    unfold e t
    rw [target_sq hq, size]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  have he' : e ≤ 1.25 * t := by
    apply le_of_sq_le_sq _ (by positivity)
    have ht' : 2 ≤ t^2 := by rw [show t = target q from rfl, target_sq hq]; exact size_lower hq
    linarith
  have hgap := mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr (target_le hq))
  change e * (e-t) ≤ 1.25 * t * (e-t) at hgap
  have hval : size q = (q:ℝ)-1 + 0.095 + 0.9*e := by unfold e size; ring
  change _ + 0.28 * t⁻¹ ≤ _
  rw [hval]
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul _ (0.28 * t⁻¹), mul_assoc 0.28, inv_mul_cancel₀ ht.ne']
  change ((q:ℝ)-1+0.095+0.9*t)*t + 0.28*1 ≤ _
  linarith

/-- In coordinates (1/D,K), this is a line tangent to the curve
K = 0.9 D + 0.095 + 0.28 / D at D = b, written without divisions. -/
def Below (b D K : ℝ) : Prop :=
  K*D + 0.9*(b-D)^2 ≤ (0.9*D + 0.095)*D + 0.28

theorem Below.linear (hk : Below b D K) (hd : 0 < D) :
    K ≤ 0.095 + 1.8*b - (0.9*b^2-0.28)*D⁻¹ := by
  apply le_of_mul_le_mul_right _ hd
  rw [sub_mul, mul_assoc (0.9*b^2-0.28), inv_mul_cancel₀ hd.ne', mul_one]
  unfold Below at hk
  linarith

theorem cost_mix (hq : 2 ≤ q) (hd : 0 < D) (he : 0 < E) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : a * D⁻¹ + (1-a) * E⁻¹ = (target q)⁻¹)
    (hk : Below b D K) (hj : Below b E J) :
    a * ((q:ℝ)-1+K) + (1-a)*((q:ℝ)-1+J) ≤ size q := by
  let t := target q
  have ht : 0 < t := sqrt_pos.mpr (size_pos hq)
  have hh : 1.8*b - 0.9*b^2*t⁻¹ ≤ 0.9*t := by
    apply le_of_mul_le_mul_right _ ht
    rw [sub_mul, mul_assoc (0.9*b^2), inv_mul_cancel₀ ht.ne', mul_one]
    linarith [sq_nonneg (b-t)]
  change _ = t⁻¹ at hm
  refine le_trans ?_ (headroom hq)
  change _ ≤ (q:ℝ)-1 + 0.095 + 0.9*t + 0.28*t⁻¹
  linarith [mul_le_mul_of_nonneg_left (hk.linear hd) ha,
    mul_le_mul_of_nonneg_left (hj.linear he) (sub_nonneg.mpr ha'),
    congrArg (fun z ↦ (0.9*b^2-0.28)*z) hm]

theorem interpolate (hq : 2 ≤ q) (h : Available q D K) (h' : Available q E J)
    (h1 : D ≤ target q) (h2 : target q ≤ E) (hk : Below b D K) (hj : Below b E J) :
    RateLE q (log (size q) / 2) := by
  obtain ⟨hd,_,_,_,_,_,_,hp,hp',hu⟩ := h
  obtain ⟨he,_,_,_,_,_,_,hr,hr',hv⟩ := h'
  obtain ⟨a,ha,ha',hm⟩ := harmonic hd h1 h2
  apply mix_bound hp hr hu hv ha ha'
  · have hc := cost_mix hq hd he ha ha' hm hk hj
    exact (log_mix ha ha' hu.pos hv.pos (size_pos hq) hc).trans_eq (by ring)
  · have ht := hd.trans_le h1
    have hh := log_mix ha ha' (inv_pos.mpr hd) (inv_pos.mpr he) (inv_pos.mpr ht) hm.le
    simp only [log_inv] at hh
    linarith [size_log hq, mul_le_mul_of_nonneg_left hp' ha,
      mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr ha')]

end TruthMines.Results.SidonNoise

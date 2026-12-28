module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEuler

/-!
# The four Euler factors and the sharp zero-mode gap
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


def two (s : ℝ) (n : ℕ) (f : Fn) := euler s (n+1) (euler s (n+2) f)

def four (s t : ℝ) (n p : ℕ) (f : Fn) := two s n (two t p f)

def Gap (n p : ℕ) : Prop :=
  24 ≤ ((n+1 : ℕ) : ℝ) * (n+2 : ℕ) * (p+1 : ℕ) * (p+2 : ℕ)

lemma gap_single (n : ℕ) : Gap n (n+2) := by
  unfold Gap
  push_cast
  ring_nf
  have h := Nat.cast_nonneg (α := ℝ) n
  nlinarith [sq_nonneg (n : ℝ), pow_nonneg h 3, pow_nonneg h 4]

lemma gap_split : Gap 2 0 := by norm_num [Gap]

theorem four_bound {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    {f : Fn} (hf : Regular f) {n p : ℕ} (gap : Gap n p) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z ∈ inside, ‖four s t n p f z‖ ≤ 6 * B) :
    ∀ z ∈ inside, ‖f z‖ ≤ B / 4 := by
  have h₁ := euler_regular hf t (p+2)
  have h₂ := euler_regular h₁ t (p+1)
  have h₃ := euler_regular h₂ s (n+2)
  apply euler_bound hf ht (p+1) (by positivity)
  apply euler_bound h₁ ht p (by positivity)
  apply euler_bound h₂ hs (n+1) (by positivity)
  apply euler_bound h₃ hs n (by positivity)
  intro z hz
  refine (h z hz).trans ?_
  unfold Gap at gap
  nlinarith [mul_le_mul_of_nonneg_right gap hB]

lemma extend_le {f : ℝ → ℝ} (hf : ContinuousOn f segment) {c : ℝ}
    (h : ∀ z ∈ inside, f z ≤ c) : ∀ z ∈ segment, f z ≤ c := by
  intro z hz
  have hcl : z ∈ closure inside := by
    rw [inside, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hz
  exact ContinuousWithinAt.closure_le hcl ((hf z hz).mono Ioo_subset_Icc_self)
    (continuousWithinAt_const (b := c)) h

theorem coupled_zero {s t u v : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) {f g : Fn} (hf : Regular f)
    (hg : Regular g) {n p : ℕ} (gap : Gap n p)
    (h : ∀ z ∈ inside, ‖four s t n p f z‖ ≤ 6 * ‖g z‖)
    (k : ∀ z ∈ inside, ‖four u v n p g z‖ ≤ 6 * ‖f z‖) :
    ∀ z ∈ segment, f z = 0 ∧ g z = 0 := by
  let M := fun z => max ‖f z‖ ‖g z‖
  have hc : ContinuousOn M segment := hf.continuousOn.norm.sup hg.continuousOn.norm
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  have hB : 0 ≤ M x := (norm_nonneg _).trans (le_max_left _ _)
  have ha := four_bound hs ht hf gap hB (fun z hz =>
    (h z hz).trans (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (hmax (Ioo_subset_Icc_self hz))) (by norm_num)))
  have hb := four_bound hu hv hg gap hB (fun z hz =>
    (k z hz).trans (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (hmax (Ioo_subset_Icc_self hz))) (by norm_num)))
  have hsmall : M x ≤ M x / 4 :=
    extend_le hc (fun z hz => max_le (ha z hz) (hb z hz)) x hx
  intro z hz
  have hm : M z ≤ 0 := (hmax hz).trans (by linarith)
  exact ⟨norm_le_zero_iff.mp ((le_max_left _ _).trans hm),
    norm_le_zero_iff.mp ((le_max_right _ _).trans hm)⟩

end TruthMines.SubextremalKerrHorizonGluing.Latitude

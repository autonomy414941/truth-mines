module

public import TruthMines.Results.SidonNoise.Collision
public import TruthMines.Core.InformationTheory.ExponentialPacking

/-!
# Lower-bounding output entropy from the collision estimate
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.ExponentialPacking

variable {A Z Y : Type} [Fintype A] [Fintype Z] [Nonempty A] {f : Z → A → Y}

theorem Sparse.info (hf : Sparse f) (p : Law Z) :
    2 * log (Fintype.card A) - p.mean (fun z ↦ log (1 + Fintype.card A * p.w z)) ≤
      (sample A p).info (uncurry f) := by
  rw [Law.info, sample_mean, ← p.const (2 * _), ← p.sub]
  apply p.mono
  intro z hz
  let g (a : A) := (sample A p).cell (uncurry f) (f z a)
  have hg (a : A) : 0 < g a :=
    (sample A p).cell_pos (uncurry f) (a := (z,a)) (mul_pos hz (by
      change 0 < (Fintype.card A : ℝ)⁻¹
      positivity))
  have hs : ∑ a, exp (log (g a)) ≤ (1 + (Fintype.card A : ℝ) * p.w z) / Fintype.card A := by
    simp only [exp_log (hg _)]
    exact hf.cell_bound p z
  have h := uniform_log (fun a ↦ log (g a)) (by positivity) hs
  rw [log_div (by positivity) (by positivity)] at h
  change _ ≤ (Law.uniform A).mean (fun a ↦ -log (g a))
  rw [Law.neg]
  linarith

def fluct (p : Law Z) (z : Z) := log (p.w z) + p.entropy

def variance (p : Law Z) := p.mean (fun z ↦ fluct p z ^ 2)

theorem fluct_mean (p : Law Z) : p.mean (fluct p) = 0 := by
  unfold fluct
  rw [Law.add, Law.const, Law.entropy, Law.neg, add_neg_cancel]

theorem mean_abs_le (p : Law Z) (g : Z → ℝ) :
    p.mean (fun z ↦ |g z|) ≤ √(p.mean (fun z ↦ g z ^ 2)) := by
  let a := p.mean (fun z ↦ |g z|)
  have hh : 0 ≤ p.mean (fun z ↦ g z ^ 2 - 2 * a * |g z| + a ^ 2) := by
    apply p.mean_nonneg
    intro z
    nlinarith [sq_nonneg (|g z| - a), sq_abs (g z)]
  rw [Law.add, Law.sub, Law.mul, Law.const] at hh
  change 0 ≤ p.mean (fun z ↦ g z ^ 2) - 2 * a * a + a ^ 2 at hh
  apply (le_sqrt (p.mean_nonneg fun _ ↦ abs_nonneg _) (p.mean_nonneg fun _ ↦ sq_nonneg _)).mpr
  change a ^ 2 ≤ _
  linarith

private theorem softplus {m u : ℝ} (hm : 0 < m) (hu : 0 < u) (h : ℝ) :
    log (1 + m*u) ≤ log 2 + max 0 (log m - h) + |log u + h| := by
  let r := max 0 (log m - h) + |log u + h|
  have e : 0 ≤ r := add_nonneg (le_max_left _ _) (abs_nonneg _)
  have f : log (m*u) ≤ r := by
    rw [log_mul hm.ne' hu.ne']
    unfold r
    linarith [le_max_right (0:ℝ) (log m - h), le_abs_self (log u + h)]
  have he := add_le_add (one_le_exp_iff.mpr e) ((log_le_iff_le_exp (mul_pos hm hu)).mp f)
  rw [add_assoc, log_le_iff_le_exp (by positivity), exp_add, exp_log (by norm_num : (0:ℝ)<2)]
  exact he.trans_eq (two_mul _).symm

theorem Sparse.lower (hf : Sparse f) (p : Law Z) :
    min (2 * log (Fintype.card A)) (log (Fintype.card A) + p.entropy) ≤
      (sample A p).info (uncurry f) + log 2 + √(variance p) := by
  let m : ℝ := Fintype.card A
  have hm : 0 < m := by unfold m; positivity
  have h : p.mean (fun z ↦ log (1 + m * p.w z)) ≤
      log 2 + max 0 (log m - p.entropy) + √(variance p) := by
    refine (p.mono (fun z hz ↦ softplus hm hz p.entropy)).trans ?_
    rw [Law.add, Law.const]
    exact add_le_add_right (mean_abs_le p (fluct p)) _
  have hi := hf.info p
  unfold m at h
  rcases le_total (log (Fintype.card A)) p.entropy with he|he
  · rw [max_eq_left (sub_nonpos.mpr he)] at h
    exact (min_le_left _ _).trans (by linarith)
  · rw [max_eq_right (sub_nonneg.mpr he)] at h
    exact (min_le_right _ _).trans (by linarith)

end TruthMines.Results.SidonNoise

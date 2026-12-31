module

public import TruthMines.Results.SymmetricTensor.Margin
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Simultaneous finite averages for all the logarithmic derivatives -/

noncomputable section

namespace TruthMines.Results.SymmetricTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk Filter Finset Topology

variable {ι : Type} {w : ι → ℝ} {μ : ℝ → ι → ℝ} {L u h r ε : ℝ}
    {Y : ι → ℝ} {f : ℂ → ℂ}

@[expose] public def sample (w : ι → ℝ) (s : Finset ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun X := ∑ j ∈ s, w j*X j
  map_add' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

public lemma sample_positive (hw : ∀ j, 0 ≤ w j) (s : Finset ι) :
    Positive (sample w s) :=
  fun _ h => sum_nonneg fun j _ => mul_nonneg (hw j) (h j)

private lemma sample_limit (hr : Represents L μ Y r f) (hu : 0 < u) (hu' : u ≤ 1) :
    Tendsto (fun s => sample (fun j => u*μ u j) s Y) atTop
      (𝓝 (u*(r/u-(deriv f (u : ℂ)/f u).re))) := by
  have hs : HasSum (fun j => (u*μ u j)*Y j) (u*(r/u-(deriv f (u : ℂ)/f u).re)) :=
    ((hr.2 u hu hu').mul_left u).congr_fun (fun j => mul_assoc _ _ _)
  exact hs

public lemma sample_bound (hr : Companion L μ Y r) (hl : 0 < L)
    (hu : 0 < u) (hu' : u ≤ 1) (he : 10*u*L < ε) :
    ∀ᶠ s in atTop, sample (fun j => u*μ u j) s Y ≤ r+ε := by
  obtain ⟨g,hg⟩ := hr
  have hb := log_estimate hg.1 hl hu hu'
  suffices h : u*(r/u-(deriv g (u : ℂ)/g u).re) < r+ε by
    exact ((sample_limit hg hu hu').eventually_lt_const h).mono (fun _ hx => hx.le)
  rw [mul_sub,mul_div_cancel₀ _ hu.ne']
  linarith only [he,mul_le_mul_of_nonneg_left hb hu.le]

public lemma sample_zero (hf : Represents L μ Y 0 f) (hL : 1 ≤ L)
    (hu : 0 < u) (hu' : u ≤ 1) (huL : u * L = 1 / 100000000000)
    (hh : 0 ≤ h) (hh' : h ≤ 1/(10^18 * L)) (hz : f (-(h : ℂ)) = 0) :
    ∀ᶠ s in atTop, sample (fun j => u*μ u j) s Y ≤ -(999999/1000000) := by
  have hl : 0 < L := by linarith
  have hsmall : h ≤ u/10000000 := by
    apply le_of_mul_le_mul_right _ hl
    rw [le_div_iff₀ (by positivity)] at hh'
    linarith only [huL,hh']
  have hd : 9999999 / 10000000 ≤ u * (1/(u+h)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    linarith only [hu,hsmall]
  have hzero := zero_estimate hf.1 hl hu hu' hh (by linarith) hz
  have hresult : u*(0/u-(deriv f (u : ℂ)/f u).re) < -(999999/1000000) := by
    rw [zero_div]
    linarith only [hd,huL,mul_le_mul_of_nonneg_left hzero hu.le]
  exact ((sample_limit hf hu hu').eventually_lt_const hresult).mono (fun _ hx => hx.le)

public lemma simultaneous {k : ℕ} {p : Finset ι → ℕ → Prop}
    (h : ∀ j ≤ k, ∀ᶠ s in atTop, p s j) :
    ∀ᶠ s in atTop, ∀ j ≤ k, p s j := by
  simpa only [mem_range, Nat.lt_succ_iff] using
    ((eventually_all_finset (range (k+1)) (p := fun i s => p s i)).mpr
      (fun j hj => h j (Nat.lt_succ_iff.mp (mem_range.mp hj))))

end TruthMines.Results.SymmetricTensor

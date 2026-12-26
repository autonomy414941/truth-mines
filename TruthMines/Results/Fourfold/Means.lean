module

public import TruthMines.Results.Fourfold.Remove
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Summation with common nonnegative weights -/

noncomputable section

namespace TruthMines.Results.Fourfold

variable {ι : Type} {w X Y : ι → ℝ} {A B : ℝ}

/-- An upper estimate that retains convergence, also for signed traces. -/
@[expose] public def Bound (w X : ι → ℝ) (A : ℝ) : Prop :=
  ∃ r : ℝ, HasSum (fun j => w j * X j) r ∧ r ≤ A

public lemma Bound.add (hx : Bound w X A) (hy : Bound w Y B) :
    Bound w (fun j => X j + Y j) (A+B) := by
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hy
  exact ⟨a+b,(ha.add hb).congr_fun (fun i => mul_add _ _ _),add_le_add ha' hb'⟩

public lemma Bound.scale (hx : Bound w X A) (c : ℝ) (hc : 0 ≤ c) :
    Bound w (fun j => c * X j) (c*A) := by
  obtain ⟨a,ha,ha'⟩ := hx
  exact ⟨c*a,(ha.mul_left c).congr_fun (fun i => mul_left_comm _ _ _),
    mul_le_mul_of_nonneg_left ha' hc⟩

public lemma Bound.constant (hx : Bound w 1 A) (c : ℝ) (hc : 0 ≤ c) :
    Bound w (fun _ => c) (c*A) := by
  simpa only [Pi.one_apply,mul_one] using hx.scale c hc

public lemma Bound.reject (hx : Bound w X A) (hw : ∀ j, 0 ≤ w j) (hX : ∀ j, 0 ≤ X j)
    (hA : A < 0) : False := by
  obtain ⟨a,ha,ha'⟩ := hx
  exact (ha.nonneg (fun j => mul_nonneg (hw j) (hX j))).not_gt (ha'.trans_lt hA)

variable {L : ℝ} {m : ℝ → ι → ℝ} {u h : ℝ} {f : ℂ → ℂ}

/-- Bounds for all the auxiliary functions at the same sampling point. -/
public lemma companion_bound (hL : 1 ≤ L) (hu : 0 < u) (hu' : u ≤ 1)
    (huL : u * L = 1 / 100000000) {r : ℝ} (hx : Companion L m X r) :
    Bound (fun j => u*m u j) X (r + 1 / 1000000) := by
  obtain ⟨g,hg,hh⟩ := hx
  refine ⟨_,((hh u hu hu').mul_left u).congr_fun (fun j => mul_assoc _ _ _),?_⟩
  rw [mul_sub,mul_div_cancel₀ _ hu.ne']
  have hz := log_estimate hg (by linarith) hu hu'
  linarith only [huL,mul_le_mul_of_nonneg_left hz hu.le]

/-- Sampling at a distance 10⁻⁸/L, a zero at distance at most 10⁻¹⁴/L
would give almost a full negative unit on the target trace. -/
public lemma target_bound (hL : 1 ≤ L) (hu : 0 < u) (hu' : u ≤ 1)
    (huL : u * L = 1 / 100000000) (hh : 0 ≤ h) (hh' : h ≤ 1 / (10^14*L))
    (hf : Represents L m X 0 f) (hz : f (-(h : ℂ)) = 0) :
    Bound (fun j => u*m u j) X (-(999998 / 1000000)) := by
  have hl : 0 < L := by linarith
  have hsmall : h ≤ u/1000000 := by
    apply le_of_mul_le_mul_right _ hl
    rw [le_div_iff₀ (by positivity)] at hh'
    linarith only [huL,hh']
  have hd : 999999 / 1000000 ≤ u * (1/(u+h)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    linarith only [hu,hsmall]
  have hzero := zero_estimate hf.1 hl hu hu' hh (by linarith) hz
  refine ⟨_,((hf.2 u hu hu').mul_left u).congr_fun (fun j => mul_assoc _ _ _),?_⟩
  rw [zero_div]
  linarith only [hd,huL,mul_le_mul_of_nonneg_left hzero hu.le]

end TruthMines.Results.Fourfold

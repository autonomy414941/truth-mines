module

public import TruthMines.Results.IndependentBases.Completion

/-!
# Two half-planes of rates

Each side may move by a bounded amount when clearing a fixed
pivot. Transversality means that the overlap stays bounded to the
left after arbitrary such moves.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Sampling]
  {x y : ℕ → K} {u t : ℕ → ℕ → K} {v w : Place K}
  {p q : ℝ × ℝ} {C D : ℝ}

def region (p : ℝ × ℝ) (C a b : ℝ) := p.1 * a + p.2 * b ≤ C

def controlled (v w : Place K) (p : ℝ × ℝ) (u : ℕ → ℕ → K) :=
  ∃ C : ℝ, ∀ j, u j ∈ band v w (region p C)

def transverse (p q : ℝ × ℝ) :=
  ∀ C D : ℝ, ∃ s : ℝ, ∀ a b, region p C a b → region q D a b → s ≤ a

omit [Sampling] in
theorem transverse_of_lt (h : C < D) : transverse (C,-1) (-D,1) := by
  intro B A
  refine ⟨-(A+B) / (D-C), fun a b ha hb => ?_⟩
  rw [div_le_iff₀ (sub_pos.mpr h)]
  simp only [region] at ha hb
  linarith

omit [Sampling] in
theorem transverse.symm (h : transverse p q) : transverse q p := by
  intro B A
  obtain ⟨s,hs⟩ := h A B
  exact ⟨s,fun a b ha hb => hs a b hb ha⟩

theorem controlled.coefficient (h : controlled v w p u) (j : ℕ) : u j ∈ coeff K := by
  obtain ⟨C,h⟩ := h
  exact band_coeff (h j)

theorem controlled.zero (v w : Place K) (p : ℝ × ℝ) :
    controlled v w p (fun _ => 0) := ⟨0,fun _ => Submodule.zero_mem _⟩

private theorem enlarge (h : C ≤ D) : band v w (region p C) ≤ band v w (region p D) :=
  band_le fun _ _ ht => le_trans ht h

theorem controlled.sub (h : controlled v w p u) (h' : controlled v w p t) :
    controlled v w p (fun j => u j - t j) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,h'⟩ := h'
  exact ⟨max C D, fun j => Submodule.sub_mem _ (enlarge (le_max_left ..) (h j))
    (enlarge (le_max_right ..) (h' j))⟩

theorem controlled.add (h : controlled v w p u) (h' : controlled v w p t) :
    controlled v w p (fun j => u j + t j) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,h'⟩ := h'
  exact ⟨max C D, fun j => Submodule.add_mem _ (enlarge (le_max_left ..) (h j))
    (enlarge (le_max_right ..) (h' j))⟩

theorem controlled.smul (h : controlled v w p u) (a : K) :
    controlled v w p (fun j => a • u j) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun j => Submodule.smul_mem _ _ (h j)⟩

private theorem translate (hx : x ∈ shifts K) (hy : y ∈ band v w (region p C)) :
    y * x ∈ band v w (region p (C + (p.1 * rate v x + p.2 * rate w x))) := by
  unfold band at hy
  induction hy using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem t h =>
    refine Submodule.subset_span ⟨(shifts K).mul_mem h.1 hx, ?_⟩
    rw [region,shift_rate_mul _ h.1 hx,shift_rate_mul _ h.1 hx]
    have ht := h.2
    unfold region at ht
    linarith

theorem controlled.mul (h : controlled v w p u) (hx : x ∈ coeff K) :
    controlled v w p (fun j => u j * x) := by
  unfold coeff coeffOn at hx
  induction hx using Submodule.span_induction with
  | zero => simp only [mul_zero]; exact .zero _ _ _
  | add _ _ _ _ ha hb => simp only [mul_add]; exact ha.add hb
  | smul _ _ _ ih => simp only [mul_smul_comm]; exact ih.smul _
  | mem t ht =>
    obtain ⟨C,h⟩ := h
    exact ⟨_, fun j => translate ht (h j)⟩

/-- At the coefficient level, a common limit with transverse supports
is already represented by a single moderate sequence. -/
theorem controlled.stable (hp : transverse p q)
    (hu : controlled v w p u) (ht : controlled v w q t)
    (hc : coherent v u) (he : negligible v (fun j => u j - t j)) :
    stabilizes v u := by
  obtain ⟨C,hu⟩ := hu
  obtain ⟨D,ht⟩ := ht
  obtain ⟨s,hs⟩ := hp C D
  choose z hz b hb h' using fun j => band_split (hu j) (fun a _ => s ≤ a)
  have hlo (j : ℕ) : u j - z j ∈ band v w (fun a b => region p C a b ∧ ¬ s ≤ a) := by
    rw [← h' j,add_sub_cancel_left]
    exact hb j
  have hd : negligible v (fun j => u j - z j) := by
    intro r
    filter_upwards [he (min r s)] with j hj
    exact slower_mono (min_le_left ..) (discard hs (ht j) hj (min_le_right ..) (hz j) (hlo j))
  obtain ⟨j,hj,hc'⟩ := ((hd s).and (hc s)).exists
  refine ⟨z j,coeff_moderate (band_coeff (hz j)),fun r => ?_⟩
  filter_upwards [hc',hd s,hd r] with k hk hk' hk''
  have hslow : z j - z k ∈ slower v s := by
    rw [show z j - z k = u j - u k - (u j - z j) + (u k - z k) by abel]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hk hj) hk'
  have hm := Submodule.sub_mem _ (hz j) (hz k)
  have hzero := eq_zero_of_slow hm hslow (fun _ _ h => h.2)
  rw [show u k - z j = u k - z k - (z j - z k) by abel]
  exact Submodule.sub_mem _ hk'' ⟨coeff_moderate (band_coeff hm),fun hn => (hn hzero).elim⟩

/-- A positive comparison slope transports vanishing to every precision
from the first place to the second. -/
theorem controlled.transfer {c : ℝ} (hc : 0 < c)
    (hu : controlled v w (-c,1) u) (he : negligible v u) : negligible w u := by
  obtain ⟨C,hu⟩ := hu
  intro r
  filter_upwards [he ((r-C)/c)] with j hj
  refine ⟨hj.1,fun hn => ?_⟩
  obtain ⟨a,ha,ha'⟩ := rate_attained (band_swap (hu j)) hn
  have h := (lt_div_iff₀ hc).mp (ha'.trans_lt (hj.2 hn))
  simp only [region] at ha
  linarith

end TruthMines.IndependentBases

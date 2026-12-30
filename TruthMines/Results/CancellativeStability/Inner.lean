module

public import TruthMines.Results.CancellativeStability.Layers
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Asymptotic lower bounds in the two directions

Round each density down to its own integer weight, and use
the joint finite construction. The logarithmic penalties for
the two layers are uniform in the densities.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical

open Topology Density

variable {p q r u : ℝ}

private theorem half (hp : 0 ≤ p) (hu : p ≤ 1/2) (n : ℕ) :
    2*⌊p*n⌋₊ ≤ n := by
  have hh := Nat.floor_le (mul_nonneg hp (Nat.cast_nonneg (α := ℝ) n))
  have hl := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)
  have he : 2*(⌊p*n⌋₊:ℝ) ≤ n := by linarith
  exact_mod_cast he

private theorem floor_limit (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ ↦ (⌊p*n⌋₊:ℝ)/n) atTop (𝓝 p) :=
  (tendsto_nat_floor_mul_div_atTop hp).comp tendsto_natCast_atTop_atTop

private theorem eventually_layer (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r < binEntropy p-q*log 2) :
    ∀ᶠ n : ℕ in atTop, n*r ≤ (n:ℝ)*binEntropy ((⌊p*n⌋₊:ℝ)/n) -
      ⌊q*n⌋₊*log 2 - log (4*((n:ℝ)+1)) := by
  have ht := (((binEntropy_continuous.tendsto p).comp (floor_limit hp)).sub
    ((floor_limit hq).mul_const (log 2))).sub (negligible.div_const 2)
  rw [zero_div,sub_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (lt_mem_nhds hr)] with n hn h
  change r < binEntropy ((⌊p*n⌋₊:ℝ)/n) - (⌊q*n⌋₊:ℝ)/n*log 2 -
    2*log (4*((n:ℝ)+1))/n/2 at h
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp at h
  rw [mul_comm (n:ℝ) q] at h
  linarith only [h]

theorem inner (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hr : r < binEntropy p-q*log 2) (hu : u < binEntropy q-p*log 2) :
    ∀ᶠ n : ℕ in atTop, ∃ F G : Finset (Finset (Fin n)), F.Nonempty ∧ G.Nonempty ∧
      Decodes F G ∧ Decodes G F ∧ n*r ≤ log F.card ∧ n*u ≤ log G.card := by
  filter_upwards [eventually_gt_atTop 0,eventually_layer hp hq hr,eventually_layer hq hp hu]
    with n hn h₁ h₂
  obtain ⟨F,G,hf,hg,hd,hd',h₃,h₄⟩ := layers hn (half hp hp' n) (half hq hq' n)
  exact ⟨F,G,hf,hg,hd,hd',h₁.trans h₃,h₂.trans h₄⟩


end TruthMines.Cancellative.Stability

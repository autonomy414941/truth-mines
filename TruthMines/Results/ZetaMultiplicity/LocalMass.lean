module

public import TruthMines.Results.ZetaMultiplicity.Certified
public import TruthMines.Results.ZetaMultiplicity.Resolution
import Mathlib.Tactic.FieldSimp

/-! # The same signed order combination at global and local scales -/

@[expose] public noncomputable section

open Finset Filter Real
open scoped Topology Classical

namespace TruthMines.ZetaMultiplicity

/-- Location input used for all fields in a linear combination. -/
def OnLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (z : ℂ), multiplicity K z ≠ 0 → z.re = 1/2

namespace HasMass

variable {m a : ℂ → ℤ} {w v : ℝ} {N : ℝ → ℕ}

theorem disk_support (hm : HasMass m w) (R : ℝ) :
    ∃ S : Finset ℂ, ∀ z, ‖-1 - z‖ ≤ 2*R → m z ≠ 0 → z ∈ S := by
  obtain ⟨S,hS⟩ := hm.support (2*R)
  exact ⟨S,fun z hz => hS z ((height_le_radius z).trans hz)⟩

private theorem normalized_sub (hm : HasMass m w) (ha : HasMass a v)
    (N : ℝ → ℕ) (x : ℝ × ℝ) :
    normalized (fun z => m z - a z) N x = normalized m N x - normalized a N x := by
  obtain ⟨S,hS⟩ := hm.disk_support x.2
  obtain ⟨T,hT⟩ := ha.disk_support x.2
  have hs : ∀ z, ‖-1-z‖ ≤ 2*x.2 → m z ≠ 0 → z ∈ S ∪ T :=
    fun z hz hn => mem_union_left _ (hS z hz hn)
  have ht : ∀ z, ‖-1-z‖ ≤ 2*x.2 → a z ≠ 0 → z ∈ S ∪ T :=
    fun z hz hn => mem_union_right _ (hT z hz hn)
  have hu : ∀ z, ‖-1-z‖ ≤ 2*x.2 → m z - a z ≠ 0 → z ∈ S ∪ T := by
    intro z hz hn
    by_cases h : m z = 0
    · exact ht z hz (fun he => hn (by rw [h,he,sub_zero]))
    exact hs z hz h
  unfold normalized
  rw [tested_sum _ _ _ hs, tested_sum _ _ _ ht, tested_sum _ _ _ hu, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro z _
  split <;> simp [sub_mul]

private theorem normalized_mul (hm : HasMass m w) (k : ℕ) (N : ℝ → ℕ) (x : ℝ × ℝ) :
    normalized (fun z => (k : ℤ) * m z) N x = k * normalized m N x := by
  obtain ⟨S,hS⟩ := hm.disk_support x.2
  have ht : ∀ z, ‖-1-z‖ ≤ 2*x.2 → (k : ℤ) * m z ≠ 0 → z ∈ S :=
    fun z hz hn => hS z hz (right_ne_zero_of_mul hn)
  unfold normalized
  rw [tested_sum _ _ _ ht, tested_sum _ _ _ hS, ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  split <;> simp [mul_assoc]

theorem local_limit (hm : HasMass m w) (line : OnLine) (hN : Slow N) :
    Tendsto (normalized m N) highDisks (𝓝 (w / 2)) := by
  induction hm with
  | zeta K => exact focus_limit K (line K) hN
  | zero =>
    have he : normalized (fun _ => 0) N = fun _ => 0 := by funext x; simp [normalized,tested]
    rw [he,zero_div]; exact tendsto_const_nhds
  | sub hm ha ih ia =>
    rw [sub_div]
    exact (ih.sub ia).congr fun x => (normalized_sub hm ha N x).symm
  | mul hm k ih =>
    rw [mul_div_assoc]
    exact (ih.const_mul (k:ℝ)).congr fun x => (normalized_mul hm k N x).symm
  | @of_mul m w k hk hm ih =>
    have hn : (k : ℝ) ≠ 0 := by positivity
    have hh := ih.const_mul (k:ℝ)⁻¹
    rw [← mul_div_assoc,inv_mul_cancel_left₀ hn] at hh
    refine hh.congr fun x => ?_
    rw [normalized_mul (.of_mul hk hm) k,inv_mul_cancel_left₀ hn]

theorem focus_lower (hm : HasMass m w) (line : OnLine) (hN : Slow N) (hw : 0 < w) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      w/4 * N t * log t ≤ tested m R (focus (N t) t) := by
  have he := disks_iff.mp ((hm.local_limit line hN).eventually
    (lt_mem_nhds (show w/4 < w/2 by linarith)))
  filter_upwards [he,eventually_gt_atTop (1:ℝ),hN.grows.eventually (eventually_gt_atTop 0)]
    with t ht hl hn
  filter_upwards [ht] with R hR
  have hp := log_pos hl
  rw [mul_assoc]
  exact ((lt_div_iff₀ (by positivity : 0 < N t * log t)).mp hR).le

end HasMass

end TruthMines.ZetaMultiplicity

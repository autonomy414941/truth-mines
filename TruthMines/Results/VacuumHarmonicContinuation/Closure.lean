module

public import TruthMines.Results.VacuumHarmonicContinuation.EnergyComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the fifth jet from the one-sided loss alone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

def finalK (g : Sym2Field4) (R C Λ σ B κ : ℝ) :=
  (|initial g R Λ σ| + |Trial.endK R C Λ σ B|) / κ

theorem Trial.terminal (u : Trial) {B κ : ℝ} (hB : Cutoff u.g u.R u.Λ u.σ B)
    (hq : u.q = strengthK u.Λ) (hk : 0 < κ)
    (he : ∀ p ∈ outer u.R, κ ≤ Real.sqrt u.A *
      (sliceDensity u.g p * shield u.g u.R u.Λ u.σ u.j p)) :
    Real.sqrt u.A * spent u.g 5 6 u.stop ≤ finalK u.g u.R u.C u.Λ u.σ B κ * u.A^8 := by
  have ha := u.cap.pos
  have h₁ := u.top_bound hB hq
  rw [u.top_at_start] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (u.strip_end he) (Real.sqrt_nonneg u.A)
  rw [← mul_assoc,← mul_assoc,Real.mul_self_sqrt ha.le] at h₂
  have h₃ := (le_abs_self (initial u.g u.R u.Λ u.σ)).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (n := 7) u.cap.unit))
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self (endK u.R u.C u.Λ u.σ B))
    (pow_nonneg ha.le 7)
  have hh := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₃ h₄)) ha.le
  rw [finalK,div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith only [h₂,hh]

theorem Capacity.shorten (ha : Capacity g R T' A) (ht : t ∈ Icc (-R) T') :
    Capacity g R t A :=
  ⟨prefix_time ha ht,ha.large,
    fun _ hs => ha.fourth _ (Icc_subset_Icc_right ht.2 hs),
    fun _ hs => ha.fifth _ (Icc_subset_Icc_right ht.2 hs)⟩

theorem Data.closes (b : Data g U R Λ f) : Closes g R := by
  obtain ⟨C,h⟩ := b.bounds
  let q := Trial.strengthK Λ
  let σ := Λ*q
  have hq : 0 < q := Trial.strengthK_pos b.pos
  have hs : 0 < σ := mul_pos b.pos hq
  obtain ⟨B,hB⟩ := b.cutoff σ hs
  obtain ⟨κ,hk,he⟩ := b.shield_floor h.pos hs
  refine ⟨max 1 (finalK g R C Λ σ B κ),le_max_left _ _,?_⟩
  intro T' A ha t ht
  let j := Past.clip f (capFactor C Λ σ*A^4)
  let u : Trial := ⟨g,U,R,Λ,C,t,A,q,j,b.toPatch,h,ha.shorten ht,hq,
    b.schedule h (ha.shorten ht) hs⟩
  exact (u.terminal hB rfl hk (he A ha.unit)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ha.pos.le 8))

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

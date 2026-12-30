module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Collapse
public import TruthMines.Results.DistributedReadoutBarrier.ReportBias
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Open-leg row permutations imply that all words have the same weight
before the final tilt. A local odds calculation is then exact. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G : Op α} {s k m : ℕ} {ε : ℝ}
  {D : Contact α}


@[expose] public def symbolMass (D : Contact α) (u : α → ℂ) (y : Fin D.symbols) : ℝ :=
  ∑ x, if D.word x = y then ‖u x‖^2 else 0

public theorem word_equal (hD : D.valid) {u : α → ℂ} (hu : D.boundary *ᵥ u = 0)
    (y z : Fin D.symbols) :
    symbolMass D (vertexFilter D.clean D.relative u) y =
    symbolMass D (vertexFilter D.clean D.relative u) z := by
  by_cases hyz : y = z
  · rw [hyz]
  obtain ⟨hc,hc'⟩ := hD.2.2.2.2.2.2.2 y z hyz
  let f := fun n : ℕ => if n = 0 then (1:ℝ) else 0
  have hh := filter_pair hc hc' hu D.relative f
  apply Eq.trans _ (hh.trans _)
  · unfold symbolMass reportSum
    apply sum_congr rfl
    intro x _
    by_cases h : D.word x = y
    · simp [h, distinguish, f]
    · by_cases h' : D.word x = z <;> simp [h,h',distinguish,f,Ne.symm hyz]
  · unfold symbolMass reportSum
    apply sum_congr rfl
    intro x _
    by_cases h : D.word x = y
    · simp [h, distinguish, f, hyz]
    · by_cases h' : D.word x = z <;> simp [h,h',distinguish,f,Ne.symm hyz]

public theorem mass_partition (D : Contact α) (u : α → ℂ) (S : Finset (Fin D.symbols)) :
    (∑ x, if D.word x ∈ S then ‖D.tilt (D.word x) * u x‖^2 else 0) =
    ∑ y ∈ S, ‖D.tilt y‖^2 * symbolMass D u y := by
  simp only [symbolMass, mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro x _
  by_cases h : D.word x ∈ S
  · rw [sum_eq_single_of_mem (D.word x) h]
    · simp [h,mul_pow]
    · intro y _ hy
      simp [Ne.symm hy]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro y hy
    have hn : D.word x ≠ y := fun e => h (e.symm ▸ hy)
    simp [hn]

@[expose] public def goodMass (D : Contact α) (v : α → ℂ) : ℝ :=
  ∑ x, if D.word x ∈ D.pass then ‖v x‖^2 else 0

public theorem pass_of_flat (hs : D.small ε) (z : α → ℂ)
    (equal : ∀ y y', symbolMass D z y = symbolMass D z y') :
    goodMass D (fun x => D.tilt (D.word x) * z x) ≤
      ε^2 * vectorNormSq (fun x => D.tilt (D.word x) * z x) := by
  let x := ∑ y, symbolMass D z y
  have hf (y : Fin D.symbols) : symbolMass D z y = x / D.symbols := by
    have hn : (D.symbols:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt y.isLt))
    apply (eq_div_iff hn).mpr
    have he : x = ∑ _t : Fin D.symbols, symbolMass D z y :=
      sum_congr rfl fun t _ => equal t y
    rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hx : 0 ≤ x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hc (S : Finset (Fin D.symbols)) :
      (∑ t, if D.word t ∈ S then ‖D.tilt (D.word t) * z t‖^2 else 0) =
      (∑ y ∈ S, ‖D.tilt y‖^2) * (x / D.symbols) := by
    rw [mass_partition, sum_mul]
    simp_rw [hf]
  have htot := hc univ
  simp only [mem_univ, ite_true] at htot
  unfold goodMass vectorNormSq
  rw [hc D.pass, htot, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

public theorem kernel_pass (hD : D.valid) (hs : D.small ε)
    {v : α → ℂ} (hv : D.prop *ᵥ v = 0) :
    goodMass D v ≤ ε^2 * vectorNormSq v := by
  obtain ⟨u,hu,rfl⟩ := (hD.2.2.2.2.2.2.1 v).mp hv
  exact pass_of_flat hs _ (word_equal hD hu)

end
end TruthMines.Results.DistributedReadoutBarrier

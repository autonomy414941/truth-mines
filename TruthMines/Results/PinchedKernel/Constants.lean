module

public import TruthMines.Results.PinchedKernel.Statement
import TruthMines.Results.PinchedKernel.Differences
import TruthMines.Results.PinchedKernel.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The half-difference is the only surviving mode. -/

public section

namespace TruthMines.Results.PinchedKernel

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {ι : Type*} [Fintype ι]


theorem entry_constant (hι : 2 ≤ Fintype.card ι) (t : ℚ) (u v : V) (i : ι) :
    entry t (fun _ => u) (fun _ => v) i = (2:ℚ)⁻¹ • (v-u) := by
  have hn : 2 ≤ (Fintype.card ι : ℚ) := by exact_mod_cast hι
  have aux (b : ℚ) (hb : 2 ≤ b) :
      (2*b-2)⁻¹ • (u - b • u) + (2*b)⁻¹ • (b • v) + t • (v - b⁻¹ • (b • v)) =
        (2:ℚ)⁻¹ • (v-u) := by
    have hb0 : b ≠ 0 := by linarith
    have hb1 : 2*b-2 ≠ 0 := by linarith
    have ha : (2*b-2)⁻¹ * (1-b) = -(2:ℚ)⁻¹ := by
      apply mul_left_cancel₀ hb1
      rw [← mul_assoc, mul_inv_cancel₀ hb1]
      ring
    have hq : (2*b)⁻¹ * b = (2:ℚ)⁻¹ := by field_simp
    rw [inv_smul_smul₀ hb0, sub_self, smul_zero, add_zero,
      show u - b • u = (1-b) • u by rw [sub_smul, one_smul],
      smul_smul, smul_smul, ha, hq]
    module
  simp only [entry, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ]
  exact aux _ hn

theorem constant_rows (hι : 2 ≤ Fintype.card ι)
    (T : Module.End ℚ V) (t : ℚ) (u v : V) :
    Pair T t (fun _ : ι => u) (fun _ => v) ↔
      u + T u = 0 ∧ v = -u := by
  have hn : 2 ≤ (Fintype.card ι : ℚ) := by exact_mod_cast hι
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  constructor
  · intro h
    have hx := h.1 i
    have hy := h.2 i
    simp only [entry_constant hι, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
      map_smul, map_sub] at hx hy
    have hsum : ((2 * (Fintype.card ι : ℚ) - 1)) • (u+v) = 0 := by
      refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
      module
    have hz : u+v = 0 := (smul_eq_zero.mp hsum).resolve_left (by linarith)
    have hv : v = -u := by
      calc
        v = (u+v) - u := by abel
        _ = -u := by rw [hz, zero_sub]
    rw [hv, map_neg] at hx
    refine ⟨?_, hv⟩
    refine Eq.trans ?_ ((congrArg Neg.neg hx).trans neg_zero)
    module
  · rintro ⟨hu, rfl⟩
    constructor <;> intro j <;>
      simp only [entry_constant hι, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
        map_smul, map_sub, map_neg]
    · refine Eq.trans ?_ ((congrArg Neg.neg hu).trans neg_zero)
      module
    · refine Eq.trans ?_ hu
      module

theorem pair_generic [FiniteDimensional ℚ V] (hι : 2 ≤ Fintype.card ι)
    (T : Module.End ℚ V) :
    ∃ E : Set ℚ, E.Finite ∧ ∀ t ∉ E, ∀ x y : ι → V, Pair T t x y ↔
      ∃ v, v + T v = 0 ∧ ∀ i, x i = v ∧ y i = -v := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨E, hf, he⟩ := avoid_both T (2 * (Fintype.card ι : ℚ) - 2)⁻¹
  refine ⟨E, hf, ?_⟩
  intro t ht x y
  constructor
  · intro h
    have hxy := fun j => h.no_variation (he t ht) j i
    have hk : Pair T t (fun _ : ι => x i) (fun _ => y i) := by
      exact (congrArg₂ (Pair T t) (funext fun j => (hxy j).1)
        (funext fun j => (hxy j).2)).mp h
    obtain ⟨hu, hv⟩ := (constant_rows hι T t _ _).mp hk
    exact ⟨x i, hu, fun j => ⟨(hxy j).1, (hxy j).2.trans hv⟩⟩
  · rintro ⟨v, hv, hw⟩
    rw [show x = fun _ => v from funext fun i => (hw i).1,
      show y = fun _ => -v from funext fun i => (hw i).2]
    exact (constant_rows hι T t _ _).mpr ⟨hv, rfl⟩

end TruthMines.Results.PinchedKernel

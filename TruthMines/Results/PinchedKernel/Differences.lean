module

public import TruthMines.Results.PinchedKernel.Statement
import TruthMines.Results.PinchedKernel.Parameters
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Remove fluctuations inside the two halves of the matrix. -/

public section

namespace TruthMines.Results.PinchedKernel

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {ι : Type*} [Fintype ι]


theorem entry_sub (t : ℚ) (x y : ι → V) (i j : ι) :
    entry t x y i - entry t x y j =
      (2 * (Fintype.card ι : ℚ) - 2)⁻¹ • (x i - x j) + t • (y i - y j) := by
  unfold entry
  simp only [smul_sub]
  abel

theorem row_sub (T : Module.End ℚ V) (t : ℚ) (x y : ι → V)
    (hx : ∀ i, (∑ j, x j) + (∑ j, y j) - x i + T (entry t x y i) = 0) (i j : ι) :
    x i - x j = (2 * (Fintype.card ι : ℚ) - 2)⁻¹ • T (x i - x j) +
      t • T (y i - y j) := by
  rw [← map_smul, ← map_smul, ← map_add, ← entry_sub, map_sub]
  calc
    _ = T (entry t x y i) - T (entry t x y j) - ((
        (∑ k, x k) + (∑ k, y k) - x i + T (entry t x y i)) -
        ((∑ k, x k) + (∑ k, y k) - x j + T (entry t x y j))) := by abel
    _ = _ := by rw [hx, hx, sub_self, sub_zero]

theorem two_modes (T : Module.End ℚ V) (a t : ℚ)
    (h : ∀ v, (v = (a+t) • T v → v = 0) ∧ (v = (a-t) • T v → v = 0))
    (u v : V) (hu : u = a • T u + t • T v) (hv : v = a • T v + t • T u) :
    u = 0 ∧ v = 0 := by
  have hp : u + v = 0 := by
    apply (h _).1
    exact (congrArg₂ (· + ·) hu hv).trans (by rw [map_add]; module)
  have hm : u - v = 0 := by
    apply (h _).2
    exact (congrArg₂ (· - ·) hu hv).trans (by rw [map_sub]; module)
  have he := sub_eq_zero.mp hm
  rw [← he, ← two_smul ℚ u] at hp
  have hz := (smul_eq_zero.mp hp).resolve_left (by decide)
  exact ⟨hz, he.symm.trans hz⟩

theorem Pair.no_variation {T : Module.End ℚ V} {t : ℚ} {x y : ι → V}
    (hp : Pair T t x y)
    (h : ∀ v,
      (v = ((2 * (Fintype.card ι : ℚ) - 2)⁻¹+t) • T v → v = 0) ∧
      (v = ((2 * (Fintype.card ι : ℚ) - 2)⁻¹-t) • T v → v = 0))
    (i j : ι) : x i = x j ∧ y i = y j := by
  have he := two_modes T _ t h _ _ (row_sub T t x y hp.1 i j) (row_sub T t y x hp.2 i j)
  exact ⟨sub_eq_zero.mp he.1, sub_eq_zero.mp he.2⟩

end TruthMines.Results.PinchedKernel

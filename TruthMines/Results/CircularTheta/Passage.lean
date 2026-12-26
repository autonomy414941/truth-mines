module

public import TruthMines.Results.CircularTheta.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-!
## Arithmetic of a Farey neighbor

Index the successive residues of qj modulo Q. Only p complete periods
can be traversed. For both orientations we track the same positive
product, inverting the moment differences on the right.
-/

namespace Grid
variable (g G : Grid)

structure Near : Prop where
  larger : g.q < G.q
  direction : G.u = (g.q : ℤ) ∨ G.u = -(g.q : ℤ)
  determinant : (g.q : ℤ)*G.p = (g.p : ℤ)*G.q + 1 ∨ (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q

def phase (j : ℕ) : ℤ := ((g.q : ℤ)*j) % G.q
def turns (j : ℕ) : ℕ := g.q*j/G.q

def product (j : ℕ) : ℝ := if G.u = (g.q : ℤ) then G.d j else (G.d j)⁻¹

@[simp] theorem phase_zero : g.phase G 0 = 0 := by simp [phase]
@[simp] theorem turns_zero : g.turns G 0 = 0 := by simp [turns]
@[simp] theorem product_zero : g.product G 0 = 1 := by simp [product]

theorem product_pos {j : ℕ} (hj : j < G.p) : 0 < g.product G j := by
  unfold product
  split_ifs
  · exact G.d_pos hj
  exact inv_pos.mpr (G.d_pos hj)

theorem split_phase (j : ℕ) :
    g.phase G j + (G.q : ℤ) * g.turns G j = (g.q : ℤ)*j := by
  unfold phase turns
  rw [Int.natCast_ediv, Nat.cast_mul]
  exact Int.emod_add_mul_ediv _ _

theorem phase_mem (j : ℕ) : 0 ≤ g.phase G j ∧ g.phase G j < G.q :=
  ⟨Int.emod_nonneg _ G.hq'.ne', Int.emod_lt_of_pos _ G.hq'⟩

namespace Near
variable {g G : Grid} (h : g.Near G)
include h

theorem inside {j : ℕ} (hj : 0 < j) (hj' : j < G.p) :
    1 < g.phase G j ∧ g.phase G j < (G.q : ℤ)-1 := by
  have hh := G.interior (by omega : 0 < (j : ℤ)) (by omega)
  rcases h.direction with he|he
  · rw [he] at hh
    exact hh
  rw [he, neg_mul, Int.neg_emod] at hh
  split_ifs at hh
  · omega
  · simp only [Int.natAbs_natCast] at hh
    unfold phase; omega

theorem walk {j : ℕ} (hj : j+1 < G.p) :
    g.product G (j+1) = g.product G j * ratio G.q (g.phase G (j+1)) := by
  obtain ⟨ha,hb⟩ := h.inside (by omega) hj
  unfold phase at ha hb
  have he := (sinRatio G.hq _ ha hb).1
  unfold product ratio phase
  split_ifs with hdir
  · rw [d, hdir]
    push_cast at *
    rw [he]
  have hdir' := h.direction.resolve_left hdir
  rw [d, hdir', neg_mul, show -(g.q * (j+1 : ℤ))-1 = -(g.q * (j+1 : ℤ)+1) by ring,
      show -(g.q * (j+1 : ℤ))+1 = -(g.q * (j+1 : ℤ)-1) by ring,
      S_neg, S_neg, neg_div_neg_eq, mul_inv, inv_div]
  push_cast at *
  rw [he]

theorem passage (j : ℕ) :
    (g.phase G (j+1) = g.phase G j + g.q ∧ g.turns G (j+1) = g.turns G j) ∨
    (g.phase G (j+1) = g.phase G j + g.q - G.q ∧ g.turns G (j+1) = g.turns G j + 1) := by
  have hr := g.phase_mem G j
  have hr' := g.phase_mem G (j+1)
  have hs := g.split_phase G j
  have hs' := g.split_phase G (j+1)
  have hq := h.larger
  have hh : g.phase G (j+1) ≡ g.phase G j + g.q [ZMOD G.q] := by
    unfold phase; rw [Nat.cast_succ, mul_add, mul_one]
    exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).symm.add_right _)
  by_cases hc : g.phase G j + g.q < (G.q : ℤ)
  · have he := modEq_small hh hr'.1 hr'.2 (by omega) hc
    left; refine ⟨he, ?_⟩
    have hu : (g.turns G (j+1) : ℤ) = g.turns G j := by
      apply mul_left_cancel₀ G.hq'.ne'
      rw [he, Nat.cast_succ, mul_add, mul_one] at hs'
      omega
    omega
  have hh' : g.phase G (j+1) ≡ g.phase G j + g.q - G.q [ZMOD G.q] := by simpa using hh
  have he := modEq_small hh' hr'.1 hr'.2 (by omega) (by omega)
  right; refine ⟨he, ?_⟩
  have hu : (g.turns G (j+1) : ℤ) = g.turns G j+1 := by
    apply mul_left_cancel₀ G.hq'.ne'
    rw [he, Nat.cast_succ, mul_add, mul_one] at hs'
    rw [mul_add, mul_one]
    omega
  omega

theorem last_phase : g.phase G G.p = 1 ∨ g.phase G G.p = (G.q : ℤ)-1 := by
  have hr := g.phase_mem G G.p
  have hq := G.large
  have hh : g.phase G G.p ≡ (g.q : ℤ)*G.p [ZMOD G.q] := Int.mod_modEq _ _
  rcases h.determinant with hd|hd
  · left
    rw [hd] at hh
    exact modEq_small (show g.phase G G.p ≡ 1 [ZMOD G.q] by simpa using hh)
      hr.1 hr.2 (by omega) (by omega)
  · right
    have he := hh.add_right 1
    rw [hd] at he
    have ht : g.phase G G.p ≡ (G.q : ℤ)-1 [ZMOD G.q] := by
      have hh' : g.phase G G.p + 1 ≡ 0 [ZMOD G.q] :=
        he.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
      simpa [sub_eq_add_neg] using hh'.sub_right 1
    exact modEq_small ht hr.1 hr.2 (by omega) (by omega)

theorem turn_bound {j : ℕ} (hj : j ≤ G.p) : g.turns G j ≤ g.p := by
  have he := g.split_phase G j
  have hr := (g.phase_mem G j).1
  have hd := h.determinant
  have hq := G.large
  have hu := mul_le_mul_of_nonneg_left (show (j : ℤ) ≤ G.p by omega) g.hq'.le
  by_contra! hgt
  have hl := mul_le_mul_of_nonneg_left
    (show (g.p : ℤ)+1 ≤ g.turns G j by omega) G.hq'.le
  rw [mul_add, mul_one, mul_comm _ (g.p : ℤ)] at hl
  omega

end Near
end Grid

end TruthMines.Results.CircularTheta

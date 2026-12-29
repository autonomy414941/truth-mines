module

public import TruthMines.Results.StabilizerEnergy.Growth
public import TruthMines.Results.StabilizerEnergy.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl
noncomputable section

variable {n m : ℕ}

/-! ## Spectral calculus on the actual Hamiltonian -/

namespace Model

abbrev Index (n : ℕ) := Fin (Module.finrank ℂ (Vec n))

variable {S : Model n m} (h : S.Effects)

namespace Effects

def basis : OrthonormalBasis (Index n) ℂ (Vec n) := h.total.eigenvectorBasis rfl

def level : Index n → ℝ := h.total.eigenvalues rfl

theorem eigen (i : Index n) : S.hamiltonian (h.basis i) = (h.level i : ℂ) • h.basis i :=
  h.total.apply_eigenvectorBasis rfl i

theorem level_le (i : Index n) : h.level i ≤ (m : ℝ) := by
  have he := (S.bounds h (h.basis i)).2
  rw [energy, h.eigen, inner_smul_right, Complex.re_ofReal_mul,
    show (⟪h.basis i, h.basis i⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _, h.basis.norm_eq_one,
    one_pow, mul_one, mul_one] at he
  exact he

theorem coord (i : Index n) (v : Vec n) :
    ⟪h.basis i, S.hamiltonian v⟫_ℂ = (h.level i : ℂ) * ⟪h.basis i, v⟫_ℂ := by
  rw [← h.total, h.eigen, inner_smul_left, Complex.conj_ofReal]

theorem spectral (v : Vec n) :
    energy S.hamiltonian v = ∑ i, h.level i * ‖⟪h.basis i, v⟫_ℂ‖ ^ 2 := by
  rw [energy, ← h.basis.sum_inner_mul_inner v, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [h.coord, ← inner_conj_symm v (h.basis i), mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]

theorem filtered_coord (i : Index n) (v : Vec n) (t : ℕ) :
    ⟪h.basis i, S.filtered v t⟫_ℂ =
      (((m : ℝ) - h.level i : ℝ) : ℂ) ^ t * ⟪h.basis i, v⟫_ℂ := by
  induction t with
  | zero => rw [filtered, pow_zero, one_mul]
  | succ t ih =>
    rw [filtered, inner_sub_right, inner_smul_right, h.coord, ih, Complex.ofReal_sub,
      Complex.ofReal_natCast, pow_succ]
    ring

theorem filtered_mass (i : Index n) (v : Vec n) (t : ℕ) :
    ‖⟪h.basis i, S.filtered v t⟫_ℂ‖ ^ 2 =
      ((m : ℝ) - h.level i) ^ (2 * t) * ‖⟪h.basis i, v⟫_ℂ‖ ^ 2 := by
  rw [h.filtered_coord, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (h.level_le i)), mul_pow, ← pow_mul, Nat.mul_comm t 2]

theorem filter_law {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hcut : a + 16 * s ≤ 1)
    (hm : 0 < m) (v : Vec n) (hv : ‖v‖ = 1) (t : ℕ)
    (he : (a + 8 * s) * m * ‖S.filtered v t‖ ^ 2 ≤ energy S.hamiltonian (S.filtered v t)) :
    4 * s * S.low h (a * m) v ≤ (1 - 4 * s) ^ (2 * t) := by
  refine filter_compare (2 * t) (Nat.cast_pos.mpr hm) ha hs hcut h.level
    (fun i => ‖⟪h.basis i, v⟫_ℂ‖ ^ 2) h.level_le (fun _ => sq_nonneg _) ?_ ?_
  · rw [h.basis.sum_sq_norm_inner_right, hv, one_pow]
  · simpa only [← h.filtered_mass, sub_mul, sum_sub_distrib, ← mul_sum,
      h.basis.sum_sq_norm_inner_right, ← h.spectral, sub_nonneg] using
      (show 0 ≤ energy S.hamiltonian (S.filtered v t) -
          (a + 8 * s) * m * ‖S.filtered v t‖ ^ 2 from sub_nonneg.mpr he)

end Effects

theorem filtered_mean (S : Model n m) (h : S.Effects) {g r : ℕ} (hd : S.Degree g)
    (hpos : 0 < r) (hr : ∀ i, (elements (shifts (S.block i))).card ≤ r)
    (v : Vec n) {a s : ℝ} (hs : 0 < s) (t : ℕ)
    (hb : ∀ u, Stabilizer u → (a + 16 * s) * m ≤ energy S.hamiltonian u)
    (hl : (g : ℝ) * Real.log ((labels v).card * growth m r t : ℕ) ≤ s ^ 3 * m) :
    (a + 8 * s) * m * ‖S.filtered v t‖ ^ 2 ≤ energy S.hamiltonian (S.filtered v t) := by
  let w := S.filtered v t
  by_cases hz : w = 0
  · change _ * ‖w‖ ^ 2 ≤ energy S.hamiltonian w
    simp [hz, energy]
  have hu := norm_normalized hz
  have hc := (card_le_card (labels_normalized w)).trans (S.filtered_card hpos hr v t)
  have he := (mul_le_mul_of_nonneg_left (entropy_le_log _ hu _ hc)
    (Nat.cast_nonneg (α := ℝ) g)).trans hl
  have he' : 4 * g * (born (normalized w) hu).entropy / s ^ 2 ≤ 4 * m * s := by
    apply (div_le_iff₀ (pow_pos hs 2)).mpr
    linarith only [he]
  obtain ⟨u, hst, hu'⟩ := S.mean_bound h hd (normalized w) hu hs
  have hu'' : (a + 8 * s) * m ≤ energy S.hamiltonian (normalized w) := by
    linarith only [hb u hst, hu', he']
  have hf := mul_le_mul_of_nonneg_right hu'' (sq_nonneg ‖w‖)
  rwa [mul_comm (energy _ _), energy_normalized] at hf

end Model

end
end TruthMines.Results.StabilizerEnergy

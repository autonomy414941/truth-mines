module

public import TruthMines.GaussianPeriods.Independence
public import TruthMines.GaussianPeriods.Beta
public import TruthMines.DeligneEulerSums.LevelTwo
import TruthMines.Core.NumberTheory.Transcendence.Fields.Core

/-!
# Joint independence with the odd zeta and even beta values

The depth-one replacements are done within the same joint family.
In particular arbitrary mixed polynomials with higher-depth values
and algebraic coefficients are covered.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence MixedTate.Hoffman
open TruthMines.DeligneEulerSums IntermediateField

def coordinate : List ℕ → ℂ
  | [k] => if Even k then beta k else if k = 1 then Real.log 2 else riemannZeta k
  | s => multipleLi Complex.I s

/-- π, log 2, the positive even beta values, the odd zeta values from
3 on, and all the Lyndon multiple polylogarithms at i of depth ≥ 2. -/
def classical : Option LyndonIndex → ℂ
  | none => Real.pi
  | some i => coordinate i.val

variable {F : IntermediateField qbar ℂ}

theorem first_mem (hπ : (Real.pi:ℂ) ∈ F) (hl : (Real.log 2:ℂ) ∈ F) :
    multipleLi Complex.I [1] ∈ F := by
  let L := multipleLi Complex.I [1]
  have e : Complex.exp (-L) = 1 - Complex.I := by
    have h : atI (word [1]) = -L := by
      simpa [L] using (evaluation (s := [1]) (by simp [Positive]))
    rw [← h]
    exact fourth.letter_Y
  have h : Complex.exp ((4:ℂ) * -L) =
      Complex.exp (2 * (Real.log 2:ℂ) + Real.pi * Complex.I) := by
    have e2 : Complex.exp (Real.log 2:ℂ) = 2 := by
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num), Complex.ofReal_ofNat]
    rw [show (4:ℂ) = (4:ℕ) by norm_num, Complex.exp_nat_mul, e, Complex.exp_add,
      two_mul, Complex.exp_add, e2, Complex.exp_pi_mul_I]
    have hi := Complex.I_sq
    linear_combination (Complex.I^2 - 4*Complex.I + 5) * hi
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi : Complex.I ∈ F := F.algebraMap_mem ⟨_,I_mem⟩
  have hx : (4:ℂ) * -L ∈ F := by
    rw [hn]
    exact add_mem (add_mem (mul_mem (by simp) hl) (mul_mem hπ hi))
      (mul_mem (intCast_mem _ _) (mul_mem (mul_mem (by simp) hπ) hi))
  have hy := neg_mem (div_mem hx (show (4:ℂ) ∈ F by simp))
  rw [mul_div_cancel_left₀ _ (by norm_num), neg_neg] at hy
  exact hy

theorem single_mem (hπ : (Real.pi:ℂ) ∈ F) {k : ℕ} (hk : 0 < k)
    (hx : coordinate [k] ∈ F) : multipleLi Complex.I [k] ∈ F := by
  by_cases ho : k = 1
  · subst k
    exact first_mem hπ (by simpa [coordinate] using hx)
  have hk' : 2 ≤ k := by omega
  rw [single_at_i hk']
  have hi : Complex.I ∈ F := F.algebraMap_mem ⟨_,I_mem⟩
  have two : (2:ℂ) ∈ F := by simp
  suffices h : riemannZeta k ∈ F ∧ (beta k : ℂ) ∈ F by
    have he : euler [k] ∈ F := by
      apply (show qbar⟮normalized [k]⟯ ≤ F by
        rw [adjoin_simple_le_iff]
        simpa [normalized,ho] using h.1)
      exact euler_mem_normalized _ (by simpa [Positive] using hk)
    exact add_mem (div_mem he (pow_mem two _)) (mul_mem hi h.2)
  by_cases hev : Even k
  · refine ⟨?_, by simpa [coordinate, hev] using hx⟩
    obtain ⟨m,hm⟩ := hev
    rw [show k = 2*m by omega, Nat.cast_mul, Nat.cast_ofNat,
      riemannZeta_two_mul_nat (by omega)]
    exact div_mem (mul_mem (mul_mem (mul_mem (pow_mem (by simp) _)
      (pow_mem two _)) (pow_mem hπ _)) (by simp)) (F.natCast_mem _)
  · refine ⟨by simpa [coordinate, hev, ho] using hx, ?_⟩
    obtain ⟨m,hm⟩ := Nat.not_even_iff_odd.mp hev
    rw [hm, beta_odd (by omega)]
    push_cast
    exact mul_mem (div_mem (div_mem (mul_mem (pow_mem (by simp) _)
      (pow_mem (mul_mem two hπ) _)) two) (F.natCast_mem _)) (by simp)

theorem coordinate_mem (hπ : (Real.pi:ℂ) ∈ F) {s : List ℕ} (hs : Positive s)
    (hx : coordinate s ∈ F) : multipleLi Complex.I s ∈ F := by
  match s with
  | [] => exact hx
  | [k] => exact single_mem hπ (hs k (by simp)) hx
  | _ :: _ :: _ => exact hx

/-- Joint algebraic independence over the algebraic numbers of the
classical constants and the higher-depth level-four family. -/
theorem algebraicIndependent_classical_four : AlgebraicIndependent qbar classical := by
  apply algebraicIndependent_four.replace_blocks
  intro s hs
  refine ⟨insert none s, Set.subset_insert _ _, hs.insert _, ?_⟩
  intro i hi
  apply mem_acl.mp
  apply le_acl
  have mem (j) (hj : j ∈ insert none s) :
      classical j ∈ adjoin qbar (classical '' insert none s) :=
    subset_adjoin _ _ (Set.mem_image_of_mem _ hj)
  have hp := mem none (Set.mem_insert _ _)
  cases i with
  | none => exact hp
  | some i => exact coordinate_mem hp i.property.positive (mem _ hi)

/-- The excluded index is the singleton 2. In particular every
higher-depth member remains in the coefficient field. -/
theorem catalan_over_other_coordinates :
    Transcendental (adjoin qbar (classical '' {some ⟨[2], LyndonList.single (by decide)⟩}ᶜ))
      ((∑' n : ℕ, (-1 : ℝ)^n / (2*n+1)^2 : ℝ) : ℂ) := by
  let c : Option LyndonIndex := some ⟨[2], LyndonList.single (by decide)⟩
  have he : classical c = ((∑' n : ℕ, (-1 : ℝ)^n / (2*n+1)^2 : ℝ) : ℂ) := by
    simp [c, classical, coordinate, beta]
  rw [← he, IntermediateField.transcendental_adjoin_iff]
  exact algebraicIndependent_classical_four.transcendental_adjoin
    (i := c) (Set.notMem_compl_iff.mpr (Set.mem_singleton c))

end TruthMines.GaussianPeriods

module

public import TruthMines.Results.SquarefreeBoxes.Statement
public import TruthMines.Results.SquarefreeBoxes.CRT
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # The Euler product and its local obstructions -/

@[expose] public section

open Real Filter Finset MvPolynomial
open scoped Classical Topology
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {F : MvPolynomial α ℤ}

def localProduct (F : MvPolynomial α ℤ) (s : Finset Nat.Primes) :=
  ∏ p ∈ s, (1 - frequency F p.val)

lemma prime_frequency [Nonempty α]
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) :
    Summable fun p : Nat.Primes => frequency F p.val := by
  have hs := TruthMines.Core.NumberTheory.PowerFree.summable_of_prefix _ (localWeight_nonneg F)
    (show (0:ℝ) < 1 by norm_num) (prefix_local hF (by norm_num))
  refine (hs.comp_injective (show Function.Injective (fun p : Nat.Primes => p.val)
    from fun _ _ he => Subtype.ext he)).congr ?_
  intro p
  have hp := Nat.cast_pos (α := ℝ) |>.mpr p.property.pos
  simp only [Function.comp_apply, localWeight, ite_eq_left p.property.squarefree,
    one_add_one_eq_two, rpow_neg hp.le, rpow_two]
  field_simp

theorem product_limit (h : Summable fun p : Nat.Primes => frequency F p.val) :
    Tendsto (localProduct F) atTop (𝓝 (density F)) := by
  have hm : Multipliable (fun p : Nat.Primes => 1 - frequency F p.val) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable h.neg
  exact hm.hasProd

lemma factor_positive {p : Nat.Primes} {x : α → ℕ}
    (hx : ¬(p.val : ℤ)^2 ∣ output F x) : 0 < 1 - frequency F p.val := by
  have hp := pow_pos p.property.pos 2
  have hlt : rho F (p.val^2) < ((p.val : ℝ)^2)^Fintype.card α := by
    rw [rho, raw, ← Nat.cast_pow, ← Nat.cast_pow, ← card_cube]
    apply Nat.cast_lt.mpr
    apply card_lt_card
    apply filter_ssubset.mpr
    refine ⟨fun i => x i % (p.val^2), mem_cube.mpr (fun i => Nat.mod_lt _ hp),?_⟩
    intro hd
    apply hx
    rw [← Nat.cast_pow]
    exact (same_residue F (fun i => Nat.mod_modEq (x i) _)).mp hd
  have hh : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hlt)

theorem density_pos_iff (h : Summable fun p : Nat.Primes => frequency F p.val) :
    0 < density F ↔ ∀ p : Nat.Primes, ∃ x : α → ℕ, ¬(p.val : ℤ)^2 ∣ output F x := by
  constructor
  · intro hp p
    by_contra! hfix
    have hh : frequency F p.val = 1 := by
      have hn : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
      rw [frequency, rho, raw, residues, Nat.cast_pow (α := ℤ),
        filter_true_of_mem (fun x _ => hfix x), card_cube, Nat.cast_pow, Nat.cast_pow,
        div_self (by positivity)]
    obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop ({p} : Finset Nat.Primes)).and
      ((product_limit h).eventually (lt_mem_nhds hp))).exists
    have hz : localProduct F s = 0 := prod_eq_zero (singleton_subset_iff.mp hs) (by rw [hh, sub_self])
    exact (ne_of_gt hs') hz
  · intro hloc
    have hf (p : Nat.Primes) : 0 < 1 - frequency F p.val := by
      obtain ⟨x,hx⟩ := hloc p
      exact factor_positive hx
    have hl : Summable fun p : Nat.Primes => log (1 - frequency F p.val) := by
      simpa only [sub_eq_add_neg] using summable_log_one_add_of_summable h.neg
    rw [density, ← rexp_tsum_eq_tprod hf hl]
    exact exp_pos _

end SquarefreeBoxes

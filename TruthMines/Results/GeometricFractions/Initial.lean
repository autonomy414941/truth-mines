module

public import TruthMines.Results.GeometricFractions.Track

/-!
# Constant-in-T parts of the zeroth and first sections

The zeroth section is affine after specialization at T = 0. The first
one, which is available even for a scale of two, remembers the entire
quadratic part of the original relation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Field K] {P : Form I K} {d : I → ℕ} {i : I}

def start (P : Form I K) : MvPolynomial I K := MvPolynomial.map (Polynomial.evalRingHom 0) P

theorem start_coeff (P : Form I K) (s : I →₀ ℕ) :
    (start P).coeff s = (P.coeff s).coeff 0 := by
  rw [start,coeff_map,Polynomial.coeff_zero_eq_eval_zero]
  rfl

theorem start_multiple (P : Form I K) (c : K[X]) :
    start (C c * P) = C (c.coeff 0) * start P := by
  rw [start,map_mul,map_C,Polynomial.coeff_zero_eq_eval_zero]
  rfl

theorem tip_of_zero (hp : InBox d P) (hi : d i = 0) : tip P i = 0 := by
  have he : P.coeff (Finsupp.single i 1) = 0 := by
    by_contra hn
    have hh := inBox_iff.mp hp _ (mem_support_iff.mpr hn) i
    simp [hi] at hh
  simp [tip,he]

variable [Fintype I] {q r : ℕ}

theorem one_support {s : I →₀ ℕ} (h : weight s = 1) :
    ∃ i, s = Finsupp.single i 1 := by
  have hn : ∃ i, s i ≠ 0 := by
    by_contra! hz
    simp [weight,hz] at h
  obtain ⟨i,hi⟩ := hn
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have he (j : I) := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => hle j)).mp
    (show weight (Finsupp.single i 1) = weight s by rw [weight_single,h]) j (mem_univ j)
  exact ⟨i,(Finsupp.ext he).symm⟩

theorem affine_of_weight (P : MvPolynomial I K) (h : ∀ s, 2 ≤ weight s → P.coeff s = 0) :
    P = C (P.coeff 0) + ∑ i, C (P.coeff (Finsupp.single i 1)) * X i := by
  ext s
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C,coeff_sum]
  simp only [coeff_C_mul,coeff_X,mul_ite,mul_one,mul_zero]
  by_cases hs : s = 0
  · simp [hs]
  by_cases ho : weight s = 1
  · obtain ⟨i,rfl⟩ := one_support ho
    have he (j : I) : Finsupp.single j (1 : ℕ) = Finsupp.single i 1 ↔ j = i :=
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0)).eq_iff
    simp [he, Ne.symm hs]
  have hn (i : I) : Finsupp.single i 1 ≠ s :=
    fun he => ho (he ▸ weight_single i 1)
  simp [Ne.symm hs,hn,h s (by have := weight_pos hs; omega)]

theorem initial_section (hq : 0 < q) (r : ℕ) (P : Form I K) (s : I →₀ ℕ) :
    (start (pieces q r true P)).coeff s =
      if weight s ≤ r+1 then (P.coeff s).coeff (r+1-weight s) else 0 := by
  simp only [start_coeff,pieces_coeff hq,ite_true,take_coeff hq,mul_zero,zero_add,
    Polynomial.coeff_divX,Polynomial.coeff_mul_X_pow']

theorem initial_affine (hq : 0 < q) (P : Form I K) :
    start (pieces q 0 true P) = C ((P.coeff 0).coeff 1) + ∑ i, C (tip P i) * X i := by
  rw [affine_of_weight (start (pieces q 0 true P)) (by
    intro s hs
    rw [initial_section hq,ite_eq_right (by omega)])]
  have hz : weight (0 : I →₀ ℕ) = 0 := by simp [weight]
  simp [initial_section hq,hz,tip]

end TruthMines.GeometricFractions

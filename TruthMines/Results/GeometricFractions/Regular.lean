module

public import TruthMines.Results.GeometricFractions.Minimal
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Nonvanishing of the first derivatives of a minimal relation

Whenever a variable occurs, its partial derivative gives a smaller
degree in that variable. At the formal tuple the derivative cannot vanish.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K I : Type} [Field K] [CharZero K] {y : ℕ → I → K⟦X⟧} {d : I → ℕ}
    {n : ℕ} {P : Form I K}

theorem derivative_support (P : Form I K) (i : I) (s : I →₀ ℕ) :
    s ∈ (pderiv i P).support ↔ s + Finsupp.single i 1 ∈ P.support := by
  have hn : (↑(s i) + 1 : K[X]) ≠ 0 := by
    exact_mod_cast (show s i + 1 ≠ 0 by omega)
  rw [mem_support_iff,coeff_pderiv,mul_ne_zero_iff,mem_support_iff]
  exact and_iff_left hn

omit [CharZero K] in
theorem derivative_degree (P : Form I K) (i j : I) :
    degreeOf j (pderiv i P) ≤ P.degreeOf j - Finsupp.single i 1 j := by
  rw [degreeOf_le_iff]
  intro s hs
  rw [mem_support_iff,coeff_pderiv,mul_ne_zero_iff] at hs
  have he := degreeOf_le_iff.mp (le_refl (P.degreeOf j)) _ (mem_support_iff.mpr hs.1)
  rw [Finsupp.add_apply] at he
  omega

theorem derivative_ne {i : I} (h : 0 < P.degreeOf i) : pderiv i P ≠ 0 := by
  by_contra he
  apply h.not_ge
  apply degreeOf_le_iff.mpr
  intro s hs
  by_contra! hsi
  have hh := (derivative_support P i (s - Finsupp.single i 1)).mpr
    (by rwa [Finsupp.sub_add_single_one_cancel hsi.ne'])
  simp [he] at hh

theorem Tight.partial_ne (ht : Tight y d) (hp : Holds (y n) d P) {i : I}
    (hi : 0 < d i) : read (y n) (pderiv i P) ≠ 0 := by
  intro he
  have hf := ht.full n P hp
  have hd : InBox d (pderiv i P) := by
    intro j
    exact (derivative_degree P i j).trans ((Nat.sub_le ..).trans (hf j).le)
  have heq := ht.full n _ ⟨derivative_ne (i := i) (by rwa [hf]),he,hd⟩ i
  have h := derivative_degree P i i
  rw [heq,hf,Finsupp.single_eq_same] at h
  omega

end TruthMines.GeometricFractions

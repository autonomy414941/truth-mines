module

public import TruthMines.WalshLower.Pair

/-!
# From Fourier flatness and mean square to Bohnenblust–Hille lower bounds
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def exponent (d : ℕ) : ℝ := 2 * (d:ℝ) / (d+1)

/-- A real Walsh polynomial of degree at most d, in at most 24d variables,
bounded by one at every sign vector, whose coefficient norm exceeds C. -/
def Beats (d : ℕ) (C : ℝ) : Prop :=
  ∃ n : ℕ, d ≤ n ∧ n ≤ 24*d ∧ ∃ a : (Fin n → Bool) → ℝ,
    (∀ s, d < wt s → a s = 0) ∧
    (∀ x, |∑ s, a s * chi s x| ≤ 1) ∧
    C < (∑ s, |a s|^(exponent d)) ^ (exponent d)⁻¹

private theorem moment {f : Cub ι} {A : ℝ}
    (hf : ∀ a, |coeff f a| ≤ A) {p : ℝ} (hp : 0 ≤ p) (hu : p < 2) :
    energy f ≤ A^(2-p) * ∑ s, |coeff f s|^p := by
  rw [← parseval, mul_sum]
  refine sum_le_sum fun s _ => ?_
  calc
    _ = |coeff f s|^(2-p) * |coeff f s|^p := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) hp, sub_add_cancel,
        Real.rpow_two, sq_abs]
    _ ≤ _ := by gcongr; apply hf

theorem norm_lower {d : ℕ} (hd : 0 < d) {f : Cub ι} {A C : ℝ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hf : ∀ a, |coeff f a| ≤ A)
    (he : A^2 * C^(2*d) < (energy f)^(d+1)) :
    C < (∑ s, |coeff f s|^(exponent d)) ^ (exponent d)⁻¹ := by
  let p := exponent d
  have hp : 0 < p := by unfold p exponent; positivity
  have hu : p < 2 := by
    unfold p exponent
    rw [div_lt_iff₀ (by positivity)]
    linarith
  by_contra! h
  have hh := Real.rpow_le_rpow (by positivity) h hp.le
  rw [Real.rpow_inv_rpow (by positivity) hp.ne'] at hh
  have em := (moment hf hp.le hu).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  have em' := pow_le_pow_left₀ (show 0 ≤ energy f from expect_nonneg fun _ _ => sq_nonneg _) em
    (d+1)
  have he₁ : (2-p) * ((d+1:ℕ):ℝ) = 2 := by
    push_cast
    unfold p exponent
    field_simp
    ring
  have he₂ : p * ((d+1:ℕ):ℝ) = ((2*d:ℕ):ℝ) := by
    push_cast
    unfold p exponent
    field_simp
  rw [mul_pow, ← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hc, he₁, he₂,
    Real.rpow_two, Real.rpow_natCast] at em'
  exact he.not_ge em'

omit [DecidableEq ι] in
private theorem relabel {n : ℕ} (e : ι ≃ Fin n) (a x : ι → Bool) :
    chi ((e.arrowCongr (Equiv.refl Bool)) a) ((e.arrowCongr (Equiv.refl Bool)) x) = chi a x := by
  symm
  apply Fintype.prod_equiv e
  intro i
  simp

omit [DecidableEq ι] in
private theorem weight_relabel {n : ℕ} (e : ι ≃ Fin n) (a : ι → Bool) :
    wt ((e.arrowCongr (Equiv.refl Bool)) a) = wt a := by
  symm
  apply Fintype.sum_equiv e
  intro i
  simp

theorem beats_of_flat {d : ℕ} (hd : 0 < d) {f : Cub ι} {A C : ℝ}
    (hl : d ≤ Fintype.card ι) (hu : Fintype.card ι ≤ 24*d)
    (hb : ∀ x, |f x| ≤ 1) (hg : Degree f d)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hf : ∀ a, |coeff f a| ≤ A)
    (he : A^2 * C^(2*d) < (energy f)^(d+1)) : Beats d C := by
  let e := Fintype.equivFin ι
  let E := e.arrowCongr (Equiv.refl Bool)
  refine ⟨_, hl, hu, fun s => coeff f (E.symm s), ?_, ?_, ?_⟩
  · intro s hs
    apply hg
    rw [← weight_relabel e]
    change d < wt (E (E.symm s))
    rwa [Equiv.apply_symm_apply]
  · intro x
    obtain ⟨x, rfl⟩ := E.surjective x
    rw [← Equiv.sum_comp E (fun s => coeff f (E.symm s) * chi s (E x))]
    simp only [Equiv.symm_apply_apply, show ∀ y, chi (E y) (E x) = chi y x from
      fun y => relabel e y x, inverse]
    exact hb _
  · rw [← Equiv.sum_comp E (fun s => |coeff f (E.symm s)|^(exponent d))]
    simp only [Equiv.symm_apply_apply]
    exact norm_lower hd ha hc hf he

end TruthMines.WalshLower

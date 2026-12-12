module

public import TruthMines.RamseyMultiplicity.RedBound
public import Mathlib.Data.ZMod.Basic

/-!
# An elliptic plane and any number of hyperbolic planes

The signs on the four labels give the complete graph and a perfect matching,
respectively, if a negative sign indicates an edge. Multiplying signs
corresponds to taking the parity of the component edge indicators.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset

def uniform (V : Type) [Fintype V] (_ : V) : ℚ := (Fintype.card V : ℚ)⁻¹

abbrev Plane := Fin 2 × Fin 2

def plane (elliptic : Bool) : Quadratic Plane where
  q x := if (if elliptic then x ≠ 0 else x = (1,1)) then -1 else 1
  b x y := if x = 0 ∨ y = 0 ∨ x = y then 1 else -1
  double := by decide +kernel
  sign := by cases elliptic <;> decide +kernel
  polar := by cases elliptic <;> decide +kernel
  symm := by decide +kernel
  add := by decide +kernel
  alt := by decide +kernel
  bsign := by decide +kernel

theorem plane_law (e : Bool) : Law (plane e) (uniform Plane) (if e then -1/2 else 1/2) := by
  refine ⟨?_, fun _ _ _ => rfl, ?_⟩
  · decide +kernel
  · cases e <;> decide +kernel

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def Quadratic.prod (Q : Quadratic V) (R : Quadratic W) : Quadratic (V × W) where
  q x := Q.q x.1 * R.q x.2
  b x y := Q.b x.1 y.1 * R.b x.2 y.2
  double x := Prod.ext (Q.double x.1) (R.double x.2)
  sign x := by
    rcases Q.sign x.1 with h|h <;> rcases R.sign x.2 with k|k <;> simp [h,k]
  polar x y := by simp only [Prod.fst_add, Prod.snd_add, Q.polar, R.polar]; ring
  symm x y := by rw [Q.symm, R.symm]
  add x y z := by simp only [Prod.fst_add, Prod.snd_add, Q.add, R.add]; ring
  alt x := by simp [Q.alt, R.alt]
  bsign x y := by
    rcases Q.bsign x.1 y.1 with h|h <;> rcases R.bsign x.2 y.2 with k|k <;> simp [h,k]

theorem Law.prod [Fintype V] [Fintype W] {Q : Quadratic V} {R : Quadratic W}
    {g h : ℚ} (H : Law Q (uniform V) g) (K : Law R (uniform W) h) :
    Law (Q.prod R) (uniform (V × W)) (g*h) := by
  refine ⟨?_, fun _ _ _ => rfl, ?_⟩
  · simp only [uniform, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · rw [← H.bias, ← K.bias, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [Quadratic.prod, uniform, Fintype.card_prod, Nat.cast_mul, mul_inv]
    ring

theorem exists_quad (n : ℕ) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (Q : Quadratic V),
      Fintype.card V = 4^n ∧ Law Q (uniform V) (-d n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨Plane, inferInstance, inferInstance, plane true, by decide +kernel,
      by simpa [d, neg_div] using plane_law true⟩
  | succ n _ ih =>
    obtain ⟨V, A, F, Q, hcard, H⟩ := ih
    refine ⟨V × Plane, inferInstance, inferInstance, Q.prod (plane false), ?_, ?_⟩
    · rw [Fintype.card_prod, hcard, pow_succ, show Fintype.card Plane = 4 by decide +kernel]
    · have h := H.prod (plane_law false)
      rwa [show (-d n) * (if false = true then -1/2 else 1/2) = -d (n+1) by
        rw [d_succ]; norm_num; ring] at h

end TruthMines.RamseyMultiplicity

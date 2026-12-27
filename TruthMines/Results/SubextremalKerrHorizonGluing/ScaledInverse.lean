module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingTranslation

/-!
# Nondegeneracy and inversion along a diagonal rescaling
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {n : ℕ∞ω} {M : X → Mat}

lemma det_smooth (h : ∀ i j, ContDiffAt ℝ n (fun p => M p i j) x) :
    ContDiffAt ℝ n (fun p => (M p).det) x := by
  have he : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        (M p (σ 0) 0 * M p (σ 1) 1 * M p (σ 2) 2 * M p (σ 3) 3) := by
    ext p
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simp [Fin.prod_univ_four]
  rw [he]
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul ((((h _ _).mul (h _ _)).mul (h _ _)).mul (h _ _))

lemma inv_smooth (h : ∀ i j, ContDiffAt ℝ n (fun p => M p i j) x)
    (ha : (M x).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ n (fun p => (M p)⁻¹ i j) x := by
  have he : (fun p => (M p)⁻¹ i j) =
      fun p => ((M p).det)⁻¹ * ((M p).updateRow j (Pi.single i 1)).det := by
    ext p
    simp [Matrix.inv_def,Matrix.adjugate_apply]
  rw [he]
  refine ((det_smooth h).inv ha).mul (det_smooth ?_)
  intro a b
  by_cases hab : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

lemma scaled_inv {A B : Mat} (ha : A.det ≠ 0) (w : Fin 4 → ℝ) (t : ℝ)
    (hb : ∀ i j, B i j = Real.exp ((w i + w j)*t) * A i j) :
    B.det ≠ 0 ∧ ∀ i j, B⁻¹ i j = Real.exp (-(w i + w j)*t) * A⁻¹ i j := by
  let C : Mat := Matrix.of fun i j => Real.exp (-(w i + w j)*t) * A⁻¹ i j
  have he : B * C = 1 := by
    ext i j
    calc
      _ = Real.exp ((w i - w j)*t) * (A * A⁻¹) i j := by
        rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb i k]
        change _ * (Real.exp (-(w k+w j)*t) * A⁻¹ k j) = _
        have hh : Real.exp ((w i+w k)*t) * Real.exp (-(w k+w j)*t) =
            Real.exp ((w i-w j)*t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hh]
        ring
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]
        by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  exact ⟨(Matrix.isUnit_det_of_right_inverse he).ne_zero,fun i j => by
    rw [Matrix.inv_eq_right_inv he]; rfl⟩


end TruthMines.SubextremalKerrHorizonGluing.Pulse

module

public import TruthMines.Martin.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Uniform relative spectral gap for actions of pairs of truncated polynomials -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


/-- Only the additive action and the indicated elementary conjugations are needed. -/
structure Frame (n : ℕ) (Ω : Type*) where
  P : Twin n → Ω → Ω
  S : Bool → Fin 4 → Ω → Ω
  zero : ∀ x, P 0 x = x
  add : ∀ a b x, P (a+b) x = P a (P b x)
  inv : ∀ i j, Function.Involutive (S i j)
  conj : ∀ i j a x, S i j (P a x) = P (shear i (j.val+1) a) (S i j x)

variable {Ω : Type*}

theorem Frame.invP (G : Frame n Ω) (a : Twin n) : Function.Involutive (G.P a) := by
  intro x
  rw [← G.add,show a+a=0 by ext; simp [CharTwo.add_self_eq_zero],G.zero]

variable [Fintype Ω]

def energy (v : Ω → ℝ) (g : Ω → Ω) := ∑ x, (v (g x) - v x)^2
def scale (n : ℕ) := (Fintype.card (Twin n) : ℝ)^2

namespace Frame

variable (G : Frame n Ω) (v : Ω → ℝ)

def coeff (x : Ω) (d : Twin n) := hat (fun a => v (G.P a x)) d
def mass (d : Twin n) := ∑ x, (G.coeff v x d)^2

theorem mass_nn (d : Twin n) : 0 ≤ G.mass v d := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pl (g : Ω → Ω) :
    ∑ d, ∑ x, (hat (fun a => v (g (G.P a x)) - v (G.P a x)) d)^2 =
      scale n * energy v g := by
  rw [Finset.sum_comm]
  simp_rw [parseval]
  rw [← Finset.mul_sum,Finset.sum_comm]
  have hs (a : Twin n) : ∑ x, (v (g (G.P a x)) - v (G.P a x))^2 = energy v g :=
    Equiv.sum_comp (G.invP a).toPerm fun x => (v (g x) - v x)^2
  simp_rw [hs]
  simp only [scale, sq, Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_assoc]

theorem hat_diff (f g : Twin n → ℝ) (d : Twin n) :
    hat (fun a => f a - g a) d = hat f d - hat g d := by
  simp [hat, mul_sub, Finset.sum_sub_distrib]

theorem plP (b : Twin n) :
    ∑ d, weight b d * G.mass v d = scale n * energy v (G.P b) := by
  rw [← G.pl]
  apply Finset.sum_congr rfl
  intro d _
  rw [mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have ht : (fun a => v (G.P b (G.P a x))) = fun a => v (G.P (a+b) x) := by
    funext a
    rw [add_comm, G.add]
  rw [hat_diff,ht,hat_add_input (fun a => v (G.P a x)), weight,coeff]
  ring

def err (i : Bool) (j : Fin 4) (d : Twin n) :=
  ∑ x, (G.coeff v (G.S i j x) (dual i (j.val+1) d) - G.coeff v x d)^2

theorem plS (i : Bool) (j : Fin 4) :
    ∑ d, G.err v i j d = scale n * energy v (G.S i j) := by
  rw [← G.pl]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [G.conj]
  rw [hat_diff,hat_shear (fun a => v (G.P a (G.S i j x)))]
  rfl

theorem mass_le (i : Bool) (j : Fin 4) (d : Twin n) :
    G.mass v d ≤ 2*G.mass v (dual i (j.val+1) d) + 2*G.err v i j d := by
  let f (x : Ω) := G.coeff v x (dual i (j.val+1) d)
  have he : G.mass v (dual i (j.val+1) d) = ∑ x, (f (G.S i j x))^2 :=
    (Equiv.sum_comp (G.inv i j).toPerm (fun x => (f x)^2)).symm
  rw [he,mass,err,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  change _ ≤ 2*(f (G.S i j x))^2 + 2*(f (G.S i j x) - G.coeff v x d)^2
  nlinarith [sq_nonneg (2*f (G.S i j x) - G.coeff v x d)]

/-- The factor 96 is independent of the truncation length and of the action. -/
theorem relative_gap {δ : ℝ}
    (hp : ∀ i (j : Fin 4), energy v (G.P (unitTwin n i j)) ≤ δ)
    (hs : ∀ i j, energy v (G.S i j) ≤ δ) (a : Twin n) :
    energy v (G.P a) ≤ 96*δ := by
  have hc : 0 < scale n := by unfold scale; positivity
  have ht := total_mass (G.mass v) (G.mass_nn v) (B:=scale n*δ)
    (fun i j => by rw [G.plP]; exact mul_le_mul_of_nonneg_left (hp i j) hc.le)
    (G.err v) (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun i j => by rw [G.plS]; exact mul_le_mul_of_nonneg_left (hs i j) hc.le)
    (G.mass_le v)
  have hw := weighted_sum_le (G.mass v) (G.mass_nn v) a
  rw [G.plP] at hw
  apply le_of_mul_le_mul_left _ hc
  linarith

end Frame

end TruthMines.Martin

module

public import TruthMines.SevenMonodromy.Automorphy

/-!
# Uniformization data for the five cone points

We give the actual maps on the upper half-plane, their fixed periods
and the automorphy factors of the three systems. The first cone has
weight one half, while the other four have weight zero on the Hodge
line.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

/-- A positive Lorentz vector determines a half-turn in the upper
half-plane. We record the action on the period and on the cotangent
coordinate at once. -/
def Cone (a : Sq 6) (ε : ℂ) : Prop :=
  ∃ x : Fin 3 → ℝ, 0 < discriminant x ∧
    (∀ z : ℂ, 0 < z.im → 0 < (half x z).im ∧ half x (half x z) = z ∧
      deriv (half x) z • (scalar ℂ a *ᵥ line z) = ε • line (half x z)) ∧
    ∃ z : ℂ, 0 < z.im ∧ half x z = z ∧ deriv (half x) z = -1 ∧
      scalar ℂ a *ᵥ line z = (-ε) • line z

theorem toC_ternary (v : Fin 3 → ℝ) :
    ((ternary α v v : ℝ) : ℂ) = ternary (α : ℂ) (toC v) (toC v) := by
  simp [ternary, toC]

theorem cone_of_turn {a : Sq 6} {ε : ℂ} {n : ℝ} {v : Fin 3 → ℝ}
    (hn : 0 < n) (h : Turn (α : ℂ) a ε (n : ℂ) (toC v)) : Cone a ε := by
  obtain ⟨x,rfl⟩ := frame_onto v
  have he : weight * discriminant x = n := by
    have e := h.1
    rw [← toC_ternary, norm_real] at e
    have h' : 2 * (weight * discriminant x) = 2 * n := by exact_mod_cast e
    linarith
  have hx := pos_of_mul_pos_right (show 0 < weight * discriminant x by rwa [he]) weight_pos.le
  rw [← he] at h
  refine ⟨x, hx, fun z hz => ⟨to_upper hx hz, twice hx hz, equivariant hx h hz⟩, ?_⟩
  obtain ⟨z,hz,hf,hd⟩ := centre hx
  have hd' : deriv (half x) z = -1 := by
    rw [(automorphy hx hz).deriv, hd, div_neg, div_self]
    exact_mod_cast hx.ne'
  have eq := equivariant hx h hz
  rw [hf, hd', neg_one_smul] at eq
  refine ⟨z,hz,hf,hd',?_⟩
  rw [neg_smul]
  exact neg_eq_iff_eq_neg.mp eq

theorem cone_actions : Cone local0 1 ∧ Cone local1 (-1) ∧ Cone local2 (-1) ∧
    Cone local3 (-1) ∧ Cone local4 (-1) := by
  have hp := add_pos alpha_pos zero_lt_one
  have hq := mul_pos alpha_pos hp
  refine ⟨cone_of_turn (v := ![0,0,1]) (n := 1) one_pos ?_,
    cone_of_turn (v := ![1,0,0]) hp ?_, cone_of_turn (v := ![α,α+1,0]) hp ?_,
    cone_of_turn (v := ![2*α,3*α-1,α-1]) hq ?_,
    cone_of_turn (v := ![0,α,3*α-1]) hq ?_⟩
  · have e : toC (![0,0,1] : Fin 3 → ℝ) =
        (![0,0,1] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [toC]
    rw [e]
    push_cast
    exact turn0 alpha_C
  · have e : toC (![1,0,0] : Fin 3 → ℝ) =
        (![1,0,0] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [toC]
    rw [e]
    push_cast
    exact turn1 (α : ℂ)
  · have e : toC (![α,α+1,0] : Fin 3 → ℝ) =
        (![(α:ℂ),(α:ℂ)+1,0] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [toC]
    rw [e]
    push_cast
    exact turn2 alpha_C
  · have e : toC (![2*α,3*α-1,α-1] : Fin 3 → ℝ) =
        (![2*(α:ℂ),3*(α:ℂ)-1,(α:ℂ)-1] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [toC]
    rw [e]
    push_cast
    exact turn3 alpha_C
  · have e : toC (![0,α,3*α-1] : Fin 3 → ℝ) =
        (![0,(α:ℂ),3*(α:ℂ)-1] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [toC]
    rw [e]
    push_cast
    exact turn4 alpha_C

end Period

end

end TruthMines.SevenMonodromy

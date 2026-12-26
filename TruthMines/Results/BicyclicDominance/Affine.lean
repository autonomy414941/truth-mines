module

public import TruthMines.Results.BicyclicDominance.Socle

/-!
# The action on lifted affine functions
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

open Matrix

variable {w v : Fiber p s} {l : Dir p} {f : Plane p → Vectors p s}

private theorem diff (g : Plane p) (h : ∀ x, red (f x) = w + line l x • v) :
    (shift s g - 1) (layer f) = constantPack (f g - f 0) := by
  have hs : shift s g (layer f) = layer (fun x ↦ f (x+g)) :=
    shift_pack g (fun x ↦ p • flattenVec (f x))
  rw [end_sub, end_one, hs, ← map_sub, ← layer_const]
  apply layer_eq
  intro x
  simp only [Pi.sub_apply, map_sub, h, map_add, map_zero, zero_smul, add_zero,
    add_smul]
  abel

theorem affine_detect (h : ∀ x, red (f x) = w + line l x • v)
    (hf : layer f = 0) : w = 0 ∧ v = 0 := by
  obtain ⟨g,hg⟩ : ∃ g, line l g = 1 := by
    cases l with
    | none => exact ⟨(1,0), line_x _⟩
    | some t => exact ⟨(0,1), line_y _⟩
  have he := diff g h
  rw [hf, map_zero] at he
  have hv := constantPack_detect _ he.symm
  rw [map_sub, h, h, hg, map_zero, one_smul, zero_smul, add_zero, add_sub_cancel_left] at hv
  have hz : layer f = layer (fun _ ↦ f 0) := by
    apply layer_eq
    intro x
    simp only [h, hv, smul_zero]
  rw [hz, layer_const] at hf
  have hw := constantPack_detect _ hf
  rw [h, hv, smul_zero, add_zero] at hw
  exact ⟨hw,hv⟩

private theorem p_layer : blocks 1 1 2 (p : Mat p s) (layer f) = 0 := by
  rw [map_natCast, AddMonoid.End.natCast_apply]
  change p • pack (p • (flattenVec ∘ f)) = 0
  rw [map_nsmul, kill_pp]

private theorem square_layer (h : ∀ x, red (f x) = w + line l x • v) :
    ((rotate p s 1 1 2 - 1)^2 : AddMonoid.End (FirstSquare p s)) (layer f) = 0 := by
  have hx := diff (1,0) h
  rw [shift_x] at hx
  rw [pow_two, end_mul, hx, end_sub, end_one]
  have he := shift_pack (1,0) (fun _ ↦ p • (f (1,0) - f 0))
  rw [shift_x] at he
  exact sub_eq_zero.mpr he

private theorem pencil_eval (A H : Mat p s) (l : Dir p) (v : Fiber p s) :
    pencil A H l *ᵥ v =
    residue A *ᵥ (dx l • v) - residue H *ᵥ (dy l • v) := by
  cases l with
  | none => simp only [dx, dy, one_smul, zero_smul, mulVec_zero, sub_zero]; rfl
  | some t =>
    simp only [pencil, dx, dy, one_smul, sub_mulVec, smul_mulVec, mulVec_smul]
    rfl

/-- Translation differences on the p-multiple of an affine function are
constant. Their second differences vanish, leaving precisely the pencil. -/
theorem affine_solution {d : ℕ} (A H C : Mat p s) (E : Fin d → Mat p s)
    (h : ∀ x, red (f x) = w + line l x • v) (he : pencil A H l *ᵥ v = 0) :
    operator A H C E 1 1 2 (layer f) = 0 := by
  have hx := diff (1,0) h
  have hy := diff (0,1) h
  rw [shift_x] at hx
  rw [shift_y, end_sub, end_add, end_one, add_sub_cancel_left] at hy
  have hh (i : Fin d) :
      (blocks 1 1 2 (E i) * (rotate p s 1 1 2 - 1)^(i.val+2) : AddMonoid.End (FirstSquare p s)) (layer f) = 0 := by
    rw [pow_add, end_mul, end_mul, square_layer h, map_zero, map_zero]
  have hz : Y p s * H + (p : Mat p s)*C = H * Y p s + C * (p : Mat p s) := by
    rw [(show Commute (Y p s) H from Algebra.commutes _ _).eq, Nat.cast_comm]
  rw [operator, end_sub, end_add, end_sum, sum_eq_zero fun i _ ↦ hh i, add_zero, end_mul,
    hx, hz, map_add, map_mul, map_mul, end_add, end_mul, end_mul, p_layer,
    map_zero, add_zero, hy, constantPack_mat, constantPack_mat, ← map_sub]
  apply constantPack_zero
  rw [map_sub, red_mat, red_mat, map_sub, map_sub, h, h, h, line_x, line_y, map_zero,
    zero_smul, add_zero, add_sub_cancel_left, add_sub_cancel_left, ← pencil_eval]
  exact he

end TruthMines.Results.BicyclicDominance

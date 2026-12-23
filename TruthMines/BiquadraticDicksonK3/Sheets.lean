module

public import TruthMines.BiquadraticDicksonK3.Ratios
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The sign and reciprocal transformations

There are four distinct values of the ratio above either folded
coordinate. Work in the rational two-variable field, where these
substitutions are actual field homomorphisms.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K]

abbrev Choice := Bool × Bool

def flip (c : Choice) (x : K) : K :=
  match c with
  | (false, false) => x
  | (true, false) => -x
  | (false, true) => x⁻¹
  | (true, true) => -x⁻¹

theorem flip_folded (c : Choice) (x : K) : folded (flip c x) = folded x := by
  rcases c with ⟨s, t⟩
  cases s <;> cases t <;> simp [flip, folded, add_comm]

theorem flip_sum (c : Choice) {x : K} (hx : x ≠ 0) :
    (flip c x + (flip c x)⁻¹) ^ 2 = (x + x⁻¹) ^ 2 := by
  have he : flip c x ≠ 0 := by
    rcases c with ⟨s, t⟩
    cases s <;> cases t <;> simp [flip, hx]
  rw [folded_add_two he, flip_folded, folded_add_two hx]

private theorem flip_derivative (c : Choice) {x : K} (hx : x ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∀ D : Tangent K, D (flip c x) = a * D x := by
  rcases c with ⟨s, t⟩
  cases s <;> cases t
  · exact ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩
  · refine ⟨-x⁻¹ ^ 2, by simp [hx], fun D => ?_⟩
    rw [flip, D.leibniz_inv, smul_eq_mul]
  · refine ⟨-1, by simp, fun D => ?_⟩
    simp [flip]
  · refine ⟨x⁻¹ ^ 2, by simp [hx], fun D => ?_⟩
    simp [flip, D.leibniz_inv]

theorem flip_injective [CharZero K] {x : K} (hx : x ≠ 0) (hn : x ^ 4 ≠ 1) :
    Function.Injective (fun c => flip c x) := by
  have h : x⁻¹ ≠ x := by
    intro e
    have he : x ^ 2 = 1 := by
      rw [sq]
      conv_lhs => lhs; rw [← e]
      exact inv_mul_cancel₀ hx
    apply hn
    rw [show 4 = 2 * 2 by decide, pow_mul, he, one_pow]
  have h' : -x⁻¹ ≠ x := by
    intro e
    have he : x ^ 2 = -1 := by
      rw [sq]
      conv_lhs => lhs; rw [← e]
      rw [neg_mul, inv_mul_cancel₀ hx]
    apply hn
    rw [show 4 = 2 * 2 by decide, pow_mul, he]
    simp
  have he : x⁻¹ ≠ -x := fun e => h' (by rw [e, neg_neg])
  have h₁ := neg_ne_self.mpr hx
  have h₂ := neg_ne_self.mpr (inv_ne_zero hx)
  rintro ⟨(_|_), (_|_)⟩ ⟨(_|_), (_|_)⟩ <;>
    simp [flip, h₁, h₂, h₁.symm, h₂.symm, h, h.symm, h', h'.symm, he, he.symm]

namespace Base

variable (K : Type*) [Field K] [CharZero K]

def sheets (a b : Choice) :
    PairMap (ground : K →+* Base K) (flip a first) (flip b second) :=
  .ofIndependent (by
    obtain ⟨_, h₁, e⟩ := flip_derivative a (independent (K := K)).ne_zero
    obtain ⟨_, h₂, f⟩ := flip_derivative b (independent (K := K)).swap.ne_zero
    exact independent.chain h₁ h₂ e f)

theorem sheets_injective :
    Function.Injective (fun c : Choice × Choice => (sheets K c.1 c.2).hom) := by
  intro c d he
  have hx := DFunLike.congr_fun he first
  have hy := DFunLike.congr_fun he second
  simp only [PairMap.first] at hx
  simp only [PairMap.second] at hy
  have h := independent (K := K)
  exact Prod.ext (flip_injective h.ne_zero h.fourth_ne hx)
    (flip_injective h.swap.ne_zero h.swap.fourth_ne hy)

theorem sheets_fixed (c : Choice × Choice) (u : Base K) :
    (sheets K c.1 c.2).hom ((folding K).hom u) = (folding K).hom u := by
  apply (folding K).fixes
  · exact (sheets K c.1 c.2).constants
  · rw [folded_map, PairMap.second, flip_folded]
  · rw [map_pow, map_add, map_inv₀, PairMap.first]
    exact flip_sum _ independent.ne_zero

end Base


end TruthMines.BiquadraticDicksonK3

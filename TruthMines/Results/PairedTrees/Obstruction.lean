module

public import TruthMines.Results.PairedTrees.Completion
public import TruthMines.Results.PairedTrees.Divergence

/-! Obstruction to characteristic-zero cancellation by simultaneous components.

For every pair of nonzero complex vertex weightings there is an allowed
finite tree whose total is nonzero. The matching may distinguish arbitrary
finite port states. The proof does not require the cancellation to be
described by local edge weights. See Section 8 of arXiv:2611.04599 and
Question 10.1 of arXiv:2612.02155 for the group-ring motivation. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable {B : Type} {S : T → Type} [Fintype B] [∀ t, Fintype (S t)]
variable (a : Model A P) (b : Model B S)

/-- Change from counting weights to normalized incidence coordinates. -/
def scaled (C : Blocks P S ℂ) : Blocks P S ℂ :=
  fun s => Matrix.of fun i j => (a.width s.2 i : ℂ) * C s i j * b.width s.2 j

omit [Fintype T] in
theorem scaled_along (C : Blocks P S ℂ) (s : Letter T) (x : A) (y : B) :
    (a.incidence s * scaled a b C s * (b.incidence s)ᴴ) x y =
      (a.mass x : ℂ) * along a b x y s C * b.mass y := by
  simp only [Matrix.mul_apply, scaled, Model.incidence, Matrix.of_apply,
    conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, along,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hi := congrArg Complex.ofReal (a.weighted s x i)
  have hj := congrArg Complex.ofReal (b.weighted s y j)
  rw [Complex.ofReal_mul] at hi hj
  rw [show (a.entry s x i : ℂ) * (a.width s.2 i * C s i j * b.width s.2 j) *
      b.entry s y j = (a.entry s x i : ℂ) * a.width s.2 i * C s i j *
      ((b.entry s y j : ℂ) * b.width s.2 j) by ac_rfl, hi, hj]
  by_cases hx : a.sees x s i <;> by_cases hy : b.sees y s j <;> simp [hx, hy, mul_assoc]

omit [Fintype T] [∀ t, Fintype (P t)] [∀ t, Fintype (S t)] in
theorem scaled_reverse (C : Blocks P S ℂ) (hc : ∀ t, C (true, t) = -C (false, t)) (t : T) :
    scaled a b C (true, t) = -scaled a b C (false, t) := by
  ext i j
  simp [scaled, hc]

theorem no_flow (ha : Decay a.incidence) (hb : Decay b.incidence)
    (α : A → ℂ) (β : B → ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (C : Blocks P S ℂ) (hc : ∀ t, C (true, t) = -C (false, t))
    (he : ∀ x y, α x * β y = -∑ s, along a b x y s C) : False := by
  let L : A → ℂ := fun x => -(a.mass x : ℂ) * α x
  let R : B → ℂ := fun y => β y * b.mass y
  let D := scaled a b C
  have hd : ∀ t, D (true, t) = -D (false, t) := scaled_reverse a b C hc
  have hm : ∑ s, a.incidence s * D s * (b.incidence s)ᴴ = Matrix.vecMulVec L R := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [D, scaled_along, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.vecMulVec_apply, L, R]
    rw [← neg_eq_iff_eq_neg.mpr (he x y)]
    simp only [mul_neg, neg_mul, mul_assoc]
  have hn : ∃ t, D (false, t) ≠ 0 := by
    by_contra! hzero
    have hz : ∀ s, D s = 0 := by
      rintro ⟨(_ | _), t⟩
      · exact hzero t
      · rw [hd, hzero, neg_zero]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hα
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hβ
    have hxy := congrArg (fun M => M x y) hm
    simp only [Pi.zero_apply] at hx hy
    simp [hz, L, R, Matrix.vecMulVec_apply, hx, hy, (a.pos x).ne', (b.pos y).ne'] at hxy
  have hlow := rank_divergence (ha.energy a.isometry) (hb.energy b.isometry) D hd hn
  rw [hm] at hlow
  exact (by decide : ¬ 2 ≤ 1) (hlow.trans (rank_vecMulVec_le L R))

end TruthMines.Results.PairedTrees

module

public import TruthMines.Results.CrossPolytopePacking.Rank

/-!
# Positive semidefinite tests on a finite set

A polynomial test on a projection can be used for the full kernel. The unused
directions contribute a positive semidefinite summand. Distinct orthogonal
projections can therefore be tested simultaneously, multiplying their rank
costs and adding their contributions to the inner product.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {α ι : Type} {D E : ℕ} {a b : ℝ} {f g : α → α → ℝ}

def Positive (f : α → α → ℝ) : Prop := (Matrix.of f).PosSemidef

namespace Positive

lemma congr (h : Positive f) (hfg : ∀ x y, f x y = g x y) : Positive g := by
  rwa [← show f = g from funext fun x => funext (hfg x)]

lemma add (hf : Positive f) (hg : Positive g) :
    Positive (fun x y => f x y + g x y) :=
  Matrix.PosSemidef.add hf hg

lemma mul (hf : Positive f) (hg : Positive g) :
    Positive (fun x y => f x y * g x y) :=
  Matrix.PosSemidef.hadamard hf hg

lemma scale (hf : Positive f) (ha : 0 ≤ a) : Positive (fun x y => a * f x y) :=
  Matrix.PosSemidef.smul hf ha

lemma zero : Positive (fun _ _ : α => 0) := Matrix.PosSemidef.zero

lemma sum {β : Type} (s : Finset β) (u : β → α → α → ℝ)
    (hu : ∀ i ∈ s, Positive (u i)) : Positive (fun x y => ∑ i ∈ s, u i x y) := by
  have h := Matrix.posSemidef_sum (x := fun i => Matrix.of (u i)) s hu
  unfold Positive
  convert h using 1
  ext i j
  simp [Matrix.sum_apply]

lemma gram [Fintype ι] [Fintype α] (v : α → ι → ℝ) :
    Positive (fun x y => inner (v x) (v y)) := by
  let A := Matrix.of (fun i x => v x i)
  have e : Matrix.of (fun x y => inner (v x) (v y)) = Aᴴ * A := by
    ext x y
    simp [A, inner, Matrix.mul_apply]
  unfold Positive
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma zonal [Fintype ι] [Fintype α] (v : α → ι → ℝ) (hn : 5 ≤ Fintype.card ι) (k : ℕ) :
    Positive (fun x y => (TruthMines.Results.CrossPolytopePacking.zonal ι k).val (v x) (v y)) := by
  obtain ⟨I, hi, φ, _, h⟩ := zonal_gram hn k
  exact (gram (fun x j => φ j (v x))).congr fun x y => (h _ _).symm

lemma sum_nonneg [Fintype α] (hf : Positive f) : 0 ≤ ∑ x, ∑ y, f x y := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hf).2 (fun _ => 1)
  simpa [dotProduct, mulVec] using h

end Positive

/-- A rank cost for forcing a large off-diagonal entry. -/
def Test (f : α → α → ℝ) (a : ℝ) (D : ℕ) : Prop :=
  ∃ (g : α → α → ℝ) (d : ℝ), Positive g ∧ Factors g D ∧ 0 < d ∧
    (∀ x, g x x = d) ∧ Positive (fun x y => (f x y - a) * g x y)

namespace Test

lemma add (hf : Test f a D) (hg : Test g b E) :
    Test (fun x y => f x y + g x y) (a + b) (D * E) := by
  obtain ⟨u, d, hu, hr, hd, he, hj⟩ := hf
  obtain ⟨v, e, hv, hs, hε, hl, hk⟩ := hg
  refine ⟨_, d * e, hu.mul hv, hr.mul hs, mul_pos hd hε, ?_, ?_⟩
  · intro x
    simp only [he, hl]
  · exact ((hj.mul hv).add (hu.mul hk)).congr fun x y => by ring

lemma scale (hf : Test f a D) (hb : 0 ≤ b) :
    Test (fun x y => b * f x y) (b * a) D := by
  obtain ⟨u, d, hu, hr, hd, he, hj⟩ := hf
  exact ⟨u, d, hu, hr, hd, he, (hj.scale hb).congr fun x y => by ring⟩

lemma extend (hf : Test f a D) (hg : Positive (fun x y => g x y - f x y)) :
    Test g a D := by
  obtain ⟨u, d, hu, hr, hd, he, hj⟩ := hf
  exact ⟨u, d, hu, hr, hd, he, (hj.add (hg.mul hu)).congr fun x y => by ring⟩

lemma weaken (hf : Test f a D) (hb : b ≤ a) : Test f b D := by
  obtain ⟨u, d, hu, hr, hd, he, hj⟩ := hf
  exact ⟨u, d, hu, hr, hd, he,
    (hj.add (hu.scale (sub_nonneg.mpr hb))).congr fun x y => by ring⟩

/-- Positive semidefiniteness makes the full weighted sum nonnegative.
Only the diagonal can pay for a uniform deficit away from the diagonal. -/
lemma bound [Fintype α] {δ B : ℝ} (hf : Test f a D) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hd : ∀ x, f x x ≤ B + a - δ)
    (ho : ∀ x y, x ≠ y → f x y ≤ a - δ) :
    δ * Fintype.card α ≤ B * D := by
  obtain ⟨u, d, hu, hr, he, hh, hj⟩ := hf
  have hq : δ * (∑ x, ∑ y, (u x y)^2) ≤ (Fintype.card α : ℝ) * (B * d^2) := by
    have h := (hj.mul hu).sum_nonneg
    refine le_trans (le_add_of_nonneg_right h) ?_
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ ≤ ∑ y, if x = y then B * d^2 else 0 := by
        refine sum_le_sum fun y _ => ?_
        split
        · rename_i hxy
          subst y
          rw [hh]
          nlinarith only [mul_le_mul_of_nonneg_right (hd x) (sq_nonneg d)]
        · rename_i hxy
          nlinarith only [mul_le_mul_of_nonneg_right (ho x y hxy) (sq_nonneg (u x y))]
      _ = _ := by simp
  have ht : (Matrix.of u).trace = (Fintype.card α : ℝ) * d := by
    simp [Matrix.trace, Matrix.diag, hh]
  have hw : ((Fintype.card α : ℝ) * d)^2 ≤ D * ∑ x, ∑ y, (u x y)^2 := by
    rw [← ht]
    exact (trace_sq_le (Matrix.PosSemidef.isHermitian hu)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr.rank_le) (by positivity))
  by_cases hn : Fintype.card α = 0
  · simp only [hn, Nat.cast_zero, mul_zero]
    positivity
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Fintype.card α * d^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hw hδ.le,
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) D)]

end Test
end TruthMines.Results.CrossPolytopePacking

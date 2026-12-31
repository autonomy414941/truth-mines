module

public import TruthMines.Results.RationalTwists.Independence

/-!
# Consequences of two dependencies

First we descend from the cover values to the two affine coordinates
of a second representative divided by the first denominator. Next we
show that two points on a plane curve separated by a rational vector
times a transcendental parameter have algebraic intercept.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open IntermediateField

variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] [Algebra E K]
  {x y t b w : K} {F : ℤ[X]} (f : Pullback F)

lemma alg_eval (p : ℚ[X]) (hx : IsAlgebraic E x) : IsAlgebraic E (aeval x p) := by
  rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ E K).symm p]
  by_contra ht
  exact (transcendental_aeval_iff.mp ht).1 hx

def pull (x : K) := aeval x (ratPoly f.P) / (f.D : K)

lemma alg_pull : IsAlgebraic E (pull f x) ↔ IsAlgebraic E x := by
  have hd : (f.D : K) ≠ 0 := by exact_mod_cast f.d_ne
  have hd' : IsAlgebraic E (f.D : K) := by simpa using alg_rat (E := E) (K := K) (f.D : ℚ)
  constructor
  · intro h
    have hh := h.mul hd'
    rw [pull,div_mul_cancel₀ _ hd,aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ E K).symm] at hh
    let Q := (ratPoly f.P).map (algebraMap ℚ E)
    have hq : Q.natDegree ≠ 0 := by
      unfold Q
      rw [natDegree_map,ratPoly_degree]
      exact f.positive.ne'
    exact IsAlgebraic.of_aeval Q hq (mem_nonZeroDivisors_of_ne_zero
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hq)))) hh
  · exact fun h => alg_div (alg_eval _ h) hd'

lemma alg_second (hx : Transcendental ℚ x)
    (hc : ¬IndependentPair (pull f x) (pull f t)) :
    IsAlgebraic ℚ⟮x⟯ t := by
  have h₁ : Transcendental ℚ (pull f x) := fun h => hx ((alg_pull f).mp h)
  exact (alg_pull f).mp (alg_step ((alg_pull f).mpr (alg_self x)) (over_first h₁ hc))

theorem alg_coordinates {n : ℕ} (hn : 0 < n) (hx : Transcendental ℚ x)
    (hc : ¬IndependentPair (pull f x) (pull f t)) (r : ℚ)
    (he : w^n = (r : K) * aeval x (ratPoly F) / aeval t (ratPoly F)) :
    IsAlgebraic ℚ⟮x⟯ (t*w) ∧ IsAlgebraic ℚ⟮x⟯ w := by
  have ht := alg_second f hx hc
  suffices hh : IsAlgebraic ℚ⟮x⟯ w from ⟨ht.mul hh,hh⟩
  apply IsAlgebraic.of_pow hn
  rw [he]
  exact alg_div ((alg_rat r).mul (alg_eval _ (alg_self x))) (alg_eval _ ht)

theorem shift_constant (h s : ℚ) (hh : h ≠ 0) (hb : b ≠ 0)
    (hi : IndependentPair x b) (h₁ : ¬IndependentPair x y)
    (h₂ : ¬IndependentPair (x + (h : K)/b) (y + s*((h : K)/b))) :
    IsAlgebraic ℚ (y - s*x) := by
  obtain ⟨hx,ht⟩ := pair_iff.mp hi
  let z := x + (h : K)/b
  have hz : Transcendental ℚ⟮x⟯ z := by
    intro he
    have hv := alg_div (alg_rat h) (he.sub (alg_self x))
    have hh' : (h : K) ≠ 0 := by exact_mod_cast hh
    rw [show (h : K) / (z-x) = b by unfold z; rw [add_sub_cancel_left]; field_simp] at hv
    exact ht hv
  have hz' := hz.of_tower_top ℚ
  have h₃ : IsAlgebraic ℚ⟮z⟯ (y - s*x) := by
    rw [show y - s*x = (y + s*((h : K)/b)) - s*z by unfold z; ring]
    exact (over_first hz' h₂).sub ((alg_rat s).mul (alg_self z))
  have h₄ : IsAlgebraic ℚ⟮x⟯ (y - s*x) :=
    (over_first hx h₁).sub ((alg_rat s).mul (alg_self x))
  by_contra he
  have h₅ : ¬IndependentPair (y - s*x) z :=
    fun hi => (pair_iff.mp (pair_swap.mp hi)).2 h₃
  exact hz (alg_step h₄ (over_first he h₅))

end RationalTwists

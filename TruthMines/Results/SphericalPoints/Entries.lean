module

public import TruthMines.Results.SphericalPoints.Campana

/-!
# Comparing heights and primitive conditions
-/

@[expose] public section

open TruthMines.Core.NumberTheory.ABC.Effective
open TruthMines.Core.NumberTheory.Campana (Form)

noncomputable section

namespace SphericalPoints

variable (s : Signature) (f : Form) {x : Slot → ℤ} {B : ℝ}

lemma admissible_iff (hx : ∀ i, 0 < x i) :
    Admissible (encode s f x) ↔
      Primitive s (eqn f) x ∧ Relation s (eqn f).A x := by
  have hpos (i) : 0 < (x i).toNat := by have := hx i; omega
  have ha := Nat.mul_pos f.ha (pow_pos (hpos .a) (s.p .a))
  have hb := Nat.mul_pos f.hb (pow_pos (hpos .b) (s.p .b))
  simp only [Admissible,encode,ha,hb,true_and,← Nat.isCoprime_iff_coprime,
    Primitive,summand,Relation,eqn,vec,Int.natCast_mul,Int.natCast_pow,
    Int.toNat_of_nonneg (hx _).le,neg_mul,add_neg_eq_zero]
  rw [and_comm, ← Int.natCast_inj]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.toNat_of_nonneg (hx _).le]

lemma value_real {a : ℕ} {u : ℤ} (hu : 0 < u) (n : ℕ) :
    |((a:ℤ):ℝ)| * |(u:ℝ)|^n = (↑(a * u.toNat^n):ℝ) := by
  have hv : (u.toNat:ℝ) = u := by exact_mod_cast Int.toNat_of_nonneg hu.le
  rw [Int.cast_natCast,Nat.abs_cast,abs_of_pos (Int.cast_pos.mpr hu),Nat.cast_mul,
    Nat.cast_pow,hv]

lemma encoded_height (hx : ∀ i, 0 < x i) (ht : Admissible (encode s f x)) :
    height s (eqn f) (realVec x) = ((encode s f x).2.2:ℝ) := by
  have ha : term s (eqn f) (realVec x) .a = ((encode s f x).1:ℝ) :=
    value_real (hx _) _
  have hb : term s (eqn f) (realVec x) .b = ((encode s f x).2.1:ℝ) :=
    value_real (hx _) _
  have hc : term s (eqn f) (realVec x) .c = ((encode s f x).2.2:ℝ) := by
    simp only [term, Equation.real,eqn,vec,Int.cast_neg,abs_neg]
    exact value_real (hx _) _
  refine le_antisymm (height_le.mpr fun i => ?_) (hc.ge.trans (term_le _ _ _ _))
  cases i
  · rw [ha]
    exact_mod_cast (Nat.le_add_right _ _).trans_eq ht.2.2.1
  · rw [hb]
    exact_mod_cast (Nat.le_add_left _ _).trans_eq ht.2.2.1
  · exact hc.le

lemma solution_iff (hx : ∀ i, 0 < x i) :
    Solution s (eqn f) B x ↔ Admissible (encode s f x) ∧ ((encode s f x).2.2:ℝ) ≤ B := by
  constructor
  · intro h
    have ht := (admissible_iff s f hx).mpr ⟨h.primitive,h.relation⟩
    exact ⟨ht,(encoded_height s f hx ht).ge.trans h.bound⟩
  · rintro ⟨ht,hB⟩
    obtain ⟨hp,he⟩ := (admissible_iff s f hx).mp ht
    exact ⟨hx,hp,he,(encoded_height s f hx ht).le.trans hB⟩

end SphericalPoints

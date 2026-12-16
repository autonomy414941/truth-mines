import TruthMines.ExponentialRank.Budget
import TruthMines.ExponentialRank.Interpolation
import Mathlib.Data.Fintype.Pi

/-! A universal finite collection of words of ground-field linear
functionals. A test word is independent of the expression being tested. -/

namespace TruthMines.ExponentialRank
open Finset MvPolynomial
noncomputable section

variable {F S : Type} [Field F] {n : ℕ}

def Detect (s : Finset S) (W : Finset (S → Vec F n)) : Prop :=
  ∀ {J : Type} [Fintype J] (t : J → F) (x : J → S → Vec F n),
    (∀ w ∈ W, (∑ j, t j * ∏ i ∈ s, scalar (x j i) (w i)) = 0) →
      expression s t x = 0

variable [DecidableEq S]

def combine (u : Finset S) (c : Vec F n) (w : S → Vec F n) : S → Vec F n :=
  fun i => if i ∈ u then w i else c

private theorem combine_eq {u s : Finset S} (hu : u ⊆ s) (c : Vec F n)
    (w : S → Vec F n) {J : Type} [Fintype J] (t : J → F) (x : J → S → Vec F n) :
    (∑ j, freeze s t x u c j * ∏ i ∈ u, scalar (x j i) (w i)) =
      ∑ j, t j * ∏ i ∈ s, scalar (x j i) (combine u c w i) := by
  apply sum_congr rfl
  intro j _
  rw [← prod_sdiff hu, freeze, mul_assoc]
  congr 1
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun i hi => by simp [combine, (mem_sdiff.mp hi).2]
  · exact prod_congr rfl fun i hi => by simp [combine, hi]

theorem words (F : Type) [Field F] [Fintype F] {c : ℝ} (hc : Budget (Fintype.card F) c)
    (n h : ℕ) (s : Finset S) (hs : #s < 2 ^ h) :
    ∃ W : Finset (S → Vec F n), Detect s W ∧
      (#W : ℝ) ≤ ((Fintype.card F : ℝ) ^ n) ^ h * c ^ #s := by
  classical
  have hpos : 0 ≤ c := le_trans zero_le_one hc.one
  induction h generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by simpa using hs)
    subst s
    refine ⟨{0}, ?_, by simp⟩
    intro J _ t x hx
    have hh := hx 0 (mem_singleton_self _)
    simp only [prod_empty, mul_one] at hh
    simpa [expression] using congrArg (C (σ := Fin n)) hh
  | succ h ih =>
    rw [pow_succ] at hs
    have sub : ∀ u : Finset S, ∃ W : Finset (S → Vec F n),
        (Fintype.card F * #u ≤ #s → Detect u W) ∧
          (#W : ℝ) ≤ ((Fintype.card F : ℝ) ^ n) ^ h * c ^ #u ∧
          (#s < Fintype.card F * #u → #W = 0) := by
      intro u
      by_cases hu : Fintype.card F * #u ≤ #s
      · have hb := (Nat.mul_le_mul_right #u (show 2 ≤ Fintype.card F from
          Fintype.one_lt_card)).trans hu
        obtain ⟨W,hw,hc⟩ := ih u (by omega)
        exact ⟨W,fun _ => hw,hc,fun h => False.elim (not_lt.mpr hu h)⟩
      · exact ⟨∅, by simp [hu], by simp; positivity⟩
    choose W hw hb hz using sub
    let V := fun c : Vec F n => s.powerset.biUnion fun u => (W u).image (combine u c)
    refine ⟨univ.biUnion V, ?_, ?_⟩
    · intro J _ t x hx
      apply interpolate_expression
      intro u hu hb c
      apply hw u hb
      intro w hmem
      rw [combine_eq hu]
      exact hx _ (mem_biUnion.mpr ⟨c,mem_univ _,mem_biUnion.mpr
        ⟨u,mem_powerset.mpr hu,mem_image_of_mem _ hmem⟩⟩)
    · have hV : ∀ v, (#(V v) : ℝ) ≤ ((Fintype.card F : ℝ)^n)^h * c^#s := by
        intro v
        refine le_trans ?_ (hc.sum_bound s (fun u => (#(W u) : ℝ)) (by positivity)
          hb (fun u h => by rw [hz u h, Nat.cast_zero]))
        norm_cast
        exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
      have hh : (#(univ.biUnion V) : ℝ) ≤ ∑ v, (#(V v) : ℝ) := by
        exact_mod_cast card_biUnion_le (s := univ) (t := V)
      refine hh.trans ((sum_le_sum (fun v _ => hV v)).trans (le_of_eq ?_))
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        pow_succ]
      ring

end
end TruthMines.ExponentialRank

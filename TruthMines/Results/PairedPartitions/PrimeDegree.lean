module

public import TruthMines.Results.PairedPartitions.Obstruction
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {K : Type} [Field K] [Algebra P K] [Fintype K]

open Polynomial

omit [Algebra P K] in
lemma cardinal_le {a b : ℕ} (h : b < a) (hall : ∀ v : K, v^a = v^b) :
    Fintype.card K ≤ a := by
  let p : K[X] := X^a - X^b
  have hd : p.natDegree = a := by
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow, natDegree_X_pow]
  have hp : p ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    omega
  have hs : univ ⊆ p.roots.toFinset := by
    intro z _
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    simp [p, hall]
  simpa only [card_univ, hd] using
    (card_le_card hs).trans (p.roots.toFinset_card_le.trans (card_roots' p))

lemma extension_card (h : Nat.Prime (Module.finrank P K)) : 25 ≤ Fintype.card K := by
  rw [Module.card_eq_pow_finrank (K := P), ZMod.card]
  exact Nat.pow_le_pow_right (by decide : 0 < 5) h.two_le

omit [Fintype K] in
lemma from_base {v : K} (h : v ∈ (⊥ : Subalgebra P K)) : v^5 = v := by
  obtain ⟨a,rfl⟩ := Algebra.mem_bot.mp h
  rw [← map_pow, ZMod.pow_card]

omit [Fintype K] in
lemma generator {x : K} (hp : Nat.Prime (Module.finrank P K))
    (hx : x ∉ (⊥ : Subalgebra P K)) : Algebra.adjoin P ({x} : Set K) = ⊤ := by
  rcases (Subalgebra.isSimpleOrder_of_finrank_prime P K hp).eq_bot_or_eq_top
      (Algebra.adjoin P ({x} : Set K)) with hb|ht
  · exact (hx (hb ▸ Algebra.subset_adjoin (Set.mem_singleton x))).elim
  · exact ht

omit [Fintype K] in
lemma cube_base {v : K} (h : v^3 ∈ (⊥ : Subalgebra P K)) : v^15 = v^3 := by
  rw [show (15:ℕ) = 3*5 from rfl, pow_mul, from_base h]

/-- If a non-base element has cube in the base, it is fixed by the
second Frobenius. At prime rank this forces order at most twenty-five. -/
lemma no_extra {v : K} (hp : Nat.Prime (Module.finrank P K)) (hk : 25 < Fintype.card K)
    (hv : v ∉ (⊥ : Subalgebra P K)) : v^3 ∉ (⊥ : Subalgebra P K) := by
  intro hb
  have he := cube_base hb
  have hn : v ≠ 0 := fun h => hv (h ▸ (⊥ : Subalgebra P K).zero_mem)
  have hh : v^25 = v := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    calc
      v^25 * v^2 = v^15 * v^12 := by ring
      _ = v^3 * v^12 := by rw [he]
      _ = v^15 := by ring
      _ = v * v^2 := by rw [he]; ring
  let _ : CharP K 5 := CharP.of_ringHom_of_ne_zero (algebraMap P K) 5 (by decide)
  have ha (z : K) (hz : z ∈ Algebra.adjoin P ({v} : Set K)) : z^25 = z := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact (show x = v from hx).symm ▸ hh
    | algebraMap c =>
      have hi := from_base (K := K) ((⊥ : Subalgebra P K).algebraMap_mem c)
      rw [show (25:ℕ) = 5*5 from rfl, pow_mul, hi, hi]
    | add a b _ _ i j => exact (add_pow_char_pow a b 5 2).trans (congrArg₂ (·+·) i j)
    | mul a b _ _ i j => rw [mul_pow, i, j]
  apply hk.not_ge
  exact cardinal_le (b:=1) (by decide : 1 < 25)
    fun z => (ha z (by rw [generator hp hv]; trivial)).trans (pow_one z).symm


lemma choice_of_slope (hp : Nat.Prime (Module.finrank P K)) :
    ∃ v : K, v^3 ∉ (⊥ : Subalgebra P K) := by
  by_contra! h
  have : Fintype.card K ≤ 15 :=
    cardinal_le (b := 3) (by decide : 3 < 15) (fun z => cube_base (h z))
  exact (show ¬ 25 ≤ 15 by decide) ((extension_card hp).trans this)

lemma incompatible (hp : Nat.Prime (Module.finrank P K)) {l r : K}
    (hg : gap l r) : r-l ∉ (⊥ : Subalgebra P K) := by
  intro hb
  have hz : (⊤ : Subalgebra P K) ≤ ⊥ := by
    rw [← hg.field, Algebra.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr ((⊥ : Subalgebra P K).pow_mem hb 3)
  obtain ⟨z, h⟩ := choice_of_slope hp
  exact h (hz (by trivial))

lemma makes_gap (hp : Nat.Prime (Module.finrank P K)) {l r : K}
    (h : (r-l)^3 ∉ (⊥ : Subalgebra P K)) : gap l r := by
  apply positive_gap _ (generator hp h)
  intro he
  apply h
  simp [he]

/-- In the quadratic case choose a line whose direction has non-base cube.
Such a line exists by the degree-fifteen test. -/
lemma line (hp : Nat.Prime (Module.finrank P K)) :
    ∃ T : Finset K, #T = 5 ∧ compatible T := by
  obtain ⟨z,hz⟩ := choice_of_slope hp
  have hn : z ≠ 0 := by intro h; apply hz; simp [h]
  let u := fun a : P => algebraMap P K a * z
  have hi : Function.Injective u :=
    fun _ _ he => (algebraMap P K).injective (mul_right_cancel₀ hn he)
  refine ⟨univ.image u, ?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_univ, ZMod.card]
  intro l hl r hr he
  obtain ⟨a,_,rfl⟩ := mem_image.mp hl
  obtain ⟨b,_,rfl⟩ := mem_image.mp hr
  have h : b - a ≠ 0 := sub_ne_zero.mpr fun e => he (congrArg u e.symm)
  apply makes_gap hp
  intro hb
  apply hz
  have hm := (⊥ : Subalgebra P K).mul_mem
    ((⊥ : Subalgebra P K).algebraMap_mem ((b - a)^3)⁻¹) hb
  unfold u at hm
  rw [← sub_mul, ← map_sub, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ h), map_one, one_mul] at hm
  exact hm

end TruthMines.Results.PairedPartitions

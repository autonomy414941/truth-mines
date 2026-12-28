module

public import TruthMines.Core.NumberTheory.PowerFree.PeriodicCRT
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Counting the possible classes of a squarefree divisor

We either control the content by one fixed coefficient, or pass to
the primitive part when counting squarefree values along a fibre.
In both cases the primes of bad reduction are allowed.
-/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
noncomputable section
namespace SquarefreeBoxes

def BoundedRoots (F : ℤ[X]) (B : ℕ) : Prop :=
  F.natDegree ≤ B ∧ ∀ p : ℕ, p.Prime → C (p : ℤ) ∣ F → p ≤ B

theorem rho_prime {F : ℤ[X]} {B p : ℕ} (hp : p.Prime) (ha : BoundedRoots F B) :
    rho F p ≤ (B : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := F.map (Int.castRingHom (ZMod p))
  rw [rho_eq_card, Nat.cast_le]
  by_cases hn : f = 0
  · apply (card_filter_le _ _).trans ((card_range p).le.trans (ha.2 p hp ?_))
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro a
    have hh := congrArg (fun w : (ZMod p)[X] => w.coeff a) hn
    simp only [f, coeff_map, Int.coe_castRingHom, coeff_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    exact hh
  refine le_trans (b := #f.roots.toFinset) ?_ ?_
  · apply card_le_card_of_injOn (fun i : ℕ => (i : ZMod p))
    · intro i hi
      change (i : ZMod p) ∈ f.roots.toFinset
      rw [Multiset.mem_toFinset, mem_roots hn]
      exact (certifies F p i).mp (mem_filter.mp hi).2
    · intro i hi j hj he
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      change (i : ZMod p) = (j : ZMod p) at he
      rw [← ZMod.val_natCast_of_lt hi', ← ZMod.val_natCast_of_lt hj', he]
  exact (Multiset.toFinset_card_le _).trans (f.card_roots'.trans
    (natDegree_map_le.trans ha.1))

lemma rho_product {F : ℤ[X]} {B : ℕ} (ha : BoundedRoots F B)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    rho F (∏ p ∈ s, p) ≤ (B : ℝ) ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp [rho_eq_card]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hp (ht q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hn, rho_mul F hp.pos (prod_pos (fun q hq => (ht q hq).pos)) hc,
      card_insert_of_notMem hn, pow_succ']
    exact mul_le_mul (rho_prime hp ha) (ih ht) (rho_nonneg _ _) (by positivity)

theorem rho_bound {F : ℤ[X]} {B b : ℕ} (ha : BoundedRoots F B) (hb : Squarefree b) :
    rho F b ≤ (B : ℝ) ^ #b.primeFactors := by
  have h := rho_product ha b.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rwa [Nat.prod_primeFactors_of_squarefree hb] at h

/-- A polynomial that detects square divisibility by an ordinary congruence. -/
def Reduction (f : ℤ[X]) (B : ℕ) : Prop :=
  ∃ r : ℤ[X], BoundedRoots r B ∧
    ∀ (b n : ℕ), (b : ℤ)^2 ∣ f.eval (n : ℤ) → b ∣ value r n

lemma reduce_coefficient {f : ℤ[X]} {i B : ℕ} (ha : f.coeff i ≠ 0)
    (hd : f.natDegree ≤ B) (hb : (f.coeff i).natAbs ≤ B) : Reduction f B := by
  refine ⟨f,⟨hd,?_⟩,fun b n h => Int.natCast_dvd.mp
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)⟩
  intro p _ h
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
    (Int.natCast_dvd.mp ((C_dvd_iff_dvd_coeff ..).mp h i))).trans hb

lemma cancel_square {b u v : ℤ} (hu : Squarefree u) (h : b^2 ∣ u*v) : b ∣ v := by
  obtain ⟨t,ht⟩ := h
  have hd : u ∣ (b*t)^2 := ⟨v*t, by rw [← mul_assoc, ht]; ring⟩
  obtain ⟨r,hr⟩ := hu.isRadical _ _ hd
  refine ⟨r,mul_left_cancel₀ hu.ne_zero ?_⟩
  rw [ht, sq, mul_assoc, hr]
  ring

lemma reduce_primitive {f : ℤ[X]} {B : ℕ} (hu : Squarefree f.content)
    (hd : f.natDegree ≤ B) : Reduction f B := by
  refine ⟨f.primPart,⟨f.natDegree_primPart.le.trans hd,?_⟩,?_⟩
  · intro p hp h
    have hh := (dvd_content_iff_C_dvd.mpr h)
    rw [content_primPart, Int.natCast_dvd, Int.natAbs_one] at hh
    exact (hp.not_dvd_one hh).elim
  · intro b n h
    rw [f.eq_C_content_mul_primPart, eval_mul, eval_C] at h
    exact Int.natCast_dvd.mp (cancel_square hu h)

end SquarefreeBoxes

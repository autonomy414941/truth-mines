import TruthMines.CirculantBases.Averaging
import Mathlib.Data.Finset.Powerset

/-!
# Small restricted additive bases

The labels have distinct *indices* in each representation. We use one sign
for directed circulants and both signs for undirected circulants. The base
modulus is odd so that changing a sign gives a unit difference.
-/

open Finset

namespace CirculantBases

variable {b t m w : ℕ}

def sign (i : Fin b) : ℤ := if i.val = 0 then 1 else -1

/-- All residues are signed sums of exactly k labels with distinct indices. -/
def Restricted (k b w : ℕ) {ι : Type} (a : ι → ZMod w) : Prop :=
  ∀ x : ZMod w, ∃ (e : Fin k ↪ ι) (s : Fin k → Fin b),
    ∑ i, (sign (s i) : ZMod w) * a (e i) = x

private abbrev Support (m t : ℕ) := {S : Finset (Fin m) // #S = t}

private abbrev Pattern (m t b : ℕ) := Support m t × (Fin t → Fin b)

private noncomputable def enumS (S : Support m t) : Fin t ↪ Fin m :=
  (equivFinOfCardEq S.property).symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma range_enum (S : Support m t) (j : Fin m) :
    j ∈ Set.range (enumS S) ↔ j ∈ S.val := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ((equivFinOfCardEq S.property).symm i).property
  · intro hj
    refine ⟨equivFinOfCardEq S.property ⟨j,hj⟩, ?_⟩
    simp [enumS]

private noncomputable def form (p : Pattern m t b) (x : Fin m → ZMod w) :=
  ∑ i, (sign (p.2 i) : ZMod w) * x (enumS p.1 i)

private def spike (w : ℕ) (j i : Fin m) : ZMod w := if j = i then 1 else 0

private lemma form_inside (p : Pattern m t b) (i : Fin t) :
    form p (spike w (enumS p.1 i)) = (sign (p.2 i) : ZMod w) := by
  simp [form, spike, (enumS p.1).injective.eq_iff]

private lemma form_outside (p : Pattern m t b) (j : Fin m) (hj : j ∉ p.1.val) :
    form p (spike w j) = 0 := by
  have hn : ∀ i, j ≠ enumS p.1 i := fun i h => hj ((range_enum _ _).mp ⟨i,h.symm⟩)
  simp [form, spike, hn]

private lemma diff_unit (p q : Pattern m t b) {j : Fin m}
    (hj : j ∈ p.1.val) (hk : j ∉ q.1.val) :
    IsUnit (form p (spike w j) - form q (spike w j)) := by
  obtain ⟨i, rfl⟩ := (range_enum _ _).mpr hj
  rw [form_outside q _ hk, sub_zero, form_inside]
  unfold sign
  split <;> simp

private lemma separate (hb : b ≤ 2) (hw : IsUnit (2 : ZMod w)) (p q : Pattern m t b)
    (hpq : p ≠ q) : ∃ y : Fin m → ZMod w, IsUnit (form p y - form q y) := by
  by_cases hs : p.1 = q.1
  · obtain ⟨s,u⟩ := p
    obtain ⟨s',v⟩ := q
    change s = s' at hs
    subst s'
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra! h
      exact hpq (Prod.ext rfl (funext h))
    refine ⟨spike w (enumS s i), ?_⟩
    rw [form_inside (s,u) i, form_inside (s,v) i]
    change IsUnit ((sign (u i) : ZMod w) - sign (v i))
    have hne := mt Fin.ext hi
    have hu := (u i).isLt
    have hv := (v i).isLt
    unfold sign
    split <;> split
    · omega
    · convert hw using 1
      push_cast
      ring
    · convert hw.neg using 1
      push_cast
      ring
    · omega
  · by_cases h : ∃ j, j ∈ p.1.val ∧ j ∉ q.1.val
    · obtain ⟨j, h₁, h₂⟩ := h
      exact ⟨spike w j, diff_unit p q h₁ h₂⟩
    · push Not at h
      exact False.elim (hs (Subtype.ext (eq_of_subset_of_card_le (fun j => h j)
        (le_of_eq (q.1.property.trans p.1.property.symm)))))

/-- Use t indices for a dense image and one additional index to choose
a translate. The two sets of indices are disjoint by construction. -/
theorem restricted_exists (hb : 1 ≤ b) (hb' : b ≤ 2) (ht : t ≤ m)
    (hw : w = 2 * (m.choose t * b ^ t) + 1)
    (r : ℕ) (hr : w * 5 ^ r < 6 ^ r) :
    ∃ a : Fin r ⊕ Fin m → ZMod w, Restricted (t+1) b w a := by
  classical
  have : NeZero w := ⟨by omega⟩
  have hc : Fintype.card (Pattern m t b) = m.choose t * b ^ t := by
    simp [Pattern, Support, Fintype.card_finset_len]
  have hn : 0 < Fintype.card (Pattern m t b) := by
    rw [hc]
    exact Nat.mul_pos (Nat.choose_pos ht) (pow_pos hb _)
  have hg : Fintype.card (ZMod w) = 2 * Fintype.card (Pattern m t b) + 1 := by
    rw [ZMod.card, hc, hw]
  have hu : IsUnit (2 : ZMod w) := by
    rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime, hw, Nat.coprime_mul_left_add_right]
    simp
  obtain ⟨x, hx⟩ := forms_image (form (m := m) (t := t) (b := b) (w := w)) hn hg
    (by
      intro p x y c
      simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
        mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring)
    (separate hb' hu)
  obtain ⟨u, h⟩ := translations _ univ hx r (by simpa [ZMod.card] using hr)
  refine ⟨Sum.elim u x, fun z => ?_⟩
  obtain ⟨j,hj⟩ := h z (mem_univ _)
  obtain ⟨p,_,hp⟩ := mem_image.mp hj
  let e (i : Fin t) : Fin r ⊕ Fin m := Sum.inr (enumS p.1 i)
  have he : Function.Injective (Fin.cons (Sum.inl j) e) := by
    rw [Fin.cons_injective_iff]
    exact ⟨by simp [Set.mem_range,e], Sum.inr_injective.comp (enumS p.1).injective⟩
  refine ⟨⟨_,he⟩, Fin.cons (⟨0,hb⟩ : Fin b) p.2, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ, e,
    Sum.elim_inl, Sum.elim_inr]
  change ((sign (⟨0,hb⟩ : Fin b) : ZMod w) * u j) + form p x = z
  rw [hp]
  simp [sign]

end CirculantBases

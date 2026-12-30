module

import Mathlib.Data.ZMod.QuotientRing
public import TruthMines.Results.CyclicTripleBasis.FillRows

/-! # Exact three-term coverage over each good mark -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

def Reaches {G : Type} [Add G] (A : Finset G) (z : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = z

lemma Reaches.mono {G : Type} [Add G] {A B : Finset G} {z : G} (h : Reaches A z)
    (hs : A ⊆ B) : Reaches B z := by
  obtain ⟨a, ha, b, hb, c, hc, he⟩ := h
  exact ⟨a, hs ha, b, hs hb, c, hs hc, he⟩

namespace Design

variable {V S : Type} {q L : ℕ} [Fintype V] [Fintype S] [NeZero q]
    {D : Design V S q}

def copies (q g L : ℕ) := g ^ q * (L+1) ^ dim q

abbrev Data (V S : Type) [Fintype S] (q L : ℕ) := V × Fin (L+1) × Vars S q L

lemma card_data : Fintype.card (Data V S q L) =
    Fintype.card V * copies q (Fintype.card S) L := by
  unfold Data Vars
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ZMod.card]
  unfold copies width dim
  rw [mul_pow, ← pow_mul, mul_comm 3 q, pow_succ]
  ring

namespace Frame

variable (F : D.Frame L)

abbrev Group := (j : LiftRow q) → ZMod (F.m j)

noncomputable def encode (a : Data V S q L) (j : LiftRow q) : ZMod (F.m j) :=
  ((D.linear (L := L) a.1 a.2.2 j + D.offset a.1 a.2.1 j : ℤ) : ZMod (F.m j))

theorem fill_all {s : ZMod q} (hs : D.good s) (y : F.Group) :
    ∃ a : Fin 3 → Data V S q L, (∑ i, D.point (a i).1) = s ∧ (∑ i, F.encode (a i)) = y := by
  have : ∀ j, NeZero (F.m j) := fun j => ⟨(F.positive j).ne'⟩
  let slotRow : LiftRow q := some (s,0)
  obtain ⟨e, b, hb⟩ := slot_cover (S := S) (L := L) (y slotRow).val
    ((y slotRow).val_lt.trans_le (F.high _))
  let v := D.edge s e
  let off (j : LiftRow q) := ∑ i, D.offset (v i) (b i) j
  obtain ⟨X, hX⟩ := F.fill hs e (fun j => (y j).val - (off j : ℤ))
  let a (i : Fin 3) : Data V S q L := (v i, b i, fun r => X r i)
  refine ⟨a, D.represents s hs e, ?_⟩
  ext j
  rw [Finset.sum_apply]
  have h : ∑ i, F.encode (a i) j = ((D.total s e X j + off j : ℤ) : ZMod (F.m j)) := by
    unfold encode total off a v
    rw [← Int.cast_sum, sum_add_distrib]
  rw [h]
  have he : (((y j).val : ℤ) : ZMod (F.m j)) = y j := by simp
  by_cases hj : j = slotRow
  · subst j
    have hh : off slotRow = (y slotRow).val := by
      simpa only [off, v, slotRow, offset, ite_true, D.lookup_eq hs] using hb
    rw [D.total_slot s hs e, zero_add, hh, he]
  · apply Eq.trans _ he
    symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← sub_sub_eq_add_sub]
    exact hX j hj

def M := ∏ j, F.m j

lemma pos : 0 < F.M := prod_pos fun i _ => F.positive i

lemma coprime : q.Coprime F.M := Nat.Coprime.prod_right (fun i _ => F.base i)

theorem good_cover :
    ∃ A : Finset (ZMod q × ZMod F.M),
      A.card ≤ Fintype.card V * copies q (Fintype.card S) L ∧
      ∀ s, D.good s → ∀ y, Reaches A (s, y) := by
  let e := (ZMod.prodEquivPi F.m F.cop).symm.toAddEquiv
  let f (a : Data V S q L) : ZMod q × ZMod F.M := (D.point a.1, e (F.encode a))
  refine ⟨outputs f, (card_outputs_le _).trans card_data.le, ?_⟩
  intro s hs y
  obtain ⟨a, h, ha⟩ := F.fill_all hs (e.symm y)
  have he : ∑ i, f (a i) = (s, y) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact h
    · rw [Prod.snd_sum]
      change ∑ i, e (F.encode (a i)) = y
      rw [← map_sum, ha]
      exact e.apply_symm_apply y
  rw [Fin.sum_univ_three] at he
  exact ⟨_, mem_outputs.mpr ⟨a 0, rfl⟩, _, mem_outputs.mpr ⟨a 1, rfl⟩,
    _, mem_outputs.mpr ⟨a 2, rfl⟩, by simpa [add_assoc] using he⟩

end Frame

end Design

end TruthMines.Results.CyclicTripleBasis

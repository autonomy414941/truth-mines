module

public import TruthMines.Results.CircularTrace.Rotations

/-!
# A short context with few distinct continuations
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t δ ε E H B L K M A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}

variable {T : Finset Bits}

def starts (T : Finset Bits) (m : ℕ) (u : Bits) := T.filter fun v => v.take m = u.take m

lemma rare_context (hne : T.Nonempty) (hT : ∀ u ∈ T, (u : Bits).length = n)
    (hs : ∀ u ∈ T, ∀ i, (u : Bits).rotate i ∈ T)
    (hk : 0 < k) (hm : T.card ≤ m*k) :
    ∃ u ∈ T, (starts T m u).card ≤ k := by
  rcases context_dichotomy hT hs m with hi|hi
  · obtain ⟨u,hu⟩ := hne
    refine ⟨u,hu,le_trans (card_le_card (t := {u}) ?_) (by simpa)⟩
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_singleton.mpr (hi hv hu he)
  let A := contexts T m
  have ha : A.Nonempty := hne.image _
  have hh : T.card ≤ A.card*k := hm.trans (Nat.mul_le_mul_right k hi)
  by_contra! hn
  have he : ∑ _ ∈ A, k < ∑ w ∈ A, (T.filter fun v => v.take m = w).card := by
    refine sum_lt_sum_of_nonempty ha ?_
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact hn u hu
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at he
  exact he.not_ge ((card_filter_le _ _).trans hh)

def representatives (x y : Bits) := orbit x ∪ orbit y

lemma rep_iff (hx : 0 < x.length) (hy : 0 < y.length) :
    u ∈ representatives x y ↔ List.IsRotated x u ∨ List.IsRotated y u := by
  rw [representatives,mem_union,mem_orbit_iff hx,mem_orbit_iff hy]

lemma rep_length (hn : 0 < n) (hx : x.length = n) (hy : y.length = n)
    (hu : u ∈ representatives x y) : u.length = n := by
  rcases (rep_iff (by omega : 0 < x.length) (by omega : 0 < y.length)).mp hu with h|h
  · exact h.perm.length_eq.symm.trans hx
  exact h.perm.length_eq.symm.trans hy

lemma anchor (hn : 0 < n) (hx : x.length = n) (hy : y.length = n)
    (hk : 0 < k) (hm : n ≤ m*k) :
    ∃ u ∈ representatives x y, (starts (representatives x y) m u).card ≤ 2*k := by
  have he {v : Bits} := rep_iff (u := v) (by omega : 0 < x.length) (by omega : 0 < y.length)
  refine rare_context ⟨x,he.mpr (.inl (.refl _))⟩
    (fun _ hu => rep_length hn hx hy hu) ?_ (by omega) ?_
  · intro v hv i
    exact he.mpr ((he.mp hv).imp (fun h => h.trans ⟨i,rfl⟩) (fun h => h.trans ⟨i,rfl⟩))
  exact (card_union_le _ _).trans ((Nat.add_le_add (orbit_card x) (orbit_card y)).trans
    (by rw [hx,hy]; linarith))

def alternatives (T : Finset Bits) (m : ℕ) (u : Bits) :=
  ((starts T m u).erase u).image (List.drop m)

lemma alternatives_card (hs : (starts T m u).card ≤ k) :
    (alternatives T m u).card ≤ k :=
  card_image_le.trans ((card_erase_le).trans hs)

lemma alternatives_ne (hw : w ∈ alternatives T m u) : u.drop m ≠ w := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  obtain ⟨_,he⟩ := mem_filter.mp hv
  intro hh
  exact hne (by rw [← List.take_append_drop m v,he,← hh,List.take_append_drop])

end

end TruthMines.Results.CircularTrace

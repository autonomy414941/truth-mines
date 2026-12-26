module

public import TruthMines.Results.FixedOrderBases.Assignments

/-! # Random shifts and the probability of a mixed cover -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases.Layer

variable {T : Type} {h : ℕ} (B : Layer T h)

abbrev Inputs := Fin h → B.U
abbrev Candidate := Band T h × B.Inputs
abbrev Vertex := T × B.U

noncomputable def input (p : Band T h) (x : B.Inputs) : T → B.U :=
  Function.extend p.labels x (fun _ => Classical.arbitrary _)

lemma input_label (p : Band T h) (x : B.Inputs) (i : Fin h) :
    B.input p x (p.labels i) = x i := p.labels.injective.extend_apply ..

noncomputable def mark (t : T → ZMod B.q) (p : Band T h) (x : B.Inputs) :=
  p.shift t + ∑ l ∈ p.val, B.A l (B.input p x l)

lemma mark_eq (t : T → ZMod B.q) (p : Band T h) (x : B.Inputs) :
    B.mark t p x = p.shift t + total B.A p.labels x := by
  rw [mark, ← p.sum_labels]; simp only [input_label, total]

/-- Every label is assigned to a representation at the same mark.
At least two different label sets take part. -/
def clash (p : Band T h) (x : B.Inputs) (a : T → Band T h) (t : T → ZMod B.q) : Prop :=
  p.Valid a ∧ 2 ≤ (p.used a).card ∧
  ∃ (s : ZMod B.q) (y : Band T h → B.Inputs),
    (∀ q ∈ p.used a, B.mark t q (y q) = s) ∧
    ∀ l ∈ p.val, B.input (a l) (y (a l)) l = B.input p x l

def fails (t : T → ZMod B.q) (c : B.Candidate) : Prop := ∃ a, B.clash c.1 c.2 a t

def usable (t : T → ZMod B.q) (s : ZMod B.q) : Prop :=
  ∀ p : Band T h, ∃ x, B.mark t p x = s ∧ ¬B.fails t (p, x)

noncomputable def offset (t : T → ZMod B.q) (p : Band T h) (x : B.Inputs)
    (a : T → Band T h) (q : Band T h) :=
  q.shift t + ∑ l ∈ p.fixed a q, B.A l (B.input p x l)

lemma shifted_cover (p : Band T h) (x : B.Inputs) (a : T → Band T h)
    (t : T → ZMod B.q) (l : T) (z : ZMod B.q)
    (hc : B.clash p x a (t + Band.impulse l z)) :
    ∃ s, ∀ q ∈ p.used a, ∃ u : T → B.U,
      s = B.offset t p x a q + (if l ∈ q.val then z else 0) +
        ∑ i ∈ p.partners a q, B.A i (u i) := by
  obtain ⟨ha, _, s, y, hy, hx⟩ := hc
  refine ⟨s, fun q hq => ⟨B.input q (y q), ?_⟩⟩
  have he : ∑ i ∈ p.fixed a q, B.A i (B.input p x i) =
      ∑ i ∈ p.fixed a q, B.A i (B.input q (y q) i) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    rw [← hx i hi, ha]
  rw [← hy q hq, mark, map_add, Band.shift_impulse, offset, he,
    ← sum_sdiff (p.fixed_subset a ha q), Band.partners]
  abel

variable {B} [Fintype T]

theorem rare_clash {ε : ℝ} (hb : Complete B ε) (hε : 0 < ε)
    (p : Band T h) (x : B.Inputs) (a : T → Band T h) :
    Rare ε (B.clash p x a) := by
  by_cases ha : p.Valid a ∧ 2 ≤ (p.used a).card
  · obtain ⟨S, hS⟩ := p.critical_partners a ha.1 ha.2
    let label (i : S) : Band T h := i.val.val
    have hm : 2 ≤ S.card := by simpa using hS.many
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hm
    have hn : label ⟨i, hi⟩ ≠ label ⟨j, hj⟩ := fun h => hij (Subtype.ext h)
    obtain ⟨l, hl, hl'⟩ := Band.distinguish hn
    let b := univ.filter fun k : S => l ∈ (label k).val
    have he (k) : k ∈ b ↔ l ∈ (label k).val := by simp [b]
    have h₁ : b.Nonempty := ⟨⟨i, hi⟩, (he _).mpr hl⟩
    have h₂ : ∃ k, k ∉ b := ⟨⟨j, hj⟩, mt (he _).mp hl'⟩
    apply rare_slice (Band.impulse (G := ZMod B.q) l)
    intro t
    apply (hb S _ b hS h₁ h₂ (B.offset t p x a ∘ label)).of_imp
    intro z hz
    obtain ⟨s, hs⟩ := B.shifted_cover p x a t l z hz
    refine ⟨s, fun k => ?_⟩
    obtain ⟨u, hu⟩ := hs (label k) k.val.property
    exact ⟨u, by simpa only [he, Function.comp_apply, label] using hu⟩
  · exact Rare.empty hε.le fun _ h => ha ⟨h.1, h.2.1⟩

theorem some_shift {ε : ℝ} (hb : Complete B ε) (hε : 0 < ε) :
    ∃ t, Rare (Fintype.card (T → Band T h) * ε) (B.fails t) :=
  Rare.choose B.fails fun c => Rare.union (rare_clash hb hε c.1 c.2)

end TruthMines.Results.FixedOrderBases.Layer

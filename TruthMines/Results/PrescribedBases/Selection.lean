module

public import TruthMines.Results.PrescribedBases.Concurrence
public import TruthMines.Results.FixedOrderBases.Design

/-! # The expected number of unsafe input edges -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Buckets

variable {T : Type} {h b : ℕ} (B : Layer T h)

noncomputable def place (c : Choice B) (p : Band T h) (x : (B.join B).Inputs) : Marks B :=
  scale c.2 ((B.join B).mark c.1 p x)

def clash (p : Band T h) (x : (B.join B).Inputs) (a : T → Tag T h b)
    (c : Choice B) : Prop :=
  Mix.Valid p a ∧ 2 ≤ (Mix.used p a).card ∧
  ∃ (s : Marks B) (y : Tag T h b → (B.join B).Inputs),
    (∀ i ∈ Mix.used p a, place B c i.2 (y i) = s + i.1.val) ∧
    ∀ l ∈ p.val, (B.join B).input (a l).2 (y (a l)) l = (B.join B).input p x l

def fails (b : ℕ) (c : Choice B) (a : (B.join B).Candidate) :=
  ∃ f : T → Tag T h b, clash B a.1 a.2 f c

def usable (b : ℕ) (c : Choice B) (s : Marks B) :=
  ∀ p : Band T h, ∃ x, place B c p x = s ∧ ¬fails B b c (p, x)

variable {B} [Fintype T]

omit [Fintype T] in
lemma unscale {c : Choice B} {p : Band T h} {x : (B.join B).Inputs}
    {s : Marks B} {d : ℕ} (he : place B c p x = s + d) :
    (B.join B).mark c.1 p x = step c.2 * s + d * step c.2 := by
  apply_fun (scale c.2).symm at he
  rw [place, Equiv.symm_apply_apply] at he
  exact he.trans (show step c.2 * (s + d) = _ by ring)

theorem rare_clash {ε : ℝ} (hb : Complete B ε) (hε : 0 ≤ ε)
    (p : Band T h) (x : (B.join B).Inputs) (a : T → Tag T h b) :
    Rare (ε + b * ((h : ℝ) ^ h * ε)) (clash B p x a) := by
  by_cases ha : Mix.Valid p a ∧ 2 ≤ (Mix.used p a).card
  · obtain ⟨S, hS⟩ := Mix.extract ha.1 ha.2
    let tag (i : S) := i.val.val
    let v (i : S) := ∑ l ∈ Mix.fixed p a (tag i), (B.join B).A l ((B.join B).input p x l)
    have ht : Function.Injective tag := fun _ _ he => Subtype.ext (Subtype.ext he)
    apply (sparse_event hb hS hε v ht (fun _ => sdiff_subset)).of_imp
    rintro c ⟨_, _, s, y, hy, hx⟩
    refine ⟨step c.2 * s, fun i => ?_⟩
    let q := tag i
    refine ⟨(B.join B).input q.2 (y q), ?_⟩
    have he : v i = ∑ l ∈ Mix.fixed p a q,
        (B.join B).A l ((B.join B).input q.2 (y q) l) := by
      apply sum_congr rfl
      intro l hl
      obtain ⟨hl, hh⟩ := mem_filter.mp hl
      rw [← hx l hl, hh]
    rw [← unscale (hy q i.val.property), Layer.mark, he,
      ← sum_sdiff (Mix.fixed_subset ha.1 q)]
    unfold Mix.partners
    abel
  · exact Rare.empty (by positivity) fun _ hc => ha ⟨hc.1, hc.2.1⟩

noncomputable def loss (T : Type) [Fintype T] (h b : ℕ) : ℝ :=
  Fintype.card (T → Tag T h b) * (1 + b * ((h : ℝ) ^ h))

theorem choose {ε : ℝ} (hb : Complete B ε) (hε : 0 ≤ ε) (b : ℕ) :
    ∃ c, Rare (loss T h b * ε) (fails B b c) := by
  rw [loss, mul_assoc, add_mul, one_mul, mul_assoc (b : ℝ)]
  apply Rare.choose
  exact fun a => Rare.union (rare_clash hb hε a.1 a.2)

end TruthMines.Results.PrescribedBases.Buckets

module

public import TruthMines.Results.CyclicTripleBasis.Supports
public import TruthMines.Results.CyclicTripleBasis.Triples
public import TruthMines.Results.CyclicTripleBasis.Counting

/-! # Probability of the forbidden incidences

All the vertex values in these events are fixed before the label
translations are sampled. The only coefficients of the random shifts are
incidence vectors of label triples, even if a partner is an original label.
-/

@[expose] public section

open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

abbrev Partners (T : Type) := {p : T × T // p.1 ≠ p.2}
abbrev Witness (T : Type) := Triple T × Partners T

namespace Block

variable (B : Block T)

def Through (a : Witness T) (v : ZMod B.q) (t : T → ZMod B.q) (s : ZMod B.q) : Prop :=
  ∃ x, shift a.1 t + v + pairSum B.A a.2.val x = s

def WithTwo (p : Triple T) (i : T) (b : ZMod B.q) (t : T → ZMod B.q)
    (s : ZMod B.q) : Prop := ∃ x, shift p t + b + B.A i x = s

def Ready (ε : ℝ) : Prop :=
  B.Rich ε ∧ (∀ t, B.Small ε t) ∧ 1 ≤ ε * Fintype.card B.U

variable [Fintype T] {ε : ℝ} {B}

theorem Ready.matching (hB : B.Ready ε) (p : Triple T) (a : Witness T)
    (b v : ZMod B.q) (h : p ≠ a.1) :
    Rare ε (fun t => B.Through a v t (shift p t + b)) := by
  apply (rare_translate _ (shift_onto h) (b - v) (outputs (pairSum B.A a.2.val))
    (by rw [ZMod.card]; exact B.pair_small hB.2.2 _)).of_imp
  rintro t ⟨x, hx⟩
  apply mem_outputs.mpr
  refine ⟨x, ?_⟩
  rw [AddMonoidHom.sub_apply]
  calc
    _ = shift p t + b - (shift a.1 t + v) := by rw [← hx]; abel
    _ = _ := by abel

theorem Ready.double (hB : B.Ready ε) (p : Triple T) (i : T) (a : Witness T)
    (b v : ZMod B.q) (h : p ≠ a.1) :
    Rare ε (fun t => ∃ s, B.WithTwo p i b t s ∧ B.Through a v t s) := by
  obtain ⟨S, hS, hmem⟩ := signed_small hB.2.1 a.2.2 i
  apply (rare_translate _ (shift_onto h) (b - v) S (by rwa [ZMod.card])).of_imp
  rintro t ⟨s, ⟨x, hx⟩, ⟨y, hy⟩⟩
  have he : shift p t - shift a.1 t + (b - v) = pairSum B.A a.2.val y - B.A i x := by
    calc
      _ = (shift p t + b + B.A i x) - (shift a.1 t + v) - B.A i x := by abel
      _ = _ := by rw [hx, ← hy]; abel
  rw [AddMonoidHom.sub_apply, he]
  exact hmem _ _

theorem Ready.shared (hB : B.Ready ε) (a b : Witness T) (u v : ZMod B.q)
    (h : a.1 ≠ b.1) (g : ¬ Apart a.2.val b.2.val) :
    Rare ε (fun t => ∃ s, B.Through a u t s ∧ B.Through b v t s) := by
  obtain ⟨S, hS, hmem⟩ := common_small hB.2.1 a.2.2 b.2.2 g
  apply (rare_translate _ (shift_onto h.symm) (v - u) S (by rwa [ZMod.card])).of_imp
  rintro t ⟨s, ⟨x, hx⟩, ⟨y, hy⟩⟩
  have he : shift b.1 t - shift a.1 t + (v - u) =
      pairSum B.A a.2.val x - pairSum B.A b.2.val y := by
    calc
      _ = (shift b.1 t + v + pairSum B.A b.2.val y) - (shift a.1 t + u) -
          pairSum B.A b.2.val y := by abel
      _ = _ := by rw [hy, ← hx]; abel
  rw [AddMonoidHom.sub_apply, he]
  exact hmem _ _

private lemma differences_eq {G : Type} [AddCommGroup G] {a b u v x y s : G}
    (h : a + u + x = s) (g : b + v + y = s) : -(a - b) + (v - u) = x - y := by
  calc
    _ = (b + v + y) - (a + u) - y := by abel
    _ = _ := by rw [g, ← h]; abel

theorem Ready.triple (hB : B.Ready ε) (a b c : Witness T) (u v z : ZMod B.q)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    Rare ε (fun t => ∃ s, B.Through a u t s ∧ B.Through b v t s ∧ B.Through c z t s) := by
  by_cases h₁ : Apart a.2.val b.2.val
  · by_cases h₂ : Apart a.2.val c.2.val
    · by_cases h₃ : Apart b.2.val c.2.val
      · let p : ThreePairs T := (a.2.val, b.2.val, c.2.val)
        have hsep : Separate p := ⟨h₁, h₂, h₃⟩
        let f : (T → ZMod B.q) →+ ZMod B.q × ZMod B.q :=
          (shift a.1 - shift c.1).prod (shift b.1 - shift c.1)
        have hf : Function.Surjective (-f) := by
          intro y
          obtain ⟨x, hx⟩ := shifts_onto hab hac hbc (-y)
          exact ⟨x, by rw [AddMonoidHom.neg_apply, show f x = -y from hx, neg_neg]⟩
        have hS : ((outputs (concurrence B.A p)).card : ℝ) ≤
            ε * Fintype.card (ZMod B.q × ZMod B.q) := by
          rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← pow_two]
          exact hB.2.1 (.inr ⟨p, hsep⟩)
        apply (rare_translate _ hf (z - u, z - v) _ hS).of_imp
        rintro t ⟨s, ⟨x, hx⟩, ⟨y, hy⟩, ⟨r, hr⟩⟩
        apply mem_outputs.mpr
        exact ⟨(x, y, r), Prod.ext (differences_eq hx hr).symm (differences_eq hy hr).symm⟩
      · exact (hB.shared b c v z hbc h₃).of_imp fun _ ⟨s, _, h⟩ => ⟨s, h⟩
    · exact (hB.shared a c u z hac h₂).of_imp fun _ ⟨s, h, _, g⟩ => ⟨s, h, g⟩
  · exact (hB.shared a b u v hab h₁).of_imp fun _ ⟨s, h, g, _⟩ => ⟨s, h, g⟩

end Block

end TruthMines.Results.CyclicTripleBasis

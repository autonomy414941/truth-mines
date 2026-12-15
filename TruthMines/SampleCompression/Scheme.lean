module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

/-!
# Labeled sample compression with counted side information

We use the formulation of the Floyd–Warmuth problem in
[TCS-6541](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6541).
A record is a point with its label. Both the sample and the kernel are finite
sets of records. The decoder sees only the kernel and a fixed number of bits.
-/

@[expose] public section

namespace TruthMines.SampleCompression

abbrev Sample (X : Type*) := Finset (X × Bool)

abbrev Message (X : Type*) (b : ℕ) := Sample X × (Fin b → Bool)

variable {X : Type*}

def Fits (h : X → Bool) (S : Sample X) : Prop :=
  ∀ z ∈ S, h z.1 = z.2

def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, Fits h S

def Shattered (H : Set (X → Bool)) (D : Finset X) : Prop :=
  ∀ lab : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = lab x

def VC (H : Set (X → Bool)) (d : ℕ) : Prop :=
  (∀ D, Shattered H D → D.card ≤ d) ∧ ∃ D, Shattered H D ∧ D.card = d

/-- The maps are fixed for the whole class. No restriction is imposed on the
decoded predictor off the input sample. -/
def HasScheme (H : Set (X → Bool)) (k b : ℕ) : Prop :=
  ∃ (compress : Sample X → Message X b) (decode : Message X b → X → Bool),
    ∀ S, Realizable H S → (compress S).1 ⊆ S ∧ (compress S).1.card ≤ k ∧
      Fits (decode (compress S)) S

/-- The full linear compression conjecture. -/
def LinearCompression : Prop :=
  ∃ C : ℕ, C ≥ 1 ∧ ∀ (X : Type*) (H : Set (X → Bool)) (d : ℕ),
    H.Nonempty → 1 ≤ d → VC H d → ∃ k b, k + b ≤ C * d ∧ HasScheme H k b

/-- It suffices to exhibit a fixed decoder and a successful message per sample. -/
theorem hasScheme_of_cover {H : Set (X → Bool)} {k b : ℕ}
    (decode : Message X b → X → Bool)
    (cover : ∀ S, Realizable H S → ∃ m : Message X b,
      m.1 ⊆ S ∧ m.1.card ≤ k ∧ Fits (decode m) S) :
    HasScheme H k b := by
  classical
  have hex : ∀ S, ∃ m : Message X b, Realizable H S →
      m.1 ⊆ S ∧ m.1.card ≤ k ∧ Fits (decode m) S := by
    intro S
    by_cases h : Realizable H S
    · obtain ⟨m, hm⟩ := cover S h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨(∅, fun _ => false), fun h' => (h h').elim⟩
  obtain ⟨compress, hc⟩ := Classical.axiomOfChoice hex
  exact ⟨compress, decode, hc⟩

end TruthMines.SampleCompression

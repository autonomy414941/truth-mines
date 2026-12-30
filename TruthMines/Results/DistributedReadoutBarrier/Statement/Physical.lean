module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Coherent

/-! Finite physical witnesses for an independently localized pair of layers.
The two operators already contain their layer weights. Each column pair of the
encoding can be one Kraus branch. The definition allows every collection of
branches with the prescribed total mass and average energy. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Layer

variable {α : Type} [Fintype α]

def four (A B : Fin 2 → Op α) (u v : α → ℂ) : ℝ :=
  energy (A 0) u + energy (A 1) v +
    (energy (B 0) (u + v) + energy (B 1) (u - v)) / 2

def witnesses (A B : Fin 2 → Op α) (a : ℝ) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → α → ℂ),
    (∑ l, (vectorNormSq (u l) + vectorNormSq (v l))) = 2 ∧
    (∑ l, four A B (u l) (v l)) ≤ 2*a

def mixed (A B : Fin 2 → Op α) (L : Fin 2 → Fin 2 → Op α) (ε : ℝ) : Prop :=
  ∀ b c, (L b c).IsHermitian ∧ ∀ w,
    energy (L b c) w ≤ energy (A b + B c) w + ε * vectorNormSq w

def low (L : Fin 2 → Fin 2 → Op α) (b : ℝ) : Prop :=
  ∃ i j w, vectorNormSq w = 1 ∧ energy (L i j) w ≤ b

/-- A normalized list of effects with a finite support label for each term. -/
structure Tests (α σ : Type) [Fintype α] where
  n : ℕ
  p : Fin n → ℝ
  g : Fin n → Op α
  sites : Fin n → Finset σ
  prob : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  valid : ∀ i, effect (g i)

variable {σ : Type}

def Tests.half (G : Tests α σ) : Op α :=
  (1/2:ℂ) • ∑ i, (G.p i : ℂ) • G.g i

def Tests.load [DecidableEq σ] (G : Tests α σ) (s : σ) : ℝ :=
  ∑ i, if s ∈ G.sites i then G.p i else 0

end Layer

open Layer

def Claim.mixed_witness : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (A B : Fin 2 → Op α)
    (L : Fin 2 → Fin 2 → Op α) (a ε δ : ℝ),
    (∀ b, (A b).IsHermitian) → (∀ c, (B c).IsHermitian) → witnesses A B a →
    mixed A B L ε → 0 ≤ δ →
    (∀ b c w, vectorNormSq ((A b * B c - B c * A b) *ᵥ w) ≤ δ^2 * vectorNormSq w) →
    low L (a + ε + 2 * Real.sqrt (δ / Real.sqrt 2))

def Claim.site_load : Prop :=
  ∀ (α σ : Type) [Fintype α] [Nonempty α] [DecidableEq σ]
    (G F : Fin 2 → Tests α σ) (L : Fin 2 → Fin 2 → Op α) (a ε η : ℝ) (k : ℕ),
    0 ≤ η → (∀ b s, (G b).load s ≤ η) → (∀ c j, ((F c).sites j).card ≤ k) →
    (∀ b c i j, Disjoint ((G b).sites i) ((F c).sites j) →
      Commute ((G b).g i) ((F c).g j)) →
    witnesses (fun b => (G b).half) (fun c => (F c).half) a →
    mixed (fun b => (G b).half) (fun c => (F c).half) L ε →
    low L (a + ε + Real.sqrt (k * η / (2 * Real.sqrt 2)))

end
end TruthMines.Results.DistributedReadoutBarrier

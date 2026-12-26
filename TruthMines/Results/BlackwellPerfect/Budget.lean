module

public import TruthMines.Results.BlackwellPerfect.Rule
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-!
# Squared path amplitudes

Fix a local message and a set of opposite messages decoded correctly
at this terminal. When the local input is active we can split the
set by output. Otherwise all of it passes to the same subtree with
no amplification.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Perfect

open Finset Filter Real
open scoped Classical

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History

variable {A B I J : Type}

def fraction (s : Finset A) (u : A → Bool) : Fraction :=
  ⟨freq s u, freq_nonneg .., freq_le ..⟩

theorem mass_part (s : Finset A) (u : A → Bool) (d : Bool) :
    mass (part s u d).card = mass s.card * mass (prob (fraction s u) d) := by
  have he := sum_bits s u (fun b ↦ if b = d then 1 else 0)
  rw [← mass_mul (Nat.cast_nonneg _) (prob_nonneg ..)]
  congr 1
  cases d <;> simpa [sum_boole,prob,fraction,part] using he

/-- A receiving path with a prescribed power budget on every
correctly decoded set of opposite messages. -/
def PowerBudget (k : ℕ) (f : A → B → B) (L : A → B → ℝ) : Prop :=
  ∀ a (s : Finset B), (∀ b ∈ s, f a b = b) → ∑ b ∈ s, (L a b)^k ≤ 1

theorem power_stop (k : ℕ) (f : A → B) : PowerBudget k (fun a _ ↦ f a) (fun _ _ ↦ 1) := by
  intro a s hs
  have he : s.card ≤ 1 := card_le_one.mpr fun b hb c hc ↦ (hs b hb).symm.trans (hs c hc)
  simpa using he

def advance (P : A → Bool → ℝ) (u : A → Bool) (v : B → Bool)
    (L : Bool → A → B → ℝ) (a : A) (b : B) : ℝ :=
  listen (P a) (u a) (v b) * L (u a && v b) a b

theorem power_step {k : ℕ} (P : A → Bool → ℝ)
    (hn : ∀ a e, 0 ≤ P a e) (hp : ∀ a, (P a false)^k + (P a true)^k ≤ 1)
    (u : A → Bool) (v : B → Bool) (f : Bool → A → B → B) (L : Bool → A → B → ℝ)
    (hl : ∀ d, PowerBudget k (f d) (L d)) :
    PowerBudget k (fun a b ↦ f (u a && v b) a b) (advance P u v L) := by
  intro a s hs
  cases hu : u a
  · simp only [hu, Bool.false_and] at hs
    simpa only [advance, hu, listen, Bool.false_eq_true, ite_false, one_mul, Bool.false_and]
      using hl false a s hs
  · have h (e : Bool) : (∑ b ∈ part s v e, (advance P u v L a b)^k) ≤
        (P a e)^k := by
      have hh := hl e a (part s v e) (by
        intro b hb
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        simpa [hu,he] using hs b hb)
      calc
        _ = (P a e)^k * ∑ b ∈ part s v e, (L e a b)^k := by
          rw [mul_sum]
          apply sum_congr rfl
          intro b hb
          simp [advance,hu,(mem_filter.mp hb).2,listen,mul_pow]
        _ ≤ _ := mul_le_of_le_one_right (pow_nonneg (hn a e) k) hh
    rw [sum_parts s v]
    refine (sum_le_sum (fun e _ ↦ h e)).trans ?_
    rw [Fintype.sum_bool,add_comm]
    exact hp a

def Budget (f : A → B → B) (L : A → B → ℝ) : Prop :=
  ∀ a (s : Finset B), (∀ b ∈ s, f a b = b) → ∑ b ∈ s, (L a b)^2 ≤ 1

theorem budget_stop (f : A → B) : Budget (fun a _ ↦ f a) (fun _ _ ↦ 1) :=
  power_stop 2 f

variable [Fintype A]

def active (i : A → I) (u : A → Bool) (h : I) := fraction (group i h) u

def path (rule : Rule) (i : A → I) (u : A → Bool) (v : B → Bool)
    (L : Bool → A → B → ℝ) (a : A) (b : B) : ℝ :=
  listen (rule.predict (active i u (i a))) (u a) (v b) * L (u a && v b) a b

theorem budget_step (rule : Rule) (i : A → I) (u : A → Bool) (v : B → Bool)
    (f : Bool → A → B → B) (L : Bool → A → B → ℝ) (hl : ∀ d, Budget (f d) (L d)) :
    Budget (fun a b ↦ f (u a && v b) a b) (path rule i u v L) := by
  exact power_step (fun a ↦ rule.predict (active i u (i a)))
    (fun _ ↦ rule.nonneg _) (fun _ ↦ rule.budget _) u v f L hl


end TruthMines.BMC.Perfect

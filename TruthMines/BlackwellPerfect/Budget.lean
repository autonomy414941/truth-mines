module

public import TruthMines.BlackwellPerfect.Rule
public import TruthMines.BlackwellConverse.Paths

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

open Converse (freq freq_nonneg freq_le sum_bits sum_parts part group extend group_extend)

variable {A B I J : Type}

def fraction (s : Finset A) (u : A → Bool) : Fraction :=
  ⟨freq s u, freq_nonneg .., freq_le ..⟩

theorem mass_part (s : Finset A) (u : A → Bool) (d : Bool) :
    mass (part s u d).card = mass s.card * mass (prob (fraction s u) d) := by
  have he := sum_bits s u (fun b ↦ if b = d then 1 else 0)
  rw [← mass_mul (Nat.cast_nonneg _) (prob_nonneg ..)]
  congr 1
  cases d <;> simpa [sum_boole,prob,fraction,part] using he

def Budget (f : A → B → B) (L : A → B → ℝ) : Prop :=
  ∀ a (s : Finset B), (∀ b ∈ s, f a b = b) → ∑ b ∈ s, (L a b)^2 ≤ 1

theorem budget_stop (f : A → B) : Budget (fun a _ ↦ f a) (fun _ _ ↦ 1) := by
  intro a s hs
  have he : s.card ≤ 1 := card_le_one.mpr fun b hb c hc ↦ (hs b hb).symm.trans (hs c hc)
  simpa using he

variable [Fintype A]

def active (i : A → I) (u : A → Bool) (h : I) := fraction (group i h) u

def path (rule : Rule) (i : A → I) (u : A → Bool) (v : B → Bool)
    (L : Bool → A → B → ℝ) (a : A) (b : B) : ℝ :=
  listen (rule.predict (active i u (i a))) (u a) (v b) * L (u a && v b) a b

theorem budget_step (rule : Rule) (i : A → I) (u : A → Bool) (v : B → Bool)
    (f : Bool → A → B → B) (L : Bool → A → B → ℝ) (hl : ∀ d, Budget (f d) (L d)) :
    Budget (fun a b ↦ f (u a && v b) a b) (path rule i u v L) := by
  intro a s hs
  cases hu : u a
  · simp only [hu, Bool.false_and] at hs
    simpa only [path, hu, listen, Bool.false_eq_true, ite_false, one_mul, Bool.false_and]
      using hl false a s hs
  · let x := active i u (i a)
    have h (e : Bool) : (∑ b ∈ part s v e, (path rule i u v L a b)^2) ≤
        (rule.predict x e)^2 := by
      have hh := hl e a (part s v e) (by
        intro b hb
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        simpa [hu,he] using hs b hb)
      calc
        _ = (rule.predict x e)^2 * ∑ b ∈ part s v e, (L e a b)^2 := by
          rw [mul_sum]
          apply sum_congr rfl
          intro b hb
          simp [path,hu,(mem_filter.mp hb).2,listen,x,mul_pow]
        _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hh
    rw [sum_parts s v]
    refine (sum_le_sum (fun e _ ↦ h e)).trans ?_
    rw [Fintype.sum_bool,add_comm]
    exact rule.budget x


end TruthMines.BMC.Perfect

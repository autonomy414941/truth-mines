module

public import TruthMines.Results.BlackwellCorner.Sampling

/-!
# Branches with different payloads

Once a flag is known, allocate a separate batch to each of its values.
The resulting time and message rates are frequency-weighted averages.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical

open Padding
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y J : Type} [Fintype Ω] {P : Point}
  {x : Ω → X} {y : Ω → Y} {f : Ω → J} {t r s : ℝ}

def state (x : Ω → X) (f : Ω → J) (n : ℕ) := both (block n x) (block n f)

def part (E : Ω → Prop) (n : ℕ) := @select Ω n E

private theorem overflow_bound [Nonempty Ω] (E : Ω → Prop) {c ε : ℝ}
    (hc : portion E < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      avg (fun w : Word Ω n ↦ ind (⌈n * c⌉₊ < hits (E ∘ w))) ≤ ε := by
  filter_upwards [typical (fun w ↦ ind (E w)) hc hε] with n hn
  refine le_trans (avg_mono ?_) hn.le
  intro w
  by_cases hw : ⌈n * c⌉₊ < hits (E ∘ w)
  · have hh : (hits (E ∘ w) : ℝ) = ∑ i, ind (E (w i)) := by
      unfold hits
      rw [← sum_boole]
      apply sum_congr rfl
      intro i _
      by_cases hi : E (w i) <;> simp [hi]
    rw [← hh, ind_true ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hw))]
    exact ind_le_one _
  · rw [ind_false hw]; exact ind_nonneg _

private theorem dispatch [Nonempty Ω] (f : Ω → J) (b : J → Prop)
    (x : Ω → X) (y : Ω → Y) [Nonempty {w // (b ∘ f) w}] {c : ℝ}
    (hc : portion (b ∘ f) < c) :
    Simulates (state x f) (state y f) (part (b ∘ f)) (part (b ∘ f))
      (fun m ↦ block m (branch (b ∘ f) x)) (fun m ↦ block m (branch (b ∘ f) y))
      (fun _ ↦ id) (fun _ ↦ id) c := by
  intro ε hε
  filter_upwards [overflow_bound _ hc hε] with n hn
  intro L R k δ m h
  let E := b ∘ f
  apply h.simulate (uniform_draw E) hn
    (fun z a ↦ pack (b ∘ a.2) a.1 (branch E x ∘ z))
    (fun z a ↦ pack (b ∘ a.2) a.1 (branch E y ∘ z))
    (fun a z ↦ readSlots (b ∘ a.2) (Subtype.val ∘ z))
    (fun a z ↦ readSlots (b ∘ a.2) (Subtype.val ∘ z))
  · exact observe E x
  · exact observe E y
  · exact fun w z h ↦ recover E w z (le_of_not_gt h)
  · exact fun w z h ↦ recover E w z (le_of_not_gt h)

abbrev Finish (P : Point) (x : Ω → X) (y : Ω → Y) (t r s : ℝ) : Prop :=
  Deal P (fun n ↦ block n x) (fun n ↦ block n y) (fun _ ↦ id) (fun _ ↦ id) t r s

theorem select_branch [Nonempty Ω] (f : Ω → J) (b : J → Prop)
    (h : Nonempty {w // (b ∘ f) w} → Finish P (branch (b ∘ f) x) (branch (b ∘ f) y) t r s) :
    Deal P (state x f) (state y f) (part (b ∘ f)) (part (b ∘ f))
      (portion (b ∘ f) * t) (portion (b ∘ f) * r) (portion (b ∘ f) * s) := by
  by_cases hn : Nonempty {w // (b ∘ f) w}
  · exact (h hn).sim_limit (avg_nonneg fun _ ↦ ind_nonneg _) fun _ h' ↦ dispatch f b x y h'
  · have he (w : Ω) : ¬b (f w) := fun hw ↦ hn ⟨⟨w, hw⟩⟩
    have hz : portion (b ∘ f) = 0 := by simp [portion, he]
    rw [hz, zero_mul, zero_mul, zero_mul]
    apply Trade.deal
    apply Trade.localPair (fun _ _ _ ↦ none) (fun _ _ _ ↦ none)
    all_goals intro n w; ext i; simp [part, select, he]

private def assemble [Nonempty Ω] (n : ℕ) {A : Type} (a : A × Word J n)
    (v : J → Word (Option Ω) n) : Word Ω n :=
  fun i ↦ (v (a.2 i) i).getD (Classical.arbitrary _)

theorem follow [Nonempty Ω] [Fintype J] (f : Ω → J) {u l m : J → ℝ}
    (h : ∀ j, Nonempty {w // f w = j} → Finish P (piece f j x) (piece f j y)
      (u j) (l j) (m j)) :
    Deal P (state x f) (state y f) (fun _ ↦ id) (fun _ ↦ id)
      (∑ j, portion (fun w ↦ f w = j) * u j)
      (∑ j, portion (fun w ↦ f w = j) * l j)
      (∑ j, portion (fun w ↦ f w = j) * m j) := by
  have hc := Deal.sum (fun _ _ ↦ none)
    (fun j ↦ select_branch f (fun a ↦ a = j) (h j)) univ
  simp only [mem_univ, ↓reduceIte] at hc
  apply hc.post (fun n ↦ assemble n) (fun n ↦ assemble n)
  all_goals
    intro n w
    ext i
    simp [assemble, state, both, block, part, select]

end TruthMines.BMC.Corner

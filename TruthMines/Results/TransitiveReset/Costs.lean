module

public import TruthMines.Core.Automata.PermutationWords.Orbits
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Local costs on positions of subsets

A term of a cost function depends only on the current position of
one subset. Besides bounds on the values and the total mass of a
term, we keep a budget for its mean whenever the orbit is small.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.TransitiveReset

abbrev Table (Q : Type*) := Finset Q → Finset Q → ℚ

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s : Finset (Finset Q)} {f : Table Q} {c : Finset Q → ℚ} {B M L t : ℕ}

def total (A : Automaton Q α) (s : Finset (Finset Q)) (f : Table Q) (w : List α) :=
  ∑ I ∈ s, f I (A.image I w)

structure Costs (A : Automaton Q α) (s : Finset (Finset Q)) (f : Table Q)
    (c : Finset Q → ℚ) (B M L : ℕ) : Prop where
  bounds : ∀ I ∈ s, ∀ U ∈ orbit A I, 0 ≤ f I U ∧ f I U ≤ B
  mass : ∀ I ∈ s, ∑ U ∈ orbit A I, f I U ≤ M
  small : ∀ I ∈ s, #(orbit A I) ≤ L →
    ∑ U ∈ orbit A I, f I U ≤ #(orbit A I) * c I

def Floor (A : Automaton Q α) (s : Finset (Finset Q)) (f : Table Q)
    (t : ℕ) (b : ℚ) : Prop :=
  ∀ w : List α, w.length ≤ t → b ≤ total A s f w

def mix (A : Automaton Q α) (f : Table Q) (w : List α) : Table Q :=
  fun I U => (f I U + f I (A.image U w)) / 2

noncomputable def energy (A : Automaton Q α) (s : Finset (Finset Q)) (f : Table Q) : ℚ :=
  ∑ I ∈ s, ∑ U ∈ orbit A I, f I U ^ 2

noncomputable def jump (A : Automaton Q α) (s : Finset (Finset Q)) (f : Table Q) (w : List α) : ℚ :=
  ∑ I ∈ s, ∑ U ∈ orbit A I, (f I (A.image U w) - f I U)^2

lemma mix_energy (G : Permutes A) (s : Finset (Finset Q)) (f : Table Q) (w : List α) :
    4 * energy A s (mix A f w) + jump A s f w = 4 * energy A s f := by
  simp only [energy,jump,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro I _
  have he (U) :
      4 * (mix A f w I U)^2 + (f I (A.image U w) - f I U)^2 =
        2 * f I U ^ 2 + 2 * f I (A.image U w) ^ 2 := by unfold mix; ring
  simp only [he,sum_add_distrib,← mul_sum,G.sum I w (fun U => f I U ^ 2)]
  ring

lemma Costs.energy_le (H : Costs A s f c B M L) :
    energy A s f ≤ (#s:ℚ) * B * M := by
  have he (I) (hi : I ∈ s) : ∑ U ∈ orbit A I, f I U^2 ≤ (B:ℚ) * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.mass I hi)
      (Nat.cast_nonneg (α := ℚ) B))
    rw [mul_sum]
    apply sum_le_sum
    intro U hu
    obtain ⟨hl,hh⟩ := H.bounds I hi U hu
    rw [sq]
    exact mul_le_mul_of_nonneg_right hh hl
  rw [mul_assoc]
  simpa only [energy,sum_const,nsmul_eq_mul] using sum_le_sum he

lemma Costs.mixed (H : Costs A s f c B M L) (G : Permutes A) (w : List α) :
    Costs A s (mix A f w) c B M L := by
  have he (I) : ∑ U ∈ orbit A I, mix A f w I U = ∑ U ∈ orbit A I, f I U := by
    simp only [TransitiveReset.mix,div_eq_mul_inv,← sum_mul,sum_add_distrib,G.sum I w (f I)]
    ring
  refine ⟨?_,fun I hi => (he I).trans_le (H.mass _ hi),
    fun I hi h => (he I).trans_le (H.small I hi h)⟩
  intro I hi U hu
  obtain ⟨hl,hh⟩ := H.bounds I hi U hu
  obtain ⟨hl',hh'⟩ := H.bounds I hi _ (advance hu w)
  unfold TransitiveReset.mix
  constructor <;> linarith

omit [Fintype Q] in
lemma Floor.mixed {b : ℚ} {v : ℕ} (H : Floor A s f t b) (w : List α)
    (ht : v+w.length ≤ t) : Floor A s (mix A f w) v b := by
  intro u hu
  have he := H (u++w) (by rw [List.length_append]; omega)
  have he' := H u (by omega)
  simp only [total,TransitiveReset.mix,Automaton.image_append,div_eq_mul_inv,← sum_mul,
    sum_add_distrib] at *
  linarith


/-- Repeatedly mix with a translate exhibiting a large jump. The
identity for the quadratic energy pays for all steps. -/
theorem smooth (G : Permutes A) {b : ℚ} {h J : ℕ} (H : Costs A s f c B M L)
    (ht : Floor A s f (t+h*M) b) (hj : 4 * #s * B * M < h * J) :
    ∃ g, Costs A s g c B M L ∧ Floor A s g t b ∧
      ∀ w : List α, w.length ≤ M → jump A s g w ≤ J := by
  have he : 4 * energy A s f < (h:ℚ)*J := by
    have := show (4:ℚ)*#s*B*M < h*(J:ℚ) by exact_mod_cast hj
    linarith only [this,H.energy_le]
  clear hj
  induction h generalizing f with
  | zero =>
    have h0 : 0 ≤ energy A s f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    simp at he
    linarith
  | succ h ih =>
    by_cases hw : ∀ w : List α, w.length ≤ M → jump A s f w ≤ J
    · exact ⟨f,H,fun w h' => ht w (h'.trans (Nat.le_add_right ..)),hw⟩
    push Not at hw
    obtain ⟨w,hw,hj⟩ := hw
    rw [Nat.succ_mul,← add_assoc] at ht
    apply ih (H.mixed G w) (ht.mixed w (by omega))
    rw [Nat.cast_succ] at he
    linarith only [he,hj,mix_energy G s f w]

end TruthMines.Results.TransitiveReset

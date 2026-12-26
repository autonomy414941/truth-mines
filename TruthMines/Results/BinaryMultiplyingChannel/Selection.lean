module

public import TruthMines.Results.BinaryMultiplyingChannel.Padding

/-!
# Dispatch to a conditional code

The padding words used in the analysis can be fixed in the protocol.
The cost of processing one branch of a partition is at most its frequency
times the conditional cost. Both terminals start this phase with the flags.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {W H Z A B C D X Y : Type} [Fintype W] [Fintype H] [Fintype Z]

theorem Uniform.comp {u : W → H} {v : Z → W} (h : Uniform u) (j : Uniform v) :
    Uniform (u ∘ v) :=
  fun f ↦ (j (f ∘ u)).trans (h f)

/-- Simulate a code on an auxiliary source, fixing the auxiliary input
by averaging. The reconstruction only needs to work off the bad event. -/
theorem Does.simulate [Nonempty Z] {k : ℕ} {ε δ : ℝ} {a : W → A} {b : W → B}
    {x : W → X} {y : W → Y} {p : H → C} {q : H → D}
    (h : Does p q id id k ε) {u : W × Z → H} (hu : Uniform u)
    {bad : W → Prop} (hb : avg (fun w ↦ ind (bad w)) ≤ δ)
    (l : Z → A → C) (r : Z → B → D) (f : A → H → X) (g : B → H → Y)
    (hl : ∀ w z, l z (a w) = p (u (w, z))) (hr : ∀ w z, r z (b w) = q (u (w, z)))
    (hf : ∀ w z, ¬bad w → f (a w) (u (w, z)) = x w)
    (hg : ∀ w z, ¬bad w → g (b w) (u (w, z)) = y w) :
    Does a b x y k (ε + δ) := by
  obtain ⟨m, P, Q, hm, ht, he⟩ := h.pull hu
  rw [loss, avg_prod, avg_comm] at he
  obtain ⟨z, hz⟩ := exists_le_avg
    (α := Z) (f := fun z ↦ avg (fun w ↦ ind
      (P (p (u (w, z))) (q (u (w, z))) ≠ u (w, z) ∨
       Q (p (u (w, z))) (q (u (w, z))) ≠ u (w, z))))
  refine ⟨m, _, _, hm, (ht.pre (l z) (r z)).post f g, le_trans ?_
    (add_le_add (hz.trans he) hb)⟩
  rw [loss, ← avg_add]
  apply avg_mono
  intro w
  rw [hl, hr]
  by_cases h₁ : bad w
  · rw [ind_true h₁]
    exact (ind_le_one _).trans (le_add_of_nonneg_left (ind_nonneg _))
  rw [ind_false h₁, add_zero]
  unfold ind
  split
  next h₂ =>
    split
    · exact le_rfl
    next h₃ =>
      push Not at h₃
      simp [h₃.1, h₃.2, hf w z h₁, hg w z h₁] at h₂
  · split <;> norm_num

variable {Ω Γ J : Type} [Fintype Ω] [Fintype Γ] {n m : ℕ}

def twins (u : Word Ω n → Word Γ m → Word Γ m) (z : Twin Ω n × Twin Γ m) : Twin Γ m :=
  (u z.1.1 z.2.1, u z.1.2 z.2.2)

theorem uniform_twins {u : Word Ω n → Word Γ m → Word Γ m}
    (h : Uniform (fun z : Word Ω n × Word Γ m ↦ u z.1 z.2)) : Uniform (twins u) :=
  (h.prod h).comp (uniform_equiv (Equiv.prodProdProdComm _ _ _ _))

def known (f : Ω → J) (x : Ω → X) (y : Ω → Y) (n : ℕ) :=
  both (samples x y n) (samples f f n)

def branch (P : Ω → Prop) (x : Ω → X) : {w // P w} → X := x ∘ Subtype.val

def portion (P : Ω → Prop) : ℝ := avg (fun w ↦ ind (P w))

open Padding

def part (P : Ω → Prop) (n : ℕ) (w : Twin Ω n) : Twin (Option Ω) n :=
  (select P w.1, select P w.2)

private def prepare (x : Ω → X) (y : Ω → Y) (P : Ω → Prop) (b : J → Prop)
    (z : Twin {w // P w} m) (a : (Word X n × Word Y n) × Twin J n) : Word X m × Word Y m :=
  (pack (b ∘ a.2.1) a.1.1 (branch P x ∘ z.1), pack (b ∘ a.2.2) a.1.2 (branch P y ∘ z.2))

private def restore (_x : Ω → X) (_y : Ω → Y) (P : Ω → Prop) (b : J → Prop)
    (a : (Word X n × Word Y n) × Twin J n) (v : Twin {w // P w} m) : Twin (Option Ω) n :=
  (readSlots (b ∘ a.2.1) (Subtype.val ∘ v.1), readSlots (b ∘ a.2.2) (Subtype.val ∘ v.2))

private def overflow (P : Ω → Prop) (m : ℕ) (w : Twin Ω n) : Prop :=
  m < hits (P ∘ w.1) ∨ m < hits (P ∘ w.2)

private theorem few_overflows [Nonempty Ω] (P : Ω → Prop) {s δ : ℝ}
    (hs : portion P < s) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, avg (fun w : Twin Ω n ↦ ind (overflow P ⌈n * s⌉₊ w)) ≤ δ := by
  filter_upwards [typical (fun w ↦ ind (P w)) hs (half_pos hδ)] with n hn
  let e (w : Word Ω n) := ind (n * s < ∑ i, ind (P (w i)))
  have he (w : Word Ω n) (hw : ⌈n * s⌉₊ < hits (P ∘ w)) : e w = 1 := by
    have hc : (hits (P ∘ w) : ℝ) = ∑ i, ind (P (w i)) := by
      unfold hits
      rw [← sum_boole]
      apply sum_congr rfl
      intro i _
      by_cases h : P (w i) <;> simp [h]
    apply ind_true
    rw [← hc]
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hw)
  rw [avg_prod]
  refine le_trans (b := avg (fun w : Word Ω n ↦ avg (fun v ↦ e w + e v))) ?_ ?_
  · apply avg_mono
    intro w
    apply avg_mono
    intro v
    by_cases h : overflow P ⌈n * s⌉₊ (w, v)
    · rw [ind_true h]
      rcases h with h | h
      · rw [he w h]
        exact le_add_of_nonneg_right (ind_nonneg _)
      · rw [he v h]
        exact le_add_of_nonneg_left (ind_nonneg _)
    · rw [ind_false h]
      exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  · simp only [avg_add (fun _ ↦ _) e, avg_const, avg_add e (fun _ ↦ avg e)]
    change avg e < _ at hn
    linarith


omit [Fintype Ω] in
theorem Joint.restrict {x : Ω → X} {y : Ω → Y} (h : Joint x y) (P : Ω → Prop) :
    Joint (branch P x) (branch P y) :=
  fun _ _ e ↦ Subtype.ext (h e)

private theorem dispatch [Nonempty Ω] (f : Ω → J) (b : J → Prop)
    (x : Ω → X) (y : Ω → Y) [Nonempty {w // (b ∘ f) w}]
    {k : ℕ} {ε δ : ℝ} (h : Does (samples (branch (b ∘ f) x) (branch (b ∘ f) y) m)
      (samples (branch (b ∘ f) y) (branch (b ∘ f) x) m) id id k ε)
    (hb : avg (fun w : Twin Ω n ↦ ind (overflow (b ∘ f) m w)) ≤ δ) :
    Does (known f x y n) (known f y x n) (part (b ∘ f) n) (part (b ∘ f) n) k (ε + δ) := by
  let P := b ∘ f
  apply h.simulate (uniform_twins (uniform_draw P)) hb
    (prepare x y P b) (prepare y x P b) (restore x y P b) (restore y x P b)
  · intro w z
    exact Prod.ext (observe P x w.1 z.1) (observe P y w.2 z.2)
  · intro w z
    exact Prod.ext (observe P y w.1 z.1) (observe P x w.2 z.2)
  all_goals
    intro w z hw
    exact Prod.ext (recover P w.1 z.1 (le_of_not_gt (fun h₀ ↦ hw (.inl h₀))))
      (recover P w.2 z.2 (le_of_not_gt (fun h₀ ↦ hw (.inr h₀))))

theorem Joint.selection [Nonempty Ω] [Fintype X] [Fintype Y]
    {x : Ω → X} {y : Ω → Y} (h : Joint x y) (f : Ω → J) (b : J → Prop) :
    Within (known f x y) (known f y x) (part (b ∘ f)) (part (b ∘ f))
      (portion (b ∘ f) * cost (branch (b ∘ f) x) (branch (b ∘ f) y)) := by
  intro r hr ε hε
  have hp : 0 ≤ portion (b ∘ f) := avg_nonneg fun _ ↦ ind_nonneg _
  have hc := cost_nonneg (branch (b ∘ f) x) (branch (b ∘ f) y)
  by_cases hn : Nonempty {w // (b ∘ f) w}
  · obtain ⟨s, t, hs, ht, hround⟩ := round_budget hp hc hr
    filter_upwards [hround, few_overflows _ hs (half_pos hε),
      (scale_tendsto (hp.trans_lt hs)).eventually
        ((h.restrict (b ∘ f)).optimal t ht _ (half_pos hε))] with n hl hb hm
    obtain ⟨k, hk, j⟩ := hm
    exact ⟨k, hk.trans hl, by simpa using dispatch f b x y j hb⟩
  · have he (w : Ω) : ¬b (f w) := fun hw ↦ hn ⟨⟨w, hw⟩⟩
    filter_upwards with n
    let d : Twin (Option Ω) n := (fun _ ↦ none, fun _ ↦ none)
    have hd (w : Twin Ω n) : d = part (b ∘ f) n w := by
      ext i <;> simp [d, part, select, he]
    have hr' := (mul_nonneg hp hc).trans_lt hr
    exact ⟨0, by simp [mul_nonneg (Nat.cast_nonneg n) hr'.le],
      (does_exact (.done (fun _ ↦ d) (fun _ ↦ d)) hd hd).mono le_rfl hε.le⟩

end TruthMines.BMC

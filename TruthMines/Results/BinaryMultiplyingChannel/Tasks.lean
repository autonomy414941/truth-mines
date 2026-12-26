module

public import TruthMines.Results.BinaryMultiplyingChannel.Conditional

/-!
# Composition of fixed-length communication tasks

All inputs and targets in a task are functions of one hidden, uniformly
distributed sample. This includes paired sources and nonuniform derived
messages. Later phases may act on estimates computed by earlier ones. Error
bounds compose by a union bound under the original distribution.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω Γ A B C D E F X Y : Type} [Fintype Ω] [Fintype Γ]

/-- Joint error on the specified source. -/
def loss (a : Ω → A) (b : Ω → B) (x : Ω → X) (y : Ω → Y)
    (f : A → B → X) (g : A → B → Y) : ℝ :=
  avg fun w ↦ ind (f (a w) (b w) ≠ x w ∨ g (a w) (b w) ≠ y w)

/-- Feasible with at most `k` channel uses and joint error probability `ε`. -/
def Does (a : Ω → A) (b : Ω → B) (x : Ω → X) (y : Ω → Y) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ (l : ℕ) (f : A → B → X) (g : A → B → Y), l ≤ k ∧ Talk l f g ∧ loss a b x y f g ≤ ε

/-- A map between uniform finite sources that preserves averages. -/
def Uniform (u : Γ → Ω) : Prop := ∀ f : Ω → ℝ, avg (fun z ↦ f (u z)) = avg f

variable {a : Ω → A} {b : Ω → B} {x : Ω → X} {y : Ω → Y}
  {c : Ω → C} {d : Ω → D} {k l : ℕ} {ε δ : ℝ}

theorem Does.mono (h : Does a b x y k ε) (hk : k ≤ l) (he : ε ≤ δ) :
    Does a b x y l δ := by
  obtain ⟨m, f, g, hm, t, hl⟩ := h
  exact ⟨m, f, g, hm.trans hk, t, hl.trans he⟩

theorem Does.pull (h : Does a b x y k ε) {u : Γ → Ω} (hu : Uniform u) :
    Does (a ∘ u) (b ∘ u) (x ∘ u) (y ∘ u) k ε := by
  obtain ⟨m, f, g, hm, t, hl⟩ := h
  refine ⟨m, f, g, hm, t, ?_⟩
  exact (hu (fun w ↦ ind (f (a w) (b w) ≠ x w ∨ g (a w) (b w) ≠ y w))).le.trans hl

theorem Does.pre (h : Does a b x y k ε) (u : C → A) (v : D → B)
    (hu : ∀ w, u (c w) = a w) (hv : ∀ w, v (d w) = b w) :
    Does c d x y k ε := by
  obtain ⟨m, f, g, hm, t, hl⟩ := h
  exact ⟨m, _, _, hm, t.pre u v, by simpa only [loss, hu, hv] using hl⟩

theorem Does.post (h : Does a b x y k ε) (u : A → X → C) (v : B → Y → D)
    (hu : ∀ w, u (a w) (x w) = c w) (hv : ∀ w, v (b w) (y w) = d w) :
    Does a b c d k ε := by
  obtain ⟨m, f, g, hm, t, hl⟩ := h
  refine ⟨m, _, _, hm, t.post u v, le_trans ?_ hl⟩
  apply avg_mono
  intro w
  by_cases he : f (a w) (b w) ≠ x w ∨ g (a w) (b w) ≠ y w
  · rw [ind_true he]
    exact ind_le_one _
  push Not at he
  simp [he.1, he.2, hu, hv, ind]

theorem Does.trans (h : Does a b x y k ε) (j : Does x y c d l δ) :
    Does a b c d (k + l) (ε + δ) := by
  obtain ⟨m, f, g, hm, t, hl⟩ := h
  obtain ⟨n, p, q, hn, s, hj⟩ := j
  refine ⟨m + n, _, _, add_le_add hm hn, t.thenDo s, le_trans ?_ (add_le_add hl hj)⟩
  unfold loss
  rw [← avg_add]
  apply avg_mono
  intro w
  by_cases he : f (a w) (b w) ≠ x w ∨ g (a w) (b w) ≠ y w
  · rw [ind_true he]
    exact (ind_le_one _).trans (le_add_of_nonneg_right (ind_nonneg _))
  rw [ind_false he, zero_add]
  push Not at he
  simp [he.1, he.2]

theorem Does.parallel (h : Does a b x y k ε) (j : Does a b c d l δ) :
    Does a b (both x c) (both y d) (k + l) (ε + δ) := by
  obtain ⟨m, f, g, hm, t, hl⟩ := h
  obtain ⟨n, p, q, hn, s, hj⟩ := j
  refine ⟨m + n, _, _, add_le_add hm hn, t.parallel s, le_trans ?_ (add_le_add hl hj)⟩
  unfold loss
  rw [← avg_add]
  apply avg_mono
  intro w
  by_cases he : f (a w) (b w) ≠ x w ∨ g (a w) (b w) ≠ y w
  · rw [ind_true he]
    exact (ind_le_one _).trans (le_add_of_nonneg_right (ind_nonneg _))
  rw [ind_false he, zero_add]
  push Not at he
  simp [he.1, he.2, both]

theorem does_exact {f : A → B → X} {g : A → B → Y} (h : Talk k f g)
    (hx : ∀ w, f (a w) (b w) = x w) (hy : ∀ w, g (a w) (b w) = y w) :
    Does a b x y k 0 := by
  refine ⟨k, f, g, le_rfl, h, ?_⟩
  simp [loss, hx, hy, ind, avg]

/-- Asymptotic cost of a sequence of tasks. -/
def Within {W : ℕ → Type} [∀ n, Fintype (W n)] {A B X Y : ℕ → Type}
    (a : ∀ n, W n → A n) (b : ∀ n, W n → B n)
    (x : ∀ n, W n → X n) (y : ∀ n, W n → Y n) (r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, (k : ℝ) ≤ n * s ∧ Does (a n) (b n) (x n) (y n) k ε

section

variable {W : ℕ → Type} [∀ n, Fintype (W n)] {U V X Y C D : ℕ → Type}
  {i : ∀ n, W n → U n} {j : ∀ n, W n → V n}
  {p : ∀ n, W n → X n} {q : ∀ n, W n → Y n}
  {u : ∀ n, W n → C n} {v : ∀ n, W n → D n}
  {r s : ℝ}

theorem Within.nonneg (h : Within i j p q r) : 0 ≤ r := by
  by_contra! hneg
  -- A strictly intermediate negative slope rules out even a zero-length code.
  obtain ⟨t, ht, ht'⟩ := exists_between hneg
  obtain ⟨m, hm, l, hl, _⟩ := ((eventually_gt_atTop 0).and (h t ht 1 one_pos)).exists
  exact (not_lt.mpr (Nat.cast_nonneg l)) (hl.trans_lt
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm) ht'))

theorem Within.trans (h : Within i j p q r) (l : Within p q u v s) :
    Within i j u v (r + s) := by
  intro t ht ε hε
  obtain ⟨z, hz, hz'⟩ := exists_between (show r < t - s by linarith)
  filter_upwards [h z hz _ (half_pos hε), l (t - z) (by linarith) _ (half_pos hε)]
    with n hn hm
  obtain ⟨k, hk, h₁⟩ := hn
  obtain ⟨m, hm, h₂⟩ := hm
  exact ⟨k + m, by push_cast; nlinarith, by simpa using h₁.trans h₂⟩

theorem Within.parallel (h : Within i j p q r) (l : Within i j u v s) :
    Within i j (fun n ↦ both (p n) (u n)) (fun n ↦ both (q n) (v n)) (r + s) := by
  intro t ht ε hε
  obtain ⟨z, hz, hz'⟩ := exists_between (show r < t - s by linarith)
  filter_upwards [h z hz _ (half_pos hε), l (t - z) (by linarith) _ (half_pos hε)]
    with n hn hm
  obtain ⟨k, hk, h₁⟩ := hn
  obtain ⟨m, hm, h₂⟩ := hm
  exact ⟨k + m, by push_cast; nlinarith, by simpa using h₁.parallel h₂⟩

theorem Within.post (h : Within i j p q r)
    (f : ∀ n, U n → X n → C n) (g : ∀ n, V n → Y n → D n)
    (hf : ∀ n z, f n (i n z) (p n z) = u n z)
    (hg : ∀ n z, g n (j n z) (q n z) = v n z) : Within i j u v r := by
  intro t ht ε hε
  filter_upwards [h t ht ε hε] with n hn
  obtain ⟨k, hk, h₁⟩ := hn
  exact ⟨k, hk, h₁.post (f n) (g n) (hf n) (hg n)⟩

theorem Within.pre (h : Within u v p q r)
    (f : ∀ n, U n → C n) (g : ∀ n, V n → D n)
    (hf : ∀ n z, f n (i n z) = u n z)
    (hg : ∀ n z, g n (j n z) = v n z) : Within i j p q r := by
  intro t ht ε hε
  filter_upwards [h t ht ε hε] with n hn
  obtain ⟨k, hk, h₁⟩ := hn
  exact ⟨k, hk, h₁.pre (f n) (g n) (hf n) (hg n)⟩

end
end TruthMines.BMC

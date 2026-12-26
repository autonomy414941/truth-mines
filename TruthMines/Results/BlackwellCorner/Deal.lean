module

public import TruthMines.Results.BlackwellCorner.Trade

/-!
# Closure of rate triples under approximation

The slack pays for integer rounding and for allocating a conditional
subblock slightly larger than its mean length.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical

variable {W : ℕ → Type} [∀ n, Fintype (W n)] {A B C D X Y : ℕ → Type}
  {P : Point} {a : ∀ n, W n → A n} {b : ∀ n, W n → B n}
  {c : ∀ n, W n → C n} {d : ∀ n, W n → D n}
  {x : ∀ n, W n → X n} {y : ∀ n, W n → Y n}
  {r s t r' s' t' : ℝ}

def Deal (P : Point) (a : ∀ n, W n → A n) (b : ∀ n, W n → B n)
    (x : ∀ n, W n → X n) (y : ∀ n, W n → Y n) (t r s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Trade P a b x y (t+ε) (r-ε) (s-ε)

theorem Trade.deal (h : Trade P a b x y t r s) : Deal P a b x y t r s :=
  fun _ hε ↦ h.mono (by linarith) (by linarith) (by linarith)

theorem Deal.mono (h : Deal P a b x y t r s) (ht : t ≤ t') (hr : r' ≤ r) (hs : s' ≤ s) :
    Deal P a b x y t' r' s' :=
  fun ε hε ↦ (h ε hε).mono (by linarith) (by linarith) (by linarith)

theorem Deal.close (h : ∀ ε : ℝ, 0 < ε → Deal P a b x y (t+ε) (r-ε) (s-ε)) :
    Deal P a b x y t r s :=
  fun _ hε ↦ (h _ (half_pos hε) _ (half_pos hε)).mono (by linarith) (by linarith) (by linarith)

theorem Deal.pre (h : Deal P a b x y t r s)
    (f : ∀ n, C n → A n) (g : ∀ n, D n → B n)
    (hf : ∀ n w, f n (c n w) = a n w) (hg : ∀ n w, g n (d n w) = b n w) :
    Deal P c d x y t r s :=
  fun ε hε ↦ (h ε hε).pre f g hf hg

theorem Deal.post (h : Deal P a b x y t r s)
    (f : ∀ n, A n → X n → C n) (g : ∀ n, B n → Y n → D n)
    (hf : ∀ n w, f n (a n w) (x n w) = c n w)
    (hg : ∀ n w, g n (b n w) (y n w) = d n w) :
    Deal P a b c d t r s :=
  fun ε hε ↦ (h ε hε).post f g hf hg

theorem Deal.pull {H : ℕ → Type} [∀ n, Fintype (H n)]
    (h : Deal P a b x y t r s) {v : ∀ n, H n → W n} (hv : ∀ n, Uniform (v n)) :
    Deal P (fun n ↦ a n ∘ v n) (fun n ↦ b n ∘ v n)
      (fun n ↦ x n ∘ v n) (fun n ↦ y n ∘ v n) t r s :=
  fun ε hε ↦ (h ε hε).pull hv

theorem Deal.trans (h : Deal P a b x y t r s) (j : Deal P x y c d t' r' s') :
    Deal P a b c d (t+t') (r+r') (s+s') :=
  fun _ hε ↦ ((h _ (half_pos hε)).trans (j _ (half_pos hε))).mono
    (by linarith) (by linarith) (by linarith)

theorem Deal.parallel (h : Deal P a b x y t r s) (j : Deal P a b c d t' r' s') :
    Deal P a b (fun n ↦ both (x n) (c n)) (fun n ↦ both (y n) (d n))
      (t+t') (r+r') (s+s') :=
  fun _ hε ↦ ((h _ (half_pos hε)).parallel (j _ (half_pos hε))).mono
    (by linarith) (by linarith) (by linarith)

theorem Deal.sum {J : Type} (e : ∀ n, C n) {v : J → ∀ n, W n → C n}
    {u l m : J → ℝ} (h : ∀ j, Deal P a b (v j) (v j) (u j) (l j) (m j)) (I : Finset J) :
    Deal P a b (fun n w j ↦ if j ∈ I then v j n w else e n)
      (fun n w j ↦ if j ∈ I then v j n w else e n)
      (∑ j ∈ I, u j) (∑ j ∈ I, l j) (∑ j ∈ I, m j) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, ↓reduceIte, sum_empty]
    exact (Trade.localPair (fun n _ _ ↦ e n) (fun n _ _ ↦ e n)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).deal
  | @insert j I hj ih =>
    rw [sum_insert hj, sum_insert hj, sum_insert hj]
    apply ((h j).parallel ih).post
      (fun _ _ z i ↦ if i = j then z.1 else z.2 i)
      (fun _ _ z i ↦ if i = j then z.1 else z.2 i)
    all_goals
      intro n w
      funext i
      by_cases hi : i = j <;> simp [hi, both]

end TruthMines.BMC.Corner

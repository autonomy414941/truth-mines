-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Frame

/-!
# Legal encodings after finitely many layers

The equality between a header answer and the difference of its two occupied
slots must hold in the final variant. Stratification lets us evaluate old
headers on the final board.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle
open Finset
noncomputable section
variable {I H W : Type}

def Stratified (r : H → ℕ) (g : Rule I H W) : Prop :=
  ∀ h u v, (∀ a : Addr I H W, age r a.1 < r h + 1 → u a = v a) → g h u = g h v

def HasRow (v : Bits I H W) (i : I) : Prop := ∃ w : W, v (.inl i,w) = true

def HasSlot (v : Bits I H W) (h : H) (q : Bool) : Prop :=
  ∃ w : W, v (.inr (h,q),w) = true

/-- Exactly one row, named by i, lacks an occupied position. Each occupied
cell has a unique word. Every header decodes on the same final assignment. -/
structure Legal (g : Rule I H W) (v : Bits I H W) (i : I) : Prop where
  rows : ∀ j, HasRow v j ↔ j ≠ i
  unique : ∀ a : Cell I H, ∀ w w', v (a,w) = true → v (a,w') = true → w = w'
  decode : ∀ h, g h v = true ↔ HasSlot v h false ∧ ¬ HasSlot v h true

namespace Frame

variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype W] [DecidableEq W]
  (r : H → ℕ) (g : Rule I H W) (δ : ℝ)

def build : ℕ → Frame I H W
  | 0 => raw
  | n+1 => (build n).advance r n g δ

theorem build_correct [Nonempty W] (hd : 1 / (Fintype.card W : ℝ) ≤ δ) (n : ℕ) :
    Correct r n δ (build r g δ n) := by
  induction n with
  | zero => exact raw_correct r hd
  | succ n ih => exact ih.step g hd

lemma raw_at (n : ℕ) (x : WordMap I H W) (i j : I) (w : W) :
    (build r g δ n).alt x i (.inl j,w) =
      if j = i then false else matchWord (x (.inl j)) w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

lemma frozen {t n : ℕ} (ht : t ≤ n) (x : WordMap I H W) (i : I) (a : Addr I H W)
    (ha : age r a.1 < t+1) :
    (build r g δ n).alt x i a = (build r g δ t).alt x i a := by
  induction n, ht using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rcases a with ⟨j|⟨u,p⟩,w⟩
    · exact ih
    · have hn : r u ≠ n := by simp only [age] at ha; omega
      rw [build]
      simp only [advance, hn, ite_false]
      exact ih

lemma written {h : H} {n : ℕ} (hh : r h < n) (x : WordMap I H W)
    (i : I) (q : Bool) (w : W) :
    let f := build r g δ (r h)
    (build r g δ n).alt x i (.inr (h,q),w) =
      (variantSlot (g h (f.alt x i)) (f.fall g x i h) δ q && matchWord (x (.inr (h,q))) w) := by
  rw [frozen r g δ (Nat.succ_le_of_lt hh) x i _ (by simp [age]), build]
  simp [advance]

theorem legal (hg : Stratified r g) {n : ℕ} (hr : ∀ h, r h < n)
    (x : WordMap I H W) (i : I) : Legal g ((build r g δ n).alt x i) i := by
  constructor
  · intro j
    unfold HasRow
    by_cases h : j = i
    · simp [raw_at, h]
    · simp [raw_at, h, matchWord]
  · rintro (j|⟨h,q⟩) w w' hw hw'
    · by_cases h : j = i
      · simp [raw_at, h] at hw
      · simp only [raw_at, h, ite_false, matchWord, decide_eq_true_eq] at hw hw'
        exact hw.symm.trans hw'
    · simp only [written r g δ (hr h), Bool.and_eq_true, matchWord, decide_eq_true_eq] at hw hw'
      exact hw.2.symm.trans hw'.2
  · intro h
    let f := build r g δ (r h)
    have hs (q : Bool) : HasSlot ((build r g δ n).alt x i) h q ↔
        variantSlot (g h (f.alt x i)) (f.fall g x i h) δ q = true := by
      simp [HasSlot, written r g δ (hr h), matchWord, f]
    have he : g h ((build r g δ n).alt x i) = g h (f.alt x i) :=
      hg h _ _ (fun a ha ↦ frozen r g δ (hr h).le x i a ha)
    rw [hs, hs, he]
    have hdec := variant_decodes (g h (f.alt x i)) (f.fall g x i h) δ
    have hiff := congrArg (fun b ↦ b = true) hdec
    simpa only [Bool.and_eq_true, Bool.not_eq_true, Bool.not_eq_true'] using
      (Iff.of_eq hiff.symm)

end Frame
end
end TruthMines.Results.BooleanOracle

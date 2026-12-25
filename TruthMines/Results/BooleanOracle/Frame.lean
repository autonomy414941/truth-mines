-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Slots

/-!
# Layered coding on a fixed random board

Every cell has one independent location word, whether occupied or empty.
Raw cells are indexed by rows. Each header has a pair of further cells.
Words are taken in a common finite alphabet, which can be padded with fixed
bits in longer addresses.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section
variable {I H W : Type}

abbrev Cell (I H : Type) := I ⊕ (H × Bool)
abbrev WordMap (I H W : Type) := Cell I H → W
abbrev Addr (I H W : Type) := Cell I H × W
abbrev Bits (I H W : Type) := Addr I H W → Bool
abbrev Rule (I H W : Type) := H → Bits I H W → Bool

def age (r : H → ℕ) : Cell I H → ℕ
  | .inl _ => 0
  | .inr (h,_) => r h + 1

def Agree (r : H → ℕ) (n : ℕ) (x y : WordMap I H W) : Prop :=
  ∀ a, age r a < n → x a = y a

structure Frame (I H W : Type) where
  ref : WordMap I H W → Bits I H W
  alt : WordMap I H W → I → Bits I H W
  mask : WordMap I H W → Cell I H → Finset I

namespace Frame

/-- A raw board with the named row omitted in each variant. -/
def raw [DecidableEq I] [DecidableEq W] : Frame I H W where
  ref x a := match a.1 with
    | .inl i => matchWord (x (.inl i)) a.2
    | .inr _ => false
  alt x i a := match a.1 with
    | .inl j => if j = i then false else matchWord (x (.inl j)) a.2
    | .inr _ => false
  mask _ a := match a with
    | .inl i => {i}
    | .inr _ => ∅

variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype W] [DecidableEq W] [Nonempty W]
  {F : Frame I H W} {r : H → ℕ} {n : ℕ} {δ : ℝ}

structure Correct (r : H → ℕ) (n : ℕ) (δ : ℝ) (F : Frame I H W) : Prop where
  triangular : ∀ x y a, Agree r (age r a) x y → F.mask x a = F.mask y a
  ref_dep : ∀ x y, Agree r (n+1) x y → F.ref x = F.ref y
  alt_dep : ∀ x y, Agree r (n+1) x y → F.alt x = F.alt y
  risk : Accurate F.mask F.ref F.alt δ

omit [DecidableEq W] [Nonempty W] in
theorem Correct.ordered (h : Correct r n δ F) : Triangular F.mask := ⟨age r, h.triangular⟩

theorem raw_correct (r : H → ℕ) (hd : 1 / (Fintype.card W : ℝ) ≤ δ) :
    Correct (I := I) (W := W) r 0 δ raw := by
  have hz : 0 ≤ δ := le_trans (by positivity) hd
  constructor
  · intro x y a _
    rfl
  · intro x y he
    funext a
    rcases a with ⟨i|b,w⟩
    · simp only [raw, he (.inl i) (by simp [age])]
    · rfl
  · intro x y he
    funext i a
    rcases a with ⟨j|b,w⟩
    · simp only [raw, he (.inl j) (by simp [age])]
    · rfl
  · intro x i a
    rcases a with ⟨j|b,w⟩
    · by_cases h : i = j
      · subst j
        simp only [raw, replace_one, mem_singleton, ite_true]
        have he : ∀ b, miss false b = yes b := by intro b; cases b <;> simp [miss]
        simp only [he, location_uniform]
        exact hd
      · simp only [raw, replace_one, mem_singleton, h, Ne.symm h, ite_false, miss_same,
          Fintype.expect_const]
        exact hz
    · simpa only [raw, miss_same, Fintype.expect_const] using hz

def fall (F : Frame I H W) (g : Rule I H W) (x : WordMap I H W) (i : I) (h : H) : ℝ :=
  meanOn F.mask (fun z ↦ yes (!(g h (F.ref z)))) x {i}

def cover (F : Frame I H W) (g : Rule I H W) (δ : ℝ) (x : WordMap I H W)
    (i : I) (h : H) (q : Bool) : Bool :=
  hideSlot (g h (F.alt x i)) (F.fall g x i h) δ q

def advance (F : Frame I H W) (r : H → ℕ) (n : ℕ) (g : Rule I H W) (δ : ℝ) :
    Frame I H W where
  ref x a := match a.1 with
    | .inl _ => F.ref x a
    | .inr (h,q) => if r h = n then
        refSlot (g h (F.ref x)) q && matchWord (x (.inr (h,q))) a.2 else F.ref x a
  alt x i a := match a.1 with
    | .inl _ => F.alt x i a
    | .inr (h,q) => if r h = n then
        variantSlot (g h (F.alt x i)) (F.fall g x i h) δ q &&
          matchWord (x (.inr (h,q))) a.2 else F.alt x i a
  mask x a := match a with
    | .inl _ => F.mask x a
    | .inr (h,q) => if r h = n then
        univ.filter (fun i ↦ F.cover g δ x i h q) else F.mask x a

omit [DecidableEq W] [Nonempty W] in
lemma Correct.fall_dep (hf : Correct r n δ F) (g : Rule I H W)
    {x y : WordMap I H W} (he : Agree r (n+1) x y) (i : I) (h : H) :
    F.fall g x i h = F.fall g y i h := by
  unfold fall meanOn
  apply expect_congr rfl
  intro z _
  have he' : Agree r (n+1) (replace F.mask x z {i}) (replace F.mask y z {i}) := by
    intro a ha
    have ht := hf.triangular x y a (fun b hb ↦ he b (hb.trans ha))
    simp only [replace_one, ht, he a ha]
  simp only [hf.ref_dep _ _ he']

omit [DecidableEq W] [Nonempty W] in
lemma Correct.cover_dep (hf : Correct r n δ F) (g : Rule I H W)
    {x y : WordMap I H W} (he : Agree r (n+1) x y) (i : I) (h : H) (q : Bool) :
    F.cover g δ x i h q = F.cover g δ y i h q := by
  rw [cover, cover, hf.fall_dep g he, hf.alt_dep _ _ he]

omit [Nonempty W] in
lemma Correct.ref_replace (hf : Correct r n δ F) (g : Rule I H W)
    (x y : WordMap I H W) (i : I) :
    F.ref (replace (F.advance r n g δ).mask x y {i}) = F.ref (replace F.mask x y {i}) := by
  apply hf.ref_dep
  rintro (j|⟨h,q⟩) ha
  · rfl
  · have hne : r h ≠ n := by simp only [age] at ha; omega
    simp only [replace_one, advance, hne, ite_false]

omit [Nonempty W] in
lemma fresh_replace (F : Frame I H W) (g : Rule I H W)
    (x y : WordMap I H W) (i : I) {h : H} (hh : r h = n) (q : Bool) (w : W) :
    matchWord (replace (F.advance r n g δ).mask x y {i} (.inr (h,q))) w =
      if F.cover g δ x i h q then matchWord (y (.inr (h,q))) w
      else matchWord (x (.inr (h,q))) w := by
  simp only [replace_one, advance, hh, ite_true, mem_filter, mem_univ, true_and]
  split <;> rfl

theorem Correct.step (hf : Correct r n δ F) (g : Rule I H W)
    (hd : 1 / (Fintype.card W : ℝ) ≤ δ) :
    Correct r (n+1) δ (F.advance r n g δ) := by
  have hz : 0 ≤ δ := (by positivity : (0 : ℝ) ≤ 1 / Fintype.card W).trans hd
  constructor
  · rintro x y (j|⟨h,q⟩) he
    · exact hf.triangular _ _ (.inl j) he
    · by_cases hr : r h = n
      · simp only [age, hr] at he
        simp only [advance, hr, ite_true]
        ext i
        simp only [mem_filter, hf.cover_dep g he]
      · simp only [advance, hr, ite_false]
        exact hf.triangular _ _ _ he
  · intro x y he
    have he' : Agree r (n+1) x y := fun a ha ↦ he a (by omega)
    funext addr
    rcases addr with ⟨j|⟨h,q⟩,w⟩
    · simp only [advance, hf.ref_dep _ _ he']
    · by_cases hr : r h = n
      · have hw := he (.inr (h,q)) (by simp [age,hr])
        simp only [advance, hr, ite_true, hw, hf.ref_dep _ _ he']
      · simp only [advance, hr, ite_false, hf.ref_dep _ _ he']
  · intro x y he
    have he' : Agree r (n+1) x y := fun a ha ↦ he a (by omega)
    funext i addr
    rcases addr with ⟨j|⟨h,q⟩,w⟩
    · simp only [advance, hf.alt_dep _ _ he']
    · by_cases hr : r h = n
      · have hw := he (.inr (h,q)) (by simp [age,hr])
        simp only [advance, hr, ite_true, hw, hf.alt_dep _ _ he', hf.fall_dep g he']
      · simp only [advance, hr, ite_false, hf.alt_dep _ _ he']
  · rintro x i ⟨j|⟨h,q⟩,w⟩
    · change (𝔼 y, miss (F.alt x i (.inl j,w))
        (F.ref (replace (F.advance r n g δ).mask x y {i}) (.inl j,w))) ≤ δ
      simp only [hf.ref_replace g]
      exact hf.risk x i _
    · by_cases hr : r h = n
      · have hprob : (𝔼 y : WordMap I H W, yes (matchWord (y (.inr (h,q))) w)) ≤ δ :=
          (location_uniform _ _).le.trans hd
        have hs := slot_risk (u := F.fall g x i h) (g h (F.alt x i)) q
          (matchWord (x (.inr (h,q))) w)
          (fun y ↦ g h (F.ref (replace F.mask x y {i})))
          (fun y ↦ matchWord (y (.inr (h,q))) w) rfl hz hprob
        refine le_trans (le_of_eq ?_) hs
        apply expect_congr rfl
        intro y _
        let z := replace (F.advance r n g δ).mask x y {i}
        simp only [advance, hr, ite_true]
        change miss (variantSlot (g h (F.alt x i)) (F.fall g x i h) δ q &&
          matchWord (x (.inr (h,q))) w)
          (refSlot (g h (F.ref z)) q && matchWord (z (.inr (h,q))) w) = _
        unfold z
        rw [hf.ref_replace g, fresh_replace F g x y i hr]
        rfl
      · refine le_trans (le_of_eq ?_) (hf.risk x i (.inr (h,q),w))
        apply expect_congr rfl
        intro y _
        simp only [advance, hr, ite_false]
        change miss (F.alt x i _) (F.ref (replace (F.advance r n g δ).mask x y {i}) _) = _
        rw [hf.ref_replace g]

end Frame
end
end TruthMines.Results.BooleanOracle

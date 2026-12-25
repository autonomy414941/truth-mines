-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Network

/-!
# Bounding the effect of a row deletion through the network

The per-address bound and the overlap of the masks advance together. Only
statistics of the reference as a function of the words need to be controlled.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section

variable {I H W Q : Type}

abbrev Checks (I H W Q : Type) := Q → Bits I H W → Bool
abbrev Headers (I H W Q : Type) := H → (Addr I H W ⊕ Q → Bool) → Bool

def compose (C : Checks I H W Q) (G : Headers I H W Q) : Rule I H W :=
  fun h v ↦ G h (augment C v)

structure Short (T : ℕ) (C : Checks I H W Q) (G : Headers I H W Q) : Prop where
  checks : ∀ q, PositiveQuery T (C q)
  headers : ∀ h, FullQuery T (G h)

def Close [Fintype I] {U : Type} (b : U → Bool) (v : I → U → Bool) (B : ℝ) : Prop :=
  ∀ a, ∑ i, miss (b a) (v i a) ≤ B

theorem count_true [Fintype I] (f : I → Bool) :
    ((univ.filter (fun i ↦ f i)).card : ℝ) = ∑ i, yes (f i) := by
  simp only [yes, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- An integer form of the bounds for a single layer. R is the reciprocal
of the permitted per-address error. -/
def noise (d l : ℕ) := 6 * (d*l)^3 + 1

def limit (d T R l : ℕ) := T*l + R * noise d l

def layers (d T R : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let l := layers d T R n
           l + T * limit d T R l + R * noise d l

lemma layers_pos (d T R n : ℕ) : 0 < layers d T R n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [layers]; exact Nat.lt_of_lt_of_le ih (by omega)

lemma tolerance {T R : ℕ} (hr : T+1 ≤ R) :
    0 < 1 / (R : ℝ) ∧ (T : ℝ) * (1 / R) + 1 / R ≤ 1 := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, mul_one, ← add_div, div_le_one hp]
  exact_mod_cast hr

lemma limit_real {d T R l : ℕ} (ht : 1 ≤ T) :
    max (l : ℝ) (T * (l : ℝ) + (noise d l : ℝ) / (1 / R)) = (limit d T R l : ℝ) := by
  have hm : l ≤ limit d T R l :=
    le_trans (Nat.le_mul_of_pos_left l ht) (Nat.le_add_right _ _)
  have he : T * (l : ℝ) + (noise d l : ℝ) / (1 / R) = (limit d T R l : ℝ) := by
    rw [one_div, div_inv_eq_mul, mul_comm (noise d l : ℝ)]
    simp [limit]
  rw [he, max_eq_right (by exact_mod_cast hm)]

namespace Frame

variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [Fintype W]
  {F : Frame I H W} {r : H → ℕ} {T n l : ℕ} {δ S : ℝ}
  {C : Checks I H W Q} {G : Headers I H W Q} {x : WordMap I H W}

structure Small (F : Frame I H W) (x : WordMap I H W) (l : ℕ) : Prop where
  overlap : Overlap F.mask x l
  direct : Close (F.ref x) (F.alt x) l

structure Stable (F : Frame I H W) (x : WordMap I H W)
    (C : Checks I H W Q) (g : Rule I H W) (S : ℝ) : Prop where
  checks : ∀ q, ∑ i, shock F.mask (fun z ↦ yes (C q (F.ref z))) x i ≤ S
  slots : ∀ h, ∑ i, shock F.mask (fun z ↦ yes (!g h (F.ref z))) x i ≤ S

omit [Fintype H] [DecidableEq H] [Fintype W] in
theorem raw_small [DecidableEq W] (x : WordMap I H W) : Small raw x 1 := by
  constructor
  · rintro (j|h) <;> simp [raw]
  · rintro ⟨j|h,w⟩
    · have hk (i : I) : miss (matchWord (x (.inl j)) w)
          (if j = i then false else matchWord (x (.inl j)) w) ≤ if j = i then 1 else 0 := by
        by_cases he : j = i
        · simpa [he, miss] using
            (show (if matchWord (x (.inl j)) w = false then (0:ℝ) else 1) ≤ 1 from
              by split <;> norm_num)
        · simp [he]
      exact (sum_le_sum (s := univ) (fun i _ ↦ hk i)).trans (by simp)
    · simp [raw]

def charge (F : Frame I H W) (g : Rule I H W) (δ : ℝ) (x : WordMap I H W)
    (h : H) (i : I) : ℝ :=
  miss (g h (F.ref x)) (g h (F.alt x i)) +
    shock F.mask (fun z ↦ yes (!g h (F.ref z))) x i / δ

variable [Nonempty W]

theorem Small.charge (hs : Small F x l) (hf : Correct r n δ F)
    (hu : Short T C G) (ha : Stable F x C (compose C G) S)
    (hd : 0 < δ) (hgap : (T : ℝ) * δ + δ ≤ 1) (h : H) :
    ∑ i, F.charge (compose C G) δ x h i ≤
      (T : ℝ) * max (l : ℝ) (T * (l : ℝ) + S/δ) + S/δ := by
  unfold Frame.charge
  simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul]
  exact add_le_add (header_mass hu.checks (hu.headers h) hf.risk hd hgap
    (by positivity : (0:ℝ) ≤ l) hs.direct ha.checks)
    (div_le_div_of_nonneg_right (ha.slots h) hd.le)

theorem Small.enlarged (hs : Small F x l) (hf : Correct r n δ F)
    (hu : Short T C G) (ha : Stable F x C (compose C G) S)
    (hd : 0 < δ) (hgap : (T : ℝ) * δ + δ ≤ 1) :
    Close (augment C (F.ref x)) (fun i ↦ augment C (F.alt x i))
      (max (l : ℝ) (T * (l : ℝ) + S/δ)) := by
  rintro (a|q)
  · exact (hs.direct a).trans (le_max_left _ _)
  · exact ((hu.checks q).mass hf.risk hd hgap (by positivity : (0:ℝ) ≤ l)
      hs.direct (ha.checks q)).trans (le_max_right _ _)

variable [DecidableEq W]

omit [Nonempty W] in
theorem Small.advance {g : Rule I H W} {b : ℕ} (hs : Small F x l)
    (r : H → ℕ) (n : ℕ) (hl : l ≤ b) (hd : 0 < δ)
    (hb : ∀ h, ∑ i, F.charge g δ x h i ≤ b) :
    Small (F.advance r n g δ) x b := by
  constructor
  · rintro (j|⟨h,q⟩)
    · exact (hs.overlap (.inl j)).trans hl
    · by_cases he : r h = n
      · simp only [Frame.advance, he, ite_true]
        apply Nat.cast_le (α := ℝ) |>.mp
        rw [count_true]
        refine le_trans (sum_le_sum ?_) (hb h)
        intro i _
        exact (slot_charge (g h (F.alt x i)) (g h (F.ref x)) q (F.fall g x i h) hd).1
      · simp only [Frame.advance, he, ite_false]
        exact (hs.overlap _).trans hl
  · rintro ⟨j|⟨h,q⟩,w⟩
    · exact (hs.direct (.inl j,w)).trans (by exact_mod_cast hl)
    · by_cases he : r h = n
      · simp only [Frame.advance, he, ite_true]
        refine le_trans (sum_le_sum ?_) (hb h)
        intro i _
        exact address_charge (g h (F.alt x i)) (g h (F.ref x)) q
          (matchWord (x (.inr (h,q))) w) (F.fall g x i h) hd
      · simp only [Frame.advance, he, ite_false]
        exact (hs.direct _).trans (by exact_mod_cast hl)

theorem Small.step {d R : ℕ}
    (hs : Small F x (layers d T R n)) (hf : Correct r n (1 / R) F)
    (hu : Short T C G) (ha : Stable F x C (compose C G) (noise d (layers d T R n)))
    (ht : 1 ≤ T) (hr : T+1 ≤ R) :
    Small (F.advance r n (compose C G) (1 / R)) x (layers d T R (n+1)) := by
  obtain ⟨hd,hgap⟩ := tolerance hr
  apply hs.advance r n (by simp only [layers]; omega) hd
  intro h
  refine (hs.charge hf hu ha hd hgap h).trans ?_
  rw [limit_real ht, one_div, div_inv_eq_mul, mul_comm (noise d (layers d T R n) : ℝ)]
  simp only [layers]
  push_cast
  exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl

end Frame
end
end TruthMines.Results.BooleanOracle

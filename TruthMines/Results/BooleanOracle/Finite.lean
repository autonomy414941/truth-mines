-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Propagation

/-!
# A common choice of words for all short queries and all coding layers

Only ordinary reference computations enter the approximation hypothesis.
The approximants need not describe a mask or a variant, and the reference
itself need not be a legal variant.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section
variable {I H W Q : Type} [DecidableEq W]

/-- No hidden sets, conditional expectations or variants occur here. -/
def reference (r : H → ℕ) (g : Rule I H W) : ℕ → WordMap I H W → Bits I H W
  | 0 => fun x a ↦ match a.1 with
    | .inl j => matchWord (x (.inl j)) a.2
    | .inr _ => false
  | n+1 => fun x a ↦ match a.1 with
    | .inl _ => reference r g n x a
    | .inr (h,q) => if r h = n then
        refSlot (g h (reference r g n x)) q && matchWord (x (.inr (h,q))) a.2
      else reference r g n x a

abbrev Test (J : ℕ) (Q H : Type) := Fin (J+1) × (Q ⊕ H)

def probe {J : ℕ} (r : H → ℕ) (C : Checks I H W Q) (g : Rule I H W)
    (j : Test J Q H) : WordMap I H W → ℝ := fun x ↦
  let v := reference r g j.1.val x
  match j.2 with
  | .inl q => yes (C q v)
  | .inr h => yes (!g h v)

lemma binary_probe {J : ℕ} (r : H → ℕ) (C : Checks I H W Q) (g : Rule I H W)
    (j : Test J Q H) (x : WordMap I H W) :
    probe r C g j x = 0 ∨ probe r C g j x = 1 := by
  rcases j with ⟨k,q|h⟩ <;> exact yes_bool _

variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [Fintype W]
  {J d T R : ℕ} {r : H → ℕ} {C : Checks I H W Q} {G : Headers I H W Q}

lemma Frame.ref_eq (r : H → ℕ) (g : Rule I H W) (δ : ℝ) (n : ℕ) :
    (build r g δ n).ref = reference r g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x a
    rcases a with ⟨j|⟨h,q⟩,w⟩ <;> simp only [build, advance, ih, reference]

variable [Fintype Q]

/-- An explicit aggregate approximation budget. -/
def Fits (J d T R : ℕ) (r : H → ℕ) (C : Checks I H W Q) (g : Rule I H W) : Prop :=
  ∃ p : Test J Q H → WordMap I H W → ℝ,
    (∀ j, LocalSum (fun _ : Cell I H ↦ W) d (p j)) ∧
    ∑ j, (((d * layers d T R j.1.val : ℕ) : ℝ) + 1 + 2 * Fintype.card I) *
      (𝔼 x, |p j x - probe r C g j x|) ≤ 1

variable [Nonempty W]

theorem choose_words (hw : 1 / (Fintype.card W : ℝ) ≤ 1 / R) (hd : 0 < d)
    (hp : Fits J d T R r C (compose C G)) :
    ∃ x : WordMap I H W, ∀ k : Fin (J+1),
      let f := Frame.build r (compose C G) (1 / R) k.val
      let l := layers d T R k.val
      Overlap f.mask x l → f.Stable x C (compose C G) (noise d l) := by
  obtain ⟨p,hp,hb⟩ := hp
  let g := compose C G
  let m (j : Test J Q H) := (Frame.build r g (1 / R) j.1.val).mask
  have hm (j : Test J Q H) : Triangular (m j) :=
    (Frame.build_correct r g (1 / R) hw j.1.val).ordered
  obtain ⟨x,hx⟩ := simultaneous_resampling m (probe r C g) p (fun _ ↦ d)
    (fun j ↦ layers d T R j.1.val) hm (binary_probe r C g) hp
    (fun j ↦ Nat.mul_pos hd (layers_pos _ _ _ _)) hb
  refine ⟨x, fun k hl ↦ ?_⟩
  constructor
  · intro q
    simpa only [Frame.ref_eq, m, g, noise, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] using! hx (k,.inl q) hl
  · intro h
    simpa only [Frame.ref_eq, m, g, noise, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] using! hx (k,.inr h) hl

/-- A legal variant with each possible missing row. Every direct address and
every existential test differs from the common reference on at most B rows,
where B = limit d T R (layers d T R J). -/
theorem finite_coding (hu : Short T C G) (hg : Stratified r (compose C G))
    (hj : ∀ h, r h < J) (ht : 1 ≤ T) (hr : T+1 ≤ R)
    (hw : 1 / (Fintype.card W : ℝ) ≤ 1 / R) (hd : 0 < d)
    (hp : Fits J d T R r C (compose C G)) :
    ∃ (b : Bits I H W) (v : I → Bits I H W),
      (∀ i, Legal (compose C G) (v i) i) ∧
      Close (augment C b) (fun i ↦ augment C (v i)) (limit d T R (layers d T R J)) := by
  let g := compose C G
  let f := Frame.build r g (1 / R)
  have hf := Frame.build_correct r g (1 / R) hw
  obtain ⟨x,hx⟩ := choose_words hw hd hp
  have hs (k : ℕ) (hk : k ≤ J) : (f k).Small x (layers d T R k) := by
    induction k with
    | zero => exact Frame.raw_small x
    | succ k ih =>
      have hh : k ≤ J := by omega
      have hh' := ih hh
      exact hh'.step (hf k) hu (hx ⟨k,by omega⟩ hh'.overlap) ht hr
  refine ⟨(f J).ref x,(f J).alt x,Frame.legal r g (1 / R) hg hj x,?_⟩
  have h := hs J le_rfl
  have he := h.enlarged (hf J) hu (hx ⟨J,by omega⟩ h.overlap)
    (tolerance hr).1 (tolerance hr).2
  rw [limit_real ht] at he
  exact he

end
end TruthMines.Results.BooleanOracle

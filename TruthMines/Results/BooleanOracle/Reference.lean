-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Wires

/-!
# Realizing every test, including intermediate partial references

The initial bundle can be read one whole word at a time. Each word consists
of independent uniform bits. For a probe, the entire layered computation of
the previous file agrees with the reference used in the resampling theorem.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Wires
open Finset Switch
open scoped BigOperators
noncomputable section

variable {I H W Q L : Type} [DecidableEq W]

def view (z : WordMap I H W) (v : Bits I H W) : Cube (Bundle I H W) :=
  Sum.elim v (fun a ↦ matchWord (z a.1) a.2)

def initial (r : H → ℕ) (g : Rule I H W) (z : WordMap I H W) :=
  view z (reference r g 0 z)

lemma header_correct (z : WordMap I H W) (v : Bits I H W)
    (C : Checks I H W Q) (G : Headers I H W Q) (h : H) :
    header G h (fun a ↦ extend C a (view z v)) = compose C G h v := by
  unfold header compose
  apply congrArg (G h)
  funext a
  cases a <;> rfl

lemma run_correct (z : WordMap I H W) (r : H → ℕ) (C : Checks I H W Q)
    (G : Headers I H W Q) (j : ℕ) :
    run r C G j (initial r (compose C G) z) = view z (reference r (compose C G) j z) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    simp only [run, ih]
    funext a
    rcases a with ⟨i|⟨h,q⟩,w⟩|a
    · rfl
    · by_cases he : r h = n
      · simp only [update, he, ite_true, header_correct]
        simp [view,reference,he,extend]
      · simp [view,update,reference,he,extend]
    · rfl

lemma probe_correct {J : ℕ} (z : WordMap I H W) (r : H → ℕ) (C : Checks I H W Q)
    (G : Headers I H W Q) (j : Test J Q H) :
    yes (output r C G j.1.val j.2 (initial r (compose C G) z)) =
      probe r C (compose C G) j z := by
  unfold output
  rw [run_correct]
  rcases j with ⟨k,q|h⟩
  · rfl
  · simp only [readout,header_correct,probe]

lemma one_word (r : H → ℕ) (g : Rule I H W) (a : Bundle I H W) :
    ∃ b : Cell I H, ∀ z z' : WordMap I H W, z b = z' b → initial r g z a = initial r g z' a := by
  rcases a with ⟨i|⟨h,q⟩,w⟩|⟨a,w⟩
  · exact ⟨.inl i,fun z z' he ↦ congrArg (fun u ↦ matchWord u w) he⟩
  · exact ⟨.inr (h,q),fun _ _ _ ↦ rfl⟩
  · exact ⟨a,fun z z' he ↦ congrArg (fun u ↦ matchWord u w) he⟩

variable [Fintype L] [DecidableEq L] [DecidableEq I] [DecidableEq H]

def start (r : H → ℕ) (g : Rule I H (Cube L)) :
    Gates (Cell I H × L) (Bundle I H (Cube L)) :=
  fun a x ↦ initial r g (pack x) a

lemma start_short {k : ℕ} (h : Fintype.card L ≤ k) (r : H → ℕ)
    (g : Rule I H (Cube L)) (a : Bundle I H (Cube L)) :
    FullQuery k (start r g a) := by
  obtain ⟨b,hb⟩ := one_word r g a
  intro x
  refine ⟨univ.image (fun l : L ↦ (b,l)),card_image_le.trans (by simpa using h),?_⟩
  intro y he
  apply hb
  exact funext fun l ↦ he (b,l) (mem_image.mpr ⟨l,mem_univ _,rfl⟩)

variable [Fintype I] [Fintype H] [Fintype Q]
  {J T k K R : ℕ} {C : Checks I H (Cube L) Q} {G : Headers I H (Cube L) Q}

theorem probe_approx (hu : Short T C G) (r : H → ℕ) (j : Test J Q H)
    (hk : Fintype.card L ≤ k) (hK : (T+1)^(2*J+1+1)*k ≤ K) (hr : price K ≤ R)
    {ε : ℝ} (he : 0 ≤ ε)
    (he' : (amp (Fintype.card (Port I H (Cube L) Q)) R (2*J+1) : ℝ) *
        (1/(2:ℝ)^k) ≤ ε^2) :
    ∃ p : WordMap I H (Cube L) → ℝ,
      LocalSum (fun _ : Cell I H ↦ Cube L) (degree R K (2*J+1)) p ∧
      (𝔼 z, |p z - probe r C (compose C G) j z|) ≤ ε := by
  apply pack_approx
  obtain ⟨p,hp,hb⟩ := (shallow hu r j).approximation (Nat.succ_pos T) hK hr
    (start_short hk r (compose C G)) he he'
  refine ⟨p,hp,le_trans (le_of_eq ?_) hb⟩
  apply expect_congr rfl
  intro x _
  rw [← probe_correct]
  rfl

end
end TruthMines.Results.BooleanOracle.Wires

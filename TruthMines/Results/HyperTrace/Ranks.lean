module

public import TruthMines.Results.HyperTrace.Model
public import TruthMines.Results.MatrixTrace.Product

/-!
# A product-stable family on every tuple of masks

A degree D permits first-axis rank RD, leaving degree RD for the
remaining axes. Divide the aperture by R at each descent. The additive
degree law handles products using precisely the same lower-dimensional
masks, including repeated use of a single slice.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace MatrixTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

def Mini (n : ℕ) : ℕ → Type
  | 0 => Unit
  | d+1 => Mask n × Mini n d

def expand (n : ℕ) : (d : ℕ) → Mini n d → Axes d
  | 0, _ => ()
  | d+1, (I,J) => (I.val, expand n d J)

def clip (n : ℕ) : (d : ℕ) → Axes d → Mini n d
  | 0, _ => ()
  | d+1, (I,J) => (⟨I.take n,by simp⟩, clip n d J)

lemma expand_short (I : Mini n d) : short n d (expand n d I) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    exact ⟨I.property,ih J⟩

lemma expand_clip {I : Axes d} (h : short n d I) : expand n d (clip n d I) = I := by
  induction d with
  | zero => cases I; rfl
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    change I.length ≤ n ∧ short n d J at h
    rw [clip,expand,ih h.2]
    simp [List.take_of_length_le h.1]
    rfl

def scalarGrade : Grades Unit where
  valid _ _ f := ‖f ()‖ ≤ 1
  scalar h := h
  widen h _ _ := h
  reflect h := by simpa
  mul := by
    intro ε D T f g hf hg _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans hg

def stack {κ : Type} (n R : ℕ) (Γ : Grades κ) : Grades (Mask n × κ) where
  valid δ D f := ∃ A : Surface ℕ κ, Layer Γ δ (δ/R) (R*D) (R*D) A ∧
    f = fun I => A I.1.val I.2
  scalar h := ⟨_,.scalar h,rfl⟩
  widen := by
    rintro δ D T f ⟨A,hA,rfl⟩ hd ht
    have hh := Nat.mul_le_mul_left R ht
    exact ⟨_,hA.widen hd (by positivity) hh hh,rfl⟩
  reflect := by
    rintro δ D f ⟨A,hA,rfl⟩
    exact ⟨_,hA.reflect,rfl⟩
  mul := by
    rintro δ D T f g ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ hd
    rw [Nat.mul_add]
    exact ⟨_,hA.mul hB hd (by positivity),rfl⟩

def grades (n R : ℕ) : (d : ℕ) → Grades (Mini n d)
  | 0 => scalarGrade
  | d+1 => stack n R (grades n R d)

lemma scaled {f : Mini n d → ℂ} (h : (grades n R d).valid δ D f) (hz : ‖z‖ ≤ 1) :
    (grades n R d).valid δ D (fun I => z*f I) := by
  cases d with
  | zero =>
    change ‖z*f ()‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h
  | succ d =>
    obtain ⟨A,hA,rfl⟩ := h
    exact ⟨_,hA.scale hz,rfl⟩

lemma clip_expand (I : Mini n d) : clip n d (expand n d I) = I := by
  induction d with
  | zero => cases I; rfl
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    rw [expand,clip,ih]
    exact Prod.ext (Subtype.ext (List.take_of_length_le I.property)) rfl

end

end TruthMines.Results.HyperTrace

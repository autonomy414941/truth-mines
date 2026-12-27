module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeJet

/-!
# Real and imaginary parts of the same variation

The geometric formulas use real coordinate fields. Keeping both components
together lets a single jet identity handle both real equations.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

abbrev Scalar := Vec4 → ℝ

def join (r s : Scalar) : Field := fun x => ⟨r x, s x⟩

def Pair (κ α : ℝ) (m : ℤ) (r s : Scalar) (a : Profile) :=
  Represents κ α m (join r s) a

def RealMode (κ α : ℝ) (r : Scalar) (a : Profile) :=
  Pair κ α 0 r (fun _ => 0) a

variable {κ α β γ : ℝ} {m : ℤ} {r s u v : Scalar} {a b : Profile}

lemma Pair.rate (h : Pair κ α m r s a) (he : α = β) : Pair κ β m r s a :=
  he ▸ h

lemma Pair.zero (κ α : ℝ) (m : ℤ) : Pair κ α m (fun _ => 0) (fun _ => 0) 0 :=
  Represents.zero κ α m

lemma Pair.add (h : Pair κ α m r s a) (k : Pair κ α m u v b) :
    Pair κ α m (fun x => r x + u x) (fun x => s x + v x) (a + b) :=
  Represents.add h k

lemma Pair.sub (h : Pair κ α m r s a) (k : Pair κ α m u v b) :
    Pair κ α m (fun x => r x - u x) (fun x => s x - v x) (a - b) :=
  Represents.sub h k

lemma Pair.neg (h : Pair κ α m r s a) :
    Pair κ α m (fun x => -r x) (fun x => -s x) (-a) := by
  simpa using (Pair.zero κ α m).sub h

lemma Pair.left (h : RealMode κ α u b) (k : Pair κ β m r s a) (he : α + β = γ) :
    Pair κ γ m (fun x => u x * r x) (fun x => u x * s x) (convolution b a) := by
  have hh := Represents.mul h k
  rw [zero_add, he] at hh
  apply hh.congr
  intro y _
  exact Eventually.of_forall fun x => by simp [join, Complex.mul_re, Complex.mul_im, Complex.ext_iff]

lemma Pair.right (h : Pair κ α m r s a) (k : RealMode κ β u b) (he : α + β = γ) :
    Pair κ γ m (fun x => r x * u x) (fun x => s x * u x) (convolution a b) := by
  have hh := Represents.mul h k
  rw [add_zero, he] at hh
  apply hh.congr
  intro y _
  exact Eventually.of_forall fun x => by simp [join, Complex.mul_re, Complex.mul_im, Complex.ext_iff]

lemma Pair.d (h : Pair κ α m r s a) (i : Fin 4) (he : α + wt κ i = γ) :
    Pair κ γ m (pderiv4 i r) (pderiv4 i s) (partialJet κ α m a i) := by
  have hh := Represents.d h i
  rw [he] at hh
  apply hh.congr
  intro y hy
  filter_upwards [Represents.smooth h y hy] with z hz
  have hd := (hz.differentiableAt (by simp)).hasFDerivAt
  have h₁ := (Complex.reCLM.hasFDerivAt.comp z hd).fderiv
  have h₂ := (Complex.imCLM.hasFDerivAt.comp z hd).fderiv
  change fderiv ℝ r z = _ at h₁
  change fderiv ℝ s z = _ at h₂
  unfold join pderiv4
  rw [h₁, h₂]
  rfl

lemma Pair.sum {ι : Type} [Fintype ι] {R S : ι → Scalar} {A : ι → Profile}
    (h : ∀ i, Pair κ α m (R i) (S i) (A i)) :
    Pair κ α m (fun x => ∑ i, R i x) (fun x => ∑ i, S i x) (fun n z => ∑ i, A i n z) := by
  apply (Represents.sum Finset.univ (F := fun i => join (R i) (S i)) (A := A) h).congr
  intro y _
  exact Eventually.of_forall fun x => by simp [join, Complex.ext_iff]

lemma RealMode.const (κ c : ℝ) : RealMode κ 0 (fun _ => c) (base fun _ => c) := by
  apply Represents.independent
  · exact fun _ _ => Eventually.of_forall fun _ => contDiffAt_const
  · intro y _
    simp [join, phase, Complex.ext_iff]
  · exact fun _ _ _ => rfl

lemma RealMode.d (h : RealMode κ α r a) (i : Fin 4) (he : α + wt κ i = γ) :
    RealMode κ γ (pderiv4 i r) (partialJet κ α 0 a i) := by
  have hd := Pair.d h i he
  rwa [show pderiv4 i (fun _ => 0) = (fun _ => 0) from funext (pderiv4_const i 0)] at hd

lemma RealMode.mul (h : RealMode κ α r a) (k : RealMode κ β u b) (he : α + β = γ) :
    RealMode κ γ (fun x => r x * u x) (convolution a b) := by
  unfold RealMode
  simpa using Pair.left h k he

lemma RealMode.add (h : RealMode κ α r a) (k : RealMode κ α u b) :
    RealMode κ α (fun x => r x + u x) (a + b) := by
  unfold RealMode
  simpa using Pair.add h k

lemma RealMode.sub (h : RealMode κ α r a) (k : RealMode κ α u b) :
    RealMode κ α (fun x => r x - u x) (a - b) := by
  unfold RealMode
  simpa using Pair.sub h k

lemma RealMode.sum {ι : Type} [Fintype ι] {R : ι → Scalar} {A : ι → Profile}
    (h : ∀ i, RealMode κ α (R i) (A i)) :
    RealMode κ α (fun x => ∑ i, R i x) (fun n z => ∑ i, A i n z) := by
  unfold RealMode
  simpa using Pair.sum (R := R) (S := fun _ _ => 0) (A := A) h

end TruthMines.SubextremalKerrHorizonGluing.ModeJet

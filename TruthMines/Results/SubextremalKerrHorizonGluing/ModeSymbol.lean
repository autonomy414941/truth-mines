module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModePair

/-!
# Certified one-dimensional mode calculus

An expression carries the two real fields in its type. Its value consists of
a sequence of one-dimensional functions and a proof of the representation.
The operations never expand a tensor component or normalize a rational function.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

structure Symbol (κ α : ℝ) (m : ℤ) (r s : Scalar) where
  val : Profile
  spec : Pair κ α m r s val

abbrev Background (κ α : ℝ) (r : Scalar) := Symbol κ α 0 r (fun _ => 0)

variable {κ α β γ : ℝ} {m : ℤ} {r s u v : Scalar}

namespace Symbol

def castRate (h : Symbol κ α m r s) (he : α = β) : Symbol κ β m r s :=
  ⟨_, h.spec.rate he⟩

def add (h : Symbol κ α m r s) (k : Symbol κ α m u v) :
    Symbol κ α m (fun x => r x + u x) (fun x => s x + v x) :=
  ⟨_, h.spec.add k.spec⟩

def sub (h : Symbol κ α m r s) (k : Symbol κ α m u v) :
    Symbol κ α m (fun x => r x - u x) (fun x => s x - v x) :=
  ⟨_, h.spec.sub k.spec⟩

def neg (h : Symbol κ α m r s) :
    Symbol κ α m (fun x => -r x) (fun x => -s x) :=
  ⟨_, h.spec.neg⟩

def left (k : Background κ α u) (h : Symbol κ β m r s) (he : α + β = γ) :
    Symbol κ γ m (fun x => u x * r x) (fun x => u x * s x) :=
  ⟨_, Pair.left k.spec h.spec he⟩

def right (h : Symbol κ α m r s) (k : Background κ β u) (he : α + β = γ) :
    Symbol κ γ m (fun x => r x * u x) (fun x => s x * u x) :=
  ⟨_, h.spec.right k.spec he⟩

def d (h : Symbol κ α m r s) (i : Fin 4) (he : α + wt κ i = γ) :
    Symbol κ γ m (pderiv4 i r) (pderiv4 i s) :=
  ⟨_, h.spec.d i he⟩

def sum {ι : Type} [Fintype ι] {R S : ι → Scalar}
    (h : ∀ i, Symbol κ α m (R i) (S i)) :
    Symbol κ α m (fun x => ∑ i, R i x) (fun x => ∑ i, S i x) :=
  ⟨_, Pair.sum (R := R) (S := S) (A := fun i => (h i).val) fun i => (h i).spec⟩

def constant (κ c : ℝ) : Background κ 0 (fun _ => c) :=
  ⟨_, RealMode.const κ c⟩

def realAdd (h : Background κ α r) (k : Background κ α u) :
    Background κ α (fun x => r x + u x) :=
  ⟨_, RealMode.add h.spec k.spec⟩

def realSub (h : Background κ α r) (k : Background κ α u) :
    Background κ α (fun x => r x - u x) :=
  ⟨_, RealMode.sub h.spec k.spec⟩

def realMul (h : Background κ α r) (k : Background κ β u) (he : α + β = γ) :
    Background κ γ (fun x => r x * u x) :=
  ⟨_, RealMode.mul h.spec k.spec he⟩

def realD (h : Background κ α r) (i : Fin 4) (he : α + wt κ i = γ) :
    Background κ γ (pderiv4 i r) :=
  ⟨_, RealMode.d h.spec i he⟩

def realSum {ι : Type} [Fintype ι] {R : ι → Scalar}
    (h : ∀ i, Background κ α (R i)) :
    Background κ α (fun x => ∑ i, R i x) :=
  ⟨_, RealMode.sum (R := R) (A := fun i => (h i).val) fun i => (h i).spec⟩

theorem atCut (h : Symbol κ α m r s) (n : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    normal n (join r s) (mkVec4 0 1 z 0) = h.val n z := by
  have hx : band (mkVec4 0 1 z 0) := by simpa [band] using hz
  simpa [phase] using Represents.coeff h.spec n _ hx

theorem zero_iff (h : Symbol κ α m r s) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    h.val 0 z = 0 ↔ r (mkVec4 0 1 z 0) = 0 ∧ s (mkVec4 0 1 z 0) = 0 := by
  rw [← h.atCut 0 hz]
  simp [join, Complex.ext_iff]

end Symbol
end TruthMines.SubextremalKerrHorizonGluing.ModeJet

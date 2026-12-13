import TruthMines.SphericalPoints.EquationCount
import TruthMines.SquarefulTriples.Triples
import TruthMines.DihedralPoints.Canonical
import TruthMines.Core.NumberTheory.ABC.Effective.Statement

/-!
# Positive Campana points on the three-pointed line

The count uses the usual multiplicative height. Each primitive additive
triple belongs to a unique stratum indexed by three residual coefficients.
-/

open Finset TruthMines.Core.NumberTheory.ABC.Effective
open DihedralPoints (Full Residual coeff root coeff_pos root_pos coeff_residual)
open SquarefulTriples (Form)
open scoped Classical

noncomputable section

namespace SphericalPoints

def Good (p q r : ℕ) (t : RawTriple) : Prop :=
  Admissible t ∧ Full p t.1 ∧ Full q t.2.1 ∧ Full r t.2.2

def triples (p q r : ℕ) (B : ℝ) : Finset RawTriple :=
  let v := range (⌊B⌋₊+1)
  (v ×ˢ v ×ˢ v).filter fun t => Good p q r t ∧ (t.2.2 : ℝ) ≤ B

variable {p q r : ℕ} {t : RawTriple} {s : Signature} {B : ℝ} {f : Form}

lemma mem_triples : t ∈ triples p q r B ↔ Good p q r t ∧ (t.2.2 : ℝ) ≤ B := by
  rw [triples,mem_filter,and_iff_right_of_imp]
  rintro ⟨⟨ht,_⟩,h⟩
  have hc := Nat.le_floor h
  have he := ht.2.2.1
  simp only [mem_product,mem_range]
  omega

abbrev Signature.points (s : Signature) := triples (s.p .a) (s.p .b) (s.p .c)

def label (s : Signature) (t : RawTriple) : Form :=
  ⟨coeff (s.p .a) t.1,coeff (s.p .b) t.2.1,coeff (s.p .c) t.2.2,
    coeff_pos ..,coeff_pos ..,coeff_pos ..⟩

def rootsOf (s : Signature) (t : RawTriple) : Slot → ℤ :=
  vec (root (s.p .a) t.1) (root (s.p .b) t.2.1) (root (s.p .c) t.2.2)

lemma roots_pos (s : Signature) (t : RawTriple) (i : Slot) : 0 < rootsOf s t i := by
  cases i <;> exact Int.natCast_pos.mpr (root_pos ..)

def Reduced (s : Signature) (f : Form) :=
  Residual (s.p .a) f.a ∧ Residual (s.p .b) f.b ∧ Residual (s.p .c) f.c

lemma label_reduced (s : Signature) (t : RawTriple) : Reduced s (label s t) :=
  ⟨coeff_residual _ _,coeff_residual _ _,coeff_residual _ _⟩

def stratum (s : Signature) (B : ℝ) (f : Form) :=
  (s.points B).filter fun t => label s t = f

lemma mem_stratum : t ∈ stratum s B f ↔ t ∈ s.points B ∧ label s t = f :=
  mem_filter

def eqn (f : Form) : Equation where
  A := vec f.a f.b (-(f.c:ℤ))
  nz i := by cases i <;> simp [vec,f.ha.ne',f.hb.ne',f.hc.ne']

def encode (s : Signature) (f : Form) (x : Slot → ℤ) : RawTriple :=
  (f.a * (x .a).toNat^s.p .a, f.b * (x .b).toNat^s.p .b, f.c * (x .c).toNat^s.p .c)

lemma decode (h : t ∈ stratum s B f) :
    encode s f (rootsOf s t) = t := by
  obtain ⟨ht,rfl⟩ := mem_stratum.mp h
  obtain ⟨⟨ha,hx,hy,hz⟩,_⟩ := mem_triples.mp ht
  have hc : 0 < t.2.2 := by have := ha.1; have := ha.2.2.1; omega
  simp only [encode,label,rootsOf,vec,Int.toNat_natCast]
  exact Prod.ext (DihedralPoints.decompose (s.ppos _) ha.1 hx) (Prod.ext
    (DihedralPoints.decompose (s.ppos _) ha.2.1 hy)
    (DihedralPoints.decompose (s.ppos _) hc hz))

end SphericalPoints

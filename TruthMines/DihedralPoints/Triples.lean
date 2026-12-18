import TruthMines.DihedralPoints.Canonical
import TruthMines.DihedralPoints.SignedEstimate
import TruthMines.Core.NumberTheory.AbcCounting.Triples

/-!
# Primitive Campana triples of signature (2,2,k)

The first two entries are ordered, and the bound on their sum is
inclusive. A label records three canonical coefficients.
-/

open TruthMines.Core.NumberTheory.Campana Finset TruthMines.Core.NumberTheory.ABC.Effective
open scoped Classical

noncomputable section

namespace DihedralPoints

def Good (k : ℕ) (t : RawTriple) : Prop :=
  TruthMines.Core.NumberTheory.ABC.Effective.Admissible t ∧ Full 2 t.1 ∧ Full 2 t.2.1 ∧ Full k t.2.2

def triples (k : ℕ) (B : ℝ) : Finset RawTriple :=
  let s := range (⌊B⌋₊+1)
  (s ×ˢ s ×ˢ s).filter fun t => Good k t ∧ (t.2.2 : ℝ) ≤ B

variable {k : ℕ} {B : ℝ} {f : Form} {t : RawTriple}

lemma mem_triples : t ∈ triples k B ↔ Good k t ∧ (t.2.2 : ℝ) ≤ B := by
  rw [triples,mem_filter,and_iff_right_of_imp]
  rintro ⟨⟨ht,_⟩,h⟩
  have hc := Nat.le_floor h
  have he := ht.2.2.1
  simp only [mem_product,mem_range]
  omega

def label (k : ℕ) (t : RawTriple) : Form :=
  ⟨coeff 2 t.1,coeff 2 t.2.1,coeff k t.2.2,coeff_pos ..,coeff_pos ..,coeff_pos ..⟩

def Reduced (k : ℕ) (f : Form) : Prop :=
  Residual 2 f.a ∧ Residual 2 f.b ∧ Residual k f.c

lemma label_reduced (k : ℕ) (t : RawTriple) : Reduced k (label k t) :=
  ⟨coeff_residual _ _,coeff_residual _ _,coeff_residual _ _⟩

def slice (k : ℕ) (B : ℝ) (f : Form) := (triples k B).filter fun t => label k t = f

lemma mem_slice : t ∈ slice k B f ↔ Good k t ∧ (t.2.2 : ℝ) ≤ B ∧ label k t = f := by
  rw [slice,mem_filter,mem_triples,and_assoc]

lemma slice_empty (h : ¬Reduced k f) (B : ℝ) : slice k B f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  exact h ((mem_slice.mp ht).2.2 ▸ label_reduced k t)

lemma equations (hk : 0 < k) (ht : t ∈ slice k B f) :
    f.a * root 2 t.1 ^ 2 = t.1 ∧ f.b * root 2 t.2.1 ^ 2 = t.2.1 ∧
      f.c * root k t.2.2 ^ k = t.2.2 := by
  obtain ⟨⟨ha,hx,hy,hz⟩,_,rfl⟩ := mem_slice.mp ht
  exact ⟨decompose (by decide : 0 < 2) ha.1 hx,decompose (by decide : 0 < 2) ha.2.1 hy,
    decompose hk (TruthMines.Core.NumberTheory.AbcCounting.sum_pos ha) hz⟩

def toPoint (f : Form) (t : RawTriple) (b : Signs) :=
  pack f (TruthMines.Core.NumberTheory.Campana.signed b.1 (root 2 t.1))
    (TruthMines.Core.NumberTheory.Campana.signed b.2 (root 2 t.2.1))

lemma regular_pack (f : Form) (x y : ℤ) :
    Regular (pack f x y) ↔ 0 < x.natAbs ∧ 0 < y.natAbs := by
  simp [Regular,pack,Int.natAbs_pos,f.ha.ne']

lemma point_of_triple (hk : 0 < k) (ht : t ∈ slice k B f) (b : Signs) :
    Signed f k B (toPoint f t b) ∧ Regular (toPoint f t b) := by
  obtain ⟨hx,hy,hz⟩ := equations hk ht
  obtain ⟨⟨ha,_⟩,hB,_⟩ := mem_slice.mp ht
  unfold toPoint
  constructor
  · refine ⟨_,_,root k t.2.2,⟨root_pos ..,?_,?_⟩,by rwa [hz],rfl⟩
    · rw [abs_signed,abs_signed,hx,hy,hz,ha.2.2.1]
    · rw [abs_signed,abs_signed,hx,hy]
      exact ha.2.2.2
  rw [regular_pack,abs_signed,abs_signed]
  exact ⟨root_pos ..,root_pos ..⟩

end DihedralPoints

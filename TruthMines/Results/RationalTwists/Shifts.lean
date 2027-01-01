module

public import TruthMines.Results.RationalTwists.Projection

/-!
# Nearby integral points on a cone

If (a/b,c/b) and ((a+h)/b,(c+k)/b) lie on a fixed plane curve and
h ≠ 0, the points (a,b,c) belong to finitely many rational planes
c = r a + s b, apart from a set projecting to a proper curve in (a/b,b).
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.Vojta.Geometry

abbrev Row := ℚ × ℚ

def row (m : Row) (p : Point) := m.1*p.1 + m.2*p.2

def onCurve (P : Plane) (p : Point) (c : ℤ) :=
  MvPolynomial.aeval (duo (ratio p) (normCoord p c)) P = 0

def shifted (p : Point) (h : ℤ) : Point := (p.1+h,p.2)

private lemma lifted_line {ι : Type} (u : Ultrafilter ι) (x y b : ι → ℚ) (s h : ℚ)
    (hh : h ≠ 0) (hb : ∀ i, b i ≠ 0) (P : Plane) (hP : P ≠ 0)
    (h₁ : ∀ i, MvPolynomial.aeval (duo (x i) (y i)) P = 0)
    (h₂ : ∀ i, MvPolynomial.aeval (duo (x i + h/b i) (y i + s*(h/b i))) P = 0)
    (hi : IndependentPair (liftQ u x) (liftQ u b)) :
    ∃ r : ℚ, ∀ᶠ i in u, y i - s*x i = r := by
  apply eventual_rational u
  change IsAlgebraic ℚ (liftQ u (y - (fun _ => s)*x))
  rw [map_sub,map_mul,liftQ_rat]
  apply shift_constant h s hh (liftQ_ne u hb) hi
  · apply not_pair hP
    rw [liftQ_plane]
    exact Ultrafield.mk_eq_zero.mpr (Eventually.of_forall h₁)
  · apply not_pair hP
    have hu : (h : Ultra u) / liftQ u b = liftQ u (fun i => h/b i) := by
      rw [← liftQ_rat]
      exact (Ultrafield.mk_div _ _).symm
    rw [hu,← liftQ_rat,← map_mul,← map_add,← map_add,liftQ_plane]
    exact Ultrafield.mk_eq_zero.mpr (Eventually.of_forall h₂)

theorem shift_lines (P : Plane) (hP : P ≠ 0) (h k : ℤ) (hh : h ≠ 0) :
    ∃ Q : Plane, Q ≠ 0 ∧ ∃ s : Finset Row, ∀ p : Point, ∀ c : ℤ, 0 < p.2 →
      onCurve P p c → onCurve P (shifted p h) (c+k) →
      MvPolynomial.aeval (duo (ratio p) (p.2 : ℚ)) Q = 0 ∨ ∃ m ∈ s, (c : ℚ) = row m p := by
  let R (t : Point × ℤ) := 0 < t.1.2 ∧ onCurve P t.1 t.2 ∧ onCurve P (shifted t.1 h) (t.2+k)
  let ι := {t // R t}
  let a (i : ι) := i.val.1
  let c (i : ι) := i.val.2
  let x := ratio ∘ a
  let b (i : ι) := ((a i).2 : ℚ)
  let y (i : ι) := normCoord (a i) (c i)
  let s := (k : ℚ) / h
  have hb (i : ι) : b i ≠ 0 := by
    have hp : 0 < (a i).2 := i.2.1
    unfold b
    exact_mod_cast hp.ne'
  have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  have h₂ (i : ι) : MvPolynomial.aeval (duo (x i + h/b i) (y i + s*(h/b i))) P = 0 := by
    have hx : x i + h/b i = ratio (shifted (a i) h) := by
      simp only [x,b,ratio,shifted,Function.comp_apply,Int.cast_add,add_div]
    have hy : y i + s*(h/b i) = normCoord (shifted (a i) h) (c i+k) := by
      simp only [y,b,normCoord,s,shifted,Int.cast_add,add_div]
      rw [← mul_div_assoc,div_mul_cancel₀ _ hh']
    rw [hx,hy]
    exact i.2.2.2
  obtain ⟨Q,hQ,t,ht⟩ := finite_witness x b (fun i r => y i - s*x i = r)
    (fun u e hi => lifted_line u (x ∘ e) (y ∘ e) (b ∘ e) s h hh' (fun i => hb (e i))
      P hP (fun i => (e i).2.2.1) (fun i => h₂ (e i)) hi)
  refine ⟨Q,hQ,t.image fun r => (s,r),?_⟩
  intro p d hp h₁ h₂
  rcases ht ⟨(p,d),hp,h₁,h₂⟩ with e | ⟨r,hr,he⟩
  · exact Or.inl e
  refine Or.inr ⟨(s,r),mem_image_of_mem _ hr,?_⟩
  change (d : ℚ)/p.2 - s*((p.1 : ℚ)/p.2) = r at he
  have hn : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp at he
  change (d : ℚ) = s*p.1 + r*p.2
  linarith

end RationalTwists

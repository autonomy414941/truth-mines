module

public import TruthMines.Results.SphericalPoints.Tangents
public import TruthMines.Results.SphericalPoints.Triangular

/-!
# Charts with prescribed integral initial data
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation} {f g : Chart s e} {x y z : Slot → ℤ}

structure Encodes (f : Chart s e) (x y : Slot → ℤ) : Prop where
  value : ∀ i, eval 0 (f.F i) = x i
  slope : ∀ i, eval 0 (derivative (f.F i)) = s.n i * (y i : ℚ)

theorem Primitive.chart (h : Primitive s e x) (hx : ∀ i, x i ≠ 0)
    (he : Relation s e.A x) : ∃ (f : Chart s e) (y : Slot → ℤ), Encodes f x y := by
  obtain ⟨y,hy⟩ := h.tangent he
  obtain ⟨F,hF,h₀,h₁⟩ := seed (cast e.A) (cast x) (cast y)
    (fun i => Int.cast_ne_zero.mpr (hx i)) (tangent_cast.mp hy)
  let t : Integral s := ⟨e.A,F,x,y,hF,h₀,h₁,h.cop⟩
  choose G hG using fun i => clear_form (denom s) (F i) (t.clears i)
  have hn (i : Slot) : F i ≠ 0 := by
    intro hi
    have hh := h₀ i
    rw [hi, eval_zero] at hh
    exact Int.cast_ne_zero.mpr (hx i) hh.symm
  exact ⟨⟨F,hF,hn,G,hG⟩,y,⟨h₀,h₁⟩⟩

namespace Encodes

lemma tangent (h : Encodes f x y) : Tangent s e.A x y := by
  have he (i : Slot) : eval 0 (derivative (f.F i)) / (s.n i : ℚ) = y i := by
    rw [h.slope, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (s.npos i).ne')]
  have ht := f.eqs.initial_tangent
  rw [funext h.value, funext he] at ht
  exact tangent_cast.mpr ht

lemma relation (h : Encodes f x y) : Relation s e.A x := tangent_relation h.tangent

lemma unique (h : Encodes f x y) (h' : Encodes g x y) (hn : x .a ≠ 0) : f = g := by
  apply Chart.ext
  apply f.eqs.unique g.eqs (fun i => (h.value i).trans (h'.value i).symm)
    (fun i => (h.slope i).trans (h'.slope i).symm)
  exact ⟨.a, by rw [h.value]; exact Int.cast_ne_zero.mpr hn⟩

lemma shift (h : Encodes f x y) (a : ℤ) :
    Encodes (f.move (shear a)) x (fun i => y i + a * x i) := by
  constructor
  · intro i
    simp only [Chart.move, shear_u, shear_v, change, slice_zero, hom_left,
      coeff_zero_eq_eval_zero, h.value]
  · intro i
    simp only [Chart.move, shear_u, shear_v, change, shear_slope (s.npos i), h.value,
      h.slope, Int.cast_add, Int.cast_mul]
    ring

theorem match_chart (h : Encodes f x y) (h' : Encodes g x z)
    (hp : Primitive s e x) (hn : x .a ≠ 0) : ∃ a : ℤ, f.move (shear a) = g := by
  obtain ⟨a,ha⟩ := hp.tangent_unique h.tangent h'.tangent
  rw [funext ha] at h'
  exact ⟨a,(h.shift a).unique h' hn⟩

lemma fixed (h : Encodes f x y) (hn : x .a ≠ 0) {a : ℤ}
    (he : f.move (shear a) = f) : a = 0 := by
  have hh := h.shift a
  rw [he] at hh
  have hl := (h.slope .a).symm.trans (hh.slope .a)
  have he' := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (s.npos .a).ne') hl
  have hx : y .a = y .a + a * x .a := Int.cast_injective he'
  exact (mul_eq_zero.mp (add_left_cancel ((add_zero (y .a)).trans hx)).symm).resolve_right hn

end Encodes

end SphericalPoints

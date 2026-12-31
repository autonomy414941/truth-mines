module

public import TruthMines.Results.RationalTwists.Algebraic
public import TruthMines.Results.RationalTwists.Specialize
public import TruthMines.Results.RationalTwists.Dependence

/-!
# Projection to two plane curves

For fixed extraction factors, write the two primitive representatives
as (a,b) and (c,e). Each of the pairs (a/b,c/b) and (a/b,e/b) lies on
a proper plane curve. Both curves can be chosen independently of height.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.Vojta.Geometry

variable {F : ℤ[X]} (f : Pullback F) {n y v : ℕ} {p q : Point}

def repeatAt (F : ℤ[X]) (n y v : ℕ) (p q : Point) :=
  ∃ d : ℤ, d ≠ 0 ∧ form F n p = d * (y : ℤ)^2 ∧ form F n q = d * (v : ℤ)^2

def normCoord (p : Point) (c : ℤ) := (c : ℚ) / (p.2 : ℚ)

private lemma ratio_times (hp : prim p) (hq : prim q) :
    ratio q * normCoord p q.2 = normCoord p q.1 := by
  have hb : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have he : (q.2 : ℚ) ≠ 0 := by exact_mod_cast hq.1.ne'
  unfold ratio normCoord
  field_simp

private lemma power_ratio (hn : F.natDegree ≤ n) (hy : 0 < y) (hv : 0 < v)
    (hp : prim p) (hq : prim q) (h : repeatAt F n y v p q) :
    normCoord p q.2 ^ n = ((v : ℚ)^2 / (y : ℚ)^2) * (ratPoly F).eval (ratio p) /
      (ratPoly F).eval (ratio q) := by
  obtain ⟨d,hd,h₁,h₂⟩ := h
  have h₃ := form_eval hn hp.1.ne'
  have h₄ := form_eval hn hq.1.ne'
  rw [h₁,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h₃
  rw [h₂,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h₄
  have hb : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have he : (q.2 : ℚ) ≠ 0 := by exact_mod_cast hq.1.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [eq_comm,mul_comm,← eq_div_iff (pow_ne_zero _ hb)] at h₃
  rw [eq_comm,mul_comm,← eq_div_iff (pow_ne_zero _ he)] at h₄
  rw [h₃,h₄,normCoord,div_pow]
  field_simp

variable {κ : Type} (u : Ultrafilter κ)

private lemma lift_cover (p : κ → Point) :
    pull f (liftQ u (ratio ∘ p)) = liftQ u (coverValue f ∘ p) := by
  rw [pull,liftQ_poly,show (f.D : Ultra u) = liftQ u (fun _ => (f.D : ℚ)) by
    rw [liftQ_rat,Rat.cast_intCast]]
  exact (Ultrafield.mk_div _ _).symm

private lemma lift_power (hn : F.natDegree ≤ n) (hy : 0 < y) (hv : 0 < v)
    (p q : κ → Point) (h : ∀ i, prim (p i) ∧ prim (q i) ∧ repeatAt F n y v (p i) (q i)) :
    liftQ u (fun i => normCoord (p i) (q i).2) ^ n =
      (((v : ℚ)^2 / (y : ℚ)^2 : ℚ) : Ultra u) * aeval (liftQ u (ratio ∘ p)) (ratPoly F) /
        aeval (liftQ u (ratio ∘ q)) (ratPoly F) := by
  rw [← map_pow,← liftQ_rat,liftQ_poly,liftQ_poly,← map_mul]
  change Ultrafield.mk (u := u) _ = Ultrafield.mk _ / Ultrafield.mk _
  rw [← Ultrafield.mk_div,Ultrafield.mk_eq_mk]
  exact Eventually.of_forall fun i => power_ratio hn hy hv (h i).1 (h i).2.1 (h i).2.2

def axis (q : Point) (j : Bool) : ℤ := duo q.1 q.2 j

theorem projection (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) (hy : 0 < y) (hv : 0 < v) :
    ∃ L : ℝ, ∀ j : Bool, ∃ P : Plane, P ≠ 0 ∧ ∀ p q : Point,
      regular f p → regular f q → repeatAt F n y v p q → L < ht p →
      MvPolynomial.aeval (duo (ratio p) (normCoord p (axis q j))) P = 0 := by
  obtain ⟨G,hG,L,hL⟩ := dependence f hn hu h6
  let R (t : Point × Point) :=
    regular f t.1 ∧ regular f t.2 ∧ repeatAt F n y v t.1 t.2 ∧ L < ht t.1
  let ι := {t // R t}
  refine ⟨L,fun j => ?_⟩
  let a (i : ι) := i.val.1
  let c (i : ι) := i.val.2
  obtain ⟨P,hP,h⟩ := plane_constraint (ratio ∘ a) (fun i => normCoord (a i) (axis (c i) j)) (by
    intro κ u e hi
    let p := a ∘ e
    let q := c ∘ e
    have hh (i : κ) : prim (p i) ∧ prim (q i) ∧ repeatAt F n y v (p i) (q i) :=
      ⟨(e i).2.1.1,(e i).2.2.1.1,(e i).2.2.2.1⟩
    have hc : ¬IndependentPair (pull f (liftQ u (ratio ∘ p))) (pull f (liftQ u (ratio ∘ q))) := by
      apply not_pair hG
      rw [lift_cover,lift_cover,liftQ_plane,show liftQ u = Ultrafield.mk from rfl,Ultrafield.mk_eq_zero]
      refine Eventually.of_forall fun i => ?_
      obtain ⟨hp,hq,⟨d,_,h₁,h₂⟩,hl⟩ := (e i).2
      have he : duo (coverValue f (p i)) (coverValue f (q i)) = coverValue f ∘ duo (p i) (q i) :=
        by funext b; cases b <;> rfl
      change MvPolynomial.aeval (duo (coverValue f (p i)) (coverValue f (q i))) G = 0
      rw [he]
      exact hL _ _ hp hq (linked_of_twist h₁ h₂) hl
    have hx : Transcendental ℚ (liftQ u (ratio ∘ p)) := (pair_iff.mp hi).1
    obtain ⟨h₁,h₂⟩ := alg_coordinates f (by omega : 0 < n) hx hc _
      (lift_power u hn hy hv p q hh)
    apply (pair_iff.mp hi).2
    cases j
    · exact h₂
    · rw [← map_mul,show (ratio ∘ q) * (fun i => normCoord (p i) (q i).2) =
        (fun i => normCoord (p i) (q i).1) from funext fun i =>
          ratio_times (hh i).1 (hh i).2.1] at h₁
      exact h₁)
  exact ⟨P,hP,fun p q hp hq hs hl => h ⟨(p,q),hp,hq,hs,hl⟩⟩

end RationalTwists

module

public import TruthMines.OddTrace.Descend
public import TruthMines.OddTrace.RatioTrace

/-!
# The differential trace across the graph field

The function-field calculation identifies the pullback ratio and
its trace in the actual two-sided field. Every coordinate and
differential in the comparison belongs to that field.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open Polynomial IntermediateField Branch Cover

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero F] [CharZero L]
  {v j l r : F} {a : Surface (algebraMap F L v) (algebraMap F L j)}
  {b : Surface (algebraMap F L v) (algebraMap F L l)}

omit [CharZero L] in
theorem separate_lift (hj : j^2 = 1) (hv : v^2 ≠ 4) (hx : Transcendental F a.x) :
    ¬ IsSquare ((source a).x^2-4) := by
  have h₁ : v ≠ 2*j := by
    intro he
    apply hv
    rw [he,mul_pow,hj]
    norm_num
  have h₂ : v ≠ -(2*j) := by
    intro he
    apply hv
    rw [he,neg_sq,mul_pow,hj]
    norm_num
  have hp := eval_nonsquare hx (branch_nonsquare hj h₁)
  have hq := eval_nonsquare hx (disc_nonsquare F)
  have hm := eval_nonsquare hx (product_nonsquare hj h₂)
  rw [map_mul] at hm
  have hy : a.y^2 = algebraMap F⟮a.x⟯ L
      (aeval (AdjoinSimple.gen F a.x) (branch v j)) := by
    rw [← aeval_algebraMap_apply]
    simp [branch,phi,a.eqn,dickson,map_ofNat]
  have h := separate hp hq hm hy
  simp only [disc,map_sub,map_pow,aeval_X,map_ofNat] at h
  exact h

omit [CharZero F] in
theorem distinct_map {M : Type*} [Field M] (g : F →+* M) (hn : r ≠ r⁻¹) :
    g r ≠ (g r)⁻¹ := by
  rw [← map_inv₀]
  exact g.injective.ne hn

theorem transfer (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j)
    (hv : v^2 ≠ 4) (hr : r^5 = 1) (hne : r ≠ r⁻¹)
    (h : Incident (algebraMap F L r) a b) (hx : Transcendental F a.x) (s : F) :
    let R := constant F a r
    let S := constant F a s
    let f := algebraMap (sheet F a) (Joined F a b)
    ∃ c : Joined F a b,
      twoForm (f S) (target a b) = c • twoForm (f S) (mapped f (source a)) ∧
      Algebra.trace (sheet F a) (Joined F a b) c = R^3-R^2 := by
  intro R S f
  have hd : Module.finrank (sheet F a) (Joined F a b) = 2 :=
    (one_side (x := a) (y := b) hj hl hv hr (distinct_map (algebraMap F L) hne) h hx).2
  have hi := descends a b h
  let m := f.comp (constant F a)
  have h₁ : (m j)^2 = 1 := by rw [← map_pow,hj,map_one]
  have h₂ : (m l)^2 = 1 := by rw [← map_pow,hl,map_one]
  have h₃ : m l = -m j := (congrArg m he).trans (map_neg m j)
  have h₄ : (m r)^5 = 1 := by rw [← map_pow,hr,map_one]
  let z := root (f R) (f (source a).x) (target a b).x
  refine ⟨ratio (f R) (f (constant F a j)) (f (source a).x) z,?_,?_⟩
  · exact pulled h₁ h₂ h₃ h₄ (distinct_map m hne) hi (f S)
  · exact ratio_trace R (constant F a j) (separate_lift (a := a) hj hv hx)
      (show z^2+1 = f (source a).x*z from hi.1) hd

end Transfer

end Twist

end

end TruthMines.OddTrace

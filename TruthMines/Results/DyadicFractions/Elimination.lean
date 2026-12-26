module

public import TruthMines.Results.DyadicFractions.Rank

/-!
# Elimination at maximal rank

Any equation sharing infinitely many zeros with a maximal system
satisfies a polynomial identity by elimination at a fixed pivot.
In particular, two such systems have proportional arrays of minors.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open Matrix
variable {V K : Type} [Fintype V] [Field K] {z : ℕ → K} {w : ℕ → V → K} {B : ℕ}

variable {r : ℕ} {H : SystemOf V r K[X]} {c : Fin r → V}

theorem pivot_sum {x : K} {u : V → K} (hu : Null (atX H x) u) (c : Fin r → V) (i : Fin r) :
    ∑ v, u v * (minor H (Function.update c i v)).eval x = 0 := by
  simpa only [atX_minor] using hu.minors c i

theorem pivot_expand {x : K} {u : V → K} (hu : Null (atX H x) u)
    (c : Fin r → V) (F : V → K[X]) :
    pairing u (fun v => ∑ i, F (c i) * minor H (Function.update c i v)) x = 0 := by
  simp only [pairing,Polynomial.eval_finsetSum,Polynomial.eval_mul,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by
    simp only [mul_left_comm (u _) ((F _).eval _),← mul_sum,pivot_sum hu,mul_zero]

theorem MaximalRank.expand (hm : MaximalRank z w r) (hc : minor H c ≠ 0)
    {F : V → K[X]}
    (h : ∃ᶠ n in atTop, Null (atX H (z n)) (w n) ∧ pairing (w n) F (z n) = 0) (v : V) :
    minor H c * F v = ∑ i, F (c i) * minor H (Function.update c i v) := by
  let G v := ∑ i, F (c i) * minor H (Function.update c i v)
  apply sub_eq_zero.mp
  apply hm.vanish hc (F := fun u => minor H c * F u - G u) _ _ v
  · intro j
    simp [G,minor_pivot,mul_ite,mul_comm]
  · refine h.mono fun n hn => ⟨hn.1,?_⟩
    have hg : pairing (w n) G (z n) = 0 := pivot_expand hn.1 c F
    simp only [pairing,Polynomial.eval_sub,Polynomial.eval_mul,mul_sub,sum_sub_distrib,
      mul_left_comm (w n _) ((minor H c).eval _),← mul_sum]
    exact sub_eq_zero.mpr ((mul_eq_zero_of_right _ hn.2).trans hg.symm)

theorem MaximalRank.includes (hm : MaximalRank z w r) (hc : minor H c ≠ 0)
    {F : V → K[X]}
    (h : ∃ᶠ n in atTop, Null (atX H (z n)) (w n) ∧ pairing (w n) F (z n) = 0)
    {x : K} (hx : (minor H c).eval x ≠ 0) {u : V → K} (hu : Null (atX H x) u) :
    pairing u F x = 0 := by
  apply (mul_eq_zero.mp (show (minor H c).eval x * pairing u F x = 0 from ?_)).resolve_left hx
  have he := pivot_expand hu c F
  simp only [← hm.expand hc h] at he
  simpa only [pairing,Polynomial.eval_mul,mul_left_comm (u _) ((minor H c).eval _),← mul_sum]
    using he

theorem MaximalRank.ratio (hm : MaximalRank z w r) (hc : minor H c ≠ 0)
    {G : SystemOf V r K[X]} (hg : minor G c ≠ 0)
    (h : ∃ᶠ n in atTop, Null (atX H (z n)) (w n) ∧ Null (atX G (z n)) (w n)) :
    ∃ a b : K[X], a ≠ 0 ∧ b ≠ 0 ∧ ∀ e, a * minor G e = b * minor H e := by
  refine ⟨minor H c ^ Fintype.card (Fin r),
    minor G c * minor H c ^ (Fintype.card (Fin r) - 1),
    pow_ne_zero _ hc,mul_ne_zero hg (pow_ne_zero _ hc),fun e => ?_⟩
  have he : minor H c • square G e =
      square G c * ((square H c).adjugate * square H e) := by
    apply Matrix.ext
    intro i j
    have hf : ∃ᶠ n in atTop,
        Null (atX H (z n)) (w n) ∧ pairing (w n) (fun v => G v i) (z n) = 0 :=
      h.mono fun _ hn => ⟨hn.1,hn.2 i⟩
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    change minor H c * G (e j) i = _
    rw [hm.expand hc hf]
    refine sum_congr rfl fun k _ => ?_
    rw [minor_update,Matrix.cramer_eq_adjugate_mulVec]
    rfl
  have hh := congrArg Matrix.det he
  rw [det_smul,det_mul,det_mul,det_adjugate,← mul_assoc] at hh
  exact hh

end TruthMines.DyadicFractions

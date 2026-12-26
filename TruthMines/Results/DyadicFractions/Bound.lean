module

public import TruthMines.Results.DyadicFractions.Primitive
public import TruthMines.Results.DyadicFractions.Elimination

/-!
# A uniform degree bound for primitive maximal minors

Choose a pivot minor still visible at zero after removal of the
common factor. Replace each pivot equation by a short equation,
retaining a diagonal pivot block. The maximal rank argument then
shows that the primitive coordinates divide those of a system
of uniformly bounded degree.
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
variable {P : (Fin r → V) → K[X]}

structure Reduced (H : SystemOf V r K[X]) (P : (Fin r → V) → K[X]) : Prop where
  unit : SpansUnit P
  factor : ∃ d : K[X], d ≠ 0 ∧ ∀ c, minor H c = d * P c

theorem Full.reduce (h : Full H) : ∃ P, Reduced H P := by
  obtain ⟨P,d,hd,hu,he⟩ := primitive_exists h
  exact ⟨P,hu,d,hd,he⟩

theorem Reduced.pivot (h : Reduced H P) (c : Fin r → V) (i j : Fin r) :
    P (Function.update c i (c j)) = if i = j then P c else 0 := by
  obtain ⟨d,hd,he⟩ := h.factor
  apply mul_left_cancel₀ hd
  rw [← he,minor_pivot,he,mul_ite,mul_zero]

theorem Reduced.short (h : Reduced H P) (hs : Shortens z w B)
    (hc : (P c).eval 0 ≠ 0) :
    ∃ G : SystemOf V r K[X], minor G c ≠ 0 ∧ (∀ v i, (G v i).natDegree ≤ B) ∧
      ∀ᶠ n in atTop, Null (atX H (z n)) (w n) → Null (atX G (z n)) (w n) := by
  let F (i : Fin r) (v : V) := P (Function.update c i v)
  have he (i) : (F i (c i)).eval 0 ≠ 0 := by simpa [F] using hc
  choose L hb hn hz hl using fun i => hs.cut (F i) (c i) (he i)
  let G : SystemOf V r K[X] := fun v i => L i v
  refine ⟨G,?_,fun v i => hb i v,?_⟩
  · have hg : square G c = Matrix.diagonal (fun i => L i (c i)) := by
      apply Matrix.ext
      intro i j
      rw [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst j; simp [square,G]
      · rw [ite_eq_right hij]
        exact hz i (c j) (by rw [show F i (c j) = _ from h.pivot c i j,ite_eq_right hij])
    rw [minor,hg,Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hn i
  · obtain ⟨d,hd,he⟩ := h.factor
    filter_upwards [eventually_all.mpr hl,hs.avoids d hd] with n hh hne hu i
    apply hh i
    have hu' := pivot_sum hu c i
    simp only [he,Polynomial.eval_mul,mul_left_comm (w n _) (d.eval _),← mul_sum] at hu'
    exact (mul_eq_zero.mp hu').resolve_left hne

omit [Fintype V] in
theorem minor_degree (hb : ∀ v i, (H v i).natDegree ≤ B) (c : Fin r → V) :
    (minor H c).natDegree ≤ r * B := by
  rw [minor,Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_intCast,zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ _i : Fin r, B := sum_le_sum fun i _ => hb _ _
    _ = _ := by simp

theorem Reduced.degree (h : Reduced H P) (hs : Shortens z w B) (hm : MaximalRank z w r)
    (hr : Repeats z w H) (e : Fin r → V) : (P e).natDegree ≤ r * B := by
  obtain ⟨c,hc⟩ := h.unit.some 0
  obtain ⟨G,hg,hb,hl⟩ := h.short hs hc
  obtain ⟨d,hd,he⟩ := h.factor
  have hc' : minor H c ≠ 0 := by
    rw [he]
    exact mul_ne_zero hd fun hh => hc (by rw [hh,Polynomial.eval_zero])
  obtain ⟨a,b,ha,hb',he'⟩ := hm.ratio hc' hg
    ((hr.2.and_eventually hl).mono fun _ hn => ⟨hn.1,hn.2 hn.1⟩)
  have hf (u) : a * minor G u = b*d * P u := by rw [he',he,mul_assoc]
  exact (h.unit.degree ha (mul_ne_zero hb' hd) hf e).trans (minor_degree hb e)

end TruthMines.DyadicFractions

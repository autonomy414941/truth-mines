module

public import TruthMines.Results.DiffusionSingularity.Cone
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

namespace Cone

variable {Ω : Type} {P : Cone Ω} {x y : Ω → ℝ} {a b : ℝ}

def Safe (P : Cone Ω) (x : Ω → ℝ) : Prop := ∃ a b, 0 < a ∧ P.Bound x a b

lemma Bound.safe (hx : P.Bound x a b) (ha : 0 < a) : P.Safe x := ⟨_,_,ha,hx⟩
lemma Safe.bdd (hx : P.Safe x) : P.Bdd x := by
  obtain ⟨_,_,_,h⟩ := hx
  exact h.bdd

lemma Safe.pos (hx : P.Safe x) : P x := by
  obtain ⟨_,_,ha,h⟩ := hx
  exact h.nonneg ha.le

lemma Safe.mk (hx : P.Bdd x) (ha : 0 < a) (hl : P (x - C a)) : P.Safe x := by
  obtain ⟨_,b,h⟩ := hx
  exact ⟨a, max a b, ha, hl, P.upper h.hi (le_max_right _ _), le_max_left _ _⟩

lemma Safe.pow (hx : P.Safe x) (n : ℕ) : P.Safe (x^n) := by
  obtain ⟨a,b,ha,h⟩ := hx
  induction n with
  | zero => rw [pow_zero]; exact (P.bound_self _).safe zero_lt_one
  | succ n ih =>
    obtain ⟨c,d,hc,hi⟩ := ih
    rw [pow_succ]
    exact (hi.mul_nn h hc.le ha.le).safe (mul_pos hc ha)

lemma Bound.pow_upper (hx : P.Bound x a b) (ha : 0 ≤ a) (n : ℕ) :
    P.Bound (x^n) (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact P.bound_self 1
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact ih.mul_nn hx (pow_nonneg ha _) ha

/-- Uniform nonnegative polynomial approximation of a reciprocal from above.
The errors here are again certified by nonnegative polynomials. -/
theorem Safe.reciprocal (hx : P.Safe x) :
    ∃ t, P t ∧ P (t*x - C 1) ∧ P (C 2 - t*x) := by
  obtain ⟨a,b,ha,h⟩ := hx
  have hb := lt_of_lt_of_le ha h.le
  let r := C 1 - C b⁻¹ * x
  have hr : P.Bound r 0 (1 - b⁻¹*a) := by
    have hu := (P.bound_self 1).sub (h.scale (inv_pos.mpr hb).le)
    rw [inv_mul_cancel₀ hb.ne', sub_self] at hu
    exact hu
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/2 by norm_num)
    (show 1 - b⁻¹*a < 1 by linarith [mul_pos (inv_pos.mpr hb) ha])
  let s := ∑ i ∈ Finset.range n, r^i
  have hp := hr.nonneg le_rfl
  have hs : P s := P.sum _ _ fun i _ => P.pow hp i
  have he : C 2 * C b⁻¹ * s * x = C 2 * (1-r^n) := by
    have hh : s*(r-1) = r^n - 1 := geom_sum_mul _ _
    rw [show 1-r^n = -(s*(r-1)) by rw [hh]; ring]
    unfold r
    rw [c_one]
    ring
  refine ⟨_,P.mul (P.scale (by norm_num : (0:ℝ) ≤ 2) (P.const (inv_pos.mpr hb).le)) hs,?_,?_⟩
  · rw [he]
    exact P.of_ring (P.scale (by norm_num : (0:ℝ) ≤ 2)
      (P.upper (hr.pow_upper le_rfl n).hi hn.le)) fun i => by simp; ring
  · rw [he]
    exact P.of_ring (P.scale (by norm_num : (0:ℝ) ≤ 2) (P.pow hp n)) fun i => by simp; ring

/-- Stability under a sufficiently small, common, positive perturbation. -/
lemma Safe.perturb (hx : P.Safe x) (hy : P.Bdd y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → P.Safe (x - C t*y) := by
  obtain ⟨a,b,ha,h⟩ := hx
  obtain ⟨c,hc,hc'⟩ := hy.upper
  have hc0 : 0 < c := by linarith
  refine ⟨a/2/c, div_pos (by linarith) hc0, ?_⟩
  intro t ht ht'
  apply Safe.mk (h.bdd.sub ((P.bdd_const _).mul hy)) (by linarith : 0 < a/2)
  apply P.lower (a := a-t*c) _ (by linarith [(le_div_iff₀ hc0).mp ht'])
  exact P.of_ring (P.add h.lo (P.scale ht hc')) fun i => by simp; ring

end Cone

end TruthMines.Results.DiffusionSingularity

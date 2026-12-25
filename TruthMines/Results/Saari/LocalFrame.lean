module

public import TruthMines.Results.Saari.Places
public import TruthMines.Results.Saari.Frame

/-!
# Local comparison of two rank-one measurements

If inverse lengths have a pole while the potential does not, at least
two distinct directions attain the maximum. In the two-dimensional
frame the inertia identity then makes exactly one crossed product a
unit. The two sides of the Hermitian tensor are priced separately.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

def opposite (v : Valuation ℂ Γ) := Valuation.comap (starRingEnd ℂ) v

@[simp] lemma opp_apply (v : Valuation ℂ Γ) (z : ℂ) :
    opposite v z = v (conj z) := rfl

@[simp] lemma opp_opp (v : Valuation ℂ Γ) : opposite (opposite v) = v := by
  ext z
  simp

lemma vpos (v : Valuation ℂ Γ) {z : ℂ} (hz : z ≠ 0) : 0 < v z :=
  zero_lt_iff.mpr ((map_ne_zero _).mpr hz)

lemma small_sq {v : Valuation ℂ Γ} {z : ℂ} (hz : z ≠ 0)
    (hy : 1 < v (ir z)) : v (sq z) < 1 := by
  apply lt_of_mul_lt_mul_left (a := v (ir z)^2) _ zero_le
  rw [← map_pow, ← map_mul, ir_sq hz, map_one, mul_one, map_pow]
  exact one_lt_pow₀ hy (by decide)

namespace Frame

variable {E : Type*} {D : Frame E} {x : Plane} {v : Valuation ℂ Γ}

/-- The linear forms and all inverse basis changes are integral locally. -/
structure Unimodular (D : Frame E) (v : Valuation ℂ Γ) : Prop where
  fst : ∀ i, v (D.l i).1 ≤ 1
  snd : ∀ i, v (D.l i).2 ≤ 1
  minor : ∀ {i j}, i ≠ j → v (det (D.l i) (D.l j)) = 1

structure Good (D : Frame E) (v : Valuation ℂ Γ) : Prop where
  left : D.Unimodular v
  right : D.Unimodular (opposite v)
  weight : ∀ i, v (D.m i : ℂ) = 1
  cross : ∀ i j, Flat v (ip (D.l i) (D.l j))

lemma Good.swap (h : D.Good v) : D.Good (opposite v) where
  left := h.right
  right := by rw [opp_opp]; exact h.left
  weight i := by simp [h.weight]
  cross i j := by
    refine ⟨?_,fun hn => ?_⟩
    · rw [opp_apply, ip_conj]
      exact (h.cross j i).1
    rw [opp_apply, ip_conj]
    apply (h.cross j i).2
    rw [← ip_conj]
    simpa using hn

lemma nonzero_form (hx : D.free x) (i : E) : ip (D.l i) (D.l i) ≠ 0 := by
  intro hi
  obtain ⟨ha,hb⟩ := ip_zero hi
  exact hx i (by simp [ev,ha,hb])

lemma Good.unit_orth (h : D.Good v) (hx : D.free x) (hi : v (ip x x) = 1)
    {i : E} (hs : v (sq (ev (D.l i) x)) < 1) :
    v (sq (ev (D.l i) (orth x))) = 1 := by
  have he := parseval (D.l i) x
  rw [add_comm, ← eq_sub_iff_add_eq] at he
  rw [he, v.map_sub_eq_of_lt_left, map_mul, hi, (h.cross i i).2 (nonzero_form hx i), one_mul]
  rwa [map_mul,hi,(h.cross i i).2 (nonzero_form hx i),one_mul]

/-- At a double collision the product pairing the first form with the
conjugate of the second, or its conjugate, is a unit. -/
lemma Good.crossed (h : D.Good v) (hi : v (ip x x) = 1)
    {i j : E} (hij : i ≠ j) (hs : v (sq (ev (D.l i) x)) < 1)
    (ht : v (sq (ev (D.l j) x)) < 1) :
    v (ev (D.l i) x) * v (conj (ev (D.l j) x)) = 1 ∨
    v (ev (D.l j) x) * v (conj (ev (D.l i) x)) = 1 := by
  let a := ev (D.l i) x
  let b := ev (D.l j) x
  let g := ip (D.l i) (D.l j)
  let k := ip (D.l j) (D.l i)
  have he : v (g * a * conj b + k * b * conj a) = 1 := by
    have H := frame_sq (D.l i) (D.l j) x
    have hm : v (sq (det (D.l i) (D.l j)) * ip x x) = 1 := by
      rw [sq,map_mul,map_mul,h.left.minor hij,← opp_apply,h.right.minor hij,hi,one_mul,one_mul]
    have hl : v (ip (D.l j) (D.l j) * sq a + ip (D.l i) (D.l i) * sq b) < 1 := by
      apply v.map_add_lt
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (h.cross j j).1).trans_lt hs
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (h.cross i i).1).trans_lt ht
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq] at H
    dsimp [g,k,a,b]
    rw [H,v.map_sub_eq_of_lt_right,hm]
    rwa [hm]
  have hg : g ≠ 0 := by
    intro hz
    have hk : k = 0 := by rw [show k = conj g from (ip_conj ..).symm,hz,map_zero]
    simp [hz,hk] at he
  have hk : k ≠ 0 := by rw [show k = conj g from (ip_conj ..).symm]; simpa using hg
  have hf : v (g * a * conj b) * v (k * b * conj a) < 1 := by
    rw [map_mul,map_mul,map_mul,map_mul,(h.cross i j).2 hg,(h.cross j i).2 hk,
      one_mul,one_mul,mul_mul_mul_comm, show v a * v b * (v (conj b) * v (conj a)) =
        v (sq a) * v (sq b) by simp only [sq,map_mul]; ac_rfl]
    exact (mul_le_of_le_one_right zero_le ht.le).trans_lt hs
  have hn : v (g * a * conj b) ≠ v (k * b * conj a) := by
    intro heq
    have hh := v.map_add (g * a * conj b) (k * b * conj a)
    rw [he,heq,max_self] at hh
    rw [heq] at hf
    exact (not_le_of_gt hf) (one_le_mul_of_one_le_of_one_le hh hh)
  rw [v.map_add_of_distinct_val hn,map_mul,map_mul,map_mul,map_mul,
      (h.cross i j).2 hg,(h.cross j i).2 hk,one_mul,one_mul] at he
  exact (max_choice _ _).imp (fun h' => h'.symm.trans he) (fun h' => h'.symm.trans he)

variable [Fintype E]

lemma Good.two_peaks (h : D.Good v) (hp : v (D.potential x) ≤ 1)
    {M : Γ} (hM : 1 < M) {i : E} (hi : v (ir (ev (D.l i) x)) = M)
    (hall : ∀ k, v (ir (ev (D.l k) x)) ≤ M) :
    ∃ j, i ≠ j ∧ v (ir (ev (D.l j) x)) = M := by
  classical
  by_contra! hno
  have he : v (D.potential x) = M := by
    unfold potential
    rw [v.map_sum_eq_of_lt (j := i) (mem_univ i),map_mul,h.weight i,one_mul,hi]
    intro k hk
    have hn : i ≠ k := (show k ≠ i by simpa using hk).symm
    rw [map_mul,map_mul,h.weight i,h.weight k,one_mul,one_mul,hi]
    exact lt_of_le_of_ne (hall k) (hno k hn)
  exact (not_le_of_gt hM) (he ▸ hp)

end Frame
end TruthMines.Results.Saari

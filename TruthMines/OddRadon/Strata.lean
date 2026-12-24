module

public import TruthMines.OddRadon.Pairing

/-!
# Substitution of a subset of the critical values

Factoring out the corresponding linear polynomials removes those nodes
from the residue formula. Thus every incidence stratum uses the same
rank theorem, with fewer nodes.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K}
  {a b : ℕ} {w r : K → K} {z : K} {A B : K[X]}
variable {J : Finset K}

def nodes (J : Finset K) : K[X] := ∏ u ∈ J, (X - C u)

omit [DecidableEq K] in
theorem eval_nodes (J : Finset K) (t : K) :
    (nodes J).eval t = ∏ u ∈ J, (t-u) := by
  simp [nodes, eval_prod]

omit [DecidableEq K] in
theorem eval_nodes_zero {t : K} (ht : t ∈ J) :
    (nodes J).eval t = 0 := by
  rw [eval_nodes]
  exact Finset.prod_eq_zero ht (sub_self t)

omit [DecidableEq K] in
theorem eval_nodes_ne {t : K} (ht : t ∉ J) :
    (nodes J).eval t ≠ 0 := by
  rw [eval_nodes]
  refine Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr ?_
  exact fun e => ht (e.symm ▸ hu)

theorem remove (hj : J ⊆ s) :
    test s w (nodes J * A) = test (s \ J) w A := by
  unfold test
  rw [← Finset.sum_sdiff hj]
  have hz : (∑ t ∈ J, w t * (nodes J * A).eval t / ∏ u ∈ s.erase t, (t-u)) = 0 := by
    exact Finset.sum_eq_zero fun t ht => by rw [eval_mul, eval_nodes_zero ht]; simp
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hnt := (Finset.mem_sdiff.mp ht).2
  have hh : J ⊆ s.erase t := fun u hu =>
    mem_erase.mpr ⟨by rintro rfl; exact hnt hu, hj hu⟩
  have he : s.erase t \ J = (s \ J).erase t := by ext; simp; grind
  have hp := Finset.prod_sdiff (f := fun u => t-u) hh
  rw [he, ← eval_nodes J t] at hp
  rw [eval_mul, ← hp, mul_left_comm (w t), mul_comm ((nodes J).eval t),
    mul_div_mul_right _ _ (eval_nodes_ne hnt)]

def FullOn (s : Finset K) (w : K → K) (d : ℕ) : Prop :=
  ∀ J ⊆ s, ∀ a b : ℕ, a ≤ b → #J + a + b = d →
    ∀ A : K[X], A.natDegree ≤ a →
      (∀ B : K[X], B.natDegree ≤ b → test s w (nodes J * (A * B)) = 0) → A = 0

theorem all_strata (hr : ∀ t ∈ s, r t ^ 2 = t)
    (hz : ∀ t ∈ s, r t + z ≠ 0) {d : ℕ} (hn : #s = d + 3) :
    FullOn s r d ∧ FullOn s (moving r z) (d + 1) := by
  constructor
  · intro J hj a b hab hd A ha h
    have hc := Finset.card_sdiff_of_subset hj
    apply fixed_separates (s := s \ J) (r := r) (a := a) (b := b)
      (fun t ht => hr t (mem_sdiff.mp ht).1) (by omega) hab A ha
    intro B hb
    rw [← remove hj]
    exact h B hb
  · intro J hj a b hab hd A ha h
    have hc := Finset.card_sdiff_of_subset hj
    apply moving_separates (s := s \ J) (r := r) (z := z) (a := a) (b := b)
      (fun t ht => hr t (mem_sdiff.mp ht).1)
      (fun t ht => hz t (mem_sdiff.mp ht).1) (by omega) hab A ha
    intro B hb
    rw [← remove hj]
    exact h B hb

end

end TruthMines.OddRadon

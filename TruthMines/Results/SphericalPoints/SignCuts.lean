module

public import TruthMines.Results.SphericalPoints.Cell
public import Mathlib.Topology.Algebra.Polynomial

/-!
# A degree bound for cuts of the real locus
-/

@[expose] public section

open Polynomial
open scoped Classical

noncomputable section

namespace SphericalPoints.Cuts

lemma congr {d : ℕ} {P Q : ℝ → Prop} (hp : Cuts d P) (h : ∀ t, P t ↔ Q t) :
    Cuts d Q := (funext fun t => propext (h t)) ▸ hp

lemma sign {d : ℕ} (f : ℝ[X]) (hf : f.natDegree ≤ d)
    (Q : ℝ → Prop) (hl : ∀ x, Q x → 0 ≤ x) (hu : ∀ x, 0 < x → Q x) :
    Cuts d (fun t => Q (f.eval t)) := by
  refine ⟨f.roots.toFinset,(Multiset.toFinset_card_le _).trans (f.card_roots'.trans hf),?_⟩
  intro a b _ ha _hc h t hat htb
  by_cases hn : f = 0
  · simpa only [hn,eval_zero] using ha
  apply hu
  by_contra! hle
  obtain ⟨z,⟨haz,hzt⟩,hz⟩ := intermediate_value_Icc' hat f.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f.eval t) (f.eval a) from ⟨hle,hl _ ha⟩)
  exact h z (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)) ⟨haz,hzt.trans htb⟩

lemma term_bound {n p : ℕ} (f : ℝ[X]) (hf : f.natDegree ≤ n) (A : ℝ) :
    Cuts (n+n*p) fun t => 0 < f.eval t ∧ A * |f.eval t|^p ≤ 1 := by
  have hp := sign f hf (fun t => 0 < t) (fun _ h => h.le) (fun _ h => h)
  let g := 1 - C A * f^p
  have hg : g.natDegree ≤ n*p := by
    refine (natDegree_sub_le ..).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow,mul_comm]
    exact Nat.mul_le_mul_right p hf
  have hq := sign g hg (fun t => 0 ≤ t) (fun _ h => h) (fun _ h => h.le)
  refine (hp.and hq).congr fun t => and_congr_right fun ht => ?_
  simp only [g,eval_sub,eval_one,eval_mul,eval_C,eval_pow,sub_nonneg,abs_of_pos ht]

lemma slots {d : Slot → ℕ} {P : Slot → ℝ → Prop} (h : ∀ i, Cuts (d i) (P i)) :
    Cuts (d .a+d .b+d .c) (fun t => ∀ i, P i t) := by
  refine (((h .a).and (h .b)).and (h .c)).congr ?_
  intro t
  exact ⟨fun h i => by cases i; exact h.1.1; exact h.1.2; exact h.2,
    fun h => ⟨⟨h _,h _⟩,h _⟩⟩

end SphericalPoints.Cuts

module
public import TruthMines.Results.WilsonAdjointEdge.Separation
public import TruthMines.Results.WilsonAdjointEdge.Quadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Additivity of mass and energy for separated localized fields. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid} {A : Finset (Vertex L)} {v : ↥A → Field L}

namespace Separate

theorem local_sum (h : Separate (halo s) A)
    (hs : ∀ i : ↥A, Supported (window i.val s) (v i))
    (x : Vertex L) (i : Fin 4) (φ : Field L → ℝ) (hz : φ 0 = 0)
    (ht : ∀ u w : Field L, u x = w x → u (shiftSite x i) = w (shiftSite x i) → φ u = φ w) :
    φ (∑ j, v j) = ∑ j, φ (v j) := by
  have ho (j : ↥A) (hj : x ∉ window j.val (halo s)) :
      v j x = 0 ∧ v j (shiftSite x i) = 0 ∧ φ (v j) = 0 := by
    obtain ⟨ha,hb⟩ := outside_halo i hj
    have h1 := hs j _ ha
    have h2 := hs j _ hb
    exact ⟨h1,h2,(ht _ 0 h1 h2).trans hz⟩
  by_cases hw : ∃ j : ↥A, x ∈ window j.val (halo s)
  · obtain ⟨j,hj⟩ := hw
    have hn (k : ↥A) (hk : k ≠ j) : x ∉ window k.val (halo s) :=
      fun hx => hk (Subtype.ext (h k k.property j j.property x hx hj))
    rw [Finset.sum_eq_single_of_mem (f := fun k => φ (v k)) j (Finset.mem_univ _)
      (fun k _ hk => (ho k (hn k hk)).2.2)]
    apply ht
    · rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (fun k _ hk => (ho k (hn k hk)).1)]
    · rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (fun k _ hk => (ho k (hn k hk)).2.1)]
  push Not at hw
  rw [Finset.sum_eq_zero (f := fun k => φ (v k)) (fun k _ => (ho k (hw k)).2.2)]
  apply Eq.trans _ hz
  apply ht
  · rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun k _ => (ho k (hw k)).1
  · rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun k _ => (ho k (hw k)).2.1

theorem mass_add (h : Separate (halo s) A)
    (hs : ∀ i : ↥A, Supported (window i.val s) (v i)) :
    mass (∑ i, v i) = ∑ i, mass (v i) := by
  simp only [spin_mass]
  rw [Finset.sum_comm (s := Finset.univ (α := ↥A))]
  apply Finset.sum_congr rfl
  intro x _
  exact h.local_sum hs x 0 (fun w => ‖spin w x‖^2) (by simp)
    (fun u w hx _ => by simp [spin,hx])

theorem energy_add (h : Separate (halo s) A)
    (hs : ∀ i : ↥A, Supported (window i.val s) (v i)) (U : Config L) :
    energy U (∑ i, v i) = ∑ i, energy U (v i) := by
  simp only [spin_energy]
  rw [Finset.sum_comm (s := Finset.univ (α := ↥A))]
  apply Finset.sum_congr rfl
  intro e _
  exact h.local_sum hs e.1 e.2 (fun w => bondCost U w e) (by simp [bondCost])
    (fun u w hx hy => by simp [bondCost,spin,tip,hx,hy])

end Separate

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge

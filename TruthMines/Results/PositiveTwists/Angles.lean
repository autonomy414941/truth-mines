module

public import TruthMines.Results.PositiveTwists.Nodes
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Uniform separation of the roots at independently varying parameters -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

def phasePoint (a : ℝ) : ℂ := exp (a * I)

theorem norm_phasePoint (a : ℝ) : ‖phasePoint a‖ = 1 := by simp [phasePoint]

def rootSet (j : Fin (2*b)) : Set (Box b × ℝ) :=
  (univ ×ˢ Icc (node b j) (node b (j.val+1))) ∩ {q | profile q.1 q.2 = 0}

theorem roots_compact (j : Fin (2*b)) : IsCompact (rootSet j) :=
  (isCompact_univ.prod isCompact_Icc).inter_right (isClosed_eq (profile_cont b) continuous_const)

theorem roots_interior (hb : 7 ≤ b) {j : Fin (2*b)} {q : Box b × ℝ} (h : q ∈ rootSet j) :
    q.2 ∈ Ioo (node b j) (node b (j.val+1)) := by
  have hn (k : ℕ) (hk : k ≤ 2*b) : node b k ≠ q.2 := by
    intro he
    have hp := signs hb q.1 k hk
    rw [he, h.2, mul_zero] at hp
    exact lt_irrefl _ hp
  exact ⟨lt_of_le_of_ne h.1.2.1 (hn _ j.isLt.le), lt_of_le_of_ne h.1.2.2 (hn _ j.isLt).symm⟩

theorem angle_range (hb : 7 ≤ b) {j : Fin (2*b)} {q : Box b × ℝ} (h : q ∈ rootSet j) :
    q.2 ∈ Ico 0 (2*Real.pi) := by
  have hn := (node_mono hb).monotone
  rw [← node_zero b, ← node_end hb]
  exact ⟨(hn (Nat.zero_le _)).trans h.1.2.1,
    (roots_interior hb h).2.trans_le (hn j.isLt)⟩

theorem disjoint_roots (hb : 7 ≤ b) {i j : Fin (2*b)} {q w : Box b × ℝ}
    (hi : q ∈ rootSet i) (hj : w ∈ rootSet j) (hij : i ≠ j) :
    phasePoint q.2 ≠ phasePoint w.2 := by
  intro he
  have he' : Circle.exp q.2 = Circle.exp w.2 :=
    Subtype.ext (by simpa only [Circle.coe_exp, phasePoint] using he)
  have eq := Circle.exp_injOn_Ico (by simp : 2*Real.pi-0 ≤ 2*Real.pi)
    (angle_range hb hi) (angle_range hb hj) he'
  have hn := (node_mono hb).monotone
  rcases lt_or_gt_of_ne hij with h|h
  · exact eq.not_lt (((roots_interior hb hi).2.trans_le (hn h)).trans_le hj.1.2.1)
  · exact eq.symm.not_lt (((roots_interior hb hj).2.trans_le (hn h)).trans_le hi.1.2.1)

def angle (hb : 7 ≤ b) (c : Box b) (j : Fin (2*b)) := (arc_root hb c j).choose

def entry (hb : 7 ≤ b) (c : Box b) (j : Fin (2*b)) := phasePoint (angle hb c j)

theorem angle_mem (hb : 7 ≤ b) (c : Box b) (j : Fin (2*b)) :
    (c,angle hb c j) ∈ rootSet j :=
  ⟨⟨mem_univ _, Ioo_subset_Icc_self (arc_root hb c j).choose_spec.1⟩,
    (arc_root hb c j).choose_spec.2⟩

theorem entry_inj (hb : 7 ≤ b) (c : Box b) : Function.Injective (entry hb c) :=
  fun _ _ he => by_contra fun hn =>
    disjoint_roots hb (angle_mem hb c _) (angle_mem hb c _) hn he

theorem entry_unit (hb : 7 ≤ b) (c : Box b) (j : Fin (2*b)) : ‖entry hb c j‖ = 1 :=
  norm_phasePoint _

private theorem gap_two (hb : 7 ≤ b) (i j : Fin (2*b)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c d : Box b, i ≠ j → δ ≤ ‖entry hb c i - entry hb d j‖ := by
  by_cases he : i = j
  · exact ⟨1, zero_lt_one, fun _ _ hn => (hn he).elim⟩
  have hp := width_pos hb
  let e : Small b := ⟨0, by constructor <;> linarith⟩
  let c : Box b := ((e,e),⟨10 * width b, le_rfl, by linarith⟩)
  have hn : (rootSet i ×ˢ rootSet j).Nonempty :=
    ⟨((c,angle hb c i),(c,angle hb c j)), angle_mem hb c i, angle_mem hb c j⟩
  obtain ⟨⟨q,w⟩, hw, hm⟩ := ((roots_compact i).prod (roots_compact j)).exists_isMinOn hn
    (f := fun p => ‖phasePoint p.1.2 - phasePoint p.2.2‖)
    (by apply Continuous.continuousOn; unfold phasePoint; fun_prop)
  exact ⟨_, norm_sub_pos_iff.mpr (disjoint_roots hb hw.1 hw.2 he),
    fun c d _ => hm (show ((c,angle hb c i),(d,angle hb d j)) ∈ _ from
      ⟨angle_mem hb c i, angle_mem hb d j⟩)⟩

theorem gap (hb : 7 ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c d : Box b, ∀ i j, i ≠ j → δ ≤ ‖entry hb c i - entry hb d j‖ := by
  choose r hr h using gap_two hb
  let z : Fin (2*b) := ⟨0, by omega⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun p : Fin (2*b) × Fin (2*b) => r p.1 p.2) ⟨(z,z), Finset.mem_univ _⟩
  exact ⟨_, hr m.1 m.2, fun c d i j hij => (hm (i,j) (Finset.mem_univ _)).trans (h i j c d hij)⟩

end Local

end TruthMines.Results.PositiveTwists

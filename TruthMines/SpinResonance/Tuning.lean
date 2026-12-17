module

public import TruthMines.SpinResonance.Window
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public noncomputable section

namespace TruthMines.SpinResonance

open Set

variable {n : ℕ}

theorem extend_continuous {Z : Type*} [TopologicalSpace Z] {f : Z → Fin n → ℝ}
    (hf : Continuous f) (i : ℕ) : Continuous fun z => extend (f z) i := by
  unfold extend
  split
  · exact (continuous_apply _).comp hf
  · exact continuous_const

variable {Z : Type*} [TopologicalSpace Z] {f : Z → Background n} {E : Z → ℝ}

theorem leftLevel_continuous (hf : Continuous f) (hE : Continuous E) :
    Continuous fun z => leftLevel (f z) (E z) :=
  (hE.add (shift_continuous (v := fun z => extend (f z).1)
    (extend_continuous hf.fst) hE n)).add
    (shift_continuous (v := fun z => extend (f z).2.1) (extend_continuous hf.snd.fst) hE _)

theorem rightLevel_continuous (hf : Continuous f) (hE : Continuous E) :
    Continuous fun z => rightLevel (f z) (E z) :=
  (hE.add (shift_continuous (v := fun z => backward (extend (f z).1) n)
    (fun i => extend_continuous hf.fst (n-1-i)) hE n)).add
    (shift_continuous (v := fun z => extend (f z).2.2.1) (extend_continuous hf.snd.snd.fst) hE _)

/-- The tuning strip has a measurable projection, without a measurable
choice or any bound on the derivative of the selected energy. -/
def strip (n : ℕ) (d : ℝ) : Set (Fields n) :=
  {p | ∃ e ∈ Icc (-2 : ℝ) 2, p.1.2.2.2 = leftLevel p.1 e ∧ |p.2 - rightLevel p.1 e| ≤ d}

theorem strip_closed (d : ℝ) : IsClosed (strip n d) := by
  let A := Icc (-2 : ℝ) 2
  have : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  let s : Set (Fields n × A) := {z | z.1.1.2.2.2 = leftLevel z.1.1 z.2 ∧
    |z.1.2 - rightLevel z.1.1 z.2| ≤ d}
  have h : IsClosed s := by
    have hc : Continuous fun z : Fields n × A => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (isClosed_eq continuous_fst.fst.snd.snd.snd
      (leftLevel_continuous continuous_fst.fst hc)).inter
        (isClosed_le (continuous_fst.snd.sub
          (rightLevel_continuous continuous_fst.fst hc)).abs continuous_const)
  have he : strip n d = Prod.fst '' s := by
    ext p
    constructor
    · rintro ⟨e,he,hp⟩
      exact ⟨(p,⟨e,he⟩),hp,rfl⟩
    · rintro ⟨⟨p,e⟩,hp,rfl⟩
      exact ⟨e,e.property,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

theorem strip_fiber (p : Background n) (hp : p.2.2.2 ∈ Icc (0 : ℝ) 1) (d : ℝ) :
    ∃ c ∈ Icc (-4 : ℝ) 4, Icc (c-d) (c+d) ⊆ Prod.mk p ⁻¹' strip n d := by
  have ht : ∀ e : ℝ, e ≤ leftLevel p e ∧ leftLevel p e ≤ e+2 := by
    intro e
    unfold leftLevel target
    constructor <;> linarith [(shift_range (extend p.1) e n).1, (shift_range (extend p.1) e n).2,
      (shift_range (extend p.2.1) e (buffer n)).1, (shift_range (extend p.2.1) e (buffer n)).2]
  have hlow : leftLevel p (-2) ≤ p.2.2.2 := by
    linarith [(ht (-2)).2, hp.1]
  obtain ⟨e,he,heq⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
    (f := leftLevel p) (leftLevel_continuous continuous_const continuous_id).continuousOn
    (show p.2.2.2 ∈ Icc (leftLevel p (-2)) (leftLevel p 2) from
      ⟨hlow,by linarith [hp.2,(ht 2).1]⟩)
  refine ⟨rightLevel p e, ?_, ?_⟩
  · unfold rightLevel target
    have h₁ := shift_range (backward (extend p.1) n) e n
    have h₂ := shift_range (extend p.2.2.1) e (buffer n)
    exact ⟨by linarith [he.1,h₁.1,h₂.1], by linarith [he.2,h₁.2,h₂.2]⟩
  · intro y hy
    refine ⟨e,he,heq.symm, ?_⟩
    change |y - rightLevel p e| ≤ d
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

end TruthMines.SpinResonance

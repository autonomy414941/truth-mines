module

public import TruthMines.Results.SetAgreement.Space.Start

/-!
# Moving the input boxes to terminal chains

Choose a correction for each input box in increasing dimension.
The initial cell plus the corrections on its faces is a relative
cycle. Every correction can have its degree-zero terms removed since
they have empty boundary. This preserves the augmentation.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [Fintype P] [Fintype A] [DecidableEq P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Protocol P A V S D} {B : Box P D} {x : Disk P A V S} {k : ℕ}

abbrev MapChain (P A V S D : Type) := Box P D → Ch (Disk P A V S)

def sides (H : MapChain P A V S D) (B : Box P D) :=
  ∑ a ∈ Box.cuts B, H (Box.cut B a)

omit [Fintype A] [DecidableEq A] [DecidableEq S] in
theorem sides_twice (H : MapChain P A V S D) (B : Box P D) : sides (sides H) B = 0 := by
  funext f
  simp only [sides, sum_eval, Pi.zero_apply]
  exact Box.cuts_twice B (fun C => H C f)

namespace Regular

variable {g : Regular M} {H G : MapChain P A V S D}

def rim (g : Regular M) (H : MapChain P A V S D) (B : Box P D) :=
  pt (g.start B) + sides H B

def result (g : Regular M) (H : MapChain P A V S D) (B : Box P D) :=
  g.rim H B + bind (H B) (Disk.bd univ)

omit [Fintype A] in
theorem sides_result (g : Regular M) (H : MapChain P A V S D) (B : Box P D) :
    sides (g.result H) B = bind (g.rim H B) (Disk.bd univ) := by
  have he := sides_twice H B
  unfold sides at he
  unfold result rim sides
  rw [sum_add_distrib,sum_add_distrib,he,add_zero,add_bind,pt_bind,g.start_bd,sum_bind]

structure Correction (g : Regular M) (H : MapChain P A V S D) (B : Box P D) : Prop where
  level : On ((arena M B).Level M (Box.dim B + 1)) (H B)
  positive : On (fun x => 0 < x.dim univ) (H B)
  terminal : On (Terminal M) (g.result H B)

theorem Correction.faces (h : g.Correction H B) :
    bind (g.result H B) (Disk.bd univ) = sides (g.result H) B := by
  rw [g.sides_result,result]
  exact Scene.Level.boundary h.level

theorem rim_level (g : Regular M) (hb : Box.full B)
    (ih : ∀ a ∈ Box.cuts B, g.Correction H (Box.cut B a)) :
    On ((arena M B).Level M (Box.dim B)) (g.rim H B) := by
  refine .add (.atom ⟨g.initial hb,(g.dim B).le⟩) (On.sum fun a ha => ?_)
  apply (ih a ha).level.mono
  intro y hy
  exact ⟨InputCell.mono hy.1 (box_sub B a), le_trans hy.2 (Box.dim_cut ha).le⟩

theorem Correction.output (h : g.Correction H B) (hb : Box.full B)
    (ih : ∀ a ∈ Box.cuts B, g.Correction H (Box.cut B a)) :
    On (OutputCell M B) (g.result H B) := by
  have hr := Scene.Level.after (g.good B) (g.rim_level hb ih) h.level
  exact (hr.both h.terminal).mono fun _ he => ⟨he.1.1,he.2⟩

omit [DecidableEq S] [Fintype A] in
private theorem rim_cong (e : ∀ C, Box.dim C < Box.dim B → H C = G C) :
    g.rim H B = g.rim G B := by
  unfold rim sides
  exact congrArg (_ + ·) (sum_congr rfl fun a ha => e _ (by have := Box.dim_cut ha; omega))

theorem Correction.change (h : g.Correction H B)
    (e : ∀ C, Box.dim C ≤ Box.dim B → H C = G C) : g.Correction G B := by
  have hr := rim_cong (g := g) (B := B) (fun C hc => e C hc.le)
  exact ⟨e B le_rfl ▸ h.level,e B le_rfl ▸ h.positive,
    by rw [result,← hr,← e B le_rfl]; exact h.terminal⟩

def Choice (g : Regular M) (H : MapChain P A V S D) (B : Box P D)
    (w : Ch (Disk P A V S)) : Prop :=
  On ((arena M B).Level M (Box.dim B + 1)) w ∧ On (fun x => 0 < x.dim univ) w ∧
  On (Terminal M) (g.rim H B + bind w (Disk.bd univ))

theorem choice (g : Regular M) (hb : Box.full B)
    (hk : Box.dim B + Fintype.card A ≤ Fintype.card P) (hn : Box.dim B < Fintype.card P)
    (ih : ∀ a ∈ Box.cuts B, g.Correction H (Box.cut B a)) :
    ∃ w, g.Choice H B w := by
  have hd : On ((arena M B).Dead M) (bind (g.rim H B) (Disk.bd univ)) := by
    rw [← g.sides_result]
    exact .sum fun a ha => (ih a ha).terminal.mono fun _ h => terminal_iff.mpr h
  obtain ⟨w,hw,hw'⟩ := g.move hk hn B _ (g.rim_level hb ih) hd
  let Q (x : Disk P A V S) := 0 < x.dim univ
  have he : bind w (Disk.bd univ) = bind (keep Q w) (Disk.bd univ) := by
    have hh := (hw.rest Q).vanish (F := Disk.bd univ) fun _ hx => Disk.no_cuts hx.2
    rw [add_bind] at hh
    exact add_right_cancel (hh.trans (cancel _).symm)
  refine ⟨keep Q w,(hw.kept Q).mono fun _ h => h.1,(hw.kept Q).mono fun _ h => h.2,?_⟩
  rw [← he]
  exact hw'.mono fun _ h => terminal_iff.mp h

theorem corrections (g : Regular M) (hk : k + Fintype.card A ≤ Fintype.card P)
    (hn : k < Fintype.card P) (n : ℕ) :
    ∃ H, ∀ B, Box.full B → Box.dim B ≤ k → Box.dim B < n → g.Correction H B := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨G,hG⟩ := ih
    have hc (B) : ∃ w, Box.full B → Box.dim B ≤ k → Box.dim B = n → g.Choice G B w := by
      by_cases h : Box.full B ∧ Box.dim B ≤ k ∧ Box.dim B = n
      · obtain ⟨w,hw⟩ := g.choice (H := G) h.1 (by omega) (by omega) (by
          intro a ha
          have := Box.dim_cut ha
          exact hG _ (h.1.cut ha) (by omega) (by omega))
        exact ⟨w,fun _ _ _ => hw⟩
      exact ⟨0,fun hf he hn => (h ⟨hf,he,hn⟩).elim⟩
    choose w hw using hc
    let H : MapChain P A V S D := fun B => if Box.dim B = n then w B else G B
    refine ⟨H,fun B hf he hd => ?_⟩
    by_cases eq : Box.dim B = n
    · have h := hw B hf he eq
      have hh : H B = w B := ite_eq_left eq
      have er : g.rim H B = g.rim G B := rim_cong fun _ hy => ite_eq_right (by omega)
      exact ⟨hh.symm ▸ h.1,hh.symm ▸ h.2.1,by rw [result,er,hh]; exact h.2.2⟩
    exact (hG _ hf he (by omega)).change fun C h => Eq.symm (ite_eq_right (by omega))

end Regular

end TruthMines.Results.SetAgreement.Space

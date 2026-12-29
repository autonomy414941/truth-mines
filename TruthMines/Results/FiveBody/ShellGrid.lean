module

public import TruthMines.Results.FiveBody.Shell

/-!
# A finite dyadic cover in ten variables

At scale k = 2^n, round each length between k^(-10000) and k^10000 up
to a dyadic length. The grid has polynomial size in n.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

def scale (n : ℕ) := (2 : ℝ)^n

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_top : Tendsto scale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)

def InRange (k x : ℝ) : Prop := 1/k^10000 ≤ x ∧ x ≤ k^10000

abbrev Level (n : ℕ) := Fin (n*10000 + n*10000 + 1)
abbrev Grid (n : ℕ) := Fin 10 → Level n

def radius {n : ℕ} (i : Level n) : ℝ := 2^i.val / (2 : ℝ)^(n*10000)

lemma radius_pos {n : ℕ} (i : Level n) : 0 < radius i := by unfold radius; positivity

lemma round_up {n : ℕ} {x : ℝ} (h : InRange (scale n) x) :
    ∃ i : Level n, x ≤ radius i ∧ radius i ≤ 2*x := by
  let d := n*10000
  let f (i : ℕ) := (2:ℝ)^i/2^d
  have he : scale n ^ 10000 = 2^d := (pow_mul _ n 10000).symm
  have hl : f 0 ≤ x := by rw [← show 1 / scale n ^ 10000 = f 0 by simp [he,f]]; exact h.1
  have hu : x ≤ f (d+d) := by
    refine h.2.trans_eq ?_
    rw [he,show f (d+d) = (2:ℝ)^(d+d)/2^d by rfl,pow_add,mul_div_cancel_right₀ _ (by positivity)]
  have he' : ∃ i, x ≤ f i := ⟨_,hu⟩
  let j := Nat.find he'
  have hj : j ≤ d+d := Nat.find_min' he' hu
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,Nat.find_spec he',?_⟩
  change f j ≤ 2*x
  have hp : 0 < f 0 := by unfold f; positivity
  by_cases hz : j = 0
  · rw [hz]; linarith
  have hprev : ¬ x ≤ f (j-1) := Nat.find_min he' (show j-1 < j by omega)
  rw [show f j = 2*f (j-1) by
        unfold f
        rw [← mul_div_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j)]]
  linarith

def gridShell {n : ℕ} (i : Grid n) : Shell :=
  ⟨radius (i 0),radius (i 1),radius (i 2),radius (i 3),radius (i 4),radius (i 5),radius (i 6),radius (i 7),radius (i 8),radius (i 9)⟩

lemma grid_pos {n : ℕ} (i : Grid n) : (gridShell i).Pos :=
  ⟨radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _⟩

def Shell.Bounded (s : Shell) (k : ℝ) :=
  InRange k s.V ∧
  InRange k s.Q ∧
  InRange k s.R ∧
  InRange k s.r ∧
  InRange k s.N ∧
  InRange k s.D ∧
  InRange k s.W ∧
  InRange k s.L ∧
  InRange k s.B ∧
  InRange k s.J

def Shell.Rounds (s t : Shell) :=
  (s.V ≤ t.V ∧ t.V ≤ 2*s.V) ∧
  (s.Q ≤ t.Q ∧ t.Q ≤ 2*s.Q) ∧
  (s.R ≤ t.R ∧ t.R ≤ 2*s.R) ∧
  (s.r ≤ t.r ∧ t.r ≤ 2*s.r) ∧
  (s.N ≤ t.N ∧ t.N ≤ 2*s.N) ∧
  (s.D ≤ t.D ∧ t.D ≤ 2*s.D) ∧
  (s.W ≤ t.W ∧ t.W ≤ 2*s.W) ∧
  (s.L ≤ t.L ∧ t.L ≤ 2*s.L) ∧
  (s.B ≤ t.B ∧ t.B ≤ 2*s.B) ∧
  (s.J ≤ t.J ∧ t.J ≤ 2*s.J)

lemma Shell.Bounded.round {s : Shell} {n : ℕ} (h : s.Bounded (scale n)) :
    ∃ i : Grid n, s.Rounds (gridShell i) := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := h
  obtain ⟨iV,gV⟩ := round_up hV
  obtain ⟨iQ,gQ⟩ := round_up hQ
  obtain ⟨iR,gR⟩ := round_up hR
  obtain ⟨ir,gr⟩ := round_up hr
  obtain ⟨iN,gN⟩ := round_up hN
  obtain ⟨iD,gD⟩ := round_up hD
  obtain ⟨iW,gW⟩ := round_up hW
  obtain ⟨iL,gL⟩ := round_up hL
  obtain ⟨iB,gB⟩ := round_up hB
  obtain ⟨iJ,gJ⟩ := round_up hJ
  exact ⟨![iV,iQ,iR,ir,iN,iD,iW,iL,iB,iJ],gV,gQ,gR,gr,gN,gD,gW,gL,gB,gJ⟩

end PhaseChange
end TruthMines.FiveBody

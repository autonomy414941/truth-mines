module

public import TruthMines.ThermalPressure.Commutator
public import TruthMines.ThermalPressure.Layer
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Local operators and disjoint support on the physical space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- The algebra used in the transfer step. We only need products of
multipliers localized on s and central convolution operators on s. -/
inductive Inside (s : Finset (Edge L)) : Op L → Prop where
  | diag (F : Obs L) (h : ∀ e ∉ s, ∀ x U, F.1 (move e x U) = F.1 U) : Inside s F.M
  | link (e : Edge L) (he : e ∈ s) {q : LinkFn} (hq : Central q) : Inside s (linkOp e hq)
  | mul {A B : Op L} (ha : Inside s A) (hb : Inside s B) : Inside s (A * B)

namespace Inside

variable {s t : Finset (Edge L)} {A B : Op L}

theorem one (s : Finset (Edge L)) : Inside s 1 := by
  rw [← SliceObs.M_one (S := cube L) (N := 2)]
  exact diag _ (fun _ _ _ _ => rfl)

theorem mono (ha : Inside s A) (h : s ⊆ t) : Inside t A := by
  induction ha with
  | diag F hf => exact diag F fun e he => hf e (mt (@h e) he)
  | link e he hq => exact link e (h he) hq
  | mul _ _ ha hb => exact ha.mul hb

theorem adjoint (ha : Inside s A) : Inside s (star A) := by
  induction ha with
  | diag F hf =>
    rw [← SliceObs.M_star]
    apply diag
    intro e he x U
    change star (F.1 (move e x U)) = star (F.1 U)
    rw [hf e he]
  | link e he hq =>
    rw [linkOp_star]
    exact link _ he _
  | @mul A B _ _ ha hb =>
    have h : star (A*B) = star B * star A := star_mul A B
    rw [h]
    exact hb.mul ha

theorem commute (ha : Inside s A) (hb : Inside t B) (hd : Disjoint s t) : Commute A B := by
  induction ha with
  | diag F hf =>
    induction hb with
    | diag G _ => exact observable_commute F G
    | link e he hq => exact (link_commute_of_fixed e hq F (hf e
        (fun h => Finset.disjoint_left.mp hd h he))).symm
    | mul _ _ h1 h2 => exact h1.mul_right h2
  | link e he hq =>
    induction hb with
    | diag G hg => exact link_commute_of_fixed e hq G (hg e
        (fun h => Finset.disjoint_left.mp hd he h))
    | link f _ hp => exact linkOp_commute _ _ _ _
    | mul _ _ h1 h2 => exact h1.mul_right h2
  | mul _ _ h1 h2 => exact h1.mul_left h2

theorem layer_mem (s : Finset (Edge L)) {q : LinkFn} (hq : Central q) : Inside s (layer s hq) := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty]; exact one _
  | @insert e s he ih =>
    rw [layer_insert he]
    exact (link e (Finset.mem_insert_self ..) _).mul (ih.mono (Finset.subset_insert ..))

theorem loop_mem (f : Face L) : Inside (sides f) (loop f).M := by
  apply diag
  intro e he x U
  have h := face_unchanged e x U f he
  unfold faceDefect at h
  exact congrArg Complex.ofReal (sub_right_inj.mp h)

theorem wall_mem {u : Finset (Face L)} (β : ℝ) (h : ∀ f ∈ u, sides f ⊆ s) :
    Inside s (wall u β).M := by
  apply diag
  intro e he x U
  have h0 (f : Face L) (hf : f ∈ u) :=
    face_unchanged e x U f (fun he' => he (h f hf he'))
  simp only [wall, ContinuousMap.coe_mk, Finset.sum_congr rfl h0]

theorem nearby (s : Finset (Edge L)) (β : ℝ) : Inside (shell s) (wall (touched s) β).M :=
  wall_mem β fun f hf _ he => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, hf, he⟩)

theorem outside (s : Finset (Edge L)) (β : ℝ) : Inside sᶜ (wall (touched s)ᶜ β).M := by
  apply wall_mem
  intro f hf e he
  exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hf
    ((mem_touched _ _).mpr ⟨e, h, he⟩)

end Inside

end TruthMines.ThermalPressure

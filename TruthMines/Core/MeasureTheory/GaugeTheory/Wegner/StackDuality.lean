module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality
public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.FundamentalAdjoint
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.SheetTranslation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Representative invariance and the actual center-vortex stack

The exact Wegner transform is independent of every link coboundary. For
the existing translated center stack in the (0,d) plane, the seam
representative differs by the already formalized physical sheet translation.
Thus the scalar-free transform applies directly to the established
SU(2) center-vortex bound, without changing its direction or making a
claim about a physical mass gap.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators
open CenterFlux Ginibre

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- The existing Z2 counting partition is invariant under an actual link
coboundary of a twist. This is a finite link-coordinate change, not an
assumed topological invariance. -/
theorem centerPartition_coboundary (β : ℝ) (t : Plaquette4D L → Bool)
    (s : Link4D L → Bool) :
    centerPartition β (t+boundarySign s)=centerPartition β t := by
  rw [centerPartition_product,centerPartition_product]
  calc
    _ = ∑ v : Link4D L → Bool, ∏ p : Plaquette4D L,
      Real.exp (β*sign (t p+boundarySign (v+s) p)) := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.prod_congr rfl
        intro p _
        rw [boundary_add]
        simp only [Pi.add_apply]
        congr 2
        ac_rfl
    _ = _ := Equiv.sum_comp (Equiv.addRight s)
      (fun v => ∏ p : Plaquette4D L, Real.exp (β*sign (t p+boundarySign v p)))

/-- Every closed twist in a given flux sector has precisely the same
partition as its seam representative. -/
theorem centerPartition_closed_sector (β : ℝ) (t : ClosedFace L) :
    centerPartition β t.1 = centerPartition (L:=L) β (faceSector (fluxOf t)) := by
  obtain ⟨v,hv⟩ := closedFace_split t
  change t.1=faceSector (fluxOf t)+boundarySign v at hv
  nth_rw 1 [hv]
  exact centerPartition_coboundary β _ _

/-- The coupling relation is satisfiable by a strictly positive dual
coupling for every positive original coupling. -/
theorem dual_coupling_exists {β : ℝ} (hb : 0 < β) :
    ∃ βStar : ℝ, 0 < βStar ∧ Real.exp (-2*βStar)=Real.tanh β := by
  have hp : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hb) (Real.cosh_pos β)
  have hn := Real.log_neg hp (Real.tanh_lt_one β)
  refine ⟨-Real.log (Real.tanh β)/2,by linarith,?_⟩
  rw [show -2*(-Real.log (Real.tanh β)/2) = Real.log (Real.tanh β) by ring,Real.exp_log hp]

private theorem seam_neg_one {n : ℕ} [NeZero n] (z : ZMod n) :
    z.val+1=n ↔ z = -1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    constructor
    · intro h
      apply ZMod.val_injective
      rw [ZMod.val_neg_one]
      omega
    · intro h
      rw [h,ZMod.val_neg_one]

/-- The one magnetic bit corresponding to the existing (0,d) center stack.
For d=0 it is the zero label. -/
def stackLabel (d : Fin 4) : FluxLabel :=
  fun p => decide (p.1.1=0 ∧ p.1.2=d)

/-- The seam representative of the existing (0,d) stack is exactly its
translated stack at the two wrapping coordinates. -/
theorem faceSector_stack (d : Fin 4) :
    (faceSector (stackLabel d) : Plaquette4D L → Bool) = stack d (-1) (-1) := by
  funext p
  obtain ⟨⟨x,i,j⟩,hij⟩ := p
  change sectorForm (faceLabel (stackLabel d)) (planeAxesSet ⟨(i,j),hij⟩) x = _
  unfold sectorForm
  rw [faceLabel_plane]
  have h : (∀ k ∈ planeAxesSet ⟨(i,j),hij⟩, (x k).val+1=L k) ↔ x i = -1 ∧ x j = -1 := by
    constructor
    · intro h
      exact ⟨(seam_neg_one _).mp (h i (by simp [planeAxesSet])),
        (seam_neg_one _).mp (h j (by simp [planeAxesSet]))⟩
    · rintro ⟨hi,hj⟩ k hk
      have e : k=i ∨ k=j := by simpa [planeAxesSet] using hk
      rcases e with rfl|rfl
      · exact (seam_neg_one _).mpr hi
      · exact (seam_neg_one _).mpr hj
  by_cases hi : i=0
  · subst i
    by_cases hj : j=d
    · subst j
      by_cases hc : x 0 = -1 ∧ x d = -1
      · rw [ite_eq_left (h.mpr hc)]
        simp [stackLabel,stack,hc.1,hc.2]
      · rw [ite_eq_right (fun h' => hc (h.mp h'))]
        simp [stack,hc]
        rfl
    · simp [stackLabel,stack,hj,show (0 : Bool)=false from rfl]
  · simp [stackLabel,stack,hi,show (0 : Bool)=false from rfl]

/-- The canonical stack used in the existing physical vortex free energy
has the partition of the corresponding seam flux sector. Use the adopted
sheet-translation coboundary, not a second translation construction. -/
theorem centerPartition_stack_sector (β : ℝ) (d : Fin 4) (hd : d ≠ 0) :
    centerPartition (L:=L) β (stack d 0 0) = centerPartition (L:=L) β (faceSector (stackLabel d)) := by
  obtain ⟨s,hs⟩ := Vortex.stack_coboundary (L:=L) d hd (-1) (-1)
  have e : (faceSector (stackLabel d) : Plaquette4D L→Bool) = stack d 0 0 + boundarySign s := by
    rw [faceSector_stack]
    funext p
    change stack d (-1) (-1) p = (stack d 0 0 p ^^ boundarySign s p)
    rw [hs p]
    cases stack d (-1) (-1) p <;> cases stack d 0 0 p <;> rfl
  rw [e,centerPartition_coboundary]

/-- Exact dual sector expression for the Z2 ratio that occurs in the
existing center-vortex bound. -/
theorem centerPartition_stack_wegner_ratio (β βStar : ℝ)
    (h : Real.exp (-2*βStar)=Real.tanh β) (d : Fin 4) (hd : d ≠ 0) :
    centerPartition (L:=L) β (stack d 0 0) /
      centerPartition (L:=L) β (fun _ => false) =
    (∑ r : FluxLabel, sign (fluxPair (stackLabel d) r)*centerPartition βStar (faceSector r : Plaquette4D L → Bool)) /
      ∑ r : FluxLabel, centerPartition βStar (faceSector r : Plaquette4D L → Bool) := by
  rw [centerPartition_stack_sector β d hd,centerPartition_wegner_ratio β βStar h]

/-- The original physical SU(2) Wilson vortex free-energy bound, with its
Z2 comparison term expressed as the complete dual flux-sector sum. -/
theorem centerVortex_wegner_domination (β βStar : ℝ)
    (h : Real.exp (-2*βStar)=Real.tanh |β|) (d : Fin 4) (hd : d ≠ 0) :
    Vortex.vortexFreeEnergy (L:=L) β d ≤
      -Real.log ((∑ r : FluxLabel, sign (fluxPair (stackLabel d) r)*centerPartition βStar (faceSector r : Plaquette4D L → Bool)) /
        ∑ r : FluxLabel, centerPartition βStar (faceSector r : Plaquette4D L → Bool)) := by
  rw [← centerPartition_stack_wegner_ratio (L:=L) |β| βStar h d hd]
  exact centerVortex_ginibre_domination β d

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

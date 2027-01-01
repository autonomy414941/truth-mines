/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows3
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4Zero
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4One
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4Two
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4Three
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4Four
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4Five
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4Six
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRow4Seven

/-! # Native connected weighted Wick sums over the verified small rows. -/

@[expose] public section
set_option autoImplicit false
open Finset
open TruthMines.Core.Probability.GaussianWick
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap
noncomputable section

def connRows4 : Fin 8→Finset (Finset (Finset (Fin 8))) :=
  ![connRow4zero,connRow4one,connRow4two,connRow4three,connRow4four,connRow4five,connRow4six,connRow4seven]

theorem connRows4_exact (b : Fin 8) :
    connectedPairRow (wickLegVertex (n:=4)) 0 b=connRows4 b := by
  fin_cases b
  · exact connRow4zero_exact
  · exact connRow4one_exact
  · exact connRow4two_exact
  · exact connRow4three_exact
  · exact connRow4four_exact
  · exact connRow4five_exact
  · exact connRow4six_exact
  · exact connRow4seven_exact

theorem connRows4_shapes (b : Fin 8) (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRows4 b) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  fin_cases b
  · exact connRow4zero_shapes Q hQ
  · exact connRow4one_shapes Q hQ
  · exact connRow4two_shapes Q hQ
  · exact connRow4three_shapes Q hQ
  · exact connRow4four_shapes Q hQ
  · exact connRow4five_shapes Q hQ
  · exact connRow4six_shapes Q hQ
  · exact connRow4seven_shapes Q hQ

theorem connRows4_counts (b : Fin 8) :
    ((connRows4 b).filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=
      (![0,0,4,4,0,0,4,4]:Fin 8→ℕ) b ∧
    ((connRows4 b).filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=
      (![0,0,4,4,4,4,0,0]:Fin 8→ℕ) b ∧
    ((connRows4 b).filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=
      (![0,0,0,0,4,4,4,4]:Fin 8→ℕ) b := by
  fin_cases b
  · exact connRow4zero_counts
  · exact connRow4one_counts
  · exact connRow4two_counts
  · exact connRow4three_counts
  · exact connRow4four_counts
  · exact connRow4five_counts
  · exact connRow4six_counts
  · exact connRow4seven_counts

private theorem prod_boundaryEdgeImage_of_card {n : ℕ} (Q : Finset (Finset (Fin (n*2))))
    (h : (boundaryEdgeImage (wickLegVertex (n:=n)) Q).card=Q.card)
    (W : Finset (Fin n)→ℂ) :
    (∏ B∈Q,W (B.image wickLegVertex))=
      ∏ e∈boundaryEdgeImage (wickLegVertex (n:=n)) Q,W e := by
  symm
  exact Finset.prod_image (Finset.card_image_iff.mp h)

theorem sum_connectedWick3 (W : Finset (Fin 3)→ℂ) :
    (∑ P : FullPairing (Fin 6),
        if boundaryComponents P (wickLegVertex (n:=3))=⊤
        then ∏ B∈P.val.parts,W (B.image wickLegVertex) else 0)=
      8 * ∏ e∈wickCycle3,W e := by
  classical
  rw [sum_connectedPair_rows (wickLegVertex (n:=3)) (0:Fin 6) (fun Q=>∏ B∈Q,W (B.image wickLegVertex))]
  simp_rw [connRows3_exact]
  calc
    _ = ∑ b : Fin 6, (connRows3 b).card • (∏ e∈wickCycle3,W e) := by
      apply sum_congr rfl
      intro b _
      rw [← sum_const]
      apply sum_congr rfl
      intro Q hQ
      obtain ⟨hc,he⟩ := connRows3_shapes b Q hQ
      rw [prod_boundaryEdgeImage_of_card Q (by rw [he,hc]; decide),he]
    _ = _ := by
      simp_rw [connRows3_counts,nsmul_eq_mul]
      simp [Fin.sum_univ_succ]
      ring

theorem sum_connectedWick4 (W : Finset (Fin 4)→ℂ) :
    (∑ P : FullPairing (Fin 8),
        if boundaryComponents P (wickLegVertex (n:=4))=⊤
        then ∏ B∈P.val.parts,W (B.image wickLegVertex) else 0)=
      16*((∏ e∈wickCycle4a,W e)+(∏ e∈wickCycle4b,W e)+(∏ e∈wickCycle4c,W e)) := by
  classical
  rw [sum_connectedPair_rows (wickLegVertex (n:=4)) (0:Fin 8) (fun Q=>∏ B∈Q,W (B.image wickLegVertex))]
  simp_rw [connRows4_exact]
  let V (S : Finset (Finset (Fin 4))) := ∏ e∈S,W e
  have hab : wickCycle4a≠wickCycle4b := by decide
  have hac : wickCycle4a≠wickCycle4c := by decide
  have hbc : wickCycle4b≠wickCycle4c := by decide
  have hrow (b : Fin 8) :
      (∑ Q∈connRows4 b,∏ B∈Q,W (B.image wickLegVertex)) =
        ((connRows4 b).filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card • V wickCycle4a +
        ((connRows4 b).filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card • V wickCycle4b +
        ((connRows4 b).filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card • V wickCycle4c := by
    simp only [← sum_const, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro Q hQ
    obtain ⟨hc,he|he|he⟩ := connRows4_shapes b Q hQ <;>
      rw [prod_boundaryEdgeImage_of_card (n:=4) Q (by rw [he,hc]; decide) W,he] <;>
      simp [V,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  simp_rw [hrow]
  calc
    _ = ∑ b : Fin 8,
        ((![0,0,4,4,0,0,4,4]:Fin 8→ℕ) b • V wickCycle4a +
        (![0,0,4,4,4,4,0,0]:Fin 8→ℕ) b • V wickCycle4b +
        (![0,0,0,0,4,4,4,4]:Fin 8→ℕ) b • V wickCycle4c) := by
      apply sum_congr rfl
      intro b _
      obtain ⟨ha,hb,hc⟩ := connRows4_counts b
      rw [ha,hb,hc]
    _ = _ := by
      simp [Fin.sum_univ_succ,nsmul_eq_mul,V]
      ring

end
end TruthMines.Results.YangMills4DMassGap
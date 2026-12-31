module

public import TruthMines.Results.BlackwellInterleave.Frequency
public import TruthMines.Results.BinaryMultiplyingChannel.Alphabet
public import TruthMines.Results.BinaryMultiplyingChannel.Cycle

/-!
# Cells of the construction

A cell is either a singleton with no left heavy symbol or a pair with
one left heavy symbol. In the latter, the position is determined by the
subclass of the heavy letter after a public swap. The right view still
shows its two letters in physical order.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

abbrev Hub := Fin 9
abbrev Thin := Fin 6
abbrev Big := Fin 5 ⊕ Fin 9
abbrev Small := Thin ⊕ Hub
abbrev Glyph := Letter Hub Thin Big
abbrev Hole := Gap Hub Thin
abbrev Spot := Light Hub Thin Big
abbrev Bend := Elbow Hub Thin Big
abbrev Cell := (Big × Hub) × Spot

def middle (u : Hub) : Glyph := .inr (.inr u)

def px (w : Cell) := (w.1.1,nx w.2)
def py (w : Cell) := order w.1.1.isRight (middle w.1.2,ny w.2)

theorem order_inj {Z : Type} (b : Bool) : Function.Injective (order (U := Z) b) :=
  fun _ _ h ↦ by simpa using congrArg (order b) h

theorem joint_pair : Joint px py := by
  rintro ⟨⟨d,u⟩,s⟩ ⟨⟨d',v⟩,t⟩ h
  simp only [both,px,py,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,hs⟩,he⟩ := h
  obtain ⟨hu,hy⟩ := Prod.mk.inj (order_inj _ he)
  rw [show s = t from joint_light (Prod.ext hs hy)]
  simpa [middle] using hu

def inSpot (w : Spot) : Prop := w.isLeft
def inPair (w : Cell) : Prop := inSpot w.2

private theorem spot_wide (w : Spot) : inSpot w ↔ wide (ny w) := by
  cases w <;> simp [inSpot,ny,wide]

theorem local_spot : Local (ny : Spot → _) inSpot := by
  intro u v h
  simp only [spot_wide,h]

private theorem pair_wide (w : Cell) : inPair w ↔ (wide (py w).1 || wide (py w).2) := by
  rw [inPair,spot_wide,py]
  cases w.1.1.isRight <;> simp [order,middle,wide]

theorem local_pair : Local py inPair := by
  intro u v h
  simp only [pair_wide,h]

theorem hub_size : mass Hub = 9 := by simp [Hub,mass]
theorem thin_size : mass Thin = 6 := by simp [Thin,mass]
theorem big_size : mass Big = 14 := by norm_num [Big,mass]
theorem hole_size : mass Hole = 189 := by norm_num [Hole,mass_gap,hub_size,thin_size]
theorem spot_size : mass Spot = 315 := by
  rw [mass_light,hub_size,big_size,hole_size]
  norm_num
theorem bend_size : mass Bend = 441 := by
  rw [mass_elbow,hub_size,big_size,spot_size]
  norm_num

theorem proportion_bend : portion (heavy : Bend → Prop) = 2/7 := by
  have hh := heavy_mass (U := Hub) (T := Thin) (D := Big)
  rw [bend_size,big_size,hub_size] at hh
  linarith

theorem proportion_spot : portion inSpot = 2/5 := by
  let e : Hub × Big ≃ Subtype inSpot := branchEquiv Sum.inl Sum.inl_injective (fun _ ↦ rfl)
    (by rintro (a|b) hh <;> simp [inSpot] at hh ⊢)
  have hh := mass_portion inSpot
  rw [← mass_equiv e,spot_size,mass_prod,hub_size,big_size] at hh
  linarith

theorem proportion_pair : portion inPair = 2/5 := by
  rw [portion,avg_prod]
  change avg (fun _ : Big × Hub ↦ portion inSpot) = _
  rw [avg_const,proportion_spot]

end TruthMines.BMC.Corner.Interleave

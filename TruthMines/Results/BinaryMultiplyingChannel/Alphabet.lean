module

public import TruthMines.Results.BinaryMultiplyingChannel.Branches

/-!
# The three symbol classes

Each terminal's alphabet consists of a central class `U`, a thin class
`T` and a heavy class `D`. The first AND tests noncentrality. On output
zero, both symbols are central or exactly one is on an arm of the resulting
L-shaped support. A gap is a position with no heavy symbol.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical

abbrev Gap (U T : Type) := (U × U) ⊕ (T × U) ⊕ (U × T)
abbrev Light (U T D : Type) := (U × D) ⊕ Gap U T
abbrev Elbow (U T D : Type) := (D × U) ⊕ Light U T D
abbrev Letter (U T D : Type) := D ⊕ T ⊕ U

variable {U T D : Type}

def gx : Gap U T → T ⊕ U
  | .inl z => .inr z.1
  | .inr (.inl z) => .inl z.1
  | .inr (.inr z) => .inr z.1

def gy : Gap U T → T ⊕ U
  | .inl z => .inr z.2
  | .inr (.inl z) => .inr z.2
  | .inr (.inr z) => .inl z.2

def nx : Light U T D → T ⊕ U
  | .inl z => .inr z.1
  | .inr z => gx z

def ny : Light U T D → Letter U T D
  | .inl z => .inl z.2
  | .inr z => .inr (gy z)

def lx : Elbow U T D → Letter U T D
  | .inl z => .inl z.1
  | .inr z => .inr (nx z)

def ly : Elbow U T D → Letter U T D
  | .inl z => .inr (.inr z.2)
  | .inr z => ny z

def heavy (w : Elbow U T D) : Prop := w.isLeft

def central : Letter U T D → Bool
  | .inr (.inr _) => true
  | _ => false

def wide : Letter U T D → Bool
  | .inl _ => true
  | _ => false

theorem heavy_left (w : Elbow U T D) : heavy w ↔ wide (lx w) = true := by
  cases w <;> simp [heavy, lx, wide]

theorem local_heavy : Local (lx : Elbow U T D → _) heavy := by
  intro i j h
  simp only [heavy_left, h]

theorem joint_gap : Joint (gx : Gap U T → _) gy := by
  rintro (a | b | c) (d | e | f) h <;> simp [both, gx, gy, Prod.ext_iff] at h ⊢ <;> exact h

theorem joint_light : Joint (nx : Light U T D → _) ny := by
  rintro (a | b) (c | d) h <;> simp [both, nx, ny, Prod.ext_iff] at h ⊢
  · exact h
  · exact joint_gap (Prod.ext h.1 h.2)

theorem joint_elbow : Joint (lx : Elbow U T D → _) ly := by
  rintro (a | b) (c | d) h <;> simp [both, lx, ly, Prod.ext_iff] at h ⊢
  · exact h
  · exact joint_light (Prod.ext h.1 h.2)

variable [Fintype U] [Fintype T] [Fintype D]

theorem mass_gap :
    mass (Gap U T) = mass U * mass U + 2 * mass U * mass T := by
  simp only [Gap, mass_sum, mass_prod]
  ring

theorem mass_light :
    mass (Light U T D) = mass U * mass D + mass (Gap U T) := by
  rw [mass_sum, mass_prod]

theorem mass_elbow :
    mass (Elbow U T D) = mass D * mass U + mass (Light U T D) := by
  rw [mass_sum, mass_prod]

theorem heavy_mass :
    mass (Elbow U T D) * portion (heavy : Elbow U T D → Prop) = mass D * mass U := by
  let e : D × U ≃ {w : Elbow U T D // heavy w} :=
    branchEquiv Sum.inl Sum.inl_injective (fun _ ↦ by simp [heavy]) (by
      rintro (a | b) h <;> simp [heavy] at h ⊢)
  rw [mass_portion, ← mass_equiv e, mass_prod]

def baseGain (u t : ℝ) : ℝ := 2 * (price * (u * ent u t) - (u * u + 2 * u * t))

omit [Fintype D] in
theorem gap_bound [Nonempty U] [Nonempty T] :
    baseGain (mass U) (mass T) ≤ total (gx : Gap U T → _) gy := by
  let f : Gap U T → Bool := Sum.isLeft
  have hx : mass U * ent (mass U) (mass T) ≤ info f (gx : Gap U T → _) := by
    exact info_learn f gx Sum.inl (fun z ↦ .inr (.inr z)) Sum.inr
      Sum.inl_injective (Sum.inr_injective.comp Sum.inr_injective)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hy : mass U * ent (mass U) (mass T) ≤ info f (gy : Gap U T → _) := by
    exact info_learn f gy (fun z ↦ .inl z.swap) (fun z ↦ .inr (.inl z.swap)) Sum.inr
      (Sum.inl_injective.comp Prod.swap_injective)
      (Sum.inr_injective.comp (Sum.inl_injective.comp Prod.swap_injective))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hh := joint_gap.paid_only f Sum.isRight Sum.isRight
    (by rintro (a | b | c) <;> simp [gx, gy, f]) hx hy
  rw [mass_gap] at hh
  unfold baseGain
  linarith

end TruthMines.BMC

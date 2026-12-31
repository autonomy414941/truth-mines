module

public import TruthMines.Results.MatrixTrace.Product
public import TruthMines.Results.AverageTrace.Mark

/-!
# Allowable marks on rows

A marked letter can be queried on an ordinary row sequence, or as a
function of one common mask on every row seen so far. The second requirement
is preserved through each scale change by the product and history rules.
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace

variable {ι κ : Type} {Γ : Grades κ} {ρ : κ → ι → ι}
variable {D r s R : ℕ} {a b δ ε : ℝ} {z : ℂ} {P Q : MarkOn ι}

/-- Test the same row mark after simultaneously restricting all
the rows including the current row to I. -/
def restricted (ρ : κ → ι → ι) (P : MarkOn ι) (x : ι) : Surface ι κ :=
  fun U I => P (ρ I x) (U.map (ρ I))

def Balanced (Γ : Grades κ) (ρ : κ → ι → ι) (D : ℕ) (ε a δ : ℝ) (r : ℕ) (P : MarkOn ι) :=
  (∀ x, State a δ r (P x)) ∧ ∀ x, Layer Γ δ ε (D*r) r (restricted ρ P x)

lemma Balanced.widen (h : Balanced Γ ρ D ε a δ r P) (he : 0 ≤ ε)
    (ha : 0 ≤ b) (hb : b ≤ a) (hδ : 0 ≤ δ) (hr : r ≤ R) :
    Balanced Γ ρ D ε b δ R P :=
  ⟨fun x => (h.1 x).weaken ha hb hδ hr,
   fun x => (h.2 x).widen hδ he (Nat.mul_le_mul_left _ hr) hr⟩

lemma Balanced.mul (h : Balanced Γ ρ D ε a δ r P) (h' : Balanced Γ ρ D ε a δ s Q)
    (he : 0 ≤ ε) (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Balanced Γ ρ D ε a δ (r+s) (fun u x => P u x * Q u x) := by
  refine ⟨fun x => (h.1 x).mul (h'.1 x) ha hδ,fun x => ?_⟩
  rw [Nat.mul_add]
  exact (h.2 x).mul (h'.2 x) hδ he

variable [Inhabited ι]

lemma Balanced.past (h : Balanced Γ ρ D ε a δ r P) (he : 0 ≤ ε)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hz : Disk a δ 1 z) :
    Layer Γ δ ε (D*(r+1)) (r+1) (fun U I => past P z (U.map (ρ I))) := by
  refine .step (hz.weaken le_rfl ha hδ (Nat.succ_pos r)) (by simp [AverageTrace.past]) fun x => ?_
  have ht : ‖z/4^r‖ ≤ 1 := by
    rw [norm_div,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
    exact (div_le_one (by positivity)).mpr ((hz.unit ha).trans (one_le_pow₀ (by norm_num)))
  convert ((h.2 x).widen hδ he (Nat.mul_le_mul_left D (Nat.le_succ r)) le_rfl).scale ht using 1
  funext U I
  simp only [List.map_append,List.map_singleton,past_append,restricted]
  ring

/-- Only the outer alphabet changes. The rank on that alphabet pays
for at most D times as much rank on the shared column mask. -/
@[instance_reducible] def gridMarks (Γ : Grades κ) (ρ : κ → ι → ι)
    (D : ℕ) (he : 0 ≤ ε) : Marks ι where
  accept := Balanced Γ ρ D ε
  state h := h.1
  one _ _ := ⟨fun _ => .scalar norm_one.le,fun _ => .scalar norm_one.le⟩
  weaken h ha hb hδ hr := h.widen he ha hb hδ hr
  mul h h' ha hδ := h.mul h' he ha hδ
  reflect h := ⟨fun x => (h.1 x).conjugate,fun x => (h.2 x).reflect⟩
  history h ha hδ hz flag := by
    have hh := h.widen he ha le_rfl hδ (Nat.le_succ _)
    constructor
    · intro x
      apply State.mix (state_past h.1 ha hδ hz) (hh.1 x)
      split <;> norm_num
    intro x
    apply Layer.mix (h.past he ha hδ hz) (hh.2 x)
    split <;> norm_num

end

end TruthMines.Results.MatrixTrace

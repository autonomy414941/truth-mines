module

public import TruthMines.Results.LiftComposition.Greedy
public import TruthMines.Results.LiftComposition.Parallel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Cost of duplicating the selected assignment over the two lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {R X U T : Type} [Fintype R] [Fintype X] [Fintype U] [Fintype T]

namespace Sheet

variable (H : Gadget R X U T)

def duplicate (d : Assignment H) : Site R → X → ℂ
  | .inl (_, false, i) => d.l i
  | .inl (_, true, j) => d.r j
  | .inr (_, i, j) => d.z i j

omit [Fintype U] [Fintype R] in
theorem repeat_legal (d : Assignment H) : H.legal (duplicate H d) := by
  rintro (⟨s, _|_, i⟩|⟨s,i,j⟩)
  · exact d.hl i
  · exact d.hr i
  exact d.hz i j

omit [Fintype U] in
theorem repeat_energy (d : Assignment H) (τ : Twist R) :
    H.productEnergy τ (duplicate H d) = (2 * cost H d) / mass R := by
  unfold Gadget.productEnergy
  rw [Fintype.sum_bool,two_mul]
  rfl

omit [Fintype U] in
theorem cheaper [Nonempty R] (w : Layout R X → ℂ) (hw : H.state w) :
    ∃ (s : Bool) (p : Law (Layout R X)), ready H s univ p ∧
      2 * p.mean (original H s) ≤ H.energy (parallel R) w * mass R := by
  let p : Law (Layout R X) := ⟨fun z => ‖w z‖^2,fun _ => sq_nonneg _,hw.1⟩
  have h (t) : admissible p t (H.space t) :=
    fun z => ⟨_,hw.2 t z,fun _ => rfl⟩
  have hr (s) : ready H s univ p :=
    ⟨fun i => h (a s i),fun j _ => ⟨h (b s j), fun i _ => h (c s j i)⟩⟩
  have hc : H.energy (parallel R) w * mass R =
      p.mean (original H true) + p.mean (original H false) := by
    rw [Gadget.energy,div_mul_cancel₀ _ (show mass R ≠ 0 by unfold mass; positivity),← Law.add]
    have he : H.cost (parallel R) = fun w => original H true w + original H false w := by
      funext z
      rw [Gadget.cost,Fintype.sum_bool]
      rfl
    rw [he]
    rfl
  rw [hc]
  rcases le_total (p.mean (original H true)) (p.mean (original H false)) with l|l
  · exact ⟨true,p,hr _,by linarith⟩
  exact ⟨false,p,hr _,by linarith⟩

private theorem optimize {x y n h M : ℝ} (hn : 0 < n) (hh : 0 < h) (hm : 0 < M)
    (f : (Real.sqrt (h/n)/M) * x ≤ (Real.sqrt (h/n)/M) * y +
      2*n*(h + n*((Real.sqrt (h/n)/M)*M)^2)) :
    x ≤ y + 4 * n^2 * M * Real.sqrt (h/n) := by
  let t := Real.sqrt (h/n)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hh hn)
  have e : n*t^2 = h := by rw [show t^2 = h/n from Real.sq_sqrt (div_pos hh hn).le,
    mul_div_cancel₀ _ hn.ne']
  rw [div_mul_cancel₀ _ hm.ne'] at f
  apply le_of_mul_le_mul_left _ (div_pos ht hm)
  refine f.trans_eq ?_
  change t/M*y + 2*n*(h+n*t^2) = t/M * (y + 4*n^2*M*t)
  rw [← e]
  field_simp
  ring

theorem transfer [Nonempty R] (M : ℝ) (hm : 0 < M) (hu : 2 ≤ Fintype.card U)
    (hb : ∀ i j t a b z, |H.score i j t a b z| ≤ M)
    (w : Layout R X → ℂ) (hw : H.state w) (τ : Twist R) :
    ∃ u, H.legal u ∧ H.productEnergy τ u ≤ H.energy (parallel R) w +
      4 * M * Real.sqrt (Real.log (Fintype.card U) / Fintype.card (Part R)) := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s,p,hp,hs⟩ := cheaper H w hw
  have hl : 0 < Real.log (Fintype.card U) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card U from hu))
  let n : ℝ := Fintype.card (Part R)
  let t := Real.sqrt (Real.log (Fintype.card U) / n)
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨d,hd⟩ := select_sheet H s p hp (t/M) M (by unfold t; positivity) hb
  have bound := optimize hn hl hm hd
  refine ⟨duplicate H d,repeat_legal H d,?_⟩
  rw [repeat_energy]
  apply (div_le_iff₀ (show 0 < mass R by unfold mass; positivity)).mpr
  unfold mass at hs ⊢
  unfold n at bound
  linarith only [hs,bound]

end Sheet

end TruthMines.Results.LiftComposition

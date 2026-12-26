module

public import TruthMines.Results.WilsonElectricTail.Half

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

def upperSize (b R : ℝ) (n : ℕ) : ℝ :=
  (((n : ℝ)+1) / R^n)^2 * totalPrice b R ^ 2

variable {X : Type}

theorem local_upper {b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (F : Frame X) (l r : X) (n : ℕ) :
    |∫ u, inserted b n F l r u ∂du| ≤ upperSize b R n := by
  have hc : Continuous (inserted b n F l r) := by
    unfold inserted outer sides fan
    fun_prop
  rw [integral_prod _ (cInt hc)]
  apply abs_av
  intro s
  have hd : Continuous (fun z : Ends × Ends => inserted b n F l r (s,z)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  rw [integral_prod _ (cInt hd)]
  simp_rw [inserted_slice, integral_const_mul]
  let f := branch b s (detours F.past l r)
  let g := branch b s (detours F.future l r)
  change |sides b F l r s * project n f g| ≤ _
  have hv := Envelope.spatial hb.le F l r s
  rw [abs_mul, abs_of_pos hv.pos, upperSize, sq (totalPrice _ _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) hv.high).trans
  exact (branch_cost hb hR s _).double (branch_cost hb hR s _) hR n

theorem Regular.split [TopologicalSpace X] {F : Frame X} (h : Regular F) (b : ℝ) (n : ℕ) :
    Continuous (fun p : (X × X) × Star => inserted b n F p.1.1 p.1.2 p.2) := by
  have hs := h.side
  have hp := h.past
  have hf := h.future
  unfold inserted outer sides fan detours
  fun_prop

end TruthMines.Results.WilsonElectricTail

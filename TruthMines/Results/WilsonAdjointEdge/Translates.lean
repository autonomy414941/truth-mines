module
public import TruthMines.Results.WilsonAdjointEdge.Window
public import TruthMines.Results.WilsonAdjointEdge.WeightsSpin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A torus partition of unity obtained by translating the zero extension. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid}

theorem window_sub (x o : Vertex L) : x ∈ window o s ↔ x-o ∈ window (0 : Vertex L) s := by
  rw [window_translate,Finset.mem_image]
  exact ⟨fun ⟨z,hz,he⟩ => by rw [← he,add_sub_cancel_left]; exact hz,
    fun hz => ⟨x-o,hz,add_sub_cancel _ _⟩⟩

theorem sub_shift (x o : Vertex L) (i : Fin 4) :
    shiftSite x i - o = shiftSite (x-o) i := by
  ext j
  by_cases hj : j = i
  · subst j; simp [shiftSite]; ring
  · simp [shiftSite,hj]

theorem sum_sub (x : Vertex L) (f : Vertex L → ℝ) :
    ∑ o, f (x-o) = ∑ o, f o := by
  have hi : Function.Injective (fun o => x-o) := fun _ _ h => sub_right_injective h
  exact Equiv.sum_comp (Equiv.ofBijective _ hi.bijective_of_finite) f

namespace Fits

theorem ext_translate (h : Fits L s) (b : Grid → ℝ) (x o : Vertex L) :
    extend o s b x = extend (0 : Vertex L) s b (x-o) := by
  by_cases hx : x ∈ window o s
  · obtain ⟨z,hz,rfl⟩ := window_mem.mp hx
    rw [h.extend_eq o b hz,chart_translate,add_sub_cancel_left,h.extend_eq _ _ hz]
  rw [extend_zero hx, extend_zero (mt (window_sub x o).mpr hx)]

theorem partition (h : Fits L s) {b : Grid → ℝ} (hm : sizeSq s b = 1) (x : Vertex L) :
    ∑ o, extend o s b x ^ 2 = 1 := by
  simp_rw [h.ext_translate b x]
  rw [sum_sub x (fun y => extend 0 s b y ^ 2),h.extend_mass,hm]

theorem gradient (h : Fits L s) {b : Grid → ℝ} (hb : Outside s b) (x : Vertex L) (i : Fin 4) :
    (∑ o, (extend o s b (shiftSite x i)-extend o s b x)^2) ≤ free s b := by
  have hh (o : Vertex L) : extend o s b (shiftSite x i) - extend o s b x =
      extend 0 s b (shiftSite (x-o) i) - extend 0 s b (x-o) := by
    rw [h.ext_translate b _ o,h.ext_translate b x o,sub_shift]
  simp_rw [hh]
  rw [sum_sub x (fun y => (extend 0 s b (shiftSite y i)-extend 0 s b y)^2),
    ← h.extend_energy 0 hb]
  apply Finset.single_le_sum (f := fun j => ∑ y : Vertex L,
    (extend 0 s b (shiftSite y j)-extend 0 s b y)^2) _ (Finset.mem_univ i)
  exact fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Fits

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge

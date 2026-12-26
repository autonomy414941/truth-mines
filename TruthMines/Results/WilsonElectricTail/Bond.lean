module

public import TruthMines.Results.WilsonElectricTail.LocalLower

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

namespace RP

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem pull {K : X → X → ℝ} (h : RP K) {F : Y → X} (hF : Continuous F) :
    RP (fun x y => K (F x) (F y)) := by
  let t : C(Y × Y,X × X) := ⟨fun p => (F p.1,F p.2), by fun_prop⟩
  refine ⟨h.cont.comp t.continuous, fun L hL => ?_⟩
  apply h.test (L.comp (ContinuousMap.compCLM ℝ ℝ t))
  intro f
  exact hL (f.comp ⟨_,hF⟩)

variable [CompactSpace X] {b : ℝ} {F J : X → G}

theorem bond (hb : 0 ≤ b) (hf : Continuous F) (hj : Continuous J) :
    RP (fun x y => W b ((F x * (F y)⁻¹) * (J x * (J y)⁻¹)⁻¹)) := by
  convert wilson hb (show Continuous (fun x => (J x)⁻¹ * F x) by fun_prop) using 1
  funext x y
  rw [mul_inv_rev (J x), inv_inv, ← mul_assoc, W_swap b _ (J x)⁻¹]
  congr 1
  group

theorem bond_rest (hb : 0 ≤ b) (hf : Continuous F) (hj : Continuous J) :
    RP (fun x y => W b ((F x * (F y)⁻¹) * (J x * (J y)⁻¹)⁻¹) - Real.exp (-b)) := by
  convert wilson_rest hb (show Continuous (fun x => (J x)⁻¹ * F x) by fun_prop) using 1
  funext x y
  rw [mul_inv_rev (J x), inv_inv, ← mul_assoc, W_swap b _ (J x)⁻¹]
  congr 2
  group

theorem insertion (n : ℕ) (hf : Continuous F) (hj : Continuous J) :
    RP (fun x y => χ n ((F x * (F y)⁻¹) * (J x * (J y)⁻¹)⁻¹)) := by
  convert spin n (show Continuous (fun x => (J x)⁻¹ * F x) by fun_prop) using 1
  funext x y
  rw [mul_inv_rev (J x), inv_inv, ← mul_assoc, χ_swap n _ (J x)⁻¹]
  congr 1
  group

theorem arms {k : ℕ} {U : Fin k → X → G} (hb : 0 ≤ b) (hf : Continuous F)
    (hu : ∀ i, Continuous (U i)) :
    RP (fun x y => fan b (fun i => U i x * (U i y)⁻¹) (F x * (F y)⁻¹)) := by
  unfold fan
  apply prod Finset.univ (fun i x y => W b ((F x * (F y)⁻¹) * (U i x * (U i y)⁻¹)⁻¹))
  exact fun i _ => bond hb hf (hu i)

theorem difference {A B : X → X → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hb : RP B) (h : RP (fun x y => A x y - a)) (j : RP (fun x y => B x y - a)) :
    RP (fun x y => A x y * B x y - a * a) := by
  convert (h.mul hb).add (j.scale ha) using 1
  funext x y
  ring

end RP

end TruthMines.Results.WilsonElectricTail

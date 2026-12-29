module

public import TruthMines.Results.WilsonElectricTail.Statement.Torus
public import TruthMines.Results.WilsonElectricTail.Ratio

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

namespace Box

variable (B : Box)

theorem weight_pos (b : ℝ) (U : B.Layer) : 0 < B.layerWeight b U :=
  Finset.prod_pos fun _ _ => mul_pos (mul_pos (W_pos _ _) (W_pos _ _)) (W_pos _ _)

theorem join_pos (b : ℝ) (U V : B.Layer) (q : B.V → G) :
    0 < B.joinWeight b U V q := Finset.prod_pos fun _ _ => W_pos _ _

theorem inside_pos (b : ℝ) (x : B.Half) : 0 < B.inside b x :=
  mul_pos (Finset.prod_pos fun _ _ => B.weight_pos _ _)
    (Finset.prod_pos fun _ _ => B.join_pos _ _ _ _)

theorem cap_pos (b : ℝ) (U : B.Layer) (x : B.Half) : 0 < B.cap b U x :=
  mul_pos (B.weight_pos _ _) (B.join_pos _ _ _ _)

theorem cInside (b : ℝ) : Continuous (B.inside b) := by
  unfold inside layerWeight joinWeight surface layer line
  fun_prop

theorem cCap (b : ℝ) : Continuous (Function.uncurry (B.cap b)) := by
  unfold Function.uncurry cap layerWeight joinWeight surface last terminal layer line
  fun_prop

theorem cFar (p : B.V × Fin 3) : Continuous (B.far p) := by
  unfold far arch last terminal layer line
  fun_prop

theorem cNear (p : B.V × Fin 3) : Continuous (B.near p) := by
  unfold near arch layer line
  fun_prop

theorem cHop (v : B.V) (d : Fin 6) : Continuous (fun x => B.hop x v d) := by
  unfold hop layer
  by_cases h : d.val % 2 = 0 <;> simp only [h, ↓reduceIte] <;> fun_prop

theorem cPath (d : Fin 6) (j : Fin 5) : Continuous (B.path d j) := by
  unfold path line
  exact ((B.cHop _ _).mul (B.cHop _ _)).mul (continuous_apply _)

theorem regular : Regular B.frame :=
  ⟨fun _ _ => B.cPath _ _, fun _ => B.cPath _ _, fun _ => B.cPath _ _⟩

end Box

end TruthMines.Results.WilsonElectricTail

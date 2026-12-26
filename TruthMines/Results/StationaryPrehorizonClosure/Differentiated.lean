module

public import TruthMines.Results.StationaryPrehorizonClosure.Vekua
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Differentiation of the horizontal system with frozen surface gravity

P is the spatial one-form dX + kα. The parameter k represents twice
surface gravity, and is held constant during differentiation.
-/

abbrev Jx := Fin 3
abbrev Rows := Jx → Vec4 → ℝ

def reL (g : Sym2Field4) : Rows :=
  ![fun _ => 1, shift g, fun x => A g 1 x + shift g x * A g 2 x]

def imL (g : Sym2Field4) : Rows :=
  ![fun _ => 0, scale g, fun x => scale g x * A g 2 x]

def P (g : Sym2Field4) (k : ℝ) (j : Jx) (p : Vec4) :=
  Xd g j.succ p + k * α g j.succ p

def W (g : Sym2Field4) (j : Jx) := tw g j.succ

def dot (L f : Rows) (p : Vec4) := ∑ i, L i p * f i p

def part (i : Jx) (f : Vec4 → ℝ) : Vec4 → ℝ := pderiv4 i.succ f

def cdot (L f : Rows) (j : Jx) := dot (fun i => part j (L i)) f

def act (L : Rows) (f : Vec4 → ℝ) := dot L (fun i => part i f)

def insertion (g : Sym2Field4) (L : Rows) (j : Jx) :=
  dot L (fun i => curl g i.succ j.succ)

def discrepancy (g : Sym2Field4) (L : Rows) (b : Vec4 → ℝ) (j : Jx) (p : Vec4) :=
  insertion g L j p - b p * α g j.succ p

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4}

lemma part_eq {f f' : Vec4 → ℝ} (he : f =ᶠ[𝓝 p] f') (i : Jx) :
    part i f p = part i f' p := by
  unfold part pderiv4
  rw [he.fderiv_eq]

lemma part_add {f g : Vec4 → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (i : Jx) :
    part i (fun x => f x + g x) p = part i f p + part i g p := by
  unfold part pderiv4
  rw [fderiv_fun_add hf hg]
  rfl

lemma part_sub {f g : Vec4 → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (i : Jx) :
    part i (fun x => f x - g x) p = part i f p - part i g p := by
  unfold part pderiv4
  rw [fderiv_fun_sub hf hg]
  rfl

lemma part_mul {f g : Vec4 → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (i : Jx) :
    part i (fun x => f x * g x) p = part i f p * g p + f p * part i g p :=
  TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul hf hg i.succ

lemma dot_diff {L f : Rows} (hL : ∀ i, DifferentiableAt ℝ (L i) p)
    (hf : ∀ i, DifferentiableAt ℝ (f i) p) : DifferentiableAt ℝ (dot L f) p := by
  unfold dot
  fun_prop

lemma part_dot {L f : Rows} (hL : ∀ i, DifferentiableAt ℝ (L i) p)
    (hf : ∀ i, DifferentiableAt ℝ (f i) p) (j : Jx) :
    part j (dot L f) p = cdot L f j p + dot L (fun i => part j (f i)) p := by
  unfold cdot dot
  simp only [Fin.sum_univ_three]
  have he := fun i => (hL i).fun_mul (hf i)
  rw [part_add ((he 0).fun_add (he 1)) (he 2), part_add (he 0) (he 1)]
  simp_rw [part_mul (hL _) (hf _)]
  ring

namespace Stationary
variable (h : Stationary g U)
include h

theorem smoothReL (hr : Regular g U p) (i : Jx) : ContDiffAt ℝ ∞ (reL g i) p := by
  fin_cases i
  · exact contDiffAt_const
  · exact h.smoothShift hr
  · exact (h.smoothA hr 1).add ((h.smoothShift hr).mul (h.smoothA hr 2))

theorem smoothImL (hr : Regular g U p) (i : Jx) : ContDiffAt ℝ ∞ (imL g i) p := by
  fin_cases i
  · exact contDiffAt_const
  · exact h.smoothScale hr
  · exact (h.smoothScale hr).mul (h.smoothA hr 2)

theorem smoothP (hp : p ∈ U) (k : ℝ) (i : Jx) : ContDiffAt ℝ ∞ (P g k i) p :=
  (h.smoothPart hp i.succ 0).add (contDiffAt_const.mul (h.smoothα hp i.succ))

theorem smoothW (hp : p ∈ U) (i : Jx) : ContDiffAt ℝ ∞ (W g i) p :=
  h.smoothTw hp i.succ

theorem part_P (hp : p ∈ U) (k : ℝ) (i j : Jx) :
    part j (P g k i) p = part i (P g k j) p - k * curl g i.succ j.succ p := by
  have ha := fun i => (h.smoothα hp i).differentiableAt (by simp)
  have hb : ∀ i, DifferentiableAt ℝ (Xd g i) p := fun i => (h.smoothPart hp i 0).differentiableAt (by simp)
  have he : part j (Xd g i.succ) p = part i (Xd g j.succ) p :=
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comm j.succ i.succ ((h.smoothα hp 0).of_le (by simp))
  have hc (i j : Jx) : part j (P g k i) p =
      part j (Xd g i.succ) p + k * part j (α g i.succ) p := by
    unfold P
    rw [part_add (hb i.succ) (differentiableAt_const k |>.fun_mul (ha i.succ))]
    exact congrArg (_ + ·) (TruthMines.DegenerateErgoregionKillingExtension.pderiv4_const_mul (ha i.succ) k j.succ)
  rw [hc, hc, he]
  unfold curl part
  ring

theorem part_dot_P (hp : p ∈ U) {L : Rows}
    (hL : ∀ i, DifferentiableAt ℝ (L i) p) (k : ℝ) (j : Jx) :
    part j (dot L (P g k)) p =
      cdot L (P g k) j p + act L (P g k j) p - k * insertion g L j p := by
  rw [part_dot hL (fun i => (h.smoothP hp k i).differentiableAt (by simp))]
  unfold act insertion dot
  simp_rw [h.part_P hp k _ j]
  simp only [Fin.sum_univ_three]
  ring

theorem part_dot_W (hp : p ∈ U) {L : Rows}
    (hL : ∀ i, DifferentiableAt ℝ (L i) p) (j : Jx) :
    part j (dot L (W g)) p = cdot L (W g) j p + act L (W g j) p := by
  rw [part_dot hL (fun i => (h.smoothW hp i).differentiableAt (by simp))]
  have he (i : Jx) : part j (W g i) p = part i (W g j) p := h.closed hp j.succ i.succ
  unfold act dot
  simp_rw [he]


omit h in
theorem horizontal_P (hr : Regular g U p) (k : ℝ) (i : Jx) :
    P g k i p + A g i.succ p * P g k 2 p = u g i.succ p := by
  unfold P u horiz
  change Xd g _ p + _ + A g _ p * (Xd g 3 p + k * c g p) = _
  linear_combination k * A_mul hr.trans i.succ

omit h in
theorem dot_reL (g : Sym2Field4) (v : Rows) (p : Vec4) :
    dot (reL g) v p = (v 0 p + A g 1 p * v 2 p) +
      shift g p * (v 1 p + A g 2 p * v 2 p) := by
  simp [dot, reL, Fin.sum_univ_three]
  ring

omit h in
theorem dot_imL (g : Sym2Field4) (v : Rows) (p : Vec4) :
    dot (imL g) v p = scale g p * (v 1 p + A g 2 p * v 2 p) := by
  simp [dot, imL, Fin.sum_univ_three]
  ring

theorem real_eq (hr : Regular g U p) (k : ℝ) :
    dot (reL g) (P g k) p - dot (imL g) (W g) p = br g p * X g p := by
  rw [dot_reL, dot_imL]
  have ha : P g k 0 p + A g 1 p * P g k 2 p = u g 1 p := horizontal_P hr k 0
  have hb : P g k 1 p + A g 2 p * P g k 2 p = u g 2 p := horizontal_P hr k 1
  rw [ha, hb]
  exact h.vekua_re hr

theorem imag_eq (hr : Regular g U p) (k : ℝ) :
    dot (reL g) (W g) p + dot (imL g) (P g k) p = bi g p * X g p := by
  rw [dot_reL, dot_imL]
  have hb : P g k 1 p + A g 2 p * P g k 2 p = u g 2 p := horizontal_P hr k 1
  rw [hb]
  exact h.vekua_im hr

theorem diff_real (hr : Regular g U p) (k : ℝ) (j : Jx) :
    act (reL g) (P g k j) p - act (imL g) (W g j) p =
      part j (br g) p * X g p + br g p * P g k j p -
        cdot (reL g) (P g k) j p + cdot (imL g) (W g) j p +
        k * discrepancy g (reL g) (br g) j p := by
  have hf := fun i => (h.smoothReL hr i).differentiableAt (by simp)
  have hh := fun i => (h.smoothImL hr i).differentiableAt (by simp)
  have hv := fun i => (h.smoothP hr.mem k i).differentiableAt (by simp)
  have hw := fun i => (h.smoothW hr.mem i).differentiableAt (by simp)
  have hx : DifferentiableAt ℝ (X g) p := (h.smoothα hr.mem 0).differentiableAt (by simp)
  have hd := part_eq (f := fun x => dot (reL g) (P g k) x - dot (imL g) (W g) x)
    (f' := fun x => br g x * X g x)
    ((h.regular_nhds hr).mono fun _ hz => h.real_eq hz k) j
  rw [part_sub (dot_diff hf hv) (dot_diff hh hw), part_mul
    ((h.smoothBr hr).differentiableAt (by simp)) hx,
    h.part_dot_P hr.mem hf, h.part_dot_W hr.mem hh] at hd
  have he : P g k j p = part j (X g) p + k * α g j.succ p := rfl
  rw [he]
  unfold discrepancy
  linear_combination hd

theorem diff_imag (hr : Regular g U p) (k : ℝ) (j : Jx) :
    act (reL g) (W g j) p + act (imL g) (P g k j) p =
      part j (bi g) p * X g p + bi g p * P g k j p -
        cdot (reL g) (W g) j p - cdot (imL g) (P g k) j p +
        k * discrepancy g (imL g) (bi g) j p := by
  have hf := fun i => (h.smoothReL hr i).differentiableAt (by simp)
  have hh := fun i => (h.smoothImL hr i).differentiableAt (by simp)
  have hv := fun i => (h.smoothP hr.mem k i).differentiableAt (by simp)
  have hw := fun i => (h.smoothW hr.mem i).differentiableAt (by simp)
  have hx : DifferentiableAt ℝ (X g) p := (h.smoothα hr.mem 0).differentiableAt (by simp)
  have hd := part_eq (f := fun x => dot (reL g) (W g) x + dot (imL g) (P g k) x)
    (f' := fun x => bi g x * X g x)
    ((h.regular_nhds hr).mono fun _ hz => h.imag_eq hz k) j
  rw [part_add (dot_diff hf hw) (dot_diff hh hv), part_mul
    ((h.smoothBi hr).differentiableAt (by simp)) hx,
    h.part_dot_W hr.mem hf, h.part_dot_P hr.mem hh] at hd
  have he : P g k j p = part j (X g) p + k * α g j.succ p := rfl
  rw [he]
  unfold discrepancy
  linear_combination hd

end Stationary
end TruthMines.Results.StationaryPrehorizonClosure


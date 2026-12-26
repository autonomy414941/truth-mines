module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseTime

/-!
# First-order factors with vanishing background
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {κ μ : ℝ} {o : Vec4} {n : ℕ}
    {F G : Family} {f g u v : Vec4 → ℝ}

namespace Pair

lemma nil_add (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n 0 G (fun _ => 0) v) :
    Pair κ μ o n 0 (fun x z => F x z + G x z) (fun _ => 0) (fun z => u z + v z) := by
  simpa only [add_zero] using h.add k

lemma nil_sub (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n 0 G (fun _ => 0) v) :
    Pair κ μ o n 0 (fun x z => F x z - G x z) (fun _ => 0) (fun z => u z - v z) := by
  simpa only [sub_zero] using h.sub k

lemma nil_neg (h : Pair κ μ o n 0 F (fun _ => 0) u) :
    Pair κ μ o n 0 (fun x z => -F x z) (fun _ => 0) (fun z => -u z) := by
  simpa only [neg_zero] using h.neg

lemma nil_mul (h : Pair κ μ o n 0 F f u)
    (k : Pair κ μ o n 0 G (fun _ => 0) v) :
    Pair κ μ o n 0 (fun x z => F x z * G x z) (fun _ => 0) (fun z => f z * v z) := by
  simpa only [mul_zero,zero_add] using h.mul k

lemma nil_left {d : ℝ} (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n d G g v) :
    Pair κ μ o n d (fun x z => F x z * G x z) (fun _ => 0) (fun z => u z * g z) := by
  simpa only [zero_mul,add_zero,zero_add] using h.mul k

lemma nil_div (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n 0 G g v) (hg : g o ≠ 0) :
    Pair κ μ o n 0 (fun x z => F x z / G x z) (fun _ => 0) (fun z => u z / g z) := by
  simpa only [div_eq_mul_inv,neg_zero] using h.nil_left (k.inv hg)

end Pair


end TruthMines.SubextremalKerrHorizonGluing.Pulse

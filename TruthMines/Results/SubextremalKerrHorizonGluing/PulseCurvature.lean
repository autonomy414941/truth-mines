module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseInverse

/-!
# The two resonance moments commute with linearization of curvature
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


namespace Metric

variable {κ μ : ℝ} {o : Vec4} {n : ℕ} {G : MatrixFamily} {g u : Sym2Field4}

lemma christoffelB (h : Metric κ μ o (n+1) G g u) (k i j : Fin 4) :
    Pair κ μ o n (rate κ i + rate κ j + rate κ k)
      (fun x z => christoffelB4 (G x) z k i j)
      (fun z => christoffelB4 g z k i j) (fun z => christoffelB4 u z k i j) := by
  have a := ((h.field j k).deriv i).reindex
    (e := rate κ i + rate κ j + rate κ k) (by ring)
  have b := ((h.field i k).deriv j).reindex
    (e := rate κ i + rate κ j + rate κ k) (by ring)
  exact (a.add b).sub ((h.field i j).deriv k)

lemma christoffel (h : Metric κ μ o (n+1) G g u) (l i j : Fin 4) :
    Pair κ μ o n (rate κ i + rate κ j - rate κ l)
      (fun x z => christoffel4 (G x) z l i j)
      (fun z => christoffel4 g z l i j) (fun z => linChristoffel4 g u z l i j) := by
  have hp (k : Fin 4) := (((h.inverse l k).lower (Nat.le_succ n)).mul
    (h.christoffelB k i j)).reindex (e := rate κ i + rate κ j - rate κ l) (by ring)
  apply ((Pair.sum hp).scale (1/2)).response
  intro z
  unfold linChristoffel4
  exact congrArg ((1/2:ℝ) * ·) (Finset.sum_congr rfl fun k _ => add_comm _ _)

lemma riemann (h : Metric κ μ o (n+2) G g u) (l k i j : Fin 4) :
    Pair κ μ o n (rate κ k + rate κ i + rate κ j - rate κ l)
      (fun x z => riemann4 (G x) z l k i j)
      (fun z => riemann4 g z l k i j) (fun z => linRiemann4 g u z l k i j) := by
  let d := rate κ k + rate κ i + rate κ j - rate κ l
  have ha := ((h.christoffel l j k).deriv i).reindex (e := d) (by dsimp [d]; ring)
  have hb := ((h.christoffel l i k).deriv j).reindex (e := d) (by dsimp [d]; ring)
  have c (a b e : Fin 4) := (h.christoffel a b e).lower (Nat.le_succ n)
  have p (a : Fin 4) :=
    (((c l i a).mul (c a j k)).reindex (e := d) (by dsimp [d]; ring)).sub
      (((c l j a).mul (c a i k)).reindex (e := d) (by dsimp [d]; ring))
  apply ((ha.sub hb).add (Pair.sum p)).response
  intro z
  unfold linRiemann4
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => (sub_add_eq_sub_sub _ _ _))

theorem ricci (h : Metric κ μ o (n+2) G g u) (i j : Fin 4) :
    Pair κ μ o n (rate κ i + rate κ j)
      (fun x z => ricci4 (G x) z i j)
      (fun z => ricci4 g z i j) (fun z => linRicci4 g u z i j) := by
  exact Pair.sum fun l => (h.riemann l i l j).reindex (by ring)

end Metric


end TruthMines.SubextremalKerrHorizonGluing.Pulse

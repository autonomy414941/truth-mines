module

public import TruthMines.Results.Fourfold.Positive
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2TracePolynomials

/-! # Comparing the pole contributions to the forced zero contribution -/

noncomputable section

namespace TruthMines.Results.Fourfold

variable {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ} {w z : ι → ℝ} {x : Fin 4 → ι → ℝ}

open Trace TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

/-- Adding the six pair terms and four single terms in (8).
The strict inequality uses the collected constant and all four poles. -/
public lemma exclude_separate (hw : ∀ j, 0 ≤ w j) (hx : ∀ i j, 0 ≤ x i j)
    (hp : ∀ j, z j ^ 2 ≤ x 0 j * x 1 j * x 2 j * x 3 j)
    (hz : Bound w z (-(999998 / 1000000)))
    (cost : ∀ {Y r}, Companion L m Y r → Bound w Y (r + 1 / 1000000))
    (h₁ : Companion L m 1 1) (ha : ∀ i, Companion L m (adj (x i)) 0)
    (haa : ∀ i k, i < k → Companion L m (adj (x i) * adj (x k)) 0)
    (hs : Separate L m x) : False := by
  obtain ⟨hb,hab,hbb,hsq⟩ := hs
  let s := fun i => ((((cost (ha i)).scale 3000195 (by norm_num)).add
    ((cost (hb i)).scale 301 (by norm_num))).add
    ((cost (hab i i)).scale 6 (by norm_num))).add (cost (hsq i))
  let p := fun i k (h : i < k) =>
    ((((cost (haa i k h)).scale 1000297 (by norm_num)).add
      ((cost (hab i k)).scale 189 (by norm_num))).add
      ((cost (hab k i)).scale 189 (by norm_num))).add
      ((cost (hbb i k h)).scale 243 (by norm_num))
  have one := (cost h₁).constant 5999874 (by norm_num)
  have rows := (((one.add (s 0)).add (s 1)).add (s 2)).add (s 3)
  have left := ((rows.add (p 0 1 (by decide))).add (p 0 2 (by decide))).add
    (p 0 3 (by decide))
  have all := ((left.add (p 1 2 (by decide))).add (p 1 3 (by decide))).add
    (p 2 3 (by decide))
  have total := all.add (hz.scale 6000000 (by norm_num))
  refine total.reject hw (fun j => ?_) (by norm_num)
  exact separate_nonneg (hx 0 j) (hx 1 j) (hx 2 j) (hx 3 j) (hp j)

/-- Equation (10) gives a second strict inequality with a smaller set
of companions, including two quotient functions. -/
public lemma exclude_coincident (hw : ∀ j, 0 ≤ w j) (hx : ∀ i j, 0 ≤ x i j)
    (hp : ∀ j, z j ^ 2 ≤ x 0 j * x 1 j * x 2 j * x 3 j)
    (hz : Bound w z (-(999998 / 1000000)))
    (cost : ∀ {Y r}, Companion L m Y r → Bound w Y (r + 1 / 1000000))
    (h₁ : Companion L m 1 1) (ha : ∀ i, Companion L m (adj (x i)) 0)
    (haa : ∀ i k, i < k → Companion L m (adj (x i) * adj (x k)) 0)
    (hs : Coincident L m x) : False := by
  obtain ⟨he,he',hc⟩ := hs
  let s := fun i (h : i ≤ 1) => (cost (hc i h).1).add ((cost (hc i h).2).scale 4 (by norm_num))
  let p := fun i k (h : i < k) => cost (haa i k h)
  have one := (cost h₁).constant 352 (by norm_num)
  have rows := (((cost (ha 0)).add (cost (ha 1))).add (cost (ha 2))).add (cost (ha 3))
  have left := ((p 0 1 (by decide)).add (p 0 2 (by decide))).add (p 0 3 (by decide))
  have all := ((left.add (p 1 2 (by decide))).add (p 1 3 (by decide))).add
    (p 2 3 (by decide))
  have first := ((one.add (rows.scale 180 (by norm_num))).add
    (all.scale 60 (by norm_num))).add (hz.scale 360 (by norm_num))
  have second := first.add ((p 0 1 (by decide)).scale 24 (by norm_num))
  have total := (second.add (s 0 (by decide))).add (s 1 (by decide))
  refine total.reject hw (fun j => ?_) (by norm_num)
  exact coincident_nonneg (hx 0 j) (hx 1 j) (hx 2 j) (hx 3 j) (hp j)
    (congrFun he j) (congrFun he' j)

end TruthMines.Results.Fourfold

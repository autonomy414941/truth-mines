/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projection

/-!
# Local energy and the real scalar product on a box
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

@[expose] public def squared (f : Section v) (x : Base) : ℝ :=
  ∫ c, ‖density v f x c‖ ^ 2 ∂law v x

@[expose] public def pairing (g f : Section v) (x : Base) : ℝ :=
  ∫ c, inner ℝ (density v g x c) (density v f x c) ∂law v x

variable {v} {f g : Section v}

public lemma difference (hf : Admissible f) (hg : Admissible g) :
    Admissible (f - g) := by
  refine ⟨?_,fun x => (hf.regular x).sub (hg.regular x),?_⟩
  · intro x w y d hn
    by_cases h : f x w y d = 0
    · exact hg.support x w y d (fun he => hn (by simp [he,h]))
    · exact hf.support x w y d h
  · intro x w w' y y' d d' ε u s t hε h hd
    exact congrArg₂ (· - ·) (hf.radial _ _ _ _ _ _ _ _ _ _ _ hε h hd)
      (hg.radial _ _ _ _ _ _ _ _ _ _ _ hε h hd)

variable (x : Base)

public lemma density_sub (f g : Section v) (c : Free v) :
    density v (f-g) x c = density v f x c - density v g x c := by
  simp only [density,Pi.sub_apply,mul_sub]

public lemma density_continuous (hm : smooth v f) : Continuous (density v f x) :=
  continuous_const.mul ((hm x).continuous.comp (continuous_const.prodMk continuous_id))

public lemma on_law {E : Type} [NormedAddCommGroup E] {h : Free v → E} (hh : Continuous h) :
    Integrable h (law v x) := by
  have hk : IsCompact (rectangle v x.b) :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hi : IntegrableOn h (rectangle v x.b) (freeMeasure v) := by
    unfold freeMeasure tensorHaar
    exact ContinuousOn.integrableOn_compact hk hh.continuousOn
  exact hi.smul_measure ENNReal.ofReal_ne_top

public lemma square_integrable (hm : smooth v f) :
    Integrable (fun c => ‖density v f x c‖ ^ 2) (law v x) :=
  on_law x ((density_continuous x hm).norm.pow 2)

public lemma squared_nonneg (f : Section v) : 0 ≤ squared v f x :=
  integral_nonneg fun _ => sq_nonneg _

public lemma square_split (hf : Admissible f) (hg : Admissible g) :
    squared v f x = squared v g x + 2 * pairing v g (f-g) x + squared v (f-g) x := by
  have hd := (difference hf hg).regular
  have hp : Integrable (fun c => inner ℝ (density v g x c) (density v (f-g) x c)) (law v x) :=
    on_law x ((density_continuous x hg.regular).inner (density_continuous x hd))
  have hh : Integrable (fun c => ‖density v g x c‖ ^ 2 +
      2 * inner ℝ (density v g x c) (density v (f-g) x c)) (law v x) :=
    (square_integrable x hg.regular).add (hp.const_mul 2)
  rw [squared,squared,squared,pairing,← integral_const_mul,
    ← integral_add (square_integrable x hg.regular) (hp.const_mul _),
    ← integral_add hh (square_integrable x hd)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun c => ?_
  dsimp only
  rw [← norm_add_sq_real,density_sub,add_sub_cancel]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic

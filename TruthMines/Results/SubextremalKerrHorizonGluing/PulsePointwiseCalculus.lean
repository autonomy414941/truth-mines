module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseVariation

/-!
# Pointwise first variations of the nonlinear constraints

The variation is the derivative of the actual two-variable family,
not an independently postulated linear perturbation. These rules
will be used to integrate the differentiated angular constraint.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

abbrev AtSmooth (n : WithTop ℕ∞) (F : Family) (z : Vec4) :=
  ContDiffAt ℝ n (Function.uncurry F) (0,z)

variable {F G : Family} {z : Vec4} {n : WithTop ℕ∞}

namespace AtSmooth

lemma plus (h : AtSmooth n F z) (k : AtSmooth n G z) :
    AtSmooth n (fun t q=>F t q+G t q) z := h.add k

lemma minus (h : AtSmooth n F z) (k : AtSmooth n G z) :
    AtSmooth n (fun t q=>F t q-G t q) z := h.sub k

lemma times (h : AtSmooth n F z) (k : AtSmooth n G z) :
    AtSmooth n (fun t q=>F t q*G t q) z := h.mul k

lemma const (a : ℝ) : AtSmooth n (fun _ _=>a) z := contDiffAt_const

lemma scale (a : ℝ) (h : AtSmooth n F z) :
    AtSmooth n (fun t q=>a*F t q) z := (AtSmooth.const a).times h

lemma quotient (h : AtSmooth n F z) (k : AtSmooth n G z)
    (hn : G 0 z≠0) : AtSmooth n (fun t q=>F t q/G t q) z := h.div k hn

lemma partialDeriv {m : ℕ} (i : Fin 4) (h : AtSmooth ((m:WithTop ℕ∞)+1) F z) :
    AtSmooth (m:WithTop ℕ∞) (pd i F) z := pd_smooth (n:=m) i h

lemma lower (h : AtSmooth n F z) {m : WithTop ℕ∞} (hm : m≤n) :
    AtSmooth m F z := h.of_le hm

lemma pointDiff (h : AtSmooth 1 F z) :
    DifferentiableAt ℝ (Function.uncurry F) (0,z) := h.differentiableAt (by norm_num)

end AtSmooth

lemma variation_plus (h : AtSmooth 1 F z) (k : AtSmooth 1 G z) :
    variation (fun t q=>F t q+G t q) z=variation F z+variation G z :=
  (variation_spec (h.plus k).pointDiff).unique
    ((variation_spec h.pointDiff).add (variation_spec k.pointDiff))

lemma variation_minus (h : AtSmooth 1 F z) (k : AtSmooth 1 G z) :
    variation (fun t q=>F t q-G t q) z=variation F z-variation G z :=
  (variation_spec (h.minus k).pointDiff).unique
    ((variation_spec h.pointDiff).sub (variation_spec k.pointDiff))

lemma variation_times (h : AtSmooth 1 F z) (k : AtSmooth 1 G z) :
    variation (fun t q=>F t q*G t q) z=variation F z*G 0 z+F 0 z*variation G z :=
  (variation_spec (h.times k).pointDiff).unique
    ((variation_spec h.pointDiff).fun_mul (variation_spec k.pointDiff))

lemma variation_fixed (h : AtSmooth 1 F z) (x : ℝ) (he : ∀ᶠ t in 𝓝 0,F t z=x) :
    variation F z=0 :=
  (variation_spec h.pointDiff).unique ((hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq he)

lemma variation_const (a : ℝ) :
    variation (fun _ _=>a) z=0 :=
  variation_fixed (AtSmooth.const a) a (Eventually.of_forall fun _=>rfl)

lemma variation_scale (a : ℝ) (h : AtSmooth 1 F z) :
    variation (fun t q=>a*F t q) z=a*variation F z :=
  (variation_spec (h.scale a).pointDiff).unique ((variation_spec h.pointDiff).const_mul a)

lemma variation_quotient (h : AtSmooth 1 F z) (k : AtSmooth 1 G z) (hn : G 0 z≠0) :
    variation (fun t q=>F t q/G t q) z=
      (variation F z*G 0 z-F 0 z*variation G z)/(G 0 z)^2 :=
  (variation_spec (h.quotient k hn).pointDiff).unique
    ((variation_spec h.pointDiff).div (variation_spec k.pointDiff) hn)

lemma variation_eq_germ (h : AtSmooth 1 F z) (k : AtSmooth 1 G z)
    (he : ∀ᶠ t in 𝓝 0,F t z=G t z) :
    variation F z=variation G z :=
  (variation_spec h.pointDiff).unique ((variation_spec k.pointDiff).congr_of_eventuallyEq he)

lemma variation_partial (i : Fin 4) (h : AtSmooth 2 F z) :
    variation (pd i F) z=pderiv4 i (variation F) z := by
  exact variation_pd i h

lemma variation_regular {m : ℕ} (h : AtSmooth ((m:WithTop ℕ∞)+1) F z) :
    ContDiffAt ℝ (m:WithTop ℕ∞) (variation F) z :=
  variation_smooth (n:=m) h

end TruthMines.SubextremalKerrHorizonGluing.Pulse

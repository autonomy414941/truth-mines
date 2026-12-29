module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftTransport
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A scalar calculus for the first optical derivatives
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics


open TruthMines.BlackHoleUniqueness


structure PD (i : Fin 4) (z : Vec4) (f : Vec4 → ℝ) (a : ℝ) : Prop where
  diff : DifferentiableAt ℝ f z
  eq : pderiv4 i f z = a

namespace PD

variable {f g : Vec4 → ℝ} {a b : ℝ} {i : Fin 4} {z : Vec4}

lemma of_diff (i : Fin 4) (h : DifferentiableAt ℝ f z) : PD i z f (pderiv4 i f z) := ⟨h,rfl⟩

lemma time (z : Vec4) : PD 1 z (fun y => y 1) 1 :=
  ⟨(hasFDerivAt_coord4 1 z).differentiableAt,by rw [pderiv4_coord,ite_eq_left rfl]⟩

lemma angle (hi : i ≠ 1) : PD i z (fun y => y 1) 0 :=
  ⟨(hasFDerivAt_coord4 1 z).differentiableAt,by rw [pderiv4_coord,ite_eq_right (Ne.symm hi)]⟩

lemma const (a : ℝ) : PD i z (fun _ => a) 0 :=
  ⟨differentiableAt_const a,pderiv4_const i a z⟩

lemma congr (h : PD i z f a) (he : f =ᶠ[𝓝 z] g) : PD i z g a :=
  ⟨h.diff.congr_of_eventuallyEq he.symm,(pderiv4_eq_of_eventuallyEq he.symm _).trans h.eq⟩

lemma value (h : PD i z f a) (he : a = b) : PD i z f b := ⟨h.diff,h.eq.trans he⟩

lemma add (h : PD i z f a) (k : PD i z g b) : PD i z (fun u => f u + g u) (a + b) :=
  ⟨h.diff.add k.diff,by rw [pderiv4_add h.diff k.diff,h.eq,k.eq]⟩

lemma sub (h : PD i z f a) (k : PD i z g b) : PD i z (fun u => f u - g u) (a - b) :=
  ⟨h.diff.sub k.diff,by rw [pderiv4_sub h.diff k.diff,h.eq,k.eq]⟩

lemma mul (h : PD i z f a) (k : PD i z g b) :
    PD i z (fun u => f u * g u) (a * g z + f z * b) :=
  ⟨h.diff.mul k.diff,by rw [pderiv4_mul h.diff k.diff,h.eq,k.eq]⟩

lemma scale (h : PD i z f a) (c : ℝ) : PD i z (fun u => c * f u) (c * a) :=
  ⟨h.diff.const_mul c,by rw [pderiv4_const_mul h.diff,h.eq]⟩

lemma div (h : PD i z f a) (k : PD i z g b) (hn : g z ≠ 0) :
    PD i z (fun u => f u / g u) ((a * g z - f z * b) / g z^2) :=
  ⟨diffAt_div4 h.diff k.diff hn,by rw [pderiv4_div h.diff k.diff hn,h.eq,k.eq]⟩

lemma comp (h : PD i z f a) {F : ℝ → ℝ} (k : HasDerivAt F b (f z)) :
    PD i z (fun u => F (f u)) (b * a) := by
  have hd := k.differentiableAt.comp z h.diff
  refine ⟨hd,pderiv4_eq_of_hasDerivAt hd ?_⟩
  have he := pderiv4_hasDerivAt h.diff i
  rw [h.eq] at he
  have hk : HasDerivAt F b (f (z + (0:ℝ) • basisVec4 i)) := by simpa using k
  exact hk.comp 0 he

lemma exp (h : PD i z f a) :
    PD i z (fun u => Real.exp (f u)) (Real.exp (f z) * a) := h.comp (Real.hasDerivAt_exp _)

lemma sinh (h : PD i z f a) :
    PD i z (fun u => Real.sinh (f u)) (Real.cosh (f z) * a) := h.comp (Real.hasDerivAt_sinh _)

lemma cosh (h : PD i z f a) :
    PD i z (fun u => Real.cosh (f u)) (Real.sinh (f z) * a) := h.comp (Real.hasDerivAt_cosh _)

end PD

end TruthMines.SubextremalKerrHorizonGluing.Optics

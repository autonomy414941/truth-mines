module

public import TruthMines.Results.Saari.Jet
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Real time derivatives of the Hermitian measurements
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset Filter

namespace TruthMines.Results.Saari

variable {s : Set ℝ} {t : ℝ} {f g : ℝ → ℂ} {p q : ℂ}

lemma deriv_eq (hs : IsOpen s) (ht : t ∈ s)
    (h : ∀ r ∈ s, f r = g r) (hf : HasDerivAt f p t) (hg : HasDerivAt g q t) :
    p = q :=
  hf.unique (hg.congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds ht) h))

lemma deriv_zero (hs : IsOpen s) (ht : t ∈ s) (hp : ∀ r ∈ s, f r = p)
    (hf : HasDerivAt f q t) : q = 0 :=
  deriv_eq hs ht hp hf (hasDerivAt_const t p)

lemma const_on (ho : IsOpen s) (hs : Convex ℝ s) (h : ∀ r ∈ s, HasDerivAt f 0 r)
    {t' : ℝ} (ht : t ∈ s) (ht' : t' ∈ s) : f t = f t' := by
  apply hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt) _ ht ht'
  intro r hr
  rw [fderivWithin_of_isOpen ho hr]
  exact (h r hr).hasFDerivAt.fderiv.trans (by ext; simp)

lemma deriv_conj (hf : HasDerivAt f p t) :
    HasDerivAt (fun r => conj (f r)) (conj p) t := hf.star

lemma deriv_sq (hf : HasDerivAt f p t) :
    HasDerivAt (fun r => sq (f r)) (flow (f t) p) t := hf.fun_mul (deriv_conj hf)

lemma deriv_ir (hf : HasDerivAt f p t) (hn : f t ≠ 0) :
    HasDerivAt (fun r => ir (f r)) (-(ir (f t)^3 * flow (f t) p) / 2) t := by
  obtain ⟨d,hd⟩ : ∃ d, HasDerivAt (fun r => ir (f r)) d t :=
    ⟨_, ((hf.differentiableAt.norm ℂ hn).hasDerivAt.ofReal_comp.inv
      (by simpa using hn))⟩
  have he : (2 : ℂ) * ir (f t) * d * sq (f t) + ir (f t)^2 * flow (f t) p = 0 := by
    have H := (hd.fun_pow 2).fun_mul (deriv_sq hf)
    have h1 := (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (f₁ := fun y => ir (f y)^2 * sq (f y))
      (by filter_upwards [hf.continuousAt.eventually_ne hn] with y hy using ir_sq hy)
    simpa using H.unique h1
  apply hd.congr_deriv
  linear_combination ir (f t) / 2 * he - d * ir_sq hn

lemma deriv_flow (hf : HasDerivAt f (g t) t) (hg : HasDerivAt g q t) :
    HasDerivAt (fun r => flow (f r) (g r)) (flow (f t) q + 2 * sq (g t)) t := by
  apply ((hg.fun_mul (deriv_conj hf)).add (hf.fun_mul (deriv_conj hg))).congr_deriv
  unfold flow sq
  ring

/-- Componentwise derivative of a pair of complex coordinates. -/
def DAt (x : ℝ → Plane) (u : Plane) (t : ℝ) : Prop :=
  HasDerivAt (fun r => (x r).1) u.1 t ∧ HasDerivAt (fun r => (x r).2) u.2 t

variable {x w : ℝ → Plane} {u a : Plane}

lemma DAt.ev (hx : DAt x u t) (e : Plane) :
    HasDerivAt (fun r => ev e (x r)) (ev e u) t :=
  (hx.1.const_mul e.1).add (hx.2.const_mul e.2)

lemma DAt.inner (hx : DAt x u t) (hw : DAt w a t) :
    HasDerivAt (fun r => ip (x r) (w r)) (ip u (w t) + ip (x t) a) t := by
  apply (((deriv_conj hx.1).fun_mul hw.1).add
    ((deriv_conj hx.2).fun_mul hw.2)).congr_deriv
  unfold ip
  ring

namespace Frame

variable {E : Type*} [Fintype E] {D : Frame E}

lemma deriv_potential (hx : DAt x u t) (hn : D.free (x t)) :
    HasDerivAt (fun r => D.potential (x r)) (-(D.flux (x t) u) / 2) t := by
  unfold potential flux
  rw [← sum_neg_distrib,Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((deriv_ir (hx.ev (D.l i)) (hn i)).const_mul (D.m i : ℂ)).congr_deriv (by ring)

lemma deriv_flux (hx : DAt x (w t) t) (hw : DAt w a t) (hn : D.free (x t)) :
    HasDerivAt (fun r => D.flux (x r) (w r))
      (D.flux (x t) a - 2 * D.bend (x t) (w t)) t := by
  unfold flux bend
  rw [mul_sum,← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hp := hx.ev (D.l i)
  apply ((((deriv_ir hp (hn i)).fun_pow 3).const_mul (D.m i : ℂ)).fun_mul
    (deriv_flow (g := fun r => ev (D.l i) (w r)) hp (hw.ev (D.l i)))).congr_deriv
  norm_num
  ring

end Frame
end TruthMines.Results.Saari

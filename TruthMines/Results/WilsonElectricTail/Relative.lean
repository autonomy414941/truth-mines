module

public import TruthMines.Results.WilsonElectricTail.Inversion
public import TruthMines.Results.WilsonElectricTail.BoxBounds

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

def replace (u : Star) (x : G) : Star :=
  (u.1,(x*u.2.1.2,u.2.1.2),u.2.2)

theorem replacement_cont : Continuous (Function.uncurry replace) := by
  unfold Function.uncurry replace
  fun_prop

theorem star_order {f : Star → ℝ} (hf : Continuous f) :
    (∫ u, f u ∂du) = ∫ s, ∫ t, ∫ y, ∫ x, f (s,(x,y),t) ∂dg ∂dg ∂de ∂ds := by
  rw [integral_prod _ (cInt hf)]
  apply int_eq
  intro s
  have hc : Continuous (fun z : Ends × Ends => f (s,z)) := by fun_prop
  rw [integral_prod_symm _ (cInt hc)]
  apply int_eq
  intro t
  have hd : Continuous (fun p : Ends => f (s,p,t)) := by fun_prop
  exact integral_prod_symm _ (cInt hd)

/-- Reusing the second bond, the relative variable is again Haar. -/
theorem replace_integral {f : Star → ℝ} (hf : Continuous f) :
    (∫ u, ∫ x, f (replace u x) ∂dg ∂du) = ∫ u, f u ∂du := by
  have ht : Continuous (fun u => ∫ x, f (replace u x) ∂dg) :=
    cAv (f := fun u x => f (replace u x)) (hf.comp replacement_cont)
  rw [star_order ht, star_order hf]
  apply int_eq
  intro s
  apply int_eq
  intro t
  apply int_eq
  intro y
  change (∫ _ : G, ∫ x, f (s,(x*y,y),t) ∂dg ∂dg) = _
  rw [integral_const, probReal_univ, one_smul]
  exact integral_mul_right_eq_self (fun x => f (s,(x,y),t)) y

variable {X : Type}

def weight (b : ℝ) (F : Frame X) (l r : X) (u : Star) :=
  outer b F l r u.1 u.2.2 * (fan (b/2) u.1 u.2.1.1 * fan (b/2) u.1 u.2.1.2) *
    (W b (u.2.1.1 * u.2.2.1⁻¹) * W b (u.2.1.2 * u.2.2.2⁻¹))

theorem Regular.weight_cont [TopologicalSpace X] {F : Frame X} (h : Regular F) (b : ℝ) :
    Continuous (fun p : (X × X) × Star => weight b F p.1.1 p.1.2 p.2) := by
  have hs := h.side
  have hp := h.past
  have hf := h.future
  unfold weight outer sides fan detours
  fun_prop

theorem weight_one (b : ℝ) (F : Frame X) (l r : X) (u : Star) :
    weight b F l r (replace u 1) = ordinary b F l r (u.1,(u.2.1.2,u.2.1.1),u.2.2) := by
  have e (x) : W (b/2) x * W (b/2) x = W b x := by
    unfold W wilsonPlaquetteKernel
    rw [← Real.exp_add]
    congr 1
    ring
  have ht : fan (b/2) u.1 u.2.1.2 * fan (b/2) u.1 u.2.1.2 = fan b u.1 u.2.1.2 := by
    unfold fan
    simp_rw [← Finset.prod_mul_distrib, e]
  simp only [weight,replace,one_mul,ht,ordinary]

theorem weight_moment (b : ℝ) (F : Frame X) (l r : X) (n : ℕ) :
    ((n : ℝ)+1) * (∫ u, ∫ x, weight b F l r (replace u x) * χ n x ∂dg ∂du) =
      ∫ u, inserted b n F l r u ∂du := by
  have hc : Continuous (inserted b n F l r) := by
    unfold inserted outer sides fan
    fun_prop
  rw [← replace_integral hc, ← integral_const_mul]
  apply int_eq
  intro u
  rw [← integral_const_mul]
  apply int_eq
  intro x
  dsimp only [weight, inserted, replace]
  rw [mul_inv_cancel_right]
  ring

end TruthMines.Results.WilsonElectricTail

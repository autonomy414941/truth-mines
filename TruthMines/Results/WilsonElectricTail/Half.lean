module

public import TruthMines.Results.WilsonElectricTail.Envelope
public import TruthMines.Results.WilsonElectricTail.WilsonCost

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

def bouquet {k : ℕ} (b : ℝ) (s : Fin k → G) : FunG :=
  ⟨fan b s, by unfold fan; fun_prop⟩

theorem Cost.fan_bound {k : ℕ} {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (s : Fin k → G) :
    Cost r (price b r ^ k) (bouquet b s) := by
  let f : Fin k → FunG := fun i => ⟨fun x => W b (x*(s i)⁻¹), by fun_prop⟩
  have e : bouquet b s = ∏ i, f i := by
    ext x
    rw [ContinuousMap.prod_apply]
    rfl
  rw [e]
  have h := prod hr Finset.univ f (fun _ => price b r) fun i _ =>
    (wilson hb hr).right (s i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- After integrating a single time neighbor, the function at one of the two
copies of the measured link. -/
def branch (b : ℝ) (s : Space) (a : Fin 5 → G) : FunG :=
  bouquet (b/2) s * conv (kernel b) (bouquet b a)

theorem branch_apply (b : ℝ) (s : Space) (a : Fin 5 → G) (x : G) :
    branch b s a x =
      fan (b/2) s x * ∫ y, W b (x*y⁻¹) * fan b a y ∂dg := rfl

def totalPrice (b R : ℝ) : ℝ :=
  price (b/2) R ^ 4 * price b (Real.sqrt R) ^ 6

theorem branch_cost {b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (s : Space) (a : Fin 5 → G) : Cost R (totalPrice b R) (branch b s a) := by
  have h0 := zero_le_one.trans hR
  have h1 := Real.one_le_sqrt.mpr hR
  have c := (Cost.wilson hb (Real.sqrt_nonneg R)).convolution
    (Cost.fan_bound hb (Real.sqrt_nonneg R) a) h1
  rw [Real.sq_sqrt h0, ← pow_succ'] at c
  exact (Cost.fan_bound (half_pos hb) h0 s).mul c

variable {X : Type}

theorem inserted_slice (b : ℝ) (n : ℕ) (F : Frame X) (l r : X) (s : Space) (x : Ends) :
    (∫ t, inserted b n F l r (s,x,t) ∂de) =
      sides b F l r s * (((n : ℝ)+1) * (χ n (x.1*x.2⁻¹) *
        (branch b s (detours F.past l r) x.1 * branch b s (detours F.future l r) x.2))) := by
  let h := fun (a : Fin 5 → G) (z y : G) => W b (z*y⁻¹) * fan b a y
  let d := sides b F l r s * (((n : ℝ)+1) * χ n (x.1*x.2⁻¹) *
      (fan (b/2) s x.1 * fan (b/2) s x.2))
  calc
    _ = ∫ t : Ends, d * (h (detours F.past l r) x.1 t.1 *
        h (detours F.future l r) x.2 t.2) ∂de := by
      apply int_eq
      intro t
      dsimp only [inserted, outer, d, h]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_prod_mul, branch_apply, branch_apply]
      dsimp only [d,h]
      ring

end TruthMines.Results.WilsonElectricTail

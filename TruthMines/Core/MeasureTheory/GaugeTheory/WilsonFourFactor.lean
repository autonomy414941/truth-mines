module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourStaples

/-!
# Product of four Wilson links at arbitrary exterior data

The product is for the original lattice with one plaquette removed.
All scalar normalizations are common to the moment and its zero mode.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open WilsonGradient WilsonCorner SU2WilsonBessel

structure Poles (b : ℝ) where
  scale : ℝ
  pos : 0 < scale
  rad : Fin 4 → ℝ
  center : Fin 4 → G
  nonneg : ∀ i, 0 ≤ rad i
  cap : ∀ i, rad i ≤ 5*b

variable {b : ℝ}

def Poles.link (Z : Poles b) (i : Fin 4) (g : G) :=
  wilsonPlaquetteKernel (Z.rad i) (g * (Z.center i)⁻¹)

def Poles.density (Z : Poles b) (x y z w : G) :=
  Z.scale * (Z.link 0 x * (Z.link 1 y * (Z.link 2 z * Z.link 3 w)))

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

theorem factor (hL : ∀ d, 3 ≤ L d) (hb : 0 ≤ b) (p : Plaquette4D L) (U : Config L) :
    ∃ Z : Poles b, ∀ x y z w,
      Real.exp (logDensity b p (fill p U x y z w)) = Z.density x y z w := by
  have h₂ (d) : 2 ≤ L d := by have := hL d; omega
  choose r a h₀ h₁ he using field_pole h₂ hb p U
  let m := logDensity b p U + ∑ i, (r i - b * field p U i (U (plaquetteEdge p i)))
  let Z : Poles b := ⟨Real.exp m,Real.exp_pos _,r,a,h₀,h₁⟩
  refine ⟨Z,fun x y z w => ?_⟩
  let v : Fin 4 → G := ![x,y,z,w]
  have h (i : Fin 4) :
      b * field p U i (fill p U x y z w (plaquetteEdge p i)) =
        r i * halfTrace (v i * (a i)⁻¹) := by
    rw [fill_read p h₂,he]
  have hw : logDensity b p (fill p U x y z w) =
      m + ∑ i, (-r i * (1 - halfTrace (v i * (a i)⁻¹))) := by
    rw [Outside.change hL (fill_outside p U x y z w)]
    simp_rw [h]
    unfold m
    rw [add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hw,Fin.sum_univ_four]
  simp only [Real.exp_add,mul_assoc]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

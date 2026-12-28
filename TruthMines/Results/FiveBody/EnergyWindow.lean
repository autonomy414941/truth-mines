module

public import TruthMines.Results.FiveBody.Totals
public import TruthMines.Results.FiveBody.OuterMap

/-!
# Uniform kinetic window in the innermost momentum

Freeze the other variables, including the free center. The potential
can change with the binary separation, but the energy is affine in
the square of the remaining momentum with a known positive slope.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

def relativeKinetic (m : PairMass) (z : PairPhase) := ‖z.2‖^2 / (2*m.μ)

lemma kinetic_split (m : PairMass) (a b : PairPhase) :
    kineticTerm m.a a + kineticTerm m.b b =
      kineticTerm m.total (m.combine a b) + relativeKinetic m (m.relative a b) := by
  have hp := m.μ_pos
  simp only [kineticTerm,PairMass.combine,relativeKinetic,PairMass.relative,
    norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  rw [show (m.μ * ‖b.2-a.2‖)^2 / (2*m.μ) = m.μ * ‖b.2-a.2‖^2 / 2 by field_simp]
  linarith only [m.jacobi_norm a.2 b.2]

lemma kinetic_recover (m : PairMass) (b z : PairPhase) :
    kineticTerm m.a (m.recover b z).1 + kineticTerm m.b (m.recover b z).2 =
      kineticTerm m.total b + relativeKinetic m z := by
  rw [kinetic_split,m.combine_recover,m.relative_recover]

lemma energy_recover (m : Masses) (b c d e : PairPhase) (x p : Space) :
    energy m (m.pair.recover b (x,p),c,d,e) =
      energy m (m.pair.recover b (x,0),c,d,e) + ‖p‖^2/(2*m.pair.μ) := by
  have he : tenTerms m (m.pair.recover b (x,p),c,d,e) =
      tenTerms m (m.pair.recover b (x,0),c,d,e) := rfl
  simp only [energy,fiveTerms,kinetic_recover,he,relativeKinetic,norm_zero]
  ring

inductive Grouping
  | triple
  | two

def hierarchy (m : Masses) : Grouping → Bundle ≃ₗ[ℝ] Centers × Interior
  | .triple => oneTriple m
  | .two => twoBinaries m

lemma energy_inverse (m : Masses) (h : Grouping) (z : Centers) (y : PairPhase) (x p : Space) :
    energy m ((hierarchy m h).symm (z,y,x,p)) =
      energy m ((hierarchy m h).symm (z,y,x,0)) + ‖p‖^2/(2*m.pair.μ) := by
  cases h with
  | triple =>
    exact energy_recover m (m.triple.recover (z 0) y).1 (m.triple.recover (z 0) y).2
      (z 1) (z 2) x p
  | two =>
    exact energy_recover m (z 0) (z 1) (m.outer.recover (z 2) y).1
      (m.outer.recover (z 2) y).2 x p

def energyBase (m : Masses) (h : Grouping) (a b : PairMass) (e : Arrangement)
    (w : PairPhase) (o : Exterior) (y p x : Space) :=
  energy m ((hierarchy m h).symm ((exterior a b e).symm (w,o),(y,p),x,0))

def energyStart (m : Masses) (h : Grouping) (a b : PairMass) (e : Arrangement)
    (w : PairPhase) (E : ℝ) (o : Exterior) (y p x : Space) :=
  2*m.pair.μ * (-E - energyBase m h a b e w o y p x)

lemma energy_window {ι : Type*} [Fintype ι] {M : ι → ℝ} (hM : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (a b : PairMass) (e : Arrangement)
    {w : PairPhase} {o : Exterior} {y u x z : Space} {s : FullPhase ι} {E : ℝ}
    (hc : coordinates p (hierarchy (labelMasses M hM p) h) a b e s = (w,o,(y,u),x,z))
    (he : |totalEnergy M s.1 s.2| ≤ E) :
    let m := labelMasses M hM p
    let r := energyStart m h a b e w E o y u x
    r ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ r + 4*m.pair.μ*E := by
  let m := labelMasses M hM p
  have hs : pack p s = (hierarchy m h).symm ((exterior a b e).symm (w,o),(y,u),x,z) := by
    have hu := (coordinates p (hierarchy m h) a b e).symm_apply_apply s
    rw [hc] at hu
    exact (congrArg (pack p) hu.symm).trans ((pack p).apply_symm_apply _)
  rw [← energy_eq hM p,hs,energy_inverse] at he
  have hp := m.pair.μ_pos
  obtain ⟨hl,hu⟩ := abs_le.mp he
  change -E ≤ energyBase m h a b e w o y u x + ‖z‖^2/(2*m.pair.μ) at hl
  change energyBase m h a b e w o y u x + ‖z‖^2/(2*m.pair.μ) ≤ E at hu
  change 2*m.pair.μ * (-E - energyBase m h a b e w o y u x) ≤ ‖z‖^2 ∧
    ‖z‖^2 ≤ 2*m.pair.μ * (-E - energyBase m h a b e w o y u x) + 4*m.pair.μ*E
  field_simp at hl hu
  constructor <;> linarith only [hl,hu]

end PhaseChange
end TruthMines.FiveBody

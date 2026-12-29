module
public import TruthMines.Results.MyersPerryRigidity.VacuumBridge
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKTransportDerivatives5

/-! The two Goal definitions are open proof targets. Neither is a field of
StationaryVacuum or a hypothesis of the public claim. -/
@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

def radius (x : Vec5) : ℝ := r (coords x)
def band (l u : ℝ) : Set Vec5 := {x | l < radius x ∧ radius x < u}
def stationaryOn (Z : VecField5) (S : Set Vec5) : Prop :=
  ∀ x ∈ S, ∀ t : ℝ, Z (x + t • basisVec5 0) = Z x

def normal (m : Sym2Field5) (x : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun i =>
    ∑ j, (m x)⁻¹ i j * pderiv5 j radius x

/-- Only the field is extended smoothly to the other side. Killing is
required solely on the exterior. Positive radial derivative of F fixes
the nondegenerate side. -/
def ExteriorGermGoal : Prop :=
  ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    let m := g ∘ coords
    let L := normal m
    let F := fun x => quadForm5 (m x) (L x)
    (∀ x, radius x = 1 → 0 < L x 0 ∧
      0 < ∑ i : Fin 4, x i.succ * pderiv5 i.succ F x) →
    ∃ δ : ℝ, 0 < δ ∧ band (1-δ) (1+δ) ⊆ coords ⁻¹' U ∧
      ∃ V : VecField5, ContDiffOn ℝ ∞ V (band (1-δ) (1+δ)) ∧
        stationaryOn V (band (1-δ) (1+δ)) ∧
        IsKillingField5 V m (band 1 (1+δ)) ∧
        ∀ x, radius x = 1 → (∃ h : ℝ, 0 < h ∧ V x = h • L x) ∧
          covDerivVec5 m V V x = V x

def strictLevel (m : Sym2Field5) (x : Vec5) : Prop :=
  0 < quadForm5 (m x) (normal m x) ∧
  ∀ v : Vec5, v ≠ 0 → quadForm5 (m x) v = 0 →
    bilinForm5 (m x) v (basisVec5 0) = 0 → fderiv ℝ radius x v = 0 →
    (∑ i : I, ∑ j : I, v i * v j * (pderiv5 i (pderiv5 j radius) x -
      ∑ k : I, christoffel5 m x k i j * pderiv5 k radius x)) < 0

/-- Stationary regular-level continuation on a full shell, with no
requirement that the given field preserve the radial coordinate. -/
def ShellGoal : Prop :=
  ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    ∀ l R : ℝ, 1 < l → l < R →
    (∀ x, radius x = R → strictLevel (g ∘ coords) x) →
    ∀ Z : VecField5, ContDiffOn ℝ ∞ Z (band l R) → stationaryOn Z (band l R) →
    IsKillingField5 Z (g ∘ coords) (band l R) →
    ∃ S : ℝ, R < S ∧ ∃ Y : VecField5, ContDiffOn ℝ ∞ Y (band l S) ∧
      stationaryOn Y (band l S) ∧ IsKillingField5 Y (g ∘ coords) (band l S) ∧
      EqOn Y Z (band l R)

/-- The gauge used on either side of a regular level and on the
one-sided null collar. The auxiliary form is solved by transport. -/
structure Gauge (m : Sym2Field5) (S : Set Vec5) (Z L : VecField5) (A : Sym2Field5) : Prop where
  openSet : IsOpen S
  field : ContDiffOn ℝ ∞ Z S
  geodesics : ContDiffOn ℝ ∞ L S
  auxiliary : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) S
  skew : ∀ x ∈ S, ∀ i j, A x i j + A x j i = 0
  affine : ∀ x ∈ S, covDerivVec5 m L L x = 0
  transverse : ∀ x ∈ S, ∀ j, ∑ i, L x i * lieDerivMetric5 Z m x i j = 0
  ode : ∀ x ∈ S, ∀ i j,
    ∑ k, L x k * covDerivSym2_5 m A x k i j =
      (∑ k, covDerivVec10_5 m L x j k * lieDerivMetric5 Z m x i k) -
      (∑ k, covDerivVec10_5 m L x i k * lieDerivMetric5 Z m x j k)

variable {g : MetricField} {U : Set E} {S : Set Vec5} {Z L : VecField5} {A : Sym2Field5}

theorem Gauge.transverseIdentities (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) (x : Vec5) (hx : x ∈ S) (i j : I) :
    let m := g ∘ coords
    (∑ k, L x k * ikCurlP5 m Z A x i j k) = 0 ∧
    ikDeformBdot5 m Z L A x i j = transverseChristoffelDef5 Z L m x i j := by
  have v := h.toIK
  have t := ionescu_klainerman_transport_equations d.openSet
    (fun i j => (v.smooth i j).mono hs) d.field d.geodesics d.auxiliary
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne)
    d.affine d.transverse d.ode
  exact ⟨t.1 x hx i j, t.2.1 x hx i j⟩

theorem Gauge.killing_of_B_zero (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) {V : Set Vec5} (hv : V ⊆ S)
    (hb : ∀ x ∈ V, ∀ i j, ikDeformB5 (g ∘ coords) Z A x i j = 0) :
    IsKillingField5 Z (g ∘ coords) V := by
  intro x hx i j
  have v := h.toIK
  have t := lieDerivMetric5_eq_symm_ikDeformB5 (Z := Z) (A_aux := A) d.openSet
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne) (hv hx) (d.skew x (hv hx))
  rw [t.1 i j]
  simp [hb x hx]

end TruthMines.Results.MyersPerryRigidity

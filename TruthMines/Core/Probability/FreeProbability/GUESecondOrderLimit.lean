/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEClassicalTraceCumulants

/-! # The second-order limit distribution of Gaussian unitary ensembles

Actual joint classical trace cumulants are the connected Wick sums.
With at least two trace boundaries the incidence Euler bound gives
inverse powers of the size, and only connected genus-zero diagrams
survive for two boundaries. All higher classical cumulants vanish.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv MeasureTheory IncidenceAlgebra Filter Topology
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
variable {α β ι : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β] [Fintype ι] [DecidableEq ι]

def traceBoundaryRaw (N : ℕ) (γ : Perm α) (l : α→β) (h : ∀ i,l (γ i)=l i)
    (c : α→ι) (b : β) (z : GUECoordinates ι N→ℂ) : ℂ :=
  permTrace (fun i : fiberSet l {b}=>gueMatrix N z (c i.val)) (fiberPerm γ l h {b})

/-- Genuine joint classical cumulant of the unnormalized traces,
given by the usual partition Möbius inversion of joint expectations. -/
def traceBoundaryCumulant (N : ℕ) (γ : Perm α) (l : α→β) (h : ∀ i,l (γ i)=l i) (c : α→ι) : ℂ :=
  ∑ Q : Finpartition (univ : Finset β),mu ℂ Q ⊤ *
    ∏ B∈Q.parts,∫ z,∏ b∈B,traceBoundaryRaw N γ l h c b z ∂iidComplexGaussian (GUECoordinates ι N)

theorem traceBoundaryCumulant_eq_polynomial (N : ℕ) (γ : Perm α) (l : α→β)
    (h : ∀ i,l (γ i)=l i) (c : α→ι) :
    traceBoundaryCumulant N γ l h c=
      classicalCumulant expectation (traceBoundaryPolynomial N γ l h c) univ := by
  unfold traceBoundaryCumulant classicalCumulant classicalMomentPart
  apply sum_congr rfl
  intro Q _
  congr 1
  apply prod_congr rfl
  intro B _
  change (∫ z,∏ b∈B,traceBoundaryRaw N γ l h c b z ∂iidComplexGaussian (GUECoordinates ι N))=
    ∫ z,realize (∏ b∈B,traceBoundaryPolynomial N γ l h c b) z ∂iidComplexGaussian (GUECoordinates ι N)
  apply integral_congr_ae
  filter_upwards [] with z
  have he : realize (∏ b∈B,traceBoundaryPolynomial N γ l h c b) z=
      ∏ b∈B,realize (traceBoundaryPolynomial N γ l h c b) z := by simp [realize]
  rw [he]
  exact prod_congr rfl (fun b _=>(traceBoundaryPolynomial_realize _ _ _ _ _ _ _).symm)

def boundaryLabelEquiv (γ : Perm α) (l : α→β) (hl : Function.Surjective l)
    (hcycle : ∀ i j,l i=l j ↔ γ.SameCycle i j) : BoundaryVertex γ ≃ β := by
  let f : BoundaryVertex γ→β := Quotient.lift l (fun i j h=>(hcycle i j).mpr h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro i j h
    exact Quotient.sound ((hcycle i j).mp h)
  · intro b
    obtain ⟨i,rfl⟩ := hl b
    exact ⟨boundaryVertex γ i,rfl⟩

theorem boundaryCard (γ : Perm α) (l : α→β) (hl : Function.Surjective l)
    (hcycle : ∀ i j,l i=l j ↔ γ.SameCycle i j) :
    Nat.card (BoundaryVertex γ)=Fintype.card β := by
  rw [Nat.card_congr (boundaryLabelEquiv γ l hl hcycle),Nat.card_eq_fintype_card]

def AnnularPlanar (P : FullPairing α) (γ : Perm α) : Prop :=
  WickConnected P γ ∧ Nat.card (PairCycleVertex P γ)=P.val.parts.card

local instance (P : FullPairing α) (γ : Perm α) : Decidable (WickConnected P γ) := Classical.propDecidable _
local instance (P : FullPairing α) (γ : Perm α) : Decidable (AnnularPlanar P γ) := Classical.propDecidable _

theorem traceBoundaryCumulant_connected (N : ℕ) [NeZero N] (γ : Perm α) (l : α→β)
    (hl : Function.Surjective l) [Nonempty β]
    (hcycle : ∀ i j,l i=l j ↔ γ.SameCycle i j) (c : α→ι) :
    traceBoundaryCumulant N γ l (fun i=>((hcycle i (γ i)).mpr ⟨1,by simp⟩).symm) c=
      ∑ P : FullPairing α,if WickConnected P γ then traceTerm N γ c P else 0 := by
  rw [traceBoundaryCumulant_eq_polynomial,traceBoundary_connectedCumulant N γ l hl hcycle c]

/-- The exact genus-zero limit of the classical joint trace cumulant
for two or more true boundary cycles. For more than two, the right side
vanishes by the connected Euler inequality. -/
theorem traceBoundaryCumulant_limit (γ : Perm α) (l : α→β)
    (hl : Function.Surjective l) [Nonempty α] [Nonempty β]
    (hcycle : ∀ i j,l i=l j ↔ γ.SameCycle i j) (c : α→ι)
    (hsize : 2≤Fintype.card β) :
    Tendsto (fun N : ℕ=>traceBoundaryCumulant (N+1) γ l (fun i=>((hcycle i (γ i)).mpr ⟨1,by simp⟩).symm) c)
      atTop (𝓝 (∑ P : FullPairing α,if AnnularPlanar P γ ∧ colorRespect P c then (1:ℂ) else 0)) := by
  classical
  simp_rw [traceBoundaryCumulant_connected _ γ l hl hcycle c]
  apply tendsto_finsetSum
  intro P _
  by_cases hc : WickConnected P γ
  · have hEuler := connected_pairing_euler P γ hc
    rw [boundaryCard γ l hl hcycle] at hEuler
    have hb : Nat.card (PairCycleVertex P γ)≤P.val.parts.card := by omega
    by_cases hcol : colorRespect P c
    · have he (N : ℕ) : traceTerm (N+1) γ c P=
          (((N+1:ℕ):ℂ)⁻¹)^(P.val.parts.card-Nat.card (PairCycleVertex P γ)) := by
        unfold traceTerm
        rw [ite_eq_left hcol,pow_inverse_normalize _ (by exact_mod_cast Nat.succ_ne_zero N) hb]
      simp only [hc,ite_true,AnnularPlanar,true_and,hcol,and_true]
      simp_rw [he]
      by_cases heq : Nat.card (PairCycleVertex P γ)=P.val.parts.card
      · rw [ite_eq_left heq]
        simp only [heq,Nat.sub_self,pow_zero]
        exact tendsto_const_nhds
      · rw [ite_eq_right heq]
        have hp : 0<P.val.parts.card-Nat.card (PairCycleVertex P γ) := by omega
        have hI : Tendsto (fun N : ℕ=>(((N+1:ℕ):ℂ))⁻¹) atTop (𝓝 0) := by
          have ht : Tendsto (fun N : ℕ=>((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp ht
        have hh := hI.pow (P.val.parts.card-Nat.card (PairCycleVertex P γ))
        rw [zero_pow hp.ne'] at hh
        exact hh
    · simp [hc,hcol,traceTerm]
  · simp [hc,AnnularPlanar]

theorem traceBoundaryCumulant_higher_vanish (γ : Perm α) (l : α→β)
    (hl : Function.Surjective l) [Nonempty α] [Nonempty β]
    (hcycle : ∀ i j,l i=l j ↔ γ.SameCycle i j) (c : α→ι)
    (hsize : 2<Fintype.card β) :
    Tendsto (fun N : ℕ=>traceBoundaryCumulant (N+1) γ l (fun i=>((hcycle i (γ i)).mpr ⟨1,by simp⟩).symm) c)
      atTop (𝓝 0) := by
  have h := traceBoundaryCumulant_limit γ l hl hcycle c hsize.le
  have he : (∑ P : FullPairing α,if AnnularPlanar P γ ∧ colorRespect P c then (1:ℂ) else 0)=0 := by
    classical
    apply sum_eq_zero
    intro P _
    apply ite_eq_right
    rintro ⟨⟨hc,heq⟩,_⟩
    have hEuler := connected_pairing_euler P γ hc
    rw [boundaryCard γ l hl hcycle,heq] at hEuler
    omega
  rwa [he] at h

end TruthMines.Core.Probability.GaussianWick

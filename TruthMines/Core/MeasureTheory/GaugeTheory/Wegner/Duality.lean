module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.HighTemperature

/-!
# Exact four-dimensional Wegner duality in all magnetic sectors

For the `Z₂` center-comparison Wilson lattice already in Core, all 64
magnetic-twist partition functions are transformed by the finite Fourier
matrix of the complementary-plane pairing. Counting Haar is used on both
sides. The relation includes the essential sum over dual magnetic sectors
on a periodic torus; it is not a single-sector identity.

This is the finite periodic version of the classical Wegner generalized
Ising-model duality (J. Math. Phys. 12 (1971), 2259–2272,
doi:10.1063/1.1665530; arXiv:1411.5815). All periods are positive,
with no parity restriction, and periods equal to one are allowed.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators
open CenterFlux Ginibre

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- The number of actual directed positive links. -/
theorem card_link4D : Fintype.card (Link4D L)=4*Fintype.card (Site4D L) := by
  simp [Fintype.card_prod,mul_comm]

/-- The number of actual positively oriented plaquettes. -/
theorem card_plaquette4D : Fintype.card (Plaquette4D L)=6*Fintype.card (Site4D L) := by
  rw [Fintype.card_congr (plaquetteEquiv (L:=L)),Fintype.card_prod,card_planeAxes,mul_comm]

/-- Six independent flux bits are present even on period-one tori. -/
theorem card_fluxLabel : Fintype.card FluxLabel = 64 := by
  rw [Fintype.card_fun,card_planeAxes,Fintype.card_bool]
  decide

/-- The dual low-temperature Boltzmann product with its exact normalization. -/
theorem surfaceWeight_dual_exp (βStar : ℝ) (u : Plaquette4D L → Bool) :
    surfaceWeight (Real.exp (-2*βStar)) u =
      (Real.exp (-βStar))^Fintype.card (Plaquette4D L) *
        ∏ p : Plaquette4D L, Real.exp (βStar*sign (u p)) := by
  unfold surfaceWeight
  have e (s : Bool) : expansionWeight (Real.exp (-2*βStar)) s =
      Real.exp (-βStar) * Real.exp (βStar*sign s) := by
    rw [← Real.exp_add]
    cases s
    · change 1 = Real.exp (-βStar+βStar*1)
      rw [mul_one,neg_add_cancel,Real.exp_zero]
    · change Real.exp (-2*βStar) = Real.exp (-βStar+βStar*(-1))
      congr 1
      ring
  simp_rw [e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

private theorem prefactor (β βStar : ℝ) (h : Real.exp (-2*βStar)=Real.tanh β) :
    (Real.cosh β)^Fintype.card (Plaquette4D L) *
      (2 : ℝ)^Fintype.card (Link4D L) *
      (Real.exp (-βStar))^Fintype.card (Plaquette4D L) =
      ((Real.sinh (2*β))^(3*Fintype.card (Site4D L))/8) *
        (2 : ℝ)^(Fintype.card (Site4D L)+3) := by
  let V := Fintype.card (Site4D L)
  have hsq : 2*(Real.cosh β * Real.exp (-βStar))^2 = Real.sinh (2*β) := by
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ)*(-βStar)= -2*βStar by ring,h,Real.tanh_eq_sinh_div_cosh,Real.sinh_two_mul]
    field_simp [ne_of_gt (Real.cosh_pos β)]
  rw [card_link4D,card_plaquette4D]
  change (Real.cosh β)^(6*V) * (2 : ℝ)^(4*V)*(Real.exp (-βStar))^(6*V) =
    Real.sinh (2*β)^(3*V)/8 * (2 : ℝ)^(V+3)
  calc
    _ = (2 : ℝ)^(3*V) * (Real.cosh β*Real.exp (-βStar))^(2*(3*V)) * (2 : ℝ)^V := by
      rw [show 4*V=3*V+V by omega,pow_add,mul_pow,show 2*(3*V)=6*V by omega]
      ring
    _ = (2*(Real.cosh β*Real.exp (-βStar))^2)^(3*V) * (2 : ℝ)^V := by
      conv_rhs => rw [mul_pow,← pow_mul]
    _ = _ := by rw [hsq,pow_add]; norm_num; ring

/-- **Wegner duality on a periodic four-dimensional Z2 Wilson lattice,
including every magnetic flux sector.**

The exact six-bit Fourier transform is between all twisted counting
partition functions at dual couplings. The prefactor is
`sinh(2β)^(3 |Λ|) / 8`. The theorem is about the actual Z2 model
used for SU(2) center comparison, not non-Abelian SU(2) self-duality
or a continuum mass gap. -/
theorem centerPartition_wegner_duality (β βStar : ℝ)
    (h : Real.exp (-2*βStar)=Real.tanh β) (a : FluxLabel) :
    centerPartition β (faceSector a : Plaquette4D L → Bool) =
      Real.sinh (2*β)^(3*Fintype.card (Site4D L))/8 *
        ∑ r : FluxLabel, sign (fluxPair a r) * centerPartition βStar (faceSector r : Plaquette4D L → Bool) := by
  classical
  let q := Real.exp (-2*βStar)
  let F : ClosedFace L → ℝ := fun u => surfaceWeight q u.1*sign (fluxPair a (fluxOf u))
  have h1 : centerPartition β (faceSector a : Plaquette4D L → Bool) =
      (Real.cosh β)^Fintype.card (Plaquette4D L) *
      ((2 : ℝ)^Fintype.card (Link4D L) * ∑ u : ClosedFace L, F u) := by
    rw [centerPartition_highTemperature β q h]
    simp_rw [cellPair_twist_closed]
    rfl
  have h2 : (∑ r : FluxLabel, ∑ v : Link4D L → Bool, F (fluxMap r v)) =
      (Real.exp (-βStar))^Fintype.card (Plaquette4D L) *
        ∑ r : FluxLabel, sign (fluxPair a r) * centerPartition βStar (faceSector r : Plaquette4D L → Bool) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [centerPartition_product]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change surfaceWeight q (faceSector r+boundarySign v)*sign (fluxPair a (fluxOf (fluxMap r v))) = _
    rw [fluxOf_fluxMap,surfaceWeight_dual_exp]
    simp only [Pi.add_apply]
    ring
  have h3 := (sum_fluxMap (L:=L) F).symm.trans h2
  have hn : (2 : ℝ)^(Fintype.card (Site4D L)+3) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_right_cancel₀ hn
  rw [h1]
  calc
    _ = ((Real.cosh β)^Fintype.card (Plaquette4D L) * (2 : ℝ)^Fintype.card (Link4D L)) *
        ((2 : ℝ)^(Fintype.card (Site4D L)+3) * ∑ u : ClosedFace L, F u) := by ring
    _ = _ := by
      rw [h3]
      calc
        _ = ((Real.cosh β)^Fintype.card (Plaquette4D L) *
          (2 : ℝ)^Fintype.card (Link4D L) *
          (Real.exp (-βStar))^Fintype.card (Plaquette4D L)) *
          ∑ r : FluxLabel, sign (fluxPair a r)*centerPartition βStar (faceSector r : Plaquette4D L → Bool) := by ring
        _ = _ := by rw [prefactor (L:=L) β βStar h]; ring


/-- The scalar-free form of the exact duality, for direct use in vortex
free-energy and electric-flux comparisons. -/
theorem centerPartition_wegner_ratio (β βStar : ℝ)
    (h : Real.exp (-2*βStar)=Real.tanh β) (a : FluxLabel) :
    centerPartition β (faceSector a : Plaquette4D L → Bool) /
      centerPartition (L:=L) β (fun _ => false) =
    (∑ r : FluxLabel, sign (fluxPair a r)*centerPartition βStar (faceSector r : Plaquette4D L → Bool)) /
      ∑ r : FluxLabel, centerPartition βStar (faceSector r : Plaquette4D L → Bool) := by
  have ht0 : (faceSector (0 : FluxLabel) : Plaquette4D L → Bool) = fun _ => false := by
    funext p
    simp [faceSector,sectorForm,faceLabel]
    rfl
  have hp : Real.sinh (2*β)^(3*Fintype.card (Site4D L))/8 ≠ 0 := by
    intro hc
    have hz := centerPartition_wegner_duality (L:=L) β βStar h 0
    rw [hc,zero_mul] at hz
    exact (ne_of_gt (centerPartition_pos β (faceSector (0 : FluxLabel) : Plaquette4D L → Bool))) hz
  rw [← ht0,centerPartition_wegner_duality β βStar h a,
    centerPartition_wegner_duality β βStar h 0]
  have hz (r : FluxLabel) : fluxPair 0 r=0 := by simp [fluxPair]
  have hs : sign (0 : Bool)=1 := rfl
  simp only [hz,hs,one_mul]
  exact mul_div_mul_left _ _ hp

/-- Directly combine the adopted all-coupling SU(2) center comparison with
the exact Z2 dual sector sum. No estimate of the dual sum, Wilson continuum
limit, or non-Abelian self-duality is asserted. -/
theorem weightedVortex_wegner_bound (β βStar : ℝ)
    (h : Real.exp (-2*βStar)=Real.tanh |β|) (a : FluxLabel)
    (D : GaugeConfig 2 L → ℝ) (hD : Continuous D) (hp : ∀ U, 0 < D U)
    (hinv : ∀ (s : Link4D L → Bool) U, D (flipConfig s U) = D U) :
    -Real.log (weightedPartition β (faceSector a) D /
      weightedPartition β (fun _ => false) D) ≤
    -Real.log ((∑ r : FluxLabel, sign (fluxPair a r)*centerPartition βStar (faceSector r : Plaquette4D L → Bool)) /
      ∑ r : FluxLabel, centerPartition βStar (faceSector r : Plaquette4D L → Bool)) := by
  rw [← centerPartition_wegner_ratio (L:=L) |β| βStar h a]
  exact weightedVortex_ginibre β (faceSector a) D hD hp hinv

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

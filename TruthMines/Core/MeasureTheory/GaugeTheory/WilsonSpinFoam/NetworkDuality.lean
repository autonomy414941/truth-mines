module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.NetworkInsertion
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.ObservableExpansion

/-!
# Site-local duality for Wilson spin-network expectations

R. Oeckl and H. Pfeiffer, *The dual of pure non-Abelian lattice gauge
theory as a spin foam model*, Nuclear Physics B **598** (2001), 400–426,
Theorem 3.3 and equations (3.17)–(3.19), https://arxiv.org/abs/hep-th/0008095.

On any positive-sided four-dimensional periodic SU(2) lattice the genuine
Wilson expectation of an arbitrary spin network equals a normalized spin-foam
series. The inserted representation changes the link intertwiner space and
each actual site tensor enters its own local contraction. Absolute convergence
is for the face-spin series after the finite intertwiner sums. This is an exact
finite-lattice duality, not an area-law, continuum-limit or mass-gap theorem.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.Network
open CompactGraph SiteLocal SU2WilsonBessel

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The independent magnetic variables at one site: plaquette corners plus the
row/column endpoints of the inserted spin network located at this site. -/
abbrev Local (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (x : Site4D L) :=
  colors m x × VertexSlot τ origin dest x

def localEquiv (m : Plaquette4D L → ℕ) (τ : LinkLabels L) :
    Indices m τ ≃ ∀ x, Local m τ x :=
  ((bySite m).prodCongr (endpointSlotEquiv τ origin dest)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm

def sourceEnd (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (k : Choice m τ) (l : Link4D L)
    (y : Local m τ (origin l)) : ℂ :=
  (basis m τ l (k l)).1 (localRow m l y.1, y.2 (.inr ⟨l,rfl⟩))

def targetEnd (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (k : Choice m τ) (l : Link4D L)
    (y : Local m τ (dest l)) : ℂ :=
  star ((basis m τ l (k l)).1 (localCol m l y.1, y.2 (.inl ⟨l,rfl⟩)))

def weightAt (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (Q : SiteTensors τ)
    (k : Choice m τ) (x : Site4D L) (y : Local m τ x) : ℂ :=
  (Q x).1 y.2 * ((∏ l : {l : Link4D L // origin l = x}, sourceEnd m τ k l.1 (l.2.symm ▸ y)) *
    ∏ l : {l : Link4D L // dest l = x}, targetEnd m τ k l.1 (l.2.symm ▸ y))

/-- Fully local factor C̃(x); the labels summed here are independent at different sites. -/
def site (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (Q : SiteTensors τ)
    (k : Choice m τ) (x : Site4D L) : ℂ := ∑ y, weightAt m τ Q k x y

private theorem prod_weight (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (Q : SiteTensors τ)
    (k : Choice m τ) (z : Indices m τ) :
    (∏ x, weightAt m τ Q k x (localEquiv m τ z x)) = val m τ Q k z := by
  simp only [weightAt, Finset.prod_mul_distrib]
  rw [overFibers origin (Local m τ) (sourceEnd m τ k) (localEquiv m τ z),
    overFibers dest (Local m τ) (targetEnd m τ k) (localEquiv m τ z)]
  change _ = _ * ∏ l : Link4D L, _ * _
  rw [Finset.prod_mul_distrib]
  congr 1
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl fun l _ => ?_
    change (basis m τ l (k l)).1 (localRow m l (bySite m z.1 (origin l)),(z.2 l).1) = _
    rw [localRow_bySite]
  · apply Finset.prod_congr rfl fun l _ => ?_
    change star ((basis m τ l (k l)).1 (localCol m l (bySite m z.1 (dest l)),(z.2 l).2)) = _
    rw [localCol_bySite]

/-- Regroup the augmented link projectors and external tensors by physical site. -/
theorem factor_by_site (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (Q : SiteTensors τ)
    (k : Choice m τ) : (∑ z : Indices m τ, val m τ Q k z) = ∏ x, site m τ Q k x := by
  classical
  simp_rw [← prod_weight m τ Q k]
  rw [(localEquiv m τ).sum_comp (fun y => ∏ x, weightAt m τ Q k x (y x))]
  simp [site, Fintype.prod_sum]

/-- An actual colored spin-foam weight with a spin-network insertion. All magnetic
indices and rank-one intertwiner choices are finite; no group integral remains. -/
def term (β : ℝ) (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (Q : SiteTensors τ) : ℂ :=
  ((∏ f, faceWeight β (m f) : ℝ) : ℂ) * ∑ k : Choice m τ, ∏ x, site m τ Q k x

theorem coloring_integral (β : ℝ) (hβ : 0 < β) (m : Plaquette4D L → ℕ)
    (τ : LinkLabels L) (Q : SiteTensors τ) :
    (∫ U, (coloringValue β m U : ℂ) * observable τ Q U ∂configHaar 2 L) = term β m τ Q := by
  have h := integral_with_insertion m τ Q
  simp_rw [factor_by_site] at h
  rw [term, ← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [← mul_assoc]
  congr 1
  simp only [coloringValue, Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod,
    spinAt, genuine_spin_trace, wilsonCharacterCoeff_eq_bessel _ hβ, faceWeight]

/-- Oeckl–Pfeiffer (3.18): the native Wilson expectation of each spin network is
the absolutely convergent series of site-local spin foams, with its actual
partition-function normalization. Holds for all link spins, every choice of
invariant site tensors, all positive couplings and every positive lattice size. -/
theorem wilson_network_site_duality (β : ℝ) (hβ : 0 < β) (τ : LinkLabels L) (Q : SiteTensors τ) :
    HasSum (fun m : Plaquette4D L → ℕ => term β m τ Q / (partitionFunction 2 L β : ℂ))
      (wilsonExpectationC 2 L β (observable τ Q)) ∧
      Summable (fun m : Plaquette4D L → ℕ => ‖term β m τ Q / (partitionFunction 2 L β : ℂ)‖) := by
  obtain ⟨hs, ha⟩ := weighted_coloring_expansion β hβ (observable τ Q)
  simp_rw [coloring_integral β hβ] at hs ha
  refine ⟨?_, ?_⟩
  · simpa only [wilsonExpectationC, div_eq_mul_inv] using hs.mul_right (partitionFunction 2 L β : ℂ)⁻¹
  · simpa only [div_eq_mul_inv, norm_mul, norm_inv] using ha.mul_right ‖(partitionFunction 2 L β : ℂ)‖⁻¹

/-- Both numerator and denominator can be evaluated on the dual side, with a
strictly nonzero denominator. This is the ratio of source equations (3.18) and (3.12). -/
theorem expectation_eq_ratio (β : ℝ) (hβ : 0 < β) (τ : LinkLabels L) (Q : SiteTensors τ) :
    (∑' m : Plaquette4D L → ℕ, siteTerm β m) ≠ 0 ∧
    wilsonExpectationC 2 L β (observable τ Q) =
      (∑' m, term β m τ Q) / (∑' m : Plaquette4D L → ℕ, siteTerm β m) := by
  have hZ := (wilson_site_duality (L := L) β hβ).1.tsum_eq
  rw [hZ]
  refine ⟨by exact_mod_cast (partitionFunction_pos 2 L β).ne', ?_⟩
  have h := (weighted_coloring_expansion β hβ (observable τ Q)).1
  simp_rw [coloring_integral β hβ] at h
  rw [h.tsum_eq]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.Network

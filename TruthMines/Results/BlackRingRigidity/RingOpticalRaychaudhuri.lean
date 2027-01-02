/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingOpticalTrace
import TruthMines.Results.MyersPerryRigidity.OpticalAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bochner--Raychaudhuri on the actual null toroidal cylinder. -/

@[expose] public noncomputable section
open Set Matrix
open scoped ContDiff
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity (scalarBox coords ricci_coords)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov shape bochner symm_Hess screen_bound)
namespace TruthMines.Results.BlackRingRigidity.RingOptics
open TruthMines.Results.BlackRingRigidity.RingModel

variable {ν : ℝ} {g : MetricField} {U : Set E} {x : Vec5}

def region (ν : ℝ) (U : Set E) := coords ⁻¹' U ∩ domain ν

def normSq (ν : ℝ) (m : Sym2Field5) := pair m (level ν) (level ν)
def speed (ν : ℝ) (m : Sym2Field5) := rate ν (normSq ν m)
def expansion (ν : ℝ) (m : Sym2Field5) (x : Vec5) :=
  scalarBox m (level ν) x-speed ν m x

theorem region_patch (h : StationaryVacuum ν g U) : Patch (g ∘ coords) (region ν U) :=
  ⟨(h.domain.preimage coords.continuous).inter (domain_open ν),
    fun i j=>(h.smooth i j).comp coords.contDiff.contDiffOn (fun _ hx=>hx.1),
    fun x hx=>h.symmetric _ hx.1,fun x hx=>(h.determinant _ hx.1).ne⟩

theorem region_level (hν : 0<ν) (U : Set E) : ContDiffOn ℝ ∞ (level ν) (region ν U) :=
  (level_cd hν).mono inter_subset_right

theorem covers (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U) {x : Vec5}
    (hx : level ν x=1) : x∈region ν U :=
  ⟨h.covers _ (show rho ν (coords x)=1 from hx).ge,horizon_mem hν hν1 hx⟩

theorem cd_norm (hν : 0<ν) (h : StationaryVacuum ν g U) :
    ContDiffOn ℝ ∞ (normSq ν (g ∘ coords)) (region ν U) :=
  cd_pair (region_patch h) (region_level hν _) (region_level hν _)

theorem cd_speed (hν : 0<ν) (h : StationaryVacuum ν g U) :
    ContDiffOn ℝ ∞ (speed ν (g ∘ coords)) (region ν U) :=
  cd_rate hν (region_patch h) inter_subset_right (cd_norm hν h)

theorem cd_expansion (hν : 0<ν) (h : StationaryVacuum ν g U) :
    ContDiffOn ℝ ∞ (expansion ν (g ∘ coords)) (region ν U) :=
  (cd_box (region_patch h) (region_level hν _)).sub (cd_speed hν h)

theorem null (h : StationaryVacuum ν g U) (hx : level ν x=1) :
    normSq ν (g ∘ coords) x=0 := by
  have hN := h.null (coords x) hx
  rw [form_dot] at hN
  unfold normSq pair grad
  change (g (coords x))⁻¹ *ᵥ cov (level ν) x ⬝ᵥ cov (level ν) x=0
  rw [dotProduct_comm,cov_level]
  exact hN

theorem gradient_slot (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U)
    (hx : level ν x=1) :
    of (Hess (g ∘ coords) (level ν) x) *ᵥ grad (g ∘ coords) (level ν) x =
      (speed ν (g ∘ coords) x/2) • cov (level ν) x := by
  have hp := region_patch h
  have hu := covers hν hν1 h hx
  ext i
  have he := proportional hν hν1 hx (diff hp hu (cd_norm hν h)) (fun _ hy=>null h hy) i
  unfold normSq at he
  rw [pd_pair hp hu (region_level hν U) (region_level hν U)] at he
  rw [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (by norm_num)]
  simp only [of_apply]
  simp only [mul_comm (grad _ _ _ _)] at he
  unfold speed normSq
  linarith only [he]

def screenSquare (ν : ℝ) (m : Sym2Field5) (x : Vec5) :=
  (shape m (level ν) x*shape m (level ν) x).trace-2*(speed ν m x/2)^2

theorem raychaudhuri (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U)
    (hx : level ν x=1) :
    let m := g ∘ coords
    pair m (level ν) (expansion ν m) x=speed ν m x/2*expansion ν m x-screenSquare ν m x := by
  have hp := region_patch h
  have hu := covers hν hν1 h hx
  have hr := region_level hν U
  have hv (i j : I) : ricci5 (g ∘ coords) x i j=0 :=
    (ricci_coords g x i j).trans (h.vacuum _ hu.1 i j)
  have he := bochner hp hu hr hv
  have hb := box_restriction hν hν1 hp hu hx inter_subset_right (cd_norm hν h)
    (fun _ hy=>covers hν hν1 h hy) (fun _ hy=>null h hy) (null h hx)
  dsimp only
  unfold expansion
  rw [pair_sub hp hu (cd_box hp hr) (cd_speed hν h)]
  unfold screenSquare speed normSq
  unfold normSq at hb
  linear_combination -he+hb/2

/-- The existing unit-covector screen identity is invariant under
simultaneous nonzero normalization of the conormal and its raise. -/
theorem screen_bound_general {G H : Matrix I I ℝ} {n L R : E} {κ : ℝ}
    (hg : G.IsSymm) (hd : G.det≠0)
    (hs : ∀ X : E,X 0=0→X≠0→0<form G X X)
    (hl : G⁻¹ *ᵥ n=L) (hh : n ⬝ᵥ L=0) (hu : n ⬝ᵥ R=1)
    (hH : H.IsSymm) (he : H *ᵥ L=κ • n) :
    2*κ^2≤((G⁻¹*H)*(G⁻¹*H)).trace ∧
      (((G⁻¹*H)*(G⁻¹*H)).trace=2*κ^2→∀ X : E,n ⬝ᵥ X=0→form H X X=0) := by
  have hn : n≠0 := by
    intro hn
    rw [hn,zero_dotProduct] at hu
    norm_num at hu
  have hn' : ∃ i : I,n i≠0 := by
    by_contra! hn'
    exact hn (funext hn')
  obtain ⟨i,hi⟩ := hn'
  have hp : 0<n ⬝ᵥ n := by
    unfold dotProduct
    apply Finset.sum_pos'
    · intro j _
      exact mul_self_nonneg _
    · exact ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  let d := Real.sqrt (n ⬝ᵥ n)
  have hd' : 0<d := Real.sqrt_pos.mpr hp
  have hds : d^2=n ⬝ᵥ n := Real.sq_sqrt hp.le
  let c := d⁻¹
  have hc : c≠0 := inv_ne_zero hd'.ne'
  have hunit : (c • n) ⬝ᵥ (c • n)=1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hds]
    dsimp [c]
    field_simp [hd'.ne']
  have hL : G⁻¹ *ᵥ (c • n)=c • L := by rw [mulVec_smul,hl]
  have hN : (c • n) ⬝ᵥ (c • L)=0 := by
    simp [smul_dotProduct,dotProduct_smul,hh]
  have hE : H *ᵥ (c • L)=κ • (c • n) := by
    rw [mulVec_smul,he,smul_comm]
  have h := screen_bound hg hd hs hL hN hunit hH hE
  exact ⟨h.1,fun h0 X hX=>h.2 h0 X (by simp [smul_dotProduct,hX])⟩

theorem optical_bound (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U)
    (hx : level ν x=1) :
    let m := g ∘ coords
    0≤screenSquare ν m x ∧
      (screenSquare ν m x=0→∀ X : E,cov (level ν) x ⬝ᵥ X=0→
        form (of (Hess m (level ν) x)) X X=0) := by
  have hp := region_patch h
  have hu := covers hν hν1 h hx
  have he := screen_bound_general (hp.hs x hu) (hp.hd x hu) (h.spatial _ hu.1)
    (show ((g ∘ coords) x)⁻¹ *ᵥ cov (level ν) x=grad (g ∘ coords) (level ν) x from rfl)
    (null_cov ν _ _ (null h hx)) (ray_cov hν hu.2)
    (symm_Hess hp hu (region_level hν _)) (gradient_slot hν hν1 h hx)
  exact ⟨sub_nonneg.mpr he.1,fun hz=>he.2 (sub_eq_zero.mp hz)⟩

end TruthMines.Results.BlackRingRigidity.RingOptics

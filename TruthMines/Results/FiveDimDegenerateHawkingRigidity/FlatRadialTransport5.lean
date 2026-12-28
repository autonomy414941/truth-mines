/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.AmbientFlatCalculus5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CollingCalibration5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryAuxiliaryTensor5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Highest-order Leibniz term after all strictly lower derivatives of
one factor have vanished at the point. -/
lemma iterPderiv5_mul_eq_top {U : Set Vec5} (hU : IsOpen U)
    {a f : Vec5→ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Vec5} (hx : x∈U) (N : List (Fin 5))
    (h : ∀ L : List (Fin 5),L.length<N.length→iterPderiv5 L f x=0) :
    iterPderiv5 N (fun z=>a z*f z) x=a x*iterPderiv5 N f x := by
  induction N generalizing a f with
  | nil => rfl
  | cons i M ih =>
    rw [iterPderiv5_cons_mul hU i M ha hf hx]
    rw [ih (contDiffOn_pderiv5_of_isOpen hU ha i) hf
      (fun L hL=>h L (by simp; omega)), h M (by simp),mul_zero,zero_add]
    rw [ih ha (contDiffOn_pderiv5_of_isOpen hU hf i) (fun L hL=>?_)]
    · rw [←show iterPderiv5 [i] f=pderiv5 i f from rfl,←iterPderiv5_append]
      rw [iterPderiv5_perm hU hf (List.perm_append_singleton i M).symm hx]
    · rw [←show iterPderiv5 [i] f=pderiv5 i f from rfl,←iterPderiv5_append]
      exact h (L++[i]) (by simp; omega)

/-- Native horizon retraction keeps the original time coordinate. -/
def horizonRetract5 (S : CompactT2HorizonShell3) (x : Vec5) : Vec5 :=
  x-S.r_fn (proj4 x) • S.radialDir5 x

lemma horizonRetract5_maps (S : CompactT2HorizonShell3) :
    MapsTo (horizonRetract5 S) S.collarDomain5 S.horizonSet5 := by
  intro x hx
  have he : proj4 (horizonRetract5 S x)=proj4 x-S.r_fn (proj4 x) • S.gradR4 (proj4 x) := by
    unfold horizonRetract5
    rw [←spatialProj45CLM_apply,map_sub,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
    rw [CompactT2HorizonShell3.radialDir5,proj4_embed4_5]
  change proj4 (horizonRetract5 S x)∈S.U_shell ∧ S.r_fn (proj4 (horizonRetract5 S x))=0
  rw [he]
  exact S.retract_mem _ hx

lemma horizonRetract5_self (S : CompactT2HorizonShell3) {x : Vec5} (hx : x∈S.horizonSet5) :
    horizonRetract5 S x=x := by unfold horizonRetract5; rw [hx.2,zero_smul,sub_zero]

/-- If a smooth scalar vanishes on the actual horizon, its tangential
differential vanishes. If the actual normal derivative also vanishes,
its complete ambient differential is zero. -/
lemma pderiv5_zero_of_horizon_and_radial_zero (S : CompactT2HorizonShell3)
    {f : Vec5→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    (hzero : ∀ x∈S.horizonSet5,f x=0) {x : Vec5} (hx : x∈S.horizonSet5)
    (hL : radialDeriv5 S f x=0) (i : Fin 5) : pderiv5 i f x=0 := by
  let r := fun z : Vec5=>S.r_fn (proj4 z)
  let L := S.radialDir5
  let P := horizonRetract5 S
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r S.collarDomain5 :=
    S.smooth_r.comp contDiff_proj4.contDiffOn (fun _ h=>h)
  have hLd : ContDiffOn ℝ (⊤ : ℕ∞) L S.collarDomain5 := UnadaptedReslicing.radialDir5_smooth S
  have hN := S.isOpen_collarDomain5.mem_nhds hx.1
  have hr' := (hr.contDiffAt hN).differentiableAt (by simp)
  have hL' := (hLd.contDiffAt hN).differentiableAt (by simp)
  have hP := (hasFDerivAt_id x).sub (hr'.hasFDerivAt.smul hL'.hasFDerivAt)
  have hf' := (hf.contDiffAt hN).differentiableAt (by simp)
  have hPx : P x=x := horizonRetract5_self S hx
  have hfP : DifferentiableAt ℝ f (P x) := by rw [hPx]; exact hf'
  have hchain := hfP.hasFDerivAt.comp x hP
  have hev : (f ∘ P)=ᶠ[nhds x] fun _=>0 := by
    filter_upwards [hN] with z hz
    exact hzero _ (horizonRetract5_maps S hz)
  have hD := (hchain.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0:ℝ) x)
  have hh := DFunLike.congr_fun hD (basisVec5 i)
  change fderiv ℝ f (P x) (basisVec5 i-(r x •
    (fderiv ℝ L x) (basisVec5 i)+(fderiv ℝ r x) (basisVec5 i) • L x))=0 at hh
  rw [hPx,show r x=0 from hx.2,zero_smul,zero_add,map_sub,map_smul,smul_eq_mul] at hh
  have hrad : fderiv ℝ f x (L x)=0 := by
    rw [vec5_eq_sum_basis (L x),map_sum]
    simp only [map_smul,smul_eq_mul]
    exact hL
  rw [hrad,mul_zero,sub_zero] at hh
  exact hh

/-- A smooth finite-rank inhomogeneous radial transport system with
flat forcing and zero horizon data has completely flat solutions.
All coordinate derivatives, including tangential and time derivatives,
are proved to vanish; no analytic continuation is assumed. -/
theorem ambientFlat5_of_linear_radial_transport (S : CompactT2HorizonShell3)
    {ι : Type*} [Fintype ι] (A : ι→Vec5→ℝ) (B : ι→ι→Vec5→ℝ) (G : ι→Vec5→ℝ)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (A i) S.collarDomain5)
    (hB : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (B i j) S.collarDomain5)
    (hG : ∀ i,AmbientFlat5 S.collarDomain5 S.horizonSet5 (G i))
    (hinit : ∀ x∈S.horizonSet5,∀ i,A i x=0)
    (hODE : ∀ x∈S.collarDomain5,∀ i,radialDeriv5 S (A i) x=
      (∑ j,B i j x*A j x)+G i x) :
    ∀ i,AmbientFlat5 S.collarDomain5 S.horizonSet5 (A i) := by
  have hU := S.isOpen_collarDomain5
  have hStrong (n : ℕ) : ∀ i x,x∈S.horizonSet5→∀ N : List (Fin 5),N.length≤n→
      iterPderiv5 N (A i) x=0 := by
    induction n with
    | zero =>
      intro i x hx N hn
      have he : N=[] := List.length_eq_zero_iff.mp (by omega)
      subst N
      exact hinit x hx i
    | succ n ih =>
      intro i x hx N hn
      cases N with
      | nil => exact hinit x hx i
      | cons k M =>
        have hm : M.length≤n := by simpa using hn
        have hM : ∀ z∈S.horizonSet5,iterPderiv5 M (A i) z=0 :=
          fun z hz=>ih i z hz M hm
        have hD : iterPderiv5 M (radialDeriv5 S (A i)) x=0 := by
          have hev : radialDeriv5 S (A i)=ᶠ[nhds x]
              (fun z=>(∑ j,B i j z*A j z)+G i z) := by
            filter_upwards [hU.mem_nhds hx.1] with z hz using hODE z hz i
          rw [iterPderiv5_congr_nhds M hev,iterPderiv5_add hU
            (ContDiffOn.sum fun j _=>(hB i j).mul (hA j)) (hG i).1 M hx.1,
            (hG i).2 x hx M,add_zero,
            iterPderiv5_sum univ hU (fun j _=>(hB i j).mul (hA j)) M hx.1]
          apply Finset.sum_eq_zero
          intro j _
          rw [iterPderiv5_mul_eq_top hU (hB i j) (hA j) hx.1 M
            (fun L hL=>ih j x hx L (by omega)),ih j x hx M hm,mul_zero]
        unfold radialDeriv5 at hD
        rw [iterPderiv5_sum univ hU (fun j _=>(contDiffOn_radialDir5_coord S j).mul
          (contDiffOn_pderiv5_of_isOpen hU (hA i) j)) M hx.1] at hD
        have hEq (j : Fin 5) : iterPderiv5 M (fun z=>S.radialDir5 z j*pderiv5 j (A i) z) x=
            S.radialDir5 x j*pderiv5 j (iterPderiv5 M (A i)) x := by
          rw [iterPderiv5_mul_eq_top hU (contDiffOn_radialDir5_coord S j)
            (contDiffOn_pderiv5_of_isOpen hU (hA i) j) hx.1 M (fun L hL=>?_)]
          · congr 1
            rw [←show iterPderiv5 [j] (A i)=pderiv5 j (A i) from rfl,←iterPderiv5_append,
              iterPderiv5_perm hU (hA i) (List.perm_append_singleton j M) hx.1]
            rfl
          · rw [←show iterPderiv5 [j] (A i)=pderiv5 j (A i) from rfl,←iterPderiv5_append]
            exact ih i x hx (L++[j]) (by simp; omega)
        simp_rw [hEq] at hD
        exact pderiv5_zero_of_horizon_and_radial_zero S
          (contDiffOn_iterPderiv5 hU (hA i) M) hM hx hD k
  exact fun i=>⟨hA i,fun x hx N=>hStrong N.length i x hx N le_rfl⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

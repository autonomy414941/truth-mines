/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingNullDual5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingCompactFlow5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Actual native geodesic acceleration with the five-dimensional
Levi-Civita coefficients of the supplied vacuum metric. -/
def connectionVector5 (g : Sym2Field5) (x u v : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5→ℝ)).symm
    (fun μ => ∑ i : Fin 5,∑ j : Fin 5, christoffel5 g x μ i j*u i*v j)

def geodesicPhase5 (g : Sym2Field5) (p : Vec5×Vec5) : Vec5×Vec5 :=
  (p.2,-connectionVector5 g p.1 p.2 p.2)

lemma geodesicPhase5_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (geodesicPhase5 g) (S.collarDomain5×ˢ univ) := by
  let U := S.collarDomain5×ˢ (univ : Set Vec5)
  have hΓ (μ i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec5×Vec5 => christoffel5 g p.1 μ i j) U :=
    (Coordinate.smooth_christoffel basisVec5 hg.isOpen_domain hg.smooth
      (fun x hx => (hg.lorentzian x hx).det_neg.ne) μ i j).comp contDiffOn_fst (fun _ hp => hp.1)
  have hv (i : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec5×Vec5 => p.2 i) U :=
    (proj5CLM i).contDiff.comp_contDiffOn contDiffOn_snd
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec5×Vec5 => fun μ : Fin 5 => ∑ i : Fin 5,∑ j : Fin 5,christoffel5 g p.1 μ i j*p.2 i*p.2 j) U :=
    contDiffOn_pi.mpr fun μ => ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hΓ μ i j).mul (hv i)).mul (hv j)
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec5×Vec5 => connectionVector5 g p.1 p.2 p.2) U :=
    e.symm.contDiff.comp_contDiffOn hc
  exact contDiffOn_snd.prodMk hC.neg

/-- The native geodesic equation conserves the full Lorentzian quadratic
form, without any positivity restriction on the initial velocity. -/
lemma geodesicEnergy_hasDerivAt_zero {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {p v : ℝ→Vec5} {t : ℝ} (ht : p t∈S.collarDomain5)
    (hp : HasDerivAt p (v t) t) (hv : HasDerivAt v (-connectionVector5 g (p t) (v t) (v t)) t) :
    HasDerivAt (fun s => quadForm5 (g (p s)) (v s)) 0 t := by
  let x := p t
  let V := v t
  let A := -connectionVector5 g x V V
  have hd (i j : Fin 5) : HasDerivAt (fun s => g (p s) i j)
      (∑ k : Fin 5,V k*pderiv5 k (fun x => g x i j) x) t := by
    have h := ((hg.smooth i j).contDiffAt (hg.isOpen_domain.mem_nhds ht)).differentiableAt (by simp)
    exact hasDerivAt_comp_vec5 h hp
  have hv' (i : Fin 5) : HasDerivAt (fun s => v s i) (A i) t :=
    (proj5CLM i).hasFDerivAt.comp_hasDerivAt t hv
  have hterm (i j : Fin 5) : HasDerivAt
      (fun s => g (p s) i j*v s i*v s j)
      ((∑ k : Fin 5,V k*pderiv5 k (fun x => g x i j) x)*V i*V j+
        g x i j*A i*V j+g x i j*V i*A j) t := by
    have h := ((hd i j).mul (hv' i)).mul (hv' j)
    convert h using 1
    simp only [x,V,Pi.mul_apply]
    ring
  have hh := HasDerivAt.fun_sum (u:=(Finset.univ : Finset (Fin 5))) fun i _ =>
    HasDerivAt.fun_sum (u:=(Finset.univ : Finset (Fin 5))) fun j _ => hterm i j
  have he : (fun s => quadForm5 (g (p s)) (v s))=
      fun s => ∑ i : Fin 5,∑ j : Fin 5,g (p s) i j*v s i*v s j := by
    funext s
    unfold quadForm5 bilinForm5
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  convert hh using 1
  have hcomp (k i j : Fin 5) :
      pderiv5 k (fun y => g y i j) x=
      (∑ l : Fin 5,g x j l*christoffel5 g x l k i)+
        ∑ l : Fin 5,g x i l*christoffel5 g x l k j :=
    Coordinate.metric_compatible basisVec5 hg.isOpen_domain (fun _ hy => (hg.lorentzian _ hy).isSymm)
      ht (hg.lorentzian x ht).det_neg.ne k i j
  have hs (i j : Fin 5) : g x i j=g x j i :=
    congr_fun (congr_fun (hg.lorentzian x ht).isSymm j) i
  simp_rw [hcomp]
  unfold A connectionVector5
  simp only [PiLp.neg_apply,WithLp.equiv_symm_apply,Fin.sum_univ_five]
  simp only [hs]
  ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity

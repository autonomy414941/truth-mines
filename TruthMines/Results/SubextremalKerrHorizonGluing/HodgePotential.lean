module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentMaps

/-!
# Canonical inverse potentials for the round spin-two operator
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


variable {s r : ℕ}

def potential (s : ℕ) : SphereH s →L[ℝ] SphereEvenL2H (s+4) :=
  (biharmonicSpin2L2Equiv s).symm.toContinuousLinearMap.comp (compress s)

lemma potential_spec (s : ℕ) (u : SphereH s) :
    biharmonicSpin2L2Equiv s (potential s u) = compress s u :=
  (biharmonicSpin2L2Equiv s).apply_symm_apply _

lemma potential_incl (hr : r ≤ s) (u : SphereH s) :
    sphereEvenL2Incl (s+4) (r+4) (by omega) (potential s u) =
      potential r (sphereIncl s r hr u) := by
  apply (biharmonicSpin2L2Equiv r).injective
  rw [potential_spec]
  have h : biharmonicSpin2L2Equiv r (sphereEvenL2Incl (s+4) (r+4) (by omega)
      (potential s u)) = sphereEvenL2Incl s r hr (biharmonicSpin2L2Equiv s (potential s u)) :=
    Subtype.ext (Subtype.ext (DFunLike.congr_fun (biharmonicSpin2H_comp_incl s r hr)
      (potential s u).1.1))
  rw [h,potential_spec]
  exact (DFunLike.congr_fun (retractEvenL2_evenRetract_comp_sphereIncl s r hr) u).symm

lemma potential_smooth (g : SmoothSphereFn) :
    ∃ f : SmoothSphereFn, SmoothSphereFn.halfTurnLinear f = f ∧
      ∀ s, (potential s (smoothToSphereH s g)).1.1 = smoothToSphereH (s+4) f := by
  let u (k : ℕ) := potential k (smoothToSphereH k g)
  let v (k : ℕ) := sphereIncl (k+4) (k+2) (by omega) (u k).1.1
  have hi (s r : ℕ) (hr : r ≤ s) :
      sphereIncl (s+4) (r+4) (by omega) (u s).1.1 = (u r).1.1 := by
    have he := potential_incl hr (smoothToSphereH s g)
    rw [sphereIncl_smooth] at he
    exact congrArg (fun z => z.1.1) he
  have hc (s r t : ℕ) (hr : r ≤ s) (ht : t ≤ r) :
      (sphereIncl r t ht).comp (sphereIncl s r hr) = sphereIncl s t (ht.trans hr) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    simp
  have hcompat (k : ℕ) : sphereIncl (k+3) (k+2) (by omega) (v (k+1)) = v k := by
    unfold v
    rw [← hi (k+1) k (by omega)]
    simp only [← ContinuousLinearMap.comp_apply, hc]
  obtain ⟨f,hf⟩ := exists_smoothSphereFn_of_sphereHTower v hcompat
  have he (s : ℕ) : (u s).1.1 = smoothToSphereH (s+4) f :=
    (hi (s+2) s (by omega)).symm.trans (hf (s+2))
  exact ⟨f,smoothSphereFn_even_of_evenSubmodule ((he 0) ▸ (u 0).1.2),he⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction

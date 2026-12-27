module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrReferenceFlow

/-!
# Linearity of incident metric variations along rays in the control space
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness Pulse

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Field X} {z : Vec4}

lemma variation_ray (hf : DifferentiableAt ℝ (Function.uncurry f) (0,z)) (w : X) :
    variation (fun t=>f (t•w)) z=fderiv ℝ (Function.uncurry f) (0,z) (w,0) := by
  have h₀ : HasDerivAt (fun t : ℝ=>(t•w,z)) (w,0) 0 := by
    simpa only [one_smul,id] using (((hasDerivAt_id (0:ℝ)).smul_const w).prodMk (hasDerivAt_const 0 z))
  have hf' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (0,z)) ((0:ℝ)•w,z) := by
    simpa only [zero_smul] using hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt (0:ℝ) h₀
  have hL : DifferentiableAt ℝ (fun p : ℝ×Vec4=>(p.1•w,p.2)) (0,z) := by fun_prop
  have hk : DifferentiableAt ℝ (Function.uncurry fun t : ℝ=>f (t•w)) (0,z) := by
    exact hf'.differentiableAt.comp (0,z) hL
  exact (variation_spec hk).unique h

lemma variation_ray_add_smul (hf : DifferentiableAt ℝ (Function.uncurry f) (0,z))
    (u v : X) (t : ℝ) :
    variation (fun x=>f (x•(u+t•v))) z=
    variation (fun x=>f (x•u)) z+t*variation (fun x=>f (x•v)) z := by
  simp only [variation_ray hf]
  let L := fderiv ℝ (Function.uncurry f) (0,z)
  calc L (u+t•v,0)=L ((u,0)+t•(v,0)) := by congr 1; simp
    _=L (u,0)+t*L (v,0) := by rw [map_add,map_smul,smul_eq_mul]

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

def metricOf (J : DoubleNullJetData4) : Fin 3→Vec4→ℝ := triple J.g22 J.g23 J.g33

end TruthMines.SubextremalKerrHorizonGluing.Correction

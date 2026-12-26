module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SpherePointwise

/-!
# Smooth substitutions on the spherical Sobolev scale
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Superposition


variable {I : Type} [Fintype I] {ι : Type*} {l : Filter ι}
    {F : (I → ℝ) → ℝ}

def tangent (F : (I → ℝ) → ℝ) (y : Bool × I → ℝ) :=
  fderiv ℝ F (fun i => y (true,i)) (fun i => y (false,i))

lemma tangent_smooth (hF : ContDiff ℝ smoothOrder F) :
    ContDiff ℝ smoothOrder (tangent F) := by
  have hd := hF.fderiv_right (m := smoothOrder) (by simp [smoothOrder])
  unfold tangent
  apply ContDiff.clm_apply
  · exact hd.comp (by fun_prop)
  · fun_prop

def liftK (j : Fin 3) (u : I → SmoothSphereFn) : Bool × I → SmoothSphereFn :=
  fun p => if p.1 then u p.2 else killL j (u p.2)

lemma kill_compose_chart (hF : ContDiff ℝ smoothOrder F) (u : I → SmoothSphereFn)
    (j : Fin 3) (b : Bool) (p : Pt2) :
    (killL j (compose hF u)).chart b p =
      fderiv ℝ F (values u b p) (fun i => (killL j (u i)).chart b p) := by
  rw [killL_chart, killChart_eq_fderiv]
  change fderiv ℝ (F ∘ values u b) p _ = _
  rw [fderiv_comp p (hF.differentiable (by simp [smoothOrder]) _)
    ((values_smooth u b).differentiable (by simp [smoothOrder]) p)]
  unfold values
  rw [fderiv_pi (φ := fun i => (u i).chart b) (fun i => (u i).differentiable_chart b p)]
  simp only [ContinuousLinearMap.comp_apply, killL_chart, killChart_eq_fderiv]
  rfl

lemma kill_compose (hF : ContDiff ℝ smoothOrder F) (u : I → SmoothSphereFn)
    (j : Fin 3) :
    killL j (compose hF u) = compose (tangent_smooth hF) (liftK j u) := by
  ext b p
  exact kill_compose_chart hF u j b p

/-- At low orders we can afford two extra input derivatives. The chain rule
then reduces everything to uniform convergence at order zero. -/
lemma compose_low [l.NeBot] (r : ℕ) {u : ι → I → SmoothSphereFn}
    (hF : ContDiff ℝ smoothOrder F)
    (h : ∀ i, Converges (r+2) l fun a => u a i) :
    Converges r l fun a => compose hF (u a) := by
  induction r generalizing I with
  | zero => exact compose_zero hF h
  | succ r ih =>
    apply Converges.succ (ih hF fun i => (h i).lower (by omega))
    intro j
    simp only [kill_compose]
    apply ih (tangent_smooth hF)
    rintro ⟨(_|_), i⟩
    · exact (h i).kill j
    · exact (h i).lower (by omega)

variable [DecidableEq I]

def coordinate (F : (I → ℝ) → ℝ) (i : I) (x : I → ℝ) :=
  fderiv ℝ F x (Pi.single i 1)

lemma coordinate_smooth (hF : ContDiff ℝ smoothOrder F) (i : I) :
    ContDiff ℝ smoothOrder (coordinate F i) :=
  (hF.fderiv_right (m := smoothOrder) (by simp [smoothOrder])).clm_apply contDiff_const

lemma differential (F : (I → ℝ) → ℝ) (x v : I → ℝ) :
    fderiv ℝ F x v = ∑ i, coordinate F i x * v i := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : I → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, coordinate, mul_comm]

lemma kill_compose_sum (hF : ContDiff ℝ smoothOrder F) (u : I → SmoothSphereFn)
    (j : Fin 3) :
    killL j (compose hF u) =
      ∑ i, compose (coordinate_smooth hF i) u * killL j (u i) := by
  ext b p
  let eval : SmoothSphereFn →ₗ[ℝ] ℝ :=
    ⟨⟨fun f => f.chart b p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [kill_compose_chart, differential]
  change _ = eval _
  rw [map_sum]
  rfl

/-- Above order three use the algebra estimate to propagate convergence
without losing derivatives. -/
lemma compose_high [l.NeBot] (s : ℕ) (hs : 3 ≤ s)
    {u : ι → I → SmoothSphereFn} (hF : ContDiff ℝ smoothOrder F)
    (h : ∀ i, Converges (max 5 s) l fun a => u a i) :
    Converges s l fun a => compose hF (u a) := by
  induction s, hs using Nat.le_induction generalizing F with
  | base => exact compose_low 3 hF h
  | succ r hr ih =>
    have hs' : ∀ i, Converges (max 5 r) l fun a => u a i :=
      fun i => (h i).lower (by omega)
    apply Converges.succ (ih hF hs')
    intro j
    simp only [kill_compose_sum]
    exact Converges.sum fun i => (ih (coordinate_smooth hF i) hs').mul
      (((h i).lower (show r + 1 ≤ max 5 (r+1) by omega)).kill j) hr

end TruthMines.SubextremalKerrHorizonGluing.Superposition

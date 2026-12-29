module
public import TruthMines.Results.MyersPerryRigidity.TubeMotions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The velocities of complete central actions are a vector space. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {D : Tube} {F G X Y : VecField5} {Φ Ψ : ℝ → VecField5} {x : Vec5}

theorem generates.natural (h : generates D X Φ) (hg : Motion D G) (hx : x ∈ D.region) :
    fderiv ℝ G x (X x) = X (G x) := by
  have hd := h.1.ode x hx 0
  rw [h.1.initial x hx] at hd
  have dg : HasFDerivAt G (fderiv ℝ G x) (Φ 0 x) := by
    rw [h.1.initial _ hx]; exact (hg.diff hx).hasFDerivAt
  have hd' := dg.comp_hasDerivAt 0 hd
  have he : G ∘ (fun s => Φ s x) = fun s => Φ s (G x) :=
    funext fun s => ((h.2 s).all _ hg _ hx).symm
  rw [he] at hd'
  have hv := h.1.ode (G x) (hg.maps hx) 0
  rw [h.1.initial _ (hg.maps hx)] at hv
  exact hd'.unique hv

theorem generates.scale (h : generates D X Φ) (c : ℝ) :
    generates D (c • X) (fun t => Φ (t*c)) := by
  refine ⟨⟨D.open_region,h.1.smooth.const_smul c,fun _ => h.1.maps _,
    fun y hy => by rw [zero_mul,h.1.initial y hy],?_⟩,fun _ => h.2 _⟩
  intro y hy t
  have ht : HasDerivAt (fun s => s*c) c t := by
    simpa using (hasDerivAt_id' t).mul_const c
  exact (h.1.ode _ hy (t*c)).scomp t ht

private theorem product_rate (h : generates D X Φ) {y : ℝ → Vec5} {v : Vec5} {t : ℝ}
    (hy : HasDerivAt y v t) (hi : y t ∈ D.region) :
    HasDerivAt (fun s => Φ s (y s))
      (X (Φ t (y t)) + fderiv ℝ (Φ t) (y t) v) t := by
  let A := fun p : ℝ × Vec5 => Φ p.1 p.2
  have ho : IsOpen ((univ : Set ℝ) ×ˢ D.region) := isOpen_univ.prod D.open_region
  have ha : HasFDerivAt A (fderiv ℝ A (t,y t)) (t,y t) :=
    ((h.1.joint.contDiffAt (ho.mem_nhds ⟨mem_univ _,hi⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have he : fderiv ℝ A (t,y t) (1,0) = X (Φ t (y t)) :=
    by
      have hs := ha.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (y t)))
      exact hs.unique (h.1.ode _ hi t)
  have hd := (h.2 t).toMotion.diff hi
  have hw : fderiv ℝ A (t,y t) (0,v) = fderiv ℝ (Φ t) (y t) v :=
    DFunLike.congr_fun ((ha.comp (y t) ((hasFDerivAt_const t (y t)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (y t)))).unique hd.hasFDerivAt) v
  have h₁ := ha.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hy)
  apply h₁.congr_deriv
  change fderiv ℝ A (t,y t) (1,v) = _
  rw [← he,← hw,← map_add]
  simp

theorem generates.add (hf : generates D X Φ) (hg : generates D Y Ψ) :
    generates D (X+Y) (fun t => Φ t ∘ Ψ t) := by
  refine ⟨⟨D.open_region,hf.1.smooth.add hg.1.smooth,
    fun t => (hf.1.maps t).comp (hg.1.maps t),?_,?_⟩,fun t => (hf.2 t).comp (hg.2 t)⟩
  · intro y hy
    simp only [Function.comp_apply,hg.1.initial y hy,hf.1.initial y hy]
  · intro y hy t
    have hk := product_rate hf (hg.1.ode _ hy t) (hg.1.maps t hy)
    rw [hg.natural (hf.2 t).toMotion (hg.1.maps t hy)] at hk
    exact hk

theorem direction.add (hf : direction D X) (hg : direction D Y) : direction D (X+Y) := by
  obtain ⟨Φ,hΦ⟩ := hf
  obtain ⟨Ψ,hΨ⟩ := hg
  exact ⟨_,hΦ.add hΨ⟩

theorem direction.scale (hf : direction D X) (c : ℝ) : direction D (c • X) := by
  obtain ⟨Φ,hΦ⟩ := hf
  exact ⟨_,hΦ.scale c⟩

end Returns

end TruthMines.Results.MyersPerryRigidity

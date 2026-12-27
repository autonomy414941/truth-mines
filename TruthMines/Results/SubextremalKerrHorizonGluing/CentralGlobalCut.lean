module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralExactControl

/-!
# Compatible global representatives of the optical cut data

The scalar central lapse can be represented on the whole sphere even
when the incoming estimates were established only on the overlapping
open disks. The existing bounded linear partition-of-unity joining
map preserves agreement on both disks.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

theorem globalCutData (C : Bool→Data X) (hC : ∀ b,CutRep b s (C b))
    (hc : ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→1/4<normSq2 p→
      C (!b) x (stereoTransition2 p)=C b x p) :
    ∃ D : Bool→Data X,(∀ b,CutRep b s (D b)) ∧
      (∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→D b x p=C b x p) ∧
      ∀ x b p,normSq2 p≠0→D (!b) x (stereoTransition2 p)=D b x p := by
  choose U hU he using hC
  let V (x : X) := Disk.join (s+5) (fun b=>U b x)
  have hV : ContDiff ℝ ∞ V :=
    (Disk.join (s+5)).contDiff.comp (contDiff_pi.mpr hU)
  let D (b : Bool) (x : X) (p : Pt2) := eval (by omega) b p (V x)
  refine ⟨D,fun b=>⟨V,hV,Eventually.of_forall fun _ _ _=>rfl⟩,?_,?_⟩
  · filter_upwards [eventually_all.mpr he,hc] with x hx hcomp b p hp
    exact Disk.eval_join (by omega) (fun c=>U c x) (f:=fun c p=>C c x p) (fun c p hp=>hx c p hp)
      (fun p h₁ h₂=>by simpa using hcomp true p h₂ h₁) b p hp
  · intro x b p hp
    exact Disk.eval_switch (by omega) b (V x) hp

end TruthMines.SubextremalKerrHorizonGluing.Collar

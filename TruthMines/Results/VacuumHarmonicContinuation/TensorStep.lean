module

public import TruthMines.Results.VacuumHarmonicContinuation.TwistRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covariant differentiation of a moving tensor array -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

/-- The components already refer to the adapted tetrad. -/
def Step (g : Sym2Field4) (p : V) (d : Idx) {r : ℕ} (A : Field r) (B : Arr r) :=
  ∀ I, Rate g p d (fun q => A q I) (B I + slots (gamma g p d) (A p) I)

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

variable {A H : Field r} {B K : Arr r}

theorem step_components (h : Region g U) (hp : p ∈ U) (d : Idx)
    (ha : ∀ I, ContDiffOn ℝ ∞ (fun q => A q I) U) :
    Step g p d (components g A) (row (components g (covDerivGen4 g A) p) d) :=
  fun I => ⟨((smooth_view h.axes ha I).contDiffAt (h.domain.mem_nhds hp)).of_le
    (by simp),h.rate hp A (fun J => h.diff hp (ha J)) d I⟩

theorem Step.unique (ha : Step g p d A B) (hh : Step g p d H K)
    (e : A =ᶠ[𝓝 p] H) : B = K := by
  have e₀ := e.eq_of_nhds
  have he (I : Fin r → Idx) :
      derivAlong g p d (fun q => A q I) = derivAlong g p d (fun q => H q I) := by
    have e' : (fun q => A q I) =ᶠ[𝓝 p] (fun q => H q I) :=
      e.mono fun q h => congrFun h I
    unfold derivAlong pderivE4
    rw [e'.fderiv_eq]
  funext I
  have hf := he I
  rw [(ha I).rate,(hh I).rate,e₀] at hf
  exact add_right_cancel hf

theorem Step.add (ha : Step g p d A B) (hh : Step g p d H K) :
    Step g p d (fun q => A q + H q) (B+K) := by
  intro I
  refine ((ha I).add (hh I)).congr ?_
  rw [slots_add,Pi.add_apply]
  ring

theorem Step.sub (ha : Step g p d A B) (hh : Step g p d H K) :
    Step g p d (fun q => A q - H q) (B-K) := by
  intro I
  refine ((ha I).sub (hh I)).congr ?_
  rw [slots_sub,Pi.sub_apply]
  ring

theorem Step.zero (g : Sym2Field4) (p : V) (d : Idx) (r : ℕ) :
    Step g p d (fun _ => (0 : Arr r)) 0 := by
  intro I
  exact (Rate.const g p d 0).congr (by simp [slots])

def rotateHead (G : Axes) (A : Arr (r+1)) (i : Idx) : Arr r :=
  fun I => ∑ j, G i j * row A j I

theorem Step.cut {A : Field (r+1)} {B : Arr (r+1)} (ha : Step g p d A B) (i : Idx) :
    Step g p d (fun q => row (A q) i) (row B i + rotateHead (gamma g p d) (A p) i) := by
  intro I
  refine (ha (Fin.cons i I)).congr ?_
  rw [slots_cons,Pi.add_apply]
  unfold rotateHead row
  ring

theorem Step.act {W : Field 4} {X : Arr 4} (hw : Step g p d W X) (ha : Step g p d A B)
    (hs : skew (gamma g p d)) :
    Step g p d (fun q => twist (W q) (A q)) (twist X (A p) + twist (W p) B) := by
  let G := gamma g p d
  let DX := X + slots G (W p)
  let DA := B + slots G (A p)
  have h₁ (i j k l : Idx) : Rate g p d (fun q => bend (entries (W q)) i j k l)
      (bend (entries DX) i j k l) :=
    (hw ![l,k,i,j]).scale (-sign l)
  have h₂ (i j : Idx) (I : Fin r → Idx) :
      Rate g p d (fun q => slots (bend (entries (W q)) i j) (A q) I)
        (slots (bend (entries DX) i j) (A p) I + slots (bend (entries (W p)) i j) DA I) := by
    unfold slots
    simp only [← Finset.sum_add_distrib]
    exact Rate.sum fun k => Rate.sum fun l => (h₁ i j (I k) l).mul (ha (Function.update I k l))
  intro M
  refine (h₂ (M 0) (M 1) (Fin.tail (Fin.tail M))).congr ?_
  change twist DX (A p) M + twist (W p) DA M =
    (twist X (A p) M + twist (W p) B M) + slots G (twist (W p) (A p)) M
  have h₃ : bend (entries DX) (M 0) (M 1) =
      bend (entries X) (M 0) (M 1) + bend (entries (slots G (W p))) (M 0) (M 1) := by
    funext i j
    simp [DX,bend,entries,mul_add]
  have hG : skew G := hs
  rw [← twist_natural hG]
  simp only [twist,h₃,slots_first,DA,slots_add]
  ring

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

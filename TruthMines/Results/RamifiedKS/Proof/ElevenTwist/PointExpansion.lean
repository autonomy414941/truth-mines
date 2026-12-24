module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Laurent
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SurfaceInverse

/-!
# Lifting a continuous multilinear form to a function algebra

Expansion in the two coordinate vectors keeps each coefficient
in the same algebra of functions on the compact overlap.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {K : Type} [TopologicalSpace K] [CompactSpace K] {W : Subalgebra ℂ C(K,ℂ)}

def ev (W : Subalgebra ℂ C(K,ℂ)) (k : K) : W →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ k).comp W.toSubmodule.subtypeL

def point (k : K) (x : W × W) : ℂ × ℂ := (ev W k x.1,ev W k x.2)

theorem point_bound (k : K) (x : W × W) : ‖point k x‖ ≤ ‖x‖ :=
  max_le_max (x.1.val.norm_coe_le_norm k) (x.2.val.norm_coe_le_norm k)

theorem point_update {n : ℕ} [DecidableEq (Fin n)] (k : K) (x : Fin n → W × W) (i : Fin n) (y : W × W) :
    (fun j => point k (Function.update x i y j)) =
    Function.update (fun j => point k (x j)) i (point k y) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

variable {n : ℕ}
abbrev PolyMap (n : ℕ) := ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ

theorem expansion_step (F : PolyMap n) (k : K) (x : Fin n → W × W) (i : Fin n) :
    F (fun j => point k (x j)) =
    ev W k (x i).1 * F (fun j => point k (Function.update x i (1,0) j)) +
    ev W k (x i).2 * F (fun j => point k (Function.update x i (0,1) j)) := by
  let g := fun j => point k (x j)
  have hi : g i = ev W k (x i).1 • point k ((1,0) : W × W) +
      ev W k (x i).2 • point k ((0,1) : W × W) := by
    change (ev W k (x i).1,ev W k (x i).2) =
      ev W k (x i).1 • ((1,0) : ℂ × ℂ) + ev W k (x i).2 • ((0,1) : ℂ × ℂ)
    simp
  rw [point_update,point_update]
  conv_lhs =>
    change F g
    rw [← Function.update_eq_self i g,hi,F.map_update_add,F.map_update_smul,F.map_update_smul]
  rfl

theorem polynomial_lift_aux (F : PolyMap n) (s : Finset (Fin n))
    (x : Fin n → W × W) (h : ∀ i ∉ s, ∃ v, ∀ k, point k (x i) = v) :
    ∃ y : W, ∀ k, ev W k y = F (fun i => point k (x i)) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    choose v hv using fun i => h i (Finset.notMem_empty _)
    refine ⟨algebraMap ℂ W (F v),fun k => ?_⟩
    rw [show (fun i => point k (x i)) = v from funext fun i => hv i k]
    rfl
  | @insert i s hi ih =>
    have e (a : W × W) (v : ℂ × ℂ) (ha : ∀ k, point k a = v) :
        ∃ y : W, ∀ k, ev W k y = F (fun j => point k (Function.update x i a j)) := by
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst j
        exact ⟨v,by simpa using ha⟩
      · simpa [hji] using h j (by simp [hj,hji])
    obtain ⟨p,hp⟩ := e (1,0) (1,0) (fun _ => rfl)
    obtain ⟨q,hq⟩ := e (0,1) (0,1) (fun _ => rfl)
    refine ⟨(x i).1*p + (x i).2*q,fun k => ?_⟩
    change ev W k (x i).1 * ev W k p + ev W k (x i).2 * ev W k q = _
    rw [hp,hq]
    exact (expansion_step F k x i).symm

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist

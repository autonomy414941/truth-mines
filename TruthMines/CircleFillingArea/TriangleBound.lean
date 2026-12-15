module

public import TruthMines.CircleFillingArea.Mesh
public import TruthMines.CircleFillingArea.Gluing
import Mathlib.Tactic.Linarith

/-!
# Reduction to finite integral triangle chains

Testing against all antisymmetric functions prescribes the signed multiplicity
of every individual edge. No continuity or boundedness of these tests is needed.
Each triangle enters once. Repetitions and arbitrary changes of topology are
allowed.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TruthMines.CircleFillingArea

open Grid

variable {ι : Type*} {S : Set (ι → ℝ)} {γ : ℝ → ι → ℝ} {k : ℕ} {B : ℝ}

/-- The lower bound for all integral triangle fillings of the sampled polygon. -/
def TriangleBound (S : Set (ι → ℝ)) (γ : ℝ → ι → ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∀ (N : ℕ) (T : Fin N → Triangle (ι → ℝ)), (∀ i, (T i).In S) →
    (∀ W : (ι → ℝ) → (ι → ℝ) → ℝ, (∀ x y, W x y = -W y x) →
      ∑ i, (T i).boundary W = action W γ k) →
    B ≤ ∑ i, (T i).cost

lemma TriangleBound.apply (H : TriangleBound S γ k B)
    {I : Type*} [Fintype I] (T : I → Triangle (ι → ℝ)) (hT : ∀ i, (T i).In S)
    (hboundary : ∀ W : (ι → ℝ) → (ι → ℝ) → ℝ, (∀ x y, W x y = -W y x) →
      ∑ i, (T i).boundary W = action W γ k) :
    B ≤ ∑ i, (T i).cost := by
  let e := (Fintype.equivFin I).symm
  rw [← Equiv.sum_comp e (fun i ↦ (T i).cost)]
  refine H _ (T ∘ e) (fun i ↦ hT _) fun W hW ↦ ?_
  exact (Equiv.sum_comp e (fun i ↦ (T i).boundary W)).trans (hboundary W hW)

private lemma sum_cells {m : ℕ} (f : ℕ → ℕ → Bool → ℝ) :
    (∑ p : Fin m × Fin m × Bool, f p.1 p.2.1 p.2.2) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ b : Bool, f i j b := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range
    (fun i ↦ ∑ p : Fin m × Bool, f i p.1 p.2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun j ↦ ∑ b : Bool, f i j b)]

variable {X J : Type*} [PseudoMetricSpace X] [Fintype J] [Fintype ι]

theorem Spans.bound_of_triangles {P : J → Patch X} {c : ℝ → X} (hP : Spans P c)
    {F : X → ι → ℝ} (hF : LipschitzWith 1 F) (hS : ∀ y, F y ∈ S)
    (hγ : EqOn (F ∘ c) γ (Icc 0 1)) (hk : 0 < k)
    (H : ∀ n : ℕ, 0 < n → TriangleBound S γ (k * n) B) :
    B ≤ ∑ j, (P j).area := by
  obtain ⟨m, hm, h⟩ := hP.uniform_boundaryAction
  choose e he hc using fun j ↦ (P j).mesh_bound hF
  have ht : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id
  have hl : Tendsto (fun n ↦ ∑ j, ((P j).area + e j (k * n))) atTop (𝓝 (∑ j, (P j).area)) := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    simpa only [add_zero, Function.comp_def] using ((he j).comp ht).const_add (P j).area
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with n hn
  let d := k * n
  have hd : 0 < d := Nat.mul_pos hk hn
  let f (j : J) := F ∘ (P j).map
  let T (p : J × Fin d × Fin d × Bool) := mesh (f p.1) d p.2.1 p.2.2.1 p.2.2.2
  have hT (p) : (T p).In S := mesh_in (f := f p.1) (fun _ ↦ hS _) _ _ _ _
  refine le_trans ((H (m * n) (Nat.mul_pos hm hn)).apply T hT ?_) ?_
  · intro W hW
    rw [Fintype.sum_prod_type, mul_left_comm, ← action_congr W (m * d) hγ,
      show action W (F ∘ c) (m * d) = action (fun x y ↦ W (F x) (F y)) c (m * d) from rfl,
      ← h d hd _ (fun x y ↦ hW (F x) (F y))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (sum_cells (fun i l b ↦ (mesh (f j) d i l b).boundary W)).trans
      (sum_mesh_boundary hW (f j) hd)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (sum_cells (fun i l b ↦ (mesh (f j) d i l b).cost)).le.trans (hc j d hd)

end TruthMines.CircleFillingArea

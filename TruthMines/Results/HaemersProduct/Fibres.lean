module

public import TruthMines.Results.HaemersProduct.Expansion
import Mathlib.Tactic.Linarith

/-! The intermediate space S consists of the G-neighbor columns.
Along H-edges it lies in the opposite row kernel, giving two successive
incidence problems in the same ambient space. -/

@[expose] public noncomputable section

open scoped Classical
open Module Submodule Finset Matrix
namespace TruthMines.Results.HaemersProduct
open TruthMines.Core.Combinatorics TruthMines.Core.Combinatorics.FractionalHaemers

variable {V W D N : Type} {K : Type*} [Field K]
  {G : SimpleGraph V} {H : SimpleGraph W} [Fintype D] [Fintype N]
  [DecidableEq D] [DecidableEq N]

def columns (P : Rep G K D N) (v : V) := LinearMap.range (toLin' (P.X v))

def nullspace (P : Rep G K D N) (v : V) := LinearMap.ker (toLin' (P.Y v))

theorem diagonal (P : Rep G K D N) (v : V) :
    finrank K (columns P v) = Fintype.card D ∧
    Fintype.card D + finrank K (nullspace P v) = Fintype.card N ∧
    Disjoint (columns P v) (nullspace P v) := by
  have inv : Function.LeftInverse (toLin' (P.Y v)) (toLin' (P.X v)) := by
    intro x
    rw [← LinearMap.comp_apply, ← toLin'_mul, P.self, toLin'_one, LinearMap.id_apply]
  refine ⟨(LinearMap.finrank_range_of_inj inv.injective).trans (finrank_pi K), ?_, ?_⟩
  · have eq := LinearMap.finrank_range_add_finrank_ker (toLin' (P.Y v))
    rwa [LinearMap.range_eq_top.mpr inv.surjective, finrank_top, finrank_pi, finrank_pi] at eq
  · refine disjoint_def.mpr ?_
    rintro _ ⟨x, rfl⟩ hy
    change toLin' (P.Y v) (toLin' (P.X v) x) = 0 at hy
    rw [inv x] at hy
    rw [hy, map_zero]

theorem edge_le (P : Rep G K D N) {u v : V} (h : G.Adj u v) :
    columns P v ≤ nullspace P u := by
  apply LinearMap.range_le_ker_iff.mpr
  rw [← toLin'_mul, P.edge h, map_zero]

def middle (P : Rep (categorical G H) K D N) (u : V) (w : W) : Submodule K (N → K) :=
  ⨆ v, ⨆ _ : G.Adj u v, columns P (v,w)

omit [DecidableEq N] in
theorem first_edge (P : Rep (categorical G H) K D N) {u v : V} (h : G.Adj u v) (w : W) :
    columns P (v,w) ≤ middle P u w :=
  le_iSup_of_le v (le_iSup_of_le h le_rfl)

theorem second_edge (P : Rep (categorical G H) K D N) (u : V) {w z : W} (h : H.Adj w z) :
    middle P u z ≤ nullspace P (u,w) :=
  iSup_le fun _ => iSup_le fun e => edge_le P ⟨e, h⟩

/-- At each cell the two intersections in S are disjoint, so the two
demands in the expansion inequalities sum to at least the original demand. -/
theorem cell (P : Rep G K D N) (v : V) (S : Submodule K (N → K))
    {t : ℝ} (ht : 2 ≤ t) :
    t * Fintype.card D - Fintype.card N ≤
      excess t (columns P v) S + excess t S (nullspace P v) := by
  obtain ⟨hx, hn, hd⟩ := diagonal P v
  have hs : finrank K ↥(columns P v ⊓ S) + finrank K ↥(S ⊓ nullspace P v) ≤ finrank K S := by
    rw [← finrank_sup_add_finrank_inf_eq,
      (hd.mono inf_le_left inf_le_right).eq_bot, finrank_bot, add_zero]
    exact finrank_mono (sup_le inf_le_right inf_le_left)
  have he := mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (show (finrank K ↥(columns P v ⊓ S) : ℝ) +
      finrank K ↥(S ⊓ nullspace P v) ≤ finrank K S by exact_mod_cast hs))
  have hnr : (Fintype.card D : ℝ) + finrank K (nullspace P v) = Fintype.card N := by
    exact_mod_cast hn
  unfold excess
  rw [hx]
  linarith

end TruthMines.Results.HaemersProduct

module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting displacements in boxes of period indices

Each fixed displacement occurs asymptotically once per base point, and its
multiplicity never exceeds the number of period cells in the box.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Pointwise

namespace SpherePackingArc

abbrev Indices (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

def cube (d k : ℕ) : Finset (Indices d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) k

lemma mem_cube {k : ℕ} {v : Indices d} : v ∈ cube d k ↔ ∀ i, 0 ≤ v i ∧ v i ≤ k := by
  simp [cube, Fintype.mem_piFinset]

lemma card_cube (d k : ℕ) : (cube d k).card = (k + 1)^d := by
  simp [cube, Fintype.card_piFinset, Int.card_Icc]

lemma cube_pos (d k : ℕ) : 0 < ((cube d k).card : ℝ) := by rw [card_cube]; positivity

def displacementPairs (k : ℕ) (g : Indices d) : Finset (Indices d × Indices d) :=
  ((cube d k) ×ˢ (cube d k)).filter fun a => a.1 - a.2 = g

def fraction (k : ℕ) (g : Indices d) : ℝ :=
  ((displacementPairs k g).card : ℝ) / (cube d k).card

lemma fraction_nonneg (k : ℕ) (g : Indices d) : 0 ≤ fraction k g := by
  unfold fraction
  positivity

lemma fraction_le (k : ℕ) (g : Indices d) : fraction k g ≤ 1 := by
  apply (div_le_iff₀ (cube_pos d k)).mpr
  rw [one_mul, Nat.cast_le]
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro a ha
    exact (mem_product.mp (mem_filter.mp ha).1).1
  · rintro ⟨u,v⟩ h ⟨u',v'⟩ h' he
    change u = u' at he
    subst u'
    have ha := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    exact Prod.ext rfl (sub_right_injective ha)

private lemma card_lower (g : Indices d) (L : ℕ) (hg : ∀ i, |g i| ≤ L)
    (k : ℕ) (hk : 2*L ≤ k) : (cube d (k-2*L)).card ≤ (displacementPairs k g).card := by
  let shift (t : Indices d) : Indices d := fun i => t i + L
  apply Finset.card_le_card_of_injOn (fun t => (shift t, shift t - g))
  · intro t ht
    rw [Finset.mem_coe, displacementPairs, mem_filter, mem_product, mem_cube, mem_cube]
    simp only [shift, Pi.sub_apply, sub_sub_cancel, and_true]
    constructor <;> intro i <;> have hi := mem_cube.mp ht i <;>
      have hj := abs_le.mp (hg i) <;> omega
  · intro a _ b _ he
    funext i
    exact add_right_cancel (congrFun (congrArg Prod.fst he) i)

lemma fraction_tendsto (g : Indices d) :
    Tendsto (fun k => fraction k g) atTop (𝓝 1) := by
  obtain ⟨L,hL⟩ : ∃ L : ℕ, ∀ i, |g i| ≤ L := by
    have H : ∀ᶠ k : ℕ in atTop, ∀ i, |g i| ≤ k :=
      eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    exact H.exists
  have ht : Tendsto (fun k : ℕ => (1 - (2*L : ℝ)/(k+1))^d) atTop (𝓝 1) := by
    have H : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using ((H.const_div_atTop (2*L : ℝ)).const_sub 1).pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun k => fraction_le k g)
  filter_upwards [eventually_ge_atTop (2*L)] with k hk
  have hb := card_lower g L hL k hk
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (cube_pos d k).le)
  rw [card_cube, card_cube, Nat.cast_pow, Nat.cast_pow, ← div_pow, Nat.cast_add,
    Nat.cast_sub hk]
  push_cast
  exact le_of_eq (congrArg (fun z : ℝ => z^d) (by field_simp; ring))

end SpherePackingArc

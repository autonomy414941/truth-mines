module

public import TruthMines.Results.LocalCarving.Orbit

@[expose] public section

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V L C B : Type} [Fintype L]

/-- Two slots whose directed labels are reversed. -/
def Opposite (s : L → V → V) (τ : V → C) (i : L) (u v : V) : Prop :=
  τ (s i u) = τ v ∧ τ (s i v) = τ u

/-- Assign representatives to a set A in one ball with a reserve of at
least one step of the initial colour record. -/
def Fits (s : L → V → V) (χ : V → B) (k : ℕ) (r : V) (A : Finset V) (f : V → V) : Prop :=
  ∀ u ∈ A, f u ∈ ball s #A r ∧ Agree s χ (k+1-#A) u (f u)

variable {s : L → V → V} {χ : V → B} {τ : V → C} {k : ℕ}

private theorem grow (hτ : ∀ u v, τ u = τ v → Agree s χ k u v)
    {r u v : V} {i : L} {A : Finset V} {f : V → V} (hf : Fits s χ k r A f)
    (hu : u ∈ A) (hv : v ∉ A) (hk : #A < k) (h : Opposite s τ i u v) :
    ∃ f', Fits s χ k r (insert v A) f' := by
  refine ⟨fun x => if x = v then s i (f u) else f x, ?_⟩
  intro x hx
  rw [card_insert_of_notMem hv]
  by_cases he : x = v
  · subst x
    simp only [ite_true]
    refine ⟨step s (hf u hu).1 i, ?_⟩
    have ha := (hf u hu).2
    let m := k+1-(#A+1)
    have hme : k+1-#A = m+1 := by dsimp [m]; omega
    rw [hme] at ha
    exact agree_via (agree_le (by dsimp [m]; omega : m ≤ k) (hτ _ _ h.1)) (ha.2 i)
  · simp only [he, ite_false]
    obtain ⟨h1, h2⟩ := hf x ((mem_insert.mp hx).resolve_left he)
    exact ⟨stay _ h1, agree_le (by omega) h2⟩

private theorem realize (hχ : Separate s (k+1) χ)
    (hτ : ∀ u v, τ u = τ v → Agree s χ k u v)
    {r u v : V} {i : L} {A : Finset V} {f : V → V} (hf : Fits s χ k r A f)
    (hA : #A ≤ k) (hu : u ∈ A) (hv : v ∈ A) (h : Opposite s τ i u v) :
    s i (f u) = f v := by
  obtain ⟨h₁,h₂⟩ := hf u hu
  obtain ⟨h₃,h₄⟩ := hf v hv
  have hL : Agree s χ 1 u (f u) := agree_le (by omega) h₂
  have hR : Agree s χ 0 v (f v) := agree_le (by omega) h₄
  have hm : Agree s χ 0 (s i u) v := agree_le (Nat.zero_le _) (hτ _ _ h.1)
  have hl : χ (s i u) = χ (s i (f u)) := hL.2 i
  apply hχ r _ _ (enlarge s (by omega) r (step s h₁ i)) (enlarge s (by omega) r h₃)
  exact hl.symm.trans ((show χ (s i u) = χ v from hm).trans hR)

/-- A maximal partial assignment from one root is closed under every
possible opposite pair, even if there are multiple ways to cancel. -/
private theorem piece (hχ : Separate s (k+1) χ)
    (hτ : ∀ u v, τ u = τ v → Agree s χ k u v)
    (U : Finset V) (hk : #U ≤ k) (hU : U.Nonempty) :
    ∃ A ⊆ U, A.Nonempty ∧ (∀ i u v, u ∈ A → v ∈ U → Opposite s τ i u v → v ∈ A) ∧
      ∃ f : V → V, ∀ i u v, u ∈ A → v ∈ A → Opposite s τ i u v → s i (f u) = f v := by
  obtain ⟨r, hr⟩ := hU
  let S := U.powerset.filter fun A => ∃ f, Fits s χ k r A f
  have hs : {r} ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr), id, ?_⟩
    intro u hu
    have he : u = r := mem_singleton.mp hu
    subst u
    exact ⟨at_start _ _ _, agree_self _ _ _ _⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image S Finset.card ⟨_, hs⟩
  obtain ⟨hsub,f,hf⟩ := mem_filter.mp hA
  have hAU := mem_powerset.mp hsub
  have hAk := (card_le_card hAU).trans hk
  refine ⟨A, hAU, card_pos.mp (lt_of_lt_of_le (by simp) (hmax _ hs)), ?_,
    f, fun i u v hu hv h => realize hχ hτ hf hAk hu hv h⟩
  intro i u v hu hv h
  by_contra hv'
  have hu' : insert v A ⊆ U := insert_subset hv hAU
  have ht := (card_le_card hu').trans hk
  rw [card_insert_of_notMem hv'] at ht
  have hm := hmax (insert v A) (mem_filter.mpr
    ⟨mem_powerset.mpr hu', grow hτ hf hu hv' ht h⟩)
  rw [card_insert_of_notMem hv'] at hm
  omega

theorem representatives (hχ : Separate s (k+1) χ)
    (hτ : ∀ u v, τ u = τ v → Agree s χ k u v)
    (U : Finset V) (hk : #U ≤ k) :
    ∃ f : V → V, ∀ i u v, u ∈ U → v ∈ U → Opposite s τ i u v → s i (f u) = f v := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases eq_empty_or_nonempty U with rfl | h
    · exact ⟨id, fun _ _ _ h => False.elim (notMem_empty _ h)⟩
    obtain ⟨A,hA,ha,hcl,f,hf⟩ := piece hχ hτ U hk h
    obtain ⟨g,hg⟩ := ih (U \ A) (sdiff_ssubset hA ha) ((card_le_card sdiff_subset).trans hk)
    refine ⟨fun x => if x ∈ A then f x else g x, ?_⟩
    intro i u v hu hv h
    by_cases hx : u ∈ A
    · have hy := hcl i u v hx hv h
      simp only [hx, hy, ite_true]
      exact hf i u v hx hy h
    · have hy : v ∉ A := fun hy => hx (hcl i v u hy hu ⟨h.2, h.1⟩)
      simp only [hx, hy, ite_false]
      exact hg i u v (mem_sdiff.mpr ⟨hu, hx⟩) (mem_sdiff.mpr ⟨hv, hy⟩) h

end TruthMines.Results.LocalCarving

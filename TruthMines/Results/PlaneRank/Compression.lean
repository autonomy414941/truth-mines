module

public import TruthMines.Results.PlaneRank.Perturb

/-!
# Compressing two terminals of a trilinear form

If the slice space has dimension at least m² and no nonzero slice has
rank ≤ 2m, then over an infinite field a restriction to two lists of
length m exhibits all m² independent outputs. We maintain surjectivity
on an arbitrary set of cells and add the remaining cells one at a time.
-/

@[expose] public section

open Module Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.PlaneRank

variable {K V Y I W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
  (T : Y →ₗ[K] V →ₗ[K] V →ₗ[K] K)

private def grid (s : Finset (I × I)) (a b : I → V) : Y →ₗ[K] (s → K) :=
  LinearMap.pi fun e => (T.flip (a e.val.1)).flip (b e.val.2)

private theorem grid_apply (s : Finset (I × I)) (a b : I → V) (w : Y) (e : s) :
    grid T s a b w e = T w (a e.val.1) (b e.val.2) := rfl

private theorem add_cell (s : Finset (I × I)) (c : I × I)
    (a b : I → V) (hs : Function.Surjective (grid T s a b))
    (w : Y) (hw : grid T s a b w = 0) (hc : T w (a c.1) (b c.2) ≠ 0) :
    Function.Surjective (grid T (insert c s) a b) := by
  intro f
  obtain ⟨y,hy⟩ := hs (fun i => f ⟨i.val, mem_insert_of_mem i.property⟩)
  let t := (f ⟨c,mem_insert_self _ _⟩ - T y (a c.1) (b c.2)) / T w (a c.1) (b c.2)
  refine ⟨y + t • w, ?_⟩
  ext ⟨e,he⟩
  simp only [grid_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rcases mem_insert.mp he with heq | hm
  · subst e
    unfold t
    rw [div_mul_cancel₀ _ hc]
    abel
  · have hh : T y (a e.1) (b e.2) = f ⟨e,he⟩ := congrFun hy ⟨e,hm⟩
    have hz : T w (a e.1) (b e.2) = 0 := congrFun hw ⟨e,hm⟩
    rw [hh, hz, mul_zero, add_zero]

variable [Infinite K] [FiniteDimensional K V] [FiniteDimensional K Y] [Fintype I]

private theorem grid_surjective (g : Y →ₗ[K] W)
    (hg : Fintype.card I ^ 2 ≤ finrank K g.range)
    (hr : ∀ w, g w ≠ 0 → 2 * Fintype.card I < finrank K (T w).range)
    (s : Finset (I × I)) :
    ∃ a b : I → V, Function.Surjective (grid T s a b) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,0,fun _ => ⟨0,?_⟩⟩
    ext e
    exact False.elim (notMem_empty e.val e.property)
  | @insert c s hn ih =>
    obtain ⟨a,b,hab⟩ := ih
    have hs : finrank K (s → K) < finrank K g.range := by
      have hh := (insert c s).card_le_univ
      rw [card_insert_of_notMem hn, Fintype.card_prod, ← sq] at hh
      rw [finrank_pi, Fintype.card_coe]
      exact lt_of_lt_of_le hh hg
    obtain ⟨w, hw, hwg⟩ := escape (grid T s a b) g hs
    by_cases hwc : T w (a c.1) (b c.2) = 0
    swap
    · exact ⟨a,b,add_cell T s c a b hab w hw hwc⟩
    obtain ⟨d,e,hd,he,hde⟩ := transverse (T w) (hr w hwg) a b
    -- Change just the designated row and column, up to common scalings.
    let u : I → V := fun i => if i = c.1 then d else 0
    let v : I → V := fun j => if j = c.2 then e else 0
    obtain ⟨t,ht⟩ := perturb (grid T s a b) (grid T s u b) hab
    let a' := fun i => t • a i + u i
    have ht' : Function.Surjective (grid T s a' b) := by
      have hh : grid T s a' b = t • grid T s a b + grid T s u b := by
        ext y i
        simp [grid_apply, a']
      rwa [hh]
    obtain ⟨q,hq⟩ := perturb (grid T s a' b) (grid T s a' v) ht'
    let b' := fun j => q • b j + v j
    have hq' : Function.Surjective (grid T s a' b') := by
      have hh : grid T s a' b' = q • grid T s a' b + grid T s a' v := by
        ext y i
        simp [grid_apply, b']
      rwa [hh]
    have hval (i j : I) : T w (a' i) (b' j) =
        t * (q * T w (a i) (b j)) + T w (u i) (v j) := by
      have hu : T w (u i) (b j) = 0 := by
        dsimp [u]
        split <;> simp [hd]
      have hv : T w (a i) (v j) = 0 := by
        dsimp [v]
        split <;> simp [he]
      simp [a', b', hu, hv]
    refine ⟨a',b',add_cell T s c a' b' hq' w ?_ ?_⟩
    · ext i
      have hz : T w (a i.val.1) (b i.val.2) = 0 := congrFun hw i
      have hi : i.val ≠ c := fun h => hn (h ▸ i.property)
      rw [grid_apply, hval, hz]
      by_cases heq : i.val.1 = c.1
      · have hj : i.val.2 ≠ c.2 := fun hh => hi (Prod.ext heq hh)
        simp [v, hj]
      · simp [u, heq]
    · rw [hval, hwc]
      simpa [u, v] using hde

theorem compress (g : Y →ₗ[K] W)
    (hg : Fintype.card I ^ 2 ≤ finrank K g.range)
    (hr : ∀ w, g w ≠ 0 → 2 * Fintype.card I < finrank K (T w).range) :
    ∃ a b : I → V, ∀ f : I × I → K, ∃ w, ∀ i j, T w (a i) (b j) = f (i,j) := by
  obtain ⟨a,b,h⟩ := grid_surjective T g hg hr univ
  refine ⟨a,b, fun f => ?_⟩
  obtain ⟨w,hw⟩ := h (fun i => f i.val)
  exact ⟨w, fun i j => congrFun hw ⟨(i,j),mem_univ _⟩⟩

end TruthMines.Results.PlaneRank

module

public import TruthMines.Results.EDSFixedAlphabet.Blocks.Irreducible
public import Mathlib.LinearAlgebra.Pi

/-! Linear coordinates supplied by the irreducible EDS block decomposition.
The backward name has a unique possible input because names are partial
injections. These facts alone do not assert the strong reset bound. -/

@[expose] public section

namespace TruthMines.Results.EDSStrongLogLinear.Coordinates

open TruthMines.EDS

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
  [FiniteDimensional K V] {R : S →* Module.End K V}
variable (D : IrreducibleBlockData R)

noncomputable section

def combine : (∀ i, D.U i) →ₗ[K] V := by
  letI : Fintype D.I := D.fin
  exact {
    toFun := fun v => ∑ i, (v i : V)
    map_add' := fun x y => by simp [Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.smul_sum] }

omit [FiniteDimensional K V] in
theorem combine_single (i : D.I) (v : D.U i) [DecidableEq D.I] :
    combine D (Pi.single i v) = (v : V) := by
  let : Fintype D.I := D.fin
  change (∑ j, ((Pi.single i v : ∀ j, D.U j) j : V)) = (v : V)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

omit [FiniteDimensional K V] in
theorem combine_injective : Function.Injective (combine D) := by
  let : Fintype D.I := D.fin
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro g hg
  change (∑ i, (g i : V)) = 0 at hg
  change g = 0
  funext i
  exact Subtype.ext (D.direct_sum (fun j => g j) (fun j => (g j).property) hg i)

omit [FiniteDimensional K V] in
theorem combine_surjective : Function.Surjective (combine D) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← D.span]
  apply iSup_le
  intro i v hv
  exact ⟨Pi.single i ⟨v,hv⟩, combine_single D i ⟨v,hv⟩⟩

def code : V ≃ₗ[K] (∀ i, D.U i) :=
  (LinearEquiv.ofBijective (combine D) ⟨combine_injective D,combine_surjective D⟩).symm

def coord (i : D.I) : V →ₗ[K] V :=
  (D.U i).subtype.comp ((LinearMap.proj i).comp (code D).toLinearMap)

omit [FiniteDimensional K V] in
theorem coord_mem (v : V) (i : D.I) : coord D i v ∈ D.U i :=
  ((code D) v i).property

omit [FiniteDimensional K V] in
theorem sum_coord (v : V) : letI : Fintype D.I := D.fin; (∑ i, coord D i v) = v := by
  let : Fintype D.I := D.fin
  exact (code D).symm_apply_apply v

omit [FiniteDimensional K V] in
theorem code_equal {v w : V} (h : ∀ i, coord D i v = coord D i w) : v = w := by
  apply (code D).injective
  funext i
  exact Subtype.ext (h i)

omit [FiniteDimensional K V] in
theorem coord_of_mem [DecidableEq D.I] (i j : D.I) (v : V) (hv : v ∈ D.U i) :
    coord D j v = if i=j then v else 0 := by
  let f : ∀ k, D.U k := Pi.single i ⟨v,hv⟩
  have he : code D v = f := by
    apply (code D).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (combine_single D i ⟨v,hv⟩).symm
  change ((code D v j : D.U j) : V) = _
  rw [he]
  by_cases h : i=j
  · subst j
    simp [f]
  · simp [h,f]

def back (s : S) (j : D.I) : Option D.I := by
  classical
  exact if h : ∃ i, D.step s i = some j then some (Classical.choose h) else none

omit [FiniteDimensional K V] in
theorem back_some (s : S) (i j : D.I) :
    back D s j = some i ↔ D.step s i = some j := by
  classical
  unfold back
  split
  · rename_i h
    constructor
    · intro he
      have hh := Option.some.inj he
      exact hh ▸ Classical.choose_spec h
    · intro hi
      exact congrArg some (D.partial_inj s _ _ _ (Classical.choose_spec h) hi)
  · rename_i h
    constructor
    · simp
    · exact fun hi => (h ⟨i,hi⟩).elim

omit [FiniteDimensional K V] in
theorem back_none (s : S) (j : D.I) :
    back D s j = none ↔ ∀ i, D.step s i ≠ some j := by
  constructor
  · intro hn i hi
    have ht := (back_some D s i j).2 hi
    simp [hn] at ht
  · intro h
    cases hb : back D s j with
    | none => rfl
    | some i => exact (h i ((back_some D s i j).1 hb)).elim

omit [FiniteDimensional K V] in
theorem transported_coord (s : S) (j : D.I) (v : V) :
    coord D j (R s v) = match back D s j with
    | none => 0
    | some i => R s (coord D i v) := by
  classical
  let : Fintype D.I := D.fin
  have hs : coord D j (R s v) = ∑ i, coord D j (R s (coord D i v)) := by
    calc
      coord D j (R s v) = coord D j (R s (∑ i, coord D i v)) := by
        rw [sum_coord D]
      _ = _ := by rw [map_sum,map_sum]
  have hzero (i : D.I) (h : D.step s i ≠ some j) :
      coord D j (R s (coord D i v)) = 0 := by
    cases he : D.step s i with
    | none =>
      have hkill : R s (coord D i v) = 0 :=
        LinearMap.mem_ker.mp (D.kills s i he (coord_mem D v i))
      rw [hkill, map_zero]
    | some k =>
      have hk : k ≠ j := fun hkj => h (by simpa [hkj] using he)
      have hmem : R s (coord D i v) ∈ D.U k :=
        D.maps s i k he ⟨_,coord_mem D v i,rfl⟩
      simpa [hk] using coord_of_mem D k j _ hmem
  rw [hs]
  cases hb : back D s j with
  | none =>
    apply Finset.sum_eq_zero
    intro i _
    exact hzero i ((back_none D s j).1 hb i)
  | some i =>
    have hf := (back_some D s i j).1 hb
    rw [Finset.sum_eq_single i]
    · have hmem : R s (coord D i v) ∈ D.U j :=
        D.maps s i j hf ⟨_,coord_mem D v i,rfl⟩
      simpa using coord_of_mem D j j _ hmem
    · intro k _ hk
      exact hzero k (fun h => hk (D.partial_inj s k i j h hf))
    · simp



omit [FiniteDimensional K V] in
theorem back_one (i : D.I) : back D (1 : S) i = some i :=
  (back_some D 1 i i).mpr (D.unit i)

omit [FiniteDimensional K V] in
theorem back_zero {s : S} (h : R s = 0) (j : D.I) : back D s j = none := by
  apply (back_none D s j).mpr
  intro i
  simp [D.zero_step s h i]

omit [FiniteDimensional K V] in
theorem back_mul (s t : S) (j : D.I) :
    back D (s*t) j = (back D s j).bind (back D t) := by
  have he (i : D.I) : back D (s*t) j = some i ↔
      (back D s j).bind (back D t) = some i := by
    rw [back_some, D.multiply]
    constructor
    · intro h
      cases ht : D.step t i with
      | none => simp [ht] at h
      | some k =>
        have hs : D.step s k = some j := by simpa [ht] using h
        rw [(back_some D s k j).mpr hs]
        exact (back_some D t i k).mpr ht
    · intro h
      cases hs : back D s j with
      | none => simp [hs] at h
      | some k =>
        have ht : back D t k = some i := by simpa [hs] using h
        rw [(back_some D t i k).mp ht]
        exact (back_some D s k j).mp hs
  cases hl : back D (s*t) j with
  | none =>
    cases hr : (back D s j).bind (back D t) with
    | none => rfl
    | some i =>
      have hf := (he i).mpr hr
      simp [hl] at hf
  | some i => exact ((he i).mp hl).symm

omit [FiniteDimensional K V] in
theorem nonempty_names [Nontrivial V] : Nonempty D.I := by
  rcases isEmpty_or_nonempty D.I with h | h
  · obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact (hv (by simpa using (sum_coord D v).symm)).elim
  · exact h

end

end TruthMines.Results.EDSStrongLogLinear.Coordinates

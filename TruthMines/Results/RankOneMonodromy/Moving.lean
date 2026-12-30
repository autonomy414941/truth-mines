module

public import TruthMines.Results.RankOneMonodromy.Statement

/-! Construction, minimality and simplicity of the moving subspace. -/

public section

namespace TruthMines.Results.RankOneMonodromy

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {f g : V →ₗ[K] V} {S T : Submodule K V}

theorem moving_stable (f g : V →ₗ[K] V) : Stable f g (moving f g) := by
  constructor
  · intro x hx
    apply Submodule.mem_sInf.mpr
    intro S hS
    exact hS.1.left x (Submodule.mem_sInf.mp hx S hS)
  · intro x hx
    apply Submodule.mem_sInf.mpr
    intro S hS
    exact hS.1.right x (Submodule.mem_sInf.mp hx S hS)

theorem range_le_moving (f g : V →ₗ[K] V) : range (g - f) ≤ moving f g :=
  le_sInf fun _ h => h.2

theorem moving_le (h : Stable f g S) (hd : range (g - f) ≤ S) :
    moving f g ≤ S :=
  sInf_le (s := {T | Stable f g T ∧ range (g - f) ≤ T}) ⟨h, hd⟩

theorem Stable.difference (h : Stable f g S) {x : V} (hx : x ∈ S) :
    g x - f x ∈ S :=
  S.sub_mem (h.right x hx) (h.left x hx)

theorem Stable.inter (h : Stable f g S) (t : Stable f g T) : Stable f g (S ⊓ T) :=
  ⟨fun x hx => ⟨h.left x hx.1, t.left x hx.2⟩,
   fun x hx => ⟨h.right x hx.1, t.right x hx.2⟩⟩

theorem Stable.stationary_complement (h : Stable f g T) (ht : Disjoint (moving f g) T) :
    ∀ x ∈ T, g x = f x := by
  intro x hx
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp ht _ (range_le_moving f g
    (mem_range_self (g - f) x)) (h.difference hx))

/-- On the moving summand a simultaneous invariant stationary space must vanish. -/
theorem stationary_zero (hs : Split f g) (h : Stable f g S)
    (hS : S ≤ moving f g) (eq : ∀ x ∈ S, g x = f x) : S = ⊥ := by
  obtain ⟨T, hT, hc⟩ := hs S h
  have hm : moving f g ≤ T := by
    apply moving_le hT
    rintro _ ⟨x, rfl⟩
    have hmem : x ∈ S ⊔ T := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
    rw [map_add, LinearMap.sub_apply, eq y hy, sub_self, zero_add]
    exact hT.difference hz
  exact S.eq_bot_iff.mpr fun x hx => Submodule.disjoint_def.mp hc.disjoint x hx (hm (hS hx))

variable [FiniteDimensional K V]

theorem variation_le (h : finrank K (range (g - f)) ≤ 1)
    {x : V} (hx : g x - f x ∈ S) (hne : g x - f x ≠ 0) : range (g - f) ≤ S := by
  let v : range (g - f) := ⟨_, mem_range_self (g - f) x⟩
  have hv : v ≠ 0 := fun e => hne (congrArg Subtype.val e)
  have hpos := (finrank_pos_iff (R := K) (M := range (g - f))).mpr ⟨⟨v, 0, hv⟩⟩
  have hone : finrank K (range (g - f)) = 1 := by omega
  intro y hy
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hone ⟨y, hy⟩
  have he : c • (g x - f x) = y := congrArg Subtype.val hc
  exact he ▸ S.smul_mem c hx

theorem Stable.stationary_or_contains (hS : Stable f g S)
    (h : finrank K (range (g - f)) ≤ 1) :
    (∀ x ∈ S, g x = f x) ∨ moving f g ≤ S := by
  by_cases he : ∀ x ∈ S, g x = f x
  · exact Or.inl he
  push Not at he
  obtain ⟨x, hx, hne⟩ := he
  exact Or.inr (moving_le hS (variation_le h (hS.difference hx) (sub_ne_zero.mpr hne)))

theorem simple_moving (h : finrank K (range (g - f)) ≤ 1) (hs : Split f g) :
    SimpleOn f g (moving f g) := by
  refine ⟨moving_stable f g, ?_⟩
  intro S hS hst
  rcases hst.stationary_or_contains h with he | he
  · exact Or.inl (stationary_zero hs hst hS he)
  · exact Or.inr (le_antisymm hS he)

theorem moving_detection (h : finrank K (range (g - f)) ≤ 1) (hs : Split f g)
    (hS : Stable f g S) (hmeet : ¬ Disjoint S (moving f g)) : moving f g ≤ S := by
  rcases (simple_moving h hs).2 (S ⊓ moving f g) inf_le_right
      (hS.inter (moving_stable f g)) with hz | he
  · exact (hmeet (disjoint_iff.mpr hz)).elim
  · exact he ▸ (inf_le_left : S ⊓ moving f g ≤ S)

end TruthMines.Results.RankOneMonodromy

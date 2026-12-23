module

public import TruthMines.Core.Probability.StatMech.Potts.OpenEdges

/-!
# Decomposition along the sites which are joined to the outside

Consider the Potts model in `Λ` with a boundary condition `η`, expanded over the sets `s` of open
edges as in `Potts/OpenEdges.lean`. Let `outerSites S Λ s` be the set of the sites in `Λ` which are
joined to the outside of `Λ` by open edges. Given that this set is `U`, the spins in `Λ \ U` have
the law of the Potts model on `Λ \ U` with the free boundary condition, whatever `η` is
(`openSum_mul_openSum`). So a boundary condition influences only the sites which are joined to the
outside.

Reference: M. Aizenman, J. T. Chayes, L. Chayes and C. M. Newman, *J. Phys. A* 20 (1987) L313–L318.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

variable {V S : Type*} {G : SimpleGraph V} {Λ U W : Finset V} [AddCommGroup S]

omit [AddCommGroup S] in
theorem IsConstantOn.eq {σ : V → S} {s : Finset (Sym2 V)} (h : IsConstantOn σ s) {e : Sym2 V}
    (he : e ∈ s) {x y : V} (hx : x ∈ e) (hy : y ∈ e) : σ x = σ y := by
  have h := h e he
  induction e with | _ a b
  simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
    simp [h]

open Classical in
variable (S) in
/-- The sites in `Λ` which are joined to the outside of `Λ` by the open edges `s`. This is expressed
by spins: every configuration which is constant on the open edges, and `0` off `Λ`, vanishes there.
For this description, `S` must have more than one element. -/
noncomputable def outerSites (Λ : Finset V) (s : Finset (Sym2 V)) : Finset V :=
  Λ.filter fun x ↦ ∀ τ ∈ constantSpins (S := S) Λ s, extendSpin Λ 0 τ x = 0

theorem mem_outerSites {s : Finset (Sym2 V)} {x : V} : x ∈ outerSites S Λ s ↔
    x ∈ Λ ∧ ∀ τ ∈ constantSpins (S := S) Λ s, extendSpin Λ 0 τ x = 0 := by
  classical
  simp [outerSites]

variable [G.LocallyFinite]

open Classical in
variable (G) in
/-- The edges of `G` with both endpoints in `W`. -/
noncomputable def edgesWithin (W : Finset V) : Finset (Sym2 V) :=
  (edgesMeeting G W).filter fun e ↦ ∀ x ∈ e, x ∈ W

theorem mem_edgesWithin {e : Sym2 V} : e ∈ edgesWithin G W ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ W := by
  classical
  rw [edgesWithin, Finset.mem_filter, mem_edgesMeeting]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
    fun h ↦ ⟨⟨h.1, _, h.2 _ (Sym2.out_fst_mem e), Sym2.out_fst_mem e⟩, h.2⟩⟩

theorem edgesWithin_mono {W' : Finset V} (h : W ⊆ W') : edgesWithin G W ⊆ edgesWithin G W' :=
  fun _ he ↦ mem_edgesWithin.2 ⟨(mem_edgesWithin.1 he).1,
    fun x hx ↦ h ((mem_edgesWithin.1 he).2 x hx)⟩

theorem edgesWithin_subset_edgesMeeting (h : W ⊆ Λ) : edgesWithin G W ⊆ edgesMeeting G Λ :=
  fun e he ↦ mem_edgesMeeting.2 ⟨(mem_edgesWithin.1 he).1, _,
    h ((mem_edgesWithin.1 he).2 _ (Sym2.out_fst_mem e)), Sym2.out_fst_mem e⟩

/-- No open edge joins a site which is joined to the outside to one which is not. -/
theorem mem_edgesWithin_of_notMem_outerSites [DecidableEq V] {s : Finset (Sym2 V)}
    (hs : s ⊆ edgesMeeting G Λ) {e : Sym2 V} (he : e ∈ s) {x : V} (hx : x ∈ e)
    (hxW : x ∈ Λ \ outerSites S Λ s) : e ∈ edgesWithin G (Λ \ outerSites S Λ s) := by
  refine mem_edgesWithin.2 ⟨(mem_edgesMeeting.1 (hs he)).1, fun y hy ↦ ?_⟩
  obtain ⟨hxΛ, hx'⟩ := Finset.mem_sdiff.1 hxW
  by_contra hyW
  refine hx' (mem_outerSites.2 ⟨hxΛ, fun τ hτ ↦ ?_⟩)
  rw [(mem_constantSpins.1 hτ).eq he hx hy]
  by_cases hyΛ : y ∈ Λ
  · have : y ∈ outerSites S Λ s := by
      by_contra h
      exact hyW (Finset.mem_sdiff.2 ⟨hyΛ, h⟩)
    exact (mem_outerSites.1 this).2 τ hτ
  · rw [extendSpin_of_notMem hyΛ, Pi.zero_apply]

/-- Changing the open edges between the other sites does not change `outerSites`. -/
theorem outerSites_union [Nontrivial S] [DecidableEq V] {s a : Finset (Sym2 V)}
    (hs : s ⊆ edgesMeeting G Λ) (hU : outerSites S Λ s = U) (ha : a ⊆ edgesWithin G (Λ \ U)) :
    outerSites S Λ (s \ edgesWithin G (Λ \ U) ∪ a) = U := by
  classical
  set B := edgesWithin G (Λ \ U)
  have hUΛ : U ⊆ Λ := hU ▸ fun x hx ↦ (mem_outerSites.1 hx).1
  -- An edge of `s` which is not in `B` has no endpoint in `Λ \ U`.
  have hout {e : Sym2 V} (he : e ∈ s \ B) {x : V} (hx : x ∈ e) : x ∉ Λ \ U := fun hxW ↦ by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.1 he
    refine h₂ ?_
    have := mem_edgesWithin_of_notMem_outerSites hs h₁ hx (hU.symm ▸ hxW)
    rwa [hU] at this
  ext x
  rw [mem_outerSites]
  constructor
  · rintro ⟨hxΛ, hx⟩
    by_contra hxU
    -- A configuration which is constant and not `0` on `Λ \ U`.
    obtain ⟨c, hc⟩ := exists_ne (0 : S)
    let τ : Λ → S := fun y ↦ if (y : V) ∈ U then 0 else c
    have hτ (y : V) : extendSpin Λ (0 : V → S) τ y = if y ∈ Λ \ U then c else 0 := by
      by_cases hy : y ∈ Λ
      · rw [extendSpin_of_mem hy]
        by_cases hyU : y ∈ U <;> simp [τ, hy, hyU]
      · rw [extendSpin_of_notMem hy]
        simp [hy]
    refine hc ?_
    have := hx τ fun e he ↦ ?_
    · rwa [hτ, ite_eq_left (Finset.mem_sdiff.2 ⟨hxΛ, hxU⟩)] at this
    · rcases Finset.mem_union.1 he with he | he
      · have h (y : V) (hy : y ∈ e) : extendSpin Λ (0 : V → S) τ y = 0 := by
          rw [hτ, ite_eq_right (hout he hy)]
        induction e with | _ y z
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, h y (by simp), h z (by simp)]
      · have h (y : V) (hy : y ∈ e) : extendSpin Λ (0 : V → S) τ y = c := by
          rw [hτ, ite_eq_left ((mem_edgesWithin.1 (ha he)).2 y hy)]
        induction e with | _ y z
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, h y (by simp), h z (by simp)]
  · intro hxU
    refine ⟨hUΛ hxU, fun τ hτ ↦ ?_⟩
    -- Replace the values off `U` by `0`.
    let τ' : Λ → S := fun y ↦ if (y : V) ∈ U then τ y else 0
    have hτ' (y : V) : extendSpin Λ (0 : V → S) τ' y =
        if y ∈ Λ \ U then 0 else extendSpin Λ 0 τ y := by
      by_cases hy : y ∈ Λ
      · rw [extendSpin_of_mem hy, extendSpin_of_mem hy]
        by_cases hyU : y ∈ U <;> simp [τ', hy, hyU]
      · rw [extendSpin_of_notMem hy, extendSpin_of_notMem hy]
        simp [hy]
    have hmem : τ' ∈ constantSpins Λ s := fun e he ↦ by
      by_cases heB : e ∈ B
      · have h (y : V) (hy : y ∈ e) : extendSpin Λ (0 : V → S) τ' y = 0 := by
          rw [hτ', ite_eq_left ((mem_edgesWithin.1 heB).2 y hy)]
        induction e with | _ y z
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, h y (by simp), h z (by simp)]
      · have he' := Finset.mem_sdiff.2 ⟨he, heB⟩
        refine (isDiag_map_congr fun y hy ↦ ?_).1 (hτ e (Finset.mem_union_left _ he'))
        rw [hτ', ite_eq_right (hout he' hy)]
    have := (mem_outerSites.1 (hU.symm ▸ hxU : x ∈ outerSites S Λ s)).2 τ' hmem
    rwa [hτ', ite_eq_right fun h ↦ (Finset.mem_sdiff.1 h).2 hxU] at this

variable [Fintype S]

omit [AddCommGroup S] in
open Classical in
/-- The sum of `f` over the sets of open edges in `P`, each with weight `t ^ |s|`, and over the
configurations with boundary condition `η` which are constant on the open edges. -/
noncomputable def openSum (Λ : Finset V) (t : ℝ) (η : V → S) (P : Finset (Finset (Sym2 V)))
    (f : (V → S) → ℂ) : ℂ :=
  ∑ s ∈ P, ∑ τ : Λ → S,
    if IsConstantOn (extendSpin Λ η τ) s then (t : ℂ) ^ s.card * f (extendSpin Λ η τ) else 0

open Classical in
/-- **The other sites have a free boundary condition.** Consider the sets of open edges for which
`U` is the set of sites joined to the outside. For a function `f` of the spins in `Λ \ U`, the mean
over these sets does not depend on the boundary condition: it is the mean for the free boundary
condition on `Λ \ U`. Here this is stated without division. The proof exchanges the edges and spins
in `Λ \ U` between two copies of the system. -/
theorem openSum_mul_openSum [Nontrivial S] (t : ℝ) (η : V → S) (U : Finset V) {f : (V → S) → ℂ}
    (hf : DependsOn f ((Λ \ U : Finset V) : Set V)) :
    openSum Λ t η ((edgesMeeting G Λ).powerset.filter fun s ↦ outerSites S Λ s = U) f *
        openSum Λ t (0 : V → S) (edgesWithin G (Λ \ U)).powerset (fun _ ↦ 1) =
      openSum Λ t η ((edgesMeeting G Λ).powerset.filter fun s ↦ outerSites S Λ s = U)
          (fun _ ↦ 1) * openSum Λ t 0 (edgesWithin G (Λ \ U)).powerset f := by
  set P := (edgesMeeting G Λ).powerset.filter fun s ↦ outerSites S Λ s = U
  set B := edgesWithin G (Λ \ U)
  let F (η : V → S) (f : (V → S) → ℂ) (p : Finset (Sym2 V) × (Λ → S)) : ℂ :=
    if IsConstantOn (extendSpin Λ η p.2) p.1 then (t : ℂ) ^ p.1.card * f (extendSpin Λ η p.2) else 0
  have hsum (η : V → S) (P : Finset (Finset (Sym2 V))) (f : (V → S) → ℂ) :
      openSum Λ t η P f = ∑ p ∈ P ×ˢ Finset.univ, F η f p := by
    rw [openSum, Finset.sum_product]
  -- Exchange the edges in `B` and the spins in `Λ \ U`.
  let e (p : (Finset (Sym2 V) × (Λ → S)) × (Finset (Sym2 V) × (Λ → S))) :
      (Finset (Sym2 V) × (Λ → S)) × (Finset (Sym2 V) × (Λ → S)) :=
    ((p.1.1 \ B ∪ p.2.1, fun x ↦ if (x : V) ∈ U then p.1.2 x else p.2.2 x),
      (p.1.1 ∩ B, fun x ↦ if (x : V) ∈ U then p.2.2 x else p.1.2 x))
  let D := (P ×ˢ (Finset.univ : Finset (Λ → S))) ×ˢ (B.powerset ×ˢ (Finset.univ : Finset (Λ → S)))
  have hD {p : (Finset (Sym2 V) × (Λ → S)) × (Finset (Sym2 V) × (Λ → S))} :
      p ∈ D ↔ (p.1.1 ⊆ edgesMeeting G Λ ∧ outerSites S Λ p.1.1 = U) ∧ p.2.1 ⊆ B := by
    simp [D, P]
  have hBE : B ⊆ edgesMeeting G Λ := edgesWithin_subset_edgesMeeting Finset.sdiff_subset
  have heD : ∀ p ∈ D, e p ∈ D := fun p hp ↦ by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hD.1 hp
    exact hD.2 ⟨⟨Finset.union_subset (Finset.sdiff_subset.trans h₁) (h₃.trans hBE),
      outerSites_union h₁ h₂ h₃⟩, Finset.inter_subset_right⟩
  have hee : ∀ p ∈ D, e (e p) = p := fun p hp ↦ by
    obtain ⟨-, h₃⟩ := hD.1 hp
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · ext x
      have := @h₃ x
      simp only [e, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    · funext x
      by_cases hx : (x : V) ∈ U <;> simp [e, hx]
    · ext x
      have := @h₃ x
      simp only [e, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    · funext x
      by_cases hx : (x : V) ∈ U <;> simp [e, hx]
  have hcard : ∀ p ∈ D, (e p).1.1.card + (e p).2.1.card = p.1.1.card + p.2.1.card := fun p hp ↦ by
    obtain ⟨-, h₃⟩ := hD.1 hp
    have hd : Disjoint (p.1.1 \ B) p.2.1 :=
      Finset.disjoint_left.2 fun x hx hx' ↦ (Finset.mem_sdiff.1 hx).2 (h₃ hx')
    have := Finset.card_sdiff_add_card_inter p.1.1 B
    simp only [e, Finset.card_union_of_disjoint hd]
    omega
  have hconst : ∀ p ∈ D, IsConstantOn (extendSpin Λ η p.1.2) p.1.1 ∧
      IsConstantOn (extendSpin Λ 0 p.2.2) p.2.1 →
      IsConstantOn (extendSpin Λ η (e p).1.2) (e p).1.1 ∧
        IsConstantOn (extendSpin Λ 0 (e p).2.2) (e p).2.1 := fun p hp ⟨k₁, k₂⟩ ↦ by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hD.1 hp
    have hin (η η' : V → S) (τ τ' : Λ → S) (h : ∀ x : Λ, (x : V) ∉ U → τ x = τ' x) :
        ∀ e ∈ B, ∀ x ∈ e, extendSpin Λ η τ x = extendSpin Λ η' τ' x := fun e he x hx ↦ by
      obtain ⟨hxΛ, hxU⟩ := Finset.mem_sdiff.1 ((mem_edgesWithin.1 he).2 x hx)
      rw [extendSpin_of_mem hxΛ, extendSpin_of_mem hxΛ, h _ hxU]
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rcases Finset.mem_union.1 hc with hc | hc
      · obtain ⟨hc₁, hc₂⟩ := Finset.mem_sdiff.1 hc
        refine (isDiag_map_congr fun x hx ↦ ?_).1 (k₁ c hc₁)
        by_cases hxΛ : x ∈ Λ
        · have hxU : x ∈ U := by
            by_contra hxU
            have := mem_edgesWithin_of_notMem_outerSites h₁ hc₁ hx
              (h₂.symm ▸ Finset.mem_sdiff.2 ⟨hxΛ, hxU⟩)
            rw [h₂] at this
            exact hc₂ this
          rw [extendSpin_of_mem hxΛ, extendSpin_of_mem hxΛ]
          simp [e, hxU]
        · rw [extendSpin_of_notMem hxΛ, extendSpin_of_notMem hxΛ]
      · exact (isDiag_map_congr (hin _ _ _ _ (fun x hx ↦ by simp [e, hx]) c (h₃ hc))).1 (k₂ c hc)
    · obtain ⟨hc₁, hc₂⟩ := Finset.mem_inter.1 hc
      exact (isDiag_map_congr (hin _ _ _ _ (fun x hx ↦ by simp [e, hx]) c hc₂)).1 (k₁ c hc₁)
  rw [hsum, hsum, hsum, hsum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ ↦ e p) (fun p _ ↦ e p) heD heD hee hee fun p hp ↦ ?_
  have hiff : IsConstantOn (extendSpin Λ η p.1.2) p.1.1 ∧
      IsConstantOn (extendSpin Λ 0 p.2.2) p.2.1 ↔
      IsConstantOn (extendSpin Λ η (e p).1.2) (e p).1.1 ∧
        IsConstantOn (extendSpin Λ 0 (e p).2.2) (e p).2.1 :=
    ⟨hconst p hp, fun h ↦ by have := hconst (e p) (heD p hp) h; rwa [hee p hp] at this⟩
  have hfp : f (extendSpin Λ η p.1.2) = f (extendSpin Λ 0 (e p).2.2) := hf fun x hx ↦ by
    obtain ⟨hxΛ, hxU⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
    rw [extendSpin_of_mem hxΛ, extendSpin_of_mem hxΛ]
    simp [e, hxU]
  have hF (η : V → S) (f g : (V → S) → ℂ) (p : (Finset (Sym2 V) × (Λ → S)) ×
      (Finset (Sym2 V) × (Λ → S))) : F η f p.1 * F 0 g p.2 =
      if IsConstantOn (extendSpin Λ η p.1.2) p.1.1 ∧ IsConstantOn (extendSpin Λ 0 p.2.2) p.2.1 then
        (t : ℂ) ^ (p.1.1.card + p.2.1.card) *
          (f (extendSpin Λ η p.1.2) * g (extendSpin Λ 0 p.2.2)) else 0 := by
    by_cases h₁ : IsConstantOn (extendSpin Λ η p.1.2) p.1.1 <;>
      by_cases h₂ : IsConstantOn (extendSpin Λ 0 p.2.2) p.2.1 <;> simp [F, h₁, h₂, pow_add]
    ring
  refine (hF η f (fun _ ↦ 1) p).trans (Eq.trans ?_ (hF η (fun _ ↦ 1) f (e p)).symm)
  rw [hcard p hp, hfp, mul_one, one_mul]
  exact if_congr hiff rfl rfl

end TruthMines.Core.Probability.StatMech

module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPerimeter.ConditionalRefresh
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # The Simon–Yaffe perimeter upper bound for native Wilson contours

B. Simon and L. G. Yaffe, *Rigorous perimeter law upper bound on Wilson
loops*, Phys. Lett. B 115 (1982), 145–147, Eq. (14),
doi:10.1016/0370-2693(82)90815-2. Also B. Simon, *The Statistical Mechanics
of Lattice Gases*, vol. I (Princeton, 1993), Section I.2(vi), pp. 27–28. See also S. Chatterjee, *A probabilistic mechanism for
quark confinement*, arXiv:2006.16229, Lemmas 12.2–12.3 (conditional-link
proof of perimeter decay). We establish the finite-volume version
for every edge-simple signed Wilson word in the fundamental representation
by conditional Haar regeneration. In particular, every ordinary
edge-simple closed contour obeys the perimeter estimate. No interchange
of infinite-volume limits is required for this version.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Function Set
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPerimeter
open WilsonPolymer WilsonGradient
variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def closedLinkStar (e : Link4D L) : Finset (Link4D L) :=
  insert e ((sourceFaces ({e} : Finset (Link4D L))).biUnion
    fun p => (Finset.univ.image (plaquetteEdge p)).erase e)

private theorem mem_closedLinkStar_self (e : Link4D L) : e ∈ closedLinkStar e := by
  simp [closedLinkStar]

private theorem mem_closedLinkStar_of_face (p : Plaquette4D L) (i j : Fin 4) :
    plaquetteEdge p j ∈ closedLinkStar (plaquetteEdge p i) := by
  by_cases h : plaquetteEdge p j = plaquetteEdge p i
  · rw [h]; exact mem_closedLinkStar_self _
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨p, (mem_sourceFaces _ _).mpr ⟨i,Finset.mem_singleton_self _⟩,
      Finset.mem_erase.mpr ⟨h,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩

private theorem card_closedLinkStar_le (e : Link4D L) : (closedLinkStar e).card ≤ 19 := by
  have hcard (p : Plaquette4D L) (hp : p ∈ sourceFaces ({e} : Finset (Link4D L))) :
      ((Finset.univ.image (plaquetteEdge p)).erase e).card ≤ 3 := by
    obtain ⟨i,hi⟩ := (mem_sourceFaces _ _).mp hp
    rw [Finset.mem_singleton] at hi
    have he : e ∈ Finset.univ.image (plaquetteEdge p) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    have hc : (Finset.univ.image (plaquetteEdge p)).card ≤ 4 :=
      Finset.card_image_le.trans_eq (by simp)
    rw [Finset.card_erase_of_mem he]
    omega
  have hf : (sourceFaces ({e} : Finset (Link4D L))).card ≤ 6 := by
    simpa using card_sourceFaces_le ({e} : Finset (Link4D L))
  unfold closedLinkStar
  calc
    _ ≤ ((sourceFaces ({e} : Finset (Link4D L))).biUnion
      (fun p => (Finset.univ.image (plaquetteEdge p)).erase e)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ p ∈ sourceFaces ({e} : Finset (Link4D L)), ((Finset.univ.image (plaquetteEdge p)).erase e).card) + 1 :=
      Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _p ∈ sourceFaces ({e} : Finset (Link4D L)), (3 : ℕ)) + 1 :=
      Nat.add_le_add_right (Finset.sum_le_sum hcard) _
    _ ≤ 19 := by simp; omega

/-- In four dimensions every finite set of actual links contains a
plaquette-independent subset of cardinality at least one nineteenth of
the original set. The closed star counts at most six faces and three
other links in each. -/
theorem exists_faceIndependent_subset (A : Finset (Link4D L)) :
    ∃ S ⊆ A, FaceIndependent S ∧ A.card ≤ 19 * S.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨e,he⟩ := hA
      let B := A \ closedLinkStar e
      have heB : e ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (mem_closedLinkStar_self e)
      have hBA : B ⊆ A := Finset.sdiff_subset
      have hlt : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨hBA,fun h => heB (h ▸ he)⟩
      obtain ⟨S,hSB,hS,hcard⟩ := ih B hlt
      have heS : e ∉ S := fun h => heB (hSB h)
      refine ⟨insert e S, Finset.insert_subset_iff.mpr ⟨he,hSB.trans hBA⟩,?_,?_⟩
      · intro p i j hi hj
        rcases Finset.mem_insert.mp hi with hi | hi
        · rcases Finset.mem_insert.mp hj with hj | hj
          · exact hi.trans hj.symm
          · exfalso
            exact (Finset.mem_sdiff.mp (hSB hj)).2 (hi ▸ mem_closedLinkStar_of_face p i j)
        · rcases Finset.mem_insert.mp hj with hj | hj
          · exfalso
            exact (Finset.mem_sdiff.mp (hSB hi)).2 (hj ▸ mem_closedLinkStar_of_face p j i)
          · exact hS p i j hi hj
      · rw [Finset.card_insert_of_notMem heS]
        have hcover : A ⊆ B ∪ closedLinkStar e := by
          intro d hd
          by_cases h : d ∈ closedLinkStar e
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,h⟩)
        have hh := (Finset.card_le_card hcover).trans (Finset.card_union_le B (closedLinkStar e))
        have hs := card_closedLinkStar_le e
        omega
    · have hn : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      exact ⟨∅,Finset.Subset.refl _,by simp [FaceIndependent],by simp⟩

/-- We use the actual free-group word semantics already used for
Wilson words in the surrounding development. -/
private def wordTest (C : List (Link4D L × Bool)) : C(GaugeConfig N L, ℂ) where
  toFun U := (FreeGroup.lift U (FreeGroup.mk C)).1.trace / (N : ℂ)
  continuous_toFun := by
    have hc : ∀ W : List (Link4D L × Bool),
        Continuous (fun U : GaugeConfig N L => FreeGroup.lift U (FreeGroup.mk W)) := by
      intro W
      induction W with
      | nil =>
        simp only [FreeGroup.lift_mk, List.map_nil, List.prod_nil]
        exact continuous_const
      | cons a W ih =>
        simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons] at ih ⊢
        apply Continuous.mul _ ih
        rcases a with ⟨e,s⟩
        cases s
        · exact (continuous_apply e).inv
        · exact continuous_apply e
    exact ((hc C).subtype_val.matrix_trace).div_const _

private theorem wordTest_norm_le (hN : 1 ≤ N) (C : List (Link4D L × Bool))
    (U : GaugeConfig N L) : ‖wordTest C U‖ ≤ 1 := by
  let g : SUN N := FreeGroup.lift U (FreeGroup.mk C)
  have hg : g.val ∈ Matrix.unitaryGroup (Fin N) ℂ := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have ht : ‖g.val.trace‖ ≤ (N : ℝ) := by
    unfold Matrix.trace Matrix.diag
    calc
      _ ≤ ∑ i : Fin N, ‖g.val i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hg i i
      _ = _ := by simp
  change ‖g.val.trace / (N : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_one (Nat.cast_pos.mpr (by omega : 0 < N))).mpr ht

private theorem word_eval_update_not_mem (C : List (Link4D L × Bool))
    (U : GaugeConfig N L) (e : Link4D L) (a : SUN N) (he : e ∉ C.map Prod.fst) :
    FreeGroup.lift (Function.update U e a) (FreeGroup.mk C) = FreeGroup.lift U (FreeGroup.mk C) := by
  simp only [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  intro d hd
  have hn : d.1 ≠ e := fun h => he (h ▸ List.mem_map.mpr ⟨d,hd,rfl⟩)
  rw [Function.update_of_ne hn]

private theorem word_eval_update_once (C : List (Link4D L × Bool))
    (hC : (C.map Prod.fst).Nodup) (e : Link4D L) (he : e ∈ C.map Prod.fst)
    (U : GaugeConfig N L) :
    ∃ l r : SUN N, ∃ s : Bool, ∀ a : SUN N,
      FreeGroup.lift (Function.update U e a) (FreeGroup.mk C) =
        l * cond s a a⁻¹ * r := by
  induction C with
  | nil => simp at he
  | cons d C ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hC he
    by_cases hde : d.1 = e
    · refine ⟨1,FreeGroup.lift U (FreeGroup.mk C),d.2,?_⟩
      intro a
      have hne : e ∉ C.map Prod.fst := by simpa [hde] using hC.1
      have htail := word_eval_update_not_mem C U e a hne
      simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons] at htail ⊢
      rw [hde, Function.update_self, htail, one_mul]
    · obtain ⟨l,r,s,hs⟩ := ih hC.2 (he.resolve_left (fun h => hde h.symm))
      refine ⟨cond d.2 (U d.1) (U d.1)⁻¹ * l,r,s,?_⟩
      intro a
      have htail := hs a
      simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons] at htail ⊢
      rw [Function.update_of_ne hde, htail]
      group

private theorem wordTest_haar_centered (hN : 2 ≤ N) (C : List (Link4D L × Bool))
    (hC : (C.map Prod.fst).Nodup) (e : Link4D L) (he : e ∈ C.map Prod.fst)
    (U : GaugeConfig N L) :
    (∫ a, wordTest C (Function.update U e a) ∂sunHaar N) = 0 := by
  obtain ⟨l,r,s,hs⟩ := word_eval_update_once C hC e he U
  change (∫ a, (FreeGroup.lift (Function.update U e a) (FreeGroup.mk C)).val.trace / (N : ℂ)
      ∂sunHaar N) = 0
  simp_rw [hs]
  have hz : (∫ a : SUN N, a.val.trace / (N : ℂ) ∂sunHaar N) = 0 := by
    have h := integral_sunHaar_trace_mul_eq_zero hN (1 : Matrix (Fin N) (Fin N) ℂ)
    simp only [mul_one] at h
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, h, zero_mul]
  cases s
  · simp only [Bool.cond_false]
    rw [integral_inv_eq_self (fun a : SUN N => (l*a*r).val.trace / (N : ℂ)) (sunHaar N),
        integral_mul_left_eq_self (μ := sunHaar N) (fun a : SUN N => (a*r).val.trace / (N : ℂ)) l,
        integral_mul_right_eq_self (μ := sunHaar N) (fun a : SUN N => a.val.trace / (N : ℂ)) r]
    exact hz
  · simp only [Bool.cond_true]
    rw [integral_mul_left_eq_self (μ := sunHaar N) (fun a : SUN N => (a*r).val.trace / (N : ℂ)) l,
        integral_mul_right_eq_self (μ := sunHaar N) (fun a : SUN N => a.val.trace / (N : ℂ)) r]
    exact hz

/-- **Simon–Yaffe exponential perimeter upper bound (finite-volume Wilson
fundamental representation).** For every edge-simple signed word, in
particular any edge-simple closed contour, its expectation in the native
Wilson law is bounded in modulus by an explicit exponential in the
number of edges. This holds at all finite real beta and on all positive
rectangular periodic four-dimensional lattices; no boundary limit is
needed for this bound. The word uses the genuine free-group parallel
transporter, with the usual normalized fundamental trace.
-/
theorem wilson_perimeter_upper_bound (hN : 2 ≤ N) (β : ℝ)
    (C : List (Link4D L × Bool)) (hC : (C.map Prod.fst).Nodup) :
    ‖∫ U : GaugeConfig N L, (FreeGroup.lift U (FreeGroup.mk C)).val.trace / (N : ℂ)
      ∂wilsonMeasure N L β‖ ≤ (1 - wilsonHaarFraction β) ^ (C.length / 19) := by
  let A := (C.map Prod.fst).toFinset
  obtain ⟨S,hSA,hS,hcard⟩ := exists_faceIndependent_subset A
  have hA : A.card = C.length := by
    simp [A, List.toFinset_card_of_nodup hC]
  have hlen : C.length / 19 ≤ S.card := by omega
  have h := norm_wilsonExpectation_centered_le (by omega : 1 ≤ N) S hS β 1 (wordTest C)
    (wordTest_norm_le (by omega : 1 ≤ N) C)
    (fun e he U => wordTest_haar_centered hN C hC e (List.mem_toFinset.mp (hSA he)) U)
  calc
    _ ≤ (1 - wilsonHaarFraction β) ^ S.card := by simpa [wordTest] using h
    _ ≤ _ := pow_le_pow_of_le_one (sub_nonneg.mpr (wilsonHaarFraction_le_one β))
      (by linarith [wilsonHaarFraction_pos β]) hlen

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPerimeter

module

public import TruthMines.Results.TutteFiveFlowConjecture.KempeTwoZeros

/-!
# Single-Vertex Kempe Bypass and `r_f(G) ≤ 2 → ω(G) ≤ 4` Collapse Theorem

Completes all endpoint-coincidence and vertex-disjoint cases for `|zeroEdges φ| = 2`,
proving `hasOddnessLe_four_of_flowResistance_le_two` and `oddness_le_four_of_flowResistance_le_two`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Single-Vertex Kempe Bypass and `r_f(G) ≤ 2 → ω(G) ≤ 4` -/

private lemma mem_compOf_sdiff_single_evenFactor {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {H : Finset E} (hEven : IsEvenFactor G H)
    {u₁ u₂ y : V} (hu₁_y : u₁ ≠ y) (hu₁_u₂ : u₁ ≠ u₂)
    (hconn : u₂ ∈ compOf G H y) :
    u₂ ∈ compOf G (H \ incidentEdges G u₁) y := by
  let H' := H \ incidentEdges G u₁
  by_contra hnot
  let R₁ := compOf G H' y
  let R₂ := compOf G H' u₂
  have hne_R : R₁ ≠ R₂ := by
    intro heq
    apply hnot
    change u₂ ∈ R₁
    rw [heq]
    exact mem_compOf_self G H' u₂
  have hdisj_R : Disjoint R₁ R₂ := disjoint_compOf_of_ne G H' hne_R
  have hnot_u₁ : ∀ {z : V}, u₁ ≠ z → u₁ ∉ compOf G H' z := by
    intro z huz hu_in
    have hz_in : z ∈ compOf G H' u₁ := by
      rw [compOf_eq_of_mem G H' hu_in]; exact mem_compOf_self G H' z
    rw [mem_compOf_iff] at hz_in
    cases hz_in using Relation.ReflTransGen.head_induction_on with
    | refl => exact huz rfl
    | @head _ w hadj _ =>
      rcases hadj with ⟨e, he, hdir⟩
      rw [Finset.mem_sdiff] at he
      apply he.2
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hdir with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact Or.inr hs
      · exact Or.inl hd
  have hu₁_R₁ : u₁ ∉ R₁ := hnot_u₁ hu₁_y
  have hu₁_R₂ : u₁ ∉ R₂ := hnot_u₁ hu₁_u₂
  have hcut_info :
      ∀ {z : V}, u₁ ∉ compOf G H' z →
        ∀ e ∈ cutEdges G (compOf G H' z) ∩ H,
          e ∈ incidentEdges G u₁ ∩ H ∧
          ((G.src e = u₁ ∧ G.dst e ∈ compOf G H' z) ∨
           (G.dst e = u₁ ∧ G.src e ∈ compOf G H' z)) := by
    intro z hu_z e he
    let R := compOf G H' z
    rw [Finset.mem_inter] at he
    have he_cross : CrossesCut G R e := (mem_cutEdges_iff G R e).mp he.1
    have he_not_H' : e ∉ H' := by
      intro he'
      have hadj : AdjIn G H' (G.src e) (G.dst e) := ⟨e, he', Or.inl ⟨rfl, rfl⟩⟩
      have hiff : G.src e ∈ R ↔ G.dst e ∈ R := by
        simp only [R, mem_compOf_iff]
        exact ⟨fun hs => hs.tail hadj, fun hd => hd.tail (adjIn_symm G H' hadj)⟩
      rcases he_cross with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact hd (hiff.mp hs)
      · exact hs (hiff.mpr hd)
    have he_inc : e ∈ incidentEdges G u₁ := by
      by_contra hni
      exact he_not_H' (Finset.mem_sdiff.mpr ⟨he.2, hni⟩)
    refine ⟨Finset.mem_inter.mpr ⟨he_inc, he.2⟩, ?_⟩
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_inc
    rcases he_inc with hd_u | hs_u <;> rcases he_cross with ⟨hs_R, hd_R⟩ | ⟨hs_R, hd_R⟩
    · exact Or.inr ⟨hd_u, hs_R⟩
    · exact False.elim (hu_z (hd_u ▸ hd_R))
    · exact False.elim (hu_z (hs_u ▸ hs_R))
    · exact Or.inl ⟨hs_u, hd_R⟩
  have hsub₁ : cutEdges G R₁ ∩ H ⊆ incidentEdges G u₁ ∩ H :=
    fun e he => (hcut_info hu₁_R₁ e he).1
  have hsub₂ : cutEdges G R₂ ∩ H ⊆ incidentEdges G u₁ ∩ H :=
    fun e he => (hcut_info hu₁_R₂ e he).1
  have hdisj_cuts : Disjoint (cutEdges G R₁ ∩ H) (cutEdges G R₂ ∩ H) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (hcut_info hu₁_R₁ e he1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
    rcases (hcut_info hu₁_R₂ e he2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact Finset.disjoint_left.mp hdisj_R hd1 hd2
    · exact hloop e (hs1.trans hd2.symm)
    · exact hloop e (hs2.trans hd1.symm)
    · exact Finset.disjoint_left.mp hdisj_R hs1 hs2
  have hcut_ne :
      ∀ {z w : V}, w ∈ compOf G H z → w ∉ compOf G H' z →
        (cutEdges G (compOf G H' z) ∩ H).Nonempty := by
    intro z w hw_H hw_not
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hclosed : ∀ x : V, Relation.ReflTransGen (AdjIn G H) z x → x ∈ compOf G H' z := by
      intro x hzx
      induction hzx with
      | refl => exact mem_compOf_self G H' z
      | @tail a b _ hadj ih =>
        by_contra hb_not
        rcases hadj with ⟨e, heH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hc : e ∈ cutEdges G (compOf G H' z) ∩ H :=
            Finset.mem_inter.mpr ⟨(mem_cutEdges_iff G _ e).mpr (Or.inl ⟨ih, hb_not⟩), heH⟩
          rw [hempty] at hc; exact Finset.notMem_empty e hc
        · have hc : e ∈ cutEdges G (compOf G H' z) ∩ H :=
            Finset.mem_inter.mpr ⟨(mem_cutEdges_iff G _ e).mpr (Or.inr ⟨hb_not, ih⟩), heH⟩
          rw [hempty] at hc; exact Finset.notMem_empty e hc
    exact hw_not (hclosed w ((mem_compOf_iff G H z w).mp hw_H))
  have hc1_ge2 : 2 ≤ (cutEdges G R₁ ∩ H).card :=
    two_le_card_cutEdges_inter_of_isEvenFactor hloop hEven (hcut_ne hconn hnot)
  have hy_H_u₂ : y ∈ compOf G H u₂ := by
    rw [compOf_eq_of_mem G H hconn]; exact mem_compOf_self G H y
  have hy_not_R₂ : y ∉ R₂ :=
    fun hy2 => Finset.disjoint_left.mp hdisj_R (mem_compOf_self G H' y) hy2
  have hc2_ge2 : 2 ≤ (cutEdges G R₂ ∩ H).card :=
    two_le_card_cutEdges_inter_of_isEvenFactor hloop hEven (hcut_ne hy_H_u₂ hy_not_R₂)
  have hunion_sub : (cutEdges G R₁ ∩ H) ∪ (cutEdges G R₂ ∩ H) ⊆ incidentEdges G u₁ ∩ H :=
    Finset.union_subset hsub₁ hsub₂
  have hcard4 : 4 ≤ (incidentEdges G u₁ ∩ H).card := by
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_cuts] at hle
    omega
  rcases hEven u₁ with h0 | h2 <;> omega

private lemma hasOddnessLe_four_of_avoiding_four_endpoints
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {r s p q : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q})
    {cr cs cp cq c₃ : ZMod 2 × ZMod 2}
    (hr : HasPartnerColor G φ r cr) (hs : HasPartnerColor G φ s cs)
    (hp : HasPartnerColor G φ p cp) (hq : HasPartnerColor G φ q cq)
    (hc₃ : c₃ ≠ 0) (hne_r : c₃ ≠ cr) (hne_s : c₃ ≠ cs) (hne_p : c₃ ≠ cp) (hne_q : c₃ ≠ cq) :
    HasOddnessLe G 4 := by
  have hcard2 : (zeroEdges φ).card = 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hle2 : (zeroEdges φ).card ≤ 2 := le_of_eq hcard2
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have havoid :
      ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0 := by
    intro v hv
    have hv' := hv
    rw [hD_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with (rfl | rfl) | (rfl | rfl)
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hr hc₃ hne_r
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hs hc₃ hne_s
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hp hc₃ hne_p
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hq hc₃ hne_q
  rcases hasOddnessLe_card_endpoints_of_avoiding_color hcubic hφ hle2 hc₃ havoid with ⟨F, hF, hcnt⟩
  refine ⟨F, hF, hcnt.trans ?_⟩
  calc
    (edgeEndpoints G (zeroEdges φ)).card ≤ 2 * (zeroEdges φ).card :=
      card_edgeEndpoints_le_two_mul G (zeroEdges φ)
    _ = 4 := by rw [hcard2]

private lemma kempeEdges_sdiff_eq_of_partner_avoid
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hle2 : (zeroEdges φ).card ≤ 2)
    {v : V} (hv : v ∈ edgeEndpoints G (zeroEdges φ))
    {cv a b : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv)
    (ha : a ≠ 0) (hb : b ≠ 0) (hac : a ≠ cv) (hbc : b ≠ cv) (S : Finset E) :
    (kempeEdges φ a b \ S) \ incidentEdges G v = kempeEdges φ a b \ S := by
  have ha0 := card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hcv ha hac
  have hb0 := card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hcv hb hbc
  rw [Finset.card_eq_zero] at ha0 hb0
  ext e
  simp only [Finset.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun hinc => ?_⟩⟩
  have hk := h.1
  simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rcases hk with hca | hcb
  · have hm : e ∈ incidentEdges G v ∩ colorEdges φ a :=
      Finset.mem_inter.mpr ⟨hinc, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hca⟩⟩
    rw [ha0] at hm; exact Finset.notMem_empty e hm
  · have hm : e ∈ incidentEdges G v ∩ colorEdges φ b :=
      Finset.mem_inter.mpr ⟨hinc, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcb⟩⟩
    rw [hb0] at hm; exact Finset.notMem_empty e hm

/-- Case I (`r_f ≤ 2`): one zero-edge has matching endpoint colors `(c₁, c₁)` and the other has
distinct endpoint colors `(c₂, c₃)`. -/
private lemma hasOddnessLe_four_of_same_edge_dup
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {r s p q : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q})
    {c₁ c₂ c₃ : ZMod 2 × ZMod 2}
    (hr : HasPartnerColor G φ r c₁) (hs : HasPartnerColor G φ s c₁)
    (hp : HasPartnerColor G φ p c₂) (hq : HasPartnerColor G φ q c₃)
    (h23 : c₂ ≠ c₃) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) :
    HasOddnessLe G 4 := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have hr_D : r ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hs_D : s ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  by_cases hconn : q ∈ compOf G (kempeEdges φ c₂ c₃) p
  · have hsdiff_eq :
        kempeEdges φ c₂ c₃ \ (incidentEdges G r ∪ incidentEdges G s) = kempeEdges φ c₂ c₃ := by
      have h1 : (kempeEdges φ c₂ c₃ \ ∅) \ incidentEdges G r = kempeEdges φ c₂ c₃ \ ∅ :=
        kempeEdges_sdiff_eq_of_partner_avoid hcubic hφ hle2 hr_D hr hp.1 hq.1 h12.symm h13.symm ∅
      have h2 :
          (kempeEdges φ c₂ c₃ \ incidentEdges G r) \ incidentEdges G s =
          kempeEdges φ c₂ c₃ \ incidentEdges G r :=
        kempeEdges_sdiff_eq_of_partner_avoid hcubic hφ hle2 hs_D hs hp.1 hq.1 h12.symm h13.symm
          (incidentEdges G r)
      simp only [Finset.sdiff_empty] at h1
      rw [sdiff_union_eq, h2, h1]
    rw [← hsdiff_eq, mem_compOf_iff] at hconn
    rcases nonempty_trail_of_reflTransGen G _ hconn with ⟨T⟩
    rcases hasOddnessLe_two_of_trail_between_zero_endpoints hcubic hφ he₁₂ hZ he₁_ep he₂_ep
      hp.1 hq.1 h23 hp hq hr hs h13 h13 T with ⟨F, hF, hcnt⟩
    exact ⟨F, hF, hcnt.trans (by norm_num)⟩
  · -- `q ∉ compOf ... p`, so `p ∉ compOf ... q`; swap `(c₂ ↔ c₃)` on `compOf ... q`
    have hp_not : p ∉ compOf G (kempeEdges φ c₂ c₃) q := by
      intro hp_in
      apply hconn
      rw [compOf_eq_of_mem G _ hp_in]
      exact mem_compOf_self G _ q
    let φ' := kempeSwapComponent G φ c₂ c₃ q
    have hφ' : IsCirculation G φ' := isCirculation_kempeSwapComponent hφ hp.1 hq.1 q
    have hZ' : zeroEdges φ' = ({e₁, e₂} : Finset E) := by
      rw [zeroEdges_kempeSwapComponent G φ hp.1 hq.1 q, hZ]
    have hswap_c₁ : kleinSwap c₂ c₃ c₁ = c₁ := kleinSwap_fix c₂ c₃ c₁ h12 h13
    have hswap_c₃ : kleinSwap c₂ c₃ c₃ = c₂ := by simp [kleinSwap, h23.symm]
    have hr' : HasPartnerColor G φ' r c₁ := by
      by_cases hr_in : r ∈ compOf G (kempeEdges φ c₂ c₃) q
      ·have h := hasPartnerColor_kempeSwapComponent_mem hp.1 hq.1 hr_in hr
       rwa [hswap_c₁] at h
      · exact hasPartnerColor_kempeSwapComponent_notMem c₂ c₃ hr_in hr
    have hs' : HasPartnerColor G φ' s c₁ := by
      by_cases hs_in : s ∈ compOf G (kempeEdges φ c₂ c₃) q
      · have h := hasPartnerColor_kempeSwapComponent_mem hp.1 hq.1 hs_in hs
        rwa [hswap_c₁] at h
      · exact hasPartnerColor_kempeSwapComponent_notMem c₂ c₃ hs_in hs
    have hp' : HasPartnerColor G φ' p c₂ :=
      hasPartnerColor_kempeSwapComponent_notMem c₂ c₃ hp_not hp
    have hq' : HasPartnerColor G φ' q c₂ := by
      have h := hasPartnerColor_kempeSwapComponent_mem hp.1 hq.1 (mem_compOf_self G _ q) hq
      rwa [hswap_c₃] at h
    exact hasOddnessLe_four_of_avoiding_four_endpoints hcubic hφ' he₁₂ hZ' he₁_ep he₂_ep
      hr' hs' hp' hq' hq.1 h13.symm h13.symm h23.symm h23.symm

/-- Case II (`r_f ≤ 2`): the duplicated partner color `c₁` appears once on `e₁` (`u₁`) and once on
`e₂` (`u₂`), while `x` on `e₁` has color `c₂` and `y` on `e₂` has color `c₃`. -/
private lemma hasOddnessLe_four_of_cross_edge_dup
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {u₁ x u₂ y : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {u₁, x})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {u₂, y})
    {c₁ c₂ c₃ : ZMod 2 × ZMod 2}
    (hu₁ : HasPartnerColor G φ u₁ c₁) (hx : HasPartnerColor G φ x c₂)
    (hu₂ : HasPartnerColor G φ u₂ c₁) (hy : HasPartnerColor G φ y c₃)
    (h23 : c₂ ≠ c₃) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) :
    HasOddnessLe G 4 := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hdisj_ep : Disjoint ({u₁, x} : Finset V) ({u₂, y} : Finset V) := by
    rw [← he₁_ep, ← he₂_ep]
    exact disjoint_endpoints_of_zeroEdges_pair hcubic hφ he₁₂ hZ
  have hu₁_y : u₁ ≠ y := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj_ep (Finset.mem_insert_self u₁ {x})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
  have hu₁_u₂ : u₁ ≠ u₂ := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj_ep (Finset.mem_insert_self u₁ {x})
      (Finset.mem_insert_self u₁ {y})
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({u₁, x} : Finset V) ∪ {u₂, y} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have hx_D : x ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  by_cases hconn : u₂ ∈ compOf G (kempeEdges φ c₁ c₃) y
  · have hconn' : u₂ ∈ compOf G (kempeEdges φ c₁ c₃ \ incidentEdges G u₁) y :=
      mem_compOf_sdiff_single_evenFactor hcubic.1
        (isEvenFactor_kempeEdges hcubic hφ hu₁.1 hy.1 h13) hu₁_y hu₁_u₂ hconn
    have hy_in : y ∈ compOf G (kempeEdges φ c₁ c₃ \ incidentEdges G u₁) u₂ := by
      rw [compOf_eq_of_mem G _ hconn']
      exact mem_compOf_self G _ y
    have hsdiff_eq :
        kempeEdges φ c₁ c₃ \ (incidentEdges G u₁ ∪ incidentEdges G x) =
        kempeEdges φ c₁ c₃ \ incidentEdges G u₁ := by
      rw [sdiff_union_eq]
      exact kempeEdges_sdiff_eq_of_partner_avoid hcubic hφ hle2 hx_D hx hu₁.1 hy.1 h12 h23.symm
        (incidentEdges G u₁)
    rw [← hsdiff_eq, mem_compOf_iff] at hy_in
    rcases nonempty_trail_of_reflTransGen G _ hy_in with ⟨T⟩
    rcases hasOddnessLe_two_of_trail_between_zero_endpoints hcubic hφ he₁₂ hZ he₁_ep he₂_ep
      hu₂.1 hy.1 h13 hu₂ hy hu₁ hx h13 h23 T with ⟨F, hF, hcnt⟩
    exact ⟨F, hF, hcnt.trans (by norm_num)⟩
  · let φ' := kempeSwapComponent G φ c₁ c₃ y
    have hφ' : IsCirculation G φ' := isCirculation_kempeSwapComponent hφ hu₁.1 hy.1 y
    have hZ' : zeroEdges φ' = ({e₁, e₂} : Finset E) := by
      rw [zeroEdges_kempeSwapComponent G φ hu₁.1 hy.1 y, hZ]
    have hswap_c₂ : kleinSwap c₁ c₃ c₂ = c₂ := kleinSwap_fix c₁ c₃ c₂ h12.symm h23
    have hswap_c₃ : kleinSwap c₁ c₃ c₃ = c₁ := by simp [kleinSwap, h13.symm]
    have hswap_c₁ : kleinSwap c₁ c₃ c₁ = c₃ := by simp [kleinSwap]
    have hx' : HasPartnerColor G φ' x c₂ := by
      by_cases hx_in : x ∈ compOf G (kempeEdges φ c₁ c₃) y
      · have h := hasPartnerColor_kempeSwapComponent_mem hu₁.1 hy.1 hx_in hx
        rwa [hswap_c₂] at h
      · exact hasPartnerColor_kempeSwapComponent_notMem c₁ c₃ hx_in hx
    have hu₂' : HasPartnerColor G φ' u₂ c₁ :=
      hasPartnerColor_kempeSwapComponent_notMem c₁ c₃ hconn hu₂
    have hy' : HasPartnerColor G φ' y c₁ := by
      have h := hasPartnerColor_kempeSwapComponent_mem hu₁.1 hy.1 (mem_compOf_self G _ y) hy
      rwa [hswap_c₃] at h
    by_cases hu₁_in : u₁ ∈ compOf G (kempeEdges φ c₁ c₃) y
    · have hu₁' : HasPartnerColor G φ' u₁ c₃ := by
        have h := hasPartnerColor_kempeSwapComponent_mem hu₁.1 hy.1 hu₁_in hu₁
        rwa [hswap_c₁] at h
      have hZ'_swap : zeroEdges φ' = ({e₂, e₁} : Finset E) := by
        rw [hZ', Finset.pair_comm]
      exact hasOddnessLe_four_of_same_edge_dup hcubic hφ' he₁₂.symm hZ'_swap he₂_ep he₁_ep
        hu₂' hy' hu₁' hx' h23.symm h13 h12
    · have hu₁' : HasPartnerColor G φ' u₁ c₁ :=
        hasPartnerColor_kempeSwapComponent_notMem c₁ c₃ hu₁_in hu₁
      exact hasOddnessLe_four_of_avoiding_four_endpoints hcubic hφ' he₁₂ hZ' he₁_ep he₂_ep
        hu₁' hx' hu₂' hy' hy.1 h13.symm h23.symm h13.symm h13.symm

private lemma four_nonzero_classify :
    ∀ cr cs cp cq : ZMod 2 × ZMod 2,
      cr ≠ 0 → cs ≠ 0 → cp ≠ 0 → cq ≠ 0 →
      (∃ c₃ : ZMod 2 × ZMod 2, c₃ ≠ 0 ∧ c₃ ≠ cr ∧ c₃ ≠ cs ∧ c₃ ≠ cp ∧ c₃ ≠ cq) ∨
      (cr = cs ∧ cp ≠ cq ∧ cr ≠ cp ∧ cr ≠ cq) ∨
      (cp = cq ∧ cr ≠ cs ∧ cp ≠ cr ∧ cp ≠ cs) ∨
      (cr = cp ∧ cs ≠ cq ∧ cr ≠ cs ∧ cr ≠ cq) ∨
      (cr = cq ∧ cs ≠ cp ∧ cr ≠ cs ∧ cr ≠ cp) ∨
      (cs = cp ∧ cr ≠ cq ∧ cs ≠ cr ∧ cs ≠ cq) ∨
      (cs = cq ∧ cr ≠ cp ∧ cs ≠ cr ∧ cs ≠ cp) := by
  intro cr cs cp cq hcr hcs hcp hcq
  by_cases hrs : cr = cs
  · by_cases hpq : cp = cq
    · rcases exists_nonzero_ne_pair cr cp with ⟨c₃, hc₃, h1, h2⟩
      exact Or.inl ⟨c₃, hc₃, h1, by rwa [← hrs], h2, by rwa [← hpq]⟩
    · by_cases hrp : cr = cp
      · rcases exists_nonzero_ne_pair cr cq with ⟨c₃, hc₃, h1, h2⟩
        exact Or.inl ⟨c₃, hc₃, h1, by rwa [← hrs], by rwa [← hrp], h2⟩
      · by_cases hrq : cr = cq
        · rcases exists_nonzero_ne_pair cr cp with ⟨c₃, hc₃, h1, h2⟩
          exact Or.inl ⟨c₃, hc₃, h1, by rwa [← hrs], h2, by rwa [← hrq]⟩
        · exact Or.inr (Or.inl ⟨hrs, hpq, hrp, hrq⟩)
  · by_cases hpq : cp = cq
    · by_cases hpr : cp = cr
      · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
        exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [hpr], by rwa [← hpq, hpr]⟩
      · by_cases hps : cp = cs
        · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
          exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [hps], by rwa [← hpq, hps]⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hpq, hrs, hpr, hps⟩))
    · by_cases hrp : cr = cp
      · by_cases hsq : cs = cq
        · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
          exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [← hrp], by rwa [← hsq]⟩
        · have hrq : cr ≠ cq := fun h => hpq (hrp.symm.trans h)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hrp, hsq, hrs, hrq⟩)))
      · by_cases hrq : cr = cq
        · by_cases hsp : cs = cp
          · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
            exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [← hsp], by rwa [← hrq]⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrq, hsp, hrs, hrp⟩))))
        · by_cases hsp : cs = cp
          · have hscq : cs ≠ cq := fun h => hpq (hsp.symm.trans h)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsp, hrq, Ne.symm hrs, hscq⟩)))))
          · have h4 : ∀ x : ZMod 2 × ZMod 2,
                x = 0 ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by decide
            have hsq : cs = cq := by
              rcases h4 cr with rfl | rfl | rfl | rfl <;>
              rcases h4 cs with rfl | rfl | rfl | rfl <;>
              rcases h4 cp with rfl | rfl | rfl | rfl <;>
              rcases h4 cq with rfl | rfl | rfl | rfl <;>
              tauto
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsq, hrp, Ne.symm hrs, hsp⟩)))))

/-- **Main Low-Flow-Resistance `2`-Factor Existence & Oddness Theorem (`r_f(G) ≤ 2 → HasOddnessLe G 4`)**:
every finite loopless cubic multigraph `G` with flow resistance `r_f(G) ≤ 2` admits an explicit
`2`-factor with at most `4` odd connected components (guaranteeing `2`-factor existence without
assuming `IsBridgeless G` or relying on the `oddness G = 0` fallback). -/
theorem hasOddnessLe_four_of_flowResistance_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 2) :
    HasOddnessLe G 4 := by
  by_cases hle1 : flowResistance G ≤ 1
  · rcases hasOddnessLe_two_of_flowResistance_le_one hcubic hle1 with ⟨F, hF, hle2⟩
    exact ⟨F, hF, hle2.trans (by norm_num)⟩
  · have hrf_le2 : HasFlowResistanceLe G 2 := (flowResistance_le_iff G 2).mp hrf
    rcases (hasFlowResistanceLe_iff_kleinFourZerosLe G 2).mp hrf_le2 with ⟨φ, hφ, hcard⟩
    have hcard2 : (zeroEdges φ).card = 2 := by
      by_contra hne2
      have hcard_le1 : (zeroEdges φ).card ≤ 1 := by omega
      have h1 : flowResistance G ≤ 1 :=
        (flowResistance_le_iff G 1).mpr ((hasFlowResistanceLe_iff_kleinFourZerosLe G 1).mpr
          ⟨φ, hφ, hcard_le1⟩)
      exact hle1 h1
    have hle2 : (zeroEdges φ).card ≤ 2 := le_of_eq hcard2
    rcases Finset.card_eq_two.mp hcard2 with ⟨e₁, e₂, he₁₂, hZ⟩
    let r := G.src e₁
    let s := G.dst e₁
    let p := G.src e₂
    let q := G.dst e₂
    have he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s} := rfl
    have he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q} := rfl
    have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
      rw [hZ, edgeEndpoints_pair_eq]
    have hr_D : r ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    have hs_D : s ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    have hp_D : p ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    have hq_D : q ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hr_D).2 with ⟨cr, hcr0, hcr2, _⟩
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hs_D).2 with ⟨cs, hcs0, hcs2, _⟩
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hp_D).2 with ⟨cp, hcp0, hcp2, _⟩
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hq_D).2 with ⟨cq, hcq0, hcq2, _⟩
    have hr : HasPartnerColor G φ r cr := ⟨hcr0, hcr2⟩
    have hs : HasPartnerColor G φ s cs := ⟨hcs0, hcs2⟩
    have hp : HasPartnerColor G φ p cp := ⟨hcp0, hcp2⟩
    have hq : HasPartnerColor G φ q cq := ⟨hcq0, hcq2⟩
    rcases four_nonzero_classify cr cs cp cq hcr0 hcs0 hcp0 hcq0 with
      ⟨c₃, hc₃, h1, h2, h3, h4⟩ |
      ⟨heq, hne, h1, h2⟩ | ⟨heq, hne, h1, h2⟩ |
      ⟨heq, hne, h1, h2⟩ | ⟨heq, hne, h1, h2⟩ |
      ⟨heq, hne, h1, h2⟩ | ⟨heq, hne, h1, h2⟩
    · exact hasOddnessLe_four_of_avoiding_four_endpoints hcubic hφ he₁₂ hZ he₁_ep he₂_ep
        hr hs hp hq hc₃ h1 h2 h3 h4
    · subst heq
      exact hasOddnessLe_four_of_same_edge_dup hcubic hφ he₁₂ hZ he₁_ep he₂_ep
        hr hs hp hq hne h1 h2
    · subst heq
      have hZ_swap : zeroEdges φ = ({e₂, e₁} : Finset E) := by rw [hZ, Finset.pair_comm]
      exact hasOddnessLe_four_of_same_edge_dup hcubic hφ he₁₂.symm hZ_swap he₂_ep he₁_ep
        hp hq hr hs hne h1 h2
    · subst heq
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_ep he₂_ep
        hr hs hp hq hne h1 h2
    · subst heq
      have he₂_swap : ({G.src e₂, G.dst e₂} : Finset V) = {q, p} := by
        rw [he₂_ep, Finset.pair_comm]
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_ep he₂_swap
        hr hs hq hp hne h1 h2
    · subst heq
      have he₁_swap : ({G.src e₁, G.dst e₁} : Finset V) = {s, r} := by
        rw [he₁_ep, Finset.pair_comm]
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_swap he₂_ep
        hs hr hp hq hne h1 h2
    · subst heq
      have he₁_swap : ({G.src e₁, G.dst e₁} : Finset V) = {s, r} := by
        rw [he₁_ep, Finset.pair_comm]
      have he₂_swap : ({G.src e₂, G.dst e₂} : Finset V) = {q, p} := by
        rw [he₂_ep, Finset.pair_comm]
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_swap he₂_swap
        hs hr hq hp hne h1 h2

/-- **Main Low-Flow-Resistance Theorem (`r_f(G) ≤ 2 → ω(G) ≤ 4`)**:
every finite loopless cubic graph `G` with flow resistance `r_f(G) ≤ 2` has oddness `ω(G) ≤ 4`. -/
theorem oddness_le_four_of_flowResistance_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 2) :
    oddness G ≤ 4 :=
  oddness_le_of_hasOddnessLe (hasOddnessLe_four_of_flowResistance_le_two hcubic hrf)

end TruthMines.Results.TutteFiveFlowConjecture

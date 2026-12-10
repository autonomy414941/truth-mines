import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.GroupTheory.PGroup
import TruthMines.MooreGraphDegree57.SpectralProjectors

/-!
# Geodetically Closed Subgraphs and Order-3 / Order-5 Fixed-Point Geometry

Proves the complete geodetic closed-subgraph classification for a degree-57 Moore graph
(`IsMooreGraph G 57`) together with the exact fixed-point and Petersen-orbit displacement
theorems for automorphisms of orders `3` and `5`:

1. `IsMooreGraph.geodetic_closed_classification`: every proper geodetically closed vertex set
   `F ⊂ V` (`F.card < 3250`) has `F.card ≤ 2`, is an induced star, or induces a regular
   diameter-2 Moore subgraph of degree `r ∈ {2, 3, 7}` (`F.card ∈ {5, 10, 50}`).
2. `IsMooreGraph.order3_fixSet_petersen`: every order-3 automorphism fixes an induced
   `10`-vertex `3`-regular (Petersen) subgraph (`a0 y = 10`).
3. `IsMooreGraph.order5_fixSet_card`: every order-5 automorphism has `a0 σ ∈ {0, 5, 50}`,
   and is `2`-regular on `fixSet σ` whenever `a0 σ = 5`.
4. `IsMooreGraph.petersen_order5_disp_card_eq_five`: every fixed-point-free order-5
   automorphism preserving an induced `10`-vertex `3`-regular subgraph `P₀` satisfies
   `|(P₀.filter fun u => G.Adj u (σ u))| = 5`.
-/

set_option autoImplicit false

namespace TruthMines.MooreGraphDegree57

open scoped BigOperators
open SimpleGraph

section GeodeticClassification

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Internal degree of `u` inside a finset `F : Finset V`. -/
def internalDeg (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (u : V) : ℕ :=
  (F.filter fun w => G.Adj u w).card

/-- A finset `F : Finset V` is geodetically closed in `G` if every common neighbor of two
distinct vertices of `F` lies in `F`. -/
def IsGeodeticallyClosed (G : SimpleGraph V) (F : Finset V) : Prop :=
  ∀ ⦃u v w : V⦄, u ∈ F → v ∈ F → u ≠ v → G.Adj u w → G.Adj v w → w ∈ F

private lemma internalDeg_pos_of_two_le_card (hG : IsMooreGraph G 57) {F : Finset V}
    (hclosed : IsGeodeticallyClosed G F) (hcard : 2 ≤ F.card) {u : V} (hu : u ∈ F) :
    1 ≤ internalDeg G F u := by
  obtain ⟨v, hvF, hvu⟩ : ∃ v ∈ F, v ≠ u := by
    have hpos : 0 < (F.erase u).card := by
      rw [Finset.card_erase_of_mem hu]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, Finset.mem_of_mem_erase hv, Finset.ne_of_mem_erase hv⟩
  by_cases hadj : G.Adj u v
  · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvF, hadj⟩⟩
  · obtain ⟨w, ⟨huw, hvw⟩, _⟩ := hG.unique_common hvu.symm hadj
    have hwF : w ∈ F := hclosed hu hvF hvu.symm huw hvw
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwF, huw⟩⟩

private lemma star_of_exists_internalDeg_eq_one (hG : IsMooreGraph G 57) {F : Finset V}
    (hclosed : IsGeodeticallyClosed G F) {ℓ : V} (hℓF : ℓ ∈ F)
    (hℓ1 : internalDeg G F ℓ = 1) :
    ∃ c ∈ F, F.card = 1 + internalDeg G F c ∧
      ∀ u ∈ F, u ≠ c → G.Adj c u ∧ internalDeg G F u = 1 := by
  obtain ⟨c, hc_sing⟩ := Finset.card_eq_one.mp hℓ1
  have hc_mem : c ∈ F.filter (fun w => G.Adj ℓ w) := by rw [hc_sing]; simp
  rw [Finset.mem_filter] at hc_mem
  rcases hc_mem with ⟨hcF, hℓc⟩
  have hadj_c : ∀ u ∈ F, u ≠ c → G.Adj c u := by
    intro u huF huc
    by_cases huℓ : u = ℓ
    · subst huℓ; exact G.adj_symm hℓc
    · have hnot : ¬ G.Adj ℓ u := by
        intro hℓu
        have : u ∈ F.filter (fun w => G.Adj ℓ w) := Finset.mem_filter.mpr ⟨huF, hℓu⟩
        rw [hc_sing, Finset.mem_singleton] at this
        exact huc this
      obtain ⟨w, ⟨hℓw, huw⟩, _⟩ := hG.unique_common (Ne.symm huℓ) hnot
      have hwF : w ∈ F := hclosed hℓF huF (Ne.symm huℓ) hℓw huw
      have hw_mem : w ∈ F.filter (fun z => G.Adj ℓ z) := Finset.mem_filter.mpr ⟨hwF, hℓw⟩
      rw [hc_sing, Finset.mem_singleton] at hw_mem
      subst hw_mem
      exact G.adj_symm huw
  have hdeg_one : ∀ u ∈ F, u ≠ c → internalDeg G F u = 1 := by
    intro u huF huc
    have hsing : F.filter (fun w => G.Adj u w) = {c} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨?_, fun hwc => ⟨hwc ▸ hcF, hwc ▸ G.adj_symm (hadj_c u huF huc)⟩⟩
      rintro ⟨hwF, huw⟩
      by_contra hwc
      exact hG.triangle_free (hadj_c u huF huc) huw (hadj_c w hwF hwc)
    dsimp only [internalDeg]
    rw [hsing, Finset.card_singleton]
  have hF_eq : F.erase c = F.filter (fun w => G.Adj c w) := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_filter]
    refine ⟨fun ⟨hwc, hwF⟩ => ⟨hwF, hadj_c w hwF hwc⟩, ?_⟩
    rintro ⟨hwF, hcw⟩
    exact ⟨(G.ne_of_adj hcw).symm, hwF⟩
  refine ⟨c, hcF, ?_, fun u huF huc => ⟨hadj_c u huF huc, hdeg_one u huF huc⟩⟩
  have hcard_er : (F.erase c).card + 1 = F.card := Finset.card_erase_add_one hcF
  rw [hF_eq] at hcard_er
  dsimp only [internalDeg]
  omega

private lemma internalDeg_le_of_not_adj (hG : IsMooreGraph G 57) {F : Finset V}
    (hclosed : IsGeodeticallyClosed G F) {x y : V} (hxF : x ∈ F) (hyF : y ∈ F)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    internalDeg G F x ≤ internalDeg G F y := by
  classical
  obtain ⟨z, ⟨hxz, hyz⟩, hz_uniq⟩ := hG.unique_common hxy hnadj
  have hzF : z ∈ F := hclosed hxF hyF hxy hxz hyz
  let Nx := F.filter fun w => G.Adj x w
  let Ny := F.filter fun w => G.Adj y w
  have hex_b : ∀ a ∈ Nx, a ≠ z → ∃ b ∈ Ny, G.Adj a b := by
    intro a ha haz
    rw [Finset.mem_filter] at ha
    rcases ha with ⟨haF, hxa⟩
    have hay : a ≠ y := fun h => hnadj (h ▸ hxa)
    have hnot_ay : ¬ G.Adj a y := fun hay_adj =>
      haz (hz_uniq a ⟨hxa, G.adj_symm hay_adj⟩)
    obtain ⟨b, ⟨hab, hyb⟩, _⟩ := hG.unique_common hay hnot_ay
    have hbF : b ∈ F := hclosed haF hyF hay hab hyb
    exact ⟨b, Finset.mem_filter.mpr ⟨hbF, hyb⟩, hab⟩
  let f : V → V := fun a =>
    if ha : a ∈ Nx ∧ a ≠ z then (hex_b a ha.1 ha.2).choose else z
  have hf_z : ∀ a : V, a = z → f a = z := by
    intro a haz
    have hc : ¬ (a ∈ Nx ∧ a ≠ z) := fun h => h.2 haz
    dsimp only [f]
    exact dite_eq_right_of_eq_false (eq_false hc)
  have hf_nz : ∀ (a : V) (ha : a ∈ Nx) (haz : a ≠ z), f a = (hex_b a ha haz).choose := by
    intro a ha haz
    have hc : a ∈ Nx ∧ a ≠ z := ⟨ha, haz⟩
    dsimp only [f]
    exact dite_eq_left_of_eq_true (eq_true hc)
  have hf_mem : ∀ a ∈ Nx, f a ∈ Ny := by
    intro a ha
    by_cases haz : a = z
    · rw [hf_z a haz]
      exact Finset.mem_filter.mpr ⟨hzF, hyz⟩
    · rw [hf_nz a ha haz]
      exact (hex_b a ha haz).choose_spec.1
  have hf_inj : Set.InjOn f (Nx : Set V) := by
    intro a₁ ha₁ a₂ ha₂ hfa
    by_cases h1 : a₁ = z <;> by_cases h2 : a₂ = z
    · rw [h1, h2]
    · exfalso
      have hf1 : f a₁ = z := hf_z a₁ h1
      have hf2_adj : G.Adj a₂ (f a₂) := by
        rw [hf_nz a₂ ha₂ h2]
        exact (hex_b a₂ ha₂ h2).choose_spec.2
      rw [← hfa, hf1] at hf2_adj
      exact hG.triangle_free (Finset.mem_filter.mp ha₂).2 hf2_adj hxz
    · exfalso
      have hf2 : f a₂ = z := hf_z a₂ h2
      have hf1_adj : G.Adj a₁ (f a₁) := by
        rw [hf_nz a₁ ha₁ h1]
        exact (hex_b a₁ ha₁ h1).choose_spec.2
      rw [hfa, hf2] at hf1_adj
      exact hG.triangle_free (Finset.mem_filter.mp ha₁).2 hf1_adj hxz
    · by_contra ha12
      have hb1 : G.Adj a₁ (f a₁) ∧ f a₁ ∈ Ny := by
        rw [hf_nz a₁ ha₁ h1]
        exact ⟨(hex_b a₁ ha₁ h1).choose_spec.2, (hex_b a₁ ha₁ h1).choose_spec.1⟩
      have hb2 : G.Adj a₂ (f a₂) := by
        rw [hf_nz a₂ ha₂ h2]
        exact (hex_b a₂ ha₂ h2).choose_spec.2
      rw [← hfa] at hb2
      have hxb : x ≠ f a₁ := by
        intro hEq
        have hyf : G.Adj y (f a₁) := (Finset.mem_filter.mp hb1.2).2
        rw [← hEq] at hyf
        exact hnadj (G.adj_symm hyf)
      exact hG.no_four_cycle hxb ha12 (Finset.mem_filter.mp ha₁).2 (G.adj_symm hb1.1)
        (Finset.mem_filter.mp ha₂).2 (G.adj_symm hb2)
  exact Finset.card_le_card_of_injOn f hf_mem hf_inj

/-- **Geodetic Closed-Subgraph Classification (`IsMooreGraph G 57`)**:
every proper geodetically closed vertex set `F` (`F.card < 3250`) has `F.card ≤ 2`,
is an induced star, or induces an `r`-regular Moore subgraph of degree `r ∈ {2, 3, 7}`
with `F.card = r^2 + 1`. -/
theorem IsMooreGraph.geodetic_closed_classification (hG : IsMooreGraph G 57)
    {F : Finset V} (hclosed : IsGeodeticallyClosed G F) (hlt : F.card < 3250) :
    F.card ≤ 2 ∨
    (∃ c ∈ F, F.card = 1 + internalDeg G F c ∧
      ∀ u ∈ F, u ≠ c → G.Adj c u ∧ internalDeg G F u = 1) ∨
    (∃ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 7) ∧ F.card = r * r + 1 ∧
      ∀ u ∈ F, internalDeg G F u = r) := by
  by_cases hle2 : F.card ≤ 2
  · exact Or.inl hle2
  have hge3 : 3 ≤ F.card := by omega
  by_cases hex1 : ∃ ℓ ∈ F, internalDeg G F ℓ = 1
  · rcases hex1 with ⟨ℓ, hℓF, hℓ1⟩
    exact Or.inr (Or.inl (star_of_exists_internalDeg_eq_one hG hclosed hℓF hℓ1))
  · push Not at hex1
    have hge2 : ∀ u ∈ F, 2 ≤ internalDeg G F u := by
      intro u huF
      have h1 := internalDeg_pos_of_two_le_card hG hclosed (by omega) huF
      have hne1 := hex1 u huF
      omega
    have hreg_eq : ∀ u ∈ F, ∀ v ∈ F, internalDeg G F u = internalDeg G F v := by
      intro u huF v hvF
      by_cases huv : u = v
      · rw [huv]
      by_cases hadj : G.Adj u v
      · have hex_nb : ∀ x ∈ F, ∀ y ∈ F, G.Adj x y → ∃ x' ∈ F, G.Adj x x' ∧ x' ≠ y := by
          intro x hxF y hyF hxy
          have hpos : 0 < ((F.filter fun w => G.Adj x w).erase y).card := by
            have hy_mem : y ∈ F.filter (fun w => G.Adj x w) := Finset.mem_filter.mpr ⟨hyF, hxy⟩
            rw [Finset.card_erase_of_mem hy_mem]
            have := hge2 x hxF
            dsimp only [internalDeg] at this
            omega
          obtain ⟨x', hx'⟩ := Finset.card_pos.mp hpos
          have hx'_mem := Finset.mem_of_mem_erase hx'
          rw [Finset.mem_filter] at hx'_mem
          exact ⟨x', hx'_mem.1, hx'_mem.2, Finset.ne_of_mem_erase hx'⟩
        obtain ⟨u', hu'F, huu', hu'v⟩ := hex_nb u huF v hvF hadj
        obtain ⟨v', hv'F, hvv', hv'u⟩ := hex_nb v hvF u huF (G.adj_symm hadj)
        have hu'v' : u' ≠ v' := by
          intro hEq
          rw [← hEq] at hvv'
          exact hG.triangle_free huu' (G.adj_symm hvv') hadj
        have hnadj_u'v' : ¬ G.Adj u' v' := by
          intro hadj'
          exact hG.no_four_cycle hv'u.symm hu'v huu' (G.adj_symm hadj') hadj (G.adj_symm hvv')
        obtain ⟨w, ⟨hu'w, hv'w⟩, _⟩ := hG.unique_common hu'v' hnadj_u'v'
        have hwF : w ∈ F := hclosed hu'F hv'F hu'v' hu'w hv'w
        have hnadj_uw : ¬ G.Adj u w := fun huw => hG.triangle_free huu' hu'w huw
        have hnadj_vw : ¬ G.Adj v w := fun hvw => hG.triangle_free hvv' hv'w hvw
        have huw_ne : u ≠ w := by
          intro hEq
          rw [← hEq] at hv'w
          exact hG.triangle_free hadj hvv' (G.adj_symm hv'w)
        have hvw_ne : v ≠ w := by
          intro hEq
          rw [← hEq] at hu'w
          exact hG.triangle_free (G.adj_symm hadj) huu' (G.adj_symm hu'w)
        have h1 : internalDeg G F u = internalDeg G F w :=
          le_antisymm
            (internalDeg_le_of_not_adj hG hclosed huF hwF huw_ne hnadj_uw)
            (internalDeg_le_of_not_adj hG hclosed hwF huF huw_ne.symm (fun h => hnadj_uw (G.adj_symm h)))
        have h2 : internalDeg G F v = internalDeg G F w :=
          le_antisymm
            (internalDeg_le_of_not_adj hG hclosed hvF hwF hvw_ne hnadj_vw)
            (internalDeg_le_of_not_adj hG hclosed hwF hvF hvw_ne.symm (fun h => hnadj_vw (G.adj_symm h)))
        exact h1.trans h2.symm
      · exact le_antisymm
          (internalDeg_le_of_not_adj hG hclosed huF hvF huv hadj)
          (internalDeg_le_of_not_adj hG hclosed hvF huF (Ne.symm huv) (fun h => hadj (G.adj_symm h)))
    obtain ⟨u₀, hu₀F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    let r : ℕ := internalDeg G F u₀
    have hr_ge2 : 2 ≤ r := hge2 u₀ hu₀F
    have hdeg_r : ∀ u ∈ F, internalDeg G F u = r := fun u huF => hreg_eq u huF u₀ hu₀F
    classical
    let H : SimpleGraph {x : V // x ∈ F} := G.induce (F : Set V)
    have hH : IsMooreGraph H r := by
      refine
        { nonempty := ⟨⟨u₀, hu₀F⟩⟩
          two_le_deg := hr_ge2
          regular := ?_
          triangle_free := fun a b c hab hbc => hG.triangle_free hab hbc
          unique_common := ?_ }
      · intro a
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hbij : (H.neighborFinset a).image Subtype.val = F.filter (fun w => G.Adj a.1 w) := by
          ext w
          simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rintro ⟨b, hadj, rfl⟩
            exact ⟨b.2, hadj⟩
          · rintro ⟨hwF, hadj⟩
            exact ⟨⟨w, hwF⟩, hadj, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij]
        exact hdeg_r a.1 a.2
      · intro a b hab hnadj
        have habV : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        obtain ⟨w, ⟨haw, hbw⟩, hw_uniq⟩ := hG.unique_common habV hnadj
        have hwF : w ∈ F := hclosed a.2 b.2 habV haw hbw
        refine ⟨⟨w, hwF⟩, ⟨haw, hbw⟩, ?_⟩
        intro z hz
        exact Subtype.ext (hw_uniq z.1 hz)
    have hcardF : F.card = r * r + 1 := by
      have hc := hH.card_vertices
      rw [Fintype.card_coe] at hc
      exact hc
    have hr_mem := hH.degree_mem
    have hr_ne57 : r ≠ 57 := by
      intro hr57
      rw [hr57] at hcardF
      omega
    have hr237 : r = 2 ∨ r = 3 ∨ r = 7 := by
      rcases hr_mem with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hr_ne57 h)
    exact Or.inr (Or.inr ⟨r, hr237, hcardF, hdeg_r⟩)

end GeodeticClassification

/-! ### 2. Order-3 Petersen fixed set, order-5 fixed-set dichotomy, and Petersen 5-cycles -/

section Order3AndOrder5

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem IsMooreGraph.fixSet_geodeticallyClosed {d : ℕ} (hG : IsMooreGraph G d) (g : G ≃g G) :
    IsGeodeticallyClosed G (fixSet g) := by
  intro u v w hu hv huv huw hvw
  have hu' : g u = u := (Finset.mem_filter.mp hu).2
  have hv' : g v = v := (Finset.mem_filter.mp hv).2
  have hnadj : ¬ G.Adj u v := hG.triangle_free huw (G.adj_symm hvw)
  obtain ⟨z, _, hz_uniq⟩ := hG.unique_common huv hnadj
  have hgw_u : G.Adj u (g w) := by
    have := g.map_rel_iff.mpr huw
    rwa [hu'] at this
  have hgw_v : G.Adj v (g w) := by
    have := g.map_rel_iff.mpr hvw
    rwa [hv'] at this
  have hw_eq : g w = w := (hz_uniq (g w) ⟨hgw_u, hgw_v⟩).trans (hz_uniq w ⟨huw, hvw⟩).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq⟩

lemma fixSet_card_lt_of_ne_one (hG : IsMooreGraph G 57) {g : G ≃g G} (hg : g ≠ 1) :
    (fixSet g).card < 3250 := by
  have hex : ∃ v : V, g v ≠ v := by
    by_contra h
    push Not at h
    apply hg
    ext v
    exact h v
  rcases hex with ⟨v, hv⟩
  have hnotin : v ∉ fixSet g := by simp [fixSet, hv]
  have hle : (fixSet g).card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ (fixSet g)
  have hne : (fixSet g).card ≠ (Finset.univ : Finset V).card := by
    intro heq
    have huniv : fixSet g = Finset.univ := Finset.eq_univ_of_card (fixSet g) heq
    exact hnotin (huniv ▸ Finset.mem_univ v)
  have hlt : (fixSet g).card < (Finset.univ : Finset V).card := lt_of_le_of_ne hle hne
  simpa [hG.card_vertices_57] using hlt

private def zmodAutHom {m : ℕ} [NeZero m] (σ : G ≃g G) (hσm : σ ^ m = 1) :
    Multiplicative (ZMod m) →* (G ≃g G) where
  toFun x := σ ^ (Multiplicative.toAdd x).val
  map_one' := by
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod m))).val = 0 := ZMod.val_zero
    rw [h0, pow_zero]
  map_mul' x y := by
    have hpow_mod : ∀ a : ℕ, σ ^ (a % m) = σ ^ a := by
      intro a
      conv_rhs => rw [← Nat.div_add_mod a m]
      rw [pow_add, pow_mul, hσm, one_pow, one_mul]
    change σ ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      σ ^ (Multiplicative.toAdd x).val * σ ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, hpow_mod, pow_add]

@[ext]
private structure InvElem {V : Type*} {G : SimpleGraph V} {m : ℕ} (σ : G ≃g G)
    (_hσm : σ ^ m = 1) (T : Finset V)
    (_hpow : ∀ (n : ℕ), ∀ x ∈ T, (σ ^ n) x ∈ T) where
  val : V
  mem : val ∈ T

private instance {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    (σ : G ≃g G) (hσm : σ ^ m = 1) (T : Finset V)
    (hpow : ∀ (n : ℕ), ∀ x ∈ T, (σ ^ n) x ∈ T) :
    Fintype (InvElem σ hσm T hpow) :=
  Fintype.ofEquiv {x : V // x ∈ T}
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (σ : G ≃g G) (hσm : σ ^ m = 1) (T : Finset V)
    (hpow : ∀ (n : ℕ), ∀ x ∈ T, (σ ^ n) x ∈ T) :
    MulAction (Multiplicative (ZMod m)) (InvElem σ hσm T hpow) where
  smul g x := ⟨(σ ^ (Multiplicative.toAdd g).val) x.val,
    hpow (Multiplicative.toAdd g).val x.val x.mem⟩
  one_smul x := by
    ext
    change (zmodAutHom σ hσm 1) x.val = x.val
    rw [(zmodAutHom σ hσm).map_one]
    rfl
  mul_smul g₁ g₂ x := by
    ext
    change (zmodAutHom σ hσm (g₁ * g₂)) x.val =
      (zmodAutHom σ hσm g₁) ((zmodAutHom σ hσm g₂) x.val)
    rw [(zmodAutHom σ hσm).map_mul]
    rfl

omit [DecidableRel G.Adj] in
private lemma prime_order_dvd_card_of_inv_no_fix {p : ℕ} [Fact p.Prime]
    (σ : G ≃g G) (hord : orderOf σ = p) (T : Finset V)
    (hinv : ∀ x ∈ T, σ x ∈ T) (hnofix : ∀ x ∈ T, σ x ≠ x) :
    p ∣ T.card := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hσp : σ ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have hpow_inv : ∀ (n : ℕ), ∀ x ∈ T, (σ ^ n) x ∈ T := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', RelIso.mul_apply]
      exact hinv _ (ih x hx)
  have hpG : IsPGroup p (Multiplicative (ZMod p)) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]
  have hmod := hpG.card_modEq_card_fixedPoints (InvElem σ hσp T hpow_inv)
  have hcard_inv : Nat.card (InvElem σ hσp T hpow_inv) = T.card := by
    rw [Nat.card_eq_fintype_card]
    have heq : Fintype.card (InvElem σ hσp T hpow_inv) = Fintype.card {x : V // x ∈ T} :=
      Fintype.card_congr
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_coe]
  have hfix_zero :
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p)) (InvElem σ hσp T hpow_inv)) = 0 := by
    have hempty :
        IsEmpty (MulAction.fixedPoints (Multiplicative (ZMod p)) (InvElem σ hσp T hpow_inv)) := by
      refine ⟨fun x => ?_⟩
      have hx := x.2 (Multiplicative.ofAdd (1 : ZMod p))
      have hval1 : ((1 : ZMod p)).val = 1 := by
        have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
        exact ZMod.val_one p
      have hσx : σ x.1.val = x.1.val := by
        have h1 := congrArg InvElem.val hx
        change (σ ^ ((1 : ZMod p)).val) x.1.val = x.1.val at h1
        rwa [hval1, pow_one] at h1
      exact hnofix x.1.val x.1.mem hσx
    exact Nat.card_eq_zero.mpr (Or.inl hempty)
  rw [hcard_inv, hfix_zero] at hmod
  exact Nat.modEq_zero_iff_dvd.mp hmod

/-- **Order-3 Automorphism Petersen Pin**: every order-3 automorphism `y` of a degree-57
Moore graph fixes exactly `10` vertices (`a0 y = 10`), inducing a `3`-regular subgraph. -/
theorem IsMooreGraph.order3_fixSet_petersen (hG : IsMooreGraph G 57) {y : G ≃g G}
    (hy : orderOf y = 3) :
    (fixSet y).card = 10 ∧ ∀ u ∈ fixSet y, internalDeg G (fixSet y) u = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hy_ne1 : y ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hy; omega
  have hy3 : y ^ 3 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
  have hy2_ne1 : y ^ 2 ≠ 1 := by
    intro h2
    have hdvd : 3 ∣ 2 := hy ▸ orderOf_dvd_of_pow_eq_one h2
    omega
  have hy2_ord : orderOf (y ^ 2) = 3 := by
    have hdvd : orderOf (y ^ 2) ∣ 3 :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hy3, one_pow])
    have hne1 : orderOf (y ^ 2) ≠ 1 := fun h1 => hy2_ne1 (orderOf_eq_one_iff.mp h1)
    rcases (Nat.dvd_prime (by decide)).mp hdvd with h1 | h3
    · exact False.elim (hne1 h1)
    · exact h3
  have ha0_y2 : a0 (y ^ 2) = a0 y := (hG.a0_a1_pow_coprime y (by norm_num) hy3 (by decide)).1
  have ha1_y : a1 G y = 0 := hG.a1_eq_zero_of_orderOf_eq_three y hy
  have ha1_y2 : a1 G (y ^ 2) = 0 := hG.a1_eq_zero_of_orderOf_eq_three (y ^ 2) hy2_ord
  let ψ : Multiplicative (ZMod 3) →* (G ≃g G) := zmodAutHom y hy3
  obtain ⟨m, hm⟩ := hG.subgroup_neg8_trace_eq_nat ψ
  have hcard3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hsum3 : (∑ h : Multiplicative (ZMod 3), (7 * (a0 (ψ h) : ℤ) - (a1 G (ψ h) : ℤ) + 50)) =
      ∑ i : Fin 3, (7 * (a0 (y ^ (i : ℕ)) : ℤ) - (a1 G (y ^ (i : ℕ)) : ℤ) + 50) := by
    symm
    refine Fintype.sum_equiv ((ZMod.finEquiv 3).toEquiv.trans Multiplicative.ofAdd) _ _ ?_
    intro i
    fin_cases i <;> rfl
  rw [hsum3, hcard3, Fin.sum_univ_three] at hm
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at hm
  have ha0_1 : a0 (1 : G ≃g G) = 3250 := by
    dsimp only [a0, fixSet]
    have : (Finset.univ.filter fun v : V => (1 : G ≃g G) v = v) = Finset.univ := by
      ext v; simp
    rw [this, Finset.card_univ, hG.card_vertices_57]
  have ha1_1 : a1 G (1 : G ≃g G) = 0 := by
    dsimp only [a1, dispSet]
    have : (Finset.univ.filter fun v : V => G.Adj v (((1 : G ≃g G) ^ 1) v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ h
      simp at h
    rw [this, Finset.card_empty]
  rw [ha0_1, ha1_1, ha0_y2, ha1_y, ha1_y2] at hm
  have hmod45 : (a0 y) % 45 = 10 := by omega
  have hlt : (fixSet y).card < 3250 := fixSet_card_lt_of_ne_one hG hy_ne1
  have ha0_def : (fixSet y).card = a0 y := rfl
  rcases hG.geodetic_closed_classification (hG.fixSet_geodeticallyClosed y) hlt with
    hle2 | ⟨c, hcF, hcard_star, hstar⟩ | ⟨r, hr237, hcard_moore, hreg⟩
  · omega
  · exfalso
    have hge2 : 2 ≤ (fixSet y).card := by omega
    have hpos : 0 < ((fixSet y).erase c).card := by
      rw [Finset.card_erase_of_mem hcF]; omega
    obtain ⟨ℓ, hℓ_er⟩ := Finset.card_pos.mp hpos
    have hℓF := Finset.mem_of_mem_erase hℓ_er
    have hℓc := Finset.ne_of_mem_erase hℓ_er
    obtain ⟨hcℓ, hdegℓ⟩ := hstar ℓ hℓF hℓc
    let T := (G.neighborFinset ℓ).erase c
    have hT_card : T.card = 56 := by
      have hc_mem : c ∈ G.neighborFinset ℓ :=
        (G.mem_neighborFinset _ _).mpr (G.adj_symm hcℓ)
      rw [Finset.card_erase_of_mem hc_mem, SimpleGraph.card_neighborFinset_eq_degree, hG.regular ℓ]
    have hℓ_fix : y ℓ = ℓ := (Finset.mem_filter.mp hℓF).2
    have hc_fix : y c = c := (Finset.mem_filter.mp hcF).2
    have hT_inv : ∀ x ∈ T, y x ∈ T := by
      intro x hx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx ⊢
      refine ⟨?_, ?_⟩
      · intro hyx
        apply hx.1
        apply y.injective
        rw [hyx, hc_fix]
      · have := y.map_rel_iff.mpr hx.2
        rwa [hℓ_fix] at this
    have hT_nofix : ∀ x ∈ T, y x ≠ x := by
      intro x hx hyx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      have hxF : x ∈ fixSet y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
      have hsub : ({c, x} : Finset V) ⊆ (fixSet y).filter (fun w => G.Adj ℓ w) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hcF, G.adj_symm hcℓ⟩
        · exact Finset.mem_filter.mpr ⟨hxF, hx.2⟩
      have h2 : 2 ≤ internalDeg G (fixSet y) ℓ := by
        have hc2 : ({c, x} : Finset V).card = 2 := Finset.card_pair hx.1.symm
        calc 2 = ({c, x} : Finset V).card := hc2.symm
          _ ≤ ((fixSet y).filter (fun w => G.Adj ℓ w)).card := Finset.card_le_card hsub
      omega
    have hdvd56 : 3 ∣ T.card := prime_order_dvd_card_of_inv_no_fix y hy T hT_inv hT_nofix
    rw [hT_card] at hdvd56
    omega
  · rcases hr237 with rfl | rfl | rfl
    · omega
    · exact ⟨hcard_moore, hreg⟩
    · omega

/-- **Order-5 Fixed-Set Dichotomy**: every order-5 automorphism `σ` of a degree-57 Moore
graph has `(fixSet σ).card ∈ {0, 5, 50}`, and is `2`-regular on `fixSet σ` when `card = 5`. -/
theorem IsMooreGraph.order5_fixSet_card (hG : IsMooreGraph G 57) {σ : G ≃g G}
    (hσ : orderOf σ = 5) :
    (fixSet σ).card = 0 ∨
    ((fixSet σ).card = 5 ∧ ∀ u ∈ fixSet σ, internalDeg G (fixSet σ) u = 2) ∨
    (fixSet σ).card = 50 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hσ_ne1 : σ ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hσ; omega
  have hcomp_inv : ∀ x ∈ (Finset.univ \ fixSet σ), σ x ∈ (Finset.univ \ fixSet σ) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, fixSet, Finset.mem_filter] at hx ⊢
    intro hσx
    exact hx (σ.injective hσx)
  have hcomp_nofix : ∀ x ∈ (Finset.univ \ fixSet σ), σ x ≠ x := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, fixSet, Finset.mem_filter] at hx
    exact hx
  have hdvd_comp : 5 ∣ (Finset.univ \ fixSet σ).card :=
    prime_order_dvd_card_of_inv_no_fix σ hσ _ hcomp_inv hcomp_nofix
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hG.card_vertices_57] at hdvd_comp
  have hle_3250 : (fixSet σ).card ≤ 3250 := by
    simpa [hG.card_vertices_57] using Finset.card_le_univ (fixSet σ)
  have hdvd5 : 5 ∣ (fixSet σ).card := by omega
  by_cases h0 : (fixSet σ).card = 0
  · exact Or.inl h0
  have hlt : (fixSet σ).card < 3250 := fixSet_card_lt_of_ne_one hG hσ_ne1
  have hnb_dvd : ∀ u ∈ fixSet σ, 5 ∣ (57 - internalDeg G (fixSet σ) u) := by
    intro u huF
    have hu_fix : σ u = u := (Finset.mem_filter.mp huF).2
    let T := G.neighborFinset u \ (fixSet σ).filter (fun w => G.Adj u w)
    have hsub : (fixSet σ).filter (fun w => G.Adj u w) ⊆ G.neighborFinset u := by
      intro w hw
      exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw).2
    have hT_card : T.card = 57 - internalDeg G (fixSet σ) u := by
      rw [Finset.card_sdiff_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree, hG.regular u]
      rfl
    have hT_inv : ∀ x ∈ T, σ x ∈ T := by
      intro x hx
      simp only [T, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        fixSet, Finset.mem_univ, true_and] at hx ⊢
      have hadj' : G.Adj u (σ x) := by
        have := σ.map_rel_iff.mpr hx.1
        rwa [hu_fix] at this
      refine ⟨hadj', ?_⟩
      rintro ⟨hσx, _⟩
      exact hx.2 ⟨σ.injective hσx, hx.1⟩
    have hT_nofix : ∀ x ∈ T, σ x ≠ x := by
      intro x hx hfx
      simp only [T, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        fixSet, Finset.mem_univ, true_and] at hx
      exact hx.2 ⟨hfx, hx.1⟩
    rw [← hT_card]
    exact prime_order_dvd_card_of_inv_no_fix σ hσ T hT_inv hT_nofix
  rcases hG.geodetic_closed_classification (hG.fixSet_geodeticallyClosed σ) hlt with
    hle2 | ⟨c, hcF, hcard_star, _⟩ | ⟨r, hr237, hcard_moore, hreg⟩
  · omega
  · have h5c := hnb_dvd c hcF
    have hle57 : internalDeg G (fixSet σ) c ≤ 57 := by
      have hsub : (fixSet σ).filter (fun w => G.Adj c w) ⊆ G.neighborFinset c :=
        fun w hw => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw).2
      calc internalDeg G (fixSet σ) c
          ≤ (G.neighborFinset c).card := Finset.card_le_card hsub
        _ = 57 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG.regular c]
    omega
  · rcases hr237 with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨hcard_moore, hreg⟩)
    · exfalso
      obtain ⟨u₀, hu₀F⟩ := Finset.card_pos.mp (by omega : 0 < (fixSet σ).card)
      have h5u := hnb_dvd u₀ hu₀F
      rw [hreg u₀ hu₀F] at h5u
      omega
    · exact Or.inr (Or.inr hcard_moore)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma pow5_orbit_inj {σ : G ≃g G} (hσ5 : σ ^ 5 = 1) {u : V} (hnofix : σ u ≠ u) :
    Function.Injective (fun i : Fin 5 => (σ ^ (i : ℕ)) u) := by
  have hpow_fix : ∀ (f : G ≃g G) (x : V), f x = x → ∀ k : ℕ, (f ^ k) x = x := by
    intro f x hx k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hx]
  have hno_d : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → (σ ^ d) u ≠ u := by
    intro d hd1 hd4 hdu
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hnofix (by simpa using hdu)
    · have h6 : ((σ ^ 2) ^ 3) u = u := hpow_fix (σ ^ 2) u hdu 3
      rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, hσ5, pow_one, one_mul] at h6
      exact hnofix h6
    · have h6 : ((σ ^ 3) ^ 2) u = u := hpow_fix (σ ^ 3) u hdu 2
      rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_add, hσ5, pow_one, one_mul] at h6
      exact hnofix h6
    · have h16 : ((σ ^ 4) ^ 4) u = u := hpow_fix (σ ^ 4) u hdu 4
      rw [← pow_mul, show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, hσ5, one_pow,
        pow_one, one_mul] at h16
      exact hnofix h16
  intro i j hij
  by_contra hne
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this hij.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt)
      (fun h => hne (Fin.ext h.symm)))
  have hstep := congrArg (fun x => (σ ^ (5 - (j : ℕ))) x) hij
  simp only [← RelIso.mul_apply, ← pow_add] at hstep
  have h5j : 5 - (j : ℕ) + (j : ℕ) = 5 := Nat.sub_add_cancel (le_of_lt j.isLt)
  rw [h5j, hσ5] at hstep
  exact hno_d (5 - (j : ℕ) + (i : ℕ)) (by omega) (by omega) (by simpa using hstep)

/-- **Petersen Fixed-Point-Free Order-5 Displacement Theorem**:
if `P₀ : Finset V` is an induced `10`-vertex `3`-regular subgraph of `IsMooreGraph G 57`
and `σ : G ≃g G` satisfies `σ ^ 5 = 1` and acts fixed-point-freely on `P₀`, then
`|(P₀.filter fun u => G.Adj u (σ u))| = 5`. -/
theorem IsMooreGraph.petersen_order5_disp_card_eq_five (hG : IsMooreGraph G 57)
    {P₀ : Finset V} (hcard : P₀.card = 10)
    (hreg : ∀ u ∈ P₀, internalDeg G P₀ u = 3)
    {σ : G ≃g G} (hσ5 : σ ^ 5 = 1)
    (hinv : ∀ u ∈ P₀, σ u ∈ P₀)
    (hnofix : ∀ u ∈ P₀, σ u ≠ u) :
    (P₀.filter fun u => G.Adj u (σ u)).card = 5 := by
  have hpow_mem : ∀ k : ℕ, ∀ u ∈ P₀, (σ ^ k) u ∈ P₀ := by
    intro k
    induction k with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      rw [pow_succ', RelIso.mul_apply]
      exact hinv _ (ih u hu)
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < P₀.card)
  let O₀ : Finset V := Finset.univ.image (fun i : Fin 5 => (σ ^ (i : ℕ)) u₀)
  have hO₀_sub : O₀ ⊆ P₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hpow_mem i u₀ hu₀
  have hO₀_card : O₀.card = 5 := by
    rw [Finset.card_image_of_injective _ (pow5_orbit_inj hσ5 (hnofix u₀ hu₀)), Finset.card_fin]
  let O₁ : Finset V := P₀ \ O₀
  have hO₁_card : O₁.card = 5 := by
    rw [Finset.card_sdiff_of_subset hO₀_sub, hcard, hO₀_card]
  have hdisj : Disjoint O₀ O₁ := Finset.disjoint_sdiff
  have hunion : P₀ = O₀ ∪ O₁ := (Finset.union_sdiff_of_subset hO₀_sub).symm
  obtain ⟨u₁, hu₁O₁⟩ := Finset.card_pos.mp (by omega : 0 < O₁.card)
  have hu₁ : u₁ ∈ P₀ := (Finset.mem_sdiff.mp hu₁O₁).1
  have hO₀_inv : ∀ x ∈ O₀, σ x ∈ O₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨((i : ℕ) + 1) % 5, Nat.mod_lt _ (by norm_num)⟩, Finset.mem_univ _, ?_⟩
    have hdiv := Nat.div_add_mod ((i : ℕ) + 1) 5
    have hpow_eq : σ ^ ((i : ℕ) + 1) = σ ^ (((i : ℕ) + 1) % 5) := by
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul, hσ5, one_pow, one_mul]
    rw [← hpow_eq, pow_succ', RelIso.mul_apply]
  have hO₁_eq : O₁ = Finset.univ.image (fun i : Fin 5 => (σ ^ (i : ℕ)) u₁) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Finset.mem_sdiff]
      refine ⟨hpow_mem i u₁ hu₁, ?_⟩
      intro hmem0
      have hback : ((σ ^ (5 - (i : ℕ))) ((σ ^ (i : ℕ)) u₁)) ∈ O₀ := by
        have hiter : ∀ m : ℕ, ∀ z ∈ O₀, (σ ^ m) z ∈ O₀ := by
          intro m
          induction m with
          | zero => intro z hz; simpa using hz
          | succ m ih => intro z hz; rw [pow_succ', RelIso.mul_apply]; exact hO₀_inv _ (ih z hz)
        exact hiter (5 - (i : ℕ)) _ hmem0
      rw [← RelIso.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt i.isLt), hσ5] at hback
      exact (Finset.mem_sdiff.mp hu₁O₁).2 (by simpa using hback)
    · rw [Finset.card_image_of_injective _ (pow5_orbit_inj hσ5 (hnofix u₁ hu₁)), Finset.card_fin,
        hO₁_card]
  -- Internal degree dichotomy on a 5-cycle orbit: 0 or 2
  have horbit_dich : ∀ u ∈ P₀,
      let O := Finset.univ.image (fun i : Fin 5 => (σ ^ (i : ℕ)) u)
      ((∀ x ∈ O, internalDeg G O x = 0) ∧ (O.filter fun x => G.Adj x (σ x)).card = 0) ∨
      ((∀ x ∈ O, internalDeg G O x = 2) ∧ G.Adj u (σ u) ∧
        (O.filter fun x => G.Adj x (σ x)).card = 5) ∨
      ((∀ x ∈ O, internalDeg G O x = 2) ∧ G.Adj u ((σ ^ 2) u) ∧
        (O.filter fun x => G.Adj x (σ x)).card = 0) := by
    intro u hu O
    have hinj := pow5_orbit_inj hσ5 (hnofix u hu)
    have hO_card : O.card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hpow_mod : ∀ a : ℕ, σ ^ a = σ ^ (a % 5) := by
      intro a
      conv_lhs => rw [← Nat.div_add_mod a 5]
      rw [pow_add, pow_mul, hσ5, one_pow, one_mul]
    have hadj4 : G.Adj u ((σ ^ 4) u) ↔ G.Adj u (σ u) := by
      have h1 : G.Adj u ((σ ^ 4) u) ↔ G.Adj (σ u) (σ ((σ ^ 4) u)) := σ.map_rel_iff.symm
      have h2 : σ ((σ ^ 4) u) = u := by
        change (σ * σ ^ 4) u = u
        rw [← pow_succ', hσ5]; rfl
      rw [h1, h2, G.adj_comm]
    have hadj3 : G.Adj u ((σ ^ 3) u) ↔ G.Adj u ((σ ^ 2) u) := by
      have h1 : G.Adj u ((σ ^ 3) u) ↔ G.Adj ((σ ^ 2) u) ((σ ^ 2) ((σ ^ 3) u)) :=
        (σ ^ 2).map_rel_iff.symm
      have h2 : (σ ^ 2) ((σ ^ 3) u) = u := by
        change (σ ^ 2 * σ ^ 3) u = u
        rw [← pow_add, hσ5]; rfl
      rw [h1, h2, G.adj_comm]
    have hnot_both : ¬ (G.Adj u (σ u) ∧ G.Adj u ((σ ^ 2) u)) := by
      rintro ⟨h1, h2⟩
      have h12 : G.Adj (σ u) ((σ ^ 2) u) := by
        rw [sq, RelIso.mul_apply]
        exact σ.map_rel_iff.mpr h1
      exact hG.triangle_free h1 h12 h2
    have hdeg_inv : ∀ i : Fin 5, internalDeg G O ((σ ^ (i : ℕ)) u) = internalDeg G O u := by
      intro i
      dsimp only [internalDeg]
      have hbij : (O.filter fun w => G.Adj u w).image (σ ^ (i : ℕ)) =
          O.filter (fun w => G.Adj ((σ ^ (i : ℕ)) u) w) := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rintro ⟨z, ⟨hzO, huz⟩, rfl⟩
          rcases Finset.mem_image.mp hzO with ⟨j, _, rfl⟩
          refine ⟨Finset.mem_image.mpr ⟨⟨((i : ℕ) + (j : ℕ)) % 5, Nat.mod_lt _ (by norm_num)⟩,
            Finset.mem_univ _, ?_⟩, (σ ^ (i : ℕ)).map_rel_iff.mpr huz⟩
          rw [← hpow_mod ((i : ℕ) + (j : ℕ)), pow_add, RelIso.mul_apply]
        · rintro ⟨hwO, hadjw⟩
          rcases Finset.mem_image.mp hwO with ⟨j, _, rfl⟩
          let k : ℕ := ((j : ℕ) + 5 - (i : ℕ)) % 5
          have hk_eq : (σ ^ (i : ℕ)) ((σ ^ k) u) = (σ ^ (j : ℕ)) u := by
            rw [← RelIso.mul_apply, ← pow_add, hpow_mod ((i : ℕ) + k)]
            have hmod : ((i : ℕ) + k) % 5 = (j : ℕ) := by
              dsimp only [k]
              have := i.isLt; have := j.isLt; omega
            rw [hmod]
          refine ⟨(σ ^ k) u, ⟨Finset.mem_image.mpr ⟨⟨k, Nat.mod_lt _ (by norm_num)⟩,
            Finset.mem_univ _, rfl⟩, ?_⟩, hk_eq⟩
          rw [← hk_eq] at hadjw
          exact (σ ^ (i : ℕ)).map_rel_iff.mp hadjw
      rw [← hbij, Finset.card_image_of_injective _ (σ ^ (i : ℕ)).injective]
    by_cases h1 : G.Adj u (σ u)
    · have hnot2 : ¬ G.Adj u ((σ ^ 2) u) := fun h2 => hnot_both ⟨h1, h2⟩
      have hN : O.filter (fun w => G.Adj u w) = {σ u, (σ ^ 4) u} := by
        ext w
        simp only [O, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨i, rfl⟩, hadj⟩
          fin_cases i
          · exact False.elim (G.loopless.irrefl u (by simp at hadj))
          · exact Or.inl (by simp)
          · exact False.elim (hnot2 hadj)
          · exact False.elim (hnot2 (hadj3.mp hadj))
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨1, by simp⟩, h1⟩
          · exact ⟨⟨4, rfl⟩, hadj4.mpr h1⟩
      have hdeg2 : internalDeg G O u = 2 := by
        dsimp only [internalDeg]
        rw [hN, Finset.card_pair]
        intro heq
        have h14 : (⟨1, by norm_num⟩ : Fin 5) = ⟨4, by norm_num⟩ :=
          hinj (by simpa using heq)
        exact absurd (congrArg Fin.val h14) (by norm_num)
      have hall_adj : O.filter (fun x => G.Adj x (σ x)) = O := by
        rw [Finset.filter_eq_self]
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        have : σ ((σ ^ (i : ℕ)) u) = (σ ^ (i : ℕ)) (σ u) := by
          change (σ * σ ^ (i : ℕ)) u = (σ ^ (i : ℕ) * σ) u
          rw [← pow_succ', ← pow_succ]
        rw [this]
        exact (σ ^ (i : ℕ)).map_rel_iff.mpr h1
      refine Or.inr (Or.inl ⟨?_, h1, by rw [hall_adj, hO_card]⟩)
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [hdeg_inv i, hdeg2]
    · have hemp_disp : (O.filter fun x => G.Adj x (σ x)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hadjx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        have : σ ((σ ^ (i : ℕ)) u) = (σ ^ (i : ℕ)) (σ u) := by
          change (σ * σ ^ (i : ℕ)) u = (σ ^ (i : ℕ) * σ) u
          rw [← pow_succ', ← pow_succ]
        rw [this] at hadjx
        exact h1 ((σ ^ (i : ℕ)).map_rel_iff.mp hadjx)
      by_cases h2 : G.Adj u ((σ ^ 2) u)
      · have hN : O.filter (fun w => G.Adj u w) = {(σ ^ 2) u, (σ ^ 3) u} := by
          ext w
          simp only [O, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨i, rfl⟩, hadj⟩
            fin_cases i
            · exact False.elim (G.loopless.irrefl u (by simp at hadj))
            · exact False.elim (h1 (by simpa using hadj))
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (h1 (hadj4.mp hadj))
          · rintro (rfl | rfl)
            · exact ⟨⟨2, rfl⟩, h2⟩
            · exact ⟨⟨3, rfl⟩, hadj3.mpr h2⟩
        have hdeg2 : internalDeg G O u = 2 := by
          dsimp only [internalDeg]
          rw [hN, Finset.card_pair]
          intro heq
          have h23 : (⟨2, by norm_num⟩ : Fin 5) = ⟨3, by norm_num⟩ := hinj heq
          exact absurd (congrArg Fin.val h23) (by norm_num)
        refine Or.inr (Or.inr ⟨?_, h2, hemp_disp⟩)
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rw [hdeg_inv i, hdeg2]
      · have hN : O.filter (fun w => G.Adj u w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hw hadj
          rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
          fin_cases i
          · exact G.loopless.irrefl u (by simp at hadj)
          · exact h1 (by simpa using hadj)
          · exact h2 hadj
          · exact h2 (hadj3.mp hadj)
          · exact h1 (hadj4.mp hadj)
        have hdeg0 : internalDeg G O u = 0 := by
          dsimp only [internalDeg]; rw [hN, Finset.card_empty]
        refine Or.inl ⟨?_, hemp_disp⟩
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rw [hdeg_inv i, hdeg0]
  -- Cross-degree counting between O₀ and O₁
  have hsplit_deg : ∀ x ∈ O₀, internalDeg G O₀ x + (O₁.filter fun y => G.Adj x y).card = 3 := by
    intro x hx
    have hP_filt : P₀.filter (fun y => G.Adj x y) =
        (O₀.filter fun y => G.Adj x y) ∪ (O₁.filter fun y => G.Adj x y) := by
      rw [hunion, Finset.filter_union]
    have hdisj_f : Disjoint (O₀.filter fun y => G.Adj x y) (O₁.filter fun y => G.Adj x y) :=
      Finset.disjoint_filter_filter hdisj
    have := hreg x (hO₀_sub hx)
    dsimp only [internalDeg] at this ⊢
    rw [hP_filt, Finset.card_union_of_disjoint hdisj_f] at this
    exact this
  have hsplit_deg1 : ∀ y ∈ O₁, internalDeg G O₁ y + (O₀.filter fun x => G.Adj y x).card = 3 := by
    intro y hy
    have hP_filt : P₀.filter (fun x => G.Adj y x) =
        (O₀.filter fun x => G.Adj y x) ∪ (O₁.filter fun x => G.Adj y x) := by
      rw [hunion, Finset.filter_union]
    have hdisj_f : Disjoint (O₀.filter fun x => G.Adj y x) (O₁.filter fun x => G.Adj y x) :=
      Finset.disjoint_filter_filter hdisj
    have := hreg y (Finset.mem_sdiff.mp hy).1
    dsimp only [internalDeg] at this ⊢
    rw [hP_filt, Finset.card_union_of_disjoint hdisj_f] at this
    omega
  -- Neither orbit can have internal degree 0 (30 <= 20 pigeonhole C4 contradiction)
  have hnot_deg0_O₀ : ¬ (∀ x ∈ O₀, internalDeg G O₀ x = 0) := by
    intro h0
    have h3 : ∀ x ∈ O₀, (O₁.filter fun y => G.Adj x y).card = 3 := by
      intro x hx
      have := hsplit_deg x hx
      rw [h0 x hx] at this
      omega
    let Triples : Finset (V × (V × V)) :=
      O₀.biUnion fun x =>
        ((O₁.filter fun y => G.Adj x y).offDiag).image fun p => (x, p)
    have hT_card : Triples.card = 30 := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ x ∈ O₀,
            (((O₁.filter fun y => G.Adj x y).offDiag).image fun p => (x, p)).card = 6 := by
          intro x hx
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.offDiag_card, h3 x hx]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hO₀_card]
        rfl
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨p1, _, rfl⟩
        rcases Finset.mem_image.mp ht2 with ⟨p2, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hmap_mem : ∀ t ∈ Triples, t.2 ∈ O₁.offDiag := by
      intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨x, _, htx⟩
      rcases Finset.mem_image.mp htx with ⟨p, hp, rfl⟩
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨(Finset.mem_filter.mp hp.1).1, (Finset.mem_filter.mp hp.2.1).1, hp.2.2⟩
    have hmap_inj : Set.InjOn Prod.snd (Triples : Set (V × (V × V))) := by
      intro t₁ ht₁ t₂ ht₂ hsnd
      rcases Finset.mem_biUnion.mp ht₁ with ⟨x₁, _, ht1⟩
      rcases Finset.mem_image.mp ht1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨x₂, _, ht2⟩
      rcases Finset.mem_image.mp ht2 with ⟨p₂, hp₂, rfl⟩
      dsimp only at hsnd
      subst hsnd
      rw [Finset.mem_offDiag] at hp₁
      have hx1_y1 : G.Adj x₁ p₁.1 := (Finset.mem_filter.mp hp₁.1).2
      have hx1_y2 : G.Adj x₁ p₁.2 := (Finset.mem_filter.mp hp₁.2.1).2
      rw [Finset.mem_offDiag] at hp₂
      have hx2_y1 : G.Adj x₂ p₁.1 := (Finset.mem_filter.mp hp₂.1).2
      have hx2_y2 : G.Adj x₂ p₁.2 := (Finset.mem_filter.mp hp₂.2.1).2
      by_contra hne_t
      have hx12 : x₁ ≠ x₂ := fun h => hne_t (Prod.ext h rfl)
      exact hG.no_four_cycle hx12 hp₁.2.2 hx1_y1 hx2_y1 hx1_y2 hx2_y2
    have hle20 : Triples.card ≤ O₁.offDiag.card :=
      Finset.card_le_card_of_injOn Prod.snd hmap_mem hmap_inj
    rw [hT_card, Finset.offDiag_card, hO₁_card] at hle20
    omega
  -- Cross-edge sum forces O₁ to also have internal degree 2
  have hcross_eq : (∑ x ∈ O₀, (O₁.filter fun y => G.Adj x y).card) =
      ∑ y ∈ O₁, (O₀.filter fun x => G.Adj y x).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj x y
    · simp [h, G.adj_symm h]
    · have h' : ¬ G.Adj y x := fun hyx => h (G.adj_symm hyx)
      simp [h, h']
  have hd0 := horbit_dich u₀ hu₀
  change ((∀ x ∈ O₀, internalDeg G O₀ x = 0) ∧ _) ∨
    ((∀ x ∈ O₀, internalDeg G O₀ x = 2) ∧ G.Adj u₀ (σ u₀) ∧
      (O₀.filter fun x => G.Adj x (σ x)).card = 5) ∨
    ((∀ x ∈ O₀, internalDeg G O₀ x = 2) ∧ G.Adj u₀ ((σ ^ 2) u₀) ∧
      (O₀.filter fun x => G.Adj x (σ x)).card = 0) at hd0
  have hd1 := horbit_dich u₁ hu₁
  rw [← hO₁_eq] at hd1
  have hdeg2_O₀ : ∀ x ∈ O₀, internalDeg G O₀ x = 2 := by
    rcases hd0 with ⟨h0, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
    · exact False.elim (hnot_deg0_O₀ h0)
    · exact h2
    · exact h2
  have hcross_sum5 : (∑ x ∈ O₀, (O₁.filter fun y => G.Adj x y).card) = 5 := by
    have h1 : ∀ x ∈ O₀, (O₁.filter fun y => G.Adj x y).card = 1 := by
      intro x hx
      have := hsplit_deg x hx
      rw [hdeg2_O₀ x hx] at this
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hO₀_card]
    rfl
  have hnot_deg0_O₁ : ¬ (∀ y ∈ O₁, internalDeg G O₁ y = 0) := by
    intro h0
    have h3 : ∀ y ∈ O₁, (O₀.filter fun x => G.Adj y x).card = 3 := by
      intro y hy
      have := hsplit_deg1 y hy
      rw [h0 y hy] at this
      omega
    have h15 : (∑ y ∈ O₁, (O₀.filter fun x => G.Adj y x).card) = 15 := by
      rw [Finset.sum_congr rfl h3, Finset.sum_const, hO₁_card]
      rfl
    omega
  -- Pick unique cross-neighbor w₁ ∈ O₁ of u₀ and express w₁ = (σ^m) u₁
  have hw₁_pos : 0 < (O₁.filter fun y => G.Adj u₀ y).card := by
    have hu₀O₀ : u₀ ∈ O₀ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have := hsplit_deg u₀ hu₀O₀
    rw [hdeg2_O₀ u₀ hu₀O₀] at this
    omega
  obtain ⟨w₁, hw₁_mem⟩ := Finset.card_pos.mp hw₁_pos
  rw [Finset.mem_filter] at hw₁_mem
  rcases hw₁_mem with ⟨hw₁O₁, hu₀w₁⟩
  have hw₁_img : w₁ ∈ Finset.univ.image (fun i : Fin 5 => (σ ^ (i : ℕ)) u₁) := by
    rwa [← hO₁_eq]
  rcases Finset.mem_image.mp hw₁_img with ⟨m, _, rfl⟩
  have hu₀O₀ : u₀ ∈ O₀ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hsplit_disp : (P₀.filter fun u => G.Adj u (σ u)).card =
      (O₀.filter fun u => G.Adj u (σ u)).card + (O₁.filter fun u => G.Adj u (σ u)).card := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [hsplit_disp]
  rcases hd0 with ⟨h0, _⟩ | ⟨_, hadj0_1, hdisp0⟩ | ⟨_, hadj0_2, hdisp0⟩
  · exact False.elim (hnot_deg0_O₀ h0)
  · rcases hd1 with ⟨h0, _⟩ | ⟨_, hadj1_1, _⟩ | ⟨_, _, hdisp1⟩
    · exact False.elim (hnot_deg0_O₁ h0)
    · exfalso
      have hw1_step1 : G.Adj ((σ ^ (m : ℕ)) u₁) (σ ((σ ^ (m : ℕ)) u₁)) := by
        have : σ ((σ ^ (m : ℕ)) u₁) = (σ ^ (m : ℕ)) (σ u₁) := by
          change (σ * σ ^ (m : ℕ)) u₁ = (σ ^ (m : ℕ) * σ) u₁
          rw [← pow_succ', ← pow_succ]
        rw [this]
        exact (σ ^ (m : ℕ)).map_rel_iff.mpr hadj1_1
      have hne_u0_sw1 : u₀ ≠ σ ((σ ^ (m : ℕ)) u₁) := by
        intro heq
        have hmem1 : σ ((σ ^ (m : ℕ)) u₁) ∈ O₁ := by
          rw [hO₁_eq]
          refine Finset.mem_image.mpr ⟨⟨((m : ℕ) + 1) % 5, Nat.mod_lt _ (by norm_num)⟩,
            Finset.mem_univ _, ?_⟩
          have hdiv := Nat.div_add_mod ((m : ℕ) + 1) 5
          have hpow_eq : σ ^ ((m : ℕ) + 1) = σ ^ (((m : ℕ) + 1) % 5) := by
            conv_lhs => rw [← hdiv]
            rw [pow_add, pow_mul, hσ5, one_pow, one_mul]
          rw [← hpow_eq, pow_succ', RelIso.mul_apply]
        exact Finset.disjoint_left.mp hdisj hu₀O₀ (heq ▸ hmem1)
      have hne_w1_su0 : (σ ^ (m : ℕ)) u₁ ≠ σ u₀ := by
        intro heq
        exact Finset.disjoint_left.mp hdisj (hO₀_inv u₀ hu₀O₀) (heq ▸ hw₁O₁)
      exact hG.no_four_cycle hne_u0_sw1 hne_w1_su0 hu₀w₁ (G.adj_symm hw1_step1)
        hadj0_1 (G.adj_symm (σ.map_rel_iff.mpr hu₀w₁))
    · rw [hdisp0, hdisp1]
  · rcases hd1 with ⟨h0, _⟩ | ⟨_, _, hdisp1⟩ | ⟨_, hadj1_2, _⟩
    · exact False.elim (hnot_deg0_O₁ h0)
    · rw [hdisp0, hdisp1]
    · exfalso
      have hw1_step2 : G.Adj ((σ ^ (m : ℕ)) u₁) ((σ ^ 2) ((σ ^ (m : ℕ)) u₁)) := by
        have : (σ ^ 2) ((σ ^ (m : ℕ)) u₁) = (σ ^ (m : ℕ)) ((σ ^ 2) u₁) := by
          change (σ ^ 2 * σ ^ (m : ℕ)) u₁ = (σ ^ (m : ℕ) * σ ^ 2) u₁
          rw [← pow_add, ← pow_add, add_comm]
        rw [this]
        exact (σ ^ (m : ℕ)).map_rel_iff.mpr hadj1_2
      have hne_u0_s2w1 : u₀ ≠ (σ ^ 2) ((σ ^ (m : ℕ)) u₁) := by
        intro heq
        have hmem1 : (σ ^ 2) ((σ ^ (m : ℕ)) u₁) ∈ O₁ := by
          rw [hO₁_eq]
          refine Finset.mem_image.mpr ⟨⟨((m : ℕ) + 2) % 5, Nat.mod_lt _ (by norm_num)⟩,
            Finset.mem_univ _, ?_⟩
          have hdiv := Nat.div_add_mod ((m : ℕ) + 2) 5
          have hpow_eq : σ ^ ((m : ℕ) + 2) = σ ^ (((m : ℕ) + 2) % 5) := by
            conv_lhs => rw [← hdiv]
            rw [pow_add, pow_mul, hσ5, one_pow, one_mul]
          rw [← hpow_eq, add_comm (m : ℕ) 2, pow_add, RelIso.mul_apply]
        exact Finset.disjoint_left.mp hdisj hu₀O₀ (heq ▸ hmem1)
      have hne_w1_s2u0 : (σ ^ (m : ℕ)) u₁ ≠ (σ ^ 2) u₀ := by
        intro heq
        have hs2u0 : (σ ^ 2) u₀ ∈ O₀ := hO₀_inv _ (hO₀_inv u₀ hu₀O₀)
        exact Finset.disjoint_left.mp hdisj hs2u0 (heq.symm ▸ hw₁O₁)
      exact hG.no_four_cycle hne_u0_s2w1 hne_w1_s2u0 hu₀w₁ (G.adj_symm hw1_step2)
        hadj0_2 (G.adj_symm ((σ ^ 2).map_rel_iff.mpr hu₀w₁))

end Order3AndOrder5

end TruthMines.MooreGraphDegree57

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import TruthMines.Results.BiTwistedConjugacyUpperBound.BurnsideBound

/-!
# Sharp Upper Bound and Equality Forcing for Subgroup Conjugation Orbits

This module proves the sharp upper bound
`p * q * subgroupConjOrbits H ≤ (p + q - 1) * |G|`
for every non-central subgroup `H ≤ G` of a finite non-abelian group `G`, where
`p = smallestPrimeDivisor G` and `q = companionPrimeParam G`, and characterizes equality:

1. Universal orbit-count bound `subgroupConjOrbits_mul_le` and exact equality characterization
   `subgroupConjOrbits_mul_eq_iff` in terms of `[G : C_G(H)]` and `[H : C_H(g)]`.
2. Three-way case analysis (`p ^ 3 ∣ |G|`, Sylow `p`-subgroup of `H` central, Sylow `p`-subgroup
   of `H` non-central) yielding both the sharp upper bound and unified equality forcing.
3. Unified equality forcing: whenever `p * q * subgroupConjOrbits H = (p + q - 1) * |G|` with
   `¬ H ≤ Z(G)`, there exists `(r, s) ∈ {(p, q), (q, p)}` such that `[G : C_G(H)] = s`,
   `[H : H ∩ Z(G)] = r`, and `H` is abelian.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BiTwistedConjugacyUpperBound

universe u

section UniversalOrbitBound

variable {G : Type u} [Group G] [Fintype G]

/-- Auxiliary calculation bounding `r * subgroupConjOrbits H` by `(r - 1) * Nat.card C_G(H) + |G|`,
with exact characterization of equality. -/
theorem mul_subgroupConjOrbits_le_and_eq_iff (H : Subgroup G) {r : ℕ} (hr_pos : 1 ≤ r)
    (hr : ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
      r ≤ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index) :
    r * subgroupConjOrbits H ≤
        (r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G ∧
      (r * subgroupConjOrbits H =
          (r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G ↔
        ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
          ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index = r) := by
  classical
  set C := Subgroup.centralizer (H : Set G)
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hsum :
      r * (Nat.card H * subgroupConjOrbits H) =
        ∑ g : G, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) := by
    rw [card_subgroup_mul_subgroupConjOrbits H, Finset.mul_sum]
  set sC := Finset.univ.filter fun g : G => g ∈ C
  set sN := Finset.univ.filter fun g : G => g ∉ C
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G => g ∈ C)
    (fun g : G => r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H))
  have hsC_card : sC.card = Nat.card C := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨g, hg⟩ => ⟨g, (Finset.mem_filter.mp hg).2⟩
        invFun := fun ⟨g, hg⟩ => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hsC_eq :
      ∑ g ∈ sC, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) =
        Nat.card C * (r * Nat.card H) := by
    have hterm : ∀ g ∈ sC,
        r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) =
          r * Nat.card H := by
      intro g hg
      have hgC : g ∈ C := (Finset.mem_filter.mp hg).2
      have htop : (Subgroup.centralizer ({g} : Set G)).subgroupOf H = ⊤ := by
        rw [eq_top_iff]
        intro h _
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
        intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact (Subgroup.mem_centralizer_iff.mp hgC h.1 h.2).symm
      rw [htop]
      congr 1
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hsC_card]
  have htermN : ∀ g ∈ sN,
      r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) ≤ Nat.card H := by
    intro g hg
    have hgN : g ∉ C := (Finset.mem_filter.mp hg).2
    have hlag := Subgroup.card_mul_index ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)
    calc r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)
        ≤ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index *
            Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) :=
          Nat.mul_le_mul_right _ (hr g hgN)
      _ = Nat.card H := by rw [mul_comm, hlag]
  have hsN_card : sN.card + Nat.card C = Fintype.card G := by
    have hadd := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
      (p := fun g : G => g ∈ C) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hadd
    change sC.card + sN.card = Fintype.card G at hadd
    omega
  have hsN_le :
      ∑ g ∈ sN, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) ≤
        sN.card * Nat.card H := by
    calc ∑ g ∈ sN, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)
        ≤ ∑ _g ∈ sN, Nat.card H := Finset.sum_le_sum htermN
      _ = sN.card * Nat.card H := by rw [Finset.sum_const, smul_eq_mul]
  have hrhs_id :
      Nat.card C * (r * Nat.card H) + sN.card * Nat.card H =
        ((r - 1) * Nat.card C + Fintype.card G) * Nat.card H := by
    have hcoeff : Nat.card C * r + sN.card = (r - 1) * Nat.card C + Fintype.card G := by
      have hsplitR : Nat.card C * r = (r - 1) * Nat.card C + Nat.card C := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.mul_succ]; ring
      omega
    calc Nat.card C * (r * Nat.card H) + sN.card * Nat.card H
        = (Nat.card C * r + sN.card) * Nat.card H := by ring
      _ = ((r - 1) * Nat.card C + Fintype.card G) * Nat.card H := by rw [hcoeff]
  have hle_mul :
      (r * subgroupConjOrbits H) * Nat.card H ≤
        ((r - 1) * Nat.card C + Fintype.card G) * Nat.card H := by
    calc (r * subgroupConjOrbits H) * Nat.card H
        = r * (Nat.card H * subgroupConjOrbits H) := by ring
      _ = (∑ g ∈ sC, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)) +
            (∑ g ∈ sN, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)) := by
          rw [hsum, ← hsplit]
      _ ≤ Nat.card C * (r * Nat.card H) + sN.card * Nat.card H := by
          rw [hsC_eq]; exact Nat.add_le_add_left hsN_le _
      _ = ((r - 1) * Nat.card C + Fintype.card G) * Nat.card H := hrhs_id
  refine ⟨Nat.le_of_mul_le_mul_right hle_mul hHpos, ?_⟩
  constructor
  · intro heq g hgN
    have heq_mul :
        (∑ g ∈ sC, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)) +
          (∑ g ∈ sN, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)) =
        Nat.card C * (r * Nat.card H) + sN.card * Nat.card H := by
      rw [hrhs_id, ← heq]
      have hcomm : r * (Nat.card H * subgroupConjOrbits H) =
          r * subgroupConjOrbits H * Nat.card H := by ring
      rw [← hcomm, hsum, ← hsplit]
    rw [hsC_eq] at heq_mul
    have hsN_eq :
        ∑ g ∈ sN, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) =
          ∑ _g ∈ sN, Nat.card H := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.add_left_cancel heq_mul
    have hmem : g ∈ sN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgN⟩
    have hpoint :
        r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) = Nat.card H :=
      (Finset.sum_eq_sum_iff_of_le htermN).mp hsN_eq g hmem
    have hlag := Subgroup.card_mul_index ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)
    have hSpos : 0 < Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hSpos (by rw [mul_comm, hlag, ← hpoint])
  · intro hall
    apply Nat.eq_of_mul_eq_mul_right hHpos
    calc (r * subgroupConjOrbits H) * Nat.card H
        = r * (Nat.card H * subgroupConjOrbits H) := by ring
      _ = (∑ g ∈ sC, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)) +
            (∑ g ∈ sN, r * Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)) := by
          rw [hsum, ← hsplit]
      _ = Nat.card C * (r * Nat.card H) + sN.card * Nat.card H := by
          rw [hsC_eq]
          congr 1
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun g hg => ?_
          have hgN : g ∉ C := (Finset.mem_filter.mp hg).2
          have hlag := Subgroup.card_mul_index ((Subgroup.centralizer ({g} : Set G)).subgroupOf H)
          rw [hall g hgN] at hlag
          rw [mul_comm, hlag]
      _ = ((r - 1) * Nat.card C + Fintype.card G) * Nat.card H := hrhs_id

/-- Universal upper bound on `r * s * subgroupConjOrbits H` given lower bounds
`s ≤ [G : C_G(H)]` and `r ≤ [H : C_H(g)]` for `g ∉ C_G(H)`. -/
theorem subgroupConjOrbits_mul_le (H : Subgroup G) {r s : ℕ} (hr_pos : 1 ≤ r)
    (hs : s ≤ (Subgroup.centralizer (H : Set G)).index)
    (hr : ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
      r ≤ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index) :
    r * s * subgroupConjOrbits H ≤ (r + s - 1) * Fintype.card G := by
  have horbLe := (mul_subgroupConjOrbits_le_and_eq_iff H hr_pos hr).1
  have hlag :
      Nat.card (Subgroup.centralizer (H : Set G)) *
        (Subgroup.centralizer (H : Set G)).index = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G)]
    exact Subgroup.card_mul_index (Subgroup.centralizer (H : Set G))
  have hsC : s * Nat.card (Subgroup.centralizer (H : Set G)) ≤ Fintype.card G := by
    calc s * Nat.card (Subgroup.centralizer (H : Set G))
        ≤ (Subgroup.centralizer (H : Set G)).index *
            Nat.card (Subgroup.centralizer (H : Set G)) :=
          Nat.mul_le_mul_right _ hs
      _ = Fintype.card G := by rw [mul_comm, hlag]
  have hcoeff : (r - 1) * Fintype.card G + s * Fintype.card G = (r + s - 1) * Fintype.card G := by
    rw [← Nat.add_mul]
    congr 1
    omega
  calc r * s * subgroupConjOrbits H
      = s * (r * subgroupConjOrbits H) := by ring
    _ ≤ s * ((r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G) :=
        Nat.mul_le_mul_left s horbLe
    _ = (r - 1) * (s * Nat.card (Subgroup.centralizer (H : Set G))) + s * Fintype.card G := by
        ring
    _ ≤ (r - 1) * Fintype.card G + s * Fintype.card G :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (r - 1) hsC) _
    _ = (r + s - 1) * Fintype.card G := hcoeff

/-- Exact equality characterization for `subgroupConjOrbits_mul_le` when `2 ≤ r` and `1 ≤ s`. -/
theorem subgroupConjOrbits_mul_eq_iff (H : Subgroup G) {r s : ℕ} (hr_two : 2 ≤ r) (hs_pos : 1 ≤ s)
    (hs : s ≤ (Subgroup.centralizer (H : Set G)).index)
    (hr : ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
      r ≤ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index) :
    r * s * subgroupConjOrbits H = (r + s - 1) * Fintype.card G ↔
      (Subgroup.centralizer (H : Set G)).index = s ∧
        ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
          ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index = r := by
  have hr_pos : 1 ≤ r := by omega
  have ⟨horbLe, horbEqIff⟩ := mul_subgroupConjOrbits_le_and_eq_iff H hr_pos hr
  have hlag :
      Nat.card (Subgroup.centralizer (H : Set G)) *
        (Subgroup.centralizer (H : Set G)).index = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G)]
    exact Subgroup.card_mul_index (Subgroup.centralizer (H : Set G))
  have hsC : s * Nat.card (Subgroup.centralizer (H : Set G)) ≤ Fintype.card G := by
    calc s * Nat.card (Subgroup.centralizer (H : Set G))
        ≤ (Subgroup.centralizer (H : Set G)).index *
            Nat.card (Subgroup.centralizer (H : Set G)) :=
          Nat.mul_le_mul_right _ hs
      _ = Fintype.card G := by rw [mul_comm, hlag]
  have hcoeff : (r - 1) * Fintype.card G + s * Fintype.card G = (r + s - 1) * Fintype.card G := by
    rw [← Nat.add_mul]
    congr 1
    omega
  constructor
  · intro heq
    have hstepLeft :
        s * (r * subgroupConjOrbits H) ≤
          s * ((r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G) :=
      Nat.mul_le_mul_left s horbLe
    have hstepRight :
        (r - 1) * (s * Nat.card (Subgroup.centralizer (H : Set G))) + s * Fintype.card G ≤
          (r - 1) * Fintype.card G + s * Fintype.card G :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (r - 1) hsC) _
    have hmid :
        s * ((r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G) =
          (r - 1) * (s * Nat.card (Subgroup.centralizer (H : Set G))) + s * Fintype.card G := by
      ring
    have heq_left :
        s * (r * subgroupConjOrbits H) =
          s * ((r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G) := by
      have : r * s * subgroupConjOrbits H = s * (r * subgroupConjOrbits H) := by ring
      omega
    have heq_right :
        (r - 1) * (s * Nat.card (Subgroup.centralizer (H : Set G))) + s * Fintype.card G =
          (r - 1) * Fintype.card G + s * Fintype.card G := by
      have : r * s * subgroupConjOrbits H = s * (r * subgroupConjOrbits H) := by ring
      omega
    have hinnerOrb :
        r * subgroupConjOrbits H =
          (r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) heq_left
    have hinnerIdx : s * Nat.card (Subgroup.centralizer (H : Set G)) = Fintype.card G :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < r - 1) (Nat.add_right_cancel heq_right)
    have hCpos : 0 < Nat.card (Subgroup.centralizer (H : Set G)) := Nat.card_pos
    have hidx : (Subgroup.centralizer (H : Set G)).index = s :=
      Nat.eq_of_mul_eq_mul_right hCpos (by rw [mul_comm, hlag, ← hinnerIdx])
    exact ⟨hidx, horbEqIff.mp hinnerOrb⟩
  · rintro ⟨hidx, hall⟩
    have hinnerOrb :
        r * subgroupConjOrbits H =
          (r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G :=
      horbEqIff.mpr hall
    have hinnerIdx : s * Nat.card (Subgroup.centralizer (H : Set G)) = Fintype.card G := by
      rw [← hidx, mul_comm, hlag]
    calc r * s * subgroupConjOrbits H
        = s * (r * subgroupConjOrbits H) := by ring
      _ = s * ((r - 1) * Nat.card (Subgroup.centralizer (H : Set G)) + Fintype.card G) := by
          rw [hinnerOrb]
      _ = (r - 1) * (s * Nat.card (Subgroup.centralizer (H : Set G))) + s * Fintype.card G := by
          ring
      _ = (r - 1) * Fintype.card G + s * Fintype.card G := by rw [hinnerIdx]
      _ = (r + s - 1) * Fintype.card G := hcoeff

end UniversalOrbitBound

section SubgroupMonotonicity

variable {G : Type u} [Group G] [Fintype G]

/-- Passing to a larger subgroup can only merge conjugation orbits. -/
theorem subgroupConjOrbits_le_of_le {K H : Subgroup G} (hKH : K ≤ H) :
    subgroupConjOrbits H ≤ subgroupConjOrbits K := by
  let f : SubgroupConjClasses K → SubgroupConjClasses H :=
    Quotient.lift (fun x => Quotient.mk (subgroupConjSetoid H) x) fun _ _ ⟨k, hk, hxy⟩ =>
      Quotient.sound ⟨k, hKH hk, hxy⟩
  have hsurj : Function.Surjective f := fun q =>
    Quotient.inductionOn q fun x => ⟨Quotient.mk (subgroupConjSetoid K) x, rfl⟩
  exact Nat.card_le_card_of_surjective f hsurj

/-- If `K ≤ H` and `subgroupConjOrbits H = subgroupConjOrbits K`, then `H` and `K` have the exact
same conjugation orbits on `G`. -/
theorem subgroupConjRel_iff_of_orbits_eq {K H : Subgroup G} (hKH : K ≤ H)
    (heq : subgroupConjOrbits H = subgroupConjOrbits K) (x y : G) :
    SubgroupConjRel H x y ↔ SubgroupConjRel K x y := by
  let f : SubgroupConjClasses K → SubgroupConjClasses H :=
    Quotient.lift (fun x => Quotient.mk (subgroupConjSetoid H) x) fun _ _ ⟨k, hk, hxy⟩ =>
      Quotient.sound ⟨k, hKH hk, hxy⟩
  have hsurj : Function.Surjective f := fun q =>
    Quotient.inductionOn q fun x => ⟨Quotient.mk (subgroupConjSetoid K) x, rfl⟩
  have _ : Finite (SubgroupConjClasses K) := Quotient.finite _
  have _ : Finite (SubgroupConjClasses H) := Quotient.finite _
  have hbij : Function.Bijective f := by
    have _ := Fintype.ofFinite (SubgroupConjClasses K)
    have _ := Fintype.ofFinite (SubgroupConjClasses H)
    have hcard : Fintype.card (SubgroupConjClasses K) = Fintype.card (SubgroupConjClasses H) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact heq.symm
    exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
  constructor
  · intro hxy
    have hfx : f (Quotient.mk (subgroupConjSetoid K) x) = f (Quotient.mk (subgroupConjSetoid K) y) :=
      Quotient.sound hxy
    exact Quotient.exact (hbij.1 hfx)
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hKH hk, rfl⟩

/-- If `K ≤ H` and `subgroupConjOrbits H = subgroupConjOrbits K`, then `C_G(H) = C_G(K)`. -/
theorem centralizer_eq_of_orbits_eq {K H : Subgroup G} (hKH : K ≤ H)
    (heq : subgroupConjOrbits H = subgroupConjOrbits K) :
    Subgroup.centralizer (H : Set G) = Subgroup.centralizer (K : Set G) := by
  apply le_antisymm
  · exact Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hKH)
  · intro g hg
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    intro h hh
    have hrelH : SubgroupConjRel H g (h * g * h⁻¹) := ⟨h, hh, rfl⟩
    obtain ⟨k, hk, hkg⟩ := (subgroupConjRel_iff_of_orbits_eq hKH heq g (h * g * h⁻¹)).mp hrelH
    have hk_comm : k * g = g * k := hg k hk
    have hconj : h * g * h⁻¹ = g := by
      rw [hkg, hk_comm, mul_inv_cancel_right]
    exact eq_mul_of_mul_inv_eq hconj

/-- If `K ≤ H` and `subgroupConjOrbits H = subgroupConjOrbits K`, then for every `g : G`,
`[H : C_H(g)] = [K : C_K(g)]`. -/
theorem stabilizer_index_eq_of_orbits_eq {K H : Subgroup G} (hKH : K ≤ H)
    (heq : subgroupConjOrbits H = subgroupConjOrbits K) (g : G) :
    ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index =
      ((Subgroup.centralizer ({g} : Set G)).subgroupOf K).index := by
  have horb : ∀ (L : Subgroup G),
      ((Subgroup.centralizer ({g} : Set G)).subgroupOf L).index =
        Nat.card { y : G // SubgroupConjRel L g y } := by
    intro L
    let _ : MulAction L G := subgroupConjMulAction L
    have hstab : MulAction.stabilizer L g = (Subgroup.centralizer ({g} : Set G)).subgroupOf L := by
      ext ⟨l, hl⟩
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf,
        Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      change l * g * l⁻¹ = g ↔ g * l = l * g
      constructor
      · intro h; exact (eq_mul_of_mul_inv_eq h).symm
      · intro h; exact mul_inv_eq_of_eq_mul h.symm
    rw [← hstab, Subgroup.index]
    have heqStab := MulAction.orbitEquivQuotientStabilizer L g
    have heqRel : MulAction.orbit L g ≃ { y : G // SubgroupConjRel L g y } :=
      Equiv.subtypeEquivRight fun y => by
        constructor
        · rintro ⟨⟨l, hl⟩, rfl⟩; exact ⟨l, hl, rfl⟩
        · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩
    exact Nat.card_congr (heqStab.symm.trans heqRel)
  rw [horb H, horb K]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
    subgroupConjRel_iff_of_orbits_eq hKH heq g y)

end SubgroupMonotonicity

section PrimeIndexForcing

variable {G : Type u} [Group G] [Fintype G]

/-- If `[G : C_G(H)] = s` is prime and `[H : C_H(g)] = r` for every `g ∉ C_G(H)`, then
`[H : H ∩ Z(G)] = r`. -/
theorem center_subgroupOf_index_eq_of_prime_centralizer_index (H : Subgroup G) {r s : ℕ}
    (hs : s.Prime)
    (hC : (Subgroup.centralizer (H : Set G)).index = s)
    (hS : ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
      ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index = r) :
    ((Subgroup.center G).subgroupOf H).index = r := by
  have hC_ne : Subgroup.centralizer (H : Set G) ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hC
    exact hs.ne_one hC.symm
  obtain ⟨gOut, hgOut⟩ : ∃ gOut : G, gOut ∉ Subgroup.centralizer (H : Set G) := by
    by_contra hall
    exact hC_ne (eq_top_iff.mpr fun g _ => by_contra fun hg => hall ⟨g, hg⟩)
  have heq_sub :
      (Subgroup.center G).subgroupOf H = (Subgroup.centralizer ({gOut} : Set G)).subgroupOf H := by
    apply le_antisymm
    · intro h hh
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact Subgroup.mem_center_iff.mp hh y
    · intro h hh
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff] at hh
      have hgOut_comm : gOut * (h : G) = (h : G) * gOut := hh gOut (Set.mem_singleton gOut)
      have hle : Subgroup.centralizer (H : Set G) ≤ Subgroup.centralizer ({(h : G)} : Set G) :=
        Subgroup.centralizer_le (Set.singleton_subset_iff.mpr h.2)
      have hgOut_in : gOut ∈ Subgroup.centralizer ({(h : G)} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact hgOut_comm.symm
      have hdvd : (Subgroup.centralizer ({(h : G)} : Set G)).index ∣ s := by
        rw [← hC]
        exact Subgroup.index_dvd_of_le hle
      have hne_idx : (Subgroup.centralizer ({(h : G)} : Set G)).index ≠ s := by
        intro heq_idx
        have hlt_card :
            Nat.card (Subgroup.centralizer (H : Set G)) <
              Nat.card (Subgroup.centralizer ({(h : G)} : Set G)) := by
          classical
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          let incl : Subgroup.centralizer (H : Set G) → Subgroup.centralizer ({(h : G)} : Set G) :=
            fun x => ⟨x.1, hle x.2⟩
          exact Fintype.card_lt_of_injective_not_surjective incl
            (fun _ _ hxy =>
              Subtype.ext (congrArg (Subtype.val : Subgroup.centralizer ({(h : G)} : Set G) → G) hxy))
            (fun hsurj => by
              obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurj ⟨gOut, hgOut_in⟩
              have hxval : x = gOut := congrArg Subtype.val hxeq
              exact hgOut (hxval ▸ hx))
        have hlagH := Subgroup.card_mul_index (Subgroup.centralizer (H : Set G))
        have hlagElem := Subgroup.card_mul_index (Subgroup.centralizer ({(h : G)} : Set G))
        rw [hC] at hlagH
        rw [heq_idx] at hlagElem
        have heq_card := Nat.eq_of_mul_eq_mul_right hs.pos (hlagH.trans hlagElem.symm)
        omega
      have hidx_one : (Subgroup.centralizer ({(h : G)} : Set G)).index = 1 :=
        (hs.eq_one_or_self_of_dvd _ hdvd).resolve_right hne_idx
      have htop : Subgroup.centralizer ({(h : G)} : Set G) = ⊤ :=
        Subgroup.index_eq_one.mp hidx_one
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
      intro y
      have hy : y ∈ Subgroup.centralizer ({(h : G)} : Set G) := htop ▸ Subgroup.mem_top y
      exact (Subgroup.mem_centralizer_iff.mp hy h.1 (Set.mem_singleton h.1)).symm
  rw [heq_sub]
  exact hS gOut hgOut

omit [Fintype G] in
/-- If a subgroup `H ≤ G` has `[H : H ∩ Z(G)]` equal to a prime `r`, then `H` is abelian. -/
theorem isMulCommutative_of_center_subgroupOf_index_prime (H : Subgroup G) {r : ℕ}
    (hr : r.Prime) (hidx : ((Subgroup.center G).subgroupOf H).index = r) :
    IsMulCommutative H := by
  have hle : (Subgroup.center G).subgroupOf H ≤ Subgroup.center H := by
    intro h hh
    rw [Subgroup.mem_center_iff]
    intro k
    exact Subtype.ext (Subgroup.mem_center_iff.mp hh k.1)
  have hdvd : (Subgroup.center H).index ∣ r := by
    rw [← hidx]
    exact Subgroup.index_dvd_of_le hle
  rcases hr.eq_one_or_self_of_dvd _ hdvd with hOne | hself
  · have htop : Subgroup.center H = ⊤ := Subgroup.index_eq_one.mp hOne
    refine ⟨⟨fun a b => ?_⟩⟩
    have hb : b ∈ Subgroup.center H := htop ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.mp hb a
  · have _ : Fact r.Prime := ⟨hr⟩
    have hcard : Nat.card (H ⧸ Subgroup.center H) = r := hself
    have _ : IsCyclic (H ⧸ Subgroup.center H) := isCyclic_of_prime_card hcard
    obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := H ⧸ Subgroup.center H)
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨m, hm⟩ := hq (a : H ⧸ Subgroup.center H)
    obtain ⟨n, hn⟩ := hq (b : H ⧸ Subgroup.center H)
    have hma : (u ^ m)⁻¹ * a ∈ Subgroup.center H := by
      rw [← QuotientGroup.eq]
      simpa [QuotientGroup.mk_zpow] using hm
    have hnb : (u ^ n)⁻¹ * b ∈ Subgroup.center H := by
      rw [← QuotientGroup.eq]
      simpa [QuotientGroup.mk_zpow] using hn
    set za := (u ^ m)⁻¹ * a
    set zb := (u ^ n)⁻¹ * b
    have ha : a = u ^ m * za := by simp [za]
    have hb : b = u ^ n * zb := by simp [zb]
    have hza_comm : ∀ x : H, x * za = za * x := Subgroup.mem_center_iff.mp hma
    have hzb_comm : ∀ x : H, x * zb = zb * x := Subgroup.mem_center_iff.mp hnb
    calc a * b = (u ^ m * za) * (u ^ n * zb) := by rw [ha, hb]
      _ = u ^ m * (za * u ^ n) * zb := by simp [mul_assoc]
      _ = u ^ m * (u ^ n * za) * zb := by rw [← hza_comm (u ^ n)]
      _ = (u ^ m * u ^ n) * (za * zb) := by simp [mul_assoc]
      _ = (u ^ n * u ^ m) * (zb * za) := by
          rw [← zpow_add, add_comm, zpow_add, hzb_comm za]
      _ = u ^ n * (u ^ m * zb) * za := by simp [mul_assoc]
      _ = u ^ n * (zb * u ^ m) * za := by rw [hzb_comm (u ^ m)]
      _ = (u ^ n * zb) * (u ^ m * za) := by simp [mul_assoc]
      _ = b * a := by rw [ha, hb]

end PrimeIndexForcing

section SharpUpperBoundAndForcing

variable {G : Type u} [Group G] [Fintype G]

/-- Any non-central subgroup `H ≤ G` has `[G : C_G(H)] ≥ smallestPrimeDivisor G` and
`[H : C_H(g)] ≥ smallestPrimeDivisor G` for all `g ∉ C_G(H)`. -/
theorem centralizer_and_stabilizer_index_ge_smallestPrime (H : Subgroup G)
    (hH : ¬ H ≤ Subgroup.center G) :
    smallestPrimeDivisor G ≤ (Subgroup.centralizer (H : Set G)).index ∧
      ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
        smallestPrimeDivisor G ≤ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index := by
  constructor
  · have hC_ne : Subgroup.centralizer (H : Set G) ≠ ⊤ := by
      intro htop
      apply hH
      intro h hh
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Subgroup.centralizer (H : Set G) := htop ▸ Subgroup.mem_top g
      exact (Subgroup.mem_centralizer_iff.mp hg h hh).symm
    have hgt : 1 < (Subgroup.centralizer (H : Set G)).index := by
      have hneOne : (Subgroup.centralizer (H : Set G)).index ≠ 1 :=
        mt Subgroup.index_eq_one.mp hC_ne
      have hpos : 0 < (Subgroup.centralizer (H : Set G)).index := Nat.card_pos
      omega
    have hdvd : (Subgroup.centralizer (H : Set G)).index ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact Subgroup.index_dvd_card _
    exact smallestPrimeDivisor_le_of_dvd hgt hdvd
  · intro g hg
    have hS_ne : (Subgroup.centralizer ({g} : Set G)).subgroupOf H ≠ ⊤ := by
      intro htop
      apply hg
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      have hmem : (⟨h, hh⟩ : H) ∈ (Subgroup.centralizer ({g} : Set G)).subgroupOf H :=
        htop ▸ Subgroup.mem_top _
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff] at hmem
      exact (hmem g (Set.mem_singleton g)).symm
    have hgt : 1 < ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index := by
      have hneOne : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index ≠ 1 :=
        mt Subgroup.index_eq_one.mp hS_ne
      have hpos : 0 < ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index := Nat.card_pos
      omega
    have hdvd : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index ∣ Fintype.card G := by
      have hidxDvd : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index ∣ Nat.card H :=
        Subgroup.index_dvd_card _
      have hsubDvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
      rw [Nat.card_eq_fintype_card (α := G)] at hsubDvd
      exact hidxDvd.trans hsubDvd
    exact smallestPrimeDivisor_le_of_dvd hgt hdvd

/-- Sharp upper bound and unified equality forcing for every non-central subgroup `H ≤ G`
of a finite non-abelian group `G`:
1. `p * q * subgroupConjOrbits H ≤ (p + q - 1) * |G|`.
2. Equality holds only if there exist `(r, s) ∈ {(p, q), (q, p)}` such that
   `[G : C_G(H)] = s`, `[H : H ∩ Z(G)] = r`, and `H` is abelian. -/
theorem noncentral_subgroupConjOrbits_le_and_forcing (hG : ¬ IsMulCommutative G)
    (H : Subgroup G) (hH : ¬ H ≤ Subgroup.center G) :
    smallestPrimeDivisor G * companionPrimeParam G * subgroupConjOrbits H ≤
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G ∧
      (smallestPrimeDivisor G * companionPrimeParam G * subgroupConjOrbits H =
          (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G →
        ∃ r s : ℕ,
          ((r = smallestPrimeDivisor G ∧ s = companionPrimeParam G) ∨
            (r = companionPrimeParam G ∧ s = smallestPrimeDivisor G)) ∧
          (Subgroup.centralizer (H : Set G)).index = s ∧
          ((Subgroup.center G).subgroupOf H).index = r ∧
          IsMulCommutative H) := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  set p := smallestPrimeDivisor G
  set q := companionPrimeParam G
  have hp : p.Prime := smallestPrimeDivisor_prime
  have hq : q.Prime := companionPrimeParam_prime
  have ⟨hC_ge_p, hS_ge_p⟩ := centralizer_and_stabilizer_index_ge_smallestPrime H hH
  by_cases hcube : p ^ 3 ∣ Fintype.card G
  · -- Prime-cube case: `q = p`.
    have hqp : q = p := companionPrimeParam_eq_of_primeCube_dvd hcube
    rw [hqp]
    refine ⟨subgroupConjOrbits_mul_le H hp.one_le hC_ge_p hS_ge_p, ?_⟩
    intro heq
    obtain ⟨hC_eq, hS_eq⟩ :=
      (subgroupConjOrbits_mul_eq_iff H hp.two_le hp.one_le hC_ge_p hS_ge_p).mp heq
    have hZ_eq := center_subgroupOf_index_eq_of_prime_centralizer_index H hp hC_eq hS_eq
    have hcomm := isMulCommutative_of_center_subgroupOf_index_prime H hp hZ_eq
    exact ⟨p, p, Or.inl ⟨rfl, rfl⟩, hC_eq, hZ_eq, hcomm⟩
  · -- Non-prime-cube case: `p < q`, pick a Sylow `p`-subgroup `P` of `H`.
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
    set PG : Subgroup G := (P : Subgroup H).map H.subtype
    by_cases hPG_center : PG ≤ Subgroup.center G
    · -- Sylow `p`-subgroup of `H` is central in `G`: `[H : C_H(g)] ≥ q` for all `g ∉ C_G(H)`.
      have hS_ge_q : ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
          q ≤ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index := by
        intro g hg
        have hPle : (P : Subgroup H) ≤ (Subgroup.centralizer ({g} : Set G)).subgroupOf H := by
          intro x hx
          have hxG : (x : G) ∈ PG := ⟨x, hx, rfl⟩
          have hxZ : (x : G) ∈ Subgroup.center G := hPG_center hxG
          rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
          intro y hy
          rcases Set.mem_singleton_iff.mp hy with rfl
          exact Subgroup.mem_center_iff.mp hxZ y
        have hdvd_P : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index ∣
            (P : Subgroup H).index := Subgroup.index_dvd_of_le hPle
        have hndvd_P : ¬ p ∣ (P : Subgroup H).index := P.not_dvd_index
        have hndvd : ¬ p ∣ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index :=
          fun h => hndvd_P (h.trans hdvd_P)
        have hgt : 1 < ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index :=
          lt_of_lt_of_le hp.one_lt (hS_ge_p g hg)
        have hdvd_G : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index ∣ Fintype.card G := by
          have hidxDvd : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index ∣ Nat.card H :=
            Subgroup.index_dvd_card _
          have hsubDvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
          rw [Nat.card_eq_fintype_card (α := G)] at hsubDvd
          exact hidxDvd.trans hsubDvd
        exact companionPrimeParam_le_of_dvd_of_not_dvd hG hcube hgt hdvd_G hndvd
      have hbound := subgroupConjOrbits_mul_le H hq.one_le hC_ge_p hS_ge_q
      have hcomm_mul : p * q = q * p := mul_comm p q
      have hcomm_add : p + q - 1 = q + p - 1 := by omega
      rw [hcomm_mul, hcomm_add]
      refine ⟨hbound, ?_⟩
      intro heq
      obtain ⟨hC_eq, hS_eq⟩ :=
        (subgroupConjOrbits_mul_eq_iff H hq.two_le hp.one_le hC_ge_p hS_ge_q).mp heq
      have hZ_eq := center_subgroupOf_index_eq_of_prime_centralizer_index H hp hC_eq hS_eq
      have hcomm := isMulCommutative_of_center_subgroupOf_index_prime H hq hZ_eq
      exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, hC_eq, hZ_eq, hcomm⟩
    · -- Sylow `p`-subgroup `PG` of `H` is not central in `G`: `[G : C_G(PG)] ≥ q`.
      have hPG_le_H : PG ≤ H := by
        rintro _ ⟨x, _, rfl⟩
        exact x.2
      have hPG_pgroup : IsPGroup p PG := by
        have hP_pgroup : IsPGroup p (P : Subgroup H) := P.isPGroup'
        exact hP_pgroup.map H.subtype
      obtain ⟨Q, hPG_le_Q⟩ := hPG_pgroup.exists_le_sylow
      have hQ_comm : ∀ a b : Q, a * b = b * a := by
        have hQ_card : Nat.card Q = p ^ (Fintype.card G).factorization p := by
          rw [Q.card_eq_multiplicity, Nat.card_eq_fintype_card]
        have hk_lt : (Fintype.card G).factorization p < 3 := by
          by_contra hge
          have hge' : 3 ≤ (Fintype.card G).factorization p := Nat.le_of_not_lt hge
          exact hcube ((Nat.pow_dvd_pow p hge').trans (Nat.ordProj_dvd _ _))
        set k := (Fintype.card G).factorization p
        interval_cases k
        · rw [pow_zero] at hQ_card
          have _ : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hQ_card).1
          intro a b; exact Subsingleton.elim _ _
        · rw [pow_one] at hQ_card
          have _ : IsCyclic Q := isCyclic_of_prime_card hQ_card
          exact (inferInstance : IsMulCommutative Q).is_comm.comm
        · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ_card).is_comm.comm
      have hQ_le_C : (Q : Subgroup G) ≤ Subgroup.centralizer (PG : Set G) := by
        intro x hx
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        have hyQ : y ∈ (Q : Subgroup G) := hPG_le_Q hy
        have hcomm := congrArg Subtype.val (hQ_comm ⟨y, hyQ⟩ ⟨x, hx⟩)
        exact hcomm
      have ⟨hCPG_ge_p, hSPG_ge_p⟩ :=
        centralizer_and_stabilizer_index_ge_smallestPrime PG hPG_center
      have hCPG_ge_q : q ≤ (Subgroup.centralizer (PG : Set G)).index := by
        have hdvd_Q : (Subgroup.centralizer (PG : Set G)).index ∣ (Q : Subgroup G).index :=
          Subgroup.index_dvd_of_le hQ_le_C
        have hndvd : ¬ p ∣ (Subgroup.centralizer (PG : Set G)).index :=
          fun h => Q.not_dvd_index (h.trans hdvd_Q)
        have hgt : 1 < (Subgroup.centralizer (PG : Set G)).index :=
          lt_of_lt_of_le hp.one_lt hCPG_ge_p
        have hdvd_G : (Subgroup.centralizer (PG : Set G)).index ∣ Fintype.card G := by
          rw [← Nat.card_eq_fintype_card]
          exact Subgroup.index_dvd_card _
        exact companionPrimeParam_le_of_dvd_of_not_dvd hG hcube hgt hdvd_G hndvd
      have horb_le : subgroupConjOrbits H ≤ subgroupConjOrbits PG :=
        subgroupConjOrbits_le_of_le hPG_le_H
      have hPG_bound : p * q * subgroupConjOrbits PG ≤ (p + q - 1) * Fintype.card G :=
        subgroupConjOrbits_mul_le PG hp.one_le hCPG_ge_q hSPG_ge_p
      have hH_bound : p * q * subgroupConjOrbits H ≤ (p + q - 1) * Fintype.card G :=
        (Nat.mul_le_mul_left (p * q) horb_le).trans hPG_bound
      refine ⟨hH_bound, ?_⟩
      intro heq
      have hPG_eq : p * q * subgroupConjOrbits PG = (p + q - 1) * Fintype.card G := by
        have := Nat.mul_le_mul_left (p * q) horb_le
        omega
      have horb_eq : subgroupConjOrbits H = subgroupConjOrbits PG :=
        Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) (heq.trans hPG_eq.symm)
      obtain ⟨hCPG_eq, hSPG_eq⟩ :=
        (subgroupConjOrbits_mul_eq_iff PG hp.two_le hq.one_le hCPG_ge_q hSPG_ge_p).mp hPG_eq
      have hC_same : Subgroup.centralizer (H : Set G) = Subgroup.centralizer (PG : Set G) :=
        centralizer_eq_of_orbits_eq hPG_le_H horb_eq
      have hC_eq : (Subgroup.centralizer (H : Set G)).index = q := by
        rw [hC_same]; exact hCPG_eq
      have hS_eq : ∀ g : G, g ∉ Subgroup.centralizer (H : Set G) →
          ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index = p := by
        intro g hg
        rw [stabilizer_index_eq_of_orbits_eq hPG_le_H horb_eq g]
        exact hSPG_eq g (hC_same ▸ hg)
      have hZ_eq := center_subgroupOf_index_eq_of_prime_centralizer_index H hq hC_eq hS_eq
      have hcomm := isMulCommutative_of_center_subgroupOf_index_prime H hp hZ_eq
      exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, hC_eq, hZ_eq, hcomm⟩

end SharpUpperBoundAndForcing

end TruthMines.Results.BiTwistedConjugacyUpperBound

end

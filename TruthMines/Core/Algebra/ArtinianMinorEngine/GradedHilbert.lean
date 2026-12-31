module

public import TruthMines.Core.Algebra.ArtinianMinorEngine.GradedDefinitions

/-! # Graded Hilbert dimensions and Macaulay maps

The original dimension-generic proofs from the integral Fröberg flag
argument give homogeneous basis dimensions, Macaulay multiplication,
the vanishing and range descriptions, and prefix monotonicity.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module

noncomputable section

variable {n d : ℕ} {K : Type*} [Field K]

private def pieceBasis (n : ℕ) (K : Type*) [Field K] (j : ℕ) :
    Basis {v : Fin n →₀ ℕ | v.degree = j} K (Piece n K j) :=
  (MvPolynomial.basisRestrictSupport K {v : Fin n →₀ ℕ | v.degree = j}).map
    (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
      (Fin n) K j)).symm

@[instance_reducible] def degFintype (n j : ℕ) : Fintype {v : Fin n →₀ ℕ | v.degree = j} :=
  Fintype.ofFinset (exps n j) fun v => mem_exps v

attribute [local instance] degFintype

instance pieceFinite (n : ℕ) (K : Type*) [Field K] (j : ℕ) :
    Module.Finite K (Piece n K j) :=
  Module.Finite.of_basis (pieceBasis n K j)

theorem card_exps (hn : 0 < n) (j : ℕ) :
    (exps n j).card = dim n j := by
  rw [exps, Finset.card_map]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact card_tupleSumFinset m j

theorem card_degSet (hn : 0 < n) (j : ℕ) :
    Fintype.card {v : Fin n →₀ ℕ | v.degree = j} = dim n j := by
  change @Fintype.card {v : Fin n →₀ ℕ // v ∈ {v | v.degree = j}} (degFintype n j) = _
  rw [degFintype, Fintype.card_ofFinset]
  exact card_exps hn j

theorem finrank_piece (hn : 0 < n) (K : Type*) [Field K] (j : ℕ) :
    finrank K (Piece n K j) = dim n j := by
  rw [Module.finrank_eq_card_basis (pieceBasis n K j), card_degSet hn]

theorem mem_part {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (j : ℕ) (p : Piece n K j) :
    p ∈ part F j ↔ (p : MvPolynomial (Fin n) K) ∈ Ideal.span (Set.range F) :=
  Iff.rfl

theorem hilbert_add_finrank (hn : 0 < n) {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (j : ℕ) :
    hilbert F j + Module.finrank K (part F j) =
      dim n j := by
  unfold hilbert
  rw [Submodule.finrank_quotient_add_finrank, finrank_piece hn]

/-- The degree-`j` Macaulay multiplication linear map `(g_0, ..., g_{r-1}) ↦ ∑_i g_i * F_i` for
degree-`d` homogeneous forms `F_i`. -/
def macaulayMap {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (j : ℕ) (hj : d ≤ j) :
    (Fin r → Piece n K (j - d)) →ₗ[K] Piece n K j where
  toFun g :=
    ⟨∑ i : Fin r, (g i : MvPolynomial (Fin n) K) * F i, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have hsum_hom : (∑ i : Fin r, (g i : MvPolynomial (Fin n) K) * F i).IsHomogeneous ((j - d) + d) :=
        MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ =>
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (g i).2).mul (hF i)
      simpa [show (j - d) + d = j by omega] using hsum_hom⟩
  map_add' g₁ g₂ := by
    ext1
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    ext1
    simp [Algebra.smul_mul_assoc, Finset.smul_sum]

private theorem homogeneousComponent_mul_homog_degree
    (h F : MvPolynomial (Fin n) K) (hF : F.IsHomogeneous d) (j : ℕ) :
    MvPolynomial.homogeneousComponent j (h * F) =
      if d ≤ j then MvPolynomial.homogeneousComponent (j - d) h * F else 0 := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent h]
  rw [Finset.sum_mul, map_sum]
  split_ifs with hj
  · have hterm : ∀ k ∈ Finset.range (h.totalDegree + 1),
        MvPolynomial.homogeneousComponent j (MvPolynomial.homogeneousComponent k h * F) =
          if k = j - d then MvPolynomial.homogeneousComponent k h * F else 0 := by
      intro k _
      have hkF : (MvPolynomial.homogeneousComponent k h * F).IsHomogeneous (k + d) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous k h).mul hF
      rw [MvPolynomial.homogeneousComponent_of_mem hkF]
      split_ifs with hjk hkj
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_ite_eq' (Finset.range (h.totalDegree + 1)) (j - d)
      (fun k => MvPolynomial.homogeneousComponent k h * F)]
    by_cases hle : j - d < h.totalDegree + 1
    · have hmem : j - d ∈ Finset.range (h.totalDegree + 1) := Finset.mem_range.mpr hle
      exact ite_eq_left_of_eq_true _ _ (eq_true hmem)
    · have hnmem : j - d ∉ Finset.range (h.totalDegree + 1) := by
        rw [Finset.mem_range]; exact hle
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnmem)]
      have hzero : MvPolynomial.homogeneousComponent (j - d) h = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero (j - d) h (by omega)
      rw [hzero, zero_mul]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hkF : (MvPolynomial.homogeneousComponent k h * F).IsHomogeneous (k + d) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous k h).mul hF
    rw [MvPolynomial.homogeneousComponent_of_mem hkF]
    have hne : j ≠ k + d := by omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

theorem part_eq_bot_of_lt_degree {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    {j : ℕ} (hj : j < d) :
    part F j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [mem_part, Ideal.mem_span_range_iff_exists_fun] at hp
  rcases hp with ⟨c, hc⟩
  ext1
  have hp_hom : (p : MvPolynomial (Fin n) K).IsHomogeneous j := p.2
  rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [homogeneousComponent_mul_homog_degree (c i) (F i) (hF i) j]
  have hnot : ¬ d ≤ j := by omega
  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

theorem hilbert_of_lt_degree (hn : 0 < n) {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    {j : ℕ} (hj : j < d) :
    hilbert F j = dim n j := by
  have h := hilbert_add_finrank hn F j
  rw [part_eq_bot_of_lt_degree F hF hj, finrank_bot, add_zero] at h
  exact h

theorem part_eq_range_macaulayMap {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (j : ℕ) (hj : d ≤ j) :
    part F j = LinearMap.range (macaulayMap F hF j hj) := by
  ext p
  simp only [mem_part, LinearMap.mem_range]
  constructor
  · intro hp
    rw [Ideal.mem_span_range_iff_exists_fun] at hp
    rcases hp with ⟨c, hc⟩
    refine ⟨fun i => ⟨MvPolynomial.homogeneousComponent (j - d) (c i),
      MvPolynomial.homogeneousComponent_mem (j - d) (c i)⟩, ?_⟩
    ext1
    have hp_hom : (p : MvPolynomial (Fin n) K).IsHomogeneous j := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, ← hc, map_sum]
    simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homogeneousComponent_mul_homog_degree (c i) (F i) (hF i) j,
      ite_eq_left_of_eq_true _ _ (eq_true hj)]
  · rintro ⟨g, rfl⟩
    simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Ideal.sum_mem _ fun i _ => ?_
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem hilbert_succ_eq_zero (hn : 0 < n) {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) {q : ℕ}
    (hq : hilbert F q = 0) :
    hilbert F (q + 1) = 0 := by
  have hfin : Module.finrank K (part F q) = dim n q := by
    have := hilbert_add_finrank hn F q
    omega
  have htop_q : part F q = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfin, finrank_piece hn])
  suffices htop : part F (q + 1) = ⊤ by
    have hsum := hilbert_add_finrank hn F (q + 1)
    rw [htop, finrank_top, finrank_piece hn] at hsum
    omega
  rw [Submodule.eq_top_iff']
  intro p
  rw [mem_part]
  have hp_hom : (p : MvPolynomial (Fin n) K).IsHomogeneous (q + 1) := p.2
  rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
  refine Ideal.sum_mem _ fun d hd => ?_
  simp only [Finset.mem_filter] at hd
  have hsum : ∑ i : Fin n, d i = q + 1 := by
    rw [← Finsupp.degree_eq_sum]
    exact hd.2
  obtain ⟨k, hk_pos⟩ : ∃ k : Fin n, 0 < d k := by
    by_contra h
    have hall0 : ∀ i : Fin n, d i = 0 := fun i => by
      by_contra hne
      exact h ⟨i, Nat.pos_of_ne_zero hne⟩
    have : ∑ i : Fin n, d i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    omega
  let d' : Fin n →₀ ℕ := d - Finsupp.single k 1
  have hd'_add : d' + Finsupp.single k 1 = d := by
    ext i
    simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hik : k = i
    · subst hik; simp; omega
    · simp [hik]
  have hd'_deg : d'.degree = q := by
    have := congrArg Finsupp.degree hd'_add
    rw [map_add, Finsupp.degree_single, hd.2] at this
    omega
  have hmon_mem : MvPolynomial.monomial d' (1 : K) ∈ Ideal.span (Set.range F) := by
    let p' : Piece n K q := ⟨MvPolynomial.monomial d' 1,
      MvPolynomial.isHomogeneous_monomial 1 hd'_deg⟩
    have : p' ∈ part F q := by rw [htop_q]; trivial
    exact this
  have hfac : MvPolynomial.monomial d ((p : MvPolynomial (Fin n) K).coeff d) =
      (MvPolynomial.C ((p : MvPolynomial (Fin n) K).coeff d) * MvPolynomial.X k) *
        MvPolynomial.monomial d' 1 := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one, add_comm (Finsupp.single k 1) d', hd'_add]
  rw [hfac]
  exact Ideal.mul_mem_left _ _ hmon_mem

theorem hilbert_eq_zero_of_ge (hn : 0 < n) {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) {q₀ j : ℕ}
    (hq₀ : hilbert F q₀ = 0) (hj : q₀ ≤ j) :
    hilbert F j = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction t with
  | zero => simpa using hq₀
  | succ t ih =>
    rw [← add_assoc]
    exact hilbert_succ_eq_zero hn F ih

/-- Extending a tuple of generators can only decrease `hilbert`. -/
theorem hilbert_prefix_ge (hn : 0 < n) {r₀ r : ℕ} (hr : r₀ ≤ r)
    (F : Fin r → MvPolynomial (Fin n) K) (j : ℕ) :
    hilbert F j ≤ hilbert (fun i : Fin r₀ => F (Fin.castLE hr i)) j := by
  have hle : part (fun i : Fin r₀ => F (Fin.castLE hr i)) j ≤
      part F j := by
    intro p hp
    rw [mem_part] at hp ⊢
    refine Ideal.span_mono ?_ hp
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hr i, rfl⟩
  have hfin := Submodule.finrank_mono hle
  have h₁ := hilbert_add_finrank hn F j
  have h₂ := hilbert_add_finrank hn (fun i : Fin r₀ => F (Fin.castLE hr i)) j
  omega

theorem finrank_pi_piece (hn : 0 < n) (K : Type*) [Field K] (r k : ℕ) :
    Module.finrank K (Fin r → Piece n K k) = r * dim n k := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_piece hn]

theorem macaulayMap_injective_iff_hilbert_eq (hn : 0 < n) {r j : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (hj : d ≤ j) (hcap : r * dim n (j - d) ≤ dim n j) :
    Function.Injective (macaulayMap F hF j hj) ↔
      hilbert F j = dim n j - r * dim n (j - d) := by
  have hq := hilbert_add_finrank hn F j
  rw [part_eq_range_macaulayMap F hF j hj] at hq
  have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj)
  rw [finrank_pi_piece hn] at hrn
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-! ## Homogeneous Macaulay injectivity and the second Koszul differential -/

/-- Injectivity descends to any smaller generator prefix and lower eligible degree. -/
theorem macaulayMap_injective_propagate (hn : 0 < n) {r' r j q : ℕ}
    (hr : r' ≤ r) (hj : d ≤ j) (hjq : j ≤ q)
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (hinj : Function.Injective (macaulayMap F hF q (by omega))) :
    Function.Injective
      (macaulayMap (fun i : Fin r' => F (Fin.castLE hr i))
        (fun i => hF (Fin.castLE hr i)) j hj) := by
  intro g₁ g₂ hEq
  have hsub :
      (∑ i : Fin r', (((g₁ - g₂) i : Piece n K (j - d)) : MvPolynomial (Fin n) K) *
        F (Fin.castLE hr i)) = 0 := by
    have hm : macaulayMap (fun i : Fin r' => F (Fin.castLE hr i))
        (fun i => hF (Fin.castLE hr i)) j hj (g₁ - g₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    exact congrArg Subtype.val hm
  let x : Fin n := ⟨0, hn⟩
  let xpow : MvPolynomial (Fin n) K := (MvPolynomial.X x) ^ (q - j)
  have hxpow_hom : xpow.IsHomogeneous (q - j) := MvPolynomial.isHomogeneous_X_pow x (q - j)
  have hxpow_ne : xpow ≠ 0 := pow_ne_zero (q - j) (MvPolynomial.X_ne_zero x)
  let gPad : Fin r → Piece n K (q - d) := fun i =>
    if hlt : i.1 < r' then
      ⟨xpow * (((g₁ - g₂) ⟨i.1, hlt⟩ : Piece n K (j - d)) : MvPolynomial (Fin n) K), by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hhom :
            (xpow * (((g₁ - g₂) ⟨i.1, hlt⟩ : Piece n K (j - d)) : MvPolynomial (Fin n) K)).IsHomogeneous
              ((q - j) + (j - d)) :=
          hxpow_hom.mul (((g₁ - g₂) ⟨i.1, hlt⟩).2)
        simpa [show (q - j) + (j - d) = q - d by omega] using hhom⟩
    else 0
  have hPadZero : macaulayMap F hF q (by omega) gPad = 0 := by
    ext1
    simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]
    let emb : Fin r' ↪ Fin r :=
      ⟨Fin.castLE hr, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
    have hsub_set :
        (∑ i : Fin r, (gPad i : MvPolynomial (Fin n) K) * F i) =
          ∑ i ∈ (Finset.univ : Finset (Fin r')).map emb,
            (gPad i : MvPolynomial (Fin n) K) * F i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hb
      have hge : ¬ b.1 < r' := fun hlt => hb ⟨⟨b.1, hlt⟩, Fin.ext rfl⟩
      simp [gPad, hge]
    rw [hsub_set, Finset.sum_map]
    have hpull :
        (∑ i : Fin r', (gPad (emb i) : MvPolynomial (Fin n) K) * F (emb i)) =
          xpow * ∑ i : Fin r',
            (((g₁ - g₂) i : Piece n K (j - d)) : MvPolynomial (Fin n) K) *
              F (Fin.castLE hr i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpad_i : (gPad (emb i) : MvPolynomial (Fin n) K) =
          xpow * (((g₁ - g₂) i : Piece n K (j - d)) : MvPolynomial (Fin n) K) := by
        change (gPad (Fin.castLE hr i) : MvPolynomial (Fin n) K) = _
        have hlt : (Fin.castLE hr i).1 < r' := i.isLt
        simp only [gPad, hlt, ↓reduceDIte]
        rfl
      rw [hpad_i]
      change (xpow * _) * F (Fin.castLE hr i) = _
      rw [mul_assoc]
    rw [hpull, hsub, mul_zero]
  have hgPad : gPad = 0 := hinj (by rw [hPadZero, map_zero])
  funext i
  have hi := congrFun hgPad (Fin.castLE hr i)
  have hlt : (Fin.castLE hr i).1 < r' := i.isLt
  simp only [gPad, hlt, ↓reduceDIte, Pi.zero_apply] at hi
  have hval : xpow * (((g₁ - g₂) i : Piece n K (j - d)) : MvPolynomial (Fin n) K) = 0 :=
    congrArg Subtype.val hi
  have hdiff_zero : (((g₁ - g₂) i : Piece n K (j - d)) : MvPolynomial (Fin n) K) = 0 :=
    (mul_eq_zero.mp hval).resolve_left hxpow_ne
  have hsub_i : (g₁ - g₂) i = 0 := Subtype.ext hdiff_zero
  exact sub_eq_zero.mp hsub_i


/-- The second Koszul differential, sending a coefficient on a pair of generators
to the corresponding alternating relation. -/
def koszulSecondMap {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (j : ℕ) (hj : 2 * d ≤ j) :
    (↥(koszulPairs r) → Piece n K (j - d - d)) →ₗ[K] (Fin r → Piece n K (j - d)) where
  toFun g b :=
    ⟨(∑ p : ↥(koszulPairs r),
        if p.1.2 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 else 0) -
      (∑ p : ↥(koszulPairs r),
        if p.1.1 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.2 else 0), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have h1 :
          (∑ p : ↥(koszulPairs r),
            if p.1.2 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 else 0).IsHomogeneous
              ((j - d - d) + d) := by
        refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun p _ => ?_
        split_ifs
        · exact ((g p).2).mul (hF p.1.1)
        · exact MvPolynomial.isHomogeneous_zero (σ := Fin n) (R := K) _
      have h2 :
          (∑ p : ↥(koszulPairs r),
            if p.1.1 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.2 else 0).IsHomogeneous
              ((j - d - d) + d) := by
        refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun p _ => ?_
        split_ifs
        · exact ((g p).2).mul (hF p.1.2)
        · exact MvPolynomial.isHomogeneous_zero (σ := Fin n) (R := K) _
      simpa [show (j - d - d) + d = j - d by omega] using h1.sub h2⟩
  map_add' g₁ g₂ := by
    funext b
    ext1
    change
      (∑ p : ↥(koszulPairs r),
          if p.1.2 = b then (((g₁ p : MvPolynomial (Fin n) K) + (g₂ p : MvPolynomial (Fin n) K)) * F p.1.1) else 0) -
        (∑ p : ↥(koszulPairs r),
          if p.1.1 = b then (((g₁ p : MvPolynomial (Fin n) K) + (g₂ p : MvPolynomial (Fin n) K)) * F p.1.2) else 0) =
      ((∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₁ p : MvPolynomial (Fin n) K) * F p.1.1 else 0) -
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₁ p : MvPolynomial (Fin n) K) * F p.1.2 else 0)) +
      ((∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₂ p : MvPolynomial (Fin n) K) * F p.1.1 else 0) -
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₂ p : MvPolynomial (Fin n) K) * F p.1.2 else 0))
    have hs1 :
        (∑ p : ↥(koszulPairs r),
          if p.1.2 = b then (((g₁ p : MvPolynomial (Fin n) K) + (g₂ p : MvPolynomial (Fin n) K)) * F p.1.1) else 0) =
        (∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₁ p : MvPolynomial (Fin n) K) * F p.1.1 else 0) +
        (∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₂ p : MvPolynomial (Fin n) K) * F p.1.1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    have hs2 :
        (∑ p : ↥(koszulPairs r),
          if p.1.1 = b then (((g₁ p : MvPolynomial (Fin n) K) + (g₂ p : MvPolynomial (Fin n) K)) * F p.1.2) else 0) =
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₁ p : MvPolynomial (Fin n) K) * F p.1.2 else 0) +
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₂ p : MvPolynomial (Fin n) K) * F p.1.2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hs1, hs2]
    ring
  map_smul' c g := by
    funext b
    ext1
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
    rw [smul_sub, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun p _ => ?_ <;> split_ifs <;>
      simp [Algebra.smul_mul_assoc]

theorem macaulayMap_comp_koszulSecondMap {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (j : ℕ) (hj : 2 * d ≤ j)
    (g : ↥(koszulPairs r) → Piece n K (j - d - d)) :
    macaulayMap F hF j (by omega) (koszulSecondMap F hF j hj g) = 0 := by
  ext1
  simp only [macaulayMap, koszulSecondMap, LinearMap.coe_mk, AddHom.coe_mk,
    ZeroMemClass.coe_zero, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      (∑ b : Fin r,
        (∑ p : ↥(koszulPairs r),
          if p.1.2 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 else 0) * F b) =
      ∑ p : ↥(koszulPairs r), ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 * F p.1.2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : ∀ b : Fin r,
        (if p.1.2 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 else 0) * F b =
          if p.1.2 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 * F p.1.2 else 0 := by
      intro b
      split_ifs with hb
      · rw [hb]
      · simp
    simp_rw [this]
    simp
  have h2 :
      (∑ b : Fin r,
        (∑ p : ↥(koszulPairs r),
          if p.1.1 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.2 else 0) * F b) =
      ∑ p : ↥(koszulPairs r), ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 * F p.1.2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : ∀ b : Fin r,
        (if p.1.1 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.2 else 0) * F b =
          if p.1.1 = b then ((g p : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F p.1.1 * F p.1.2 else 0 := by
      intro b
      split_ifs with hb
      · rw [← hb]; ring
      · simp
    simp_rw [this]
    simp
  rw [h1, h2, sub_self]

/-- If `macaulayMap F hF (j - d)` is injective, then `koszulSecondMap F hF j` is injective. -/
theorem koszulSecondMap_injective {r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (j : ℕ) (hj : 2 * d ≤ j)
    (hinj : Function.Injective (macaulayMap F hF (j - d) (by omega))) :
    Function.Injective (koszulSecondMap F hF j hj) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker] at hg
  suffices hstep : ∀ k : ℕ, ∀ p : ↥(koszulPairs r), r - k ≤ p.1.2.1 → g p = 0 by
    funext p
    exact hstep r p (by simp)
  intro k
  induction k with
  | zero =>
    intro p hp
    exfalso
    have := p.1.2.isLt
    omega
  | succ k ih =>
    intro p hp
    by_cases hprev : r - k ≤ p.1.2.1
    · exact ih p hprev
    · let b : Fin r := p.1.2
      have hgb : (koszulSecondMap F hF j hj g b : MvPolynomial (Fin n) K) = 0 := by
        rw [hg]; rfl
      simp only [koszulSecondMap, LinearMap.coe_mk, AddHom.coe_mk] at hgb
      have hright_zero :
          (∑ q : ↥(koszulPairs r),
            if q.1.1 = b then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F q.1.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with hqb
        · have hlt : b < q.1.2 := by
            have hmem := q.2
            simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rwa [hqb] at hmem
          have hge : r - k ≤ q.1.2.1 := by
            have : b.1 < q.1.2.1 := hlt
            change p.1.2.1 < q.1.2.1 at this
            omega
          rw [ih q hge]
          simp
        · rfl
      rw [hright_zero, sub_zero] at hgb
      let vec : Fin r → Piece n K (j - d - d) := fun a =>
        if hmem : (a, b) ∈ koszulPairs r then g ⟨(a, b), hmem⟩ else 0
      have hvec_zero : macaulayMap F hF (j - d) (by omega) vec = 0 := by
        ext1
        simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]
        have hsum_eq :
            (∑ a : Fin r, (vec a : MvPolynomial (Fin n) K) * F a) =
              ∑ q : ↥(koszulPairs r),
                if q.1.2 = b then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F q.1.1 else 0 := by
          have hexpand : ∀ q : ↥(koszulPairs r),
              (if q.1.2 = b then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F q.1.1 else 0) =
                ∑ a : Fin r,
                  if q.1 = (a, b) then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F a else 0 := by
            intro q
            have hterm_a : ∀ a : Fin r,
                (if q.1 = (a, b) then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F a else 0) =
                  if a = q.1.1 then
                    (if q.1.2 = b then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F q.1.1 else 0)
                  else 0 := by
              intro a
              rcases q with ⟨⟨q1, q2⟩, _⟩
              by_cases ha : q1 = a
              · subst ha
                by_cases hb : q2 = b
                · subst hb; simp
                · simp [hb]
              · have hna : a ≠ q1 := fun h => ha h.symm
                simp [ha, hna]
            simp_rw [hterm_a]
            simp
          simp_rw [hexpand]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hmem : (a, b) ∈ koszulPairs r
          · have hq_ite : ∀ q : ↥(koszulPairs r),
                (if q.1 = (a, b) then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F a else 0) =
                  if q = ⟨(a, b), hmem⟩ then
                    ((g ⟨(a, b), hmem⟩ : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F a
                  else 0 := by
              intro q
              by_cases hq : q = ⟨(a, b), hmem⟩
              · subst hq; simp
              · have hne : q.1 ≠ (a, b) := fun h => hq (Subtype.ext h)
                simp [hq, hne]
            simp_rw [hq_ite]
            simp [vec, hmem]
          · have hzero :
                (∑ q : ↥(koszulPairs r),
                  if q.1 = (a, b) then ((g q : Piece n K (j - d - d)) : MvPolynomial (Fin n) K) * F a else 0) = 0 := by
              refine Finset.sum_eq_zero fun q _ => ?_
              have hne : q.1 ≠ (a, b) := fun h => hmem (h ▸ q.2)
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            rw [hzero]
            simp [vec, hmem]
        rw [hsum_eq, hgb]
      have hvec : vec = 0 := hinj (by rw [hvec_zero, map_zero])
      have hp_pair : (p.1.1, b) ∈ koszulPairs r := p.2
      have hpa := congrFun hvec p.1.1
      simp only [vec, hp_pair, ↓reduceDIte, Pi.zero_apply] at hpa
      have hpeq : (⟨(p.1.1, b), hp_pair⟩ : ↥(koszulPairs r)) = p := Subtype.ext (Prod.ext rfl rfl)
      rwa [hpeq] at hpa

theorem frobergUntruncatedCoeff_succ_r (hd : 0 < d) (r j : ℕ) :
    frobergUntruncatedCoeff n d (r + 1) j = frobergUntruncatedCoeff n d r j - if d ≤ j then frobergUntruncatedCoeff n d r (j - d) else 0 := by
  simp only [← coeff_powerSeries_eq_frobergUntruncatedCoeff _ _ _ _ hd]
  rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

theorem frobergUntruncatedCoeff_zero (hd : 0 < d) (j : ℕ) : frobergUntruncatedCoeff n d 0 j = dim n j := by
  rw [← coeff_powerSeries_eq_frobergUntruncatedCoeff _ _ _ _ hd, pow_zero,
    one_mul, PowerSeries.coeff_mk]
  rfl

theorem frobergUntruncatedCoeff_of_lt_degree (r : ℕ) {j : ℕ} (hj : j < d) : frobergUntruncatedCoeff n d r j = dim n j := by
  simp [frobergUntruncatedCoeff, Nat.div_eq_of_lt hj, dim]

end
end TruthMines.Core.Algebra.ArtinianMinorEngine

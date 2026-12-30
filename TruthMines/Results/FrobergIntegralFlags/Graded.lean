module

public import TruthMines.Results.FrobergIntegralFlags.Statement

@[expose] public section

/-!
# Growth along a flag of homogeneous ideals

The homogeneous pieces, Macaulay map and vanishing argument generalize the
fixed-degree construction in `FrobergSixVariableQuartics.GradedPolynomialHilbert`.
The key bound here is `hilbert_step`. For every prefix, the drop in degree
`j` is at most the dimension *after* division by that prefix in degree `j-d`.
This accounts for relations of all orders without constructing a resolution.
-/

namespace TruthMines.Results.FrobergIntegralFlags

open TruthMines.Core.Algebra.ArtinianMinorEngine MvPolynomial Module

noncomputable section

variable {n d : ℕ} {K : Type*} [Field K]

theorem mem_exps {j : ℕ} (d : Fin n →₀ ℕ) :
    d ∈ exps n j ↔ d.degree = j := by
  simp only [exps, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_tupleSumFinset] at hv
    rw [Finsupp.degree_eq_sum]
    simpa [finsuppEquivFun] using hv
  · intro hd
    refine ⟨finsuppEquivFun n d, ?_, (finsuppEquivFun n).symm_apply_apply d⟩
    rw [mem_tupleSumFinset, ← hd, Finsupp.degree_eq_sum]
    rfl


private def pieceBasis (n : ℕ) (K : Type*) [Field K] (j : ℕ) :
    Basis {v : Fin n →₀ ℕ | v.degree = j} K (Piece n K j) :=
  (MvPolynomial.basisRestrictSupport K {v : Fin n →₀ ℕ | v.degree = j}).map
    (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
      (Fin n) K j)).symm

private instance degFintype (n j : ℕ) : Fintype {v : Fin n →₀ ℕ | v.degree = j} :=
  Fintype.ofFinset (exps n j) fun v => mem_exps v

instance pieceFinite (n : ℕ) (K : Type*) [Field K] (j : ℕ) :
    Module.Finite K (Piece n K j) :=
  Module.Finite.of_basis (pieceBasis n K j)

theorem finrank_piece (hn : 0 < n) (K : Type*) [Field K] (j : ℕ) :
    finrank K (Piece n K j) = dim n j := by
  rw [Module.finrank_eq_card_basis (pieceBasis n K j)]
  change @Fintype.card {v : Fin n →₀ ℕ // v ∈ {v | v.degree = j}} (degFintype n j) = _
  rw [degFintype, Fintype.card_ofFinset, exps, Finset.card_map]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact card_tupleSumFinset m j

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

/-- The subspace added by a map is at most as large as its source modulo
any subspace that maps into the old target. The graph over that subspace
embeds into the kernel of the sum map. -/
private theorem quotient_step {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Module.Finite K V] [Module.Finite K W]
    (S : Submodule K V) (I J : Submodule K W) (f : V →ₗ[K] W)
    (hf : ∀ x ∈ S, f x ∈ I) (hJ : J ≤ LinearMap.range (I.subtype.coprod f)) :
    finrank K (W ⧸ I) ≤ finrank K (W ⧸ J) + finrank K (V ⧸ S) := by
  let L := I.subtype.coprod f
  let g : S →ₗ[K] I := (f.comp S.subtype).codRestrict I fun x => hf _ x.2
  let graph : S →ₗ[K] LinearMap.ker L :=
    ((-g).prod S.subtype).codRestrict (LinearMap.ker L) fun x => by
      rw [LinearMap.mem_ker]
      change -f (x : V) + f (x : V) = 0
      exact neg_add_cancel _
  have hinj : Function.Injective graph := fun x y h =>
    Subtype.ext (congrArg (fun z : LinearMap.ker L => z.val.2) h)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hr : finrank K J ≤ finrank K (LinearMap.range L) := Submodule.finrank_mono hJ
  have he := L.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at he
  have hI := I.finrank_quotient_add_finrank
  have hJ' := J.finrank_quotient_add_finrank
  have hS := S.finrank_quotient_add_finrank
  omega

/-- Prefix of arbitrary length, including the empty prefix. -/
theorem hilbert_empty (hn : 0 < n) (F : ℕ → MvPolynomial (Fin n) K) (j : ℕ) :
    hilbert (takeForms F 0) j = dim n j := by
  have he : part (takeForms F 0) j = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    rw [mem_part, Ideal.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, hc⟩ := hp
    exact Subtype.ext (by simpa using hc.symm)
  have h := hilbert_add_finrank hn (takeForms F 0) j
  rw [he, finrank_bot, add_zero] at h
  exact h

/-- The exact-sequence inequality for adjoining a single generator. -/
theorem hilbert_step (F : ℕ → MvPolynomial (Fin n) K)
    (hF : ∀ i, (F i).IsHomogeneous d) (r : ℕ) {j : ℕ} (hj : d ≤ j) :
    hilbert (takeForms F r) j ≤
      hilbert (takeForms F (r + 1)) j + hilbert (takeForms F r) (j - d) := by
  let f : Piece n K (j - d) →ₗ[K] Piece n K j :=
    { toFun := fun g => ⟨g.val * F r, by
        rw [mem_homogeneousSubmodule]
        simpa [Nat.sub_add_cancel hj] using
          ((mem_homogeneousSubmodule _ _).mp g.2).mul (hF r)⟩
      map_add' := fun x y => Subtype.ext (add_mul x.val y.val _)
      map_smul' := fun a x => Subtype.ext (smul_mul_assoc a x.val _) }
  apply quotient_step (part (takeForms F r) (j-d)) (part (takeForms F r) j)
    (part (takeForms F (r+1)) j) f
  · intro x hx
    rw [mem_part] at hx ⊢
    exact Ideal.mul_mem_right _ _ hx
  · intro p hp
    rw [part_eq_range_macaulayMap (takeForms F (r + 1)) (fun i => hF i.val) j hj,
      LinearMap.mem_range] at hp
    obtain ⟨g, rfl⟩ := hp
    let a := macaulayMap (takeForms F r) (fun i => hF i.val) j hj (fun i => g i.castSucc)
    have ha : a ∈ part (takeForms F r) j := by
      rw [part_eq_range_macaulayMap (takeForms F r) (fun i => hF i.val) j hj]
      exact ⟨_, rfl⟩
    refine ⟨(⟨a, ha⟩, g (Fin.last r)), ?_⟩
    apply Subtype.ext
    exact (Fin.sum_univ_castSucc (fun i => (g i).val * F i.val)).symm

end
end TruthMines.Results.FrobergIntegralFlags

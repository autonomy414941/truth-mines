import TruthMines.FewFacetPolytopeDiameter.CanonicalPathEncoding
import Mathlib.Data.Nat.Bitwise

/-!
# Soundness of the Chirotope and Pseudomanifold Ridge CNF Encoding

This module formalizes the propositional CNF encoding `encode_path.py` (with `ridges=True`) from
`experiments/diameter-six-polytopes-thirteen-facets/` and proves its soundness over every uniform
chirotope `UniformChirotope m n` (`d = m + 1`, `m + 2 ≤ n`):

1. **Facet-ridge reachability and end-disjoint geodesics (`UniformChirotope.ReachWithin`,
   `UniformChirotope.IsDisjointFacetGeodesic`)**: invariance under global sign negation, vertex
   relabelling, and path reversal, plus the no-shortcut bound `(P i ∩ P j).card < m` for
   `i + 2 ≤ j`.
2. **Inversion-parity orientation law (`sign_eq_neg_one_pow_invCount_mul`, `eval_chiLit_iff`)**:
   adjacent-transposition induction proving that `chiLit` evaluates to `true` under
   `canonicalAssign C P₀` if and only if `C.sign τ = 1`.
3. **Complete clause-family soundness (`ClauseRule.toClause?_sound`,
   `verifyPathRefutation_sound`)**: every clause emitted by `encode_path.py` — including the
   16-clause three-term Grassmann–Plücker blocks, facet/path orientation equivalences, BFS
   reachability transitions, and the pseudomanifold `ridges` clauses — evaluates to `true` on the
   canonical assignment of any positively-oriented uniform chirotope realizing the geodesic.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-! ## Section 1: Facet-ridge reachability and end-disjoint facet geodesics -/

namespace UniformChirotope

/-- `C.ReachWithin P₀ j T` holds when `T` is reachable from `P₀` by at most `j` facet-ridge pivots
in `C` (sharing an `m`-element ridge at each step). -/
def ReachWithin {m n : ℕ} (C : UniformChirotope m n) (P₀ : Finset (Fin n)) :
    ℕ → Finset (Fin n) → Prop
  | 0, T => T = P₀
  | j + 1, T =>
      C.ReachWithin P₀ j T ∨
        ∃ U : Finset (Fin n), C.ReachWithin P₀ j U ∧ C.IsFacet T ∧ (U ∩ T).card = m

lemma reachWithin_isFacet {m n : ℕ} {C : UniformChirotope m n} {P₀ : Finset (Fin n)}
    (hP₀ : C.IsFacet P₀) :
    ∀ {j : ℕ} {T : Finset (Fin n)}, C.ReachWithin P₀ j T → C.IsFacet T
  | 0, _, rfl => hP₀
  | _ + 1, _, Or.inl h => reachWithin_isFacet hP₀ h
  | _ + 1, _, Or.inr ⟨_, _, hT, _⟩ => hT

lemma reachWithin_mono {m n : ℕ} {C : UniformChirotope m n} {P₀ T : Finset (Fin n)}
    {i j : ℕ} (hij : i ≤ j) (h : C.ReachWithin P₀ i T) : C.ReachWithin P₀ j T := by
  induction hij with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma reachWithin_trans {m n : ℕ} {C : UniformChirotope m n} {P₀ U : Finset (Fin n)}
    {i : ℕ} (h1 : C.ReachWithin P₀ i U) :
    ∀ {j : ℕ} {T : Finset (Fin n)}, C.ReachWithin U j T → C.ReachWithin P₀ (i + j) T
  | 0, _, rfl => by simpa using h1
  | j + 1, _, Or.inl h2 => Or.inl (reachWithin_trans h1 h2)
  | j + 1, T, Or.inr ⟨W, hW, hT, hcard⟩ =>
      Or.inr ⟨W, reachWithin_trans h1 hW, hT, hcard⟩

lemma reachWithin_symm {m n : ℕ} {C : UniformChirotope m n} {P₀ : Finset (Fin n)}
    (hP₀ : C.IsFacet P₀) :
    ∀ {j : ℕ} {T : Finset (Fin n)}, C.ReachWithin P₀ j T → C.ReachWithin T j P₀
  | 0, _, rfl => rfl
  | j + 1, _, Or.inl h => Or.inl (reachWithin_symm hP₀ h)
  | j + 1, T, Or.inr ⟨U, hU, _, hcard⟩ => by
      have hFacU : C.IsFacet U := reachWithin_isFacet hP₀ hU
      have h1 : C.ReachWithin T 1 U :=
        Or.inr ⟨T, rfl, hFacU, by rwa [Finset.inter_comm]⟩
      have h2 : C.ReachWithin U j P₀ := reachWithin_symm hP₀ hU
      simpa [Nat.add_comm 1 j] using reachWithin_trans h1 h2

lemma reachWithin_neg_iff {m n : ℕ} (C : UniformChirotope m n) (P₀ : Finset (Fin n)) :
    ∀ (j : ℕ) (T : Finset (Fin n)), C.neg.ReachWithin P₀ j T ↔ C.ReachWithin P₀ j T
  | 0, _ => Iff.rfl
  | j + 1, T => by
      simp only [ReachWithin, reachWithin_neg_iff C P₀ j, isFacet_neg_iff]

lemma isFacet_relabel_iff {m n : ℕ} (C : UniformChirotope m n) (π : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) :
    (C.relabel π.symm).IsFacet (T.image π) ↔ C.IsFacet T := by
  by_cases hcard : T.card = m + 1
  · have hcard' : (T.image π).card = m + 1 := by
      rw [Finset.card_image_of_injective _ π.injective, hcard]
    let eT : Fin (m + 1) → Fin n := fun i => T.orderEmbOfFin hcard i
    have heT_inj : Function.Injective eT := (T.orderEmbOfFin hcard).injective
    have heT_img : Finset.univ.image eT = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact T.orderEmbOfFin_mem hcard i
      · rw [Finset.card_image_of_injective _ heT_inj, Finset.card_fin, hcard]
    let τ : Fin (m + 1) → Fin n := π ∘ eT
    have hτ_inj : Function.Injective τ := π.injective.comp heT_inj
    have hτ_img : Finset.univ.image τ = T.image π := by
      rw [← heT_img, Finset.image_image]
    rw [isFacet_iff_of_enumeration (C.relabel π.symm) hτ_inj hτ_img,
      isFacet_iff_of_enumeration C heT_inj heT_img]
    have hsnoc : ∀ y : Fin n,
        (C.relabel π.symm).sign (Fin.snoc τ y) = C.sign (Fin.snoc eT (π.symm y)) := by
      intro y
      change C.sign (π.symm ∘ Fin.snoc (π ∘ eT) y) = C.sign (Fin.snoc eT (π.symm y))
      congr 1
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
    constructor
    · rintro ⟨s, hs, hall⟩
      refine ⟨s, hs, fun x hx => ?_⟩
      have hx' : π x ∉ T.image π := by
        intro hmem
        obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
        exact hx (π.injective hzx ▸ hz)
      have h := hall (π x) hx'
      rw [hsnoc (π x), Equiv.symm_apply_apply] at h
      exact h
    · rintro ⟨s, hs, hall⟩
      refine ⟨s, hs, fun y hy => ?_⟩
      have hy' : π.symm y ∉ T := by
        intro hmem
        apply hy
        exact Finset.mem_image.mpr ⟨π.symm y, hmem, π.apply_symm_apply y⟩
      rw [hsnoc y]
      exact hall (π.symm y) hy'
  · constructor
    · intro h
      have hc := h.card_eq
      rw [Finset.card_image_of_injective _ π.injective] at hc
      exact (hcard hc).elim
    · intro h
      exact (hcard h.card_eq).elim

lemma reachWithin_relabel_iff {m n : ℕ} (C : UniformChirotope m n) (π : Equiv.Perm (Fin n))
    (P₀ : Finset (Fin n)) :
    ∀ (j : ℕ) (T : Finset (Fin n)),
      (C.relabel π.symm).ReachWithin (P₀.image π) j (T.image π) ↔ C.ReachWithin P₀ j T
  | 0, T => by
      simp only [ReachWithin]
      exact ⟨fun h => Finset.image_injective π.injective h, fun h => h ▸ rfl⟩
  | j + 1, T => by
      simp only [ReachWithin, reachWithin_relabel_iff C π P₀ j, isFacet_relabel_iff]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨U', hU', hT, hcard⟩
        let U : Finset (Fin n) := U'.image π.symm
        have hUU' : U.image π = U' := by
          ext y
          simp [U, Equiv.apply_symm_apply]
        rw [← hUU', reachWithin_relabel_iff C π P₀ j] at hU'
        have hinter : (U ∩ T).card = m := by
          have himg : ((U ∩ T).image π).card = m := by
            rw [Finset.image_inter _ _ π.injective, hUU']
            exact hcard
          rwa [Finset.card_image_of_injective _ π.injective] at himg
        exact ⟨U, hU', hT, hinter⟩
      · rintro ⟨U, hU, hT, hcard⟩
        refine ⟨U.image π, (reachWithin_relabel_iff C π P₀ j U).mpr hU, hT, ?_⟩
        rw [← Finset.image_inter _ _ π.injective, Finset.card_image_of_injective _ π.injective,
          hcard]

/-- `P : Fin (k + 1) → Finset (Fin n)` is an end-disjoint facet geodesic of length `k` in `C`:
every `P i` is a facet of `C`, consecutive facets share an `m`-ridge, `P k` is not reachable from
`P 0` in `k - 1` steps (for `1 ≤ k`), and `P 0` is disjoint from `P k`. -/
structure IsDisjointFacetGeodesic {m n k : ℕ} (C : UniformChirotope m n)
    (P : Fin (k + 1) → Finset (Fin n)) : Prop where
  isFacet : ∀ i : Fin (k + 1), C.IsFacet (P i)
  adj_ridge : ∀ s : Fin k, (P s.castSucc ∩ P s.succ).card = m
  shortest : 1 ≤ k → ¬ C.ReachWithin (P 0) (k - 1) (P (Fin.last k))
  disjoint_ends : Disjoint (P 0) (P (Fin.last k))

lemma IsDisjointFacetGeodesic.neg {m n k : ℕ} {C : UniformChirotope m n}
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P) :
    C.neg.IsDisjointFacetGeodesic P where
  isFacet i := (C.isFacet_neg_iff (P i)).mpr (hP.isFacet i)
  adj_ridge := hP.adj_ridge
  shortest hk h := hP.shortest hk ((C.reachWithin_neg_iff (P 0) (k - 1) (P (Fin.last k))).mp h)
  disjoint_ends := hP.disjoint_ends

lemma IsDisjointFacetGeodesic.relabel {m n k : ℕ} {C : UniformChirotope m n}
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P)
    (π : Equiv.Perm (Fin n)) :
    (C.relabel π.symm).IsDisjointFacetGeodesic (fun i => (P i).image π) where
  isFacet i := (C.isFacet_relabel_iff π (P i)).mpr (hP.isFacet i)
  adj_ridge s := by
    rw [← Finset.image_inter _ _ π.injective, Finset.card_image_of_injective _ π.injective]
    exact hP.adj_ridge s
  shortest hk h :=
    hP.shortest hk ((C.reachWithin_relabel_iff π (P 0) (k - 1) (P (Fin.last k))).mp h)
  disjoint_ends := Finset.disjoint_left.mpr (by
    intro y hy0 hyk
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hy0
    obtain ⟨xk, hxk, hEq⟩ := Finset.mem_image.mp hyk
    exact Finset.disjoint_left.mp hP.disjoint_ends hx0 (π.injective hEq ▸ hxk))

lemma IsDisjointFacetGeodesic.rev {m n k : ℕ} {C : UniformChirotope m n}
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P) :
    C.IsDisjointFacetGeodesic (fun i => P i.rev) where
  isFacet i := hP.isFacet i.rev
  adj_ridge s := by
    have h1 : (s.castSucc).rev = (s.rev).succ := Fin.rev_castSucc s
    have h2 : (s.succ).rev = (s.rev).castSucc := Fin.rev_succ s
    rw [h1, h2, Finset.inter_comm]
    exact hP.adj_ridge s.rev
  shortest hk h := by
    have h0 : (0 : Fin (k + 1)).rev = Fin.last k := Fin.rev_zero k
    have hl : (Fin.last k).rev = 0 := Fin.rev_last k
    rw [h0, hl] at h
    exact hP.shortest hk (reachWithin_symm (hP.isFacet (Fin.last k)) h)
  disjoint_ends := by
    rw [Fin.rev_zero k, Fin.rev_last k]
    exact hP.disjoint_ends.symm

lemma IsDisjointFacetGeodesic.reach_prefix {m n k : ℕ} {C : UniformChirotope m n}
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P) :
    ∀ (t : ℕ) (ht : t ≤ k), C.ReachWithin (P 0) t (P ⟨t, Nat.lt_succ_of_le ht⟩)
  | 0, _ => rfl
  | t + 1, ht =>
      Or.inr ⟨P ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩,
        hP.reach_prefix t (Nat.le_of_succ_le ht),
        hP.isFacet ⟨t + 1, Nat.lt_succ_of_le ht⟩,
        hP.adj_ridge ⟨t, ht⟩⟩

lemma IsDisjointFacetGeodesic.reach_subsegment {m n k : ℕ} {C : UniformChirotope m n}
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P)
    {a : ℕ} :
    ∀ (d : ℕ) (had : a + d ≤ k),
      C.ReachWithin (P ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a d) had)⟩) d
        (P ⟨a + d, Nat.lt_succ_of_le had⟩)
  | 0, _ => rfl
  | d + 1, had =>
      Or.inr ⟨P ⟨a + d, Nat.lt_succ_of_le (Nat.le_of_succ_le had)⟩,
        hP.reach_subsegment d (Nat.le_of_succ_le had),
        hP.isFacet ⟨a + (d + 1), Nat.lt_succ_of_le had⟩,
        hP.adj_ridge ⟨a + d, had⟩⟩

/-- **No shortcut ridge or repeat**: facets at index distance `≥ 2` along a facet geodesic share
strictly fewer than `m` vertices. -/
theorem IsDisjointFacetGeodesic.inter_card_lt_of_dist_ge_two {m n k : ℕ}
    {C : UniformChirotope m n} {P : Fin (k + 1) → Finset (Fin n)}
    (hP : C.IsDisjointFacetGeodesic P) {i j : Fin (k + 1)} (hij : i.val + 2 ≤ j.val) :
    (P i ∩ P j).card < m := by
  by_contra hge
  have hm_le : m ≤ (P i ∩ P j).card := Nat.le_of_not_lt hge
  have hi_card : (P i).card = m + 1 := (hP.isFacet i).card_eq
  have hj_card : (P j).card = m + 1 := (hP.isFacet j).card_eq
  have hle_max : (P i ∩ P j).card ≤ m + 1 := by
    rw [← hi_card]
    exact Finset.card_le_card Finset.inter_subset_left
  have hk1 : 1 ≤ k := by omega
  have hpre : C.ReachWithin (P 0) i.val (P i) := hP.reach_prefix i.val (Nat.le_of_lt_succ i.isLt)
  have hsuf : C.ReachWithin (P j) (k - j.val) (P (Fin.last k)) := by
    have hj_le : j.val + (k - j.val) ≤ k := by omega
    have h := hP.reach_subsegment (a := j.val) (k - j.val) hj_le
    have hlast : (⟨j.val + (k - j.val), Nat.lt_succ_of_le hj_le⟩ : Fin (k + 1)) = Fin.last k := by
      ext; simp; omega
    simpa [hlast] using h
  rcases Nat.eq_or_lt_of_le hle_max with heq | hlt
  · have hPi_eq : P i = P j := by
      have h1 : P i ∩ P j = P i :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : P i ∩ P j = P j :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h1.symm.trans h2
    rw [hPi_eq] at hpre
    have htot := reachWithin_trans hpre hsuf
    exact hP.shortest hk1 (reachWithin_mono (by omega) htot)
  · have hm_eq : (P i ∩ P j).card = m := by omega
    have hmid : C.ReachWithin (P i) 1 (P j) := Or.inr ⟨P i, rfl, hP.isFacet j, hm_eq⟩
    have htot := reachWithin_trans (reachWithin_trans hpre hmid) hsuf
    exact hP.shortest hk1 (reachWithin_mono (by omega) htot)

end UniformChirotope

/-! ## Section 2: Bitmask variable encoding, canonical assignment, and inversion parity -/

/-- Bitmask of a `List ℕ`. -/
def maskNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => (2 ^ x) ||| maskNat xs

/-- `Finset (Fin n)` decoded from a bitmask `msk : ℕ`. -/
def finsetOfMask (n msk : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => msk.testBit x.val)

/-- `Finset (Fin n)` of vertices in `Fin n` whose numeric value appears in `L`. -/
def listToFinset (n : ℕ) (L : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val ∈ L)

lemma testBit_maskNat (L : List ℕ) (i : ℕ) :
    (maskNat L).testBit i = decide (i ∈ L) := by
  induction L with
  | nil => simp [maskNat]
  | cons a as ih =>
      simp only [maskNat, Nat.testBit_or, Nat.testBit_two_pow, ih, List.mem_cons]
      by_cases h : a = i
      · subst h; simp
      · have h' : i ≠ a := fun hia => h hia.symm
        simp [h, h']

lemma finsetOfMask_maskNat (n : ℕ) (L : List ℕ) :
    finsetOfMask n (maskNat L) = listToFinset n L := by
  ext x
  simp [finsetOfMask, listToFinset, testBit_maskNat]

lemma maskNat_lt_two_pow {n : ℕ} :
    ∀ {L : List ℕ}, (∀ a ∈ L, a < n) → maskNat L < 2 ^ n
  | [], _ => Nat.two_pow_pos n
  | a :: as, hL =>
      Nat.or_lt_two_pow
        (Nat.pow_lt_pow_right (by omega) (hL a (List.mem_cons_self ..)))
        (maskNat_lt_two_pow (fun x hx => hL x (List.mem_cons_of_mem _ hx)))

/-- Variable encodings into `ℕ` with disjoint residue classes modulo `3`. -/
def chiVar (L : List ℕ) : ℕ := 3 * maskNat L
def facVar (T : List ℕ) : ℕ := 3 * maskNat T + 1
def reachVar (n j : ℕ) (T : List ℕ) : ℕ := 3 * (j * (2 ^ n) + maskNat T) + 2

open Classical in
/-- Canonical truth assignment induced by a uniform chirotope `C` and start facet `P₀`. -/
noncomputable def canonicalAssign {m n : ℕ} (C : UniformChirotope m n)
    (P₀ : Finset (Fin n)) (v : ℕ) : Bool :=
  if v % 3 = 0 then
    let S := finsetOfMask n (v / 3)
    if h : S.card = m + 2 then
      decide (C.sign (fun i => S.orderEmbOfFin h i) = 1)
    else
      false
  else if v % 3 = 1 then
    decide (C.IsFacet (finsetOfMask n (v / 3)))
  else
    let q := v / 3
    decide (C.ReachWithin P₀ (q / 2 ^ n) (finsetOfMask n (q % 2 ^ n)))

open Classical in
lemma canonicalAssign_chiVar {m n : ℕ} (C : UniformChirotope m n) (P₀ : Finset (Fin n))
    {L : List ℕ} (hcard : (listToFinset n L).card = m + 2) :
    canonicalAssign C P₀ (chiVar L) =
      decide (C.sign (fun i => (listToFinset n L).orderEmbOfFin hcard i) = 1) := by
  have hmod : (3 * maskNat L) % 3 = 0 := Nat.mul_mod_right 3 _
  have hdiv : (3 * maskNat L) / 3 = maskNat L := Nat.mul_div_right _ (by omega)
  unfold canonicalAssign chiVar
  simp [hmod, hdiv, finsetOfMask_maskNat, hcard]

open Classical in
lemma canonicalAssign_facVar {m n : ℕ} (C : UniformChirotope m n) (P₀ : Finset (Fin n))
    (T : List ℕ) :
    canonicalAssign C P₀ (facVar T) = decide (C.IsFacet (listToFinset n T)) := by
  have hmod : (3 * maskNat T + 1) % 3 = 1 := by omega
  have hdiv : (3 * maskNat T + 1) / 3 = maskNat T := by omega
  unfold canonicalAssign facVar
  simp [hmod, hdiv, finsetOfMask_maskNat]

open Classical in
lemma canonicalAssign_reachVar {m n : ℕ} (C : UniformChirotope m n) (P₀ : Finset (Fin n))
    (j : ℕ) {T : List ℕ} (hT : ∀ a ∈ T, a < n) :
    canonicalAssign C P₀ (reachVar n j T) =
      decide (C.ReachWithin P₀ j (listToFinset n T)) := by
  have hmsk : maskNat T < 2 ^ n := maskNat_lt_two_pow hT
  have hmod0 : (3 * (j * (2 ^ n) + maskNat T) + 2) % 3 ≠ 0 := by omega
  have hmod1 : (3 * (j * (2 ^ n) + maskNat T) + 2) % 3 ≠ 1 := by omega
  have hdiv : (3 * (j * (2 ^ n) + maskNat T) + 2) / 3 = j * (2 ^ n) + maskNat T := by omega
  have hq_div : (j * (2 ^ n) + maskNat T) / 2 ^ n = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt hmsk, Nat.zero_add]
  have hq_mod : (j * (2 ^ n) + maskNat T) % 2 ^ n = maskNat T := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmsk]
  unfold canonicalAssign reachVar
  simp only [hmod0, hmod1, ↓reduceIte, hdiv, hq_div, hq_mod, finsetOfMask_maskNat]

/-- Number of inversions `(i < j, L[j] < L[i])` in a list of natural numbers. -/
def invCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (y < x)) + invCount xs

/-- Signed chirotope literal matching `encode_path.py`'s `parity(seq) * chi[sorted(seq)]`. -/
def chiLit (L : List ℕ) : Lit :=
  ⟨chiVar L, invCount L % 2 == 0⟩

/-- Inversion set of a finite sequence `g : Fin r → ℕ`. -/
def invFinset {r : ℕ} (g : Fin r → ℕ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)

private lemma countP_ofFn {r : ℕ} (f : Fin r → ℕ) (p : ℕ → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter (fun j : Fin r => p (f j) = true)).card := by
  induction r with
  | zero => simp
  | succ r' ih =>
      rw [List.ofFn_succ, List.countP_cons, ih (fun i => f i.succ)]
      simp only [Finset.card_filter]
      rw [Fin.sum_univ_succ, Nat.add_comm (Finset.sum ..)]

private lemma invCount_ofFn :
    ∀ {r : ℕ} (g : Fin r → ℕ), invCount (List.ofFn g) = (invFinset g).card
  | 0, g => by simp [invCount, invFinset]
  | r + 1, g => by
      rw [List.ofFn_succ, invCount, invCount_ofFn (fun i => g i.succ), countP_ofFn]
      simp only [decide_eq_true_eq, invFinset, Finset.card_filter]
      symm
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp [Fin.pos_iff_ne_zero]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ]
        have hnot : ¬ (i.succ < (0 : Fin (r + 1))) := not_lt.mpr (Fin.zero_le _)
        simp [hnot, Fin.succ_lt_succ_iff]

private lemma invFinset_card_swap_adj {r : ℕ} (g : Fin r → ℕ) {k : ℕ} (hk : k + 1 < r)
    (hinv : g ⟨k + 1, hk⟩ < g ⟨k, Nat.lt_of_succ_lt hk⟩) :
    (invFinset (g ∘ Equiv.swap (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin r) ⟨k + 1, hk⟩)).card + 1 =
      (invFinset g).card := by
  let i₀ : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i₁ : Fin r := ⟨k + 1, hk⟩
  let σ : Equiv.Perm (Fin r) := Equiv.swap i₀ i₁
  let Φ : Fin r × Fin r → Fin r × Fin r := fun p => (σ p.1, σ p.2)
  have hΦ_inj : Function.Injective Φ := fun p q h =>
    Prod.ext (σ.injective (congr_arg Prod.fst h)) (σ.injective (congr_arg Prod.snd h))
  have hi₀_lt : i₀ < i₁ := by show k < k + 1; omega
  have hmem₀ : (i₀, i₁) ∈ invFinset g := by
    simp [invFinset, hi₀_lt, i₀, i₁, hinv]
  have himg : (invFinset (g ∘ σ)).image Φ = (invFinset g).erase (i₀, i₁) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_erase, ne_eq, invFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Φ, Function.comp_apply]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨huv, hguv⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hne_pair : (u, v) ≠ (i₁, i₀) := by
        rintro hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact absurd huv (not_lt.mpr (le_of_lt hi₀_lt))
      have hne_img : (σ u, σ v) ≠ (i₀, i₁) := by
        intro hpair
        apply hne_pair
        have h1 := σ.injective ( by simpa [σ, Equiv.swap_apply_right] using congr_arg Prod.fst hpair : σ u = σ i₁ )
        have h2 := σ.injective ( by simpa [σ, Equiv.swap_apply_left] using congr_arg Prod.snd hpair : σ v = σ i₀ )
        exact Prod.ext h1 h2
      have hne_fwd : (u, v) ≠ (i₀, i₁) := by
        rintro hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hguv
        exact Nat.lt_asymm hinv hguv
      have hσlt : σ u < σ v := by
        by_cases hu0 : u = i₀
        · subst hu0
          have hv1 : v ≠ i₁ := fun h => hne_fwd (Prod.ext rfl h)
          have hv0 : v ≠ i₀ := ne_of_gt huv
          rw [show σ i₀ = i₁ from Equiv.swap_apply_left i₀ i₁,
            show σ v = v from Equiv.swap_apply_of_ne_of_ne hv0 hv1]
          show k + 1 < v.val
          have : k < v.val := huv
          have : v.val ≠ k + 1 := fun h => hv1 (Fin.ext h)
          omega
        · by_cases hu1 : u = i₁
          · subst hu1
            have hv0 : v ≠ i₀ := fun h => by subst h; exact absurd huv (not_lt.mpr (le_of_lt hi₀_lt))
            have hv1 : v ≠ i₁ := ne_of_gt huv
            rw [show σ i₁ = i₀ from Equiv.swap_apply_right i₀ i₁,
              show σ v = v from Equiv.swap_apply_of_ne_of_ne hv0 hv1]
            exact lt_trans hi₀_lt huv
          · rw [show σ u = u from Equiv.swap_apply_of_ne_of_ne hu0 hu1]
            by_cases hv0 : v = i₀
            · subst hv0
              rw [show σ i₀ = i₁ from Equiv.swap_apply_left i₀ i₁]
              exact lt_trans huv hi₀_lt
            · by_cases hv1 : v = i₁
              · subst hv1
                rw [show σ i₁ = i₀ from Equiv.swap_apply_right i₀ i₁]
                show u.val < k
                have : u.val < k + 1 := huv
                have : u.val ≠ k := fun h => hu0 (Fin.ext h)
                omega
              · rw [show σ v = v from Equiv.swap_apply_of_ne_of_ne hv0 hv1]
                exact huv
      exact ⟨hne_img, hσlt, hguv⟩
    · rintro ⟨hne, hab, hgab⟩
      refine ⟨(σ a, σ b), ⟨?_, ?_⟩, ?_⟩
      · have hne_rev : (a, b) ≠ (i₁, i₀) := by
          rintro hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact absurd hab (not_lt.mpr (le_of_lt hi₀_lt))
        by_cases ha0 : a = i₀
        · subst ha0
          have hb1 : b ≠ i₁ := fun h => hne (Prod.ext rfl h)
          have hb0 : b ≠ i₀ := ne_of_gt hab
          rw [show σ i₀ = i₁ from Equiv.swap_apply_left i₀ i₁,
            show σ b = b from Equiv.swap_apply_of_ne_of_ne hb0 hb1]
          show k + 1 < b.val
          have : k < b.val := hab
          have : b.val ≠ k + 1 := fun h => hb1 (Fin.ext h)
          omega
        · by_cases ha1 : a = i₁
          · subst ha1
            have hb0 : b ≠ i₀ := fun h => hne_rev (Prod.ext rfl h)
            have hb1 : b ≠ i₁ := ne_of_gt hab
            rw [show σ i₁ = i₀ from Equiv.swap_apply_right i₀ i₁,
              show σ b = b from Equiv.swap_apply_of_ne_of_ne hb0 hb1]
            exact lt_trans hi₀_lt hab
          · rw [show σ a = a from Equiv.swap_apply_of_ne_of_ne ha0 ha1]
            by_cases hb0 : b = i₀
            · subst hb0
              rw [show σ i₀ = i₁ from Equiv.swap_apply_left i₀ i₁]
              exact lt_trans hab hi₀_lt
            · by_cases hb1 : b = i₁
              · subst hb1
                rw [show σ i₁ = i₀ from Equiv.swap_apply_right i₀ i₁]
                show a.val < k
                have : a.val < k + 1 := hab
                have : a.val ≠ k := fun h => ha0 (Fin.ext h)
                omega
              · rw [show σ b = b from Equiv.swap_apply_of_ne_of_ne hb0 hb1]
                exact hab
      · simpa [σ] using hgab
      · simp [σ]
  have hcard_eq : ((invFinset (g ∘ σ)).image Φ).card = ((invFinset g).erase (i₀, i₁)).card :=
    congr_arg Finset.card himg
  rw [Finset.card_image_of_injective _ hΦ_inj] at hcard_eq
  rw [hcard_eq]
  exact Finset.card_erase_add_one hmem₀

private lemma exists_adj_inversion {r : ℕ} {g : Fin r → ℕ} {i j : Fin r}
    (hij : i < j) (hinv : g j < g i) :
    ∃ (k : ℕ) (hk : k + 1 < r), g ⟨k + 1, hk⟩ < g ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have haux : ∀ (d : ℕ) (a b : Fin r), b.val - a.val = d → a < b → g b < g a →
      ∃ (k : ℕ) (hk : k + 1 < r), g ⟨k + 1, hk⟩ < g ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro a b hd hab hba
        by_cases hstep : a.val + 1 = b.val
        · have hk_lt : a.val + 1 < r := by rw [hstep]; exact b.isLt
          refine ⟨a.val, hk_lt, ?_⟩
          have hb_eq : (⟨a.val + 1, hk_lt⟩ : Fin r) = b := Fin.ext hstep
          have ha_eq : (⟨a.val, Nat.lt_of_succ_lt hk_lt⟩ : Fin r) = a := Fin.ext rfl
          simpa [hb_eq, ha_eq] using hba
        · have ha1_lt : a.val + 1 < b.val := by
            have : a.val < b.val := hab
            omega
          let a1 : Fin r := ⟨a.val + 1, Nat.lt_trans ha1_lt b.isLt⟩
          by_cases h1 : g a1 < g a
          · refine ⟨a.val, Nat.lt_trans ha1_lt b.isLt, ?_⟩
            have ha_eq : (⟨a.val, Nat.lt_of_succ_lt (Nat.lt_trans ha1_lt b.isLt)⟩ : Fin r) = a :=
              Fin.ext rfl
            simpa [ha_eq] using h1
          · have hle : g a ≤ g a1 := Nat.le_of_not_lt h1
            exact ih (b.val - a1.val) (by show b.val - (a.val + 1) < d; omega)
              a1 b rfl ha1_lt (lt_of_lt_of_le hba hle)
  exact haux (j.val - i.val) i j rfl hij hinv

/-- Orientation sign of any injective `(m + 2)`-tuple `τ` equals `(-1)^(invCount τ)` times the
orientation sign of the sorted `(m + 2)`-tuple of `image τ`. -/
theorem sign_eq_neg_one_pow_invCount_mul {m n : ℕ} (C : UniformChirotope m n)
    {τ : Fin (m + 2) → Fin n} (hτ : Function.Injective τ)
    {S : Finset (Fin n)} (hS : Finset.univ.image τ = S) (hcard : S.card = m + 2) :
    C.sign τ =
      (-1 : Int) ^ invCount (List.ofFn (fun i => (τ i).val)) *
        C.sign (fun i => S.orderEmbOfFin hcard i) := by
  have hmain : ∀ (c : ℕ) (τ : Fin (m + 2) → Fin n),
      Function.Injective τ →
      Finset.univ.image τ = S →
      invCount (List.ofFn (fun i => (τ i).val)) = c →
      C.sign τ = (-1 : Int) ^ c * C.sign (fun i => S.orderEmbOfFin hcard i) := by
    intro c
    induction c with
    | zero =>
        intro τ hτ_inj hτ_img hinv0
        rw [invCount_ofFn] at hinv0
        have hstrict : StrictMono τ := by
          intro i j hij
          by_contra hnot
          have hle : τ j ≤ τ i := not_lt.mp hnot
          have hne : τ i ≠ τ j := fun h => ne_of_lt hij (hτ_inj h)
          have hlt_fin : τ j < τ i := lt_of_le_of_ne hle hne.symm
          have hlt : (τ j).val < (τ i).val := hlt_fin
          have hmem : (i, j) ∈ invFinset (fun k => (τ k).val) := by
            simp only [invFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hij, hlt⟩
          have hpos : 0 < (invFinset (fun k => (τ k).val)).card :=
            Finset.card_pos.mpr ⟨(i, j), hmem⟩
          omega
        have hmemS : ∀ x, τ x ∈ S := fun x => by
          rw [← hτ_img]
          exact Finset.mem_image_of_mem τ (Finset.mem_univ x)
        have hEq : τ = fun i => S.orderEmbOfFin hcard i :=
          Finset.orderEmbOfFin_unique hcard hmemS hstrict
        rw [hEq]
        simp
    | succ c' ih =>
        intro τ hτ_inj hτ_img hinv_succ
        have hcard_inv : (invFinset (fun i => (τ i).val)).card = c' + 1 := by
          rwa [← invCount_ofFn]
        have hne_emp : (invFinset (fun i => (τ i).val)).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨⟨i, j⟩, hmem⟩ := hne_emp
        simp only [invFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨k, hk, hadj⟩ := exists_adj_inversion (g := fun i => (τ i).val) hmem.1 hmem.2
        let i₀ : Fin (m + 2) := ⟨k, Nat.lt_of_succ_lt hk⟩
        let i₁ : Fin (m + 2) := ⟨k + 1, hk⟩
        let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap i₀ i₁
        let τ' : Fin (m + 2) → Fin n := τ ∘ σ
        have hτ'_inj : Function.Injective τ' := hτ_inj.comp σ.injective
        have hτ'_img : Finset.univ.image τ' = S := by
          rw [← hτ_img]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, τ', Function.comp_apply]
          exact ⟨fun ⟨a, ha⟩ => ⟨σ a, ha⟩, fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa [σ] using ha⟩⟩
        have hτ'_inv : invCount (List.ofFn (fun i => (τ' i).val)) = c' := by
          rw [invCount_ofFn]
          have hdec : (invFinset (fun i => (τ' i).val)).card + 1 =
              (invFinset (fun i => (τ i).val)).card :=
            invFinset_card_swap_adj (fun i => (τ i).val) hk hadj
          omega
        have hih := ih τ' hτ'_inj hτ'_img hτ'_inv
        have hperm : C.sign τ' = -C.sign τ := by
          have hne01 : i₀ ≠ i₁ := fun h => by
            have := congr_arg Fin.val h
            dsimp [i₀, i₁] at this
            omega
          simpa [τ', σ, Equiv.Perm.sign_swap hne01] using C.sign_perm τ σ
        have hsignτ : C.sign τ = -C.sign τ' := by linarith
        rw [hsignτ, hih, pow_succ]
        ring
  exact hmain _ τ hτ hS rfl

lemma listToFinset_ofFn {r n : ℕ} (τ : Fin r → Fin n) :
    listToFinset n (List.ofFn (fun i => (τ i).val)) = Finset.univ.image τ := by
  ext x
  simp only [listToFinset, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_ofFn,
    Finset.mem_image]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, Fin.ext hi⟩, fun ⟨i, hi⟩ => ⟨i, congr_arg Fin.val hi⟩⟩

open Classical in
/-- Fundamental literal semantics: for any injective `(m + 2)`-tuple `τ`, `chiLit` evaluates to
`true` under `canonicalAssign C P₀` iff `C.sign τ = 1` (and to `false` iff `C.sign τ = -1`). -/
theorem eval_chiLit_eq_decide {m n : ℕ} (C : UniformChirotope m n) (P₀ : Finset (Fin n))
    {τ : Fin (m + 2) → Fin n} (hτ : Function.Injective τ) :
    (chiLit (List.ofFn (fun i => (τ i).val))).eval (canonicalAssign C P₀) =
      decide (C.sign τ = 1) := by
  let L := List.ofFn (fun i => (τ i).val)
  let S := listToFinset n L
  have hS : Finset.univ.image τ = S := (listToFinset_ofFn τ).symm
  have hcard : S.card = m + 2 := by
    rw [← hS, Finset.card_image_of_injective _ hτ, Finset.card_fin]
  have hsign := sign_eq_neg_one_pow_invCount_mul C hτ hS hcard
  let eS : Fin (m + 2) → Fin n := fun i => S.orderEmbOfFin hcard i
  have heS_vals : C.sign eS = 1 ∨ C.sign eS = -1 :=
    C.sign_values (S.orderEmbOfFin hcard).injective
  have hchi := canonicalAssign_chiVar C P₀ (L := L) hcard
  unfold chiLit Lit.eval
  dsimp only
  rw [hchi]
  change (decide (C.sign eS = 1) == (invCount L % 2 == 0)) = decide (C.sign τ = 1)
  rcases Nat.mod_two_eq_zero_or_one (invCount L) with hpar | hpar
  · have hpow : (-1 : Int) ^ invCount L = 1 := by
      have : Even (invCount L) := Nat.even_iff.mpr hpar
      exact this.neg_one_pow
    rw [hsign, hpow, one_mul]
    change (decide (C.sign eS = 1) == (invCount L % 2 == 0)) = decide (C.sign eS = 1)
    rw [hpar]
    cases decide (C.sign eS = 1) <;> rfl
  · have hpow : (-1 : Int) ^ invCount L = -1 := by
      have : Odd (invCount L) := Nat.odd_iff.mpr hpar
      exact this.neg_one_pow
    rw [hsign, hpow, neg_one_mul]
    change (decide (C.sign eS = 1) == (invCount L % 2 == 0)) = decide (-C.sign eS = 1)
    rw [hpar]
    rcases heS_vals with h1 | h1 <;> simp [h1]

end TruthMines.FewFacetPolytopeDiameter

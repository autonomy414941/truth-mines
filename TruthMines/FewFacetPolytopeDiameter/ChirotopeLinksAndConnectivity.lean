import TruthMines.FewFacetPolytopeDiameter.ChirotopeEncodingSoundness

/-!
# Vertex-Figure Link Realizability and Facet-Ridge Graph Connectivity

To pass unconditionally from the exclusion of end-disjoint facet geodesics to true facet-ridge
diameter bounds on every general-position point configuration `p : Fin n → (Fin (m + 1) → ℝ)`
(`d = m + 1`), two geometric properties are required in `bremner_deza_hua_schewe_diameter_reduction`:

1. **Universal Facet-Ridge Connectivity (`chirotopeOfPoints_facet_connected`)**:
   Every pair of facets `F, G` of `chirotopeOfPoints hgp` is connected by a finite facet-ridge walk.
   We prove this in arbitrary dimension by translating the barycenter of `p` to the origin so that
   every facet `T` admits a canonical polar normal `a_T` with `⟨a_T, q_t⟩ = 1` (`t ∈ T`) and
   `⟨a_T, q_x⟩ < 1` (`x ∉ T`), and performing a strict polar simplex-pivot ascent toward
   `c_G = ∑_{g ∈ G} q_g` using `UniformChirotope.ridge_in_second_facet`.
2. **Vertex-Figure Contraction and Central-Projection Realizability
   (`UniformChirotope.contract`, `isFacet_contract_iff`, `reachWithin_liftLinkSet`,
   `exists_generalPosition_link_points`)**:
   Contracting a uniform chirotope `C : UniformChirotope (m + 1) (n + 1)` at any vertex `v` yields
   a valid `UniformChirotope m n` whose facets and facet-ridge walks correspond bijectively to the
   facets and walks of `C` containing `v`. When `C = chirotopeOfPoints hgp` and `v` belongs to a
   facet `F` (`m + 2 ≤ n`), tilting the strict supporting hyperplane of `F` at `v` and centrally
   projecting `p(u) - p(v)` produces a general-position point configuration
   `p' : Fin n → (Fin (m + 1) → ℝ)` whose chirotope agrees with `(chirotopeOfPoints hgp).contract v`
   up to global orientation sign (`neg`).
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-! ## Section 1: Low-dimensional and simplex base cases -/

namespace UniformChirotope

@[ext]
lemma ext {m n : ℕ} {C₁ C₂ : UniformChirotope m n}
    (h : ∀ τ : Fin (m + 2) → Fin n, C₁.sign τ = C₂.sign τ) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
  funext τ
  exact h τ

lemma eq_univ_of_isFacet_of_le {m n : ℕ} {C : UniformChirotope m n} (hle : n ≤ m + 1)
    {F : Finset (Fin n)} (hF : C.IsFacet F) : F = Finset.univ := by
  apply Finset.eq_univ_of_card
  have h1 := hF.card_eq
  have h2 := Finset.card_le_univ F
  simp only [Fintype.card_fin] at h2 ⊢
  omega

lemma reachWithin_of_le {m n : ℕ} {C : UniformChirotope m n} (hle : n ≤ m + 1)
    {F G : Finset (Fin n)} (hF : C.IsFacet F) (hG : C.IsFacet G) (k : ℕ) :
    C.ReachWithin F k G := by
  have hFG : G = F := by
    rw [eq_univ_of_isFacet_of_le hle hF, eq_univ_of_isFacet_of_le hle hG]
  exact C.reachWithin_mono (Nat.zero_le k) hFG

/-- In dimension `d = 1` (`m = 0`), every pair of facets in any uniform chirotope on `n` elements
lies within `n - 1` facet-ridge steps (in fact at most `1` step whenever `F ≠ G`). -/
theorem dim_one_reachWithin {n : ℕ} (C : UniformChirotope 0 n)
    {F G : Finset (Fin n)} (hF : C.IsFacet F) (hG : C.IsFacet G) :
    C.ReachWithin F (n - 1) G := by
  by_cases hFG : G = F
  · exact C.reachWithin_mono (Nat.zero_le _) hFG
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hF.card_eq
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hG.card_eq
    have hab : a ≠ b := fun h => hFG (by rw [ha, hb, h])
    have hpair : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
    have hn : 2 ≤ n := by
      have hle := Finset.card_le_univ ({a, b} : Finset (Fin n))
      simpa [hpair] using hle
    have hinter : (F ∩ G).card = 0 := by
      rw [ha, hb]
      simp [hab]
    have hstep : C.ReachWithin F 1 G := Or.inr ⟨F, rfl, hG, hinter⟩
    exact C.reachWithin_mono (by omega) hstep

/-! ## Section 2: Uniform-chirotope contraction (`contract`) and vertex-link walks -/

/-- Lift a `k`-tuple in `Fin n` to a `(k + 1)`-tuple in `Fin (n + 1)` headed by `v`. -/
def liftLinkTuple {n k : ℕ} (v : Fin (n + 1)) (τ : Fin k → Fin n) :
    Fin (k + 1) → Fin (n + 1) :=
  Fin.cons v (v.succAbove ∘ τ)

/-- Lift a subset `T ⊆ Fin n` into `Fin (n + 1)` as `insert v (T.image v.succAbove)`. -/
def liftLinkSet {n : ℕ} (v : Fin (n + 1)) (T : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert v (T.image v.succAbove)

/-- Project a subset `F ⊆ Fin (n + 1)` containing `v` to its link subset in `Fin n`. -/
def projLinkSet {n : ℕ} (v : Fin (n + 1)) (F : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun x => v.succAbove x ∈ F)

private lemma exists_succAbove_eq_of_ne {n : ℕ} (v u : Fin (n + 1)) (hne : u ≠ v) :
    ∃ x : Fin n, v.succAbove x = u := by
  by_cases hlt : u.val < v.val
  · refine ⟨⟨u.val, by omega⟩, ?_⟩
    unfold Fin.succAbove
    split_ifs with h
    · exact Fin.ext rfl
    · rw [Fin.lt_def] at h
      simp only [Fin.val_castSucc] at h
      omega
  · have hgt : v.val < u.val := by
      have : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
    unfold Fin.succAbove
    split_ifs with h
    · rw [Fin.lt_def] at h
      simp only [Fin.val_castSucc] at h
      omega
    · apply Fin.ext
      simp only [Fin.val_succ]
      omega

lemma liftLinkTuple_injective_iff {n k : ℕ} (v : Fin (n + 1)) (τ : Fin k → Fin n) :
    Function.Injective (liftLinkTuple v τ) ↔ Function.Injective τ := by
  constructor
  · intro hinj i j hij
    have h : liftLinkTuple v τ i.succ = liftLinkTuple v τ j.succ := by
      simp [liftLinkTuple, hij]
    exact Fin.succ_inj.mp (hinj h)
  · intro hinj i j
    refine Fin.cases ?_ (fun i₀ => ?_) i <;> refine Fin.cases ?_ (fun j₀ => ?_) j
    · intro _; rfl
    · intro h
      dsimp [liftLinkTuple] at h
      exact False.elim ((Fin.succAbove_ne v (τ j₀)) h.symm)
    · intro h
      dsimp [liftLinkTuple] at h
      exact False.elim ((Fin.succAbove_ne v (τ i₀)) h)
    · intro h
      dsimp [liftLinkTuple] at h
      exact congr_arg Fin.succ (hinj ((Fin.succAboveOrderEmb v).injective h))

private def liftPermCons {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv x := Fin.cases rfl (fun i => by simp) x
  right_inv x := Fin.cases rfl (fun i => by simp) x

private lemma liftPermCons_one {k : ℕ} :
    liftPermCons (1 : Equiv.Perm (Fin k)) = 1 := by
  apply Equiv.ext
  intro x
  exact Fin.cases rfl (fun _ => rfl) x

private lemma liftPermCons_mul {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    liftPermCons (σ₁ * σ₂) = liftPermCons σ₁ * liftPermCons σ₂ := by
  apply Equiv.ext
  intro x
  exact Fin.cases rfl (fun _ => rfl) x

private lemma liftPermCons_swap {k : ℕ} (i j : Fin k) :
    liftPermCons (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  apply Equiv.ext
  intro x
  refine Fin.cases ?_ (fun r => ?_) x
  · change (0 : Fin (k + 1)) = (Equiv.swap i.succ j.succ) 0
    symm
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
  · change ((Equiv.swap i j) r).succ = (Equiv.swap i.succ j.succ) r.succ
    by_cases hri : r = i
    · subst hri; simp
    · by_cases hrj : r = j
      · subst hrj; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hri hrj,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.not.mpr hri) (Fin.succ_inj.not.mpr hrj)]

private lemma sign_liftPermCons {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (liftPermCons σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [liftPermCons_one]
  | swap_mul f x y hxy ih =>
      rw [liftPermCons_mul, liftPermCons_swap, map_mul, map_mul, ih,
        Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (Fin.succ_inj.not.mpr hxy)]

private lemma liftLinkTuple_comp_liftPermCons {n k : ℕ} (v : Fin (n + 1))
    (τ : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    liftLinkTuple v τ ∘ liftPermCons σ = liftLinkTuple v (τ ∘ σ) := by
  funext r
  exact Fin.cases rfl (fun _ => rfl) r

private lemma liftLinkTuple_append2 {n m : ℕ} (v : Fin (n + 1))
    (S : Fin m → Fin n) (x y : Fin n) :
    liftLinkTuple v (append2 S x y) =
      append2 (liftLinkTuple v S) (v.succAbove x) (v.succAbove y) := by
  funext k
  refine Fin.lastCases ?_ (fun r => Fin.lastCases ?_ (fun i => ?_) r) k
  · change (liftLinkTuple v (append2 S x y)) (Fin.last (m + 1)).succ = _
    simp [liftLinkTuple]
  · change (liftLinkTuple v (append2 S x y)) ((Fin.last m).castSucc).succ = _
    simp [liftLinkTuple]
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [append2_castSucc_castSucc]
      rfl
    · rw [append2_castSucc_castSucc]
      change v.succAbove (append2 S x y j.castSucc.castSucc) = v.succAbove (S j)
      rw [append2_castSucc_castSucc]

/-- Contraction (vertex figure / link) of `C : UniformChirotope (m + 1) (n + 1)` at vertex `v`. -/
def contract {m n : ℕ} (C : UniformChirotope (m + 1) (n + 1)) (v : Fin (n + 1)) :
    UniformChirotope m n where
  sign τ := C.sign (liftLinkTuple v τ)
  sign_eq_zero_iff τ := by
    rw [C.sign_eq_zero_iff, liftLinkTuple_injective_iff]
  sign_values h := C.sign_values ((liftLinkTuple_injective_iff v _).mpr h)
  sign_perm τ σ := by
    rw [← liftLinkTuple_comp_liftPermCons, C.sign_perm, sign_liftPermCons]
  plucker S a b c e h1 h2 h3 h4 h5 h6 := by
    simpa only [liftLinkTuple_append2] using
      C.plucker (liftLinkTuple v S) (v.succAbove a) (v.succAbove b)
        (v.succAbove c) (v.succAbove e)
        (by rw [← liftLinkTuple_append2, liftLinkTuple_injective_iff]; exact h1)
        (by rw [← liftLinkTuple_append2, liftLinkTuple_injective_iff]; exact h2)
        (by rw [← liftLinkTuple_append2, liftLinkTuple_injective_iff]; exact h3)
        (by rw [← liftLinkTuple_append2, liftLinkTuple_injective_iff]; exact h4)
        (by rw [← liftLinkTuple_append2, liftLinkTuple_injective_iff]; exact h5)
        (by rw [← liftLinkTuple_append2, liftLinkTuple_injective_iff]; exact h6)

lemma not_mem_image_succAbove {n : ℕ} (v : Fin (n + 1)) (T : Finset (Fin n)) :
    v ∉ T.image v.succAbove := by
  intro hmem
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
  exact Fin.succAbove_ne v x hx

lemma card_liftLinkSet {n : ℕ} (v : Fin (n + 1)) (T : Finset (Fin n)) :
    (liftLinkSet v T).card = T.card + 1 := by
  unfold liftLinkSet
  have hinj : Function.Injective v.succAbove := (Fin.succAboveOrderEmb v).injective
  rw [Finset.card_insert_of_notMem (not_mem_image_succAbove v T),
    Finset.card_image_of_injective T hinj]

lemma liftLinkSet_inter {n : ℕ} (v : Fin (n + 1)) (U T : Finset (Fin n)) :
    liftLinkSet v U ∩ liftLinkSet v T = liftLinkSet v (U ∩ T) := by
  ext u
  simp only [liftLinkSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨rfl | ⟨x, hxU, rfl⟩, h2⟩
    · exact Or.inl rfl
    · rcases h2 with hveq | ⟨y, hyT, hyx⟩
      · exact False.elim (Fin.succAbove_ne v x hveq)
      · have hxy : x = y := (Fin.succAboveOrderEmb v).injective hyx.symm
        subst hxy
        exact Or.inr ⟨x, ⟨hxU, hyT⟩, rfl⟩
  · rintro (rfl | ⟨x, ⟨hxU, hxT⟩, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr ⟨x, hxU, rfl⟩, Or.inr ⟨x, hxT, rfl⟩⟩

lemma liftLinkSet_projLinkSet {n : ℕ} {v : Fin (n + 1)} {F : Finset (Fin (n + 1))}
    (hv : v ∈ F) : liftLinkSet v (projLinkSet v F) = F := by
  ext u
  simp only [liftLinkSet, projLinkSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨x, hxF, rfl⟩)
    · exact hv
    · exact hxF
  · intro huF
    by_cases huv : u = v
    · exact Or.inl huv
    · obtain ⟨x, rfl⟩ := exists_succAbove_eq_of_ne v u huv
      exact Or.inr ⟨x, huF, rfl⟩

/-- Facets of `C.contract v` correspond bijectively to facets of `C` containing `v`. -/
theorem isFacet_contract_iff {m n : ℕ} (C : UniformChirotope (m + 1) (n + 1))
    (v : Fin (n + 1)) (T : Finset (Fin n)) :
    (C.contract v).IsFacet T ↔ C.IsFacet (liftLinkSet v T) := by
  by_cases hcard : T.card = m + 1
  · let eT : Fin (m + 1) → Fin n := fun i => T.orderEmbOfFin hcard i
    have heT_inj : Function.Injective eT := (T.orderEmbOfFin hcard).injective
    have heT_mem : ∀ i, eT i ∈ T := fun i => T.orderEmbOfFin_mem hcard i
    have heT_img : Finset.univ.image eT = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact heT_mem i
      · rw [Finset.card_image_of_injective _ heT_inj, Finset.card_fin, hcard]
    let τ' : Fin (m + 2) → Fin (n + 1) := liftLinkTuple v eT
    have hτ'_inj : Function.Injective τ' := (liftLinkTuple_injective_iff v eT).mpr heT_inj
    have hτ'_img : Finset.univ.image τ' = liftLinkSet v T := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, liftLinkSet]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.cases ?_ (fun i => ?_) k
        · exact Finset.mem_insert_self v _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (heT_mem i))
      · rw [← heT_img]
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨i.succ, rfl⟩
    have hsnoc_eq : ∀ x : Fin n,
        liftLinkTuple v (Fin.snoc eT x) = Fin.snoc τ' (v.succAbove x) := by
      intro x
      funext k
      refine Fin.lastCases ?_ (fun r => ?_) k
      · change (liftLinkTuple v (Fin.snoc eT x)) (Fin.last (m + 1)).succ =
          (Fin.snoc τ' (v.succAbove x) : Fin (m + 3) → Fin (n + 1)) (Fin.last (m + 2))
        simp [liftLinkTuple]
      · refine Fin.cases ?_ (fun i => ?_) r
        · change (liftLinkTuple v (Fin.snoc eT x)) 0 =
            (Fin.snoc τ' (v.succAbove x) : Fin (m + 3) → Fin (n + 1)) (0 : Fin (m + 2)).castSucc
          rw [Fin.snoc_castSucc]
          rfl
        · change (liftLinkTuple v (Fin.snoc eT x)) (i.castSucc).succ =
            (Fin.snoc τ' (v.succAbove x) : Fin (m + 3) → Fin (n + 1)) (i.succ).castSucc
          rw [Fin.snoc_castSucc]
          simp [liftLinkTuple, τ']
    rw [C.isFacet_iff_of_enumeration hτ'_inj hτ'_img]
    constructor
    · rintro ⟨_, s, hs, hall⟩
      refine ⟨s, hs, fun u hu => ?_⟩
      have huv : u ≠ v := fun h => hu (by rw [h]; exact Finset.mem_insert_self v _)
      obtain ⟨x, rfl⟩ := exists_succAbove_eq_of_ne v u huv
      have hxT : x ∉ T := fun hx =>
        hu (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
      rw [← hsnoc_eq x]
      exact hall x hxT
    · rintro ⟨s, hs, hall⟩
      refine ⟨hcard, s, hs, fun x hx => ?_⟩
      have hnot : v.succAbove x ∉ liftLinkSet v T := by
        simp only [liftLinkSet, Finset.mem_insert, Finset.mem_image, not_or]
        refine ⟨Fin.succAbove_ne v x, ?_⟩
        rintro ⟨y, hyT, hyx⟩
        exact hx ((Fin.succAboveOrderEmb v).injective hyx ▸ hyT)
      change C.sign (liftLinkTuple v (Fin.snoc eT x)) = s
      rw [hsnoc_eq x]
      exact hall (v.succAbove x) hnot
  · constructor
    · intro hF; exact False.elim (hcard hF.card_eq)
    · intro hF
      have hc := hF.card_eq
      rw [card_liftLinkSet] at hc
      exact False.elim (hcard (by omega))

/-- Every facet-ridge walk in `C.contract v` lifts to a facet-ridge walk of the same length in `C`. -/
theorem reachWithin_liftLinkSet {m n : ℕ} {C : UniformChirotope (m + 1) (n + 1)}
    (v : Fin (n + 1)) {T₀ : Finset (Fin n)} :
    ∀ {L : ℕ} {T : Finset (Fin n)},
      (C.contract v).ReachWithin T₀ L T →
      C.ReachWithin (liftLinkSet v T₀) L (liftLinkSet v T)
  | 0, _, rfl => rfl
  | _ + 1, _, Or.inl h => Or.inl (reachWithin_liftLinkSet v h)
  | _ + 1, T, Or.inr ⟨U, hU, hT, hcard⟩ =>
      Or.inr ⟨liftLinkSet v U, reachWithin_liftLinkSet v hU,
        (C.isFacet_contract_iff v T).mp hT, by
          rw [liftLinkSet_inter, card_liftLinkSet, hcard]⟩

end UniformChirotope

/-! ## Section 3: Translation invariance, barycentric polar simplex pivots, and link projection -/

private lemma realSign_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  unfold realSign; simp [hx]

private lemma realSign_neg_of_lt {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  unfold realSign; simp [not_lt.mpr (le_of_lt hx), hx]

private lemma realSign_mul_local (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  unfold realSign
  rcases lt_trichotomy 0 x with hx | rfl | hx <;>
    rcases lt_trichotomy 0 y with hy | rfl | hy
  · simp [hx, hy, mul_pos hx hy]
  · simp
  · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    simp [hx, hy, not_lt.mpr (le_of_lt hy), hxy, not_lt.mpr (le_of_lt hxy)]
  · simp
  · simp
  · simp
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    simp [hx, hy, not_lt.mpr (le_of_lt hx), hxy, not_lt.mpr (le_of_lt hxy)]
  · simp
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    simp [hx, hy, not_lt.mpr (le_of_lt hx), not_lt.mpr (le_of_lt hy), hxy]

/-- Translating all points by a constant vector `b` leaves every homogeneous orientation
determinant unchanged. -/
lemma homMatrix_sub_const_det {m n : ℕ} (p : Fin n → Fin (m + 1) → ℝ)
    (b : Fin (m + 1) → ℝ) (τ : Fin (m + 2) → Fin n) :
    (homMatrix (fun u j => p u j - b j) τ).det = (homMatrix p τ).det := by
  let C_shift : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun r c =>
      Fin.cases ((Fin.cons (1 : ℝ) (-b) : Fin (m + 2) → ℝ) c) (fun i => (Pi.single i.succ (1 : ℝ) : Fin (m + 2) → ℝ) c) r
  have hmul : homMatrix p τ * C_shift = homMatrix (fun u j => p u j - b j) τ := by
    ext r c
    simp only [Matrix.mul_apply, homMatrix, homVec, Matrix.of_apply, C_shift]
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) c
    · simp
    · simp [Pi.single_apply, sub_eq_add_neg, add_comm]
  have hdetC : C_shift.det = 1 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h0 : C_shift 0 0 = 1 := rfl
    have hrest : ∑ i : Fin (m + 1),
        (-1 : ℝ) ^ (i.succ : ℕ) * C_shift i.succ 0 *
          (C_shift.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hz : C_shift i.succ 0 = 0 := by simp [C_shift, Pi.single_apply, (Fin.succ_ne_zero i).symm]
      rw [hz, mul_zero, zero_mul]
    have hsub : C_shift.submatrix (0 : Fin (m + 2)).succAbove Fin.succ = 1 := by
      ext i j
      simp [C_shift, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hrest, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, h0, one_mul,
      hsub, Matrix.det_one]
  rw [← hmul, Matrix.det_mul, hdetC, mul_one]

/-- **Universal Facet-Ridge Graph Connectivity of General-Position Point Configurations**:
For every dimension `d = m + 1 ≥ 1`, every general-position point set
`p : Fin n → (Fin (m + 1) → ℝ)`, and every pair of facets `F, G` of `chirotopeOfPoints hgp`,
there exists a finite facet-ridge walk connecting `F` to `G`. -/
theorem chirotopeOfPoints_facet_connected {m n : ℕ}
    {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
    {F G : Finset (Fin n)}
    (hF : (chirotopeOfPoints hgp).IsFacet F)
    (hG : (chirotopeOfPoints hgp).IsFacet G) :
    ∃ L : ℕ, (chirotopeOfPoints hgp).ReachWithin F L G := by
  classical
  by_cases hle : n ≤ m + 1
  · exact ⟨0, (chirotopeOfPoints hgp).reachWithin_of_le hle hF hG 0⟩
  · have hn : m + 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    let b : Fin (m + 1) → ℝ := fun j => (n : ℝ)⁻¹ * ∑ w : Fin n, p w j
    let q : Fin n → Fin (m + 1) → ℝ := fun u j => p u j - b j
    have hdet_eq : ∀ τ : Fin (m + 2) → Fin n, (homMatrix q τ).det = (homMatrix p τ).det :=
      homMatrix_sub_const_det p b
    have hgp_q : InGeneralPosition q := fun τ hτ => by
      rw [hdet_eq τ]; exact hgp τ hτ
    have hC_eq : chirotopeOfPoints hgp_q = chirotopeOfPoints hgp :=
      UniformChirotope.ext fun τ => by
        change realSign (homMatrix q τ).det = realSign (homMatrix p τ).det
        rw [hdet_eq]
    rw [← hC_eq] at hF hG ⊢
    let C := chirotopeOfPoints hgp_q
    have hsum_q : ∀ j : Fin (m + 1), ∑ u : Fin n, q u j = 0 := by
      intro j
      simp only [q, b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
    -- Polar normal `a_T` for every facet `T`: `⟨a_T, q_t⟩ = 1` on `T` and `< 1` off `T`
    have hex_polar : ∀ T : Finset (Fin n), C.IsFacet T →
        ∃ a : Fin (m + 1) → ℝ,
          (∀ t ∈ T, ∑ j : Fin (m + 1), a j * q t j = 1) ∧
          (∀ x ∉ T, ∑ j : Fin (m + 1), a j * q x j < 1) := by
      intro T hT
      obtain ⟨ν, c, hTeq, hTgt⟩ :=
        (exists_strict_supporting_hyperplane_iff_isFacet hgp_q hn hT.card_eq).mp hT
      have hcompl_ne : (Finset.univ \ T).Nonempty := by
        apply Finset.nonempty_of_ne_empty
        intro hemp
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ T :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard_le : n ≤ m + 1 := by
          calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
            _ ≤ T.card := Finset.card_le_card hsub
            _ = m + 1 := hT.card_eq
        omega
      have htot_zero : ∑ u : Fin n, ∑ j : Fin (m + 1), ν j * q u j = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum, hsum_q j, mul_zero]
      have hsplit : (∑ u ∈ T, ∑ j : Fin (m + 1), ν j * q u j) +
          (∑ u ∈ Finset.univ \ T, ∑ j : Fin (m + 1), ν j * q u j) =
          ∑ u : Fin n, ∑ j : Fin (m + 1), ν j * q u j := by
        have hf := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun u => u ∈ T) (fun u => ∑ j : Fin (m + 1), ν j * q u j)
        have h1 : Finset.univ.filter (fun u => u ∈ T) = T := by ext u; simp
        have h2 : Finset.univ.filter (fun u => ¬ (u ∈ T)) = Finset.univ \ T := by ext u; simp
        rwa [h1, h2] at hf
      have hsumT : ∑ u ∈ T, ∑ j : Fin (m + 1), ν j * q u j = (T.card : ℝ) * c := by
        rw [Finset.sum_congr rfl (fun u hu => hTeq u hu), Finset.sum_const, nsmul_eq_mul]
      have hsumCompl : ((Finset.univ \ T).card : ℝ) * c <
          ∑ u ∈ Finset.univ \ T, ∑ j : Fin (m + 1), ν j * q u j := by
        calc ((Finset.univ \ T).card : ℝ) * c
            = ∑ _u ∈ Finset.univ \ T, c := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ u ∈ Finset.univ \ T, ∑ j : Fin (m + 1), ν j * q u j :=
              Finset.sum_lt_sum_of_nonempty hcompl_ne
                (fun x hx => hTgt x (Finset.mem_sdiff.mp hx).2)
      have hcard_tot : (T.card : ℝ) + ((Finset.univ \ T).card : ℝ) = (n : ℝ) := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
        rw [Finset.card_fin] at h
        exact_mod_cast (by omega : T.card + (Finset.univ \ T).card = n)
      have hc_neg : c < 0 := by
        have hnc : (n : ℝ) * c < 0 := by
          calc (n : ℝ) * c = (T.card : ℝ) * c + ((Finset.univ \ T).card : ℝ) * c := by
                rw [← hcard_tot]; ring
            _ < (∑ u ∈ T, ∑ j, ν j * q u j) + (∑ u ∈ Finset.univ \ T, ∑ j, ν j * q u j) := by
                linarith [hsumT, hsumCompl]
            _ = 0 := by rw [hsplit, htot_zero]
        nlinarith
      have hc_ne : c ≠ 0 := ne_of_lt hc_neg
      refine ⟨fun j => c⁻¹ * ν j, ?_, ?_⟩
      · intro t ht
        have hfactor : ∑ j : Fin (m + 1), (c⁻¹ * ν j) * q t j =
            c⁻¹ * ∑ j : Fin (m + 1), ν j * q t j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfactor, hTeq t ht, inv_mul_cancel₀ hc_ne]
      · intro x hx
        have hfactor : ∑ j : Fin (m + 1), (c⁻¹ * ν j) * q x j =
            c⁻¹ * ∑ j : Fin (m + 1), ν j * q x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfactor]
        have cinv_neg : c⁻¹ < 0 := inv_lt_zero.mpr hc_neg
        have hmul_lt : c⁻¹ * ∑ j : Fin (m + 1), ν j * q x j < c⁻¹ * c :=
          mul_lt_mul_of_neg_left (hTgt x hx) cinv_neg
        rwa [inv_mul_cancel₀ hc_ne] at hmul_lt
    let polar (T : Finset (Fin n)) (hT : C.IsFacet T) : Fin (m + 1) → ℝ :=
      Classical.choose (hex_polar T hT)
    have hpolar_on : ∀ (T : Finset (Fin n)) (hT : C.IsFacet T) (t : Fin n), t ∈ T →
        ∑ j : Fin (m + 1), polar T hT j * q t j = 1 :=
      fun T hT => (Classical.choose_spec (hex_polar T hT)).1
    have hpolar_off : ∀ (T : Finset (Fin n)) (hT : C.IsFacet T) (x : Fin n), x ∉ T →
        ∑ j : Fin (m + 1), polar T hT j * q x j < 1 :=
      fun T hT => (Classical.choose_spec (hex_polar T hT)).2
    have hpolar_le : ∀ (T : Finset (Fin n)) (hT : C.IsFacet T) (u : Fin n),
        ∑ j : Fin (m + 1), polar T hT j * q u j ≤ 1 := by
      intro T hT u
      by_cases hu : u ∈ T
      · exact le_of_eq (hpolar_on T hT u hu)
      · exact le_of_lt (hpolar_off T hT u hu)
    let cG : Fin (m + 1) → ℝ := fun j => ∑ g ∈ G, q g j
    let score (T : Finset (Fin n)) (hT : C.IsFacet T) : ℝ :=
      ∑ j : Fin (m + 1), polar T hT j * cG j
    have hscore_eq_sum : ∀ (T : Finset (Fin n)) (hT : C.IsFacet T),
        score T hT = ∑ g ∈ G, ∑ j : Fin (m + 1), polar T hT j * q g j := by
      intro T hT
      dsimp [score, cG]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    -- Every non-target facet `T ≠ G` admits an adjacent facet `T'` with `score T hT < score T' hT'`
    have hpivot : ∀ (T : Finset (Fin n)) (hT : C.IsFacet T), T ≠ G →
        ∃ (T' : Finset (Fin n)) (hT' : C.IsFacet T'),
          C.ReachWithin T 1 T' ∧ score T hT < score T' hT' := by
      intro T hT hTG
      let eT : Fin (m + 1) → Fin n := fun i => T.orderEmbOfFin hT.card_eq i
      have heT_inj : Function.Injective eT := (T.orderEmbOfFin hT.card_eq).injective
      have heT_mem : ∀ i, eT i ∈ T := fun i => T.orderEmbOfFin_mem hT.card_eq i
      let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => q (eT i) j
      -- Show `Q.det ≠ 0` by comparing with `homMatrix q (Fin.cons x₀ eT)` for some `x₀ ∉ T`
      have hcompl_ne : (Finset.univ \ T).Nonempty := by
        apply Finset.nonempty_of_ne_empty
        intro hemp
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ T :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle' : n ≤ m + 1 := by
          calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
            _ ≤ T.card := Finset.card_le_card hsub
            _ = m + 1 := hT.card_eq
        omega
      obtain ⟨x₀, hx₀_mem⟩ := hcompl_ne
      have hx₀ : x₀ ∉ T := (Finset.mem_sdiff.mp hx₀_mem).2
      have hcons_inj : Function.Injective (Fin.cons x₀ eT) := by
        intro r₁ r₂
        refine Fin.cases ?_ (fun i₁ => ?_) r₁ <;> refine Fin.cases ?_ (fun i₂ => ?_) r₂
        · intro _; rfl
        · intro h; simp at h; exact False.elim (hx₀ (h ▸ heT_mem i₂))
        · intro h; simp at h; exact False.elim (hx₀ (h.symm ▸ heT_mem i₁))
        · intro h; simp at h; exact congr_arg Fin.succ (heT_inj h)
      have hQ_det_ne : Q.det ≠ 0 := by
        let R_T : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          Matrix.of fun r c =>
            Fin.cases ((Fin.cons (-1 : ℝ) (polar T hT) : Fin (m + 2) → ℝ) r)
              (fun j => (Pi.single j.succ (1 : ℝ) : Fin (m + 2) → ℝ) r) c
        let M' := homMatrix q (Fin.cons x₀ eT) * R_T
        have hR_det : R_T.det = -1 := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have h00 : R_T 0 0 = -1 := rfl
          have hrest : ∑ j : Fin (m + 1),
              (-1 : ℝ) ^ (j.succ : ℕ) * R_T 0 j.succ *
                (R_T.submatrix Fin.succ j.succ.succAbove).det = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hz : R_T 0 j.succ = 0 := by simp [R_T, Pi.single_apply, (Fin.succ_ne_zero j).symm]
            rw [hz, mul_zero, zero_mul]
          have hsub : R_T.submatrix Fin.succ (0 : Fin (m + 2)).succAbove = 1 := by
            ext i j
            simp [R_T, Matrix.one_apply, Pi.single_apply]
          rw [hrest, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, h00,
            hsub, Matrix.det_one, mul_one]
        have hM'_det : M'.det = (M' 0 0) * Q.det := by
          rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
          have hrest : ∑ i : Fin (m + 1),
              (-1 : ℝ) ^ (i.succ : ℕ) * M' i.succ 0 *
                (M'.submatrix i.succ.succAbove Fin.succ).det = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hz : M' i.succ 0 = 0 := by
              simp only [M', Matrix.mul_apply, homMatrix, homVec, Matrix.of_apply, R_T]
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, one_mul]
              have h1 := hpolar_on T hT (eT i) (heT_mem i)
              have h2 : ∑ x : Fin (m + 1), q (eT i) x * polar T hT x =
                  ∑ x : Fin (m + 1), polar T hT x * q (eT i) x :=
                Finset.sum_congr rfl fun _ _ => mul_comm _ _
              linarith
            rw [hz, mul_zero, zero_mul]
          have hsub : M'.submatrix (0 : Fin (m + 2)).succAbove Fin.succ = Q := by
            ext i j
            simp only [Matrix.submatrix_apply, Fin.succAbove_zero, M', Matrix.mul_apply,
              homMatrix, homVec, Matrix.of_apply, R_T, Q]
            rw [Fin.sum_univ_succ]
            simp [Pi.single_apply]
          rw [hrest, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, hsub]
        intro hQ0
        have hM0 : M'.det = 0 := by rw [hM'_det, hQ0, mul_zero]
        have hneM : M'.det ≠ 0 := by
          dsimp [M']
          rw [Matrix.det_mul, hR_det]
          have hhom := hgp_q (Fin.cons x₀ eT) hcons_inj
          intro h; apply hhom; linarith
        exact hneM hM0
      -- Express `cG` in the facet basis `q (eT i)` via Cramer's rule
      let β : Fin (m + 1) → ℝ := fun i => Q.det⁻¹ * Q.transpose.cramer cG i
      have hβ_comb : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), β i * q (eT i) j = cG j := by
        intro j
        have hcram := congr_fun (Matrix.mulVec_cramer Q.transpose cG) j
        rw [Matrix.det_transpose] at hcram
        have hsum_eq : ∑ i : Fin (m + 1), β i * q (eT i) j =
            Q.det⁻¹ * (Q.transpose.mulVec (Q.transpose.cramer cG) j) := by
          dsimp [β, Matrix.mulVec, dotProduct, Q]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq, hcram]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [inv_mul_cancel_left₀ hQ_det_ne]
      have hscore_lin : ∀ (S : Finset (Fin n)) (hS : C.IsFacet S),
          score S hS = ∑ i : Fin (m + 1), β i * (∑ j : Fin (m + 1), polar S hS j * q (eT i) j) := by
        intro S hS
        dsimp [score]
        simp_rw [← hβ_comb, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => by ring
      -- Compare `score T hT = ∑ β_i < m + 1` with `score G hG = m + 1` to find `β i₀ < 0`
      have hscoreT_eq : score T hT = ∑ i : Fin (m + 1), β i := by
        rw [hscore_lin T hT]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpolar_on T hT (eT i) (heT_mem i), mul_one]
      have hnot_sub : ¬ (G ⊆ T) := by
        intro hsub
        exact hTG (Finset.eq_of_subset_of_card_le hsub (by rw [hT.card_eq, hG.card_eq])).symm
      obtain ⟨g₀, hg₀G, hg₀T⟩ := Finset.not_subset.mp hnot_sub
      have hscoreT_lt : score T hT < (m + 1 : ℝ) := by
        rw [hscore_eq_sum T hT]
        have hlt_sum : ∑ g ∈ G, ∑ j : Fin (m + 1), polar T hT j * q g j <
            ∑ _g ∈ G, (1 : ℝ) :=
          Finset.sum_lt_sum (fun g _ => hpolar_le T hT g) ⟨g₀, hg₀G, hpolar_off T hT g₀ hg₀T⟩
        have hGcard : ∑ _g ∈ G, (1 : ℝ) = (m + 1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hG.card_eq
        linarith
      have hscoreG_eq : score G hG = (m + 1 : ℝ) := by
        rw [hscore_eq_sum G hG]
        rw [Finset.sum_congr rfl (fun g hg => hpolar_on G hG g hg),
          Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hG.card_eq
      have hex_neg : ∃ i₀ : Fin (m + 1), β i₀ < 0 := by
        by_contra hnone
        have hnone' : ∀ i : Fin (m + 1), 0 ≤ β i :=
          fun i => not_lt.mp (fun hi => hnone ⟨i, hi⟩)
        have hle_sum : score G hG ≤ ∑ i : Fin (m + 1), β i := by
          rw [hscore_lin G hG]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hpolar_le G hG (eT i)
          nlinarith [hnone' i]
        linarith [hscoreT_eq, hscoreT_lt, hscoreG_eq, hle_sum]
      obtain ⟨i₀, hi₀_neg⟩ := hex_neg
      -- Pivot across the ridge `R = T \ {eT i₀}`
      let R : Finset (Fin n) := T.erase (eT i₀)
      have hR_card : R.card = m := by
        rw [Finset.card_erase_of_mem (heT_mem i₀), hT.card_eq]; omega
      have hinsR : insert (eT i₀) R = T := Finset.insert_erase (heT_mem i₀)
      have hT_ins : C.IsFacet (insert (eT i₀) R) := by rwa [hinsR]
      obtain ⟨w, hw_notT, hT'⟩ :=
        C.ridge_in_second_facet hn hR_card (by simp [R]) hT_ins
      rw [hinsR] at hw_notT
      let T' : Finset (Fin n) := insert w R
      have hTT'_inter : (T ∩ T').card = m := by
        have heq : T ∩ T' = R := by
          ext u
          simp only [T', R, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨huT, rfl | ⟨hne, _⟩⟩
            · exact False.elim (hw_notT huT)
            · exact ⟨hne, huT⟩
          · rintro ⟨hne, huT⟩
            exact ⟨huT, Or.inr ⟨hne, huT⟩⟩
        rw [heq, hR_card]
      have hreach1 : C.ReachWithin T 1 T' := Or.inr ⟨T, rfl, hT', hTT'_inter⟩
      have hi₀_notT' : eT i₀ ∉ T' := by
        simp only [T', R, Finset.mem_insert, Finset.mem_erase, not_or]
        refine ⟨fun h => hw_notT (h ▸ heT_mem i₀), by simp⟩
      have hdiff : score T' hT' - score T hT =
          β i₀ * ((∑ j : Fin (m + 1), polar T' hT' j * q (eT i₀) j) - 1) := by
        rw [hscore_lin T' hT', hscoreT_eq, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i₀]
        · ring
        · intro i _ hne
          have hiR : eT i ∈ T' := by
            apply Finset.mem_insert_of_mem
            exact Finset.mem_erase.mpr ⟨fun h => hne (heT_inj h), heT_mem i⟩
          rw [hpolar_on T' hT' (eT i) hiR]
          ring
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
      have hval_lt : ∑ j : Fin (m + 1), polar T' hT' j * q (eT i₀) j < 1 :=
        hpolar_off T' hT' (eT i₀) hi₀_notT'
      have hstrict : score T hT < score T' hT' := by
        have hpos : 0 < score T' hT' - score T hT := by
          rw [hdiff]
          exact mul_pos_of_neg_of_neg hi₀_neg (by linarith)
        linarith
      exact ⟨T', hT', hreach1, hstrict⟩
    -- Strong induction on the number of facets strictly higher in `score`
    let higherSet (T : Finset (Fin n)) (hT : C.IsFacet T) : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S => ∃ hS : C.IsFacet S, score T hT < score S hS)
    suffices hdesc : ∀ (k : ℕ) (T : Finset (Fin n)) (hT : C.IsFacet T),
        (higherSet T hT).card ≤ k → ∃ L : ℕ, C.ReachWithin T L G by
      exact hdesc (higherSet F hF).card F hF (le_refl _)
    intro k
    induction k with
    | zero =>
        intro T hT h0
        by_cases hTG : T = G
        · subst hTG; exact ⟨0, rfl⟩
        · obtain ⟨T', hT', _, hlt⟩ := hpivot T hT hTG
          have hmem : T' ∈ higherSet T hT :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT', hlt⟩
          have hpos : 0 < (higherSet T hT).card := Finset.card_pos.mpr ⟨T', hmem⟩
          omega
    | succ k ih =>
        intro T hT hle_k
        by_cases hTG : T = G
        · subst hTG; exact ⟨0, rfl⟩
        · obtain ⟨T', hT', hstep, hlt⟩ := hpivot T hT hTG
          have hssub : higherSet T' hT' ⊂ higherSet T hT := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT', hlt⟩, ?_⟩
              simp [higherSet]
            · intro S hS
              rcases Finset.mem_filter.mp hS with ⟨_, hSfac, hlt'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSfac, lt_trans hlt hlt'⟩
          have hcard_lt : (higherSet T' hT').card < (higherSet T hT).card :=
            Finset.card_lt_card hssub
          obtain ⟨L, hL⟩ := ih T' hT' (by omega)
          exact ⟨1 + L, C.reachWithin_trans hstep hL⟩

private lemma det_row_scale {k : ℕ} (d : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.of fun r c => d r * M r c).det = (∏ r : Fin k, d r) * M.det := by
  have hmul : Matrix.of (fun r c => if r = c then d r else 0) * M =
      Matrix.of (fun r c => d r * M r c) := by
    ext r c
    simp [Matrix.mul_apply]
  have hdiag : (Matrix.of fun r c : Fin k => if r = c then d r else 0).det = ∏ r : Fin k, d r := by
    clear hmul M
    induction k with
    | zero => simp
    | succ m ih =>
        let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
          Matrix.of fun r c => if r = c then d r else 0
        change D.det = _
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.prod_univ_succ]
        have hrest : ∑ j : Fin m,
            (-1 : ℝ) ^ (j.succ : ℕ) * D 0 j.succ *
              (D.submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hz : D 0 j.succ = 0 := by simp [D, (Fin.succ_ne_zero j).symm]
          rw [hz, mul_zero, zero_mul]
        have hsub : D.submatrix Fin.succ (0 : Fin (m + 1)).succAbove =
            Matrix.of (fun r c : Fin m => if r = c then d r.succ else 0) := by
          ext r c
          simp [D, Fin.succ_inj]
        have h00 : D 0 0 = d 0 := by simp [D]
        rw [hrest, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, h00,
          hsub, ih (fun r => d r.succ)]
  rw [← hmul, Matrix.det_mul, hdiag]

/-- **Central-Projection Realizability of Vertex-Figure Chirotope Contractions**:
Given `p : Fin (n + 1) → (Fin (m + 2) → ℝ)` in general position with `m + 2 ≤ n` and a vertex `v`
belonging to at least one facet `F` of `chirotopeOfPoints hgp`, there exists a general-position
point configuration `p' : Fin n → (Fin (m + 1) → ℝ)` whose chirotope has the exact same facets and
facet-ridge walks as `(chirotopeOfPoints hgp).contract v`. -/
theorem exists_generalPosition_link_points {m n : ℕ}
    {p : Fin (n + 1) → Fin (m + 2) → ℝ} (hgp : InGeneralPosition p) (hn : m + 2 ≤ n)
    (v : Fin (n + 1)) {F : Finset (Fin (n + 1))}
    (hF : (chirotopeOfPoints hgp).IsFacet F) (hvF : v ∈ F) :
    ∃ (p' : Fin n → Fin (m + 1) → ℝ) (hgp' : InGeneralPosition p'),
      (∀ T : Finset (Fin n),
        ((chirotopeOfPoints hgp).contract v).IsFacet T ↔ (chirotopeOfPoints hgp').IsFacet T) ∧
      (∀ (T₀ T₁ : Finset (Fin n)) (L : ℕ),
        ((chirotopeOfPoints hgp).contract v).ReachWithin T₀ L T₁ ↔
          (chirotopeOfPoints hgp').ReachWithin T₀ L T₁) := by
  classical
  let w : Fin n → Fin (m + 2) → ℝ := fun i k => p (v.succAbove i) k - p v k
  -- Determinant identity: `det(homMatrix p (liftLinkTuple v τ)) = det(W τ)`
  have hdet_W : ∀ τ : Fin (m + 2) → Fin n,
      (homMatrix p (UniformChirotope.liftLinkTuple v τ)).det =
        (Matrix.of fun r k => w (τ r) k).det := by
    intro τ
    rw [← homMatrix_sub_const_det p (p v) (UniformChirotope.liftLinkTuple v τ)]
    let M := homMatrix (fun u k => p u k - p v k) (UniformChirotope.liftLinkTuple v τ)
    change M.det = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h00 : M 0 0 = 1 := rfl
    have hrest : ∑ j : Fin (m + 2),
        (-1 : ℝ) ^ (j.succ : ℕ) * M 0 j.succ *
          (M.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : M 0 j.succ = 0 := by
        simp [M, homMatrix, homVec, UniformChirotope.liftLinkTuple]
      rw [hz, mul_zero, zero_mul]
    have hsub : M.submatrix Fin.succ (0 : Fin (m + 3)).succAbove =
        Matrix.of (fun r k => w (τ r) k) := by
      ext r k
      simp [M, homMatrix, homVec, UniformChirotope.liftLinkTuple, w]
    rw [hrest, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, h00, one_mul, hsub]
  -- Build a strict supporting hyperplane normal `η` at `0` with `⟨η, w_i⟩ > 0` for all `i : Fin n`
  obtain ⟨ν, c, hFeq, hFgt⟩ :=
    (exists_strict_supporting_hyperplane_iff_isFacet hgp (by omega) hF.card_eq).mp hF
  have hν_v : ∑ k : Fin (m + 2), ν k * p v k = c := hFeq v hvF
  let F₀ : Finset (Fin n) := UniformChirotope.projLinkSet v F
  have hF₀_lift : UniformChirotope.liftLinkSet v F₀ = F :=
    UniformChirotope.liftLinkSet_projLinkSet hvF
  have hF₀_card : F₀.card = m + 1 := by
    have hc := hF.card_eq
    rw [← hF₀_lift, UniformChirotope.card_liftLinkSet] at hc
    omega
  have hν_on : ∀ i ∈ F₀, ∑ k : Fin (m + 2), ν k * w i k = 0 := by
    intro i hi
    have hiF : v.succAbove i ∈ F := (Finset.mem_filter.mp hi).2
    have h1 := hFeq (v.succAbove i) hiF
    have hsub : ∑ k : Fin (m + 2), ν k * w i k =
        (∑ k : Fin (m + 2), ν k * p (v.succAbove i) k) - (∑ k : Fin (m + 2), ν k * p v k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp [w]; ring
    linarith
  have hν_off : ∀ i ∉ F₀, 0 < ∑ k : Fin (m + 2), ν k * w i k := by
    intro i hi
    have hiF : v.succAbove i ∉ F := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := hFgt (v.succAbove i) hiF
    have hsub : ∑ k : Fin (m + 2), ν k * w i k =
        (∑ k : Fin (m + 2), ν k * p (v.succAbove i) k) - (∑ k : Fin (m + 2), ν k * p v k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp [w]; ring
    linarith
  have hcompl_ne : (Finset.univ \ F₀).Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro hemp
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ F₀ :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : n ≤ m + 1 := by
      calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ ≤ F₀.card := Finset.card_le_card hsub
        _ = m + 1 := hF₀_card
    omega
  obtain ⟨i₀, hi₀_mem⟩ := hcompl_ne
  have hi₀ : i₀ ∉ F₀ := (Finset.mem_sdiff.mp hi₀_mem).2
  let e₀ : Fin (m + 1) → Fin n := fun r => F₀.orderEmbOfFin hF₀_card r
  have he₀_inj : Function.Injective e₀ := (F₀.orderEmbOfFin hF₀_card).injective
  have he₀_mem : ∀ r, e₀ r ∈ F₀ := fun r => F₀.orderEmbOfFin_mem hF₀_card r
  let τ₀ : Fin (m + 2) → Fin n := Fin.snoc e₀ i₀
  have hτ₀_inj : Function.Injective τ₀ :=
    UniformChirotope.snoc_injective_of_not_mem he₀_inj (fun r h => hi₀ (h ▸ he₀_mem r))
  let D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun r k => w (τ₀ r) k
  have hD_det : D.det ≠ 0 := by
    rw [← hdet_W τ₀]
    exact hgp _ ((UniformChirotope.liftLinkTuple_injective_iff v τ₀).mpr hτ₀_inj)
  let μ : Fin (m + 2) → ℝ := fun k => D.det⁻¹ * D.cramer (fun _ => (1 : ℝ)) k
  have hμ_eval : ∀ r : Fin (m + 2), ∑ k : Fin (m + 2), μ k * w (τ₀ r) k = 1 := by
    intro r
    have hcram := congr_fun (Matrix.mulVec_cramer D (fun _ => (1 : ℝ))) r
    have hsum_eq : ∑ k : Fin (m + 2), μ k * w (τ₀ r) k =
        D.det⁻¹ * (D.mulVec (D.cramer (fun _ => (1 : ℝ))) r) := by
      dsimp [μ, Matrix.mulVec, dotProduct, D]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq, hcram]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, inv_mul_cancel₀ hD_det]
  have hμ_on : ∀ i ∈ F₀, ∑ k : Fin (m + 2), μ k * w i k = 1 := by
    intro i hi
    have himg : Finset.univ.image e₀ = F₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz; exact he₀_mem r
      · rw [Finset.card_image_of_injective _ he₀_inj, Finset.card_fin, hF₀_card]
    rw [← himg] at hi
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
    simpa [τ₀] using hμ_eval r.castSucc
  let K : ℝ := 1 + ∑ u ∈ Finset.univ \ F₀,
    |∑ k : Fin (m + 2), μ k * w u k| / (∑ k : Fin (m + 2), ν k * w u k)
  let η : Fin (m + 2) → ℝ := fun k => K * ν k + μ k
  let δ : Fin n → ℝ := fun i => ∑ k : Fin (m + 2), η k * w i k
  have hδ_decomp : ∀ i : Fin n,
      δ i = K * (∑ k : Fin (m + 2), ν k * w i k) + (∑ k : Fin (m + 2), μ k * w i k) := by
    intro i
    dsimp [δ, η]
    have : ∑ k : Fin (m + 2), (K * ν k + μ k) * w i k =
        (∑ k : Fin (m + 2), K * (ν k * w i k)) + (∑ k : Fin (m + 2), μ k * w i k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, ← Finset.mul_sum]
  have hδ_pos : ∀ i : Fin n, 0 < δ i := by
    intro i
    rw [hδ_decomp i]
    by_cases hi : i ∈ F₀
    · rw [hν_on i hi, hμ_on i hi]; norm_num
    · have himem : i ∈ Finset.univ \ F₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      have hνpos : 0 < ∑ k : Fin (m + 2), ν k * w i k := hν_off i hi
      have hterm_le : |∑ k : Fin (m + 2), μ k * w i k| / (∑ k : Fin (m + 2), ν k * w i k) ≤
          ∑ u ∈ Finset.univ \ F₀,
            |∑ k : Fin (m + 2), μ k * w u k| / (∑ k : Fin (m + 2), ν k * w u k) :=
        Finset.single_le_sum
          (f := fun u => |∑ k : Fin (m + 2), μ k * w u k| / (∑ k : Fin (m + 2), ν k * w u k))
          (fun u hu => div_nonneg (abs_nonneg _) (le_of_lt (hν_off u (Finset.mem_sdiff.mp hu).2)))
          himem
      have hK_ge : 1 + |∑ k : Fin (m + 2), μ k * w i k| / (∑ k : Fin (m + 2), ν k * w i k) ≤ K := by
        dsimp [K]; linarith
      have hmul_ge : (1 + |∑ k : Fin (m + 2), μ k * w i k| / (∑ k : Fin (m + 2), ν k * w i k)) *
          (∑ k : Fin (m + 2), ν k * w i k) ≤ K * (∑ k : Fin (m + 2), ν k * w i k) :=
        mul_le_mul_of_nonneg_right hK_ge (le_of_lt hνpos)
      have hdiv_cancel : (1 + |∑ k : Fin (m + 2), μ k * w i k| / (∑ k : Fin (m + 2), ν k * w i k)) *
          (∑ k : Fin (m + 2), ν k * w i k) =
          (∑ k : Fin (m + 2), ν k * w i k) + |∑ k : Fin (m + 2), μ k * w i k| := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hνpos)]
      rw [hdiv_cancel] at hmul_ge
      have habs : -|∑ k : Fin (m + 2), μ k * w i k| ≤ ∑ k : Fin (m + 2), μ k * w i k :=
        neg_abs_le _
      linarith
  -- Choose `k₀ : Fin (m + 2)` with `η k₀ ≠ 0` and centrally project dropping coordinate `k₀`
  have hη_ne : η ≠ 0 := by
    intro h0
    have hz : δ i₀ = 0 := by simp [δ, h0]
    linarith [hδ_pos i₀]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hη_ne
  let p' : Fin n → Fin (m + 1) → ℝ := fun i j => w i (k₀.succAbove j) / δ i
  let A_η : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun k c =>
      Fin.cases (η k) (fun j => if k = k₀.succAbove j then (1 : ℝ) else 0) c
  have hA_det : A_η.det ≠ 0 := by
    rw [Matrix.det_succ_row A_η k₀, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin (m + 1),
        (-1 : ℝ) ^ (k₀ + j.succ : ℕ) * A_η k₀ j.succ *
          (A_η.submatrix k₀.succAbove j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : A_η k₀ j.succ = 0 := by
        simp [A_η]
      rw [hz, mul_zero, zero_mul]
    have hsub : A_η.submatrix k₀.succAbove (0 : Fin (m + 2)).succAbove = 1 := by
      have hk₀_inj : Function.Injective k₀.succAbove := (Fin.succAboveOrderEmb k₀).injective
      ext r j
      simp [A_η, Matrix.one_apply, hk₀_inj.eq_iff]
    have hk0 : A_η k₀ 0 = η k₀ := rfl
    rw [hrest, add_zero, hsub, Matrix.det_one, mul_one, hk0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hk₀
  have hrel_det : ∀ τ : Fin (m + 2) → Fin n,
      (homMatrix p (UniformChirotope.liftLinkTuple v τ)).det * A_η.det =
        (∏ r : Fin (m + 2), δ (τ r)) * (homMatrix p' τ).det := by
    intro τ
    rw [hdet_W τ, ← Matrix.det_mul]
    have hprod_mat : (Matrix.of fun r k => w (τ r) k) * A_η =
        Matrix.of (fun r c => δ (τ r) * homMatrix p' τ r c) := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.of_apply, A_η, homMatrix, homVec]
      refine Fin.cases ?_ (fun j => ?_) c
      · simp only [Fin.cases_zero, Fin.cons_zero, mul_one]
        dsimp [δ]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      · simp only [Fin.cases_succ, Fin.cons_succ]
        rw [Finset.sum_eq_single (k₀.succAbove j)]
        · simp only [↓reduceIte, mul_one]
          dsimp [p']
          rw [mul_div_cancel₀ _ (ne_of_gt (hδ_pos (τ r)))]
        · intro k _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hprod_mat, det_row_scale]
  have hgp' : InGeneralPosition p' := by
    intro τ hτ h0
    have hrhs : (∏ r : Fin (m + 2), δ (τ r)) * (homMatrix p' τ).det = 0 := by
      rw [h0, mul_zero]
    rw [← hrel_det τ] at hrhs
    have hlhs : (homMatrix p (UniformChirotope.liftLinkTuple v τ)).det ≠ 0 :=
      hgp _ ((UniformChirotope.liftLinkTuple_injective_iff v τ).mpr hτ)
    exact mul_ne_zero hlhs hA_det hrhs
  refine ⟨p', hgp', ?_⟩
  rcases lt_or_gt_of_ne hA_det with hA_neg | hA_pos
  · -- `A_η.det < 0`: `(chirotopeOfPoints hgp).contract v = (chirotopeOfPoints hgp').neg`
    have hC_neg : (chirotopeOfPoints hgp).contract v = (chirotopeOfPoints hgp').neg :=
      UniformChirotope.ext fun τ => by
        change realSign (homMatrix p (UniformChirotope.liftLinkTuple v τ)).det =
          -realSign (homMatrix p' τ).det
        have hprod_pos : 0 < ∏ r : Fin (m + 2), δ (τ r) :=
          Finset.prod_pos fun r _ => hδ_pos (τ r)
        have hsg := congr_arg realSign (hrel_det τ)
        rw [realSign_mul_local, realSign_mul_local, realSign_neg_of_lt hA_neg,
          realSign_pos hprod_pos, one_mul] at hsg
        linarith
    refine ⟨fun T => ?_, fun T₀ T₁ L => ?_⟩
    · rw [hC_neg]; exact (chirotopeOfPoints hgp').isFacet_neg_iff T
    · rw [hC_neg]; exact (chirotopeOfPoints hgp').reachWithin_neg_iff T₀ L T₁
  · -- `0 < A_η.det`: `(chirotopeOfPoints hgp).contract v = chirotopeOfPoints hgp'`
    have hC_pos : (chirotopeOfPoints hgp).contract v = chirotopeOfPoints hgp' :=
      UniformChirotope.ext fun τ => by
        change realSign (homMatrix p (UniformChirotope.liftLinkTuple v τ)).det =
          realSign (homMatrix p' τ).det
        have hprod_pos : 0 < ∏ r : Fin (m + 2), δ (τ r) :=
          Finset.prod_pos fun r _ => hδ_pos (τ r)
        have hsg := congr_arg realSign (hrel_det τ)
        rw [realSign_mul_local, realSign_mul_local, realSign_pos hA_pos,
          realSign_pos hprod_pos, one_mul, mul_one] at hsg
        exact hsg
    refine ⟨fun T => by rw [hC_pos], fun T₀ T₁ L => by rw [hC_pos]⟩

end TruthMines.FewFacetPolytopeDiameter

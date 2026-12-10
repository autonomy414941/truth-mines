import TruthMines.ChowdhuryBinaryFormDuality.LocalBinaryFormDuality

/-!
# Functorial Sub-Arc & Quotient Transfers, General Dual-Degree Rigidity, Universal Gale–Plücker Kernel, and Sign-Free Cubic Reciprocity

Building on `TruthMines.ChowdhuryBinaryFormDuality.LocalBinaryFormDuality`, this module develops the
two characteristic-free functorial reductions of Chowdhury's lifted arc matrix `M_v^{↑e}` at fixed
GRS dual degree `d` (`m = b + e + 1 + d`) and derives their main structural consequences:

1. **Characteristic-Free Sub-Arc Deletion Transfer & Excess Monotonicity**
   (`subArc_leftKernel_transfer`, `chowdhury_fullRowRank_mono_excess`):
   restricting the full-complement-rescaled weight `rescaledWeight v y` of any left-kernel vector
   `y ∈ ker((M_v^{↑e})ᵀ)` from an `m`-arc (`m = b + e + 1 + d`) to any `m'`-element sub-arc
   `J ⊆ Fin m` (`m' = b + e' + 1 + d`, including `e' = 0`) produces a left-kernel vector of
   `M_{v|_J}^{↑e'}`. Consequently, full row rank at fixed `(b, d)` is monotonically preserved
   under increasing excess `e' ≤ e` on any single arc `v` over **every** field `F` (including
   characteristics `2` and `3`), refining at the individual-arc / explicit left-kernel level the
   universal all-arc rank-inheritance lemma of Xiang Fan (*arXiv:2610.03740v2*, Section 4.4,
   Lemma 4.6).
2. **Characteristic-Free Point-Contraction / Projective Quotient Transfer & Dimension Monotonicity**
   (`contracted_leftKernel_transfer`, `chowdhury_fullRowRank_mono_dim`):
   projecting an `(m + 1)`-arc in `F^{b+2}` modulo any pivot arc vector `v(w)` onto `F^{b+1}` maps
   any left-kernel vector at `(b + 1, e, d)` to a left-kernel vector on the contracted `m`-arc at
   `(b, e, d)`. Consequently, full row rank at fixed `(e, d)` is monotonically preserved under
   increasing projective dimension `b' ≤ b` over **every** field `F`.
3. **Zero-Excess Subset-Incidence Inversion & Characteristic-`0` / Large-Characteristic Reduction (`b ≥ d + 2`)**
   (`chowdhury_zeroExcess_critical_fullRowRank`,
   `chowdhury_general_fullRowRank_of_ge_dualDegree_add_two`,
   `chowdhury_higherDim_dualDegreeTwo_fullRowRank`,
   `chowdhury_higherDim_dualDegreeThree_fullRowRank`):
   at `e = 0, b = d + 2, m = 2 d + 3`, a bidiagonal shell-sum recurrence on `(d + 1)`-subsets versus
   `(d + 2)`-subsets inverts `(M_v^{↑0})ᵀ` whenever `1, 2, ..., d + 2` are nonzero in `F` (formalizing
   the critical middle-layer case of the classical subset-incidence rank theorem of Gottlieb 1966
   and Wilson 1990). Combining both functorial transfers reduces `e ≥ 0, b ≥ d + 2` directly to
   `e = 0, b = d + 2`, establishing full row rank over every field `F` in which `1, ..., d + 2` are
   nonzero (covering characteristic `0` and positive characteristic `p ≥ d + 3`).
   **Prior-art attribution**: In positive characteristic `p > 0`, Xiang Fan (*arXiv:2610.03740v2*,
   Section 4.4, Theorem 4.4) proves full row rank under the strictly broader positive-characteristic
   threshold `b ≥ d + 2` and `(e + 1)(p - 2) ≥ d + 1` (which coincides with `p ≥ d + 3` at `e = 0`
   and strictly subsumes `p ≥ d + 3` for `e ≥ 1`; in particular, Fan's Theorem 4.4 already settles
   characteristic `p = 5` at the `H_4^*(6)` triple `(b = 5, e = 2, m = 11, d = 3)` since
   `(2 + 1)(5 - 2) = 9 ≥ 4`, whereas the `e = 0` reduction formalized here covers characteristic `0`
   and characteristics `p ≥ 7` at `d = 3`).
4. **Universal Gale–Plücker Complement-Determinant Left Kernel & Sharpness of `b ≥ d + 2`**
   (`galeComplementKernelVec_in_leftKernel`, `galeComplementKernelVec_ne_zero_of_isArc`,
   `chowdhury_excessOne_fullRowRank_threshold_sharp`):
   at `e = 1, m = 2 b + 1` (`b = d + 1`, immediately below `b ≥ d + 2`), the signed complement
   `(b + 1) × (b + 1)` minor `(-1)^{inv(C, Cᶜ)} det(v_{Cᶜ})` lies identically in
   `ker((M_v^{↑1})ᵀ)` over **every** field `F` (by Cramer's identity applied to
   `quotientBracket v hS (v u) (v u) = 0`) and is nowhere zero on every `(2 b + 1)`-arc.
5. **Dual-Degree-Two Skew Reciprocity & Sign-Free Dual-Degree-Three Symmetric Cubic Reciprocity**
   (`dualDegreeTwo_skew_plane_reciprocity`,
   `chowdhury_dualDegreeThree_leftKernel_iff_signFree_cubicForms`,
   `dualDegreeThree_symmetric_cubic_reciprocity`):
   at `d = 3` (`m = b + e + 4`, the exact dual degree of the characteristic-three zero-slack
   boundary `H_4^*(6)` at `k = 6, b = 5, e = 2, m = 11`), fourth powers eliminate all insertion
   and swap signs, reducing `ker((M_v^{↑e})ᵀ)` over every field `F` to sign-free local homogeneous
   cubic forms satisfying `g_{T ∪ {p}}(v_q) = g_{T ∪ {q}}(v_p)`.
-/

set_option autoImplicit false

namespace TruthMines.ChowdhuryBinaryFormDuality

open Finset Matrix TruthMines.ArcMatrix

section SubArcDeletionTransfer

/-- Sub-arc matrix obtained by restricting the rows of `v` to an `mSub`-element subset `J` in
monotone index order. -/
noncomputable def subArcMatrix {F : Type*} {m mSub b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {J : Finset (Fin m)} (hJ : J.card = mSub) :
    Matrix (Fin mSub) (Fin (b + 1)) F :=
  v.submatrix (J.orderEmbOfFin hJ) id

theorem isArc_subArcMatrix {F : Type*} [Field F] {m mSub b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (hmSub : b + 1 ≤ mSub)
    {J : Finset (Fin m)} (hJ : J.card = mSub) :
    IsArc (subArcMatrix v hJ) := by
  refine ⟨hmSub, fun i => ?_⟩
  let emb : Fin (b + 1) ↪ Fin m := i.trans (J.orderEmbOfFin hJ).toEmbedding
  have hEq : (subArcMatrix v hJ).submatrix i id = v.submatrix emb id := by
    ext r c
    rfl
  rw [hEq]
  exact hv.2 emb

theorem insertSign_map_orderEmb {mSub m : ℕ} (F : Type*) [Ring F]
    (emb : Fin mSub ↪o Fin m) (S : Finset (Fin mSub)) (i : Fin mSub) :
    insertSign F (S.map emb.toEmbedding) (emb i) = insertSign F S i := by
  unfold insertSign
  congr 1
  have hFilter :
      (S.map emb.toEmbedding).filter (fun s => s < emb i) =
        (S.filter (fun s => s < i)).map emb.toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a, haS, rfl⟩, hLt⟩
      exact ⟨a, ⟨haS, emb.lt_iff_lt.mp hLt⟩, rfl⟩
    · rintro ⟨a, ⟨haS, hLt⟩, rfl⟩
      exact ⟨⟨a, haS, rfl⟩, emb.lt_iff_lt.mpr hLt⟩
  rw [hFilter, card_map]

theorem orderEmbOfFin_apply_congr {α : Type*} [LinearOrder α] (s : Finset α)
    {kLeft kRight : ℕ} (hLeft : s.card = kLeft) (hRight : s.card = kRight)
    (iLeft : Fin kLeft) (iRight : Fin kRight) (hi : (iLeft : ℕ) = (iRight : ℕ)) :
    s.orderEmbOfFin hLeft iLeft = s.orderEmbOfFin hRight iRight := by
  subst hLeft
  subst hRight
  congr 1
  exact Fin.ext hi

theorem orderEmbOfFin_map_orderEmb {mSub m k : ℕ}
    (emb : Fin mSub ↪o Fin m) (S : Finset (Fin mSub)) (hS : S.card = k) :
    (⇑((S.map emb.toEmbedding).orderEmbOfFin (by rw [card_map, hS])) : Fin k → Fin m) =
      emb ∘ ⇑(S.orderEmbOfFin hS) := by
  symm
  apply Finset.orderEmbOfFin_unique (by rw [card_map, hS])
  · intro x
    exact mem_map.mpr ⟨S.orderEmbOfFin hS x, Finset.orderEmbOfFin_mem S hS x, rfl⟩
  · exact emb.strictMono.comp (S.orderEmbOfFin hS).strictMono

theorem quotientBracket_subArcMatrix {F : Type*} [CommRing F] {m mSub b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {J : Finset (Fin m)} (hJ : J.card = mSub)
    {S : Finset (Fin mSub)} (hS : S.card + 1 = b)
    (wLeft wRight : Fin (b + 1) → F) :
    quotientBracket (subArcMatrix v hJ) hS wLeft wRight =
      quotientBracket v (by rw [card_map]; exact hS :
        (S.map (J.orderEmbOfFin hJ).toEmbedding).card + 1 = b) wLeft wRight := by
  let emb := J.orderEmbOfFin hJ
  let SMap := S.map emb.toEmbedding
  have hCardSymm : S.card = SMap.card := (card_map _).symm
  have hOrdMap :
      (⇑(SMap.orderEmbOfFin rfl) : Fin SMap.card → Fin m) =
        fun x => emb (S.orderEmbOfFin hCardSymm x) := by
    symm
    apply Finset.orderEmbOfFin_unique rfl
    · intro x
      exact mem_map.mpr ⟨S.orderEmbOfFin hCardSymm x, Finset.orderEmbOfFin_mem S hCardSymm x, rfl⟩
    · exact emb.strictMono.comp (S.orderEmbOfFin hCardSymm).strictMono
  unfold quotientBracket
  congr 1
  ext r col
  unfold quotientRows subArcMatrix
  simp only [of_apply]
  rcases r with ⟨rVal, hrLt⟩
  cases rVal with
  | zero => rfl
  | succ rVal' =>
      cases rVal' with
      | zero => rfl
      | succ tVal =>
          have htLt : tVal < S.card := by omega
          have htLtMap : tVal < SMap.card := by rw [← hCardSymm]; exact htLt
          dsimp [Fin.cons]
          have hPoint := congrFun hOrdMap ⟨tVal, htLtMap⟩
          have hIdxEq :
              S.orderEmbOfFin hCardSymm ⟨tVal, htLtMap⟩ = S.orderEmbOfFin rfl ⟨tVal, htLt⟩ :=
            orderEmbOfFin_apply_congr S hCardSymm rfl ⟨tVal, htLtMap⟩ ⟨tVal, htLt⟩ rfl
          rw [hPoint, hIdxEq]

theorem isQuotientFrame_subArcMatrix_iff {F : Type*} [CommRing F] {m mSub b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {J : Finset (Fin m)} (hJ : J.card = mSub)
    {S : Finset (Fin mSub)} (hS : S.card + 1 = b)
    (ξ η : (Fin (b + 1) → F) →ₗ[F] F) :
    IsQuotientFrame (subArcMatrix v hJ) hS ξ η ↔
      IsQuotientFrame v (by rw [card_map]; exact hS :
        (S.map (J.orderEmbOfFin hJ).toEmbedding).card + 1 = b) ξ η := by
  unfold IsQuotientFrame
  simp_rw [quotientBracket_subArcMatrix v hJ hS]

theorem isQuotientBinaryForm_subArcMatrix_iff {F : Type*} [CommRing F] {m mSub b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {J : Finset (Fin m)} (hJ : J.card = mSub)
    {S : Finset (Fin mSub)} (hS : S.card + 1 = b)
    (d : ℕ) (g : (Fin (b + 1) → F) → F) :
    IsQuotientBinaryForm (subArcMatrix v hJ) hS d g ↔
      IsQuotientBinaryForm v (by rw [card_map]; exact hS :
        (S.map (J.orderEmbOfFin hJ).toEmbedding).card + 1 = b) d g := by
  unfold IsQuotientBinaryForm
  simp_rw [isQuotientFrame_subArcMatrix_iff v hJ hS]

/-- Pushforward of a `b`-row from a sub-arc `Fin mSub` to the ambient index set `Fin m` along
`J.orderEmbOfFin hJ`. -/
def subArcMapRow {m mSub b : ℕ} {J : Finset (Fin m)} (hJ : J.card = mSub)
    (C : Row mSub b) : Row m b :=
  ⟨C.val.map (J.orderEmbOfFin hJ).toEmbedding, by rw [card_map, C.property]⟩

/-- Sub-arc row vector obtained by transporting the full-complement-rescaled weight
`rescaledWeight v y` onto an `mSub`-element sub-arc `J` and dividing by the sub-arc complement
minor product. -/
noncomputable def subArcTransferredKernelVec {F : Type*} [Field F] {m mSub b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {J : Finset (Fin m)} (hJ : J.card = mSub)
    (y : Row m b → F) (C : Row mSub b) : F :=
  rescaledWeight v y (subArcMapRow hJ C) *
    (complementMinorProd (subArcMatrix v hJ) C)⁻¹

theorem rescaledWeight_subArcTransferredKernelVec {F : Type*} [Field F] {m mSub b : ℕ}
    (hb : 1 ≤ b) (hmSub : b + 1 ≤ mSub)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {J : Finset (Fin m)} (hJ : J.card = mSub)
    (y : Row m b → F) (C : Row mSub b) :
    rescaledWeight (subArcMatrix v hJ) (subArcTransferredKernelVec v hJ y) C =
      rescaledWeight v y (subArcMapRow hJ C) := by
  dsimp [rescaledWeight, subArcTransferredKernelVec]
  rw [mul_assoc, inv_mul_cancel₀
    (complementMinorProd_ne_zero hb (isArc_subArcMatrix hv hmSub hJ) C), mul_one]

/-- **Characteristic-Free Sub-Arc Deletion Transfer**: at fixed ambient projective dimension `b`
(`1 ≤ b`) and fixed GRS dual degree `d`, restricting the rescaled weight of any left-kernel vector
`y ∈ ker((chowdhury v e)ᵀ)` on an `m`-arc (`m = b + e + 1 + d`) to any `mSub`-element subset `J`
(`mSub = b + eSub + 1 + d`, including `eSub = 0`) yields a left-kernel vector of
`chowdhury (subArcMatrix v hJ) eSub`. -/
theorem subArc_leftKernel_transfer {F : Type*} [Field F] {m mSub b e eSub d : ℕ}
    (hb : 1 ≤ b) (hm : m = b + e + 1 + d) (hmSub : mSub = b + eSub + 1 + d)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {J : Finset (Fin m)} (hJ : J.card = mSub)
    {y : Row m b → F} (hy : (chowdhury v e)ᵀ.mulVec y = 0) :
    (chowdhury (subArcMatrix v hJ) eSub)ᵀ.mulVec (subArcTransferredKernelVec v hJ y) = 0 := by
  have hmSubGe : b + 1 ≤ mSub := by omega
  have hvSub : IsArc (subArcMatrix v hJ) := isArc_subArcMatrix hv hmSubGe hJ
  have hLocal := (chowdhury_leftKernel_iff_local_binaryForm hm hv y).mp hy
  rw [chowdhury_leftKernel_iff_local_binaryForm hmSub hvSub]
  intro S hS
  let emb := J.orderEmbOfFin hJ
  let SMap : Finset (Fin m) := S.map emb.toEmbedding
  have hSMap : SMap.card + 1 = b := by
    dsimp [SMap]; rw [card_map]; exact hS
  obtain ⟨g, ⟨hgForm, hgEval⟩, _⟩ := hLocal SMap hSMap
  have hgSubForm : IsQuotientBinaryForm (subArcMatrix v hJ) hS d g :=
    (isQuotientBinaryForm_subArcMatrix_iff v hJ hS d g).mpr hgForm
  have hgSubEval :
      ∀ (i : Fin mSub) (hi : i ∉ S),
        rescaledWeight (subArcMatrix v hJ) (subArcTransferredKernelVec v hJ y)
            ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ =
          (insertSign F S i) ^ (d + 1) * g (subArcMatrix v hJ i) := by
    intro i hi
    rw [rescaledWeight_subArcTransferredKernelVec hb hmSubGe hv hJ y]
    have hiMap : emb i ∉ SMap := by
      intro hMem
      rcases mem_map.mp hMem with ⟨a, haS, haEq⟩
      exact hi (emb.injective haEq ▸ haS)
    have hRowEq :
        subArcMapRow hJ ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ =
          ⟨insert (emb i) SMap, by rw [card_insert_of_notMem hiMap, hSMap]⟩ := by
      apply Subtype.ext
      dsimp [subArcMapRow, SMap, emb]
      rw [map_insert]
      rfl
    rw [hRowEq, hgEval (emb i) hiMap, insertSign_map_orderEmb F emb S i]
    rfl
  refine ⟨g, ⟨hgSubForm, hgSubEval⟩, fun gOther ⟨hgOtherForm, hgOtherEval⟩ => ?_⟩
  exact isQuotientBinaryForm_ext_on_complement hvSub (by omega : b + d ≤ mSub) hS
    hgOtherForm hgSubForm fun i hi => by
      have hEq := (hgSubEval i hi).symm.trans (hgOtherEval i hi)
      exact mul_left_cancel₀ (pow_ne_zero (d + 1) (insertSign_ne_zero S i)) hEq.symm

/-- **Characteristic-Free Excess Monotonicity of Full Row Rank**: over any field `F`, if
`chowdhury w eSub` has trivial left kernel on every `(b + eSub + 1 + d)`-arc `w`, then for every
`e ≥ eSub`, `chowdhury v e` has trivial left kernel on every `(b + e + 1 + d)`-arc `v`. -/
theorem chowdhury_fullRowRank_mono_excess {F : Type*} [Field F] {b eSub e d : ℕ}
    (hb : 1 ≤ b) (he : eSub ≤ e)
    (hBase : ∀ (w : Matrix (Fin (b + eSub + 1 + d)) (Fin (b + 1)) F),
      IsArc w → ∀ z : Row (b + eSub + 1 + d) b → F, (chowdhury w eSub)ᵀ.mulVec z = 0 → z = 0)
    {m : ℕ} (hm : m = b + e + 1 + d)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {y : Row m b → F} (hy : (chowdhury v e)ᵀ.mulVec y = 0) :
    y = 0 := by
  funext C
  have hCardLe : C.val.card ≤ b + eSub + 1 + d := by rw [C.property]; omega
  have hTopLe : b + eSub + 1 + d ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨J, hCJ, hJ⟩ := exists_superset_card_eq hCardLe hTopLe
  let emb := J.orderEmbOfFin hJ
  let CSubSet : Finset (Fin (b + eSub + 1 + d)) :=
    C.val.preimage emb emb.injective.injOn
  have hMapCSub : CSubSet.map emb.toEmbedding = C.val := by
    ext x
    simp only [CSubSet, mem_map, mem_preimage, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hxC
      have hxRange : x ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hCJ hxC
      obtain ⟨a, rfl⟩ := hxRange
      exact ⟨a, hxC, rfl⟩
  have hCSubCard : CSubSet.card = b := by
    rw [← card_map emb.toEmbedding, hMapCSub, C.property]
  let CSub : Row (b + eSub + 1 + d) b := ⟨CSubSet, hCSubCard⟩
  have hMapRowEq : subArcMapRow hJ CSub = C := Subtype.ext hMapCSub
  have hSubZero :
      subArcTransferredKernelVec v hJ y = 0 :=
    hBase (subArcMatrix v hJ) (isArc_subArcMatrix hv (by omega) hJ)
      (subArcTransferredKernelVec v hJ y)
      (subArc_leftKernel_transfer hb hm rfl hv hJ hy)
  have hRescaledZero : rescaledWeight v y C = 0 := by
    rw [← hMapRowEq, ← rescaledWeight_subArcTransferredKernelVec hb (by omega) hv hJ y CSub]
    unfold rescaledWeight
    rw [hSubZero]
    simp
  unfold rescaledWeight at hRescaledZero
  exact (mul_eq_zero.mp hRescaledZero).resolve_right (complementMinorProd_ne_zero hb hv C)

end SubArcDeletionTransfer

section PointContractionTransfer

theorem exists_pivotCoord_ne_zero {F : Type*} [Field F] {n b : ℕ}
    {v : Matrix (Fin (n + 1)) (Fin (b + 2)) F} (hv : IsArc v) (w : Fin (n + 1)) :
    ∃ cPivot : Fin (b + 2), v w cPivot ≠ 0 := by
  by_contra hAllZero
  simp only [not_exists, ne_eq, not_not] at hAllZero
  have hbLe : b + 1 ≤ n := by have := hv.1; omega
  let idx : Fin (b + 2) → Fin (n + 1) :=
    Fin.cons w (fun j => w.succAbove (Fin.castLE hbLe j))
  have hInj : Function.Injective idx := by
    refine Fin.cases ?_ (fun jLeft => ?_)
    · refine Fin.cases (fun _ => rfl) (fun jRight hEq => ?_)
      exact absurd hEq.symm (Fin.succAbove_ne w _)
    · refine Fin.cases (fun hEq => absurd hEq (Fin.succAbove_ne w _)) (fun jRight hEq => ?_)
      have hSuccEq : Fin.castLE hbLe jLeft = Fin.castLE hbLe jRight :=
        w.succAbove_right_injective hEq
      exact congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val hSuccEq))
  let emb : Fin (b + 2) ↪ Fin (n + 1) := ⟨idx, hInj⟩
  have hDetZero : (v.submatrix emb id).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 0 fun col => hAllZero col
  exact hv.2 emb hDetZero

/-- Linear coordinate-elimination projection `(F^{b+2}) →ₗ[F] (F^{b+1})` along pivot vector
`v w` at nonzero pivot coordinate `cPivot`. -/
def pivotProjLinear {F : Type*} [CommRing F] {n b : ℕ}
    (v : Matrix (Fin n) (Fin (b + 2)) F) (w : Fin n) (cPivot : Fin (b + 2)) :
    (Fin (b + 2) → F) →ₗ[F] (Fin (b + 1) → F) where
  toFun x j := v w cPivot * x (cPivot.succAbove j) - x cPivot * v w (cPivot.succAbove j)
  map_add' x y := by ext j; simp only [Pi.add_apply]; ring
  map_smul' r x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Right-inverse linear section `(F^{b+1}) →ₗ[F] (F^{b+2})` of `pivotProjLinear v w cPivot`. -/
noncomputable def pivotSectLinear {F : Type*} [Field F] {n b : ℕ}
    (v : Matrix (Fin n) (Fin (b + 2)) F) (w : Fin n) (cPivot : Fin (b + 2)) :
    (Fin (b + 1) → F) →ₗ[F] (Fin (b + 2) → F) where
  toFun u := cPivot.insertNth (0 : F) (fun j => (v w cPivot)⁻¹ * u j)
  map_add' uLeft uRight := by
    ext k
    refine Fin.succAboveCases cPivot ?_ (fun j => ?_) k
    · simp
    · simp [mul_add]
  map_smul' r u := by
    ext k
    refine Fin.succAboveCases cPivot ?_ (fun j => ?_) k
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.insertNth_apply_succAbove]
      ring

theorem pivotProjLinear_pivotSectLinear {F : Type*} [Field F] {n b : ℕ}
    (v : Matrix (Fin n) (Fin (b + 2)) F) (w : Fin n) {cPivot : Fin (b + 2)}
    (hcPivot : v w cPivot ≠ 0) (u : Fin (b + 1) → F) :
    pivotProjLinear v w cPivot (pivotSectLinear v w cPivot u) = u := by
  ext j
  simp only [pivotProjLinear, pivotSectLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul, sub_zero, ← mul_assoc,
    mul_inv_cancel₀ hcPivot, one_mul]

theorem eq_pivotSectLinear_pivotProjLinear_add_smul {F : Type*} [Field F] {n b : ℕ}
    (v : Matrix (Fin n) (Fin (b + 2)) F) (w : Fin n) {cPivot : Fin (b + 2)}
    (hcPivot : v w cPivot ≠ 0) (x : Fin (b + 2) → F) :
    x = pivotSectLinear v w cPivot (pivotProjLinear v w cPivot x) +
      (x cPivot * (v w cPivot)⁻¹) • v w := by
  ext k
  refine Fin.succAboveCases cPivot ?_ (fun j => ?_) k
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pivotSectLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.insertNth_apply_same, zero_add, mul_assoc, inv_mul_cancel₀ hcPivot,
      mul_one]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pivotSectLinear, pivotProjLinear,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_succAbove]
    calc
      x (cPivot.succAbove j)
        = ((v w cPivot)⁻¹ * v w cPivot) * x (cPivot.succAbove j) := by
            rw [inv_mul_cancel₀ hcPivot, one_mul]
      _ = (v w cPivot)⁻¹ *
            (v w cPivot * x (cPivot.succAbove j) - x cPivot * v w (cPivot.succAbove j)) +
            x cPivot * (v w cPivot)⁻¹ * v w (cPivot.succAbove j) := by ring

/-- `(b + 1) × (b + 1)` matrix obtained by projecting `b + 1` rows `R` in `F^{b+2}` against a
pivot vector `a` at coordinate `cPivot`. -/
def projectRowsMatrix {F : Type*} [CommRing F] {b : ℕ}
    (a : Fin (b + 2) → F) (cPivot : Fin (b + 2))
    (R : Matrix (Fin (b + 1)) (Fin (b + 2)) F) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) F :=
  Matrix.of fun r j => a cPivot * R r (cPivot.succAbove j) - R r cPivot * a (cPivot.succAbove j)

theorem det_projectRowsMatrix {F : Type*} [Field F] {b : ℕ}
    {a : Fin (b + 2) → F} {cPivot : Fin (b + 2)} (hcPivot : a cPivot ≠ 0)
    (R : Matrix (Fin (b + 1)) (Fin (b + 2)) F) :
    (projectRowsMatrix a cPivot R).det =
      (-1 : F) ^ (cPivot : ℕ) * (a cPivot) ^ b * (Matrix.of (Fin.cons a R)).det := by
  let MBig : Matrix (Fin (b + 2)) (Fin (b + 2)) F :=
    Matrix.of (@Fin.cons (b + 1) (fun _ => Fin (b + 2) → F) a (fun r => R r))
  have hMBigEq : MBig = Matrix.of (Fin.cons a R) := rfl
  let MPerm : Matrix (Fin (b + 2)) (Fin (b + 2)) F :=
    MBig.submatrix id (Fin.cons cPivot cPivot.succAbove)
  have hDetPerm : MPerm.det = (-1 : F) ^ (cPivot : ℕ) * MBig.det := by
    rw [← det_transpose MPerm]
    have hTransEq : MPermᵀ = (MBigᵀ).submatrix (Fin.cons cPivot cPivot.succAbove) id := by
      ext r c; rfl
    rw [hTransEq, det_submatrix_cons_succAbove, det_transpose]
  let L : Matrix (Fin (b + 2)) (Fin (b + 2)) F :=
    Matrix.of (Fin.cons (Fin.cons (1 : F) (fun _ : Fin (b + 1) => (0 : F)))
      (fun r : Fin (b + 1) =>
        Fin.cons (- R r cPivot) (fun s : Fin (b + 1) => if r = s then a cPivot else 0)))
  have hDetL : L.det = (a cPivot) ^ (b + 1) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hTailZero :
        ∑ j : Fin (b + 1),
          (-1 : F) ^ (j.succ : ℕ) * L 0 j.succ * (L.submatrix Fin.succ j.succ.succAbove).det = 0 :=
      sum_eq_zero fun j _ => by simp [L]
    rw [hTailZero, add_zero]
    have hSubDiag :
        L.submatrix Fin.succ (0 : Fin (b + 2)).succAbove =
          Matrix.diagonal (fun _ : Fin (b + 1) => a cPivot) := by
      ext r s
      simp [L, Matrix.diagonal]
    rw [hSubDiag, Matrix.det_diagonal]
    simp [L]
  let P : Matrix (Fin (b + 2)) (Fin (b + 2)) F := L * MPerm
  have hPZeroZero : P 0 0 = a cPivot := by
    dsimp [P, Matrix.mul_apply]
    rw [Fin.sum_univ_succ]
    have hRest : ∑ s : Fin (b + 1), L 0 s.succ * MPerm s.succ 0 = 0 :=
      sum_eq_zero fun s _ => by simp [L]
    rw [hRest, add_zero]
    simp only [L, MPerm, MBig, of_apply, submatrix_apply, id_eq, Fin.cons_zero]
    ring
  have hPColZero : ∀ r : Fin (b + 1), P r.succ 0 = 0 := by
    intro r
    dsimp [P, Matrix.mul_apply]
    rw [Fin.sum_univ_succ]
    simp only [L, MPerm, MBig, of_apply, submatrix_apply, id_eq, Fin.cons_zero, Fin.cons_succ,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  have hPBlock : P.submatrix Fin.succ (0 : Fin (b + 2)).succAbove = projectRowsMatrix a cPivot R := by
    ext r j
    dsimp [P, Matrix.mul_apply, projectRowsMatrix]
    rw [Fin.sum_univ_succ]
    simp only [L, MPerm, MBig, of_apply, submatrix_apply, id_eq, Fin.cons_zero,
      Fin.cons_succ, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  have hDetP : P.det = a cPivot * (projectRowsMatrix a cPivot R).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hRest :
        ∑ r : Fin (b + 1),
          (-1 : F) ^ (r.succ : ℕ) * P r.succ 0 * (P.submatrix r.succ.succAbove Fin.succ).det = 0 :=
      sum_eq_zero fun r _ => by rw [hPColZero r]; ring
    rw [hRest, add_zero, hPZeroZero]
    have hSuccZero : (0 : Fin (b + 2)).succAbove = Fin.succ := rfl
    rw [hSuccZero] at hPBlock
    rw [hSuccZero, hPBlock]
    simp
  apply mul_left_cancel₀ hcPivot
  calc
    a cPivot * (projectRowsMatrix a cPivot R).det
      = P.det := hDetP.symm
    _ = L.det * MPerm.det := det_mul L MPerm
    _ = (a cPivot) ^ (b + 1) * ((-1 : F) ^ (cPivot : ℕ) * MBig.det) := by
          rw [hDetL, hDetPerm]
    _ = a cPivot * ((-1 : F) ^ (cPivot : ℕ) * (a cPivot) ^ b * MBig.det) := by
          rw [pow_succ']
          ring

/-- Contracted `m × (b + 1)` arc matrix obtained by projecting `v` along pivot point `w` at
nonzero coordinate `cPivot`. -/
def contractedArcMatrix {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin (m + 1)) (Fin (b + 2)) F) (w : Fin (m + 1)) (cPivot : Fin (b + 2)) :
    Matrix (Fin m) (Fin (b + 1)) F :=
  Matrix.of fun r => pivotProjLinear v w cPivot (v (w.succAbove r))

theorem isArc_contractedArcMatrix {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin (m + 1)) (Fin (b + 2)) F} (hv : IsArc v)
    (w : Fin (m + 1)) {cPivot : Fin (b + 2)} (hcPivot : v w cPivot ≠ 0) :
    IsArc (contractedArcMatrix v w cPivot) := by
  refine ⟨by have := hv.1; omega, fun i => ?_⟩
  let R : Matrix (Fin (b + 1)) (Fin (b + 2)) F :=
    Matrix.of fun r => v (w.succAbove (i r))
  have hSubEq : (contractedArcMatrix v w cPivot).submatrix i id = projectRowsMatrix (v w) cPivot R := by
    ext r j; rfl
  rw [hSubEq, det_projectRowsMatrix hcPivot R]
  let idx : Fin (b + 2) → Fin (m + 1) := Fin.cons w (fun r => w.succAbove (i r))
  have hInj : Function.Injective idx := by
    refine Fin.cases ?_ (fun rLeft => ?_)
    · refine Fin.cases (fun _ => rfl) (fun rRight hEq => ?_)
      exact absurd hEq.symm (Fin.succAbove_ne w _)
    · refine Fin.cases (fun hEq => absurd hEq (Fin.succAbove_ne w _)) (fun rRight hEq => ?_)
      exact congrArg Fin.succ (i.injective (w.succAbove_right_injective hEq))
  let emb : Fin (b + 2) ↪ Fin (m + 1) := ⟨idx, hInj⟩
  have hBigEq : Matrix.of (Fin.cons (v w) R) = v.submatrix emb id := by
    ext r col
    refine Fin.cases rfl (fun _ => rfl) r
  rw [hBigEq]
  have hSignNe : (-1 : F) ^ (cPivot : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero (mul_ne_zero hSignNe (pow_ne_zero b hcPivot)) (hv.2 emb)

theorem isQuotientFrame_vanish_on_mem {F : Type*} [Field F] {n b : ℕ}
    {v : Matrix (Fin n) (Fin (b + 1)) F} (hv : IsArc v)
    {S : Finset (Fin n)} (hS : S.card + 1 = b)
    {ξ η : (Fin (b + 1) → F) →ₗ[F] F} (hFrame : IsQuotientFrame v hS ξ η)
    {w : Fin n} (hw : w ∈ S) :
    ξ (v w) = 0 ∧ η (v w) = 0 := by
  have hComplCard : 1 < Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have := hv.1; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hComplCard
  have hDetNe :
      ξ (v p) * η (v q) - ξ (v q) * η (v p) ≠ 0 := by
    rw [hFrame]
    exact quotientBracket_arc_ne_zero hv hS (mem_compl.mp hp) (mem_compl.mp hq) hpq
  have hEqP : ξ (v w) * η (v p) - ξ (v p) * η (v w) = 0 := by
    rw [hFrame, quotientBracket_mem_left v hS hw]
  have hEqQ : ξ (v w) * η (v q) - ξ (v q) * η (v w) = 0 := by
    rw [hFrame, quotientBracket_mem_left v hS hw]
  have hXiZero : ξ (v w) = 0 := by
    apply mul_left_cancel₀ hDetNe
    calc
      (ξ (v p) * η (v q) - ξ (v q) * η (v p)) * ξ (v w)
        = ξ (v p) * (ξ (v w) * η (v q) - ξ (v q) * η (v w)) -
            ξ (v q) * (ξ (v w) * η (v p) - ξ (v p) * η (v w)) := by ring
      _ = 0 := by rw [hEqQ, hEqP]; ring
      _ = (ξ (v p) * η (v q) - ξ (v q) * η (v p)) * 0 := by ring
  have hEtaZero : η (v w) = 0 := by
    apply mul_left_cancel₀ hDetNe
    calc
      (ξ (v p) * η (v q) - ξ (v q) * η (v p)) * η (v w)
        = η (v p) * (ξ (v w) * η (v q) - ξ (v q) * η (v w)) -
            η (v q) * (ξ (v w) * η (v p) - ξ (v p) * η (v w)) := by ring
      _ = 0 := by rw [hEqQ, hEqP]; ring
      _ = (ξ (v p) * η (v q) - ξ (v q) * η (v p)) * 0 := by ring
  exact ⟨hXiZero, hEtaZero⟩

theorem exists_quotientBracket_contractedArcMatrix_factor {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin (m + 1)) (Fin (b + 2)) F)
    (w : Fin (m + 1)) {cPivot : Fin (b + 2)} (hcPivot : v w cPivot ≠ 0)
    {SBase : Finset (Fin m)} (hSBase : SBase.card + 1 = b) :
    let SMap : Finset (Fin (m + 1)) := SBase.map w.succAboveOrderEmb.toEmbedding
    let hwNotMap : w ∉ SMap := by
      intro hMem
      rcases mem_map.mp hMem with ⟨a, _, haEq⟩
      exact Fin.succAbove_ne w a haEq
    let hSLift : (insert w SMap).card + 1 = b + 1 := by
      rw [card_insert_of_notMem hwNotMap, card_map, hSBase]
    ∃ κ : F, κ ≠ 0 ∧ ∀ uLeft uRight : Fin (b + 1) → F,
      quotientBracket (contractedArcMatrix v w cPivot) hSBase uLeft uRight =
        κ * quotientBracket v hSLift
          (pivotSectLinear v w cPivot uLeft) (pivotSectLinear v w cPivot uRight) := by
  intro SMap hwNotMap hSLift
  let SLift : Finset (Fin (m + 1)) := insert w SMap
  let eLift : Fin SLift.card ↪o Fin (m + 1) := SLift.orderEmbOfFin rfl
  have hwRange : w ∈ Set.range eLift := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_insert_self w SMap
  obtain ⟨kPivot, hkPivot⟩ := hwRange
  have hCardTail : SBase.card = SMap.card := (card_map _).symm
  have hSLiftCard : SLift.card = SBase.card + 1 := by
    dsimp [SLift]; rw [card_insert_of_notMem hwNotMap, ← hCardTail]
  let kCast : Fin (SBase.card + 1) := Fin.cast hSLiftCard kPivot
  have hTailOrd :
      (fun t : Fin SBase.card => eLift (Fin.cast hSLiftCard.symm (kCast.succAbove t))) =
        fun t : Fin SBase.card => w.succAbove (SBase.orderEmbOfFin rfl t) := by
    have hLhs :
        (fun t : Fin SBase.card => eLift (Fin.cast hSLiftCard.symm (kCast.succAbove t))) =
          ⇑(SMap.orderEmbOfFin hCardTail.symm) := by
      apply Finset.orderEmbOfFin_unique hCardTail.symm
      · intro t
        have hInSLift : eLift (Fin.cast hSLiftCard.symm (kCast.succAbove t)) ∈ SLift :=
          Finset.orderEmbOfFin_mem SLift rfl _
        rcases mem_insert.mp hInSLift with hEqW | hInMap
        · exfalso
          have hIdxEq : Fin.cast hSLiftCard.symm (kCast.succAbove t) = kPivot :=
            eLift.injective (hEqW.trans hkPivot.symm)
          have hValEq : (kCast.succAbove t : ℕ) = (kCast : ℕ) := by
            simpa [kCast] using congrArg Fin.val hIdxEq
          exact Fin.succAbove_ne kCast t (Fin.ext hValEq)
        · exact hInMap
      · intro t₁ t₂ hLt
        exact eLift.lt_iff_lt.mpr (by
          change (kCast.succAbove t₁ : ℕ) < (kCast.succAbove t₂ : ℕ)
          exact kCast.succAboveOrderEmb.lt_iff_lt.mpr hLt)
    have hRhs :
        (fun t : Fin SBase.card => w.succAbove (SBase.orderEmbOfFin rfl t)) =
          ⇑(SMap.orderEmbOfFin hCardTail.symm) := by
      apply Finset.orderEmbOfFin_unique hCardTail.symm
      · intro t
        exact mem_map.mpr ⟨SBase.orderEmbOfFin rfl t, Finset.orderEmbOfFin_mem SBase rfl t, rfl⟩
      · exact w.succAboveOrderEmb.strictMono.comp (SBase.orderEmbOfFin rfl).strictMono
    exact hLhs.trans hRhs.symm
  let kRow : Fin (b + 2) :=
    Fin.cast (by omega : SLift.card + 1 + 1 = b + 2) (Fin.succ (Fin.succ kPivot))
  let κ : F := (-1 : F) ^ (cPivot : ℕ) * (v w cPivot) ^ b * (-1 : F) ^ (kRow : ℕ)
  have hκNe : κ ≠ 0 := by
    have hSignC : (-1 : F) ^ (cPivot : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hSignK : (-1 : F) ^ (kRow : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact mul_ne_zero (mul_ne_zero hSignC (pow_ne_zero b hcPivot)) hSignK
  refine ⟨κ, hκNe, fun uLeft uRight => ?_⟩
  let σ := pivotSectLinear v w cPivot
  let R : Matrix (Fin (b + 1)) (Fin (b + 2)) F :=
    Matrix.of fun r =>
      @Fin.cons (SBase.card + 1) (fun _ => Fin (b + 2) → F) (σ uLeft)
        (@Fin.cons SBase.card (fun _ => Fin (b + 2) → F) (σ uRight)
          (fun j => v (w.succAbove (SBase.orderEmbOfFin rfl j))))
        (Fin.cast (by omega : b + 1 = SBase.card + 1 + 1) r)
  have hProjEq :
      quotientRows (contractedArcMatrix v w cPivot) SBase hSBase uLeft uRight =
        projectRowsMatrix (v w) cPivot R := by
    ext r j
    unfold quotientRows projectRowsMatrix R contractedArcMatrix
    simp only [of_apply]
    rcases r with ⟨rVal, hrLt⟩
    cases rVal with
    | zero =>
        have hSect := congrFun (pivotProjLinear_pivotSectLinear v w hcPivot uLeft) j
        dsimp [Fin.cons, pivotProjLinear] at hSect ⊢
        exact hSect.symm
    | succ rVal' =>
        cases rVal' with
        | zero =>
            have hSect := congrFun (pivotProjLinear_pivotSectLinear v w hcPivot uRight) j
            dsimp [Fin.cons, pivotProjLinear] at hSect ⊢
            exact hSect.symm
        | succ tVal =>
            dsimp [Fin.cons, pivotProjLinear]
  unfold quotientBracket
  rw [hProjEq, det_projectRowsMatrix hcPivot R]
  let N : Matrix (Fin (b + 2)) (Fin (b + 2)) F := quotientRows v SLift hSLift (σ uLeft) (σ uRight)
  have hConsEq :
      Matrix.of (Fin.cons (v w) R) = N.submatrix (Fin.cons kRow kRow.succAbove) id := by
    ext r col
    rcases r with ⟨rVal, hrLt⟩
    cases rVal with
    | zero =>
        change v w col = N kRow col
        dsimp [N, quotientRows, kRow, Fin.cons]
        have hwEq : SLift.orderEmbOfFin rfl kPivot = w := hkPivot
        rw [hwEq]
    | succ rVal' =>
        cases rVal' with
        | zero =>
            have hSuccZero : kRow.succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
              refine Fin.succAbove_of_castSucc_lt kRow ⟨0, by omega⟩ ?_
              change 0 < (kPivot : ℕ) + 2
              omega
            change R ⟨0, by omega⟩ col = N (kRow.succAbove ⟨0, by omega⟩) col
            rw [hSuccZero]
            rfl
        | succ rVal'' =>
            cases rVal'' with
            | zero =>
                have hSuccOne : kRow.succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
                  refine Fin.succAbove_of_castSucc_lt kRow ⟨1, by omega⟩ ?_
                  change 1 < (kPivot : ℕ) + 2
                  omega
                change R ⟨1, by omega⟩ col = N (kRow.succAbove ⟨1, by omega⟩) col
                rw [hSuccOne]
                have hCastL :
                    Fin.cast (by omega : b + 1 = SBase.card + 1 + 1) ⟨1, by omega⟩ =
                      Fin.succ 0 := rfl
                have hCastR :
                    Fin.cast (by omega : b + 2 = SLift.card + 1 + 1) ⟨1, by omega⟩ =
                      Fin.succ 0 := rfl
                unfold R N quotientRows
                simp only [of_apply]
                rw [hCastL, hCastR]
                rfl
            | succ tVal =>
                have htBase : tVal < SBase.card := by omega
                let tFin : Fin SBase.card := ⟨tVal, htBase⟩
                have hSuccTail :
                    Fin.cast (by omega : b + 2 = SLift.card + 1 + 1)
                      (kRow.succAbove ⟨tVal + 2, by omega⟩) =
                      Fin.succ (Fin.succ (Fin.cast hSLiftCard.symm (kCast.succAbove tFin))) := by
                  by_cases hLt : (tFin : ℕ) < (kCast : ℕ)
                  · have hA : kCast.succAbove tFin = tFin.castSucc :=
                      Fin.succAbove_of_castSucc_lt kCast tFin (Fin.lt_def.mpr hLt)
                    have hB : kRow.succAbove ⟨tVal + 2, by omega⟩ =
                        (⟨tVal + 2, by omega⟩ : Fin (b + 1)).castSucc := by
                      refine Fin.succAbove_of_castSucc_lt kRow ⟨tVal + 2, by omega⟩ ?_
                      change tVal + 2 < (kPivot : ℕ) + 2
                      have : (kCast : ℕ) = (kPivot : ℕ) := rfl
                      have : (tFin : ℕ) = tVal := rfl
                      omega
                    ext
                    simp [hA, hB, tFin]
                  · have hLe : (kCast : ℕ) ≤ (tFin : ℕ) := Nat.le_of_not_lt hLt
                    have hA : kCast.succAbove tFin = tFin.succ :=
                      Fin.succAbove_of_le_castSucc kCast tFin (Fin.le_def.mpr hLe)
                    have hB : kRow.succAbove ⟨tVal + 2, by omega⟩ =
                        (⟨tVal + 2, by omega⟩ : Fin (b + 1)).succ := by
                      refine Fin.succAbove_of_le_castSucc kRow ⟨tVal + 2, by omega⟩ ?_
                      change (kPivot : ℕ) + 2 ≤ tVal + 2
                      have : (kCast : ℕ) = (kPivot : ℕ) := rfl
                      have : (tFin : ℕ) = tVal := rfl
                      omega
                    ext
                    simp [hA, hB, tFin]
                change R ⟨tVal + 2, by omega⟩ col =
                  N (kRow.succAbove ⟨tVal + 2, by omega⟩) col
                unfold R N quotientRows
                simp only [of_apply]
                rw [hSuccTail]
                dsimp [Fin.cons]
                have hPoint :
                    SLift.orderEmbOfFin rfl (Fin.cast hSLiftCard.symm (kCast.succAbove tFin)) =
                      w.succAbove (SBase.orderEmbOfFin rfl tFin) :=
                  congrFun hTailOrd tFin
                rw [hPoint]
  rw [hConsEq, det_submatrix_cons_succAbove]
  dsimp [κ, N]
  ring

theorem isQuotientBinaryForm_contractedArcMatrix_comp_sect {F : Type*} [Field F] {m b d : ℕ}
    {v : Matrix (Fin (m + 1)) (Fin (b + 2)) F} (hv : IsArc v)
    (w : Fin (m + 1)) {cPivot : Fin (b + 2)} (hcPivot : v w cPivot ≠ 0)
    {SBase : Finset (Fin m)} (hSBase : SBase.card + 1 = b)
    {g : (Fin (b + 2) → F) → F}
    (hg : IsQuotientBinaryForm v
      (by
        have hwNot : w ∉ SBase.map w.succAboveOrderEmb.toEmbedding := by
          intro hMem
          rcases mem_map.mp hMem with ⟨a, _, haEq⟩
          exact Fin.succAbove_ne w a haEq
        rw [card_insert_of_notMem hwNot, card_map, hSBase] :
        (insert w (SBase.map w.succAboveOrderEmb.toEmbedding)).card + 1 = b + 1) d g) :
    IsQuotientBinaryForm (contractedArcMatrix v w cPivot) hSBase d
      (fun u => g (pivotSectLinear v w cPivot u)) ∧
      ∀ x : Fin (b + 2) → F,
        g (pivotSectLinear v w cPivot (pivotProjLinear v w cPivot x)) = g x := by
  let SMap : Finset (Fin (m + 1)) := SBase.map w.succAboveOrderEmb.toEmbedding
  have hwNot : w ∉ SMap := by
    intro hMem
    rcases mem_map.mp hMem with ⟨a, _, haEq⟩
    exact Fin.succAbove_ne w a haEq
  have hSLift : (insert w SMap).card + 1 = b + 1 := by
    rw [card_insert_of_notMem hwNot, card_map, hSBase]
  obtain ⟨ξ, η, hFrameLift⟩ := exists_isQuotientFrame hv hSLift
  obtain ⟨c, hc⟩ := hg hFrameLift
  obtain ⟨κ, hκNe, hFactor⟩ :=
    exists_quotientBracket_contractedArcMatrix_factor v w hcPivot hSBase
  let σ := pivotSectLinear v w cPivot
  let ξBase : (Fin (b + 1) → F) →ₗ[F] F := κ • (ξ.comp σ)
  let ηBase : (Fin (b + 1) → F) →ₗ[F] F := η.comp σ
  have hFrameBase : IsQuotientFrame (contractedArcMatrix v w cPivot) hSBase ξBase ηBase := by
    intro uLeft uRight
    dsimp [ξBase, ηBase]
    calc
      (κ * ξ (σ uLeft)) * η (σ uRight) - (κ * ξ (σ uRight)) * η (σ uLeft)
        = κ * (ξ (σ uLeft) * η (σ uRight) - ξ (σ uRight) * η (σ uLeft)) := by ring
      _ = κ * quotientBracket v hSLift (σ uLeft) (σ uRight) := by rw [hFrameLift]
      _ = quotientBracket (contractedArcMatrix v w cPivot) hSBase uLeft uRight :=
            (hFactor uLeft uRight).symm
  let cScaled : Fin (d + 1) → F := fun r => (κ⁻¹) ^ r.val * c r
  have hFormBase :
      IsQuotientBinaryForm (contractedArcMatrix v w cPivot) hSBase d (fun u => g (σ u)) := by
    refine isQuotientBinaryForm_of_frame (isArc_contractedArcMatrix hv w hcPivot) hSBase hFrameBase
      (c := cScaled) fun u => ?_
    rw [hc (σ u)]
    unfold evalBinaryForm
    refine sum_congr rfl fun r _ => ?_
    dsimp [cScaled, ξBase, ηBase]
    rw [mul_pow]
    have hCancel : (κ⁻¹) ^ r.val * κ ^ r.val = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hκNe, one_pow]
    calc
      c r * (ξ (σ u) ^ r.val * η (σ u) ^ r.rev.val)
        = c r * (((κ⁻¹) ^ r.val * κ ^ r.val) * ξ (σ u) ^ r.val * η (σ u) ^ r.rev.val) := by
            rw [hCancel, one_mul]
      _ = (κ⁻¹) ^ r.val * c r * (κ ^ r.val * ξ (σ u) ^ r.val * η (σ u) ^ r.rev.val) := by ring
  refine ⟨hFormBase, fun x => ?_⟩
  have ⟨hXiW, hEtaW⟩ := isQuotientFrame_vanish_on_mem hv hSLift hFrameLift (mem_insert_self w SMap)
  have hDecomp := eq_pivotSectLinear_pivotProjLinear_add_smul v w hcPivot x
  have hXiEq : ξ (σ (pivotProjLinear v w cPivot x)) = ξ x := by
    dsimp [σ]
    conv_rhs => rw [hDecomp]
    simp [map_add, map_smul, hXiW]
  have hEtaEq : η (σ (pivotProjLinear v w cPivot x)) = η x := by
    dsimp [σ]
    conv_rhs => rw [hDecomp]
    simp [map_add, map_smul, hEtaW]
  rw [hc (σ (pivotProjLinear v w cPivot x)), hc x, hXiEq, hEtaEq]

/-- Lifting a `b`-row from `Fin m` to a `(b + 1)`-row in `Fin (m + 1)` containing pivot `w`. -/
def contractedLiftRow {m b : ℕ} (w : Fin (m + 1)) (C : Row m b) : Row (m + 1) (b + 1) :=
  ⟨insert w (C.val.map w.succAboveOrderEmb.toEmbedding), by
    have hwNot : w ∉ C.val.map w.succAboveOrderEmb.toEmbedding := by
      intro hMem
      rcases mem_map.mp hMem with ⟨a, _, haEq⟩
      exact Fin.succAbove_ne w a haEq
    rw [card_insert_of_notMem hwNot, card_map, C.property]⟩

/-- Row vector on the contracted `m`-arc obtained from `rescaledWeight v y` on rows containing
pivot `w`. -/
noncomputable def contractedTransferredKernelVec {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin (m + 1)) (Fin (b + 2)) F) (w : Fin (m + 1)) (cPivot : Fin (b + 2))
    (d : ℕ) (y : Row (m + 1) (b + 1) → F) (C : Row m b) : F :=
  (insertSign F (C.val.map w.succAboveOrderEmb.toEmbedding) w) ^ (d + 1) *
    rescaledWeight v y (contractedLiftRow w C) *
    (complementMinorProd (contractedArcMatrix v w cPivot) C)⁻¹

theorem rescaledWeight_contractedTransferredKernelVec {F : Type*} [Field F] {m b : ℕ}
    (hb : 1 ≤ b) {v : Matrix (Fin (m + 1)) (Fin (b + 2)) F} (hv : IsArc v)
    (w : Fin (m + 1)) {cPivot : Fin (b + 2)} (hcPivot : v w cPivot ≠ 0)
    (d : ℕ) (y : Row (m + 1) (b + 1) → F) (C : Row m b) :
    rescaledWeight (contractedArcMatrix v w cPivot)
        (contractedTransferredKernelVec v w cPivot d y) C =
      (insertSign F (C.val.map w.succAboveOrderEmb.toEmbedding) w) ^ (d + 1) *
        rescaledWeight v y (contractedLiftRow w C) := by
  dsimp [rescaledWeight, contractedTransferredKernelVec]
  rw [mul_assoc, inv_mul_cancel₀
    (complementMinorProd_ne_zero hb (isArc_contractedArcMatrix hv w hcPivot) C), mul_one]

/-- **Characteristic-Free Point-Contraction Transfer**: projecting an `(m + 1)`-arc `v` in
`F^{b+2}` (`m = b + e + 1 + d`, `1 ≤ b`) modulo any pivot arc vector `v w` maps any left-kernel
vector `y ∈ ker((chowdhury v e)ᵀ)` to a left-kernel vector on `contractedArcMatrix v w cPivot`. -/
theorem contracted_leftKernel_transfer {F : Type*} [Field F] {m b e d : ℕ}
    (hb : 1 ≤ b) (hm : m = b + e + 1 + d)
    {v : Matrix (Fin (m + 1)) (Fin (b + 2)) F} (hv : IsArc v)
    (w : Fin (m + 1)) {cPivot : Fin (b + 2)} (hcPivot : v w cPivot ≠ 0)
    {y : Row (m + 1) (b + 1) → F} (hy : (chowdhury v e)ᵀ.mulVec y = 0) :
    (chowdhury (contractedArcMatrix v w cPivot) e)ᵀ.mulVec
      (contractedTransferredKernelVec v w cPivot d y) = 0 := by
  have hmLift : m + 1 = (b + 1) + e + 1 + d := by omega
  have hvBase : IsArc (contractedArcMatrix v w cPivot) := isArc_contractedArcMatrix hv w hcPivot
  have hLocal := (chowdhury_leftKernel_iff_local_binaryForm hmLift hv y).mp hy
  rw [chowdhury_leftKernel_iff_local_binaryForm hm hvBase]
  intro SBase hSBase
  let SMap : Finset (Fin (m + 1)) := SBase.map w.succAboveOrderEmb.toEmbedding
  have hwNotMap : w ∉ SMap := by
    intro hMem
    rcases mem_map.mp hMem with ⟨a, _, haEq⟩
    exact Fin.succAbove_ne w a haEq
  have hSLift : (insert w SMap).card + 1 = b + 1 := by
    rw [card_insert_of_notMem hwNotMap, card_map, hSBase]
  obtain ⟨g, ⟨hgForm, hgEval⟩, _⟩ := hLocal (insert w SMap) hSLift
  obtain ⟨hgSectForm, hgProjEq⟩ :=
    isQuotientBinaryForm_contractedArcMatrix_comp_sect hv w hcPivot hSBase hgForm
  let αScale : F := (-1 : F) ^ (d + 1) * (insertSign F SMap w) ^ (d + 1)
  let gBase : (Fin (b + 1) → F) → F := fun u => αScale * g (pivotSectLinear v w cPivot u)
  have hgBaseForm : IsQuotientBinaryForm (contractedArcMatrix v w cPivot) hSBase d gBase := by
    intro ξ η hFrame
    obtain ⟨c, hc⟩ := hgSectForm hFrame
    refine ⟨fun r => αScale * c r, fun u => ?_⟩
    dsimp [gBase]
    dsimp only at hc
    rw [hc u]
    unfold evalBinaryForm
    rw [mul_sum]
    refine sum_congr rfl fun r _ => by ring
  have hgBaseEval :
      ∀ (i : Fin m) (hi : i ∉ SBase),
        rescaledWeight (contractedArcMatrix v w cPivot)
            (contractedTransferredKernelVec v w cPivot d y)
            ⟨insert i SBase, by rw [card_insert_of_notMem hi, hSBase]⟩ =
          (insertSign F SBase i) ^ (d + 1) * gBase (contractedArcMatrix v w cPivot i) := by
    intro i hi
    rw [rescaledWeight_contractedTransferredKernelVec hb hv w hcPivot d y]
    let iLift : Fin (m + 1) := w.succAbove i
    have hiNotMap : iLift ∉ SMap := by
      intro hMem
      rcases mem_map.mp hMem with ⟨a, haS, haEq⟩
      exact hi ((w.succAbove_right_injective haEq) ▸ haS)
    have hwiNe : iLift ≠ w := Fin.succAbove_ne w i
    have hiNotLift : iLift ∉ insert w SMap := by
      simp [hwiNe, hiNotMap]
    have hMapIns :
        (insert i SBase).map w.succAboveOrderEmb.toEmbedding = insert iLift SMap := by
      rw [map_insert]
      rfl
    have hLiftRowEq :
        contractedLiftRow w ⟨insert i SBase, by rw [card_insert_of_notMem hi, hSBase]⟩ =
          ⟨insert iLift (insert w SMap), by rw [card_insert_of_notMem hiNotLift, hSLift]⟩ := by
      apply Subtype.ext
      change insert w ((insert i SBase).map w.succAboveOrderEmb.toEmbedding) =
        insert iLift (insert w SMap)
      rw [hMapIns, insert_comm]
    rw [hMapIns, hLiftRowEq, hgEval iLift hiNotLift]
    have hSignProd :
        insertSign F (insert iLift SMap) w * insertSign F (insert w SMap) iLift =
          (-1 : F) * insertSign F SMap w * insertSign F SBase i := by
      rw [insertSign_insert_comm F hiNotMap, insertSign_insert_comm F hwNotMap]
      have hOrder :
          (if iLift < w then (-1 : F) else 1) * (if w < iLift then (-1 : F) else 1) = -1 := by
        rcases lt_trichotomy w iLift with hLt | hEq | hGt
        · have hNot : ¬ iLift < w := not_lt_of_gt hLt
          simp [hLt, hNot]
        · exact absurd hEq.symm hwiNe
        · have hNot : ¬ w < iLift := not_lt_of_gt hGt
          simp [hGt, hNot]
      have hMapSign : insertSign F SMap iLift = insertSign F SBase i :=
        insertSign_map_orderEmb F w.succAboveOrderEmb SBase i
      rw [hMapSign]
      calc
        ((if iLift < w then (-1 : F) else 1) * insertSign F SMap w) *
            ((if w < iLift then (-1 : F) else 1) * insertSign F SBase i)
          = ((if iLift < w then (-1 : F) else 1) * (if w < iLift then (-1 : F) else 1)) *
              insertSign F SMap w * insertSign F SBase i := by ring
        _ = (-1 : F) * insertSign F SMap w * insertSign F SBase i := by rw [hOrder]
    have hValEq :
        gBase (contractedArcMatrix v w cPivot i) = αScale * g (v iLift) := by
      change αScale * g (pivotSectLinear v w cPivot (pivotProjLinear v w cPivot (v iLift))) =
        αScale * g (v iLift)
      rw [hgProjEq (v iLift)]
    rw [hValEq]
    calc
      (insertSign F (insert iLift SMap) w) ^ (d + 1) *
          ((insertSign F (insert w SMap) iLift) ^ (d + 1) * g (v iLift))
        = (insertSign F (insert iLift SMap) w * insertSign F (insert w SMap) iLift) ^ (d + 1) *
            g (v iLift) := by rw [← mul_assoc, ← mul_pow]
      _ = ((-1 : F) * insertSign F SMap w * insertSign F SBase i) ^ (d + 1) * g (v iLift) := by
            rw [hSignProd]
      _ = (insertSign F SBase i) ^ (d + 1) * (αScale * g (v iLift)) := by
            dsimp [αScale]
            rw [mul_pow, mul_pow]
            ring
  refine ⟨gBase, ⟨hgBaseForm, hgBaseEval⟩, fun gOther ⟨hgOtherForm, hgOtherEval⟩ => ?_⟩
  exact isQuotientBinaryForm_ext_on_complement hvBase (by omega : b + d ≤ m) hSBase
    hgOtherForm hgBaseForm fun i hi => by
      have hEq := (hgBaseEval i hi).symm.trans (hgOtherEval i hi)
      exact mul_left_cancel₀ (pow_ne_zero (d + 1) (insertSign_ne_zero SBase i)) hEq.symm

theorem chowdhury_fullRowRank_step_dim {F : Type*} [Field F] {b e d : ℕ}
    (hb : 1 ≤ b)
    (hBase : ∀ {mBase : ℕ}, mBase = b + e + 1 + d →
      ∀ (wArc : Matrix (Fin mBase) (Fin (b + 1)) F),
        IsArc wArc → ∀ z : Row mBase b → F, (chowdhury wArc e)ᵀ.mulVec z = 0 → z = 0) :
    ∀ {mLift : ℕ}, mLift = (b + 1) + e + 1 + d →
      ∀ (v : Matrix (Fin mLift) (Fin ((b + 1) + 1)) F),
        IsArc v → ∀ y : Row mLift (b + 1) → F, (chowdhury v e)ᵀ.mulVec y = 0 → y = 0 := by
  intro mLift hmLift
  have hmPred : mLift = (b + e + 1 + d) + 1 := by omega
  subst hmPred
  intro v hv y hy
  funext C
  have hNonempty : C.val.Nonempty := card_pos.mp (by rw [C.property]; omega)
  obtain ⟨w, hwC⟩ := hNonempty
  obtain ⟨cPivot, hcPivot⟩ := exists_pivotCoord_ne_zero hv w
  let CBaseSet : Finset (Fin (b + e + 1 + d)) :=
    (C.val.erase w).preimage w.succAbove w.succAbove_right_injective.injOn
  have hMapCBase :
      CBaseSet.map w.succAboveOrderEmb.toEmbedding = C.val.erase w := by
    ext x
    simp only [CBaseSet, mem_map, mem_preimage, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      have hxNe : x ≠ w := ne_of_mem_erase hx
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxNe
      exact ⟨a, hx, rfl⟩
  have hCBaseCard : CBaseSet.card = b := by
    rw [← card_map w.succAboveOrderEmb.toEmbedding, hMapCBase, card_erase_of_mem hwC, C.property]
    omega
  let CBase : Row (b + e + 1 + d) b := ⟨CBaseSet, hCBaseCard⟩
  have hLiftEq : contractedLiftRow w CBase = C := by
    apply Subtype.ext
    change insert w (CBaseSet.map w.succAboveOrderEmb.toEmbedding) = C.val
    rw [hMapCBase, insert_erase hwC]
  have hSubZero :
      contractedTransferredKernelVec v w cPivot d y = 0 :=
    hBase rfl (contractedArcMatrix v w cPivot) (isArc_contractedArcMatrix hv w hcPivot)
      (contractedTransferredKernelVec v w cPivot d y)
      (contracted_leftKernel_transfer hb rfl hv w hcPivot hy)
  have hScaledZero :
      (insertSign F (CBase.val.map w.succAboveOrderEmb.toEmbedding) w) ^ (d + 1) *
        rescaledWeight v y C = 0 := by
    rw [← hLiftEq, ← rescaledWeight_contractedTransferredKernelVec hb hv w hcPivot d y CBase]
    unfold rescaledWeight
    rw [hSubZero]
    simp
  have hSignNe :
      (insertSign F (CBase.val.map w.succAboveOrderEmb.toEmbedding) w) ^ (d + 1) ≠ 0 :=
    pow_ne_zero (d + 1) (insertSign_ne_zero _ w)
  have hRescaledZero : rescaledWeight v y C = 0 :=
    (mul_eq_zero.mp hScaledZero).resolve_left hSignNe
  unfold rescaledWeight at hRescaledZero
  exact (mul_eq_zero.mp hRescaledZero).resolve_right
    (complementMinorProd_ne_zero (by omega) hv C)

/-- **Characteristic-Free Projective-Dimension Monotonicity of Full Row Rank**: over any field `F`,
if `chowdhury wArc e` has trivial left kernel on every `(bSub + e + 1 + d)`-arc `wArc` (`1 ≤ bSub`),
then for every `b ≥ bSub`, `chowdhury v e` has trivial left kernel on every `(b + e + 1 + d)`-arc
`v`. -/
theorem chowdhury_fullRowRank_mono_dim {F : Type*} [Field F] {bSub b e d : ℕ}
    (hbSub : 1 ≤ bSub) (hb : bSub ≤ b)
    (hBase : ∀ (wArc : Matrix (Fin (bSub + e + 1 + d)) (Fin (bSub + 1)) F),
      IsArc wArc → ∀ z : Row (bSub + e + 1 + d) bSub → F, (chowdhury wArc e)ᵀ.mulVec z = 0 → z = 0) :
    ∀ {m : ℕ}, m = b + e + 1 + d →
      ∀ (v : Matrix (Fin m) (Fin (b + 1)) F),
        IsArc v → ∀ y : Row m b → F, (chowdhury v e)ᵀ.mulVec y = 0 → y = 0 := by
  induction b, hb using Nat.le_induction with
  | base =>
      intro m hm
      subst hm
      exact hBase
  | succ k hk ih =>
      exact chowdhury_fullRowRank_step_dim (le_trans hbSub hk) ih

end PointContractionTransfer

section ZeroExcessIncidenceAndGeneralRigidity

/-- Column of `chowdhury v 0` indexed by `(∅, S)` for a `(b - 1)`-subset `S`. -/
def zeroExcessCol {m b : ℕ} (S : Finset (Fin m)) (hS : S.card + 1 = b) : Col m b 0 :=
  ⟨(∅, S), card_empty, hS, disjoint_empty_left S⟩

theorem chowdhury_zeroExcess_mulVec_apply {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F)
    (S : Finset (Fin m)) (hS : S.card + 1 = b) :
    ((chowdhury v 0)ᵀ.mulVec y) (zeroExcessCol S hS) =
      ∑ C ∈ univ.filter (fun C : Row m b => S ⊆ C.val), y C := by
  simp only [mulVec, dotProduct, transpose_apply, chowdhury, zeroExcessCol,
    disjoint_empty_right, and_true, prod_empty]
  rw [sum_filter]
  refine sum_congr rfl fun C _ => ?_
  split_ifs <;> ring

/-- Shell sum of `y` over `(d + 2)`-subsets of `Fin (2 * d + 3)` at symmetric-difference distance
`k` from a fixed reference row `CRef`. -/
def incidenceShellSum {F : Type*} [CommRing F] {d : ℕ}
    (y : Row (2 * d + 3) (d + 2) → F) (CRef : Row (2 * d + 3) (d + 2)) (k : ℕ) : F :=
  ∑ C ∈ univ.filter (fun C : Row (2 * d + 3) (d + 2) => (C.val \ CRef.val).card = k), y C

theorem incidenceShellSum_zero {F : Type*} [CommRing F] {d : ℕ}
    (y : Row (2 * d + 3) (d + 2) → F) (CRef : Row (2 * d + 3) (d + 2)) :
    incidenceShellSum y CRef 0 = y CRef := by
  unfold incidenceShellSum
  have hSingleton :
      univ.filter (fun C : Row (2 * d + 3) (d + 2) => (C.val \ CRef.val).card = 0) = {CRef} := by
    ext C
    simp only [mem_filter, mem_univ, true_and, card_eq_zero, sdiff_eq_empty_iff_subset,
      mem_singleton]
    constructor
    · intro hSub
      exact Subtype.ext (eq_of_subset_of_card_le hSub (by rw [C.property, CRef.property]))
    · rintro rfl
      exact Subset.rfl
  rw [hSingleton, sum_singleton]

theorem incidenceShellSum_top_vanish {F : Type*} [CommRing F] {d : ℕ}
    (y : Row (2 * d + 3) (d + 2) → F) (CRef : Row (2 * d + 3) (d + 2)) :
    incidenceShellSum y CRef (d + 2) = 0 := by
  unfold incidenceShellSum
  apply sum_eq_zero
  intro C hMem
  exfalso
  have hCardEq : (C.val \ CRef.val).card = d + 2 := (mem_filter.mp hMem).2
  have hSubCompl : C.val \ CRef.val ⊆ CRef.valᶜ := by
    intro x hx
    exact mem_compl.mpr (mem_sdiff.mp hx).2
  have hLe : (C.val \ CRef.val).card ≤ CRef.valᶜ.card := card_le_card hSubCompl
  rw [hCardEq, card_compl, Fintype.card_fin, CRef.property] at hLe
  omega

theorem incidenceShellSum_bidiagonal_step {F : Type*} [Field F] {d : ℕ}
    (v : Matrix (Fin (2 * d + 3)) (Fin (d + 3)) F)
    {y : Row (2 * d + 3) (d + 2) → F} (hy : (chowdhury v 0)ᵀ.mulVec y = 0)
    (CRef : Row (2 * d + 3) (d + 2)) {r : ℕ} (hr : r ≤ d + 1) :
    ((d + 2 - r : ℕ) : F) * incidenceShellSum y CRef r +
      ((r + 1 : ℕ) : F) * incidenceShellSum y CRef (r + 1) = 0 := by
  let shellFaces : Finset (Finset (Fin (2 * d + 3))) :=
    ((univ : Finset (Fin (2 * d + 3))).powersetCard (d + 1)).filter
      (fun S => (S \ CRef.val).card = r)
  have hZeroSum :
      ∑ S ∈ shellFaces, ∑ C ∈ univ.filter (fun C : Row (2 * d + 3) (d + 2) => S ⊆ C.val), y C =
        0 := by
    refine sum_eq_zero fun S hSMem => ?_
    have hSCard : S.card + 1 = d + 2 := by
      have hPow := (mem_filter.mp hSMem).1
      rw [(mem_powersetCard.mp hPow).2]
    rw [← chowdhury_zeroExcess_mulVec_apply v y S hSCard, hy]
    rfl
  have hSwap :
      (∑ S ∈ shellFaces, ∑ C ∈ univ.filter (fun C : Row (2 * d + 3) (d + 2) => S ⊆ C.val), y C) =
        ∑ C : Row (2 * d + 3) (d + 2),
          (((shellFaces.filter (fun S => S ⊆ C.val)).card : ℕ) : F) * y C := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hSwap] at hZeroSum
  have hCountEach : ∀ C : Row (2 * d + 3) (d + 2),
      (shellFaces.filter (fun S => S ⊆ C.val)).card =
        (if (C.val \ CRef.val).card = r then d + 2 - r else 0) +
          (if (C.val \ CRef.val).card = r + 1 then r + 1 else 0) := by
    intro C
    have hBij :
        (shellFaces.filter (fun S => S ⊆ C.val)).card =
          (C.val.filter (fun x => ((C.val.erase x) \ CRef.val).card = r)).card := by
      symm
      refine Finset.card_bij (fun x _ => C.val.erase x) ?_ ?_ ?_
      · intro x hx
        rcases mem_filter.mp hx with ⟨hxC, hxCard⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hxCard⟩,
          erase_subset x C.val⟩
        rw [card_erase_of_mem hxC, C.property]
        omega
      · intro xLeft hxLeft xRight hxRight hEq
        have hxLeftC : xLeft ∈ C.val := (mem_filter.mp hxLeft).1
        have hxRightC : xRight ∈ C.val := (mem_filter.mp hxRight).1
        by_contra hNe
        have hIn : xLeft ∈ C.val.erase xRight := mem_erase.mpr ⟨hNe, hxLeftC⟩
        rw [← hEq] at hIn
        exact (mem_erase.mp hIn).1 rfl
      · intro S hSMem
        rcases mem_filter.mp hSMem with ⟨hSShell, hSSub⟩
        rcases mem_filter.mp hSShell with ⟨hSPow, hSDiff⟩
        have hSCard : S.card = d + 1 := (mem_powersetCard.mp hSPow).2
        have hDiffOne : (C.val \ S).card = 1 := by
          rw [card_sdiff_of_subset hSSub, C.property, hSCard]
          omega
        obtain ⟨x, hxEq⟩ := card_eq_one.mp hDiffOne
        have hxMemDiff : x ∈ C.val \ S := by rw [hxEq]; exact mem_singleton_self x
        have hxC : x ∈ C.val := (mem_sdiff.mp hxMemDiff).1
        have hEraseEq : C.val.erase x = S := by
          ext z
          simp only [mem_erase]
          constructor
          · rintro ⟨hzNe, hzC⟩
            by_contra hzNotS
            have hzInDiff : z ∈ C.val \ S := mem_sdiff.mpr ⟨hzC, hzNotS⟩
            rw [hxEq, mem_singleton] at hzInDiff
            exact hzNe hzInDiff
          · intro hzS
            refine ⟨?_, hSSub hzS⟩
            rintro rfl
            exact (mem_sdiff.mp hxMemDiff).2 hzS
        refine ⟨x, mem_filter.mpr ⟨hxC, ?_⟩, hEraseEq⟩
        rw [hEraseEq, hSDiff]
    rw [hBij]
    have hPart :
        C.val.filter (fun x => ((C.val.erase x) \ CRef.val).card = r) =
          ((C.val ∩ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r)) ∪
            ((C.val \ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r)) := by
      ext x
      simp only [mem_filter, mem_union, mem_inter, mem_sdiff]
      tauto
    have hDisj :
        Disjoint
          ((C.val ∩ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r))
          ((C.val \ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r)) := by
      refine disjoint_left.mpr fun x hxInter hxDiff => ?_
      exact (mem_sdiff.mp (mem_filter.mp hxDiff).1).2 (mem_inter.mp (mem_filter.mp hxInter).1).2
    rw [hPart, card_union_of_disjoint hDisj]
    have hInterEval : ∀ x ∈ C.val ∩ CRef.val,
        ((C.val.erase x) \ CRef.val).card = (C.val \ CRef.val).card := by
      intro x hx
      congr 1
      ext z
      simp only [mem_sdiff, mem_erase]
      have hxRef : x ∈ CRef.val := (mem_inter.mp hx).2
      constructor
      · rintro ⟨⟨_, hzC⟩, hzNotRef⟩
        exact ⟨hzC, hzNotRef⟩
      · rintro ⟨hzC, hzNotRef⟩
        exact ⟨⟨fun hEq => hzNotRef (hEq ▸ hxRef), hzC⟩, hzNotRef⟩
    have hDiffEval : ∀ x ∈ C.val \ CRef.val,
        ((C.val.erase x) \ CRef.val).card = (C.val \ CRef.val).card - 1 := by
      intro x hx
      have hSetEq : (C.val.erase x) \ CRef.val = (C.val \ CRef.val).erase x := by
        ext z
        simp only [mem_sdiff, mem_erase]
        tauto
      rw [hSetEq, card_erase_of_mem hx]
    have hInterCard :
        ((C.val ∩ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r)).card =
          if (C.val \ CRef.val).card = r then d + 2 - r else 0 := by
      have hFilterEq :
          (C.val ∩ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r) =
            if (C.val \ CRef.val).card = r then C.val ∩ CRef.val else ∅ := by
        ext x
        split_ifs with hEq
        · simp only [mem_filter, and_iff_left_iff_imp]
          intro hx
          rw [hInterEval x hx, hEq]
        · simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx
          rw [hInterEval x hx]
          exact hEq
      rw [hFilterEq]
      split_ifs with hEq
      · have hAdd := card_sdiff_add_card_inter C.val CRef.val
        rw [C.property, hEq] at hAdd
        omega
      · exact card_empty
    have hDiffCard :
        ((C.val \ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r)).card =
          if (C.val \ CRef.val).card = r + 1 then r + 1 else 0 := by
      have hFilterEq :
          (C.val \ CRef.val).filter (fun x => ((C.val.erase x) \ CRef.val).card = r) =
            if (C.val \ CRef.val).card = r + 1 then C.val \ CRef.val else ∅ := by
        ext x
        split_ifs with hEq
        · simp only [mem_filter, and_iff_left_iff_imp]
          intro hx
          rw [hDiffEval x hx, hEq]
          omega
        · simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx
          have hPos : 1 ≤ (C.val \ CRef.val).card := card_pos.mpr ⟨x, hx⟩
          rw [hDiffEval x hx]
          omega
      rw [hFilterEq]
      split_ifs with hEq
      · exact hEq
      · exact card_empty
    rw [hInterCard, hDiffCard]
  rw [← hZeroSum]
  unfold incidenceShellSum
  simp_rw [hCountEach, sum_filter]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun C _ => ?_
  push_cast
  split_ifs <;> ring

/-- **Zero-Excess Critical Combinatorial Incidence Invertibility (`b = d + 2`, `m = 2 d + 3`)**:
at `e = 0`, `chowdhury v 0` has trivial left kernel whenever `1, 2, ..., d + 2` are nonzero in `F`. -/
theorem chowdhury_zeroExcess_critical_fullRowRank {F : Type*} [Field F] {d : ℕ}
    (hChar : ∀ t : ℕ, 1 ≤ t → t ≤ d + 2 → (t : F) ≠ 0)
    (v : Matrix (Fin (2 * d + 3)) (Fin (d + 3)) F)
    {y : Row (2 * d + 3) (d + 2) → F} (hy : (chowdhury v 0)ᵀ.mulVec y = 0) :
    y = 0 := by
  funext CRef
  have hShellZero : ∀ s : ℕ, s ≤ d + 2 → incidenceShellSum y CRef (d + 2 - s) = 0 := by
    intro s
    induction s with
    | zero =>
        intro _
        simpa using incidenceShellSum_top_vanish y CRef
    | succ s ih =>
        intro hsLe
        let r : ℕ := d + 1 - s
        have hrLe : r ≤ d + 1 := by omega
        have hSubNext : r + 1 = d + 2 - s := by dsimp [r]; omega
        have hSubCur : d + 2 - (s + 1) = r := by dsimp [r]; omega
        have hStep := incidenceShellSum_bidiagonal_step v hy CRef hrLe
        rw [hSubNext, ih (by omega), mul_zero, add_zero] at hStep
        have hCoeffEq : d + 2 - r = s + 1 := by dsimp [r]; omega
        rw [hCoeffEq] at hStep
        have hCoeffNe : ((s + 1 : ℕ) : F) ≠ 0 := hChar (s + 1) (by omega) hsLe
        rw [hSubCur]
        exact (mul_eq_zero.mp hStep).resolve_left hCoeffNe
  have hAtZero := hShellZero (d + 2) le_rfl
  rw [Nat.sub_self, incidenceShellSum_zero] at hAtZero
  exact hAtZero

/-- **General All-Dual-Degree Chowdhury Full-Row-Rank Reduction (`b ≥ d + 2`)**: for every GRS dual
degree `d ≥ 0`, every projective dimension `b ≥ d + 2`, every excess `e ≥ 0` (`m = b + e + 1 + d`,
equivalently `2 b + e ≥ m + 1`), and every field `F` in which `1, 2, ..., d + 2` are nonzero
(characteristic `0` or positive characteristic `p ≥ d + 3`), Chowdhury's lifted arc matrix
`chowdhury v e` has full row rank on **every** `m`-arc `v`.
(In positive characteristic `p > 0` with `e ≥ 1`, Xiang Fan, *arXiv:2610.03740v2*, Theorem 4.4
establishes the broader bound `(e + 1)(p - 2) ≥ d + 1` together with `b ≥ d + 2`; the zero-excess
functorial reduction here additionally covers characteristic `0`.) -/
theorem chowdhury_general_fullRowRank_of_ge_dualDegree_add_two {F : Type*} [Field F]
    {m b e d : ℕ} (hm : m = b + e + 1 + d) (hb : d + 2 ≤ b)
    (hChar : ∀ t : ℕ, 1 ≤ t → t ≤ d + 2 → (t : F) ≠ 0)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    have hZeroExcessAtB :
        ∀ (wArc : Matrix (Fin (b + 0 + 1 + d)) (Fin (b + 1)) F),
          IsArc wArc → ∀ z : Row (b + 0 + 1 + d) b → F,
            (chowdhury wArc 0)ᵀ.mulVec z = 0 → z = 0 := by
      refine chowdhury_fullRowRank_mono_dim (bSub := d + 2) (by omega) hb ?_ rfl
      have hmCrit : (d + 2) + 0 + 1 + d = 2 * d + 3 := by omega
      rw [hmCrit]
      intro wCrit _ z hz
      exact chowdhury_zeroExcess_critical_fullRowRank hChar wCrit hz
    exact chowdhury_fullRowRank_mono_excess (by omega : 1 ≤ b) (Nat.zero_le e)
      hZeroExcessAtB hm hv hy
  · rintro rfl
    simp

/-- **Higher-Dimensional Dual-Degree-Two Full Row Rank (`d = 2`, `b ≥ 4`, `m = b + e + 3`)**:
over every field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, Chowdhury's matrix `chowdhury v e` has
full row rank on every `(b + e + 3)`-arc in `PG(b, F)` for all `b ≥ 4` and `e ≥ 0` (covering
characteristic `0` as well as positive characteristics `p ≥ 5` at `(b = 4, e = 1, m = 8)` and all
`e = 1, k ≥ 5, m = k + 3`). -/
theorem chowdhury_higherDim_dualDegreeTwo_fullRowRank {F : Type*} [Field F]
    (hTwo : (2 : F) ≠ 0) (hThree : (3 : F) ≠ 0)
    {m b e : ℕ} (hm : m = b + e + 3) (hb : 4 ≤ b)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔ y = 0 := by
  refine chowdhury_general_fullRowRank_of_ge_dualDegree_add_two (d := 2) (by omega) (by omega)
    ?_ hv y
  intro t htLo htHi
  interval_cases t
  · norm_num
  · exact hTwo
  · exact hThree
  · have hFour : ((4 : ℕ) : F) = (2 : F) * (2 : F) := by norm_num
    rw [hFour]
    exact mul_ne_zero hTwo hTwo

/-- **Higher-Dimensional Dual-Degree-Three Full Row Rank (`d = 3`, `b ≥ 5`, `m = b + e + 4`)**:
over every field `F` with `(2 : F) ≠ 0`, `(3 : F) ≠ 0`, and `(5 : F) ≠ 0`, Chowdhury's matrix
`chowdhury v e` has full row rank on every `(b + e + 4)`-arc in `PG(b, F)` for all `b ≥ 5` and
`e ≥ 0` (covering characteristic `0` and characteristics `p ≥ 7` even at `e = 0`; note that at
`(b = 5, e = 2, m = 11)` in positive characteristic `p = 5`, full row rank was already established
by Xiang Fan, *arXiv:2610.03740v2*, Theorem 4.4 since `(2 + 1)(5 - 2) = 9 ≥ 4`). -/
theorem chowdhury_higherDim_dualDegreeThree_fullRowRank {F : Type*} [Field F]
    (hTwo : (2 : F) ≠ 0) (hThree : (3 : F) ≠ 0) (hFive : (5 : F) ≠ 0)
    {m b e : ℕ} (hm : m = b + e + 4) (hb : 5 ≤ b)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔ y = 0 := by
  refine chowdhury_general_fullRowRank_of_ge_dualDegree_add_two (d := 3) (by omega) (by omega)
    ?_ hv y
  intro t htLo htHi
  interval_cases t
  · norm_num
  · exact hTwo
  · exact hThree
  · have hFour : ((4 : ℕ) : F) = (2 : F) * (2 : F) := by norm_num
    rw [hFour]
    exact mul_ne_zero hTwo hTwo
  · exact hFive

end ZeroExcessIncidenceAndGeneralRigidity

section UniversalGaleComplementKernel

/-- Number of inversion pairs `(x, y) ∈ A × B` with `y < x`. -/
def galeInversionCount {n : ℕ} (A B : Finset (Fin n)) : ℕ :=
  ((A ×ˢ B).filter fun p => p.2 < p.1).card

/-- Grassmann–Gale complement sign `(-1)^{#{ (x, y) ∈ A × B | y < x }}`. -/
def galeComplementSign (F : Type*) [Ring F] {n : ℕ} (A B : Finset (Fin n)) : F :=
  (-1 : F) ^ galeInversionCount A B

/-- `(b + 1) × (b + 1)` minor of `v` on the complement `Cᶜ` of a `b`-row `C` of `Fin (2 * b + 1)`. -/
noncomputable def galeComplementDet {F : Type*} [CommRing F] {b : ℕ}
    (v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F) (C : Row (2 * b + 1) b) : F :=
  (v.submatrix
    (C.valᶜ.orderEmbOfFin
      (show C.valᶜ.card = b + 1 by rw [card_compl, Fintype.card_fin, C.property]; omega)) id).det

/-- **Universal Gale–Plücker Complement-Determinant Row Vector** at `(b, e = 1, m = 2 b + 1)`. -/
noncomputable def galeComplementKernelVec {F : Type*} [CommRing F] {b : ℕ}
    (v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F) (C : Row (2 * b + 1) b) : F :=
  galeComplementSign F C.val C.valᶜ * galeComplementDet v C

theorem galeComplementKernelVec_ne_zero_of_isArc {F : Type*} [Field F] {b : ℕ}
    {v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F} (hv : IsArc v)
    (C : Row (2 * b + 1) b) :
    galeComplementKernelVec v C ≠ 0 := by
  unfold galeComplementKernelVec galeComplementSign galeComplementDet
  have hSignNe : (-1 : F) ^ galeInversionCount C.val C.valᶜ ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  let emb : Fin (b + 1) ↪ Fin (2 * b + 1) :=
    (C.valᶜ.orderEmbOfFin
      (show C.valᶜ.card = b + 1 by rw [card_compl, Fintype.card_fin, C.property]; omega)).toEmbedding
  exact mul_ne_zero hSignNe (hv.2 emb)

theorem card_filter_lt_orderEmbOfFin {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (i : Fin k) :
    (s.filter (fun x => x < s.orderEmbOfFin hs i)).card = (i : ℕ) := by
  let emb := s.orderEmbOfFin hs
  have hFilterEq :
      s.filter (fun x => x < emb i) =
        (univ.filter (fun j : Fin k => j < i)).map emb.toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hxs, hxLt⟩
      have hxRange : x ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hxs
      obtain ⟨j, rfl⟩ := hxRange
      exact ⟨j, emb.lt_iff_lt.mp hxLt, rfl⟩
    · rintro ⟨j, hjLt, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s hs j, emb.lt_iff_lt.mpr hjLt⟩
  rw [hFilterEq, card_map, ← Finset.card_range (i : ℕ)]
  refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (mem_filter.mp hj).2
  · intro jLeft _ jRight _ hEq
    exact Fin.ext hEq
  · intro m hm
    have hmLt : m < (i : ℕ) := mem_range.mp hm
    exact ⟨⟨m, lt_trans hmLt i.isLt⟩, mem_filter.mpr ⟨mem_univ _, hmLt⟩, rfl⟩

theorem galeComplement_parity_const (F : Type*) [CommRing F] {n : ℕ}
    (S W : Finset (Fin n)) {u a : Fin n}
    (huNotW : u ∉ W) (haW : a ∈ W) (haNotS : a ∉ S) :
    galeComplementSign F (insert a S) (insert u (W.erase a)) *
      insertSign F S a *
      (-1 : F) ^ (((W.erase a).filter (fun x => x < u)).card) *
      (-1 : F) ^ ((W.filter (fun x => x < a)).card) =
    (-1 : F) ^ (galeInversionCount S W + S.card +
      (S.filter (fun x => u < x)).card + (W.filter (fun x => x < u)).card + 1) := by
  have hau : a ≠ u := fun hEq => huNotW (hEq ▸ haW)
  have huNotWErase : u ∉ W.erase a := fun hMem => huNotW (erase_subset a W hMem)
  unfold galeComplementSign insertSign
  simp only [← pow_add]
  have hInvSplit :
      galeInversionCount (insert a S) (insert u (W.erase a)) =
        (if u < a then 1 else 0) +
          ((W.erase a).filter (fun x => x < a)).card +
          (S.filter (fun x => u < x)).card +
          galeInversionCount S (W.erase a) := by
    unfold galeInversionCount
    have hInsProd :
        insert a S ×ˢ insert u (W.erase a) =
          ({a} ×ˢ insert u (W.erase a)) ∪ (S ×ˢ insert u (W.erase a)) := by
      ext p
      simp only [mem_product, mem_insert, mem_union, mem_singleton]
      tauto
    rw [hInsProd, filter_union, card_union_of_disjoint]
    · have hLeft :
          (({a} ×ˢ insert u (W.erase a)).filter fun p => p.2 < p.1).card =
            (if u < a then 1 else 0) + ((W.erase a).filter (fun x => x < a)).card := by
        have hBij :
            (({a} ×ˢ insert u (W.erase a)).filter fun p => p.2 < p.1).card =
              ((insert u (W.erase a)).filter (fun x => x < a)).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            rcases mem_filter.mp hp with ⟨hpProd, hpLt⟩
            rcases mem_product.mp hpProd with ⟨hpOne, hpTwo⟩
            rw [mem_singleton.mp hpOne] at hpLt
            exact mem_filter.mpr ⟨hpTwo, hpLt⟩
          · intro pLeft hpLeft pRight hpRight hEq
            have hOneL := mem_singleton.mp (mem_product.mp (mem_filter.mp hpLeft).1).1
            have hOneR := mem_singleton.mp (mem_product.mp (mem_filter.mp hpRight).1).1
            exact Prod.ext (hOneL.trans hOneR.symm) hEq
          · intro y hy
            rcases mem_filter.mp hy with ⟨hyMem, hyLt⟩
            exact ⟨(a, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self a, hyMem⟩, hyLt⟩, rfl⟩
        rw [hBij, filter_insert]
        split_ifs with hLt
        · rw [card_insert_of_notMem (fun hMem => huNotWErase (mem_filter.mp hMem).1)]
          omega
        · simp
      have hRight :
          ((S ×ˢ insert u (W.erase a)).filter fun p => p.2 < p.1).card =
            (S.filter (fun x => u < x)).card +
              ((S ×ˢ W.erase a).filter fun p => p.2 < p.1).card := by
        have hProdIns :
            S ×ˢ insert u (W.erase a) = (S ×ˢ {u}) ∪ (S ×ˢ W.erase a) := by
          ext p
          simp only [mem_product, mem_insert, mem_union, mem_singleton]
          tauto
        rw [hProdIns, filter_union, card_union_of_disjoint]
        · congr 1
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            rcases mem_filter.mp hp with ⟨hpProd, hpLt⟩
            rcases mem_product.mp hpProd with ⟨hpS, hpU⟩
            rw [mem_singleton.mp hpU] at hpLt
            exact mem_filter.mpr ⟨hpS, hpLt⟩
          · intro pLeft hpLeft pRight hpRight hEq
            have hTwoL := mem_singleton.mp (mem_product.mp (mem_filter.mp hpLeft).1).2
            have hTwoR := mem_singleton.mp (mem_product.mp (mem_filter.mp hpRight).1).2
            exact Prod.ext hEq (hTwoL.trans hTwoR.symm)
          · intro x hx
            rcases mem_filter.mp hx with ⟨hxS, hxLt⟩
            exact ⟨(x, u), mem_filter.mpr ⟨mem_product.mpr ⟨hxS, mem_singleton_self u⟩, hxLt⟩, rfl⟩
        · refine disjoint_left.mpr fun p hpL hpR => ?_
          have hEqU := mem_singleton.mp (mem_product.mp (mem_filter.mp hpL).1).2
          exact huNotWErase (hEqU ▸ (mem_product.mp (mem_filter.mp hpR).1).2)
      rw [hLeft, hRight]
      omega
    · refine disjoint_left.mpr fun p hpL hpR => ?_
      have hEqA := mem_singleton.mp (mem_product.mp (mem_filter.mp hpL).1).1
      exact haNotS (hEqA ▸ (mem_product.mp (mem_filter.mp hpR).1).1)
  have hWEraseLtA :
      ((W.erase a).filter (fun x => x < a)) = W.filter (fun x => x < a) := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hyW⟩, hyLt⟩ => ⟨hyW, hyLt⟩, fun ⟨hyW, hyLt⟩ => ⟨⟨ne_of_lt hyLt, hyW⟩, hyLt⟩⟩
  have hSWDecomp :
      galeInversionCount S W =
        galeInversionCount S (W.erase a) + (S.filter (fun x => a < x)).card := by
    unfold galeInversionCount
    have hWIns : W = insert a (W.erase a) := (insert_erase haW).symm
    conv_lhs => rw [hWIns]
    have hProdIns :
        S ×ˢ insert a (W.erase a) = (S ×ˢ W.erase a) ∪ (S ×ˢ {a}) := by
      ext p
      simp only [mem_product, mem_insert, mem_union, mem_singleton]
      tauto
    rw [hProdIns, filter_union, card_union_of_disjoint]
    · congr 1
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpProd, hpLt⟩
        rcases mem_product.mp hpProd with ⟨hpS, hpA⟩
        rw [mem_singleton.mp hpA] at hpLt
        exact mem_filter.mpr ⟨hpS, hpLt⟩
      · intro pLeft hpLeft pRight hpRight hEq
        have hTwoL := mem_singleton.mp (mem_product.mp (mem_filter.mp hpLeft).1).2
        have hTwoR := mem_singleton.mp (mem_product.mp (mem_filter.mp hpRight).1).2
        exact Prod.ext hEq (hTwoL.trans hTwoR.symm)
      · intro x hx
        rcases mem_filter.mp hx with ⟨hxS, hxLt⟩
        exact ⟨(x, a), mem_filter.mpr ⟨mem_product.mpr ⟨hxS, mem_singleton_self a⟩, hxLt⟩, rfl⟩
    · refine disjoint_left.mpr fun p hpL hpR => ?_
      have hEqA := mem_singleton.mp (mem_product.mp (mem_filter.mp hpR).1).2
      exact (mem_erase.mp (mem_product.mp (mem_filter.mp hpL).1).2).1 hEqA
  have hSPart :
      S.card = (S.filter (fun x => a < x)).card + (S.filter (fun x => x < a)).card := by
    have hEq :
        S = (S.filter (fun x => a < x)) ∪ (S.filter (fun x => x < a)) := by
      ext x
      simp only [mem_union, mem_filter]
      constructor
      · intro hxS
        rcases lt_trichotomy a x with hLt | rfl | hGt
        · exact Or.inl ⟨hxS, hLt⟩
        · exact absurd hxS haNotS
        · exact Or.inr ⟨hxS, hGt⟩
      · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
    have hDisj :
        Disjoint (S.filter (fun x => a < x)) (S.filter (fun x => x < a)) :=
      disjoint_left.mpr fun x hxL hxR =>
        lt_asymm (mem_filter.mp hxL).2 (mem_filter.mp hxR).2
    conv_lhs => rw [hEq]
    exact card_union_of_disjoint hDisj
  have hWUDecomp :
      (W.filter (fun x => x < u)).card =
        ((W.erase a).filter (fun x => x < u)).card + (if a < u then 1 else 0) := by
    have hWIns : W = insert a (W.erase a) := (insert_erase haW).symm
    conv_lhs => rw [hWIns, filter_insert]
    split_ifs with hLt
    · rw [card_insert_of_notMem (fun hMem => (mem_erase.mp (mem_filter.mp hMem).1).1 rfl)]
    · simp
  have hOrderOne : (if u < a then 1 else 0) + (if a < u then 1 else 0) = 1 := by
    rcases lt_trichotomy u a with hLt | hEq | hGt
    · have hNot : ¬ a < u := not_lt_of_gt hLt
      simp [hLt, hNot]
    · exact absurd hEq.symm hau
    · have hNot : ¬ u < a := not_lt_of_gt hGt
      simp [hGt, hNot]
  rw [hInvSplit, hWEraseLtA]
  let lhsExp : ℕ :=
    (if u < a then 1 else 0) + (W.filter (fun x => x < a)).card +
      (S.filter (fun x => u < x)).card + galeInversionCount S (W.erase a) +
      (S.filter (fun x => x < a)).card + ((W.erase a).filter (fun x => x < u)).card +
      (W.filter (fun x => x < a)).card
  let rhsExp : ℕ :=
    galeInversionCount S W + S.card +
      (S.filter (fun x => u < x)).card + (W.filter (fun x => x < u)).card + 1
  change (-1 : F) ^ lhsExp = (-1 : F) ^ rhsExp
  let kPair : ℕ :=
    (W.filter (fun x => x < a)).card + (if u < a then 1 else 0)
  let mPair : ℕ := (S.filter (fun x => a < x)).card + 1
  have hEvenBridge : lhsExp + 2 * mPair = rhsExp + 2 * kPair := by
    dsimp [lhsExp, rhsExp, kPair, mPair]
    linarith [hSWDecomp, hSPart, hWUDecomp, hOrderOne]
  calc
    (-1 : F) ^ lhsExp = (-1 : F) ^ lhsExp * ((-1 : F) ^ 2) ^ mPair := by norm_num
    _ = (-1 : F) ^ (lhsExp + 2 * mPair) := by rw [← pow_mul, ← pow_add]
    _ = (-1 : F) ^ (rhsExp + 2 * kPair) := by rw [hEvenBridge]
    _ = (-1 : F) ^ rhsExp * ((-1 : F) ^ 2) ^ kPair := by rw [pow_add, pow_mul]
    _ = (-1 : F) ^ rhsExp := by norm_num

/-- **Universal Gale–Plücker Complement-Determinant Left-Kernel Theorem**: over **every** field `F`
(without any characteristic or `IsArc` hypothesis), the signed complement minor vector
`galeComplementKernelVec v` lies identically in the left kernel of `chowdhury v 1` at
`m = 2 b + 1` (`1 ≤ b`). -/
theorem galeComplementKernelVec_in_leftKernel {F : Type*} [Field F] {b : ℕ} (hb : 1 ≤ b)
    (v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F) :
    (chowdhury v 1)ᵀ.mulVec (galeComplementKernelVec v) = 0 := by
  funext col
  rcases col with ⟨⟨U, S⟩, hU, hS, hDisj⟩
  dsimp only at hU hS hDisj
  obtain ⟨u, rfl⟩ := card_eq_one.mp hU
  have huNotS : u ∉ S := disjoint_singleton_left.mp hDisj
  let W : Finset (Fin (2 * b + 1)) := (insert u S)ᶜ
  have hW : W.card = b + 1 := by
    dsimp [W]
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem huNotS]
    omega
  have huNotW : u ∉ W := by
    dsimp [W]
    simp
  let eW : Fin (b + 1) ↪o Fin (2 * b + 1) := W.orderEmbOfFin hW
  let MW : Matrix (Fin (b + 1)) (Fin (b + 1)) F := v.submatrix eW id
  let rowAt : Fin (b + 1) → Row (2 * b + 1) b := fun r =>
    ⟨insert (eW r) S, by
      have haNotS : eW r ∉ S := by
        have haW : eW r ∈ W := Finset.orderEmbOfFin_mem W hW r
        exact fun hInS => (mem_compl.mp haW) (mem_insert_of_mem hInS)
      rw [card_insert_of_notMem haNotS, hS]⟩
  have hSumEq :
      ((chowdhury v 1)ᵀ.mulVec (galeComplementKernelVec v)) ⟨({u}, S), hU, hS, hDisj⟩ =
        ∑ r : Fin (b + 1), minor v (rowAt r) u * galeComplementKernelVec v (rowAt r) := by
    simp only [mulVec, dotProduct, transpose_apply, chowdhury, prod_singleton]
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    symm
    refine Finset.sum_bij (fun r _ => rowAt r) ?_ ?_ ?_ ?_
    · intro r _
      have haW : eW r ∈ W := Finset.orderEmbOfFin_mem W hW r
      have haNotIns : eW r ∉ insert u S := mem_compl.mp haW
      have hau : u ≠ eW r := fun hEq => haNotIns (hEq.symm ▸ mem_insert_self u S)
      refine mem_filter.mpr ⟨mem_univ _, subset_insert _ S, ?_⟩
      rw [disjoint_singleton_right]
      simp [rowAt, hau, huNotS]
    · intro rLeft _ rRight _ hEq
      have hSetEq : insert (eW rLeft) S = insert (eW rRight) S := congrArg Subtype.val hEq
      have haLeftNotS : eW rLeft ∉ S := by
        have haW := Finset.orderEmbOfFin_mem W hW rLeft
        exact fun hInS => (mem_compl.mp haW) (mem_insert_of_mem hInS)
      have hIn : eW rLeft ∈ insert (eW rRight) S := by
        rw [← hSetEq]; exact mem_insert_self _ S
      rcases mem_insert.mp hIn with hSame | hInS
      · exact eW.injective hSame
      · exact absurd hInS haLeftNotS
    · intro C hCMem
      rcases mem_filter.mp hCMem with ⟨_, hSC, hDisjCU⟩
      have huNotC : u ∉ C.val := disjoint_singleton_right.mp hDisjCU
      have hDiffOne : (C.val \ S).card = 1 := by
        rw [card_sdiff_of_subset hSC, C.property]
        omega
      obtain ⟨a, haEq⟩ := card_eq_one.mp hDiffOne
      have haDiff : a ∈ C.val \ S := by rw [haEq]; exact mem_singleton_self a
      have haC : a ∈ C.val := (mem_sdiff.mp haDiff).1
      have haNotS : a ∉ S := (mem_sdiff.mp haDiff).2
      have haW : a ∈ W := by
        dsimp [W]
        rw [mem_compl, mem_insert, not_or]
        exact ⟨fun hEq => huNotC (hEq ▸ haC), haNotS⟩
      have haRange : a ∈ Set.range eW := by
        rw [Finset.range_orderEmbOfFin]
        exact haW
      obtain ⟨r, hrEq⟩ := haRange
      refine ⟨r, mem_univ r, ?_⟩
      apply Subtype.ext
      dsimp [rowAt]
      rw [hrEq]
      ext z
      simp only [mem_insert]
      constructor
      · rintro (rfl | hzS)
        · exact haC
        · exact hSC hzS
      · intro hzC
        by_cases hzS : z ∈ S
        · exact Or.inr hzS
        · have hzInDiff : z ∈ C.val \ S := mem_sdiff.mpr ⟨hzC, hzS⟩
          rw [haEq, mem_singleton] at hzInDiff
          exact Or.inl hzInDiff
    · intro r _
      rfl
  change ((chowdhury v 1)ᵀ.mulVec (galeComplementKernelVec v)) ⟨({u}, S), hU, hS, hDisj⟩ = 0
  rw [hSumEq]
  let constSign : F :=
    (-1 : F) ^ (galeInversionCount S W + S.card +
      (S.filter (fun x => u < x)).card + (W.filter (fun x => x < u)).card + 1)
  have hTermEq : ∀ r : Fin (b + 1),
      minor v (rowAt r) u * galeComplementKernelVec v (rowAt r) =
        constSign * ((MW.updateRow r (v u)).det * quotientBracket v hS (v u) (MW r)) := by
    intro r
    let a : Fin (2 * b + 1) := eW r
    have haW : a ∈ W := Finset.orderEmbOfFin_mem W hW r
    have haNotIns : a ∉ insert u S := mem_compl.mp haW
    have haNotS : a ∉ S := fun hInS => haNotIns (mem_insert_of_mem hInS)
    have hau : a ≠ u := fun hEq => haNotIns (hEq ▸ mem_insert_self u S)
    have huNotWErase : u ∉ W.erase a := fun hMem => huNotW (erase_subset a W hMem)
    have hMinor :
        minor v (rowAt r) u = insertSign F S a * quotientBracket v hS (v u) (MW r) :=
      minor_insert_eq_insertSign_mul_quotientBracket v hS haNotS u
    have hComplSetEq : (rowAt r).valᶜ = insert u (W.erase a) := by
      ext z
      dsimp [rowAt, W, a]
      simp only [mem_compl, mem_insert, mem_erase, not_or]
      constructor
      · rintro ⟨hzNeA, hzNotS⟩
        by_cases hzu : z = u
        · exact Or.inl hzu
        · exact Or.inr ⟨hzNeA, hzu, hzNotS⟩
      · rintro (rfl | ⟨hzNeA, _, hzNotS⟩)
        · exact ⟨hau.symm, huNotS⟩
        · exact ⟨hzNeA, hzNotS⟩
    have hWEraseCard : (W.erase a).card = b := by
      rw [card_erase_of_mem haW, hW]
      omega
    have hInsCard : (insert u (W.erase a)).card = b + 1 := by
      rw [card_insert_of_notMem huNotWErase, hWEraseCard]
    have hRowComplCard : (rowAt r).valᶜ.card = b + 1 := by
      rw [hComplSetEq, hInsCard]
    let eCompl : Fin (b + 1) ↪o Fin (2 * b + 1) := (rowAt r).valᶜ.orderEmbOfFin hRowComplCard
    have huInCompl : u ∈ (rowAt r).valᶜ := by
      rw [hComplSetEq]; exact mem_insert_self u _
    have huRange : u ∈ Set.range eCompl := by
      rw [Finset.range_orderEmbOfFin]
      exact huInCompl
    obtain ⟨kU, hkU⟩ := huRange
    have hkUVal : (kU : ℕ) = ((W.erase a).filter (fun x => x < u)).card := by
      have hCardLt := card_filter_lt_orderEmbOfFin (rowAt r).valᶜ hRowComplCard kU
      rw [hkU, hComplSetEq, filter_insert] at hCardLt
      have hNotLt : ¬ u < u := lt_irrefl u
      simp only [hNotLt, ↓reduceIte] at hCardLt
      exact hCardLt.symm
    have hrVal : (r : ℕ) = (W.filter (fun x => x < a)).card :=
      (card_filter_lt_orderEmbOfFin W hW r).symm
    have hTailCompl :
        (fun j : Fin b => eCompl (kU.succAbove j)) = ⇑((W.erase a).orderEmbOfFin hWEraseCard) := by
      apply Finset.orderEmbOfFin_unique hWEraseCard
      · intro j
        have hMem : eCompl (kU.succAbove j) ∈ (rowAt r).valᶜ :=
          Finset.orderEmbOfFin_mem (rowAt r).valᶜ hRowComplCard (kU.succAbove j)
        rw [hComplSetEq] at hMem
        rcases mem_insert.mp hMem with hEqU | hInErase
        · exfalso
          exact Fin.succAbove_ne kU j (eCompl.injective (hEqU.trans hkU.symm))
        · exact hInErase
      · exact eCompl.strictMono.comp kU.succAboveOrderEmb.strictMono
    have hTailW :
        (fun j : Fin b => eW (r.succAbove j)) = ⇑((W.erase a).orderEmbOfFin hWEraseCard) := by
      apply Finset.orderEmbOfFin_unique hWEraseCard
      · intro j
        have hMem := Finset.orderEmbOfFin_mem W hW (r.succAbove j)
        refine mem_erase.mpr ⟨?_, hMem⟩
        intro hEqA
        exact Fin.succAbove_ne r j (eW.injective hEqA)
      · exact eW.strictMono.comp r.succAboveOrderEmb.strictMono
    let MCommon : Matrix (Fin (b + 1)) (Fin (b + 1)) F :=
      v.submatrix (Fin.cons u ((W.erase a).orderEmbOfFin hWEraseCard)) id
    have hDetLeft :
        MCommon.det = (-1 : F) ^ (kU : ℕ) * galeComplementDet v (rowAt r) := by
      have hSubEq :
          MCommon = ((v.submatrix eCompl id).submatrix (Fin.cons kU kU.succAbove) id) := by
        ext i col
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MCommon, hkU]
        · simp only [MCommon, submatrix_apply, id_eq, Fin.cons_succ]
          rw [← congrFun hTailCompl j]
      rw [hSubEq, det_submatrix_cons_succAbove]
      rfl
    have hDetRight :
        MCommon.det = (-1 : F) ^ (r : ℕ) * (MW.updateRow r (v u)).det := by
      have hSubEq :
          MCommon = ((MW.updateRow r (v u)).submatrix (Fin.cons r r.succAbove) id) := by
        ext i col
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MCommon]
        · simp only [MCommon, MW, submatrix_apply, id_eq, Fin.cons_succ, updateRow_ne
            (Fin.succAbove_ne r j)]
          rw [← congrFun hTailW j]
      rw [hSubEq, det_submatrix_cons_succAbove]
    have hComplDetEq :
        galeComplementDet v (rowAt r) =
          (-1 : F) ^ (kU : ℕ) * (-1 : F) ^ (r : ℕ) * (MW.updateRow r (v u)).det := by
      have hEq := hDetLeft.symm.trans hDetRight
      calc
        galeComplementDet v (rowAt r)
          = ((-1 : F) ^ (kU : ℕ) * (-1 : F) ^ (kU : ℕ)) * galeComplementDet v (rowAt r) := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
        _ = (-1 : F) ^ (kU : ℕ) * ((-1 : F) ^ (kU : ℕ) * galeComplementDet v (rowAt r)) := by ring
        _ = (-1 : F) ^ (kU : ℕ) * ((-1 : F) ^ (r : ℕ) * (MW.updateRow r (v u)).det) := by rw [hEq]
        _ = (-1 : F) ^ (kU : ℕ) * (-1 : F) ^ (r : ℕ) * (MW.updateRow r (v u)).det := by ring
    unfold galeComplementKernelVec
    rw [hMinor, hComplSetEq, hComplDetEq, hkUVal, hrVal]
    have hParity := galeComplement_parity_const F S W huNotW haW haNotS
    calc
      (insertSign F S a * quotientBracket v hS (v u) (MW r)) *
          (galeComplementSign F (insert a S) (insert u (W.erase a)) *
            ((-1 : F) ^ ((W.erase a).filter (fun x => x < u)).card *
              (-1 : F) ^ (W.filter (fun x => x < a)).card * (MW.updateRow r (v u)).det))
        = (galeComplementSign F (insert a S) (insert u (W.erase a)) *
            insertSign F S a *
            (-1 : F) ^ ((W.erase a).filter (fun x => x < u)).card *
            (-1 : F) ^ (W.filter (fun x => x < a)).card) *
            ((MW.updateRow r (v u)).det * quotientBracket v hS (v u) (MW r)) := by ring
      _ = constSign * ((MW.updateRow r (v u)).det * quotientBracket v hS (v u) (MW r)) := by
            rw [hParity]
  simp_rw [hTermEq, ← mul_sum]
  let LMap : (Fin (b + 1) → F) →ₗ[F] F := quotientBracketRightLinear v hS (v u)
  have hCramerVec :
      (∑ r : Fin (b + 1), (MWᵀ.cramer (v u) r) • MW r) = MWᵀ.mulVec (MWᵀ.cramer (v u)) := by
    ext col
    simp [Finset.sum_apply, Pi.smul_apply, mulVec, dotProduct, mul_comm]
  have hInnerZero :
      ∑ r : Fin (b + 1), (MW.updateRow r (v u)).det * quotientBracket v hS (v u) (MW r) = 0 := by
    have hAsLinear :
        (∑ r : Fin (b + 1), (MW.updateRow r (v u)).det * quotientBracket v hS (v u) (MW r)) =
          LMap (∑ r : Fin (b + 1), (MWᵀ.cramer (v u) r) • MW r) := by
      rw [map_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, Matrix.cramer_transpose_apply]
      rfl
    rw [hAsLinear, hCramerVec, Matrix.mulVec_cramer, map_smul, smul_eq_mul]
    change MWᵀ.det * quotientBracket v hS (v u) (v u) = 0
    rw [quotientBracket_self, mul_zero]
  rw [hInnerZero, mul_zero]

/-- **Sharpness of the `b ≥ d + 2` Threshold at Excess `e = 1`**: for every dual degree `d ≥ 1`
and every field `F` in which `1, 2, ..., d + 2` are nonzero:
- for every `b ≥ d + 2` (`m = b + 2 + d ≤ 2 b`), `chowdhury v 1` has full row rank on every
  `m`-arc `v`;
- immediately below at `b = d + 1` (`m = 2 b + 1`), `chowdhury v 1` has a nowhere-zero left-kernel
  vector `galeComplementKernelVec v` on every `(2 b + 1)`-arc `v`. -/
theorem chowdhury_excessOne_fullRowRank_threshold_sharp {F : Type*} [Field F] {d : ℕ}
    (hChar : ∀ t : ℕ, 1 ≤ t → t ≤ d + 2 → (t : F) ≠ 0) :
    (∀ {m b : ℕ}, m = b + 2 + d → d + 2 ≤ b →
      ∀ (v : Matrix (Fin m) (Fin (b + 1)) F), IsArc v →
        ∀ y : Row m b → F, (chowdhury v 1)ᵀ.mulVec y = 0 → y = 0) ∧
    (∀ (v : Matrix (Fin (2 * (d + 1) + 1)) (Fin ((d + 1) + 1)) F), IsArc v →
      (chowdhury v 1)ᵀ.mulVec (galeComplementKernelVec v) = 0 ∧
        ∀ C : Row (2 * (d + 1) + 1) (d + 1), galeComplementKernelVec v C ≠ 0) := by
  refine ⟨fun {m b} hm hb v hv y hy => ?_, fun v hv => ?_⟩
  · exact (chowdhury_general_fullRowRank_of_ge_dualDegree_add_two (e := 1) (d := d)
      (by omega) hb hChar hv y).mp hy
  · exact ⟨galeComplementKernelVec_in_leftKernel (by omega) v,
      galeComplementKernelVec_ne_zero_of_isArc hv⟩

end UniversalGaleComplementKernel

section DualDegreeTwoAndThreeReciprocity

/-- **Dual-Degree-Two Skew Plane Reciprocity (`d = 2`, `m = b + e + 3`)**: at dual degree `2`,
the local homogeneous quadratic forms `gLeft` on `insert p T` and `gRight` on `insert q T` along any
`(b - 2)`-face `T` satisfy `insertSign F T p * gLeft (v q) = - (insertSign F T q * gRight (v p))`. -/
theorem dualDegreeTwo_skew_plane_reciprocity {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F)
    {T : Finset (Fin m)} (hT : T.card + 2 = b)
    {p q : Fin m} (hp : p ∉ T) (hq : q ∉ T) (hpq : p ≠ q)
    {gLeft gRight : (Fin (b + 1) → F) → F}
    (hLeft : rescaledWeight v y
      ⟨insert q (insert p T), by
        rw [card_insert_of_notMem (by simp [hq, hpq.symm]), card_insert_of_notMem hp, hT]⟩ =
      (insertSign F (insert p T) q) ^ 3 * gLeft (v q))
    (hRight : rescaledWeight v y
      ⟨insert p (insert q T), by
        rw [card_insert_of_notMem (by simp [hp, hpq]), card_insert_of_notMem hq, hT]⟩ =
      (insertSign F (insert q T) p) ^ 3 * gRight (v p)) :
    insertSign F T p * gLeft (v q) = - (insertSign F T q * gRight (v p)) := by
  have hRec := local_binaryForm_plane_reciprocity (d := 2) v y hT hp hq hpq hLeft hRight
  have hCube : ∀ (A : Finset (Fin m)) (x : Fin m), (insertSign F A x) ^ 3 = insertSign F A x := by
    intro A x
    calc
      (insertSign F A x) ^ 3 = (insertSign F A x) ^ 2 * insertSign F A x := by ring
      _ = insertSign F A x := by rw [insertSign_sq, one_mul]
  rw [hCube T p, hCube T q] at hRec
  have hNegOne : (-1 : F) ^ (2 + 1) = -1 := by norm_num
  rw [hNegOne, neg_one_mul] at hRec
  exact hRec

/-- **Sign-Free Local Cubic-Form Duality at Dual Degree Three (`d = 3`, `m = b + e + 4`)**:
at dual degree `3` (including the characteristic-three zero-slack frontier `H_4^*(6)` at
`k = 6, b = 5, e = 2, m = 11`), fourth powers eliminate every insertion sign `(insertSign F S i)^4 = 1`
over **every** field `F`, so `y ∈ ker((chowdhury v e)ᵀ)` if and only if for every `(b - 1)`-subset
`S`, `rescaledWeight v y (insert i S)` is given directly by a unique homogeneous degree-`3`
quotient binary form `g_S(v_i)` without signs. -/
theorem chowdhury_dualDegreeThree_leftKernel_iff_signFree_cubicForms {F : Type*} [Field F]
    {m b e : ℕ} (hm : m = b + e + 4)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔
      ∀ (S : Finset (Fin m)) (hS : S.card + 1 = b),
        ∃! g : (Fin (b + 1) → F) → F,
          IsQuotientBinaryForm v hS 3 g ∧
            ∀ (i : Fin m) (hi : i ∉ S),
              rescaledWeight v y ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ = g (v i) := by
  have hmThree : m = b + e + 1 + 3 := by omega
  have hFourth : ∀ (S : Finset (Fin m)) (i : Fin m), (insertSign F S i) ^ (3 + 1) = 1 := by
    intro S i
    calc
      (insertSign F S i) ^ (3 + 1) = ((insertSign F S i) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [insertSign_sq]; norm_num
  rw [chowdhury_leftKernel_iff_local_binaryForm hmThree hv y]
  simp_rw [hFourth, one_mul]

/-- **Sign-Free Symmetric Cubic Plane Reciprocity at Dual Degree Three (`d = 3`)**: for any
`(b - 2)`-face `T` and any distinct `p ≠ q` outside `T`, any sign-free local forms `gLeft` on
`insert p T` and `gRight` on `insert q T` representing `rescaledWeight v y` satisfy exact symmetric
reciprocity `gLeft (v q) = gRight (v p)`. -/
theorem dualDegreeThree_symmetric_cubic_reciprocity {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F)
    {T : Finset (Fin m)} (hT : T.card + 2 = b)
    {p q : Fin m} (hp : p ∉ T) (hq : q ∉ T) (hpq : p ≠ q)
    {gLeft gRight : (Fin (b + 1) → F) → F}
    (hLeft : rescaledWeight v y
      ⟨insert q (insert p T), by
        rw [card_insert_of_notMem (by simp [hq, hpq.symm]), card_insert_of_notMem hp, hT]⟩ =
      gLeft (v q))
    (hRight : rescaledWeight v y
      ⟨insert p (insert q T), by
        rw [card_insert_of_notMem (by simp [hp, hpq]), card_insert_of_notMem hq, hT]⟩ =
      gRight (v p)) :
    gLeft (v q) = gRight (v p) := by
  have hRowEq :
      (⟨insert q (insert p T), by
        rw [card_insert_of_notMem (by simp [hq, hpq.symm]), card_insert_of_notMem hp, hT]⟩ : Row m b) =
      ⟨insert p (insert q T), by
        rw [card_insert_of_notMem (by simp [hp, hpq]), card_insert_of_notMem hq, hT]⟩ :=
    Subtype.ext (insert_comm q p T)
  rw [hRowEq] at hLeft
  exact hLeft.symm.trans hRight

end DualDegreeTwoAndThreeReciprocity

end TruthMines.ChowdhuryBinaryFormDuality

import TruthMines.FanSubfieldObstruction.GlynnFanRefutation
import TruthMines.FanSubfieldObstruction.PairCoordinates

/-!
# Height pencils for a lift through one center

For a fixed face, two independent determinant arguments form coordinates on the
quotient plane. The products for distinct argument pairs span its binary
quadratics. In particular the repeated-center column is forced, even though
the Chowdhury matrix only indexes distinct arguments.
-/

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- The full ten-point Glynn configuration, including the point at infinity. -/
def glynnTen (i : Fin 10) : Fin 5 → F9 :=
  if h : i.val < 9 then
    let t := fin9ToF9 ⟨i.val, h⟩
    ![1, t, t^2 + glynnEta * t^6, t^3, t^4]
  else ![0, 0, 0, 0, 1]

/-- Ten prescribed points in the quotient by the first coordinate point. -/
def glynnLift (φ : F9 →+* K) (height : Fin 10 → K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun i => Fin.cons (height i) (fun j => φ (glynnTen i j)))

/-- The finite exclusion tested by the height pencil, for every height and embedding. -/
def GlynnLiftExclusionStatement : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (glynnLift φ h) → ∀ y, InChowdhuryLeftKernel (glynnLift φ h) 2 y →
      ∀ C, C.card = 5 → y C = 0

/-- The scalar moment includes repeated determinant arguments. -/
noncomputable def faceMoment {m r : ℕ} (v : Fin m → Fin (r+2) → K)
    (y : Finset (Fin m) → K) (S : Finset (Fin m)) (a b : Fin m) : K :=
  ∑ i ∈ univ \ S, y (insert i S) * detRow v a (insert i S) * detRow v b (insert i S)

private theorem moment_pair {m r : ℕ} {v : Fin m → Fin (r+2) → K}
    {y : Finset (Fin m) → K} (hy : InChowdhuryLeftKernel v 2 y)
    {S : Finset (Fin m)} (hs : S.card = r) {a b : Fin m}
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) : faceMoment v y S a b = 0 := by
  have hd : Disjoint S {a,b} := by simp [Finset.disjoint_insert_right, ha, hb]
  simpa [faceMoment, Finset.prod_pair hab, mul_assoc] using
    hy S {a,b} hs (Finset.card_pair hab) hd

private theorem face_coordinates {m r : ℕ} {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    {S : Finset (Fin m)} (hs : S.card = r) {a b : Fin m} (ha : a ∉ S) (hb : b ∉ S)
    (hab : a ≠ b) (u : Fin m) :
    ∃ A B : K, (u ≠ b → u ∉ S → A ≠ 0) ∧ (u ≠ a → u ∉ S → B ≠ 0) ∧
      ∀ i ∉ S, detRow v u (insert i S) =
        A * detRow v a (insert i S) + B * detRow v b (insert i S) := by
  let W := fun j : Fin r => v (S.orderEmbOfFin hs j)
  let d := fun x z : Fin m => (Matrix.of (Fin.cons (v x) (Fin.cons (v z) W))).det
  have dn {x z : Fin m} (hx : x ∉ S) (hz : z ∉ S) (hxz : x ≠ z) : d x z ≠ 0 := by
    have hn := detRow_ne_zero_of_isArc hv (u := x) (C := insert z S)
      (by rw [card_insert_of_notMem hz, hs]) (by simp [hxz, hx])
    rw [detRow_insert v x hs hz] at hn
    exact right_ne_zero_of_mul hn
  have hD := dn ha hb hab
  refine ⟨-d b u / d a b, d a u / d a b, fun hu hS => div_ne_zero (neg_ne_zero.mpr
    (dn hb hS hu.symm)) hD, fun hu hS => div_ne_zero (dn ha hS hu.symm) hD, ?_⟩
  intro i hi
  simp only [detRow_insert v _ hs hi]
  have hh := grassmann_det_identity (v a) (v b) W hD (v u) (v i)
  change d a b * d u i = d a u * d b i - d b u * d a i at hh
  change _ * d u i = _ * (_ * d a i) + _ * (_ * d b i)
  field_simp
  linear_combination hh

/-- Any three distinct outside points suffice to recover the repeated-argument equation. -/
theorem repeated_center_moment {m r : ℕ} {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    {y : Finset (Fin m) → K} (hy : InChowdhuryLeftKernel v 2 y)
    {S : Finset (Fin m)} (hs : S.card = r) {a b c : Fin m}
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceMoment v y S a a = 0 := by
  obtain ⟨A,B,hA,_,he⟩ := face_coordinates hv hs ha hb hab c
  have eq : faceMoment v y S a c = A * faceMoment v y S a a + B * faceMoment v y S a b := by
    unfold faceMoment
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [he i (mem_sdiff.mp hi).2]
    ring
  rw [moment_pair hy hs ha hc hac, moment_pair hy hs ha hb hab, mul_zero, add_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (hA hbc.symm hc)

private theorem faceMoment_comm {m r : ℕ} (v : Fin m → Fin (r+2) → K)
    (y : Finset (Fin m) → K) (S : Finset (Fin m)) (a b : Fin m) :
    faceMoment v y S a b = faceMoment v y S b a := by
  apply sum_congr rfl
  intro i _
  ring

private theorem moment_coordinates {m r : ℕ} {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    {S : Finset (Fin m)} (hs : S.card = r) {a b : Fin m} (ha : a ∉ S) (hb : b ∉ S)
    (hab : a ≠ b) (u : Fin m) :
    ∃ A B : K, ∀ (y : Finset (Fin m) → K) (w : Fin m),
      faceMoment v y S w u = A * faceMoment v y S w a + B * faceMoment v y S w b := by
  obtain ⟨A,B,_,_,he⟩ := face_coordinates hv hs ha hb hab u
  refine ⟨A,B,fun y w => ?_⟩
  unfold faceMoment
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [he i (mem_sdiff.mp hi).2]
  ring

/-- On each face exactly the three coefficients of a binary quadratic moment suffice. -/
theorem chowdhury_iff_three_moments {m r : ℕ} {v : Fin m → Fin (r+2) → K}
    (hv : IsArc v) (hm : r+3 ≤ m) (a b : Finset (Fin m) → Fin m)
    (hp : ∀ S, S.card = r → a S ∉ S ∧ b S ∉ S ∧ a S ≠ b S)
    (y : Finset (Fin m) → K) :
    InChowdhuryLeftKernel v 2 y ↔ ∀ S, S.card = r →
      faceMoment v y S (a S) (a S) = 0 ∧ faceMoment v y S (a S) (b S) = 0 ∧
        faceMoment v y S (b S) (b S) = 0 := by
  constructor
  · intro hy S hs
    obtain ⟨ha,hb,hab⟩ := hp S hs
    have hcard : 0 < (univ \ insert (a S) (insert (b S) S)).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hab,ha]), card_insert_of_notMem hb, hs]
      omega
    obtain ⟨c,hc⟩ := card_pos.mp hcard
    have hn := (mem_sdiff.mp hc).2
    have hac : a S ≠ c := fun e => hn (by simp [← e])
    have hbc : b S ≠ c := fun e => hn (by simp [← e])
    have hcs : c ∉ S := fun h => hn (by simp [h])
    exact ⟨repeated_center_moment hv hy hs ha hb hcs hab hac hbc,
      moment_pair hy hs ha hb hab, repeated_center_moment hv hy hs hb ha hcs hab.symm hbc hac⟩
  · intro h S U hs hU _
    obtain ⟨u,w,huw,rfl⟩ := card_eq_two.mp hU
    obtain ⟨ha,hb,hab⟩ := hp S hs
    obtain ⟨A,B,hu⟩ := moment_coordinates hv hs ha hb hab u
    obtain ⟨D,E,hw⟩ := moment_coordinates hv hs ha hb hab w
    obtain ⟨haa,hab',hbb⟩ := h S hs
    have hba := (faceMoment_comm v y S (b S) (a S)).trans hab'
    have hzero : faceMoment v y S u w = 0 := by
      rw [hw y u, faceMoment_comm v y S u (a S), faceMoment_comm v y S u (b S), hu, hu]
      simp [haa,hab',hba,hbb]
    simpa [faceMoment, Finset.prod_pair huw, mul_assoc] using hzero

/-- On rows missing the center the unknown is rescaled by a nonzero base minor squared. -/
noncomputable def puncturedWeight {m r : ℕ} (v : Fin m → Fin (r+2) → K) (a : Fin m)
    (y : Finset (Fin m) → K) (C : Finset (Fin m)) : K :=
  y C * detRow v a C ^ 2

/-- The fixed unsigned boundary and one height-linear equation per face. -/
def InHeightPencil {m r : ℕ} (v : Fin m → Fin (r+2) → K) (a : Fin m)
    (pivot : Finset (Fin m) → Fin m) (x : Finset (Fin m) → K) : Prop :=
  ∀ S : Finset (Fin m), S.card = r → a ∉ S →
    (∑ i ∈ (univ \ S).erase a, x (insert i S)) = 0 ∧
    (∑ i ∈ (univ \ S).erase a, x (insert i S) *
      (detRow v (pivot S) (insert i S) / detRow v a (insert i S))) = 0

/-- Restricting a parent kernel gives a solution of the height pencil. -/
theorem puncturedWeight_mem {m r : ℕ} {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    (hm : r+3 ≤ m) (a : Fin m) {pivot : Finset (Fin m) → Fin m}
    (hp : ∀ S, S.card = r → a ∉ S → pivot S ∉ insert a S)
    {y : Finset (Fin m) → K} (hy : InChowdhuryLeftKernel v 2 y) :
    InHeightPencil v a pivot (puncturedWeight v a y) := by
  intro S hs ha
  have hb := hp S hs ha
  have hba : pivot S ≠ a := fun e => hb (by simp [e])
  have hbs : pivot S ∉ S := fun h => hb (mem_insert_of_mem h)
  have hcard : (univ \ insert a (insert (pivot S) S)).card = m-(r+2) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem (by simp [ha, hba.symm]), card_insert_of_notMem hbs, hs]
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (univ \ insert a (insert (pivot S) S)).card by omega)
  have hn := (mem_sdiff.mp hc).2
  have hrep := repeated_center_moment hv hy hs ha hbs (c := c)
    (fun h => hn (by simp [h])) hba.symm (fun e => hn (by simp [← e]))
    (fun e => hn (by simp [← e]))
  have hmix := moment_pair hy hs ha hbs hba.symm
  have herase (b : Fin m) :
      (∑ i ∈ (univ \ S).erase a, y (insert i S) * detRow v a (insert i S) *
        detRow v b (insert i S)) = faceMoment v y S a b := by
    unfold faceMoment
    apply sum_erase
    simp [detRow_of_mem v (mem_insert_self a S)]
  constructor
  · rw [← hrep, ← herase]
    apply sum_congr rfl
    intro i _
    simp [puncturedWeight, pow_two, mul_assoc]
  · rw [← hmix, ← herase]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hia, hi⟩ := mem_erase.mp hi
    have hiS := (mem_sdiff.mp hi).2
    have hd := detRow_ne_zero_of_isArc hv (u := a) (C := insert i S)
      (by rw [card_insert_of_notMem hiS, hs]) (by simp [hia.symm, ha])
    unfold puncturedWeight
    field_simp

/-- A nonzero parent cannot be supported on rows through a single center. -/
theorem puncturedWeight_detects {m r : ℕ} {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    (hm : r+3 ≤ m) (a : Fin m) {y : Finset (Fin m) → K}
    (hy : InChowdhuryLeftKernel v 2 y)
    (hz : ∀ C : Finset (Fin m), C.card = r+1 → a ∉ C → puncturedWeight v a y C = 0) :
    ∀ C : Finset (Fin m), C.card = r+1 → y C = 0 := by
  have off (C : Finset (Fin m)) (hC : C.card = r+1) (ha : a ∉ C) : y C = 0 :=
    (mul_eq_zero.mp (hz C hC ha)).resolve_right (pow_ne_zero _ (detRow_ne_zero_of_isArc hv hC ha))
  intro C hC
  by_cases ha : a ∈ C
  · let S := C.erase a
    have hs : S.card = r := by simp [S,card_erase_of_mem ha,hC]
    have hcard : 2 ≤ (univ \ C).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hC]
      omega
    obtain ⟨U,hU,hcU⟩ := exists_subset_card_eq hcard
    have hd := (subset_sdiff.mp hU).2
    have h := hy S U hs hcU (hd.symm.mono_left (erase_subset a C))
    have haS : a ∉ S := notMem_erase a C
    rw [sum_eq_single a] at h
    · rw [show insert a S = C from insert_erase ha] at h
      exact (mul_eq_zero.mp h).resolve_right (prod_ne_zero_iff.mpr fun u hu =>
        detRow_ne_zero_of_isArc hv hC (disjoint_left.mp hd hu))
    · intro i hi hia
      rw [off _ (by rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hs])
        (by simp [hia.symm, haS]), zero_mul]
    · simp [haS]
  · exact off C hC ha

/-- Injectivity on the fixed unsigned-boundary space excludes every compatible pair family
recovering a nonzero coordinate, over any field of characteristic three. -/
theorem no_compatible_family_of_height_pencil [CharP K 3] {v : Fin 11 → Fin 6 → K}
    (hv : IsArc v) (a : Fin 11) {pivot : Finset (Fin 11) → Fin 11}
    (hp : ∀ S, S.card = 4 → a ∉ S → pivot S ∉ insert a S)
    (hinj : ∀ x, InHeightPencil v a pivot x →
      ∀ C : Finset (Fin 11), C.card = 5 → a ∉ C → x C = 0) :
    ¬ ∃ g, CompatiblePairData v g ∧ ∃ C U, C.card = 5 ∧ U.card = 2 ∧
      Disjoint C U ∧ recoveredRow v g C U ≠ 0 := by
  intro h
  obtain ⟨y,hy,C,hC,hn⟩ := (nonzero_kernel_iff_compatible_pair_data hv).mpr h
  exact hn (puncturedWeight_detects hv (by decide) a hy
    (hinj _ (puncturedWeight_mem hv (by decide) a hp hy)) C hC)

/-- An isolated row of a pencil has the same row direction in both coefficient
matrices. The displayed factorization is an independently checkable certificate. -/
structure SplitRowCertificate {F : Type*} [Field F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ F) where
  combine : Matrix κ ι F
  rows : Matrix κ κ F
  left : κ → F
  right : κ → F
  left_eq : combine * A = diagonal left * rows
  right_eq : combine * B = diagonal right * rows
  nonzero : ∀ i, left i ≠ 0 ∨ right i ≠ 0
  independent : rows.det ≠ 0

/-- A single base-field certificate excludes every parameter outside the base
field, simultaneously in every extension. -/
theorem SplitRowCertificate.injective_pencil {F : Type*} [Field F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ F}
    (cert : SplitRowCertificate A B) (φ : F →+* K) (t : K) (ht : ∀ s, t ≠ φ s) :
    Function.Injective ((A.map φ + t • B.map φ).mulVec) := by
  classical
  have hn (j : κ) : φ (cert.left j) + t * φ (cert.right j) ≠ 0 := by
    rcases eq_or_ne (cert.right j) 0 with hz | hn
    · simpa [hz] using (map_ne_zero φ).mpr ((cert.nonzero j).resolve_right (not_not.mpr hz))
    · intro he
      apply ht (-cert.left j / cert.right j)
      rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr hn)]
      linear_combination he
  have mapped (M : Matrix ι κ F) (l : κ → F)
      (h : cert.combine * M = diagonal l * cert.rows) :
      cert.combine.map φ * M.map φ = diagonal (φ ∘ l) * cert.rows.map φ := by
    have eq := congrArg (fun N : Matrix κ κ F => N.map φ) h
    simpa [Matrix.map_mul, Matrix.diagonal_map, Function.comp_def] using eq
  have separated : cert.combine.map φ * (A.map φ + t • B.map φ) =
      diagonal (fun j => φ (cert.left j) + t * φ (cert.right j)) * cert.rows.map φ := by
    rw [Matrix.mul_add, Matrix.mul_smul, mapped A _ cert.left_eq, mapped B _ cert.right_eq,
      ← Matrix.smul_mul, ← Matrix.add_mul]
    congr 1
    ext i j
    by_cases he : i = j <;> simp [Matrix.diagonal, he]
  have hdet : (cert.combine.map φ * (A.map φ + t • B.map φ)).det ≠ 0 := by
    have hmap : (cert.rows.map φ).det = φ cert.rows.det := (RingHom.map_det φ cert.rows).symm
    rw [separated, Matrix.det_mul, Matrix.det_diagonal, hmap]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => hn j)
      ((map_ne_zero φ).mpr cert.independent)
  intro x y h
  have hxy := congrArg (cert.combine.map φ).mulVec h
  simp only [Matrix.mulVec_mulVec] at hxy
  have hinv := congrArg ((cert.combine.map φ * (A.map φ + t • B.map φ))⁻¹.mulVec) hxy
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using hinv

end TruthMines.FanSubfieldObstruction

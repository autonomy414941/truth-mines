module

public import TruthMines.Results.FanSubfieldObstruction.GlynnHeightDirections

/-!
# A base-field certificate on an entire Glynn height line

The boundary and mixed determinant equations can be indexed by ordinary
rectangular matrices. The first determinant column is linear in the height,
and its denominator is the fixed nonzero minor at the center.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

private theorem first_column_pencil {n : ℕ} (A B T : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (t : K) (hc : ∀ i, T i 0 = A i 0 + t * B i 0)
    (ht : ∀ (i : Fin (n+1)) (j : Fin n), T i j.succ = A i j.succ) (hb : ∀ (i : Fin (n+1)) (j : Fin n), B i j.succ = A i j.succ) :
    T.det = A.det + t * B.det := by
  rw [Matrix.det_succ_column_zero T, Matrix.det_succ_column_zero A,
    Matrix.det_succ_column_zero B, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hT : T.submatrix i.succAbove Fin.succ = A.submatrix i.succAbove Fin.succ := by
    ext u v; exact ht _ _
  have hB : B.submatrix i.succAbove Fin.succ = A.submatrix i.succAbove Fin.succ := by
    ext u v; exact hb _ _
  simp only [hT, hB, hc]
  ring

private theorem lift_map (φ : F9 →+* K) (a : Fin 10 → F9) :
    (fun i j => φ (glynnLift (RingHom.id F9) a i j)) = glynnLift φ (φ ∘ a) := by
  funext i j
  cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> simp [glynnLift]
  | succ i => cases j using Fin.cases <;> rfl

/-- The second coefficient of the minor pencil has a zero row at the center. -/
def glynnDirection (b : Fin 10 → F9) : Fin 11 → Fin 6 → F9 :=
  Fin.cons 0 (fun i => Fin.cons (b i) (glynn10 i))

/-- Two tests over the base field characterize the arc condition on the entire
nonrational part of a line. For a six-set containing the center the second
determinant is zero. For any other six-set both are ordinary height minors. -/
theorem glynn_arc_on_line_iff (φ : F9 →+* K) (a b : Fin 10 → F9)
    (t : K) (ht : ∀ s, t ≠ φ s) :
    IsArc (glynnLift φ (fun i => φ (a i) + t * φ (b i))) ↔
      ∀ f : Fin 6 → Fin 11, Function.Injective f →
        (Matrix.of (fun i => glynnLift (.id F9) a (f i))).det ≠ 0 ∨
        (Matrix.of (fun i => glynnDirection b (f i))).det ≠ 0 := by
  have separate (u v : F9) : φ u + t * φ v ≠ 0 ↔ u ≠ 0 ∨ v ≠ 0 := by
    by_cases h : v = 0
    · simp [h]
    · constructor
      · exact fun _ => Or.inr h
      intro _ he
      apply ht (-u / v)
      rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr h)]
      linear_combination he
  have pointwise (f : Fin 6 → Fin 11) :
      (Matrix.of (fun i => glynnLift φ (fun j => φ (a j) + t * φ (b j)) (f i))).det ≠ 0 ↔
      (Matrix.of (fun i => glynnLift (.id F9) a (f i))).det ≠ 0 ∨
      (Matrix.of (fun i => glynnDirection b (f i))).det ≠ 0 := by
    rw [← separate, RingHom.map_det, RingHom.map_det]
    apply Iff.of_eq
    congr 2
    apply first_column_pencil
    · intro i
      cases h : f i using Fin.cases <;> simp [glynnLift, glynnDirection,h]
    · intro i j
      cases h : f i using Fin.cases <;> simp [glynnLift,h]
    · intro i j
      cases h : f i using Fin.cases <;> simp [glynnLift,glynnDirection,h]
  exact ⟨fun h f hf => (pointwise f).mp (h f hf),
    fun h f hf => (pointwise f).mpr (h f hf)⟩

private theorem lift_center_minor (φ : F9 →+* K) (h g : Fin 10 → K)
    {C : Finset (Fin 11)} (hc : C.card = 5) :
    detRow (glynnLift φ h) 0 C = detRow (glynnLift φ g) 0 C := by
  simp only [detRow, dite_eq_left hc]
  let M (f : Fin 10 → K) : Matrix (Fin 6) (Fin 6) K := Matrix.of (Fin.cons
    (glynnLift φ f 0) (fun j => glynnLift φ f (C.orderEmbOfFin hc j)))
  change (M h).det = (M g).det
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  apply sum_congr rfl
  intro j _
  cases j using Fin.cases with
  | zero =>
    have hp (z : Fin 11) (k : Fin 5) : glynnLift φ h z k.succ = glynnLift φ g z k.succ := by
      cases z using Fin.cases <;> rfl
    have he : (M h).submatrix Fin.succ Fin.succ = (M g).submatrix Fin.succ Fin.succ := by
      ext i k
      exact hp _ _
    simp only [Fin.succAbove_zero, he]
    rfl
  | succ j => simp [M, glynnLift]

private theorem lift_minor_add (φ : F9 →+* K) (a b : Fin 10 → K) (t : K)
    {C : Finset (Fin 11)} (hc : C.card = 5) (hz : 0 ∉ C) {u : Fin 11} (hu : u ≠ 0) :
    detRow (glynnLift φ (fun i => a i + t * b i)) u C =
      detRow (glynnLift φ a) u C + t * detRow (glynnLift φ b) u C := by
  simp only [detRow, dite_eq_left hc]
  let idx : Fin 6 → Fin 11 := Fin.cons u (C.orderEmbOfFin hc)
  have hidx (i : Fin 6) : idx i ≠ 0 := by
    cases i using Fin.cases with
    | zero => exact hu
    | succ i => exact fun h => hz (h ▸ C.orderEmbOfFin_mem hc i)
  let M (f : Fin 10 → K) : Matrix (Fin 6) (Fin 6) K := Matrix.of (fun i => glynnLift φ f (idx i))
  have he (f : Fin 10 → K) : Matrix.of (Fin.cons (glynnLift φ f u)
      (fun j => glynnLift φ f (C.orderEmbOfFin hc j))) = M f := by
    ext i j; cases i using Fin.cases <;> rfl
  simp only [he]
  apply first_column_pencil
  all_goals
    intro i
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero (hidx i)
    simp [M, ← hj, glynnLift]

/-- The normalized minor is the base-field pencil evaluated at the extension parameter. -/
theorem glynn_slope_on_line (φ : F9 →+* K) (a b : Fin 10 → F9) (t : K)
    {C : Finset (Fin 11)} (hc : C.card = 5) (hz : 0 ∉ C) {u : Fin 11} (hu : u ≠ 0) :
    let H := glynnLift φ (fun i => φ (a i) + t * φ (b i))
    let slope := fun f => detRow (glynnLift (RingHom.id F9) f) u C /
      detRow (glynnLift (RingHom.id F9) f) 0 C
    detRow H u C / detRow H 0 C = φ (slope a) + t * φ (slope b) := by
  dsimp only
  have mapped (f : Fin 10 → F9) (p : Fin 11) :
      φ (detRow (glynnLift (.id F9) f) p C) = detRow (glynnLift φ (φ ∘ f)) p C := by
    rw [← detRow_map, lift_map]
  rw [lift_minor_add φ (fun i => φ (a i)) (fun i => φ (b i)) t hc hz hu, map_div₀, map_div₀]
  simp only [mapped]
  rw [lift_center_minor φ (φ ∘ a) (φ ∘ b) hc,
    lift_center_minor φ (fun i => φ (a i) + t * φ (b i)) (φ ∘ b) hc]
  simp only [Function.comp_def]
  ring

/-- A four-set away from the distinguished center of the lift. -/
abbrev GlynnFace := {S : Finset (Fin 11) // S.card = 4 ∧ 0 ∉ S}

/-- Valid labels adjoining one of the original points to a face. -/
def glynnExtensions (S : GlynnFace) : Finset (Fin 11) := (univ \ S.val).erase 0

private theorem extension_row {S : GlynnFace} {i : Fin 11} (hi : i ∈ glynnExtensions S) :
    (insert i S.val).card = 5 ∧ 0 ∉ insert i S.val := by
  obtain ⟨hne, hmem⟩ := mem_erase.mp hi
  exact ⟨by rw [card_insert_of_notMem (mem_sdiff.mp hmem).2, S.property.1],
    by simp [hne.symm, S.property.2]⟩

/-- The five-set coordinates that survive puncturing at the center. -/
abbrev GlynnRow := {C : Finset (Fin 11) // C.card = 5 ∧ 0 ∉ C}

/-- The unsigned incidence operator on rows and faces away from the center. -/
def glynnIncidence : Matrix GlynnFace GlynnRow F9 := fun S C =>
  ∑ i ∈ glynnExtensions S, if insert i S.val = C.val then 1 else 0

/-- Use a matrix indexed by actual five-sets as a family of weights on all subsets. -/
def glynnColumns {κ : Type*} (N : Matrix GlynnRow κ F9) (C : Finset (Fin 11)) (j : κ) : F9 :=
  if h : C.card = 5 ∧ 0 ∉ C then N ⟨C,h⟩ j else 0

/-- One base-field matrix identity certifies that the columns of N span the
unsigned boundary kernel after every field extension. -/
theorem glynn_incidence_span {κ : Type*} [Fintype κ]
    (N : Matrix GlynnRow κ F9) (E : Matrix κ GlynnRow F9)
    (P : Matrix GlynnRow GlynnFace F9) (he : N * E + P * glynnIncidence = 1)
    (φ : F9 →+* K) (x : Finset (Fin 11) → K)
    (hx : ∀ S : GlynnFace, (∑ i ∈ glynnExtensions S, x (insert i S.val)) = 0) :
    ∃ c : κ → K, ∀ C : Finset (Fin 11), C.card = 5 → 0 ∉ C →
      x C = ∑ j, φ (glynnColumns N C j) * c j := by
  classical
  let z : GlynnRow → K := fun C => x C.val
  have hz : (glynnIncidence.map φ).mulVec z = 0 := by
    funext S
    change (∑ C : GlynnRow, φ (∑ i ∈ glynnExtensions S,
      if insert i S.val = C.val then 1 else 0) * x C.val) = 0
    simp only [map_sum, sum_mul]
    rw [sum_comm, ← hx S]
    refine sum_congr rfl fun i hi => ?_
    let R : GlynnRow := ⟨insert i S.val, extension_row hi⟩
    rw [sum_eq_single R]
    · simp [R]
    · intro C _ hn
      have hne : insert i S.val ≠ C.val := fun h => hn (Subtype.ext h.symm)
      simp [hne]
    · simp
  have mapped := congrArg (fun M : Matrix GlynnRow GlynnRow F9 => M.map φ) he
  have identity : N.map φ * E.map φ + P.map φ * glynnIncidence.map φ = 1 := by
    simpa [Matrix.map_add, Matrix.map_mul, Matrix.map_one] using mapped
  have hv := congrArg (fun M : Matrix GlynnRow GlynnRow K => M.mulVec z) identity
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero,
    add_zero, Matrix.one_mulVec] at hv
  refine ⟨(E.map φ).mulVec z, fun C hC h0 => ?_⟩
  simpa [glynnColumns, hC, h0, z, Matrix.mulVec, dotProduct] using
    congrFun hv.symm (⟨C,hC,h0⟩ : GlynnRow)

/-- The mixed equations on a family of spanning columns of the unsigned boundary kernel. -/
noncomputable def glynnMixedMatrix {κ : Type*} (N : Finset (Fin 11) → κ → F9)
    (pivot : Finset (Fin 11) → Fin 11) (a : Fin 10 → F9) : Matrix GlynnFace κ F9 :=
  fun S j => ∑ i ∈ glynnExtensions S, N (insert i S.val) j *
    (detRow (glynnLift (.id F9) a) (pivot S.val) (insert i S.val) /
     detRow (glynnLift (.id F9) a) 0 (insert i S.val))

/-- A split certificate for the two base-field matrices rules out every parent
kernel on that height line, for any nonrational parameter in any extension. -/
theorem glynn_line_exclusion_of_certificate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : F9 →+* K) (a b : Fin 10 → F9) (t : K) (ht : ∀ s, t ≠ φ s)
    (pivot : Finset (Fin 11) → Fin 11)
    (hp : ∀ S : Finset (Fin 11), S.card = 4 → 0 ∉ S → pivot S ∉ insert 0 S)
    (N : Finset (Fin 11) → κ → F9)
    (span : ∀ x : Finset (Fin 11) → K,
      (∀ S : GlynnFace, (∑ i ∈ glynnExtensions S, x (insert i S.val)) = 0) →
      ∃ c : κ → K, ∀ C : Finset (Fin 11), C.card = 5 → 0 ∉ C →
        x C = ∑ j, φ (N C j) * c j)
    (cert : SplitRowCertificate (glynnMixedMatrix N pivot a) (glynnMixedMatrix N pivot b))
    (hv : IsArc (glynnLift φ (fun i => φ (a i) + t * φ (b i))))
    {y : Finset (Fin 11) → K}
    (hy : InChowdhuryLeftKernel (glynnLift φ (fun i => φ (a i) + t * φ (b i))) 2 y) :
    ∀ C : Finset (Fin 11), C.card = 5 → y C = 0 := by
  classical
  let v := glynnLift φ (fun i => φ (a i) + t * φ (b i))
  let x := puncturedWeight v 0 y
  have hx : InHeightPencil v 0 pivot x := puncturedWeight_mem hv (by decide) 0 hp hy
  obtain ⟨c,hc⟩ := span x fun S => (hx S.val S.property.1 S.property.2).1
  have hzero : ((glynnMixedMatrix N pivot a).map φ + t • (glynnMixedMatrix N pivot b).map φ).mulVec c = 0 := by
    funext S
    have h := (hx S.val S.property.1 S.property.2).2
    change (∑ i ∈ glynnExtensions S, x (insert i S.val) * _) = 0 at h
    let d := fun (f : Fin 10 → F9) (i : Fin 11) =>
      detRow (glynnLift (.id F9) f) (pivot S.val) (insert i S.val) /
      detRow (glynnLift (.id F9) f) 0 (insert i S.val)
    have mixed : (∑ i ∈ glynnExtensions S, (∑ j, φ (N (insert i S.val) j) * c j) *
        (φ (d a i) + t * φ (d b i))) = 0 := by
      rw [← h]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hcard,hoff⟩ := extension_row hi
      have hout := hp S.val S.property.1 S.property.2
      have hn : pivot S.val ≠ 0 := fun e => hout (by simp [e])
      rw [hc _ hcard hoff]
      exact congrArg (_ * ·) (glynn_slope_on_line φ a b t hcard hoff hn).symm
    change (∑ j, (φ (∑ i ∈ glynnExtensions S, N (insert i S.val) j * d a i) +
      t * φ (∑ i ∈ glynnExtensions S, N (insert i S.val) j * d b i)) * c j) = 0
    simp only [map_sum, map_mul, mul_sum, ← sum_add_distrib, sum_mul]
    rw [sum_comm]
    rw [← mixed]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hc0 : c = 0 := cert.injective_pencil φ t ht (hzero.trans (Matrix.mulVec_zero _).symm)
  apply puncturedWeight_detects hv (by decide) 0 hy
  intro C hC h0
  simpa [hc0] using hc C hC h0

/-- A height class gives a genuine arc with a deficient Chowdhury matrix. -/
def DeficientGlynnHeight (φ : F9 →+* K) (h : Fin 10 → K) : Prop :=
  IsArc (glynnLift φ h) ∧ ∃ y, (∃ C : Finset (Fin 11), C.card = 5 ∧ y C ≠ 0) ∧
    InChowdhuryLeftKernel (glynnLift φ h) 2 y

/-- The search descends to projective heights modulo the five coordinate functions. -/
theorem deficientGlynnHeight_normalize (φ : F9 →+* K) (h : Fin 10 → K)
    (scale : K) (hn : scale ≠ 0) (l : Fin 5 → K) :
    DeficientGlynnHeight φ (fun i => scale * h i + ∑ j, l j * φ (glynn10 i j)) ↔
      DeficientGlynnHeight φ h := by
  classical
  let P : Matrix (Fin 6) (Fin 6) K := Matrix.of (Fin.cons (Fin.cons scale l)
    (fun i : Fin 5 => Pi.single i.succ 1))
  let s : Fin 11 → K := Fin.cons scale⁻¹ (fun _ => 1)
  have minor : P.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [P, Matrix.submatrix, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero, minor, Matrix.det_one]
    simpa [P, Pi.single_apply] using hn
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    cases i using Fin.cases <;> simp [s,hn]
  have he : glynnLift φ (fun i => scale * h i + ∑ j, l j * φ (glynn10 i j)) =
      fun i => s i • P.mulVec (glynnLift φ h i) := by
    funext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases <;> simp [s,P,glynnLift, Fin.sum_univ_succ, hn]
    | succ i =>
      cases j using Fin.cases <;> simp [s,P,glynnLift,Matrix.mulVec,dotProduct,
        Pi.single_apply, Fin.sum_univ_succ, ite_mul]
  unfold DeficientGlynnHeight
  rw [he, isArc_transform_iff hP hs, inChowdhuryLeftKernel_transform_iff hP hs]

/-- The first five finite labels form the coordinate frame for the height quotient. -/
def glynnFrameLabel (j : Fin 5) : Fin 10 := ⟨j.val, by omega⟩

private def frame : Matrix (Fin 5) (Fin 5) F9 := fun i => glynn10 (glynnFrameLabel i)

private def frameInverse : Matrix (Fin 5) (Fin 5) F9 := fun i j =>
  fin9ToF9 (![![1,0,0,0,0], ![8,8,5,7,8], ![2,1,0,1,2],
    ![4,3,8,5,4], ![4,6,2,7,5]] i j)

private def frameInverseCode (i j : Nat) : Nat :=
  if hi : i < 5 then
    if hj : j < 5 then
      ((![![1,0,0,0,0], ![8,8,5,7,8], ![2,1,0,1,2],
        ![4,3,8,5,4], ![4,6,2,7,5]] : Fin 5 → Fin 5 → Fin 9) ⟨i, hi⟩ ⟨j, hj⟩).val
    else 0
  else 0

private def checkFrameId : Bool :=
  allBelow (fun i => allBelow (fun j =>
    f9SumAux (fun k => f9Mul (glynn10Code i k) (frameInverseCode k j)) 5 ==
      if i == j then 1 else 0) 5) 5

private theorem checkFrameId_eq : checkFrameId = true := rfl

private theorem frame_identity : frame * frameInverse = 1 := by
  apply Matrix.ext
  intro i j
  change (∑ k : Fin 5, glynn10 (glynnFrameLabel i) k * frameInverse k j) = if i = j then 1 else 0
  have hsum : (∑ k : Fin 5, glynn10 (glynnFrameLabel i) k * frameInverse k j) =
      f9OfNat (f9SumAux (fun k => f9Mul (glynn10Code i.val k) (frameInverseCode k j.val)) 5) := by
    refine f9OfNat_sum_fin _ _ fun k => ?_
    simp only [glynnFrameLabel, frameInverse, frameInverseCode, k.isLt, j.isLt, ↓reduceDIte,
      glynn10_eq_f9OfNat, fin9ToF9_eq_f9OfNat, f9OfNat_mul]
  have hFrameIdI := allBelow_spec checkFrameId_eq i.isLt
  have hchkB := allBelow_spec hFrameIdI j.isLt
  have hchk := beq_iff_eq.mp hchkB
  rw [hsum, hchk]
  by_cases hij : i = j
  · have hv : (i.val == j.val) = true := beq_iff_eq.mpr (congrArg Fin.val hij)
    rw [ite_eq_left hij, ite_eq_left hv, f9OfNat_one]
  · have hv : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [ite_eq_right hij, hv, ite_eq_right (by simp), f9OfNat_zero]

/-- Every deficient lift has a deficient representative with its first five
heights zero and its sixth height one. -/
theorem deficientGlynnHeight_chart (φ : F9 →+* K) {h : Fin 10 → K}
    (hd : DeficientGlynnHeight φ h) :
    ∃ g, (∀ j, g (glynnFrameLabel j) = 0) ∧ g 5 = 1 ∧ DeficientGlynnHeight φ g := by
  let l := (frameInverse.map φ).mulVec (h ∘ glynnFrameLabel)
  let g := fun i => h i - ∑ j, l j * φ (glynn10 i j)
  have hid : frame.map φ * frameInverse.map φ = 1 := by
    simpa [Matrix.map_mul, Matrix.map_one] using congrArg (fun M => Matrix.map M φ) frame_identity
  have hvec : (frame.map φ).mulVec l = h ∘ glynnFrameLabel := by
    simp [l, Matrix.mulVec_mulVec, hid]
  have zeroes (j : Fin 5) : g (glynnFrameLabel j) = 0 := by
    apply sub_eq_zero.mpr
    simpa [frame, Matrix.mulVec, dotProduct, mul_comm] using congrFun hvec.symm j
  have hg : DeficientGlynnHeight φ g := by
    have hh := (deficientGlynnHeight_normalize φ h 1 one_ne_zero (fun j => -l j)).mpr hd
    simpa [g, neg_mul, sub_eq_add_neg] using hh
  have hn : g 5 ≠ 0 := by
    intro he
    let lab : Fin 6 → Fin 11 := fun j => (⟨j.val, by omega⟩ : Fin 10).succ
    have hinj : Function.Injective lab := by
      intro i j hij
      have he := congrArg Fin.val hij
      change i.val + 1 = j.val + 1 at he
      exact Fin.ext (by omega)
    let M : Matrix (Fin 6) (Fin 6) K := Matrix.of (fun i => glynnLift φ g (lab i))
    have hcol (i : Fin 6) : M i 0 = 0 := by
      change g ⟨i.val, by omega⟩ = 0
      by_cases hsmall : i.val < 5
      · exact zeroes ⟨i.val,hsmall⟩
      · have hi : (⟨i.val, by omega⟩ : Fin 10) = 5 := Fin.ext (by change i.val = 5; omega)
        rwa [hi]
    apply (hg.1 lab hinj)
    change M.det = 0
    rw [Matrix.det_succ_column_zero]
    simp [hcol]
  refine ⟨fun i => (g 5)⁻¹ * g i, fun j => by simp [zeroes], by simp [hn], ?_⟩
  simpa using (deficientGlynnHeight_normalize φ g (g 5)⁻¹ (inv_ne_zero hn) 0).mpr hg

/-- It suffices to check the affine chart of normalized heights for the stated
quadratic-extension target. -/
theorem glynnLiftExclusionStatement_iff_chart :
    GlynnLiftExclusionStatement ↔
      (letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
       ∀ (φ : F9 →+* GaloisField 3 4) (g : Fin 10 → GaloisField 3 4),
       (∀ j, g (glynnFrameLabel j) = 0) → g 5 = 1 → ¬ DeficientGlynnHeight φ g) := by
  constructor
  · intro h φ g _ _ hg
    obtain ⟨y,⟨C,hC,hne⟩,hy⟩ := hg.2
    exact hne (h φ g hg.1 y hy C hC)
  · intro h φ g hg y hy C hC
    by_contra hn
    obtain ⟨g',hframe,hunit,hd⟩ := deficientGlynnHeight_chart φ
      (show DeficientGlynnHeight φ g from ⟨hg,y,⟨C,hC,hn⟩,hy⟩)
    exact h φ g' hframe hunit hd

end TruthMines.FanSubfieldObstruction

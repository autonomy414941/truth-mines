module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Accumulation
public import TruthMines.Results.OddTensorRank.Pairwise
public import TruthMines.Results.OddTensorRank.RealPrice

/-!
# Rectangular Matrix Multiplication Rank Bound and Block-Recursive Circuits

This module establishes two ingredients connecting spectral tensor geometry to division-free
arithmetic circuits:

1. **Rectangular Matrix Multiplication Rank Bound (`matMulTensor_asymptoticRank_le`)**:
   Over every field `K`, for all integers `P, Q > 1` with `a = log₂ P` and `b = log₂ Q`,
   applying Zhou's completely positive pairwise price bound (`TruthMines.OddTensorRank.pair_bound`)
   with weights `![a * b, a * b, a ^ 2]` and Strassen duality
   (`TruthMines.OddTensorRank.rank_of_prices`) yields
   `asymptoticRank (matMulTensor K P Q) ≤ 2 ^ (2 * a + (2 * b - a) ^ 2 / (4 * b))`.
   For `P = 2 ^ (2 d₀ - c₀)` and `Q = 2 ^ (d₀ + c₀)` (`0 < 2 c₀ < d₀`), this specializes to the
   rectangular exponent `2 (2 - α) + 9 α² / (4 (1 + α))` where `α = c₀ / d₀`.

2. **Block-Recursive Matrix Multiplication Circuits (`blockMatMulCircuit`, `paddedMatMulCircuit`)**:
   Any rank-`r` bilinear scheme multiplying `(I₀ × J₀)` by `(J₀ × I₀)` recurses `L` levels to a
   single shared-DAG `MultiCircuit` computing all `|I₀|^{2 L}` output entries of `(I₀^L × J₀^L)`
   by `(J₀^L × I₀^L)` matrix multiplication in at most
   `(6 * |R₀| + 1) * (L + 1) * (max |R₀| (max (|I₀| * |J₀|) (|I₀| ^ 2))) ^ L` binary gates,
   and restricts at zero extra gate cost to arbitrary finite index types `α, β` with
   `|α| ≤ |I₀| ^ L` and `|β| ≤ |J₀| ^ L`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

open TruthMines.Core.Complexity.DivisionFree

open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor
open TruthMines.OddTensorRank

/-! ## Rectangular matrix multiplication tensor `⟨P, Q, P⟩` and price bound -/

/-- Local leg alphabets of the `(P × Q) × (Q × P) → (P × P)` matrix multiplication tensor
`⟨P, Q, P⟩` in trace-cyclic form. -/
def MatLeg (P Q : ℕ) : Fin 3 → Type
  | 0 => Fin P × Fin Q
  | 1 => Fin Q × Fin P
  | 2 => Fin P × Fin P

instance instFintypeMatLeg (P Q : ℕ) (i : Fin 3) : Fintype (MatLeg P Q i) :=
  match i with
  | 0 => inferInstanceAs (Fintype (Fin P × Fin Q))
  | 1 => inferInstanceAs (Fintype (Fin Q × Fin P))
  | 2 => inferInstanceAs (Fintype (Fin P × Fin P))

instance instDecidableEqMatLeg (P Q : ℕ) (i : Fin 3) : DecidableEq (MatLeg P Q i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq (Fin P × Fin Q))
  | 1 => inferInstanceAs (DecidableEq (Fin Q × Fin P))
  | 2 => inferInstanceAs (DecidableEq (Fin P × Fin P))

/-- Trace-cyclic matrix multiplication tensor `⟨P, Q, P⟩` over `K`:
`1` iff the inner indices `(x 0).2 = (x 1).1`, `(x 1).2 = (x 2).1`, and `(x 2).2 = (x 0).1` match. -/
def matMulTensor (K : Type) [CommSemiring K] (P Q : ℕ) :
    (∀ i : Fin 3, MatLeg P Q i) → K :=
  fun x =>
    if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 then 1 else 0

private lemma local_edge01 (P Q : ℕ) :
    (Layout.pi fun i : Fin 3 => Layout.atom i (MatLeg P Q i)).Local
      (Layout.wire (0 : Fin 3) 1 (Fin Q)) (fun x => ((x 0).2, (x 1).1)) := by
  intro s x y h
  exact ⟨fun hs => congrArg Prod.snd (h 0 hs), fun hs => congrArg Prod.fst (h 1 hs)⟩

private lemma local_edge12 (P Q : ℕ) :
    (Layout.pi fun i : Fin 3 => Layout.atom i (MatLeg P Q i)).Local
      (Layout.wire (1 : Fin 3) 2 (Fin P)) (fun x => ((x 1).2, (x 2).1)) := by
  intro s x y h
  exact ⟨fun hs => congrArg Prod.snd (h 1 hs), fun hs => congrArg Prod.fst (h 2 hs)⟩

private lemma local_edge20 (P Q : ℕ) :
    (Layout.pi fun i : Fin 3 => Layout.atom i (MatLeg P Q i)).Local
      (Layout.wire (2 : Fin 3) 0 (Fin P)) (fun x => ((x 2).2, (x 0).1)) := by
  intro s x y h
  exact ⟨fun hs => congrArg Prod.snd (h 2 hs), fun hs => congrArg Prod.fst (h 0 hs)⟩

private lemma matMulTensor_price_le {F : Type} [Field F] [Infinite F]
    {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (p : Price F (Fin 3)) (hw : p.width id = 1) :
    p (array (matMulTensor F P Q)).obj ≤
      2 * Real.logb 2 P + (2 * Real.logb 2 Q - Real.logb 2 P) ^ 2 / (4 * Real.logb 2 Q) := by
  have : Nonempty (Fin P) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin Q) := Fin.pos_iff_nonempty.mp (by omega)
  let a : ℝ := Real.logb 2 P
  let b : ℝ := Real.logb 2 Q
  have ha : 0 < a := Real.logb_pos (by norm_num) (by exact_mod_cast hP)
  have hb : 0 < b := Real.logb_pos (by norm_num) (by exact_mod_cast hQ)
  have hbitsP : bits (Fin P) = a := by simp [bits, a]
  have hbitsQ : bits (Fin Q) = b := by simp [bits, b]
  let E : Fin 3 → Raw F (Fin 3)
    | 0 => Raw.edge F (0 : Fin 3) 1 (Fin Q)
    | 1 => Raw.edge F (1 : Fin 3) 2 (Fin P)
    | 2 => Raw.edge F (2 : Fin 3) 0 (Fin P)
  let join (x : ∀ i : Fin 3, MatLeg P Q i) : (Raw.pi E).X := fun j =>
    match j with
    | 0 => ((x 0).2, (x 1).1)
    | 1 => ((x 1).2, (x 2).1)
    | 2 => ((x 2).2, (x 0).1)
  have hloc : (array (matMulTensor F P Q)).lay.Local (Raw.pi E).lay join := by
    refine Layout.local_pi (fun j => ?_)
    fin_cases j
    · exact local_edge01 P Q
    · exact local_edge12 P Q
    · exact local_edge20 P Q
  have hval : (fun x => (Raw.pi E).val (join x)) = matMulTensor F P Q := by
    funext x
    change (∏ j : Fin 3, (E j).val (join x j)) = matMulTensor F P Q x
    rw [Fin.prod_univ_three]
    by_cases h1 : (x 0).2 = (x 1).1 <;>
      by_cases h2 : (x 1).2 = (x 2).1 <;>
      by_cases h3 : (x 2).2 = (x 0).1 <;>
      simp [E, join, Tensor.wire, matMulTensor, h1, h2, h3]
  have hres : (Raw.pi E).obj.Res (array (matMulTensor F P Q)).obj := by
    apply Obj.res_obj.mpr
    rw [← hval]
    exact Layout.res_pull (Raw.pi E).val hloc
  have cprod :
      p (array (matMulTensor F P Q)).obj ≤
        p.d 0 1 * b + p.d 1 2 * a + p.d 2 0 * a := by
    refine (p.res hres).trans ?_
    rw [Raw.pi_obj]
    refine (p.prod_le _ _).trans_eq ?_
    rw [Fin.sum_univ_three]
    simp [E, p.edge, hbitsP, hbitsQ]
  let w : Fin 3 → ℝ
    | 0 => a * b
    | 1 => a * b
    | 2 => a ^ 2
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := by
    intro i
    fin_cases i <;> dsimp [w] <;> positivity
  have hpb := TruthMines.OddTensorRank.pair_bound p id hw.le w hw_nn
  simp only [Fin.sum_univ_three, id_eq] at hpb
  dsimp [w] at hpb
  have hsym01 : p.d 1 0 = p.d 0 1 := p.d_symm 1 0
  have hsym12 : p.d 2 1 = p.d 1 2 := p.d_symm 2 1
  have hsym20 : p.d 0 2 = p.d 2 0 := p.d_symm 0 2
  have hd00 : 0 ≤ p.d 0 0 := p.d_nonneg 0 0
  have hd11 : 0 ≤ p.d 1 1 := p.d_nonneg 1 1
  have hd22 : 0 ≤ p.d 2 2 := p.d_nonneg 2 2
  rw [hsym01, hsym12, hsym20] at hpb
  have hquad :
      4 * a ^ 2 * b * (p.d 0 1 * b + p.d 1 2 * a + p.d 2 0 * a) ≤
        (2 * a * b + a ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a * b)) hd00,
      mul_nonneg (sq_nonneg (a * b)) hd11,
      mul_nonneg (sq_nonneg (a ^ 2)) hd22]
  have hdiv :
      p.d 0 1 * b + p.d 1 2 * a + p.d 2 0 * a ≤
        2 * a + (2 * b - a) ^ 2 / (4 * b) := by
    have hpos : (0 : ℝ) < 4 * a ^ 2 * b := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    have hrhs :
        4 * a ^ 2 * b * (2 * a + (2 * b - a) ^ 2 / (4 * b)) =
          (2 * a * b + a ^ 2) ^ 2 := by
      field_simp [hb.ne']
      ring
    linarith
  exact cprod.trans hdiv

/-- **Rectangular Matrix Multiplication Asymptotic Rank Bound**:
Over every field `K`, for all `P, Q > 1` with `a = log₂ P` and `b = log₂ Q`,
`asymptoticRank (matMulTensor K P Q) ≤ 2 ^ (2 * a + (2 * b - a) ^ 2 / (4 * b))`. -/
theorem matMulTensor_asymptoticRank_le (K : Type) [Field K] {P Q : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) :
    asymptoticRank (matMulTensor K P Q) ≤
      (2 : ℝ) ^ (2 * Real.logb 2 P +
        (2 * Real.logb 2 Q - Real.logb 2 P) ^ 2 / (4 * Real.logb 2 Q)) := by
  have ha : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by exact_mod_cast hP)
  have hb : 0 < Real.logb 2 Q := Real.logb_pos (by norm_num) (by exact_mod_cast hQ)
  refine TruthMines.OddTensorRank.rank_of_prices (matMulTensor K P Q) (by positivity) ?_
  intro F _ _ σ p hw
  have hmap : (fun x => σ (matMulTensor K P Q x)) = matMulTensor F P Q := by
    funext x
    unfold matMulTensor
    split_ifs <;> simp
  rw [hmap]
  exact matMulTensor_price_le hP hQ p hw

/-! ## Bilinear matrix multiplication schemes and block-recursive circuits -/

/-- Exact bilinear decomposition of `(I₀ × J₀) × (J₀ × I₀) → (I₀ × I₀)` matrix multiplication
of bilinear rank `|R₀|` over `K`. -/
structure BilinearMatMulScheme (K I₀ J₀ R₀ : Type*) [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀] where
  u : R₀ → I₀ × J₀ → K
  v : R₀ → J₀ × I₀ → K
  w : R₀ → I₀ × I₀ → K
  ident : ∀ (i k p₀ p₁ : I₀) (q₀ q₁ : J₀),
    (∑ r : R₀, u r (p₀, q₀) * v r (q₁, p₁) * w r (i, k)) =
      if p₀ = i ∧ q₀ = q₁ ∧ p₁ = k then 1 else 0

/-- Convert a coordinate rank-`r` decomposition of the `m`-th Kronecker power of
`matMulTensor K P Q` into a `BilinearMatMulScheme` on `(Fin m → Fin P)` and `(Fin m → Fin Q)`. -/
noncomputable def BilinearMatMulScheme.ofDecomposes {K : Type} [Field K] {P Q m r : ℕ}
    (h : Decomposes (matMulTensor K P Q) m r) :
    BilinearMatMulScheme K (Fin m → Fin P) (Fin m → Fin Q) (Fin r) :=
  let f := Classical.choose h
  have hf := Classical.choose_spec h
  { u := fun l pq => f l 0 (fun j => (pq.1 j, pq.2 j))
    v := fun l qp => f l 1 (fun j => (qp.1 j, qp.2 j))
    w := fun l ik => f l 2 (fun j => (ik.2 j, ik.1 j))
    ident := fun i k p₀ p₁ q₀ q₁ => by
      let x : Fin m → ∀ s : Fin 3, MatLeg P Q s := fun j s =>
        match s with
        | 0 => (p₀ j, q₀ j)
        | 1 => (q₁ j, p₁ j)
        | 2 => (k j, i j)
      have hspec := (hf x).symm
      simp only [Fin.prod_univ_three] at hspec
      refine hspec.trans ?_
      simp only [matMulTensor, x, Finset.prod_boole]
      congr 1
      apply propext
      simp only [Finset.mem_univ, forall_true_left, funext_iff]
      exact ⟨fun hall => ⟨fun j => (hall j).2.2.symm, fun j => (hall j).1, fun j => (hall j).2.1⟩,
        fun ⟨h1, h2, h3⟩ j => ⟨h2 j, h3 j, (h1 j).symm⟩⟩ }

/-- Extract a finite `BilinearMatMulScheme` on `(Fin m → Fin P)` and `(Fin m → Fin Q)` of rank
`r ≤ B' ^ m` whenever `asymptoticRank (matMulTensor K P Q) < B'`. -/
theorem exists_bilinearMatMulScheme (K : Type) [Field K] {P Q : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) {B' : ℝ}
    (hB' : (2 : ℝ) ^ (2 * Real.logb 2 P +
      (2 * Real.logb 2 Q - Real.logb 2 P) ^ 2 / (4 * Real.logb 2 Q)) < B') :
    ∃ (m r : ℕ), 0 < m ∧ (r : ℝ) ≤ B' ^ m ∧
      Nonempty (BilinearMatMulScheme K (Fin m → Fin P) (Fin m → Fin Q) (Fin r)) := by
  have hlt : asymptoticRank (matMulTensor K P Q) < B' :=
    (matMulTensor_asymptoticRank_le K hP hQ).trans_lt hB'
  unfold asymptoticRank at hlt
  obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt hlt
  have hm_pos : 0 < (m : ℕ) := m.2
  have hm_r : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr hm_pos
  let r := powerRank (matMulTensor K P Q) (m : ℕ)
  have hr_le : (r : ℝ) ≤ B' ^ (m : ℕ) := by
    have h1 : (((r : ℝ) ^ (1 / ((m : ℕ) : ℝ))) ^ (m : ℕ)) ≤ B' ^ (m : ℕ) :=
      pow_le_pow_left₀ (by positivity) hm.le (m : ℕ)
    rwa [← Real.rpow_natCast ((r : ℝ) ^ _), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hm_r.ne', Real.rpow_one] at h1
  have hdec : Decomposes (matMulTensor K P Q) (m : ℕ) r :=
    (powerRank_le_iff (matMulTensor K P Q) (m : ℕ) r).mp le_rfl
  exact ⟨(m : ℕ), r, hm_pos, hr_le, ⟨BilinearMatMulScheme.ofDecomposes hdec⟩⟩

/-- `L`-fold block index tuple `Fin L → α`. -/
abbrev BlockIdx (α : Type*) (L : ℕ) : Type _ := Fin L → α

/-- Input variable type for multiplying `(BlockIdx I₀ L × BlockIdx J₀ L)` by
`(BlockIdx J₀ L × BlockIdx I₀ L)`. -/
abbrev MatMulVars (I₀ J₀ : Type*) (L : ℕ) : Type _ :=
  (BlockIdx I₀ L × BlockIdx J₀ L) ⊕ (BlockIdx J₀ L × BlockIdx I₀ L)

/-- Base `L = 0` (`1 × 1` by `1 × 1`) matrix multiplication circuit using 1 multiplication gate. -/
def baseBlockMatMulCircuit (K I₀ J₀ : Type*) :
    MultiCircuit K (MatMulVars I₀ J₀ 0) (BlockIdx I₀ 0 × BlockIdx I₀ 0) where
  size := 1
  dag := .snoc .nil .mul
    (.inl (.inl (Fin.elim0, Fin.elim0)))
    (.inl (.inr (Fin.elim0, Fin.elim0)))
  outs := fun _ => .inr (.inr (Fin.last 0))

@[simp]
lemma size_baseBlockMatMulCircuit (K I₀ J₀ : Type*) :
    (baseBlockMatMulCircuit K I₀ J₀).size = 1 := rfl

/-- Non-dependent `Fin.cons` for `BlockIdx`. -/
def bcons {α : Type*} {L : ℕ} (x : α) (xs : BlockIdx α L) : BlockIdx α (L + 1) :=
  Fin.cons (α := fun _ => α) x xs

@[simp]
lemma bcons_self_tail {α : Type*} {L : ℕ} (v : BlockIdx α (L + 1)) :
    bcons (v 0) (Fin.tail v) = v :=
  Fin.cons_self_tail v

lemma eval_baseBlockMatMulCircuit (K I₀ J₀ : Type*) [CommRing K] [Fintype J₀]
    (ik : BlockIdx I₀ 0 × BlockIdx I₀ 0) :
    (baseBlockMatMulCircuit K I₀ J₀).eval ik =
      ∑ q : BlockIdx J₀ 0,
        MvPolynomial.X (Sum.inl (ik.1, q)) * MvPolynomial.X (Sum.inr (q, ik.2)) := by
  have hi : ik.1 = Fin.elim0 := Subsingleton.elim _ _
  have hk : ik.2 = Fin.elim0 := Subsingleton.elim _ _
  have huniv : (Finset.univ : Finset (BlockIdx J₀ 0)) = {Fin.elim0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun q _ => Subsingleton.elim q Fin.elim0⟩
  rw [huniv, Finset.sum_singleton, hi, hk]
  change evalWire (.snoc .nil .mul _ _) (.inr (.inr (Fin.last 0))) = _
  rw [evalWire_last]
  rfl

/-- One Strassen block-recursion step lifting a `MultiCircuit` for level `L` to level `L + 1`. -/
noncomputable def stepBlockMatMulCircuit {K I₀ J₀ R₀ : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) {L : ℕ}
    (prev : MultiCircuit K (MatMulVars I₀ J₀ L) (BlockIdx I₀ L × BlockIdx I₀ L)) :
    MultiCircuit K (MatMulVars I₀ J₀ (L + 1)) (BlockIdx I₀ (L + 1) × BlockIdx I₀ (L + 1)) :=
  let leftTerm (rq : R₀ × (BlockIdx I₀ L × BlockIdx J₀ L)) :
      MultiCircuit K (MatMulVars I₀ J₀ (L + 1)) Unit :=
    (MultiCircuit.ofLeaves (fun pq : I₀ × J₀ =>
      Sum.inl (Sum.inl (bcons pq.1 rq.2.1, bcons pq.2 rq.2.2)))).splice
      (linearFormCircuit (S.u rq.1)).toMulti
  let rightTerm (rq : R₀ × (BlockIdx J₀ L × BlockIdx I₀ L)) :
      MultiCircuit K (MatMulVars I₀ J₀ (L + 1)) Unit :=
    (MultiCircuit.ofLeaves (fun qp : J₀ × I₀ =>
      Sum.inl (Sum.inr (bcons qp.1 rq.2.1, bcons qp.2 rq.2.2)))).splice
      (linearFormCircuit (S.v rq.1)).toMulti
  let leftAll := (MultiCircuit.piConst leftTerm).reindexOut (fun x => (x, ()))
  let rightAll := (MultiCircuit.piConst rightTerm).reindexOut (fun x => (x, ()))
  let prePair := (leftAll.pair rightAll).reindexOut
    (fun (rw : R₀ × MatMulVars I₀ J₀ L) =>
      match rw.2 with
      | .inl iq => .inl (rw.1, iq)
      | .inr qk => .inr (rw.1, qk))
  let midSlice (r : R₀) :
      MultiCircuit K (R₀ × MatMulVars I₀ J₀ L) (BlockIdx I₀ L × BlockIdx I₀ L) :=
    (MultiCircuit.ofLeaves (fun w : MatMulVars I₀ J₀ L => Sum.inl (r, w))).splice prev
  let midAll := MultiCircuit.piConst midSlice
  let postTerm (ik : BlockIdx I₀ (L + 1) × BlockIdx I₀ (L + 1)) :
      MultiCircuit K (R₀ × (BlockIdx I₀ L × BlockIdx I₀ L)) Unit :=
    (MultiCircuit.ofLeaves (fun r : R₀ =>
      Sum.inl (r, (Fin.tail ik.1, Fin.tail ik.2)))).splice
      (linearFormCircuit (fun r : R₀ => S.w r (ik.1 0, ik.2 0))).toMulti
  let postAll := (MultiCircuit.piConst postTerm).reindexOut (fun ik => (ik, ()))
  (prePair.splice midAll).splice postAll

/-- `L`-level Strassen block-recursive division-free arithmetic circuit for rectangular matrix
multiplication. -/
noncomputable def blockMatMulCircuit {K I₀ J₀ R₀ : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) :
    (L : ℕ) → MultiCircuit K (MatMulVars I₀ J₀ L) (BlockIdx I₀ L × BlockIdx I₀ L)
  | 0 => baseBlockMatMulCircuit K I₀ J₀
  | L + 1 => stepBlockMatMulCircuit S (blockMatMulCircuit S L)

lemma size_stepBlockMatMulCircuit {K I₀ J₀ R₀ : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) {L : ℕ}
    (prev : MultiCircuit K (MatMulVars I₀ J₀ L) (BlockIdx I₀ L × BlockIdx I₀ L)) :
    (stepBlockMatMulCircuit S prev).size =
      Fintype.card R₀ * prev.size +
        4 * Fintype.card R₀ * (Fintype.card I₀ * Fintype.card J₀) ^ (L + 1) +
        2 * Fintype.card R₀ * (Fintype.card I₀ ^ 2) ^ (L + 1) := by
  dsimp [stepBlockMatMulCircuit]
  simp only [MultiCircuit.size_splice, MultiCircuit.size_reindexOut, MultiCircuit.size_pair,
    MultiCircuit.size_piConst, MultiCircuit.size_ofLeaves, ArithmeticCircuit.size_toMulti,
    size_linearFormCircuit, zero_add, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
  ring

/-- Explicit gate-count bound for `L`-level block-recursive matrix multiplication. -/
theorem size_blockMatMulCircuit_le {K I₀ J₀ R₀ : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) (L : ℕ) :
    (blockMatMulCircuit S L).size ≤
      (6 * Fintype.card R₀ + 1) * (L + 1) *
        (max (Fintype.card R₀)
          (max (Fintype.card I₀ * Fintype.card J₀) (Fintype.card I₀ ^ 2))) ^ L := by
  let B := max (Fintype.card R₀)
    (max (Fintype.card I₀ * Fintype.card J₀) (Fintype.card I₀ ^ 2))
  have hR : Fintype.card R₀ ≤ B := le_max_left _ _
  have hIJ : Fintype.card I₀ * Fintype.card J₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hII : Fintype.card I₀ ^ 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  induction L with
  | zero =>
      simp [blockMatMulCircuit]
  | succ L ih =>
      change (stepBlockMatMulCircuit S (blockMatMulCircuit S L)).size ≤
        (6 * Fintype.card R₀ + 1) * (L + 1 + 1) * B ^ (L + 1)
      rw [size_stepBlockMatMulCircuit]
      have h1 :
          Fintype.card R₀ * (blockMatMulCircuit S L).size ≤
            (6 * Fintype.card R₀ + 1) * (L + 1) * B ^ (L + 1) := by
        calc
          Fintype.card R₀ * (blockMatMulCircuit S L).size
              ≤ B * ((6 * Fintype.card R₀ + 1) * (L + 1) * B ^ L) :=
                Nat.mul_le_mul hR ih
          _ = (6 * Fintype.card R₀ + 1) * (L + 1) * B ^ (L + 1) := by
                rw [pow_succ]; ring
      have h2 :
          4 * Fintype.card R₀ * (Fintype.card I₀ * Fintype.card J₀) ^ (L + 1) +
            2 * Fintype.card R₀ * (Fintype.card I₀ ^ 2) ^ (L + 1) ≤
          (6 * Fintype.card R₀ + 1) * B ^ (L + 1) := by
        have hp1 : (Fintype.card I₀ * Fintype.card J₀) ^ (L + 1) ≤ B ^ (L + 1) :=
          Nat.pow_le_pow_left hIJ (L + 1)
        have hp2 : (Fintype.card I₀ ^ 2) ^ (L + 1) ≤ B ^ (L + 1) :=
          Nat.pow_le_pow_left hII (L + 1)
        calc
          4 * Fintype.card R₀ * (Fintype.card I₀ * Fintype.card J₀) ^ (L + 1) +
              2 * Fintype.card R₀ * (Fintype.card I₀ ^ 2) ^ (L + 1)
              ≤ 4 * Fintype.card R₀ * B ^ (L + 1) + 2 * Fintype.card R₀ * B ^ (L + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
          _ ≤ (6 * Fintype.card R₀ + 1) * B ^ (L + 1) := by
                have : 4 * Fintype.card R₀ * B ^ (L + 1) + 2 * Fintype.card R₀ * B ^ (L + 1) =
                    (6 * Fintype.card R₀) * B ^ (L + 1) := by ring
                rw [this]
                exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      calc
        Fintype.card R₀ * (blockMatMulCircuit S L).size +
            4 * Fintype.card R₀ * (Fintype.card I₀ * Fintype.card J₀) ^ (L + 1) +
            2 * Fintype.card R₀ * (Fintype.card I₀ ^ 2) ^ (L + 1)
            = Fintype.card R₀ * (blockMatMulCircuit S L).size +
                (4 * Fintype.card R₀ * (Fintype.card I₀ * Fintype.card J₀) ^ (L + 1) +
                  2 * Fintype.card R₀ * (Fintype.card I₀ ^ 2) ^ (L + 1)) := by omega
        _ ≤ (6 * Fintype.card R₀ + 1) * (L + 1) * B ^ (L + 1) +
              (6 * Fintype.card R₀ + 1) * B ^ (L + 1) := Nat.add_le_add h1 h2
        _ = (6 * Fintype.card R₀ + 1) * (L + 1 + 1) * B ^ (L + 1) := by ring

/-- Formal polynomial correctness of `blockMatMulCircuit S L`. -/
theorem eval_blockMatMulCircuit {K I₀ J₀ R₀ : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) :
    (L : ℕ) → (ik : BlockIdx I₀ L × BlockIdx I₀ L) →
      (blockMatMulCircuit S L).eval ik =
        ∑ q : BlockIdx J₀ L,
          MvPolynomial.X (Sum.inl (ik.1, q)) * MvPolynomial.X (Sum.inr (q, ik.2))
  | 0, ik => eval_baseBlockMatMulCircuit K I₀ J₀ ik
  | L + 1, ⟨i, k⟩ => by
      have ih := eval_blockMatMulCircuit S L
      dsimp [blockMatMulCircuit, stepBlockMatMulCircuit]
      simp only [MultiCircuit.eval_splice, MultiCircuit.eval_reindexOut,
        MultiCircuit.eval_piConst, ArithmeticCircuit.eval_toMulti, eval_linearFormCircuit,
        map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        MultiCircuit.eval_ofLeaves, Sum.elim_inl]
      have hmid :
          ∀ r : R₀,
            MvPolynomial.bind₁
              (fun rw : R₀ × MatMulVars I₀ J₀ L =>
                match rw.2 with
                | .inl iq =>
                    ∑ pq : I₀ × J₀,
                      MvPolynomial.C (S.u rw.1 pq) *
                        MvPolynomial.X (Sum.inl (bcons pq.1 iq.1, bcons pq.2 iq.2))
                | .inr qk =>
                    ∑ qp : J₀ × I₀,
                      MvPolynomial.C (S.v rw.1 qp) *
                        MvPolynomial.X (Sum.inr (bcons qp.1 qk.1, bcons qp.2 qk.2)))
              (MvPolynomial.bind₁
                (fun w : MatMulVars I₀ J₀ L => MvPolynomial.X (r, w))
                ((blockMatMulCircuit S L).eval (Fin.tail i, Fin.tail k))) =
            ∑ q' : BlockIdx J₀ L,
              (∑ pq : I₀ × J₀,
                MvPolynomial.C (S.u r pq) *
                  MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q'))) *
              (∑ qp : J₀ × I₀,
                MvPolynomial.C (S.v r qp) *
                  MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k)))) := by
        intro r
        rw [ih (Fin.tail i, Fin.tail k)]
        simp [map_sum]
      trans (∑ r : R₀,
        MvPolynomial.C (S.w r (i 0, k 0)) *
          ∑ q' : BlockIdx J₀ L,
            (∑ pq : I₀ × J₀,
              MvPolynomial.C (S.u r pq) *
                MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q'))) *
            (∑ qp : J₀ × I₀,
              MvPolynomial.C (S.v r qp) *
                MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k)))))
      · refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        rw [← hmid r]
        congr 1
        ext rw
        cases h : rw.2 <;> simp [h, eval_linearFormCircuit]
      · have hdist :
            (∑ r : R₀,
              MvPolynomial.C (S.w r (i 0, k 0)) *
                ∑ q' : BlockIdx J₀ L,
                  (∑ pq : I₀ × J₀,
                    MvPolynomial.C (S.u r pq) *
                      MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q'))) *
                  (∑ qp : J₀ × I₀,
                    MvPolynomial.C (S.v r qp) *
                      MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k))))) =
            ∑ q' : BlockIdx J₀ L,
              ∑ pq : I₀ × J₀, ∑ qp : J₀ × I₀, ∑ r : R₀,
                MvPolynomial.C (S.w r (i 0, k 0)) *
                  (MvPolynomial.C (S.u r pq) *
                    MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q')) *
                  (MvPolynomial.C (S.v r qp) *
                    MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k))))) := by
          trans (∑ r : R₀, ∑ q' : BlockIdx J₀ L,
            MvPolynomial.C (S.w r (i 0, k 0)) *
              ((∑ pq : I₀ × J₀,
                MvPolynomial.C (S.u r pq) *
                  MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q'))) *
              (∑ qp : J₀ × I₀,
                MvPolynomial.C (S.v r qp) *
                  MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k))))))
          · exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q' _ => ?_
            trans (∑ r : R₀, ∑ pq : I₀ × J₀, ∑ qp : J₀ × I₀,
              MvPolynomial.C (S.w r (i 0, k 0)) *
                (MvPolynomial.C (S.u r pq) *
                  MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q')) *
                (MvPolynomial.C (S.v r qp) *
                  MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k))))))
            · refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun pq _ => Finset.sum_comm
        rw [hdist]
        have hslice :
            ∀ q' : BlockIdx J₀ L,
              (∑ pq : I₀ × J₀, ∑ qp : J₀ × I₀, ∑ r : R₀,
                MvPolynomial.C (S.w r (i 0, k 0)) *
                  (MvPolynomial.C (S.u r pq) *
                    MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q')) *
                  (MvPolynomial.C (S.v r qp) *
                    MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k)))))) =
              ∑ q₀ : J₀,
                MvPolynomial.X (Sum.inl (i, bcons q₀ q')) *
                  MvPolynomial.X (Sum.inr (bcons q₀ q', k)) := by
          intro q'
          have hcollapse :
              ∀ (pq : I₀ × J₀) (qp : J₀ × I₀),
                (∑ r : R₀,
                  MvPolynomial.C (S.w r (i 0, k 0)) *
                    (MvPolynomial.C (S.u r pq) *
                      MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q')) *
                    (MvPolynomial.C (S.v r qp) *
                      MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k)))))) =
                if pq.1 = i 0 ∧ pq.2 = qp.1 ∧ qp.2 = k 0 then
                  MvPolynomial.X (Sum.inl (bcons pq.1 (Fin.tail i), bcons pq.2 q')) *
                    MvPolynomial.X (Sum.inr (bcons qp.1 q', bcons qp.2 (Fin.tail k)))
                else 0 := by
            intro ⟨p₀, q₀⟩ ⟨q₁, p₁⟩
            have hfactor :
                (∑ r : R₀,
                  MvPolynomial.C (S.w r (i 0, k 0)) *
                    (MvPolynomial.C (S.u r (p₀, q₀)) *
                      MvPolynomial.X (Sum.inl (bcons p₀ (Fin.tail i), bcons q₀ q')) *
                    (MvPolynomial.C (S.v r (q₁, p₁)) *
                      MvPolynomial.X (Sum.inr (bcons q₁ q', bcons p₁ (Fin.tail k)))))) =
                MvPolynomial.C (∑ r : R₀, S.u r (p₀, q₀) * S.v r (q₁, p₁) * S.w r (i 0, k 0)) *
                  (MvPolynomial.X (Sum.inl (bcons p₀ (Fin.tail i), bcons q₀ q')) *
                    MvPolynomial.X (Sum.inr (bcons q₁ q', bcons p₁ (Fin.tail k)))) := by
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [map_mul]
              ring
            rw [hfactor, S.ident (i 0) (k 0) p₀ p₁ q₀ q₁]
            split_ifs <;> simp
          simp_rw [hcollapse]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (i 0)]
          · refine Finset.sum_congr rfl fun q₀ _ => ?_
            rw [Finset.sum_eq_single q₀]
            · rw [Finset.sum_eq_single (k 0)]
              · simp [bcons_self_tail]
              · intro p₁ _ hp₁
                simp [hp₁]
              · intro hk0
                exact (hk0 (Finset.mem_univ _)).elim
            · intro q₁ _ hq₁
              exact Finset.sum_eq_zero fun p₁ _ => by simp [Ne.symm hq₁]
            · intro hq₀
              exact (hq₀ (Finset.mem_univ _)).elim
          · intro p₀ _ hp₀
            exact Finset.sum_eq_zero fun q₀ _ =>
              Finset.sum_eq_zero fun q₁ _ =>
                Finset.sum_eq_zero fun p₁ _ => by simp [hp₀]
          · intro hi0
            exact (hi0 (Finset.mem_univ _)).elim
        trans (∑ q' : BlockIdx J₀ L, ∑ q₀ : J₀,
          MvPolynomial.X (Sum.inl (i, bcons q₀ q')) *
            MvPolynomial.X (Sum.inr (bcons q₀ q', k)))
        · exact Finset.sum_congr rfl fun q' _ => hslice q'
        · rw [Finset.sum_comm]
          trans (∑ x : J₀ × BlockIdx J₀ L,
            MvPolynomial.X (Sum.inl (i, bcons x.1 x.2)) *
              MvPolynomial.X (Sum.inr (bcons x.1 x.2, k)))
          · exact (Fintype.sum_prod_type (fun x : J₀ × BlockIdx J₀ L =>
              MvPolynomial.X (Sum.inl (i, bcons x.1 x.2)) *
                MvPolynomial.X (Sum.inr (bcons x.1 x.2, k)))).symm
          · exact Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (L + 1) => J₀)
              (fun x : J₀ × BlockIdx J₀ L =>
                MvPolynomial.X (Sum.inl (i, bcons x.1 x.2)) *
                  MvPolynomial.X (Sum.inr (bcons x.1 x.2, k)))
              (fun q : BlockIdx J₀ (L + 1) =>
                MvPolynomial.X (Sum.inl (i, q)) * MvPolynomial.X (Sum.inr (q, k)))
              (fun _ => rfl)

noncomputable def invOfEmb {α β : Type*} (e : α ↪ β) (y : β) : Option α :=
  if h : ∃ a : α, e a = y then some (Classical.choose h) else none

@[simp]
private lemma invOfEmb_apply {α β : Type*} (e : α ↪ β) (a : α) :
    invOfEmb e (e a) = some a := by
  unfold invOfEmb
  split_ifs with h
  · exact congrArg some (e.injective (Classical.choose_spec h))
  · exact (h ⟨a, rfl⟩).elim

private lemma invOfEmb_eq_none {α β : Type*} (e : α ↪ β) {y : β}
    (h : ¬ ∃ a : α, e a = y) :
    invOfEmb e y = none := by
  simp [invOfEmb, h]

/-- Zero-gate padding of `blockMatMulCircuit S L` to arbitrary finite matrix dimensions
`α × β` by `β × α` whenever `Fintype.card α ≤ Fintype.card I₀ ^ L` and
`Fintype.card β ≤ Fintype.card J₀ ^ L`. -/
noncomputable def paddedMatMulCircuit {K I₀ J₀ R₀ α β : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    [Fintype α] [Fintype β]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) (L : ℕ)
    (hα : Fintype.card α ≤ Fintype.card I₀ ^ L)
    (hβ : Fintype.card β ≤ Fintype.card J₀ ^ L) :
    MultiCircuit K ((α × β) ⊕ (β × α)) (α × α) :=
  let eα : α ↪ BlockIdx I₀ L := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_pi] using hα))
  let eβ : β ↪ BlockIdx J₀ L := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_pi] using hβ))
  let feed : MatMulVars I₀ J₀ L → ((α × β) ⊕ (β × α)) ⊕ K := fun w =>
    match w with
    | .inl (i_big, q_big) =>
        match invOfEmb eα i_big, invOfEmb eβ q_big with
        | some a, some b => .inl (.inl (a, b))
        | _, _ => .inr 0
    | .inr (q_big, k_big) =>
        match invOfEmb eβ q_big, invOfEmb eα k_big with
        | some b, some a => .inl (.inr (b, a))
        | _, _ => .inr 0
  ((MultiCircuit.ofLeaves feed).splice (blockMatMulCircuit S L)).reindexOut
    (fun (a, c) => (eα a, eα c))

@[simp]
lemma size_paddedMatMulCircuit {K I₀ J₀ R₀ α β : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    [Fintype α] [Fintype β]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) (L : ℕ)
    (hα : Fintype.card α ≤ Fintype.card I₀ ^ L)
    (hβ : Fintype.card β ≤ Fintype.card J₀ ^ L) :
    (paddedMatMulCircuit (α := α) (β := β) S L hα hβ).size =
      (blockMatMulCircuit S L).size := by
  simp [paddedMatMulCircuit]

theorem eval_paddedMatMulCircuit {K I₀ J₀ R₀ α β : Type*} [CommRing K]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    [Fintype α] [Fintype β]
    (S : BilinearMatMulScheme K I₀ J₀ R₀) (L : ℕ)
    (hα : Fintype.card α ≤ Fintype.card I₀ ^ L)
    (hβ : Fintype.card β ≤ Fintype.card J₀ ^ L)
    (ac : α × α) :
    (paddedMatMulCircuit (α := α) (β := β) S L hα hβ).eval ac =
      ∑ b : β, MvPolynomial.X (Sum.inl (ac.1, b)) * MvPolynomial.X (Sum.inr (b, ac.2)) := by
  rcases ac with ⟨a, c⟩
  let eα : α ↪ BlockIdx I₀ L := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_pi] using hα))
  let eβ : β ↪ BlockIdx J₀ L := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_pi] using hβ))
  let feed : MatMulVars I₀ J₀ L → ((α × β) ⊕ (β × α)) ⊕ K := fun w =>
    match w with
    | .inl (i_big, q_big) =>
        match invOfEmb eα i_big, invOfEmb eβ q_big with
        | some a', some b' => .inl (.inl (a', b'))
        | _, _ => .inr 0
    | .inr (q_big, k_big) =>
        match invOfEmb eβ q_big, invOfEmb eα k_big with
        | some b', some a' => .inl (.inr (b', a'))
        | _, _ => .inr 0
  have hdef :
      (paddedMatMulCircuit (α := α) (β := β) S L hα hβ).eval (a, c) =
        MvPolynomial.bind₁ (MultiCircuit.ofLeaves feed).eval
          ((blockMatMulCircuit S L).eval (eα a, eα c)) := by
    simp only [paddedMatMulCircuit, MultiCircuit.eval_reindexOut, MultiCircuit.eval_splice, eα, eβ, feed]
    congr 2
  rw [hdef, eval_blockMatMulCircuit]
  simp only [map_sum, map_mul, MvPolynomial.bind₁_X_right, MultiCircuit.eval_ofLeaves, feed]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image eβ) (s₂ := Finset.univ)
    (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun x _ y _ hxy => eβ.injective hxy)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro q _ hq
    have hnb : ¬ ∃ b : β, eβ b = q := by
      rintro ⟨b, rfl⟩
      exact hq (Finset.mem_image_of_mem eβ (Finset.mem_univ b))
    simp [invOfEmb_eq_none eβ hnb]

end TruthMines.TetrahedronCircuitExponent

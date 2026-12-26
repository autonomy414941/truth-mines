module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TruthMines.Results.MagicHierarchyGaugedCollapse.CircuitPrimitives

/-!
# Exact Unitary and Diagonal Phase Synthesis into Two-Qubit Circuits

Self-contained circuit compilers turning finite-arity unitary matrices into
bounded-depth `IsShallowCircuit` two-qubit gate decompositions:

1. Boolean Walsh-Hadamard inversion (`walsh_inversion`) over `ι → ZMod 2`.
2. Arbitrary `K`-qubit diagonal phase compiler (`isShallowCircuit_diagonal`) via
   Walsh parity decomposition and `CNOT` fan-in conjugations (`diagDepth K`).
3. Arbitrary `m₀`-qubit (`1 ≤ m₀`) universal unitary compiler (`isShallowCircuit_univ`)
   via `X` + `CNOT` basis alignment, `0`-controlled `D₁ · H · D₂ · H · D₃` two-level
   Givens synthesis, and unitary column-by-column Givens diagonalization (`univDepth m₀`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MagicHierarchyGaugedCollapse

open Matrix
open scoped BigOperators

/-! ## 1. Boolean Walsh-Hadamard Inversion over `ι → ZMod 2` -/

/-- Boolean character `(-1)^{⟨s, u⟩} ∈ {±1} ⊂ ℝ` on `ι → ZMod 2`. -/
def walshSign {ι : Type} [Fintype ι] (s u : ι → ZMod 2) : ℝ :=
  if ∑ i : ι, s i * u i = 0 then 1 else -1

/-- Walsh-Hadamard transform `2^{-|ι|} ∑_v (-1)^{⟨s, v⟩} g(v)` of `g : (ι → ZMod 2) → ℝ`. -/
def walshCoeff {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ZMod 2) → ℝ) (s : ι → ZMod 2) : ℝ :=
  (((2 : ℝ) ^ Fintype.card ι)⁻¹) * ∑ v : ι → ZMod 2, walshSign s v * g v

theorem walshSign_mul {ι : Type} [Fintype ι] (s u v : ι → ZMod 2) :
    walshSign s u * walshSign s v = walshSign s (u + v) := by
  dsimp [walshSign]
  have hlin : (∑ i : ι, s i * (u i + v i)) = (∑ i : ι, s i * u i) + (∑ i : ι, s i * v i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set c := ∑ i : ι, s i * (u i + v i)
  set a := ∑ i : ι, s i * u i
  set b := ∑ i : ι, s i * v i
  have hc : c = a + b := hlin
  have h1ne : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with ha | ha <;>
    rcases zmod2_eq_zero_or_one b with hb | hb
  · have hc0 : c = 0 := by rw [hc, ha, hb]; decide
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left hc0]; norm_num
  · have hc1 : c ≠ 0 := by rw [hc, ha, hb]; exact h1ne
    have hb1 : b ≠ 0 := by rw [hb]; exact h1ne
    rw [ite_eq_left ha, ite_eq_right hb1, ite_eq_right hc1]; norm_num
  · have hc1 : c ≠ 0 := by rw [hc, ha, hb]; exact h1ne
    have ha1 : a ≠ 0 := by rw [ha]; exact h1ne
    rw [ite_eq_right ha1, ite_eq_left hb, ite_eq_right hc1]; norm_num
  · have hc0 : c = 0 := by rw [hc, ha, hb]; decide
    have ha1 : a ≠ 0 := by rw [ha]; exact h1ne
    have hb1 : b ≠ 0 := by rw [hb]; exact h1ne
    rw [ite_eq_right ha1, ite_eq_right hb1, ite_eq_left hc0]; norm_num

theorem zmod2_vec_add_eq_zero_iff {ι : Type} {u v : ι → ZMod 2} :
    u + v = 0 ↔ v = u := by
  constructor
  · intro h
    ext i
    have hi : u i + v i = 0 := congrFun h i
    rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v i) with hv | hv
    · rw [hu, hv]
    · exfalso; rw [hu, hv] at hi; exact absurd hi (by decide)
    · exfalso; rw [hu, hv] at hi; exact absurd hi (by decide)
    · rw [hu, hv]
  · rintro rfl
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    rcases zmod2_eq_zero_or_one (v i) with hv | hv <;> rw [hv] <;> decide

theorem walsh_orthogonality {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ZMod 2) :
    (∑ s : ι → ZMod 2, walshSign s w) =
      if w = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases hw : w = 0
  · subst hw
    rw [ite_eq_left (by trivial)]
    have h1 : ∀ s : ι → ZMod 2, walshSign s 0 = 1 := by
      intro s; simp [walshSign]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_fun, ZMod.card 2, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hw]
    have hex : ∃ i₀ : ι, w i₀ = 1 := by
      by_contra hc
      push Not at hc
      apply hw
      ext i
      rcases zmod2_eq_zero_or_one (w i) with h0 | h1
      · exact h0
      · exact (hc i h1).elim
    rcases hex with ⟨i₀, hi₀⟩
    let δ : ι → ZMod 2 := Pi.single i₀ (1 : ZMod 2)
    let e : (ι → ZMod 2) ≃ (ι → ZMod 2) := Equiv.addRight δ
    have hflip : ∀ s : ι → ZMod 2, walshSign (e s) w = -walshSign s w := by
      intro s
      dsimp [walshSign, e]
      have hdot :
          (∑ i : ι, (s i + δ i) * w i) = (∑ i : ι, s i * w i) + 1 := by
        have hsplit :
            (∑ i : ι, (s i + δ i) * w i) =
              (∑ i : ι, s i * w i) + ∑ i : ι, δ i * w i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsplit]
        congr 1
        rw [Finset.sum_eq_single i₀]
        · simp [δ, hi₀]
        · intro j _ hj; simp [δ, Pi.single_eq_of_ne hj]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      set z := ∑ i : ι, s i * w i
      set z' := ∑ i : ι, (s i + δ i) * w i
      have hz' : z' = z + 1 := hdot
      have h1ne : (1 : ZMod 2) ≠ 0 := by decide
      rcases zmod2_eq_zero_or_one z with h0 | h1
      · have hz1 : z' ≠ 0 := by rw [hz', h0]; exact h1ne
        rw [ite_eq_left h0, ite_eq_right hz1]
      · have hz0 : z' = 0 := by rw [hz', h1]; decide
        have hz_ne : z ≠ 0 := by rw [h1]; exact h1ne
        rw [ite_eq_left hz0, ite_eq_right hz_ne]; norm_num
    have hsum_eq : (∑ s : ι → ZMod 2, walshSign s w) = -(∑ s : ι → ZMod 2, walshSign s w) := by
      calc
        (∑ s : ι → ZMod 2, walshSign s w)
            = ∑ s : ι → ZMod 2, walshSign (e s) w := (Equiv.sum_comp e fun s => walshSign s w).symm
        _ = ∑ s : ι → ZMod 2, (-walshSign s w) := Finset.sum_congr rfl fun s _ => hflip s
        _ = -(∑ s : ι → ZMod 2, walshSign s w) := by simp [Finset.sum_neg_distrib]
    linarith

theorem walsh_inversion {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ZMod 2) → ℝ) (u : ι → ZMod 2) :
    (∑ s : ι → ZMod 2, walshSign s u * walshCoeff g s) = g u := by
  dsimp [walshCoeff]
  have hpull :
      (∑ s : ι → ZMod 2,
        walshSign s u * ((((2 : ℝ) ^ Fintype.card ι)⁻¹) * ∑ v : ι → ZMod 2, walshSign s v * g v)) =
      (((2 : ℝ) ^ Fintype.card ι)⁻¹) *
        ∑ v : ι → ZMod 2, g v * (∑ s : ι → ZMod 2, walshSign s (u + v)) := by
    rw [Finset.mul_sum]
    calc
      (∑ s : ι → ZMod 2,
        walshSign s u * ((((2 : ℝ) ^ Fintype.card ι)⁻¹) * ∑ v : ι → ZMod 2, walshSign s v * g v))
          = ∑ s : ι → ZMod 2, ∑ v : ι → ZMod 2,
              (((2 : ℝ) ^ Fintype.card ι)⁻¹) * (g v * (walshSign s u * walshSign s v)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            ring
      _ = ∑ v : ι → ZMod 2, ∑ s : ι → ZMod 2,
            (((2 : ℝ) ^ Fintype.card ι)⁻¹) * (g v * walshSign s (u + v)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun s _ => by rw [walshSign_mul]
      _ = ∑ v : ι → ZMod 2,
            (((2 : ℝ) ^ Fintype.card ι)⁻¹) * (g v * ∑ s : ι → ZMod 2, walshSign s (u + v)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hpull]
  have hinner :
      (∑ v : ι → ZMod 2, g v * (∑ s : ι → ZMod 2, walshSign s (u + v))) =
        g u * (2 : ℝ) ^ Fintype.card ι := by
    rw [Finset.sum_eq_single u]
    · rw [walsh_orthogonality, ite_eq_left (zmod2_vec_add_eq_zero_iff.mpr rfl)]
    · intro v _ hvu
      rw [walsh_orthogonality, ite_eq_right (mt zmod2_vec_add_eq_zero_iff.mp hvu), mul_zero]
    · intro h; exact (h (Finset.mem_univ u)).elim
  rw [hinner]
  have hpow_ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow_ne]

/-! ## 2. Computational-Basis Permutations and `K`-Wire Diagonal Phase Synthesis -/

/-- Involutive bit flip `0 ↔ 1` on `Fin 2`. -/
def flipBit (b : Fin 2) : Fin 2 :=
  if b = 0 then 1 else 0

@[simp]
theorem flipBit_zero : flipBit 0 = 1 := rfl

@[simp]
theorem flipBit_one : flipBit 1 = 0 := rfl

@[simp]
theorem flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by
  fin_cases b <;> rfl

theorem bitToZMod2_flipBit (b : Fin 2) :
    bitToZMod2 (flipBit b) = bitToZMod2 b + 1 := by
  fin_cases b <;> decide

/-- General computational-basis permutation matrix `(permOp σ)|y⟩ = |σ y⟩`. -/
def permOp {ι : Type} [DecidableEq (Bits ι)] (σ : Equiv.Perm (Bits ι)) : Op ι :=
  Matrix.of fun x y => if x = σ y then 1 else 0

@[simp]
theorem permOp_apply {ι : Type} [DecidableEq (Bits ι)]
    (σ : Equiv.Perm (Bits ι)) (x y : Bits ι) :
    permOp σ x y = if x = σ y then 1 else 0 := rfl

theorem permOp_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    permOp (1 : Equiv.Perm (Bits ι)) = (1 : Op ι) := by
  ext x y
  by_cases h : x = y <;> simp [permOp, Matrix.one_apply, h]

theorem permOp_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ₁ σ₂ : Equiv.Perm (Bits ι)) :
    permOp (σ₁ * σ₂) = permOp σ₁ * permOp σ₂ := by
  ext x y
  simp only [Matrix.mul_apply, permOp_apply]
  rw [Finset.sum_eq_single (σ₂ y)]
  · rw [ite_eq_left rfl, mul_one]
    rfl
  · intro z _ hz
    simp [hz]
  · intro h; exact (h (Finset.mem_univ (σ₂ y))).elim

theorem permOp_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm (Bits ι)) :
    (permOp σ)ᴴ = permOp σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp_apply]
  by_cases h : y = σ x
  · have h' : x = σ⁻¹ y := by
      change x = σ.symm y
      rw [h]; exact (σ.symm_apply_apply x).symm
    rw [ite_eq_left h, ite_eq_left h']
    simp
  · have h' : ¬ x = σ⁻¹ y := by
      intro hc
      apply h
      have hc' : x = σ.symm y := hc
      rw [hc', σ.apply_symm_apply]
    rw [ite_eq_right h, ite_eq_right h']
    simp

theorem permOp_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm (Bits ι)) :
    permOp σ ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permOp_conjTranspose,
    ← permOp_mul, mul_inv_cancel, permOp_one]

theorem permOp_conj_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm (Bits ι)) (d : Bits ι → ℂ) :
    permOp σ⁻¹ * Matrix.diagonal d * permOp σ = Matrix.diagonal (fun x => d (σ x)) := by
  ext x y
  simp only [Matrix.mul_apply, permOp_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (σ y)]
  · rw [ite_eq_left rfl, mul_one]
    rw [Finset.sum_eq_single (σ y)]
    · rw [ite_eq_left rfl]
      by_cases hxy : x = y
      · subst hxy
        have heq : x = σ⁻¹ (σ x) := (σ.symm_apply_apply x).symm
        rw [ite_eq_left heq, ite_eq_left rfl, one_mul]
      · have hne : ¬ x = σ⁻¹ (σ y) := by
          change ¬ x = σ.symm (σ y)
          rw [σ.symm_apply_apply]; exact hxy
        rw [ite_eq_right hne, ite_eq_right hxy, zero_mul]
    · intro z _ hz
      rw [ite_eq_right hz, mul_zero]
    · intro h; exact (h (Finset.mem_univ (σ y))).elim
  · intro z _ hz
    simp [hz]
  · intro h; exact (h (Finset.mem_univ (σ y))).elim

theorem isTwoQubitLayer_of_supportedOn {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hcard : S.card ≤ 2) {U : Op ι}
    (hunit : U ∈ Matrix.unitaryGroup (Bits ι) ℂ) (hsupp : SupportedOn S U) :
    IsTwoQubitLayer U := by
  refine ⟨[(S, U)], ?_, ?_, by simp⟩
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    exact ⟨hcard, hunit, hsupp⟩
  · rw [nodup_flatMap_toList_iff]
    exact List.pairwise_singleton _ _

theorem supportedOn_of_outside_and_patchZero {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (U : Op ι)
    (hzero : ∀ x y : Bits ι, (¬ ∀ i ∉ S, x i = y i) → U x y = 0)
    (hlocal : ∀ x y : Bits ι, (∀ i ∉ S, x i = y i) →
      U x y = U (patchBits (subtypeEmb S) 0 fun i => x i.val)
                (patchBits (subtypeEmb S) 0 fun i => y i.val)) :
    SupportedOn S U := by
  refine ⟨Matrix.of fun bx by_ =>
    U (patchBits (subtypeEmb S) 0 bx) (patchBits (subtypeEmb S) 0 by_), ?_⟩
  intro x y
  by_cases h : ∀ i ∉ S, x i = y i
  · rw [ite_eq_left h]
    exact hlocal x y h
  · rw [ite_eq_right h]
    exact hzero x y h

/-- Single-wire `X` permutation on `Bits ι`. -/
def flipWirePerm {ι : Type} [DecidableEq ι] (i : ι) : Equiv.Perm (Bits ι) where
  toFun x := Function.update x i (flipBit (x i))
  invFun x := Function.update x i (flipBit (x i))
  left_inv x := by
    refine funext fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  right_inv x := by
    refine funext fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

@[simp]
theorem flipWirePerm_inv {ι : Type} [DecidableEq ι] (i : ι) :
    (flipWirePerm i)⁻¹ = flipWirePerm i := by
  ext x j
  rfl

theorem isShallowCircuit_flipWirePerm {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsShallowCircuit 1 (permOp (flipWirePerm i)) := by
  apply IsShallowCircuit.of_isTwoQubitLayer
  refine isTwoQubitLayer_of_supportedOn {i} (by simp) (permOp_mem_unitaryGroup _) ?_
  refine supportedOn_of_outside_and_patchZero {i} _ ?_ ?_
  · intro x y hnot
    simp only [permOp_apply]
    refine ite_eq_right fun heq => hnot fun j hj => ?_
    have hji : j ≠ i := Finset.notMem_singleton.mp hj
    have := congrFun heq j
    simpa [flipWirePerm, Function.update_of_ne hji] using this
  · intro x y hagree
    simp only [permOp_apply]
    set S : Finset ι := {i}
    have hi_mem : i ∈ S := Finset.mem_singleton_self i
    have hpx : patchBits (subtypeEmb S) 0 (fun k => x k.val) i = x i :=
      patchBits_embed (subtypeEmb S) 0 (fun k => x k.val) ⟨i, hi_mem⟩
    have hpy : patchBits (subtypeEmb S) 0 (fun k => y k.val) i = y i :=
      patchBits_embed (subtypeEmb S) 0 (fun k => y k.val) ⟨i, hi_mem⟩
    have hiff :
        (x = flipWirePerm i y) ↔
          patchBits (subtypeEmb S) 0 (fun k => x k.val) =
            flipWirePerm i (patchBits (subtypeEmb S) 0 (fun k => y k.val)) := by
      constructor
      · intro h
        refine funext fun j => ?_
        by_cases hj : j = i
        · subst hj
          have hj_eq := congrFun h j
          dsimp [flipWirePerm] at hj_eq ⊢
          rw [Function.update_self] at hj_eq ⊢
          rw [hpx, hpy, hj_eq]
        · have hj_not : j ∉ Finset.univ.image (subtypeEmb S) := by
            rw [image_univ_subtypeEmb]; exact Finset.notMem_singleton.mpr hj
          dsimp [flipWirePerm]
          rw [Function.update_of_ne hj, patchBits_outside _ _ _ hj_not,
            patchBits_outside _ _ _ hj_not]
      · intro h
        refine funext fun j => ?_
        by_cases hj : j = i
        · subst hj
          have hj_eq := congrFun h j
          dsimp [flipWirePerm] at hj_eq ⊢
          rw [Function.update_self] at hj_eq ⊢
          rw [hpx, hpy] at hj_eq
          exact hj_eq
        · dsimp [flipWirePerm]
          rw [Function.update_of_ne hj]
          exact hagree j (Finset.notMem_singleton.mpr hj)
    by_cases hc : x = flipWirePerm i y
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

/-- Two-wire `CNOT` permutation flipping `tgt` iff `x ctrl = 1` (`ctrl ≠ tgt`). -/
def cnotPerm {ι : Type} [DecidableEq ι] (ctrl tgt : ι) (hne : ctrl ≠ tgt) :
    Equiv.Perm (Bits ι) where
  toFun x := if x ctrl = 1 then Function.update x tgt (flipBit (x tgt)) else x
  invFun x := if x ctrl = 1 then Function.update x tgt (flipBit (x tgt)) else x
  left_inv x := by
    by_cases hc : x ctrl = 1
    · have hc' : Function.update x tgt (flipBit (x tgt)) ctrl = 1 := by
        rw [Function.update_of_ne hne]; exact hc
      simp only [hc, ↓reduceIte, hc']
      refine funext fun j => ?_
      by_cases hj : j = tgt
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp [hc]
  right_inv x := by
    by_cases hc : x ctrl = 1
    · have hc' : Function.update x tgt (flipBit (x tgt)) ctrl = 1 := by
        rw [Function.update_of_ne hne]; exact hc
      simp only [hc, ↓reduceIte, hc']
      refine funext fun j => ?_
      by_cases hj : j = tgt
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp [hc]

@[simp]
theorem cnotPerm_inv {ι : Type} [DecidableEq ι] (ctrl tgt : ι) (hne : ctrl ≠ tgt) :
    (cnotPerm ctrl tgt hne)⁻¹ = cnotPerm ctrl tgt hne := by
  ext x j
  rfl

theorem bitsEquivZMod2_cnotPerm {ι : Type} [DecidableEq ι]
    (ctrl tgt : ι) (hne : ctrl ≠ tgt) (x : Bits ι) :
    bitsEquivZMod2 ι (cnotPerm ctrl tgt hne x) =
      Function.update (bitsEquivZMod2 ι x) tgt
        (bitsEquivZMod2 ι x tgt + bitsEquivZMod2 ι x ctrl) := by
  ext j
  dsimp [bitsEquivZMod2, cnotPerm]
  by_cases hj : j = tgt
  · subst hj
    simp only [Function.update_self]
    have hxc := x ctrl
    by_cases hc : x ctrl = 1
    · simp only [hc, ↓reduceIte, Function.update_self, bitToZMod2_flipBit, bitToZMod2_one]
    · have hc0 : x ctrl = 0 := by
        rcases Fin.exists_fin_two.mp ⟨x ctrl, rfl⟩ with h0 | h1
        · exact h0
        · exact (hc h1).elim
      simp [hc0]
  · simp only [Function.update_of_ne hj]
    by_cases hc : x ctrl = 1
    · simp [hc, Function.update_of_ne hj]
    · simp [hc]

theorem isShallowCircuit_cnotPerm {ι : Type} [Fintype ι] [DecidableEq ι]
    (ctrl tgt : ι) (hne : ctrl ≠ tgt) :
    IsShallowCircuit 1 (permOp (cnotPerm ctrl tgt hne)) := by
  apply IsShallowCircuit.of_isTwoQubitLayer
  have hcard : ({ctrl, tgt} : Finset ι).card ≤ 2 := Finset.card_le_two
  refine isTwoQubitLayer_of_supportedOn {ctrl, tgt} hcard (permOp_mem_unitaryGroup _) ?_
  refine supportedOn_of_outside_and_patchZero {ctrl, tgt} _ ?_ ?_
  · intro x y hnot
    simp only [permOp_apply]
    refine ite_eq_right fun heq => hnot fun j hj => ?_
    have hj_tgt : j ≠ tgt := by
      intro hc; subst hc; exact hj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hj_eq := congrFun heq j
    dsimp [cnotPerm] at hj_eq
    by_cases hc : y ctrl = 1
    · simpa [hc, Function.update_of_ne hj_tgt] using hj_eq
    · simpa [hc] using hj_eq
  · intro x y hagree
    simp only [permOp_apply]
    set S : Finset ι := {ctrl, tgt}
    have hctrl_mem : ctrl ∈ S := Finset.mem_insert_self _ _
    have htgt_mem : tgt ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hpx_ctrl : patchBits (subtypeEmb S) 0 (fun k => x k.val) ctrl = x ctrl :=
      patchBits_embed (subtypeEmb S) 0 (fun k => x k.val) ⟨ctrl, hctrl_mem⟩
    have hpy_ctrl : patchBits (subtypeEmb S) 0 (fun k => y k.val) ctrl = y ctrl :=
      patchBits_embed (subtypeEmb S) 0 (fun k => y k.val) ⟨ctrl, hctrl_mem⟩
    have hpx_tgt : patchBits (subtypeEmb S) 0 (fun k => x k.val) tgt = x tgt :=
      patchBits_embed (subtypeEmb S) 0 (fun k => x k.val) ⟨tgt, htgt_mem⟩
    have hpy_tgt : patchBits (subtypeEmb S) 0 (fun k => y k.val) tgt = y tgt :=
      patchBits_embed (subtypeEmb S) 0 (fun k => y k.val) ⟨tgt, htgt_mem⟩
    have hiff :
        (x = cnotPerm ctrl tgt hne y) ↔
          patchBits (subtypeEmb S) 0 (fun k => x k.val) =
            cnotPerm ctrl tgt hne (patchBits (subtypeEmb S) 0 (fun k => y k.val)) := by
      constructor
      · intro h
        refine funext fun j => ?_
        by_cases hjS : j ∈ S
        · rcases Finset.mem_insert.mp hjS with rfl | hjt
          · have hj_eq := congrFun h j
            dsimp [cnotPerm] at hj_eq ⊢
            rw [hpx_ctrl, hpy_ctrl]
            by_cases hc : y j = 1
            · rw [ite_eq_left hc, Function.update_of_ne hne] at hj_eq ⊢
              rw [hpy_ctrl]; exact hj_eq
            · rw [ite_eq_right hc] at hj_eq ⊢
              rw [hpy_ctrl]; exact hj_eq
          · rw [Finset.mem_singleton] at hjt
            subst hjt
            have hj_eq := congrFun h j
            dsimp [cnotPerm] at hj_eq ⊢
            rw [hpx_tgt, hpy_ctrl]
            by_cases hc : y ctrl = 1
            · rw [ite_eq_left hc, Function.update_self] at hj_eq ⊢
              rw [hpy_tgt, hj_eq]
            · rw [ite_eq_right hc] at hj_eq ⊢
              rw [hpy_tgt, hj_eq]
        · have hj_not : j ∉ Finset.univ.image (subtypeEmb S) := by
            rw [image_univ_subtypeEmb]; exact hjS
          have hj_tgt : j ≠ tgt := fun hc => hjS (hc ▸ htgt_mem)
          dsimp [cnotPerm]
          rw [hpy_ctrl, patchBits_outside _ _ _ hj_not]
          by_cases hc : y ctrl = 1
          · rw [ite_eq_left hc, Function.update_of_ne hj_tgt, patchBits_outside _ _ _ hj_not]
          · rw [ite_eq_right hc, patchBits_outside _ _ _ hj_not]
      · intro h
        refine funext fun j => ?_
        by_cases hjS : j ∈ S
        · rcases Finset.mem_insert.mp hjS with rfl | hjt
          · have hj_eq := congrFun h j
            dsimp [cnotPerm] at hj_eq ⊢
            rw [hpx_ctrl, hpy_ctrl] at hj_eq
            by_cases hc : y j = 1
            · rw [ite_eq_left hc, Function.update_of_ne hne] at hj_eq ⊢
              rw [hpy_ctrl] at hj_eq; exact hj_eq
            · rw [ite_eq_right hc] at hj_eq ⊢
              rw [hpy_ctrl] at hj_eq; exact hj_eq
          · rw [Finset.mem_singleton] at hjt
            subst hjt
            have hj_eq := congrFun h j
            dsimp [cnotPerm] at hj_eq ⊢
            rw [hpx_tgt, hpy_ctrl] at hj_eq
            by_cases hc : y ctrl = 1
            · rw [ite_eq_left hc, Function.update_self, hpy_tgt] at hj_eq
              rw [ite_eq_left hc, Function.update_self]; exact hj_eq
            · rw [ite_eq_right hc, hpy_tgt] at hj_eq
              rw [ite_eq_right hc]; exact hj_eq
        · have hj_tgt : j ≠ tgt := fun hc => hjS (hc ▸ htgt_mem)
          dsimp [cnotPerm]
          by_cases hc : y ctrl = 1
          · rw [ite_eq_left hc, Function.update_of_ne hj_tgt]
            exact hagree j hjS
          · rw [ite_eq_right hc]
            exact hagree j hjS
    by_cases hc : x = cnotPerm ctrl tgt hne y
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

/-- Single-qubit `Z`-rotation `diag(exp(i θ), exp(-i θ))` on `Op (Fin 1)`. -/
def rz1 (θ : ℝ) : Op (Fin 1) :=
  Matrix.diagonal fun x : Bits (Fin 1) =>
    Complex.exp (Complex.I * ((if x 0 = 0 then θ else -θ : ℝ) : ℂ))

theorem exp_I_mul_real_conj (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
  set c : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hnorm : ‖c‖ = 1 := by
    have : c = Complex.exp ((φ : ℂ) * Complex.I) := by dsimp [c]; ring_nf
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I φ
  have h1 : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hnorm] at h1
  norm_num at h1
  exact h1

theorem diagonal_exp_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Bits ι → ℝ) :
    (Matrix.diagonal fun x : Bits ι => Complex.exp (Complex.I * (f x : ℂ))) ∈
      Matrix.unitaryGroup (Bits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  ext x y
  simp only [Pi.star_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact exp_I_mul_real_conj (f x)
  · simp [hxy]

theorem rz1_mem_unitaryGroup (θ : ℝ) :
    rz1 θ ∈ Matrix.unitaryGroup (Bits (Fin 1)) ℂ :=
  diagonal_exp_mem_unitaryGroup _

/-- Single-wire `R_Z(θ)` gate on wire `i : ι`. -/
def singleRZ {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (θ : ℝ) : Op ι :=
  embedOp (singleWireEmb i) (rz1 θ)

theorem isTwoQubitLayer_singleRZ {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (θ : ℝ) :
    IsTwoQubitLayer (singleRZ i θ) :=
  isTwoQubitLayer_embedOp_of_card_le_two (singleWireEmb i) (by simp) (rz1_mem_unitaryGroup θ)

theorem isShallowCircuit_singleRZ {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (θ : ℝ) :
    IsShallowCircuit 1 (singleRZ i θ) :=
  IsShallowCircuit.of_isTwoQubitLayer (isTwoQubitLayer_singleRZ i θ)

theorem singleRZ_eq_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (θ : ℝ) :
    singleRZ i θ =
      Matrix.diagonal fun x : Bits ι =>
        Complex.exp (Complex.I * ((if x i = 0 then θ else -θ : ℝ) : ℂ)) := by
  ext x y
  dsimp [singleRZ, rz1]
  rw [embedOp_apply]
  by_cases hxy : x = y
  · subst hxy
    have hcond : ∀ j ∉ Finset.univ.image (singleWireEmb i), x j = x j := fun _ _ => rfl
    rw [ite_eq_left hcond]
    have hs0 : singleWireEmb i 0 = i := rfl
    simp [hs0]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    by_cases h : ∀ j ∉ Finset.univ.image (singleWireEmb i), x j = y j
    · rw [ite_eq_left h]
      have hxi : x i ≠ y i := by
        intro hc
        apply hxy
        refine funext fun j => ?_
        by_cases hji : j = i
        · subst hji; exact hc
        · refine h j ?_
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩
          exact hji heq.symm
      have hne1 : (x ∘ singleWireEmb i) ≠ (y ∘ singleWireEmb i) := by
        intro hc
        exact hxi (congrFun hc 0)
      exact Matrix.diagonal_apply_ne _ hne1
    · rw [ite_eq_right h]

/-- Sequential `CNOT` fan-in permutation collecting `l` control wires into target `i₀`. -/
def cnotFaninPerm {ι : Type} [DecidableEq ι] (i₀ : ι) :
    ∀ (l : List ι), (∀ j ∈ l, j ≠ i₀) → Equiv.Perm (Bits ι)
  | [], _ => 1
  | j :: rest, h =>
      cnotFaninPerm i₀ rest (fun k hk => h k (List.mem_cons_of_mem j hk)) *
        cnotPerm j i₀ (h j List.mem_cons_self)

theorem isShallowCircuit_cnotFaninPerm {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    ∀ (l : List ι) (h : ∀ j ∈ l, j ≠ i₀),
      IsShallowCircuit l.length (permOp (cnotFaninPerm i₀ l h)) ∧
      IsShallowCircuit l.length (permOp (cnotFaninPerm i₀ l h)⁻¹)
  | [], _ => by
      simp [cnotFaninPerm, permOp_one, isShallowCircuit_zero_one]
  | j :: rest, h => by
      have ih := isShallowCircuit_cnotFaninPerm i₀ rest (fun k hk => h k (List.mem_cons_of_mem j hk))
      have hc := isShallowCircuit_cnotPerm j i₀ (h j List.mem_cons_self)
      constructor
      · dsimp [cnotFaninPerm]
        rw [permOp_mul]
        have hm := ih.1.mul hc
        simpa [List.length_cons] using hm
      · dsimp [cnotFaninPerm]
        rw [_root_.mul_inv_rev, cnotPerm_inv, permOp_mul]
        have hm := hc.mul ih.2
        simpa [List.length_cons, Nat.add_comm] using hm

theorem bitsEquivZMod2_cnotFaninPerm_target {ι : Type} [DecidableEq ι] (i₀ : ι) :
    ∀ (l : List ι) (h : ∀ j ∈ l, j ≠ i₀) (x : Bits ι),
      bitsEquivZMod2 ι (cnotFaninPerm i₀ l h x) i₀ =
        bitsEquivZMod2 ι x i₀ + (l.map fun j => bitsEquivZMod2 ι x j).sum
  | [], _, x => by simp [cnotFaninPerm]
  | j :: rest, h, x => by
      change bitsEquivZMod2 ι
        (cnotFaninPerm i₀ rest (fun k hk => h k (List.mem_cons_of_mem j hk))
          (cnotPerm j i₀ (h j List.mem_cons_self) x)) i₀ = _
      rw [bitsEquivZMod2_cnotFaninPerm_target i₀ rest]
      have hupd := bitsEquivZMod2_cnotPerm j i₀ (h j List.mem_cons_self) x
      have hi₀ : bitsEquivZMod2 ι (cnotPerm j i₀ (h j List.mem_cons_self) x) i₀ =
          bitsEquivZMod2 ι x i₀ + bitsEquivZMod2 ι x j := by
        rw [hupd, Function.update_self]
      have hrest :
          (rest.map fun k => bitsEquivZMod2 ι (cnotPerm j i₀ (h j List.mem_cons_self) x) k) =
            rest.map fun k => bitsEquivZMod2 ι x k := by
        refine List.map_congr_left fun k hk => ?_
        rw [hupd, Function.update_of_ne (h k (List.mem_cons_of_mem j hk))]
      rw [hi₀, hrest, List.map_cons, List.sum_cons]
      ring

/-- Upper bound `(2^K) * (2K + 1)` on the two-qubit depth of an arbitrary `K`-qubit diagonal gate. -/
def diagDepth (K : ℕ) : ℕ :=
  (2 ^ K) * (2 * K + 1)

theorem diagDepth_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    diagDepth K₁ ≤ diagDepth K₂ := by
  dsimp [diagDepth]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (by omega)

/-- Single Walsh-parity phase unitary `diag(exp(i · walshSign(s, x) · θ))` on `Op κ`. -/
def parityPhase {κ : Type} [Fintype κ] (s : κ → ZMod 2) (θ : ℝ) : Op κ :=
  Matrix.diagonal fun x : Bits κ =>
    Complex.exp (Complex.I * ((walshSign s (bitsEquivZMod2 κ x) * θ : ℝ) : ℂ))

theorem isShallowCircuit_parityPhase {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : κ → ZMod 2) (θ : ℝ) :
    IsShallowCircuit (2 * Fintype.card κ + 1) (parityPhase s θ) := by
  by_cases hs : s = 0
  · subst hs
    have heq : parityPhase (0 : κ → ZMod 2) θ =
        Complex.exp (Complex.I * (θ : ℂ)) • (1 : Op κ) := by
      ext x y
      dsimp [parityPhase, walshSign]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    rw [heq]
    exact (IsShallowCircuit.of_isTwoQubitLayer (isTwoQubitLayer_globalPhase θ)).mono (by omega)
  · have hex : ∃ i₀ : κ, s i₀ = 1 := by
      by_contra hc
      push Not at hc
      apply hs
      ext i
      rcases zmod2_eq_zero_or_one (s i) with h0 | h1
      · exact h0
      · exact (hc i h1).elim
    rcases hex with ⟨i₀, hi₀⟩
    let S : Finset κ := Finset.univ.filter fun j : κ => s j = 1
    have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    let l : List κ := (S.erase i₀).toList
    have hl_ne : ∀ j ∈ l, j ≠ i₀ := by
      intro j hj
      rw [Finset.mem_toList] at hj
      exact (Finset.mem_erase.mp hj).1
    have hl_len : l.length ≤ Fintype.card κ := by
      rw [Finset.length_toList]
      exact Finset.card_le_univ _
    let σ := cnotFaninPerm i₀ l hl_ne
    have hσ := isShallowCircuit_cnotFaninPerm i₀ l hl_ne
    have hparity : ∀ x : Bits κ,
        (σ x i₀ = 0) ↔ (∑ j : κ, s j * bitsEquivZMod2 κ x j = 0) := by
      intro x
      have hbit0 : ∀ b : Fin 2, b = 0 ↔ bitToZMod2 b = 0 := by
        intro b; fin_cases b <;> decide
      rw [hbit0]
      change bitsEquivZMod2 κ (σ x) i₀ = 0 ↔ _
      rw [bitsEquivZMod2_cnotFaninPerm_target]
      have hlist_sum :
          (l.map fun j => bitsEquivZMod2 κ x j).sum =
            ∑ j ∈ S.erase i₀, bitsEquivZMod2 κ x j := by
        dsimp [l]
        exact Finset.sum_map_toList (S.erase i₀) (fun j => bitsEquivZMod2 κ x j)
      rw [hlist_sum, Finset.add_sum_erase S (fun j => bitsEquivZMod2 κ x j) hi₀_mem]
      have hS_sum :
          (∑ j ∈ S, bitsEquivZMod2 κ x j) = ∑ j : κ, s j * bitsEquivZMod2 κ x j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases zmod2_eq_zero_or_one (s j) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hS_sum]
    have hmat :
        permOp σ⁻¹ * singleRZ i₀ θ * permOp σ = parityPhase s θ := by
      rw [singleRZ_eq_diagonal, permOp_conj_diagonal]
      dsimp [parityPhase, walshSign]
      congr 1
      ext x
      congr 2
      by_cases hp : ∑ j : κ, s j * bitsEquivZMod2 κ x j = 0
      · have hx0 : σ x i₀ = 0 := (hparity x).mpr hp
        simp [hp, hx0]
      · have hx0 : σ x i₀ ≠ 0 := mt (hparity x).mp hp
        simp [hp, hx0]
    rw [← hmat]
    have hcircuit := (hσ.2.mul (isShallowCircuit_singleRZ i₀ θ)).mul hσ.1
    exact hcircuit.mono (by omega)

/-- Any `K`-wire diagonal phase unitary compiles into a two-qubit circuit of depth
`diagDepth (Fintype.card κ)`. -/
theorem isShallowCircuit_diagonal {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : Bits κ → ℝ) :
    IsShallowCircuit (diagDepth (Fintype.card κ))
      (Matrix.diagonal fun x : Bits κ => Complex.exp (Complex.I * (f x : ℂ))) := by
  let g : (κ → ZMod 2) → ℝ := fun u => f ((bitsEquivZMod2 κ).symm u)
  let slist : List (κ → ZMod 2) := (Finset.univ : Finset (κ → ZMod 2)).toList
  have hprod_eq :
      (slist.map fun s => parityPhase s (walshCoeff g s)).prod =
        Matrix.diagonal fun x : Bits κ => Complex.exp (Complex.I * (f x : ℂ)) := by
    dsimp [parityPhase]
    rw [matrix_diagonal_list_prod]
    congr 1
    ext x
    have hexp_prod : ∀ l : List (κ → ZMod 2),
        (l.map fun s =>
          Complex.exp (Complex.I * ((walshSign s (bitsEquivZMod2 κ x) * walshCoeff g s : ℝ) : ℂ))).prod =
        Complex.exp (Complex.I * (((l.map fun s =>
          walshSign s (bitsEquivZMod2 κ x) * walshCoeff g s).sum : ℝ) : ℂ)) := by
      intro l
      induction l with
      | nil => simp
      | cons s rest ih =>
          rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
            ← Complex.exp_add]
          push_cast
          ring_nf
    rw [hexp_prod]
    have hsum_univ :
        (slist.map fun s => walshSign s (bitsEquivZMod2 κ x) * walshCoeff g s).sum =
          ∑ s : κ → ZMod 2, walshSign s (bitsEquivZMod2 κ x) * walshCoeff g s := by
      dsimp [slist]
      exact Finset.sum_map_toList Finset.univ
        (fun s => walshSign s (bitsEquivZMod2 κ x) * walshCoeff g s)
    rw [hsum_univ, walsh_inversion]
    dsimp [g]
    rw [Equiv.symm_apply_apply]
  rw [← hprod_eq]
  have hlist_depth : ∀ l : List (κ → ZMod 2),
      IsShallowCircuit (l.length * (2 * Fintype.card κ + 1))
        (l.map fun s => parityPhase s (walshCoeff g s)).prod := by
    intro l
    induction l with
    | nil =>
        simpa using (isShallowCircuit_zero_one : IsShallowCircuit 0 (1 : Op κ))
    | cons s rest ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact (isShallowCircuit_parityPhase s (walshCoeff g s)).mul ih
  have hslen : slist.length = 2 ^ Fintype.card κ := by
    dsimp [slist]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, ZMod.card 2]
  have hc := hlist_depth slist
  rw [hslen] at hc
  exact hc

theorem isShallowCircuit_diagonal_of_card_le {κ : Type} [Fintype κ] [DecidableEq κ]
    {K : ℕ} (hcard : Fintype.card κ ≤ K) (f : Bits κ → ℝ) :
    IsShallowCircuit (diagDepth K)
      (Matrix.diagonal fun x : Bits κ => Complex.exp (Complex.I * (f x : ℂ))) :=
  (isShallowCircuit_diagonal f).mono (diagDepth_mono hcard)

/-! ## 3. Universal `m₀`-Qubit Unitary Synthesis via Two-Level Givens Diagonalization -/

/-- Two-level matrix acting as `G : Matrix (Fin 2) (Fin 2) ℂ` on `{p, q}` (`0 ↦ p, 1 ↦ q`)
and as the identity `1` on `{p, q}ᶜ`. -/
def twoLevelMat {α : Type} [DecidableEq α] (p q : α)
    (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix α α ℂ :=
  Matrix.of fun x y =>
    if x = p ∧ y = p then G 0 0
    else if x = p ∧ y = q then G 0 1
    else if x = q ∧ y = p then G 1 0
    else if x = q ∧ y = q then G 1 1
    else if x = y then 1
    else 0

theorem twoLevelMat_pp {α : Type} [DecidableEq α] {p q : α}
    (G : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat p q G p p = G 0 0 := by
  simp [twoLevelMat]

theorem twoLevelMat_pq {α : Type} [DecidableEq α] {p q : α} (hpq : p ≠ q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat p q G p q = G 0 1 := by
  simp [twoLevelMat, hpq.symm]

theorem twoLevelMat_qp {α : Type} [DecidableEq α] {p q : α} (hpq : p ≠ q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat p q G q p = G 1 0 := by
  simp [twoLevelMat, hpq.symm]

theorem twoLevelMat_qq {α : Type} [DecidableEq α] {p q : α} (hpq : p ≠ q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat p q G q q = G 1 1 := by
  simp [twoLevelMat, hpq.symm]

theorem twoLevelMat_row_other {α : Type} [DecidableEq α] {p q x y : α}
    (hxp : x ≠ p) (hxq : x ≠ q) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat p q G x y = if x = y then 1 else 0 := by
  simp [twoLevelMat, hxp, hxq]

theorem twoLevelMat_col_other {α : Type} [DecidableEq α] {p q x y : α}
    (hyp : y ≠ p) (hyq : y ≠ q) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat p q G x y = if x = y then 1 else 0 := by
  simp [twoLevelMat, hyp, hyq]

section TwoLevelAlgebra

variable {α : Type} [Fintype α] [DecidableEq α]

theorem twoLevelMat_mul_row_p {p q : α} (hpq : p ≠ q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix α α ℂ) (col : α) :
    (twoLevelMat p q G * A) p col = G 0 0 * A p col + G 0 1 * A q col := by
  rw [Matrix.mul_apply]
  have hsub :
      (∑ z : α, twoLevelMat p q G p z * A z col) =
        ∑ z ∈ ({p, q} : Finset α), twoLevelMat p q G p z * A z col := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
    have hzp : z ≠ p := fun hc => hz (hc ▸ Finset.mem_insert_self _ _)
    have hzq : z ≠ q := fun hc => hz (hc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [twoLevelMat_col_other hzp hzq, ite_eq_right hzp.symm, zero_mul]
  rw [hsub, Finset.sum_pair hpq, twoLevelMat_pp, twoLevelMat_pq hpq]

theorem twoLevelMat_mul_row_q {p q : α} (hpq : p ≠ q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix α α ℂ) (col : α) :
    (twoLevelMat p q G * A) q col = G 1 0 * A p col + G 1 1 * A q col := by
  rw [Matrix.mul_apply]
  have hsub :
      (∑ z : α, twoLevelMat p q G q z * A z col) =
        ∑ z ∈ ({p, q} : Finset α), twoLevelMat p q G q z * A z col := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
    have hzp : z ≠ p := fun hc => hz (hc ▸ Finset.mem_insert_self _ _)
    have hzq : z ≠ q := fun hc => hz (hc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [twoLevelMat_col_other hzp hzq, ite_eq_right hzq.symm, zero_mul]
  rw [hsub, Finset.sum_pair hpq, twoLevelMat_qp hpq, twoLevelMat_qq hpq]

theorem twoLevelMat_mul_row_other {p q x : α} (hxp : x ≠ p) (hxq : x ≠ q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix α α ℂ) (col : α) :
    (twoLevelMat p q G * A) x col = A x col := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [twoLevelMat_row_other hxp hxq, ite_eq_left rfl, one_mul]
  · intro z _ hzx
    rw [twoLevelMat_row_other hxp hxq, ite_eq_right hzx.symm, zero_mul]
  · intro h; exact (h (Finset.mem_univ x)).elim

end TwoLevelAlgebra

theorem twoLevelMat_one {α : Type} [DecidableEq α] {p q : α} (hpq : p ≠ q) :
    twoLevelMat p q (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix α α ℂ) := by
  ext x y
  by_cases hxp : x = p
  · subst x
    by_cases hyp : y = p
    · subst y; simp [twoLevelMat_pp]
    · by_cases hyq : y = q
      · subst y; simp [twoLevelMat_pq hpq, Matrix.one_apply_ne hpq]
      · rw [twoLevelMat_col_other hyp hyq, ite_eq_right (Ne.symm hyp),
          Matrix.one_apply_ne (Ne.symm hyp)]
  · by_cases hxq : x = q
    · subst x
      by_cases hyp : y = p
      · subst y; simp [twoLevelMat_qp hpq, Matrix.one_apply_ne hpq.symm]
      · by_cases hyq : y = q
        · subst y; simp [twoLevelMat_qq hpq]
        · rw [twoLevelMat_col_other hyp hyq, ite_eq_right (Ne.symm hyq),
            Matrix.one_apply_ne (Ne.symm hyq)]
    · rw [twoLevelMat_row_other hxp hxq]
      by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]

theorem twoLevelMat_conjTranspose {α : Type} [DecidableEq α] {p q : α} (hpq : p ≠ q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoLevelMat p q G)ᴴ = twoLevelMat p q Gᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hxp : x = p
  · subst x
    by_cases hyp : y = p
    · subst y; rw [twoLevelMat_pp, twoLevelMat_pp]; rfl
    · by_cases hyq : y = q
      · subst y; rw [twoLevelMat_qp hpq, twoLevelMat_pq hpq]; rfl
      · rw [twoLevelMat_row_other hyp hyq, twoLevelMat_col_other hyp hyq,
          ite_eq_right hyp, ite_eq_right (Ne.symm hyp), star_zero]
  · by_cases hxq : x = q
    · subst x
      by_cases hyp : y = p
      · subst y; rw [twoLevelMat_pq hpq, twoLevelMat_qp hpq]; rfl
      · by_cases hyq : y = q
        · subst y; rw [twoLevelMat_qq hpq, twoLevelMat_qq hpq]; rfl
        · rw [twoLevelMat_row_other hyp hyq, twoLevelMat_col_other hyp hyq,
            ite_eq_right hyq, ite_eq_right (Ne.symm hyq), star_zero]
    · rw [twoLevelMat_col_other hxp hxq, twoLevelMat_row_other hxp hxq]
      by_cases hxy : x = y
      · subst y; simp
      · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, star_zero]

section TwoLevelMul

variable {α : Type} [Fintype α] [DecidableEq α]

theorem twoLevelMat_mul {p q : α} (hpq : p ≠ q)
    (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat p q G₁ * twoLevelMat p q G₂ = twoLevelMat p q (G₁ * G₂) := by
  ext x y
  by_cases hxp : x = p
  · subst x
    rw [twoLevelMat_mul_row_p hpq]
    by_cases hyp : y = p
    · subst y
      rw [twoLevelMat_pp, twoLevelMat_qp hpq, twoLevelMat_pp, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hyq : y = q
      · subst y
        rw [twoLevelMat_pq hpq, twoLevelMat_qq hpq, twoLevelMat_pq hpq, Matrix.mul_apply,
          Fin.sum_univ_two]
      · rw [twoLevelMat_col_other hyp hyq, twoLevelMat_col_other hyp hyq,
          twoLevelMat_col_other hyp hyq, ite_eq_right (Ne.symm hyp),
          ite_eq_right (Ne.symm hyq), mul_zero, mul_zero, add_zero]
  · by_cases hxq : x = q
    · subst x
      rw [twoLevelMat_mul_row_q hpq]
      by_cases hyp : y = p
      · subst y
        rw [twoLevelMat_pp, twoLevelMat_qp hpq, twoLevelMat_qp hpq, Matrix.mul_apply,
          Fin.sum_univ_two]
      · by_cases hyq : y = q
        · subst y
          rw [twoLevelMat_pq hpq, twoLevelMat_qq hpq, twoLevelMat_qq hpq, Matrix.mul_apply,
            Fin.sum_univ_two]
        · rw [twoLevelMat_col_other hyp hyq, twoLevelMat_col_other hyp hyq,
            twoLevelMat_col_other hyp hyq, ite_eq_right (Ne.symm hyp),
            ite_eq_right (Ne.symm hyq), mul_zero, mul_zero, add_zero]
    · rw [twoLevelMat_mul_row_other hxp hxq, twoLevelMat_row_other hxp hxq,
        twoLevelMat_row_other hxp hxq]

theorem twoLevelMat_mem_unitaryGroup {p q : α} (hpq : p ≠ q)
    {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    twoLevelMat p q G ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hG ⊢
  rw [twoLevelMat_conjTranspose hpq, twoLevelMat_mul hpq, hG, twoLevelMat_one hpq]

end TwoLevelMul

theorem permOp_conj_twoLevelMat {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm (Bits ι)) (p q : Bits ι) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    permOp σ⁻¹ * twoLevelMat (σ p) (σ q) G * permOp σ = twoLevelMat p q G := by
  ext x y
  simp only [Matrix.mul_apply, permOp_apply]
  rw [Finset.sum_eq_single (σ y)]
  · rw [ite_eq_left rfl, mul_one]
    rw [Finset.sum_eq_single (σ x)]
    · have hx : x = σ⁻¹ (σ x) := (σ.symm_apply_apply x).symm
      rw [ite_eq_left hx, one_mul]
      dsimp [twoLevelMat]
      have hiff : ∀ a b : Bits ι, (σ a = σ b) ↔ (a = b) := fun a b => σ.injective.eq_iff
      simp only [hiff]
    · intro z _ hz
      have hne : ¬ x = σ⁻¹ z := by
        intro hc
        apply hz
        have hc' : x = σ.symm z := hc
        rw [hc', σ.apply_symm_apply]
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ (σ x))).elim
  · intro z _ hz
    simp [hz]
  · intro h; exact (h (Finset.mem_univ (σ y))).elim

/-- `2 × 2` Givens zeroing unitary `!![star u, star v; -v, u]`. -/
def givens2 (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then star u
    else if i = 0 ∧ j = 1 then star v
    else if i = 1 ∧ j = 0 then -v
    else u

theorem givens2_conjTranspose (u v : ℂ) :
    (givens2 u v)ᴴ = givens2 (star u) (-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [givens2]

theorem givens2_mem_unitaryGroup {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    givens2 u v ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsum : u * (starRingEnd ℂ) u + v * (starRingEnd ℂ) v = 1 := by
    have hu : u * (starRingEnd ℂ) u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    have hv : v * (starRingEnd ℂ) v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    rw [hu, hv, ← Complex.ofReal_add, h, Complex.ofReal_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, givens2, Matrix.of_apply, Matrix.one_apply] <;>
    norm_num <;>
    first
    | linear_combination hsum
    | ring

/-- `2 × 2` diagonal phase matrix `diag(exp(i a), exp(i b))`. -/
def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 =>
    Complex.exp (Complex.I * ((if i = 0 then a else b : ℝ) : ℂ))

/-- `2 × 2` Hadamard matrix matching `hadamard1`. -/
def had2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    (((Real.sqrt 2 : ℂ))⁻¹) * (if i = 1 ∧ j = 1 then (-1 : ℂ) else 1)

theorem star_exp_I_mul_real (φ : ℝ) :
    star (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) := by
  set e := Complex.exp (Complex.I * (φ : ℂ))
  set en := Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))
  have h1 : e * star e = 1 := exp_I_mul_real_conj φ
  have h2 : e * en = 1 := by
    dsimp [e, en]
    rw [← Complex.exp_add]
    have h0 : Complex.I * (φ : ℂ) + Complex.I * ((-φ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  calc
    star e = star e * (e * en) := by rw [h2, mul_one]
    _ = (e * star e) * en := by ring
    _ = en := by rw [h1, one_mul]

theorem exp_I_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I ∧
    Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
  have hpos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  refine ⟨hpos, ?_⟩
  have hneg := (star_exp_I_mul_real (Real.pi / 2)).symm
  rw [hneg, hpos]
  simp

theorem had2_mul_diag2_mul_had2 (θ : ℝ) :
    had2 * diag2 θ (-θ) * had2 =
      Matrix.of fun i j : Fin 2 =>
        if i = j then (Real.cos θ : ℂ) else Complex.I * (Real.sin θ : ℂ) := by
  have hsqrt_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * (2 : ℂ) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro hc; rw [hc, zero_mul] at h2; norm_num at h2
    rw [← h2]; field_simp [hne]
  have hep : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hem : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have h1 : Complex.exp (-(Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [h1, ← star_exp_I_mul_real θ, hep]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, had2, diag2, Matrix.of_apply,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num <;>
    rw [hep, hem] <;>
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] <;>
    first
    | linear_combination (Real.cos θ : ℂ) * hsqrt_sq
    | linear_combination Complex.I * (Real.sin θ : ℂ) * hsqrt_sq

theorem givens2_factorization {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    let α := u.arg
    let β := v.arg
    let θ := Real.arccos ‖u‖
    diag2 (-α) (β + Real.pi / 2) * (had2 * diag2 θ (-θ) * had2) *
      diag2 0 (α - β - Real.pi / 2) = givens2 u v := by
  intro α β θ
  have hu_le : ‖u‖ ≤ 1 := by
    have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg u]
  have hu_ge : -1 ≤ ‖u‖ := by linarith [norm_nonneg u]
  have hcos : Real.cos θ = ‖u‖ := Real.cos_arccos hu_ge hu_le
  have hsin : Real.sin θ = ‖v‖ := by
    dsimp [θ]
    rw [Real.sin_arccos]
    have hv_sq : 1 - ‖u‖ ^ 2 = ‖v‖ ^ 2 := by linarith
    rw [hv_sq, Real.sqrt_sq (norm_nonneg v)]
  have hu_polar : (‖u‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) = u := by
    dsimp [α]; rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I u
  have hv_polar : (‖v‖ : ℂ) * Complex.exp (Complex.I * (β : ℂ)) = v := by
    dsimp [β]; rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I v
  have hsu_polar : (‖u‖ : ℂ) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) = star u := by
    calc
      (‖u‖ : ℂ) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))
          = star (Complex.exp (Complex.I * (α : ℂ))) * star (‖u‖ : ℂ) := by
            rw [star_exp_I_mul_real, Complex.star_def, Complex.conj_ofReal]; ring
      _ = star ((‖u‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) := (star_mul _ _).symm
      _ = star u := by rw [hu_polar]
  have hsv_polar : (‖v‖ : ℂ) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) = star v := by
    calc
      (‖v‖ : ℂ) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ))
          = star (Complex.exp (Complex.I * (β : ℂ))) * star (‖v‖ : ℂ) := by
            rw [star_exp_I_mul_real, Complex.star_def, Complex.conj_ofReal]; ring
      _ = star ((‖v‖ : ℂ) * Complex.exp (Complex.I * (β : ℂ))) := (star_mul _ _).symm
      _ = star v := by rw [hv_polar]
  rw [had2_mul_diag2_mul_had2, hcos, hsin]
  rcases exp_I_pi_div_two with ⟨hpi_pos, hpi_neg⟩
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, diag2, Matrix.diagonal_apply,
    Matrix.of_apply, givens2]
  fin_cases i <;> fin_cases j <;> norm_num
  · calc
      Complex.exp (-(Complex.I * (α : ℂ))) * (‖u‖ : ℂ)
          = (‖u‖ : ℂ) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) := by
            have : -(Complex.I * (α : ℂ)) = Complex.I * ((-α : ℝ) : ℂ) := by push_cast; ring
            rw [this]; ring
      _ = star u := hsu_polar
  · have hexp :
        Complex.exp (-(Complex.I * (α : ℂ))) *
          Complex.exp (Complex.I * ((α : ℂ) - (β : ℂ) - (Real.pi : ℂ) / 2)) =
        (-Complex.I) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) := by
      calc
        Complex.exp (-(Complex.I * (α : ℂ))) *
            Complex.exp (Complex.I * ((α : ℂ) - (β : ℂ) - (Real.pi : ℂ) / 2))
            = Complex.exp ((Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) +
                (Complex.I * ((-β : ℝ) : ℂ))) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = (-Complex.I) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) := by
              rw [Complex.exp_add, hpi_neg]
    calc
      Complex.exp (-(Complex.I * (α : ℂ))) * (Complex.I * (‖v‖ : ℂ)) *
          Complex.exp (Complex.I * ((α : ℂ) - (β : ℂ) - (Real.pi : ℂ) / 2))
          = (Complex.exp (-(Complex.I * (α : ℂ))) *
              Complex.exp (Complex.I * ((α : ℂ) - (β : ℂ) - (Real.pi : ℂ) / 2))) *
            (Complex.I * (‖v‖ : ℂ)) := by ring
      _ = ((-Complex.I) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ))) *
            (Complex.I * (‖v‖ : ℂ)) := by rw [hexp]
      _ = (-(Complex.I * Complex.I)) *
            ((‖v‖ : ℂ) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ))) := by ring
      _ = star v := by rw [Complex.I_mul_I, neg_neg, one_mul, hsv_polar]
  · have hexp :
        Complex.exp (Complex.I * ((β : ℂ) + (Real.pi : ℂ) / 2)) =
          Complex.I * Complex.exp (Complex.I * (β : ℂ)) := by
      calc
        Complex.exp (Complex.I * ((β : ℂ) + (Real.pi : ℂ) / 2))
            = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (β : ℂ)) := by
              congr 1; push_cast; ring
        _ = Complex.I * Complex.exp (Complex.I * (β : ℂ)) := by
              rw [Complex.exp_add, hpi_pos]
    rw [hexp]
    calc
      (Complex.I * Complex.exp (Complex.I * (β : ℂ))) * (Complex.I * (‖v‖ : ℂ))
          = (Complex.I * Complex.I) * ((‖v‖ : ℂ) * Complex.exp (Complex.I * (β : ℂ))) := by ring
      _ = -v := by rw [Complex.I_mul_I, hv_polar]; ring
  · have hexp :
        Complex.exp (Complex.I * ((β : ℂ) + (Real.pi : ℂ) / 2)) *
          Complex.exp (Complex.I * ((α : ℂ) - (β : ℂ) - (Real.pi : ℂ) / 2)) =
        Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      Complex.exp (Complex.I * ((β : ℂ) + (Real.pi : ℂ) / 2)) * (‖u‖ : ℂ) *
          Complex.exp (Complex.I * ((α : ℂ) - (β : ℂ) - (Real.pi : ℂ) / 2))
          = (‖u‖ : ℂ) * (Complex.exp (Complex.I * ((β : ℂ) + (Real.pi : ℂ) / 2)) *
              Complex.exp (Complex.I * ((α : ℂ) - (β : ℂ) - (Real.pi : ℂ) / 2))) := by ring
      _ = (‖u‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by rw [hexp]
      _ = u := hu_polar

/-- `0`-controlled diagonal gate on wire `i₁ : Fin m₀` applying phases `a, b` on
`0` and `Function.update 0 i₁ 1`, and `0` (`exp 0 = 1`) on all other basis states. -/
def ctrlDiag {m₀ : ℕ} (i₁ : Fin m₀) (a b : ℝ) : Op (Fin m₀) :=
  Matrix.diagonal fun x : Bits (Fin m₀) =>
    Complex.exp (Complex.I *
      ((if x = 0 then a else if x = Function.update (0 : Bits (Fin m₀)) i₁ 1 then b else 0 : ℝ) : ℂ))

theorem isShallowCircuit_ctrlDiag {m₀ : ℕ} (i₁ : Fin m₀) (a b : ℝ) :
    IsShallowCircuit (diagDepth m₀) (ctrlDiag i₁ a b) := by
  have h := isShallowCircuit_diagonal (κ := Fin m₀) fun x =>
    if x = 0 then a else if x = Function.update (0 : Bits (Fin m₀)) i₁ 1 then b else 0
  simpa [ctrlDiag, Fintype.card_fin] using h

theorem singleH_apply {m₀ : ℕ} (i₁ : Fin m₀) (x y : Bits (Fin m₀)) :
    singleH i₁ x y = if (∀ j ≠ i₁, x j = y j) then had2 (x i₁) (y i₁) else 0 := by
  dsimp [singleH, hadamard1, had2]
  rw [embedOp_apply]
  have himg : ∀ j : Fin m₀, j ∉ Finset.univ.image (singleWireEmb i₁) ↔ j ≠ i₁ := by
    intro j
    have hs0 : singleWireEmb i₁ 0 = i₁ := rfl
    simp [hs0, eq_comm]
  have hcond : (∀ j ∉ Finset.univ.image (singleWireEmb i₁), x j = y j) ↔ (∀ j ≠ i₁, x j = y j) := by
    constructor
    · intro h j hj; exact h j ((himg j).mpr hj)
    · intro h j hj; exact h j ((himg j).mp hj)
  have hs0 : singleWireEmb i₁ 0 = i₁ := rfl
  by_cases hc : ∀ j ≠ i₁, x j = y j
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
    simp [hs0]
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]

theorem had2_sq_apply (b₁ b₂ : Fin 2) :
    had2 b₁ 0 * had2 0 b₂ + had2 b₁ 1 * had2 1 b₂ = if b₁ = b₂ then 1 else 0 := by
  have hsqrt_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * (2 : ℂ) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro hc; rw [hc, zero_mul] at h2; norm_num at h2
    rw [← h2]; field_simp [hne]
  dsimp [had2]
  fin_cases b₁ <;> fin_cases b₂ <;> norm_num <;>
    try linear_combination hsqrt_sq

theorem diag_mul_apply {α : Type} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (A : Matrix α α ℂ) (i j : α) :
    (Matrix.diagonal d * A) i j = d i * A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
  · intro h; exact (h (Finset.mem_univ i)).elim

theorem mul_diag_apply {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (d : α → ℂ) (i j : α) :
    (A * Matrix.diagonal d) i j = A i j * d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
  · intro h; exact (h (Finset.mem_univ j)).elim

theorem singleH_mul_diagonal_mul_singleH {m₀ : ℕ} (i₁ : Fin m₀)
    (d : Bits (Fin m₀) → ℂ) (x y : Bits (Fin m₀)) :
    (singleH i₁ * Matrix.diagonal d * singleH i₁) x y =
      if ∀ j ≠ i₁, x j = y j then
        had2 (x i₁) 0 * d (Function.update x i₁ 0) * had2 0 (y i₁) +
          had2 (x i₁) 1 * d (Function.update x i₁ 1) * had2 1 (y i₁)
      else 0 := by
  have hmid :
      (singleH i₁ * Matrix.diagonal d * singleH i₁) x y =
        ∑ z : Bits (Fin m₀), singleH i₁ x z * d z * singleH i₁ z y := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [diag_mul_apply, mul_assoc]
  rw [hmid]
  by_cases hagree : ∀ j ≠ i₁, x j = y j
  · rw [ite_eq_left hagree]
    set z₀ : Bits (Fin m₀) := Function.update x i₁ 0
    set z₁ : Bits (Fin m₀) := Function.update x i₁ 1
    have hz_ne : z₀ ≠ z₁ := by
      intro hc
      have := congrFun hc i₁
      simp [z₀, z₁] at this
    have hsub :
        (∑ z : Bits (Fin m₀), singleH i₁ x z * d z * singleH i₁ z y) =
          ∑ z ∈ ({z₀, z₁} : Finset (Bits (Fin m₀))), singleH i₁ x z * d z * singleH i₁ z y := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      have hnot : ¬ ∀ j ≠ i₁, x j = z j := by
        intro hxz
        apply hz
        rcases Fin.exists_fin_two.mp ⟨z i₁, rfl⟩ with h0 | h1
        · have : z = z₀ := by
            refine funext fun j => ?_
            by_cases hj : j = i₁
            · subst hj; simp [z₀, h0]
            · simp [z₀, Function.update_of_ne hj, (hxz j hj).symm]
          rw [this]; exact Finset.mem_insert_self _ _
        · have : z = z₁ := by
            refine funext fun j => ?_
            by_cases hj : j = i₁
            · subst hj; simp [z₁, h1]
            · simp [z₁, Function.update_of_ne hj, (hxz j hj).symm]
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [singleH_apply i₁ x z, ite_eq_right hnot, zero_mul, zero_mul]
    rw [hsub, Finset.sum_pair hz_ne]
    have hxz₀ : ∀ j ≠ i₁, x j = z₀ j := fun j hj => by simp [z₀, Function.update_of_ne hj]
    have hz₀y : ∀ j ≠ i₁, z₀ j = y j := fun j hj => by
      simp [z₀, Function.update_of_ne hj, hagree j hj]
    have hxz₁ : ∀ j ≠ i₁, x j = z₁ j := fun j hj => by simp [z₁, Function.update_of_ne hj]
    have hz₁y : ∀ j ≠ i₁, z₁ j = y j := fun j hj => by
      simp [z₁, Function.update_of_ne hj, hagree j hj]
    rw [singleH_apply i₁ x z₀, ite_eq_left hxz₀,
      singleH_apply i₁ z₀ y, ite_eq_left hz₀y,
      singleH_apply i₁ x z₁, ite_eq_left hxz₁,
      singleH_apply i₁ z₁ y, ite_eq_left hz₁y]
    have hz₀_i : z₀ i₁ = 0 := by simp [z₀]
    have hz₁_i : z₁ i₁ = 1 := by simp [z₁]
    rw [hz₀_i, hz₁_i]
  · rw [ite_eq_right hagree]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ j ≠ i₁, x j = z j
    · have hzy : ¬ ∀ j ≠ i₁, z j = y j := fun hzy =>
        hagree fun j hj => (hxz j hj).trans (hzy j hj)
      rw [singleH_apply i₁ z y, ite_eq_right hzy, mul_zero]
    · rw [singleH_apply i₁ x z, ite_eq_right hxz, zero_mul, zero_mul]

theorem ctrlDiag_five_factor {m₀ : ℕ} (i₁ : Fin m₀) (φ₁ ψ₁ θ ψ₃ : ℝ) :
    ctrlDiag i₁ φ₁ ψ₁ * (singleH i₁ * ctrlDiag i₁ θ (-θ) * singleH i₁) * ctrlDiag i₁ 0 ψ₃ =
      twoLevelMat (0 : Bits (Fin m₀)) (Function.update (0 : Bits (Fin m₀)) i₁ 1)
        (diag2 φ₁ ψ₁ * (had2 * diag2 θ (-θ) * had2) * diag2 0 ψ₃) := by
  set e₁ : Bits (Fin m₀) := Function.update (0 : Bits (Fin m₀)) i₁ 1
  have h0_ne_e₁ : (0 : Bits (Fin m₀)) ≠ e₁ := by
    intro hc
    have := congrFun hc i₁
    simp [e₁] at this
  have h2_entry : ∀ b₁ b₂ : Fin 2,
      (diag2 φ₁ ψ₁ * (had2 * diag2 θ (-θ) * had2) * diag2 0 ψ₃) b₁ b₂ =
        Complex.exp (Complex.I * ((if b₁ = 0 then φ₁ else ψ₁ : ℝ) : ℂ)) *
          (had2 b₁ 0 * Complex.exp (Complex.I * (θ : ℂ)) * had2 0 b₂ +
            had2 b₁ 1 * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * had2 1 b₂) *
          Complex.exp (Complex.I * ((if b₂ = 0 then 0 else ψ₃ : ℝ) : ℂ)) := by
    intro b₁ b₂
    dsimp [diag2]
    rw [mul_diag_apply, diag_mul_apply]
    congr 1
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two,
      diag_mul_apply, diag_mul_apply]
    norm_num
    ring
  ext x y
  dsimp [ctrlDiag]
  rw [mul_diag_apply, diag_mul_apply,
    singleH_mul_diagonal_mul_singleH]
  by_cases hagree : ∀ j ≠ i₁, x j = y j
  · rw [ite_eq_left hagree]
    by_cases hzero : ∀ j ≠ i₁, x j = 0
    · have hy_zero : ∀ j ≠ i₁, y j = 0 := fun j hj => (hagree j hj).symm.trans (hzero j hj)
      have hupd0 : Function.update x i₁ 0 = 0 := by
        refine funext fun j => ?_
        by_cases hj : j = i₁
        · subst hj; simp
        · simp [Function.update_of_ne hj, hzero j hj]
      have hupd1 : Function.update x i₁ 1 = e₁ := by
        refine funext fun j => ?_
        by_cases hj : j = i₁
        · subst hj; simp [e₁]
        · simp [e₁, Function.update_of_ne hj, hzero j hj]
      rw [hupd0, hupd1, ite_eq_left rfl, ite_eq_right h0_ne_e₁.symm, ite_eq_left rfl]
      have hx_char : ∀ w : Bits (Fin m₀), (∀ j ≠ i₁, w j = 0) →
          (if w i₁ = 0 then (0 : Bits (Fin m₀)) else e₁) = w := by
        intro w hw
        rcases Fin.exists_fin_two.mp ⟨w i₁, rfl⟩ with h0 | h1
        · rw [ite_eq_left h0]
          refine funext fun j => ?_
          by_cases hj : j = i₁
          · subst hj; exact h0.symm
          · exact (hw j hj).symm
        · have h10 : w i₁ ≠ 0 := by rw [h1]; decide
          rw [ite_eq_right h10]
          refine funext fun j => ?_
          by_cases hj : j = i₁
          · subst hj; simp [e₁, h1]
          · simp [e₁, Function.update_of_ne hj, hw j hj]
      rcases Fin.exists_fin_two.mp ⟨x i₁, rfl⟩ with hx0 | hx1 <;>
        rcases Fin.exists_fin_two.mp ⟨y i₁, rfl⟩ with hy0 | hy1
      · have hx_eq : x = 0 := by have := hx_char x hzero; simpa [hx0] using this.symm
        have hy_eq : y = 0 := by have := hx_char y hy_zero; simpa [hy0] using this.symm
        rw [hx_eq, hy_eq, twoLevelMat_pp]
        have hxi : (0 : Bits (Fin m₀)) i₁ = 0 := rfl
        rw [hxi, h2_entry 0 0]
        simp
      · have hx_eq : x = 0 := by have := hx_char x hzero; simpa [hx0] using this.symm
        have hy_eq : y = e₁ := by have := hx_char y hy_zero; simpa [hy1] using this.symm
        rw [hx_eq, hy_eq, twoLevelMat_pq h0_ne_e₁]
        have hxi : (0 : Bits (Fin m₀)) i₁ = 0 := rfl
        have hyi : e₁ i₁ = 1 := by simp [e₁]
        rw [hxi, hyi, h2_entry 0 1]
        have he₁_eq : e₁ = Function.update (0 : Bits (Fin m₀)) i₁ 1 := rfl
        simp [h0_ne_e₁.symm, ← he₁_eq]
      · have hx_eq : x = e₁ := by have := hx_char x hzero; simpa [hx1] using this.symm
        have hy_eq : y = 0 := by have := hx_char y hy_zero; simpa [hy0] using this.symm
        rw [hx_eq, hy_eq, twoLevelMat_qp h0_ne_e₁]
        have hxi : e₁ i₁ = 1 := by simp [e₁]
        have hyi : (0 : Bits (Fin m₀)) i₁ = 0 := rfl
        rw [hxi, hyi, h2_entry 1 0]
        have he₁_eq : e₁ = Function.update (0 : Bits (Fin m₀)) i₁ 1 := rfl
        simp [h0_ne_e₁.symm, ← he₁_eq]
      · have hx_eq : x = e₁ := by have := hx_char x hzero; simpa [hx1] using this.symm
        have hy_eq : y = e₁ := by have := hx_char y hy_zero; simpa [hy1] using this.symm
        rw [hx_eq, hy_eq, twoLevelMat_qq h0_ne_e₁]
        have hxi : e₁ i₁ = 1 := by simp [e₁]
        rw [hxi, h2_entry 1 1]
        have he₁_eq : e₁ = Function.update (0 : Bits (Fin m₀)) i₁ 1 := rfl
        simp [h0_ne_e₁.symm, ← he₁_eq]
    · push Not at hzero
      rcases hzero with ⟨j₀, hj₀_ne, hj₀_nz⟩
      have hy_nz : y j₀ ≠ 0 := by rw [← hagree j₀ hj₀_ne]; exact hj₀_nz
      have hne0 : ∀ w : Bits (Fin m₀), w j₀ ≠ 0 → w ≠ 0 ∧ w ≠ e₁ := by
        intro w hw
        refine ⟨fun hc => hw (congrFun hc j₀), fun hc => hw ?_⟩
        have := congrFun hc j₀
        simpa [e₁, Function.update_of_ne hj₀_ne] using this
      rcases hne0 x hj₀_nz with ⟨hx_ne0, hx_nee⟩
      rcases hne0 y hy_nz with ⟨hy_ne0, hy_nee⟩
      rcases hne0 (Function.update x i₁ 0) (by simpa [Function.update_of_ne hj₀_ne] using hj₀_nz)
        with ⟨hu0_ne0, hu0_nee⟩
      rcases hne0 (Function.update x i₁ 1) (by simpa [Function.update_of_ne hj₀_ne] using hj₀_nz)
        with ⟨hu1_ne0, hu1_nee⟩
      rw [ite_eq_right hx_ne0, ite_eq_right hx_nee,
        ite_eq_right hy_ne0, ite_eq_right hy_nee,
        ite_eq_right hu0_ne0, ite_eq_right hu0_nee,
        ite_eq_right hu1_ne0, ite_eq_right hu1_nee]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one]
      rw [had2_sq_apply, twoLevelMat_row_other hx_ne0 hx_nee]
      have hiff : (x i₁ = y i₁) ↔ (x = y) := by
        constructor
        · intro hi
          refine funext fun j => ?_
          by_cases hj : j = i₁
          · subst hj; exact hi
          · exact hagree j hj
        · intro hxy; exact congrFun hxy i₁
      by_cases hxy : x = y
      · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy]
      · rw [ite_eq_right (mt hiff.mp hxy), ite_eq_right hxy]
  · rw [ite_eq_right hagree, mul_zero, zero_mul]
    have hxy : x ≠ y := fun hc => hagree fun j _ => congrFun hc j
    by_cases hx_in : x = 0 ∨ x = e₁
    · have hy_not0 : y ≠ 0 := by
        intro hy0; apply hagree; intro j hj
        rcases hx_in with rfl | rfl
        · simp [hy0]
        · simp [e₁, hy0, Function.update_of_ne hj]
      have hy_note : y ≠ e₁ := by
        intro hye; apply hagree; intro j hj
        rcases hx_in with rfl | rfl
        · simp [e₁, hye, Function.update_of_ne hj]
        · simp [hye]
      rw [twoLevelMat_col_other hy_not0 hy_note, ite_eq_right hxy]
    · push Not at hx_in
      rw [twoLevelMat_row_other hx_in.1 hx_in.2, ite_eq_right hxy]

theorem isShallowCircuit_twoLevel_zero_single {m₀ : ℕ} (i₁ : Fin m₀)
    {u v : ℂ} (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    IsShallowCircuit (3 * diagDepth m₀ + 2)
      (twoLevelMat (0 : Bits (Fin m₀)) (Function.update (0 : Bits (Fin m₀)) i₁ 1)
        (givens2 u v)) := by
  let α := u.arg
  let β := v.arg
  let θ := Real.arccos ‖u‖
  have hfact := givens2_factorization huv
  dsimp only at hfact
  rw [← hfact, ← ctrlDiag_five_factor i₁ (-α) (β + Real.pi / 2) θ (α - β - Real.pi / 2)]
  have h1 := isShallowCircuit_ctrlDiag i₁ (-α) (β + Real.pi / 2)
  have h2 := isShallowCircuit_singleH (ι := Fin m₀) i₁
  have h3 := isShallowCircuit_ctrlDiag i₁ θ (-θ)
  have h5 := isShallowCircuit_ctrlDiag i₁ 0 (α - β - Real.pi / 2)
  exact ((h1.mul ((h2.mul h3).mul h2)).mul h5).mono (by omega)

/-- Product of single-wire `X` flips over a list of wires. -/
def alignFlipList {m₀ : ℕ} : List (Fin m₀) → Equiv.Perm (Bits (Fin m₀))
  | [] => 1
  | i :: rest => flipWirePerm i * alignFlipList rest

theorem isShallowCircuit_alignFlipList {m₀ : ℕ} :
    ∀ l : List (Fin m₀),
      IsShallowCircuit l.length (permOp (alignFlipList l)) ∧
      IsShallowCircuit l.length (permOp (alignFlipList l)⁻¹)
  | [] => by simp [alignFlipList, permOp_one, isShallowCircuit_zero_one]
  | i :: rest => by
      have ih := isShallowCircuit_alignFlipList rest
      have hf := isShallowCircuit_flipWirePerm i
      constructor
      · dsimp [alignFlipList]
        rw [permOp_mul]
        simpa [List.length_cons, Nat.add_comm] using hf.mul ih.1
      · dsimp [alignFlipList]
        rw [_root_.mul_inv_rev, flipWirePerm_inv, permOp_mul]
        simpa [List.length_cons] using ih.2.mul hf

theorem alignFlipList_apply {m₀ : ℕ} :
    ∀ {l : List (Fin m₀)}, l.Nodup → ∀ (x : Bits (Fin m₀)) (j : Fin m₀),
      alignFlipList l x j = if j ∈ l then flipBit (x j) else x j
  | [], _, x, j => by simp [alignFlipList]
  | i :: rest, hnd, x, j => by
      rcases List.nodup_cons.mp hnd with ⟨hi_not, hrest_nd⟩
      change flipWirePerm i (alignFlipList rest x) j = _
      by_cases hji : j = i
      · subst hji
        have hrest_i := alignFlipList_apply hrest_nd x j
        rw [ite_eq_right hi_not] at hrest_i
        simp [flipWirePerm, hrest_i]
      · simp [flipWirePerm, alignFlipList_apply hrest_nd x j, hji]

/-- Product of `CNOT(i₁ → j)` gates from a fixed control wire `i₁` to a list of targets. -/
def alignCnotList {m₀ : ℕ} (i₁ : Fin m₀) :
    ∀ (l : List (Fin m₀)), (∀ j ∈ l, i₁ ≠ j) → Equiv.Perm (Bits (Fin m₀))
  | [], _ => 1
  | j :: rest, h =>
      cnotPerm i₁ j (h j List.mem_cons_self) *
        alignCnotList i₁ rest (fun k hk => h k (List.mem_cons_of_mem j hk))

theorem isShallowCircuit_alignCnotList {m₀ : ℕ} (i₁ : Fin m₀) :
    ∀ (l : List (Fin m₀)) (h : ∀ j ∈ l, i₁ ≠ j),
      IsShallowCircuit l.length (permOp (alignCnotList i₁ l h)) ∧
      IsShallowCircuit l.length (permOp (alignCnotList i₁ l h)⁻¹)
  | [], _ => by simp [alignCnotList, permOp_one, isShallowCircuit_zero_one]
  | j :: rest, h => by
      have ih := isShallowCircuit_alignCnotList i₁ rest
        (fun k hk => h k (List.mem_cons_of_mem j hk))
      have hc := isShallowCircuit_cnotPerm i₁ j (h j List.mem_cons_self)
      constructor
      · dsimp [alignCnotList]
        rw [permOp_mul]
        simpa [List.length_cons, Nat.add_comm] using hc.mul ih.1
      · dsimp [alignCnotList]
        rw [_root_.mul_inv_rev, cnotPerm_inv, permOp_mul]
        simpa [List.length_cons] using ih.2.mul hc

theorem alignCnotList_zero {m₀ : ℕ} (i₁ : Fin m₀) :
    ∀ (l : List (Fin m₀)) (h : ∀ j ∈ l, i₁ ≠ j),
      alignCnotList i₁ l h (0 : Bits (Fin m₀)) = 0
  | [], _ => rfl
  | j :: rest, h => by
      change cnotPerm i₁ j (h j List.mem_cons_self)
        (alignCnotList i₁ rest (fun k hk => h k (List.mem_cons_of_mem j hk)) 0) = 0
      rw [alignCnotList_zero i₁ rest]
      rfl

theorem alignCnotList_one {m₀ : ℕ} (i₁ : Fin m₀) :
    ∀ {l : List (Fin m₀)}, l.Nodup → ∀ (h : ∀ j ∈ l, i₁ ≠ j)
      {y : Bits (Fin m₀)}, y i₁ = 1 →
      alignCnotList i₁ l h y i₁ = 1 ∧
      ∀ k ≠ i₁, alignCnotList i₁ l h y k = if k ∈ l then flipBit (y k) else y k
  | [], _, _, y, hy => ⟨hy, fun k _ => by simp [alignCnotList]⟩
  | j :: rest, hnd, h, y, hy => by
      rcases List.nodup_cons.mp hnd with ⟨hj_not, hrest_nd⟩
      have hrest := fun k hk => h k (List.mem_cons_of_mem j hk)
      rcases alignCnotList_one i₁ hrest_nd hrest hy with ⟨hy'_i₁, hy'_other⟩
      have hij : i₁ ≠ j := h j List.mem_cons_self
      refine ⟨?_, ?_⟩
      · change cnotPerm i₁ j hij (alignCnotList i₁ rest hrest y) i₁ = 1
        dsimp [cnotPerm]
        rw [ite_eq_left hy'_i₁, Function.update_of_ne hij, hy'_i₁]
      · intro k hk
        change cnotPerm i₁ j hij (alignCnotList i₁ rest hrest y) k = _
        dsimp [cnotPerm]
        rw [ite_eq_left hy'_i₁]
        by_cases hkj : k = j
        · subst hkj
          have hrest_j := hy'_other k hk
          rw [ite_eq_right hj_not] at hrest_j
          simp [hrest_j]
        · rw [Function.update_of_ne hkj, hy'_other k hk]
          simp [hkj]

/-- Two-qubit depth bound for an arbitrary two-level Givens gate on `m₀` qubits. -/
def givensDepth (m₀ : ℕ) : ℕ :=
  4 * m₀ + 3 * diagDepth m₀ + 2

theorem isShallowCircuit_twoLevel_givens2 {m₀ : ℕ} {p q : Bits (Fin m₀)} (hpq : p ≠ q)
    {u v : ℂ} (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    IsShallowCircuit (givensDepth m₀) (twoLevelMat p q (givens2 u v)) := by
  have hdiff : ∃ i₁ : Fin m₀, p i₁ ≠ q i₁ := by
    by_contra hc
    push Not at hc
    exact hpq (funext hc)
  rcases hdiff with ⟨i₁, hi₁⟩
  let S₁ : Finset (Fin m₀) := Finset.univ.filter fun j : Fin m₀ => p j = 1
  let l₁ : List (Fin m₀) := S₁.toList
  have hl₁_nd : l₁.Nodup := S₁.nodup_toList
  have hl₁_len : l₁.length ≤ m₀ := by
    rw [Finset.length_toList]; simpa using Finset.card_le_univ S₁
  let σ₁ := alignFlipList l₁
  have hσ₁ := isShallowCircuit_alignFlipList l₁
  have hσ₁_p : σ₁ p = 0 := by
    refine funext fun j => ?_
    change alignFlipList l₁ p j = 0
    rw [alignFlipList_apply hl₁_nd]
    rcases Fin.exists_fin_two.mp ⟨p j, rfl⟩ with h0 | h1
    · have hnot : j ∉ l₁ := by simp [l₁, S₁, h0]
      rw [ite_eq_right hnot, h0]
    · have hmem : j ∈ l₁ := by simp [l₁, S₁, h1]
      rw [ite_eq_left hmem, h1]; rfl
  set q₁ : Bits (Fin m₀) := σ₁ q
  have hq₁_i₁ : q₁ i₁ = 1 := by
    change alignFlipList l₁ q i₁ = 1
    rw [alignFlipList_apply hl₁_nd]
    rcases Fin.exists_fin_two.mp ⟨p i₁, rfl⟩ with hp0 | hp1 <;>
      rcases Fin.exists_fin_two.mp ⟨q i₁, rfl⟩ with hq0 | hq1
    · exact (hi₁ (hp0.trans hq0.symm)).elim
    · have hnot : i₁ ∉ l₁ := by simp [l₁, S₁, hp0]
      rw [ite_eq_right hnot, hq1]
    · have hmem : i₁ ∈ l₁ := by simp [l₁, S₁, hp1]
      rw [ite_eq_left hmem, hq0]; rfl
    · exact (hi₁ (hp1.trans hq1.symm)).elim
  let S₂ : Finset (Fin m₀) := Finset.univ.filter fun j : Fin m₀ => i₁ ≠ j ∧ q₁ j = 1
  let l₂ : List (Fin m₀) := S₂.toList
  have hl₂_nd : l₂.Nodup := S₂.nodup_toList
  have hl₂_len : l₂.length ≤ m₀ := by
    rw [Finset.length_toList]; simpa using Finset.card_le_univ S₂
  have hl₂_ne : ∀ j ∈ l₂, i₁ ≠ j := by
    intro j hj
    rw [Finset.mem_toList, Finset.mem_filter] at hj
    exact hj.2.1
  let σ₂ := alignCnotList i₁ l₂ hl₂_ne
  have hσ₂ := isShallowCircuit_alignCnotList i₁ l₂ hl₂_ne
  let σ := σ₂ * σ₁
  have hσ_p : σ p = 0 := by
    change σ₂ (σ₁ p) = 0
    rw [hσ₁_p]
    exact alignCnotList_zero i₁ l₂ hl₂_ne
  have hσ_q : σ q = Function.update (0 : Bits (Fin m₀)) i₁ 1 := by
    change alignCnotList i₁ l₂ hl₂_ne q₁ = _
    rcases alignCnotList_one i₁ hl₂_nd hl₂_ne hq₁_i₁ with ⟨h_i₁, h_other⟩
    refine funext fun k => ?_
    by_cases hk : k = i₁
    · subst hk; simp [h_i₁]
    · rw [h_other k hk, Function.update_of_ne hk]
      change _ = (0 : Fin 2)
      rcases Fin.exists_fin_two.mp ⟨q₁ k, rfl⟩ with h0 | h1
      · have hnot : k ∉ l₂ := by simp [l₂, S₂, h0]
        rw [ite_eq_right hnot, h0]
      · have hmem : k ∈ l₂ := by simp [l₂, S₂, Ne.symm hk, h1]
        rw [ite_eq_left hmem, h1]; rfl
  have hconj := permOp_conj_twoLevelMat σ p q (givens2 u v)
  rw [hσ_p, hσ_q] at hconj
  rw [← hconj]
  have hperm : IsShallowCircuit (2 * m₀) (permOp σ) := by
    dsimp [σ]
    rw [permOp_mul]
    exact (hσ₂.1.mul hσ₁.1).mono (by omega)
  have hperm_inv : IsShallowCircuit (2 * m₀) (permOp σ⁻¹) := by
    dsimp [σ]
    rw [_root_.mul_inv_rev, permOp_mul]
    exact (hσ₁.2.mul hσ₂.2).mono (by omega)
  have hcore := isShallowCircuit_twoLevel_zero_single i₁ huv
  exact ((hperm_inv.mul hcore).mul hperm).mono (by dsimp [givensDepth]; omega)

theorem unitary_row_zero_of_col_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A ∈ Matrix.unitaryGroup α ℂ) (p : α)
    (hcol : ∀ x : α, x ≠ p → A x p = 0) :
    ‖A p p‖ ^ 2 = 1 ∧ ∀ y : α, y ≠ p → A p y = 0 := by
  have hleft : Aᴴ * A = 1 := by
    have h1 := hA
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h1
    exact h1
  have hright : A * Aᴴ = 1 := by
    have h2 := hA
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h2
    exact h2
  have hdiag_norm : ‖A p p‖ ^ 2 = 1 := by
    have hpp := congrFun (congrFun hleft p) p
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single p] at hpp
    · simp only [Matrix.conjTranspose_apply] at hpp
      have hsq : star (A p p) * A p p = ((‖A p p‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [hsq] at hpp
      exact Complex.ofReal_injective (by simpa using hpp)
    · intro x _ hxp
      simp [Matrix.conjTranspose_apply, hcol x hxp]
    · intro h; exact (h (Finset.mem_univ p)).elim
  refine ⟨hdiag_norm, fun y hyp => ?_⟩
  have hrow := congrFun (congrFun hright p) p
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hrow
  have hrow_real : (∑ z : α, ‖A p z‖ ^ 2) = 1 := by
    have hcast : ((∑ z : α, ‖A p z‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      rw [← hrow]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    exact Complex.ofReal_injective (by simpa using hcast)
  have hsplit := Finset.add_sum_erase Finset.univ (fun z : α => ‖A p z‖ ^ 2) (Finset.mem_univ p)
  rw [hrow_real, hdiag_norm] at hsplit
  have hrest_zero : (∑ z ∈ Finset.univ.erase p, ‖A p z‖ ^ 2) = 0 := by linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg ‖A p z‖).mp hrest_zero
  have hy_sq := hall_zero y (Finset.mem_erase.mpr ⟨hyp, Finset.mem_univ y⟩)
  have hy_norm : ‖A p y‖ = 0 := by nlinarith [norm_nonneg (A p y)]
  exact norm_eq_zero.mp hy_norm

/-- Upper bound `(2^{m₀})^2 * givensDepth m₀ + diagDepth m₀` on the two-qubit depth of
an arbitrary `m₀`-qubit unitary matrix. -/
def univDepth (m₀ : ℕ) : ℕ :=
  (2 ^ m₀) * (2 ^ m₀) * givensDepth m₀ + diagDepth m₀

/-- Every `m₀`-qubit unitary matrix `W ∈ U(2^{m₀})` compiles exactly into a two-qubit
circuit of depth at most `univDepth m₀`. -/
theorem isShallowCircuit_univ (m₀ : ℕ) {W : Op (Fin m₀)}
    (hW : W ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ) :
    IsShallowCircuit (univDepth m₀) W := by
  let M : ℕ := Fintype.card (Bits (Fin m₀))
  have hM_eq : M = 2 ^ m₀ := by
    dsimp [M]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let enum : Fin M ≃ Bits (Fin m₀) := (Fintype.equivFin (Bits (Fin m₀))).symm
  let ClearedBefore (A : Op (Fin m₀)) (K : ℕ) : Prop :=
    ∀ c : Fin M, c.val < K → ∀ r : Fin M, r ≠ c →
      A (enum c) (enum r) = 0 ∧ A (enum r) (enum c) = 0
  let ColZeroBelow (A : Op (Fin m₀)) (k : Fin M) (t : ℕ) : Prop :=
    ∀ r : Fin M, k.val < r.val → r.val < t → A (enum r) (enum k) = 0
  have hstep_below :
      ∀ (k : Fin M) (A₀ : Op (Fin m₀)),
        A₀ ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ →
        ClearedBefore A₀ k.val →
        ∀ t : ℕ, t ≤ M →
          ∃ (Q A : Op (Fin m₀)),
            Q ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ ∧
            A ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ ∧
            A₀ = Q * A ∧
            IsShallowCircuit (t * givensDepth m₀) Q ∧
            ClearedBefore A k.val ∧
            ColZeroBelow A k t := by
    intro k A₀ hA₀ hcl₀ t ht
    induction t with
    | zero =>
        refine ⟨1, A₀, Submonoid.one_mem _, hA₀, (one_mul A₀).symm, ?_, hcl₀, ?_⟩
        · simpa using (isShallowCircuit_zero_one : IsShallowCircuit 0 (1 : Op (Fin m₀)))
        · intro r _ hr0; omega
    | succ t ih =>
        rcases ih (by omega) with ⟨Q, A, hQ, hA, hfac, hQ_circ, hcl, hbelow⟩
        let r₀ : Fin M := ⟨t, ht⟩
        by_cases hkt : k.val < t
        · by_cases hb0 : A (enum r₀) (enum k) = 0
          · refine ⟨Q, A, hQ, hA, hfac, hQ_circ.mono (by rw [Nat.succ_mul]; omega), hcl, ?_⟩
            intro r hkr hrt
            by_cases hrt' : r.val < t
            · exact hbelow r hkr hrt'
            · have hr_val : r.val = t := by omega
              have hr_eq : r = r₀ := Fin.ext hr_val
              rw [hr_eq]; exact hb0
          · set a : ℂ := A (enum k) (enum k)
            set b : ℂ := A (enum r₀) (enum k)
            set s : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
            have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
            have hsum_pos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg ‖a‖]
            have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
            have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
            have hs_sq : s ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
            let u : ℂ := a / (s : ℂ)
            let v : ℂ := b / (s : ℂ)
            have huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
              have hu_n : ‖u‖ = ‖a‖ / s := by
                dsimp [u]; rw [norm_div, Complex.norm_of_nonneg (le_of_lt hs_pos)]
              have hv_n : ‖v‖ = ‖b‖ / s := by
                dsimp [v]; rw [norm_div, Complex.norm_of_nonneg (le_of_lt hs_pos)]
              rw [hu_n, hv_n, div_pow, div_pow, ← add_div, ← hs_sq]
              exact div_self (pow_ne_zero 2 (ne_of_gt hs_pos))
            have hkr_ne : enum k ≠ enum r₀ := fun hc => by
              have : k = r₀ := enum.injective hc
              have : k.val = t := congrArg Fin.val this
              omega
            let G : Op (Fin m₀) := twoLevelMat (enum k) (enum r₀) (givens2 u v)
            have hG_unit : G ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ :=
              twoLevelMat_mem_unitaryGroup hkr_ne (givens2_mem_unitaryGroup huv)
            have huv_adj : ‖star u‖ ^ 2 + ‖-v‖ ^ 2 = 1 := by
              simpa [norm_star, norm_neg] using huv
            have hG_adj_eq : Gᴴ = twoLevelMat (enum k) (enum r₀) (givens2 (star u) (-v)) := by
              dsimp [G]
              rw [twoLevelMat_conjTranspose hkr_ne, givens2_conjTranspose]
              congr 2
            have hG_adj_circ : IsShallowCircuit (givensDepth m₀) Gᴴ := by
              rw [hG_adj_eq]
              exact isShallowCircuit_twoLevel_givens2 hkr_ne huv_adj
            have hG_adj_unit : Gᴴ ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ := by
              rw [hG_adj_eq]
              exact twoLevelMat_mem_unitaryGroup hkr_ne (givens2_mem_unitaryGroup huv_adj)
            have hG_cancel : Gᴴ * G = 1 := by
              have h1 := hG_unit
              rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h1
              exact h1
            let Q' : Op (Fin m₀) := Q * Gᴴ
            let A' : Op (Fin m₀) := G * A
            have hfac' : A₀ = Q' * A' := by
              dsimp [Q', A']
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ G A, hG_cancel, one_mul, hfac]
            have hA'_zero : A' (enum r₀) (enum k) = 0 := by
              dsimp [A', G]
              rw [twoLevelMat_mul_row_q hkr_ne]
              have hg10 : givens2 u v 1 0 = -v := by simp [givens2]
              have hg11 : givens2 u v 1 1 = u := by simp [givens2]
              rw [hg10, hg11]
              change -(b / (s : ℂ)) * a + (a / (s : ℂ)) * b = 0
              ring
            refine ⟨Q', A', Submonoid.mul_mem _ hQ hG_adj_unit, Submonoid.mul_mem _ hG_unit hA,
              hfac', ?_, ?_, ?_⟩
            · rw [Nat.succ_mul]
              exact hQ_circ.mul hG_adj_circ
            · intro c hck r hrc
              have hck_ne : enum c ≠ enum k := fun hc => by
                have := congrArg Fin.val (enum.injective hc); omega
              have hcr₀_ne : enum c ≠ enum r₀ := fun hc => by
                have : c.val = t := congrArg Fin.val (enum.injective hc); omega
              refine ⟨?_, ?_⟩
              · dsimp [A', G]
                rw [twoLevelMat_mul_row_other hck_ne hcr₀_ne]
                exact (hcl c hck r hrc).1
              · by_cases hrk : r = k
                · subst r
                  dsimp [A', G]
                  rw [twoLevelMat_mul_row_p hkr_ne]
                  have h1 : A (enum k) (enum c) = 0 :=
                    (hcl c hck k (fun hc => by have := congrArg Fin.val hc; omega)).2
                  have h2 : A (enum r₀) (enum c) = 0 :=
                    (hcl c hck r₀ (fun hc => by have : t = c.val := congrArg Fin.val hc; omega)).2
                  rw [h1, h2, mul_zero, mul_zero, add_zero]
                · by_cases hrr₀ : r = r₀
                  · subst r
                    dsimp [A', G]
                    rw [twoLevelMat_mul_row_q hkr_ne]
                    have h1 : A (enum k) (enum c) = 0 :=
                      (hcl c hck k (fun hc => by have := congrArg Fin.val hc; omega)).2
                    have h2 : A (enum r₀) (enum c) = 0 :=
                      (hcl c hck r₀ (fun hc => by have : t = c.val := congrArg Fin.val hc; omega)).2
                    rw [h1, h2, mul_zero, mul_zero, add_zero]
                  · have hrk' : enum r ≠ enum k := fun hc => hrk (enum.injective hc)
                    have hrr₀' : enum r ≠ enum r₀ := fun hc => hrr₀ (enum.injective hc)
                    dsimp [A', G]
                    rw [twoLevelMat_mul_row_other hrk' hrr₀']
                    exact (hcl c hck r hrc).2
            · intro r hkr hrt
              by_cases hrt' : r.val < t
              · have hrk' : enum r ≠ enum k := fun hc => by
                  have := congrArg Fin.val (enum.injective hc); omega
                have hrr₀' : enum r ≠ enum r₀ := fun hc => by
                  have : r.val = t := congrArg Fin.val (enum.injective hc); omega
                dsimp [A', G]
                rw [twoLevelMat_mul_row_other hrk' hrr₀']
                exact hbelow r hkr hrt'
              · have hr_val : r.val = t := by omega
                have hr_eq : r = r₀ := Fin.ext hr_val
                rw [hr_eq]; exact hA'_zero
        · refine ⟨Q, A, hQ, hA, hfac, hQ_circ.mono (by rw [Nat.succ_mul]; omega), hcl, ?_⟩
          intro r hkr hrt
          omega
  have hcols :
      ∀ K : ℕ, K ≤ M →
        ∃ (P A : Op (Fin m₀)),
          P ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ ∧
          A ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ ∧
          W = P * A ∧
          IsShallowCircuit (K * M * givensDepth m₀) P ∧
          ClearedBefore A K := by
    intro K hK
    induction K with
    | zero =>
        refine ⟨1, W, Submonoid.one_mem _, hW, (one_mul W).symm, ?_, ?_⟩
        · simpa using (isShallowCircuit_zero_one : IsShallowCircuit 0 (1 : Op (Fin m₀)))
        · intro c hc; omega
    | succ K ih =>
        rcases ih (by omega) with ⟨P, A₀, hP, hA₀, hW_eq, hP_circ, hcl₀⟩
        let k : Fin M := ⟨K, hK⟩
        have hk_val : k.val = K := rfl
        rcases hstep_below k A₀ hA₀ hcl₀ M (le_refl M) with
          ⟨Q, A, hQ, hA, hA₀_eq, hQ_circ, hcl, hbelow⟩
        have hcol_k : ∀ x : Bits (Fin m₀), x ≠ enum k → A x (enum k) = 0 := by
          intro x hx
          set r : Fin M := enum.symm x
          have hr_x : enum r = x := enum.apply_symm_apply x
          have hrk : r ≠ k := fun hc => hx (by rw [← hr_x, hc])
          rw [← hr_x]
          by_cases hrlt : r.val < k.val
          · exact (hcl r hrlt k hrk.symm).1
          · have hklt : k.val < r.val := by
              have hne_val : r.val ≠ k.val := fun hc => hrk (Fin.ext hc)
              omega
            exact hbelow r hklt r.isLt
        have hrow_k := (unitary_row_zero_of_col_zero hA (enum k) hcol_k).2
        refine ⟨P * Q, A, Submonoid.mul_mem _ hP hQ, hA, ?_, ?_, ?_⟩
        · rw [Matrix.mul_assoc, ← hA₀_eq, hW_eq]
        · have hm := hP_circ.mul hQ_circ
          exact hm.mono (by rw [Nat.succ_mul, Nat.add_mul])
        · intro c hc r hrc
          by_cases hc' : c.val < K
          · exact hcl c hc' r hrc
          · have hck : c = k := Fin.ext (by omega)
            subst c
            have hre : enum r ≠ enum k := fun heq => hrc (enum.injective heq)
            exact ⟨hrow_k (enum r) hre, hcol_k (enum r) hre⟩
  rcases hcols M (le_refl M) with ⟨P, D, _, hD_unit, hW_eq, hP_circ, hD_clear⟩
  have hD_off : ∀ x y : Bits (Fin m₀), x ≠ y → D x y = 0 := by
    intro x y hxy
    set c := enum.symm x
    set r := enum.symm y
    have hcx : enum c = x := enum.apply_symm_apply x
    have hry : enum r = y := enum.apply_symm_apply y
    have hrc : r ≠ c := fun hc => hxy (by rw [← hcx, ← hry, hc])
    rw [← hcx, ← hry]
    exact (hD_clear c c.isLt r hrc).1
  have hD_eq : D = Matrix.diagonal fun x : Bits (Fin m₀) =>
      Complex.exp (Complex.I * ((D x x).arg : ℂ)) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq]
      have hcol : ∀ z : Bits (Fin m₀), z ≠ x → D z x = 0 := fun z hzx => hD_off z x hzx
      have hnorm_sq := (unitary_row_zero_of_col_zero hD_unit x hcol).1
      have hnorm : ‖D x x‖ = 1 := by
        nlinarith [norm_nonneg (D x x)]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (D x x)
      rw [hnorm, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at hpolar
      exact hpolar.symm
    · rw [hD_off x y hxy, Matrix.diagonal_apply_ne _ hxy]
  have hD_circ : IsShallowCircuit (diagDepth m₀) D := by
    rw [hD_eq]
    simpa [Fintype.card_fin] using
      (isShallowCircuit_diagonal fun x : Bits (Fin m₀) => (D x x).arg)
  rw [hW_eq]
  have htot := hP_circ.mul hD_circ
  rw [hM_eq] at htot
  exact htot

end TruthMines.Results.MagicHierarchyGaugedCollapse

module

public import TruthMines.Results.OddFuglede.Lock
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Algebraic outer-cut projectors and characteristic-two rank preservation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function Polynomial

section IdempotentCharpoly

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

lemma scaled_idempotent_charpoly (M : Matrix n n K) {c : K} (hc : c ≠ 0)
    (hM : M * M = c • M) :
    M.charpoly = (X - C c) ^ M.rank * X ^ (Fintype.card n - M.rank) := by
  let E : Matrix n n K := c⁻¹ • M
  have hEE : E * E = E := by
    dsimp [E]
    rw [Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc, mul_one]
  let f := E.mulVecLin
  have hff : ∀ v, f (f v) = f v := fun v => by
    change E.mulVec (E.mulVec v) = E.mulVec v
    rw [Matrix.mulVec_mulVec, hEE]
  have hker : ∀ v, v - f v ∈ LinearMap.ker f := fun v => by
    rw [LinearMap.mem_ker, map_sub, hff, sub_self]
  let e : (n → K) ≃ₗ[K] (LinearMap.range f × LinearMap.ker f) :=
    { toFun := fun v => (⟨f v, ⟨v, rfl⟩⟩, ⟨v - f v, hker v⟩)
      map_add' := fun u v => by
        ext
        · simp [map_add]
        · simp [map_add]; abel
      map_smul' := fun a v => by
        ext <;> simp [map_smul, smul_sub]
      invFun := fun p => p.1.1 + p.2.1
      left_inv := fun v => add_sub_cancel (f v) v
      right_inv := by
        rintro ⟨⟨a, u, rfl⟩, ⟨b, hb⟩⟩
        rw [LinearMap.mem_ker] at hb
        have hfu : f (f u + b) = f u := by rw [map_add, hff, hb, add_zero]
        ext <;> simp [hfu] }
  let g := M.mulVecLin
  have hgf : g = c • f := by
    apply LinearMap.ext
    intro v
    change M.mulVec v = c • ((c⁻¹ • M).mulVec v)
    rw [Matrix.smul_mulVec, smul_inv_smul₀ hc]
  have hconj : e.conj g =
      (c • (LinearMap.id : Module.End K (LinearMap.range f))).prodMap
        (0 : Module.End K (LinearMap.ker f)) := by
    apply LinearMap.ext
    rintro ⟨⟨a, u, rfl⟩, ⟨b, hb⟩⟩
    rw [LinearMap.mem_ker] at hb
    have hfu : f (f u + b) = f u := by rw [map_add, hff, hb, add_zero]
    have hgu : g (f u + b) = c • f u := by rw [hgf, LinearMap.smul_apply, hfu]
    ext <;> simp [LinearEquiv.conj_apply, e, hgu, map_smul, hff]
  have hrank : M.rank = E.rank := by
    dsimp [Matrix.rank, E]
    have hrange : LinearMap.range (c⁻¹ • M).mulVecLin = LinearMap.range M.mulVecLin := by
      ext w
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨c⁻¹ • v, by rw [Matrix.mulVec_smul, Matrix.smul_mulVec]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨c • v, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, inv_smul_smul₀ hc]⟩
    rw [hrange]
  have hdim_range : Module.finrank K (LinearMap.range f) = M.rank := hrank.symm
  have hdim_ker : Module.finrank K (LinearMap.ker f) = Fintype.card n - M.rank := by
    have hsum := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_pi, hdim_range] at hsum
    omega
  rw [← Matrix.charpoly_mulVecLin M, ← e.charpoly_conj g, hconj, LinearMap.charpoly_prodMap]
  congr 1
  · let b₁ := Module.Free.chooseBasis K (LinearMap.range f)
    rw [← LinearMap.charpoly_toMatrix _ b₁]
    have hmat : LinearMap.toMatrix b₁ b₁ (c • LinearMap.id) =
        Matrix.diagonal (fun _ => c) := by
      ext i j
      rw [map_smul, LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hmat]
    have hcard₁ : Fintype.card (Module.Free.ChooseBasisIndex K (LinearMap.range f)) = M.rank := by
      rw [← Module.finrank_eq_card_basis b₁, hdim_range]
    have hcm : (Matrix.diagonal (fun _ : Module.Free.ChooseBasisIndex K (LinearMap.range f) => c)).charmatrix =
        Matrix.diagonal (fun _ => X - C c) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.diagonal, hij]
    rw [Matrix.charpoly, hcm, Matrix.det_diagonal]
    simp [hcard₁]
  · let b₂ := Module.Free.chooseBasis K (LinearMap.ker f)
    rw [← LinearMap.charpoly_toMatrix _ b₂, map_zero]
    have hcard₂ : Fintype.card (Module.Free.ChooseBasisIndex K (LinearMap.ker f)) =
        Fintype.card n - M.rank := by
      rw [← Module.finrank_eq_card_basis b₂, hdim_ker]
    simp [Matrix.charpoly, Matrix.charmatrix, hcard₂]

lemma charpoly_roots_count_of_scaled {c : K} (hc : c ≠ 0) (r N : ℕ) :
    ((X - C c) ^ r * X ^ (N - r)).roots.count c = r := by
  have h1 : (X - C c : K[X]) ^ r ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h2 : (X : K[X]) ^ (N - r) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_pow, Polynomial.roots_X_pow,
    Polynomial.roots_X_sub_C]
  rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
    Multiset.count_singleton_self, Multiset.count_singleton]
  simp [hc]

lemma scaled_idempotent_trace [IsAlgClosed K] (M : Matrix n n K) {c : K} (hc : c ≠ 0)
    (hM : M * M = c • M) :
    M.trace = (M.rank : K) * c := by
  rw [Matrix.trace_eq_sum_roots_charpoly M, scaled_idempotent_charpoly M hc hM]
  have h1 : (X - C c : K[X]) ^ M.rank ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h2 : (X : K[X]) ^ (Fintype.card n - M.rank) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_pow, Polynomial.roots_X_pow,
    Polynomial.roots_X_sub_C, Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_nsmul,
    Multiset.sum_singleton, Multiset.sum_singleton, smul_zero, add_zero, nsmul_eq_mul]

end IdempotentCharpoly

section PolySpecialization

variable {K : Type} [Field K] {ℓ a R : ℕ}

lemma specialize_poly [Fact ℓ.Prime] [CharP K ℓ] (hn : 0 < ℓ ^ a * R)
    (hR : (R : K) ≠ 0) {w : ℂ} (hw : IsPrimitiveRoot w (ℓ ^ a * R)) {P : ℤ[X]}
    (h : aeval w P = 0) {z : K} (hz : IsPrimitiveRoot z R) :
    aeval z P = 0 := by
  have H : cyclotomic (ℓ ^ a * R) ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hw hn]
    exact minpoly.isIntegrallyClosed_dvd (hw.isIntegral hn) h
  have he := Polynomial.map_dvd (algebraMap ℤ K) H
  rw [map_cyclotomic] at he
  have : NeZero (R : K) := ⟨hR⟩
  have ht := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP
    (p := ℓ) (k := a) (m := R) (R := K)).mpr hz
  rw [aeval_def, ← eval_map]
  exact ht.dvd he

def evalMat {F : Type} [Field F] {m₁ m₂ : Type} (z : F) (P : Matrix m₁ m₂ ℤ[X]) : Matrix m₁ m₂ F :=
  P.map (aeval z).toRingHom

lemma evalMat_apply {F : Type} [Field F] {m₁ m₂ : Type} (z : F) (P : Matrix m₁ m₂ ℤ[X])
    (i : m₁) (j : m₂) : evalMat z P i j = aeval z (P i j) := rfl

lemma evalMat_add {F : Type} [Field F] {m₁ m₂ : Type} (z : F) (P Q : Matrix m₁ m₂ ℤ[X]) :
    evalMat z (P + Q) = evalMat z P + evalMat z Q := by
  ext i j; simp [evalMat]

lemma evalMat_sub {F : Type} [Field F] {m₁ m₂ : Type} (z : F) (P Q : Matrix m₁ m₂ ℤ[X]) :
    evalMat z (P - Q) = evalMat z P - evalMat z Q := by
  ext i j; simp [evalMat]

lemma evalMat_sum {F : Type} [Field F] {ι m₁ m₂ : Type} (z : F) (s : Finset ι)
    (P : ι → Matrix m₁ m₂ ℤ[X]) :
    evalMat z (∑ t ∈ s, P t) = ∑ t ∈ s, evalMat z (P t) := by
  ext i j; simp [evalMat, Matrix.sum_apply, map_sum]

lemma evalMat_nsmul {F : Type} [Field F] {m₁ m₂ : Type} (z : F) (c : ℕ)
    (P : Matrix m₁ m₂ ℤ[X]) :
    evalMat z (c • P) = (c : F) • evalMat z P := by
  ext i j; simp [evalMat]

lemma evalMat_mul {F : Type} [Field F] {m₁ m₂ m₃ : Type} [Fintype m₂] (z : F)
    (P : Matrix m₁ m₂ ℤ[X]) (Q : Matrix m₂ m₃ ℤ[X]) :
    evalMat z (P * Q) = evalMat z P * evalMat z Q := by
  ext i j; simp [evalMat, Matrix.mul_apply, map_sum, map_mul]

lemma specialize_mat {m₁ m₂ : Type} [Fact ℓ.Prime] [CharP K ℓ] (hn : 0 < ℓ ^ a * R)
    (hR : (R : K) ≠ 0) {w : ℂ} (hw : IsPrimitiveRoot w (ℓ ^ a * R))
    {P Q : Matrix m₁ m₂ ℤ[X]} (h : evalMat w P = evalMat w Q)
    {z : K} (hz : IsPrimitiveRoot z R) :
    evalMat z P = evalMat z Q := by
  ext i j
  have hij : aeval w (P i j - Q i j) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun M => M i j) h
  have hzij := specialize_poly hn hR hw hij hz
  rwa [map_sub, sub_eq_zero] at hzij

lemma specialize_rank {n : Type} [Fintype n] [DecidableEq n]
    [Fact ℓ.Prime] [CharP K ℓ] [IsAlgClosed K] (hn : 0 < ℓ ^ a * R)
    (hR : (R : K) ≠ 0) {w : ℂ} (hw : IsPrimitiveRoot w (ℓ ^ a * R))
    (P : Matrix n n ℤ[X]) {k : ℕ} (hkC : (k : ℂ) ≠ 0) (hkK : (k : K) ≠ 0)
    (hP : evalMat w P * evalMat w P = ((k ^ 2 : ℕ) : ℂ) • evalMat w P)
    {z : K} (hz : IsPrimitiveRoot z R) :
    (evalMat z P).rank = (evalMat w P).rank := by
  have hcC : ((k ^ 2 : ℕ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hkC
  have hcK : ((k ^ 2 : ℕ) : K) ≠ 0 := by push_cast; exact pow_ne_zero 2 hkK
  have hPz_eq : evalMat z (P * P) = evalMat z ((k ^ 2) • P) := by
    apply specialize_mat hn hR hw _ hz
    rw [evalMat_mul, evalMat_nsmul, hP]
  rw [evalMat_mul, evalMat_nsmul] at hPz_eq
  let r := (evalMat w P).rank
  have hcharC : (evalMat w P).charpoly =
      (X - C ((k ^ 2 : ℕ) : ℂ)) ^ r * X ^ (Fintype.card n - r) :=
    scaled_idempotent_charpoly (evalMat w P) hcC hP
  let target : Polynomial ℤ[X] :=
    (X - C ((k ^ 2 : ℕ) : ℤ[X])) ^ r * X ^ (Fintype.card n - r)
  have hmap_target : ∀ {F : Type} [Field F] (f : ℤ[X] →+* F),
      target.map f = (X - C ((k ^ 2 : ℕ) : F)) ^ r * X ^ (Fintype.card n - r) := by
    intro F _ f
    simp [target]
  have hcharK : (evalMat z P).charpoly =
      (X - C ((k ^ 2 : ℕ) : K)) ^ r * X ^ (Fintype.card n - r) := by
    rw [evalMat, Matrix.charpoly_map, ← hmap_target (aeval z).toRingHom]
    ext d
    simp only [Polynomial.coeff_map]
    have hdC : aeval w (P.charpoly.coeff d - target.coeff d) = 0 := by
      rw [map_sub, sub_eq_zero]
      have h1 := congrArg (fun q => q.coeff d)
        ((Matrix.charpoly_map P (aeval w).toRingHom).symm.trans hcharC)
      have h2 := congrArg (fun q => q.coeff d) (hmap_target (aeval w).toRingHom)
      simp only [Polynomial.coeff_map] at h1 h2
      exact h1.trans h2.symm
    have hdK := specialize_poly hn hR hw hdC hz
    rwa [map_sub, sub_eq_zero] at hdK
  have hcharK2 := scaled_idempotent_charpoly (evalMat z P) hcK hPz_eq
  have hcnt1 := congrArg (fun q => q.roots.count ((k ^ 2 : ℕ) : K)) hcharK
  rw [charpoly_roots_count_of_scaled hcK r (Fintype.card n)] at hcnt1
  rw [hcharK2, charpoly_roots_count_of_scaled hcK (evalMat z P).rank (Fintype.card n)] at hcnt1
  exact hcnt1

end PolySpecialization

section OuterProjectors

variable {p m b R n k : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

lemma isPrimitiveRoot_strip {K : Type} [Field K] {N b : ℕ} {c : ℤ} {w : K}
    (hpos : 0 < N * b) (hs : (N : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    (hw : IsPrimitiveRoot w (N * b)) : IsPrimitiveRoot (w ^ c) b := by
  have hpow : IsPrimitiveRoot (w ^ N) b := hw.pow hpos rfl
  obtain ⟨q, hq⟩ := hs
  have hq_cop : q.natAbs.Coprime b := by
    apply coprime_cast.mp
    obtain ⟨r, hr⟩ := hd
    exact ⟨N, -r, by linear_combination hr - hq⟩
  rw [hq, zpow_mul, zpow_natCast]
  exact root_pow_int hpow hq_cop

lemma block_algebra [NeZero p] {I' : Type} [Fintype I'] [DecidableEq I']
    (ho : 2 < p) (W : ZMod p → Matrix I' I' ℂ) (Z : Matrix I' I' ℂ)
    (hdef : ∀ t, W t * W t + Z = (k : ℂ) • W t)
    (hmix : ∀ t s, t ≠ s → W t * W s + Z = (p : ℂ) • (W t * W s)) :
    let M := W 0 * W 1
    let Q := ((p ^ 2 : ℕ) : ℂ) • M
    let K := fun t => (k : ℂ) • W t - (p : ℂ) • M
    (∀ a d : ZMod p, a ≠ d → W a * W d = M) ∧
    (∀ t : ZMod p, (p : ℂ) • (M * W t) = (k : ℂ) • M) ∧
    (∀ t : ZMod p, (p : ℂ) • (W t * M) = (k : ℂ) • M) ∧
    Q * Q = ((k ^ 2 : ℕ) : ℂ) • Q ∧
    (∀ t : ZMod p, K t * K t = ((k ^ 2 : ℕ) : ℂ) • K t) ∧
    (∀ t : ZMod p, Q * K t = 0 ∧ K t * Q = 0) ∧
    (∀ t s : ZMod p, t ≠ s → K t * K s = 0) ∧
    (∀ t : ZMod p, Q + (p : ℂ) • K t = ((p * k : ℕ) : ℂ) • W t) := by
  intro M Q K
  have : Fact (1 < p) := ⟨by omega⟩
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hprod : ∀ a d : ZMod p, a ≠ d → ((p : ℂ) - 1) • (W a * W d) = Z := fun a d h => by
    rw [sub_smul, one_smul, ← hmix a d h, add_sub_cancel_left]
  have hn1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show p ≠ 1 by omega))
  have heq : ∀ a d : ZMod p, a ≠ d → W a * W d = M := fun a d had =>
    smul_right_injective _ hn1 ((hprod a d had).trans (hprod 0 1 h01).symm)
  have hZ : Z = ((p : ℂ) - 1) • M := (hprod 0 1 h01).symm
  have hMW : ∀ t : ZMod p, (p : ℂ) • (M * W t) = (k : ℂ) • M := by
    intro t
    obtain ⟨s, _, hst⟩ := third_digit ho t t
    obtain ⟨r, hrs, hrt⟩ := third_digit ho s t
    have hsq : W t * W t = (k : ℂ) • W t - ((p : ℂ) - 1) • M := by
      rw [← hZ, eq_sub_of_add_eq (hdef t)]
    have hWsM : W s * M = M * W t := by
      calc
        W s * M = W s * (W r * W t) := by rw [heq r t hrt]
        _ = (W s * W r) * W t := (Matrix.mul_assoc _ _ _).symm
        _ = M * W t := by rw [heq s r hrs.symm]
    have step : M * W t = (k : ℂ) • M - ((p : ℂ) - 1) • (M * W t) := by
      calc
        M * W t = (W s * W t) * W t := by rw [heq s t hst]
        _ = W s * (W t * W t) := Matrix.mul_assoc _ _ _
        _ = W s * ((k : ℂ) • W t - ((p : ℂ) - 1) • M) := by rw [hsq]
        _ = (k : ℂ) • (W s * W t) - ((p : ℂ) - 1) • (W s * M) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
        _ = (k : ℂ) • M - ((p : ℂ) - 1) • (M * W t) := by rw [heq s t hst, hWsM]
    ext i j
    have hij := congrArg (fun X => X i j) step
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  have hWM : ∀ t : ZMod p, (p : ℂ) • (W t * M) = (k : ℂ) • M := by
    intro t
    obtain ⟨s, _, hst⟩ := third_digit ho t t
    obtain ⟨r, hrs, hrt⟩ := third_digit ho s t
    have hWtM : W t * M = M * W s := by
      calc
        W t * M = W t * (W r * W s) := by rw [heq r s hrs]
        _ = (W t * W r) * W s := (Matrix.mul_assoc _ _ _).symm
        _ = M * W s := by rw [heq t r hrt.symm]
    rw [hWtM, hMW s]
  have hpM2 : ((p ^ 2 : ℕ) : ℂ) • (M * M) = ((k ^ 2 : ℕ) : ℂ) • M := by
    have h1 : (p : ℂ) • (M * M) = (k : ℂ) • (M * W 1) := by
      calc
        (p : ℂ) • (M * M) = ((p : ℂ) • (M * W 0)) * W 1 := by
          change (p : ℂ) • (M * (W 0 * W 1)) = ((p : ℂ) • (M * W 0)) * W 1
          rw [← Matrix.mul_assoc, Matrix.smul_mul]
        _ = ((k : ℂ) • M) * W 1 := by rw [hMW 0]
        _ = (k : ℂ) • (M * W 1) := Matrix.smul_mul _ _ _
    ext i j
    have h1ij := congrArg (fun X => X i j) h1
    have h2ij := congrArg (fun X => X i j) (hMW 1)
    simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_pow] at h1ij h2ij ⊢
    linear_combination (p : ℂ) * h1ij + (k : ℂ) * h2ij
  have hQQ : Q * Q = ((k ^ 2 : ℕ) : ℂ) • Q := by
    dsimp [Q]
    rw [Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    have hij := congrArg (fun X => X i j) hpM2
    simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_pow] at hij ⊢
    linear_combination (p : ℂ) ^ 2 * hij
  have hQK : ∀ t : ZMod p, Q * K t = 0 ∧ K t * Q = 0 := by
    intro t
    dsimp [Q, K]
    constructor
    · rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      have h1ij := congrArg (fun X => X i j) (hMW t)
      have h2ij := congrArg (fun X => X i j) hpM2
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Nat.cast_pow] at h1ij h2ij ⊢
      linear_combination (p : ℂ) * (k : ℂ) * h1ij - (p : ℂ) * h2ij
    · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      have h1ij := congrArg (fun X => X i j) (hWM t)
      have h2ij := congrArg (fun X => X i j) hpM2
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Nat.cast_pow] at h1ij h2ij ⊢
      linear_combination (p : ℂ) * (k : ℂ) * h1ij - (p : ℂ) * h2ij
  have hKK_ne : ∀ t s : ZMod p, t ≠ s → K t * K s = 0 := by
    intro t s hts
    dsimp [K]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [heq t s hts]
    ext i j
    have h1ij := congrArg (fun X => X i j) (hWM t)
    have h2ij := congrArg (fun X => X i j) (hMW s)
    have h3ij := congrArg (fun X => X i j) hpM2
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Nat.cast_pow] at h1ij h2ij h3ij ⊢
    linear_combination -((k : ℂ) * h1ij) - ((k : ℂ) * h2ij) + h3ij
  have hKK : ∀ t : ZMod p, K t * K t = ((k ^ 2 : ℕ) : ℂ) • K t := by
    intro t
    dsimp [K]
    have hsq : W t * W t = (k : ℂ) • W t - ((p : ℂ) - 1) • M := by
      rw [← hZ, eq_sub_of_add_eq (hdef t)]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [hsq]
    ext i j
    have h1ij := congrArg (fun X => X i j) (hWM t)
    have h2ij := congrArg (fun X => X i j) (hMW t)
    have h3ij := congrArg (fun X => X i j) hpM2
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_pow] at h1ij h2ij h3ij ⊢
    linear_combination -((k : ℂ) * h1ij) - ((k : ℂ) * h2ij) + h3ij
  have hsum : ∀ t : ZMod p, Q + (p : ℂ) • K t = ((p * k : ℕ) : ℂ) • W t := by
    intro t
    dsimp [Q, K]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_pow, Nat.cast_mul]
    ring
  exact ⟨heq, hMW, hWM, hQQ, hKK, hQK, hKK_ne, hsum⟩

def polyLowBlock (b : ℕ) (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (y : ZMod (p * m)) :
    Matrix (Class p A u) (Class p A u) ℤ[X] :=
  Matrix.of fun i i' => mask b (fun j : Class (p * m) B y => (A i.val - A i'.val) * B j.val)

def polyQ [NeZero p] (b : ℕ) (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (x : ZMod m) :
    Matrix (Class p A u) (Class p A u) ℤ[X] :=
  (p ^ 2) • (polyLowBlock b A B u (assemble x 0) * polyLowBlock b A B u (assemble x 1))

def polyK [NeZero p] (b : ℕ) (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (x : ZMod m)
    (t : ZMod p) : Matrix (Class p A u) (Class p A u) ℤ[X] :=
  Fintype.card I • polyLowBlock b A B u (assemble x t) -
    p • (polyLowBlock b A B u (assemble x 0) * polyLowBlock b A B u (assemble x 1))

def polyS [NeZero p] (b : ℕ) (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (x : ZMod m) :
    Matrix (Class p A u) (Class p A u) ℤ[X] :=
  polyQ b A B u x + ∑ t : ZMod p, polyK b A B u x t

omit [Fintype I] in
lemma evalMat_polyLowBlock {K : Type} [Field K] {d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hdvd : d ∣ b) {ζ : K} (hζ : IsPrimitiveRoot ζ d)
    (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (y : ZMod (p * m)) :
    evalMat ζ (polyLowBlock b A B u y) =
      Matrix.of fun i i' : Class p A u => block ζ (p * m) B y (A i.val - A i'.val) := by
  ext i i'
  rw [evalMat_apply, polyLowBlock, Matrix.of_apply, Matrix.of_apply,
    eval_mask hb hd hdvd hζ, block_sum]

omit [Fintype I] in
lemma evalMat_polyLowBlock_complex (hb : b ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ b)
    (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (y : ZMod (p * m)) :
    evalMat ζ (polyLowBlock b A B u y) = lowBlock ζ A B u y :=
  evalMat_polyLowBlock hb hb (dvd_refl b) hζ A B u y

lemma Pair.outer_projectors [NeZero p] [NeZero m] (h : Pair ℂ (p * m * b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n) (hc : p.Coprime b)
    {c : ℤ} (hs : ((p * m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    {w : ℂ} (hz : IsPrimitiveRoot w (p * m * b)) (u : ZMod p) (x : ZMod m) :
    let ζ := w ^ c
    let W := fun r : ZMod p => evalMat ζ (polyLowBlock b A B u (assemble x r))
    let Q := evalMat ζ (polyQ b A B u x)
    let K := fun r : ZMod p => evalMat ζ (polyK b A B u x r)
    let S := evalMat ζ (polyS b A B u x)
    let k := Fintype.card I
    (∀ a d : ZMod p, a ≠ d → W a * W d = W 0 * W 1) ∧
    Q * Q = ((k ^ 2 : ℕ) : ℂ) • Q ∧
    (∀ t : ZMod p, K t * K t = ((k ^ 2 : ℕ) : ℂ) • K t) ∧
    (∀ t : ZMod p, Q * K t = 0 ∧ K t * Q = 0) ∧
    (∀ t s : ZMod p, t ≠ s → K t * K s = 0) ∧
    S * S = ((k ^ 2 : ℕ) : ℂ) • S ∧
    (∀ t : ZMod p,
      p * Fintype.card (Class p A u) * Fintype.card (Class (p * m) B (assemble x t)) =
        k * (Q.rank + p * (K t).rank)) ∧
    S.rank = Q.rank + ∑ t : ZMod p, (K t).rank := by
  intro ζ W Q K S k
  have hb : b ≠ 0 := right_ne_zero_of_mul h.pos.ne'
  have hζ : IsPrimitiveRoot ζ b := isPrimitiveRoot_strip h.pos hs hd hz
  have hW_eq : ∀ r : ZMod p, W r = lowBlock ζ A B u (assemble x r) := fun r =>
    evalMat_polyLowBlock_complex hb hζ A B u (assemble x r)
  let Z := outside ζ A B u (assemble x 0)
  have hdef : ∀ r : ZMod p, W r * W r + Z = (k : ℂ) • W r := by
    intro r
    rw [hW_eq r]
    ext a d
    change (lowBlock (w ^ c) A B u (assemble x r) * lowBlock (w ^ c) A B u (assemble x r) +
      outside (w ^ c) A B u (assemble x 0)) a d =
        ((Fintype.card I : ℂ) • lowBlock (w ^ c) A B u (assemble x r)) a d
    rw [h.split_gram hp hm hc hs hd hz, h.square hd hz, Matrix.smul_apply]
    rfl
  have hmix : ∀ r v : ZMod p, r ≠ v → W r * W v + Z = (p : ℂ) • (W r * W v) := by
    intro r v ne
    rw [hW_eq r, hW_eq v]
    ext a d
    change (lowBlock (w ^ c) A B u (assemble x r) * lowBlock (w ^ c) A B u (assemble x v) +
      outside (w ^ c) A B u (assemble x 0)) a d =
        ((p : ℂ) • (lowBlock (w ^ c) A B u (assemble x r) *
          lowBlock (w ^ c) A B u (assemble x v))) a d
    rw [h.split_gram hp hm hc hs hd hz,
      h.mixed_product hp hm hc hs hd hz u (assembled x r v) (fun e => ne (digit_inj x e)),
      Matrix.smul_apply, Matrix.mul_apply]
    rfl
  obtain ⟨heq, _, _, hQQ', hKK', hQK', hKK_ne', hsum'⟩ :=
    block_algebra (k := k) ho W Z hdef hmix
  have hQ_eq : Q = ((p ^ 2 : ℕ) : ℂ) • (W 0 * W 1) := by
    dsimp [Q, polyQ, W]
    rw [evalMat_nsmul, evalMat_mul]
  have hK_eq : ∀ t : ZMod p, K t = (k : ℂ) • W t - (p : ℂ) • (W 0 * W 1) := by
    intro t
    dsimp [K, polyK, W, k]
    rw [evalMat_sub, evalMat_nsmul, evalMat_nsmul, evalMat_mul]
  have hS_eq : S = Q + ∑ t : ZMod p, K t := by
    dsimp [S, polyS, Q, K]
    rw [evalMat_add, evalMat_sum]
  have hQQ : Q * Q = ((k ^ 2 : ℕ) : ℂ) • Q := by rwa [hQ_eq]
  have hKK : ∀ t, K t * K t = ((k ^ 2 : ℕ) : ℂ) • K t := fun t => by rw [hK_eq t]; exact hKK' t
  have hQK : ∀ t, Q * K t = 0 ∧ K t * Q = 0 := fun t => by rw [hQ_eq, hK_eq t]; exact hQK' t
  have hKK_ne : ∀ t s, t ≠ s → K t * K s = 0 := fun t s hts => by
    rw [hK_eq t, hK_eq s]; exact hKK_ne' t s hts
  have hSS : S * S = ((k ^ 2 : ℕ) : ℂ) • S := by
    rw [hS_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQQ, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.sum_mul, smul_add, Finset.smul_sum]
    have h1 : (∑ t : ZMod p, Q * K t) = 0 := Finset.sum_eq_zero fun t _ => (hQK t).1
    have h2 : (∑ t : ZMod p, K t * Q) = 0 := Finset.sum_eq_zero fun t _ => (hQK t).2
    have h3 : (∑ t : ZMod p, (K t * ∑ s : ZMod p, K s)) =
        ∑ t : ZMod p, ((k ^ 2 : ℕ) : ℂ) • K t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single t]
      · exact hKK t
      · intro s _ hst; exact hKK_ne t s hst.symm
      · simp
    rw [h1, h2, h3, add_zero, zero_add]
  have hk0 : (k : ℂ) ≠ 0 := by dsimp [k]; rw [h.card]; exact h.size
  have hk2 : ((k ^ 2 : ℕ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hk0
  have htr : ∀ t : ZMod p,
      p * Fintype.card (Class p A u) * Fintype.card (Class (p * m) B (assemble x t)) =
        k * (Q.rank + p * (K t).rank) := by
    intro t
    have hsum_t : Q + (p : ℂ) • K t = ((p * k : ℕ) : ℂ) • W t := by
      rw [hQ_eq, hK_eq t]; exact hsum' t
    have htr_eq := congrArg Matrix.trace hsum_t
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      scaled_idempotent_trace Q hk2 hQQ, scaled_idempotent_trace (K t) hk2 (hKK t)] at htr_eq
    have hW_tr : (W t).trace =
        (Fintype.card (Class p A u) : ℂ) * (Fintype.card (Class (p * m) B (assemble x t)) : ℂ) := by
      rw [hW_eq t]
      dsimp [Matrix.trace, Matrix.diag, lowBlock]
      simp [sub_self, block_diag]
    rw [hW_tr] at htr_eq
    have hcast : ((k : ℂ) * ((Q.rank : ℂ) + (p : ℂ) * ((K t).rank : ℂ))) * (k : ℂ) =
        ((p : ℂ) * (Fintype.card (Class p A u) : ℂ) *
          (Fintype.card (Class (p * m) B (assemble x t)) : ℂ)) * (k : ℂ) := by
      simp only [smul_eq_mul, Nat.cast_pow, Nat.cast_mul] at htr_eq
      linear_combination htr_eq
    have hcancel := mul_right_cancel₀ hk0 hcast
    exact_mod_cast hcancel.symm
  have hS_rank : S.rank = Q.rank + ∑ t : ZMod p, (K t).rank := by
    have hS_tr := scaled_idempotent_trace S hk2 hSS
    have hS_tr2 : S.trace = (Q + ∑ t : ZMod p, K t).trace := by rw [hS_eq]
    rw [hS_tr2, Matrix.trace_add, Matrix.trace_sum, scaled_idempotent_trace Q hk2 hQQ] at hS_tr
    have hK_tr : (∑ t : ZMod p, (K t).trace) =
        (∑ t : ZMod p, ((K t).rank : ℂ)) * ((k ^ 2 : ℕ) : ℂ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => scaled_idempotent_trace (K t) hk2 (hKK t)
    rw [hK_tr, ← add_mul] at hS_tr
    have hcancel := mul_right_cancel₀ hk2 hS_tr
    exact_mod_cast hcancel.symm
  exact ⟨heq, hQQ, hKK, hQK, hKK_ne, hSS, htr, hS_rank⟩

lemma Pair.dRank_indep [NeZero p] [NeZero m] (h : Pair ℂ (p * m * b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n) (hc : p.Coprime b)
    {c : ℤ} (hs : ((p * m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    {w : ℂ} (hz : IsPrimitiveRoot w (p * m * b)) (x : ZMod m) (u v : ZMod p) :
    (evalMat (w ^ c) (polyQ b A B u x)).rank =
      (evalMat (w ^ c) (polyQ b A B v x)).rank := by
  have hb : b ≠ 0 := right_ne_zero_of_mul h.pos.ne'
  have hζ : IsPrimitiveRoot (w ^ c) b := isPrimitiveRoot_strip h.pos hs hd hz
  have : Fact (1 < p) := ⟨by omega⟩
  have h01 : assemble x (0 : ZMod p) ≠ assemble x (1 : ZMod p) :=
    fun e => zero_ne_one (digit_inj x e)
  have h10 : assemble x (1 : ZMod p) ≠ assemble x (0 : ZMod p) := h01.symm
  have tr_formula : ∀ u' : ZMod p,
      (evalMat (w ^ c) (polyQ b A B u' x)).trace =
        ∑ i : I, ∑ a : I,
          block (w ^ c) (p * m) B (assemble x 0) (A i - A a) *
            block (w ^ c) (p * m) B (assemble x 1) (A a - A i) := by
    intro u'
    dsimp [polyQ]
    rw [evalMat_nsmul, evalMat_mul, evalMat_polyLowBlock_complex hb hζ,
      evalMat_polyLowBlock_complex hb hζ, Matrix.trace_smul]
    dsimp [Matrix.trace, Matrix.diag, lowBlock]
    simp only [Matrix.mul_apply, Matrix.of_apply, sq, Nat.cast_mul]
    calc
      (p : ℂ) * (p : ℂ) * ∑ i : Class p A u', ∑ a : Class p A u',
          block (w ^ c) (p * m) B (assemble x 0) (A i.val - A a.val) *
            block (w ^ c) (p * m) B (assemble x 1) (A a.val - A i.val)
        = (p : ℂ) * ∑ i : Class p A u', ((p : ℂ) * ∑ a : Class p A u',
            block (w ^ c) (p * m) B (assemble x 0) (A i.val - A a.val) *
              block (w ^ c) (p * m) B (assemble x 1) (A a.val - A i.val)) := by
            rw [mul_assoc, Finset.mul_sum]
      _ = (p : ℂ) * ∑ i : Class p A u', ∑ a : I,
            block (w ^ c) (p * m) B (assemble x 0) (A i.val - A a) *
              block (w ^ c) (p * m) B (assemble x 1) (A a - A i.val) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (h.mixed_product hp hm hc hs hd hz u' (assembled x 0 1) h01 i.val i.val).symm
      _ = ∑ a : I, ((p : ℂ) * ∑ i : Class p A u',
            block (w ^ c) (p * m) B (assemble x 1) (A a - A i.val) *
              block (w ^ c) (p * m) B (assemble x 0) (A i.val - A a)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ a : I, ∑ i : I,
            block (w ^ c) (p * m) B (assemble x 1) (A a - A i) *
              block (w ^ c) (p * m) B (assemble x 0) (A i - A a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            exact (h.mixed_product hp hm hc hs hd hz u' (assembled x 1 0) h10 a a).symm
      _ = ∑ i : I, ∑ a : I,
            block (w ^ c) (p * m) B (assemble x 0) (A i - A a) *
              block (w ^ c) (p * m) B (assemble x 1) (A a - A i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hk0 : (Fintype.card I : ℂ) ≠ 0 := by rw [h.card]; exact h.size
  have hk2 : (((Fintype.card I ^ 2 : ℕ) : ℂ)) ≠ 0 := by push_cast; exact pow_ne_zero 2 hk0
  have hQu := (h.outer_projectors hp ho hm hc hs hd hz u x).2.1
  have hQv := (h.outer_projectors hp ho hm hc hs hd hz v x).2.1
  have heq := (scaled_idempotent_trace _ hk2 hQu).symm.trans
    ((tr_formula u).trans ((tr_formula v).symm.trans (scaled_idempotent_trace _ hk2 hQv)))
  exact_mod_cast mul_right_cancel₀ hk2 heq

lemma Pair.child_card_eq [NeZero p] [NeZero m] (h : Pair ℂ (p * m * b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n) (hc : p.Coprime b)
    {c : ℤ} (hs : ((p * m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    {w : ℂ} (hz : IsPrimitiveRoot w (p * m * b)) (x : ZMod m) (u₀ t : ZMod p) :
    Fintype.card (Class (p * m) B (assemble x t)) =
      (evalMat (w ^ c) (polyQ b A B u₀ x)).rank +
        ∑ u : ZMod p, (evalMat (w ^ c) (polyK b A B u x t)).rank := by
  let d₀ := (evalMat (w ^ c) (polyQ b A B u₀ x)).rank
  have hsum_u : ∑ u : ZMod p,
      p * Fintype.card (Class p A u) * Fintype.card (Class (p * m) B (assemble x t)) =
      ∑ u : ZMod p, Fintype.card I * (d₀ + p * (evalMat (w ^ c) (polyK b A B u x t)).rank) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have htr := (h.outer_projectors hp ho hm hc hs hd hz u x).2.2.2.2.2.2.1 t
    rw [h.dRank_indep hp ho hm hc hs hd hz x u u₀] at htr
    exact htr
  have hlhs : (∑ u : ZMod p,
      p * Fintype.card (Class p A u) * Fintype.card (Class (p * m) B (assemble x t))) =
      p * Fintype.card I * Fintype.card (Class (p * m) B (assemble x t)) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hcard : (∑ u : ZMod p, Fintype.card (Class p A u)) = Fintype.card I := by
      rw [← Fintype.card_sigma,
        Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p)))]
    rw [hcard]
  have hrhs : (∑ u : ZMod p,
      Fintype.card I * (d₀ + p * (evalMat (w ^ c) (polyK b A B u x t)).rank)) =
      p * Fintype.card I * (d₀ + ∑ u : ZMod p, (evalMat (w ^ c) (polyK b A B u x t)).rank) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hlhs, hrhs] at hsum_u
  have hk_pos : 0 < Fintype.card I := by
    rw [h.card]
    exact Nat.pos_of_ne_zero (cast_ne h.size)
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hk_pos) hsum_u

end OuterProjectors

end TruthMines.Results.OddFuglede

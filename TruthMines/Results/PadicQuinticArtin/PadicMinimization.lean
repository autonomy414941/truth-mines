module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.PadicQuinticArtin.LinearPolynomialAlgebra

/-!
# Resultant-Free `p`-adic Lattice Minimization for Homogeneous Quintic Forms

Let `p > 5` be a prime (`[Fact (Nat.Prime p)]`, `5 < p`) and `N ≥ 26`. Suppose a homogeneous
degree-`5` polynomial `F : MvPolynomial (Fin N) ℚ_[p]` has no nontrivial zero over `ℚ_[p]`. This
module constructs a minimal `ℤ_[p]`-integral linear model `G₀(y) = c₀ F(T₀ y)` minimizing the
invariant integer weight `μ(c, T) := N · v_p(c) + 5 · v_p(det T)` without any algebraic resultant
machinery:

1. **Compactness on the `p`-adic primitive sphere** (`exists_primitiveSphere_lower_bound`):
   `S := { u : Fin N → ℤ_[p] | ∃ i, ‖u i‖ = 1 }` is compact and nonempty, so `‖F(u)‖ ≥ p ^ (-M)` on
   `S` for some `M : ℕ`.
2. **Smith Normal Form valuation lower bound** (`modelWeight_lower_bound`): for any integral model
   `G = c F(T ·)`, `Submodule.smithNormalForm` over the PID `ℤ_[p]` produces `ℤ_[p]`-bases `bDom`
   and `bM'` of `ℤ_[p]^N` whose columns lie in `S` and satisfy `T (bDom i) = p^{-K} a_i • bM' i`.
   Multiplying `1 ≥ ‖G(bDom i)‖ ≥ ‖c‖ p^{5 K} ‖a_i‖^5 p^{-M}` over `i : Fin N` gives
   `μ(c, T) ≥ -(N * M : ℤ)`.
3. **Minimal reduction mod `p`** (`exists_minimal_mod_p_quintic`): minimizing `μ(c, T)` via
   `Int.exists_least_of_bdd` and reducing `G_int` modulo `p` produces a non-zero homogeneous
   degree-`5` form `f : MvPolynomial (Fin N) (ZMod p)` with no nonsingular zero in
   `Fin N → ZMod p` (by `hensels_lemma`), whose maximal zero subspace
   `V ≤ (Fin N → ZMod p)` of dimension `s = Module.finrank (ZMod p) V` satisfies `s + 6 ≤ N`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PadicQuinticArtin

open Finset MvPolynomial

lemma eval_map_apply {R S : Type*} [CommSemiring R] [CommSemiring S] {N : ℕ}
    (φ : R →+* S) (a : Fin N → R) (P : MvPolynomial (Fin N) R) :
    eval (fun j => φ (a j)) (MvPolynomial.map φ P) = φ (eval a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X Q i ih => simp [ih]

section PrimitiveSphereCompactness

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Constructor for `ℤ_[p]` from `x : ℚ_[p]` with `‖x‖ ≤ 1`. -/
def mkPadicInt (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, hx⟩

@[simp]
lemma coe_mkPadicInt (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ((mkPadicInt x hx : ℤ_[p]) : ℚ_[p]) = x := rfl

@[simp]
lemma algebraMap_padicInt_apply (z : ℤ_[p]) :
    algebraMap ℤ_[p] ℚ_[p] z = (z : ℚ_[p]) := rfl

/-- The primitive `p`-adic integer sphere `{ u : Fin N → ℤ_[p] | ∃ i, ‖u i‖ = 1 }`. -/
def primitiveSphere (p N : ℕ) [Fact (Nat.Prime p)] : Set (Fin N → ℤ_[p]) :=
  { u | ∃ i : Fin N, ‖u i‖ = 1 }

lemma isCompact_primitiveSphere (N : ℕ) : IsCompact (primitiveSphere p N) := by
  have heq : primitiveSphere p N = ⋃ i : Fin N, (fun u : Fin N → ℤ_[p] => ‖u i‖) ⁻¹' {1} := by
    ext u
    simp [primitiveSphere]
  rw [heq]
  refine IsClosed.isCompact ?_
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_singleton.preimage (continuous_norm.comp (continuous_apply i))

lemma primitiveSphere_nonempty {N : ℕ} (hN : 1 ≤ N) : (primitiveSphere p N).Nonempty := by
  let i₀ : Fin N := ⟨0, hN⟩
  refine ⟨fun i => if i = i₀ then 1 else 0, i₀, ?_⟩
  simp [i₀]

lemma continuous_eval_padicInt {N : ℕ} (P : MvPolynomial (Fin N) ℚ_[p]) :
    Continuous (fun u : Fin N → ℤ_[p] => eval (fun i => (u i : ℚ_[p])) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simpa using (continuous_const : Continuous fun _ : Fin N → ℤ_[p] => c)
  | add P₁ P₂ ih₁ ih₂ =>
      have : (fun u : Fin N → ℤ_[p] => eval (fun i => (u i : ℚ_[p])) (P₁ + P₂)) =
          fun u => eval (fun i => (u i : ℚ_[p])) P₁ + eval (fun i => (u i : ℚ_[p])) P₂ := by
        ext u; simp
      rw [this]
      exact ih₁.add ih₂
  | mul_X Q j ih =>
      have : (fun u : Fin N → ℤ_[p] => eval (fun i => (u i : ℚ_[p])) (Q * X j)) =
          fun u => eval (fun i => (u i : ℚ_[p])) Q * (u j : ℚ_[p]) := by
        ext u; simp
      rw [this]
      exact ih.mul (continuous_subtype_val.comp (continuous_apply j))

/-- On the compact primitive sphere `S`, an anisotropic form `F` satisfies `‖F(u)‖ ≥ p ^ (-M)`
for some `M : ℕ`. -/
lemma exists_primitiveSphere_lower_bound {N : ℕ} (hN : 1 ≤ N)
    (F : MvPolynomial (Fin N) ℚ_[p])
    (haniso : ∀ x : Fin N → ℚ_[p], x ≠ 0 → eval x F ≠ 0) :
    ∃ M : ℕ, ∀ u ∈ primitiveSphere p N,
      (p : ℝ) ^ (-(M : ℤ)) ≤ ‖eval (fun i => (u i : ℚ_[p])) F‖ := by
  let g : (Fin N → ℤ_[p]) → ℝ := fun u => ‖eval (fun i => (u i : ℚ_[p])) F‖
  have hg_cont : Continuous g := continuous_norm.comp (continuous_eval_padicInt F)
  obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
    (isCompact_primitiveSphere (p := p) N).exists_isMinOn (primitiveSphere_nonempty hN)
      hg_cont.continuousOn
  have hu₀_ne : (fun i => (u₀ i : ℚ_[p])) ≠ 0 := by
    rcases hu₀S with ⟨i, hi⟩
    intro h0
    have hzi : (u₀ i : ℚ_[p]) = 0 := congr_fun h0 i
    have hnorm0 : ‖u₀ i‖ = 0 := by
      have : u₀ i = 0 := PadicInt.coe_inj.mp (by simpa using hzi)
      simp [this]
    linarith
  have hg_pos : 0 < g u₀ := norm_pos_iff.mpr (haniso _ hu₀_ne)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / g u₀)
  have hpM_gt : 1 / g u₀ < (p : ℝ) ^ M := by
    have hge : (M : ℝ) ≤ (p : ℝ) ^ M := by
      have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      have hnat : M ≤ p ^ M := le_of_lt (Nat.lt_pow_self (by omega))
      exact_mod_cast hnat
    linarith
  have hpow_le : (p : ℝ) ^ (-(M : ℤ)) ≤ g u₀ := by
    rw [zpow_neg, zpow_natCast]
    have hpM_pos : 0 < (p : ℝ) ^ M := pow_pos (by linarith) M
    rw [inv_le_comm₀ hpM_pos hg_pos, ← one_div]
    exact le_of_lt hpM_gt
  refine ⟨M, fun u hu => hpow_le.trans (hu₀_min hu)⟩

end PrimitiveSphereCompactness

section SmithNormalFormMinimization

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Every vector of a `ℤ_[p]`-basis of `Fin N → ℤ_[p]` lies on the primitive sphere `S`. -/
lemma basis_mem_primitiveSphere {N : ℕ}
    (b : Module.Basis (Fin N) ℤ_[p] (Fin N → ℤ_[p])) (j : Fin N) :
    b j ∈ primitiveSphere p N := by
  by_contra hnot
  have hall_lt : ∀ i : Fin N, ‖b j i‖ < 1 := by
    intro i
    have hle : ‖b j i‖ ≤ 1 := PadicInt.norm_le_one _
    have hne : ‖b j i‖ ≠ 1 := fun h1 => hnot ⟨i, h1⟩
    exact lt_of_le_of_ne hle hne
  have hall_dvd : ∀ i : Fin N, ∃ w : ℤ_[p], b j i = (p : ℤ_[p]) * w :=
    fun i => (PadicInt.norm_lt_one_iff_dvd (b j i)).mp (hall_lt i)
  choose w hw using hall_dvd
  have hbj_eq : b j = (p : ℤ_[p]) • w := by
    ext i; simp [hw i]
  have hrepr1 : (b.repr (b j)) j = 1 := by simp
  rw [hbj_eq, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul] at hrepr1
  have hnorm1 : ‖(1 : ℤ_[p])‖ = ‖(p : ℤ_[p]) * (b.repr w j)‖ := congr_arg norm hrepr1.symm
  rw [norm_one, norm_mul, PadicInt.norm_p] at hnorm1
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hle_w : ‖b.repr w j‖ ≤ 1 := PadicInt.norm_le_one _
  have hprod_lt : (p : ℝ)⁻¹ * ‖b.repr w j‖ ≤ (p : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) hle_w
  linarith

/-- The column matrix of a `ℤ_[p]`-basis of `Fin N → ℤ_[p]` has unit determinant of norm `1`. -/
lemma basis_toMatrix_det_norm_one {N : ℕ}
    (b : Module.Basis (Fin N) ℤ_[p] (Fin N → ℤ_[p])) :
    ‖(((Pi.basisFun ℤ_[p] (Fin N)).toMatrix b).det : ℚ_[p])‖ = 1 := by
  let e0 := Pi.basisFun ℤ_[p] (Fin N)
  have hmul : e0.toMatrix b * b.toMatrix e0 = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip e0 b
  have hdet : (e0.toMatrix b).det * (b.toMatrix e0).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hisUnit : IsUnit (e0.toMatrix b).det :=
    isUnit_iff_exists_inv.mpr ⟨(b.toMatrix e0).det, hdet⟩
  exact PadicInt.isUnit_iff.mp hisUnit

/-- An integral linear model `(c, T)` of `F` over `ℤ_[p]`: `c ≠ 0`, `det T ≠ 0`, and
`c • substLinear T F` lifts to `MvPolynomial (Fin N) ℤ_[p]`. -/
def IsIntegralModel {N : ℕ} (F : MvPolynomial (Fin N) ℚ_[p])
    (c : ℚ_[p]) (T : Matrix (Fin N) (Fin N) ℚ_[p]) : Prop :=
  c ≠ 0 ∧ T.det ≠ 0 ∧
    ∃ G_int : MvPolynomial (Fin N) ℤ_[p],
      MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G_int = C c * substLinear T F

/-- The integer lattice-minimization weight `μ(c, T) := N · v_p(c) + 5 · v_p(det T)`. -/
noncomputable def modelWeight {N : ℕ} (c : ℚ_[p]) (T : Matrix (Fin N) (Fin N) ℚ_[p]) : ℤ :=
  (N : ℤ) * c.valuation + 5 * T.det.valuation

/-- Clear denominators of any vector or matrix entry in `ℚ_[p]` by multiplying by `p ^ K`. -/
lemma exists_pow_p_mul_norm_le_one {ι : Type*} [Fintype ι] (v : ι → ℚ_[p]) :
    ∃ K : ℕ, ∀ i : ι, ‖((p : ℚ_[p]) ^ K) * v i‖ ≤ 1 := by
  classical
  let bound : ℕ := Finset.univ.sup (fun i : ι => (-(v i).valuation).toNat)
  refine ⟨bound, fun i => ?_⟩
  by_cases hvi : v i = 0
  · simp [hvi]
  · rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hvi]
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    rw [← zpow_add₀ (by linarith)]
    have hle_bound : (-(v i).valuation).toNat ≤ bound :=
      Finset.le_sup (f := fun j : ι => (-(v j).valuation).toNat) (Finset.mem_univ i)
    have hexp_nonpos : (-(bound : ℤ)) + -(v i).valuation ≤ 0 := by omega
    exact zpow_le_one_of_nonpos₀ (by linarith) hexp_nonpos

/-- Every `F : MvPolynomial (Fin N) ℚ_[p]` admits at least one integral model (`T = 1`). -/
lemma exists_initial_integralModel {N : ℕ} (F : MvPolynomial (Fin N) ℚ_[p]) :
    ∃ (c : ℚ_[p]) (T : Matrix (Fin N) (Fin N) ℚ_[p]), IsIntegralModel F c T := by
  classical
  obtain ⟨K, hK⟩ := exists_pow_p_mul_norm_le_one (fun m : F.support => F.coeff m.1)
  let c : ℚ_[p] := (p : ℚ_[p]) ^ K
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hc_ne : c ≠ 0 := pow_ne_zero K hp_ne
  let T : Matrix (Fin N) (Fin N) ℚ_[p] := 1
  have hT_det : T.det ≠ 0 := by simp [T]
  let G_int : MvPolynomial (Fin N) ℤ_[p] :=
    ∑ m ∈ F.support.attach, monomial m.1 (mkPadicInt (c * F.coeff m.1) (hK m))
  refine ⟨c, T, hc_ne, hT_det, G_int, ?_⟩
  ext m
  simp only [T, substLinear_one_matrix, G_int, coeff_map, algebraMap_padicInt_apply, coeff_sum,
    coeff_monomial, coeff_C_mul]
  by_cases hm : m ∈ F.support
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hbm
      have hval : b.1 ≠ m := fun h => hbm (Subtype.ext h)
      simp [hval]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  · rw [Finset.sum_eq_zero]
    · simp [notMem_support_iff.mp hm]
    · intro b _; have hval : b.1 ≠ m := fun h => hm (h ▸ b.2); simp [hval]

/-- **Smith Normal Form Lower Bound on `modelWeight`**: If `F` is homogeneous of degree `5` and
anisotropic over `ℚ_[p]` (`1 ≤ N`), then `modelWeight c T` is bounded below across all integral
models `(c, T)` of `F`. -/
lemma modelWeight_lower_bound {N : ℕ} (hN : 1 ≤ N)
    (F : MvPolynomial (Fin N) ℚ_[p]) (hF_hom : F.IsHomogeneous 5)
    (haniso : ∀ x : Fin N → ℚ_[p], x ≠ 0 → eval x F ≠ 0) :
    ∃ B_low : ℤ, ∀ (c : ℚ_[p]) (T : Matrix (Fin N) (Fin N) ℚ_[p]),
      IsIntegralModel F c T → B_low ≤ modelWeight c T := by
  obtain ⟨M, hM⟩ := exists_primitiveSphere_lower_bound hN F haniso
  refine ⟨-((N : ℤ) * (M : ℤ)), fun c T ⟨hc_ne, hT_det, G_int, hG_int⟩ => ?_⟩
  obtain ⟨K, hK⟩ := exists_pow_p_mul_norm_le_one (fun ij : Fin N × Fin N => T ij.1 ij.2)
  let A : Matrix (Fin N) (Fin N) ℤ_[p] :=
    Matrix.of fun i j => mkPadicInt ((p : ℚ_[p]) ^ K * T i j) (hK (i, j))
  have hA_map : A.map (algebraMap ℤ_[p] ℚ_[p]) = ((p : ℚ_[p]) ^ K) • T := by
    ext i j; rfl
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hA_det_Q : ((A.det : ℤ_[p]) : ℚ_[p]) = ((p : ℚ_[p]) ^ K) ^ N * T.det := by
    have hd := RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) A
    change ((A.det : ℤ_[p]) : ℚ_[p]) = (A.map (algebraMap ℤ_[p] ℚ_[p])).det at hd
    rw [hd, hA_map, Matrix.det_smul, Fintype.card_fin]
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have : ((A.det : ℤ_[p]) : ℚ_[p]) = 0 := by simp [h0]
    rw [hA_det_Q] at this
    exact mul_ne_zero (pow_ne_zero N (pow_ne_zero K hp_ne)) hT_det this
  have hA_inj : Function.Injective A.mulVecLin := by
    intro x y hxy
    have hsub : A.mulVec (x - y) = 0 := by
      change A.mulVecLin (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hadj : (A.adjugate * A).mulVec (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    ext i
    have hi : A.det * (x i - y i) = 0 := congr_fun hadj i
    have hxy0 : x i - y i = 0 := (mul_eq_zero.mp hi).resolve_left hA_det_ne
    exact congr_arg Subtype.val (sub_eq_zero.mp hxy0)
  let e0 := Pi.basisFun ℤ_[p] (Fin N)
  let L := LinearMap.range A.mulVecLin
  rcases Submodule.smithNormalForm e0 L with ⟨n, snf⟩
  let eRange : (Fin N → ℤ_[p]) ≃ₗ[ℤ_[p]] L := LinearEquiv.ofInjective A.mulVecLin hA_inj
  let bDom0 : Module.Basis (Fin n) ℤ_[p] (Fin N → ℤ_[p]) := snf.bN.map eRange.symm
  have hn_eq : n = N := by
    have eIdx : Fin n ≃ Fin N := bDom0.indexEquiv e0
    simpa using Fintype.card_congr eIdx
  let eFin : Fin n ≃ Fin N := finCongr hn_eq
  let bDom : Module.Basis (Fin N) ℤ_[p] (Fin N → ℤ_[p]) := bDom0.reindex eFin
  let fEmb : Fin N ↪ Fin N := eFin.symm.toEmbedding.trans snf.f
  have hf_bij : Function.Bijective fEmb :=
    (Fintype.bijective_iff_injective_and_card fEmb).mpr ⟨fEmb.injective, rfl⟩
  let ePerm : Fin N ≃ Fin N := Equiv.ofBijective fEmb hf_bij
  let bM' : Module.Basis (Fin N) ℤ_[p] (Fin N → ℤ_[p]) := snf.bM.reindex ePerm.symm
  let aDiag : Fin N → ℤ_[p] := fun i => snf.a (eFin.symm i)
  have hsnf_eq : ∀ i : Fin N, A.mulVec (bDom i) = aDiag i • bM' i := by
    intro i
    let i0 : Fin n := eFin.symm i
    have hbDom : bDom i = eRange.symm (snf.bN i0) := by
      change (bDom0.reindex eFin) i = _
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    have hApp : A.mulVec (eRange.symm (snf.bN i0)) = (snf.bN i0 : Fin N → ℤ_[p]) := by
      change (A.mulVecLin (eRange.symm (snf.bN i0))) = (snf.bN i0 : Fin N → ℤ_[p])
      have h1 : eRange (eRange.symm (snf.bN i0)) = snf.bN i0 := eRange.apply_symm_apply _
      exact congr_arg Subtype.val h1
    have hbM' : bM' i = snf.bM (snf.f i0) := by
      change (snf.bM.reindex ePerm.symm) i = _
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      rfl
    rw [hbDom, hApp, snf.snf i0, hbM']
  have hMat : A * e0.toMatrix bDom = e0.toMatrix bM' * Matrix.diagonal aDiag := by
    ext r i
    have h1 : ∀ r' c', (e0.toMatrix bDom) r' c' = bDom c' r' := fun _ _ => rfl
    have h2 : ∀ r' c', (e0.toMatrix bM') r' c' = bM' c' r' := fun _ _ => rfl
    have lhs_eq : (A * e0.toMatrix bDom) r i = (A.mulVec (bDom i)) r := by
      simp only [Matrix.mul_apply, h1, Matrix.mulVec, dotProduct]
    have rhs_eq :
        (e0.toMatrix bM' * Matrix.diagonal aDiag) r i = aDiag i * bM' i r := by
      rw [Matrix.mul_diagonal, h2, mul_comm]
    rw [lhs_eq, rhs_eq, hsnf_eq i, Pi.smul_apply, smul_eq_mul]
  have hProdNorm : (∏ i : Fin N, ‖(aDiag i : ℚ_[p])‖) = ‖(A.det : ℚ_[p])‖ := by
    have hdet_eq : A.det * (e0.toMatrix bDom).det =
        (e0.toMatrix bM').det * ∏ i : Fin N, aDiag i := by
      have hd := congr_arg Matrix.det hMat
      rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
    have hcast :
        (algebraMap ℤ_[p] ℚ_[p]) (A.det * (e0.toMatrix bDom).det) =
          (algebraMap ℤ_[p] ℚ_[p]) ((e0.toMatrix bM').det * ∏ i : Fin N, aDiag i) :=
      congr_arg (algebraMap ℤ_[p] ℚ_[p]) hdet_eq
    rw [map_mul, map_mul, map_prod] at hcast
    have hN1 := congr_arg norm hcast
    rw [norm_mul, norm_mul, norm_prod] at hN1
    simp only [algebraMap_padicInt_apply] at hN1
    rw [basis_toMatrix_det_norm_one bDom, basis_toMatrix_det_norm_one bM', mul_one, one_mul]
      at hN1
    exact hN1.symm
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h_each : ∀ i : Fin N,
      ‖c‖ * ((p : ℝ) ^ (5 * (K : ℤ))) * ‖(aDiag i : ℚ_[p])‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ)) ≤ 1 := by
    intro i
    let u := bDom i
    let w := bM' i
    have hw_S : w ∈ primitiveSphere p N := basis_mem_primitiveSphere bM' i
    have hG_le1 : ‖eval (fun j => (u j : ℚ_[p])) (C c * substLinear T F)‖ ≤ 1 := by
      rw [← hG_int]
      have hev := eval_map_apply (algebraMap ℤ_[p] ℚ_[p]) u G_int
      simp only [algebraMap_padicInt_apply] at hev
      rw [hev]
      exact PadicInt.norm_le_one (eval u G_int)
    have hTu : T.mulVec (fun j => (u j : ℚ_[p])) =
        (((p : ℚ_[p]) ^ K)⁻¹ * (aDiag i : ℚ_[p])) • (fun j => (w j : ℚ_[p])) := by
      have hAu : (A.map (algebraMap ℤ_[p] ℚ_[p])).mulVec (fun j => (u j : ℚ_[p])) =
          (aDiag i : ℚ_[p]) • (fun j => (w j : ℚ_[p])) := by
        ext r
        have hr := congr_fun (hsnf_eq i) r
        have hcast : ((A.mulVec u r : ℤ_[p]) : ℚ_[p]) = ((aDiag i * w r : ℤ_[p]) : ℚ_[p]) :=
          congr_arg Subtype.val hr
        simpa [Matrix.mulVec, dotProduct] using hcast
      rw [hA_map, Matrix.smul_mulVec] at hAu
      have hpK_ne : (p : ℚ_[p]) ^ K ≠ 0 := pow_ne_zero K hp_ne
      calc
        T.mulVec (fun j => (u j : ℚ_[p]))
            = ((p : ℚ_[p]) ^ K)⁻¹ • (((p : ℚ_[p]) ^ K) • T.mulVec (fun j => (u j : ℚ_[p]))) := by
                rw [smul_smul, inv_mul_cancel₀ hpK_ne, one_smul]
        _ = ((p : ℚ_[p]) ^ K)⁻¹ • ((aDiag i : ℚ_[p]) • (fun j => (w j : ℚ_[p]))) := by rw [hAu]
        _ = (((p : ℚ_[p]) ^ K)⁻¹ * (aDiag i : ℚ_[p])) • (fun j => (w j : ℚ_[p])) :=
              smul_smul _ _ _
    rw [map_mul, eval_C, eval_substLinear, hTu, isHomogeneous_eval_smul hF_hom, norm_mul,
      norm_mul, norm_pow, norm_mul, norm_inv, Padic.norm_p_pow, mul_pow] at hG_le1
    have hpK_inv : (((p : ℝ) ^ (-(K : ℤ)))⁻¹) ^ 5 = (p : ℝ) ^ (5 * (K : ℤ)) := by
      rw [← zpow_neg, neg_neg, ← zpow_natCast, ← zpow_mul]
      ring_nf
    rw [hpK_inv] at hG_le1
    have hFw : (p : ℝ) ^ (-(M : ℤ)) ≤ ‖eval (fun j => (w j : ℚ_[p])) F‖ := hM w hw_S
    have hnn : 0 ≤ ‖c‖ * (p : ℝ) ^ (5 * (K : ℤ)) * ‖(aDiag i : ℚ_[p])‖ ^ 5 :=
      mul_nonneg (mul_nonneg (norm_nonneg c) (zpow_nonneg hp_pos.le _))
        (pow_nonneg (norm_nonneg _) 5)
    calc
      ‖c‖ * (p : ℝ) ^ (5 * (K : ℤ)) * ‖(aDiag i : ℚ_[p])‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ))
          ≤ ‖c‖ * (p : ℝ) ^ (5 * (K : ℤ)) * ‖(aDiag i : ℚ_[p])‖ ^ 5 *
              ‖eval (fun j => (w j : ℚ_[p])) F‖ := mul_le_mul_of_nonneg_left hFw hnn
      _ ≤ 1 := by simpa [mul_assoc] using hG_le1
  have hProd_le1 :
      (∏ i : Fin N,
        (‖c‖ * (p : ℝ) ^ (5 * (K : ℤ)) * ‖(aDiag i : ℚ_[p])‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ)))) ≤ 1 := by
    have hnn_term : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ‖c‖ * (p : ℝ) ^ (5 * (K : ℤ)) * ‖(aDiag i : ℚ_[p])‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ)) :=
      fun i _ => mul_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg c) (zpow_nonneg hp_pos.le _))
          (pow_nonneg (norm_nonneg _) 5))
        (zpow_nonneg hp_pos.le _)
    exact (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ => ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩
      (fun i hi => ⟨hnn_term i hi, h_each i⟩)).2
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow,
    hProdNorm] at hProd_le1
  have hAdet_norm : ‖(A.det : ℚ_[p])‖ = (p : ℝ) ^ (-(N * K : ℤ)) * ‖T.det‖ := by
    have h1 := congr_arg norm hA_det_Q
    rw [norm_mul, norm_pow, Padic.norm_p_pow, ← zpow_natCast _ N, ← zpow_mul] at h1
    simpa [mul_comm] using h1
  rw [hAdet_norm, mul_pow, ← zpow_natCast _ 5, ← zpow_natCast ((p : ℝ) ^ (5 * (K : ℤ))) N,
    ← zpow_natCast ((p : ℝ) ^ (-(M : ℤ))) N, ← zpow_mul, ← zpow_mul, ← zpow_mul] at hProd_le1
  push_cast at hProd_le1
  have hCancel :
      (p : ℝ) ^ (5 * (K : ℤ) * (N : ℤ)) * (p : ℝ) ^ (-((N : ℤ) * (K : ℤ)) * 5) = 1 := by
    rw [← zpow_add₀ (by linarith)]
    have : 5 * (K : ℤ) * (N : ℤ) + -((N : ℤ) * (K : ℤ)) * 5 = 0 := by ring
    rw [this, zpow_zero]
  have hMain_norm :
      ‖c‖ ^ N * ‖T.det‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ) * (N : ℤ)) ≤ 1 := by
    calc
      ‖c‖ ^ N * ‖T.det‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ) * (N : ℤ))
          = ‖c‖ ^ N * (p : ℝ) ^ (5 * (K : ℤ) * (N : ℤ)) *
              ((p : ℝ) ^ (-((N : ℤ) * (K : ℤ)) * 5) * ‖T.det‖ ^ 5) *
              (p : ℝ) ^ (-(M : ℤ) * (N : ℤ)) := by
            calc
              ‖c‖ ^ N * ‖T.det‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ) * (N : ℤ))
                  = ‖c‖ ^ N * 1 * ‖T.det‖ ^ 5 * (p : ℝ) ^ (-(M : ℤ) * (N : ℤ)) := by ring
              _ = _ := by rw [← hCancel]; ring
      _ ≤ 1 := hProd_le1
  rw [Padic.norm_eq_zpow_neg_valuation hc_ne, Padic.norm_eq_zpow_neg_valuation hT_det,
    ← zpow_natCast _ N, ← zpow_natCast _ 5, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ (by linarith), ← zpow_add₀ (by linarith)] at hMain_norm
  push_cast at hMain_norm
  have hexp_nonpos :
      -c.valuation * (N : ℤ) + -T.det.valuation * 5 + -(M : ℤ) * (N : ℤ) ≤ 0 := by
    by_contra hpos
    have hgt1 : (1 : ℝ) < (p : ℝ) ^
        (-c.valuation * (N : ℤ) + -T.det.valuation * 5 + -(M : ℤ) * (N : ℤ)) :=
      one_lt_zpow₀ hp_gt1 (by omega)
    linarith
  unfold modelWeight
  linarith

end SmithNormalFormMinimization

section MinimalModPReduction

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Univariate restriction `X ↦ update a i₀ X` of a multivariate polynomial over `ℤ_[p]`. -/
noncomputable def sliceUnivariate {N : ℕ} (a : Fin N → ℤ_[p]) (i₀ : Fin N)
    (G : MvPolynomial (Fin N) ℤ_[p]) : Polynomial ℤ_[p] :=
  eval₂ Polynomial.C (fun j => if j = i₀ then Polynomial.X else Polynomial.C (a j)) G

lemma eval_sliceUnivariate {N : ℕ} (a : Fin N → ℤ_[p]) (i₀ : Fin N)
    (G : MvPolynomial (Fin N) ℤ_[p]) (z : ℤ_[p]) :
    (sliceUnivariate a i₀ G).eval z = eval (Function.update a i₀ z) G := by
  unfold sliceUnivariate
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add G₁ G₂ ih₁ ih₂ => simp [eval₂_add, ih₁, ih₂]
  | mul_X Q j ih =>
      simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, ih]
      congr 1
      by_cases hji : j = i₀
      · subst hji; simp
      · simp [hji]

lemma derivative_sliceUnivariate {N : ℕ} (a : Fin N → ℤ_[p]) (i₀ : Fin N)
    (G : MvPolynomial (Fin N) ℤ_[p]) :
    (sliceUnivariate a i₀ G).derivative = sliceUnivariate a i₀ (pderiv i₀ G) := by
  unfold sliceUnivariate
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add G₁ G₂ ih₁ ih₂ => simp [eval₂_add, ih₁, ih₂]
  | mul_X Q j ih =>
      rw [eval₂_mul, Polynomial.derivative_mul, ih, Derivation.leibniz,
        pderiv_X, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
      by_cases hji : j = i₀
      · subst hji
        simp only [ite_true, Polynomial.derivative_X, mul_one, Pi.single_eq_same, eval₂_one]
        ring
      · simp only [hji, ite_false, Polynomial.derivative_C, mul_zero]
        have hzero : (Pi.single i₀ 1 : Fin N → MvPolynomial (Fin N) ℤ_[p]) j = 0 := by simp [hji]
        rw [hzero, eval₂_zero, mul_zero, zero_add]
        ring

lemma isHomogeneous_of_map_padic {N d : ℕ} {G_int : MvPolynomial (Fin N) ℤ_[p]}
    (hmap : (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G_int).IsHomogeneous d) :
    G_int.IsHomogeneous d := by
  intro m hm
  have hm_Q : (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G_int).coeff m ≠ 0 := by
    rw [coeff_map]
    intro h0
    exact hm (PadicInt.coe_inj.mp (by simpa using h0))
  exact hmap hm_Q

lemma padicInt_toZMod_eq_zero_iff_dvd (z : ℤ_[p]) :
    PadicInt.toZMod z = 0 ↔ (p : ℤ_[p]) ∣ z := by
  have hker : z ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ↔
      z ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  rw [RingHom.mem_ker, Ideal.mem_span_singleton] at hker
  exact hker

/-- Dividing an integral model `G_raw` whose coefficients are all divisible by `p` produces an
integral model with `c' = c₀ * p⁻¹`. -/
lemma divide_integral_poly_by_p {N : ℕ}
    (F : MvPolynomial (Fin N) ℚ_[p]) (c₀ : ℚ_[p]) (T : Matrix (Fin N) (Fin N) ℚ_[p])
    (G_raw : MvPolynomial (Fin N) ℤ_[p])
    (hG_raw_map : MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G_raw = C c₀ * substLinear T F)
    (hdvd : ∀ m : Fin N →₀ ℕ, (p : ℤ_[p]) ∣ G_raw.coeff m) :
    ∃ G'_int : MvPolynomial (Fin N) ℤ_[p],
      MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G'_int =
        C (c₀ * (p : ℚ_[p])⁻¹) * substLinear T F := by
  classical
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  choose qm hqm using hdvd
  let G'_int : MvPolynomial (Fin N) ℤ_[p] := ∑ m ∈ G_raw.support, monomial m (qm m)
  refine ⟨G'_int, ?_⟩
  apply mul_left_cancel₀ (a := (C (p : ℚ_[p]) : MvPolynomial (Fin N) ℚ_[p]))
  · intro hCp0
    have : (C (p : ℚ_[p]) : MvPolynomial (Fin N) ℚ_[p]).coeff 0 = 0 := by simp [hCp0]
    simp [hp_ne] at this
  have hLHS :
      (C (p : ℚ_[p]) : MvPolynomial (Fin N) ℚ_[p]) *
          MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G'_int =
        MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G_raw := by
    have hp_alg :
        (C (p : ℚ_[p]) : MvPolynomial (Fin N) ℚ_[p]) =
          MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) (C (p : ℤ_[p]) : MvPolynomial (Fin N) ℤ_[p]) := by
      simp
    rw [hp_alg, ← map_mul]
    congr 1
    conv_rhs => rw [G_raw.as_sum]
    simp only [G'_int, Finset.mul_sum, C_mul_monomial]
    refine Finset.sum_congr rfl fun m _ => by rw [← hqm m]
  rw [hLHS, hG_raw_map, C_mul]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_comm (C (p : ℚ_[p])), mul_assoc, ← C_mul, mul_inv_cancel₀ hp_ne, map_one, mul_one]

/-- Coefficient formula under diagonal `p`-scaling of the first `k` coordinates. -/
lemma substLinear_diagonal_p_coeff {N : ℕ} (k : ℕ)
    (G₁_int : MvPolynomial (Fin N) ℤ_[p]) (m : Fin N →₀ ℕ) :
    (substLinear (Matrix.diagonal fun i : Fin N => if i.val < k then (p : ℤ_[p]) else 1)
        G₁_int).coeff m =
      ((p : ℤ_[p]) ^ degFirstBlock k m) * G₁_int.coeff m := by
  classical
  let diagEntry : Fin N → ℤ_[p] := fun i => if i.val < k then (p : ℤ_[p]) else 1
  let D_int : Matrix (Fin N) (Fin N) ℤ_[p] := Matrix.diagonal diagEntry
  change (substLinear D_int G₁_int).coeff m = _
  have hmon_subst : ∀ d : Fin N →₀ ℕ, ∀ r : ℤ_[p],
      substLinear D_int (monomial d r) =
        monomial d (((p : ℤ_[p]) ^ degFirstBlock k d) * r) := by
    intro d r
    unfold substLinear
    rw [eval₂_monomial]
    have hlin : ∀ i : Fin N, (∑ j : Fin N, C (D_int i j) * X j) = C (diagEntry i) * X i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [D_int]
      · intro j _ hji; simp [D_int, Matrix.diagonal_apply_ne _ hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hlin]
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have hprod_split :
        (∏ i : Fin N, (C (diagEntry i) * (X i : MvPolynomial (Fin N) ℤ_[p])) ^ d i) =
          C ((p : ℤ_[p]) ^ degFirstBlock k d) * monomial d 1 := by
      calc
        (∏ i : Fin N, (C (diagEntry i) * (X i : MvPolynomial (Fin N) ℤ_[p])) ^ d i)
            = (∏ i : Fin N, C (diagEntry i ^ d i)) *
                ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℤ_[p]) ^ d i := by
              simp_rw [mul_pow, ← map_pow]
              exact Finset.prod_mul_distrib
        _ = C (∏ i : Fin N, diagEntry i ^ d i) * monomial d 1 := by
              rw [← map_prod, monomial_eq, C_1, one_mul,
                Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        _ = C ((p : ℤ_[p]) ^ degFirstBlock k d) * monomial d 1 := by
              congr 2
              have hdiag_prod :
                  (∏ i : Fin N, diagEntry i ^ d i) =
                    ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k),
                      (p : ℤ_[p]) ^ d i := by
                rw [← Finset.prod_subset (Finset.subset_univ _)]
                · refine Finset.prod_congr rfl fun i hi => ?_
                  have hik : i.val < k := (Finset.mem_filter.mp hi).2
                  simp [diagEntry, hik]
                · intro i _ hi_not
                  have hnot : ¬ i.val < k := fun h =>
                    hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  simp [diagEntry, hnot]
              rw [hdiag_prod, Finset.prod_pow_eq_pow_sum]
              rfl
    rw [hprod_split, ← mul_assoc, ← C_mul, C_mul_monomial, mul_one, mul_comm r]
  conv_lhs => rw [G₁_int.as_sum, substLinear_eq_hom, map_sum]
  rw [coeff_sum]
  have hterm : ∀ d ∈ G₁_int.support,
      (substLinearHom D_int (monomial d (G₁_int.coeff d))).coeff m =
        if d = m then ((p : ℤ_[p]) ^ degFirstBlock k m) * G₁_int.coeff m else 0 := by
    intro d _
    rw [← substLinear_eq_hom, hmon_subst, coeff_monomial]
    by_cases hdm : d = m
    · subst hdm; simp
    · simp [hdm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm_supp : m ∈ G₁_int.support
  · simp [hm_supp]
  · simp [notMem_support_iff.mp hm_supp]

/-- Hensel's lemma implies that the mod-`p` reduction of an integral model of an anisotropic form
has no nonsingular zero in `Fin N → ZMod p`. -/
lemma minimal_model_no_nonsingular_zero {N : ℕ}
    (F : MvPolynomial (Fin N) ℚ_[p])
    (haniso : ∀ x : Fin N → ℚ_[p], x ≠ 0 → eval x F ≠ 0)
    (c₀ : ℚ_[p]) (hc₀_ne : c₀ ≠ 0)
    (T₀ : Matrix (Fin N) (Fin N) ℚ_[p]) (hT₀_det : T₀.det ≠ 0)
    (G_int : MvPolynomial (Fin N) ℤ_[p]) (hG_hom : G_int.IsHomogeneous 5)
    (hG_int : MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G_int = C c₀ * substLinear T₀ F) :
    ∀ x : Fin N → ZMod p,
      eval x (MvPolynomial.map PadicInt.toZMod G_int) = 0 →
        ∀ i : Fin N, eval x (pderiv i (MvPolynomial.map PadicInt.toZMod G_int)) = 0 := by
  let f := MvPolynomial.map PadicInt.toZMod G_int
  have hf_hom : f.IsHomogeneous 5 := hG_hom.map PadicInt.toZMod
  intro x hfx i₀
  by_contra hder_ne
  have hx_ne : x ≠ 0 := by
    intro hx0
    subst hx0
    have h4 : (pderiv i₀ f).IsHomogeneous 4 := isHomogeneous_pderiv hf_hom i₀
    exact hder_ne (eval_zero_of_isHomogeneous_pos h4 (by omega))
  let a : Fin N → ℤ_[p] := fun j => ((x j).val : ℤ_[p])
  have ha_mod : ∀ j : Fin N, PadicInt.toZMod (a j) = x j := fun j => by simp [a]
  let P₁ : Polynomial ℤ_[p] := sliceUnivariate a i₀ G_int
  have hP₁_mod : PadicInt.toZMod (P₁.eval (a i₀)) = 0 := by
    rw [eval_sliceUnivariate, Function.update_eq_self, ← eval_map_apply PadicInt.toZMod a G_int]
    have ha_eq : (fun j => PadicInt.toZMod (a j)) = x := funext ha_mod
    rwa [ha_eq]
  have hP₁'_mod : PadicInt.toZMod (P₁.derivative.eval (a i₀)) ≠ 0 := by
    rw [derivative_sliceUnivariate, eval_sliceUnivariate, Function.update_eq_self,
      ← eval_map_apply PadicInt.toZMod a (pderiv i₀ G_int)]
    have hpderiv_map : pderiv i₀ f = MvPolynomial.map PadicInt.toZMod (pderiv i₀ G_int) := by
      ext m
      simp [f, coeff_pderiv, coeff_map]
    have ha_eq : (fun j => PadicInt.toZMod (a j)) = x := funext ha_mod
    rw [← hpderiv_map, ha_eq]
    exact hder_ne
  have hnorm_lt1 : ‖P₁.eval (a i₀)‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]
    exact (padicInt_toZMod_eq_zero_iff_dvd _).mp hP₁_mod
  have hnorm_eq1 : ‖P₁.derivative.eval (a i₀)‖ = 1 := by
    by_contra hne1
    have hlt1 : ‖P₁.derivative.eval (a i₀)‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
    have hdvd := (PadicInt.norm_lt_one_iff_dvd _).mp hlt1
    exact hP₁'_mod ((padicInt_toZMod_eq_zero_iff_dvd _).mpr hdvd)
  have hHensel_hyp :
      ‖(Polynomial.aeval (a i₀)) P₁‖ < ‖(Polynomial.aeval (a i₀)) P₁.derivative‖ ^ 2 := by
    rw [Polynomial.coe_aeval_eq_eval, hnorm_eq1, one_pow]
    exact hnorm_lt1
  obtain ⟨z, hz_root, hz_dist, _, _⟩ := hensels_lemma hHensel_hyp
  rw [Polynomial.coe_aeval_eq_eval] at hz_root
  rw [Polynomial.coe_aeval_eq_eval, hnorm_eq1] at hz_dist
  let y : Fin N → ℤ_[p] := Function.update a i₀ z
  have hy_ne_Q : (fun j => (y j : ℚ_[p])) ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, x j₀ ≠ 0 := Function.ne_iff.mp hx_ne
    intro hy0
    have hyj₀ : y j₀ = 0 := PadicInt.coe_inj.mp (by simpa using congr_fun hy0 j₀)
    have hmod_y : PadicInt.toZMod (y j₀) = x j₀ := by
      by_cases hj : j₀ = i₀
      · subst hj
        simp only [y, Function.update_self]
        have hsub_dvd : (p : ℤ_[p]) ∣ (z - a j₀) :=
          (PadicInt.norm_lt_one_iff_dvd _).mp hz_dist
        have hsub_mod : PadicInt.toZMod (z - a j₀) = 0 :=
          (padicInt_toZMod_eq_zero_iff_dvd _).mpr hsub_dvd
        rw [map_sub, sub_eq_zero] at hsub_mod
        rw [hsub_mod, ha_mod]
      · simp [y, Function.update_of_ne hj, ha_mod]
    rw [hyj₀, map_zero] at hmod_y
    exact hj₀ hmod_y.symm
  have hGy_zero : eval (fun j => (y j : ℚ_[p])) (C c₀ * substLinear T₀ F) = 0 := by
    rw [← hG_int]
    have hev := eval_map_apply (algebraMap ℤ_[p] ℚ_[p]) y G_int
    simp only [algebraMap_padicInt_apply] at hev
    rw [hev]
    have hyG : eval y G_int = 0 := by
      simpa only [y, P₁, eval_sliceUnivariate] using hz_root
    simp [hyG]
  rw [map_mul, eval_C, eval_substLinear] at hGy_zero
  have hF_zero : eval (T₀.mulVec (fun j => (y j : ℚ_[p]))) F = 0 :=
    (mul_eq_zero.mp hGy_zero).resolve_left hc₀_ne
  have hTy_ne : T₀.mulVec (fun j => (y j : ℚ_[p])) ≠ 0 := by
    intro h0
    have hadj : (T₀.adjugate * T₀).mulVec (fun j => (y j : ℚ_[p])) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    apply hy_ne_Q
    ext j
    exact (mul_eq_zero.mp (congr_fun hadj j)).resolve_left hT₀_det
  exact haniso _ hTy_ne hF_zero

/-- **Main `p`-adic Lattice Minimization Theorem**:
If `p > 5` is prime, `26 ≤ N`, and `F : MvPolynomial (Fin N) ℚ_[p]` is a homogeneous quintic form
with no nontrivial zero over `ℚ_[p]`, then there exist a non-zero homogeneous quintic form
`f : MvPolynomial (Fin N) (ZMod p)` and a linear subspace
`V : Submodule (ZMod p) (Fin N → ZMod p)` such that:
1. `f` has no nonsingular zero in `Fin N → ZMod p` (`eval x f = 0 → ∀ i, eval x (pderiv i f) = 0`),
2. `f` vanishes identically on `V` (`∀ v ∈ V, eval v f = 0`),
3. `V` has maximal dimension among all subspaces on which `f` vanishes, and
4. `Module.finrank (ZMod p) V + 6 ≤ N`. -/
theorem exists_minimal_mod_p_quintic (hp5 : 5 < p) {N : ℕ} (hN : 26 ≤ N)
    (F : MvPolynomial (Fin N) ℚ_[p]) (hF_hom : F.IsHomogeneous 5)
    (haniso : ∀ x : Fin N → ℚ_[p], x ≠ 0 → eval x F ≠ 0) :
    ∃ (f : MvPolynomial (Fin N) (ZMod p)) (V : Submodule (ZMod p) (Fin N → ZMod p)),
      f ≠ 0 ∧
      f.IsHomogeneous 5 ∧
      (∀ x : Fin N → ZMod p, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0) ∧
      (∀ v ∈ V, eval v f = 0) ∧
      (∀ W : Submodule (ZMod p) (Fin N → ZMod p),
        (∀ w ∈ W, eval w f = 0) → Module.finrank (ZMod p) W ≤ Module.finrank (ZMod p) V) ∧
      Module.finrank (ZMod p) V + 6 ≤ N := by
  have hN1 : 1 ≤ N := by omega
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  -- 1. Minimize modelWeight across all integral models of F
  let P_wt : ℤ → Prop := fun z =>
    ∃ (c : ℚ_[p]) (T : Matrix (Fin N) (Fin N) ℚ_[p]), IsIntegralModel F c T ∧ modelWeight c T = z
  obtain ⟨B_low, hB_low⟩ := modelWeight_lower_bound hN1 F hF_hom haniso
  obtain ⟨c_init, T_init, h_init⟩ := exists_initial_integralModel F
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, P_wt z → b ≤ z :=
    ⟨B_low, fun z ⟨c, T, hcT, hz⟩ => hz ▸ hB_low c T hcT⟩
  have hinh : ∃ z : ℤ, P_wt z :=
    ⟨modelWeight c_init T_init, c_init, T_init, h_init, rfl⟩
  obtain ⟨μ₀, ⟨c₀, T₀, ⟨hc₀_ne, hT₀_det, G_int, hG_int⟩, hμ₀_eq⟩, hμ₀_min⟩ :=
    Int.exists_least_of_bdd hbdd hinh
  have hG_hom_Q : (C c₀ * substLinear T₀ F).IsHomogeneous 5 :=
    (substLinear_isHomogeneous T₀ hF_hom).C_mul c₀
  have hG_hom : G_int.IsHomogeneous 5 :=
    isHomogeneous_of_map_padic (by rwa [hG_int])
  let f : MvPolynomial (Fin N) (ZMod p) := MvPolynomial.map PadicInt.toZMod G_int
  have hf_hom : f.IsHomogeneous 5 := hG_hom.map PadicInt.toZMod
  -- 2. Prove f ≠ 0 by minimality of μ₀
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hdvd : ∀ m : Fin N →₀ ℕ, (p : ℤ_[p]) ∣ G_int.coeff m := by
      intro m
      apply (padicInt_toZMod_eq_zero_iff_dvd _).mp
      have hm0 : f.coeff m = 0 := by simp [hf0]
      rwa [coeff_map] at hm0
    obtain ⟨G'_int, hG'_map⟩ := divide_integral_poly_by_p F c₀ T₀ G_int hG_int hdvd
    let c' : ℚ_[p] := c₀ * (p : ℚ_[p])⁻¹
    have hc'_ne : c' ≠ 0 := mul_ne_zero hc₀_ne (inv_ne_zero hp_ne)
    have hval_c' : c'.valuation = c₀.valuation - 1 := by
      have hmul : c' * (p : ℚ_[p]) = c₀ := by simp [c', mul_assoc, inv_mul_cancel₀ hp_ne]
      have hv := Padic.valuation_mul hc'_ne hp_ne
      rw [hmul, Padic.valuation_p] at hv
      omega
    have h_wt_ge : μ₀ ≤ modelWeight c' T₀ :=
      hμ₀_min _ ⟨c', T₀, ⟨hc'_ne, hT₀_det, G'_int, hG'_map⟩, rfl⟩
    rw [← hμ₀_eq] at h_wt_ge
    unfold modelWeight at h_wt_ge
    rw [hval_c'] at h_wt_ge
    have : (26 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    linarith
  -- 3. No nonsingular zero in Fin N → ZMod p
  have hf_sing : ∀ x : Fin N → ZMod p, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0 :=
    minimal_model_no_nonsingular_zero F haniso c₀ hc₀_ne T₀ hT₀_det G_int hG_hom hG_int
  -- 4. Maximal-dimension zero subspace V ≤ (Fin N → ZMod p)
  classical
  let AllZeroSub : Finset (Submodule (ZMod p) (Fin N → ZMod p)) :=
    Finset.univ.filter (fun W : Submodule (ZMod p) (Fin N → ZMod p) => ∀ w ∈ W, eval w f = 0)
  have hBot_mem : (⊥ : Submodule (ZMod p) (Fin N → ZMod p)) ∈ AllZeroSub := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun w hw => ?_⟩
    rw [Submodule.mem_bot] at hw
    subst hw
    exact eval_zero_of_isHomogeneous_pos hf_hom (by omega)
  obtain ⟨V, hV_mem, hV_max⟩ :=
    AllZeroSub.exists_max_image (fun W => Module.finrank (ZMod p) W) ⟨⊥, hBot_mem⟩
  have hV_van : ∀ v ∈ V, eval v f = 0 := (Finset.mem_filter.mp hV_mem).2
  have hV_max' : ∀ W : Submodule (ZMod p) (Fin N → ZMod p),
      (∀ w ∈ W, eval w f = 0) → Module.finrank (ZMod p) W ≤ Module.finrank (ZMod p) V :=
    fun W hW => hV_max W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)
  -- 5. Prove Module.finrank (ZMod p) V + 6 ≤ N via adapted basis & diagonal p-scaling
  let s := Module.finrank (ZMod p) V
  obtain ⟨U_comp, hUV_compl⟩ := V.exists_isCompl
  have hVU_compl : IsCompl U_comp V := hUV_compl.symm
  let k := Module.finrank (ZMod p) U_comp
  let eUV : (U_comp × V) ≃ₗ[ZMod p] (Fin N → ZMod p) :=
    Submodule.prodEquivOfIsCompl U_comp V hVU_compl
  let bU := Module.finBasis (ZMod p) U_comp
  let bV := Module.finBasis (ZMod p) V
  let bSum : Module.Basis (Fin k ⊕ Fin s) (ZMod p) (Fin N → ZMod p) := (bU.prod bV).map eUV
  let e0_mod := Pi.basisFun (ZMod p) (Fin N)
  have hks_eq : k + s = N := by
    have eIdx : Fin k ⊕ Fin s ≃ Fin N := bSum.indexEquiv e0_mod
    simpa using Fintype.card_congr eIdx
  let eFinKS : Fin k ⊕ Fin s ≃ Fin N := finSumFinEquiv.trans (finCongr hks_eq)
  let bAd : Module.Basis (Fin N) (ZMod p) (Fin N → ZMod p) := bSum.reindex eFinKS
  have hbAd_tail : ∀ j : Fin N, k ≤ j.val → bAd j ∈ V := by
    intro j hkj
    let j_tail : Fin s := ⟨j.val - k, by omega⟩
    have heq_j : eFinKS (Sum.inr j_tail) = j := by
      ext; simp [eFinKS, j_tail]; omega
    have hb : bAd j = eUV (0, bV j_tail) := by
      rw [← heq_j]; simp [bAd, bSum]
    rw [hb]
    change ((0 : U_comp) : Fin N → ZMod p) + (bV j_tail : Fin N → ZMod p) ∈ V
    rw [ZeroMemClass.coe_zero, zero_add]
    exact (bV j_tail).2
  let B_mod : Matrix (Fin N) (Fin N) (ZMod p) := e0_mod.toMatrix bAd
  have hB_mod_det : B_mod.det ≠ 0 := by
    have hmul : B_mod * bAd.toMatrix e0_mod = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip e0_mod bAd
    have hdet : B_mod.det * (bAd.toMatrix e0_mod).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  let B_int : Matrix (Fin N) (Fin N) ℤ_[p] :=
    Matrix.of fun i j => ((B_mod i j).val : ℤ_[p])
  have hB_int_mod : B_int.map PadicInt.toZMod = B_mod := by
    ext i j; simp [B_int, Matrix.map_apply]
  have hB_int_det_unit : ‖(B_int.det : ℚ_[p])‖ = 1 := by
    have hd_mod : PadicInt.toZMod B_int.det = B_mod.det := by
      have hd := RingHom.map_det PadicInt.toZMod B_int
      change PadicInt.toZMod B_int.det = (B_int.map PadicInt.toZMod).det at hd
      rw [hd, hB_int_mod]
    by_contra hne1
    have hlt1 : ‖B_int.det‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
    have hdvd := (PadicInt.norm_lt_one_iff_dvd _).mp hlt1
    have h0 := (padicInt_toZMod_eq_zero_iff_dvd _).mpr hdvd
    rw [hd_mod] at h0
    exact hB_mod_det h0
  let B_Q : Matrix (Fin N) (Fin N) ℚ_[p] := B_int.map (algebraMap ℤ_[p] ℚ_[p])
  have hB_Q_det_norm : ‖B_Q.det‖ = 1 := by
    have hd := RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) B_int
    change ((B_int.det : ℤ_[p]) : ℚ_[p]) = B_Q.det at hd
    rw [← hd]; exact hB_int_det_unit
  have hB_Q_det_ne : B_Q.det ≠ 0 := fun h0 => by simp [h0] at hB_Q_det_norm
  have hB_Q_det_val : B_Q.det.valuation = 0 := by
    have hn := Padic.norm_eq_zpow_neg_valuation hB_Q_det_ne
    rw [hB_Q_det_norm] at hn
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · linarith [one_lt_zpow₀ hp_gt1 (show 0 < -B_Q.det.valuation by omega)]
    · linarith [zpow_lt_one_of_neg₀ hp_gt1 (show -B_Q.det.valuation < 0 by omega)]
  let G₁_int : MvPolynomial (Fin N) ℤ_[p] := substLinear B_int G_int
  let f₁ : MvPolynomial (Fin N) (ZMod p) := substLinear B_mod f
  have hf₁_eq_map : f₁ = MvPolynomial.map PadicInt.toZMod G₁_int := by
    simp [f₁, f, G₁_int, map_substLinear, hB_int_mod]
  have hf₁_hom : f₁.IsHomogeneous 5 := substLinear_isHomogeneous B_mod hf_hom
  have hf₁_deg : f₁.totalDegree < Fintype.card (ZMod p) := by
    rw [ZMod.card p]
    by_cases hf₁0 : f₁ = 0
    · rw [hf₁0]; simp; omega
    · rw [hf₁_hom.totalDegree hf₁0]; exact hp5
  have hB_tail_mem_V : ∀ w : Fin N → ZMod p,
      (∀ i : Fin N, i.val < k → w i = 0) → B_mod.mulVec w ∈ V := by
    intro w hw
    have hmul : B_mod.mulVec w = ∑ j : Fin N, w j • bAd j := by
      ext r; simp [B_mod, e0_mod, Module.Basis.toMatrix_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    refine Submodule.sum_mem V fun j _ => ?_
    by_cases hjk : j.val < k
    · rw [hw j hjk, zero_smul]; exact V.zero_mem
    · exact V.smul_mem (w j) (hbAd_tail j (by omega))
  have hf₁_van : ∀ w : Fin N → ZMod p,
      (∀ i : Fin N, i.val < k → w i = 0) → eval w f₁ = 0 := by
    intro w hw; rw [eval_substLinear]; exact hV_van _ (hB_tail_mem_V w hw)
  have hf₁_der_van : ∀ (i : Fin N), i.val < k →
      ∀ w : Fin N → ZMod p, (∀ j : Fin N, j.val < k → w j = 0) → eval w (pderiv i f₁) = 0 := by
    intro i _ w hw
    rw [pderiv_substLinear, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_mul, eval_C, eval_substLinear, hf_sing _ (hV_van _ (hB_tail_mem_V w hw)) l, mul_zero]
  have hk_le_N : k ≤ N := by omega
  have hcoeff_dvd : ∀ m : Fin N →₀ ℕ, degFirstBlock k m ≤ 1 → (p : ℤ_[p]) ∣ G₁_int.coeff m := by
    intro m hm
    apply (padicInt_toZMod_eq_zero_iff_dvd _).mp
    have h0 := coeff_eq_zero_of_subspace_singular_vanishing hk_le_N f₁ hf₁_deg hf₁_van hf₁_der_van hm
    rwa [hf₁_eq_map, coeff_map] at h0
  let diagEntry : Fin N → ℤ_[p] := fun i => if i.val < k then (p : ℤ_[p]) else 1
  let D_int : Matrix (Fin N) (Fin N) ℤ_[p] := Matrix.diagonal diagEntry
  let G₂_raw : MvPolynomial (Fin N) ℤ_[p] := substLinear D_int G₁_int
  have hG₂_dvd : ∀ m : Fin N →₀ ℕ, (p : ℤ_[p]) ∣ G₂_raw.coeff m := by
    intro m
    have hcf := substLinear_diagonal_p_coeff k G₁_int m
    change G₂_raw.coeff m = _ at hcf
    rw [hcf]
    by_cases hle1 : degFirstBlock k m ≤ 1
    · rcases hcoeff_dvd m hle1 with ⟨qm, hqm⟩
      exact ⟨((p : ℤ_[p]) ^ degFirstBlock k m) * qm, by rw [hqm]; ring⟩
    · refine ⟨((p : ℤ_[p]) ^ (degFirstBlock k m - 1)) * G₁_int.coeff m, ?_⟩
      have hexp : degFirstBlock k m = (degFirstBlock k m - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ']
      ring
  let D_Q : Matrix (Fin N) (Fin N) ℚ_[p] := D_int.map (algebraMap ℤ_[p] ℚ_[p])
  let T₂ : Matrix (Fin N) (Fin N) ℚ_[p] := T₀ * B_Q * D_Q
  have hG₂_raw_map :
      MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G₂_raw = C c₀ * substLinear T₂ F := by
    have h1 : MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G₂_raw =
        substLinear D_Q (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G₁_int) :=
      map_substLinear (algebraMap ℤ_[p] ℚ_[p]) D_int G₁_int
    have h2 : MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G₁_int =
        substLinear B_Q (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) G_int) :=
      map_substLinear (algebraMap ℤ_[p] ℚ_[p]) B_int G_int
    rw [h1, h2, hG_int, substLinear_C_mul, substLinear_C_mul, substLinear_comp, substLinear_comp,
      ← Matrix.mul_assoc]
  obtain ⟨G₂_int, hG₂_map⟩ := divide_integral_poly_by_p F c₀ T₂ G₂_raw hG₂_raw_map hG₂_dvd
  let c₂ : ℚ_[p] := c₀ * (p : ℚ_[p])⁻¹
  have hc₂_ne : c₂ ≠ 0 := mul_ne_zero hc₀_ne (inv_ne_zero hp_ne)
  have hD_Q_det : D_Q.det = (p : ℚ_[p]) ^ k := by
    have hd := RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) D_int
    change ((D_int.det : ℤ_[p]) : ℚ_[p]) = D_Q.det at hd
    rw [← hd, Matrix.det_diagonal]
    have hprod_D : (∏ i : Fin N, diagEntry i) = (p : ℤ_[p]) ^ k := by
      let S_lt := Finset.univ.filter (fun i : Fin N => i.val < k)
      have hcard_S : S_lt.card = k := by
        let embK : Fin k ↪ Fin N :=
          ⟨fun l => ⟨l.val, by omega⟩, fun l₁ l₂ h => by
            dsimp at h; exact Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h)⟩
        have hS_eq : S_lt = Finset.univ.map embK := by
          ext i
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hik; exact ⟨⟨i.val, hik⟩, by ext; rfl⟩
          · rintro ⟨l, rfl⟩; exact l.2
        rw [hS_eq, Finset.card_map, Finset.card_fin]
      calc
        (∏ i : Fin N, diagEntry i)
            = ∏ i ∈ S_lt, (p : ℤ_[p]) := by
                rw [← Finset.prod_subset (Finset.subset_univ _)]
                · refine Finset.prod_congr rfl fun i hi => ?_
                  simp [diagEntry, (Finset.mem_filter.mp hi).2]
                · intro i _ hi_not
                  have hnot : ¬ i.val < k := fun h =>
                    hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  simp [diagEntry, hnot]
        _ = (p : ℤ_[p]) ^ k := by rw [Finset.prod_const, hcard_S]
    rw [hprod_D]
    push_cast; rfl
  have hD_Q_det_ne : D_Q.det ≠ 0 := by rw [hD_Q_det]; exact pow_ne_zero k hp_ne
  have hT₂_det_ne : T₂.det ≠ 0 := by
    simp only [T₂, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hT₀_det hB_Q_det_ne) hD_Q_det_ne
  have h_wt_ge : μ₀ ≤ modelWeight c₂ T₂ :=
    hμ₀_min _ ⟨c₂, T₂, ⟨hc₂_ne, hT₂_det_ne, G₂_int, hG₂_map⟩, rfl⟩
  have hval_c₂ : c₂.valuation = c₀.valuation - 1 := by
    have hmul : c₂ * (p : ℚ_[p]) = c₀ := by simp [c₂, mul_assoc, inv_mul_cancel₀ hp_ne]
    have hv := Padic.valuation_mul hc₂_ne hp_ne
    rw [hmul, Padic.valuation_p] at hv
    omega
  have hval_pk : ∀ m : ℕ, ((p : ℚ_[p]) ^ m).valuation = (m : ℤ) := by
    intro m
    induction m with
    | zero =>
        have hn := Padic.norm_eq_zpow_neg_valuation (one_ne_zero : (1 : ℚ_[p]) ≠ 0)
        rw [norm_one] at hn
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
        have hv0 : (1 : ℚ_[p]).valuation = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [one_lt_zpow₀ hp_gt1 (show 0 < -(1 : ℚ_[p]).valuation by omega)]
          · linarith [zpow_lt_one_of_neg₀ hp_gt1 (show -(1 : ℚ_[p]).valuation < 0 by omega)]
        exact hv0
    | succ m ih =>
        rw [pow_succ, Padic.valuation_mul (pow_ne_zero m hp_ne) hp_ne, ih, Padic.valuation_p]
        push_cast; ring
  have hval_T₂ : T₂.det.valuation = T₀.det.valuation + (k : ℤ) := by
    have hdet_T₂ : T₂.det = T₀.det * B_Q.det * D_Q.det := by simp [T₂, Matrix.det_mul]
    rw [hdet_T₂, Padic.valuation_mul (mul_ne_zero hT₀_det hB_Q_det_ne) hD_Q_det_ne,
      Padic.valuation_mul hT₀_det hB_Q_det_ne, hB_Q_det_val, add_zero, hD_Q_det, hval_pk k]
  rw [← hμ₀_eq] at h_wt_ge
  unfold modelWeight at h_wt_ge
  rw [hval_c₂, hval_T₂] at h_wt_ge
  have hN_le_5k : N ≤ 5 * k := by
    have : (N : ℤ) ≤ 5 * (k : ℤ) := by linarith
    exact_mod_cast this
  have hs_add_6 : s + 6 ≤ N := by omega
  exact ⟨f, V, hf_ne, hf_hom, hf_sing, hV_van, hV_max', hs_add_6⟩

end MinimalModPReduction

end TruthMines.Results.PadicQuinticArtin

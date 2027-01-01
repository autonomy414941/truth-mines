module

public import TruthMines.Core.Verification.ExponentTupleSoundness
public import TruthMines.Core.Verification.IndexedBinaryTree
public import TruthMines.Core.Algebra.ArtinianMinorEngine.PartialArtinian

/-! # Polynomial interpretation of certified Macaulay columns

The list of terms and the optional cached-key payload define an actual
polynomial. The coefficient-count formula, the pure-power prefix construction,
and the projected nonsingular-minor Hilbert bound are independent of the
certificate's number of variables, generator degree, or encoding.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.ArtinianMinorEngine

open TruthMines.Core.Verification.ExponentTuple TruthMines.Core.Verification.IndexedBinaryTree MvPolynomial Module
open scoped BigOperators Matrix

noncomputable section

variable {T : Type} {n : ℕ}

def formOfTerms (view : T → Tuple n) (K : Type*) [CommSemiring K]
    (ts : List T) : MvPolynomial (Fin (n + 1)) K :=
  (ts.map fun t => MvPolynomial.monomial (toFinsupp n (view t)) (1 : K)).sum

theorem formOfTerms_isHomogeneous (view : T → Tuple n)
    (K : Type*) [CommSemiring K] {j : ℕ} {ts : List T} (valid : T → Bool)
    (hv : ∀ t, valid t = true → isHomogDeg n j (view t) = true)
    (hts : ts.all valid = true) :
    (formOfTerms view K ts).IsHomogeneous j := by
  induction ts with
  | nil => exact MvPolynomial.isHomogeneous_zero (σ := Fin (n + 1)) (R := K) j
  | cons t rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hts
    unfold formOfTerms
    simp only [List.map_cons, List.sum_cons]
    exact (MvPolynomial.isHomogeneous_monomial 1
      ((isHomogDeg_iff n j (view t)).mp (hv t hts.1))).add (ih hts.2)

theorem coeff_monomial_mul_formOfTerms [DecidableEq (Tuple n)] (view : T → Tuple n)
    (K : Type*) [CommRing K] (u r : Tuple n) (ts : List T) :
    (MvPolynomial.monomial (toFinsupp n u) (1 : K) * formOfTerms view K ts).coeff
        (toFinsupp n r) =
      (((ts.filter fun t => decide (add n u (view t) = r)).length : ℕ) : K) := by
  induction ts with
  | nil => simp [formOfTerms]
  | cons t rest ih =>
    unfold formOfTerms at ih ⊢
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hadd :
        (MvPolynomial.monomial (toFinsupp n u) (1 : K) *
            MvPolynomial.monomial (toFinsupp n (view t)) (1 : K) +
          MvPolynomial.monomial (toFinsupp n u) (1 : K) *
            (rest.map fun t => MvPolynomial.monomial (toFinsupp n (view t)) (1 : K)).sum).coeff
          (toFinsupp n r) =
        (MvPolynomial.monomial (toFinsupp n u) (1 : K) *
            MvPolynomial.monomial (toFinsupp n (view t)) (1 : K)).coeff (toFinsupp n r) +
        (MvPolynomial.monomial (toFinsupp n u) (1 : K) *
            (rest.map fun t => MvPolynomial.monomial (toFinsupp n (view t)) (1 : K)).sum).coeff
          (toFinsupp n r) :=
      map_add (MvPolynomial.coeffAddMonoidHom (toFinsupp n r)) _ _
    rw [hadd, ih, MvPolynomial.monomial_mul_monomial, one_mul, ← toFinsupp_add,
      MvPolynomial.coeff_monomial, List.filter_cons]
    by_cases heq : add n u (view t) = r
    · have hfeq : toFinsupp n (add n u (view t)) = toFinsupp n r :=
        congrArg (toFinsupp n) heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hfeq), decide_eq_true heq]
      simp [add_comm]
    · have hfne : toFinsupp n (add n u (view t)) ≠ toFinsupp n r :=
        fun h => heq (toFinsupp_injective n h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfne), decide_eq_false heq]
      simp

/-- Pure powers followed by the certified sparse forms. -/
def artinianForms (view : T → Tuple n) (d : ℕ) (K : Type*) [Field K]
    (forms : BTree (List T)) (s : ℕ) : Fin ((n + 1) + s) → MvPolynomial (Fin (n + 1)) K :=
  fun i =>
    if h : i.1 < n + 1 then (MvPolynomial.X (⟨i.1, h⟩ : Fin (n + 1))) ^ d
    else formOfTerms view K (forms.getD [] (i.1 - (n + 1)))

theorem artinianForms_isHomogeneous (view : T → Tuple n) (d : ℕ) (K : Type*) [Field K]
    (forms : BTree (List T)) (s : ℕ) (valid : T → Bool)
    (hv : ∀ t, valid t = true → isHomogDeg n d (view t) = true)
    (hforms : forms.all (fun ts => ts.all valid) = true) :
    ∀ i, (artinianForms view d K forms s i).IsHomogeneous d := by
  intro i
  unfold artinianForms
  split_ifs with h
  · exact MvPolynomial.isHomogeneous_X_pow (⟨i.1, h⟩ : Fin (n + 1)) d
  · exact formOfTerms_isHomogeneous view K valid hv
      (BTree.all_getD _ [] rfl forms hforms (i.1 - (n + 1)))

theorem artinianForms_castLE (view : T → Tuple n) (d : ℕ) (K : Type*) [Field K]
    (forms : BTree (List T)) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    (fun i : Fin ((n + 1) + s₀) =>
      artinianForms view d K forms s (Fin.castLE (Nat.add_le_add_left hs (n + 1)) i)) =
      artinianForms view d K forms s₀ := by
  funext i
  simp only [artinianForms, Fin.val_castLE]

/-- Lift a left inverse modulo two to a nonzero determinant in characteristic zero or two. -/
theorem det_cast_ne_zero_of_mod2_left_inverse {m : ℕ} {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    (N : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hBN : B * (Int.castRingHom (ZMod 2)).mapMatrix N = 1) :
    ((Int.castRingHom K).mapMatrix N).det ≠ 0 := by
  have hdet_mod2 := Matrix.det_ne_zero_of_left_inverse hBN
  have hdet_Z_mod2 : (N.det : ZMod 2) ≠ 0 := by
    have hmap := RingHom.map_det (Int.castRingHom (ZMod 2)) N
    intro h0
    apply hdet_mod2
    rw [← hmap]
    exact h0
  rw [← RingHom.map_det (Int.castRingHom K) N]
  exact intCast_ne_zero_of_zmod2_ne_zero hchar hdet_Z_mod2

/-- A nonsingular projected minor decreases the dimension of the graded
quotient by at least its size, provided the generated ideal contains the pure
powers defining that projection. -/
theorem hilbert_le_of_projected_minor {n d r j m : ℕ} (hn : 0 < n)
    {K : Type*} [Field K] (F : Fin r → MvPolynomial (Fin n) K)
    (hker_sub : LinearMap.ker (partialArtinianProj n d K n j) ≤ part F j)
    (rowExp : Fin m → ↥(partialArtinianExponents n d n j))
    (vSub : Fin m → Piece n K j) (hvSub_mem : ∀ p, vSub p ∈ part F j)
    (N : Matrix (Fin m) (Fin m) K) (hdet : N.det ≠ 0)
    (hentries : ∀ i p, N i p = (vSub p : MvPolynomial (Fin n) K).coeff (rowExp i).1) :
    hilbert F j ≤ (partialArtinianExponents n d n j).card - m := by
  let W : Submodule K (↥(partialArtinianExponents n d n j) → K) :=
    (part F j).map (partialArtinianProj n d K n j)
  let wVec : Fin m → W := fun p =>
    ⟨partialArtinianProj n d K n j (vSub p), Submodule.mem_map_of_mem (hvSub_mem p)⟩
  have hli_w : LinearIndependent K wVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : N *ᵥ c = 0 := by
      funext i
      change ∑ p : Fin m, N i p * c p = 0
      have hval : (∑ p : Fin m, c p • (wVec p).1) (rowExp i) = 0 := by
        have hc' : W.subtype (∑ p : Fin m, c p • wVec p) = 0 := by rw [hc, map_zero]
        rw [map_sum] at hc'
        have hc'' := congrFun hc' (rowExp i)
        simpa using hc''
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun p _ => ?_
      change N i p * c p =
        c p * ((vSub p : MvPolynomial (Fin n) K).coeff (rowExp i).1)
      rw [hentries, mul_comm]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
  have hcard_le_W : m ≤ Module.finrank K W := by
    simpa using hli_w.fintype_card_le_finrank
  let qMap := W.mkQ.comp (partialArtinianProj n d K n j)
  have hqMap_surj : Function.Surjective qMap :=
    (Submodule.mkQ_surjective W).comp (partialArtinianProj_surjective n d K n j)
  have hqMap_ker : LinearMap.ker qMap = part F j := by
    ext p
    simp only [qMap, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, W, Submodule.mem_map]
    constructor
    · rintro ⟨q, hq_mem, hqp⟩
      have hdiff : p - q ∈ LinearMap.ker (partialArtinianProj n d K n j) := by
        rw [LinearMap.mem_ker, map_sub, hqp, sub_self]
      have hp_eq : p = (p - q) + q := by abel
      rw [hp_eq]
      exact (part F j).add_mem (hker_sub hdiff) hq_mem
    · intro hp_mem
      exact ⟨p, hp_mem, rfl⟩
  have hrn_q := LinearMap.finrank_range_add_finrank_ker qMap
  rw [LinearMap.range_eq_top.mpr hqMap_surj, finrank_top, hqMap_ker, finrank_piece hn] at hrn_q
  have hquot_W := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_pi] at hquot_W
  simp only [Fintype.card_coe] at hquot_W
  have hqf := hilbert_add_finrank hn F j
  omega

end
end TruthMines.Core.Algebra.ArtinianMinorEngine

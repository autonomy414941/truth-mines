module

public import TruthMines.Results.InverseGaloisOverQ.Tower4896

/-!
# Valuation Chain at `p₅ = 171713`, Simple-Root Uniqueness, and Kronecker Polynomial Arithmetic

This module provides:
1. `UniformizerValuation.eq_of_eval_eq_zero_of_φ_eq`: simple-root uniqueness in `V.A` for monic
   polynomials `F₀ : V.A[X]` whose mod-`p` derivative does not vanish at the residue.
2. `val171713_K18`, `val171713_E144`, `val171713_L2448`, `val171713_M4896`: the inductive
   `UniformizerValuation` tower at the totally split prime `p₅ = 171713` with tuple
   `(a₅, β₅, b₅, y₅) = (16407, 28137, 17867, 42829)`.
3. Kronecker-packed `ℤ[a, β, b]` polynomial arithmetic modulo `(f18, h8, g17)` for fast
   kernel-certified equality proofs in `E144` and `L2448`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: Simple-Root Uniqueness in `UniformizerValuation` -/

section SimpleRootUniqueness

theorem UniformizerValuation.eq_of_eval_eq_zero_of_φ_eq
    {K : Type*} [Field K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} (_hF₀ : F₀.Monic)
    {x y : V.A} (hx : F₀.eval x = 0) (hy : F₀.eval y = 0)
    (hφ : V.φ x = V.φ y)
    (hsimple : (F₀.derivative.map V.φ).eval (V.φ x) ≠ 0) :
    x = y := by
  set Q₀ := F₀ /ₘ (X - C x)
  have hdiv : F₀ = (X - C x) * Q₀ := by
    have h := (Polynomial.modByMonic_add_div F₀ (X - C x)).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hx, C_0, zero_add] at h
    exact h
  have hderiv : F₀.derivative = Q₀ + (X - C x) * Q₀.derivative := by
    rw [hdiv, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, add_comm]
  have hQ_φ : (Q₀.map V.φ).eval (V.φ x) ≠ 0 := by
    have hmap := congrArg (fun P : V.A[X] => (P.map V.φ).eval (V.φ x)) hderiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
      add_zero] at hmap
    rw [← hmap]
    exact hsimple
  have hQy_φ : V.φ (Q₀.eval y) ≠ 0 := by
    rw [← UniformizerValuation.eval_map_apply, ← hφ]
    exact hφ ▸ hQ_φ
  have hQy_ne : Q₀.eval y ≠ 0 := by
    intro h0
    apply hQy_φ
    rw [h0, map_zero]
  have hy_prod : (y - x) * Q₀.eval y = 0 := by
    have hev := congrArg (fun P : V.A[X] => P.eval y) hdiv
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    rw [← hev]
    exact hy
  have hyx : y - x = 0 := (mul_eq_zero.mp hy_prod).resolve_right hQy_ne
  exact (sub_eq_zero.mp hyx).symm

theorem UniformizerValuation.eq_of_sq_eq_of_φ_eq
    {K : Type*} [Field K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) (hp2 : p ≠ 2)
    {x y : V.A} (hsq : (x : K) ^ 2 = (y : K) ^ 2)
    (hφ : V.φ x = V.φ y) (hx_nz : V.φ x ≠ 0) :
    x = y := by
  have hsqA : x ^ 2 = y ^ 2 := Subtype.ext (by simpa using hsq)
  have hprod : (x - y) * (x + y) = 0 := by
    calc (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsqA
  have hsum_φ : V.φ (x + y) ≠ 0 := by
    rw [map_add, ← hφ]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hp_prime : Nat.Prime p := Fact.out
      exact hp2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd |>.resolve_left hp_prime.ne_one)
    rw [← two_mul]
    exact mul_ne_zero h2 hx_nz
  have hsum_ne : x + y ≠ 0 := fun h0 => hsum_φ (by rw [h0, map_zero])
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum_ne)

end SimpleRootUniqueness

/-! ## Section 2: Inductive Valuation Tower at `p₅ = 171713` -/

instance fact_prime_171713 : Fact (Nat.Prime 171713) := ⟨by norm_num⟩

lemma f18_lift171713_map_subtype :
    (ratLiftMonic 171713 f18IntTail).map (UniformizerValuation.rat 171713).A.subtype = f18 :=
  ratLiftMonic_map_subtype 171713 f18IntTail

lemma f18_root171713 :
    (UniformizerValuation.rat 171713).φ
      ((ratLiftMonic 171713 f18IntTail).eval (UniformizerValuation.ratInt 171713 16407)) = 0 := by
  rw [← UniformizerValuation.eval_map_apply, ratLiftMonic_map_φ, eval_toPoly,
    UniformizerValuation.φ_ratInt]
  decide

lemma f18_simple171713 :
    (((ratLiftMonic 171713 f18IntTail) /ₘ (X - C (UniformizerValuation.ratInt 171713 16407))).map
      (UniformizerValuation.rat 171713).φ).eval
      ((UniformizerValuation.rat 171713).φ (UniformizerValuation.ratInt 171713 16407)) ≠ 0 := by
  unfold ratLiftMonic
  rw [toPoly_divByMonic_X_sub_C, map_toPoly, map_listDivXSubC, eval_toPoly,
    List.map_append, List.map_map]
  have h1 : (⇑(UniformizerValuation.rat 171713).φ ∘ UniformizerValuation.ratInt 171713) =
      (Int.cast : ℤ → ZMod 171713) := by
    funext n
    exact UniformizerValuation.φ_ratInt 171713 n
  rw [h1, UniformizerValuation.φ_ratInt]
  simp only [List.map_cons, List.map_nil, map_one]
  decide

/-- Lifted discrete valuation at `p₅ = 171713` on `K18` with `a18 ≡ 16407 (mod 171713)`. -/
noncomputable def val171713_K18 : UniformizerValuation K18 171713 :=
  (UniformizerValuation.rat 171713).adjoinRootOfEq
    f18_lift171713_map_subtype
    (ratLiftMonic_monic 171713 f18IntTail)
    (UniformizerValuation.ratInt 171713 16407)
    f18_root171713 f18_simple171713

noncomputable def a18_val171713 : val171713_K18.A :=
  (UniformizerValuation.rat 171713).adjoinRootElemOfEq
    f18_lift171713_map_subtype
    (ratLiftMonic_monic 171713 f18IntTail)
    (UniformizerValuation.ratInt 171713 16407)
    f18_root171713 f18_simple171713

lemma coe_a18_val171713 : (a18_val171713 : K18) = a18 :=
  (UniformizerValuation.rat 171713).coe_adjoinRootElemOfEq
    f18_lift171713_map_subtype
    (ratLiftMonic_monic 171713 f18IntTail)
    (UniformizerValuation.ratInt 171713 16407)
    f18_root171713 f18_simple171713

lemma φ_a18_val171713 : val171713_K18.φ a18_val171713 = (16407 : ZMod 171713) := by
  unfold a18_val171713 val171713_K18
  rw [(UniformizerValuation.rat 171713).φ_adjoinRootElemOfEq, UniformizerValuation.φ_ratInt]
  rfl

lemma dZk18_ne_zero_mod171713 : val171713_K18.φ (dZk18 : val171713_K18.A) ≠ 0 := by
  rw [map_intCast]
  decide

lemma hinv171713 : (dZk18 : ZMod 171713) * (115906 : ZMod 171713) = 1 := by decide

noncomputable def h8Tail_val171713 : List val171713_K18.A :=
  let ev := evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713
  [ev c0Ok18, 0, ev c2Ok18, 0, ev c4Ok18, 0, ev c6Ok18, 0]

noncomputable def h8Val171713 : val171713_K18.A[X] :=
  toPoly (h8Tail_val171713 ++ [1])

lemma h8Val171713_monic : h8Val171713.Monic :=
  toPoly_append_one_monic h8Tail_val171713

lemma h8Val171713_map :
    h8Val171713.map val171713_K18.A.subtype = h8 := by
  unfold h8Val171713 h8 h8Tail_val171713 h8Tail c0K18 c2K18 c4K18 c6K18
  rw [map_toPoly, List.map_append]
  simp only [List.map_cons, List.map_nil, map_zero, map_one]
  have hc0 : val171713_K18.A.subtype (evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713 c0Ok18) = evalOk18 c0Ok18 :=
    coe_evalOk18Val val171713_K18 a18_val171713 coe_a18_val171713 dZk18_ne_zero_mod171713 c0Ok18
  have hc2 : val171713_K18.A.subtype (evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713 c2Ok18) = evalOk18 c2Ok18 :=
    coe_evalOk18Val val171713_K18 a18_val171713 coe_a18_val171713 dZk18_ne_zero_mod171713 c2Ok18
  have hc4 : val171713_K18.A.subtype (evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713 c4Ok18) = evalOk18 c4Ok18 :=
    coe_evalOk18Val val171713_K18 a18_val171713 coe_a18_val171713 dZk18_ne_zero_mod171713 c4Ok18
  have hc6 : val171713_K18.A.subtype (evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713 c6Ok18) = evalOk18 c6Ok18 :=
    coe_evalOk18Val val171713_K18 a18_val171713 coe_a18_val171713 dZk18_ne_zero_mod171713 c6Ok18
  rw [hc0, hc2, hc4, hc6]

noncomputable def beta0_val171713 : val171713_K18.A := ((28137 : ℕ) : val171713_K18.A)

lemma φ_beta0_val171713 : val171713_K18.φ beta0_val171713 = (28137 : ZMod 171713) := by
  unfold beta0_val171713
  rw [map_natCast]
  rfl

lemma h8Val171713_map_φ :
    h8Val171713.map val171713_K18.φ =
      toPoly ([ evalOk18ModP 171713 16407 c0Ok18, 0,
                evalOk18ModP 171713 16407 c2Ok18, 0,
                evalOk18ModP 171713 16407 c4Ok18, 0,
                evalOk18ModP 171713 16407 c6Ok18, 0 ] ++ [1]) := by
  unfold h8Val171713 h8Tail_val171713
  rw [map_toPoly, List.map_append]
  simp only [List.map_cons, List.map_nil, map_zero, map_one,
    φ_evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713, φ_a18_val171713]

lemma h8Val171713_eval_28137 :
    val171713_K18.φ (h8Val171713.eval beta0_val171713) = 0 := by
  rw [← UniformizerValuation.eval_map_apply, h8Val171713_map_φ, φ_beta0_val171713, eval_toPoly]
  simp only [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]
  decide

lemma h8Val171713_simple_28137 :
    ((h8Val171713 /ₘ (X - C beta0_val171713)).map val171713_K18.φ).eval
      (val171713_K18.φ beta0_val171713) ≠ 0 := by
  have hdiv :
      (h8Val171713 /ₘ (X - C beta0_val171713)).map val171713_K18.φ =
      toPoly (listDivXSubC (28137 : ZMod 171713)
        ([ evalOk18ModP 171713 16407 c0Ok18, 0,
           evalOk18ModP 171713 16407 c2Ok18, 0,
           evalOk18ModP 171713 16407 c4Ok18, 0,
           evalOk18ModP 171713 16407 c6Ok18, 0 ] ++ [1])) := by
    unfold h8Val171713 h8Tail_val171713
    rw [toPoly_divByMonic_X_sub_C, map_toPoly, map_listDivXSubC, List.map_append]
    simp only [List.map_cons, List.map_nil, map_zero, map_one,
      φ_evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713, φ_a18_val171713,
      φ_beta0_val171713]
  rw [hdiv, φ_beta0_val171713, eval_toPoly]
  simp only [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]
  decide

/-- Lifted discrete valuation at `p₅ = 171713` on `E144` with `a18 ≡ 16407, β ≡ 28137`. -/
noncomputable def val171713_E144 : UniformizerValuation E144 171713 :=
  val171713_K18.adjoinRootOfEq h8Val171713_map h8Val171713_monic
    beta0_val171713 h8Val171713_eval_28137 h8Val171713_simple_28137

noncomputable def beta_val171713 : val171713_E144.A :=
  UniformizerValuation.adjoinRootElemOfEq val171713_K18 h8Val171713_map h8Val171713_monic
    beta0_val171713 h8Val171713_eval_28137 h8Val171713_simple_28137

lemma coe_beta_val171713 : (beta_val171713 : E144) = betaE :=
  UniformizerValuation.coe_adjoinRootElemOfEq _ _ _ _ _ _

lemma φ_beta_val171713 : val171713_E144.φ beta_val171713 = (28137 : ZMod 171713) := by
  have h := UniformizerValuation.φ_adjoinRootElemOfEq val171713_K18 h8Val171713_map
    h8Val171713_monic beta0_val171713 h8Val171713_eval_28137 h8Val171713_simple_28137
  change val171713_E144.φ beta_val171713 = val171713_K18.φ beta0_val171713 at h
  rw [h, φ_beta0_val171713]

noncomputable def liftK18ToE144_val171713 : val171713_K18.A →+* val171713_E144.A :=
  UniformizerValuation.adjoinRootBaseHomOfEq val171713_K18 h8Val171713_map h8Val171713_monic
    beta0_val171713 h8Val171713_eval_28137 h8Val171713_simple_28137

lemma coe_liftK18ToE144_val171713 (x : val171713_K18.A) :
    ((liftK18ToE144_val171713 x : val171713_E144.A) : E144) = algebraMap K18 E144 (x : K18) :=
  UniformizerValuation.coe_adjoinRootBaseHomOfEq _ _ _ _ _ _ x

lemma φ_liftK18ToE144_val171713 (x : val171713_K18.A) :
    val171713_E144.φ (liftK18ToE144_val171713 x) = val171713_K18.φ x :=
  UniformizerValuation.φ_adjoinRootBaseHomOfEq _ _ _ _ _ _ x

noncomputable def a18_val171713_E144 : val171713_E144.A :=
  liftK18ToE144_val171713 a18_val171713

lemma coe_a18_val171713_E144 : (a18_val171713_E144 : E144) = algebraMap K18 E144 a18 := by
  unfold a18_val171713_E144
  rw [coe_liftK18ToE144_val171713, coe_a18_val171713]

lemma φ_a18_val171713_E144 : val171713_E144.φ a18_val171713_E144 = (16407 : ZMod 171713) := by
  unfold a18_val171713_E144
  rw [φ_liftK18ToE144_val171713, φ_a18_val171713]

noncomputable def g17Val171713 : val171713_E144.A[X] :=
  toPoly (listDivXSubC a18_val171713_E144 ((f18IntTail.map (Int.cast : ℤ → val171713_E144.A)) ++ [1]))

lemma g17Val171713_monic : g17Val171713.Monic := by
  unfold g17Val171713
  have hcons : ∃ c₀ : val171713_E144.A, ∃ tail : List val171713_E144.A,
      (f18IntTail.map (Int.cast : ℤ → val171713_E144.A)) ++ [1] = c₀ :: (tail ++ [1]) :=
    ⟨(f18IntTail.headI : val171713_E144.A), f18IntTail.tail.map (Int.cast : ℤ → val171713_E144.A), rfl⟩
  rcases hcons with ⟨c₀, tail, hEq⟩
  rw [hEq]
  rcases listDivXSubC_append_one a18_val171713_E144 c₀ tail with ⟨qTail, hq, _⟩
  rw [hq]
  exact toPoly_append_one_monic qTail

lemma g17Val171713_map :
    g17Val171713.map val171713_E144.A.subtype = g17E := by
  unfold g17Val171713 g17E
  rw [g17_eq_toPoly]
  unfold g17Coeffs
  rw [map_toPoly, map_listDivXSubC, map_toPoly, map_listDivXSubC]
  have ha : val171713_E144.A.subtype a18_val171713_E144 = algebraMap K18 E144 a18 :=
    coe_a18_val171713_E144
  rw [ha, List.map_append, List.map_append, List.map_map, List.map_map]
  have h1 : (⇑val171713_E144.A.subtype ∘ (Int.cast : ℤ → val171713_E144.A)) = (Int.cast : ℤ → E144) := by
    funext n; exact map_intCast val171713_E144.A.subtype n
  have h2 : (⇑(algebraMap K18 E144) ∘ (Int.cast : ℤ → K18)) = (Int.cast : ℤ → E144) := by
    funext n; exact map_intCast (algebraMap K18 E144) n
  rw [h1, h2]
  simp only [List.map_cons, List.map_nil, map_one]

lemma g17Val171713_map_φ :
    g17Val171713.map val171713_E144.φ =
      toPoly (listDivXSubC (16407 : ZMod 171713) ((f18IntTail.map (Int.cast : ℤ → ZMod 171713)) ++ [1])) := by
  unfold g17Val171713
  rw [map_toPoly, map_listDivXSubC, φ_a18_val171713_E144, List.map_append, List.map_map]
  have h1 : (⇑val171713_E144.φ ∘ (Int.cast : ℤ → val171713_E144.A)) = (Int.cast : ℤ → ZMod 171713) := by
    funext n; exact map_intCast val171713_E144.φ n
  rw [h1]
  simp only [List.map_cons, List.map_nil, map_one]

noncomputable def b0_val171713 : val171713_E144.A := ((17867 : ℕ) : val171713_E144.A)

lemma φ_b0_val171713 : val171713_E144.φ b0_val171713 = (17867 : ZMod 171713) := by
  unfold b0_val171713
  rw [map_natCast]
  rfl

lemma g17Val171713_eval_17867 :
    val171713_E144.φ (g17Val171713.eval b0_val171713) = 0 := by
  rw [← UniformizerValuation.eval_map_apply, g17Val171713_map_φ, φ_b0_val171713, eval_toPoly]
  decide

lemma g17Val171713_simple_17867 :
    ((g17Val171713 /ₘ (X - C b0_val171713)).map val171713_E144.φ).eval
      (val171713_E144.φ b0_val171713) ≠ 0 := by
  have hcons : ∃ c₀ : val171713_E144.A, ∃ tail : List val171713_E144.A,
      (f18IntTail.map (Int.cast : ℤ → val171713_E144.A)) ++ [1] = c₀ :: (tail ++ [1]) :=
    ⟨(f18IntTail.headI : val171713_E144.A), f18IntTail.tail.map (Int.cast : ℤ → val171713_E144.A), rfl⟩
  rcases hcons with ⟨c₀, tail, hEq⟩
  have hq : ∃ qTail : List val171713_E144.A,
      listDivXSubC a18_val171713_E144 (c₀ :: (tail ++ [1])) = qTail ++ [1] ∧
        qTail.length = tail.length :=
    listDivXSubC_append_one a18_val171713_E144 c₀ tail
  rcases hq with ⟨qTail, hqEq, _⟩
  have hdiv :
      (g17Val171713 /ₘ (X - C b0_val171713)).map val171713_E144.φ =
      toPoly (listDivXSubC (17867 : ZMod 171713)
        (listDivXSubC (16407 : ZMod 171713) ((f18IntTail.map (Int.cast : ℤ → ZMod 171713)) ++ [1]))) := by
    unfold g17Val171713
    rw [hEq, hqEq, toPoly_divByMonic_X_sub_C, map_toPoly, map_listDivXSubC, φ_b0_val171713]
    have hmapq : (qTail ++ [1]).map val171713_E144.φ =
        listDivXSubC (16407 : ZMod 171713) ((f18IntTail.map (Int.cast : ℤ → ZMod 171713)) ++ [1]) := by
      rw [← hqEq, ← hEq, map_listDivXSubC, φ_a18_val171713_E144, List.map_append, List.map_map]
      have h1 : (⇑val171713_E144.φ ∘ (Int.cast : ℤ → val171713_E144.A)) = (Int.cast : ℤ → ZMod 171713) := by
        funext n; exact map_intCast val171713_E144.φ n
      rw [h1]
      simp only [List.map_cons, List.map_nil, map_one]
    rw [hmapq]
  rw [hdiv, φ_b0_val171713, eval_toPoly]
  decide

/-- Lifted discrete valuation at `p₅ = 171713` on `L2448` with `(a18, β, b) ≡ (16407, 28137, 17867)`. -/
noncomputable def val171713_L2448 : UniformizerValuation L2448 171713 :=
  val171713_E144.adjoinRootOfEq g17Val171713_map g17Val171713_monic
    b0_val171713 g17Val171713_eval_17867 g17Val171713_simple_17867

noncomputable def b_val171713 : val171713_L2448.A :=
  UniformizerValuation.adjoinRootElemOfEq val171713_E144 g17Val171713_map g17Val171713_monic
    b0_val171713 g17Val171713_eval_17867 g17Val171713_simple_17867

lemma coe_b_val171713 : (b_val171713 : L2448) = bL :=
  UniformizerValuation.coe_adjoinRootElemOfEq _ _ _ _ _ _

lemma φ_b_val171713 : val171713_L2448.φ b_val171713 = (17867 : ZMod 171713) := by
  have h := UniformizerValuation.φ_adjoinRootElemOfEq val171713_E144 g17Val171713_map
    g17Val171713_monic b0_val171713 g17Val171713_eval_17867 g17Val171713_simple_17867
  change val171713_L2448.φ b_val171713 = val171713_E144.φ b0_val171713 at h
  rw [h, φ_b0_val171713]

noncomputable def liftE144ToL2448_val171713 : val171713_E144.A →+* val171713_L2448.A :=
  UniformizerValuation.adjoinRootBaseHomOfEq val171713_E144 g17Val171713_map g17Val171713_monic
    b0_val171713 g17Val171713_eval_17867 g17Val171713_simple_17867

lemma coe_liftE144ToL2448_val171713 (x : val171713_E144.A) :
    ((liftE144ToL2448_val171713 x : val171713_L2448.A) : L2448) = algebraMap E144 L2448 (x : E144) :=
  UniformizerValuation.coe_adjoinRootBaseHomOfEq _ _ _ _ _ _ x

lemma φ_liftE144ToL2448_val171713 (x : val171713_E144.A) :
    val171713_L2448.φ (liftE144ToL2448_val171713 x) = val171713_E144.φ x :=
  UniformizerValuation.φ_adjoinRootBaseHomOfEq _ _ _ _ _ _ x

/-! ### Top Level `M4896` at `p₅ = 171713` (`yM ≡ 42829`) -/

lemma h8_deriv_mod171713_val :
    val171713_E144.φ ((h8Val171713.derivative.map liftK18ToE144_val171713).eval beta_val171713) =
      (141007 : ZMod 171713) := by
  rw [← UniformizerValuation.eval_map_apply, Polynomial.map_map]
  have hcomp : val171713_E144.φ.comp liftK18ToE144_val171713 = val171713_K18.φ := by
    ext x; exact φ_liftK18ToE144_val171713 x
  rw [hcomp, ← Polynomial.derivative_map, h8Val171713_map_φ, φ_beta_val171713]
  have hderiv :
      ∀ (a0 a2 a4 a6 x : ZMod 171713),
        (toPoly [a0, 0, a2, 0, a4, 0, a6, 0, 1]).derivative.eval x =
          2 * a2 * x + 4 * a4 * x ^ 3 + 6 * a6 * x ^ 5 + 8 * x ^ 7 := by
    intro a0 a2 a4 a6 x; simp [toPoly]; ring
  rw [show ([ evalOk18ModP 171713 16407 c0Ok18, 0,
              evalOk18ModP 171713 16407 c2Ok18, 0,
              evalOk18ModP 171713 16407 c4Ok18, 0,
              evalOk18ModP 171713 16407 c6Ok18, 0 ] ++ [1] : List (ZMod 171713)) =
      [ evalOk18ModP 171713 16407 c0Ok18, 0,
        evalOk18ModP 171713 16407 c2Ok18, 0,
        evalOk18ModP 171713 16407 c4Ok18, 0,
        evalOk18ModP 171713 16407 c6Ok18, 0, 1 ] from rfl]
  rw [hderiv]
  simp only [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]
  decide

lemma h8Deriv_val171713_ne :
    val171713_E144.φ ((h8Val171713.derivative.map liftK18ToE144_val171713).eval beta_val171713) ≠ 0 := by
  rw [h8_deriv_mod171713_val]
  decide

lemma coe_h8Deriv_val171713 :
    (((h8Val171713.derivative.map liftK18ToE144_val171713).eval beta_val171713 : val171713_E144.A) : E144) =
      h8DerivE := by
  change val171713_E144.A.subtype _ = h8DerivE
  rw [← UniformizerValuation.eval_map_apply, Polynomial.map_map]
  have hcomp : val171713_E144.A.subtype.comp liftK18ToE144_val171713 =
      (algebraMap K18 E144).comp val171713_K18.A.subtype := by
    ext x; exact coe_liftK18ToE144_val171713 x
  rw [hcomp, ← Polynomial.map_map, ← Polynomial.derivative_map, h8Val171713_map]
  have hβ : val171713_E144.A.subtype beta_val171713 = betaE := coe_beta_val171713
  rw [hβ, ← Polynomial.eval₂_eq_eval_map]
  rfl

noncomputable def gamma_val171713_E144 : val171713_E144.A :=
  let numVal := evalOk18PolyVal val171713_K18 a18_val171713 dZk18_ne_zero_mod171713
    val171713_E144 liftK18ToE144_val171713 beta_val171713 aGamOk18
  let denVal := (h8Val171713.derivative.map liftK18ToE144_val171713).eval beta_val171713
  numVal * val171713_E144.invOfMapNeZero denVal h8Deriv_val171713_ne

lemma coe_gamma_val171713_E144 : (gamma_val171713_E144 : E144) = gammaE := by
  unfold gamma_val171713_E144
  dsimp only
  change val171713_E144.A.subtype (_ * _) = gammaE
  rw [map_mul]
  have hnum : val171713_E144.A.subtype (evalOk18PolyVal val171713_K18 a18_val171713
      dZk18_ne_zero_mod171713 val171713_E144 liftK18ToE144_val171713 beta_val171713 aGamOk18) =
      gammaNumE := by
    change ((evalOk18PolyVal val171713_K18 a18_val171713 dZk18_ne_zero_mod171713
      val171713_E144 liftK18ToE144_val171713 beta_val171713 aGamOk18 : val171713_E144.A) : E144) =
      gammaNumE
    -- Prove inline by induction on aGamOk18
    have hrec : ∀ cs : List (List ℤ),
        ((evalOk18PolyVal val171713_K18 a18_val171713 dZk18_ne_zero_mod171713
          val171713_E144 liftK18ToE144_val171713 beta_val171713 cs : val171713_E144.A) : E144) =
          evalOk18Poly cs betaE := by
      intro cs
      induction cs with
      | nil => simp [evalOk18PolyVal, evalOk18Poly]
      | cons c cs ih =>
        change val171713_E144.A.subtype (evalOk18PolyVal val171713_K18 a18_val171713
          dZk18_ne_zero_mod171713 val171713_E144 liftK18ToE144_val171713 beta_val171713 (c :: cs)) = _
        simp only [evalOk18PolyVal, evalOk18Poly, map_add, map_mul]
        have hl : val171713_E144.A.subtype (liftK18ToE144_val171713
            (evalOk18Val val171713_K18 a18_val171713 dZk18_ne_zero_mod171713 c)) =
            algebraMap K18 E144 (evalOk18 c) := by
          change ((liftK18ToE144_val171713 (evalOk18Val val171713_K18 a18_val171713
            dZk18_ne_zero_mod171713 c) : val171713_E144.A) : E144) = _
          rw [coe_liftK18ToE144_val171713, coe_evalOk18Val val171713_K18 a18_val171713
            coe_a18_val171713 dZk18_ne_zero_mod171713 c]
        have hβ : val171713_E144.A.subtype beta_val171713 = betaE := coe_beta_val171713
        have hrec_ih : val171713_E144.A.subtype (evalOk18PolyVal val171713_K18 a18_val171713
            dZk18_ne_zero_mod171713 val171713_E144 liftK18ToE144_val171713 beta_val171713 cs) =
            evalOk18Poly cs betaE := ih
        rw [hl, hβ, hrec_ih]
    exact hrec aGamOk18
  have hinv : val171713_E144.A.subtype (val171713_E144.invOfMapNeZero _ h8Deriv_val171713_ne) =
      h8DerivE⁻¹ := by
    change ((val171713_E144.invOfMapNeZero _ h8Deriv_val171713_ne : val171713_E144.A) : E144) = h8DerivE⁻¹
    rw [val171713_E144.coe_invOfMapNeZero, coe_h8Deriv_val171713]
  rw [hnum, hinv]
  rfl

lemma φ_gamma_val171713_E144 : val171713_E144.φ gamma_val171713_E144 = (84975 : ZMod 171713) := by
  unfold gamma_val171713_E144
  dsimp only
  rw [map_mul, val171713_E144.φ_invOfMapNeZero, h8_deriv_mod171713_val]
  have hφ_num : val171713_E144.φ (evalOk18PolyVal val171713_K18 a18_val171713 dZk18_ne_zero_mod171713
      val171713_E144 liftK18ToE144_val171713 beta_val171713 aGamOk18) =
      evalOk18PolyModP 171713 16407 28137 aGamOk18 := by
    have hrec : ∀ cs : List (List ℤ),
        val171713_E144.φ (evalOk18PolyVal val171713_K18 a18_val171713 dZk18_ne_zero_mod171713
          val171713_E144 liftK18ToE144_val171713 beta_val171713 cs) =
          evalOk18PolyModP 171713 16407 28137 cs := by
      intro cs
      induction cs with
      | nil => simp [evalOk18PolyVal, evalOk18PolyModP]
      | cons c cs ih =>
        simp only [evalOk18PolyVal, evalOk18PolyModP, map_add, map_mul,
          φ_liftK18ToE144_val171713, φ_evalOk18Val, φ_a18_val171713, φ_beta_val171713, ih]
    exact hrec aGamOk18
  rw [hφ_num, inv_eq_of_mul_eq_one_right (by decide : (141007 : ZMod 171713) * 163006 = 1)]
  have haGam : aGamOk18 =
      [ aGamOk18.getD 0 [], aGamOk18.getD 1 [], aGamOk18.getD 2 [], aGamOk18.getD 3 [],
        aGamOk18.getD 4 [], aGamOk18.getD 5 [], aGamOk18.getD 6 [], aGamOk18.getD 7 [] ] := rfl
  have hc0 : evalOk18ModP 171713 16407 (aGamOk18.getD 0 []) = 68161 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  have hc1 : evalOk18ModP 171713 16407 (aGamOk18.getD 1 []) = 151885 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  have hc2 : evalOk18ModP 171713 16407 (aGamOk18.getD 2 []) = 26956 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  have hc3 : evalOk18ModP 171713 16407 (aGamOk18.getD 3 []) = 122247 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  have hc4 : evalOk18ModP 171713 16407 (aGamOk18.getD 4 []) = 71215 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  have hc5 : evalOk18ModP 171713 16407 (aGamOk18.getD 5 []) = 80594 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  have hc6 : evalOk18ModP 171713 16407 (aGamOk18.getD 6 []) = 89377 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  have hc7 : evalOk18ModP 171713 16407 (aGamOk18.getD 7 []) = 130165 := by
    rw [evalOk18ModP_eq_of_inv (16407 : ZMod 171713) 115906 hinv171713]; decide
  rw [haGam]
  simp only [evalOk18PolyModP, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  decide

noncomputable def gamma_val171713_L2448 : val171713_L2448.A :=
  liftE144ToL2448_val171713 gamma_val171713_E144

lemma coe_gamma_val171713_L2448 : (gamma_val171713_L2448 : L2448) = gammaL := by
  unfold gamma_val171713_L2448 gammaL
  rw [coe_liftE144ToL2448_val171713, coe_gamma_val171713_E144]

lemma φ_gamma_val171713_L2448 : val171713_L2448.φ gamma_val171713_L2448 = (84975 : ZMod 171713) := by
  unfold gamma_val171713_L2448
  rw [φ_liftE144ToL2448_val171713, φ_gamma_val171713_E144]

noncomputable def kummerVal171713 : val171713_L2448.A[X] :=
  X ^ 2 - C gamma_val171713_L2448

lemma kummerVal171713_monic : kummerVal171713.Monic :=
  Polynomial.monic_X_pow_sub_C gamma_val171713_L2448 (by decide)

lemma kummerVal171713_map :
    kummerVal171713.map val171713_L2448.A.subtype = (X : L2448[X]) ^ 2 - C gammaL := by
  simp [kummerVal171713, coe_gamma_val171713_L2448]

noncomputable def y0_val171713 : val171713_L2448.A := ((42829 : ℕ) : val171713_L2448.A)

lemma φ_y0_val171713 : val171713_L2448.φ y0_val171713 = (42829 : ZMod 171713) := by
  unfold y0_val171713
  rw [map_natCast]
  rfl

lemma kummerVal171713_eval_42829 :
    val171713_L2448.φ (kummerVal171713.eval y0_val171713) = 0 := by
  rw [← UniformizerValuation.eval_map_apply]
  simp only [kummerVal171713, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, φ_y0_val171713, φ_gamma_val171713_L2448]
  decide

lemma kummerVal171713_simple_42829 :
    ((kummerVal171713 /ₘ (X - C y0_val171713)).map val171713_L2448.φ).eval
      (val171713_L2448.φ y0_val171713) ≠ 0 := by
  have hdiv : kummerVal171713 /ₘ (X - C y0_val171713) = X + C y0_val171713 := by
    have hq : kummerVal171713 - C (kummerVal171713.eval y0_val171713) =
        (X - C y0_val171713) * (X + C y0_val171713) := by
      simp only [kummerVal171713, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, map_sub, map_pow]
      ring
    have hmod := Polynomial.modByMonic_add_div kummerVal171713 (X - C y0_val171713)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hmod
    have hmul : (X - C y0_val171713) * (kummerVal171713 /ₘ (X - C y0_val171713)) =
        (X - C y0_val171713) * (X + C y0_val171713) :=
      calc (X - C y0_val171713) * (kummerVal171713 /ₘ (X - C y0_val171713))
          = kummerVal171713 - C (kummerVal171713.eval y0_val171713) := by linear_combination hmod
        _ = (X - C y0_val171713) * (X + C y0_val171713) := hq
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero y0_val171713) hmul
  rw [hdiv]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, φ_y0_val171713]
  decide

/-- Lifted discrete valuation at `p₅ = 171713` on `M4896` with `(a18, β, b, y) ≡ (16407, 28137, 17867, 42829)`. -/
noncomputable def val171713_M4896 : UniformizerValuation M4896 171713 :=
  val171713_L2448.adjoinRootOfEq kummerVal171713_map kummerVal171713_monic
    y0_val171713 kummerVal171713_eval_42829 kummerVal171713_simple_42829

noncomputable def y_val171713 : val171713_M4896.A :=
  UniformizerValuation.adjoinRootElemOfEq val171713_L2448 kummerVal171713_map kummerVal171713_monic
    y0_val171713 kummerVal171713_eval_42829 kummerVal171713_simple_42829

lemma coe_y_val171713 : (y_val171713 : M4896) = yM :=
  UniformizerValuation.coe_adjoinRootElemOfEq _ _ _ _ _ _

lemma φ_y_val171713 : val171713_M4896.φ y_val171713 = (42829 : ZMod 171713) := by
  have h := UniformizerValuation.φ_adjoinRootElemOfEq val171713_L2448 kummerVal171713_map
    kummerVal171713_monic y0_val171713 kummerVal171713_eval_42829 kummerVal171713_simple_42829
  change val171713_M4896.φ y_val171713 = val171713_L2448.φ y0_val171713 at h
  rw [h, φ_y0_val171713]

noncomputable def liftL2448ToM4896_val171713 : val171713_L2448.A →+* val171713_M4896.A :=
  UniformizerValuation.adjoinRootBaseHomOfEq val171713_L2448 kummerVal171713_map kummerVal171713_monic
    y0_val171713 kummerVal171713_eval_42829 kummerVal171713_simple_42829

lemma coe_liftL2448ToM4896_val171713 (x : val171713_L2448.A) :
    ((liftL2448ToM4896_val171713 x : val171713_M4896.A) : M4896) = algebraMap L2448 M4896 (x : L2448) :=
  UniformizerValuation.coe_adjoinRootBaseHomOfEq _ _ _ _ _ _ x

lemma φ_liftL2448ToM4896_val171713 (x : val171713_L2448.A) :
    val171713_M4896.φ (liftL2448ToM4896_val171713 x) = val171713_L2448.φ x :=
  UniformizerValuation.φ_adjoinRootBaseHomOfEq _ _ _ _ _ _ x

end TruthMines.Results.InverseGaloisOverQ

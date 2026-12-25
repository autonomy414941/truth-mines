module

public import TruthMines.Results.WeakTilingSmallIntegerSets.Defs

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 5. Group-Ring Convolution Modulo `X ^ N - 1` and Delsarte's Inequality (Lemma 2.1) -/

noncomputable def polyOfFun {R : Type*} [CommRing R] {N : ℕ} [NeZero N] (f : ZMod N → R) : R[X] :=
  ∑ x : ZMod N, C (f x) * X ^ x.val

noncomputable def geomPoly (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  ∑ i ∈ Finset.range N, (X : R[X]) ^ i

lemma isCoprime_cyclotomic_real {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    IsCoprime (cyclotomic a ℝ) (cyclotomic b ℝ) := by
  have h := (isCoprime_cyclotomic_rat ha hb hab).map (Polynomial.mapRingHom (Rat.castHom ℝ))
  simpa [Polynomial.coe_mapRingHom, Polynomial.map_cyclotomic] using h

lemma prod_cyclotomic_real_dvd {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s) {P : ℝ[X]}
    (hdvd : ∀ s ∈ S, cyclotomic s ℝ ∣ P) :
    (∏ s ∈ S, cyclotomic s ℝ) ∣ P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a S)
    have hS_pos : ∀ s ∈ S, 0 < s := fun s hs => hpos s (Finset.mem_insert_of_mem hs)
    have hcop : IsCoprime (cyclotomic a ℝ) (∏ s ∈ S, cyclotomic s ℝ) :=
      IsCoprime.prod_right fun s hs =>
        isCoprime_cyclotomic_real ha_pos (hS_pos s hs) (fun h => ha (h ▸ hs))
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih hS_pos (fun s hs => hdvd s (Finset.mem_insert_of_mem hs)))

lemma polyOfFun_indicator_eq_map_maskPoly {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) :
    polyOfFun (fun x : ZMod N => if x ∈ A then (1 : R) else 0) =
      (maskPoly A).map (Int.castRingHom R) := by
  unfold polyOfFun maskPoly
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_pow, Polynomial.map_X, apply_ite C, C_1, C_0, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

lemma polyOfFun_const_one_eq_geomPoly {R : Type*} [CommRing R] {N : ℕ} [NeZero N] :
    polyOfFun (fun _ : ZMod N => (1 : R)) = geomPoly R N := by
  unfold polyOfFun geomPoly
  simp only [C_1, one_mul]
  refine Finset.sum_bij (fun (x : ZMod N) _ => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x₁ _ x₂ _ h; exact ZMod.val_injective N h
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt hk⟩
  · intros; rfl

lemma eval_one_polyOfFun {R : Type*} [CommRing R] {N : ℕ} [NeZero N] (f : ZMod N → R) :
    eval 1 (polyOfFun f) = ∑ x : ZMod N, f x := by
  simp [polyOfFun, eval_finsetSum]

lemma eval_one_geomPoly {R : Type*} [CommRing R] (N : ℕ) :
    eval 1 (geomPoly R N) = (N : R) := by
  simp [geomPoly, eval_finsetSum]

lemma coeff_polyOfFun_val {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (f : ZMod N → R) (x : ZMod N) :
    (polyOfFun f).coeff x.val = f x := by
  unfold polyOfFun
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    have hne : x.val ≠ b.val := fun h => hb (ZMod.val_injective N h.symm)
    simp [hne]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

lemma polyOfFun_eq_zero_of_dvd_X_pow_sub_one {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {f : ZMod N → R}
    (hdvd : ((X : R[X]) ^ N - 1) ∣ polyOfFun f) :
    ∀ x : ZMod N, f x = 0 := by
  have hN : 0 < N := NeZero.pos N
  have hlt : (polyOfFun f).natDegree ≤ N - 1 := by
    unfold polyOfFun
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun b _ => ?_⟩
    refine (natDegree_C_mul_X_pow_le (f b) b.val).trans ?_
    have hb := ZMod.val_lt b
    omega
  have hP0 : polyOfFun f = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hdvd hne
    have hX1 : ((X : R[X]) ^ N - 1) = X ^ N - C 1 := by simp
    rw [hX1, natDegree_X_pow_sub_C] at hle
    omega
  intro x
  have hc := coeff_polyOfFun_val f x
  rw [hP0, coeff_zero] at hc
  exact hc.symm

lemma X_pow_val_add_sub_val_dvd {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (u v : ZMod N) :
    ((X : R[X]) ^ N - 1) ∣ ((X : R[X]) ^ (u.val + v.val) - X ^ (u + v).val) := by
  have hu : u.val < N := ZMod.val_lt u
  have hv : v.val < N := ZMod.val_lt v
  have hval : (u + v).val = (u.val + v.val) % N := ZMod.val_add u v
  by_cases hlt : u.val + v.val < N
  · have heq : (u + v).val = u.val + v.val := by
      rw [hval, Nat.mod_eq_of_lt hlt]
    rw [heq, sub_self]
    exact dvd_zero _
  · have hge : N ≤ u.val + v.val := Nat.le_of_not_lt hlt
    have heq : u.val + v.val = (u + v).val + N := by
      have h1 : u.val + v.val - N < N := by omega
      have h2 : (u.val + v.val) % N = u.val + v.val - N := by
        conv_lhs => rw [show u.val + v.val = (u.val + v.val - N) + N by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      rw [hval, h2]
      omega
    refine ⟨(X : R[X]) ^ (u + v).val, ?_⟩
    rw [heq, pow_add]
    ring

lemma polyOfFun_mul_sub_conv_dvd {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (f g : ZMod N → R) :
    ((X : R[X]) ^ N - 1) ∣
      (polyOfFun f * polyOfFun g - polyOfFun (fun w => ∑ u : ZMod N, f u * g (w - u))) := by
  have hmul : polyOfFun f * polyOfFun g =
      ∑ u : ZMod N, ∑ v : ZMod N, C (f u * g v) * X ^ (u.val + v.val) := by
    unfold polyOfFun
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [C_mul, pow_add]
    ring
  have hconv : polyOfFun (fun w => ∑ u : ZMod N, f u * g (w - u)) =
      ∑ u : ZMod N, ∑ v : ZMod N, C (f u * g v) * X ^ (u + v).val := by
    unfold polyOfFun
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_bij (fun (w : ZMod N) _ => w - u) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro w₁ _ w₂ _ h; exact sub_left_injective h
    · intro v _; exact ⟨u + v, Finset.mem_univ _, add_sub_cancel_left u v⟩
    · intro w _
      rw [show u + (w - u) = w by ring]
  rw [hmul, hconv, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun u _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun v _ => ?_)
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_val_add_sub_val_dvd u v) _

lemma geomPoly_mul_sub_eval_one_dvd {R : Type*} [CommRing R] {N : ℕ} (M : R[X]) :
    ((X : R[X]) ^ N - 1) ∣ (geomPoly R N * M - C (eval 1 M) * geomPoly R N) := by
  have hroot : (X - 1 : R[X]) ∣ (M - C (eval 1 M)) := by
    have hX1 : (X - 1 : R[X]) = X - C 1 := by simp
    rw [hX1, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hroot with ⟨Q, hQ⟩
  have hgeom : geomPoly R N * (X - 1) = (X : R[X]) ^ N - 1 := by
    unfold geomPoly
    exact geom_sum_mul X N
  refine ⟨Q, ?_⟩
  calc geomPoly R N * M - C (eval 1 M) * geomPoly R N
      = geomPoly R N * (M - C (eval 1 M)) := by ring
    _ = geomPoly R N * ((X - 1) * Q) := by rw [hQ]
    _ = (geomPoly R N * (X - 1)) * Q := by ring
    _ = (X ^ N - 1) * Q := by rw [hgeom]

/-- Key structural lemma from `(1.1)`: for any weak tiling `y` of `ZMod N` by `A`,
`∑ x, y x = N / |A|` and `(∏_{d ∣ N, d > 1, d ∉ S_N(A)} Φ_d(X)) ∣ Y(X)` in `ℝ[X]`. -/
lemma weakTiling_sum_and_nonS_dvd {N : ℕ} [NeZero N] {A : Finset (ZMod N)} {y : ZMod N → ℝ}
    (hy : IsWeakTiling A y) :
    (A.card : ℝ) * (∑ x : ZMod N, y x) = (N : ℝ) ∧
    (∏ d ∈ (N.divisors.erase 1) \ cyclotomicDivisors N A, cyclotomic d ℝ) ∣ polyOfFun y := by
  have hN : 0 < N := NeZero.pos N
  have hsum : (A.card : ℝ) * (∑ x : ZMod N, y x) = (N : ℝ) := by
    have h1 : ∑ w : ZMod N, ∑ a ∈ A, y (w - a) = (N : ℝ) := by
      simp [hy.2.2, ZMod.card]
    rw [Finset.sum_comm] at h1
    have h2 : ∀ a ∈ A, (∑ w : ZMod N, y (w - a)) = ∑ x : ZMod N, y x := by
      intro a _
      refine Finset.sum_bij (fun (w : ZMod N) _ => w - a) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => sub_left_injective h)
        (fun x _ => ⟨x + a, Finset.mem_univ _, add_sub_cancel_right x a⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  refine ⟨hsum, ?_⟩
  let S := cyclotomicDivisors N A
  let Sc := (N.divisors.erase 1) \ S
  let QS_rat : ℚ[X] := ∏ d ∈ Sc, cyclotomic d ℚ
  have hcop_rat : IsCoprime QS_rat ((maskPoly A).map (Int.castRingHom ℚ)) := by
    refine IsCoprime.prod_left (fun d hd => ?_)
    have hd_mem : d ∈ N.divisors.erase 1 := (Finset.mem_sdiff.mp hd).1
    have hd_notS : d ∉ S := (Finset.mem_sdiff.mp hd).2
    have hd_div : d ∈ N.divisors := Finset.mem_of_mem_erase hd_mem
    have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd_mem).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    have hd_gt1 : 1 < d := by omega
    have hndvd_int : ¬ (cyclotomic d ℤ ∣ maskPoly A) := by
      intro hdvd
      exact hd_notS (Finset.mem_filter.mpr ⟨hd_div, hd_gt1, hdvd⟩)
    have hndvd_rat : ¬ (cyclotomic d ℚ ∣ (maskPoly A).map (Int.castRingHom ℚ)) :=
      fun h => hndvd_int (cyclotomic_int_dvd_iff_rat.mpr h)
    exact (Irreducible.coprime_iff_not_dvd (cyclotomic.irreducible_rat hd_pos)).mpr hndvd_rat
  have hcop_real : IsCoprime (∏ d ∈ Sc, cyclotomic d ℝ) ((maskPoly A).map (Int.castRingHom ℝ)) := by
    have h1 := hcop_rat.map (Polynomial.mapRingHom (Rat.castHom ℝ))
    simp only [Polynomial.coe_mapRingHom] at h1
    have hmapA : ((maskPoly A).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        (maskPoly A).map (Int.castRingHom ℝ) := by
      rw [Polynomial.map_map]
      congr 1
    have hmapQ : QS_rat.map (Rat.castHom ℝ) = ∏ d ∈ Sc, cyclotomic d ℝ := by
      simp [QS_rat, Polynomial.map_prod, Polynomial.map_cyclotomic]
    rwa [hmapQ, hmapA] at h1
  let indA : ZMod N → ℝ := fun x => if x ∈ A then 1 else 0
  have hconv_eq : (fun w : ZMod N => ∑ u : ZMod N, indA u * y (w - u)) = (fun _ => (1 : ℝ)) := by
    ext w
    simp only [indA, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_univ_mem]
    exact hy.2.2 w
  have hdvd_mod := polyOfFun_mul_sub_conv_dvd indA y
  rw [polyOfFun_indicator_eq_map_maskPoly, hconv_eq, polyOfFun_const_one_eq_geomPoly] at hdvd_mod
  have hSc_sub : Sc ⊆ N.divisors.erase 1 := Finset.sdiff_subset
  have hQS_geom : (∏ d ∈ Sc, cyclotomic d ℝ) ∣ geomPoly ℝ N := by
    unfold geomPoly
    rw [← prod_cyclotomic_eq_geom_sum hN ℝ]
    exact Finset.prod_dvd_prod_of_subset Sc (N.divisors.erase 1) (fun d => cyclotomic d ℝ) hSc_sub
  have hgeom_XN : geomPoly ℝ N ∣ ((X : ℝ[X]) ^ N - 1) :=
    ⟨X - 1, (geom_sum_mul X N).symm⟩
  have hQS_mul : (∏ d ∈ Sc, cyclotomic d ℝ) ∣
      ((maskPoly A).map (Int.castRingHom ℝ) * polyOfFun y) := by
    have hsub_dvd : (∏ d ∈ Sc, cyclotomic d ℝ) ∣
        ((maskPoly A).map (Int.castRingHom ℝ) * polyOfFun y - geomPoly ℝ N) :=
      dvd_trans (dvd_trans hQS_geom hgeom_XN) hdvd_mod
    simpa using dvd_add hsub_dvd hQS_geom
  exact hcop_real.dvd_of_dvd_mul_left hQS_mul

/-- **Lemma 2.1 (Delsarte Inequality for Weak Tilings)**:
If `A` weakly tiles `ZMod N` and `g : ZMod N → [0, ∞)` satisfies `Φ_s(X) ∣ ∑_x g(-x) X^x` in `ℝ[X]`
for every `s ∈ S_N(A)`, then `|A| * g(0) ≤ ∑_x g(x)`. -/
theorem delsarte_linear_programming_bound {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A) {g : ZMod N → ℝ}
    (hg_nonneg : ∀ x : ZMod N, 0 ≤ g x)
    (hg_vanish : ∀ s ∈ cyclotomicDivisors N A,
      cyclotomic s ℝ ∣ polyOfFun (fun x : ZMod N => g (-x))) :
    (A.card : ℝ) * g 0 ≤ ∑ x : ZMod N, g x := by
  have hN : 0 < N := NeZero.pos N
  have hA_ne : A.Nonempty := weaklyTiles_nonempty hw
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  rcases hw with ⟨y, hy⟩
  obtain ⟨hsum_y, hQS_dvd⟩ := weakTiling_sum_and_nonS_dvd hy
  let S := cyclotomicDivisors N A
  let Sc := (N.divisors.erase 1) \ S
  let gStar : ZMod N → ℝ := fun x => g (-x)
  have hS_pos : ∀ s ∈ S, 0 < s := by
    intro s hs
    have h1 : 1 < s := (Finset.mem_filter.mp hs).2.1
    omega
  have hPS_dvd : (∏ s ∈ S, cyclotomic s ℝ) ∣ polyOfFun gStar :=
    prod_cyclotomic_real_dvd hS_pos hg_vanish
  rcases hQS_dvd with ⟨H, hH⟩
  rcases hPS_dvd with ⟨K, hK⟩
  have hS_sub : S ⊆ N.divisors.erase 1 := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hdiv, hgt1, -⟩
    exact Finset.mem_erase.mpr ⟨by omega, hdiv⟩
  have hprod_all : (∏ d ∈ Sc, cyclotomic d ℝ) * (∏ s ∈ S, cyclotomic s ℝ) = geomPoly ℝ N := by
    rw [Finset.prod_sdiff hS_sub]
    exact prod_cyclotomic_eq_geom_sum hN ℝ
  have hmul : polyOfFun y * polyOfFun gStar = geomPoly ℝ N * (H * K) := by
    rw [hH, hK]
    calc ((∏ d ∈ Sc, cyclotomic d ℝ) * H) * ((∏ s ∈ S, cyclotomic s ℝ) * K)
        = ((∏ d ∈ Sc, cyclotomic d ℝ) * (∏ s ∈ S, cyclotomic s ℝ)) * (H * K) := by ring
      _ = geomPoly ℝ N * (H * K) := by rw [hprod_all]
  let c : ℝ := eval 1 (H * K)
  have hdvd1 := polyOfFun_mul_sub_conv_dvd y gStar
  have hdvd2 : ((X : ℝ[X]) ^ N - 1) ∣ (polyOfFun y * polyOfFun gStar - C c * geomPoly ℝ N) := by
    have hd := geomPoly_mul_sub_eval_one_dvd (N := N) (H * K)
    rwa [← hmul] at hd
  have hdvd3 : ((X : ℝ[X]) ^ N - 1) ∣
      (polyOfFun (fun w => ∑ u : ZMod N, y u * gStar (w - u)) -
       polyOfFun (fun _ : ZMod N => c)) := by
    have hconst : C c * geomPoly ℝ N = polyOfFun (fun _ : ZMod N => c) := by
      rw [← polyOfFun_const_one_eq_geomPoly]
      unfold polyOfFun
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← mul_assoc, ← C_mul, mul_one]
    rw [← hconst]
    have hdiff := dvd_sub hdvd2 hdvd1
    have hring : (polyOfFun y * polyOfFun gStar - C c * geomPoly ℝ N) -
        (polyOfFun y * polyOfFun gStar - polyOfFun (fun w => ∑ u : ZMod N, y u * gStar (w - u))) =
        polyOfFun (fun w => ∑ u : ZMod N, y u * gStar (w - u)) - C c * geomPoly ℝ N := by ring
    rwa [hring] at hdiff
  have hpoly_sub : polyOfFun (fun w => ∑ u : ZMod N, y u * gStar (w - u)) -
      polyOfFun (fun _ : ZMod N => c) =
      polyOfFun (fun w => (∑ u : ZMod N, y u * gStar (w - u)) - c) := by
    unfold polyOfFun
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_sub, sub_mul]
  rw [hpoly_sub] at hdvd3
  have hzero := polyOfFun_eq_zero_of_dvd_X_pow_sub_one hdvd3 0
  have hconv0 : (∑ u : ZMod N, y u * g u) = c := by
    have h0 : (∑ u : ZMod N, y u * gStar (0 - u)) = c := sub_eq_zero.mp hzero
    simpa [gStar] using h0
  have hev := congrArg (eval 1) hmul
  rw [eval_mul, eval_mul, eval_one_polyOfFun, eval_one_polyOfFun, eval_one_geomPoly] at hev
  have hgStar_sum : (∑ x : ZMod N, gStar x) = ∑ x : ZMod N, g x := by
    refine Finset.sum_bij (fun (x : ZMod N) _ => -x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => neg_injective h)
      (fun x _ => ⟨-x, Finset.mem_univ _, neg_neg x⟩)
      (fun _ _ => rfl)
  rw [hgStar_sum] at hev
  have hAc : (A.card : ℝ) * c = ∑ x : ZMod N, g x := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h1 : (N : ℝ) * ((A.card : ℝ) * c) = (N : ℝ) * (∑ x : ZMod N, g x) := by
      calc (N : ℝ) * ((A.card : ℝ) * c)
          = (A.card : ℝ) * ((N : ℝ) * c) := by ring
        _ = (A.card : ℝ) * ((∑ x : ZMod N, y x) * (∑ x : ZMod N, g x)) := by
            have hev' : (N : ℝ) * c = (∑ x : ZMod N, y x) * (∑ x : ZMod N, g x) := hev.symm
            rw [hev']
        _ = ((A.card : ℝ) * (∑ x : ZMod N, y x)) * (∑ x : ZMod N, g x) := by ring
        _ = (N : ℝ) * (∑ x : ZMod N, g x) := by rw [hsum_y]
    exact mul_left_cancel₀ hN0 h1
  have hg0_le_c : g 0 ≤ c := by
    rw [← hconv0]
    have hterm : g 0 = y 0 * g 0 := by rw [hy.2.1, one_mul]
    rw [hterm]
    exact Finset.single_le_sum (fun u _ => mul_nonneg (hy.1 u) (hg_nonneg u)) (Finset.mem_univ 0)
  calc (A.card : ℝ) * g 0 ≤ (A.card : ℝ) * c :=
        mul_le_mul_of_nonneg_left hg0_le_c (le_of_lt hA_pos)
    _ = ∑ x : ZMod N, g x := hAc

end TruthMines.Results.WeakTilingSmallIntegerSets

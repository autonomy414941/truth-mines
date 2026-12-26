module

public import TruthMines.Results.VandiverBernoulliGroupDeterminants.AugmentationMatchedTransfer

/-!
# Rank-2 Projective-Line Fourier Factorization, Integral Reconstruction, and the `p = 5` Witness

This module establishes the 2D Fourier projective-line determinant factorization and exact integral
reconstruction from `p + 1` projective-line projections on `ZMod p × ZMod p` for any prime `p`, and
certifies the explicit augmentation-matched `C_5 × C_5` witness (`∑ v₅ = 25`, `groupDet v₅ = 5^9`)
derived from Michael J. Mossinghoff and Christopher Pinner, *The integer group determinants for
`ℤ_p^n`* (`arXiv:2609.21224v1`, September 2026, §8, p. 13).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

open scoped BigOperators
open Finset Matrix

/-! ## Projective-line projections and exact integral reconstruction on `ZMod p × ZMod p` -/

/-- Projection of `v : ZMod p × ZMod p → ℤ` onto the vertical line `δ = ∞`:
`π_∞(y) = ∑_{x ∈ ZMod p} v(x, y)`. -/
def lineProjInf {p : ℕ} [NeZero p] (v : ZMod p × ZMod p → ℤ) (y : ZMod p) : ℤ :=
  ∑ x : ZMod p, v (x, y)

/-- Projection of `v : ZMod p × ZMod p → ℤ` along slope `b ∈ ZMod p`:
`π_b(t) = ∑_{y ∈ ZMod p} v(t - b * y, y)`. -/
def lineProjSlope {p : ℕ} [NeZero p] (v : ZMod p × ZMod p → ℤ) (b t : ZMod p) : ℤ :=
  ∑ y : ZMod p, v (t - b * y, y)

theorem sum_lineProjInf {p : ℕ} [NeZero p] (v : ZMod p × ZMod p → ℤ) :
    ∑ y : ZMod p, lineProjInf v y = ∑ u : ZMod p × ZMod p, v u := by
  unfold lineProjInf
  rw [Fintype.sum_prod_type_right]

theorem sum_lineProjSlope {p : ℕ} [NeZero p] (v : ZMod p × ZMod p → ℤ) (b : ZMod p) :
    ∑ t : ZMod p, lineProjSlope v b t = ∑ u : ZMod p × ZMod p, v u := by
  unfold lineProjSlope
  rw [Finset.sum_comm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight (b * y))
    (fun t => v (t - b * y, y)) (fun x => v (x, y)) fun _ => rfl

/-- Integral reconstruction candidate on `ZMod p × ZMod p` from `p + 1` projective-line
projections `π_inf` and `π_slope b` (`b ∈ ZMod p`) with common augmentation `s`:
`v(x, y) = (π_inf y + ∑_b π_slope b (x + b * y) - s) / p`. -/
def reconstructRank2Vec {p : ℕ} [NeZero p] (s : ℤ) (π_inf : ZMod p → ℤ)
    (π_slope : ZMod p → ZMod p → ℤ) : ZMod p × ZMod p → ℤ :=
  fun u => (π_inf u.2 + (∑ b : ZMod p, π_slope b (u.1 + b * u.2)) - s) / (p : ℤ)

/-- **Exact Rank-2 Projective-Line Integral Reconstruction**:
For a prime `p`, if `π_inf` and `π_slope b` (`b ∈ ZMod p`) all have sum `s` and satisfy the
pointwise mod-`p` congruence
`(π_inf y : ZMod p) + ∑ b, (π_slope b (x + b * y) : ZMod p) - (s : ZMod p) = 0` for all `x, y`,
then `v = reconstructRank2Vec s π_inf π_slope` is an integer vector whose projective-line
projections recover `π_inf` and `π_slope b` identically and whose total sum is `s`. -/
theorem reconstructRank2Vec_spec {p : ℕ} [Fact p.Prime] (s : ℤ)
    (π_inf : ZMod p → ℤ) (π_slope : ZMod p → ZMod p → ℤ)
    (hsum_inf : ∑ t : ZMod p, π_inf t = s)
    (hsum_slope : ∀ b : ZMod p, ∑ t : ZMod p, π_slope b t = s)
    (hmod : ∀ x y : ZMod p,
      (π_inf y : ZMod p) + (∑ b : ZMod p, (π_slope b (x + b * y) : ZMod p)) - (s : ZMod p) = 0) :
    let v := reconstructRank2Vec s π_inf π_slope
    (∑ u : ZMod p × ZMod p, v u = s) ∧
    (∀ y : ZMod p, lineProjInf v y = π_inf y) ∧
    (∀ b t : ZMod p, lineProjSlope v b t = π_slope b t) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  intro v
  have hmul_p : ∀ x y : ZMod p,
      (p : ℤ) * v (x, y) = π_inf y + (∑ b : ZMod p, π_slope b (x + b * y)) - s := by
    intro x y
    have hzero : (((π_inf y + (∑ b : ZMod p, π_slope b (x + b * y)) - s : ℤ) : ZMod p)) = 0 := by
      simpa using hmod x y
    have hdvd : (p : ℤ) ∣ (π_inf y + (∑ b : ZMod p, π_slope b (x + b * y)) - s) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
    exact Int.mul_ediv_cancel' hdvd
  have hproj_inf : ∀ y : ZMod p, lineProjInf v y = π_inf y := by
    intro y
    apply mul_left_cancel₀ hp_ne
    unfold lineProjInf
    rw [Finset.mul_sum]
    simp_rw [hmul_p _ y]
    have h1 : ∑ x : ZMod p, (π_inf y + (∑ b : ZMod p, π_slope b (x + b * y)) - s) =
        (p : ℤ) * π_inf y + (∑ b : ZMod p, ∑ x : ZMod p, π_slope b (x + b * y)) - (p : ℤ) * s := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      simp [ZMod.card]
    rw [h1]
    have hinner : ∀ b : ZMod p, ∑ x : ZMod p, π_slope b (x + b * y) = s := by
      intro b
      rw [← hsum_slope b]
      exact Fintype.sum_equiv (Equiv.addRight (b * y))
        (fun x => π_slope b (x + b * y)) (fun t => π_slope b t) (fun _ => rfl)
    simp_rw [hinner]
    simp [ZMod.card]
  have hproj_slope : ∀ b₀ t : ZMod p, lineProjSlope v b₀ t = π_slope b₀ t := by
    intro b₀ t
    apply mul_left_cancel₀ hp_ne
    unfold lineProjSlope
    rw [Finset.mul_sum]
    simp_rw [hmul_p _ _]
    have h1 : ∑ y : ZMod p,
        (π_inf y + (∑ b : ZMod p, π_slope b ((t - b₀ * y) + b * y)) - s) =
        s + (∑ b : ZMod p, ∑ y : ZMod p, π_slope b (t + (b - b₀) * y)) - (p : ℤ) * s := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_inf, Finset.sum_comm]
      have hrew : ∀ b y : ZMod p, (t - b₀ * y) + b * y = t + (b - b₀) * y := by
        intro b y; ring
      simp_rw [hrew]
      simp [ZMod.card]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
    have hb₀ : ∑ y : ZMod p, π_slope b₀ (t + (b₀ - b₀) * y) = (p : ℤ) * π_slope b₀ t := by
      simp [ZMod.card]
    have hrest : ∑ b ∈ Finset.univ.erase b₀, ∑ y : ZMod p, π_slope b (t + (b - b₀) * y) =
        ((p - 1 : ℕ) : ℤ) * s := by
      have hterm : ∀ b ∈ Finset.univ.erase b₀,
          ∑ y : ZMod p, π_slope b (t + (b - b₀) * y) = s := by
        intro b hb
        have hne : b - b₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hb).1
        let e_lin : ZMod p ≃ ZMod p :=
          { toFun := fun y => t + (b - b₀) * y
            invFun := fun u => (b - b₀)⁻¹ * (u - t)
            left_inv := fun y => by
              simp [inv_mul_cancel_left₀ hne]
            right_inv := fun u => by
              simp [mul_inv_cancel_left₀ hne] }
        rw [← hsum_slope b]
        exact Fintype.sum_equiv e_lin
          (fun y => π_slope b (t + (b - b₀) * y)) (fun u => π_slope b u) (fun _ => rfl)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hb₀, hrest]
    have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp.pos
    rw [hp_sub]
    ring
  refine ⟨?_, hproj_inf, hproj_slope⟩
  rw [← sum_lineProjInf v]
  simp_rw [hproj_inf]
  exact hsum_inf

/-! ## 2D Fourier Diagonalization and Projective-Line Group Determinant Formula -/

/-- **Rank-2 Projective-Line Group Determinant Factorization**:
Over any characteristic-zero field `K` containing a primitive `p`-th root of unity `ζ`, the integer
group determinant of `v : ZMod p × ZMod p → ℤ` factors as the augmentation times the `p + 1`
projective-line cyclotomic norms:
`(groupDet v : K) = (∑ u, v u) * (∏_{c ≠ 0} ∑_y π_∞(y) ζ^{(c y).val}) *
  ∏_b (∏_{c ≠ 0} ∑_t π_b(t) ζ^{(c t).val})`. -/
theorem groupDet_zmod_prod_eq_line_norms {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [NeZero p] (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (v : ZMod p × ZMod p → ℤ) :
    ((groupDet v : ℤ) : K) =
      ((∑ u : ZMod p × ZMod p, v u : ℤ) : K) *
        (∏ c ∈ Finset.univ.erase (0 : ZMod p),
          ∑ y : ZMod p, (lineProjInf v y : K) * ζ ^ (c * y).val) *
        (∏ b : ZMod p, ∏ c ∈ Finset.univ.erase (0 : ZMod p),
          ∑ t : ZMod p, (lineProjSlope v b t : K) * ζ ^ (c * t).val) := by
  classical
  have hζ_pow_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hζ_add : ∀ a b : ZMod p, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b; rw [ZMod.val_add, hζ_pow_mod, pow_add]
  have hζ_mul : ∀ a b : ZMod p, ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by
    intro a b; rw [ZMod.val_mul, hζ_pow_mod, pow_mul]
  let M_K : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) K :=
    (groupMatrix v).map (Int.castRingHom K)
  have hM_det : M_K.det = ((groupDet v : ℤ) : K) := by
    simpa [M_K, groupDet] using (RingHom.map_det (Int.castRingHom K) (groupMatrix v)).symm
  let F₂ : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) K :=
    Matrix.of fun u ω => ζ ^ (-(ω.1 * u.1 + ω.2 * u.2)).val
  let F₂_pos : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) K :=
    Matrix.of fun ω u => ζ ^ (ω.1 * u.1 + ω.2 * u.2).val
  have h1d_orth : ∀ δ : ZMod p,
      (∑ x : ZMod p, ζ ^ (δ * x).val) = if δ = 0 then (p : K) else 0 := by
    intro δ
    by_cases hδ : δ = 0
    · subst hδ; simp [ZMod.card]
    · simp only [hδ, ↓reduceIte]
      have hcop : Nat.Coprime δ.val p := by
        refine (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
        have hpos : 0 < δ.val := Nat.pos_of_ne_zero fun hz => hδ ((ZMod.val_eq_zero _).mp hz)
        have := Nat.le_of_dvd hpos hdvd
        have := δ.val_lt
        omega
      have hη : IsPrimitiveRoot (ζ ^ δ.val) p := hζ.pow_of_coprime _ hcop
      have hterm : ∀ x : ZMod p, ζ ^ (δ * x).val = (ζ ^ δ.val) ^ x.val := hζ_mul δ
      simp_rw [hterm]
      exact sum_zmod_pow_primitiveRoot_eq_zero hp hη
  have hF_prod : F₂_pos * F₂ =
      ((p : K) ^ 2) • (1 : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) K) := by
    ext ω₁ ω₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsplit : ∀ x y : ZMod p,
        F₂_pos ω₁ (x, y) * F₂ (x, y) ω₂ =
          ζ ^ ((ω₁.1 - ω₂.1) * x).val * ζ ^ ((ω₁.2 - ω₂.2) * y).val := by
      intro x y
      dsimp only [F₂_pos, F₂, Matrix.of_apply]
      rw [← hζ_add, ← hζ_add]
      congr 2
      ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, h1d_orth (ω₁.1 - ω₂.1),
      h1d_orth (ω₁.2 - ω₂.2)]
    by_cases h1 : ω₁.1 = ω₂.1 <;> by_cases h2 : ω₁.2 = ω₂.2
    · have heq : ω₁ = ω₂ := Prod.ext h1 h2
      subst heq; simp [sub_self, sq]
    · have hne : ω₁ ≠ ω₂ := fun h => h2 (congrArg Prod.snd h)
      have hs2 : ω₁.2 - ω₂.2 ≠ 0 := sub_ne_zero.mpr h2
      simp [hs2, Matrix.one_apply_ne hne]
    · have hne : ω₁ ≠ ω₂ := fun h => h1 (congrArg Prod.fst h)
      have hs1 : ω₁.1 - ω₂.1 ≠ 0 := sub_ne_zero.mpr h1
      simp [hs1, Matrix.one_apply_ne hne]
    · have hne : ω₁ ≠ ω₂ := fun h => h1 (congrArg Prod.fst h)
      have hs1 : ω₁.1 - ω₂.1 ≠ 0 := sub_ne_zero.mpr h1
      simp [hs1, Matrix.one_apply_ne hne]
  have hF_det_ne : F₂.det ≠ 0 := by
    intro h0
    have hm := congrArg Matrix.det hF_prod
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hm
    have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact pow_ne_zero _ (pow_ne_zero 2 hp_ne) hm.symm
  let χ_val : ZMod p × ZMod p → K := fun ω =>
    ∑ d : ZMod p × ZMod p, (v d : K) * ζ ^ (ω.1 * d.1 + ω.2 * d.2).val
  have hintertwine : M_K * F₂ = F₂ * Matrix.diagonal χ_val := by
    ext u ω
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    dsimp only [M_K, groupMatrix, Matrix.map_apply, F₂, Matrix.of_apply, χ_val]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft u)
      (fun w => ((Int.castRingHom K) (v (u - w))) * ζ ^ (-(ω.1 * w.1 + ω.2 * w.2)).val)
      (fun d => ζ ^ (-(ω.1 * u.1 + ω.2 * u.2)).val *
        ((v d : K) * ζ ^ (ω.1 * d.1 + ω.2 * d.2).val))
      fun w => ?_
    simp only [Equiv.subLeft_apply, eq_intCast]
    have hexp : ζ ^ (-(ω.1 * u.1 + ω.2 * u.2)).val *
        ζ ^ (ω.1 * (u - w).1 + ω.2 * (u - w).2).val =
          ζ ^ (-(ω.1 * w.1 + ω.2 * w.2)).val := by
      rw [← hζ_add]
      congr 2
      change -(ω.1 * u.1 + ω.2 * u.2) + (ω.1 * (u.1 - w.1) + ω.2 * (u.2 - w.2)) =
        -(ω.1 * w.1 + ω.2 * w.2)
      ring
    calc
      (v (u - w) : K) * ζ ^ (-(ω.1 * w.1 + ω.2 * w.2)).val
        = (v (u - w) : K) * (ζ ^ (-(ω.1 * u.1 + ω.2 * u.2)).val *
            ζ ^ (ω.1 * (u - w).1 + ω.2 * (u - w).2).val) := by rw [hexp]
      _ = ζ ^ (-(ω.1 * u.1 + ω.2 * u.2)).val *
            ((v (u - w) : K) * ζ ^ (ω.1 * (u - w).1 + ω.2 * (u - w).2).val) := by ring
  have hdet_prod : ((groupDet v : ℤ) : K) = ∏ ω : ZMod p × ZMod p, χ_val ω := by
    rw [← hM_det]
    apply mul_right_cancel₀ hF_det_ne
    have hd := congrArg Matrix.det hintertwine
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
    simpa [mul_comm] using hd
  rw [hdet_prod, Fintype.prod_prod_type,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h_alpha0 : (∏ β : ZMod p, χ_val (0, β)) =
      ((∑ u : ZMod p × ZMod p, v u : ℤ) : K) *
        (∏ c ∈ Finset.univ.erase (0 : ZMod p),
          ∑ y : ZMod p, (lineProjInf v y : K) * ζ ^ (c * y).val) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    · dsimp only [χ_val]
      simp [Int.cast_sum]
    · refine Finset.prod_congr rfl fun c _ => ?_
      dsimp only [χ_val, lineProjInf]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [zero_mul, zero_add, Int.cast_sum, Finset.sum_mul]
  have h_alpha_ne : (∏ α ∈ Finset.univ.erase (0 : ZMod p), ∏ β : ZMod p, χ_val (α, β)) =
      (∏ b : ZMod p, ∏ c ∈ Finset.univ.erase (0 : ZMod p),
        ∑ t : ZMod p, (lineProjSlope v b t : K) * ζ ^ (c * t).val) := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hreindex : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
        (∏ β : ZMod p, χ_val (c, β)) =
          ∏ b : ZMod p, ∑ t : ZMod p, (lineProjSlope v b t : K) * ζ ^ (c * t).val := by
      intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      let ec : ZMod p ≃ ZMod p :=
        { toFun := fun b => c * b
          invFun := fun β => c⁻¹ * β
          left_inv := fun b => inv_mul_cancel_left₀ hc0 b
          right_inv := fun β => mul_inv_cancel_left₀ hc0 β }
      rw [← Equiv.prod_comp ec (fun β => χ_val (c, β))]
      refine Finset.prod_congr rfl fun b _ => ?_
      dsimp only [ec, Equiv.coe_fn_mk, χ_val, lineProjSlope]
      rw [Fintype.sum_prod_type_right]
      have hswap : (∑ y : ZMod p, ∑ x : ZMod p, (v (x, y) : K) * ζ ^ (c * x + (c * b) * y).val) =
          ∑ y : ZMod p, ∑ t : ZMod p, (v (t - b * y, y) : K) * ζ ^ (c * t).val := by
        refine Finset.sum_congr rfl fun y _ => ?_
        symm
        refine Fintype.sum_equiv (Equiv.subRight (b * y))
          (fun t => (v (t - b * y, y) : K) * ζ ^ (c * t).val)
          (fun x => (v (x, y) : K) * ζ ^ (c * x + (c * b) * y).val)
          fun t => ?_
        have hlin : c * (t - b * y) + (c * b) * y = c * t := by ring
        change (v (t - b * y, y) : K) * ζ ^ (c * t).val =
          (v (t - b * y, y) : K) * ζ ^ (c * (t - b * y) + (c * b) * y).val
        rw [hlin]
      change (∑ y : ZMod p, ∑ x : ZMod p, (v (x, y) : K) * ζ ^ (c * x + (c * b) * y).val) =
        ∑ t : ZMod p, (lineProjSlope v b t : K) * ζ ^ (c * t).val
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [lineProjSlope]
      rw [Int.cast_sum, Finset.sum_mul]
    rw [Finset.prod_congr rfl hreindex, Finset.prod_comm]
  rw [h_alpha0, h_alpha_ne, mul_assoc]

/-! ## Explicit Augmentation-Matched `C_5 × C_5` Witness (`∑ v₅ = 25`, `groupDet v₅ = 5^9`) -/

/-- Explicit augmentation-matched vector `v₅ : ZMod 5 × ZMod 5 → ℤ` corresponding to `m = 1` in
Mossinghoff–Pinner (`arXiv:2609.21224v1`, §8, p. 13):
`(y^4 - 1) + x(1 - y^2 + y^4) - x^2(y^2 + y^3) + x^3(1 + y - y^4) + x^4(y^2 - y) + Φ_5(x) Φ_5(y)`. -/
def mossinghoffPinnerPrime5ProdVec : ZMod 5 × ZMod 5 → ℤ :=
  fun u =>
    match u.1.val, u.2.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 2
    | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 1
    | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 0
    | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 1
    | _, _ => 0

theorem sum_mossinghoffPinnerPrime5ProdVec :
    ∑ u : ZMod 5 × ZMod 5, mossinghoffPinnerPrime5ProdVec u = 25 := by
  decide

private theorem lineProjInf_prime5 :
    (lineProjInf mossinghoffPinnerPrime5ProdVec 0 = 6) ∧
    (lineProjInf mossinghoffPinnerPrime5ProdVec 1 = 5) ∧
    (lineProjInf mossinghoffPinnerPrime5ProdVec 2 = 4) ∧
    (lineProjInf mossinghoffPinnerPrime5ProdVec 3 = 4) ∧
    (lineProjInf mossinghoffPinnerPrime5ProdVec 4 = 6) := by
  decide

private theorem lineProjSlope_prime5_0 :
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 0 0 = 5) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 0 1 = 6) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 0 2 = 3) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 0 3 = 6) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 0 4 = 5) := by
  decide

private theorem lineProjSlope_prime5_1 :
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 1 0 = 3) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 1 1 = 7) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 1 2 = 4) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 1 3 = 5) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 1 4 = 6) := by
  decide

private theorem lineProjSlope_prime5_2 :
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 2 0 = 4) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 2 1 = 3) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 2 2 = 5) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 2 3 = 7) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 2 4 = 6) := by
  decide

private theorem lineProjSlope_prime5_3 :
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 3 0 = 4) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 3 1 = 6) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 3 2 = 4) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 3 3 = 6) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 3 4 = 5) := by
  decide

private theorem lineProjSlope_prime5_4 :
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 4 0 = 3) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 4 1 = 7) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 4 2 = 8) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 4 3 = 5) ∧
    (lineProjSlope mossinghoffPinnerPrime5ProdVec 4 4 = 2) := by
  decide

private theorem zmod5_univ_eq :
    (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by
  decide

private theorem zmod5_erase_zero_eq :
    (Finset.univ.erase (0 : ZMod 5)) = {1, 2, 3, 4} := by
  decide

private theorem expand_zmod5_norm {K : Type*} [CommRing K] (f : ZMod 5 → ℤ) (ζ : K) :
    (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ t : ZMod 5, (f t : K) * ζ ^ (c * t).val) =
      ((f 0 : K) + (f 1 : K) * ζ ^ 1 + (f 2 : K) * ζ ^ 2 + (f 3 : K) * ζ ^ 3 + (f 4 : K) * ζ ^ 4) *
      ((f 0 : K) + (f 1 : K) * ζ ^ 2 + (f 2 : K) * ζ ^ 4 + (f 3 : K) * ζ ^ 1 + (f 4 : K) * ζ ^ 3) *
      ((f 0 : K) + (f 1 : K) * ζ ^ 3 + (f 2 : K) * ζ ^ 1 + (f 3 : K) * ζ ^ 4 + (f 4 : K) * ζ ^ 2) *
      ((f 0 : K) + (f 1 : K) * ζ ^ 4 + (f 2 : K) * ζ ^ 3 + (f 3 : K) * ζ ^ 2 + (f 4 : K) * ζ ^ 1) := by
  rw [zmod5_erase_zero_eq, zmod5_univ_eq]
  have h12 : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
  have h23 : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
  have h34 : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
  have h0_rest : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  rw [Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_insert h34, Finset.prod_singleton]
  simp only [Finset.sum_insert h0_rest, Finset.sum_insert h12, Finset.sum_insert h23,
    Finset.sum_insert h34, Finset.sum_singleton]
  have hv :
      (0 : ZMod 5).val = 0 ∧ (1 : ZMod 5).val = 1 ∧ (2 : ZMod 5).val = 2 ∧
      (3 : ZMod 5).val = 3 ∧ (4 : ZMod 5).val = 4 ∧
      (1 * 0 : ZMod 5) = 0 ∧ (1 * 1 : ZMod 5) = 1 ∧ (1 * 2 : ZMod 5) = 2 ∧
      (1 * 3 : ZMod 5) = 3 ∧ (1 * 4 : ZMod 5) = 4 ∧
      (2 * 0 : ZMod 5) = 0 ∧ (2 * 1 : ZMod 5) = 2 ∧ (2 * 2 : ZMod 5) = 4 ∧
      (2 * 3 : ZMod 5) = 1 ∧ (2 * 4 : ZMod 5) = 3 ∧
      (3 * 0 : ZMod 5) = 0 ∧ (3 * 1 : ZMod 5) = 3 ∧ (3 * 2 : ZMod 5) = 1 ∧
      (3 * 3 : ZMod 5) = 4 ∧ (3 * 4 : ZMod 5) = 2 ∧
      (4 * 0 : ZMod 5) = 0 ∧ (4 * 1 : ZMod 5) = 4 ∧ (4 * 2 : ZMod 5) = 3 ∧
      (4 * 3 : ZMod 5) = 2 ∧ (4 * 4 : ZMod 5) = 1 := by
    decide
  rcases hv with ⟨h0, h1, h2, h3, h4,
    m10, m11, m12, m13, m14,
    m20, m21, m22, m23, m24,
    m30, m31, m32, m33, m34,
    m40, m41, m42, m43, m44⟩
  simp only [m10, m11, m12, m13, m14, m20, m21, m22, m23, m24,
    m30, m31, m32, m33, m34, m40, m41, m42, m43, m44, h0, h1, h2, h3, h4, pow_zero, mul_one]
  ring

theorem groupDet_mossinghoffPinnerPrime5ProdVec :
    groupDet mossinghoffPinnerPrime5ProdVec = (5 : ℤ) ^ 9 := by
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨ζ, hζ⟩ := exists_charZero_primitiveRoot 5 hp5
  let K := (Polynomial.cyclotomic 5 ℚ).SplittingField
  have hPhi5 : (1 : K) + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have hsum := hζ.geom_sum_eq_zero (by decide)
    simpa [Finset.sum_range_succ, pow_zero, pow_one, add_assoc] using hsum
  have hdet_K := groupDet_zmod_prod_eq_line_norms hp5 hζ mossinghoffPinnerPrime5ProdVec
  rw [sum_mossinghoffPinnerPrime5ProdVec] at hdet_K
  have hN_inf : (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ y : ZMod 5, (lineProjInf mossinghoffPinnerPrime5ProdVec y : K) * ζ ^ (c * y).val) = 5 := by
    rw [expand_zmod5_norm]
    rcases lineProjInf_prime5 with ⟨e0, e1, e2, e3, e4⟩
    rw [e0, e1, e2, e3, e4]
    push_cast
    calc
      (6 + 5 * ζ ^ 1 + 4 * ζ ^ 2 + 4 * ζ ^ 3 + 6 * ζ ^ 4) *
          (6 + 5 * ζ ^ 2 + 4 * ζ ^ 4 + 4 * ζ ^ 1 + 6 * ζ ^ 3) *
          (6 + 5 * ζ ^ 3 + 4 * ζ ^ 1 + 4 * ζ ^ 4 + 6 * ζ ^ 2) *
          (6 + 5 * ζ ^ 4 + 4 * ζ ^ 3 + 4 * ζ ^ 2 + 6 * ζ ^ 1)
        = (5 : K) + (480 * ζ ^ 12 + 1544 * ζ ^ 11 + 3092 * ζ ^ 10 + 5058 * ζ ^ 9 +
            8126 * ζ ^ 8 + 10326 * ζ ^ 7 + 11287 * ζ ^ 6 + 11211 * ζ ^ 5 + 10572 * ζ ^ 4 +
            7500 * ζ ^ 3 + 4824 * ζ ^ 2 + 2813 * ζ + 1291) *
            (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
      _ = 5 := by rw [hPhi5, mul_zero, add_zero]
  have hN_0 : (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ t : ZMod 5, (lineProjSlope mossinghoffPinnerPrime5ProdVec 0 t : K) * ζ ^ (c * t).val) = 25 := by
    rw [expand_zmod5_norm]
    rcases lineProjSlope_prime5_0 with ⟨e0, e1, e2, e3, e4⟩
    rw [e0, e1, e2, e3, e4]
    push_cast
    calc
      (5 + 6 * ζ ^ 1 + 3 * ζ ^ 2 + 6 * ζ ^ 3 + 5 * ζ ^ 4) *
          (5 + 6 * ζ ^ 2 + 3 * ζ ^ 4 + 6 * ζ ^ 1 + 5 * ζ ^ 3) *
          (5 + 6 * ζ ^ 3 + 3 * ζ ^ 1 + 6 * ζ ^ 4 + 5 * ζ ^ 2) *
          (5 + 6 * ζ ^ 4 + 3 * ζ ^ 3 + 6 * ζ ^ 2 + 5 * ζ ^ 1)
        = (25 : K) + (540 * ζ ^ 12 + 1818 * ζ ^ 11 + 3708 * ζ ^ 10 + 6321 * ζ ^ 9 +
            9411 * ζ ^ 8 + 11376 * ζ ^ 7 + 11938 * ζ ^ 6 + 11373 * ζ ^ 5 + 9270 * ζ ^ 4 +
            6190 * ζ ^ 3 + 3675 * ζ ^ 2 + 1900 * ζ + 600) *
            (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
      _ = 25 := by rw [hPhi5, mul_zero, add_zero]
  have hN_1 : (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ t : ZMod 5, (lineProjSlope mossinghoffPinnerPrime5ProdVec 1 t : K) * ζ ^ (c * t).val) = 5 := by
    rw [expand_zmod5_norm]
    rcases lineProjSlope_prime5_1 with ⟨e0, e1, e2, e3, e4⟩
    rw [e0, e1, e2, e3, e4]
    push_cast
    calc
      (3 + 7 * ζ ^ 1 + 4 * ζ ^ 2 + 5 * ζ ^ 3 + 6 * ζ ^ 4) *
          (3 + 7 * ζ ^ 2 + 4 * ζ ^ 4 + 5 * ζ ^ 1 + 6 * ζ ^ 3) *
          (3 + 7 * ζ ^ 3 + 4 * ζ ^ 1 + 5 * ζ ^ 4 + 6 * ζ ^ 2) *
          (3 + 7 * ζ ^ 4 + 4 * ζ ^ 3 + 5 * ζ ^ 2 + 6 * ζ ^ 1)
        = (5 : K) + (840 * ζ ^ 12 + 2776 * ζ ^ 11 + 5608 * ζ ^ 10 + 9071 * ζ ^ 9 +
            12041 * ζ ^ 8 + 13190 * ζ ^ 7 + 12336 * ζ ^ 6 + 9881 * ζ ^ 5 + 6570 * ζ ^ 4 +
            3606 * ζ ^ 3 + 1611 * ζ ^ 2 + 518 * ζ + 76) *
            (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
      _ = 5 := by rw [hPhi5, mul_zero, add_zero]
  have hN_2 : (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ t : ZMod 5, (lineProjSlope mossinghoffPinnerPrime5ProdVec 2 t : K) * ζ ^ (c * t).val) = 5 := by
    rw [expand_zmod5_norm]
    rcases lineProjSlope_prime5_2 with ⟨e0, e1, e2, e3, e4⟩
    rw [e0, e1, e2, e3, e4]
    push_cast
    calc
      (4 + 3 * ζ ^ 1 + 5 * ζ ^ 2 + 7 * ζ ^ 3 + 6 * ζ ^ 4) *
          (4 + 3 * ζ ^ 2 + 5 * ζ ^ 4 + 7 * ζ ^ 1 + 6 * ζ ^ 3) *
          (4 + 3 * ζ ^ 3 + 5 * ζ ^ 1 + 7 * ζ ^ 4 + 6 * ζ ^ 2) *
          (4 + 3 * ζ ^ 4 + 5 * ζ ^ 3 + 7 * ζ ^ 2 + 6 * ζ ^ 1)
        = (5 : K) + (630 * ζ ^ 12 + 2181 * ζ ^ 11 + 4558 * ζ ^ 10 + 7701 * ζ ^ 9 +
            10716 * ζ ^ 8 + 12405 * ζ ^ 7 + 12351 * ζ ^ 6 + 10876 * ζ ^ 5 + 7910 * ζ ^ 4 +
            4876 * ζ ^ 3 + 2576 * ζ ^ 2 + 1093 * ζ + 251) *
            (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
      _ = 5 := by rw [hPhi5, mul_zero, add_zero]
  have hN_3 : (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ t : ZMod 5, (lineProjSlope mossinghoffPinnerPrime5ProdVec 3 t : K) * ζ ^ (c * t).val) = 5 := by
    rw [expand_zmod5_norm]
    rcases lineProjSlope_prime5_3 with ⟨e0, e1, e2, e3, e4⟩
    rw [e0, e1, e2, e3, e4]
    push_cast
    calc
      (4 + 6 * ζ ^ 1 + 4 * ζ ^ 2 + 6 * ζ ^ 3 + 5 * ζ ^ 4) *
          (4 + 6 * ζ ^ 2 + 4 * ζ ^ 4 + 6 * ζ ^ 1 + 5 * ζ ^ 3) *
          (4 + 6 * ζ ^ 3 + 4 * ζ ^ 1 + 6 * ζ ^ 4 + 5 * ζ ^ 2) *
          (4 + 6 * ζ ^ 4 + 4 * ζ ^ 3 + 6 * ζ ^ 2 + 5 * ζ ^ 1)
        = (5 : K) + (720 * ζ ^ 12 + 2244 * ζ ^ 11 + 4512 * ζ ^ 10 + 7654 * ζ ^ 9 +
            10716 * ζ ^ 8 + 12294 * ζ ^ 7 + 12305 * ζ ^ 6 + 10799 * ζ ^ 5 + 7984 * ζ ^ 4 +
            4928 * ζ ^ 3 + 2624 * ζ ^ 2 + 1093 * ζ + 251) *
            (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
      _ = 5 := by rw [hPhi5, mul_zero, add_zero]
  have hN_4 : (∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ t : ZMod 5, (lineProjSlope mossinghoffPinnerPrime5ProdVec 4 t : K) * ζ ^ (c * t).val) = 5 := by
    rw [expand_zmod5_norm]
    rcases lineProjSlope_prime5_4 with ⟨e0, e1, e2, e3, e4⟩
    rw [e0, e1, e2, e3, e4]
    push_cast
    calc
      (3 + 7 * ζ ^ 1 + 8 * ζ ^ 2 + 5 * ζ ^ 3 + 2 * ζ ^ 4) *
          (3 + 7 * ζ ^ 2 + 8 * ζ ^ 4 + 5 * ζ ^ 1 + 2 * ζ ^ 3) *
          (3 + 7 * ζ ^ 3 + 8 * ζ ^ 1 + 5 * ζ ^ 4 + 2 * ζ ^ 2) *
          (3 + 7 * ζ ^ 4 + 8 * ζ ^ 3 + 5 * ζ ^ 2 + 2 * ζ ^ 1)
        = (5 : K) + (560 * ζ ^ 12 + 2404 * ζ ^ 11 + 5552 * ζ ^ 10 + 9463 * ζ ^ 9 +
            12301 * ζ ^ 8 + 13546 * ζ ^ 7 + 12712 * ζ ^ 6 + 9881 * ζ ^ 5 + 6182 * ζ ^ 4 +
            3390 * ζ ^ 3 + 1539 * ζ ^ 2 + 518 * ζ + 76) *
            (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
      _ = 5 := by rw [hPhi5, mul_zero, add_zero]
  have hslopes : (∏ b : ZMod 5, ∏ c ∈ Finset.univ.erase (0 : ZMod 5),
      ∑ t : ZMod 5, (lineProjSlope mossinghoffPinnerPrime5ProdVec b t : K) * ζ ^ (c * t).val) =
        (25 : K) * 5 * 5 * 5 * 5 := by
    let g : ZMod 5 → K := fun b =>
      ∏ c ∈ Finset.univ.erase (0 : ZMod 5),
        ∑ t : ZMod 5, (lineProjSlope mossinghoffPinnerPrime5ProdVec b t : K) * ζ ^ (c * t).val
    change (∏ b ∈ (Finset.univ : Finset (ZMod 5)), g b) = (25 : K) * 5 * 5 * 5 * 5
    have h0_r : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
    have h1_r : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
    have h2_r : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
    have h3_r : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
    rw [zmod5_univ_eq, Finset.prod_insert h0_r, Finset.prod_insert h1_r,
      Finset.prod_insert h2_r, Finset.prod_insert h3_r, Finset.prod_singleton]
    dsimp only [g]
    rw [hN_0, hN_1, hN_2, hN_3, hN_4]
    ring
  rw [hN_inf, hslopes] at hdet_K
  have hcast : ((groupDet mossinghoffPinnerPrime5ProdVec : ℤ) : K) = (((5 : ℤ) ^ 9 : ℤ) : K) := by
    rw [hdet_K]
    norm_num
  exact Int.cast_injective hcast

/-- Additive equivalence `ElemAbelianGroup p 2 ≃+ ZMod p × ZMod p`. -/
def elemAbelianRank2AddEquiv (p : ℕ) : ElemAbelianGroup p 2 ≃+ ZMod p × ZMod p where
  toFun f := (f 0, f 1)
  invFun u := ![u.1, u.2]
  left_inv f := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Augmentation-Matched `C_5 × C_5` Witness Theorem**:
There exists `v₅ : ElemAbelianGroup 5 2 → ℤ` with `∑ x, v₅ x = |C_5^2| = 25` and
`groupDet v₅ = 5^9`. -/
theorem exists_rank2_augmentation_matched_witness_five :
    ∃ v₅ : ElemAbelianGroup 5 2 → ℤ,
      (∑ x : ElemAbelianGroup 5 2, v₅ x = (Fintype.card (ElemAbelianGroup 5 2) : ℤ)) ∧
      groupDet v₅ = (5 : ℤ) ^ 9 := by
  let e := elemAbelianRank2AddEquiv 5
  refine ⟨mossinghoffPinnerPrime5ProdVec ∘ e, ?_, ?_⟩
  · have hsum : ∑ x : ElemAbelianGroup 5 2, (mossinghoffPinnerPrime5ProdVec ∘ e) x =
        ∑ u : ZMod 5 × ZMod 5, mossinghoffPinnerPrime5ProdVec u :=
      Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
    rw [hsum, sum_mossinghoffPinnerPrime5ProdVec, Fintype.card_congr e.toEquiv,
      Fintype.card_prod, ZMod.card]
    norm_num
  · rw [groupDet_comp_addEquiv e, groupDet_mossinghoffPinnerPrime5ProdVec]

end TruthMines.VandiverBernoulliGroupDeterminants

module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Data.ZMod.Basic
public import TruthMines.CohenLenstraImaginaryQuadratic.EulerProduct
public import TruthMines.CohenLenstraImaginaryQuadratic.PSylowSurjections

/-!
# `q`-Bonferroni inclusion–exclusion and Euler series on elementary abelian `p`-groups

For a prime `p` and `V_m = ElemAbelian p m = (Fin m → Multiplicative (ZMod p))`, this module proves:

1. Product formula for surjections onto `V_m`:
   `surjCount K (ElemAbelian p m) = ∏ j ∈ range m, (Nat.card (K →* Multiplicative (ZMod p)) - p ^ j)`
   and `Nat.card (V_m ≃* V_m) = ∏ j ∈ range m, (p ^ m - p ^ j)`.
2. For every finite commutative `p`-group `K`, `Nat.card (K →* Multiplicative (ZMod p)) = p ^ n`
   with `n = 0 ↔ Subsingleton K`.
3. Exact `q`-Bonferroni telescoping identity and pointwise alternating bounds for every finite
   commutative `p`-group `K`.
4. Cauchy's `q`-binomial product formula and exponential convergence
   `∑_{m < R} (-1)^m p^{triExp m} / |Aut(V_m)| → cohenLenstraEulerFactor p` as `R → ∞`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Finset Filter Topology

/-- Elementary abelian `p`-group `(ℤ/pℤ)^m` written multiplicatively. -/
abbrev ElemAbelian (p m : ℕ) : Type :=
  Fin m → Multiplicative (ZMod p)

/-- Every elementary abelian `p`-group is a `p`-group. -/
theorem elemAbelian_isPGroup {p : ℕ} (m : ℕ) : IsPGroup p (ElemAbelian p m) := fun v =>
  ⟨1, by
    ext i
    rw [pow_one]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd (v i)) = 1
    simp⟩

/-- Decomposition `V_{m+1} ≃* V_m × C_p` by splitting off the last coordinate. -/
def elemAbelianSuccEquiv (p m : ℕ) :
    ElemAbelian p (m + 1) ≃* ElemAbelian p m × Multiplicative (ZMod p) where
  toFun v := (Fin.init v, v (Fin.last m))
  invFun w := Fin.snoc w.1 w.2
  left_inv v := Fin.snoc_init_self v
  right_inv w :=
    Prod.ext
      (@Fin.init_snoc m (fun _ : Fin (m + 1) => Multiplicative (ZMod p)) w.2 w.1)
      (@Fin.snoc_last m (fun _ : Fin (m + 1) => Multiplicative (ZMod p)) w.2 w.1)
  map_mul' _ _ := rfl

/-- Basis vector `e_i ∈ ElemAbelian p m` with `1` in coordinate `i` and `0` elsewhere. -/
def elemBasis (p m : ℕ) (i : Fin m) : ElemAbelian p m :=
  fun j => if j = i then Multiplicative.ofAdd (1 : ZMod p) else 1

/-- Homomorphisms `(Fin m → C_p) →* C_p` correspond bijectively to `Fin m → ZMod p`, hence have
cardinality `p ^ m`. -/
theorem card_hom_elemAbelian_zmod {p : ℕ} [NeZero p] (m : ℕ) :
    Nat.card (ElemAbelian p m →* Multiplicative (ZMod p)) = p ^ m := by
  let e : (ElemAbelian p m →* Multiplicative (ZMod p)) ≃ (Fin m → ZMod p) :=
    { toFun := fun g i => Multiplicative.toAdd (g (elemBasis p m i))
      invFun := fun c =>
        { toFun := fun v =>
            Multiplicative.ofAdd (∑ i : Fin m, c i * Multiplicative.toAdd (v i))
          map_one' := by simp
          map_mul' := fun u v => by
            change Multiplicative.ofAdd
              (∑ i : Fin m, c i * (Multiplicative.toAdd (u i) + Multiplicative.toAdd (v i))) =
              Multiplicative.ofAdd
                ((∑ i : Fin m, c i * Multiplicative.toAdd (u i)) +
                  (∑ i : Fin m, c i * Multiplicative.toAdd (v i)))
            congr 1
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => mul_add (c i) _ _ }
      left_inv := fun g => by
        apply MonoidHom.ext
        intro v
        have hv : v = ∏ i : Fin m, (elemBasis p m i) ^ (Multiplicative.toAdd (v i)).val := by
          funext j
          rw [Finset.prod_apply, Finset.prod_eq_single j]
          · simp only [Pi.pow_apply, elemBasis, ↓reduceIte]
            symm
            change Multiplicative.ofAdd ((Multiplicative.toAdd (v j)).val • (1 : ZMod p)) = v j
            simp
          · intro i _ hij
            simp [elemBasis, hij.symm]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        conv_rhs => rw [hv]
        rw [map_prod]
        have hprod : ∏ x : Fin m, g (elemBasis p m x ^ (Multiplicative.toAdd (v x)).val) =
            Multiplicative.ofAdd (∑ x : Fin m,
              (Multiplicative.toAdd (v x)).val • Multiplicative.toAdd (g (elemBasis p m x))) := by
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => rfl
          | insert a s has ih =>
            rw [Finset.prod_insert has, Finset.sum_insert has, map_pow, ih]
            rfl
        rw [hprod]
        change Multiplicative.ofAdd (∑ i : Fin m,
          Multiplicative.toAdd (g (elemBasis p m i)) * Multiplicative.toAdd (v i)) = _
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
      right_inv := fun c => by
        funext i
        change (∑ j : Fin m, c j * Multiplicative.toAdd (elemBasis p m i j)) = c i
        rw [Finset.sum_eq_single i]
        · simp [elemBasis]
        · intro j _ hji
          simp [elemBasis, hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Any nonzero element of `ZMod p` (`p` prime) generates all of `ZMod p` under integer multiples,
so any homomorphism `L →* Multiplicative (ZMod p)` that is not identically `1` is surjective. -/
theorem surjective_of_ne_one_zmod {p : ℕ} [Fact p.Prime] {L : Type*} [Group L]
    (φ : L →* Multiplicative (ZMod p)) (hφ : ∃ x : L, φ x ≠ 1) :
    Function.Surjective φ := by
  obtain ⟨x, hx⟩ := hφ
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let a : ZMod p := Multiplicative.toAdd (φ x)
  have ha : a ≠ 0 := fun h0 => hx (by
    change Multiplicative.ofAdd a = 1
    rw [h0]; rfl)
  intro y
  let b : ZMod p := Multiplicative.toAdd y
  let c : ZMod p := b * a⁻¹
  refine ⟨x ^ c.val, ?_⟩
  rw [map_pow]
  change Multiplicative.ofAdd (c.val • a) = Multiplicative.ofAdd b
  congr 1
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  dsimp [c]
  exact inv_mul_cancel_right₀ ha b

/-- Characterization of surjectivity onto `V_m × C_p`: `(f₀.prod f₁)` is surjective if and only if
`f₀` is surjective and `f₁` does not vanish identically on `ker f₀`. -/
theorem prod_surjective_iff_ker_nontrivial {p : ℕ} [Fact p.Prime] {K V : Type*}
    [Group K] [Group V] (f₀ : K →* V) (f₁ : K →* Multiplicative (ZMod p)) :
    Function.Surjective (f₀.prod f₁) ↔
      Function.Surjective f₀ ∧ ¬ (∀ x : K, f₀ x = 1 → f₁ x = 1) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constructor
  · intro hsurj
    refine ⟨fun v => let ⟨x, hx⟩ := hsurj (v, 1); ⟨x, congrArg Prod.fst hx⟩, ?_⟩
    intro hker
    obtain ⟨x, hx⟩ := hsurj (1, Multiplicative.ofAdd (1 : ZMod p))
    have hx0 : f₀ x = 1 := congrArg Prod.fst hx
    have hx1 : f₁ x = Multiplicative.ofAdd (1 : ZMod p) := congrArg Prod.snd hx
    have h1 : Multiplicative.ofAdd (1 : ZMod p) = 1 := hx1.symm.trans (hker x hx0)
    have h01 : (1 : ZMod p) = 0 := Multiplicative.toAdd.injective h1
    have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    exact one_ne_zero h01
  · rintro ⟨hf0, hnot⟩
    have hex : ∃ k₀ : K, f₀ k₀ = 1 ∧ f₁ k₀ ≠ 1 := by
      by_contra hnone
      apply hnot
      intro x hx0
      by_contra hx1
      exact hnone ⟨x, hx0, hx1⟩
    obtain ⟨k₀, hk0, hk1⟩ := hex
    have hker_surj : Function.Surjective (f₁.comp f₀.ker.subtype) :=
      surjective_of_ne_one_zmod (f₁.comp f₀.ker.subtype) ⟨⟨k₀, hk0⟩, hk1⟩
    rintro ⟨v, c⟩
    obtain ⟨x, rfl⟩ := hf0 v
    obtain ⟨k, hk⟩ := hker_surj (c * (f₁ x)⁻¹)
    refine ⟨k.1 * x, Prod.ext ?_ ?_⟩
    · change f₀ (k.1 * x) = f₀ x
      rw [map_mul, k.2, one_mul]
    · change f₁ (k.1 * x) = c
      rw [map_mul]
      change (f₁.comp f₀.ker.subtype) k * f₁ x = c
      rw [hk, inv_mul_cancel_right]

/-- One-step product recurrence for surjections onto `ElemAbelian p (m + 1)`. -/
theorem surjCount_elemAbelian_succ {p : ℕ} [Fact p.Prime]
    (K : Type*) [Group K] [Finite K] (m : ℕ) :
    surjCount K (ElemAbelian p (m + 1)) =
      surjCount K (ElemAbelian p m) *
        (Nat.card (K →* Multiplicative (ZMod p)) - p ^ m) := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : Fintype K := Fintype.ofFinite K
  let V := ElemAbelian p m
  let Cp := Multiplicative (ZMod p)
  have _ : Finite (K →* V) := Finite.of_injective (⇑·) DFunLike.coe_injective
  have _ : Finite (K →* Cp) := Finite.of_injective (⇑·) DFunLike.coe_injective
  have _ : Finite (K →* V × Cp) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let _ : Fintype (K →* V) := Fintype.ofFinite (K →* V)
  let _ : Fintype (K →* Cp) := Fintype.ofFinite (K →* Cp)
  let _ : Fintype (K →* V × Cp) := Fintype.ofFinite (K →* V × Cp)
  rw [surjCount_congr (MulEquiv.refl K) (elemAbelianSuccEquiv p m)]
  let pairEquiv : {f : K →* V × Cp // Function.Surjective f} ≃
      Σ f₀ : {g : K →* V // Function.Surjective g},
        {f₁ : K →* Cp // ¬ (∀ x : K, f₀.1 x = 1 → f₁ x = 1)} :=
    { toFun := fun ⟨f, hf⟩ =>
        let f₀ := (MonoidHom.fst V Cp).comp f
        let f₁ := (MonoidHom.snd V Cp).comp f
        have hprod : f₀.prod f₁ = f := by apply MonoidHom.ext; intro x; ext <;> rfl
        have hiff := (prod_surjective_iff_ker_nontrivial f₀ f₁).mp (hprod.symm ▸ hf)
        ⟨⟨f₀, hiff.1⟩, ⟨f₁, hiff.2⟩⟩
      invFun := fun ⟨⟨f₀, hf₀⟩, ⟨f₁, hf₁⟩⟩ =>
        ⟨f₀.prod f₁, (prod_surjective_iff_ker_nontrivial f₀ f₁).mpr ⟨hf₀, hf₁⟩⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (MonoidHom.ext fun _ => by ext <;> rfl)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  unfold surjCount
  let _ : Fintype {g : K →* V // Function.Surjective g} := Subtype.fintype _
  let _ : ∀ f₀ : {g : K →* V // Function.Surjective g},
      Fintype {f₁ : K →* Cp // ¬ (∀ x : K, f₀.1 x = 1 → f₁ x = 1)} := fun _ => Subtype.fintype _
  rw [Nat.card_congr pairEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  suffices hfiber : ∀ f₀ : {g : K →* V // Function.Surjective g},
      Fintype.card {f₁ : K →* Cp // ¬ (∀ x : K, f₀.1 x = 1 → f₁ x = 1)} =
        Nat.card (K →* Cp) - p ^ m by
    rw [Finset.sum_congr rfl fun f₀ _ => hfiber f₀, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card]
  intro ⟨f₀, hf₀⟩
  let _ : Fintype {f₁ : K →* Cp // ∀ x : K, f₀ x = 1 → f₁ x = 1} := Subtype.fintype _
  have hcompl : Fintype.card {f₁ : K →* Cp // ¬ (∀ x : K, f₀ x = 1 → f₁ x = 1)} =
      Fintype.card (K →* Cp) - Fintype.card {f₁ : K →* Cp // ∀ x : K, f₀ x = 1 → f₁ x = 1} :=
    Fintype.card_subtype_compl _
  rw [hcompl, ← Nat.card_eq_fintype_card (α := K →* Cp)]
  have hker_eq : Fintype.card {f₁ : K →* Cp // ∀ x : K, f₀ x = 1 → f₁ x = 1} = p ^ m := by
    rw [← Nat.card_eq_fintype_card, ← card_hom_elemAbelian_zmod (p := p) m]
    let eKer := QuotientGroup.quotientKerEquivOfSurjective f₀ hf₀
    refine Nat.card_congr
      { toFun := fun ⟨f₁, hf₁⟩ =>
          have hle : f₀.ker ≤ f₁.ker := fun x hx => hf₁ x hx
          (QuotientGroup.lift f₀.ker f₁ hle).comp eKer.symm.toMonoidHom
        invFun := fun g => ⟨g.comp f₀, fun x hx => by change g (f₀ x) = 1; rw [hx, map_one]⟩
        left_inv := fun ⟨f₁, hf₁⟩ => by
          apply Subtype.ext
          apply MonoidHom.ext
          intro x
          have hle : f₀.ker ≤ f₁.ker := fun y hy => hf₁ y hy
          change QuotientGroup.lift f₀.ker f₁ hle (eKer.symm (f₀ x)) = f₁ x
          have he : eKer.symm (f₀ x) = QuotientGroup.mk (s := f₀.ker) x :=
            eKer.injective (by rw [eKer.apply_symm_apply]; rfl)
          rw [he]
          rfl
        right_inv := fun g => by
          apply MonoidHom.ext
          intro v
          obtain ⟨x, rfl⟩ := hf₀ v
          have hle : f₀.ker ≤ (g.comp f₀).ker := fun y hy => by
            change g (f₀ y) = 1; rw [hy, map_one]
          change QuotientGroup.lift f₀.ker (g.comp f₀) hle (eKer.symm (f₀ x)) = g (f₀ x)
          have he : eKer.symm (f₀ x) = QuotientGroup.mk (s := f₀.ker) x :=
            eKer.injective (by rw [eKer.apply_symm_apply]; rfl)
          rw [he]
          rfl }
  rw [hker_eq]

/-- Closed product formula for `surjCount K (ElemAbelian p m)`. -/
theorem surjCount_elemAbelian_eq_prod {p : ℕ} [Fact p.Prime]
    (K : Type*) [Group K] [Finite K] (m : ℕ) :
    surjCount K (ElemAbelian p m) =
      ∏ j ∈ Finset.range m, (Nat.card (K →* Multiplicative (ZMod p)) - p ^ j) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have h1 : ∀ f : K →* ElemAbelian p 0, f = 1 := fun f =>
      MonoidHom.ext fun _ => funext fun i => Fin.elim0 i
    let _ : Unique {f : K →* ElemAbelian p 0 // Function.Surjective f} :=
      { default := ⟨1, fun v => ⟨1, Subsingleton.elim _ _⟩⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (h1 f) }
    unfold surjCount
    exact Nat.card_unique
  | succ m ih =>
    rw [surjCount_elemAbelian_succ, ih, Finset.prod_range_succ]

/-- Automorphism group order `|GL_m(𝔽_p)| = ∏_{j < m} (p^m - p^j) > 0`. -/
theorem card_aut_elemAbelian {p : ℕ} [Fact p.Prime] (m : ℕ) :
    Nat.card (ElemAbelian p m ≃* ElemAbelian p m) =
      ∏ j ∈ Finset.range m, (p ^ m - p ^ j) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← surjCount_self_eq_aut_card, surjCount_elemAbelian_eq_prod, card_hom_elemAbelian_zmod]

/-- Pointwise equivalence `(K →* Multiplicative (ZMod p)) ≃ (Additive K →+ ZMod p)`. -/
def homZModEquivAddHom (p : ℕ) (K : Type*) [Group K] :
    (K →* Multiplicative (ZMod p)) ≃ (Additive K →+ ZMod p) where
  toFun f :=
    { toFun := fun a => Multiplicative.toAdd (f (Additive.toMul a))
      map_zero' := by change Multiplicative.toAdd (f 1) = 0; simp
      map_add' := fun a b => by
        change Multiplicative.toAdd (f (Additive.toMul a * Additive.toMul b)) = _
        rw [map_mul]; rfl }
  invFun g :=
    { toFun := fun x => Multiplicative.ofAdd (g (Additive.ofMul x))
      map_one' := by change Multiplicative.ofAdd (g 0) = 1; simp
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (g (Additive.ofMul x + Additive.ofMul y)) = _
        rw [map_add]; rfl }
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := AddMonoidHom.ext fun _ => rfl

/-- For every finite commutative `p`-group `K`, `Nat.card (K →* Multiplicative (ZMod p)) = p ^ n`
for some `n : ℕ` with `n = 0 ↔ Subsingleton K`. -/
theorem exists_card_hom_zmod_eq_pow {p : ℕ} [Fact p.Prime]
    (K : Type*) [CommGroup K] [Finite K] (hK : IsPGroup p K) :
    ∃ n : ℕ, Nat.card (K →* Multiplicative (ZMod p)) = p ^ n ∧
      (n = 0 ↔ Subsingleton K) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Finite (Additive K) := ‹Finite K›
  have _ : Finite (Additive K →+ ZMod p) :=
    Finite.of_injective (⇑·) DFunLike.coe_injective
  have _ : Finite (Multiplicative (Additive K →+ ZMod p)) := ‹Finite (Additive K →+ ZMod p)›
  have hP_hom : IsPGroup p (Multiplicative (Additive K →+ ZMod p)) := fun g =>
    ⟨1, by
      rw [pow_one]
      change Multiplicative.ofAdd (p • Multiplicative.toAdd g) = 1
      have h0 : p • Multiplicative.toAdd g = 0 := AddMonoidHom.ext fun _ => by simp
      rw [h0]; rfl⟩
  obtain ⟨n, hn_card⟩ := (IsPGroup.iff_card (G := Multiplicative (Additive K →+ ZMod p))).mp hP_hom
  have hcard_eq : Nat.card (K →* Multiplicative (ZMod p)) = p ^ n := by
    rw [Nat.card_congr (homZModEquivAddHom p K)]
    exact hn_card
  refine ⟨n, hcard_eq, ?_⟩
  constructor
  · intro hn0
    rw [hn0, pow_zero] at hcard_eq
    by_contra hnot_sub
    rw [not_subsingleton_iff_nontrivial] at hnot_sub
    obtain ⟨r, hr_card⟩ := (IsPGroup.iff_card (G := K)).mp hK
    have hr_pos : 0 < r := by
      have hgt1 : 1 < Nat.card K := (Finite.one_lt_card_iff_nontrivial (α := K)).mpr hnot_sub
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · rw [pow_zero] at hr_card; omega
      · exact hpos
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hdvd : p ^ r' ∣ Nat.card K := by
      rw [hr_card, pow_succ]
      exact dvd_mul_right (p ^ r') p
    obtain ⟨L, hL_card⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    have hindex : L.index = p := by
      have hmul := L.card_mul_index
      rw [hL_card, hr_card, pow_succ] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r') hmul
    have hcard_Q : Nat.card (K ⧸ L) = p := L.index_eq_card.symm.trans hindex
    have hQ_gt1 : 1 < Nat.card (K ⧸ L) := hcard_Q.symm ▸ hp.one_lt
    have _ : Nontrivial (K ⧸ L) := (Finite.one_lt_card_iff_nontrivial).mp hQ_gt1
    obtain ⟨q₀, hq₀⟩ := exists_ne (1 : K ⧸ L)
    let _ : Fintype (K ⧸ L) := Fintype.ofFinite (K ⧸ L)
    have hcard_Q' : Fintype.card (K ⧸ L) = p := Nat.card_eq_fintype_card.symm.trans hcard_Q
    have hord_dvd : orderOf q₀ ∣ p := hcard_Q' ▸ orderOf_dvd_card (x := q₀)
    have hord : orderOf q₀ = p :=
      ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr hq₀)).mp hord_dvd).symm
    have hgen : ∀ q : K ⧸ L, ∃ j : ℕ, j < p ∧ q₀ ^ j = q := by
      let f : Fin p → K ⧸ L := fun j => q₀ ^ (j : ℕ)
      have hinj : Function.Injective f := by
        intro i j hij
        ext
        exact pow_injOn_Iio_orderOf (hord.symm ▸ i.2) (hord.symm ▸ j.2) hij
      have hsurj : Function.Surjective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by rw [Fintype.card_fin, hcard_Q']⟩ |>.2
      intro q
      obtain ⟨j, hj⟩ := hsurj q
      exact ⟨j.1, j.2, hj⟩
    let ψQ : (K ⧸ L) →* Multiplicative (ZMod p) :=
      { toFun := fun q => Multiplicative.ofAdd ((Classical.choose (hgen q) : ℕ) : ZMod p)
        map_one' := by
          obtain ⟨hlt, hj⟩ := Classical.choose_spec (hgen 1)
          have hd_ord : orderOf q₀ ∣ Classical.choose (hgen 1) := orderOf_dvd_of_pow_eq_one hj
          have hd : p ∣ Classical.choose (hgen 1) := hord ▸ hd_ord
          have h0 : Classical.choose (hgen 1) = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
          change Multiplicative.ofAdd ((Classical.choose (hgen 1) : ℕ) : ZMod p) = 1
          rw [h0]
          simp
        map_mul' := fun q₁ q₂ => by
          let j₁ := Classical.choose (hgen q₁)
          let j₂ := Classical.choose (hgen q₂)
          let j₃ := Classical.choose (hgen (q₁ * q₂))
          have h1 : q₀ ^ j₁ = q₁ := (Classical.choose_spec (hgen q₁)).2
          have h2 : q₀ ^ j₂ = q₂ := (Classical.choose_spec (hgen q₂)).2
          have h3 : q₀ ^ j₃ = q₁ * q₂ := (Classical.choose_spec (hgen (q₁ * q₂))).2
          have hpow : q₀ ^ (j₁ + j₂) = q₀ ^ j₃ := by rw [pow_add, h1, h2, h3]
          have hmod_ord : (j₁ + j₂) ≡ j₃ [MOD orderOf q₀] := pow_eq_pow_iff_modEq.mp hpow
          have hmod : (j₁ + j₂) ≡ j₃ [MOD p] := hord ▸ hmod_ord
          have hz : (((j₁ + j₂ : ℕ) : ZMod p)) = (j₃ : ZMod p) :=
            (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
          change Multiplicative.ofAdd (j₃ : ZMod p) =
            Multiplicative.ofAdd ((j₁ : ZMod p) + (j₂ : ZMod p))
          rw [← Nat.cast_add, hz] }
    let φ : K →* Multiplicative (ZMod p) := ψQ.comp (QuotientGroup.mk' L)
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q₀
    have hφ_ne : φ ≠ 1 := by
      intro h1
      have hval : φ x₀ = 1 := congrArg (fun f : K →* Multiplicative (ZMod p) => f x₀) h1
      change ψQ (QuotientGroup.mk x₀) = 1 at hval
      let j₀ := Classical.choose (hgen (QuotientGroup.mk x₀))
      obtain ⟨hlt₀, hj₀⟩ := Classical.choose_spec (hgen (QuotientGroup.mk x₀))
      have hz0 : (j₀ : ZMod p) = 0 := Multiplicative.toAdd.injective hval
      have hd : p ∣ j₀ := (ZMod.natCast_eq_zero_iff j₀ p).mp hz0
      have h0 : j₀ = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt₀
      change (QuotientGroup.mk x₀) ^ j₀ = QuotientGroup.mk x₀ at hj₀
      rw [h0, pow_zero] at hj₀
      exact hq₀ hj₀.symm
    have hcard_ge : 2 ≤ Nat.card (K →* Multiplicative (ZMod p)) := by
      have _ : Finite (K →* Multiplicative (ZMod p)) :=
        Finite.of_injective (⇑·) DFunLike.coe_injective
      have _ : Nontrivial (K →* Multiplicative (ZMod p)) := ⟨⟨φ, 1, hφ_ne⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  · intro hsub
    let _ : Unique (K →* Multiplicative (ZMod p)) :=
      { default := 1
        uniq := fun f => MonoidHom.ext fun x => by
          rw [Subsingleton.elim x 1, map_one, MonoidHom.one_apply] }
    have h1 : Nat.card (K →* Multiplicative (ZMod p)) = 1 := Nat.card_unique
    rw [h1] at hcard_eq
    by_contra hn0
    have hgt : 1 < p ^ n := one_lt_pow₀ hp.one_lt hn0
    omega

/-- Triangular exponent `m * (m - 1) / 2` defined recursively so `triExp (m + 1) = triExp m + m`. -/
def triExp : ℕ → ℕ
  | 0 => 0
  | m + 1 => triExp m + m

theorem two_mul_triExp : ∀ m : ℕ, 2 * triExp m = m * (m - 1)
  | 0 => rfl
  | m + 1 => by
    rw [triExp, mul_add, two_mul_triExp m]
    rcases m with _ | k
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring

theorem pred_le_triExp : ∀ m : ℕ, m - 1 ≤ triExp m
  | 0 => le_rfl
  | 1 => le_rfl
  | m + 2 => by
    rw [triExp]
    have h := pred_le_triExp (m + 1)
    omega

/-- Recursive Gaussian `q`-binomial coefficient `[n choose m]_q`. -/
def qBinom (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => q ^ (m + 1) * qBinom q n (m + 1) + qBinom q n m

@[simp]
theorem qBinom_zero_right (q : ℝ) (n : ℕ) : qBinom q n 0 = 1 := by
  cases n <;> rfl

theorem qBinom_nonneg {q : ℝ} (hq : 0 ≤ q) : ∀ n m : ℕ, 0 ≤ qBinom q n m
  | n, 0 => by rw [qBinom_zero_right]; exact zero_le_one
  | 0, _ + 1 => le_rfl
  | n + 1, m + 1 =>
    add_nonneg (mul_nonneg (pow_nonneg hq _) (qBinom_nonneg hq n (m + 1))) (qBinom_nonneg hq n m)

theorem qBinom_eq_zero_of_lt (q : ℝ) : ∀ {n m : ℕ}, n < m → qBinom q n m = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, m + 1, h => by
    have hnm : n < m := Nat.lt_of_succ_lt_succ h
    simp [qBinom, qBinom_eq_zero_of_lt q (Nat.lt_succ_of_lt hnm), qBinom_eq_zero_of_lt q hnm]

private theorem prod_q_shift (q : ℝ) (n m : ℕ) :
    ∏ j ∈ Finset.range (m + 1), (q ^ (n + 1) - q ^ j) =
      (q ^ (n + 1) - 1) * q ^ m * ∏ j ∈ Finset.range m, (q ^ n - q ^ j) := by
  rw [Finset.prod_range_succ']
  have hpull : ∏ k ∈ Finset.range m, (q ^ (n + 1) - q ^ (k + 1)) =
      q ^ m * ∏ k ∈ Finset.range m, (q ^ n - q ^ k) := by
    have hcongr : ∏ k ∈ Finset.range m, (q ^ (n + 1) - q ^ (k + 1)) =
        ∏ k ∈ Finset.range m, (q * (q ^ n - q ^ k)) :=
      Finset.prod_congr rfl fun k _ => by rw [pow_succ', pow_succ']; ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hpull, pow_zero]
  ring

/-- Polynomial product identity `qBinom q n m * ∏_{j < m} (q^m - q^j) = ∏_{j < m} (q^n - q^j)`. -/
theorem qBinom_mul_prod_eq (q : ℝ) : ∀ n m : ℕ,
    qBinom q n m * ∏ j ∈ Finset.range m, (q ^ m - q ^ j) =
      ∏ j ∈ Finset.range m, (q ^ n - q ^ j)
  | n, 0 => by simp
  | 0, m + 1 => by
    simp only [qBinom, zero_mul]
    rw [Finset.prod_range_succ']
    simp
  | n + 1, m + 1 => by
    rw [qBinom, add_mul, mul_assoc]
    have h1 := qBinom_mul_prod_eq q n (m + 1)
    have h2 := qBinom_mul_prod_eq q n m
    rw [h1, prod_q_shift q m m]
    have h3 : qBinom q n m * ((q ^ (m + 1) - 1) * q ^ m * ∏ j ∈ Finset.range m, (q ^ m - q ^ j)) =
        (q ^ (m + 1) - 1) * q ^ m * (qBinom q n m * ∏ j ∈ Finset.range m, (q ^ m - q ^ j)) := by
      ring
    rw [h3, h2, Finset.prod_range_succ (fun j => q ^ n - q ^ j) m, prod_q_shift q n m]
    ring

theorem prod_q_aut_pos {q : ℝ} (hq : 1 < q) (m : ℕ) :
    0 < ∏ j ∈ Finset.range m, (q ^ m - q ^ j) := by
  refine Finset.prod_pos fun j hj => sub_pos.mpr ?_
  exact pow_lt_pow_right₀ hq (Finset.mem_range.mp hj)

/-- Companion `q`-Pascal identity `qBinom q (n + 1) (m + 1) = qBinom q n (m + 1) + q^(n - m) * qBinom q n m`
for `m ≤ n` and `q > 1`. -/
theorem qBinom_pascal_alt {q : ℝ} (hq : 1 < q) {n m : ℕ} (hmn : m ≤ n) :
    qBinom q (n + 1) (m + 1) = qBinom q n (m + 1) + q ^ (n - m) * qBinom q n m := by
  have hpos := prod_q_aut_pos hq (m + 1)
  apply mul_right_cancel₀ hpos.ne'
  rw [qBinom_mul_prod_eq, add_mul, qBinom_mul_prod_eq, prod_q_shift q m m]
  have hrew : q ^ (n - m) * qBinom q n m *
      ((q ^ (m + 1) - 1) * q ^ m * ∏ j ∈ Finset.range m, (q ^ m - q ^ j)) =
      q ^ (n - m) * (q ^ (m + 1) - 1) * q ^ m *
        (qBinom q n m * ∏ j ∈ Finset.range m, (q ^ m - q ^ j)) := by ring
  rw [hrew, qBinom_mul_prod_eq, Finset.prod_range_succ (fun j => q ^ n - q ^ j) m,
    prod_q_shift q n m]
  have hpow : q ^ (n - m) * q ^ m = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
  have hkey : (q ^ n - q ^ m) + q ^ (n - m) * (q ^ (m + 1) - 1) * q ^ m =
      (q ^ (n + 1) - 1) * q ^ m := by
    calc (q ^ n - q ^ m) + q ^ (n - m) * (q ^ (m + 1) - 1) * q ^ m
        = (q ^ n - q ^ m) + (q ^ (n - m) * q ^ m) * (q ^ (m + 1) - 1) := by ring
      _ = (q ^ n - q ^ m) + q ^ n * (q ^ (m + 1) - 1) := by rw [hpow]
      _ = (q ^ (n + 1) - 1) * q ^ m := by rw [pow_succ, pow_succ]; ring
  calc (q ^ (n + 1) - 1) * q ^ m * ∏ j ∈ Finset.range m, (q ^ n - q ^ j)
      = ((q ^ n - q ^ m) + q ^ (n - m) * (q ^ (m + 1) - 1) * q ^ m) *
          ∏ j ∈ Finset.range m, (q ^ n - q ^ j) := by rw [hkey]
    _ = (∏ x ∈ Finset.range m, (q ^ n - q ^ x)) * (q ^ n - q ^ m) +
          q ^ (n - m) * (q ^ (m + 1) - 1) * q ^ m * ∏ j ∈ Finset.range m, (q ^ n - q ^ j) := by
          ring

/-- Exact `q`-Bonferroni telescoping identity for `n + 1 ≥ 1`:
`∑_{m ≤ R} (-1)^m q^{triExp m} [n+1 choose m]_q = (-1)^R q^{triExp (R+1)} [n choose R]_q`. -/
theorem qBonferroni_telescoping (q : ℝ) (n : ℕ) : ∀ R : ℕ,
    ∑ m ∈ Finset.range (R + 1), (-1 : ℝ) ^ m * q ^ triExp m * qBinom q (n + 1) m =
      (-1 : ℝ) ^ R * q ^ triExp (R + 1) * qBinom q n R
  | 0 => by simp [triExp]
  | R + 1 => by
    rw [Finset.sum_range_succ (f := fun m => (-1 : ℝ) ^ m * q ^ triExp m * qBinom q (n + 1) m)
      (R + 1), qBonferroni_telescoping q n R]
    simp only [qBinom, triExp]
    rw [pow_succ (-1 : ℝ) R, pow_add q (triExp R + R) (R + 1)]
    ring

open scoped Classical in
/-- Pointwise `q`-Bonferroni sandwich for every finite commutative `p`-group `K`:
odd partial sums `R = 2 * k + 1` minorize `if Subsingleton K then 1 else 0`, and even partial sums
`R = 2 * k` majorize it. -/
theorem qBonferroni_group_sandwich {p : ℕ} [Fact p.Prime]
    (K : Type*) [CommGroup K] [Finite K] (hK : IsPGroup p K) (k : ℕ) :
    let term := fun m : ℕ =>
      (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m *
        ((surjCount K (ElemAbelian p m) : ℝ) /
          (Nat.card (ElemAbelian p m ≃* ElemAbelian p m) : ℝ))
    let ind : ℝ := if Subsingleton K then 1 else 0
    ∑ m ∈ Finset.range (2 * k + 2), term m ≤ ind ∧
      ind ≤ ∑ m ∈ Finset.range (2 * k + 1), term m := by
  intro term ind
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  obtain ⟨n, hn_card, hn_sub⟩ := exists_card_hom_zmod_eq_pow K hK
  have hterm_eq : ∀ m : ℕ,
      term m = (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m * qBinom (p : ℝ) n m := by
    intro m
    dsimp [term]
    congr 1
    rw [surjCount_elemAbelian_eq_prod, card_aut_elemAbelian, hn_card]
    have hpos := prod_q_aut_pos hp1 m
    have hcast_aut : ((∏ j ∈ Finset.range m, (p ^ m - p ^ j) : ℕ) : ℝ) =
        ∏ j ∈ Finset.range m, ((p : ℝ) ^ m - (p : ℝ) ^ j) := by
      push_cast
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos (Finset.mem_range.mp hj).le)]
      push_cast; rfl
    rw [hcast_aut, div_eq_iff hpos.ne', qBinom_mul_prod_eq]
    by_cases hmn : m ≤ n
    · push_cast
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjn : j ≤ n := (Finset.mem_range.mp hj).le.trans hmn
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos hjn)]
      push_cast; rfl
    · have hlt : n < m := Nat.lt_of_not_ge hmn
      have hprod_nat_zero : ∏ j ∈ Finset.range m, (p ^ n - p ^ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (Nat.sub_self _)
      have hprod_real_zero : ∏ j ∈ Finset.range m, ((p : ℝ) ^ n - (p : ℝ) ^ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)
      rw [hprod_nat_zero, Nat.cast_zero, hprod_real_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hsub : Subsingleton K := hn_sub.mp rfl
    have hind : ind = 1 := by simp [ind, hsub]
    rw [hind]
    have hsum_one : ∀ R : ℕ, ∑ m ∈ Finset.range (R + 1), term m = 1 := fun R => by
      rw [Finset.sum_congr rfl fun m _ => hterm_eq m, Finset.sum_eq_single 0]
      · simp [triExp]
      · intro m _ hm0
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        simp [qBinom]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos R)) h0
    rw [hsum_one (2 * k + 1), hsum_one (2 * k)]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hnot_sub : ¬ Subsingleton K := fun hs => Nat.succ_ne_zero n' (hn_sub.mpr hs)
    have hind : ind = 0 := by simp [ind, hnot_sub]
    rw [hind]
    have hsum_tele : ∀ R : ℕ,
        ∑ m ∈ Finset.range (R + 1), term m =
          (-1 : ℝ) ^ R * (p : ℝ) ^ triExp (R + 1) * qBinom (p : ℝ) n' R := fun R => by
      rw [Finset.sum_congr rfl fun m _ => hterm_eq m]
      exact qBonferroni_telescoping (p : ℝ) n' R
    rw [hsum_tele (2 * k + 1), hsum_tele (2 * k)]
    have hpos_even : 0 ≤ (p : ℝ) ^ triExp (2 * k + 1) * qBinom (p : ℝ) n' (2 * k) :=
      mul_nonneg (pow_nonneg hp0 _) (qBinom_nonneg hp0 n' (2 * k))
    have hpos_odd : 0 ≤ (p : ℝ) ^ triExp (2 * k + 2) * qBinom (p : ℝ) n' (2 * k + 1) :=
      mul_nonneg (pow_nonneg hp0 _) (qBinom_nonneg hp0 n' (2 * k + 1))
    have heven_sign : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hodd_sign : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [heven_sign, hodd_sign]
    exact ⟨by linarith, by linarith⟩

/-- Cauchy's finite `q`-binomial theorem for `q > 1`:
`∏_{j < N} (1 - z q^j) = ∑_{m < N+1} (-1)^m q^{triExp m} [N choose m]_q z^m`. -/
theorem qBinom_cauchy {q : ℝ} (hq : 1 < q) (z : ℝ) : ∀ N : ℕ,
    ∏ j ∈ Finset.range N, (1 - z * q ^ j) =
      ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * q ^ triExp m * qBinom q N m * z ^ m
  | 0 => by simp [triExp]
  | N + 1 => by
    rw [Finset.prod_range_succ, qBinom_cauchy hq z N]
    have hsplit : (∑ m ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ m * q ^ triExp m * qBinom q N m * z ^ m) * (1 - z * q ^ N) =
        (∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ m * q ^ triExp m * qBinom q N m * z ^ m) -
        ∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ m * q ^ (triExp m + N) * qBinom q N m * z ^ (m + 1) := by
      rw [mul_sub, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_add q (triExp m) N, pow_succ z m]
      ring
    rw [hsplit, Finset.sum_range_succ' (fun m =>
      (-1 : ℝ) ^ m * q ^ triExp m * qBinom q (N + 1) m * z ^ m) (N + 1)]
    have hpascal_sum : ∑ m ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ (m + 1) * q ^ triExp (m + 1) * qBinom q (N + 1) (m + 1) * z ^ (m + 1) =
        (∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ (m + 1) * q ^ triExp (m + 1) * qBinom q N (m + 1) * z ^ (m + 1)) -
        ∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ m * q ^ (triExp m + N) * qBinom q N m * z ^ (m + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [qBinom_pascal_alt hq hmn]
      have hexp : q ^ triExp (m + 1) * q ^ (N - m) = q ^ (triExp m + N) := by
        rw [← pow_add, triExp, Nat.add_assoc, Nat.add_sub_of_le hmn]
      calc (-1 : ℝ) ^ (m + 1) * q ^ triExp (m + 1) *
            (qBinom q N (m + 1) + q ^ (N - m) * qBinom q N m) * z ^ (m + 1)
          = (-1 : ℝ) ^ (m + 1) * q ^ triExp (m + 1) * qBinom q N (m + 1) * z ^ (m + 1) +
            (-1 : ℝ) ^ (m + 1) * (q ^ triExp (m + 1) * q ^ (N - m)) * qBinom q N m * z ^ (m + 1) := by
            ring
        _ = (-1 : ℝ) ^ (m + 1) * q ^ triExp (m + 1) * qBinom q N (m + 1) * z ^ (m + 1) -
            (-1 : ℝ) ^ m * q ^ (triExp m + N) * qBinom q N m * z ^ (m + 1) := by
            rw [hexp, pow_succ (-1 : ℝ) m]; ring
    rw [hpascal_sum]
    have hfirst : (∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ (m + 1) * q ^ triExp (m + 1) * qBinom q N (m + 1) * z ^ (m + 1)) +
        (-1 : ℝ) ^ 0 * q ^ triExp 0 * qBinom q (N + 1) 0 * z ^ 0 =
        ∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ m * q ^ triExp m * qBinom q N m * z ^ m := by
      have h0 : qBinom q (N + 1) 0 = qBinom q N 0 := by simp
      rw [h0, ← Finset.sum_range_succ' (fun m =>
        (-1 : ℝ) ^ m * q ^ triExp m * qBinom q N m * z ^ m) (N + 1),
        Finset.sum_range_succ (fun m =>
        (-1 : ℝ) ^ m * q ^ triExp m * qBinom q N m * z ^ m) (N + 1),
        qBinom_eq_zero_of_lt q (Nat.lt_succ_self N)]
      ring
    linarith

/-- The `m`-th term `(-1)^m p^{triExp m} / |Aut(V_m)|` of the Euler `q`-series. -/
noncomputable def eulerSeriesTerm (p m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m /
    (Nat.card (ElemAbelian p m ≃* ElemAbelian p m) : ℝ)

/-- Rapid decay `|eulerSeriesTerm p m| ≤ ((p : ℝ)⁻¹) ^ (m - 1)` for `p ≥ 2`. -/
theorem abs_eulerSeriesTerm_le {p : ℕ} [Fact p.Prime] (m : ℕ) :
    |eulerSeriesTerm p m| ≤ ((p : ℝ)⁻¹) ^ (m - 1) := by
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rcases m with _ | m
  · unfold eulerSeriesTerm
    rw [card_aut_elemAbelian]
    simp [triExp]
  · unfold eulerSeriesTerm
    rw [card_aut_elemAbelian]
    have hcast_aut : ((∏ j ∈ Finset.range (m + 1), (p ^ (m + 1) - p ^ j) : ℕ) : ℝ) =
        ∏ j ∈ Finset.range (m + 1), ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ j) := by
      push_cast
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos (Finset.mem_range.mp hj).le)]
      push_cast; rfl
    rw [hcast_aut, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hp0 _), abs_of_pos (prod_q_aut_pos hp1 (m + 1))]
    have hden_ge : ((p : ℝ) ^ m) ^ (m + 1) ≤
        ∏ j ∈ Finset.range (m + 1), ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ j) := by
      have haux : ∀ k : ℕ, k ≤ m + 1 →
          ((p : ℝ) ^ m) ^ k ≤ ∏ j ∈ Finset.range k, ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ j) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hkm
          rw [pow_succ, Finset.prod_range_succ]
          have hjm : k ≤ m := Nat.lt_succ_iff.mp hkm
          have hj_pow : (p : ℝ) ^ k ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1.le hjm
          have hstep : (p : ℝ) ^ (m + 1) - (p : ℝ) ^ m = (p : ℝ) ^ m * ((p : ℝ) - 1) := by
            rw [pow_succ]; ring
          have hfac : (p : ℝ) ^ m ≤ (p : ℝ) ^ (m + 1) - (p : ℝ) ^ k := by
            nlinarith [pow_nonneg hp0.le m]
          exact mul_le_mul (ih (Nat.le_of_succ_le hkm)) hfac (pow_nonneg hp0.le m)
            (Finset.prod_nonneg fun j hj => sub_nonneg.mpr
              (pow_le_pow_right₀ hp1.le ((Finset.mem_range.mp hj).le.trans (Nat.le_of_succ_le hkm))))
      exact haux (m + 1) le_rfl
    have hden_tri : ((p : ℝ) ^ m) ^ (m + 1) = ((p : ℝ) ^ triExp (m + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm (triExp (m + 1)) 2, two_mul_triExp (m + 1)]
      simp only [Nat.add_sub_cancel]
      rw [mul_comm]
    have hdiv_le : (p : ℝ) ^ triExp (m + 1) /
        (∏ j ∈ Finset.range (m + 1), ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ j)) ≤
        ((p : ℝ)⁻¹) ^ triExp (m + 1) := by
      have h1 : (p : ℝ) ^ triExp (m + 1) /
          (∏ j ∈ Finset.range (m + 1), ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ j)) ≤
          (p : ℝ) ^ triExp (m + 1) / (((p : ℝ) ^ triExp (m + 1)) ^ 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hp0.le _)
          (pow_pos (pow_pos hp0 _) 2) (hden_tri ▸ hden_ge)
      have h2 : (p : ℝ) ^ triExp (m + 1) / (((p : ℝ) ^ triExp (m + 1)) ^ 2) =
          ((p : ℝ)⁻¹) ^ triExp (m + 1) := by
        rw [sq, div_mul_eq_div_div, div_self (pow_pos hp0 _).ne', one_div, inv_pow]
      exact h1.trans_eq h2
    refine hdiv_le.trans ?_
    simp only [Nat.add_sub_cancel]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr hp0.le) (inv_le_one_of_one_le₀ hp1.le)
      (pred_le_triExp (m + 1))

private theorem euler_trunc_prod_eq_qBinom_sum {p : ℕ} [Fact p.Prime] (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) =
      ∑ m ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m * qBinom (p : ℝ) N m * (((p : ℝ)⁻¹) ^ N) ^ m := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  rw [← qBinom_cauchy hp1 (((p : ℝ)⁻¹) ^ N) N]
  symm
  rw [← Finset.prod_range_reflect (fun j => 1 - ((p : ℝ)⁻¹) ^ N * (p : ℝ) ^ j) N]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [zpow_neg_succ_eq_inv_pow hp.pos k]
  congr 1
  have hsub : N - 1 - k + (k + 1) = N := by omega
  calc ((p : ℝ)⁻¹) ^ N * (p : ℝ) ^ (N - 1 - k)
      = ((p : ℝ)⁻¹) ^ (N - 1 - k + (k + 1)) * (p : ℝ) ^ (N - 1 - k) := by rw [hsub]
    _ = (((p : ℝ)⁻¹) ^ (N - 1 - k) * (p : ℝ) ^ (N - 1 - k)) * ((p : ℝ)⁻¹) ^ (k + 1) := by
        rw [pow_add]; ring
    _ = ((p : ℝ)⁻¹) ^ (k + 1) := by
        rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow, one_mul]

private noncomputable def eulerCauchyTerm (p N m : ℕ) : ℝ :=
  if m ≤ N then
    (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m * qBinom (p : ℝ) N m * (((p : ℝ)⁻¹) ^ N) ^ m
  else 0

private theorem eulerCauchyTerm_eq {p : ℕ} [Fact p.Prime] {N m : ℕ} (hmN : m ≤ N) :
    eulerCauchyTerm p N m =
      eulerSeriesTerm p m * ∏ j ∈ Finset.range m, (1 - ((p : ℝ)⁻¹) ^ (N - j)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  simp only [eulerCauchyTerm, hmN, ↓reduceIte, eulerSeriesTerm]
  rw [card_aut_elemAbelian]
  have hcast_aut : ((∏ j ∈ Finset.range m, (p ^ m - p ^ j) : ℕ) : ℝ) =
      ∏ j ∈ Finset.range m, ((p : ℝ) ^ m - (p : ℝ) ^ j) := by
    push_cast
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos (Finset.mem_range.mp hj).le)]
    push_cast; rfl
  rw [hcast_aut]
  have hpos := prod_q_aut_pos hp1 m
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  calc ((-1 : ℝ) ^ m * (p : ℝ) ^ triExp m * qBinom (p : ℝ) N m * (((p : ℝ)⁻¹) ^ N) ^ m) *
        ∏ j ∈ Finset.range m, ((p : ℝ) ^ m - (p : ℝ) ^ j)
      = (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m *
        (qBinom (p : ℝ) N m * ∏ j ∈ Finset.range m, ((p : ℝ) ^ m - (p : ℝ) ^ j)) *
        (((p : ℝ)⁻¹) ^ N) ^ m := by ring
    _ = (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m *
        ((∏ j ∈ Finset.range m, ((p : ℝ) ^ N - (p : ℝ) ^ j)) *
          ∏ _j ∈ Finset.range m, ((p : ℝ)⁻¹) ^ N) := by
        rw [qBinom_mul_prod_eq, Finset.prod_const, Finset.card_range]; ring
    _ = (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m *
        ∏ j ∈ Finset.range m, (1 - ((p : ℝ)⁻¹) ^ (N - j)) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjN : j ≤ N := (Finset.mem_range.mp hj).le.trans hmN
        have hsplitN : ((p : ℝ)⁻¹) ^ N = ((p : ℝ)⁻¹) ^ j * ((p : ℝ)⁻¹) ^ (N - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjN]
        calc ((p : ℝ) ^ N - (p : ℝ) ^ j) * ((p : ℝ)⁻¹) ^ N
            = (p : ℝ) ^ N * ((p : ℝ)⁻¹) ^ N -
                (p : ℝ) ^ j * (((p : ℝ)⁻¹) ^ j * ((p : ℝ)⁻¹) ^ (N - j)) := by
              rw [sub_mul]; congr 1; rw [hsplitN]
          _ = 1 - ((p : ℝ)⁻¹) ^ (N - j) := by
              rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, ← mul_assoc, ← mul_pow,
                mul_inv_cancel₀ hp0.ne', one_pow, one_mul]

private theorem abs_eulerCauchyTerm_le {p : ℕ} [Fact p.Prime] (N m : ℕ) :
    |eulerCauchyTerm p N m| ≤ ((p : ℝ)⁻¹) ^ (m - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  by_cases hmN : m ≤ N
  · rw [eulerCauchyTerm_eq hmN, abs_mul]
    have hprod_in : 0 ≤ ∏ j ∈ Finset.range m, (1 - ((p : ℝ)⁻¹) ^ (N - j)) ∧
        ∏ j ∈ Finset.range m, (1 - ((p : ℝ)⁻¹) ^ (N - j)) ≤ 1 := by
      refine ⟨Finset.prod_nonneg fun j _ => ?_, Finset.prod_le_one₀ (fun j _ => ?_) fun j _ => ?_⟩
      · exact sub_nonneg.mpr (pow_le_one₀ (inv_nonneg.mpr hp0.le) (inv_le_one_of_one_le₀ hp1.le))
      · exact sub_nonneg.mpr (pow_le_one₀ (inv_nonneg.mpr hp0.le) (inv_le_one_of_one_le₀ hp1.le))
      · exact sub_le_self 1 (pow_nonneg (inv_nonneg.mpr hp0.le) _)
    rw [abs_of_nonneg hprod_in.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hprod_in.2).trans (abs_eulerSeriesTerm_le m)
  · simp only [eulerCauchyTerm, hmN, ↓reduceIte, abs_zero]
    exact pow_nonneg (inv_nonneg.mpr hp0.le) _

private theorem tendsto_eulerCauchyTerm {p : ℕ} [Fact p.Prime] (m : ℕ) :
    Tendsto (fun N : ℕ => eulerCauchyTerm p N m) atTop (𝓝 (eulerSeriesTerm p m)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hfactor : Tendsto
      (fun N : ℕ => eulerSeriesTerm p m * ∏ j ∈ Finset.range m, (1 - ((p : ℝ)⁻¹) ^ (N - j)))
      atTop (𝓝 (eulerSeriesTerm p m * ∏ _j ∈ Finset.range m, (1 - (0 : ℝ)))) := by
    refine tendsto_const_nhds.mul (tendsto_finsetProd (Finset.range m) fun j _ => ?_)
    refine tendsto_const_nhds.sub ?_
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
      (inv_lt_one_of_one_lt₀ hp1)
    have hsub_atTop : Tendsto (fun N : ℕ => N - j) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + j, fun N hN => by omega⟩
    exact hpow0.comp hsub_atTop
  simp only [sub_zero, Finset.prod_const_one, mul_one] at hfactor
  refine hfactor.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with N hNm
  exact (eulerCauchyTerm_eq hNm).symm

/-- Euler's series identity: `∑_{m < R} eulerSeriesTerm p m → cohenLenstraEulerFactor p` as
`R → ∞`. -/
theorem tendsto_qBonferroni_euler {p : ℕ} [Fact p.Prime] :
    Tendsto (fun R : ℕ => ∑ m ∈ Finset.range R, eulerSeriesTerm p m)
      atTop (𝓝 (cohenLenstraEulerFactor p)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hsum_geom : Summable (fun m : ℕ => ((p : ℝ)⁻¹) ^ (m - 1)) := by
    have hg := summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)
    rw [← summable_nat_add_iff 1]
    simpa using hg
  have hsum_term : Summable (eulerSeriesTerm p) :=
    Summable.of_norm_bounded hsum_geom fun m => by
      simpa [Real.norm_eq_abs] using abs_eulerSeriesTerm_le (p := p) m
  have hprod_tendsto : Tendsto
      (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))))
      atTop (𝓝 (cohenLenstraEulerFactor p)) :=
    (hasProd_cohenLenstraEulerFactor hp2).tendsto_prod_nat
  have htail_zero : Tendsto
      (fun R : ℕ => ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1))
      atTop (𝓝 0) := by
    have hgeom := hasSum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)
    have hrew : ∀ R : ℕ, 1 ≤ R →
        (∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1)) =
          ((p : ℝ)⁻¹) ^ (R - 1) * (1 - (p : ℝ)⁻¹)⁻¹ := by
      intro R hR
      have hfn : (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + R - 1)) =
          fun k : ℕ => ((p : ℝ)⁻¹) ^ (R - 1) * ((p : ℝ)⁻¹) ^ k := by
        funext k
        have hkR : k + R - 1 = (R - 1) + k := by omega
        rw [hkR, pow_add]
      rw [hfn, tsum_mul_left, hgeom.tsum_eq]
    have hpow0 : Tendsto (fun R : ℕ => ((p : ℝ)⁻¹) ^ (R - 1) * (1 - (p : ℝ)⁻¹)⁻¹)
        atTop (𝓝 (0 * (1 - (p : ℝ)⁻¹)⁻¹)) := by
      refine Tendsto.mul_const _ ?_
      have hp0' := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
        (inv_lt_one_of_one_lt₀ hp1)
      exact hp0'.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun R hR => by omega⟩)
    rw [zero_mul] at hpow0
    refine hpow0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    exact (hrew R hR).symm
  have hbound_R : ∀ R : ℕ,
      |∑' m : ℕ, eulerSeriesTerm p m - cohenLenstraEulerFactor p| ≤
        2 * ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1) := by
    intro R
    have hhead_pt : Tendsto
        (fun N : ℕ => ∑ m ∈ Finset.range R, eulerCauchyTerm p N m)
        atTop (𝓝 (∑ m ∈ Finset.range R, eulerSeriesTerm p m)) :=
      tendsto_finsetSum (Finset.range R) fun m _ => tendsto_eulerCauchyTerm m
    have hdiff_lim : Tendsto
        (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) -
          ∑ m ∈ Finset.range R, eulerCauchyTerm p N m)
        atTop (𝓝 (cohenLenstraEulerFactor p - ∑ m ∈ Finset.range R, eulerSeriesTerm p m)) :=
      hprod_tendsto.sub hhead_pt
    have hdiff_bound : ∀ᶠ N in atTop,
        |∏ k ∈ Finset.range N, (1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) -
          ∑ m ∈ Finset.range R, eulerCauchyTerm p N m| ≤ ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1) := by
      filter_upwards [Filter.eventually_ge_atTop R] with N hNR
      rw [euler_trunc_prod_eq_qBinom_sum N]
      have hhead_eq : ∑ m ∈ Finset.range R, eulerCauchyTerm p N m =
          ∑ m ∈ Finset.range R,
            (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m * qBinom (p : ℝ) N m * (((p : ℝ)⁻¹) ^ N) ^ m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmN : m ≤ N := (Finset.mem_range.mp hm).le.trans hNR
        simp [eulerCauchyTerm, hmN]
      rw [hhead_eq]
      have hsplit_N : N + 1 = R + (N + 1 - R) := by omega
      rw [hsplit_N, Finset.sum_range_add, add_sub_cancel_left]
      calc |∑ k ∈ Finset.range (N + 1 - R),
              (-1 : ℝ) ^ (R + k) * (p : ℝ) ^ triExp (R + k) * qBinom (p : ℝ) N (R + k) *
                (((p : ℝ)⁻¹) ^ N) ^ (R + k)|
          ≤ ∑ k ∈ Finset.range (N + 1 - R), |eulerCauchyTerm p N (R + k)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkN : R + k ≤ N := by
              have := Finset.mem_range.mp hk
              omega
            simp [eulerCauchyTerm, hkN]
        _ ≤ ∑ k ∈ Finset.range (N + 1 - R), ((p : ℝ)⁻¹) ^ (k + R - 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [add_comm k R]
            exact abs_eulerCauchyTerm_le N (R + k)
        _ ≤ ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1) := by
            have hsumm_shift : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + R - 1)) := by
              simpa [add_comm] using (summable_nat_add_iff R).mpr hsum_geom
            exact hsumm_shift.sum_le_tsum _ fun k _ => pow_nonneg (inv_nonneg.mpr hp0.le) _
    have hlim_le : |cohenLenstraEulerFactor p - ∑ m ∈ Finset.range R, eulerSeriesTerm p m| ≤
        ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1) :=
      le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hdiff_lim) hdiff_bound
    have hseries_split : ∑' m : ℕ, eulerSeriesTerm p m -
        ∑ m ∈ Finset.range R, eulerSeriesTerm p m =
        ∑' k : ℕ, eulerSeriesTerm p (k + R) :=
      sub_eq_of_eq_add' (hsum_term.sum_add_tsum_nat_add R).symm
    have hseries_tail : |∑' m : ℕ, eulerSeriesTerm p m -
        ∑ m ∈ Finset.range R, eulerSeriesTerm p m| ≤
        ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1) := by
      rw [hseries_split]
      have hsumm_shift : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + R - 1)) := by
        have hs := (summable_nat_add_iff R).mpr hsum_geom
        exact hs.congr fun k => by rw [add_comm]
      have hsumm_e_shift : Summable (fun k : ℕ => ‖eulerSeriesTerm p (k + R)‖) :=
        (summable_nat_add_iff R).mpr hsum_term.norm
      have h1 : |∑' k : ℕ, eulerSeriesTerm p (k + R)| ≤
          ∑' k : ℕ, ‖eulerSeriesTerm p (k + R)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hsumm_e_shift
      have h2 : ∑' k : ℕ, ‖eulerSeriesTerm p (k + R)‖ ≤
          ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1) :=
        Summable.tsum_le_tsum
          (fun k => by rw [Real.norm_eq_abs]; exact abs_eulerSeriesTerm_le (p := p) (k + R))
          hsumm_e_shift hsumm_shift
      exact h1.trans h2
    have htri := abs_sub
      (∑' m : ℕ, eulerSeriesTerm p m - ∑ m ∈ Finset.range R, eulerSeriesTerm p m)
      (cohenLenstraEulerFactor p - ∑ m ∈ Finset.range R, eulerSeriesTerm p m)
    rw [sub_sub_sub_cancel_right] at htri
    refine htri.trans ?_
    rw [two_mul]
    exact add_le_add hseries_tail hlim_le
  have hzero_le : |∑' m : ℕ, eulerSeriesTerm p m - cohenLenstraEulerFactor p| ≤ 0 := by
    have ht2 : Tendsto (fun R : ℕ => 2 * ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + R - 1)) atTop (𝓝 0) := by
      have hm := htail_zero.const_mul (2 : ℝ)
      rw [mul_zero] at hm
      exact hm
    exact ge_of_tendsto ht2 (Filter.Eventually.of_forall hbound_R)
  have hlim_eq : ∑' m : ℕ, eulerSeriesTerm p m = cohenLenstraEulerFactor p :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hzero_le)
  rw [← hlim_eq]
  exact hsum_term.hasSum.tendsto_sum_nat

end TruthMines.CohenLenstraImaginaryQuadratic

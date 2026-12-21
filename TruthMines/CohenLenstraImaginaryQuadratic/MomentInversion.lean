module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TruthMines.CohenLenstraImaginaryQuadratic.EulerProduct
public import TruthMines.CohenLenstraImaginaryQuadratic.PSylowSurjections
public import TruthMines.CohenLenstraImaginaryQuadratic.QBonferroni
public import TruthMines.CohenLenstraImaginaryQuadratic.QuadraticDiscriminant

/-!
# Moment inversion for the Cohen–Lenstra imaginary quadratic class-group distribution

This module proves unconditionally (`0` `sorry`) that if for an odd prime `p`, the average number
of surjective homomorphisms `Cl(𝓞_{ℚ(√d)}) →* H` converges to `1` for every finite abelian
`p`-group `H` (`SurjectionMomentsConjecture`), then for every finite abelian `p`-group `G` (of
arbitrary exponent and rank), the empirical proportion `imagQuadPSylowDensity p G X` of imaginary
quadratic fields whose `p`-Sylow class-group subgroup is isomorphic to `G` converges to
`cohenLenstraWeight p G = (∏_{k ≥ 1} (1 - p^{-k})) / |Aut(G)|` (`Conjecture`).

The proof constructs a universal pushout family `PushoutExt p G m α` over the free
`ℤ/(p |G|)ℤ`-cover `UnivCover p G` of `G`, establishes the exact all-exponent fiber identity

`∑_{α : N →* V_m} |Surj(P, PushoutExt p G m α)|`
`  = |Hom(UnivCover p G, V_m)| · ∑_{f ∈ Surj(P, G)} |Surj(ker f, V_m)|`

for every finite commutative group `P`, proves the `p`-rank duality identity
`|Hom(N, V_m)| = |Hom(UnivCover p G, V_m)|`, and combines this with the `q`-Bonferroni sandwich
`qBonferroni_group_sandwich` on `K = ker f` and Euler's identity `tendsto_qBonferroni_euler`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Filter Topology

/-- Number of surjective group homomorphisms `Cl(𝓞_{ℚ(√d)}) →* H` for `d < 0` (and `0` for
`d ≥ 0`). -/
noncomputable def imagQuadClassSurjCount (H : Type) [CommGroup H] (d : ℤ) : ℕ :=
  if hd : d < 0 then
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    surjCount (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d))) H
  else 0

/-- Empirical average number of surjective homomorphisms `Cl(𝓞_{ℚ(√d)}) →* H` across negative
squarefree radicands `d` with `|disc(ℚ(√d))| ≤ X`. -/
noncomputable def imagQuadSurjMoment (H : Type) [CommGroup H] (X : ℕ) : ℝ :=
  (∑ d ∈ imagQuadRadicands X, (imagQuadClassSurjCount H d : ℝ)) /
    ((imagQuadRadicands X).card : ℝ)

/-- **Cohen–Lenstra Surjection Moments Conjecture** for imaginary quadratic fields: for every odd
prime `p` and every finite abelian `p`-group `H`, the average number of surjections
`Cl(𝓞_{ℚ(√d)}) →* H` over `|disc(ℚ(√d))| ≤ X` converges to `1` as `X → ∞`. -/
def SurjectionMomentsConjecture : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∀ (H : Type) [CommGroup H] [Fintype H], IsPGroup p H →
      Tendsto (imagQuadSurjMoment H) atTop (𝓝 (1 : ℝ))

/-! ### Exponent-`p` duality and `p`-torsion homomorphism counts -/

/-- The `p`-th power endomorphism `a ↦ a ^ p` on a commutative group `A`. -/
def powPHom (p : ℕ) (A : Type*) [CommGroup A] : A →* A where
  toFun a := a ^ p
  map_one' := one_pow p
  map_mul' a b := mul_pow a b p

/-- For an elementary abelian `p`-group `B` (`∀ b, b ^ p = 1`), `|Hom(B, C_p)| = |B|`. -/
private theorem card_hom_zmod_eq_card_of_pow_eq_one {p : ℕ} [Fact p.Prime] :
    ∀ (r : ℕ) {B : Type*} [CommGroup B] [Finite B],
      (∀ b : B, b ^ p = 1) → Nat.card B = p ^ r →
      Nat.card (B →* Multiplicative (ZMod p)) = p ^ r
  | 0, B, _, _, _, hcard => by
    rw [pow_zero] at hcard ⊢
    have _ : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp hcard.le
    let _ : Unique (B →* Multiplicative (ZMod p)) :=
      { default := 1
        uniq := fun f => MonoidHom.ext fun b => by
          rw [Subsingleton.elim b 1, map_one, MonoidHom.one_apply] }
    exact Nat.card_unique
  | r + 1, B, _, _, hexp, hcard => by
    classical
    have hp : p.Prime := Fact.out
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : Fintype B := Fintype.ofFinite B
    have hdvd : p ^ r ∣ Nat.card B := by
      rw [hcard, pow_succ]
      exact dvd_mul_right (p ^ r) p
    obtain ⟨M, hM_card⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    have hlt_card : Nat.card M < Nat.card B := by
      rw [hM_card, hcard, pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos hp.pos r) hp.one_lt
    have hnot_top : M ≠ ⊤ := fun htop => by
      have : Nat.card M = Nat.card B := by
        rw [htop]
        exact Nat.card_congr Subgroup.topEquiv.toEquiv
      omega
    have hex_outside : ∃ b₀ : B, b₀ ∉ M := by
      by_contra hall
      apply hnot_top
      ext b
      simp only [Subgroup.mem_top, iff_true]
      by_contra hb
      exact hall ⟨b, hb⟩
    obtain ⟨b₀, hb₀⟩ := hex_outside
    let Cp := Multiplicative (ZMod p)
    let splitHom : M × Cp →* B :=
      { toFun := fun ⟨m, c⟩ => m.1 * b₀ ^ (Multiplicative.toAdd c).val
        map_one' := by
          change (1 : B) * b₀ ^ (0 : ZMod p).val = 1
          simp
        map_mul' := fun ⟨m₁, c₁⟩ ⟨m₂, c₂⟩ => by
          change (m₁.1 * m₂.1) * b₀ ^ (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂).val =
            (m₁.1 * b₀ ^ (Multiplicative.toAdd c₁).val) *
              (m₂.1 * b₀ ^ (Multiplicative.toAdd c₂).val)
          have hpow_add :
              b₀ ^ (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂).val =
                b₀ ^ ((Multiplicative.toAdd c₁).val + (Multiplicative.toAdd c₂).val) := by
            rw [ZMod.val_add]
            have hmod := Nat.div_add_mod
              ((Multiplicative.toAdd c₁).val + (Multiplicative.toAdd c₂).val) p
            conv_rhs => rw [← hmod]
            rw [pow_add, pow_mul, hexp b₀, one_pow, one_mul]
          rw [hpow_add, pow_add]
          simp only [mul_assoc, mul_left_comm] }
    have hinj : Function.Injective splitHom := by
      rw [injective_iff_map_eq_one]
      rintro ⟨m, c⟩ hmc
      change m.1 * b₀ ^ (Multiplicative.toAdd c).val = 1 at hmc
      let j := (Multiplicative.toAdd c).val
      have hj_lt : j < p := ZMod.val_lt (Multiplicative.toAdd c)
      have hj0 : j = 0 := by
        by_contra hj_ne
        have hcop : Nat.Coprime j p :=
          (hp.coprime_iff_not_dvd.mpr fun hd => hj_ne (Nat.eq_zero_of_dvd_of_lt hd hj_lt)).symm
        let u : ℤ := Int.gcdA j p
        let v : ℤ := Int.gcdB j p
        have hbez : (j : ℤ) * u + (p : ℤ) * v = 1 := by
          have h := Int.gcd_eq_gcd_ab (j : ℤ) (p : ℤ)
          have hg : Int.gcd (j : ℤ) (p : ℤ) = 1 := hcop
          rw [hg, Nat.cast_one] at h
          exact h.symm
        have hbj_mem : b₀ ^ j ∈ M := by
          have heq : b₀ ^ j = m.1⁻¹ := eq_inv_of_mul_eq_one_right hmc
          rw [heq]
          exact M.inv_mem m.2
        have hb_eq : b₀ = (b₀ ^ j) ^ u := by
          calc b₀ = b₀ ^ (1 : ℤ) := (zpow_one b₀).symm
            _ = b₀ ^ ((j : ℤ) * u + (p : ℤ) * v) := by rw [hbez]
            _ = (b₀ ^ j) ^ u * (b₀ ^ p) ^ v := by
                rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
            _ = (b₀ ^ j) ^ u := by rw [hexp b₀, one_zpow, mul_one]
        rw [hb_eq] at hb₀
        exact hb₀ (M.zpow_mem hbj_mem u)
      have hc1 : c = 1 := by
        change Multiplicative.ofAdd (Multiplicative.toAdd c) = Multiplicative.ofAdd 0
        congr 1
        exact ZMod.val_injective p (by simpa [j] using hj0)
      have hm1 : m = 1 := by
        ext
        have : m.1 * b₀ ^ j = 1 := hmc
        rw [hj0, pow_zero, mul_one] at this
        exact this
      exact Prod.ext hm1 hc1
    let _ : Fintype M := Fintype.ofFinite M
    have hcard_prod : Fintype.card (M × Cp) = Fintype.card B := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := M), hM_card,
        ← Nat.card_eq_fintype_card (α := B), hcard]
      have hCp : Fintype.card Cp = p :=
        (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)
      rw [hCp, pow_succ]
    have hbij : Function.Bijective splitHom :=
      (Fintype.bijective_iff_injective_and_card splitHom).mpr ⟨hinj, hcard_prod⟩
    let eSplit : M × Cp ≃* B := MulEquiv.ofBijective splitHom hbij
    let eHom : (B →* Cp) ≃ (M →* Cp) × (Cp →* Cp) :=
      { toFun := fun φ =>
          ((φ.comp eSplit.toMonoidHom).comp (MonoidHom.inl M Cp),
           (φ.comp eSplit.toMonoidHom).comp (MonoidHom.inr M Cp))
        invFun := fun pφ =>
          (pφ.1.coprod pφ.2).comp eSplit.symm.toMonoidHom
        left_inv := fun φ => by
          apply MonoidHom.ext
          intro b
          obtain ⟨⟨m, c⟩, rfl⟩ := eSplit.surjective b
          simp only [MonoidHom.comp_apply, MulEquiv.symm_apply_apply,
            MonoidHom.coprod_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
            MulEquiv.coe_toMonoidHom, ← map_mul]
          congr 2
          apply Prod.ext <;> simp
        right_inv := fun ⟨φ₁, φ₂⟩ => by
          apply Prod.ext
          · apply MonoidHom.ext; intro x
            simp
          · apply MonoidHom.ext; intro x
            simp }
    have hexp_M : ∀ m : M, m ^ p = 1 := fun m => Subtype.ext (hexp m.1)
    have hCp_hom : Nat.card (Cp →* Cp) = p := by
      have h1 := card_hom_elemAbelian_zmod (p := p) 1
      rw [pow_one] at h1
      let e1 : (ElemAbelian p 1 →* Cp) ≃ (Cp →* Cp) :=
        { toFun := fun g =>
            { toFun := fun c => g (fun _ => c)
              map_one' := by change g 1 = 1; exact map_one g
              map_mul' := fun c₁ c₂ => by
                change g ((fun _ => c₁) * (fun _ => c₂)) = _; exact map_mul g _ _ }
          invFun := fun ψ =>
            { toFun := fun v => ψ (v 0)
              map_one' := map_one ψ
              map_mul' := fun u v => map_mul ψ (u 0) (v 0) }
          left_inv := fun g => MonoidHom.ext fun v => by
            have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Fin.eq_zero i]
            change g (fun _ : Fin 1 => v 0) = g v
            rw [hv]
          right_inv := fun _ => MonoidHom.ext fun _ => rfl }
      rwa [Nat.card_congr e1] at h1
    rw [Nat.card_congr eHom, Nat.card_prod,
      card_hom_zmod_eq_card_of_pow_eq_one r hexp_M hM_card, hCp_hom, pow_succ]

/-- For every finite commutative group `A` and prime `p`, `|Hom(A, C_p)| = |ker(a ↦ a^p)|`. -/
theorem card_hom_zmod_eq_card_powPHom_ker {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* Multiplicative (ZMod p)) = Nat.card (powPHom p A).ker := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let R := (powPHom p A).range
  let Cp := Multiplicative (ZMod p)
  have hpow_Cp : ∀ c : Cp, c ^ p = 1 := fun c => by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd c) = 1
    simp
  let eQuot : (A →* Cp) ≃ ((A ⧸ R) →* Cp) :=
    { toFun := fun φ =>
        QuotientGroup.lift R φ (by
          rintro _ ⟨a, rfl⟩
          change φ (a ^ p) = 1
          rw [map_pow]
          exact hpow_Cp (φ a))
      invFun := fun ψ => ψ.comp (QuotientGroup.mk' R)
      left_inv := fun _ => MonoidHom.ext fun _ => rfl
      right_inv := fun ψ => MonoidHom.ext fun q => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        rfl }
  have hexp_Q : ∀ q : A ⧸ R, q ^ p = 1 := fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff (a ^ p)).mpr ⟨a, rfl⟩
  have hP_Q : IsPGroup p (A ⧸ R) := fun q => ⟨1, by rw [pow_one]; exact hexp_Q q⟩
  obtain ⟨r, hr_card⟩ := (IsPGroup.iff_card (G := A ⧸ R)).mp hP_Q
  rw [Nat.card_congr eQuot, card_hom_zmod_eq_card_of_pow_eq_one r hexp_Q hr_card, ← hr_card]
  have h1 : Nat.card (powPHom p A).ker * Nat.card R = Nat.card A := by
    have hmul := (powPHom p A).ker.card_mul_index
    rw [(powPHom p A).ker.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (powPHom p A)).toEquiv] at hmul
    exact hmul
  have h2 : Nat.card (A ⧸ R) * Nat.card R = Nat.card A := by
    have hmul := R.card_mul_index
    rw [R.index_eq_card, mul_comm] at hmul
    exact hmul
  have hR_pos : 0 < Nat.card R := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hR_pos (h2.trans h1.symm)

/-- Homomorphisms `A →* ElemAbelian p m` correspond bijectively to `m`-tuples of homomorphisms
`A →* Multiplicative (ZMod p)`. -/
theorem card_hom_elemAbelian_eq_pow {p : ℕ} [NeZero p] (A : Type*) [Group A] [Finite A] (m : ℕ) :
    Nat.card (A →* ElemAbelian p m) =
      (Nat.card (A →* Multiplicative (ZMod p))) ^ m := by
  let Cp := Multiplicative (ZMod p)
  have _ : Finite (A →* Cp) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let e : (A →* ElemAbelian p m) ≃ (Fin m → (A →* Cp)) :=
    { toFun := fun φ i =>
        { toFun := fun a => φ a i
          map_one' := by change (φ 1) i = 1; rw [map_one]; rfl
          map_mul' := fun a b => by change (φ (a * b)) i = _; rw [map_mul]; rfl }
      invFun := fun fs =>
        { toFun := fun a i => fs i a
          map_one' := funext fun i => map_one (fs i)
          map_mul' := fun a b => funext fun i => map_mul (fs i) a b }
      left_inv := fun _ => MonoidHom.ext fun _ => rfl
      right_inv := fun _ => funext fun _ => MonoidHom.ext fun _ => rfl }
  let _ : Fintype (A →* Cp) := Fintype.ofFinite (A →* Cp)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]

/-! ### Canonical free `ℤ/(p |G|)ℤ`-cover `UnivCover p G` -/

/-- Free `(ℤ/(p |G|)ℤ)`-module `G → Multiplicative (ZMod (p * |G|))` covering `G`. -/
abbrev UnivCover (p : ℕ) (G : Type) [Fintype G] : Type :=
  G → Multiplicative (ZMod (p * Fintype.card G))

instance univCoverMod_neZero {p : ℕ} [Fact p.Prime] (G : Type) [Group G] [Fintype G] :
    NeZero (p * Fintype.card G) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (Fact.out : p.Prime).pos Fintype.card_pos)⟩

/-- If `G` is a finite `p`-group, then `UnivCover p G` is a finite `p`-group. -/
theorem univCover_isPGroup {p : ℕ} [Fact p.Prime] (G : Type) [Group G] [Fintype G]
    (hG : IsPGroup p G) : IsPGroup p (UnivCover p G) := by
  obtain ⟨e, he⟩ := (IsPGroup.iff_card (G := G)).mp hG
  rw [Nat.card_eq_fintype_card] at he
  intro c
  refine ⟨e + 1, ?_⟩
  funext g
  have hmod : p * Fintype.card G = p ^ (e + 1) := by rw [he, pow_succ']
  change Multiplicative.ofAdd ((p ^ (e + 1)) • Multiplicative.toAdd (c g)) = 1
  rw [← hmod]
  simp

/-- Canonical evaluation surjection `UnivCover p G →* G`, `c ↦ ∏_{g ∈ G} g^{(c g).val}`. -/
def univCoverProj (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] :
    UnivCover p G →* G where
  toFun c := ∏ g : G, g ^ (Multiplicative.toAdd (c g)).val
  map_one' := by
    refine Finset.prod_eq_one fun g _ => ?_
    change g ^ (0 : ZMod (p * Fintype.card G)).val = 1
    simp
  map_mul' c₁ c₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    let a₁ := Multiplicative.toAdd (c₁ g)
    let a₂ := Multiplicative.toAdd (c₂ g)
    change g ^ (a₁ + a₂).val = g ^ a₁.val * g ^ a₂.val
    rw [← pow_add, ZMod.val_add]
    let q := (a₁.val + a₂.val) / (p * Fintype.card G)
    have hdiv : (p * Fintype.card G) * q + (a₁.val + a₂.val) % (p * Fintype.card G) =
        a₁.val + a₂.val :=
      Nat.div_add_mod (a₁.val + a₂.val) (p * Fintype.card G)
    have hpow1 : g ^ ((p * Fintype.card G) * q) = 1 := by
      have hmul : (p * Fintype.card G) * q = Fintype.card G * (p * q) := by ring
      rw [hmul, pow_mul, pow_card_eq_one, one_pow]
    conv_rhs => rw [← hdiv]
    rw [pow_add, hpow1, one_mul]

/-- Basis element `δ_{g₀} ∈ UnivCover p G` with `1` at `g₀` and `0` elsewhere. -/
def univCoverBasis (p : ℕ) (G : Type) [Fintype G] [DecidableEq G] (g₀ : G) : UnivCover p G :=
  fun g => if g = g₀ then Multiplicative.ofAdd (1 : ZMod (p * Fintype.card G)) else 1

/-- `univCoverProj p G` is surjective for every prime `p` and finite commutative group `G`. -/
theorem univCoverProj_surjective {p : ℕ} [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] :
    Function.Surjective (univCoverProj p G) := by
  classical
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p * Fintype.card G := by
    have hM : 1 ≤ Fintype.card G := Fintype.card_pos
    nlinarith [hp.two_le]
  let _ : Fact (1 < p * Fintype.card G) := ⟨hgt1⟩
  intro g₀
  refine ⟨univCoverBasis p G g₀, ?_⟩
  change ∏ g : G, g ^ (Multiplicative.toAdd (univCoverBasis p G g₀ g)).val = g₀
  rw [Finset.prod_eq_single g₀]
  · simp [univCoverBasis, ZMod.val_one]
  · intro g _ hne
    simp [univCoverBasis, hne]
  · intro hg
    exact absurd (Finset.mem_univ g₀) hg

/-- Kernel `N = ker (univCoverProj p G)` of the canonical free cover. -/
def univCoverKer (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] :
    Subgroup (UnivCover p G) :=
  (univCoverProj p G).ker

/-- Every `p`-torsion element of `UnivCover p G` lies in `univCoverKer p G`, so `N` and
`UnivCover p G` admit the exact same number of homomorphisms into `ElemAbelian p m`. -/
theorem card_hom_univCoverKer_elemAbelian_eq {p : ℕ} [Fact p.Prime]
    (G : Type) [CommGroup G] [Fintype G] (m : ℕ) :
    Nat.card (univCoverKer p G →* ElemAbelian p m) =
      Nat.card (UnivCover p G →* ElemAbelian p m) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [card_hom_elemAbelian_eq_pow, card_hom_elemAbelian_eq_pow,
    card_hom_zmod_eq_card_powPHom_ker, card_hom_zmod_eq_card_powPHom_ker]
  congr 1
  have hptors_sub : ∀ c : UnivCover p G, c ^ p = 1 → c ∈ univCoverKer p G := by
    intro c hc
    change univCoverProj p G c = 1
    change ∏ g : G, g ^ (Multiplicative.toAdd (c g)).val = 1
    refine Finset.prod_eq_one fun g _ => ?_
    let a : ZMod (p * Fintype.card G) := Multiplicative.toAdd (c g)
    have ha_zero : ((p * a.val : ℕ) : ZMod (p * Fintype.card G)) = 0 := by
      have hcg : (c g) ^ p = 1 := congrFun hc g
      have hcg' : Multiplicative.ofAdd (p • a) = Multiplicative.ofAdd 0 := hcg
      have hadd : p • a = 0 := Multiplicative.ofAdd.injective hcg'
      have hcast : ((p * a.val : ℕ) : ZMod (p * Fintype.card G)) = p • a := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]
      rw [hcast, hadd]
    have hdvd_mul : p * Fintype.card G ∣ p * a.val :=
      (ZMod.natCast_eq_zero_iff (p * a.val) (p * Fintype.card G)).mp ha_zero
    have hdvd : Fintype.card G ∣ a.val := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd_mul
    obtain ⟨k, hk⟩ := hdvd
    change g ^ a.val = 1
    rw [hk, pow_mul, pow_card_eq_one, one_pow]
  refine Nat.card_congr
    { toFun := fun ⟨n, hn⟩ => ⟨n.1, by
        change n.1 ^ p = 1
        exact congrArg Subtype.val hn⟩
      invFun := fun ⟨c, hc⟩ => ⟨⟨c, hptors_sub c hc⟩, Subtype.ext hc⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-! ### Universal pushout extensions `PushoutExt p G m α` -/

/-- Anti-diagonal graph homomorphism `n ↦ (n, (α n)⁻¹)` embedding `univCoverKer p G` into
`UnivCover p G × ElemAbelian p m`. -/
def pushoutRelHom (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] (m : ℕ)
    (α : univCoverKer p G →* ElemAbelian p m) :
    univCoverKer p G →* UnivCover p G × ElemAbelian p m where
  toFun n := (n.1, (α n)⁻¹)
  map_one' := by simp
  map_mul' n₁ n₂ := by
    apply Prod.ext
    · rfl
    · change (α (n₁ * n₂))⁻¹ = (α n₁)⁻¹ * (α n₂)⁻¹
      rw [map_mul, mul_inv]

/-- Relation subgroup `{(n, (α n)⁻¹) : n ∈ N} ≤ UnivCover p G × ElemAbelian p m`. -/
def pushoutRelSubgroup (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] (m : ℕ)
    (α : univCoverKer p G →* ElemAbelian p m) :
    Subgroup (UnivCover p G × ElemAbelian p m) :=
  (pushoutRelHom p G m α).range

/-- Pushout abelian extension `E_α = (UnivCover p G × V_m) / {(n, (α n)⁻¹) : n ∈ N}` living in
`Type`. -/
abbrev PushoutExt (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] (m : ℕ)
    (α : univCoverKer p G →* ElemAbelian p m) : Type :=
  (UnivCover p G × ElemAbelian p m) ⧸ pushoutRelSubgroup p G m α

/-- If `G` is a finite `p`-group, every pushout extension `PushoutExt p G m α` is a finite
`p`-group. -/
theorem pushoutExt_isPGroup {p : ℕ} [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G]
    (hG : IsPGroup p G) (m : ℕ) (α : univCoverKer p G →* ElemAbelian p m) :
    IsPGroup p (PushoutExt p G m α) := by
  intro q
  obtain ⟨⟨c, v⟩, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k₁, hk₁⟩ := univCover_isPGroup G hG c
  obtain ⟨k₂, hk₂⟩ := elemAbelian_isPGroup (p := p) m v
  refine ⟨k₁ + k₂, ?_⟩
  rw [← QuotientGroup.mk_pow]
  have h1 : c ^ (p ^ (k₁ + k₂)) = 1 := by
    rw [pow_add, pow_mul, hk₁, one_pow]
  have h2 : v ^ (p ^ (k₁ + k₂)) = 1 := by
    rw [add_comm, pow_add, pow_mul, hk₂, one_pow]
  have hpair : (c, v) ^ (p ^ (k₁ + k₂)) = 1 := Prod.ext h1 h2
  rw [hpair, QuotientGroup.mk_one]

/-- Canonical projection `π_α : PushoutExt p G m α →* G` induced by `univCoverProj p G ∘ fst`. -/
def pushoutProj {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G] {m : ℕ}
    (α : univCoverKer p G →* ElemAbelian p m) :
    PushoutExt p G m α →* G :=
  QuotientGroup.lift (pushoutRelSubgroup p G m α)
    ((univCoverProj p G).comp (MonoidHom.fst (UnivCover p G) (ElemAbelian p m)))
    (by
      rintro _ ⟨n, rfl⟩
      exact n.2)

/-- Canonical inclusion `ι_α : ElemAbelian p m →* PushoutExt p G m α`, `v ↦ [(1, v)]`. -/
def pushoutInr {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G] {m : ℕ}
    (α : univCoverKer p G →* ElemAbelian p m) :
    ElemAbelian p m →* PushoutExt p G m α :=
  (QuotientGroup.mk' (pushoutRelSubgroup p G m α)).comp
    (MonoidHom.inr (UnivCover p G) (ElemAbelian p m))

theorem pushoutProj_comp_inr {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G] {m : ℕ}
    (α : univCoverKer p G →* ElemAbelian p m) (v : ElemAbelian p m) :
    pushoutProj α (pushoutInr α v) = 1 :=
  map_one (univCoverProj p G)

theorem pushoutInr_injective {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G] {m : ℕ}
    (α : univCoverKer p G →* ElemAbelian p m) :
    Function.Injective (pushoutInr α) := by
  rw [injective_iff_map_eq_one]
  intro v hv
  have hmem : ((1 : UnivCover p G), v) ∈ pushoutRelSubgroup p G m α :=
    (QuotientGroup.eq_one_iff ((1 : UnivCover p G), v)).mp hv
  obtain ⟨n, hn⟩ := hmem
  have hn1 : n = 1 := Subtype.ext (congrArg Prod.fst hn)
  have hv1 : (α n)⁻¹ = v := congrArg Prod.snd hn
  rw [← hv1, hn1, map_one, inv_one]

theorem mem_ker_pushoutProj_iff {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G] {m : ℕ}
    (α : univCoverKer p G →* ElemAbelian p m) (e : PushoutExt p G m α) :
    e ∈ (pushoutProj α).ker ↔ ∃ v : ElemAbelian p m, pushoutInr α v = e := by
  constructor
  · intro he
    obtain ⟨⟨c, v⟩, rfl⟩ := QuotientGroup.mk_surjective e
    have hc : c ∈ univCoverKer p G := he
    let n : univCoverKer p G := ⟨c, hc⟩
    refine ⟨v * α n, ?_⟩
    change QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (1, v * α n) =
      QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, v)
    rw [QuotientGroup.eq]
    refine ⟨n, ?_⟩
    apply Prod.ext
    · change n.1 = 1⁻¹ * c
      simp [n]
    · change (α n)⁻¹ = (v * α n)⁻¹ * v
      rw [mul_inv, mul_comm v⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨v, rfl⟩
    exact pushoutProj_comp_inr α v

theorem pushout_mk_mul_rel {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G] {m : ℕ}
    (α : univCoverKer p G →* ElemAbelian p m)
    (c : UnivCover p G) (v : ElemAbelian p m) (n : univCoverKer p G) :
    (QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c * n.1, v) : PushoutExt p G m α) =
      QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, v * α n) := by
  rw [QuotientGroup.eq]
  refine ⟨n⁻¹, ?_⟩
  apply Prod.ext
  · change (n⁻¹ : univCoverKer p G).1 = (c * n.1)⁻¹ * c
    rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  · change (α n⁻¹)⁻¹ = v⁻¹ * (v * α n)
    rw [map_inv, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]

/-! ### All-exponent universal pushout fiber bijection -/

private theorem elemAbelian_pow_p_eq_one {p : ℕ} (m : ℕ) (v : ElemAbelian p m) :
    v ^ p = 1 := by
  funext i
  change Multiplicative.ofAdd (p • Multiplicative.toAdd (v i)) = 1
  simp

/-- Raw lift `UnivCover p G → P` induced by a set-theoretic section `s : G → P`. -/
private noncomputable def sigmaRaw {p : ℕ} [Fact p.Prime] {G : Type} {P : Type*}
    [CommGroup G] [Fintype G] [CommGroup P] (s : G → P) (c : UnivCover p G) : P :=
  ∏ g : G, (s g) ^ (Multiplicative.toAdd (c g)).val

private theorem sigmaRaw_one {p : ℕ} [Fact p.Prime] {G : Type} {P : Type*}
    [CommGroup G] [Fintype G] [CommGroup P] (s : G → P) :
    sigmaRaw (p := p) s 1 = 1 := by
  unfold sigmaRaw
  refine Finset.prod_eq_one fun g _ => ?_
  have h0 : (Multiplicative.toAdd ((1 : UnivCover p G) g)).val = 0 := ZMod.val_zero
  rw [h0, pow_zero]

private theorem map_sigmaRaw {p : ℕ} [Fact p.Prime] {G : Type} {P : Type*}
    [CommGroup G] [Fintype G] [CommGroup P] {f : P →* G} {s : G → P}
    (hs : ∀ g : G, f (s g) = g) (c : UnivCover p G) :
    f (sigmaRaw (p := p) s c) = univCoverProj p G c := by
  unfold sigmaRaw univCoverProj
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_pow]
  refine Finset.prod_congr rfl fun g _ => by rw [hs g]

/-- Multiplicity defect of `sigmaRaw s`: `sigmaRaw s c₁ * sigmaRaw s c₂` differs from
`sigmaRaw s (c₁ * c₂)` by the `p`-th power of an element of `ker f`. -/
private theorem exists_ker_pow_p_of_sigmaRaw_mul {p : ℕ} [Fact p.Prime] {G : Type} {P : Type*}
    [CommGroup G] [Fintype G] [CommGroup P] {f : P →* G} {s : G → P}
    (hs : ∀ g : G, f (s g) = g) (c₁ c₂ : UnivCover p G) :
    ∃ k : f.ker,
      sigmaRaw (p := p) s c₁ * sigmaRaw (p := p) s c₂ =
        sigmaRaw (p := p) s (c₁ * c₂) * (k.1) ^ p := by
  let q : G → ℕ := fun g =>
    ((Multiplicative.toAdd (c₁ g)).val + (Multiplicative.toAdd (c₂ g)).val) /
      (p * Fintype.card G)
  let kVal : P := ∏ g : G, (s g) ^ (Fintype.card G * q g)
  have hk_ker : kVal ∈ f.ker := by
    change f kVal = 1
    dsimp [kVal]
    rw [map_prod]
    refine Finset.prod_eq_one fun g _ => ?_
    rw [map_pow, hs g, pow_mul, pow_card_eq_one, one_pow]
  refine ⟨⟨kVal, hk_ker⟩, ?_⟩
  dsimp [sigmaRaw, kVal]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  let a₁ := Multiplicative.toAdd (c₁ g)
  let a₂ := Multiplicative.toAdd (c₂ g)
  change (s g) ^ a₁.val * (s g) ^ a₂.val =
    (s g) ^ (a₁ + a₂).val * ((s g) ^ (Fintype.card G * q g)) ^ p
  rw [← pow_add, ← pow_mul, ← pow_add, ZMod.val_add]
  congr 1
  have hdiv := Nat.div_add_mod (a₁.val + a₂.val) (p * Fintype.card G)
  have hmul : Fintype.card G * q g * p = (p * Fintype.card G) * q g := by ring
  rw [hmul]
  dsimp [q, a₁, a₂] at hdiv ⊢
  omega

/-- Surjectivity criterion for a homomorphism `ψ : P →* PushoutExt p G m α` in terms of the base
projection `π_α ∘ ψ` and its restriction to `ker (π_α ∘ ψ)`. -/
private theorem pushout_surjective_iff {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G]
    {m : ℕ} {α : univCoverKer p G →* ElemAbelian p m} {P : Type*} [Group P]
    (ψ : P →* PushoutExt p G m α) :
    Function.Surjective ψ ↔
      Function.Surjective ((pushoutProj α).comp ψ) ∧
        ∀ v : ElemAbelian p m, ∃ k : ((pushoutProj α).comp ψ).ker, ψ k.1 = pushoutInr α v := by
  constructor
  · intro hψ
    refine ⟨?_, fun v => ?_⟩
    · intro g
      obtain ⟨c, rfl⟩ := univCoverProj_surjective (p := p) G g
      obtain ⟨x, hx⟩ := hψ (QuotientGroup.mk (c, 1))
      refine ⟨x, ?_⟩
      change pushoutProj α (ψ x) = univCoverProj p G c
      rw [hx]
      rfl
    · obtain ⟨x, hx⟩ := hψ (pushoutInr α v)
      have hx_ker : x ∈ ((pushoutProj α).comp ψ).ker := by
        change pushoutProj α (ψ x) = 1
        rw [hx]
        exact pushoutProj_comp_inr α v
      exact ⟨⟨x, hx_ker⟩, hx⟩
  · rintro ⟨hf, hker⟩ e
    obtain ⟨x, hx⟩ := hf (pushoutProj α e)
    have hdiff_ker : e * (ψ x)⁻¹ ∈ (pushoutProj α).ker := by
      change pushoutProj α (e * (ψ x)⁻¹) = 1
      rw [map_mul, map_inv]
      change pushoutProj α e * (((pushoutProj α).comp ψ) x)⁻¹ = 1
      rw [hx, mul_inv_cancel]
    obtain ⟨v, hv⟩ := (mem_ker_pushoutProj_iff α (e * (ψ x)⁻¹)).mp hdiff_ker
    obtain ⟨k, hk⟩ := hker v
    refine ⟨k.1 * x, ?_⟩
    rw [map_mul, hk, hv, inv_mul_cancel_right]

private theorem comm_rel_one {M : Type*} [CommGroup M] (x u₁ u₂ v w : M)
    (h : u₂ * w = u₁ * v) : x * u₁⁻¹ * w = x * u₂⁻¹ * v := by
  apply mul_right_cancel (b := u₁ * u₂)
  calc x * u₁⁻¹ * w * (u₁ * u₂)
      = x * (u₁⁻¹ * u₁) * (u₂ * w) := by simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = x * 1 * (u₁ * v) := by rw [inv_mul_cancel, h]
    _ = x * (u₂⁻¹ * u₂) * (u₁ * v) := by rw [inv_mul_cancel]
    _ = x * u₂⁻¹ * v * (u₁ * u₂) := by simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem comm_rel_two {M : Type*} [CommGroup M] (g₁ gn b₂ a₀ : M) :
    g₁ * (b₂ * a₀) = (g₁ * gn) * b₂ * (a₀ * gn⁻¹) := by
  calc g₁ * (b₂ * a₀)
      = g₁ * (b₂ * a₀) * (gn * gn⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = (g₁ * gn) * b₂ * (a₀ * gn⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem comm_rel_three {M : Type*} [CommGroup M] (x y u₁ u₂ u₁₂ w : M)
    (h : u₁ * u₂ = u₁₂ * w) :
    x * y * u₁₂⁻¹ = (x * u₁⁻¹) * (y * u₂⁻¹) * w := by
  apply mul_right_cancel (b := u₁₂ * u₁ * u₂)
  calc x * y * u₁₂⁻¹ * (u₁₂ * u₁ * u₂)
      = x * y * (u₁₂⁻¹ * u₁₂) * (u₁ * u₂) := by simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = (x * y * 1) * (u₁₂ * w) := by rw [inv_mul_cancel, h]
    _ = (x * (u₁⁻¹ * u₁)) * (y * (u₂⁻¹ * u₂)) * (u₁₂ * w) := by
        rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one, mul_one]
    _ = (x * u₁⁻¹) * (y * u₂⁻¹) * w * (u₁₂ * u₁ * u₂) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem sigma_hom_ext {A : Type*} {E : A → Type*} [∀ a, Group (E a)]
    {P : Type*} [Group P] {a₁ a₂ : A} (ha : a₁ = a₂)
    {ψ₁ : P →* E a₁} {ψ₂ : P →* E a₂}
    (h : ∀ x : P, HEq (ψ₁ x) (ψ₂ x)) :
    (⟨a₁, ψ₁⟩ : Σ a : A, (P →* E a)) = ⟨a₂, ψ₂⟩ := by
  subst ha
  congr
  apply MonoidHom.ext
  intro x
  exact eq_of_heq (h x)

private theorem pushout_mk_heq {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G]
    {m : ℕ} {α₁ α₂ : univCoverKer p G →* ElemAbelian p m} (h : α₁ = α₂)
    (w : UnivCover p G × ElemAbelian p m) :
    HEq (QuotientGroup.mk (s := pushoutRelSubgroup p G m α₁) w : PushoutExt p G m α₁)
      (QuotientGroup.mk (s := pushoutRelSubgroup p G m α₂) w : PushoutExt p G m α₂) := by
  subst h
  rfl

/-- Fiber bijection over a fixed pair `(f, β)` of surjections `f : P ↠ G` and `β : ker f ↠ V_m`:
compatible pairs `(α, ψ)` correspond bijectively to `UnivCover p G →* ElemAbelian p m`. -/
private noncomputable def pushoutFiberEquiv {p : ℕ} [Fact p.Prime]
    {G : Type} [CommGroup G] [Fintype G] {m : ℕ} {P : Type*} [CommGroup P]
    {f : P →* G} (hf : Function.Surjective f) (β : f.ker →* ElemAbelian p m) :
    {pair : Σ α : (univCoverKer p G →* ElemAbelian p m), (P →* PushoutExt p G m α) //
      (pushoutProj pair.1).comp pair.2 = f ∧
        ∀ k : f.ker, pair.2 k.1 = pushoutInr pair.1 (β k)} ≃
      (UnivCover p G →* ElemAbelian p m) := by
  let s : G → P := fun g => Classical.choose (hf g)
  have hs : ∀ g : G, f (s g) = g := fun g => Classical.choose_spec (hf g)
  have hsigma_ker : ∀ n : univCoverKer p G, sigmaRaw (p := p) s n.1 ∈ f.ker := fun n => by
    change f (sigmaRaw (p := p) s n.1) = 1
    rw [map_sigmaRaw hs]
    exact n.2
  let α₀ : univCoverKer p G →* ElemAbelian p m :=
    { toFun := fun n => β ⟨sigmaRaw (p := p) s n.1, hsigma_ker n⟩
      map_one' := by
        have h1 : (⟨sigmaRaw (p := p) s (1 : univCoverKer p G).1,
            hsigma_ker 1⟩ : f.ker) = 1 := Subtype.ext (sigmaRaw_one (p := p) s)
        rw [h1, map_one]
      map_mul' := fun n₁ n₂ => by
        obtain ⟨k, hk⟩ := exists_ker_pow_p_of_sigmaRaw_mul (p := p) hs n₁.1 n₂.1
        have hk_sub : (⟨sigmaRaw (p := p) s n₁.1, hsigma_ker n₁⟩ : f.ker) *
            ⟨sigmaRaw (p := p) s n₂.1, hsigma_ker n₂⟩ =
            ⟨sigmaRaw (p := p) s (n₁ * n₂).1, hsigma_ker (n₁ * n₂)⟩ * k ^ p :=
          Subtype.ext hk
        have hmul := congrArg β hk_sub
        rw [map_mul, map_mul, map_pow, elemAbelian_pow_p_eq_one, mul_one] at hmul
        exact hmul.symm }
  -- Forward map `(α, ψ) ↦ γ` defined via `ψ (sigmaRaw s c) = [(c, γ c)]`
  have hgamma_exists : ∀ (α : univCoverKer p G →* ElemAbelian p m)
      (ψ : P →* PushoutExt p G m α),
      (pushoutProj α).comp ψ = f →
      ∀ c : UnivCover p G, ∃ v : ElemAbelian p m,
        ψ (sigmaRaw (p := p) s c) =
          QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, v) := by
    intro α ψ hcomp c
    have hker : ψ (sigmaRaw (p := p) s c) *
        (QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, 1))⁻¹ ∈ (pushoutProj α).ker := by
      change pushoutProj α (ψ (sigmaRaw (p := p) s c) * (QuotientGroup.mk (c, 1))⁻¹) = 1
      rw [map_mul, map_inv]
      have h1 : pushoutProj α (ψ (sigmaRaw (p := p) s c)) = f (sigmaRaw (p := p) s c) :=
        congrArg (fun φ : P →* G => φ (sigmaRaw (p := p) s c)) hcomp
      rw [h1, map_sigmaRaw hs]
      exact mul_inv_cancel (univCoverProj p G c)
    obtain ⟨v, hv⟩ := (mem_ker_pushoutProj_iff α _).mp hker
    refine ⟨v, ?_⟩
    have hv' := congrArg (fun e => e * QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, 1)) hv
    simp only [inv_mul_cancel_right] at hv'
    rw [← hv']
    change QuotientGroup.mk (s := pushoutRelSubgroup p G m α) ((1, v) * (c, 1)) = _
    simp
  have hgamma_unique : ∀ {α : univCoverKer p G →* ElemAbelian p m}
      {c : UnivCover p G} {v₁ v₂ : ElemAbelian p m},
      (QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, v₁) : PushoutExt p G m α) =
        QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, v₂) →
      v₁ = v₂ := by
    intro α c v₁ v₂ heq
    apply pushoutInr_injective α
    have hmul := congrArg
      (fun e => (QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c⁻¹, 1)) * e) heq
    change QuotientGroup.mk (s := pushoutRelSubgroup p G m α) ((c⁻¹, 1) * (c, v₁)) =
      QuotientGroup.mk (s := pushoutRelSubgroup p G m α) ((c⁻¹, 1) * (c, v₂)) at hmul
    simpa [pushoutInr] using hmul
  -- Inverse construction `γ ↦ (α_γ, ψ_γ)`
  let mkAlpha : (UnivCover p G →* ElemAbelian p m) →
      (univCoverKer p G →* ElemAbelian p m) := fun γ =>
    { toFun := fun n => α₀ n * (γ n.1)⁻¹
      map_one' := by simp
      map_mul' := fun n₁ n₂ => by
        change α₀ (n₁ * n₂) * (γ (n₁.1 * n₂.1))⁻¹ =
          (α₀ n₁ * (γ n₁.1)⁻¹) * (α₀ n₂ * (γ n₂.1)⁻¹)
        rw [map_mul, map_mul, mul_inv]
        exact mul_mul_mul_comm (α₀ n₁) (α₀ n₂) (γ n₁.1)⁻¹ (γ n₂.1)⁻¹ }
  have hpsi_wd : ∀ (γ : UnivCover p G →* ElemAbelian p m) (x : P)
      (c₁ c₂ : UnivCover p G)
      (hc₁ : univCoverProj p G c₁ = f x) (hc₂ : univCoverProj p G c₂ = f x),
      have hk₁ : x * (sigmaRaw (p := p) s c₁)⁻¹ ∈ f.ker := by
        change f (x * (sigmaRaw (p := p) s c₁)⁻¹) = 1
        rw [map_mul, map_inv, map_sigmaRaw hs, hc₁, mul_inv_cancel]
      have hk₂ : x * (sigmaRaw (p := p) s c₂)⁻¹ ∈ f.ker := by
        change f (x * (sigmaRaw (p := p) s c₂)⁻¹) = 1
        rw [map_mul, map_inv, map_sigmaRaw hs, hc₂, mul_inv_cancel]
      (QuotientGroup.mk (s := pushoutRelSubgroup p G m (mkAlpha γ))
        (c₁, γ c₁ * β ⟨x * (sigmaRaw (p := p) s c₁)⁻¹, hk₁⟩) :
          PushoutExt p G m (mkAlpha γ)) =
      QuotientGroup.mk (s := pushoutRelSubgroup p G m (mkAlpha γ))
        (c₂, γ c₂ * β ⟨x * (sigmaRaw (p := p) s c₂)⁻¹, hk₂⟩) := by
    intro γ x c₁ c₂ hc₁ hc₂ hk₁ hk₂
    have hn_mem : c₁⁻¹ * c₂ ∈ univCoverKer p G := by
      change univCoverProj p G (c₁⁻¹ * c₂) = 1
      rw [map_mul, map_inv, hc₁, hc₂, inv_mul_cancel]
    let n : univCoverKer p G := ⟨c₁⁻¹ * c₂, hn_mem⟩
    have hc₂_eq : c₂ = c₁ * n.1 := by simp [n]
    obtain ⟨k, hk_pow⟩ := exists_ker_pow_p_of_sigmaRaw_mul (p := p) hs c₁ n.1
    have hker_rel : (⟨x * (sigmaRaw (p := p) s c₁)⁻¹, hk₁⟩ : f.ker) * k ^ p =
        ⟨x * (sigmaRaw (p := p) s c₂)⁻¹, hk₂⟩ *
          ⟨sigmaRaw (p := p) s n.1, hsigma_ker n⟩ := by
      apply Subtype.ext
      change x * (sigmaRaw (p := p) s c₁)⁻¹ * k.1 ^ p =
        x * (sigmaRaw (p := p) s c₂)⁻¹ * sigmaRaw (p := p) s n.1
      have hmul2 : sigmaRaw (p := p) s c₂ * k.1 ^ p =
          sigmaRaw (p := p) s c₁ * sigmaRaw (p := p) s n.1 := by
        rw [hc₂_eq]
        exact hk_pow.symm
      exact comm_rel_one x _ _ _ _ hmul2
    have hbeta_rel : β ⟨x * (sigmaRaw (p := p) s c₁)⁻¹, hk₁⟩ =
        β ⟨x * (sigmaRaw (p := p) s c₂)⁻¹, hk₂⟩ * α₀ n := by
      have hm := congrArg β hker_rel
      rw [map_mul, map_pow, elemAbelian_pow_p_eq_one, mul_one, map_mul] at hm
      exact hm
    have hstep1 :
        (QuotientGroup.mk (s := pushoutRelSubgroup p G m (mkAlpha γ))
          (c₂, γ c₂ * β ⟨x * (sigmaRaw (p := p) s c₂)⁻¹, hk₂⟩) :
            PushoutExt p G m (mkAlpha γ)) =
        QuotientGroup.mk (s := pushoutRelSubgroup p G m (mkAlpha γ))
          (c₁ * n.1, γ c₂ * β ⟨x * (sigmaRaw (p := p) s c₂)⁻¹, hk₂⟩) := by
      congr 1
      exact Prod.ext hc₂_eq rfl
    rw [hstep1, pushout_mk_mul_rel (mkAlpha γ) c₁ _ n]
    congr 1
    apply Prod.ext
    · rfl
    · change γ c₁ * β ⟨x * (sigmaRaw (p := p) s c₁)⁻¹, hk₁⟩ =
        γ c₂ * β ⟨x * (sigmaRaw (p := p) s c₂)⁻¹, hk₂⟩ * (α₀ n * (γ n.1)⁻¹)
      have hγ_c2 : γ c₂ = γ c₁ * γ n.1 := by rw [hc₂_eq, map_mul]
      rw [hbeta_rel, hγ_c2]
      exact comm_rel_two (γ c₁) (γ n.1) _ (α₀ n)
  let cOf : P → UnivCover p G := fun x =>
    Classical.choose (univCoverProj_surjective (p := p) G (f x))
  have hcOf : ∀ x : P, univCoverProj p G (cOf x) = f x := fun x =>
    Classical.choose_spec (univCoverProj_surjective (p := p) G (f x))
  have hkOf : ∀ x : P, x * (sigmaRaw (p := p) s (cOf x))⁻¹ ∈ f.ker := fun x => by
    change f (x * (sigmaRaw (p := p) s (cOf x))⁻¹) = 1
    rw [map_mul, map_inv, map_sigmaRaw hs, hcOf, mul_inv_cancel]
  let mkPsi : ∀ (γ : UnivCover p G →* ElemAbelian p m),
      P →* PushoutExt p G m (mkAlpha γ) := fun γ =>
    { toFun := fun x =>
        QuotientGroup.mk (s := pushoutRelSubgroup p G m (mkAlpha γ))
          (cOf x, γ (cOf x) * β ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩)
      map_one' := by
        have hwd := hpsi_wd γ 1 (cOf 1) 1 (hcOf 1)
          (by rw [map_one, map_one])
        rw [hwd]
        have h1 : (⟨(1 : P) * (sigmaRaw (p := p) s 1)⁻¹, by
            change f (1 * (sigmaRaw (p := p) s 1)⁻¹) = 1
            rw [sigmaRaw_one (p := p) s, inv_one, mul_one, map_one]⟩ : f.ker) = 1 := by
          apply Subtype.ext; simp [sigmaRaw_one (p := p) s]
        rw [h1, map_one, map_one, mul_one]
        rfl
      map_mul' := fun x y => by
        have hcxy : univCoverProj p G (cOf x * cOf y) = f (x * y) := by
          rw [map_mul, map_mul, hcOf, hcOf]
        have hwd := hpsi_wd γ (x * y) (cOf (x * y)) (cOf x * cOf y) (hcOf (x * y)) hcxy
        rw [hwd]
        obtain ⟨k, hk_pow⟩ := exists_ker_pow_p_of_sigmaRaw_mul (p := p) hs (cOf x) (cOf y)
        have hkxy : x * y * (sigmaRaw (p := p) s (cOf x * cOf y))⁻¹ ∈ f.ker := by
          change f (x * y * (sigmaRaw (p := p) s (cOf x * cOf y))⁻¹) = 1
          rw [map_mul, map_inv, map_sigmaRaw hs, hcxy, mul_inv_cancel]
        have hker_mul : (⟨x * y * (sigmaRaw (p := p) s (cOf x * cOf y))⁻¹, hkxy⟩ : f.ker) =
            ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩ *
              ⟨y * (sigmaRaw (p := p) s (cOf y))⁻¹, hkOf y⟩ * k ^ p := by
          apply Subtype.ext
          exact comm_rel_three x y _ _ _ _ hk_pow
        have hbeta_mul : β ⟨x * y * (sigmaRaw (p := p) s (cOf x * cOf y))⁻¹, hkxy⟩ =
            β ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩ *
              β ⟨y * (sigmaRaw (p := p) s (cOf y))⁻¹, hkOf y⟩ := by
          rw [hker_mul, map_mul, map_mul, map_pow, elemAbelian_pow_p_eq_one, mul_one]
        rw [← QuotientGroup.mk_mul]
        congr 1
        apply Prod.ext
        · rfl
        · change γ (cOf x * cOf y) * β ⟨x * y * (sigmaRaw (p := p) s (cOf x * cOf y))⁻¹, hkxy⟩ =
            (γ (cOf x) * β ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩) *
              (γ (cOf y) * β ⟨y * (sigmaRaw (p := p) s (cOf y))⁻¹, hkOf y⟩)
          rw [hbeta_mul, map_mul]
          exact mul_mul_mul_comm (γ (cOf x)) (γ (cOf y)) _ _ }
  let mkGamma : ∀ (α : univCoverKer p G →* ElemAbelian p m)
      (ψ : P →* PushoutExt p G m α),
      (pushoutProj α).comp ψ = f →
      (∀ k : f.ker, ψ k.1 = pushoutInr α (β k)) →
      (UnivCover p G →* ElemAbelian p m) := fun α ψ hcomp hker =>
    { toFun := fun c => Classical.choose (hgamma_exists α ψ hcomp c)
      map_one' := by
        apply hgamma_unique (α := α) (c := 1)
        have hspec := Classical.choose_spec (hgamma_exists α ψ hcomp 1)
        rw [← hspec, sigmaRaw_one (p := p) s, map_one]
        rfl
      map_mul' := fun c₁ c₂ => by
        apply hgamma_unique (α := α) (c := c₁ * c₂)
        have h12 := Classical.choose_spec (hgamma_exists α ψ hcomp (c₁ * c₂))
        have h1 := Classical.choose_spec (hgamma_exists α ψ hcomp c₁)
        have h2 := Classical.choose_spec (hgamma_exists α ψ hcomp c₂)
        obtain ⟨k, hk_pow⟩ := exists_ker_pow_p_of_sigmaRaw_mul (p := p) hs c₁ c₂
        have hpsi_k_p : ψ (k.1 ^ p) = 1 := by
          rw [map_pow, hker k, ← map_pow, elemAbelian_pow_p_eq_one, map_one]
        have hpsi_mul : ψ (sigmaRaw (p := p) s c₁) * ψ (sigmaRaw (p := p) s c₂) =
            ψ (sigmaRaw (p := p) s (c₁ * c₂)) := by
          rw [← map_mul, hk_pow, map_mul, hpsi_k_p, mul_one]
        have hprod :
            (QuotientGroup.mk (s := pushoutRelSubgroup p G m α)
              (c₁ * c₂, Classical.choose (hgamma_exists α ψ hcomp (c₁ * c₂))) :
                PushoutExt p G m α) =
            QuotientGroup.mk (s := pushoutRelSubgroup p G m α)
              (c₁, Classical.choose (hgamma_exists α ψ hcomp c₁)) *
            QuotientGroup.mk (s := pushoutRelSubgroup p G m α)
              (c₂, Classical.choose (hgamma_exists α ψ hcomp c₂)) := by
          calc _ = ψ (sigmaRaw (p := p) s (c₁ * c₂)) := h12.symm
            _ = ψ (sigmaRaw (p := p) s c₁) * ψ (sigmaRaw (p := p) s c₂) := hpsi_mul.symm
            _ = _ := (congrArg (· * _) h1).trans (congrArg (_ * ·) h2)
        rw [hprod, ← QuotientGroup.mk_mul]
        rfl }
  refine
    { toFun := fun ⟨⟨α, ψ⟩, hcomp, hker⟩ => mkGamma α ψ hcomp hker
      invFun := fun γ =>
        ⟨⟨mkAlpha γ, mkPsi γ⟩, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply MonoidHom.ext
    intro x
    change univCoverProj p G (cOf x) = f x
    exact hcOf x
  · intro k
    have hck : univCoverProj p G 1 = f k.1 := by
      rw [map_one]
      exact k.2.symm
    have hwd := hpsi_wd γ k.1 (cOf k.1) 1 (hcOf k.1) hck
    dsimp [mkPsi]
    rw [hwd]
    have hk_eq : (⟨k.1 * (sigmaRaw (p := p) s 1)⁻¹, by
        change f (k.1 * (sigmaRaw (p := p) s 1)⁻¹) = 1
        rw [sigmaRaw_one (p := p) s, inv_one, mul_one]; exact k.2⟩ : f.ker) = k := by
      apply Subtype.ext; simp [sigmaRaw_one (p := p) s]
    rw [hk_eq, map_one, one_mul]
    rfl
  · rintro ⟨⟨α, ψ⟩, hcomp, hker⟩
    let γ := mkGamma α ψ hcomp hker
    have hα_eq : mkAlpha γ = α := by
      apply MonoidHom.ext
      intro n
      have hspec : ψ (sigmaRaw (p := p) s n.1) =
          QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (n.1, γ n.1) :=
        Classical.choose_spec (hgamma_exists α ψ hcomp n.1)
      have hker_n : ψ (sigmaRaw (p := p) s n.1) = pushoutInr α (α₀ n) :=
        hker ⟨sigmaRaw (p := p) s n.1, hsigma_ker n⟩
      have hrel := pushout_mk_mul_rel α 1 (γ n.1) n
      rw [one_mul] at hrel
      have hinr_eq : pushoutInr α (α₀ n) = pushoutInr α (γ n.1 * α n) := by
        rw [← hker_n, hspec, hrel]; rfl
      have hv_eq : α₀ n = γ n.1 * α n := pushoutInr_injective α hinr_eq
      change α₀ n * (γ n.1)⁻¹ = α n
      rw [hv_eq, mul_comm (γ n.1), mul_inv_cancel_right]
    apply Subtype.ext
    refine sigma_hom_ext (E := fun α' => PushoutExt p G m α') hα_eq fun x => ?_
    have hspec_c : ψ (sigmaRaw (p := p) s (cOf x)) =
        QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (cOf x, γ (cOf x)) :=
      Classical.choose_spec (hgamma_exists α ψ hcomp (cOf x))
    have hker_x : ψ (x * (sigmaRaw (p := p) s (cOf x))⁻¹) =
        pushoutInr α (β ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩) :=
      hker ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩
    have hx_decomp : x = (x * (sigmaRaw (p := p) s (cOf x))⁻¹) * sigmaRaw (p := p) s (cOf x) := by
      rw [inv_mul_cancel_right]
    have hpsi_x : ψ x =
        QuotientGroup.mk (s := pushoutRelSubgroup p G m α)
          (cOf x, γ (cOf x) * β ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩) := by
      conv_lhs => rw [hx_decomp, map_mul, hker_x, hspec_c]
      change QuotientGroup.mk (s := pushoutRelSubgroup p G m α)
          ((1, β ⟨x * (sigmaRaw (p := p) s (cOf x))⁻¹, hkOf x⟩) * (cOf x, γ (cOf x))) = _
      congr 1
      apply Prod.ext
      · exact one_mul (cOf x)
      · exact mul_comm _ (γ (cOf x))
    rw [hpsi_x]
    dsimp [mkPsi]
    exact pushout_mk_heq hα_eq _
  · intro γ
    apply MonoidHom.ext
    intro c
    let α := mkAlpha γ
    let ψ := mkPsi γ
    have hcomp : (pushoutProj α).comp ψ = f := by
      apply MonoidHom.ext; intro x; exact hcOf x
    apply hgamma_unique (α := α) (c := c)
    change QuotientGroup.mk (s := pushoutRelSubgroup p G m α)
        (c, Classical.choose (hgamma_exists α ψ hcomp c)) =
      QuotientGroup.mk (s := pushoutRelSubgroup p G m α) (c, γ c)
    rw [← Classical.choose_spec (hgamma_exists α ψ hcomp c)]
    have hc_sig : univCoverProj p G c = f (sigmaRaw (p := p) s c) :=
      (map_sigmaRaw hs c).symm
    have hwd := hpsi_wd γ (sigmaRaw (p := p) s c) (cOf (sigmaRaw (p := p) s c)) c
      (hcOf (sigmaRaw (p := p) s c)) hc_sig
    dsimp [ψ, mkPsi]
    rw [hwd]
    have h1 : (⟨sigmaRaw (p := p) s c * (sigmaRaw (p := p) s c)⁻¹, by
        change f (sigmaRaw (p := p) s c * (sigmaRaw (p := p) s c)⁻¹) = 1
        rw [mul_inv_cancel, map_one]⟩ : f.ker) = 1 := by
      ext; simp
    rw [h1, map_one, mul_one]

/-- Explicit `Finset` of all group homomorphisms `A →* B` between finite groups. -/
noncomputable def homFinset (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] :
    Finset (A →* B) :=
  have _ : Finite (A →* B) := Finite.of_injective (⇑·) DFunLike.coe_injective
  @Finset.univ (A →* B) (Fintype.ofFinite (A →* B))

theorem card_homFinset (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] :
    (homFinset A B).card = Nat.card (A →* B) := by
  have _ : Finite (A →* B) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let ft : Fintype (A →* B) := Fintype.ofFinite (A →* B)
  change (@Finset.univ (A →* B) ft).card = Nat.card (A →* B)
  rw [Finset.card_univ, ← @Nat.card_eq_fintype_card (A →* B) ft]

/-- Explicit `Finset` of all surjective group homomorphisms `A →* B` between finite groups. -/
noncomputable def surjFinset (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] :
    Finset {f : A →* B // Function.Surjective f} :=
  have _ : Finite (A →* B) := Finite.of_injective (⇑·) DFunLike.coe_injective
  have _ : Finite {f : A →* B // Function.Surjective f} := Subtype.finite
  @Finset.univ {f : A →* B // Function.Surjective f}
    (Fintype.ofFinite {f : A →* B // Function.Surjective f})

/-- All-exponent universal pushout fiber identity: for every finite commutative group `P`,
`∑_{α : N →* V_m} |Surj(P, PushoutExt p G m α)|`
`  = |Hom(UnivCover p G, V_m)| · ∑_{f ∈ Surj(P, G)} |Surj(ker f, V_m)|`. -/
theorem sum_pushoutExt_surjCount_eq {p : ℕ} [Fact p.Prime]
    (G : Type) [CommGroup G] [Fintype G] (m : ℕ)
    (P : Type*) [CommGroup P] [Finite P] :
    ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
        surjCount P (PushoutExt p G m α) =
      Nat.card (UnivCover p G →* ElemAbelian p m) *
        ∑ f ∈ surjFinset P G, surjCount f.1.ker (ElemAbelian p m) := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let N := univCoverKer p G
  let V := ElemAbelian p m
  have _ : Finite (N →* V) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let ftHom : Fintype (N →* V) := Fintype.ofFinite (N →* V)
  have _ : ∀ α : (N →* V), Finite (P →* PushoutExt p G m α) := fun _ =>
    Finite.of_injective (⇑·) DFunLike.coe_injective
  let ftSurjE : ∀ α : (N →* V), Fintype {ψ : P →* PushoutExt p G m α // Function.Surjective ψ} :=
    fun _ => Fintype.ofFinite _
  have _ : Finite (P →* G) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let ftSurjG : Fintype {f : P →* G // Function.Surjective f} := Fintype.ofFinite _
  have _ : ∀ f : {f : P →* G // Function.Surjective f}, Finite (f.1.ker →* V) := fun _ =>
    Finite.of_injective (⇑·) DFunLike.coe_injective
  let ftSurjK : ∀ f : {f : P →* G // Function.Surjective f},
      Fintype {β : f.1.ker →* V // Function.Surjective β} := fun _ => Fintype.ofFinite _
  let Total := Σ α : (N →* V), {ψ : P →* PushoutExt p G m α // Function.Surjective ψ}
  let Base := Σ f : {f : P →* G // Function.Surjective f},
      {β : f.1.ker →* V // Function.Surjective β}
  have hL : ∑ α ∈ homFinset N V, surjCount P (PushoutExt p G m α) = Nat.card Total := by
    let _ : Fintype (N →* V) := ftHom
    let _ : ∀ α : (N →* V), Fintype {ψ : P →* PushoutExt p G m α // Function.Surjective ψ} :=
      ftSurjE
    change (∑ α ∈ @Finset.univ (N →* V) ftHom, surjCount P (PushoutExt p G m α)) = Nat.card Total
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun α _ =>
      @Nat.card_eq_fintype_card _ (ftSurjE α)
  have hR : ∑ f ∈ surjFinset P G, surjCount f.1.ker V = Nat.card Base := by
    let _ : Fintype {f : P →* G // Function.Surjective f} := ftSurjG
    let _ : ∀ f : {f : P →* G // Function.Surjective f},
        Fintype {β : f.1.ker →* V // Function.Surjective β} := ftSurjK
    change (∑ f ∈ @Finset.univ _ ftSurjG, surjCount f.1.ker V) = Nat.card Base
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun f _ =>
      @Nat.card_eq_fintype_card _ (ftSurjK f)
  rw [hL, hR]
  -- Two-step projection `Total → Base` avoiding any dependent `ker` transport
  let projF : Total → {f : P →* G // Function.Surjective f} := fun ⟨α, ⟨ψ, hψ⟩⟩ =>
    ⟨(pushoutProj α).comp ψ, ((pushout_surjective_iff ψ).mp hψ).1⟩
  let e1 : Total ≃ Σ f : {f : P →* G // Function.Surjective f}, {t : Total // projF t = f} :=
    (Equiv.sigmaFiberEquiv projF).symm
  let projBeta : ∀ (f : {f : P →* G // Function.Surjective f}),
      {t : Total // projF t = f} → {β : f.1.ker →* V // Function.Surjective β} :=
    fun f ⟨⟨α, ⟨ψ, hψ⟩⟩, htf⟩ =>
      have hcomp : (pushoutProj α).comp ψ = f.1 := congrArg Subtype.val htf
      have hk_mem : ∀ k : f.1.ker, ψ k.1 ∈ (pushoutProj α).ker := fun k => by
        change ((pushoutProj α).comp ψ) k.1 = 1
        rw [hcomp]
        exact k.2
      let βHom : f.1.ker →* V :=
        { toFun := fun k => Classical.choose ((mem_ker_pushoutProj_iff α (ψ k.1)).mp (hk_mem k))
          map_one' := by
            apply pushoutInr_injective α
            rw [Classical.choose_spec ((mem_ker_pushoutProj_iff α (ψ (1 : f.1.ker).1)).mp
              (hk_mem 1)), Subgroup.coe_one, map_one, map_one]
          map_mul' := fun k₁ k₂ => by
            apply pushoutInr_injective α
            rw [map_mul,
              Classical.choose_spec ((mem_ker_pushoutProj_iff α (ψ (k₁ * k₂).1)).mp
                (hk_mem (k₁ * k₂))),
              Subgroup.coe_mul, map_mul,
              Classical.choose_spec ((mem_ker_pushoutProj_iff α (ψ k₁.1)).mp (hk_mem k₁)),
              Classical.choose_spec ((mem_ker_pushoutProj_iff α (ψ k₂.1)).mp (hk_mem k₂))] }
      have hβ_surj : Function.Surjective βHom := fun v => by
        obtain ⟨k', hk'⟩ := ((pushout_surjective_iff ψ).mp hψ).2 v
        have hk_f : k'.1 ∈ f.1.ker := by
          change f.1 k'.1 = 1
          rw [← hcomp]
          exact k'.2
        refine ⟨⟨k'.1, hk_f⟩, ?_⟩
        apply pushoutInr_injective α
        have hspec := Classical.choose_spec
          ((mem_ker_pushoutProj_iff α (ψ k'.1)).mp (hk_mem ⟨k'.1, hk_f⟩))
        exact hspec.trans hk'
      ⟨βHom, hβ_surj⟩
  have hfiber : ∀ (f : {f : P →* G // Function.Surjective f})
      (β : {β : f.1.ker →* V // Function.Surjective β}),
      {u : {t : Total // projF t = f} // projBeta f u = β} ≃
        (UnivCover p G →* V) := fun f β =>
    let eUnpack : {u : {t : Total // projF t = f} // projBeta f u = β} ≃
        {pair : Σ α : (N →* V), (P →* PushoutExt p G m α) //
          (pushoutProj pair.1).comp pair.2 = f.1 ∧
            ∀ k : f.1.ker, pair.2 k.1 = pushoutInr pair.1 (β.1 k)} :=
      { toFun := fun ⟨⟨⟨α, ⟨ψ, hψ⟩⟩, htf⟩, huβ⟩ =>
          have hcomp : (pushoutProj α).comp ψ = f.1 := congrArg Subtype.val htf
          ⟨⟨α, ψ⟩, hcomp, fun k => by
            have hk_mem : ψ k.1 ∈ (pushoutProj α).ker := by
              change ((pushoutProj α).comp ψ) k.1 = 1; rw [hcomp]; exact k.2
            have hspec := Classical.choose_spec ((mem_ker_pushoutProj_iff α (ψ k.1)).mp hk_mem)
            have hβk : (projBeta f ⟨⟨α, ⟨ψ, hψ⟩⟩, htf⟩).1 k = β.1 k :=
              congrArg (fun b : {b : f.1.ker →* V // Function.Surjective b} => b.1 k) huβ
            exact hspec.symm.trans (congrArg (pushoutInr α) hβk)⟩
        invFun := fun ⟨⟨α, ψ⟩, hcomp, hker⟩ =>
          have hψ : Function.Surjective ψ :=
            (pushout_surjective_iff ψ).mpr ⟨hcomp.symm ▸ f.2, fun v => by
              obtain ⟨k, rfl⟩ := β.2 v
              have hk' : k.1 ∈ ((pushoutProj α).comp ψ).ker := by
                change ((pushoutProj α).comp ψ) k.1 = 1; rw [hcomp]; exact k.2
              exact ⟨⟨k.1, hk'⟩, hker k⟩⟩
          have htf : projF ⟨α, ⟨ψ, hψ⟩⟩ = f := Subtype.ext hcomp
          ⟨⟨⟨α, ⟨ψ, hψ⟩⟩, htf⟩, by
            apply Subtype.ext
            apply MonoidHom.ext
            intro k
            apply pushoutInr_injective α
            have hk_mem : ψ k.1 ∈ (pushoutProj α).ker := by
              change ((pushoutProj α).comp ψ) k.1 = 1; rw [hcomp]; exact k.2
            have hspec := Classical.choose_spec ((mem_ker_pushoutProj_iff α (ψ k.1)).mp hk_mem)
            exact hspec.trans (hker k)⟩
        left_inv := fun ⟨⟨⟨_, ⟨_, _⟩⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
    eUnpack.trans (pushoutFiberEquiv f.2 β.1)
  let eTotal : Total ≃ (UnivCover p G →* V) × Base :=
    calc Total
        ≃ Σ f : {f : P →* G // Function.Surjective f}, {t : Total // projF t = f} := e1
      _ ≃ Σ f : {f : P →* G // Function.Surjective f},
            Σ β : {β : f.1.ker →* V // Function.Surjective β},
              {u : {t : Total // projF t = f} // projBeta f u = β} :=
          Equiv.sigmaCongrRight fun f => (Equiv.sigmaFiberEquiv (projBeta f)).symm
      _ ≃ Σ f : {f : P →* G // Function.Surjective f},
            Σ _β : {β : f.1.ker →* V // Function.Surjective β}, (UnivCover p G →* V) :=
          Equiv.sigmaCongrRight fun f => Equiv.sigmaCongrRight fun β => hfiber f β
      _ ≃ (Σ b : Base, (UnivCover p G →* V)) := (Equiv.sigmaAssoc _).symm
      _ ≃ Base × (UnivCover p G →* V) := Equiv.sigmaEquivProd Base (UnivCover p G →* V)
      _ ≃ (UnivCover p G →* V) × Base := Equiv.prodComm _ _
  rw [Nat.card_congr eTotal, Nat.card_prod]

/-! ### Group-level `q`-Bonferroni sandwich and main moment-inversion theorem -/

open scoped Classical in
/-- Count of surjective homomorphisms `P ↠ G` with trivial kernel equals `|Aut(G)|` when `P ≃* G`
and `0` otherwise. -/
private theorem sum_ker_subsingleton_surj {P G : Type*} [Group P] [Group G]
    [Finite P] [Fintype G] :
    (∑ f ∈ surjFinset P G, (if Subsingleton f.1.ker then (1 : ℝ) else 0)) =
      if Nonempty (P ≃* G) then (Fintype.card (G ≃* G) : ℝ) else 0 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have _ : Finite (P →* G) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let ftSurj : Fintype {f : P →* G // Function.Surjective f} := Fintype.ofFinite _
  have hiff_inj : ∀ f : {f : P →* G // Function.Surjective f},
      Subsingleton f.1.ker ↔ Function.Injective f.1 := fun f => by
    constructor
    · intro hsub
      rw [injective_iff_map_eq_one]
      intro x hx
      have hk : (⟨x, hx⟩ : f.1.ker) = 1 := Subsingleton.elim _ _
      exact congrArg Subtype.val hk
    · intro hinj
      exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (hinj (hx.trans hy.symm))⟩
  split_ifs with hiso
  · obtain ⟨e₀⟩ := hiso
    have hcard_eq : Fintype.card P = Fintype.card G := Fintype.card_congr e₀.toEquiv
    have hall_sub : ∀ f : {f : P →* G // Function.Surjective f}, Subsingleton f.1.ker := fun f => by
      rw [hiff_inj]
      exact ((Fintype.bijective_iff_surjective_and_card f.1).mpr ⟨f.2, hcard_eq⟩).1
    have hsum : (∑ f ∈ surjFinset P G, (if Subsingleton f.1.ker then (1 : ℝ) else 0)) =
        (surjCount P G : ℝ) := by
      have h1 : ∀ f ∈ surjFinset P G,
          (if Subsingleton f.1.ker then (1 : ℝ) else 0) = 1 := fun f _ => by
        split_ifs with h
        · rfl
        · exact False.elim (h (hall_sub f))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
      congr 1
      change (@Finset.univ _ ftSurj).card = surjCount P G
      rw [Finset.card_univ, ← @Nat.card_eq_fintype_card _ ftSurj]
      rfl
    rw [hsum, surjCount_congr e₀ (MulEquiv.refl G), surjCount_self_eq_aut_card,
      Nat.card_eq_fintype_card]
  · refine Finset.sum_eq_zero fun f _ => ?_
    have hnot : ¬ Subsingleton f.1.ker := fun hsub =>
      hiso ⟨MulEquiv.ofBijective f.1 ⟨(hiff_inj f).mp hsub, f.2⟩⟩
    split_ifs
    rfl

/-- Normalized `m`-th pushout test-function evaluation on a finite commutative group `C`. -/
noncomputable def pushoutTestEval (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G]
    (m : ℕ) (C : Type*) [CommGroup C] [Finite C] : ℝ :=
  (eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) *
    ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
      (surjCount C (PushoutExt p G m α) : ℝ)

open scoped Classical in
/-- Pointwise `q`-Bonferroni sandwich on `|Aut(G)| · 1_{P ≃* G}` for every finite commutative
`p`-group `P` of arbitrary exponent and rank. -/
theorem pGroup_iso_indicator_sandwich {p : ℕ} [Fact p.Prime]
    (G : Type) [CommGroup G] [Fintype G] (m_k : ℕ)
    (P : Type*) [CommGroup P] [Finite P] (hP : IsPGroup p P) :
    let ind : ℝ := if Nonempty (P ≃* G) then (Fintype.card (G ≃* G) : ℝ) else 0
    ∑ m ∈ Finset.range (2 * m_k + 2), pushoutTestEval p G m P ≤ ind ∧
      ind ≤ ∑ m ∈ Finset.range (2 * m_k + 1), pushoutTestEval p G m P := by
  intro ind
  have hD_pos : ∀ m : ℕ, (0 : ℝ) < (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ) := fun m => by
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have _ : Finite (UnivCover p G →* ElemAbelian p m) :=
      Finite.of_injective (⇑·) DFunLike.coe_injective
    exact Nat.cast_pos.mpr Nat.card_pos
  have heval_eq : ∀ m : ℕ,
      pushoutTestEval p G m P =
        ∑ f ∈ surjFinset P G,
          (-1 : ℝ) ^ m * (p : ℝ) ^ triExp m *
            ((surjCount f.1.ker (ElemAbelian p m) : ℝ) /
              (Nat.card (ElemAbelian p m ≃* ElemAbelian p m) : ℝ)) := by
    intro m
    unfold pushoutTestEval eulerSeriesTerm
    have hsum_nat := sum_pushoutExt_surjCount_eq (p := p) G m P
    have hsum_real :
        (∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
            (surjCount P (PushoutExt p G m α) : ℝ)) =
          (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ) *
            ∑ f ∈ surjFinset P G, (surjCount f.1.ker (ElemAbelian p m) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hsum_real]
    have hD_ne : (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ) ≠ 0 := (hD_pos m).ne'
    have hcancel :
        ((-1 : ℝ) ^ m * (p : ℝ) ^ triExp m /
            (Nat.card (ElemAbelian p m ≃* ElemAbelian p m) : ℝ) /
            (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) *
          ((Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ) *
            ∑ f ∈ surjFinset P G, (surjCount f.1.ker (ElemAbelian p m) : ℝ)) =
        ((-1 : ℝ) ^ m * (p : ℝ) ^ triExp m /
            (Nat.card (ElemAbelian p m ≃* ElemAbelian p m) : ℝ)) *
          ∑ f ∈ surjFinset P G, (surjCount f.1.ker (ElemAbelian p m) : ℝ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hD_ne]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  have hind_eq : ind =
      ∑ f ∈ surjFinset P G, (if Subsingleton f.1.ker then (1 : ℝ) else 0) :=
    (sum_ker_subsingleton_surj (P := P) (G := G)).symm
  rw [hind_eq]
  have hker_p : ∀ f : {f : P →* G // Function.Surjective f}, IsPGroup p f.1.ker :=
    fun f k => by
      obtain ⟨r, hr⟩ := hP k.1
      exact ⟨r, Subtype.ext hr⟩
  constructor
  · rw [Finset.sum_congr rfl fun m _ => heval_eq m, Finset.sum_comm]
    refine Finset.sum_le_sum fun f _ => ?_
    exact (qBonferroni_group_sandwich f.1.ker (hker_p f) m_k).1
  · rw [Finset.sum_congr rfl fun m _ => heval_eq m, Finset.sum_comm]
    refine Finset.sum_le_sum fun f _ => ?_
    exact (qBonferroni_group_sandwich f.1.ker (hker_p f) m_k).2

/-- **Unconditional Moment-Inversion Theorem** (`0` `sorry`): if the average number of surjective
homomorphisms `Cl(𝓞_{ℚ(√d)}) →* H` converges to `1` for every finite abelian `p`-group `H` (`p` an
odd prime), then the empirical `p`-Sylow class-group distribution converges to the Cohen–Lenstra
probability measure `w_{p, 0}(G)` for every finite abelian `p`-group `G` (of arbitrary exponent and
rank). -/
theorem conjecture_of_surjection_moments (hmom : SurjectionMomentsConjecture) : Conjecture := by
  classical
  intro p hp hp2 G _ _ hG
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have haut_pos : (0 : ℝ) < (Fintype.card (G ≃* G) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Empirical average of the `m`-th pushout test function across `d ∈ imagQuadRadicands X`
  let avgTerm : ℕ → ℕ → ℝ := fun m X =>
    ((eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) /
        (Fintype.card (G ≃* G) : ℝ)) *
      ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
        imagQuadSurjMoment (PushoutExt p G m α) X
  -- Each `avgTerm m` converges to `eulerSeriesTerm p m / |Aut(G)|` as `X → ∞`
  have havg_tendsto : ∀ m : ℕ,
      Tendsto (avgTerm m) atTop
        (𝓝 (eulerSeriesTerm p m / (Fintype.card (G ≃* G) : ℝ))) := by
    intro m
    have _ : Finite (UnivCover p G →* ElemAbelian p m) :=
      Finite.of_injective (⇑·) DFunLike.coe_injective
    have hD_pos : (0 : ℝ) < (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hsum_lim :
        Tendsto
          (fun X : ℕ => ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
            imagQuadSurjMoment (PushoutExt p G m α) X)
          atTop
          (𝓝 (∑ _α ∈ homFinset (univCoverKer p G) (ElemAbelian p m), (1 : ℝ))) :=
      tendsto_finsetSum _ fun α _ =>
        hmom p hp hp2 (PushoutExt p G m α) (pushoutExt_isPGroup G hG m α)
    rw [Finset.sum_const, nsmul_one, card_homFinset,
      card_hom_univCoverKer_elemAbelian_eq] at hsum_lim
    have hconst_lim := hsum_lim.const_mul
      ((eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) /
        (Fintype.card (G ≃* G) : ℝ))
    have hlim_simp :
        ((eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) /
          (Fintype.card (G ≃* G) : ℝ)) *
          (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ) =
        eulerSeriesTerm p m / (Fintype.card (G ≃* G) : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hD_pos.ne']
    rwa [hlim_simp] at hconst_lim
  -- Pointwise sandwich of `imagQuadPSylowDensity p G X` for all `X ≥ 3` and all `k : ℕ`
  have hdensity_sandwich : ∀ (k : ℕ) {X : ℕ}, 3 ≤ X →
      ∑ m ∈ Finset.range (2 * k + 2), avgTerm m X ≤ imagQuadPSylowDensity p G X ∧
        imagQuadPSylowDensity p G X ≤ ∑ m ∈ Finset.range (2 * k + 1), avgTerm m X := by
    intro k X hX3
    have hcardX_pos : (0 : ℝ) < ((imagQuadRadicands X).card : ℝ) :=
      Nat.cast_pos.mpr (imagQuadRadicands_card_pos hX3)
    -- Relate `HasPSylowClassGroupIso p G d` and `pushoutTestEval` on each `d ∈ imagQuadRadicands X`
    have hd_sandwich : ∀ d ∈ imagQuadRadicands X,
        let ind_d : ℝ := if HasPSylowClassGroupIso p G d then (Fintype.card (G ≃* G) : ℝ) else 0
        (∑ m ∈ Finset.range (2 * k + 2),
          (eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) *
            ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
              (imagQuadClassSurjCount (PushoutExt p G m α) d : ℝ)) ≤ ind_d ∧
        ind_d ≤ (∑ m ∈ Finset.range (2 * k + 1),
          (eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) *
            ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
              (imagQuadClassSurjCount (PushoutExt p G m α) d : ℝ)) := by
      intro d hd_mem
      obtain ⟨hd_neg, hsf, _⟩ := (mem_imagQuadRadicands_iff X d).mp hd_mem
      let _ := imagQuadField_fact hd_neg
      let _ := imagQuadField_numberField hd_neg
      let Cd := ClassGroup (NumberField.RingOfIntegers (ImagQuadField d))
      obtain ⟨Pd⟩ : Nonempty (Sylow p Cd) := inferInstance
      have hPd_p : IsPGroup p Pd := Pd.isPGroup'
      have hiso_iff : HasPSylowClassGroupIso p G d ↔ Nonempty (Pd ≃* G) := by
        constructor
        · rintro ⟨_, _, Q, ⟨eQG⟩⟩
          exact ⟨(Pd.equiv Q).trans eQG⟩
        · rintro ⟨ePd⟩
          exact ⟨hd_neg, hsf, Pd, ⟨ePd⟩⟩
      have hsurj_eq : ∀ (m : ℕ) (α : univCoverKer p G →* ElemAbelian p m),
          imagQuadClassSurjCount (PushoutExt p G m α) d =
            surjCount Pd (PushoutExt p G m α) := by
        intro m α
        unfold imagQuadClassSurjCount
        simp only [hd_neg, ↓reduceDIte]
        exact pSylow_surjCount_eq Cd Pd (PushoutExt p G m α) (pushoutExt_isPGroup G hG m α)
      have hsand := pGroup_iso_indicator_sandwich (p := p) G k Pd hPd_p
      dsimp only at hsand ⊢
      have hind_eq :
          (if HasPSylowClassGroupIso p G d then (Fintype.card (G ≃* G) : ℝ) else 0) =
            (if Nonempty (Pd ≃* G) then (Fintype.card (G ≃* G) : ℝ) else 0) := by
        by_cases h : Nonempty (Pd ≃* G)
        · simp [h, hiso_iff.mpr h]
        · have h' : ¬ HasPSylowClassGroupIso p G d := fun hc => h (hiso_iff.mp hc)
          simp [h, h']
      have hterm_d : ∀ m : ℕ,
          (eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) *
            ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
              (imagQuadClassSurjCount (PushoutExt p G m α) d : ℝ) =
          pushoutTestEval p G m Pd := by
        intro m
        unfold pushoutTestEval
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hsurj_eq m α]
      rw [hind_eq]
      simp_rw [hterm_d]
      exact hsand
    -- Sum over `d ∈ imagQuadRadicands X` and divide by `|Aut(G)| · #(imagQuadRadicands X)`
    have hsum_ind :
        (∑ d ∈ imagQuadRadicands X,
          (if HasPSylowClassGroupIso p G d then (Fintype.card (G ≃* G) : ℝ) else 0)) /
          (((imagQuadRadicands X).card : ℝ) * (Fintype.card (G ≃* G) : ℝ)) =
        imagQuadPSylowDensity p G X := by
      unfold imagQuadPSylowDensity
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_div_mul_right _ _ haut_pos.ne']
    have hsum_term : ∀ R : ℕ,
        (∑ d ∈ imagQuadRadicands X,
          ∑ m ∈ Finset.range R,
            (eulerSeriesTerm p m / (Nat.card (UnivCover p G →* ElemAbelian p m) : ℝ)) *
              ∑ α ∈ homFinset (univCoverKer p G) (ElemAbelian p m),
                (imagQuadClassSurjCount (PushoutExt p G m α) d : ℝ)) /
          (((imagQuadRadicands X).card : ℝ) * (Fintype.card (G ≃* G) : ℝ)) =
        ∑ m ∈ Finset.range R, avgTerm m X := by
      intro R
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      dsimp [avgTerm, imagQuadSurjMoment]
      rw [← Finset.sum_div]
      ring
    have hdenom_pos : 0 < ((imagQuadRadicands X).card : ℝ) * (Fintype.card (G ≃* G) : ℝ) :=
      mul_pos hcardX_pos haut_pos
    constructor
    · rw [← hsum_term (2 * k + 2), ← hsum_ind]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun d hd => (hd_sandwich d hd).1) hdenom_pos.le
    · rw [← hsum_term (2 * k + 1), ← hsum_ind]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun d hd => (hd_sandwich d hd).2) hdenom_pos.le
  -- Epsilon-N squeeze using `tendsto_qBonferroni_euler`
  have heuler_weight :
      Tendsto
        (fun R : ℕ => (∑ m ∈ Finset.range R, eulerSeriesTerm p m) /
          (Fintype.card (G ≃* G) : ℝ))
        atTop (𝓝 (cohenLenstraWeight p G)) := by
    unfold cohenLenstraWeight
    exact tendsto_qBonferroni_euler.div_const (Fintype.card (G ≃* G) : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_R : ∀ᶠ R in atTop,
      |(∑ m ∈ Finset.range R, eulerSeriesTerm p m) / (Fintype.card (G ≃* G) : ℝ) -
        cohenLenstraWeight p G| < ε / 2 := by
    have hmetric := Metric.tendsto_atTop.mp heuler_weight (ε / 2) (half_pos hε)
    obtain ⟨R₀, hR₀⟩ := hmetric
    filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
    simpa [Real.dist_eq] using hR₀ R hR
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev_R
  let k : ℕ := R₀
  have hodd_close :
      |(∑ m ∈ Finset.range (2 * k + 1), eulerSeriesTerm p m) / (Fintype.card (G ≃* G) : ℝ) -
        cohenLenstraWeight p G| < ε / 2 := hR₀ (2 * k + 1) (by omega)
  have heven_close :
      |(∑ m ∈ Finset.range (2 * k + 2), eulerSeriesTerm p m) / (Fintype.card (G ≃* G) : ℝ) -
        cohenLenstraWeight p G| < ε / 2 := hR₀ (2 * k + 2) (by omega)
  have hlim_low :
      Tendsto (fun X : ℕ => ∑ m ∈ Finset.range (2 * k + 2), avgTerm m X)
        atTop (𝓝 ((∑ m ∈ Finset.range (2 * k + 2), eulerSeriesTerm p m) /
          (Fintype.card (G ≃* G) : ℝ))) := by
    rw [Finset.sum_div]
    exact tendsto_finsetSum _ fun m _ => havg_tendsto m
  have hlim_high :
      Tendsto (fun X : ℕ => ∑ m ∈ Finset.range (2 * k + 1), avgTerm m X)
        atTop (𝓝 ((∑ m ∈ Finset.range (2 * k + 1), eulerSeriesTerm p m) /
          (Fintype.card (G ≃* G) : ℝ))) := by
    rw [Finset.sum_div]
    exact tendsto_finsetSum _ fun m _ => havg_tendsto m
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hlim_low (ε / 2) (half_pos hε)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hlim_high (ε / 2) (half_pos hε)
  refine ⟨max 3 (max X₁ X₂), fun X hX => ?_⟩
  have hX3 : 3 ≤ X := (le_max_left 3 _).trans hX
  have hX_ge1 : X₁ ≤ X := ((le_max_left X₁ X₂).trans (le_max_right 3 _)).trans hX
  have hX_ge2 : X₂ ≤ X := ((le_max_right X₁ X₂).trans (le_max_right 3 _)).trans hX
  have hsandX := hdensity_sandwich k hX3
  have hlow_dist :
      |(∑ m ∈ Finset.range (2 * k + 2), avgTerm m X) -
        (∑ m ∈ Finset.range (2 * k + 2), eulerSeriesTerm p m) /
          (Fintype.card (G ≃* G) : ℝ)| < ε / 2 := by
    simpa [Real.dist_eq] using hX₁ X hX_ge1
  have hhigh_dist :
      |(∑ m ∈ Finset.range (2 * k + 1), avgTerm m X) -
        (∑ m ∈ Finset.range (2 * k + 1), eulerSeriesTerm p m) /
          (Fintype.card (G ≃* G) : ℝ)| < ε / 2 := by
    simpa [Real.dist_eq] using hX₂ X hX_ge2
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hodd_close heven_close hlow_dist hhigh_dist
  exact ⟨by linarith [hsandX.1, heven_close.1, hlow_dist.1],
    by linarith [hsandX.2, hodd_close.2, hhigh_dist.2]⟩

end TruthMines.CohenLenstraImaginaryQuadratic

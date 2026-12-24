module

public import TruthMines.Core.Geometry.EtaleMotives.FieldCohomology
public import TruthMines.Core.NumberTheory.PadicHodge.TateGenerator

/-!
# Bridge between `p`-adic Hodge Tate generators and étale `μ_{p^n}` sheaves

This module connects the compatible systems of `p`-power roots of unity in the tilt from Track 12.1
(`TruthMines.Core.NumberTheory.PadicHodge.Tilt` and `TateGenerator`) to the global sections of the
small étale sheaves `muSheaf` introduced in Track 12.2:

- `muPowTransition X m d : muSheaf X (m * d) ⟶ muSheaf X m`: the transition morphism raising
  sections to the `d`-th power, constructed from the universal property `isLimitMuSheaf`.
- `muTateGlobal X p`: the `p`-adic Tate module `lim_n H⁰_ét(X, μ_{p^n})` of compatible global
  sections of the étale sheaves `μ_{p^n}` on `X`.
- `tiltRootsEquivMuTateGlobal`: for any `p`-adically complete commutative ring `R : Type u` in
  which `p` is not a unit, the kernel of `untilt : (R♭)ˣ →* Rˣ` is additively isomorphic to
  `muTateGlobal (Spec (.of R)) p`.
- `isPrimitiveRoot_tiltRootsEquivMuTateGlobal`: a Tate generator `ε` (`IsTateGenerator ε`) maps
  to a compatible system whose `n`-th section in `H⁰_ét(Spec R, μ_{p^n})` corresponds to a
  primitive `p ^ n`-th root of unity in `R`.
- `exists_compatible_primitive_mu_sections_genericFiber` (and its `ℂ_[p]` instantiation
  `exists_compatible_primitive_mu_sections_padicComplex`): over any complete algebraically closed
  ultrametric extension `C` of `ℚ_[p]`, the Kummer sequence for `p ^ n` is short exact on
  `Spec C`, and `PadicHodge.exists_isTateGenerator` produces a compatible system of global sections
  of `μ_{p^n}` over `Spec C` whose `n`-th member is a primitive `p ^ n`-th root of unity in `C`
  and lies in the kernel of `kummerConnecting`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.NumberTheory.Arith.Local (integers charZero)

namespace TruthMines.Core.Geometry.EtaleMotives

/-! ### Transition maps and the Tate module of global sections of `μ_{p^n}` -/

/-- The morphism `μ_{m * d} ⟶ μ_m` of étale sheaves induced by raising to the `d`-th power. -/
noncomputable def muPowTransition (X : Scheme.{u}) (m d : ℕ) :
    muSheaf X (m * d) ⟶ muSheaf X m :=
  (isLimitMuSheaf X m).lift <| KernelFork.ofι (muToGm X (m * d) ≫ gmPowHom X d) <| by
    rw [Category.assoc]
    have hcomm : gmPowHom X d ≫ gmPowHom X m = gmPowHom X (m * d) := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      change m • (d • x) = (m * d) • x
      rw [mul_smul]
    rw [hcomm, muToGm_comp_gmPowHom]

@[simp]
lemma muPowTransition_comp_muToGm (X : Scheme.{u}) (m d : ℕ) :
    muPowTransition X m d ≫ muToGm X m = muToGm X (m * d) ≫ gmPowHom X d :=
  (isLimitMuSheaf X m).fac _ .zero

@[simp]
lemma muPowTransition_app_apply (X : Scheme.{u}) (m d : ℕ) (U : X.Etaleᵒᵖ)
    (ζ : Additive (rootsOfUnity (m * d) Γ(U.unop.left, ⊤))) :
    (((Additive.toMul
        ((muPowTransition X m d).hom.app U ζ :
          Additive (rootsOfUnity m Γ(U.unop.left, ⊤))) :
        rootsOfUnity m Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ)) =
      ((Additive.toMul ζ : rootsOfUnity (m * d) Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) ^ d := by
  have hfac := congrArg (fun φ : muSheaf X (m * d) ⟶ gmSheaf X ↦ φ.hom.app U ζ)
    (muPowTransition_comp_muToGm X m d)
  let u : Additive (Γ(U.unop.left, ⊤)ˣ) :=
    Additive.ofMul ((Additive.toMul ζ : rootsOfUnity (m * d) Γ(U.unop.left, ⊤)) :
      Γ(U.unop.left, ⊤)ˣ)
  have hpow : (gmPowHom X d).hom.app U u = Additive.ofMul (Additive.toMul u ^ d) :=
    gmPowHom_app_apply X d U u
  exact congrArg Additive.toMul (hfac.trans hpow)

/-- Global-sections transition homomorphism `H⁰_ét(X, μ_{p^(n+1)}) →+ H⁰_ét(X, μ_{p^n})` given by
raising to the `p`-th power. -/
noncomputable def muPowTransitionGlobal (X : Scheme.{u}) (p n : ℕ) :
    (muSheaf X (p ^ (n + 1))).obj.obj (op (terminalEtale X)) →+
      (muSheaf X (p ^ n)).obj.obj (op (terminalEtale X)) :=
  ((muPowTransition X (p ^ n) p).hom.app (op (terminalEtale X))).hom

lemma muPowTransitionGlobal_apply (X : Scheme.{u}) (p n : ℕ)
    (ζ : (muSheaf X (p ^ (n + 1))).obj.obj (op (terminalEtale X))) :
    (((Additive.toMul (muPowTransitionGlobal X p n ζ :
        Additive (rootsOfUnity (p ^ n) Γ(X, ⊤))) : rootsOfUnity (p ^ n) Γ(X, ⊤)) : Γ(X, ⊤)ˣ)) =
      ((Additive.toMul (ζ : Additive (rootsOfUnity (p ^ (n + 1)) Γ(X, ⊤))) :
        rootsOfUnity (p ^ (n + 1)) Γ(X, ⊤)) : Γ(X, ⊤)ˣ) ^ p :=
  muPowTransition_app_apply X (p ^ n) p (op (terminalEtale X)) ζ

/-- The `p`-adic Tate module of global sections `lim_n H⁰_ét(X, μ_{p^n})`, formed using the
transition homomorphisms `muPowTransitionGlobal X p n : H⁰_ét(X, μ_{p^(n+1)}) →+ H⁰_ét(X, μ_{p^n})`. -/
def muTateGlobal (X : Scheme.{u}) (p : ℕ) :
    AddSubgroup (∀ n : ℕ, (muSheaf X (p ^ n)).obj.obj (op (terminalEtale X))) where
  carrier := { s | ∀ n : ℕ, muPowTransitionGlobal X p n (s (n + 1)) = s n }
  zero_mem' n := map_zero (muPowTransitionGlobal X p n)
  add_mem' hs ht n := (map_add (muPowTransitionGlobal X p n) _ _).trans (congrArg₂ (· + ·) (hs n) (ht n))
  neg_mem' hs n := (map_neg (muPowTransitionGlobal X p n) _).trans (congrArg Neg.neg (hs n))

/-! ### Identification with `ker (untilt : (R♭)ˣ →* Rˣ)` -/

/-- Ring-isomorphism equivalence between `rootsOfUnity n R` and global sections of `μ_n` on
`Spec R`, via `Scheme.ΓSpecIso (.of R)`. -/
noncomputable def rootsOfUnityEquivMuGlobal (R : Type u) [CommRing R] (n : ℕ) :
    Additive (rootsOfUnity n R) ≃+
      (muSheaf (Spec (.of R)) n).obj.obj (op (terminalEtale (Spec (.of R)))) :=
  let iso : CommRingCat.of R ≅ Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).symm
  { toFun := fun ζ ↦
      Additive.ofMul (restrictRootsOfUnity iso.hom.hom n (Additive.toMul ζ))
    invFun := fun s ↦
      Additive.ofMul (restrictRootsOfUnity iso.inv.hom n (Additive.toMul s))
    left_inv := fun ζ ↦ by
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      change (iso.hom ≫ iso.inv).hom
        (((Additive.toMul ζ : rootsOfUnity n R) : Rˣ) : R) = _
      simp
    right_inv := fun s ↦ by
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      change (iso.inv ≫ iso.hom).hom
        (((Additive.toMul (s : Additive (rootsOfUnity n Γ(Spec (.of R), ⊤))) :
          rootsOfUnity n Γ(Spec (.of R), ⊤)) : Γ(Spec (.of R), ⊤)ˣ) : _) = _
      rw [iso.inv_hom_id]
      rfl
    map_add' := fun x y ↦ by
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact map_mul iso.hom.hom _ _ }

private lemma rootsOfUnityEquivMuGlobal_val (R : Type u) [CommRing R] (n : ℕ)
    (ζ : Additive (rootsOfUnity n R)) :
    (((Additive.toMul (rootsOfUnityEquivMuGlobal R n ζ :
        Additive (rootsOfUnity n Γ(Spec (.of R), ⊤))) :
      rootsOfUnity n Γ(Spec (.of R), ⊤)) : Γ(Spec (.of R), ⊤)ˣ) : Γ(Spec (.of R), ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
        (((Additive.toMul ζ : rootsOfUnity n R) : Rˣ) : R) :=
  rfl

private lemma rootsOfUnityEquivMuGlobal_symm_val (R : Type u) [CommRing R] (n : ℕ)
    (s : (muSheaf (Spec (.of R)) n).obj.obj (op (terminalEtale (Spec (.of R))))) :
    (((Additive.toMul ((rootsOfUnityEquivMuGlobal R n).symm s) : rootsOfUnity n R) : Rˣ) : R) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (((Additive.toMul (s : Additive (rootsOfUnity n Γ(Spec (.of R), ⊤))) :
          rootsOfUnity n Γ(Spec (.of R), ⊤)) : Γ(Spec (.of R), ⊤)ˣ) : Γ(Spec (.of R), ⊤)) :=
  rfl

private lemma muTateGlobal_symm_step {R : Type u} [CommRing R] {p : ℕ}
    (s : muTateGlobal (Spec (.of R)) p) (n : ℕ) :
    (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ (n + 1))).symm (s.1 (n + 1))) :
        rootsOfUnity (p ^ (n + 1)) R) : Rˣ) : R) ^ p =
      (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n)) :
        rootsOfUnity (p ^ n) R) : Rˣ) : R) := by
  have h1 := rootsOfUnityEquivMuGlobal_symm_val R (p ^ (n + 1)) (s.1 (n + 1))
  have h2 := rootsOfUnityEquivMuGlobal_symm_val R (p ^ n) (s.1 n)
  rw [h1, h2, ← map_pow, ← Units.val_pow_eq_pow_val, ← muPowTransitionGlobal_apply]
  exact congrArg (fun t ↦ (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (((Additive.toMul (t : Additive (rootsOfUnity (p ^ n) Γ(Spec (.of R), ⊤))) :
      rootsOfUnity (p ^ n) Γ(Spec (.of R), ⊤)) : Γ(Spec (.of R), ⊤)ˣ) : Γ(Spec (.of R), ⊤)))
    (s.2 n)

lemma muPowTransitionGlobal_rootsOfUnityEquivMuGlobal_eq {R : Type u} [CommRing R] {p : ℕ}
    (f : ∀ n : ℕ, rootsOfUnity (p ^ n) R)
    (hf : ∀ n : ℕ, ((f (n + 1) : Rˣ) : R) ^ p = ((f n : Rˣ) : R)) (n : ℕ) :
    muPowTransitionGlobal (Spec (.of R)) p n
        (rootsOfUnityEquivMuGlobal R (p ^ (n + 1)) (Additive.ofMul (f (n + 1)))) =
      rootsOfUnityEquivMuGlobal R (p ^ n) (Additive.ofMul (f n)) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  have hstep := congrArg Units.val (muPowTransitionGlobal_apply (Spec (.of R)) p n
    (rootsOfUnityEquivMuGlobal R (p ^ (n + 1)) (Additive.ofMul (f (n + 1)))))
  rw [Units.val_pow_eq_pow_val, rootsOfUnityEquivMuGlobal_val] at hstep
  exact hstep.trans <| by
    change (Scheme.ΓSpecIso (.of R)).inv.hom ((f (n + 1) : Rˣ) : R) ^ p =
      (Scheme.ΓSpecIso (.of R)).inv.hom ((f n : Rˣ) : R)
    rw [← map_pow, hf n]

/-- Functorial pushforward on `muTateGlobal` induced by a ring homomorphism `φ : R →+* S`. -/
noncomputable def muTateGlobalMap {R S : Type u} [CommRing R] [CommRing S] (p : ℕ)
    (φ : R →+* S) :
    muTateGlobal (Spec (.of R)) p →+ muTateGlobal (Spec (.of S)) p where
  toFun s :=
    ⟨fun n ↦ rootsOfUnityEquivMuGlobal S (p ^ n)
        (Additive.ofMul (restrictRootsOfUnity φ (p ^ n)
          (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n))))),
      fun n ↦ muPowTransitionGlobal_rootsOfUnityEquivMuGlobal_eq
        (fun k ↦ restrictRootsOfUnity φ (p ^ k)
          (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ k)).symm (s.1 k))))
        (fun k ↦ by
          change φ _ ^ p = φ _
          rw [← map_pow, muTateGlobal_symm_step s k]) n⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    change rootsOfUnityEquivMuGlobal S (p ^ n)
      (Additive.ofMul (restrictRootsOfUnity φ (p ^ n)
        (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm 0)))) = 0
    rw [map_zero, toMul_zero, map_one, ofMul_one, map_zero]
  map_add' s t := by
    apply Subtype.ext
    funext n
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have hsum :
        rootsOfUnityEquivMuGlobal S (p ^ n)
            (Additive.ofMul (restrictRootsOfUnity φ (p ^ n)
              (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n + t.1 n))))) =
          rootsOfUnityEquivMuGlobal S (p ^ n)
              (Additive.ofMul (restrictRootsOfUnity φ (p ^ n)
                (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n))))) +
            rootsOfUnityEquivMuGlobal S (p ^ n)
              (Additive.ofMul (restrictRootsOfUnity φ (p ^ n)
                (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (t.1 n))))) := by
      rw [map_add, toMul_add, map_mul, ofMul_mul, map_add]
    exact congrArg (fun x : (muSheaf (Spec (.of S)) (p ^ n)).obj.obj (op (terminalEtale (Spec (.of S)))) ↦
      (((Additive.toMul (x : Additive (rootsOfUnity (p ^ n) Γ(Spec (.of S), ⊤))) :
        rootsOfUnity (p ^ n) Γ(Spec (.of S), ⊤)) : Γ(Spec (.of S), ⊤)ˣ) : Γ(Spec (.of S), ⊤))) hsum

lemma muTateGlobalMap_apply_val {R S : Type u} [CommRing R] [CommRing S] (p : ℕ)
    (φ : R →+* S) (s : muTateGlobal (Spec (.of R)) p) (n : ℕ) :
    (((Additive.toMul ((rootsOfUnityEquivMuGlobal S (p ^ n)).symm
        ((muTateGlobalMap p φ s).1 n)) :
      rootsOfUnity (p ^ n) S) : Sˣ) : S) =
      φ (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n)) :
        rootsOfUnity (p ^ n) R) : Rˣ) : R) := by
  change (((Additive.toMul ((rootsOfUnityEquivMuGlobal S (p ^ n)).symm
      (rootsOfUnityEquivMuGlobal S (p ^ n)
        (Additive.ofMul (restrictRootsOfUnity φ (p ^ n)
          (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n))))))) :
      rootsOfUnity (p ^ n) S) : Sˣ) : S) = _
  rw [(rootsOfUnityEquivMuGlobal S (p ^ n)).symm_apply_apply]
  rfl

section TiltBridge

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The group homomorphism `unitsUntilt : (R♭)ˣ →* Rˣ` induced by `PreTilt.untilt`. -/
noncomputable def unitsUntilt (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    (PreTilt R p)ˣ →* Rˣ :=
  Units.map (PreTilt.untilt (O := R) (p := p))

/-- Every element `ε : PreTilt R p` with `ε.untilt = 1` is a unit of `PreTilt R p`, and thus lies
in `ker (unitsUntilt R p)`. -/
noncomputable def unitOfUntiltEqOne {ε : PreTilt R p} (hε : ε.untilt = 1) :
    (unitsUntilt R p).ker :=
  let hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  let g : ℕ → R := fun n ↦ untiltRoot n ε ^ (p ^ n - 1)
  have hg : ∀ n, g (n + 1) ^ p = g n := by
    intro n
    have hpow : untiltRoot n ε ^ p ^ n = 1 := (untiltRoot_pow n ε).trans hε
    have hexp : p ^ (n + 1) - 1 = p ^ n * (p - 1) + (p ^ n - 1) := by
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
      have h2 : p ^ (n + 1) = p ^ n * (p - 1) + p ^ n := by
        rw [pow_succ, ← Nat.mul_add_one, Nat.sub_add_cancel hp]
      omega
    change (untiltRoot (n + 1) ε ^ (p ^ (n + 1) - 1)) ^ p = untiltRoot n ε ^ (p ^ n - 1)
    rw [← pow_mul, mul_comm, pow_mul, untiltRoot_succ_pow, hexp, pow_add, pow_mul, hpow,
      one_pow, one_mul]
  let hδ_ex := exists_coeff_eq_of_roots g hg
  let δ : PreTilt R p := hδ_ex.choose
  have hδ : ∀ n, PreTilt.coeff n δ = Ideal.Quotient.mk _ (g n) := hδ_ex.choose_spec
  have hmul : ε * δ = 1 := ext_untiltRoot fun n ↦ by
    rw [map_mul, map_one, untiltRoot_eq_of_coeff_eq hg hδ n]
    change untiltRoot n ε * untiltRoot n ε ^ (p ^ n - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n p (Fact.out : p.Prime).pos)]
    exact (untiltRoot_pow n ε).trans hε
  ⟨⟨ε, δ, hmul, by rw [mul_comm, hmul]⟩, Units.ext hε⟩

noncomputable def tiltToRoot (ε : (unitsUntilt R p).ker) (n : ℕ) :
    rootsOfUnity (p ^ n) R :=
  let u : Rˣ := Units.map (untiltRoot n : PreTilt R p →* R) (ε.1 : (PreTilt R p)ˣ)
  ⟨u, (mem_rootsOfUnity (p ^ n) u).mpr <| by
    apply Units.ext
    change untiltRoot n (ε.1 : PreTilt R p) ^ p ^ n = 1
    rw [untiltRoot_pow]
    exact congrArg Units.val ε.2⟩

noncomputable def tiltRootsToMuTateGlobal (R : Type u) [CommRing R] (p : ℕ)
    [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    Additive (unitsUntilt R p).ker →+ muTateGlobal (Spec (.of R)) p where
  toFun ε :=
    ⟨fun n ↦ rootsOfUnityEquivMuGlobal R (p ^ n) (Additive.ofMul (tiltToRoot (Additive.toMul ε) n)),
      fun n ↦ muPowTransitionGlobal_rootsOfUnityEquivMuGlobal_eq
        (tiltToRoot (Additive.toMul ε))
        (fun k ↦ untiltRoot_succ_pow k ((Additive.toMul ε).1 : PreTilt R p)) n⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change (Scheme.ΓSpecIso (.of R)).inv.hom (untiltRoot n (1 : PreTilt R p)) = 1
    simp
  map_add' a b := by
    apply Subtype.ext
    funext n
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have hsum :
        rootsOfUnityEquivMuGlobal R (p ^ n)
            (Additive.ofMul (tiltToRoot (Additive.toMul (a + b)) n)) =
          rootsOfUnityEquivMuGlobal R (p ^ n) (Additive.ofMul (tiltToRoot (Additive.toMul a) n)) +
            rootsOfUnityEquivMuGlobal R (p ^ n) (Additive.ofMul (tiltToRoot (Additive.toMul b) n)) := by
      rw [← map_add]
      congr 1
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact map_mul (untiltRoot n) _ _
    exact congrArg (fun t : (muSheaf (Spec (.of R)) (p ^ n)).obj.obj (op (terminalEtale (Spec (.of R)))) ↦
      (((Additive.toMul (t : Additive (rootsOfUnity (p ^ n) Γ(Spec (.of R), ⊤))) :
        rootsOfUnity (p ^ n) Γ(Spec (.of R), ⊤)) : Γ(Spec (.of R), ⊤)ˣ) : Γ(Spec (.of R), ⊤))) hsum

/-- **Bridge between `PadicHodge.PreTilt` and étale `μ_{p^n}` sheaves**:
for any `p`-adically complete commutative ring `R : Type u` in which `p` is not a unit,
`ker (untilt : (R♭)ˣ →* Rˣ)` is canonically isomorphic to the `p`-adic Tate module of global
sections `lim_n H⁰_ét(Spec R, μ_{p^n})`. -/
noncomputable def tiltRootsEquivMuTateGlobal (R : Type u) [CommRing R] (p : ℕ)
    [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    Additive (unitsUntilt R p).ker ≃+ muTateGlobal (Spec (.of R)) p :=
  AddEquiv.ofBijective (tiltRootsToMuTateGlobal R p) <| by
    constructor
    · intro a b hab
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      apply ext_untiltRoot
      intro n
      have h := congrArg
        (fun s : muTateGlobal (Spec (.of R)) p ↦
          (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n)) :
            rootsOfUnity (p ^ n) R) : Rˣ) : R))
        hab
      simpa [tiltRootsToMuTateGlobal, tiltToRoot] using h
    · intro s
      let f : ℕ → R := fun n ↦
        (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm (s.1 n)) :
          rootsOfUnity (p ^ n) R) : Rˣ) : R)
      have hf : ∀ n, f (n + 1) ^ p = f n := muTateGlobal_symm_step s
      obtain ⟨ε, hε⟩ := exists_coeff_eq_of_roots f hf
      have hε0 : ε.untilt = 1 := by
        rw [← untiltRoot_zero, untiltRoot_eq_of_coeff_eq hf hε 0]
        have h0 :
            (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ 0)).symm (s.1 0)) :
              rootsOfUnity (p ^ 0) R) : Rˣ)) ^ p ^ 0 = 1 :=
          (mem_rootsOfUnity (p ^ 0) _).mp
            (Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ 0)).symm (s.1 0))).2
        simpa [f] using congrArg Units.val h0
      refine ⟨Additive.ofMul (unitOfUntiltEqOne hε0), ?_⟩
      apply Subtype.ext
      funext n
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      change (((Additive.toMul (rootsOfUnityEquivMuGlobal R (p ^ n)
          (Additive.ofMul (tiltToRoot (unitOfUntiltEqOne hε0) n))) :
          rootsOfUnity (p ^ n) Γ(Spec (.of R), ⊤)) : Γ(Spec (.of R), ⊤)ˣ) : Γ(Spec (.of R), ⊤)) = _
      rw [rootsOfUnityEquivMuGlobal_val]
      change (Scheme.ΓSpecIso (.of R)).inv.hom (untiltRoot n ε) = _
      rw [untiltRoot_eq_of_coeff_eq hf hε n]
      rw [show f n = (Scheme.ΓSpecIso (.of R)).hom.hom
          (((Additive.toMul (s.1 n : Additive (rootsOfUnity (p ^ n) Γ(Spec (.of R), ⊤))) :
            rootsOfUnity (p ^ n) Γ(Spec (.of R), ⊤)) : Γ(Spec (.of R), ⊤)ˣ) : Γ(Spec (.of R), ⊤)) from
        rootsOfUnityEquivMuGlobal_symm_val R (p ^ n) (s.1 n)]
      change ((Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv).hom _ = _
      rw [(Scheme.ΓSpecIso (.of R)).hom_inv_id]
      rfl

/-- Pulling back the `n`-th étale sheaf section of `tiltRootsEquivMuTateGlobal` via
`rootsOfUnityEquivMuGlobal.symm` recovers `untiltRoot n`. -/
@[simp]
lemma tiltRootsEquivMuTateGlobal_component (ε : (unitsUntilt R p).ker) (n : ℕ) :
    (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm
        ((tiltRootsEquivMuTateGlobal R p (Additive.ofMul ε)).1 n)) :
      rootsOfUnity (p ^ n) R) : Rˣ) : R) = untiltRoot n (ε.1 : PreTilt R p) := by
  have h1 : (tiltRootsEquivMuTateGlobal R p (Additive.ofMul ε)).1 n =
      rootsOfUnityEquivMuGlobal R (p ^ n) (Additive.ofMul (tiltToRoot ε n)) := rfl
  rw [h1, (rootsOfUnityEquivMuGlobal R (p ^ n)).symm_apply_apply]
  rfl

/-- A Tate generator `ε` (`PadicHodge.IsTateGenerator ε`) induces a compatible system of global
sections of `μ_{p^n}` on `Spec R` whose `n`-th member corresponds to a primitive `p ^ n`-th root of
unity in `R`. -/
theorem isPrimitiveRoot_tiltRootsEquivMuTateGlobal {ε : PreTilt R p} (hε : IsTateGenerator ε)
    (n : ℕ) :
    IsPrimitiveRoot
      (((Additive.toMul ((rootsOfUnityEquivMuGlobal R (p ^ n)).symm
          ((tiltRootsEquivMuTateGlobal R p
            (Additive.ofMul (unitOfUntiltEqOne hε.untilt_eq_one))).1 n)) :
        rootsOfUnity (p ^ n) R) : Rˣ) : R) (p ^ n) := by
  rw [tiltRootsEquivMuTateGlobal_component]
  exact hε n

end TiltBridge

/-! ### Generic-fiber instantiation over complete algebraically closed extensions of `ℚ_[p]` -/

/-- Over any complete algebraically closed ultrametric extension `C` of `ℚ_[p]`, the Kummer
sequence for `p ^ n` is short exact on `Spec C`, and `PadicHodge.exists_isTateGenerator` produces
a compatible system `s ∈ lim_n H⁰_ét(Spec C, μ_{p^n})` (pushed forward from `Spec (integers C)`
via `tiltRootsEquivMuTateGlobal`) whose `n`-th component is a primitive `p ^ n`-th root of unity
in `C` and maps into `ker (kummerConnecting)`. -/
theorem exists_compatible_primitive_mu_sections_genericFiber
    (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
    [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C] :
    ∃ (s : muTateGlobal (Spec (.of C)) p),
      ∀ n : ℕ,
        ∃ (hn : IsUnit ((p ^ n : ℕ) : Γ(Spec (.of C), ⊤))),
          (kummerShortComplex (Spec (.of C)) (p ^ n)).ShortExact ∧
          IsPrimitiveRoot
            (((Additive.toMul ((rootsOfUnityEquivMuGlobal C (p ^ n)).symm (s.1 n)) :
              rootsOfUnity (p ^ n) C) : Cˣ) : C) (p ^ n) ∧
          kummerConnecting (Spec (.of C)) (p ^ n) hn
            ((muToGm (Spec (.of C)) (p ^ n)).hom.app (op (terminalEtale (Spec (.of C)))) (s.1 n)) = 0 := by
  have hp : (p : ℕ).Prime := Fact.out
  have : CharZero C := charZero p C
  obtain ⟨ε, hε⟩ := exists_isTateGenerator p C
  let sInt : muTateGlobal (Spec (.of (integers C))) p :=
    tiltRootsEquivMuTateGlobal (integers C) p (Additive.ofMul (unitOfUntiltEqOne hε.untilt_eq_one))
  let s : muTateGlobal (Spec (.of C)) p :=
    muTateGlobalMap p (integers C).subtype sInt
  refine ⟨s, fun n ↦ ?_⟩
  have hne : ((p ^ n : ℕ) : C) ≠ 0 := by
    exact_mod_cast pow_ne_zero n hp.ne_zero
  have hn : IsUnit ((p ^ n : ℕ) : Γ(Spec (.of C), ⊤)) := isUnit_spec_natCast C (p ^ n) hne
  refine ⟨hn, kummerShortComplex_shortExact (Spec (.of C)) (p ^ n) hn, ?_, ?_⟩
  · have hval :
        (((Additive.toMul ((rootsOfUnityEquivMuGlobal C (p ^ n)).symm (s.1 n)) :
          rootsOfUnity (p ^ n) C) : Cˣ) : C) =
        ((untiltRoot n ε : integers C) : C) := by
      rw [muTateGlobalMap_apply_val p (integers C).subtype sInt n,
        tiltRootsEquivMuTateGlobal_component]
      rfl
    rw [hval]
    exact (hε n).map_of_injective (f := (integers C).subtype) Subtype.coe_injective
  · exact @Subsingleton.elim _ (subsingleton_etaleH1_mu_of_isSepClosed C (p ^ n)) _ _

/-- Concrete `ℂ_[p]` witness of `exists_compatible_primitive_mu_sections_genericFiber`. -/
theorem exists_compatible_primitive_mu_sections_padicComplex (p : ℕ) [Fact p.Prime] :
    ∃ (s : muTateGlobal (Spec (.of ℂ_[p])) p),
      ∀ n : ℕ,
        ∃ (hn : IsUnit ((p ^ n : ℕ) : Γ(Spec (.of ℂ_[p]), ⊤))),
          (kummerShortComplex (Spec (.of ℂ_[p])) (p ^ n)).ShortExact ∧
          IsPrimitiveRoot
            (((Additive.toMul ((rootsOfUnityEquivMuGlobal ℂ_[p] (p ^ n)).symm (s.1 n)) :
              rootsOfUnity (p ^ n) ℂ_[p]) : ℂ_[p]ˣ) : ℂ_[p]) (p ^ n) ∧
          kummerConnecting (Spec (.of ℂ_[p])) (p ^ n) hn
            ((muToGm (Spec (.of ℂ_[p])) (p ^ n)).hom.app (op (terminalEtale (Spec (.of ℂ_[p]))))
              (s.1 n)) = 0 :=
  exists_compatible_primitive_mu_sections_genericFiber p ℂ_[p]

end TruthMines.Core.Geometry.EtaleMotives

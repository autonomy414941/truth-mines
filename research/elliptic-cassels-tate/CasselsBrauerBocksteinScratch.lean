import CasselsRationalCircleTorsionScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

set_option autoImplicit false
noncomputable section

namespace CasselsBrauerBocksteinScratch

open CasselsRationalCircleTorsionScratch CategoryTheory groupCohomology Rep

variable (G : Type) [Group G]

private abbrev tr (V : Type) [AddCommGroup V] := Rep.trivial ℤ G V

private def trMap {V W : Type} [AddCommGroup V] [AddCommGroup W] (f : V →ₗ[ℤ] W) :
    tr G V ⟶ tr G W :=
  Rep.ofHom ⟨f,fun g => by
    rw [Rep.trivial_ρ,Rep.trivial_ρ,LinearMap.id_comp,LinearMap.comp_id]⟩

private def inclusion : tr G ℤ ⟶ tr G ℚ :=
  trMap G (Int.castAddHom ℚ).toIntLinearMap

private def projection : tr G ℚ ⟶ tr G rationalModIntegers :=
  trMap G rationalClass.toIntLinearMap

/-- The canonical character coefficient sequence is a genuine exact
sequence of native representations with trivial actions. -/
def rationalCoefficientSequence : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (inclusion G) (projection G) (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro n
    change rationalClass (n : ℚ) = 0
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨n,by simp⟩)

theorem rationalCoefficientSequence_shortExact :
    (rationalCoefficientSequence G).ShortExact := by
  let S := rationalCoefficientSequence G
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    have he : Function.Exact (fun n : ℤ => (n : ℚ)) rationalClass := by
      intro r
      exact (QuotientAddGroup.eq_zero_iff r).trans (by
        simp only [AddSubgroup.mem_zmultiples_iff,zsmul_one,Set.mem_range])
    exact he
  · apply (Rep.mono_iff_injective _).2
    exact (Int.cast_injective : Function.Injective (fun n : ℤ => (n : ℚ)))
  · exact (Rep.epi_iff_surjective _).2
      (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)))

private def characterCocycle (χ : G →* Multiplicative rationalModIntegers) :
    cocycles₁ (tr G rationalModIntegers) :=
  ⟨fun g => (χ g).toAdd, (mem_cocycles₁_iff _).2 fun g h => by
    change (χ (g*h)).toAdd = (χ h).toAdd + (χ g).toAdd
    rw [map_mul]
    exact add_comm _ _⟩

private def boundLinear :
    ↥(cocycles₁ (tr G rationalModIntegers)) →ₗ[ℤ] H2 (tr G ℤ) :=
  (δ (rationalCoefficientSequence_shortExact G) 1 2 rfl).hom.comp
    (H1π (tr G rationalModIntegers)).hom

/-- Taking the boundary of a character into `ℚ/ℤ` is multiplicative
in the character and additive in cohomology; this is the map used by the
cyclic-algebra construction. -/
def characterBoundary :
    (G →* Multiplicative rationalModIntegers) →* Multiplicative (H2 (tr G ℤ)) where
  toFun χ := Multiplicative.ofAdd (boundLinear G (characterCocycle G χ))
  map_one' := by
    have h : characterCocycle G (1 : G →* Multiplicative rationalModIntegers) = 0 := by
      ext g
      rfl
    change Multiplicative.ofAdd (boundLinear G (characterCocycle G 1)) = _
    rw [h,map_zero]
    rfl
  map_mul' χ ψ := by
    have h : characterCocycle G (χ*ψ) = characterCocycle G χ + characterCocycle G ψ := by
      ext g
      rfl
    change Multiplicative.ofAdd (boundLinear G (characterCocycle G (χ*ψ))) = _
    rw [h,map_add]
    rfl

/-- On a specific rational lift this is the actual integer carry
cocycle. Mathlib's connecting homomorphism supplies both the cocycle law
and the independence of the rational lift. -/
theorem characterBoundary_from_carry (χ : G →* Multiplicative rationalModIntegers)
    (lift : G → ℚ) (hLift : ∀ g, rationalClass (lift g) = (χ g).toAdd)
    (carry : G × G → ℤ)
    (hcarry : ∀ g h, (carry (g,h) : ℚ) = lift h - lift (g*h) + lift g) :
    ∃ d : cocycles₂ (tr G ℤ), (∀ g h, d (g,h) = carry (g,h)) ∧
      (characterBoundary G χ).toAdd = H2π (tr G ℤ) d := by
  let S := rationalCoefficientSequence G
  let z := characterCocycle G χ
  have hl : S.g.hom ∘ lift = z := funext hLift
  have hc : S.f.hom ∘ carry = d₁₂ S.X₂ lift := by
    funext p
    exact hcarry p.1 p.2
  let hS := rationalCoefficientSequence_shortExact G
  let d : cocycles₂ (tr G ℤ) := ⟨carry,mem_cocycles₂_of_comp_eq_d₁₂ hS hc⟩
  exact ⟨d,fun _ _ => rfl,δ₁_apply hS z lift hl carry hc⟩

private theorem character_has_integer_carry (χ : G →* Multiplicative rationalModIntegers) :
    ∃ lift : G → ℚ, (∀ g, rationalClass (lift g) = (χ g).toAdd) ∧
      ∃ c : G × G → ℤ, ∀ g h, (c (g,h) : ℚ) = lift h - lift (g*h) + lift g := by
  have h (g : G) : ∃ r, rationalClass r = (χ g).toAdd :=
    QuotientAddGroup.mk'_surjective _ _
  choose lift hl using h
  have hInt (p : G × G) :
      ∃ n : ℤ, (n : ℚ) = lift p.2 - lift (p.1*p.2) + lift p.1 := by
    have hw : rationalClass (lift p.2 - lift (p.1*p.2) + lift p.1) = 0 := by
      rw [map_add,map_sub,hl,hl,hl,map_mul]
      change (χ p.2).toAdd - ((χ p.1).toAdd + (χ p.2).toAdd) + (χ p.1).toAdd = 0
      abel
    simpa only [zsmul_one] using
      (AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hw))
  choose carry hCarry using hInt
  exact ⟨lift,hl,carry,fun g h => hCarry (g,h)⟩

private def restrictTrivial {H : Type} [Group H] (f : H →* G) (V : Type)
    [AddCommGroup V] :
    Rep.res f (tr G V) ⟶ tr H V :=
  Rep.ofHom ⟨LinearMap.id,fun _ => rfl⟩

/-- Natural restriction of the integer Bockstein along the actual
native cohomology morphism. A rational lift and its integer carry
can be restricted without a compatibility condition on choices. -/
theorem characterBoundary_restrict {H : Type} [Group H] (f : H →* G)
    (χ : G →* Multiplicative rationalModIntegers) :
    (characterBoundary H (χ.comp f)).toAdd =
      groupCohomology.map f (restrictTrivial G f ℤ) 2 (characterBoundary G χ).toAdd := by
  obtain ⟨lift,hl,c,hc⟩ := character_has_integer_carry G χ
  obtain ⟨z,hz,ha⟩ := characterBoundary_from_carry G χ lift hl c hc
  let cH := fun p : H × H => c (f p.1,f p.2)
  have hC (g h : H) : (cH (g,h) : ℚ) = lift (f h) - lift (f (g*h)) + lift (f g) := by
    rw [map_mul]
    exact hc (f g) (f h)
  obtain ⟨zH,hzH,haH⟩ := characterBoundary_from_carry H (χ.comp f) (lift ∘ f)
    (fun g => hl (f g)) cH hC
  rw [haH,ha,H2π_comp_map_apply]
  congr 1
  apply cocycles₂_ext
  intro g h
  change zH (g,h) = z (f g,f h)
  rw [hzH,hz]

/-- Coefficient change along the invariant scalar, on Mathlib's actual
representation and group cohomology. -/
def invariantScalar (A : Rep ℤ G) (a : A) (ha : ∀ g, A.ρ g a = a) :
    tr G ℤ ⟶ A :=
  Rep.ofHom ⟨LinearMap.toSpanSingleton ℤ A a,fun g => by
    apply LinearMap.ext
    intro n
    simp only [LinearMap.comp_apply,Representation.trivial_apply,LinearMap.toSpanSingleton_apply]
    rw [(A.ρ g).map_smul,ha]⟩

def characterBrauer (A : Rep ℤ G) (a : A) (ha : ∀ g, A.ρ g a = a) :
    (G →* Multiplicative rationalModIntegers) →* Multiplicative (H2 A) :=
  ((groupCohomology.functor ℤ G 2).map (invariantScalar G A a ha)).hom.toAddMonoidHom
    |>.toMultiplicative |>.comp (characterBoundary G)

private theorem invariantScalar_restrict {H : Type} [Group H] (f : H →* G)
    {A : Rep ℤ G} {B : Rep ℤ H} (φ : Rep.res f A ⟶ B)
    (a : A) (ha : ∀ g, A.ρ g a = a) (hb : ∀ g, B.ρ g (φ.hom a) = φ.hom a) :
    ((Rep.resFunctor f).map (invariantScalar G A a ha) ≫ φ) =
      restrictTrivial G f ℤ ≫ invariantScalar H B (φ.hom a) hb := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro j
  let j₀ : ℤ := j
  change φ.hom (LinearMap.toSpanSingleton ℤ A a j₀) =
    LinearMap.toSpanSingleton ℤ B (φ.hom a) j₀
  simp only [LinearMap.toSpanSingleton_apply]
  exact φ.hom.toLinearMap.map_smul j₀ a

/-- Cyclic-character cohomology classes are natural under restriction
and an equivariant coefficient map. This compares the classes in the
actual native H² groups on both sides. -/
theorem characterBrauer_restrict {H : Type} [Group H] (f : H →* G)
    {A : Rep ℤ G} {B : Rep ℤ H} (φ : Rep.res f A ⟶ B)
    (χ : G →* Multiplicative rationalModIntegers)
    (a : A) (ha : ∀ g, A.ρ g a = a) (hb : ∀ g, B.ρ g (φ.hom a) = φ.hom a) :
    groupCohomology.map f φ 2 (characterBrauer G A a ha χ).toAdd =
      (characterBrauer H B (φ.hom a) hb (χ.comp f)).toAdd := by
  let P := tr G ℤ
  let Q := tr H ℤ
  let e := invariantScalar G A a ha
  let e' := invariantScalar H B (φ.hom a) hb
  let p := restrictTrivial G f ℤ
  let x : H2 P := (characterBoundary G χ).toAdd
  have hχ : (characterBoundary H (χ.comp f)).toAdd = groupCohomology.map f p 2 x :=
    characterBoundary_restrict G f χ
  change (groupCohomology.map (MonoidHom.id G) e 2 ≫ groupCohomology.map f φ 2) x =
    groupCohomology.map (MonoidHom.id H) e' 2 (characterBoundary H (χ.comp f)).toAdd
  rw [hχ]
  have h₁ := groupCohomology.map_comp (A := P) (B := A) (C := B) (MonoidHom.id G) f e φ 2
  have h₂ := groupCohomology.map_comp (A := P) (B := Q) (C := B) f (MonoidHom.id H) p e' 2
  change groupCohomology.map f ((Rep.resFunctor f).map e ≫ φ) 2 = _ at h₁
  change groupCohomology.map f (p ≫ e') 2 =
    groupCohomology.map f p 2 ≫ groupCohomology.map (MonoidHom.id H) e' 2 at h₂
  rw [← h₁,invariantScalar_restrict G f φ a ha hb,h₂] <;> rfl

#print axioms rationalCoefficientSequence_shortExact
#print axioms characterBoundary_from_carry
#print axioms characterBoundary_restrict
#print axioms characterBrauer
#print axioms characterBrauer_restrict

end CasselsBrauerBocksteinScratch

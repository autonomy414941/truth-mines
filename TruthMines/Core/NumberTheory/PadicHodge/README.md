# Fontaine's period rings

First modules of the `padic-hodge-and-motives` track. The rings are Mathlib's: the tilt `PreTilt`, Fontaine's map
`WittVector.fontaineTheta`, and the period rings `BDeRhamPlus` and `BDeRham`, which Mathlib defines and leaves without
structure theorems. The ring of integers `integers C` and its `p`-adic completeness come from
[Arith/Local](../Arith/Local).

**Main result** (Fontaine). Let `C` be a complete, algebraically closed, ultrametric extension of `ℚ_p`, for instance `ℂ_p`,
with ring of integers `𝒪`. Choose a compatible system `p♭` of `p`-power roots of `p`, and put `ξ = [p♭] - p`.
Then `ξ` generates the kernel of `θ : W(𝒪♭) → 𝒪`. The ring `B_dR⁺` is a discrete valuation ring with uniformizer `ξ` and
residue field `C`, complete for its maximal ideal, and `B_dR` is its field of fractions.

**The period `t`** (Fontaine). Let `ε = (1, ζ_p, ζ_{p²}, …)` be a compatible system of primitive `p`-power roots of unity in
`𝒪`. Then `t = log [ε]` converges in `B_dR⁺` and is a uniformizer, so `B_dR = B_dR⁺[1/t]`. For `C = ℂ_p` the absolute Galois
group of `ℚ_p` acts on `B_dR⁺`, and `g t = χ(g) t`, where `χ` is the cyclotomic character.

**Galois invariants of `ℂ_p`** (Tate, Sen, Ax). Let `K` be an intermediate field of `ℚ̄_p / ℚ_p`. The elements of `ℂ_p` fixed by
`Gal(ℚ̄_p/K)` are those of the completion of `K`. If `K` is finite over `ℚ_p` and `n ≠ 0`, then `x = 0` is the only element of `ℂ_p`
with `g x = χ(g)^n x` for all `g` in `Gal(ℚ̄_p/K)`.

**Galois invariants of `B_dR`** (Fontaine). The inclusion `ℚ̄_p → ℂ_p` lifts uniquely to a homomorphism of `ℚ_p`-algebras
`ℚ̄_p → B_dR⁺`. If `K` is finite over `ℚ_p`, the elements of `B_dR` fixed by `Gal(ℚ̄_p/K)` are those of `K`.

**Admissible representations** (Fontaine). Let `B` be a domain with an `E`-linear action of a group `G`, such that
`(Frac B)^G = B^G` and every `b ≠ 0` with a `G`-stable line `E b` is a unit. By a criterion of Fontaine, `B` is then
`(E, G)`-regular. (His definition is more general and also covers rings which are not domains; they are not treated here.)
Let `F = B^G` (a field), and `V` a finite-dimensional representation of `G` over `E`. Put `D_B(V) = (B ⊗ V)^G`. Then
`dim_F D_B(V) ≤ dim_E V`, with equality if and only if `B ⊗_F D_B(V) → B ⊗_E V` is bijective. In that case `V` is called
`B`-admissible. Subrepresentations, quotients, tensor products and duals of admissible representations are admissible. For
`B = B_dR`, `E = ℚ_p` and `G = Gal(ℚ̄_p/K)` with `K` finite over `ℚ_p`, this gives the vector space `D_dR(V)` over `K`, and
the de Rham representations. The Tate twists `ℚ_p(n)` are de Rham.

**De Rham representations are Hodge–Tate** (Fontaine). Let `B_HT = ℂ_p[t, t⁻¹]`, with `g t = χ(g) t`, and let `K` be finite over
`ℚ_p`. The elements of `B_HT` fixed by `Gal(ℚ̄_p/K)` are those of `K`, and `B_HT` is a regular ring. The `B_HT`-admissible
representations are called Hodge–Tate. For every `V`, `dim_K D_dR(V) ≤ dim_K D_HT(V)`, so de Rham representations are Hodge–Tate.

**The crystalline period ring `A_cris`** (Fontaine). Let `ξ` be a generator of the kernel of `θ : W(𝒪♭) → 𝒪`. The elements
`∑ a_n ξ^n / n!` of `B_dR⁺`, where `a_n ∈ W(𝒪♭)` tends to `0` `p`-adically, form a subring `A_cris`. It is `p`-adically complete, and it
is the completed divided power envelope of `ker θ`: it has divided powers on the kernel of `θ : A_cris → 𝒪`, and the following universal
property: a homomorphism `f` from `W(𝒪♭)` to a `p`-adically complete ring `S`, which maps `ker θ` to an ideal with divided powers `γ`,
extends uniquely to a homomorphism `A_cris → S` which maps `w^n / n!` to `γ_n (f w)` for `w ∈ ker θ`. The Frobenius endomorphism of
`W(𝒪♭)` extends uniquely to `A_cris`, and for `C = ℂ_p` it commutes with the Galois group.

**The ring `B_cris` and crystalline representations** (Fontaine). The period `t` is an element of `A_cris`, and `φ(t) = p t`. The ring
`B_cris = A_cris[1/t]` is a subring of `B_dR`, independent of the choice of `t`, on which `φ` and the Galois group act. The elements of
`B_cris` fixed by the absolute Galois group of `ℚ_p` are those of `ℚ_p`. For `K` finite over `ℚ_p`, the `B_cris`-admissible
representations of `Gal(ℚ̄_p/K)` are called crystalline. Crystalline representations are de Rham, and the Tate twists `ℚ_p(n)` are
crystalline.

**The semistable period ring `B_st`** (Fontaine). For `C = ℂ_p`, set `u = log([p♭]/p) = log(1 + ξ/p)` in the
actual de Rham period ring, using the same compatible roots of `p` as above. This element is transcendental over
the fraction field of `B_cris`. Thus the subalgebra `B_st = B_cris[u] ⊂ B_dR` is a polynomial
algebra over `B_cris` once the compatible roots are fixed. The subalgebra itself is independent of that choice.
It carries the Galois action of `B_dR`, Frobenius extending crystalline Frobenius with
`φ(u) = p u`, and the monodromy derivation `N = -d/du`. Frobenius and monodromy commute with Galois, and
`N φ = p φ N`. Here we use the negative-derivative convention; Brinon–Conrad §9.2 instead uses the positive sign.
The sequence `0 → B_cris → B_st → B_st → 0` with last map `N` is exact.
For every finite `K/ℚ_p`, the fixed ring is `B_st^{G_K} = B_cris^{G_K} = K ∩ B_cris`. The actual invariant
period module `D_st(V) = (B_st ⊗ V)^{G_K}` has crystalline periods exactly as its monodromy kernel.
The induced Frobenius of the actual fixed field is an automorphism; the Frobenius actions on both invariant
period modules are semilinear over it and satisfy the same `N φ = p φ N` relation on `D_st`.
Crystalline representations are precisely the semistable representations with zero monodromy on their
actual invariant periods, and semistable representations are de Rham. The converse descends the comparison
map along evaluation at zero in the actual polynomial presentation.

**The crystalline fundamental exact sequences** (Fontaine; [Fontaine–Ouyang, §6.2, Theorems 6.25(3) and 6.26(5)](https://mahalex.net/teaching/seminars/cristalline/Fontaine-Ouyang%20Theory%20of%20p-adic%20Galois%20representations.pdf#page=187)).
For every prime `p`, including `p = 2`, and every integer `r`, the actual Hodge filtration
`Fil^r B_cris = B_cris ∩ t^r B_dR⁺` over `ℂ_p` gives the exact sequence
`0 → ℚ_p(r) → Fil^r B_cris → B_cris → 0` with last map `φ/p^r - 1` (the negative of the alternative convention `1 - φ/p^r`)
and first map multiplication by `t^r` (using the cyclotomic scalar trivialization of the Tate line). With `B_e = (B_cris)^{φ=1}`, one consequently obtains
`0 → ℚ_p → B_e → B_dR/B_dR⁺ → 0` using the actual subring and additive quotient.
Both sequences have injective first maps, exact middle terms, surjective last maps and are Galois-equivariant
(the actual restricted representations, cyclotomic action on the Tate line and the induced representation on the de Rham quotient).
The crystalline filtration pulls back the existing Hodge–Tate/de Rham filtration and restricts to the existing integral filtration.
The integral proof uses actual divided powers, inhomogeneous Frobenius equations on the tilt and Witt vectors,
p-adic lifting in `A_cris` (for every integral b and nonnegative r, one obtains a filtered x satisfying
`φ(x) = p^r (x+b)`, not a map integral on the entire filtration), and all-weight estimates for the simultaneous Frobenius filtration.
This is independent of the Colmez–Fontaine admissibility theorem.

In the table, `R` is a commutative ring which is `p`-adically complete (and separated) and in which `p` is not a unit. These
hypotheses hold in every statement about the tilt `R♭ = PreTilt R p`, about `θ` and about `B_dR⁺`, and the table lists only the
additional ones. `C` is an ultrametric normed field extension of `ℚ_p`, and `𝒪 = integers C` is its ring of integers.

| Module | Main results |
| --- | --- |
| [Tilt.lean](Tilt.lean) | Untilts of `p`-power roots (`untiltRoot`); if `R` is a domain, then so is `R♭` (`isDomain_preTilt`); if `R` is an integrally closed domain, then divisibility in `R♭` is divisibility of untilts (`dvd_iff_untilt_dvd`), and if moreover the untilt of `ϖ` is associated to `p`, then `ϖ` generates the kernel of `R♭ → R/p` (`ker_coeff_zero_eq_span`) |
| [ThetaKernel.lean](ThetaKernel.lean) | If `R` is an integrally closed domain and `p ≠ 0` in `R`, an element of `ker θ` whose reduction has untilt associated to `p` generates `ker θ` (`ker_fontaineTheta_eq_span_of_associated`); the case `[ϖ] - p`, where `ϖ` has untilt `p` (`ker_fontaineTheta_eq_span_teichmuller_sub`) |
| [PrincipalCompletion.lean](PrincipalCompletion.lean) | A domain complete along a nonzero principal maximal ideal is a discrete valuation ring; so is the completion of a domain along a nonzero principal maximal ideal (`isDiscreteValuationRing_adicCompletion`) |
| [BDeRham.lean](BDeRham.lean) | Under the hypotheses below: the extension of `θ` to `B_dR⁺` (`thetaDeRham`), its kernel, the discrete valuation ring `B_dR⁺`, its residue field (`residueFieldEquiv`), and its field of fractions `B_dR` (`isFractionRing_bDeRham`) |
| [AlgebraicallyClosed.lean](AlgebraicallyClosed.lean) | `𝒪[1/p] = C`; if `C` is algebraically closed, then Frobenius is surjective on `𝒪/p`, and if `C` is also complete, then so is the untilt `𝒪♭ → 𝒪` |
| [PadicComplex.lean](PadicComplex.lean) | The main result for `integers C`, and for Mathlib's `𝓞_ℂ_[p]` (`isDiscreteValuationRing_bDeRhamPlus_padicComplexInt`, `residueFieldEquivPadicComplexInt`) |
| [Functoriality.lean](Functoriality.lean) | A ring homomorphism `R → S` induces maps of tilts, of `W(R♭)` and of `B_dR⁺` (`bDeRhamPlusMap`), compatible with `θ` (`thetaDeRham_map`); a monoid acting on `R` acts on `B_dR⁺`, and `θ` is equivariant (`thetaDeRham_smul`) |
| [PadicStructure.lean](PadicStructure.lean) | `B_dR⁺` is a `ℚ_p`-algebra; the induced maps are `ℚ_p`-linear (`bDeRhamPlusMap_algebraMap`), and for `R = 𝒪` with `C` complete, `θ : B_dR⁺ → C` is a map of `ℚ_p`-algebras (`thetaDeRham_algebraMap_padic`) |
| [AdicLogarithm.lean](AdicLogarithm.lean) | For a `ℚ`-algebra complete for an ideal `I`: the logarithm on `1 + I` (`adicLog`), `log (u v) = log u + log v` (`adicLog_mul`), and `log u ≡ u - 1` modulo `I²` (`adicLog_sub_mem`) |
| [TateGenerator.lean](TateGenerator.lean) | Compatible systems of primitive `p`-power roots of unity (`IsTateGenerator`); they exist in `𝒪` if `C` is complete and algebraically closed (`exists_isTateGenerator`); for `C` complete and such a system `ε` in `𝒪`, `ω = 1 + [ε^{1/p}] + ⋯ + [ε^{1/p}]^(p-1)` generates `ker θ` (`ker_fontaineTheta_eq_span_cyclotomicOmega`) |
| [CyclotomicPeriod.lean](CyclotomicPeriod.lean) | For `C` complete and algebraically closed: `log [ε]` for `ε♯ = 1` (`periodLog`); for a generator `ε` of the Tate module `t = log [ε]` is a uniformizer of `B_dR⁺` (`irreducible_periodLog`), and `B_dR = B_dR⁺[1/t]` (`isLocalizationAway_periodLog`) |
| [GaloisPeriod.lean](GaloisPeriod.lean) | For `C` complete and algebraically closed, `ε ↦ log [ε]` is `ℤ_p`-linear (`periodLog_eq_algebraMap_mul`); **`g t = χ(g) t`** for `C = ℂ_p` (`smul_periodLog`, `exists_irreducible_smul_eq_cyc_mul`) |
| [AxApproximation.lean](AxApproximation.lean) | Ax's theorem, for an algebraic closure `L` of a field `K` of characteristic `0` with a Galois-invariant ultrametric norm and `\|p\| < 1`: if the conjugates of `x ∈ L` are at distance at most `Δ` from `x`, some `a ∈ K` has `\|x - a\| ≤ \|p\|^(-p/(p-1)²) Δ` (`exists_norm_sub_algebraMap_le`) |
| [AxSenTate.lean](AxSenTate.lean) | **The Ax–Sen–Tate theorem**: for `K` complete, of characteristic `0` and residue characteristic `p`, the elements of the completed algebraic closure fixed by the Galois group are those of `K` (`forall_smul_eq_iff_mem_range_algebraMap`); in `ℂ_p`, the elements fixed by `Gal(ℚ̄_p/K)` are those of the completion of `K`, for every intermediate field `K` (`mem_completed_iff`, `mem_completed_fixedField_iff`), and those of `K` if `K` is finite over `ℚ_p` (`mem_range_algebraMap_iff`) |
| [CyclotomicTrace.lean](CyclotomicTrace.lean) | The normalized trace to `ℚ_p` satisfies `\|tr y\| ≤ p \|y\|` on `ℚ_p(ζ)`, for `ζ` of any order `p^(n+1)` (`norm_normalizedTrace_le`) |
| [TateInvariants.lean](TateInvariants.lean) | **Tate's theorem**: for `K` finite over `ℚ_p` and `n ≠ 0`, an element `x` of `ℂ_p` with `g x = χ(g)^n x` for all `g ∈ Gal(ℚ̄_p/K)` is `0` (`eq_zero_of_forall_mem_fixingSubgroup_smul_eq`) |
| [AlgebraicSection.lean](AlgebraicSection.lean) | For a `k`-algebra complete for an ideal `I`, homomorphisms from a separable algebraic extension of `k` to `A/I` lift uniquely to `A` (`exists_algHom_comp_eq_of_isAdicComplete`, `algHom_ext_of_isAdicComplete`); the embedding `ℚ̄_p → B_dR⁺` (`algebraicSection`, `eq_algebraicSection`), which commutes with the Galois group (`smul_algebraicSection`) |
| [DeRhamInvariants.lean](DeRhamInvariants.lean) | The field `B_dR` with the action of the Galois group; **`B_dR^{G_K} = K`** for `K` finite over `ℚ_p` (`forall_smul_eq_iff_mem_image_algebraicSection`) |
| [RegularRing.lean](RegularRing.lean) | `(E, G)`-regular rings, for domains (`IsRegularRing`), for instance fields; `D_B(V)` (`periodModule`); the comparison map `B ⊗ D_B(V) → B ⊗ V` is injective (`periodComparison_injective`), and `dim D_B(V) ≤ dim V` (`finrank_periodModule_le`) |
| [Admissible.lean](Admissible.lean) | **Fontaine's criterion**: `V` is `B`-admissible if and only if `dim D_B(V) = dim V` (`isAdmissible_iff_finrank_eq`); `D_B` is left exact (`periodModuleMap_injective`, `exact_periodModuleMap`); subrepresentations and quotients of an admissible representation are admissible, and `D_B` is exact on them (`IsAdmissible.of_exact`); tensor products and duals (`IsAdmissible.tprod`, `IsAdmissible.dual`); for an equivariant homomorphism `B → B'`, a `B`-admissible representation is `B'`-admissible (`IsAdmissible.of_algebraMap`) |
| [DeRhamRepresentation.lean](DeRhamRepresentation.lean) | For `K` finite over `ℚ_p`: `D_dR(V)` (`deRhamModule`) and **`dim_K D_dR(V) ≤ dim V`** (`finrank_deRhamModule_le`); de Rham representations are the `B_dR`-admissible ones (`IsDeRham`), and are characterized by equality (`isDeRham_iff_finrank_eq`); the powers of the cyclotomic character are de Rham (`isDeRham_of_forall_apply_eq_cyc_zpow_smul`) |
| [HodgeTateRing.lean](HodgeTateRing.lean) | The ring `B_HT` (`BHodgeTate`) with the action of the Galois group; for `K` finite over `ℚ_p`, **`B_HT^{G_K} = K`** (`BHodgeTate.forall_smul_eq_iff`), and `B_HT` is regular (`BHodgeTate.isRegularRing`) |
| [GradedComparison.lean](GradedComparison.lean) | Let `B` have a separated, exhaustive, decreasing filtration by subspaces stable under `G`, and let `B'` contain its graded pieces, equivariantly, as independent subspaces; for instance, `B'` is the graded ring. If `D_B(V)` and `D_B'(V)` are finite-dimensional, then `dim D_B(V) ≤ dim D_B'(V)` (`finrank_periodModule_le_of_filtration`) |
| [HodgeTate.lean](HodgeTate.lean) | For `K` finite over `ℚ_p`: `D_HT(V)` (`hodgeTateModule`), Hodge–Tate representations (`IsHodgeTate`), `dim_K D_dR(V) ≤ dim_K D_HT(V)` (`finrank_deRhamModule_le_finrank_hodgeTateModule`); **de Rham representations are Hodge–Tate** (`IsDeRham.isHodgeTate`) |
| [AdicSum.lean](AdicSum.lean) | Convergent series for the adic topology of an explicit ideal (`HasAdicSum`): existence, uniqueness, Cauchy products |
| [DividedPowerCompletion.lean](DividedPowerCompletion.lean) | For `A → B` and `ξ ∈ A` with the properties of `W(𝒪♭) → B_dR⁺` (`IsDivPowBase`): the ring of the sums `∑ a_n ξ^n / n!` in `B` with `a_n → 0` `p`-adically (`divPowCompletion`). If `B` is complete for `(ξ)`, it is `p`-adically separated (`isHausdorff_divPowCompletion`); if moreover `A` is `p`-adically complete, it is `p`-adically complete (`isPrecomplete_divPowCompletion`) |
| [DividedPowerUniversal.lean](DividedPowerUniversal.lean) | For the same `A → B` and `ξ`, with `B` a domain complete for `(ξ)`: the relations between the coefficients of these sums (`HasDivPowSum.exists_isAdicNull_of_zero`); the universal property of this ring (`existsUnique_ringHom_of_dividedPowers`); its divided powers, if moreover `A` is `p`-adically complete and `p` is prime (`divPowIdealDividedPowers`) |
| [CrystallineRing.lean](CrystallineRing.lean) | For `C` complete and algebraically closed: the ring `A_cris` (`ACris`), complete for the `p`-adic topology (`isAdicComplete_aCris`); **`A_cris` is the completed divided power envelope of `ker θ`** (`existsUnique_aCris_ringHom`); the Frobenius endomorphism (`frobeniusACris`), which commutes with the Galois group (`frobeniusACris_smul`) |
| [CrystallinePeriod.lean](CrystallinePeriod.lean) | For `ε` in the Tate module, `log [ε]` is an element of `A_cris` (`periodLog_mem_aCris`), and **`φ(log [ε]) = p log [ε]`** (`frobeniusACris_periodLog`); it is a multiple of `t` by an element of `ℤ_p` (`IsTateGenerator.exists_periodLog_eq`) |
| [BCris.lean](BCris.lean) | The ring `B_cris = A_cris[1/t]` in `B_dR` (`BCris`, `isLocalizationAway_tCris`), independent of the choice of `t` (`mem_bCris_iff`); its Frobenius endomorphism (`frobeniusBCris`), which commutes with the Galois group (`frobeniusBCris_smul`); **the elements of `B_cris` fixed by the absolute Galois group of `ℚ_p` are those of `ℚ_p`** (`forall_smul_eq_iff_bCris`) |
| [CrystallineRepresentation.lean](CrystallineRepresentation.lean) | For `K` finite over `ℚ_p`: `B_cris^{G_K} = K ∩ B_cris` (`isInvariant_bCris`), `D_cris(V)` (`crystallineModule`), crystalline representations (`IsCrystalline`); **crystalline representations are de Rham** (`IsCrystalline.isDeRham`); the powers of the cyclotomic character are crystalline (`isCrystalline_of_forall_apply_eq_cyc_zpow_smul`) |
| [BoundedPeriodSeries.lean](BoundedPeriodSeries.lean) | The actual bounded series ring `W(𝒪♭)[[ξ/p]] ⊂ B_dR⁺` (`boundedPeriodRing`); `A_cris` lies in this ring (`aCris_le_boundedPeriodRing`); separation and division by uniformizer powers |
| [SemistableLogarithm.lean](SemistableLogarithm.lean) | The actual logarithm `u = log([p♭]/p)` (`semistableLog`); multiplication by `u` sends every nonzero bounded series outside the bounded ring (`semistableLog_mul_not_mem`) |
| [SemistableTranscendence.lean](SemistableTranscendence.lean) | For `C = ℂ_p`: fractional nonmembership, actual change-of-root logarithm translation and Galois translation by an element of `B_cris`, and **`u` transcendental over `Frac(B_cris)`** (`transcendental_semistableLog`) |
| [SemistableRing.lean](SemistableRing.lean) | The actual subalgebra `B_st` (`BSt`), its actual fraction-ring localization and polynomial isomorphism (`isFractionRing_crystallineFractionField`, `semistablePolynomialEquiv`), independence of the root choice (`bSt_eq_adjoin_of_untilt_eq`), commuting Galois and Frobenius actions, monodromy and **`N φ = p φ N`** (`monodromyBSt_frobenius`); the exact sequence and surjective monodromy (`monodromyBSt_exact`, `monodromyBSt_surjective`) |
| [SemistableRepresentation.lean](SemistableRepresentation.lean) | For `K` finite over `ℚ_p`: the fixed ring (`isInvariant_bSt`), the actual invariant module `semistableModule`, **crystalline implies semistable implies de Rham** (`IsCrystalline.isSemistable`, `IsSemistable.isDeRham`), and **crystalline periods are exactly the monodromy-zero semistable periods** (`semistableMonodromy_exact`) |
| [SemistableFrobenius.lean](SemistableFrobenius.lean) | The actual crystalline Frobenius fixes `ℚ_p` (`frobeniusBCris_algebraMap_padic`), is an automorphism of the actual finite fixed field (`frobeniusCrystallineBaseEquiv`); the induced semilinear Frobenius on `D_cris` and `D_st` (`crystallineFrobenius_semilinear`, `semistableFrobenius_semilinear`), and **`N φ = p φ N` on actual invariant periods** (`semistableMonodromy_frobenius`) |
| [SemistableCriterion.lean](SemistableCriterion.lean) | The natural comparison base-change square with the actual invariant modules (`semistableComparison_square`), and **crystalline if and only if semistable with zero monodromy** (`isCrystalline_iff_isSemistable_monodromy_zero`) via descent of the bijective comparison map |
| [CyclotomicFrobeniusFiltration.lean](CyclotomicFrobeniusFiltration.lean) | The simultaneous cyclotomic Witt kernel filtration under all Frobenius iterates, with principal ideals in every nonnegative degree |
| [TiltFrobeniusEquation.lean](TiltFrobeniusEquation.lean) | Inhomogeneous additive Frobenius equations on the integral tilt and Witt vectors, by compatible lifting |
| [CrystallineCyclotomicGenerators.lean](CrystallineCyclotomicGenerators.lean) | The normalized cyclotomic generator and its Frobenius, and the ratio between the actual period and cyclotomic numerator in the integral crystalline ring |
| [AdicExpansion.lean](AdicExpansion.lean) | Finite-span approximation and p-adic expansion from generators modulo the adic ideal |
| [CrystallineDividedExpansion.lean](CrystallineDividedExpansion.lean) | Restricted divided-power expansions in the actual completed crystalline envelope |
| [CrystallineFrobeniusSurjectivity.lean](CrystallineFrobeniusSurjectivity.lean) | Integral filtered inhomogeneous crystalline Frobenius equation in every nonnegative degree |
| [CrystallineFixedIntegral.lean](CrystallineFixedIntegral.lean) | The integral crystalline Frobenius-fixed ring is the image of the p-adic integers |
| [CrystallineStableFiltration.lean](CrystallineStableFiltration.lean) | Uniform divisibility by powers of the period on Frobenius-stable crystalline filtrations, including residue characteristic two |
| [CrystallineFundamentalSequence.lean](CrystallineFundamentalSequence.lean) | **Fontaine's two crystalline fundamental exact sequences** (`crystalline_fundamental_filtered_sequence`, `crystalline_fundamental_exact_sequence`), with the scalar and period Galois formulas |
| [CrystallineFiltrationComparison.lean](CrystallineFiltrationComparison.lean) | Comparison of the integral and rational crystalline Hodge filtrations with the existing de Rham filtration; exhaustiveness, separatedness, antitonicity and multiplicativity |
| [CrystallineGaloisSequences.lean](CrystallineGaloisSequences.lean) | The actual cyclotomic Tate-line, filtered and fixed crystalline, and de Rham quotient representations; equivariance on all maps of both exact sequences |

## Generality

`BDeRham.lean` proves the statements about `B_dR⁺` and `B_dR` when, in addition, `R` is a domain, `K = R[1/p]` is a field, `θ` is
surjective, and `ker θ` is generated by a nonzero element. The last condition excludes `R = ℤ_p`, where `θ` is an isomorphism and `B_dR⁺ = ℚ_p`
is a field.

The Galois action is stated for `integers ℂ_[p]`, on which `Arith/Local` defines the action of `GQp p`.
The integral crystalline Frobenius lifting arguments apply to every complete algebraically closed ultrametric extension `C` of `ℚ_p`.
The two final sequences use `ℂ_p` because the native crystalline `ℚ_p`-algebra and Galois representation interfaces are constructed there.
The sequences are algebraic Galois-equivariant exact sequences; no topological connecting map in continuous cohomology is asserted.

The statements about `D_B`, `D_dR`, `D_HT`, `D_cris` and `D_st` hold for every representation. Continuity, which is part of the usual definition of a `p`-adic
representation, is not assumed.

Not covered here: the topology of `B_dR⁺`, continuity of the Galois action, the filtration of `D_dR(V)`, Hodge–Tate
weights, Fontaine's identification of `B_cris^{G_K}` with the maximal unramified extension of `ℚ_p` in `K`, regularity of
`B_cris` and `B_st`, invertibility of Frobenius on admissible period modules, injectivity of `K ⊗_{K₀} B_st → B_dR`,
and the Colmez–Fontaine admissibility theorem. The construction above does not assert these further results.


## Continuous Galois Kummer theory (Track 12.2)

For every field K in the existing universe-zero native continuous-cohomology interface (`K : Type`), use the actual Krull topology on the group of automorphisms of Mathlib's canonical separable closure of K. The coefficients are Mathlib's actual subgroup of roots of unity in that field.

* [GaloisHilbert90.lean](GaloisHilbert90.lean) proves Hilbert 90 for **arbitrary** Galois extensions with discrete unit coefficients, in Mathlib's native continuous cohomology. Compactness and the Krull neighborhood basis give a finite Galois intermediate field containing the cocycle's range and through which it factors; Mathlib's finite Hilbert 90 supplies the coboundary.
* [GaloisKummer.lean](GaloisKummer.lean) proves the canonical Kummer isomorphism K×/(K×)^n ≃ H¹_cont(G_K, μ_n) whenever n is nonzero in K, using the actual root cocycle and the fixed-field theorem. [KummerTransition.lean](KummerTransition.lean) shows compatibility with every transition μ_nm → μ_n induced by the m-th power.
* [ContinuousH1LimitNative.lean](ContinuousH1LimitNative.lean) establishes degree-one native continuous cohomology of sequential inverse systems of finite discrete representations with surjective transitions. It extends the established [continuous H¹ comparison](../EllipticArithmetic/ContinuousCohomology.lean) to the actual nondiscrete coefficient topology. The proof uses lifted coboundary corrections and Kőnig's lemma on the finite nonempty sets of coboundary witnesses; surjectivity of the witness transitions is not assumed.
* [IntegralKummer.lean](IntegralKummer.lean) gives the canonical isomorphism between the ℓ-power completion of the units and H¹_cont(G_K, ℤ_ℓ(1)) (absoluteIntegralKummerEquiv), for every prime ℓ different from the field characteristic. The coefficient is the actual compatible sequence of roots, with product-subspace topology and Galois action. The final isomorphism reduces to the finite Kummer class under every coordinate projection.
* [TateIntegralScalars.lean](TateIntegralScalars.lean) equips the same coefficient with the continuous action of Mathlib's actual ring of ℓ-adic integers, via its reductions to ℤ/ℓ^n. [AdicKummerComparison.lean](AdicKummerComparison.lean) gives the integral Kummer comparison as an additive equivalence in native continuous cohomology over the actual adic scalar ring (absoluteAdicKummerEquiv). [AdicKummerLinear.lean](AdicKummerLinear.lean) proves the same equivalence is linear over the actual adic integers, by reducing multiplication of continuous cocycles to the corresponding residue at every finite coordinate.
* [GaloisKummerComparison.lean](../../AlgebraicGeometry/EtaleMotives/GaloisKummerComparison.lean) connects to the existing kummerFieldEquiv and muTateGlobal in the étale package. It identifies the étale and Galois connecting classes of every unit. [GaloisTateComparison.lean](../../AlgebraicGeometry/EtaleMotives/GaloisTateComparison.lean) identifies the coefficient inverse limit with the existing inverse limit of global sections over the separable closure, equivariantly.

[PadicResidueLimit.lean](PadicResidueLimit.lean) proves pointwise surjectivity
of the actual p-adic integers onto the full compatible ZMod residue tower
by the universal ring lift applied to polynomial evaluations. This shared
lemma is used by the [finite coefficient sheaf limit](../../AlgebraicGeometry/EtaleMotives/AdicCoefficientComparison.md).

### Rational Tate representation and Kummer localization

* [TatePrimitiveTower.lean](TatePrimitiveTower.lean) constructs a compatible primitive root in every stage of the actual multiplicative Tate module. Every root tower has unique finite residue coordinates and these coordinates are compatible under all reductions. [TateRankOne.lean](TateRankOne.lean) uses the existing compatible-residue theorem to prove the actual continuous linear isomorphism from the ℓ-adic integers to the root inverse limit (primitiveTateEquiv), including continuity of its inverse. In particular the integral Tate module is free of rank one.
* [RationalTateRepresentation.lean](RationalTateRepresentation.lean) defines the rational coefficient as the actual tensor product of the integral root inverse limit with the adic field, equipped with Mathlib's canonical module topology. Its action is extension of scalars of the integral Galois action. The established absolute cyclotomic character now lives in a lightweight [shared module](../../AlgebraicGeometry/EtaleMotives/AbsoluteCyclotomicCharacter.lean), with the previous geometric import preserving all existing declarations. Both integral and rational actions are multiplication by that character, and the rational action is jointly continuous.
* [RationalTateLattice.lean](RationalTateLattice.lean) proves the canonical tensor inclusion is a topological embedding and its image is the actual unit ball in a continuous integral coordinate. The image of every continuous map from a compact space into the rational Tate space admits one uniform nonzero denominator, a power of the coefficient prime.
* [ContinuousH1Localization.lean](ContinuousH1Localization.lean) proves localization of continuous degree-one classes for a topological equivariant lattice embedding into a fraction-field representation, when continuous cocycles have uniform denominators and individual coefficient vectors have denominators. For surjectivity after localization it lifts scaled cocycles by the embedding; for injectivity after localization it clears the denominator of the rational coboundary witness. The resulting comparison is the actual tensor isomorphism given by Mathlib's localized-module/base-change universal property.
* [RationalKummer.lean](RationalKummer.lean) applies those theorems to the compact absolute Galois group, obtaining the native continuous H¹ localization equivalence (rationalTateH1Equiv) and the canonical rational Kummer isomorphism (absoluteRationalKummerEquiv):
  Q_l ⊗_(Z_l) (lim_n K×/(K×)^(l^n)) ≃ H¹_cont(G_K, Q_l(1)).
  The formula for pure tensors identifies this isomorphism with the actual inclusion-induced map of continuous classes, not merely a rank or existence assertion. No local-field or finite-generation hypothesis on K is used.

These results are classical multiplicative-group Kummer theory in degree one, for the existing universe-zero native continuous-cohomology interface and primes distinct from the field characteristic. They do not by themselves assert an inverse-limit comparison in all higher degrees, general étale comparison, finite-dimensional geometric cohomology, algebraicity of cycles, or the Bloch–Kato exponential.

**References.** Romyar Sharifi, [*Group and Galois Cohomology*, Chapter 2](https://math.ucla.edu/~sharifi/notes/groupcoh-ch02.html), Theorem 2.4.3, Proposition 2.5.4 and Lemma 2.5.8; Brinon–Conrad, [*Notes on p-adic Hodge theory*](https://math.stanford.edu/~conrad/papers/notes.pdf), §1.1; Fontaine–Ouyang, *Theory of p-adic Galois Representations*, §0; Neukirch–Schmidt–Wingberg, [*Cohomology of Number Fields*, 2.7.11](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=155) (localization for adic Galois cohomology; the present degree-one proof specializes to the actual multiplicative Tate lattice).


### Continuous cohomology and rationalization in every degree

For a compact locally compact topological group G and any finite free
integral adic representation T with its usual module topology, put
V = Q_l ⊗_(Z_l) T with the canonical module topology and tensor action.
The canonical coefficient map induces the isomorphism

    Q_l ⊗_(Z_l) H^n_cont(G,T) ≃ H^n_cont(G,V)   (every n ≥ 0).

This is the localization comparison of Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, 2.7.11. It includes arbitrary absolute
Galois groups with the Krull topology in the current universe-zero
continuous-cohomology interface (the group and field are in `Type`).
The localization proof itself does not assert a finite-level inverse-limit
comparison in higher degrees; that is a separate theorem below.

* [ContinuousCochainScalarMap.lean](ContinuousCochainScalarMap.lean)
  constructs the coefficient map on Mathlib's actual homogeneous
  continuous resolution, preserves invariants, and commutes with its
  recursive differential in every degree.
* [ContinuousCochainDenominator.lean](ContinuousCochainDenominator.lean)
  proves by induction and compactness that each rational cochain admits
  one integral denominator, lifting along a topological embedding.
* [ShortComplexLocalization.lean](ShortComplexLocalization.lean) proves
  localization on the actual homology of a short complex using its
  canonical kernel/boundary quotient: lift scaled cycles, and clear
  denominators of witnesses to equality modulo boundaries.
  [ContinuousCohomologyLocalization.lean](ContinuousCohomologyLocalization.lean)
  transports this comparison to the native continuous homology objects.
* [AdicRationalRepresentation.lean](AdicRationalRepresentation.lean)
  constructs the tensor action for general adic coefficients, retaining
  the existing rank-one Tate representation as a specialization;
  [PadicUniformDenominator.lean](PadicUniformDenominator.lean) gives
  the common compact scalar bound shared by the two lattice proofs.
  [AdicFiniteFreeLattice.lean](AdicFiniteFreeLattice.lean) proves the
  embedding, integral range and uniform denominator theorem for every
  finite free lattice with its usual topology, and joint continuity of
  its scalar-extended action whenever the original action is jointly
  continuous.
* [AdicCohomologyBaseChange.lean](AdicCohomologyBaseChange.lean) gives the
  complete native comparison (`adicContinuousCohomologyBaseChange` and
  `absoluteAdicCohomologyBaseChange`). The pure tensor formula gives
  the actual map on integral cohomology classes induced by the inclusion,
  extended linearly; no choice of basis is present in the conclusion.
* [TateCohomologyBaseChange.lean](TateCohomologyBaseChange.lean)
  specializes the result in every degree to the actual compatible-root
  integral Tate module and its scalar extension, using the existing
  primitive tower (`absoluteRationalTateCohomologyEquiv`).


### The all-degree continuous Milnor sequence

For a locally compact topological group G acting jointly continuously on
each discrete stage A_m of a countable coefficient tower with surjective
equivariant transitions, A = lim_m A_m is the actual compatible-sequence
representation with its product-subspace topology. For every n ≥ 0,

    0 → lim¹_m H^n_cont(G,A_m) → H^(n+1)_cont(G,A)
      → lim_m H^(n+1)_cont(G,A_m) → 0

is a short exact sequence. The countable lim¹ term is the standard
cokernel of the product difference map x_m - q_m(x_(m+1)). The
right map is the native cohomology map of every coefficient projection,
and the left map is induced by the actual long exact homology
connecting homomorphism. The degree-zero comparison is an isomorphism.
If the preceding stage cohomology tower is Mittag–Leffler (in particular
if its stages are finite), the first derived limit vanishes and the
positive-degree comparison is also an isomorphism. The coefficient
surjectivity hypothesis does not say that transition maps on cohomology
are surjective, and arbitrary absolute Galois cohomology need not be finite.

* [SequentialModuleMilnor.lean](SequentialModuleMilnor.lean) establishes
  the difference map, its compatible-sequence kernel, and Mittag–Leffler
  vanishing even for nonsurjective transitions, using the actual
  functorial eventual-range theorem on affine difference equations.
* [ProductCochainComplex.lean](ProductCochainComplex.lean) uses the existing
  exact-product theorem (AB4*) for modules to compare the homology of the
  termwise categorical product with the product of the actual homology
  modules. [SequentialCochainComplex.lean](SequentialCochainComplex.lean)
  forms the native short exact sequence of complexes. The homology
  comparison carries its difference map to the actual stage homology
  difference map.
* [MilnorCochainExact.lean](MilnorCochainExact.lean) builds the positive
  degree short exact sequence of modules, the degree-zero equivalence,
  and the Mittag–Leffler equivalence, using the native long exact
  homology sequence without assuming a comparison.
* [ContinuousCochainSurjectivity.lean](ContinuousCochainSurjectivity.lean)
  lifts continuous families through discrete coefficient quotients and
  proves surjectivity on the actual invariant homogeneous cochains:
  evaluate at the identity, lift the remaining continuous function,
  then reconstruct its jointly continuous equivariant orbit.
  [ContinuousResolutionLimit.lean](ContinuousResolutionLimit.lean)
  lifts compatible continuous families to the actual limit, inductively
  using continuity of evaluation and currying.
* [ContinuousCochainLimit.lean](ContinuousCochainLimit.lean) identifies the
  actual native continuous cochain complex with the compatible-sequence
  complex, preserving every projection. It also establishes the
  naturality of the exact forgetful cohomology comparison.
* [ContinuousCohomologyMilnor.lean](ContinuousCohomologyMilnor.lean)
  proves the full native sequence (`nativeContinuousMilnorShortExact`)
  and the canonical formula for each projection
  (`nativeMilnorProjection_coordinate`), together with the native
  degree-zero, Mittag–Leffler and finite-stage cohomology comparisons.
* [ContinuousCohomologyRestrictScalars.lean](ContinuousCohomologyRestrictScalars.lean)
  identifies every native cohomology module under an equivariant
  topological additive isomorphism compatible with scalar restriction.
  [TateCohomologyMilnor.lean](TateCohomologyMilnor.lean) applies this to
  the actual root inverse-limit representation and its adic scalars:
  the native adic continuous cohomology of the genuine Tate lattice is
  the middle term, with scalars restricted to the integers
  (`absoluteAdicTateMilnorShortExact`).

References: Neukirch–Schmidt–Wingberg, [*Cohomology of Number Fields*,
Theorem 2.7.5 and Corollary 2.7.6](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=155);
U. Jannsen, [*Continuous étale cohomology*](https://epub.uni-regensburg.de/26684/1/jannsen12.pdf),
Math. Ann. 280 (1988), 207–245, Sections 1–2. These are statements about
continuous Galois cohomology, not the global geometric comparison,
Poincaré duality, or the cycle-class map.

## References

- J.-M. Fontaine, *Sur certains types de représentations p-adiques du groupe de Galois d'un corps local; construction d'un
  anneau de Barsotti–Tate*, Ann. of Math. 115 (1982), 529–577.
- J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–101.
- J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
- J. Tate, *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158–183.
- S. Sen, *On automorphisms of local fields*, Ann. of Math. 90 (1969), 33–46.
- J. Ax, *Zeros of polynomials over local fields — the Galois action*, J. Algebra 15 (1970), 417–428.

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, §§6.1.3, 6.3, Proposition 6.11, Lemma 6.12, Theorem 6.13 and Propositions 6.16–6.17.
- O. Brinon and B. Conrad, [*CMI Summer School Notes on p-adic Hodge Theory*](https://math.stanford.edu/~conrad/papers/notes.pdf), §9.2.

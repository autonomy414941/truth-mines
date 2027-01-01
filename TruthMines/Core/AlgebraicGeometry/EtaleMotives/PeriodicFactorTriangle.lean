/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TwoPeriodicScalarIndex

/-! # Multiplying scalar factors in a two-periodic complex

For abc = 0 on a module M there is a degreewise split short exact sequence of
matrix factorizations (a,bc) → (ab,c) ⊕ (1,0) → (b,ac). The middle summand
(1,0) is contractible. This supplies the length recurrence for complementary
powers of a nilpotent endomorphism without a freeness hypothesis. -/

@[expose] public noncomputable section
open CategoryTheory Module LinearMap
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u v
variable {R : Type u} [CommRing R] (a b c : R) (M : ModuleCat.{v} R)
  (h : ∀ x : M, (a*b*c) • x = 0)

theorem twoCases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

abbrev doubleModule := ModuleCat.of R (M × M)

def doubleDifferential (i : ZMod 2) : doubleModule M ⟶ doubleModule M :=
  ModuleCat.ofHom <| (scalarDifferential (a*b) c M i).hom.prodMap
    (scalarDifferential (1:R) 0 M i).hom

include h in
def doubleComplex : ChainComplex (ModuleCat.{v} R) (ZMod 2) :=
  ChainComplex.of (fun _ ↦ doubleModule M) (doubleDifferential a b c M) fun i ↦ by
    rcases twoCases i with rfl | rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ((a*b) • (c • x.1), (1:R) • ((0:R) • x.2)) = (0,0)
      simp [← mul_smul,h]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (c • ((a*b) • x.1), (0:R) • ((1:R) • x.2)) = (0,0)
      simp [← mul_smul,mul_comm c (a*b),h]

include h in
theorem leftAnnihilator : ∀ x : M, (a*(b*c)) • x = 0 := by simpa [mul_assoc] using h
include h in
theorem rightAnnihilator : ∀ x : M, (b*(a*c)) • x = 0 := by
  simpa [mul_assoc,mul_left_comm,mul_comm] using h

def factorInject (i : ZMod 2) : M ⟶ doubleModule M :=
  ModuleCat.ofHom <| if i = 0 then
    (b • (LinearMap.id : M →ₗ[R] M)).prod LinearMap.id
  else (LinearMap.id : M →ₗ[R] M).prod (a • LinearMap.id)

def factorProject (i : ZMod 2) : doubleModule M ⟶ M :=
  ModuleCat.ofHom <| if i = 0 then
    LinearMap.fst R M M - b • LinearMap.snd R M M
  else a • LinearMap.fst R M M - LinearMap.snd R M M

def factorIncl : scalarComplex a (b*c) M (leftAnnihilator a b c M h) ⟶ doubleComplex a b c M h :=
  ChainComplex.ofHom (factorInject a b M) fun i ↦ by
    rcases twoCases i with rfl | rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ((a*b) • x, (1:R) • (a • x)) = (b • (a • x),a • x)
      simp [← mul_smul,mul_comm b a]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (c • (b • x), (0:R) • x) = ((b*c) • x, a • ((b*c) • x))
      simp [← mul_smul,mul_comm c b,← mul_assoc]
      exact (h x).symm

def factorProj : doubleComplex a b c M h ⟶ scalarComplex b (a*c) M (rightAnnihilator a b c M h) :=
  ChainComplex.ofHom (factorProject a b M) fun i ↦ by
    rcases twoCases i with rfl | rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change b • (a • x.1 - x.2) = (a*b) • x.1 - b • ((1:R) • x.2)
      simp [smul_sub,← mul_smul,mul_comm b a]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (a*c) • (x.1 - b • x.2) = a • (c • x.1) - ((0:R) • x.2)
      have hz : ((a*c)*b) • x.2 = 0 := by rw [mul_right_comm, h]
      simp [smul_sub,← mul_smul,hz]

def factorSequence : ShortComplex (ChainComplex (ModuleCat.{v} R) (ZMod 2)) :=
  ShortComplex.mk (factorIncl a b c M h) (factorProj a b c M h) (by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rcases twoCases i with rfl | rfl
    · change b • x - b • x = 0; simp
    · change a • x - a • x = 0; simp)

theorem factorSequence_shortExact : (factorSequence a b c M h).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let S := (factorSequence a b c M h).map (HomologicalComplex.eval _ _ i)
  change S.ShortExact
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    rcases twoCases i with rfl | rfl
    · change x.1 - b • x.2 = 0 at hx
      exact ⟨x.2,Prod.ext (sub_eq_zero.mp hx).symm rfl⟩
    · change a • x.1 - x.2 = 0 at hx
      exact ⟨x.1,Prod.ext rfl (sub_eq_zero.mp hx)⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y hh
    rcases twoCases i with rfl | rfl
    · exact congrArg Prod.snd hh
    · exact congrArg Prod.fst hh
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    rcases twoCases i with rfl | rfl
    · refine ⟨(x,0),?_⟩; change x - b • 0 = x; simp
    · refine ⟨(0,-x),?_⟩; change a • 0 - -x = x; simp

theorem unitAnnihilator : ∀ x : M, ((1:R)*0) • x = 0 := by simp

theorem unitComplex_acyclic : (scalarComplex (1:R) 0 M (unitAnnihilator M)).Acyclic := by
  intro i
  rcases twoCases i with rfl | rfl
  · rw [HomologicalComplex.exactAt_iff' _ 1 0 1
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1)),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    exact ⟨x,one_smul R x⟩
  · rw [HomologicalComplex.exactAt_iff' _ 0 1 0
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0)),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (1:R) • x = 0 at hx
    exact ⟨0,by change (0:R) • 0 = x; simpa [one_smul] using hx.symm⟩

def unitIncl : scalarComplex (1:R) 0 M (unitAnnihilator M) ⟶ doubleComplex a b c M h :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.inr R M M)) fun i ↦ by
    simp only [scalarComplex,doubleComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change (scalarDifferential (a*b) c M i) 0 = 0; exact map_zero _
    · rfl

def firstProj : doubleComplex a b c M h ⟶ scalarComplex (a*b) c M h :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.fst R M M)) fun i ↦ by
    simp only [scalarComplex,doubleComplex,ChainComplex.of_d]
    rfl

def doubleSplit : ShortComplex (ChainComplex (ModuleCat.{v} R) (ZMod 2)) :=
  ShortComplex.mk (unitIncl a b c M h) (firstProj a b c M h) (by
    apply HomologicalComplex.hom_ext
    intro i
    rfl)

theorem doubleSplit_shortExact : (doubleSplit a b c M h).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact ⟨x.2,Prod.ext hx.symm rfl⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y he; exact congrArg Prod.snd he
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact fun x ↦ ⟨(x,0),rfl⟩

/-- The middle factorization has precisely the homology of (ab,c): projection discards
only the acyclic factor (1,0), via its actual homology sequence. -/
def factorHomologyIso (i : ZMod 2) :
    (doubleComplex a b c M h).homology i ≅ (scalarComplex (a*b) c M h).homology i := by
  let S := doubleSplit a b c M h
  have H := doubleSplit_shortExact a b c M h
  have hz (i : ZMod 2) : Limits.IsZero (S.X₁.homology i) := (unitComplex_acyclic M i).isZero_homology
  let j : ZMod 2 := i+1
  have hij : (ComplexShape.down (ZMod 2)).Rel i j := by
    rcases twoCases i with rfl|rfl <;> decide
  have : Mono (HomologicalComplex.homologyMap S.g i) := (H.homology_exact₂ i).mono_g ((hz i).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap S.g i) := (H.homology_exact₃ i j hij).epi_f ((hz j).eq_of_tgt _ _)
  have hIso : IsIso (HomologicalComplex.homologyMap S.g i) := isIso_of_mono_of_epi _
  exact @asIso _ _ _ _ (HomologicalComplex.homologyMap S.g i) hIso

theorem finite_exact_middle {S : ShortComplex (ModuleCat.{v} R)} (h : S.Exact)
    (h1 : IsFiniteLength R S.X₁) (h3 : IsFiniteLength R S.X₃) : IsFiniteLength R S.X₂ := by
  have a := h1.of_surjective S.f.hom.surjective_rangeRestrict
  have b := h3.of_injective S.g.hom.range.injective_subtype
  rw [← length_ne_top_iff, length_eq_add_of_exact S.f.hom.range.subtype S.g.hom.rangeRestrict
      S.f.hom.range.injective_subtype S.g.hom.surjective_rangeRestrict (by
        rw [LinearMap.exact_iff,ker_rangeRestrict,Submodule.range_subtype,h.moduleCat_range_eq_ker])]
  exact WithTop.add_ne_top.mpr ⟨length_ne_top_iff.mpr a,length_ne_top_iff.mpr b⟩

theorem factor_finite (i : ZMod 2)
    (ha : IsFiniteLength R ((scalarComplex a (b*c) M (leftAnnihilator a b c M h)).homology i))
    (hb : IsFiniteLength R ((scalarComplex b (a*c) M (rightAnnihilator a b c M h)).homology i)) :
    IsFiniteLength R ((scalarComplex (a*b) c M h).homology i) := by
  let H := factorSequence_shortExact a b c M h
  have hm := finite_exact_middle (H.homology_exact₂ i) ha hb
  exact hm.of_surjective (factorHomologyIso a b c M h i).toLinearEquiv.surjective

/-- Multiplying either scalar factor produces the standard exact-triangle recurrence.
Here the one-degree inputs being finite are the actual finite-length homology conditions. -/
theorem factor_euler
    (ha : ∀ i, IsFiniteLength R ((scalarComplex a (b*c) M (leftAnnihilator a b c M h)).homology i))
    (hb : ∀ i, IsFiniteLength R ((scalarComplex b (a*c) M (rightAnnihilator a b c M h)).homology i)) :
    euler (scalarComplex (a*b) c M h) =
      euler (scalarComplex a (b*c) M (leftAnnihilator a b c M h)) +
      euler (scalarComplex b (a*c) M (rightAnnihilator a b c M h)) := by
  let H := factorSequence_shortExact a b c M h
  have hmid (i : ZMod 2) : IsFiniteLength R ((doubleComplex a b c M h).homology i) :=
    finite_exact_middle (H.homology_exact₂ i) (ha i) (hb i)
  have he := euler_shortExact H ha hmid hb
  have e : euler (scalarComplex (a*b) c M h) = euler (doubleComplex a b c M h) := by
    unfold euler
    rw [(factorHomologyIso a b c M h 0).toLinearEquiv.length_eq,
        (factorHomologyIso a b c M h 1).toLinearEquiv.length_eq]
  exact e.trans he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex

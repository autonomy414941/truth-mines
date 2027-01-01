module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtalePicardH1
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleLineBundleClass

/-! # The finite Kummer sequence on the actual Picard group
For every scheme and every invertible coefficient power, the
genuine pro-étale Kummer class factors through Picard classes modulo
that power, with image exactly the kernel in degree two. The remaining
quotient is the corresponding torsion in multiplicative cohomology.
-/

@[expose] public section
open CategoryTheory _root_.AlgebraicGeometry
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u}) (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X,⊤))) (n : ℕ)

theorem proEtaleH_map_gmPower (k q : ℕ) (x : (gmProEtaleSheaf X).H q) :
    Sheaf.H.map (gmProEtalePower X k) q x = k • x := by
  unfold gmProEtalePower
  induction k with
  | zero => simp [Sheaf.H.map_apply]
  | succ k ih => rw [succ_nsmul,Sheaf.H.map_add_apply,ih,Sheaf.H.map_id_apply,succ_nsmul]

/-- The genuine finite Chern class on the ordinary Picard group. -/
def picardFiniteKummer : (sitePicardGroup X.sheaf : Type _) →+ (muProEtaleSheaf X (l^n)).H 2 :=
  (finiteProEtaleKummerConnecting X l hl hu n 1).comp (picardProEtaleHom X)

@[simp] theorem picardFiniteKummer_mk (M : SiteLineBundle X.sheaf) :
    picardFiniteKummer X l hl hu n (sitePicardGroupMk X.sheaf M) =
      finiteLineBundleChern M.1 ((locallyInhabited_frame_iff_scheme M.1).1 M.2) l hl hu n := rfl

/-- The kernel of the finite Kummer Chern class is exactly the multiples of the modulus. -/
theorem picardFiniteKummer_eq_zero_iff (c : sitePicardGroup X.sheaf) :
    picardFiniteKummer X l hl hu n c = 0 ↔
      ∃ b : sitePicardGroup X.sheaf, l^n • b = c := by
  let E := picardAddEquivProEtaleH1 X
  let h := finiteProEtaleKummer_shortExact X l hl hu n
  change Sheaf.H.δ h 1 2 rfl (E c) = 0 ↔ _
  constructor
  · intro hc
    obtain ⟨a,ha⟩ := Sheaf.H.longSequence_exact₃ h (E c) rfl hc
    change Sheaf.H.map (gmProEtalePower X (l^n)) 1 a = E c at ha
    rw [proEtaleH_map_gmPower] at ha
    exact ⟨E.symm a,E.injective (by rw [map_nsmul,E.apply_symm_apply,ha])⟩
  · rintro ⟨b,rfl⟩
    rw [map_nsmul,← proEtaleH_map_gmPower X (l^n) 1 (E b)]
    exact congrArg (fun f ↦ f.hom (E b)) ((Sheaf.H.longSequence_exact h 1 2 rfl).zero 1)

/-- Kummer's injective map from the actual Picard group modulo the modulus. -/
def picardFiniteKummerMod :
    (sitePicardGroup X.sheaf : Type _) ⧸ (nsmulAddMonoidHom (l^n)).range →+
      (muProEtaleSheaf X (l^n)).H 2 :=
  QuotientAddGroup.lift _ (picardFiniteKummer X l hl hu n) (by
    intro c hc
    exact (picardFiniteKummer_eq_zero_iff X l hl hu n c).2 hc)

theorem picardFiniteKummerMod_injective : Function.Injective (picardFiniteKummerMod X l hl hu n) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  apply (QuotientAddGroup.eq_zero_iff _).2
  exact (picardFiniteKummer_eq_zero_iff X l hl hu n a).1 hc

theorem picardFiniteKummerMod_exact (a : (muProEtaleSheaf X (l^n)).H 2) :
    Sheaf.H.map (muProEtaleInclusion X (l^n)) 2 a = 0 ↔
      ∃ c, picardFiniteKummerMod X l hl hu n c = a := by
  let E := picardAddEquivProEtaleH1 X
  let h := finiteProEtaleKummer_shortExact X l hl hu n
  constructor
  · intro ha
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ h a ha rfl
    refine ⟨(QuotientAddGroup.mk' _) (E.symm b),?_⟩
    change Sheaf.H.δ h 1 2 rfl (E (E.symm b)) = a
    rw [E.apply_symm_apply]
    exact hb
  · rintro ⟨c,rfl⟩
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
    change Sheaf.H.map (muProEtaleInclusion X (l^n)) 2 (Sheaf.H.δ h 1 2 rfl (E b)) = 0
    exact congrArg (fun f ↦ f.hom (E b)) ((Sheaf.H.longSequence_exact h 1 2 rfl).zero 2)

/-- The final Kummer map lands in the actual modulus-torsion subgroup
of multiplicative degree-two cohomology. -/
def kummerTorsionMap : (muProEtaleSheaf X (l^n)).H 2 →+
    (nsmulAddMonoidHom (l^n) : (gmProEtaleSheaf X).H 2 →+ _).ker :=
  (Sheaf.H.map (muProEtaleInclusion X (l^n)) 2).codRestrict _ (fun x => by
    change l^n • Sheaf.H.map (muProEtaleInclusion X (l^n)) 2 x = 0
    rw [← proEtaleH_map_gmPower X]
    exact congrArg (fun f ↦ f.hom x)
      ((Sheaf.H.longSequence_exact (finiteProEtaleKummer_shortExact X l hl hu n) 2 3 rfl).zero 0))

theorem kummerTorsionMap_surjective : Function.Surjective (kummerTorsionMap X l hl hu n) := by
  intro y
  have hy : l^n • (y : (gmProEtaleSheaf X).H 2) = 0 := y.prop
  rw [← proEtaleH_map_gmPower X] at hy
  obtain ⟨x,hx⟩ := Sheaf.H.longSequence_exact₂ (finiteProEtaleKummer_shortExact X l hl hu n) _ hy
  exact ⟨x,Subtype.ext hx⟩

/-- Exact primitive maps in the canonical short exact Kummer sequence
Pic(X)/m → H²(X, μ_m) → H²(X, G_m)[m]. -/
theorem picardKummer_shortExact :
    Function.Injective (picardFiniteKummerMod X l hl hu n) ∧
    (∀ a, kummerTorsionMap X l hl hu n a = 0 ↔
      ∃ b, picardFiniteKummerMod X l hl hu n b = a) ∧
    Function.Surjective (kummerTorsionMap X l hl hu n) := by
  refine ⟨picardFiniteKummerMod_injective X l hl hu n,?_ ,kummerTorsionMap_surjective X l hl hu n⟩
  intro a
  have H : kummerTorsionMap X l hl hu n a = 0 ↔
      Sheaf.H.map (muProEtaleInclusion X (l^n)) 2 a = 0 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  exact H.trans (picardFiniteKummerMod_exact X l hl hu n a)

/-- The canonical short complex of actual cohomology groups induced by
the finite Kummer sequence, with the ordinary Picard quotient on the left. -/
def picardKummerShortComplex : ShortComplex Ab.{u+1} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (picardFiniteKummerMod X l hl hu n))
    (AddCommGrpCat.ofHom (kummerTorsionMap X l hl hu n)) (by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro c
      change kummerTorsionMap X l hl hu n (picardFiniteKummerMod X l hl hu n c) = 0
      exact ((picardKummer_shortExact X l hl hu n).2.1 _).2 ⟨c,rfl⟩)

/-- The native categorical short exact Kummer sequence. -/
theorem picardKummerShortComplex_shortExact :
    (picardKummerShortComplex X l hl hu n).ShortExact where
  exact := (ShortComplex.ab_exact_iff _).2 (fun a ha =>
    ((picardKummer_shortExact X l hl hu n).2.1 a).1 ha)
  mono_f := (AddCommGrpCat.mono_iff_injective _).2
    (picardFiniteKummerMod_injective X l hl hu n)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).2
    (kummerTorsionMap_surjective X l hl hu n)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

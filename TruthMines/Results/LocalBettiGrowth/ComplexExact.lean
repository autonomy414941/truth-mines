module

public import TruthMines.Results.LocalBettiGrowth.ComplexTensor
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.ShortComplex.Linear

@[expose] public noncomputable section

namespace TruthMines.Results.LocalBettiGrowth.ComplexTensor

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape

universe u

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Tensoring arbitrary termwise maps, not necessarily chain maps, on the
actual totalization component. In particular a degreewise splitting can
be transported without choosing a chain splitting. -/
def componentMap {K L K' L' : Cpx R}
    (f : ∀ i, K.X i ⟶ K'.X i) (g : ∀ i, L.X i ⟶ L'.X i) (n : ℤ) :
    (tensor K L).X n ⟶ (tensor K' L').X n :=
  HomologicalComplex.mapBifunctorDesc (fun i j h =>
    (f i ⊗ₘ g j) ≫ inclusion K' L' i j n h)

@[reassoc (attr := simp)]
theorem inclusion_componentMap {K L K' L' : Cpx R}
    (f : ∀ i, K.X i ⟶ K'.X i) (g : ∀ i, L.X i ⟶ L'.X i)
    (n i j : ℤ) (h : i+j=n) :
    inclusion K L i j n h ≫ componentMap f g n =
      (f i ⊗ₘ g j) ≫ inclusion K' L' i j n h :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ h

theorem componentMap_actual {K L K' L' : Cpx R}
    (f : K ⟶ K') (g : L ⟶ L') (n : ℤ) :
    componentMap f.f g.f n = (map f g).f n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  rw [inclusion_componentMap, HomologicalComplex.ι_mapBifunctorMap]
  rw [tensorHom_def_assoc]
  rfl

theorem componentMap_id (K L : Cpx R) (n : ℤ) :
    componentMap (fun i => 𝟙 (K.X i)) (fun j => 𝟙 (L.X j)) n =
      𝟙 ((tensor K L).X n) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp [inclusion_componentMap]

theorem componentMap_comp {K₁ K₂ K₃ L₁ L₂ L₃ : Cpx R}
    (f : ∀ i, K₁.X i ⟶ K₂.X i) (f' : ∀ i, K₂.X i ⟶ K₃.X i)
    (g : ∀ i, L₁.X i ⟶ L₂.X i) (g' : ∀ i, L₂.X i ⟶ L₃.X i) (n : ℤ) :
    componentMap f g n ≫ componentMap f' g' n =
      componentMap (fun i => f i ≫ f' i) (fun i => g i ≫ g' i) n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp only [Category.assoc, inclusion_componentMap_assoc, inclusion_componentMap,
    ← tensorHom_comp_tensorHom_assoc]

theorem componentMap_add_right {K L L' : Cpx R}
    (g h : ∀ i, L.X i ⟶ L'.X i) (n : ℤ) :
    componentMap (fun i => 𝟙 (K.X i)) (fun j => g j+h j) n =
      componentMap (fun i => 𝟙 (K.X i)) g n+
      componentMap (fun i => 𝟙 (K.X i)) h n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp [inclusion_componentMap, id_tensorHom, Preadditive.comp_add, Preadditive.add_comp]

theorem componentMap_add_left {K K' L : Cpx R}
    (f g : ∀ i, K.X i ⟶ K'.X i) (n : ℤ) :
    componentMap (fun i => f i+g i) (fun j => 𝟙 (L.X j)) n =
      componentMap f (fun j => 𝟙 (L.X j)) n+
      componentMap g (fun j => 𝟙 (L.X j)) n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp [inclusion_componentMap, tensorHom_id, Preadditive.comp_add, Preadditive.add_comp]

theorem componentMap_zero_right (K L L' : Cpx R) (n : ℤ) :
    componentMap (fun i => 𝟙 (K.X i)) (fun j => (0 : L.X j ⟶ L'.X j)) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp [inclusion_componentMap, id_tensorHom]

theorem componentMap_zero_left (K K' L : Cpx R) (n : ℤ) :
    componentMap (fun i => (0 : K.X i ⟶ K'.X i)) (fun j => 𝟙 (L.X j)) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp [inclusion_componentMap, tensorHom_id]

abbrev leftFunctor (K : Cpx R) : Cpx R ⥤ Cpx R :=
  ((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex).obj K

abbrev rightFunctor (L : Cpx R) : Cpx R ⥤ Cpx R :=
  ((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex).flip.obj L

instance (K : Cpx R) : (leftFunctor K).Additive where
  map_add := by
    intro L L' g h
    apply HomologicalComplex.hom_ext
    intro n
    change (map (𝟙 K) (g+h)).f n = (map (𝟙 K) g).f n + (map (𝟙 K) h).f n
    rw [← componentMap_actual, ← componentMap_actual, ← componentMap_actual]
    exact componentMap_add_right (K := K) g.f h.f n

instance (L : Cpx R) : (rightFunctor L).Additive where
  map_add := by
    intro K K' f g
    apply HomologicalComplex.hom_ext
    intro n
    change (map (f+g) (𝟙 L)).f n = (map f (𝟙 L)).f n + (map g (𝟙 L)).f n
    rw [← componentMap_actual, ← componentMap_actual, ← componentMap_actual]
    exact componentMap_add_left (L := L) f.f g.f n

/-- Degreewise split exactness survives tensoring in the first variable. -/
def splitLeft (P : Cpx R) (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) (n : ℤ) :
    ((S.map (leftFunctor P)).map (HomologicalComplex.eval _ _ n)).Splitting := by
  refine ⟨componentMap (fun i => 𝟙 (P.X i)) (fun j => (s j).r) n,
    componentMap (fun i => 𝟙 (P.X i)) (fun j => (s j).s) n, ?_, ?_, ?_⟩
  · change (map (𝟙 P) S.f).f n ≫ _ = 𝟙 ((tensor P S.X₁).X n)
    rw [← componentMap_actual, componentMap_comp]
    simp only [HomologicalComplex.id_f, Category.id_comp]
    have hf : (fun i => S.f.f i ≫ (s i).r) = fun i => 𝟙 (S.X₁.X i) :=
      funext fun i => (s i).f_r
    rw [hf, componentMap_id]
  · change _ ≫ (map (𝟙 P) S.g).f n = 𝟙 ((tensor P S.X₃).X n)
    rw [← componentMap_actual, componentMap_comp]
    simp only [HomologicalComplex.id_f, Category.id_comp]
    have hf : (fun i => (s i).s ≫ S.g.f i) = fun i => 𝟙 (S.X₃.X i) :=
      funext fun i => (s i).s_g
    rw [hf, componentMap_id]
  · change (componentMap (fun i => 𝟙 (P.X i)) (fun j => (s j).r) n ≫ (map (𝟙 P) S.f).f n) + ((map (𝟙 P) S.g).f n ≫ componentMap (fun i => 𝟙 (P.X i)) (fun j => (s j).s) n) = 𝟙 ((tensor P S.X₂).X n)
    rw [← componentMap_actual, ← componentMap_actual, componentMap_comp, componentMap_comp]
    simp only [HomologicalComplex.id_f, Category.id_comp]
    rw [← componentMap_add_right]
    have hf : (fun i => ((show S.X₂.X i ⟶ S.X₁.X i from (s i).r) ≫ S.f.f i) +
        (S.g.f i ≫ (show S.X₃.X i ⟶ S.X₂.X i from (s i).s))) =
        fun i => 𝟙 (S.X₂.X i) := funext fun i => (s i).id
    rw [hf, componentMap_id]

/-- Degreewise split exactness survives tensoring in the second variable. -/
def splitRight (P : Cpx R) (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) (n : ℤ) :
    ((S.map (rightFunctor P)).map (HomologicalComplex.eval _ _ n)).Splitting := by
  refine ⟨componentMap (fun i => (s i).r) (fun j => 𝟙 (P.X j)) n,
    componentMap (fun i => (s i).s) (fun j => 𝟙 (P.X j)) n, ?_, ?_, ?_⟩
  · change (map S.f (𝟙 P)).f n ≫ _ = 𝟙 ((tensor S.X₁ P).X n)
    rw [← componentMap_actual, componentMap_comp]
    simp only [HomologicalComplex.id_f, Category.id_comp]
    have hf : (fun i => S.f.f i ≫ (s i).r) = fun i => 𝟙 (S.X₁.X i) :=
      funext fun i => (s i).f_r
    rw [hf, componentMap_id]
  · change _ ≫ (map S.g (𝟙 P)).f n = 𝟙 ((tensor S.X₃ P).X n)
    rw [← componentMap_actual, componentMap_comp]
    simp only [HomologicalComplex.id_f, Category.id_comp]
    have hf : (fun i => (s i).s ≫ S.g.f i) = fun i => 𝟙 (S.X₃.X i) :=
      funext fun i => (s i).s_g
    rw [hf, componentMap_id]
  · change (componentMap (fun i => (s i).r) (fun j => 𝟙 (P.X j)) n ≫ (map S.f (𝟙 P)).f n) + ((map S.g (𝟙 P)).f n ≫ componentMap (fun i => (s i).s) (fun j => 𝟙 (P.X j)) n) = 𝟙 ((tensor S.X₂ P).X n)
    rw [← componentMap_actual, ← componentMap_actual, componentMap_comp, componentMap_comp]
    simp only [HomologicalComplex.id_f, Category.id_comp]
    rw [← componentMap_add_left]
    have hf : (fun i => ((show S.X₂.X i ⟶ S.X₁.X i from (s i).r) ≫ S.f.f i) +
        (S.g.f i ≫ (show S.X₃.X i ⟶ S.X₂.X i from (s i).s))) =
        fun i => 𝟙 (S.X₂.X i) := funext fun i => (s i).id
    rw [hf, componentMap_id]

/-- An isomorphism in degrees at least c stays an isomorphism in those
degrees after tensoring with a connective complex. Terms below c cannot
contribute, since the other factor would have positive degree. -/
theorem localIsoLeft (P : FiniteComplex R) {K L : Cpx R}
    (f : K ⟶ L) (c : ℤ) (hf : ∀ j, c ≤ j → IsIso (f.f j))
    (n : ℤ) (hn : c ≤ n) : IsIso ((map (𝟙 P.obj) f).f n) := by
  let g : ∀ j, L.X j ⟶ K.X j := fun j =>
    if hj : c ≤ j then
      letI := hf j hj
      inv (f.f j)
    else 0
  let f' := componentMap (fun i => 𝟙 (P.obj.X i)) g n
  refine ⟨⟨f', ?_, ?_⟩⟩
  · rw [← componentMap_actual, componentMap_comp]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i+j=n at h
    by_cases hj : c ≤ j
    · letI := hf j hj
      simp [g, hj]
    · exact (summand_zero_left P.obj K i j (P.zero i (by omega))).eq_of_src _ _
  · rw [← componentMap_actual, componentMap_comp]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i+j=n at h
    by_cases hj : c ≤ j
    · letI := hf j hj
      simp [g, hj]
    · exact (summand_zero_left P.obj L i j (P.zero i (by omega))).eq_of_src _ _

/-- The same locality property in the first tensor variable. -/
theorem localIsoRight (P : FiniteComplex R) {K L : Cpx R}
    (f : K ⟶ L) (c : ℤ) (hf : ∀ j, c ≤ j → IsIso (f.f j))
    (n : ℤ) (hn : c ≤ n) : IsIso ((map f (𝟙 P.obj)).f n) := by
  let g : ∀ j, L.X j ⟶ K.X j := fun j =>
    if hj : c ≤ j then
      letI := hf j hj
      inv (f.f j)
    else 0
  let f' := componentMap g (fun j => 𝟙 (P.obj.X j)) n
  refine ⟨⟨f', ?_, ?_⟩⟩
  · rw [← componentMap_actual, componentMap_comp]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i+j=n at h
    by_cases hi : c ≤ i
    · letI := hf i hi
      simp [g, hi]
    · exact (summand_zero_right K P.obj i j (P.zero j (by omega))).eq_of_src _ _
  · rw [← componentMap_actual, componentMap_comp]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i+j=n at h
    by_cases hi : c ≤ i
    · letI := hf i hi
      simp [g, hi]
    · exact (summand_zero_right L P.obj i j (P.zero j (by omega))).eq_of_src _ _

end TruthMines.Results.LocalBettiGrowth.ComplexTensor

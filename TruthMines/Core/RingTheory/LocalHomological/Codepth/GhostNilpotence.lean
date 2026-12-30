module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.GhostFiltration
public import TruthMines.Core.RingTheory.LocalHomological.MaximalImage
public import Mathlib.Data.Int.Interval

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open scoped BigOperators

variable {R : Type u} [CommRing R]

theorem homologySupported_of_upper_zero (K L : Cpx R) (n p : ℤ)
    (hz : ∀ i, p < i → IsZero (K.X i))
    (w : (tensor K L).homology n) : homologySupported K L n p w := by
  obtain ⟨z, hzclass⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((tensor K L).homologyπ n)) w
  refine ⟨z, hzclass, ?_⟩
  intro i j h hi
  letI := ModuleCat.subsingleton_of_isZero (summand_zero_left K L i j (hz i hi))
  exact Subsingleton.elim _ _

theorem homologySupported_eq_zero (K L : Cpx R) (n p : ℤ)
    (s : Finset ℤ) (hz : ∀ i, i ∉ s → IsZero (K.X i))
    (hs : ∀ i ∈ s, p < i) (w : (tensor K L).homology n)
    (hw : homologySupported K L n p w) : w=0 := by
  obtain ⟨z, hclass, hf⟩ := hw
  let x := ((tensor K L).iCycles n).hom z
  have he := congrArg (fun g : (tensor K L).X n ⟶ (tensor K L).X n => g.hom x)
    (component_reconstruction K L s hz n)
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at he
  have hx : x=0 := by
    rw [← he]
    apply Finset.sum_eq_zero
    intro i hi
    change (inclusion K L i (n-i) n (by omega)).hom
      ((componentProjection K L i (n-i) n (by omega)).hom (((tensor K L).iCycles n).hom z)) = 0
    rw [hf i (n-i) (by omega) (hs i hi), map_zero]
  have hz' : z=0 := ((ModuleCat.mono_iff_injective ((tensor K L).iCycles n)).mp inferInstance) (by simpa [x] using hx)
  rw [← hclass, hz', map_zero]

/-- Exact composite of the successive maps on native homology. -/
def homologyIter (K : Cpx R) (L : ℕ → Cpx R) (f : ∀ j, L j ⟶ L (j+1))
    (n : ℤ) : (j : ℕ) → (tensor K (L 0)).homology n →ₗ[R] (tensor K (L j)).homology n
  | 0 => LinearMap.id
  | j+1 => (homologyMap (map (𝟙 K) (f j)) n).hom.comp (homologyIter K L f n j)

variable [IsLocalRing R]

/-- On the homology of a finite coefficient complex of homological
amplitude in [0,c], c+1 successive coefficient maps with maximal-ideal
image act by zero. The actual first complex may be longer: its exact
degrees are removed by the same support-lowering argument. -/
theorem homologyIter_zero (K : Cpx R) (L : ℕ → Cpx R) (f : ∀ j, L j ⟶ L (j+1))
    (n : ℤ) (e c : ℕ) (hc : c≤e)
    (hupper : ∀ i : ℤ, 0 < i → IsZero (K.X i))
    (hlower : ∀ i : ℤ, i < -(e:ℤ) → IsZero (K.X i))
    (hhom : ∀ i : ℤ, i < -(c:ℤ) → IsZero (K.homology i))
    (hann : ∀ i, maximalIdeal R ≤ Module.annihilator R (K.homology i))
    (hflat : ∀ j i, Module.Flat R ((L j).X i))
    (hf : ∀ j < c+1, ∀ i, MaximalImage ((f j).f i)) :
    homologyIter K L f n (c+1) = 0 := by
  apply LinearMap.ext
  intro w
  have hstep : ∀ j ≤ c+1,
      homologySupported K (L j) n (-(j:ℤ)) (homologyIter K L f n j w) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa [homologyIter] using homologySupported_of_upper_zero K (L 0) n 0 hupper w
    | succ j ih =>
      intro hj
      have hz : K.homology (-(j:ℤ)) ◁ (f j).f (n-(-(j:ℤ)))=0 :=
        whiskerLeft_zero_of_annihilated _ _ (hf j (by omega) _)
          (fun r hr y => Module.mem_annihilator.mp (hann _ hr) y)
      have h := homologySupported_drop K (L j) (L (j+1)) (f j) n (-(j:ℤ))
        (hflat j) (hflat (j+1)) hz _ (ih (by omega))
      have he : -(j:ℤ)-1=-((j+1:ℕ):ℤ) := by omega
      rw [he] at h
      exact h
  let P := L (c+1)
  let z := homologyIter K L f n (c+1) w
  have hfar : ∀ k : ℕ, homologySupported K P n (-((c+1+k:ℕ):ℤ)) z := by
    intro k
    induction k with
    | zero => simpa [P,z] using hstep (c+1) le_rfl
    | succ k ih =>
      let i : ℤ := -((c+1+k:ℕ):ℤ)
      have hz := hhom i (by dsimp [i]; omega)
      have hz' : K.homology i ◁ (𝟙 P : P ⟶ P).f (n-i)=0 :=
        (Functor.map_isZero (tensorRight (P.X (n-i))) hz).eq_of_src _ _
      have h := homologySupported_drop K P P (𝟙 P) n i (hflat (c+1)) (hflat (c+1))
        hz' z ih
      have hm : map (𝟙 K) (𝟙 P) = 𝟙 (tensor K P) := by
        apply HomologicalComplex.hom_ext
        intro v
        rw [← componentMap_actual]
        exact componentMap_id K P v
      rw [hm, homologyMap_id] at h
      have he : i-1=-((c+1+(k+1):ℕ):ℤ) := by dsimp [i]; omega
      rw [he] at h
      exact h
  have hlast := hfar (e-c)
  have he : -((c+1+(e-c):ℕ):ℤ)=-(e:ℤ)-1 := by omega
  rw [he] at hlast
  exact homologySupported_eq_zero K P n (-(e:ℤ)-1) (Finset.Icc (-(e:ℤ)) 0)
    (fun i hi => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      exact hi.elim (hlower i) (hupper i))
    (fun i hi => by simp only [Finset.mem_Icc] at hi; omega) z hlast

end TruthMines.Core.RingTheory.LocalHomological.Codepth

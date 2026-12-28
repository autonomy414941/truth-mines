module

public import TruthMines.Results.FewDistances.ThreeDistance64.BoxFibre

/-! # A centered fibre erases exactly its own reflection -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory

theorem centeredFibre_neg (F : Set ℝ) :
    centeredFibre ((fun t : ℝ => -t) '' F) = centeredFibre F := by
  classical
  have hvol : volume ((fun t : ℝ => -t) '' F) = volume F := by
    have hset : (fun t : ℝ => -t) '' F = ((-1 : ℝ) * ·) ⁻¹' F := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        change (-1 : ℝ) * (-x) ∈ F
        simpa using hx
      · intro hz
        change (-1 : ℝ) * z ∈ F at hz
        exact ⟨-z, by simpa using hz, neg_neg z⟩
    rw [hset, Real.volume_preimage_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)]
    norm_num
  by_cases hF : F.Nonempty
  · rw [centeredFibre, centeredFibre, ite_eq_left hF, ite_eq_left (hF.image _), hvol]
  · have he : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
    simp [he]

/-- Reflect the last coordinate of a product. -/
def reflectLast {X : Type*} (z : X × ℝ) : X × ℝ := (z.1, -z.2)

theorem lineFibre_reflectLast {X : Type*} (A : Set (X × ℝ)) (x : X) :
    lineFibre (reflectLast '' A) x = (fun t : ℝ => -t) '' lineFibre A x := by
  ext t
  change (x,t) ∈ reflectLast '' A ↔ t ∈ (fun y : ℝ => -y) '' lineFibre A x
  constructor
  · rintro ⟨⟨z,y⟩, hz, he⟩
    have hzx : z = x := congrArg Prod.fst he
    have hyt : -y = t := congrArg Prod.snd he
    subst z
    exact ⟨y, hz, hyt⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨(x,y), hy, Prod.ext rfl he⟩

theorem centerLast_reflectLast {X : Type*} (A : Set (X × ℝ)) :
    centerLast (reflectLast '' A) = centerLast A := by
  ext z
  change z.2 ∈ centeredFibre (lineFibre (reflectLast '' A) z.1) ↔
    z.2 ∈ centeredFibre (lineFibre A z.1)
  rw [lineFibre_reflectLast, centeredFibre_neg]

/-- Act on base coordinates only. -/
def mapFibreBase {X : Type*} (g : X → X) (z : X × ℝ) : X × ℝ := (g z.1, z.2)

theorem lineFibre_mapFibreBase {X : Type*} {g : X → X} (hg : Function.Involutive g)
    (A : Set (X × ℝ)) (x : X) :
    lineFibre (mapFibreBase g '' A) x = lineFibre A (g x) := by
  ext t
  change (x,t) ∈ mapFibreBase g '' A ↔ (g x,t) ∈ A
  constructor
  · rintro ⟨⟨y,s⟩, hy, he⟩
    have hxy : g y = x := congrArg Prod.fst he
    have hst : s = t := congrArg Prod.snd he
    have hx : y = g x := hg.injective (hxy.trans (hg x).symm)
    simpa only [hx, hst] using hy
  · intro h
    exact ⟨(g x,t), h, Prod.ext (hg x) rfl⟩

theorem centerLast_mapFibreBase {X : Type*} {g : X → X} (hg : Function.Involutive g)
    (A : Set (X × ℝ)) :
    centerLast (mapFibreBase g '' A) = mapFibreBase g '' centerLast A := by
  ext z
  change z.2 ∈ centeredFibre (lineFibre (mapFibreBase g '' A) z.1) ↔
    z.2 ∈ lineFibre (mapFibreBase g '' centerLast A) z.1
  rw [lineFibre_mapFibreBase hg, lineFibre_mapFibreBase hg]
  rfl

end TruthMines.FewDistances.ThreeDistance64

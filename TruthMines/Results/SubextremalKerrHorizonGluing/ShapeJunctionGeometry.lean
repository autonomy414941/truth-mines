module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ConformalFields
public import TruthMines.Results.SubextremalKerrHorizonGluing.RadiusJunctionGeometry

/-!
# Strictly positive round-determinant shape interpolation

The original two shapes can differ by an arbitrarily large amount.
The positive matrix interpolation is normalized only after blending.
Both ends are recovered exactly, with the same time cutoff on the
two sphere charts.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {L M N l m n : Field X} {a δ : ℝ}

def junctionShape (a δ : ℝ) (L M N l m n : Field X) (i : Fin 3) : Field X :=
  normalizedAngular (fun _ z=>(roundWeight4 z)^2)
    (blendAngular (leftCut a δ) L l) (blendAngular (leftCut a δ) M m) (blendAngular (leftCut a δ) N n) i

lemma junctionShape_fixed (hL : Fixed L) (hM : Fixed M) (hN : Fixed N)
    (hl : Fixed l) (hm : Fixed m) (hn : Fixed n) (i : Fin 3) :
    Fixed (junctionShape a δ L M N l m n i) := by
  intro x z
  simp [junctionShape,normalizedAngular,blendAngular,hL x z,hM x z,hN x z,hl x z,hm x z,hn x z]

theorem junctionShape_geometry (hP : P.lo<P.hi)
    (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hl : Rep P s l) (hm : Rep P s m) (hn : Rep P s n)
    (hLp : Lower P L) (hlp : Lower P l) (hD : Lower P (area L M N)) (hd : Lower P (area l m n)) :
    (∀ i,Rep P s (junctionShape a δ L M N l m n i)) ∧
    Lower P (junctionShape a δ L M N l m n 0) ∧
    Lower P (area (junctionShape a δ L M N l m n 0) (junctionShape a δ L M N l m n 1)
      (junctionShape a δ L M N l m n 2)) ∧
    (∀ᶠ x in 𝓝 0,∀ z∈P.face,area (junctionShape a δ L M N l m n 0)
      (junctionShape a δ L M N l m n 1) (junctionShape a δ L M N l m n 2) x z=(roundWeight4 z)^2) := by
  let χ:=leftCut a δ
  let A:=blendAngular χ L l
  let B:=blendAngular χ M m
  let C:=blendAngular χ N n
  let W : Field X:=fun _ z=>(roundWeight4 z)^2
  have hχ (t : ℝ) : 0≤χ t ∧ χ t≤1 := ⟨leftCut_nonneg _ _ _,leftCut_le_one _ _ _⟩
  have hA := blendAngular_rep (leftCut_smooth a δ) hL hl
  have hB := blendAngular_rep (leftCut_smooth a δ) hM hm
  have hC := blendAngular_rep (leftCut_smooth a δ) hN hn
  have hAp := blendAngular_lower hχ hLp hlp
  have hDp := blendAngular_det_lower hχ hLp hlp hD hd
  have hW := (roundWeight_rep (X:=X) (s:=s) P).squared
  have hWp := (roundWeight_lower (X:=X) P).sq
  have hre (i : Fin 3) : Rep P s (normalizedAngular W A B C i) :=
    normalizedAngular_rep hW hA hB hC hWp hDp i
  have hf := lower_div_of_rep hP hWp ((hA.mul hC).sub hB.squared) hDp
  obtain ⟨d,hd',hh⟩ := hf
  have hFactor : Lower P (fun x z=>conformalFactor (W x z) (A x z) (B x z) (C x z)) :=
    ⟨Real.sqrt d,Real.sqrt_pos.mpr hd',hh.mono fun _ hp=>Real.sqrt_le_sqrt hp⟩
  have hxx : Lower P (normalizedAngular W A B C 0) := hFactor.mul hAp
  have he : ∀ᶠ q in P.near X,area (normalizedAngular W A B C 0) (normalizedAngular W A B C 1)
      (normalizedAngular W A B C 2) q.1 q.2=W q.1 q.2 := by
    filter_upwards [hWp.pos,hDp.pos] with q hq hg
    exact normalizeAngular_det hq hg
  exact ⟨hre,hxx,hWp.congr (he.mono fun _ h=>h.symm),near_iff.mp he⟩

lemma junctionShape_left (hδ : 0<δ) {x : X} {z : Vec4} (ht : z 1≤a+δ)
    (hd : area L M N x z=(roundWeight4 z)^2) (hp : 0<area L M N x z) :
    junctionShape a δ L M N l m n 0 x z=L x z ∧
    junctionShape a δ L M N l m n 1 x z=M x z ∧
    junctionShape a δ L M N l m n 2 x z=N x z := by
  have h := leftCut_one hδ ht
  have he (i : Fin 3) : junctionShape a δ L M N l m n i x z=![L x z,M x z,N x z] i := by
    unfold junctionShape normalizedAngular
    simp only [blendAngular,h,one_mul,sub_self,zero_mul,add_zero,← hd]
    exact normalizeAngular_self hp i
  exact ⟨he 0,he 1,he 2⟩

lemma junctionShape_right (hδ : 0<δ) {x : X} {z : Vec4} (ht : a+2*δ≤z 1)
    (hd : area l m n x z=(roundWeight4 z)^2) (hp : 0<area l m n x z) :
    junctionShape a δ L M N l m n 0 x z=l x z ∧
    junctionShape a δ L M N l m n 1 x z=m x z ∧
    junctionShape a δ L M N l m n 2 x z=n x z := by
  have h := leftCut_zero hδ ht
  have he (i : Fin 3) : junctionShape a δ L M N l m n i x z=![l x z,m x z,n x z] i := by
    unfold junctionShape normalizedAngular
    simp only [blendAngular,h,zero_mul,sub_zero,one_mul,zero_add,← hd]
    exact normalizeAngular_self hp i
  exact ⟨he 0,he 1,he 2⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar


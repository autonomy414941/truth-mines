/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.HomogeneousExceptionalColumns
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.RegularBlowupEnvelope

/-! # The integral Chow-group decomposition of a regular blowup

For a regular center of codimension n+1, the n exceptional columns have
dimensions p-1 through p-n on the center. The forward map from the blowup
recovers those coordinates by negative restriction to the exceptional
divisor, together with the proper pushforward to the ambient scheme.
No smoothness or reduction of the center is implicit. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient ProjectiveSpace ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {X B Z E U V : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian B]
  [_root_.AlgebraicGeometry.IsNoetherian E] [_root_.AlgebraicGeometry.IsNoetherian Z]
  [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian V]
variable (b : B ⟶ X) [IsProper b] (i : Z ⟶ X) [IsClosedImmersion i]
  (j : E ⟶ B) [IsClosedImmersion j] (g : E ⟶ Z) [IsProper g] [Flat g]
  (sq : IsPullback j g b i) (u : U ⟶ X) [IsOpenImmersion u] (v : V ⟶ B) [IsOpenImmersion v]
  (w : V ⟶ U) [IsIso w] (off : IsPullback v w b u) (cover : Set.range i = (Set.range u)ᶜ)
  (hb : IsCompletelyDecomposed b) (n : ℕ)
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "M" => ((Scheme.Modules.pullback j).obj (ambientIdealModule j.ker))
variable (H : IsPolarizedBundle n k g (i ≫ s) (M))
local notation "e" => (show j ≫ b ≫ s = g ≫ i ≫ s by simp only [←Category.assoc, sq.w])
local notation "J" => exceptionalFamilyInjection j (b ≫ s) n g (i ≫ s) (e) H
local notation "J₀" => exceptionalDegreeInjection j (b ≫ s) n g (i ≫ s) (e) H
local notation "B₀" => Graded.push b s (b ≫ s) rfl

include off cover hb in
/-- In each dimension the exceptional insertion is the kernel of blowdown. -/
theorem exceptionalDegree_exact (p : ℤ) : Function.Exact (J₀ p) (properChowPush b s p) := by
  classical
  have ex := exceptionalFamily_exact b i j g sq u v w off cover hb n s H
  intro a
  constructor
  · intro hz
    have h₀ : B₀ (Graded.single (b ≫ s) p a) = 0 := by
      funext q
      change properChowPush b s q (Pi.single p a q) = 0
      by_cases hq : q=p
      · subst q; simpa only [Pi.single_eq_same] using hz
      · rw [Pi.single_eq_of_ne hq,map_zero]
    obtain ⟨t,ht⟩ := (ex _).mp h₀
    refine ⟨fun l ↦ t l (p-(l.succ.val:ℤ)),?_⟩
    exact (exceptionalDegree_of_family j (b ≫ s) n g (i ≫ s) (e) H p t).trans
      ((congrFun ht p).trans (Pi.single_eq_same _ _))
  · rintro ⟨t,rfl⟩
    have h₀ : B₀ (J (exceptionalSingle n (i ≫ s) p t)) = 0 :=
      (ex _).mpr ⟨_,rfl⟩
    exact congrFun h₀ p

include off cover hb in
/-- Splitting with its inclusion and projection identities on a proper envelope square. -/
def degreeSplitData (h : LocallyRegularSequence j.ker 1) (p : ℤ) :=
  let J₁ := (J₀ p).toIntLinearMap
  let B₁ := (properChowPush b s p).toIntLinearMap
  let R := (exceptionalDegreeRetraction j h (b ≫ s) n g (i ≫ s) (e) H p).toIntLinearMap
  have ex : Function.Exact J₁ B₁ := exceptionalDegree_exact b i j g sq u v w off cover hb n s H p
  have sur : Function.Surjective B₁ := (chow_envelope_exact b s hb p).2
  have l : R.comp J₁ = LinearMap.id := by
    apply LinearMap.ext
    exact exceptionalDegree_recover j h (b ≫ s) n g (i ≫ s) (e) H p
  ex.splitInjectiveEquiv sur ⟨R,l⟩

include off cover hb in
/-- The homogeneous integral splitting attached to the envelope square. -/
abbrev degreeSplit (h : LocallyRegularSequence j.ker 1) (p : ℤ) :
    ChowGroup (.ofField (b ≫ s)) p ≃ₗ[ℤ]
      ExceptionalCoefficients n (i ≫ s) p × ChowGroup (.ofField s) p :=
  (degreeSplitData b i j g sq u v w off cover hb n s H h p).1

include off cover hb in
/-- The inverse on the exceptional summand is the proper image of its
explicit hyperplane expansion. No choice of lifts in the quotient occurs. -/
private theorem degreeSplit_symm_exceptional (h : LocallyRegularSequence j.ker 1) (p : ℤ)
    (a : ExceptionalCoefficients n (i ≫ s) p) :
    (degreeSplit b i j g sq u v w off cover hb n s H h p).symm (a,0) = J₀ p a := by
  exact (LinearMap.congr_fun (degreeSplitData b i j g sq u v w off cover hb n s H h p).2.1 a).symm

section Actual
omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- The homogeneous Chow groups of the actual blowup, integrally and in all
dimensions. For a Cartier center there are no exceptional coordinates.
This statement specifies the direct-sum isomorphism by restriction and
proper push, rather than identifying a pre-existing arbitrary lci pullback. -/
def regularBlowupChowEquiv (I : X.IdealSheafData) (n : ℕ) (h : LocallyRegularSequence I (n+1))
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    letI := noetherianOverField (projection I ≫ s)
    letI := noetherianOverField (I.subschemeι ≫ s)
    ChowGroup (.ofField (projection I ≫ s)) p ≃ₗ[ℤ]
      ExceptionalCoefficients n (I.subschemeι ≫ s) p × ChowGroup (.ofField s) p := by
  letI := noetherianOverField s
  letI := AtInfinity.noetherianProjectionProper I
  letI := noetherianOverField (projection I ≫ s)
  letI := noetherianOverField (I.subschemeι ≫ s)
  let H := exceptional_isPolarizedBundle I n h (I.subschemeι ≫ s)
  letI : Flat (divisorOverCenter I) := (H.proper_flat n k _ _ _).2
  letI := noetherianOverField (divisorOverCenter I ≫ I.subschemeι ≫ s)
  let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
  let v := pullback.fst (projection I) U.ι
  let w := pullback.snd (projection I) U.ι
  letI : IsIso w := isIso_off_center I U (fun y ↦ y.property)
  letI := noetherianOverField (U.ι ≫ s)
  letI := noetherianOverField (w ≫ U.ι ≫ s)
  have cover : Set.range I.subschemeι = (Set.range U.ι)ᶜ := by
    rw [I.range_subschemeι,U.range_ι]; exact (compl_compl _).symm
  exact degreeSplit (projection I) I.subschemeι (divisorInBlowup I) (divisorOverCenter I)
    (IsPullback.of_hasPullback _ _) U.ι v w (IsPullback.of_hasPullback _ _) cover
    (regularBlowup_completelyDecomposed I n h s) n s H (exceptional_regular I) p
omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- The ambient coordinate of the decomposition is the geometric proper
pushforward, including for a class supported entirely on the divisor. -/
@[simp] theorem regularBlowupChowEquiv_snd (I : X.IdealSheafData) (n : ℕ)
    (h : LocallyRegularSequence I (n+1)) (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    letI := noetherianOverField (projection I ≫ s)
    letI := noetherianOverField (I.subschemeι ≫ s)
    ∀ a : ChowGroup (.ofField (projection I ≫ s)) p,
      (regularBlowupChowEquiv I n h s p a).2 = properChowPush (projection I) s p a := by
  intros
  rfl

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- The first coordinate is obtained from the Cartier Gysin restriction
and the nonterminal hyperplane coefficients. Thus the ambient lift is
uniquely characterized by proper push and vanishing of these coefficients. -/
theorem regularBlowupChowEquiv_fst (I : X.IdealSheafData) (n : ℕ)
    (h : LocallyRegularSequence I (n+1)) (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    letI := noetherianOverField (projection I ≫ s)
    letI := noetherianOverField (I.subschemeι ≫ s)
    let H := exceptional_isPolarizedBundle I n h (I.subschemeι ≫ s)
    letI : Flat (divisorOverCenter I) := (H.proper_flat n k _ _ _).2
    letI := noetherianOverField (divisorOverCenter I ≫ I.subschemeι ≫ s)
    ∀ a : ChowGroup (.ofField (projection I ≫ s)) p,
      (regularBlowupChowEquiv I n h s p a).1 =
        exceptionalDegreeRetraction (divisorInBlowup I) (exceptional_regular I) (projection I ≫ s)
          n (divisorOverCenter I) (I.subschemeι ≫ s)
          ((IsPullback.of_hasPullback (projection I) I.subschemeι).w_assoc s) H p a := by
  intros
  rfl

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- On each exceptional column the inverse is exactly a divisor push of
hyperplane powers after flat pullback to the exceptional projective bundle. -/
theorem regularBlowupChowEquiv_symm_exceptional (I : X.IdealSheafData) (n : ℕ)
    (h : LocallyRegularSequence I (n+1)) (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    letI := noetherianOverField (projection I ≫ s)
    letI := noetherianOverField (I.subschemeι ≫ s)
    let H := exceptional_isPolarizedBundle I n h (I.subschemeι ≫ s)
    letI : Flat (divisorOverCenter I) := (H.proper_flat n k _ _ _).2
    letI := noetherianOverField (divisorOverCenter I ≫ I.subschemeι ≫ s)
    ∀ a : ExceptionalCoefficients n (I.subschemeι ≫ s) p,
      (regularBlowupChowEquiv I n h s p).symm (a,0) =
        exceptionalDegreeInjection (divisorInBlowup I) (projection I ≫ s) n (divisorOverCenter I)
          (I.subschemeι ≫ s) ((IsPullback.of_hasPullback (projection I) I.subschemeι).w_assoc s) H p a := by
  letI := noetherianOverField s
  letI := AtInfinity.noetherianProjectionProper I
  letI := noetherianOverField (projection I ≫ s)
  letI := noetherianOverField (I.subschemeι ≫ s)
  let H := exceptional_isPolarizedBundle I n h (I.subschemeι ≫ s)
  letI : Flat (divisorOverCenter I) := (H.proper_flat n k _ _ _).2
  letI := noetherianOverField (divisorOverCenter I ≫ I.subschemeι ≫ s)
  let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
  let v := pullback.fst (projection I) U.ι
  let w := pullback.snd (projection I) U.ι
  letI : IsIso w := isIso_off_center I U (fun y ↦ y.property)
  letI := noetherianOverField (U.ι ≫ s)
  letI := noetherianOverField (w ≫ U.ι ≫ s)
  have cover : Set.range I.subschemeι = (Set.range U.ι)ᶜ := by
    rw [I.range_subschemeι,U.range_ι]; exact (compl_compl _).symm
  intro a
  exact degreeSplit_symm_exceptional (projection I) I.subschemeι (divisorInBlowup I)
    (divisorOverCenter I) (IsPullback.of_hasPullback _ _) U.ι v w (IsPullback.of_hasPullback _ _)
    cover (regularBlowup_completelyDecomposed I n h s) n s H (exceptional_regular I) p a

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- The normalized lift is uniquely specified by two geometric tests:
its ordinary blowdown and whether its restriction to the exceptional
divisor is pulled back from the centre. This is a criterion on a single
integral Chow group, without comparing any independent lci formalism. -/
theorem regularBlowupChowEquiv_symm_ambient_iff (I : X.IdealSheafData) (n : ℕ)
    (h : LocallyRegularSequence I (n+1)) (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    let b := projection I
    let j := divisorInBlowup I
    let g := divisorOverCenter I
    let z := I.subschemeι ≫ s
    let H := exceptional_isPolarizedBundle I n h z
    letI : Flat g := (H.proper_flat n k g z _).2
    letI := noetherianOverField z
    letI := noetherianOverField (b ≫ s)
    letI := noetherianOverField (g ≫ z)
    let e := (IsPullback.of_hasPullback b I.subschemeι).w_assoc s
    let hr := polarized_pureDimension n k g z (exceptionalConormalLine I) H
    ∀ (x : ChowGroup (.ofField (b ≫ s)) p) (a : ChowGroup (.ofField s) p),
      (regularBlowupChowEquiv I n h s p).symm (0,a) = x ↔
        properChowPush b s p x = a ∧
        ∃ y : ChowGroup (.ofField z) (p-1-(n:ℤ)),
          restrictFamily j (exceptional_regular I) (b ≫ s) (g ≫ z) e
              (Graded.single (b ≫ s) p x) (p-1) =
            Graded.pull g z (g ≫ z) rfl hr (Graded.single z (p-1-(n:ℤ)) y) (p-1) := by
  letI := noetherianOverField s
  letI := AtInfinity.noetherianProjectionProper I
  let b := projection I
  let j := divisorInBlowup I
  let g := divisorOverCenter I
  let z := I.subschemeι ≫ s
  let H := exceptional_isPolarizedBundle I n h z
  letI : Flat g := (H.proper_flat n k g z _).2
  letI := noetherianOverField z
  letI := noetherianOverField (b ≫ s)
  letI := noetherianOverField (g ≫ z)
  let e := (IsPullback.of_hasPullback b I.subschemeι).w_assoc s
  let D := regularBlowupChowEquiv I n h s p
  intro x a
  have hx := exceptionalDegreeRetraction_zero_iff j (exceptional_regular I)
    (b ≫ s) n g z e H p x
  rw [←regularBlowupChowEquiv_fst I n h s p x] at hx
  rw [←regularBlowupChowEquiv_snd I n h s p x,←hx]
  change D.symm (0,a) = x ↔ (D x).2 = a ∧ (D x).1 = 0
  constructor
  · rintro rfl
    rw [D.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  · rintro ⟨ha,hz⟩
    apply D.injective
    rw [D.apply_symm_apply]
    exact Prod.ext hz.symm ha.symm

end Actual
end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

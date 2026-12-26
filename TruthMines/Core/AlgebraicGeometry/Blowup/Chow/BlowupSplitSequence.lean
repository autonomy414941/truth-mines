/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.RegularBlowupFormula

/-! # The integral split exact sequence of a regular blowup

The first map is formed from the true excess Chern operator and the
negative center push. The left splitting is integration on the exceptional
divisor. The second map uses the normalized ambient lift; no independent
general lci inverse-image operation is asserted. Compare Jiang,
*On the Chow theory of projectivizations*, §2.3, Theorem 2.8(2). -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation ChangeAmbient ProjectiveSpace ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

private theorem pushedSingle_zero {k : Type u} [Field k] {A B : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B]
    (f : A ⟶ B) [IsProper f] (s : B ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : A ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : f ≫ s = t) (p : ℤ)
    (x : ChowGroup (.ofField t) p) (hx : properChowPushOver f s t e p x = 0) :
    Graded.push f s t e (Graded.single t p x) = 0 := by
  funext q
  change properChowPushOver f s t e q (Pi.single p x q) = 0
  by_cases hq : q=p
  · subst q; simpa only [Pi.single_eq_same] using hx
  · rw [Pi.single_eq_of_ne hq,map_zero]

private theorem jointDetection {k : Type u} [Field k] {B E Z : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian E]
    [_root_.AlgebraicGeometry.IsNoetherian Z] (j : E ⟶ B) [IsClosedImmersion j]
    (h : LocallyRegularSequence j.ker 1) (t : B ⟶ Spec (.of k))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] (n : ℕ)
    (g : E ⟶ Z) [IsProper g] [Flat g] (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    [IsSeparated s] (e : j ≫ t = g ≫ s)
    (H : IsPolarizedBundle n k g s ((Scheme.Modules.pullback j).obj (ambientIdealModule j.ker)))
    (p : ℤ) (x : ChowGroup (.ofField (g ≫ s)) p)
    (hj : properChowPushOver j t (g ≫ s) e p x = 0) (hg : properChowPush g s p x = 0) :
    x = 0 := by
  classical
  let y := Graded.single (g ≫ s) p x
  let S := ChowChern.expansionIso g s H
  let A := S.symm y
  let v := fun i : Fin n ↦ A i.succ
  have hS : S A = y := S.apply_symm_apply y
  have h₀ : A 0 = 0 := by
    have m := push_exceptional_columns n g s (H.rankOne n k g s _)
      (polarized_pureDimension n k g s _ H) H A
    change Graded.push g s (g ≫ s) rfl (S A) = A 0 at m
    rw [hS, pushedSingle_zero g s (g ≫ s) rfl p x hg] at m
    exact m.symm
  have hv : Fin.cons 0 v = A := by
    funext i; refine Fin.cases h₀.symm (fun q ↦ ?_) i
    exact Fin.cons_succ 0 v q
  have hJ : exceptionalFamilyInjection j t n g s e H v = 0 := by
    change Graded.push j t (g ≫ s) e (S (Fin.cons 0 v)) = 0
    rw [hv,hS]
    exact pushedSingle_zero j t (g ≫ s) e p x hj
  have hR := exceptionalFamily_recover j h t n g s e H v
  rw [hJ,map_zero] at hR
  have hA : A = 0 := by
    rw [←hv,←hR]
    funext i; refine Fin.cases ?_ (fun q ↦ ?_) i <;> simp
  have hy : y = 0 := by rw [←hS,hA,map_zero]
  exact (Pi.single_eq_same p x).symm.trans (congrFun hy p)

private theorem integralSequence {Z E A B : Type*}
    [AddCommGroup Z] [AddCommGroup E] [AddCommGroup A] [AddCommGroup B]
    (g : E →+ Z) (j : E →+ B) (i : Z →+ A) (b : B →+ A)
    (T : Z → E) (L : A → B)
    (gt : ∀ z, g (T z) = z) (bl : ∀ a, b (L a) = a)
    (jt : ∀ z, j (T z) = L (i z)) (bj : ∀ x, b (j x) = i (g x))
    (nl : ∀ a, L (-a) = -L a)
    (detect : ∀ x, j x = 0 → g x = 0 → x = 0)
    (span : ∀ y, ∃ x a, j x + L a = y) :
    Function.LeftInverse (fun xa : E × A ↦ g xa.1) (fun z ↦ (T z,-i z)) ∧
      Function.Exact (fun z ↦ (T z,-i z)) (fun xa : E × A ↦ j xa.1 + L xa.2) ∧
      Function.Surjective (fun xa : E × A ↦ j xa.1 + L xa.2) := by
  refine ⟨gt,?_,?_⟩
  · rintro ⟨x,a⟩
    constructor
    · intro hx
      change j x + L a = 0 at hx
      have q := congrArg b hx
      rw [map_add,bj,bl,map_zero] at q
      have ha : a = -i (g x) := by
        calc a = -i (g x) + (i (g x) + a) := by abel
             _ = _ := by rw [q,add_zero]
      have hj : j (x-T (g x)) = 0 := by
        rw [map_sub,jt,sub_eq_add_neg]
        rwa [ha,nl] at hx
      have he := detect (x-T (g x)) hj (by rw [map_sub,gt,sub_self])
      exact ⟨g x,Prod.ext (sub_eq_zero.mp he).symm ha.symm⟩
    · rintro ⟨z,rfl⟩
      change j (T z) + L (-i z) = 0
      rw [jt,nl,add_neg_cancel]
  · intro y
    obtain ⟨x,a,h⟩ := span y
    exact ⟨(x,a),h⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)
  (h : LocallyRegularSequence I (n+1)) (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "bπ" => projection I
local notation "eπ" => divisorOverCenter I
local notation "eι" => divisorInBlowup I
local notation "zσ" => I.subschemeι ≫ s
local notation "esq" => (IsPullback.of_hasPullback bπ I.subschemeι).w_assoc s

/-- The split exact blowup sequence, with the actual signed excess column,
exceptional divisor image and fiber integration. The normalized ambient
lift is the inverse of the blowup coordinates at zero exceptional part.
The formulas hold for every integer grade and include codimension one. -/
theorem regularBlowup_splitExact (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    let H := exceptional_isPolarizedBundle I n h (zσ)
    letI : IsProper eπ := (H.proper_flat n k _ _ _).1
    letI : Flat eπ := (H.proper_flat n k _ _ _).2
    letI := noetherianOverField (zσ)
    letI := noetherianOverField (bπ ≫ s)
    letI := noetherianOverField (eπ ≫ zσ)
    let hr := polarized_pureDimension n k eπ (zσ) (exceptionalConormalLine I) H
    let T := fun a : ChowGroup (.ofField (zσ)) p ↦ ((-1:ℤ)^n) •
      chowChernFamily (exceptionalExcessSequence I).X₁ (eπ ≫ zσ) n (exceptionalExcess_rank I n h) n
        (Graded.pull eπ (zσ) (eπ ≫ zσ) rfl hr (Graded.single (zσ) p a)) p
    let L := fun a : ChowGroup (.ofField s) p ↦ (regularBlowupChowEquiv I n h s p).symm (0,a)
    let α := fun a ↦ (T a,-properChowPush I.subschemeι s p a)
    let β := fun xa : ChowGroup (.ofField (eπ ≫ zσ)) p × ChowGroup (.ofField s) p ↦
      properChowPushOver eι (bπ ≫ s) (eπ ≫ zσ) (esq) p xa.1 + L xa.2
    Function.LeftInverse (fun xa ↦ properChowPush eπ (zσ) p xa.1) α ∧
      Function.Exact α β ∧ Function.Surjective β := by
  letI := noetherianOverField s
  letI := AtInfinity.noetherianProjectionProper I
  let H := exceptional_isPolarizedBundle I n h (zσ)
  letI : IsProper eπ := (H.proper_flat n k _ _ _).1
  letI : Flat eπ := (H.proper_flat n k _ _ _).2
  letI := noetherianOverField (zσ)
  letI := noetherianOverField (bπ ≫ s)
  letI := noetherianOverField (eπ ≫ zσ)
  let hr := polarized_pureDimension n k eπ (zσ) (exceptionalConormalLine I) H
  let D := regularBlowupChowEquiv I n h s p
  let T := fun a : ChowGroup (.ofField (zσ)) p ↦ ((-1:ℤ)^n) •
    chowChernFamily (exceptionalExcessSequence I).X₁ (eπ ≫ zσ) n (exceptionalExcess_rank I n h) n
      (Graded.pull eπ (zσ) (eπ ≫ zσ) rfl hr (Graded.single (zσ) p a)) p
  let L := fun a : ChowGroup (.ofField s) p ↦ D.symm (0,a)
  apply integralSequence (properChowPush eπ (zσ) p)
    (properChowPushOver eι (bπ ≫ s) (eπ ≫ zσ) (esq) p) (properChowPush I.subschemeι s p)
    (properChowPush bπ s p) T L
  · intro a
    exact (congrFun (regularBlowup_push_topExcess I n h (zσ) (Graded.single (zσ) p a)) p).trans
      (Pi.single_eq_same _ _)
  · intro a
    exact (regularBlowupChowEquiv_snd I n h s p (L a)).symm.trans
      (congrArg Prod.snd (D.apply_symm_apply (0,a)))
  · intro a
    exact (regularBlowupChowEquiv_symm_center I n h s p a).symm
  · intro y
    exact DFunLike.congr_fun (properSquare eι bπ eπ I.subschemeι
      (IsPullback.of_hasPullback bπ I.subschemeι).w (eπ ≫ zσ)
      (bπ ≫ s) (zσ) s (esq) rfl rfl rfl p) y
  · intro a
    change D.symm (0,-a) = -D.symm (0,a)
    rw [←map_neg]
    simp
  · exact jointDetection eι (exceptional_regular I) (bπ ≫ s) n eπ (zσ) (esq) H p
  · intro b
    let u := (D b).1
    let a := (D b).2
    let S := ChowChern.expansionIso eπ (zσ) H
    let y := S (Fin.cons 0 (exceptionalSingle n (zσ) p u)) p
    refine ⟨y,a,?_⟩
    have hj : properChowPushOver eι (bπ ≫ s) (eπ ≫ zσ) (esq) p y =
        D.symm (u,0) := (regularBlowupChowEquiv_symm_exceptional I n h s p u).symm
    rw [hj]
    change D.symm (u,0) + D.symm (0,a) = b
    rw [←map_add]
    have hp : (u,0) + (0,a) = D b := by
      apply Prod.ext <;> simp [u,a]
    rw [hp,D.symm_apply_apply]

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

module

public import TruthMines.Results.FiveBody.StoppingCollision

/-!
# Phase Change Maps, Collision Measure, and Reduction

Inner/outer Jacobi maps, energy totals/windows, Jacobi rules, phase slices, collision cells/control/covering/nullity, and reduction to stopped segments.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## The two interior groupings of five ordered labels

In the first grouping the third particle joins the first binary.
In the second grouping the last two particles form another binary.
Either choice leaves three centers with velocities and two internal
Jacobi vectors with momenta.
-/

namespace PhaseChange

abbrev Bundle := (PairPhase × PairPhase) × PairPhase × (PairPhase × PairPhase)
abbrev Centers := Fin 3 → PairPhase

def unpack (z : Bundle) : Fin 5 → PairPhase :=
  ![z.1.1,z.1.2,z.2.1,z.2.2.1,z.2.2.2]

def pack {ι : Type*} (e : Fin 5 ≃ ι) : FullPhase ι ≃ₗ[ℝ] Bundle where
  toFun z :=
    (((z.1 (e 0),z.2 (e 0)),(z.1 (e 1),z.2 (e 1))),
      (z.1 (e 2),z.2 (e 2)),(z.1 (e 3),z.2 (e 3)),(z.1 (e 4),z.2 (e 4)))
  invFun z := (fun i => (unpack z (e.symm i)).1,fun i => (unpack z (e.symm i)).2)
  left_inv z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      obtain ⟨j,rfl⟩ := e.surjective i <;> simp only [e.symm_apply_apply] <;> fin_cases j <;> rfl
  right_inv z := by simp only [e.symm_apply_apply]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def regroup : Bundle ≃ₗ[ℝ] Bundle where
  toFun z := ((z.1.1,z.2.1),z.1.2,z.2.2)
  invFun z := ((z.1.1,z.2.1),z.1.2,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gatherTriple : Bundle ≃ₗ[ℝ] (Centers × Interior) where
  toFun z := (![z.1.1,z.2.2.1,z.2.2.2],z.1.2,z.2.1)
  invFun z := ((z.1 0,z.2.1),z.2.2,z.1 1,z.1 2)
  left_inv _ := rfl
  right_inv z := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_add' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_smul' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

def gatherTwo : Bundle ≃ₗ[ℝ] (Centers × Interior) where
  toFun z := (![z.1.1,z.2.1,z.2.2.1],z.2.2.2,z.1.2)
  invFun z := ((z.1 0,z.2.2),z.1 1,z.1 2,z.2.1)
  left_inv _ := rfl
  right_inv z := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_add' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_smul' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

def oneTriple (m : Masses) : Bundle ≃ₗ[ℝ] (Centers × Interior) :=
  (m.pair.split.prodCongr (LinearEquiv.refl ℝ _)).trans
    (regroup.trans ((m.triple.split.prodCongr (LinearEquiv.refl ℝ _)).trans gatherTriple))

def twoBinaries (m : Masses) : Bundle ≃ₗ[ℝ] (Centers × Interior) :=
  (m.pair.split.prodCongr ((LinearEquiv.refl ℝ _).prodCongr m.outer.split)).trans gatherTwo

theorem oneTriple_apply (m : Masses) (a b c d e : PairPhase) :
    oneTriple m ((a,b),c,d,e) =
      (![m.triple.combine (m.pair.combine a b) c,d,e],
       m.triple.relative (m.pair.combine a b) c,m.pair.relative a b) := rfl

theorem twoBinaries_apply (m : Masses) (a b c d e : PairPhase) :
    twoBinaries m ((a,b),c,d,e) =
      (![m.pair.combine a b,c,m.outer.combine d e],m.outer.relative d e,m.pair.relative a b) := rfl

end PhaseChange

/-!
## Jacobi coordinates for the three remaining centers

Any two of the three centers can be paired first, independently of
the choice of the interior hierarchy. The resulting order of variables
is the one used in the angular volume estimates.
-/

namespace PhaseChange

abbrev Arrangement := Equiv.Perm (Fin 3)
abbrev Three := (PairPhase × PairPhase) × PairPhase

def arrange (e : Arrangement) : Centers ≃ₗ[ℝ] Three where
  toFun z := ((z (e 0),z (e 1)),z (e 2))
  invFun z := fun i => ![z.1.1,z.1.2,z.2] (e.symm i)
  left_inv z := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [e.symm_apply_apply]
    fin_cases j <;> rfl
  right_inv z := by simp only [e.symm_apply_apply]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rearrange : Three ≃ₗ[ℝ] Three where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def collect : Three ≃ₗ[ℝ] PairPhase × Exterior where
  toFun z := (z.1.1,z.1.2.1,z.2,z.1.2.2)
  invFun z := ((z.1,(z.2.1,z.2.2.2)),z.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def exterior (a b : PairMass) (e : Arrangement) : Centers ≃ₗ[ℝ] PairPhase × Exterior :=
  (arrange e).trans ((a.split.prodCongr (LinearEquiv.refl ℝ _)).trans
    (rearrange.trans ((b.split.prodCongr (LinearEquiv.refl ℝ _)).trans collect)))

theorem exterior_apply (a b : PairMass) (e : Arrangement) (z : Centers) :
    exterior a b e z =
      let c := a.combine (z (e 0)) (z (e 1))
      let y := b.relative c (z (e 2))
      (b.combine c (z (e 2)),y.1,a.relative (z (e 0)) (z (e 1)),y.2) := rfl

/-- All four Jacobi vectors and momenta, with center and total velocity. -/
def coordinates {ι : Type*} (p : Fin 5 ≃ ι) (I : Bundle ≃ₗ[ℝ] Centers × Interior)
    (a b : PairMass) (e : Arrangement) : FullPhase ι ≃ₗ[ℝ] PairPhase × Phase :=
  (pack p).trans (I.trans (((exterior a b e).prodCongr (LinearEquiv.refl ℝ _)).trans
    (LinearEquiv.prodAssoc ℝ _ _ _)))

def directOrder : Phase ≃ₗ[ℝ] DirectPhase where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option synthInstance.maxSize 4096 in
scoped instance configHaar {ι : Type*} [Fintype ι] : Measure.IsAddHaarMeasure (volume : Measure (Config ι)) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : ι => (volume : Measure Space)))
  infer_instance

end PhaseChange

/-!
## Full conserved quantities in an arbitrary order of the five labels
-/

section

namespace PhaseChange

def kineticTerm (a : ℝ) (z : PairPhase) := (a/2)*‖z.2‖^2
def potentialTerm (a b : ℝ) (x y : PairPhase) := a*b*newton (y.1-x.1)
def spinTerm (a : ℝ) (z : PairPhase) := a • spin z.1 z.2
def mixedTerm (a : ℝ) (z : PairPhase) := a * ⟪z.1,z.2⟫

lemma potential_swap (a b : ℝ) (x y : PairPhase) :
    potentialTerm b a y x = potentialTerm a b x y := by
  unfold potentialTerm newton
  rw [norm_sub_rev,mul_comm b a]

@[simp] lemma potential_self (a : ℝ) (x : PairPhase) : potentialTerm a a x x = 0 := by
  simp [potentialTerm,newton]

def fiveTerms {A : Type*} [Add A] (f : ℝ → PairPhase → A) (m : Masses) (z : Bundle) :=
  f m.pair.a z.1.1 + f m.pair.b z.1.2 + f m.third z.2.1 +
    f m.outer.a z.2.2.1 + f m.outer.b z.2.2.2

def tenTerms (m : Masses) (z : Bundle) : ℝ :=
  let v := potentialTerm
  let a := z.1.1
  let b := z.1.2
  let c := z.2.1
  let d := z.2.2.1
  let e := z.2.2.2
  v m.pair.a m.pair.b a b + v m.pair.a m.third a c + v m.pair.b m.third b c +
    v m.pair.a m.outer.a a d + v m.pair.b m.outer.a b d + v m.third m.outer.a c d +
    v m.pair.a m.outer.b a e + v m.pair.b m.outer.b b e + v m.third m.outer.b c e +
    v m.outer.a m.outer.b d e

def energy (m : Masses) (z : Bundle) := fiveTerms kineticTerm m z + tenTerms m z

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (e : Fin 5 ≃ ι)

include hw in
lemma terms_eq {A : Type*} [AddCommMonoid A] (f : ℝ → PairPhase → A) (z : FullPhase ι) :
    fiveTerms f (labelMasses w hw e) (pack e z) = ∑ i, f (w i) (z.1 i,z.2 i) := by
  rw [← e.sum_comp]
  simp [fiveTerms,labelMasses,pack,Fin.sum_univ_succ,add_assoc]

lemma sum_ten (a b c d e : ℝ) (A B C D E : PairPhase) :
    (∑ i : Fin 5, ∑ j : Fin 5, potentialTerm (![a,b,c,d,e] i) (![a,b,c,d,e] j)
      (![A,B,C,D,E] i) (![A,B,C,D,E] j)) / 2 =
      potentialTerm a b A B + potentialTerm a c A C + potentialTerm b c B C +
      potentialTerm a d A D + potentialTerm b d B D + potentialTerm c d C D +
      potentialTerm a e A E + potentialTerm b e B E + potentialTerm c e C E +
      potentialTerm d e D E := by
  simp [Fin.sum_univ_succ]
  rw [potential_swap a b A B,potential_swap a c A C,potential_swap b c B C,
    potential_swap a d A D,potential_swap b d B D,potential_swap c d C D,
    potential_swap a e A E,potential_swap b e B E,potential_swap c e C E,potential_swap d e D E]
  ring

include hw in
lemma potential_eq (z : FullPhase ι) :
    tenTerms (labelMasses w hw e) (pack e z) = potential w z.1 := by
  let f (i j : ι) := potentialTerm (w i) (w j) (z.1 i,z.2 i) (z.1 j,z.2 j)
  change _ = (∑ i, ∑ j, f i j)/2
  have he : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f (e i) (e j) := by
    rw [← e.sum_comp (fun i => ∑ j, f i j)]
    exact Finset.sum_congr rfl fun i _ => (e.sum_comp (f (e i))).symm
  rw [he]
  let g (i : Fin 5) : PairPhase := (z.1 (e i),z.2 (e i))
  have hm : (fun i => w (e i)) = ![w (e 0),w (e 1),w (e 2),w (e 3),w (e 4)] := by
    funext i; fin_cases i <;> rfl
  have hg : g = ![g 0,g 1,g 2,g 3,g 4] := by funext i; fin_cases i <;> rfl
  change _ = (∑ i, ∑ j, potentialTerm ((fun k => w (e k)) i) ((fun k => w (e k)) j)
    (g i) (g j))/2
  rw [hm,hg,sum_ten]
  rfl

include hw in
lemma energy_eq (z : FullPhase ι) :
    energy (labelMasses w hw e) (pack e z) = totalEnergy w z.1 z.2 := by
  rw [energy,terms_eq, potential_eq]
  rfl

end PhaseChange

end

/-!
## Uniform kinetic window in the innermost momentum

Freeze the other variables, including the free center. The potential
can change with the binary separation, but the energy is affine in
the square of the remaining momentum with a known positive slope.
-/

namespace PhaseChange

def relativeKinetic (m : PairMass) (z : PairPhase) := ‖z.2‖^2 / (2*m.μ)

lemma kinetic_split (m : PairMass) (a b : PairPhase) :
    kineticTerm m.a a + kineticTerm m.b b =
      kineticTerm m.total (m.combine a b) + relativeKinetic m (m.relative a b) := by
  have hp := m.μ_pos
  simp only [kineticTerm,PairMass.combine,relativeKinetic,PairMass.relative,
    norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  rw [show (m.μ * ‖b.2-a.2‖)^2 / (2*m.μ) = m.μ * ‖b.2-a.2‖^2 / 2 by field_simp]
  linarith only [m.jacobi_norm a.2 b.2]

lemma kinetic_recover (m : PairMass) (b z : PairPhase) :
    kineticTerm m.a (m.recover b z).1 + kineticTerm m.b (m.recover b z).2 =
      kineticTerm m.total b + relativeKinetic m z := by
  rw [kinetic_split,m.combine_recover,m.relative_recover]

lemma energy_recover (m : Masses) (b c d e : PairPhase) (x p : Space) :
    energy m (m.pair.recover b (x,p),c,d,e) =
      energy m (m.pair.recover b (x,0),c,d,e) + ‖p‖^2/(2*m.pair.μ) := by
  have he : tenTerms m (m.pair.recover b (x,p),c,d,e) =
      tenTerms m (m.pair.recover b (x,0),c,d,e) := rfl
  simp only [energy,fiveTerms,kinetic_recover,he,relativeKinetic,norm_zero]
  ring

inductive Grouping
  | triple
  | two

def hierarchy (m : Masses) : Grouping → Bundle ≃ₗ[ℝ] Centers × Interior
  | .triple => oneTriple m
  | .two => twoBinaries m

lemma energy_inverse (m : Masses) (h : Grouping) (z : Centers) (y : PairPhase) (x p : Space) :
    energy m ((hierarchy m h).symm (z,y,x,p)) =
      energy m ((hierarchy m h).symm (z,y,x,0)) + ‖p‖^2/(2*m.pair.μ) := by
  cases h with
  | triple =>
    exact energy_recover m (m.triple.recover (z 0) y).1 (m.triple.recover (z 0) y).2
      (z 1) (z 2) x p
  | two =>
    exact energy_recover m (z 0) (z 1) (m.outer.recover (z 2) y).1
      (m.outer.recover (z 2) y).2 x p

def energyBase (m : Masses) (h : Grouping) (a b : PairMass) (e : Arrangement)
    (w : PairPhase) (o : Exterior) (y p x : Space) :=
  energy m ((hierarchy m h).symm ((exterior a b e).symm (w,o),(y,p),x,0))

def energyStart (m : Masses) (h : Grouping) (a b : PairMass) (e : Arrangement)
    (w : PairPhase) (E : ℝ) (o : Exterior) (y p x : Space) :=
  2*m.pair.μ * (-E - energyBase m h a b e w o y p x)

lemma energy_window {ι : Type*} [Fintype ι] {M : ι → ℝ} (hM : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (a b : PairMass) (e : Arrangement)
    {w : PairPhase} {o : Exterior} {y u x z : Space} {s : FullPhase ι} {E : ℝ}
    (hc : coordinates p (hierarchy (labelMasses M hM p) h) a b e s = (w,o,(y,u),x,z))
    (he : |totalEnergy M s.1 s.2| ≤ E) :
    let m := labelMasses M hM p
    let r := energyStart m h a b e w E o y u x
    r ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ r + 4*m.pair.μ*E := by
  let m := labelMasses M hM p
  have hs : pack p s = (hierarchy m h).symm ((exterior a b e).symm (w,o),(y,u),x,z) := by
    have hu := (coordinates p (hierarchy m h) a b e).symm_apply_apply s
    rw [hc] at hu
    exact (congrArg (pack p) hu.symm).trans ((pack p).apply_symm_apply _)
  rw [← energy_eq hM p,hs,energy_inverse] at he
  have hp := m.pair.μ_pos
  obtain ⟨hl,hu⟩ := abs_le.mp he
  change -E ≤ energyBase m h a b e w o y u x + ‖z‖^2/(2*m.pair.μ) at hl
  change energyBase m h a b e w o y u x + ‖z‖^2/(2*m.pair.μ) ≤ E at hu
  change 2*m.pair.μ * (-E - energyBase m h a b e w o y u x) ≤ ‖z‖^2 ∧
    ‖z‖^2 ≤ 2*m.pair.μ * (-E - energyBase m h a b e w o y u x) + 4*m.pair.μ*E
  field_simp at hl hu
  constructor <;> linarith only [hl,hu]

end PhaseChange

/-!
## Splitting additive quantities across a whole Jacobi tree

The same argument applies to mass-weighted positions and velocities,
kinetic energy, angular momentum, inertia and the mixed moment. Both
groupings allow all six choices of exterior order.
-/

section

namespace PhaseChange

def weights (m : Masses) : Grouping → Fin 3 → ℝ
  | .triple => ![m.triple.total,m.outer.a,m.outer.b]
  | .two => ![m.pair.total,m.third,m.outer.total]

lemma weights_pos (m : Masses) (h : Grouping) (i : Fin 3) : 0 < weights m h i := by
  cases h <;> fin_cases i
  · exact m.triple.total_pos
  · exact m.outer.ha
  · exact m.outer.hb
  · exact m.pair.total_pos
  · exact m.positive
  · exact m.outer.total_pos

def nextPair (m : Masses) : Grouping → PairMass
  | .triple => m.triple
  | .two => m.outer

def firstOuter (m : Masses) (h : Grouping) (e : Arrangement) : PairMass :=
  ⟨weights m h (e 0),weights m h (e 1),weights_pos _ _ _,weights_pos _ _ _⟩

def lastOuter (m : Masses) (h : Grouping) (e : Arrangement) : PairMass :=
  ⟨(firstOuter m h e).total,weights m h (e 2),(firstOuter m h e).total_pos,weights_pos _ _ _⟩

lemma last_total (m : Masses) (h : Grouping) (e : Arrangement) :
    (lastOuter m h e).total = m.total := by
  have he := Equiv.sum_comp e (weights m h)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he
  change weights m h (e 0) + weights m h (e 1) + weights m h (e 2) = _
  rw [add_assoc]
  refine he.trans ?_
  cases h <;> simp [weights,Masses.triple,Masses.total,PairMass.total]
  ring

variable {A : Type*} [AddCommMonoid A]
    {f : ℝ → PairPhase → A} {g : PairMass → PairPhase → A}

def SplitRule (f : ℝ → PairPhase → A) (g : PairMass → PairPhase → A) :=
  ∀ (m : PairMass) (x y : PairPhase),
    f m.a x + f m.b y = f m.total (m.combine x y) + g m (m.relative x y)

lemma inner_split (hs : SplitRule f g) (m : Masses) (h : Grouping) (z : Bundle) :
    fiveTerms f m z = (∑ i, f (weights m h i) ((hierarchy m h z).1 i)) +
      (g m.pair (hierarchy m h z).2.2 + g (nextPair m h) (hierarchy m h z).2.1) := by
  obtain ⟨⟨a,b⟩,c,d,e⟩ := z
  cases h with
  | triple =>
    simp [fiveTerms,hierarchy,oneTriple_apply,weights,nextPair,Fin.sum_univ_succ]
    rw [hs m.pair a b]
    have he := hs m.triple (m.pair.combine a b) c
    change f m.pair.total (m.pair.combine a b) + f m.third c = _ at he
    rw [← add_assoc,add_right_comm _ (g _ _),he]
    ac_rfl
  | two =>
    simp [fiveTerms,hierarchy,twoBinaries_apply,weights,nextPair,Fin.sum_univ_succ]
    rw [hs m.pair a b,add_assoc _ (f m.outer.a d),hs m.outer d e]
    ac_rfl

def outerTerms (g : PairMass → PairPhase → A) (m : Masses) (h : Grouping)
    (e : Arrangement) (o : Exterior) :=
  g (firstOuter m h e) o.2.1 + g (lastOuter m h e) (o.1,o.2.2)

lemma outer_split (hs : SplitRule f g) (m : Masses) (h : Grouping) (e : Arrangement)
    (z : Centers) :
    let a := firstOuter m h e
    let b := lastOuter m h e
    (∑ i, f (weights m h i) (z i)) =
      f m.total (exterior a b e z).1 + outerTerms g m h e (exterior a b e z).2 := by
  let a := firstOuter m h e
  let b := lastOuter m h e
  rw [← Equiv.sum_comp e]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f a.a (z (e 0)) + (f a.b (z (e 1)) + f b.b (z (e 2))) =
    f m.total (b.combine (a.combine (z (e 0)) (z (e 1))) (z (e 2))) +
      (g a (a.relative (z (e 0)) (z (e 1))) +
       g b (b.relative (a.combine (z (e 0)) (z (e 1))) (z (e 2))))
  rw [← add_assoc,hs a,add_right_comm _ (g a _),← last_total m h e]
  have he := hs b (a.combine (z (e 0)) (z (e 1))) (z (e 2))
  change f a.total _ + f b.b _ = _ at he
  rw [he]
  ac_rfl

end PhaseChange

end

/-!
## Conservation laws expressed in reduced coordinates
-/

section

namespace PhaseChange

def orbital (_ : PairMass) (z : PairPhase) := spin z.1 z.2
def relativeMixed (_ : PairMass) (z : PairPhase) := ⟪z.1,z.2⟫
def massPosition (a : ℝ) (z : PairPhase) := a • z.1
def massVelocity (a : ℝ) (z : PairPhase) := a • z.2
def zeroTerm (_ : PairMass) (_ : PairPhase) : Space := 0

lemma spin_rule : SplitRule spinTerm orbital :=
  fun m x y => m.jacobi_spin x.1 y.1 x.2 y.2

lemma mixed_rule : SplitRule mixedTerm relativeMixed :=
  fun m x y => m.jacobi_inner x.1 y.1 x.2 y.2

lemma position_rule : SplitRule massPosition zeroTerm := by
  intro m x y
  rw [zeroTerm,add_zero]
  exact (m.momentum x.1 y.1).symm

lemma velocity_rule : SplitRule massVelocity zeroTerm := by
  intro m x y
  rw [zeroTerm,add_zero]
  exact (m.momentum x.2 y.2).symm

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

def jacobi : FullPhase ι ≃ₗ[ℝ] PairPhase × Phase :=
  let m := labelMasses M hm p
  coordinates p (hierarchy m h) (firstOuter m h e) (lastOuter m h e) e

def reducedSum {A : Type*} [AddCommMonoid A] (g : PairMass → PairPhase → A)
    (m : Masses) (h : Grouping) (e : Arrangement) (z : Phase) :=
  outerTerms g m h e z.1 + (g m.pair z.2.2 + g (nextPair m h) z.2.1)

theorem split_sum {A : Type*} [AddCommMonoid A]
    {f : ℝ → PairPhase → A} {g : PairMass → PairPhase → A} (rule : SplitRule f g)
    (z : FullPhase ι) :
    let m := labelMasses M hm p
    let r := jacobi hm p h e z
    (∑ i, f (M i) (z.1 i,z.2 i)) = f m.total r.1 + reducedSum g m h e r.2 := by
  let m := labelMasses M hm p
  rw [← terms_eq hm p,inner_split rule m h,outer_split rule m h e,add_assoc]
  rfl

theorem angular_coordinates (z : FullPhase ι) :
    let m := labelMasses M hm p
    let r := jacobi hm p h e z
    totalSpin M z.1 z.2 = spinTerm m.total r.1 + (outerSpin r.2.1 +
      (spin r.2.2.2.1 r.2.2.2.2 + spin r.2.2.1.1 r.2.2.1.2)) :=
  split_sum hm p h e spin_rule z

theorem center_coordinates (z : FullPhase ι) :
    let m := labelMasses M hm p
    let r := jacobi hm p h e z
    moment M z.1 = m.total • r.1.1 ∧ moment M z.2 = m.total • r.1.2 := by
  constructor
  · simpa only [reducedSum,outerTerms,zeroTerm,zero_add,add_zero,massPosition,moment] using
      split_sum hm p h e position_rule z
  · simpa only [reducedSum,outerTerms,zeroTerm,zero_add,add_zero,massVelocity,moment] using
      split_sum hm p h e velocity_rule z

end PhaseChange

end

/-!
## Lifting uniform reduced estimates to physical phase space

The reduced test can depend on the center-of-mass state. Freeze this
state before using the innermost energy window.
-/

section

namespace PhaseChange

set_option synthInstance.maxSize 512

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

lemma slice_integral (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} (hZ : MeasurableSet Z)
    {G : E → ENNReal} (hG : Measurable G) {C : ENNReal}
    (hs : ∀ x, G x ≠ 0 → (e x).1 ∈ Z)
    (hf : ∀ w ∈ Z, (∫⁻ y, G (e.symm (w,y))) ≤ C) :
    (∫⁻ x, G x) ≤ jacobian e * volume Z * C := by
  let f := G ∘ e.symm
  have hm : Measurable f := hG.comp e.symm.toContinuousLinearEquiv.continuous.measurable
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hu : (∫⁻ z, f z) ≤ volume Z * C := by
    rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable,mul_comm,
      ← setLIntegral_const,← lintegral_indicator hZ]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ Z
    · rw [indicator_of_mem hw]
      exact hf w hw
    · have h : ∀ y, f (w,y) = 0 := by
        intro y
        by_contra hn
        have := hs _ hn
        rw [e.apply_symm_apply] at this
        exact hw this
      simp [h,hw]
  have hi : G = fun x => f (e x) := by ext; simp [f]
  rw [hi,← lintegral_map hm he, Measure.isAddLeftInvariant_eq_smul (volume.map e) volume,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,mul_assoc]
  exact mul_le_mul_right hu _

def fiber (e : E ≃ₗ[ℝ] PairPhase × A) (s : Set E) (w : PairPhase) :=
  {z : A | e.symm (w,z) ∈ s}

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure A)] in
lemma measurable_fiber (e : E ≃ₗ[ℝ] PairPhase × A) {s : Set E} (hs : MeasurableSet s)
    (w : PairPhase) : MeasurableSet (fiber e s w) :=
  (hs.preimage e.symm.toContinuousLinearEquiv.continuous.measurable).preimage
    (measurable_const.prodMk measurable_id)

lemma slice_volume (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} (hZ : MeasurableSet Z)
    {s : Set E} (hs : MeasurableSet s) {C : ENNReal}
    (hz : ∀ x ∈ s, (e x).1 ∈ Z) (hf : ∀ w ∈ Z, volume (fiber e s w) ≤ C) :
    volume s ≤ jacobian e * volume Z * C := by
  have h : volume s = ∫⁻ x, s.indicator (fun _ => (1 : ENNReal)) x := by
    rw [lintegral_indicator hs,setLIntegral_const,one_mul]
  rw [h]
  refine slice_integral e hZ (measurable_const.indicator hs) ?_ ?_
  · intro x hn
    exact hz x (by by_contra hu; simp [hu] at hn)
  · intro w hw
    have hu : (fun y => s.indicator (fun _ => (1 : ENNReal)) (e.symm (w,y))) =
        (fiber e s w).indicator (fun _ => (1 : ENNReal)) := by
      funext y
      by_cases hy : e.symm (w,y) ∈ s <;> simp [fiber,hy]
    rw [hu,lintegral_indicator (measurable_fiber e hs w),setLIntegral_const,one_mul]
    exact hf w hw

end PhaseChange

end

/-!
## Phase volume near an isolated collision

Allow a second pair to have unbounded velocity. Its entire internal
energy window has finite volume. In the first pair a radius cutoff R
costs at most a constant times R², enough for a null estimate.
-/

section

namespace PhaseChange

open Real
set_option synthInstance.maxSize 4096

def pairWindow (p : PairMass) (K R : ℝ) :=
  {z : PairPhase | ‖z.1‖ ≤ R ∧ ‖z.1‖*‖z.2‖ ≤ K ∧
    |‖z.2‖^2 / (2*p.μ) + (p.a*p.b)*newton z.1| ≤ K}

lemma measurable_pairWindow (p : PairMass) (K R : ℝ) : MeasurableSet (pairWindow p K R) := by
  simp only [pairWindow,ofPred_and,newton]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const))

def windowFactor (p : PairMass) (K : ℝ) := 64*K*(4*p.μ*K)*π

theorem pairWindow_volume (p : PairMass) {K R : ℝ} (hk : 0 ≤ K) (hr : 0 < R) :
    volume (pairWindow p K R) ≤ ENNReal.ofReal (windowFactor p K * R^2) := by
  have hp := p.μ_pos
  refine binary_volume (H := 4*p.μ*K) (by positivity) hr hk _ (measurable_pairWindow p K R)
    (fun x => 2*p.μ*(-K-p.a*p.b*newton x)) ?_
  rintro x z ⟨hx,hz,he⟩
  have hu := abs_le.mp he
  dsimp only at hx hz hu
  refine ⟨hx,hz,?_,?_⟩
  · have hh := (le_div_iff₀' (by positivity : 0 < 2*p.μ)).mp
      (sub_le_iff_le_add.mpr hu.1)
    exact hh
  · have hh := (div_le_iff₀' (by positivity : 0 < 2*p.μ)).mp (le_sub_iff_add_le.mpr hu.2)
    linarith only [hh]

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (e : Fin 5 ≃ ι)

def paired := (pack e).trans (twoBinaries (labelMasses m hm e))

def twinWindow (K R : ℝ) : Set (FullPhase ι) :=
  let w := labelMasses m hm e
  paired hm e ⁻¹' (Metric.closedBall (0 : Centers) K ×ˢ
    (pairWindow w.outer K K ×ˢ pairWindow w.pair K R))

lemma measurable_twinWindow (K R : ℝ) : MeasurableSet (twinWindow hm e K R) :=
  (measurableSet_closedBall.prod ((measurable_pairWindow _ K K).prod
    (measurable_pairWindow _ K R))).preimage (paired hm e).toContinuousLinearEquiv.continuous.measurable

scoped instance centersHaar : Measure.IsAddHaarMeasure (volume : Measure Centers) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin 3 => (volume : Measure PairPhase)))
  infer_instance

theorem twin_bound {K : ℝ} (hk : 0 < K) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ R : ℝ, 0 < R →
      volume (twinWindow hm e K R) ≤ c * ENNReal.ofReal (R^2) := by
  let w := labelMasses m hm e
  let j := paired hm e
  let c : ENNReal := (Measure.addHaarScalarFactor (volume.map j) volume : NNReal)
  have hc : c ≠ ⊤ := ENNReal.coe_ne_top
  let D := Metric.closedBall (0 : Centers) K
  have hd : volume D ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨c * (volume D * (ENNReal.ofReal (windowFactor w.outer K * K^2) *
    ENNReal.ofReal (windowFactor w.pair K))),by finiteness,?_⟩
  intro R hR
  let s := D ×ˢ (pairWindow w.outer K K ×ˢ pairWindow w.pair K R)
  have hs : MeasurableSet s := measurableSet_closedBall.prod
    ((measurable_pairWindow _ K K).prod (measurable_pairWindow _ K R))
  change volume (j ⁻¹' s) ≤ _
  have hj : Measurable j := j.toContinuousLinearEquiv.continuous.measurable
  rw [← Measure.map_apply hj hs,
    Measure.isAddLeftInvariant_eq_smul (volume.map j) volume,Measure.smul_apply,
    ENNReal.smul_def,smul_eq_mul]
  change c * volume s ≤ _
  unfold s
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod (α := PairPhase),
    Measure.prod_prod,mul_assoc,mul_assoc (volume D),mul_assoc (ENNReal.ofReal _)]
  apply mul_le_mul_right _ c
  apply mul_le_mul_right _ (volume D)
  refine mul_le_mul' (pairWindow_volume w.outer hk.le hk) ?_
  have hp := w.pair.μ_pos
  rw [← ENNReal.ofReal_mul (by unfold windowFactor; positivity)]
  exact pairWindow_volume _ hk.le hR

end PhaseChange

end

/-!
## Uniform pair bounds at a fixed stopping scale
-/

section

lemma PairMass.relative_energy (p : PairMass) (x y : PairPhase) :
    ‖(p.relative x y).2‖^2 / (2*p.μ) + (p.a*p.b)*newton (p.relative x y).1 =
      p.energy (y.1-x.1) (y.2-x.2) := by
  have hp := p.μ_pos
  rw [relative,energy]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  congr 1
  field_simp

lemma PairMass.relative_bound (p : PairMass) {x y : Space} {D E : ℝ}
    (hx : 0 < ‖x‖) (hd : ‖x‖ ≤ D) (he : |p.energy x y| ≤ E) :
    ‖y‖^2 * ‖x‖ ≤ (E*D+p.a*p.b)/(p.μ/2) := by
  rw [le_div_iff₀' (half_pos p.μ_pos)]
  have he' := mul_le_mul_of_nonneg_right (abs_le.mp he).2 hx.le
  rw [energy,newton,add_mul,mul_assoc _ (-(1/_)),neg_mul,one_div,
    inv_mul_cancel₀ hx.ne',mul_neg,mul_one] at he'
  have hu := mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans he)
  linarith only [he',hu]

def pairedEnergy (ι : Type*) [Fintype ι] (p : PairMass) (d B U : ℝ) :=
  max (allowance ι B) (p.μ/2*(2*U)^2+p.a*p.b/d)

namespace Guard

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B : ℝ} {q u : Config ι} {i j : ι}

variable {U : ℝ}

lemma controlled (h : Guard hm d B q u) (hu : SpeedCap m B U) (hij : i ≠ j)
    (hc : ‖q j-q i‖ ≤ d ∨ (Alone d q i ∧ Alone d q j)) :
    ‖(massesAt hm i j).center (u i) (u j)‖ ≤ U ∧
    |binding hm q u i j| ≤ pairedEnergy ι (massesAt hm i j) d B U := by
  let p := massesAt hm i j
  rcases hc with hne|⟨hi,hj⟩
  · have hn : ‖q j-q i‖ < 42*d := by linarith [h.positive]
    exact ⟨hu.group h i j hij hn,(h.pair_energy hij hn).trans (le_max_left _ _)⟩
  have h₁ := hu.single h i hi
  have h₂ := hu.single h j hj
  refine ⟨p.center_norm h₁ h₂,le_trans ?_ (le_max_right _ _)⟩
  have hp := mul_pos p.ha p.hb
  have hμ := p.μ_pos
  have hs : ‖u j-u i‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith)
  change |p.energy _ _| ≤ p.μ/2*(2*U)^2+p.a*p.b/d
  rw [PairMass.energy,newton,mul_neg,← mul_div_assoc,mul_one]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ p.μ/2*‖u j-u i‖^2),abs_neg,
    abs_of_nonneg (by positivity)]
  have hd := h.positive
  gcongr
  exact hi j hij

end Guard

end

/-!
## Fitting guard states into fixed windows
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K R : ℝ} {q u : Config ι} {i j : ι}

def relCap (ι : Type*) [Fintype ι] (p : PairMass) (d B U D : ℝ) :=
  (pairedEnergy ι p d B U * (2*D) + p.a*p.b)/(p.μ/2)

structure Fit (hm : ∀ i, 0 < m i) (d B U D K : ℝ) : Prop where
  size : 1 ≤ K
  pos : D ≤ K
  diam : 2*D ≤ K
  vel : U ≤ K
  energy : ∀ i j, pairedEnergy ι (massesAt hm i j) d B U ≤ K
  rel : ∀ i j, relCap ι (massesAt hm i j) d B U D ≤ K
  product : ∀ i j, (massesAt hm i j).μ * (relCap ι (massesAt hm i j) d B U D + 2*D) ≤ K

theorem fit_exists (hm : ∀ i, 0 < m i) (d B U D : ℝ) : ∃ K, Fit hm d B U D K := by
  have he : ∀ᶠ K : ℝ in atTop, ∀ i j, pairedEnergy ι (massesAt hm i j) d B U ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hr : ∀ᶠ K : ℝ in atTop, ∀ i j, relCap ι (massesAt hm i j) d B U D ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hp : ∀ᶠ K : ℝ in atTop, ∀ i j,
      (massesAt hm i j).μ * (relCap ι (massesAt hm i j) d B U D + 2*D) ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  suffices ∀ᶠ K in atTop, Fit hm d B U D K from this.exists
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop D,eventually_ge_atTop (2*D),
    eventually_ge_atTop U,he,hr,hp] with K h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

lemma positions_separation (hD : ‖q‖ ≤ D) (i j : ι) : ‖q j-q i‖ ≤ 2*D :=
  (norm_sub_le _ _).trans ((add_le_add ((norm_le_pi_norm q j).trans hD)
    ((norm_le_pi_norm q i).trans hD)).trans_eq (two_mul D).symm)

lemma Guard.fits (h : Guard hm d B q u) (hu : SpeedCap m B U) (hD : ‖q‖ ≤ D)
    (hf : Fit hm d B U D K) (hij : i ≠ j) (hr : ‖q j-q i‖ ≤ R)
    (hc : ‖q j-q i‖ ≤ d ∨ (Alone d q i ∧ Alone d q j)) :
    let p := massesAt hm i j
    ‖p.combine (q i,u i) (q j,u j)‖ ≤ K ∧
    p.relative (q i,u i) (q j,u j) ∈ pairWindow p K R ∧
    ‖u j-u i‖^2 * ‖q j-q i‖ ≤ K^2 := by
  let p := massesAt hm i j
  have hp := p.μ_pos
  obtain ⟨h₁,h₂⟩ := h.controlled hu hij hc
  have hd := positions_separation hD i j
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr (h.free.ne hij.symm))
  have hs : ‖u j-u i‖^2 * ‖q j-q i‖ ≤ relCap ι p d B U D := p.relative_bound hx hd h₂
  refine ⟨?_,⟨hr,?_,?_⟩,hs.trans ((hf.rel i j).trans (by nlinarith [hf.size]))⟩
  · rw [Prod.norm_def]
    exact max_le ((p.center_norm ((norm_le_pi_norm q i).trans hD)
      ((norm_le_pi_norm q j).trans hD)).trans hf.pos) (h₁.trans hf.vel)
  · change ‖q j-q i‖ * ‖p.μ • (u j-u i)‖ ≤ K
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_left_comm]
    apply le_trans _ (hf.product i j)
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hh : ‖u j-u i‖ ≤ ‖u j-u i‖^2+1 := by nlinarith [sq_nonneg (‖u j-u i‖-1)]
    linarith only [mul_le_mul_of_nonneg_right hh hx.le,hs,hd]
  · rw [PairMass.relative_energy]
    exact h₂.trans (hf.energy i j)

end

/-!
## One measurable collision cover for all choices of the other pair
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K R : ℝ} {q u : Config ι} {i j : ι}

def collisionCover (hm : ∀ i, 0 < m i) (K R : ℝ) :=
  ⋃ e : Fin 5 ≃ ι, twinWindow hm e K R

lemma measurable_cover (hm : ∀ i, 0 < m i) (K R : ℝ) :
    MeasurableSet (collisionCover hm K R) := by
  classical
  exact MeasurableSet.iUnion fun e => measurable_twinWindow hm e K R

lemma cover_volume (hm : ∀ i, 0 < m i) (hk : 0 < K) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ R : ℝ, 0 < R →
      volume (collisionCover hm K R) ≤ c * ENNReal.ofReal (R^2) := by
  classical
  choose c hc h using fun e => twin_bound hm e hk
  refine ⟨∑ e, c e,ENNReal.sum_ne_top.mpr (fun e _ => hc e),fun R hR => ?_⟩
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype,Finset.sum_mul]
  exact Finset.sum_le_sum fun e _ => h e R hR

lemma Guard.collision (h : Guard hm d B q u) (hu : SpeedCap m B U) (hD : ‖q‖ ≤ D)
    (hf : Fit hm d B U D K) (e : Fin 5 ≃ ι) (hij : i ≠ j) (hr : ‖q j-q i‖ ≤ R)
    (hd : R ≤ d) :
    (q,u) ∈ collisionCover hm K R ∧ ‖u j-u i‖^2 * ‖q j-q i‖ ≤ K^2 := by
  obtain ⟨p,rfl,rfl,ha,hb⟩ := h.order e hij (hr.trans hd)
  obtain ⟨h₁,h₂,h₃⟩ := h.fits hu hD hf hij hr (Or.inl (hr.trans hd))
  obtain ⟨h₄,h₅,_⟩ := h.fits hu hD hf (p.injective.ne (by decide : (3:Fin 5) ≠ 4))
    ((positions_separation hD _ _).trans hf.diam) hb
  refine ⟨mem_iUnion.mpr ⟨p,?_⟩,h₃⟩
  simp only [twinWindow,mem_preimage,mem_prod]
  refine ⟨?_,h₅,h₂⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by linarith [hf.size])).mpr
  intro k
  fin_cases k
  · exact h₁
  · have hh : ‖(q (p 2),u (p 2))‖ ≤ K := by
      rw [Prod.norm_def]
      exact max_le (((norm_le_pi_norm q (p 2)).trans hD).trans hf.pos)
        ((hu.single h (p 2) ha).trans hf.vel)
    exact hh
  · exact h₄

end

/-!
## Occupation of a shell on the way to a collision
-/

section

lemma shell_duration {a b K r : ℝ} {x : ℝ → Space} (hab : a ≤ b) (hk : 0 < K) (hr : 0 < r)
    (ha : ‖x a‖ = 2*r^2) (hb : ‖x b‖ = r^2)
    (h : ∀ t ∈ Icc a b, ∃ v, HasDerivAt x v t ∧ ‖v‖^2 * r^2 ≤ K^2) :
    r^3/K ≤ b-a := by
  have he : ‖x b-x a‖ ≤ (b-a)*(K/r) := by
    apply change_le_const hab
    intro t ht
    obtain ⟨v,hv,hu⟩ := h t ht
    refine ⟨v,hv,le_of_sq_le_sq ?_ (by positivity)⟩
    rwa [div_pow,le_div_iff₀ (by positivity)]
  have hh := norm_le_norm_sub_add (x a) (x b)
  rw [ha,hb,norm_sub_rev] at hh
  field_simp at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hh hr.le]

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K r T : ℝ} {q u : ℝ → Config ι} {i j : ι}

def dwell (hm : ∀ i, 0 < m i) (K r : ℝ) :=
  (collisionCover hm K (2*r^2)).indicator (fun _ => (1 : ENNReal))

theorem Regular.collision_pass (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T)
    (hg : ∀ t ∈ Icc 0 T, Guard hm d B (q t) (u t)) (hu : SpeedCap m B U)
    (hD : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ D) (hf : Fit hm d B U D K) (e : Fin 5 ≃ ι)
    (hij : i ≠ j) (hr : 0 < r) (hd : 2*r^2 ≤ d) (h₀ : 2*r^2 ≤ ‖q 0 j-q 0 i‖)
    (ht : ‖q T j-q T i‖ ≤ r^2) :
    ENNReal.ofReal (r^3/K) ≤ ∫⁻ t in Icc 0 T, dwell hm K r (q t,u t) := by
  let x (t : ℝ) := q t j-q t i
  have hc : ContinuousOn (fun t => ‖x t‖) (Icc 0 T) :=
    ((h.position_cont j).sub (h.position_cont i)).norm
  obtain ⟨b,hb,hb',hlo⟩ := first_descent hT hc (by linarith [sq_nonneg r] : r^2 ≤ ‖x 0‖) ht
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  obtain ⟨a,ha,ha',hhi⟩ := last_descent hb.1 (hc.mono hsub) h₀
    (by linarith [sq_nonneg r] : ‖x b‖ ≤ 2*r^2)
  have hu' : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.1
  have hs : Icc a b ⊆ Icc 0 T := hu'.trans hsub
  have hcell t (hz : t ∈ Icc a b) :=
    (hg t (hs hz)).collision hu (hD t (hs hz)) hf e hij (hhi t hz) hd
  have hel : r^3/K ≤ b-a := by
    apply shell_duration ha.2 (by linarith [hf.size]) hr ha' hb'
    intro t hz
    refine ⟨u t j-u t i,(hasDerivAt_pi.mp (h.position t (hs hz)) j).sub
      (hasDerivAt_pi.mp (h.position t (hs hz)) i),?_⟩
    exact (mul_le_mul_of_nonneg_left (hlo t (hu' hz)) (sq_nonneg _)).trans (hcell t hz).2
  refine le_trans (b := ∫⁻ _t in Icc a b, (1 : ENNReal)) ?_ ?_
  · rw [setLIntegral_const,one_mul,Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hel
  · refine (setLIntegral_mono' measurableSet_Icc ?_).trans (lintegral_mono_set hs)
    intro t hz
    rw [dwell,indicator_of_mem (hcell t hz).1]

end

/-!
## Nullity of arbitrarily close approaches below a fixed stopping scale

Even the different regular segments witnessing proximity at different
radii can be chosen independently.
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K r T : ℝ} {q u : ℝ → Config ι} {i j : ι}

def collisionCost (hm : ∀ i, 0 < m i) (K r : ℝ) (z : FullPhase ι) :=
  ENNReal.ofReal (K/r^3) * dwell hm K r z

lemma measurable_cost (hm : ∀ i, 0 < m i) (K r : ℝ) : Measurable (collisionCost hm K r) :=
  measurable_const.mul (measurable_const.indicator (measurable_cover hm K (2*r^2)))

lemma collision_cost_bound (hm : ∀ i, 0 < m i) (hk : 0 < K) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ r : ℝ, 0 < r →
      (∫⁻ z, collisionCost hm K r z) ≤ c * ENNReal.ofReal r := by
  obtain ⟨c,hc,he⟩ := cover_volume hm hk
  refine ⟨c * ENNReal.ofReal (4*K),by finiteness,fun r hr => ?_⟩
  unfold collisionCost dwell
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator (measurable_cover _ _ _),
    setLIntegral_const,one_mul]
  apply (mul_le_mul_right (he (2*r^2) (by positivity)) _).trans
  rw [mul_left_comm,mul_assoc c,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),show K/r^3*(2*r^2)^2 = 4*K*r by field_simp; ring]

lemma Regular.collision_payment (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T)
    (hg : ∀ t ∈ Icc 0 T, Guard hm d B (q t) (u t)) (hu : SpeedCap m B U)
    (hD : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ D) (hf : Fit hm d B U D K) (e : Fin 5 ≃ ι)
    (hij : i ≠ j) (hr : 0 < r) (hd : 2*r^2 ≤ d) (h₀ : 2*r^2 ≤ ‖q 0 j-q 0 i‖)
    (ht : ‖q T j-q T i‖ ≤ r^2) :
    1 ≤ ∫⁻ t in Icc 0 T, collisionCost hm K r (q t,u t) := by
  have hk : 0 < K := by linarith [hf.size]
  unfold collisionCost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (mul_le_mul_right (h.collision_pass hT hg hu hD hf e hij hr hd h₀ ht) _)
  rw [← ENNReal.ofReal_mul (by positivity),show K/r^3*(r^3/K) = 1 by field_simp,ENNReal.ofReal_one]

def Confined (hm : ∀ i, 0 < m i) (d B D T : ℝ) (z : FullPhase ι) : Prop :=
  ∀ ε > (0:ℝ), ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ (∀ t ∈ Icc 0 τ, Guard hm d B (q t) (u t)) ∧
    (∀ t ∈ Icc 0 τ, ‖q t‖ ≤ D) ∧ ∃ i j, i ≠ j ∧ ‖q τ j-q τ i‖ ≤ ε

theorem confined_null (hm : ∀ i, 0 < m i) (e : Fin 5 ≃ ι) (hd : 0 < d)
    (hu : SpeedCap m B U) (D T : ℝ) : volume {z | Confined hm d B D T z} = 0 := by
  obtain ⟨K,hf⟩ := fit_exists hm d B U D
  obtain ⟨c,hc,hb⟩ := collision_cost_bound hm (show 0 < K by linarith [hf.size])
  let r (n : ℕ) : ℝ := 1/(n+1 : ℝ)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => c * ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hr₀) (Or.inr hc)
  apply null_by_occupation (T := T) hm (fun n => collisionCost hm K (r n))
    (fun _ => measurable_cost _ _ _) hlim (fun n => hb _ (hr n))
  intro z hz
  change Confined hm d B D T z at hz
  obtain ⟨τ,q,u,hτ,rfl,hu',_⟩ := hz 1 one_pos
  have h₀ := hu'.free 0 (left_mem_Icc.mpr hτ.1)
  have he : Tendsto (fun n => 2*r n^2) atTop (𝓝 0) := by
    simpa using (hr₀.pow 2).const_mul 2
  have hs : ∀ᶠ n in atTop, ∀ i j, i ≠ j → 2*r n^2 ≤ ‖q 0 j-q 0 i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr (h₀.ne (Ne.symm hij)))
    exact (he.eventually_lt_const hh).mono fun _ h _ => h.le
  filter_upwards [hs,he.eventually_lt_const hd] with n hn hn'
  obtain ⟨b,x,y,ht,heq,hreg,hg,hD,i,j,hij,hj⟩ := hz (r n^2) (pow_pos (hr n) 2)
  refine ⟨b,x,y,ht,heq,hreg,hreg.collision_payment ht.1 hg hu hD hf e hij (hr n) hn'.le ?_ hj⟩
  rw [(Prod.mk.inj heq).1]
  exact hn i j hij

end

/-!
## Reduction of almost-everywhere global motion to the stopped sets

The input still required is decay in phase volume for initial conditions
paying the binary or triple costs. The sequence of speed scales may be
chosen separately for each bounded box.
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {M A B C v : ℝ} {z : FullPhase ι}

structure Box (m : ι → ℝ) (M : ℝ) (z : FullPhase ι) : Prop where
  size : ‖z‖ ≤ M
  energy : |totalEnergy m z.1 z.2| ≤ M
  angular : ‖totalSpin m z.1 z.2‖ ≤ M
  radius : inertia m z.1 ≤ M

def Failure (m : ι → ℝ) := {z : FullPhase ι | Function.Injective z.1 ∧ ¬Forward m z}

def BoundedApproach (m : ι → ℝ) (M : ℝ) :=
  {z : FullPhase ι | Function.Injective z.1 ∧ Box m M z ∧ Approaches m M z}

lemma exhaust (hm : ∀ i, 0 < m i) :
    Failure m ⊆ ⋃ n : ℕ, BoundedApproach m (n+1) := by
  intro z hz
  obtain ⟨n,hn⟩ := approaches_of_failure hm hz.1 hz.2
  obtain ⟨k,hk⟩ := exists_nat_gt (max (n:ℝ) (max ‖z‖ (max |totalEnergy m z.1 z.2|
    (max ‖totalSpin m z.1 z.2‖ (inertia m z.1)))))
  simp only [max_lt_iff] at hk
  obtain ⟨ht,h₁,h₂,h₃,h₄⟩ := hk
  refine mem_iUnion.mpr ⟨k,hz.1,⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  intro ε he
  obtain ⟨t,q,u,htt,hq⟩ := hn ε he
  exact ⟨t,q,u,⟨htt.1,by linarith [htt.2]⟩,hq⟩

variable [DecidableEq ι]

def Paying (hm : ∀ i, 0 < m i) (A B C M v : ℝ) :=
  {z : FullPhase ι | Box m M z ∧ ∃ (T : ℝ) (q u : ℝ → Config ι), T ∈ Icc 0 M ∧ (q 0,u 0) = z ∧
    Stopped hm A B v T q u ∧ Payment hm A C v T q u}

def positionLimit (C M v : ℝ) := M+3*(1/v^2+M*(C*v))

def residualSet (hm : ∀ i, 0 < m i) (B C M v : ℝ) :=
  {z : FullPhase ι | Confined hm (1/v^2) (B*v^2) (positionLimit C M v) M z}

theorem pay_or_confined (hp : Parameters hm A B C) (hv : 0 < v)
    (hz : z ∈ BoundedApproach m M) (h₀ : Prepared hm A B v z.1 z.2) :
    z ∈ Paying hm A B C M v ∪ residualSet hm B C M v := by
  by_cases hh : z ∈ Paying hm A B C M v
  · exact Or.inl hh
  right
  intro ε hε
  obtain ⟨T,q,u,ht,he,hr,hu⟩ := hz.2.2 ε hε
  subst z
  have hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t) := by
    intro t htt p
    by_contra! h
    obtain ⟨b,hb,hst,hpay⟩ := hr.payment hp hv h₀ ⟨t,htt,p,h.le⟩
    exact hh ⟨hz.2.1,b,q,u,⟨hb.1.le,hb.2.trans ht.2⟩,rfl,hst,hpay⟩
  have hst : Stopped hm A B v T q u := ⟨ht.1,hr,h₀,hs⟩
  refine ⟨T,q,u,ht,rfl,hr,hst.guard hp hv,?_,hu⟩
  intro t htt
  apply (hst.positions hp hv htt).trans
  have hq : ‖q 0‖ ≤ M := (norm_prod_le_iff.mp hz.2.1.size).1
  unfold positionLimit
  have hc := hp.speed
  gcongr
  exact htt.2.trans ht.2

theorem bounded_null (e : Fin 5 ≃ ι) (hp : Parameters hm A B C)
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hl : Tendsto w atTop atTop)
    (h : Tendsto (fun n => volume (Paying hm A B C M (w n))) atTop (𝓝 0)) :
    volume (BoundedApproach m M) = 0 := by
  apply null_by_tails (fun n z => z ∈ Paying hm A B C M (w n) ∪ residualSet hm B C M (w n))
    _ h
  · intro n
    refine (measure_union_le _ _).trans ?_
    have he : volume (residualSet hm B C M (w n)) = 0 :=
      confined_null hm e (div_pos one_pos (pow_pos (hw n) 2)) (hp.speed_cap (hw n)) _ _
    rw [he,add_zero]
  · intro z hz
    filter_upwards [hl.eventually (eventually_prepared hm hp.energy hz.1 z.2 A)] with n hn
    exact pay_or_confined hp (hw n) hz hn

theorem global_of_stop_decay (e : Fin 5 ≃ ι) (hp : Parameters hm A B C)
    (h : ∀ M : ℝ, 1 ≤ M → ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Tendsto w atTop atTop ∧
      Tendsto (fun n => volume (Paying hm A B C M (w n))) atTop (𝓝 0)) :
    volume (Failure m) = 0 := by
  apply measure_mono_null (exhaust hm)
  apply measure_iUnion_null
  intro n
  obtain ⟨w,hw,hl,he⟩ := h (n+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact bounded_null e hp w hw hl he

/-- The outstanding estimate can be supplied solely as a sequence of
measurable phase costs, with the pointwise inequality required only
along stopped regular trajectories that pass one of the two tests. -/
theorem global_of_costs (e : Fin 5 ≃ ι) (hp : Parameters hm A B C)
    (h : ∀ M : ℝ, 1 ≤ M → ∃ (w : ℕ → ℝ) (G : ℕ → FullPhase ι → ENNReal),
      (∀ n, 0 < w n) ∧ Tendsto w atTop atTop ∧ (∀ n, Measurable (G n)) ∧
      Tendsto (fun n => ∫⁻ z, G n z) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ T (q u : ℝ → Config ι), T ∈ Icc 0 M → Box m M (q 0,u 0) →
        Stopped hm A B (w n) T q u → Payment hm A C (w n) T q u →
          1 ≤ ∫⁻ t in Icc 0 T, G n (q t,u t)) :
    volume (Failure m) = 0 := by
  apply global_of_stop_decay e hp
  intro M hM
  obtain ⟨w,G,hw,hl,hg,hvol,ht⟩ := h M hM
  refine ⟨w,hw,hl,?_⟩
  have he : Tendsto (fun n => ENNReal.ofReal M * ∫⁻ z, G n z) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hvol
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [ht] with n hn
  rw [mul_comm,← one_mul (volume _)]
  apply newton_occupation hm (hg n)
  rintro _ ⟨hz,T,q,u,hT,rfl,hs,hu⟩
  exact ⟨T,q,u,hT,rfl,hs.regular,hn T q u hT hz hs hu⟩

end

end TruthMines.FiveBody

module
public import TruthMines.Results.LinearQuantumGV.UniformEvents

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset

/-- Uniform point masses of the action of a random matrix on each
fixed nonzero binary input. -/
def ExactActionUniform {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B : Ω → Word n → Word n) : Prop :=
  ∀ x : Word n, x≠0 → ∀ y : Word n,
    fraction (fun a : Ω => B a x=y) = 1/(2:ℝ)^n

def lowerShear {Ω : Type*} {n : ℕ} (B : Ω → Word n → Word n) (a : Ω)
    (p : PauliLabel n) : PauliLabel n := (p.1,p.2+B a p.1)

def upperShear {Ω : Type*} {n : ℕ} (B : Ω → Word n → Word n) (a : Ω)
    (p : PauliLabel n) : PauliLabel n := (p.1+B a p.2,p.2)

theorem word_add_self {n : ℕ} (x : Word n) : x+x=0 := by
  funext i
  exact bit_add_self (x i)

theorem word_add_add_cancel {n : ℕ} (x y : Word n) : (x+y)+y=x := by
  rw [add_assoc,word_add_self,add_zero]

theorem upperShear_involutive {Ω : Type*} {n : ℕ} (B : Ω → Word n → Word n) (a : Ω) :
    Function.Involutive (upperShear B a) := by
  rintro ⟨x,z⟩
  simp [upperShear,word_add_add_cancel]

@[simp] theorem lowerShear_zero {Ω : Type*} {n : ℕ} (B : Ω → Word n → Word n)
    (hB : ∀ a, B a 0=0) (a : Ω) : lowerShear B a 0=0 := by
  simp [lowerShear,hB]

@[simp] theorem upperShear_zero {Ω : Type*} {n : ℕ} (B : Ω → Word n → Word n)
    (hB : ∀ a, B a 0=0) (a : Ω) : upperShear B a 0=0 := by
  simp [upperShear,hB]

def threeShear {Ω : Type*} {n : ℕ} (B : Ω → Word n → Word n)
    (a : (Ω×Ω)×Ω) (p : PauliLabel n) : PauliLabel n :=
  lowerShear B a.2 (upperShear B a.1.2 (lowerShear B a.1.1 p))

def fourShear {Ω : Type*} {n : ℕ} (B : Ω → Word n → Word n)
    (a : ((Ω×Ω)×Ω)×Ω) (p : PauliLabel n) : PauliLabel n :=
  upperShear B a.2 (threeShear B a.1 p)

theorem uniform_shift {Ω : Type*} [Fintype Ω] {n : ℕ}
    {B : Ω → Word n → Word n} (h : ExactActionUniform B)
    {x : Word n} (hx : x≠0) (v y : Word n) :
    fraction (fun a : Ω => v+B a x=y) = 1/(2:ℝ)^n := by
  have he : ∀ a : Ω, v+B a x=y ↔ B a x=y-v := by
    intro a
    rw [add_comm v,eq_sub_iff_add_eq]
  rw [fraction_congr he,h x hx]

theorem threeShear_point_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (B : Ω → Word n → Word n) (hB : ∀ a, B a 0=0)
    (hU : ExactActionUniform B) (x z : Word n) (hx : x≠0) (u v : Word n) :
    fraction (fun a : (Ω×Ω)×Ω => threeShear B a (x,z)=(u,v)) ≤
      2*(1/(2:ℝ)^n)^2 := by
  classical
  let p : ℝ := 1/(2:ℝ)^n
  have hp : 0≤p := by dsimp [p]; positivity
  let Y (a : Ω) := z+B a x
  let X (a : Ω×Ω) := x+B a.2 (Y a.1)
  have hY : ∀ y, fraction (fun a : Ω => Y a=y)=p := by
    intro y
    exact uniform_shift hU hx z y
  have hXcond : ∀ a : Ω, Y a≠0 → ∀ u,
      fraction (fun b : Ω => X (a,b)=u)=p := by
    intro a ha u
    exact uniform_shift hU ha x u
  have hJoint (u v : Word n) (hv : v≠0) :
      fraction (fun a : Ω×Ω => X a=u ∧ Y a.1=v)=p*p := by
    have hcond : ∀ a : Ω,
        fraction (fun b : Ω => X (a,b)=u ∧ Y a=v) = if Y a=v then p else 0 := by
      intro a
      by_cases h : Y a=v
      · have hn : Y a≠0 := fun hz => hv (h.symm.trans hz)
        simp only [h,if_true,and_true]
        exact hXcond a hn u
      · simp [h,fraction]
    rw [fraction_conditional (fun a : Ω => Y a=v)
      (fun a : Ω×Ω => X a=u ∧ Y a.1=v) p hcond,hY]
  have hX : ∀ u, fraction (fun a : Ω×Ω => X a=u) ≤2*p := by
    intro u
    have hh := fraction_good_bad (fun a : Ω => Y a=0)
      (fun a : Ω×Ω => X a=u) p hp (fun a ha => (hXcond a ha u).le)
    rw [hY] at hh
    linarith
  have hXY_nonzero : ∀ a : Ω×Ω, (X a,Y a.1)≠(0,0) := by
    intro a h
    have hY0 : Y a.1=0 := congrArg Prod.snd h
    have hX0 : X a=0 := congrArg Prod.fst h
    apply hx
    simpa [X,hY0,hB] using hX0
  by_cases hu : u=0
  · subst u
    by_cases hv : v=0
    · subst v
      have hz : ∀ a : (Ω×Ω)×Ω, threeShear B a (x,z)≠(0,0) := by
        intro a h
        have hX0 : X a.1=0 := congrArg Prod.fst h
        have hY0 : Y a.1.1=0 := by
          have h2 := congrArg Prod.snd h
          change Y a.1.1 + B a.2 (X a.1)=0 at h2
          simpa [hX0,hB] using h2
        exact hXY_nonzero a.1 (Prod.ext hX0 hY0)
      rw [fraction_false hz]
      positivity
    · have h : ∀ a : (Ω×Ω)×Ω,
          threeShear B a (x,z)=(0,v) ↔ X a.1=0 ∧ Y a.1.1=v := by
        intro a
        change (X a.1,Y a.1.1+B a.2 (X a.1))=(0,v) ↔ _
        constructor
        · intro he
          have h1 : X a.1=0 := congrArg Prod.fst he
          have h2 := congrArg Prod.snd he
          exact ⟨h1,by simpa [h1,hB] using h2⟩
        · rintro ⟨h1,h2⟩
          exact Prod.ext h1 (by simp [h1,h2,hB])
      rw [fraction_congr h]
      have hIgnore : fraction (fun a : (Ω×Ω)×Ω => X a.1=0 ∧ Y a.1.1=v) =
          fraction (fun a : Ω×Ω => X a=0 ∧ Y a.1=v) :=
        fraction_first (fun a : Ω×Ω => X a=0 ∧ Y a.1=v)
      rw [hIgnore,hJoint 0 v hv]
      dsimp [p] at hp ⊢
      nlinarith
  · have hcond : ∀ a : Ω×Ω,
        fraction (fun c : Ω => threeShear B (a,c) (x,z)=(u,v)) =
          if X a=u then p else 0 := by
      intro a
      by_cases h : X a=u
      · have heq : ∀ c : Ω, threeShear B (a,c) (x,z)=(u,v) ↔
            Y a.1+B c u=v := by
          intro c
          change (X a,Y a.1+B c (X a))=(u,v) ↔ _
          simp [h,Prod.ext_iff]
        rw [if_pos h,fraction_congr heq]
        exact uniform_shift hU hu (Y a.1) v
      · rw [if_neg h]
        apply fraction_false
        intro c hc
        exact h (congrArg Prod.fst hc)
    have hm := fraction_conditional (fun a : Ω×Ω => X a=u)
      (fun a : (Ω×Ω)×Ω => threeShear B a (x,z)=(u,v)) p hcond
    rw [hm]
    exact (mul_le_mul_of_nonneg_right (hX u) hp).trans_eq (by dsimp [p]; ring)

theorem fourShear_point_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (B : Ω → Word n → Word n) (hB : ∀ a, B a 0=0)
    (hU : ExactActionUniform B) (p q : PauliLabel n) (hp : p≠0) :
    fraction (fun a : ((Ω×Ω)×Ω)×Ω => fourShear B a p=q) ≤
      2*(1/(2:ℝ)^n)^2 := by
  classical
  rcases p with ⟨x,z⟩
  rcases q with ⟨u,v⟩
  by_cases hx : x=0
  · subst x
    have hz : z≠0 := fun h => hp (by simp [h])
    let e : ((Ω×Ω)×Ω)×Ω ≃ Ω×((Ω×Ω)×Ω) :=
      { toFun := fun a => (a.1.1.1,((a.1.1.2,a.1.2),a.2))
        invFun := fun a => (((a.1,a.2.1.1),a.2.1.2),a.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he : ∀ a : ((Ω×Ω)×Ω)×Ω,
        fourShear B a (0,z)=(u,v) ↔ threeShear B (e a).2 (z,0)=(v,u) := by
      intro a
      simp only [fourShear,threeShear,lowerShear,upperShear,hB,add_zero,e,Prod.ext_iff]
      tauto
    rw [fraction_congr he]
    change fraction ((fun a : Ω×((Ω×Ω)×Ω) => threeShear B a.2 (z,0)=(v,u)) ∘ e) ≤ _
    rw [fraction_equiv,fraction_second (A:=Ω) (fun a : (Ω×Ω)×Ω => threeShear B a (z,0)=(v,u))]
    exact threeShear_point_bound B hB hU z 0 hz v u
  · let e : ((Ω×Ω)×Ω)×Ω ≃ Ω×((Ω×Ω)×Ω) := Equiv.prodComm _ _
    have he : ∀ a : ((Ω×Ω)×Ω)×Ω,
        fourShear B a (x,z)=(u,v) ↔
          threeShear B (e a).2 (x,z)=upperShear B (e a).1 (u,v) := by
      intro a
      change upperShear B a.2 (threeShear B a.1 (x,z))=(u,v) ↔
        threeShear B a.1 (x,z)=upperShear B a.2 (u,v)
      constructor
      · intro h
        have hh := congrArg (upperShear B a.2) h
        rwa [upperShear_involutive] at hh
      · intro h
        have hh := congrArg (upperShear B a.2) h
        rwa [upperShear_involutive] at hh
    rw [fraction_congr he]
    change fraction ((fun a : Ω×((Ω×Ω)×Ω) =>
      threeShear B a.2 (x,z)=upperShear B a.1 (u,v)) ∘ e) ≤ _
    rw [fraction_equiv]
    refine fraction_prod_le (Ω:=Ω) (Ξ:=(Ω×Ω)×Ω) (P:=fun a : Ω×((Ω×Ω)×Ω) =>
      threeShear B a.2 (x,z)=upperShear B a.1 (u,v)) ?_
    intro a
    change fraction (fun c : (Ω×Ω)×Ω => threeShear B c (x,z)=(u+B a v,v)) ≤ _
    exact threeShear_point_bound B hB hU x z hx (u+B a v) v

end TruthMines.Results.LinearQuantumGV

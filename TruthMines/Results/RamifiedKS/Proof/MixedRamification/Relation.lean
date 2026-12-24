module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Elimination
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Fiber

/-!
# Algebraic relations on projective points

The two affine coordinate blocks are scaled independently. We allow
both coordinate axes when representing a projective relation by an
affine algebraic set.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

variable {A B T : Type} [Fintype I] [Fintype J] [Fintype K]
variable {P : Coordinates I A} {Q : Coordinates J B} {U : Coordinates K T}

theorem Coordinates.ne_zero (P : Coordinates I A) (a : A) : P.val a ≠ 0 := by
  intro h
  have e := P.unit a
  rw [h,norm_zero] at e
  exact zero_ne_one e

def Rep (P : Coordinates I A) (x : Points I) (a : A) :=
  ∃ r : ℂ, r ≠ 0 ∧ x = r • P.val a

theorem rep_val (P : Coordinates I A) (a : A) : Rep P (P.val a) a :=
  ⟨1,one_ne_zero,(one_smul _ _).symm⟩

variable {x : Points I} {a a' : A}

theorem Rep.ne (h : Rep P x a) : x ≠ 0 := by
  obtain ⟨r,hr,rfl⟩ := h
  exact smul_ne_zero hr (P.ne_zero a)

theorem Rep.smul (h : Rep P x a) {r : ℂ} (hr : r ≠ 0) : Rep P (r • x) a := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨r*s,mul_ne_zero hr hs,smul_smul r s _⟩

theorem Rep.unique (h : Rep P x a) (h' : Rep P x a') (hp : Separates P) : a = a' := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,he⟩ := h'
  apply hp _ _ (r⁻¹*s) (mul_ne_zero (inv_ne_zero hr) hs)
  rw [← smul_smul, ← he, inv_smul_smul₀ hr]

def cone (P : Coordinates I A) (Q : Coordinates J B) (R : A → B → Prop) :=
  {u : Points (I ⊕ J) | left u = 0 ∨ right u = 0 ∨
    ∃ a b, Rep P (left u) a ∧ Rep Q (right u) b ∧ R a b}

def Algebraic (P : Coordinates I A) (Q : Coordinates J B) (R : A → B → Prop) : Prop :=
  ZClosed (cone P Q R)

variable {R : A → B → Prop} {y : Points J} {b : B}

theorem on_cone (hx : x ≠ 0) (hy : y ≠ 0) : join x y ∈ cone P Q R ↔
    ∃ a b, Rep P x a ∧ Rep Q y b ∧ R a b := by
  simp [cone,hx,hy]

theorem eval_cone (hp : Separates P) (hq : Separates Q) (ha : Rep P x a) (hb : Rep Q y b) :
    join x y ∈ cone P Q R ↔ R a b := by
  rw [on_cone ha.ne hb.ne]
  constructor
  · rintro ⟨a',b',ha',hb',h⟩
    rwa [ha.unique ha' hp,hb.unique hb' hq]
  · exact fun h => ⟨a,b,ha,hb,h⟩

theorem cone_smul {r s : ℂ} (h : join x y ∈ cone P Q R) :
    join (r • x) (s • y) ∈ cone P Q R := by
  by_cases hr : r = 0
  · exact Or.inl (by simp [hr])
  by_cases hs : s = 0
  · exact Or.inr (Or.inl (by simp [hs]))
  rcases h with hx|hy|⟨a,b,ha,hb,h⟩
  · exact Or.inl (by rw [left_join,show x = 0 from hx,smul_zero])
  · exact Or.inr (Or.inl (by rw [right_join,show y = 0 from hy,smul_zero]))
  · exact Or.inr (Or.inr ⟨a,b,ha.smul hr,hb.smul hs,h⟩)

theorem algebraic_of {S : Set (Points (I ⊕ J))} (hs : ZClosed S)
    (h : ∀ x y, x ≠ 0 → y ≠ 0 → (join x y ∈ S ↔
      ∃ a b, Rep P x a ∧ Rep Q y b ∧ R a b)) : Algebraic P Q R := by
  have hl : Substitution (@left I J) := subs_coord Sum.inl
  have hr : Substitution (@right I J) := subs_coord Sum.inr
  have e : cone P Q R = (left ⁻¹' {0} ∪ (right ⁻¹' {0} ∪ S)) := by
    ext u
    by_cases hx : left u = 0
    · simp [cone,hx]
    by_cases hy : right u = 0
    · simp [cone,hy]
    simpa [cone,hx,hy] using (h _ _ hx hy).symm
  unfold Algebraic
  rw [e]
  exact (closed_zero.preimage hl).union ((closed_zero.preimage hr).union hs)

theorem Algebraic.swap (h : Algebraic P Q R) : Algebraic Q P (fun b a => R a b) := by
  have hs : Substitution (fun u : Points (J ⊕ I) => join (right u) (left u)) :=
    subs_join (subs_coord Sum.inr) (subs_coord Sum.inl)
  apply algebraic_of ((show ZClosed _ from h).preimage hs)
  intro y x hy hx
  change join x y ∈ cone P Q R ↔ _
  rw [on_cone hx hy]
  exact ⟨fun ⟨a,b,ha,hb,h⟩ => ⟨b,a,hb,ha,h⟩,fun ⟨b,a,hb,ha,h⟩ => ⟨a,b,ha,hb,h⟩⟩

theorem Algebraic.comp {R' : B → T → Prop} (hf : Algebraic P Q R)
    (hg : Algebraic Q U R') (hq : Separates Q) :
    Algebraic P U (fun a t => ∃ b, R a b ∧ R' b t) := by
  let f (u : Points ((I ⊕ K) ⊕ J)) := join (left (left u)) (right u)
  let g (u : Points ((I ⊕ K) ⊕ J)) := join (right u) (right (left u))
  have ef : Substitution f :=
    subs_join (subs_coord (Sum.inl ∘ Sum.inl)) (subs_coord Sum.inr)
  have eg : Substitution g :=
    subs_join (subs_coord Sum.inr) (subs_coord (Sum.inl ∘ Sum.inr))
  let S := (f ⁻¹' cone P Q R) ∩ (g ⁻¹' cone Q U R')
  have hs : ZClosed S := (ZClosed.preimage hf ef).inter (ZClosed.preimage hg eg)
  have hc : IsCone S := by
    intro x y h r
    have h₁ : join (left x) y ∈ cone P Q R := h.1
    have h₂ : join y (right x) ∈ cone Q U R' := h.2
    constructor
    · simpa only [one_smul,Set.mem_preimage,f,g,left_join,right_join] using (cone_smul (r := 1) (s := r) h₁)
    · simpa only [one_smul,Set.mem_preimage,f,g,left_join,right_join] using (cone_smul (r := r) (s := 1) h₂)
  apply algebraic_of (projectAway_closed hs hc)
  intro x z hx hz
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨a,b,ha,hb,h₁⟩ := (on_cone (P := P) (Q := Q) (R := R) hx hy).mp h.1
    obtain ⟨b',t,hb',ht,h₂⟩ := (on_cone (P := Q) (Q := U) (R := R') hy hz).mp h.2
    exact ⟨a,t,ha,ht,b,h₁,(hb.unique hb' hq).symm ▸ h₂⟩
  · rintro ⟨a,t,ha,ht,b,h₁,h₂⟩
    refine ⟨Q.val b,Q.ne_zero b,?_,?_⟩
    · exact Or.inr (Or.inr ⟨a,b,ha,rep_val Q b,h₁⟩)
    · exact Or.inr (Or.inr ⟨b,t,rep_val Q b,ht,h₂⟩)

theorem Algebraic.congr {R' : A → B → Prop} (hf : Algebraic P Q R)
    (e : ∀ a b, R a b ↔ R' a b) : Algebraic P Q R' :=
  (show R = R' from funext fun a => funext fun b => propext (e a b)) ▸ hf

theorem Algebraic.trans {f : A → B} {g : B → T}
    (hf : Algebraic P Q (fun a b => f a = b)) (hg : Algebraic Q U (fun b c => g b = c))
    (hq : Separates Q) : Algebraic P U (fun a c => g (f a) = c) :=
  (hf.comp hg hq).congr fun _ _ => by simp

end Graph

end

end TruthMines.MixedRamification

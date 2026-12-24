module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Envelope

/-!
# Addition, translation and multiplication on projective groups

Only the image and addition law are required in the initial
presentation. Projective elimination produces the relations for
all positive integer multiplications.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

variable {A B T : Type} [Fintype I] [Fintype J] [Fintype K]
variable {P : Coordinates I A} {Q : Coordinates J B} {U : Coordinates K T}

variable [AddCommGroup A]

def addCone (P : Coordinates I A) :=
  {u : Points ((I ⊕ I) ⊕ I) | left (left u) = 0 ∨ right (left u) = 0 ∨ right u = 0 ∨
    ∃ a b, Rep P (left (left u)) a ∧ Rep P (right (left u)) b ∧ Rep P (right u) (a+b)}

/-- An embedding with algebraic image and addition law. -/
structure ProjectiveGroup (P : Coordinates I A) : Prop where
  sep : Separates P
  closed : ZClosed (imageCone P)
  add : ZClosed (addCone P)

theorem on_addCone {x y z : Points I} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    join (join x y) z ∈ addCone P ↔
      ∃ a b, Rep P x a ∧ Rep P y b ∧ Rep P z (a+b) := by
  simp [addCone,hx,hy,hz]

theorem ProjectiveGroup.translate (hp : ProjectiveGroup P) (a : A) :
    Algebraic P P (fun x y => x + a = y) := by
  have es : Substitution (fun u : Points (I ⊕ I) => join (join (left u) (P.val a)) (right u)) :=
    subs_join (subs_join (subs_coord Sum.inl) (subs_const _)) (subs_coord Sum.inr)
  apply algebraic_of (hp.add.preimage es)
  intro x y hx hy
  change join (join x (P.val a)) y ∈ addCone P ↔ _
  rw [on_addCone hx (P.ne_zero a) hy]
  constructor
  · rintro ⟨b,c,hb,hc,hd⟩
    obtain rfl := hc.unique (rep_val P a) hp.sep
    exact ⟨b,b+c,hb,hd,rfl⟩
  · rintro ⟨b,_,hb,hd,rfl⟩
    exact ⟨b,a,hb,rep_val P a,hd⟩

theorem ProjectiveGroup.add_id (hp : ProjectiveGroup P) {f : A → A}
    (hf : Algebraic P P (fun a b => f a = b)) :
    Algebraic P P (fun a c => f a + a = c) := by
  let g (u : Points ((I ⊕ I) ⊕ I)) := join (left (left u)) (right u)
  let k (u : Points ((I ⊕ I) ⊕ I)) := join (join (right u) (left (left u))) (right (left u))
  have eg : Substitution g := subs_join (subs_coord (Sum.inl ∘ Sum.inl)) (subs_coord Sum.inr)
  have ek : Substitution k :=
    subs_join (subs_join (subs_coord Sum.inr) (subs_coord (Sum.inl ∘ Sum.inl)))
      (subs_coord (Sum.inl ∘ Sum.inr))
  let S := (g ⁻¹' cone P P (fun a b => f a = b)) ∩ (k ⁻¹' addCone P)
  have hs : ZClosed S := (ZClosed.preimage hf eg).inter (hp.add.preimage ek)
  have hc : IsCone S := by
    intro u y h r
    have h₁ : join (left u) y ∈ cone P P (fun a b => f a = b) := h.1
    have h₂ : join (join y (left u)) (right u) ∈ addCone P := h.2
    constructor
    · simpa only [one_smul,Set.mem_preimage,g,left_join,right_join] using
        (cone_smul (r := 1) (s := r) h₁)
    · change join (join (r • y) (left u)) (right u) ∈ addCone P
      by_cases hr : r = 0
      · exact Or.inl (by simp [hr])
      rcases h₂ with h|h|h|⟨a,b,ha,hb,hc⟩
      · exact Or.inl (by simp [show y = 0 from h])
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨a,b,ha.smul hr,hb,hc⟩))
  apply algebraic_of (projectAway_closed hs hc)
  intro x z hx hz
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨b,a,hb,ha,hc⟩ := (on_addCone (P := P) hy hx hz).mp h.2
    have e : f a = b := (eval_cone hp.sep hp.sep ha hb).mp h.1
    exact ⟨a,b+a,ha,hc,by rw [e]⟩
  · rintro ⟨a,_,ha,hc,rfl⟩
    refine ⟨P.val (f a),P.ne_zero _,?_,?_⟩
    · exact Or.inr (Or.inr ⟨a,f a,ha,rep_val _ _,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨f a,a,rep_val _ _,ha,hc⟩))

theorem ProjectiveGroup.nsmul (hp : ProjectiveGroup P) (n : ℕ) :
    Algebraic P P (fun a b => (n+1) • a = b) := by
  induction n with
  | zero => exact (hp.translate 0).congr fun a b => by simp
  | succ n ih =>
    exact (hp.add_id (f := fun a => (n+1) • a) ih).congr fun a b => by rw [succ_nsmul _ (n+1)]

end Graph

end

end TruthMines.MixedRamification

module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Relation

/-!
# Polynomial incidence on a product with two abelian factors

A family of subspaces of a fixed vector space is specified by its
incidence set. The auxiliary projective coordinates of the graph can
be eliminated, since the equations are homogeneous in each block.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification.Graph

variable {I J K L D X A B C : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {P : Coordinates I X} {Q : Coordinates J A} {R : Coordinates K B}
  {U : Coordinates L C}


/-- Four blocks of independent homogeneous coordinates. -/
def blocks (v : Points D) (x : Points I) (a : Points J) (b : Points K) :
    Points (((D ⊕ I) ⊕ J) ⊕ K) :=
  join (join (join v x) a) b

/-- The incidence relation is cut out by polynomial equations in
homogeneous coordinates. This definition allows any set of equations.
It does not choose equations or their degrees. -/
def Incidence (P : Coordinates I X) (Q : Coordinates J A) (R : Coordinates K B)
    (W : X → A → B → Points D → Prop) : Prop :=
  ∃ S : Set (Points (((D ⊕ I) ⊕ J) ⊕ K)), ZClosed S ∧
    (∀ v x a b, blocks v x a b ∈ S → ∀ r s t u : ℂ,
      blocks (r • v) (s • x) (t • a) (u • b) ∈ S) ∧
    ∀ v x a b p q c, Rep P x p → Rep Q a q → Rep R b c →
      (blocks v x a b ∈ S ↔ W p q c v)

variable {W : X → A → B → Points D → Prop}

theorem Incidence.swap (hw : Incidence P Q R W) :
    Incidence P R Q (fun x b a v => W x a b v) := by
  obtain ⟨S,hs,hc,he⟩ := hw
  let f (u : Points (((D ⊕ I) ⊕ K) ⊕ J)) :=
    join (join (left (left u)) (right u)) (right (left u))
  have hf : Substitution f :=
    subs_join (subs_join (subs_coord (Sum.inl ∘ Sum.inl)) (subs_coord Sum.inr))
      (subs_coord (Sum.inl ∘ Sum.inr))
  exact ⟨f ⁻¹' S, hs.preimage hf, fun v x b a h r s u t => hc v x a b h r s t u,
    fun v x b a p c q hx hb ha => he v x a b p q c hx ha hb⟩

theorem Incidence.last (hw : Incidence P Q R W) (hu : Separates U) (hr : Separates R)
    {g : C → B} (hg : Algebraic U R (fun c b => g c = b)) :
    Incidence P Q U (fun x a c v => W x a (g c) v) := by
  obtain ⟨S,hs,hc,he⟩ := hw
  let f (u : Points ((((D ⊕ I) ⊕ J) ⊕ L) ⊕ K)) :=
    join (left (left u)) (right u)
  let k (u : Points ((((D ⊕ I) ⊕ J) ⊕ L) ⊕ K)) :=
    join (right (left u)) (right u)
  have hf : Substitution f :=
    subs_join (subs_coord (Sum.inl ∘ Sum.inl)) (subs_coord Sum.inr)
  have hk : Substitution k :=
    subs_join (subs_coord (Sum.inl ∘ Sum.inr)) (subs_coord Sum.inr)
  let T := (f ⁻¹' S) ∩ (k ⁻¹' cone U R (fun c b => g c = b))
  have ht : ZClosed T := (hs.preimage hf).inter (ZClosed.preimage hg hk)
  have hcone : IsCone T := by
    intro y b h r
    have h1 : join (left y) b ∈ S := h.1
    have h2 : join (right y) b ∈ cone U R (fun c b => g c = b) := h.2
    constructor
    · change join (left y) (r • b) ∈ S
      have ha := hc (left (left (left y))) (right (left (left y))) (right (left y)) b
        (by simpa only [blocks,join_parts] using h1) 1 1 1 r
      simpa only [one_smul,blocks,join_parts] using ha
    · change join (right y) (r • b) ∈ cone U R (fun c b => g c = b)
      simpa only [one_smul] using (cone_smul (r := 1) (s := r) h2)
  refine ⟨projectAway T, projectAway_closed ht hcone, ?_, ?_⟩
  · rintro v x a c ⟨b,hb,h⟩ r s t u
    refine ⟨b,hb,?_,?_⟩
    · change blocks (r • v) (s • x) (t • a) b ∈ S
      simpa only [one_smul] using (hc v x a b h.1 r s t 1)
    · have h' : join c b ∈ cone U R (fun c b => g c = b) := h.2
      change join (u • c) b ∈ cone U R (fun c b => g c = b)
      simpa only [one_smul] using (cone_smul (r := u) (s := 1) h')
  intro v x a c p q d hx ha hd
  constructor
  · rintro ⟨b,hb,h⟩
    have hm : join c b ∈ cone U R (fun c b => g c = b) := h.2
    obtain ⟨d',b',_,hb',_⟩ := (on_cone hd.ne hb).mp hm
    have e : g d = b' := (eval_cone hu hr hd hb').mp hm
    rw [e]
    exact (he v x a b p q b' hx ha hb').mp h.1
  · intro h
    refine ⟨R.val (g d), R.ne_zero _, ?_, ?_⟩
    · exact (he v x a _ p q (g d) hx ha (rep_val R _)).mpr h
    · exact (eval_cone (R := fun c b => g c = b) hu hr hd (rep_val R (g d))).mpr rfl

theorem Incidence.both {L' C' : Type} [Fintype L'] {U' : Coordinates L' C'}
    (hw : Incidence P Q R W) (hu : Separates U) (hu' : Separates U')
    (hq : Separates Q) (hr : Separates R) {f : C → A} {g : C' → B}
    (hf : Algebraic U Q (fun c a => f c = a)) (hg : Algebraic U' R (fun c b => g c = b)) :
    Incidence P U U' (fun x a b v => W x (f a) (g b) v) :=
  ((hw.swap.last hu hq hf).swap).last hu' hr hg

end

end TruthMines.ElevenTwist

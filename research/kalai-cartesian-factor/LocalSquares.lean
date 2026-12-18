module
import TruthMines.KalaiCartesianFactors.Main

open Finset Relation

namespace CartesianDual

variable {V X : Type*} [DecidableEq V]
variable {F : X → Finset V} {R S : X → X → Prop}

structure TwoColors (F : X → Finset V) (R S : X → X → Prop) : Prop where
  adj : ∀ p q, Adj (F p) (F q) ↔ R p q ∨ S p q
  exclusive : ∀ {p q}, R p q → S p q → False
  rsym : ∀ {p q}, R p q → R q p
  ssym : ∀ {p q}, S p q → S q p
  square : ∀ {p q r}, R p q → S p r →
    ∃ s, S q s ∧ R r s ∧ ¬ Adj (F p) (F s) ∧ ¬ Adj (F q) (F r)

lemma TwoColors.stepPast (G : TwoColors F R S) {x y z : X}
    (hS : ReflTransGen S x y) (hR : R y z) : ∃ w, R x w ∧ ReflTransGen S w z := by
  induction hS generalizing z with
  | refl => exact ⟨z,hR,ReflTransGen.refl⟩
  | tail _ hEdge ih =>
    obtain ⟨v,hsv,hrv,_,_⟩ := G.square hR (G.ssym hEdge)
    obtain ⟨w,hw,hwv⟩ := ih hrv
    exact ⟨w,hw,hwv.tail (G.ssym hsv)⟩

lemma TwoColors.sort (G : TwoColors F R S) {x y : X}
    (h : ReflTransGen (fun a b => R a b ∨ S a b) x y) :
    ∃ w, ReflTransGen R x w ∧ ReflTransGen S w y := by
  induction h with
  | refl => exact ⟨x,ReflTransGen.refl,ReflTransGen.refl⟩
  | tail _ hEdge ih =>
    obtain ⟨w,hr,hs⟩ := ih
    rcases hEdge with hR | hS
    · obtain ⟨v,hrwv,hsv⟩ := G.stepPast hs hR
      exact ⟨v,hr.tail hrwv,hsv⟩
    · exact ⟨w,hr,hs.tail hS⟩

def Drop (F : X → Finset V) (R : X → X → Prop) (p : X) : Set V :=
  {x | ∃ q, R p q ∧ x ∈ F p \ F q}

lemma TwoColors.dropForward (G : TwoColors F R S) (M : FacetModel F)
    {p r : X} (hs : S p r) : Drop F R p ⊆ Drop F R r := by
  intro x hx
  obtain ⟨q,hr,hx⟩ := hx
  obtain ⟨s,hqs,hrs,hnps,hnqr⟩ := G.square hr hs
  have hpR := (G.adj p r).mpr (Or.inr hs)
  have hpQ := (G.adj p q).mpr (Or.inl hr)
  have hrS := (G.adj r s).mpr (Or.inl hrs)
  have hqS := (G.adj q s).mpr (Or.inr hqs)
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hpR.1
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hpR.2
  have hAa : a ∈ F p ∧ a ∉ F r := Finset.mem_sdiff.mp (by rw [ha]; simp)
  have hBb : b ∈ F r ∧ b ∉ F p := Finset.mem_sdiff.mp (by rw [hb]; simp)
  have haq : a ∈ F q := by
    by_contra hn
    have he := unique_sdiff hpQ.1 hAa.1 hn
    have h := M.thin hpQ hpR (he.trans ha.symm)
    exact G.exclusive (h ▸ hr) hs
  have hbs : b ∈ F s := by
    by_contra hn
    have he := unique_sdiff hrS.1 hBb.1 hn
    have h := M.thin hrS (show Adj (F r) (F p) from ⟨hpR.2,hpR.1⟩) (he.trans hb.symm)
    exact G.exclusive (h ▸ hrs) (G.ssym hs)
  have e := square_transport ha hb hpQ hrS hqS hnps (fun h => hnqr ⟨h.2,h.1⟩) haq hbs
  exact ⟨s,hrs,e ▸ hx⟩

lemma TwoColors.swap (G : TwoColors F R S) : TwoColors F S R := by
  constructor
  · intro p q
    rw [G.adj]
    exact or_comm
  · intro p q h j
    exact G.exclusive j h
  · exact G.ssym
  · exact G.rsym
  · intro p q r h j
    obtain ⟨s,hs,hr,hn,hd⟩ := G.square j h
    exact ⟨s,hr,hs,hn,fun e => hd ⟨e.2,e.1⟩⟩

lemma TwoColors.dropAlong (G : TwoColors F R S) (M : FacetModel F)
    {p r : X} (hs : ReflTransGen S p r) : Drop F R p = Drop F R r := by
  induction hs with
  | refl => rfl
  | tail _ h ih =>
    rw [ih]
    exact Set.Subset.antisymm (G.dropForward M h) (G.dropForward M (G.ssym h))

lemma TwoColors.cover (G : TwoColors F R S) (M : FacetModel F) (p : X) :
    (↑(F p) : Set V) = Drop F R p ∪ Drop F S p := by
  ext x
  constructor
  · intro hp
    have hm : x ∈ F p := hp
    obtain ⟨q,⟨hn,hsub⟩,_⟩ := M.closed p x hm
    obtain ⟨he,hd⟩ := M.other hm hn hsub
    rcases (G.adj p q).mp he with h | h
    · exact Or.inl ⟨q,h,Finset.mem_sdiff.mpr ⟨hm,hd⟩⟩
    · exact Or.inr ⟨q,h,Finset.mem_sdiff.mpr ⟨hm,hd⟩⟩
  · rintro (⟨q,_,hx⟩ | ⟨q,_,hx⟩) <;> exact (Finset.mem_sdiff.mp hx).1

theorem TwoColors.components_unique (G : TwoColors F R S) (M : FacetModel F)
    {p q : X} (hR : ReflTransGen R p q) (hS : ReflTransGen S p q) : p = q := by
  apply M.injective
  apply Finset.coe_injective
  rw [G.cover M p, G.cover M q, G.dropAlong M hS, G.swap.dropAlong M hR]


lemma reverseReach {T : X → X → Prop} (sym : ∀ {a b}, T a b → T b a)
    {p q : X} (h : ReflTransGen T p q) : ReflTransGen T q p := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ he ih => exact (ReflTransGen.single (sym he)).trans ih

def Component (T : X → X → Prop) :=
  {c : Set X // ∃ p, c = {q | ReflTransGen T p q}}

def component (T : X → X → Prop) (p : X) : Component T :=
  ⟨{q | ReflTransGen T p q},⟨p,rfl⟩⟩

lemma component_eq {T : X → X → Prop} (sym : ∀ {a b}, T a b → T b a)
    {p q : X} : component T p = component T q ↔ ReflTransGen T p q := by
  constructor
  · intro h
    have hh : q ∈ (component T q).val := ReflTransGen.refl
    rw [← h] at hh
    exact hh
  · intro h
    apply Subtype.ext
    ext v
    change ReflTransGen T p v ↔ ReflTransGen T q v
    exact ⟨fun hp => (reverseReach sym h).trans hp, fun hq => h.trans hq⟩

/-- Local commuting squares force the two monochromatic coordinates to be independent. -/
noncomputable def TwoColors.coordinates (G : TwoColors F R S) (M : FacetModel F)
    (conn : ∀ p q, ReflTransGen (fun a b => R a b ∨ S a b) p q) :
    X ≃ Component R × Component S := by
  let f : X → Component R × Component S := fun p => (component R p, component S p)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p q h
    apply G.components_unique M
    · exact (component_eq G.rsym).mp (congrArg Prod.fst h)
    · exact (component_eq G.ssym).mp (congrArg Prod.snd h)
  · rintro ⟨⟨U, ⟨p,hp⟩⟩,⟨W,⟨q,hq⟩⟩⟩
    obtain ⟨w,hr,hs⟩ := G.sort (conn p q)
    refine ⟨w,Prod.ext ?_ ?_⟩
    · change component R w = ⟨U,⟨p,hp⟩⟩
      have e : component R w = component R p := ((component_eq G.rsym).mpr hr).symm
      exact e.trans (Subtype.ext hp.symm)
    · change component S w = ⟨W,⟨q,hq⟩⟩
      have e : component S w = component S q := (component_eq G.ssym).mpr hs
      exact e.trans (Subtype.ext hq.symm)


def QuotAdj (T U : X → X → Prop) (a b : Component T) : Prop :=
  ∃ p q, component T p = a ∧ component T q = b ∧ U p q

lemma TwoColors.liftRight (G : TwoColors F R S) (M : FacetModel F)
    {p q : X} (hR : component R p = component R q)
    (hS : QuotAdj S R (component S p) (component S q)) : R p q := by
  obtain ⟨u,v,hu,hv,huv⟩ := hS
  have hp : ReflTransGen S p u := (component_eq G.ssym).mp hu.symm
  obtain ⟨w,hpw,hwv⟩ := G.stepPast hp huv
  have hS' : component S w = component S q := ((component_eq G.ssym).mpr hwv).trans hv
  have hR' : component R w = component R q :=
    ((component_eq G.rsym).mpr (ReflTransGen.single hpw)).symm.trans hR
  have heq := G.components_unique M ((component_eq G.rsym).mp hR') ((component_eq G.ssym).mp hS')
  exact heq ▸ hpw

theorem TwoColors.adj_product (G : TwoColors F R S) (M : FacetModel F) (p q : X) :
    Adj (F p) (F q) ↔
    (component R p = component R q ∧ QuotAdj S R (component S p) (component S q)) ∨
    (component S p = component S q ∧ QuotAdj R S (component R p) (component R q)) := by
  rw [G.adj]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨(component_eq G.rsym).mpr (ReflTransGen.single h),⟨p,q,rfl,rfl,h⟩⟩
    · exact Or.inr ⟨(component_eq G.ssym).mpr (ReflTransGen.single h),⟨p,q,rfl,rfl,h⟩⟩
  · rintro (⟨h,j⟩ | ⟨h,j⟩)
    · exact Or.inl (G.liftRight M h j)
    · exact Or.inr (G.swap.liftRight M h j)

theorem TwoColors.quot_left_irrefl (G : TwoColors F R S) (M : FacetModel F)
    (a : Component R) : ¬ QuotAdj R S a a := by
  rintro ⟨p,q,hp,hq,hs⟩
  have hpq := G.components_unique M ((component_eq G.rsym).mp (hp.trans hq.symm))
    (ReflTransGen.single hs)
  subst q
  have hh := (G.adj p p).mpr (Or.inr hs)
  simp [Adj] at hh

#print axioms TwoColors.coordinates
#print axioms TwoColors.adj_product

end CartesianDual

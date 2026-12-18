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


structure InducedSquare (F : X → Finset V) (p q r s : X) : Prop where
  pq : Adj (F p) (F q)
  pr : Adj (F p) (F r)
  qs : Adj (F q) (F s)
  rs : Adj (F r) (F s)
  off₁ : ¬ Adj (F p) (F s)
  off₂ : ¬ Adj (F q) (F r)
  distinct₁ : p ≠ s
  distinct₂ : q ≠ r

lemma InducedSquare.transport (M : FacetModel F) {p q r s : X}
    (H : InducedSquare F p q r s) : F p \ F q = F r \ F s := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp H.pr.1
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp H.pr.2
  have hAa : a ∈ F p ∧ a ∉ F r := Finset.mem_sdiff.mp (by rw [ha]; simp)
  have hBb : b ∈ F r ∧ b ∉ F p := Finset.mem_sdiff.mp (by rw [hb]; simp)
  have haq : a ∈ F q := by
    by_contra hn
    have he := unique_sdiff H.pq.1 hAa.1 hn
    exact H.distinct₂ (M.thin H.pq H.pr (he.trans ha.symm))
  have hbs : b ∈ F s := by
    by_contra hn
    have he := unique_sdiff H.rs.1 hBb.1 hn
    have h := M.thin H.rs (show Adj (F r) (F p) from ⟨H.pr.2,H.pr.1⟩)
      (he.trans hb.symm)
    exact H.distinct₁ h.symm
  exact square_transport ha hb H.pq H.rs H.qs H.off₁
    (fun h => H.off₂ ⟨h.2,h.1⟩) haq hbs

/-- A wedge in a closed pure simplicial pseudomanifold has at most one
induced-square completion. -/
theorem InducedSquare.unique (M : FacetModel F) {p q r s s' : X}
    (H : InducedSquare F p q r s) (H' : InducedSquare F p q r s') : s = s' :=
  M.thin H.rs H'.rs ((H.transport M).symm.trans (H'.transport M))

/-- A Boolean grouping of the edges is admissible for the coloring relation
generated by unsquared adjacent pairs and by opposite edges of induced squares. -/
structure SquareColor (F : X → Finset V) (b : X → X → Bool) : Prop where
  symmetric : ∀ p q, b p q = b q p
  unsquared : ∀ {p q r}, Adj (F p) (F q) → Adj (F p) (F r) →
    (¬ ∃ s, InducedSquare F p q r s) → b p q = b p r
  opposite : ∀ {p q r s}, InducedSquare F p q r s →
    b p q = b r s ∧ b p r = b q s

def BoolColor (F : X → Finset V) (b : X → X → Bool) (t : Bool) (p q : X) : Prop :=
  Adj (F p) (F q) ∧ b p q = t

theorem SquareColor.toTwoColors {b : X → X → Bool} (B : SquareColor F b) :
    TwoColors F (BoolColor F b false) (BoolColor F b true) := by
  constructor
  · intro p q
    constructor
    · intro h
      cases he : b p q
      · exact Or.inl ⟨h,he⟩
      · exact Or.inr ⟨h,he⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  · rintro p q ⟨_,h⟩ ⟨_,h'⟩
    exact Bool.false_ne_true (h.symm.trans h')
  · rintro p q ⟨h,hc⟩
    exact ⟨⟨h.2,h.1⟩,(B.symmetric q p).trans hc⟩
  · rintro p q ⟨h,hc⟩
    exact ⟨⟨h.2,h.1⟩,(B.symmetric q p).trans hc⟩
  · rintro p q r ⟨hq,cq⟩ ⟨hr,cr⟩
    have hex : ∃ s, InducedSquare F p q r s := by
      by_contra he
      exact Bool.false_ne_true (cq.symm.trans ((B.unsquared hq hr he).trans cr))
    obtain ⟨s,H⟩ := hex
    obtain ⟨a,b'⟩ := B.opposite H
    exact ⟨s,⟨H.qs,b'.symm.trans cr⟩,⟨H.rs,a.symm.trans cq⟩,H.off₁,H.off₂⟩


inductive SquareStep (F : X → Finset V) : X × X → X × X → Prop
  | reverse {p q} : Adj (F p) (F q) → SquareStep F (p,q) (q,p)
  | unsquared {p q r} : Adj (F p) (F q) → Adj (F p) (F r) →
      (¬ ∃ s, InducedSquare F p q r s) → SquareStep F (p,q) (p,r)
  | opposite {p q r s} : InducedSquare F p q r s → SquareStep F (p,q) (r,s)

abbrev Delta (F : X → Finset V) := Relation.EqvGen (SquareStep F)

noncomputable def deltaColor (F : X → Finset V) (e : X × X) (p q : X) : Bool := by
  classical
  exact decide (Delta F e (p,q))

lemma deltaColor_eq {e x y : X × X} (h : Delta F x y) :
    deltaColor F e x.1 x.2 = deltaColor F e y.1 y.2 := by
  rw [Bool.eq_iff_iff]
  classical
  simp only [deltaColor, decide_eq_true_eq, Prod.mk.eta]
  exact ⟨fun a => EqvGen.trans _ _ _ a h, fun a => EqvGen.trans _ _ _ a (EqvGen.symm _ _ h)⟩

theorem delta_squareColor {p q : X} (hedge : Adj (F p) (F q)) :
    SquareColor F (deltaColor F (p,q)) := by
  constructor
  · intro a b
    by_cases h : Adj (F a) (F b)
    · exact deltaColor_eq (EqvGen.rel _ _ (SquareStep.reverse h))
    · have ha {x y : X × X} (d : Delta F x y) :
          Adj (F x.1) (F x.2) → Adj (F y.1) (F y.2) := by
        have both : (Adj (F x.1) (F x.2) ↔ Adj (F y.1) (F y.2)) := by
          induction d with
          | refl => rfl
          | rel _ _ he =>
            cases he with
            | reverse hh => exact iff_of_true hh ⟨hh.2,hh.1⟩
            | unsquared h₁ h₂ _ => exact iff_of_true h₁ h₂
            | opposite hs => exact iff_of_true hs.pq hs.rs
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        exact both.mp
      classical
      have h₁ : ¬ Delta F (p,q) (a,b) := fun d => h (ha d hedge)
      have h₂ : ¬ Delta F (p,q) (b,a) := fun d =>
        let hh := ha d hedge
        h ⟨hh.2,hh.1⟩
      simp [deltaColor,h₁,h₂]
  · intro a b c h₁ h₂ hs
    exact deltaColor_eq (EqvGen.rel _ _ (SquareStep.unsquared h₁ h₂ hs))
  · intro a b c d h
    have h' : InducedSquare F a c b d := ⟨h.pr,h.pq,h.rs,h.qs,h.off₁,
      (fun hn => h.off₂ ⟨hn.2,hn.1⟩),h.distinct₁,h.distinct₂.symm⟩
    exact ⟨deltaColor_eq (EqvGen.rel _ _ (SquareStep.opposite h)),
      deltaColor_eq (EqvGen.rel _ _ (SquareStep.opposite h'))⟩

lemma TwoColors.distinct_over_edge (G : TwoColors F R S) (M : FacetModel F)
    {p q : X} (h : R p q) : component S p ≠ component S q := by
  intro he
  have hpq := G.components_unique M (ReflTransGen.single h) ((component_eq G.ssym).mp he)
  subst q
  have hh := (G.adj p p).mpr (Or.inl h)
  simp [Adj] at hh

/-- Two distinct square classes force a nontrivial Cartesian decomposition of the
actual dual graph, not merely of its quotient. -/
theorem delta_product {p q r s : X} (M : FacetModel F)
    (conn : ∀ a b, ReflTransGen (fun x y => Adj (F x) (F y)) a b)
    (hpq : Adj (F p) (F q)) (hrs : Adj (F r) (F s))
    (hne : ¬ Delta F (p,q) (r,s)) :
    let R := BoolColor F (deltaColor F (p,q)) false
    let S := BoolColor F (deltaColor F (p,q)) true
    (∃ a b : Component R, a ≠ b) ∧ (∃ a b : Component S, a ≠ b) ∧
    ∃ e : X ≃ Component R × Component S, ∀ a b,
      Adj (F a) (F b) ↔
        ((e a).1 = (e b).1 ∧ QuotAdj S R (e a).2 (e b).2) ∨
        ((e a).2 = (e b).2 ∧ QuotAdj R S (e a).1 (e b).1) := by
  classical
  dsimp only
  let G := (delta_squareColor hpq).toTwoColors
  have ht : BoolColor F (deltaColor F (p,q)) true p q :=
    ⟨hpq,by simp [deltaColor, EqvGen.refl]⟩
  have hf : BoolColor F (deltaColor F (p,q)) false r s :=
    ⟨hrs,by simp [deltaColor, hne]⟩
  refine ⟨⟨_,_,G.swap.distinct_over_edge M ht⟩,⟨_,_,G.distinct_over_edge M hf⟩,?_⟩
  have hconn a b := ReflTransGen.mono (fun (_x _y) h => (G.adj _x _y).mp h) a b (conn a b)
  refine ⟨G.coordinates M hconn,?_⟩
  exact G.adj_product M


lemma SquareColor.constant_delta {b : X → X → Bool} (B : SquareColor F b)
    {e f : X × X} (h : Delta F e f) : b e.1 e.2 = b f.1 f.2 := by
  induction h with
  | refl => rfl
  | rel _ _ h =>
    cases h with
    | reverse _ => exact B.symmetric _ _
    | unsquared h₁ h₂ h₃ => exact B.unsquared h₁ h₂ h₃
    | opposite h => exact (B.opposite h).1
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Product

variable {I J : Type*} {A : I × J → Finset V} {R' : I → I → Prop} {S' : J → J → Prop}

noncomputable def productColor (p q : I × J) : Bool := by
  classical
  exact decide (p.1 = q.1)

lemma product_cross
    (adj : ∀ p q, Adj (A p) (A q) ↔ (p.1 = q.1 ∧ S' p.2 q.2) ∨ (p.2 = q.2 ∧ R' p.1 q.1))
    (ri : ∀ i, ¬ R' i i) (si : ∀ j, ¬ S' j j)
    {p q r : I × J} (hq : p.1 = q.1 ∧ S' p.2 q.2) (hr : p.2 = r.2 ∧ R' p.1 r.1) :
    InducedSquare A p q r (r.1,q.2) := by
  have hn₁ : p.1 ≠ r.1 := by intro h; exact ri _ (h ▸ hr.2)
  have hn₂ : p.2 ≠ q.2 := by intro h; exact si _ (h ▸ hq.2)
  refine ⟨(adj _ _).mpr (Or.inl hq),(adj _ _).mpr (Or.inr hr),?_,?_,?_,?_,?_,?_⟩
  · apply (adj _ _).mpr
    right
    exact ⟨rfl,hq.1 ▸ hr.2⟩
  · apply (adj _ _).mpr
    left
    exact ⟨rfl,hr.1 ▸ hq.2⟩
  · intro h
    rcases (adj _ _).mp h with h | h
    · exact hn₁ h.1
    · exact hn₂ h.1
  · intro h
    rcases (adj _ _).mp h with h | h
    · exact hn₁ (hq.1.trans h.1)
    · exact hn₂ (hr.1.trans h.1.symm)
  · intro h
    have e := congrArg (fun z : I × J => z.1) h
    exact hn₁ e
  · exact fun h => hn₁ (hq.1.trans (congrArg Prod.fst h))

theorem product_squareColor
    (adj : ∀ p q, Adj (A p) (A q) ↔ (p.1 = q.1 ∧ S' p.2 q.2) ∨ (p.2 = q.2 ∧ R' p.1 q.1))
    (ri : ∀ i, ¬ R' i i) (si : ∀ j, ¬ S' j j) :
    SquareColor A productColor := by
  classical
  constructor
  · intro p q
    apply Bool.eq_iff_iff.mpr
    simpa only [productColor, decide_eq_true_eq] using (eq_comm : p.1 = q.1 ↔ q.1 = p.1)
  · intro p q r hpq hpr hns
    apply Bool.eq_iff_iff.mpr
    simp only [productColor, decide_eq_true_eq]
    rcases (adj p q).mp hpq with hq | hq <;>
      rcases (adj p r).mp hpr with hr | hr
    · exact iff_of_true hq.1 hr.1
    · exact False.elim (hns ⟨_,product_cross adj ri si hq hr⟩)
    · have h := product_cross adj ri si hr hq
      have h' : InducedSquare A p q r (q.1,r.2) := ⟨h.pr,h.pq,h.rs,h.qs,h.off₁,
        (fun hn => h.off₂ ⟨hn.2,hn.1⟩),h.distinct₁,h.distinct₂.symm⟩
      exact False.elim (hns ⟨_,h'⟩)
    · have ha : p.1 ≠ q.1 := by intro e; exact ri _ (e ▸ hq.2)
      have hb : p.1 ≠ r.1 := by intro e; exact ri _ (e ▸ hr.2)
      simp [ha,hb]
  · intro p q r s h
    have hpq := (adj p q).mp h.pq
    have hpr := (adj p r).mp h.pr
    have hqs := (adj q s).mp h.qs
    have hrs := (adj r s).mp h.rs
    have h₁ : p.1 ≠ s.1 ∨ p.2 ≠ s.2 := by
      by_contra! hn
      exact h.distinct₁ (Prod.ext hn.1 hn.2)
    have h₂ : q.1 ≠ r.1 ∨ q.2 ≠ r.2 := by
      by_contra! hn
      exact h.distinct₂ (Prod.ext hn.1 hn.2)
    have ri' {a b : I} : R' a b → a ≠ b := by intro hh e; exact ri _ (e ▸ hh)
    have si' {a b : J} : S' a b → a ≠ b := by intro hh e; exact si _ (e ▸ hh)
    constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [productColor, decide_eq_true_eq] <;>
      rcases hpq with hpq | hpq <;> rcases hpr with hpr | hpr <;>
      rcases hqs with hqs | hqs <;> rcases hrs with hrs | hrs <;>
      grind

/-- A specified Cartesian product with an edge in both factors has distinct
classes in the canonical local square relation. -/
theorem product_separates
    (adj : ∀ p q, Adj (A p) (A q) ↔ (p.1 = q.1 ∧ S' p.2 q.2) ∨ (p.2 = q.2 ∧ R' p.1 q.1))
    (ri : ∀ i, ¬ R' i i) (si : ∀ j, ¬ S' j j)
    {i k : I} {j l : J} (hR : R' i k) (_hS : S' j l) :
    ¬ Delta A ((i,j),(k,j)) ((i,j),(i,l)) := by
  intro h
  have hh := (product_squareColor adj ri si).constant_delta h
  classical
  have hn : i ≠ k := fun e => ri _ (e ▸ hR)
  simp [productColor,hn] at hh

end Product

#print axioms product_separates
#print axioms delta_product
#print axioms InducedSquare.unique
#print axioms SquareColor.toTwoColors
#print axioms TwoColors.coordinates
#print axioms TwoColors.adj_product

end CartesianDual

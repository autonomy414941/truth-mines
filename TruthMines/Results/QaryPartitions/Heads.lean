module

public import TruthMines.Results.QaryPartitions.CompatibleRanks

/-!
# Random heads for changes of symbols

Encode a nonzero binary vector by evaluating it against the entire dual
space. Any two nonzero vectors have a common one. Thus disjointness
after encoding implies disjointness of positions, and arbitrary additive
head maps can be sampled by summing independent binary labels.
-/

@[expose] public section

namespace TruthMines.Results.QaryPartitions

open TruthMines.Results.HypercubePartitions

open Finset Green40Record Green40Leaders
open scoped Classical
noncomputable section

variable {B : Type} [AddCommGroup B] [Module (ZMod 2) B] [Fintype B]
  {d r : ℕ}

abbrev Dual (B : Type) [AddCommGroup B] [Module (ZMod 2) B] := B →ₗ[ZMod 2] ZMod 2

local instance : Fintype (Dual B) :=
  Fintype.ofInjective (fun f : Dual B => (f : B → ZMod 2)) (fun _ _ h => LinearMap.ext (congrFun h))

omit [Fintype B] in
private theorem common {a b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : Dual B, f a = 1 ∧ f b = 1 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ha
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hb
  have two : ∀ x : ZMod 2, x = 1 ∨ x = 0 := by decide
  rcases two (f b) with h|h
  · exact ⟨f,hf,h⟩
  rcases two (g a) with k|k
  · exact ⟨g,k,hg⟩
  exact ⟨f+g, by simp [hf,k], by simp [h,hg]⟩

abbrev Dirs (B : Type) [Zero B] (r : ℕ) := Fin r → {a : B // a ≠ 0}
abbrev Row (B : Type) [Zero B] (d r : ℕ) :=
  ↥((univ : Finset (Fin d)).powersetCard r) × Dirs B r

namespace Row

def enum (S : ↥((univ : Finset (Fin d)).powersetCard r)) : Fin r ≃ ↥S.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp S.property).2])

variable (x y : Row B d r)

def pos (i : Fin r) : Fin d := (enum x.1 i).val
def dir (i : Fin r) : B := (x.2 i).val

omit [Fintype B] [Module (ZMod 2) B] in
theorem pinj : Function.Injective x.pos :=
  fun _ _ h => (enum x.1).injective (Subtype.ext h)

def edge : Fin r ↪ Fin d × B :=
  ⟨fun i => (x.pos i,x.dir i), fun _ _ h => x.pinj (congrArg Prod.fst h)⟩

def marks (i : Fin r) : Finset (Fin d × Dual B) :=
  (univ.filter fun f : Dual B => f (x.dir i) = 1).image (fun f => (x.pos i, f))

def code : Finset (Fin d × Dual B) := univ.biUnion x.marks

theorem mem_code {p : Fin d} {f : Dual B} :
    (p,f) ∈ x.code ↔ ∃ i, x.pos i = p ∧ f (x.dir i) = 1 := by
  simp [code,marks,and_comm]

theorem clash {i j : Fin r} (h : x.pos i = y.pos j) :
    ¬ Disjoint x.code y.code := by
  obtain ⟨f,hf,hg⟩ := common (x.2 i).property (y.2 j).property
  exact not_disjoint_iff.mpr ⟨(x.pos i,f), (x.mem_code).mpr ⟨i,rfl,hf⟩,
    (y.mem_code).mpr ⟨j,h.symm,hg⟩⟩

theorem proj : x.code.image Prod.fst = x.1.val := by
  ext p
  constructor
  · rintro h
    obtain ⟨⟨a,f⟩,ha,rfl⟩ := mem_image.mp h
    obtain ⟨i,rfl,_⟩ := x.mem_code.mp ha
    exact (enum x.1 i).property
  · intro h
    obtain ⟨i,hi⟩ := (enum x.1).surjective ⟨p,h⟩
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (x.2 i).property
    exact mem_image.mpr ⟨(p,f),x.mem_code.mpr ⟨i,congrArg Subtype.val hi,hf⟩,rfl⟩

theorem inject : Function.Injective (code (B:=B) (d:=d) (r:=r)) := by
  rintro ⟨S,u⟩ ⟨T,v⟩ h
  have st : S = T := Subtype.ext (by rw [←proj (S,u),←proj (T,v),h])
  subst T
  refine Prod.ext rfl ?_
  funext i
  apply Subtype.ext
  change (u i).val = (v i).val
  by_contra ne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (sub_ne_zero.mpr ne)
  have iff : f (u i).val = 1 ↔ f (v i).val = 1 := by
    have e := Iff.of_eq (congrArg (fun T => ((enum S i).val,f) ∈ T) h)
    simp only [mem_code, pos, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_left, dir] at e
    exact e
  rw [map_sub] at hf
  exact (by decide : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a - b = 1 → False) _ _ iff hf

theorem same (h : ∀ i, ∃ j, x.edge i = y.edge j) : x = y := by
  have sub : x.code ⊆ y.code := by
    rintro ⟨p,f⟩ hp
    obtain ⟨i,rfl,hi⟩ := x.mem_code.mp hp
    obtain ⟨j,hj⟩ := h i
    exact y.mem_code.mpr ⟨j,(congrArg Prod.fst hj).symm, by
      change f (y.edge j).2 = 1
      rw [←hj]
      exact hi⟩
  have incl : x.1.val ⊆ y.1.val := by
    rw [←x.proj,←y.proj]
    exact image_mono _ sub
  have eq : x.1 = y.1 := Subtype.ext (eq_of_subset_of_card_le incl
    (by rw [(mem_powersetCard.mp y.1.property).2,(mem_powersetCard.mp x.1.property).2]))
  refine Prod.ext eq (funext fun i => Subtype.ext ?_)
  obtain ⟨j,hj⟩ := h i
  have ij : i = j := y.pinj (by
    change (enum y.1 i).val = _
    rw [←eq]
    exact congrArg Prod.fst hj)
  subst j
  exact congrArg Prod.snd hj

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]

def heads (u : Fin d × Dual B → Y) (i : Fin d) : B →+ Y :=
  AddMonoidHom.mk' (fun a => ∑ f : Dual B, f a • u (i,f))
    (fun a b => by simp [add_smul,sum_add_distrib])

theorem total_code (u : Fin d × Dual B → Y) :
    total u x.code = ∑ i, heads u (x.pos i) (x.dir i) := by
  have dis : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint x.marks := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,h⟩ := mem_image.mp hq
    exact ne (x.pinj (congrArg Prod.fst h.symm))
  rw [total,code,sum_biUnion dis]
  refine sum_congr rfl fun i _ => ?_
  rw [marks,sum_image (fun _ _ _ _ h => congrArg Prod.snd h),sum_filter]
  change _ = ∑ f : Dual B, f (x.dir i) • u (x.pos i,f)
  refine sum_congr rfl fun f _ => ?_
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (f (x.dir i)) with h|h <;> simp [h]

def family (B : Type) [AddCommGroup B] [Module (ZMod 2) B] [Fintype B] (d r : ℕ) :=
  univ.image (code (B:=B) (d:=d) (r:=r))

omit [Module (ZMod 2) B] in
private theorem ndirs :
    Fintype.card (Dirs B r) = (Fintype.card B - 1)^r := by
  unfold Dirs
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype_compl (· = (0:B))]
  simp

private theorem mass :
    (family B d r).card = d.choose r * (Fintype.card B - 1)^r := by
  rw [family,card_image_of_injective _ inject,card_univ]
  unfold Row
  rw [Fintype.card_prod,
    Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,ndirs]

/-- At one position, erase that position and remember all r directions. -/
private theorem at_pos (i : Fin d) :
    ((family B d r).filter fun X => i ∈ X.image Prod.fst).card ≤
      (d-1).choose (r-1) * (Fintype.card B - 1)^r := by
  let S := (univ.erase i).powersetCard (r-1)
  let f (z : Finset (Fin d) × Dirs B r) :=
    if h : insert i z.1 ∈ (univ : Finset (Fin d)).powersetCard r
    then code (d:=d) (r:=r) (⟨insert i z.1,h⟩,z.2) else ∅
  have sub : ((family B d r).filter fun X => i ∈ X.image Prod.fst) ⊆
      (S ×ˢ univ).image f := by
    intro X hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    rw [proj] at hi
    have m : x.1.val.erase i ∈ S := mem_powersetCard.mpr
      ⟨erase_subset_erase _ (subset_univ _), by
        rw [card_erase_of_mem hi,(mem_powersetCard.mp x.1.property).2]⟩
    refine mem_image.mpr ⟨(x.1.val.erase i,x.2),mem_product.mpr ⟨m,mem_univ _⟩,?_⟩
    simp only [f,insert_erase hi,dite_eq_left x.1.property]
  apply ((card_le_card sub).trans card_image_le).trans
  rw [card_product,card_univ,ndirs]
  unfold S
  rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

private theorem intersections :
    (Head.crowd (family B d r)).card ≤
      (d.choose r * (Fintype.card B - 1)^r)*r*((d-1).choose (r-1)*(Fintype.card B - 1)^r) := by
  let T := family B d r
  let pairs := fun X : Finset (Fin d × Dual B) => fun i =>
    (T.filter fun Y => i ∈ Y.image Prod.fst).image (fun Y => (X,Y))
  have sub : Head.crowd T ⊆ T.biUnion (fun X => (X.image Prod.fst).biUnion (pairs X)) := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy,_,clash⟩ := Head.mem_crowd.mp h
    obtain ⟨p,hp,hq⟩ := not_disjoint_iff.mp clash
    exact mem_biUnion.mpr ⟨X,hx,mem_biUnion.mpr ⟨p.1,mem_image_of_mem _ hp,
      mem_image.mpr ⟨Y,mem_filter.mpr ⟨hy,mem_image_of_mem _ hq⟩,rfl⟩⟩⟩
  apply (card_le_card sub).trans
  rw [←mass, mul_assoc]
  apply card_biUnion_le_card_mul
  intro X hx
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  rw [proj]
  conv_rhs => rw [← (mem_powersetCard.mp x.1.property).2]
  apply card_biUnion_le_card_mul
  intro i _
  rw [(mem_powersetCard.mp x.1.property).2]
  exact card_image_le.trans (at_pos i)

open RFSpread

/-- Select the representations and apply the simultaneous rank estimate. -/
theorem place (B K Y : Type) [AddCommGroup B] [Module (ZMod 2) B] [Fintype B]
    [Field K] [Algebra (ZMod 2) K] [Fintype K] [AddCommGroup Y] [Module (ZMod 2) Y]
    [Fintype Y] {n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hd : 0 < d)
    (large : r ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    (field : 2*n^3*3^r ≤ Fintype.card K)
    (long : 4*n^2*(3^r)^2*r^2*Fintype.card K ≤ d)
    (lo : (n+1)*(Fintype.card K*Fintype.card Y) ≤ n*(d.choose r * (Fintype.card B-1)^r))
    (lim : d.choose r * (Fintype.card B-1)^r ≤ 3^r*(Fintype.card K*Fintype.card Y)) :
    ∃ w : Fin d × (Fin (2*Fintype.card Y) → K) → B →+ Y × Ambient K Y r,
      n*(reachable w r)ᶜ.card ≤ 2*Fintype.card (Y × Ambient K Y r) := by
  let R := d.choose r * (Fintype.card B-1)^r
  let g := R - Fintype.card K*Fintype.card Y
  obtain ⟨room,gain⟩ := gain_le hn lo
  have eq : Fintype.card K*Fintype.card Y+g = (family B d r).card := by
    rw [mass]
    exact Nat.add_sub_of_le room
  obtain ⟨u,T,P,bound,ok⟩ := Head.balanced Y _ eq
  have link : d*((d-1).choose (r-1)*(Fintype.card B-1)^r) = R*r := by
    rw [←mul_assoc,pair_eq hr hd]
    unfold R
    ring
  rw [mass] at bound
  have few : n*T.card ≤ Fintype.card Y := by
    apply few_heads hn hd Fintype.card_pos Fintype.card_pos field long gain lim link
    exact bound.trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left _ intersections).trans_eq (by unfold g R; ring)) _)
  let E := ↥(Tᶜ) × K
  let p (y : ↥(Tᶜ)) : K ≃ ↥(P y.val) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,(ok y.val (mem_compl.mp y.property)).1])
  have reps (e : E) : ∃ v : Row B d r, v.code = (p e.1 e.2).val := by
    have mem := (ok _ (mem_compl.mp e.1.property)).2.1 (p e.1 e.2).property
    obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp mem).1
    exact ⟨v,hv⟩
  choose v hv using reps
  have heads_eq (e : E) : total u (v e).code = e.1.val := by
    rw [hv]
    exact (mem_filter.mp ((ok _ (mem_compl.mp e.1.property)).2.1 (p e.1 e.2).property)).2
  have same_code (e f : E) (h : e.1.val = f.1.val) (eq : (v e).code = (v f).code) : e = f := by
    rw [hv,hv] at eq
    obtain ⟨y,a⟩ := e
    obtain ⟨z,b⟩ := f
    have yz : y = z := Subtype.ext h
    subst z
    exact Prod.ext rfl ((p y).injective (Subtype.ext eq))
  have sep : Separated (fun e : E => e.1.val) (fun e => (v e).edge) := by
    intro e f h i j hij
    change e.1.val = f.1.val at h
    change (v e).pos i = (v f).pos j at hij
    have ne := clash (v e) (v f) hij
    have eq : (v e).code = (v f).code := by
      by_contra hn
      have mem (a : E) : (v a).code ∈ P a.1.val := by rw [hv]; exact (p a.1 a.2).property
      exact ne ((ok _ (mem_compl.mp e.1.property)).2.2 (mem e)
        (show (v f).code ∈ P e.1.val by rw [h]; exact mem f) hn)
    obtain rfl := same_code e f h eq
    exact ⟨rfl,(v e).pinj hij⟩
  refine joint_place (fun e : E => e.1.val) Prod.snd (fun e => (v e).edge)
    (heads u) sep (fun e i => ((v e).2 i).property) ?_ hr
    (fun _ _ h k => Prod.ext (Subtype.ext h) k) ?_ large big (card_le_univ _) few ?_
  · intro e
    exact ((v e).total_code u).symm.trans (heads_eq e)
  · intro e f h
    have eq := congrArg code (same (v e) (v f) h)
    exact same_code e f ((heads_eq e).symm.trans ((congrArg (total u) eq).trans (heads_eq f))) eq
  · rw [Fintype.card_prod,Fintype.card_coe,card_compl]

end Row
end
end TruthMines.Results.QaryPartitions

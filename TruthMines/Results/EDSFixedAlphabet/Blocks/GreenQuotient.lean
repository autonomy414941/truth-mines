module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace TruthMines.EDS.GreenQuotient
variable {S T : Type*} [Monoid S] [Monoid T]

def Factor (a b : S) : Prop := ∃ u v : S, u*b*v=a
def Same (a b : S) : Prop := Factor a b ∧ Factor b a
def DS (S : Type*) [Monoid S] : Prop :=
  ∀ e a b : S, e*e=e → Same a e → Same b e → Same (a*b) e

theorem factor_refl (a : S) : Factor a a := ⟨1,1,by simp⟩
theorem same_refl (a : S) : Same a a := ⟨factor_refl _,factor_refl _⟩
theorem factor_trans {a b c : S} (h₁ : Factor a b) (h₂ : Factor b c) : Factor a c := by
  obtain ⟨x,y,rfl⟩ := h₁
  obtain ⟨u,v,rfl⟩ := h₂
  exact ⟨x*u,v*y,by simp only [mul_assoc]⟩
theorem same_trans {a b c : S} (h₁ : Same a b) (h₂ : Same b c) : Same a c :=
  ⟨factor_trans h₁.1 h₂.1, factor_trans h₂.2 h₁.2⟩
theorem same_symm {a b : S} (h : Same a b) : Same b a := ⟨h.2,h.1⟩

theorem factor_map (f : S →* T) {a b : S} (h : Factor a b) : Factor (f a) (f b) := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨f u,f v,by simp⟩
theorem same_map (f : S →* T) {a b : S} (h : Same a b) : Same (f a) (f b) :=
  ⟨factor_map f h.1, factor_map f h.2⟩

theorem idempotent_power [Finite S] (x : S) : ∃ k : ℕ, 0<k ∧ x^k*x^k=x^k := by
  classical
  have hf : (Set.univ : Set S).Finite := Set.toFinite _
  obtain ⟨m,n,hmn,h⟩ := hf.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => x^k)
    (fun _ => Set.mem_univ _)
  let d := n-m
  have hd : 0<d := by dsimp [d]; omega
  have period (k : ℕ) (hk : m≤k) : x^(k+d)=x^k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
    have I : m+r+d=n+r := by dsimp [d]; omega
    rw [I,pow_add,pow_add,← h]
  have many (k r : ℕ) (hk : m≤k) : x^(k+d*r)=x^k := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,period _ (by omega),ih]
  let e := d*(m+1)
  have he : 0<e := Nat.mul_pos hd (by omega)
  have H : m≤e := by
    have h' : 1*(m+1)≤d*(m+1) := Nat.mul_le_mul_right _ hd
    dsimp [e]; omega
  exact ⟨e,he,by rw [← pow_add]; exact many e (m+1) H⟩

theorem idem_pow_pos {x : S} (hx : x*x=x) {k : ℕ} (hk : 0<k) : x^k=x := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,ih (by omega),hx]

theorem idempotent_lift [Finite S] (f : S →* T) (hf : Function.Surjective f)
    {e : T} (he : e*e=e) : ∃ x : S, x*x=x ∧ f x=e := by
  obtain ⟨y,hy⟩ := hf e
  obtain ⟨k,hk,hkk⟩ := idempotent_power y
  exact ⟨y^k,hkk,by rw [map_pow,hy,idem_pow_pos he hk]⟩

theorem ds_surjective [Finite S] (f : S →* T) (hf : Function.Surjective f)
    (hDS : DS S) : DS T := by
  classical
  let _ := Fintype.ofFinite S
  intro e a b he hae hbe
  let good : Set S := {z | Same (f z) e}
  let down (x : S) := Finset.univ.filter (fun y => Factor y x)
  have hne : good.Nonempty := by
    obtain ⟨g,hg⟩ := hf e
    exact ⟨g,by change Same (f g) e; rw [hg]; exact same_refl _⟩
  obtain ⟨x,hx,hm⟩ := Set.exists_min_image good (fun u => (down u).card) (Set.toFinite _) hne
  have hx' : Same (f x) e := hx
  have minimal {z : S} (hz : Same (f z) e) (hzx : Factor z x) : Same z x := by
    refine ⟨hzx,?_⟩
    have sub : down z ⊆ down x := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,factor_trans (Finset.mem_filter.mp hy).2 hzx⟩
    have eq : down z=down x := Finset.eq_of_subset_of_card_le sub (hm z hz)
    have mx : x∈down x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,factor_refl x⟩
    exact (Finset.mem_filter.mp (eq ▸ mx : x∈down z)).2
  have realize (t : T) (ht : Same t e) : ∃ z : S, f z=t ∧ Same z x := by
    obtain ⟨u,v,hv⟩ := (same_trans ht (same_symm hx')).1
    obtain ⟨uu,hu⟩ := hf u
    obtain ⟨vv,hw⟩ := hf v
    let z:=uu*x*vv
    have hz : f z=t := by dsimp [z]; rw [map_mul,map_mul,hu,hw,hv]
    exact ⟨z,hz,minimal (hz ▸ ht) ⟨uu,vv,rfl⟩⟩
  obtain ⟨y,hy,hyx⟩ := realize e (same_refl _)
  obtain ⟨k,hk,hkk⟩ := idempotent_power y
  have hfyk : f (y^k)=e := by rw [map_pow,hy,idem_pow_pos he hk]
  have hykle : Factor (y^k) y := by
    cases k with
    | zero => omega
    | succ k => exact ⟨y^k,1,by simp [pow_succ]⟩
  have hyks : Same (y^k) x := minimal (hfyk ▸ same_refl _) (factor_trans hykle hyx.1)
  obtain ⟨aa,haa,haax⟩ := realize a hae
  obtain ⟨bb,hbb,hbbx⟩ := realize b hbe
  have H := hDS (y^k) aa bb hkk (same_trans haax (same_symm hyks)) (same_trans hbbx (same_symm hyks))
  simpa only [map_mul,haa,hbb,hfyk] using same_map f H

end TruthMines.EDS.GreenQuotient

namespace TruthMines.EDS.GreenQuotient
variable {S T : Type*} [Monoid S] [Monoid T]

def idemMon (S : Type*) [Monoid S] : Submonoid S :=
  Submonoid.closure {x : S | x*x=x}

def IdempotentClosureDS (S : Type*) [Monoid S] : Prop := DS (idemMon S)

theorem idemMon_map_mem (f : S→*T) (x : idemMon S) : f x.val ∈ idemMon T := by
  obtain ⟨x,hx⟩ := x
  change x ∈ Submonoid.closure {z : S | z*z=z} at hx
  change f x ∈ idemMon T
  induction hx using Submonoid.closure_induction with
  | mem a ha =>
    apply Submonoid.subset_closure
    change f a * f a = f a
    change a*a=a at ha
    rw [← map_mul,ha]
  | one => simp
  | mul a b ha hb ih₁ ih₂ => simpa using (idemMon T).mul_mem ih₁ ih₂

def idemMonMap (f : S→*T) : idemMon S →* idemMon T where
  toFun x := ⟨f x.val,idemMon_map_mem f x⟩
  map_one' := Subtype.ext (f.map_one)
  map_mul' x y := Subtype.ext (f.map_mul x.val y.val)

theorem idemMonMap_surj [Finite S] (f : S→*T) (hf : Function.Surjective f) :
    Function.Surjective (idemMonMap f) := by
  intro y
  have reach (t : T) (ht : t∈idemMon T) : ∃ x : idemMon S, f x.val=t := by
    change t ∈ Submonoid.closure {a : T | a*a=a} at ht
    induction ht using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨b,hb,hfb⟩ := idempotent_lift f hf (e:=a) ha
      exact ⟨⟨b,Submonoid.subset_closure hb⟩,hfb⟩
    | one => exact ⟨1,f.map_one⟩
    | mul a b ha hb ih₁ ih₂ =>
      obtain ⟨x,hx⟩ := ih₁
      obtain ⟨y,hy⟩ := ih₂
      exact ⟨x*y,by change f (x.val*y.val)=a*b; rw [map_mul,hx,hy]⟩
  obtain ⟨x,hx⟩ := reach y.val y.property
  exact ⟨x,Subtype.ext hx⟩

theorem eds_surjective [Finite S] (f : S→*T) (hf : Function.Surjective f)
    (h : IdempotentClosureDS S) : IdempotentClosureDS T := ds_surjective (idemMonMap f) (idemMonMap_surj f hf) h

end TruthMines.EDS.GreenQuotient

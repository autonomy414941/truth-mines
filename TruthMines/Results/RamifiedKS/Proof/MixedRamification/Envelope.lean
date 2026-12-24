module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Relation

/-!
# The algebraic closure of the graph

The closure is taken before allowing either entire coordinate axis.
This keeps equations of bidegree zero in one block available.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

variable {A B T : Type} [Fintype I] [Fintype J] [Fintype K]
variable {P : Coordinates I A} {Q : Coordinates J B} {U : Coordinates K T}

def imageCone (P : Coordinates I A) := {x : Points I | x = 0 ∨ ∃ a, Rep P x a}

theorem scaled_mem (P : Coordinates I A) (r : ℂ) (a : A) :
    r • P.val a ∈ imageCone P := by
  by_cases h : r = 0
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨a,r,h,rfl⟩

def scaled (P : Coordinates I A) (Q : Coordinates J B) (f : A → B) :=
  {u : Points (I ⊕ J) | ∃ a : A, ∃ r s : ℂ, u = join (r • P.val a) (s • Q.val (f a))}

def envelope (P : Coordinates I A) (Q : Coordinates J B) (f : A → B) (a : A) (b : B) :=
  join (P.val a) (Q.val b) ∈ hull (scaled P Q f)

variable {f : A → B}

theorem envelope_mem (P : Coordinates I A) (Q : Coordinates J B) (f : A → B) (a : A) :
    envelope P Q f a (f a) :=
  subset_hull _ ⟨a,1,1,by simp⟩

theorem envelope_min {R : A → B → Prop} (hp : Separates P) (hq : Separates Q)
    (hr : Algebraic P Q R) (hf : ∀ a, R a (f a)) {a : A} {b : B} (h : envelope P Q f a b) :
    R a b := by
  apply (eval_cone hp hq (rep_val P a) (rep_val Q b)).mp
  apply hr
  refine hull_mono ?_ h
  rintro _ ⟨a,r,s,rfl⟩
  exact cone_smul ((eval_cone hp hq (rep_val P a) (rep_val Q (f a))).mpr (hf a))

omit [Fintype I] [Fintype J] in
theorem hull_map {u : Points I → Points J} {S : Set (Points I)} {T : Set (Points J)}
    {x : Points I} (hu : Substitution u) (hc : ZClosed T) (hx : x ∈ hull S)
    (h : S ⊆ u ⁻¹' T) : u x ∈ T := (hc.preimage hu) (hull_mono h hx)

theorem hull_scale {x : Points I} {y : Points J} (r s : ℂ)
    (h : join x y ∈ hull (scaled P Q f)) :
    join (r • x) (s • y) ∈ hull (scaled P Q f) := by
  have e : Substitution (fun u : Points (I ⊕ J) => join (r • left u) (s • right u)) := by
    apply subs_join
    · exact fun i => ⟨C r * X (.inl i),by simp [left]⟩
    · exact fun i => ⟨C s * X (.inr i),by simp [right]⟩
  refine hull_map (u := fun u : Points (I ⊕ J) => join (r • left u) (s • right u))
    (x := join x y) e (closed_hull _) h ?_
  rintro _ ⟨a,r',s',rfl⟩
  apply subset_hull
  exact ⟨a,r*r',s*s',by simp [smul_smul]⟩

theorem envelope_closed (hp : ZClosed (imageCone P)) (hq : ZClosed (imageCone Q))
    (f : A → B) : Algebraic P Q (envelope P Q f) := by
  apply algebraic_of (closed_hull (scaled P Q f))
  intro x y hx hy
  constructor
  · intro h
    have u : x ∈ imageCone P := by
      have e : Substitution (@left I J) := subs_coord Sum.inl
      refine hull_map e hp h ?_
      rintro _ ⟨a,r,s,rfl⟩
      exact scaled_mem P r a
    have v : y ∈ imageCone Q := by
      have e : Substitution (@right I J) := subs_coord Sum.inr
      refine hull_map e hq h ?_
      rintro _ ⟨a,r,s,rfl⟩
      exact scaled_mem Q s (f a)
    obtain ⟨a,r,hr,rfl⟩ := Or.resolve_left u hx
    obtain ⟨b,s,hs,rfl⟩ := Or.resolve_left v hy
    refine ⟨a,b,⟨r,hr,rfl⟩,⟨s,hs,rfl⟩,?_⟩
    unfold envelope
    simpa only [inv_smul_smul₀ hr,inv_smul_smul₀ hs] using hull_scale r⁻¹ s⁻¹ h
  · rintro ⟨a,b,⟨r,_,rfl⟩,⟨s,_,rfl⟩,h⟩
    exact hull_scale r s h

theorem envelope_satisfies {n : ℕ} (a : Fin n → I) (o : I) (f : A → B) :
    Satisfies P Q a o f (fun t => {b | envelope P Q f t b}) := by
  intro d j k c he t b h
  let p : Equation (I ⊕ J) :=
    ∑ e, C (c e) * biMon a o j k e (fun i => X (.inl i)) (fun l => X (.inr l))
  have e (x : Points I) (y : Points J) :
      eval (join x y) p = ∑ u, c u * biMon a o j k u x y := by
    simp [p,biMon,homogPower,join,map_prod]
  rw [← e]
  apply (show envelope P Q f t b from h) p
  rintro _ ⟨z,r,s,rfl⟩
  rw [e]
  calc
    _ = (r^(d*n) * s^d) * ∑ u, c u * biMon a o j k u (P.val z) (Q.val (f z)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      rw [biMon_homogeneous a o j k u r s,mul_left_comm]
    _ = 0 := by rw [he z,mul_zero]

end Graph

end

end TruthMines.MixedRamification

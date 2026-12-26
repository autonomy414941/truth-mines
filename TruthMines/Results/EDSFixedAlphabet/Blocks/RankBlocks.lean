module

public import TruthMines.Results.EDSFixedAlphabet.Blocks.GreenQuotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.ByContra

@[expose] public section

namespace TruthMines.EDS.RankBlocks
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
variable (R : S →* Module.End K V)

/-- Irreducibility is only the ordinary invariant-subspace definition. -/
def Irred : Prop := ∀ U : Submodule K V,
    (∀ s : S, ∀ x∈U, R s x∈U) → U=⊥ ∨ U=⊤

theorem orbit_span (ir : Irred R) {x : V} (hx : x≠0) :
    Submodule.span K (Set.range (fun s : S => R s x)) = ⊤ := by
  let U := Submodule.span K (Set.range (fun s : S => R s x))
  have hxU : x∈U := by
    apply Submodule.subset_span
    exact ⟨1,by simp⟩
  rcases ir U (by
    intro s v hv
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨t,rfl⟩ := ha
      exact Submodule.subset_span ⟨s*t,by simp⟩
    | zero => simp
    | add a b ha hb h₁ h₂ => rw [map_add]; exact U.add_mem h₁ h₂
    | smul c a ha h => rw [map_smul]; exact U.smul_mem c h)
    with h|h
  · exact False.elim (hx ((Submodule.mem_bot K).mp (h ▸ hxU)))
  · exact h

theorem nonzero_bridge (ir : Irred R) {x y : S} (hx : R x≠0) (hy : R y≠0) :
    ∃ s : S, R (y*s*x)≠0 := by
  by_contra! Hz
  obtain ⟨v,hv⟩ : ∃ v : V, R x v ≠0 := by
    by_contra! h
    exact hx (by ext v; simpa using h v)
  have contained : Set.range (fun s : S => R s (R x v)) ⊆ LinearMap.ker (R y) := by
    rintro z ⟨s,rfl⟩
    change R y (R s (R x v))=0
    simpa using congrArg (fun p : Module.End K V => p v) (Hz s)
  have top := Submodule.span_le.mpr contained
  rw [orbit_span R ir hv] at top
  exact hy (LinearMap.ker_eq_top.mp (le_antisymm le_top top))

variable [FiniteDimensional K V]
noncomputable def rk (x : S) := Module.finrank K (LinearMap.range (R x))

omit [FiniteDimensional K V] in
theorem range_mul_le (a b : S) : LinearMap.range (R (a*b)) ≤ LinearMap.range (R a) := by
  rw [map_mul]
  exact LinearMap.range_comp_le_range _ _

omit [FiniteDimensional K V] in
theorem ker_mul_ge (a b : S) : LinearMap.ker (R b) ≤ LinearMap.ker (R (a*b)) := by
  rw [map_mul]
  exact LinearMap.ker_le_ker_comp _ _

theorem rangeker_of_min_sandwich (r : ℕ) (hm : ∀ z : S, R z≠0 → r≤rk R z)
    {x y s : S} (hx : rk R x=r) (hy : rk R y=r) (H : R (y*s*x)≠0) :
    LinearMap.range (R (y*s*x))=LinearMap.range (R y) ∧
      LinearMap.ker (R (y*s*x))=LinearMap.ker (R x) := by
  have hrg : LinearMap.range (R (y*s*x)) ≤ LinearMap.range (R y) :=
    (range_mul_le R _ _).trans (range_mul_le R _ _)
  have hke := ker_mul_ge R (y*s) x
  have hMin : rk R y ≤ rk R (y*s*x) := hy ▸ hm _ H
  have eqr := Submodule.eq_of_le_of_finrank_le hrg hMin
  constructor
  · exact eqr
  · have hx' := (R x).finrank_range_add_finrank_ker
    have hz' := (R (y*s*x)).finrank_range_add_finrank_ker
    rw [eqr] at hz'
    have Eq : Module.finrank K (LinearMap.range (R x))=Module.finrank K (LinearMap.range (R y)) :=
      hx.trans hy.symm
    exact (Submodule.eq_of_le_of_finrank_le hke (by omega)).symm

theorem every_minimal_image_kernel (ir : Irred R) (r : ℕ)
    (hm : ∀ z : S, R z≠0 → r≤rk R z) {x y : S}
    (hx0 : R x≠0) (hy0 : R y≠0) (hx : rk R x=r) (hy : rk R y=r) :
    ∃ z : S, R z≠0 ∧ LinearMap.range (R z)=LinearMap.range (R y)
      ∧ LinearMap.ker (R z)=LinearMap.ker (R x) := by
  obtain ⟨s,hs⟩ := nonzero_bridge R ir hx0 hy0
  exact ⟨_,hs,rangeker_of_min_sandwich R r hm hx hy hs⟩

end TruthMines.EDS.RankBlocks

namespace TruthMines.EDS.RankBlocks
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
variable (R : S →* Module.End K V)

theorem zero_mul_iff (a b : S) :
    R (a*b)=0 ↔ LinearMap.range (R b) ≤ LinearMap.ker (R a) := by
  constructor
  · intro h _ hw
    obtain ⟨v,rfl⟩ := hw
    change R a (R b v)=0
    simpa using congrArg (fun p : Module.End K V => p v) h
  · intro h
    ext v
    simpa only [map_mul,Module.End.mul_apply,LinearMap.zero_apply] using
      (show R a (R b v)=0 from h ⟨v,rfl⟩)

variable [FiniteDimensional K V]
theorem positive_power_rank_data (r : ℕ) (hm : ∀ z : S, R z≠0 → r≤rk R z)
    {x : S} (hx : rk R x=r) (transv : ¬ LinearMap.range (R x) ≤ LinearMap.ker (R x)) :
    ∀ n : ℕ, 0<n → LinearMap.range (R (x^n))=LinearMap.range (R x) ∧
      LinearMap.ker (R (x^n))=LinearMap.ker (R x) := by
  have atSucc : ∀ n : ℕ, LinearMap.range (R (x^(n+1)))=LinearMap.range (R x) ∧
      LinearMap.ker (R (x^(n+1)))=LinearMap.ker (R x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have H : R (x*x^(n+1))≠0 := by
        intro h
        exact transv (ih.1 ▸ (zero_mul_iff R _ _).mp h)
      have hs : x * x^n * x = x * x^(n+1) := by rw [pow_succ,mul_assoc]
      have h' := rangeker_of_min_sandwich R r hm (s:=x^n) hx hx (by rwa [hs])
      rwa [hs,← pow_succ'] at h'
  intro n hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simpa [hk] using atSucc k

theorem adjacent_projection [Finite S] (ir : Irred R) (r : ℕ)
    (hm : ∀ z : S, R z≠0 → r≤rk R z) {x y : S}
    (hx0 : R x≠0) (hy0 : R y≠0) (hx : rk R x=r) (hy : rk R y=r)
    (adj : ¬ LinearMap.range (R y) ≤ LinearMap.ker (R x)) :
    ∃ p : S, p*p=p ∧ LinearMap.range (R p)=LinearMap.range (R y) ∧
        LinearMap.ker (R p)=LinearMap.ker (R x) := by
  obtain ⟨z,_,hi,hk⟩ := every_minimal_image_kernel R ir r hm hx0 hy0 hx hy
  have hz : rk R z=r := by unfold rk; rw [hi]; exact hy
  obtain ⟨t,ht,hp⟩ := GreenQuotient.idempotent_power z
  obtain ⟨hI,hK⟩ := positive_power_rank_data R r hm hz (by rwa [hi,hk]) t ht
  exact ⟨_,hp,hI.trans hi,hK.trans hk⟩

end TruthMines.EDS.RankBlocks

namespace TruthMines.EDS.RankBlocks
open GreenQuotient
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
variable (R : S →* Module.End K V)

theorem fixes_range {f : Module.End K V} (hf : f*f=f) {u : V}
    (hu : u∈LinearMap.range f) : f u=u := by
  obtain ⟨v,rfl⟩ := hu
  exact congrArg (fun g : Module.End K V => g v) hf

theorem reverse_absorb_of_same_range {p q : S} (inj : Function.Injective R)
    (hp : p*p=p) (eq : LinearMap.range (R p)=LinearMap.range (R q)) : p*q=q := by
  apply inj
  rw [map_mul]
  ext v
  exact fixes_range (by rw [← map_mul,hp]) (eq ▸ (show R q v∈LinearMap.range (R q) from ⟨v,rfl⟩))

theorem absorb_of_same_ker {p q : S} (inj : Function.Injective R)
    (hq : q*q=q) (eq : LinearMap.ker (R p)=LinearMap.ker (R q)) : p*q=p := by
  apply inj
  rw [map_mul]
  ext v
  have hkq : v - R q v ∈ LinearMap.ker (R q) := by
    change R q (v-R q v)=0
    rw [map_sub]
    have hf : R q (R q v)=R q v := fixes_range (by rw [← map_mul,hq]) ⟨v,rfl⟩
    rw [hf,sub_self]
  have hkp := (show v-R q v ∈ LinearMap.ker (R p) from eq ▸ hkq)
  change R p (v-R q v)=0 at hkp
  rw [map_sub,sub_eq_zero] at hkp
  exact hkp.symm

/-- Three realizable transverse image/kernel pairs force the fourth.
Here EDS is precisely DS of the submonoid generated by the idempotents. -/
theorem projection_rectangle (inj : Function.Injective R) (ds : IdempotentClosureDS S)
    {p q z : S} (hp : p*p=p) (hq : q*q=q) (hz : z*z=z) (pne : R p≠0)
    (hI : LinearMap.range (R p)=LinearMap.range (R q))
    (hK : LinearMap.ker (R q)=LinearMap.ker (R z)) : R (p*z)≠0 := by
  let P : idemMon S := ⟨p,Submonoid.subset_closure hp⟩
  let Q : idemMon S := ⟨q,Submonoid.subset_closure hq⟩
  let Z : idemMon S := ⟨z,Submonoid.subset_closure hz⟩
  have pq : P*Q=Q := Subtype.ext (reverse_absorb_of_same_range R inj hp hI)
  have qp : Q*P=P := Subtype.ext (reverse_absorb_of_same_range R inj hq hI.symm)
  have qz : Q*Z=Q := Subtype.ext (absorb_of_same_ker R inj hz hK)
  have zq : Z*Q=Z := Subtype.ext (absorb_of_same_ker R inj hq hK.symm)
  have a : Same Q P := ⟨⟨1,Q,by simp [pq]⟩,⟨1,P,by simp [qp]⟩⟩
  have b : Same Z Q := ⟨⟨Z,1,by simp [zq]⟩,⟨Q,1,by simp [qz]⟩⟩
  have final := ds P P Z (Subtype.ext hp) (same_refl _) (same_trans b a)
  obtain ⟨u,v,h⟩ := final.2
  intro zero
  have Hv : u.val*(p*z)*v.val=p := congrArg Subtype.val h
  have H := congrArg R Hv
  rw [map_mul,map_mul,zero,mul_zero,zero_mul] at H
  exact pne H.symm

variable [FiniteDimensional K V]
theorem rank_incidence_rectangle [Finite S] (ir : Irred R) (inj : Function.Injective R)
    (ds : IdempotentClosureDS S) (r : ℕ) (hm : ∀ z : S, R z≠0 → r≤rk R z)
    {a b c d : S} (ha : R a≠0) (hb : R b≠0) (hc : R c≠0) (hd : R d≠0)
    (qa : rk R a=r) (qb : rk R b=r) (qc : rk R c=r) (qd : rk R d=r)
    (ab : R (a*b)≠0) (cb : R (c*b)≠0) (cd : R (c*d)≠0) : R (a*d)≠0 := by
  obtain ⟨p,hp,pi,pk⟩ := adjacent_projection R ir r hm ha hb qa qb (mt (zero_mul_iff R _ _).mpr ab)
  obtain ⟨q,hq,qi,qk⟩ := adjacent_projection R ir r hm hc hb qc qb (mt (zero_mul_iff R _ _).mpr cb)
  obtain ⟨z,hz,zi,zk⟩ := adjacent_projection R ir r hm hc hd qc qd (mt (zero_mul_iff R _ _).mpr cd)
  have pne : R p≠0 := by
    intro h
    rw [h, LinearMap.range_zero] at pi
    exact hb (LinearMap.range_eq_bot.mp pi.symm)
  have nonzero := projection_rectangle R inj ds hp hq hz pne (pi.trans qi.symm) (qk.trans zk.symm)
  intro h
  apply nonzero
  apply (zero_mul_iff R _ _).mpr
  rw [zi,pk]
  exact (zero_mul_iff R _ _).mp h

end TruthMines.EDS.RankBlocks

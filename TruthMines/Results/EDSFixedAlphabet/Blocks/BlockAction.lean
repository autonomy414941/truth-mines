module

public import TruthMines.Results.EDSFixedAlphabet.Blocks.RankBlocks

@[expose] public section

namespace TruthMines.EDS.BlockAction
open RankBlocks GreenQuotient
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
  [FiniteDimensional K V]
variable (R : S →* Module.End K V) (r : ℕ)

abbrev Probe := {x : S // R x≠0 ∧ rk R x=r}
def sig (x : S) : Set (Probe R r) := {t | R (t.val*x)≠0}
def Block := {b : Set (Probe R r) // ∃ x : Probe R r, sig R r x.val=b}

theorem rank_right_bound (a b : S) : rk R (a*b)≤rk R a :=
  Submodule.finrank_mono (range_mul_le R _ _)
theorem rank_left_bound (a b : S) : rk R (a*b)≤rk R b := by
  have h := Submodule.finrank_mono (ker_mul_ge R a b)
  have hb := (R b).finrank_range_add_finrank_ker
  have hab := (R (a*b)).finrank_range_add_finrank_ker
  unfold rk
  omega

variable {r} (hm : ∀ x : S, R x≠0 → r≤rk R x)

def extendRight (x : Probe R r) (s : S) (h : R (x.val*s)≠0) : Probe R r :=
  ⟨x.val*s,h,le_antisymm ((rank_right_bound R _ _).trans x.property.2.le) (hm _ h)⟩
def extendLeft (s : S) (x : Probe R r) (h : R (s*x.val)≠0) : Probe R r :=
  ⟨s*x.val,h,le_antisymm ((rank_left_bound R _ _).trans x.property.2.le) (hm _ h)⟩

include hm

theorem sig_nonempty (ir : Irred R) (p : Probe R r) (z : S) :
    (sig R r z).Nonempty ↔ R z≠0 := by
  constructor
  · rintro ⟨t,ht⟩ hz
    change R (t.val*z)≠0 at ht
    exact ht (by simp [hz])
  · intro hz
    obtain ⟨u,hu⟩ := nonzero_bridge R ir hz p.property.1
    have hpu : R (p.val*u)≠0 := fun h => hu (by rw [map_mul,h,zero_mul])
    exact ⟨extendRight R hm p u hpu,hu⟩

theorem sig_overlap [Finite S] (ir : Irred R) (inj : Function.Injective R) (ds : IdempotentClosureDS S)
    (x y : Probe R r) (t : Probe R r) (hx : t∈sig R r x.val) (hy : t∈sig R r y.val) :
    sig R r x.val=sig R r y.val := by
  ext a
  constructor
  · intro h
    exact rank_incidence_rectangle R ir inj ds r hm a.property.1 x.property.1 t.property.1
      y.property.1 a.property.2 x.property.2 t.property.2 y.property.2 h hx hy
  · intro h
    exact rank_incidence_rectangle R ir inj ds r hm a.property.1 y.property.1 t.property.1
      x.property.1 a.property.2 y.property.2 t.property.2 x.property.2 h hy hx

theorem sig_left (s x y : S) (eq : sig R r x=sig R r y) :
    sig R r (s*x)=sig R r (s*y) := by
  have forward (a b : S) (sub : sig R r a ⊆ sig R r b) :
      sig R r (s*a) ⊆ sig R r (s*b) := by
    intro t h
    change R (t.val*(s*a))≠0 at h
    change R (t.val*(s*b))≠0
    rw [← mul_assoc] at h ⊢
    have nz : R (t.val*s)≠0 := fun hz => h (by rw [map_mul,hz,zero_mul])
    exact sub (show extendRight R hm t s nz∈sig R r a from h)
  exact Set.Subset.antisymm (forward _ _ eq.le) (forward _ _ eq.ge)

theorem partial_inj [Finite S] (ir : Irred R) (inj : Function.Injective R) (ds : IdempotentClosureDS S)
    (s : S) (x y : Probe R r) (t : Probe R r)
    (hx : t∈sig R r (s*x.val)) (hy : t∈sig R r (s*y.val)) :
    sig R r x.val=sig R r y.val := by
  change R (t.val*(s*x.val))≠0 at hx
  change R (t.val*(s*y.val))≠0 at hy
  rw [← mul_assoc] at hx hy
  have nz : R (t.val*s)≠0 := fun h => hx (by rw [map_mul,h,zero_mul])
  exact sig_overlap R hm ir inj ds x y (extendRight R hm t s nz) hx hy

/-- Every nonzero vector is detected by a minimal-positive-rank element. -/
theorem common_kernel (ir : Irred R) (p : Probe R r) (v : V)
    (zero : ∀ t : Probe R r, R t.val v=0) : v=0 := by
  by_contra hv
  have sub : Set.range (fun s : S => R s v) ⊆ LinearMap.ker (R p.val) := by
    rintro z ⟨s,rfl⟩
    change R p.val (R s v)=0
    by_cases nz : R (p.val*s)=0
    · simpa using congrArg (fun f : Module.End K V => f v) nz
    · have h := zero (extendRight R hm p s nz)
      change R (p.val*s) v=0 at h
      simpa using h
  have top := Submodule.span_le.mpr sub
  rw [orbit_span R ir hv] at top
  exact p.property.1 (LinearMap.ker_eq_top.mp (le_antisymm le_top top))

def blockSub (b : Set (Probe R r)) : Submodule K V :=
  ⨆ x : Probe R r, ⨆ _ : sig R r x.val=b, LinearMap.range (R x.val)

omit hm in
omit [FiniteDimensional K V] in
theorem kill_other (t : Probe R r) (b : Set (Probe R r)) (ht : t∉b) :
    blockSub R b ≤ LinearMap.ker (R t.val) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro hx
  rw [← hx] at ht
  exact (zero_mul_iff R _ _).mp (not_ne_iff.mp ht)

theorem total_span (ir : Irred R) (p : Probe R r) :
    (⨆ b : Block R r, blockSub R b.val)=⊤ := by
  obtain ⟨v,hv⟩ : ∃ v : V, R p.val v≠0 := by
    by_contra! h
    exact p.property.1 (by ext v; simpa using h v)
  apply top_unique
  rw [← orbit_span R ir hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  change R s (R p.val v) ∈ (⨆ b : Block R r, blockSub R b.val)
  by_cases h : R (s*p.val)=0
  · have h' : R s (R p.val v)=0 := by simpa using congrArg (fun f : Module.End K V => f v) h
    rw [h']; exact Submodule.zero_mem _
  · let x := extendLeft R hm s p h
    let b : Block R r := ⟨sig R r x.val,⟨x,rfl⟩⟩
    have hh : LinearMap.range (R x.val) ≤ blockSub R b.val :=
      (le_iSup_of_le x (le_iSup_of_le rfl le_rfl))
    have hh' : LinearMap.range (R x.val) ≤ (⨆ c : Block R r, blockSub R c.val) := hh.trans (le_iSup (fun c : Block R r => blockSub R c.val) b)
    apply hh'
    exact ⟨v,by simp [x,extendLeft]⟩

end TruthMines.EDS.BlockAction

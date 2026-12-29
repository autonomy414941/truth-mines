module

public import TruthMines.Results.LefschetzPrimitiveLifting.Primitive
public import TruthMines.Results.LefschetzPrimitiveLifting.Projection
public import TruthMines.Results.LefschetzPrimitiveLifting.Descent

/-!
# The signed one-factor witness

Use the trace projection within the weak centralizer, then descend. The
transpose is used only on rational correspondences. The representative
does not have to be skew before passing to the trace quotient.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : Subalgebra K (End K V)} {h e f x y b : End K V}

local notation "tr" => trace K V

theorem null_right (hx : x ∈ traceAnnihilator A) (hy : y ∈ A) :
    x*y ∈ traceAnnihilator A := by
  intro z hz
  rw [mul_assoc]
  exact hx _ (A.mul_mem hy hz)

/-- Weight zero, commuting with e after numerical equivalence. The trace
radical internal to this algebra can be larger than the one inherited from A. -/
def weakCentralizer (A : Subalgebra K (End K V)) (h e : End K V) :
    Subalgebra K (End K V) where
  carrier := {a | a ∈ A ∧ ⁅h,a⁆ = 0 ∧ ⁅e,a⁆ ∈ traceAnnihilator A}
  zero_mem' := ⟨A.zero_mem, lie_zero _, by rw [lie_zero]; exact (traceAnnihilator A).zero_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha0, ha1⟩ ⟨hb, hb0, hb1⟩
    exact ⟨A.add_mem ha hb, by rw [lie_add, ha0, hb0, add_zero],
      by rw [lie_add]; exact (traceAnnihilator A).add_mem ha1 hb1⟩
  mul_mem' := by
    rintro a b ⟨ha, ha0, ha1⟩ ⟨hb, hb0, hb1⟩
    refine ⟨A.mul_mem ha hb, ?_, ?_⟩
    · rw [Ring.lie_def, sub_eq_zero] at ha0 hb0 ⊢
      rw [← mul_assoc, ha0, mul_assoc, hb0, mul_assoc]
    · have het : ⁅e,a*b⁆ = ⁅e,a⁆*b + a*⁅e,b⁆ := by
        simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
        abel
      rw [het]
      exact (traceAnnihilator A).add_mem (null_right ha1 hb) (null_mul ha hb1)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    have t (a : End K V) : ⁅a, c • (1 : End K V)⁆ = 0 := by
      rw [lie_smul, Ring.lie_def, mul_one, one_mul, sub_self, smul_zero]
    exact ⟨A.smul_mem A.one_mem _, t h, by rw [t]; exact (traceAnnihilator A).zero_mem⟩

theorem trace_transfer (x y z : End K V) : tr (⁅x,y⁆*z) = tr (y*⁅z,x⁆) := by
  rw [← lie_skew x y, neg_mul, map_neg, trace_lie_mul_eq, ← lie_skew x z, mul_neg,
    map_neg, neg_neg]

theorem excludes_lowering (heb : ⁅e,f⁆ = h) (hx : x ∈ weakCentralizer A h e)
    (hne : tr (h*x) ≠ 0) : f ∉ A := by
  intro hf
  apply hne
  rw [← heb, trace_transfer, ← lie_skew x e, mul_neg, map_neg, trace_mul_comm,
    hx.2.2 _ hf, neg_zero]

variable [CharZero K] [Module ℚ V] [IsScalarTower ℚ K V]
  {R : Subalgebra ℚ (End K V)} {D : End K (End K V)}

theorem weak_descent (hs : rationalSystem R A h e)
    (hx : x ∈ weakCentralizer A h e)
    (hy : y ∈ R) (hyc : h*y = y*h)
    (ht : ∀ a ∈ R, (∃ q : ℚ, tr (x*a) = (q : K)) → tr (y*a) = tr (x*a)) :
    y ∈ weakCentralizer A h e := by
  refine ⟨hs.le hy, sub_eq_zero.mpr hyc, hs.null ?_⟩
  intro b hb
  have hz := hx.2.2 b (hs.le hb)
  rw [trace_transfer] at hz ⊢
  have he : e ∈ R := hs.2.2.2.1
  have hb' : ⁅b,e⁆ ∈ R := R.sub_mem (R.mul_mem hb he) (R.mul_mem he hb)
  exact (ht _ hb' ⟨0, hz.trans Rat.cast_zero.symm⟩).trans hz

theorem transpose_weak (hs : rationalSystem R A h e) (hd : transposeOn R h e D)
    (hy : y ∈ R) (hy' : y ∈ weakCentralizer A h e) :
    D y ∈ weakCentralizer A h e := by
  obtain ⟨hh, he, hD, hmul⟩ := hd
  have hr := hs.2.2.1
  have hr' := hs.2.2.2.1
  refine ⟨hs.le (hD y hy).1, ?_, hs.null ?_⟩
  · have hc := congrArg D (sub_eq_zero.mp (show h*y-y*h = 0 from hy'.2.1))
    rw [hmul _ hr _ hy, hmul _ hy _ hr, hh, mul_neg, neg_mul, neg_inj] at hc
    exact sub_eq_zero.mpr hc.symm
  intro b hb
  have hb' := (hD b hb).1
  have hc : ⁅e,y⁆ ∈ R := R.sub_mem (R.mul_mem hr' hy) (R.mul_mem hy hr')
  have hn := (hD _ (R.mul_mem hc hb')).2.2.trans (hy'.2.2 _ (hs.le hb'))
  rw [hmul _ hc _ hb', (hD b hb).2.1, Ring.lie_def, map_sub, hmul _ hr' _ hy,
    hmul _ hy _ hr', he, trace_mul_comm, ← neg_sub, neg_mul, map_neg, neg_eq_zero] at hn
  exact hn

variable [FiniteDimensional K V]

/-- Rationalize an approximate lowering before the final correction. The
equations descend because the trace of h against a rational test is rational. -/
theorem trace_witness (hs : rationalSystem R A h e) (hn : f ∉ R)
    (hss : h.IsSemisimple) (hhe : ⁅h, e⁆ = (2 : K) • e)
    (hhf : ⁅h, f⁆ = (-2 : K) • f) (hef : ⁅e, f⁆ = h) :
    ∃ z ∈ A, ⁅h, z⁆ = 0 ∧ ⁅e, z⁆ ∈ traceAnnihilator A ∧ tr (h*z) ≠ 0 := by
  have art : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  have hh := hs.2.2.1
  have he := hs.2.2.2.1
  let H : A := ⟨h, hs.le hh⟩
  let E : A := ⟨e, hs.le he⟩
  have hw : ⁅H, E⁆ = (2 : K) • E := Subtype.ext hhe
  by_contra! none
  have hi : Function.Injective A.val := fun _ _ h => Subtype.ext h
  obtain ⟨w, hw0, hw1⟩ := approximation A.val hi (h := H) hss hw (by
    intro z hz hz'
    exact none z.val z.property (congrArg Subtype.val hz) (fun y hy => hz' ⟨y, hy⟩))
  obtain ⟨b, hb, hb0, hbt⟩ := descended_tests hs w.property (c := -2) (congrArg Subtype.val hw0)
  let B : A := ⟨b, hs.le hb⟩
  have hwtest (a : End K V) (ha : a ∈ R) : tr (w.val * ⁅a,e⁆) = tr (h*a) := by
    have ht : tr ((⁅e,w.val⁆ - h)*a) = 0 := trace_of_mem_jacobson A.val hw1 ⟨a, hs.le ha⟩
    rw [sub_mul, map_sub, trace_transfer, sub_eq_zero] at ht
    exact ht
  have hnull : ⁅e,b⁆ - h ∈ traceAnnihilator A := by
    apply hs.null
    intro a ha
    have hat := hwtest a ha
    obtain ⟨q, hq⟩ := hs.2.1 _ (R.mul_mem hh ha)
    rw [sub_mul, map_sub, trace_transfer, hbt _ (rational_bracket ha he) ⟨q, hat.trans hq⟩,
      hat, sub_self]
  have bj : ⁅E,B⁆ - H ∈ Ring.jacobson A :=
    mem_jacobson_of_trace A.val hi _ fun a => hnull a a.property
  obtain ⟨a, ha, haf⟩ := lowering_of_approximation A.val (b := f)
    (R := R.comap (A.val.restrictScalars ℚ)) hw
    (show ⁅H, B⁆ = (-2 : K) • B from Subtype.ext hb0) bj IsSemiprimaryRing.isNilpotent he hb hhf hef
  exact hn (haf ▸ (show A.val a ∈ R from ha))

variable [IsAlgClosed K]

theorem signed_witness (hs : rationalSystem R A h e) (hd : transposeOn R h e D)
    (hf : f ∉ R) (hss : h.IsSemisimple)
    (hhe : ⁅h,e⁆ = (2 : K) • e) (hhf : ⁅h,f⁆ = (-2 : K) • f) (hef : ⁅e,f⁆ = h) :
    ∃ y ∈ R, y ∈ weakCentralizer A h e ∧
      ∃ q : ℚ, 0 < q ∧ tr (h*y) = (q : K) ∧ tr (D y*y) = -(q : K) := by
  have hr := hs.2.2.1
  obtain ⟨w, hw, hw0, hw1, hw2⟩ := trace_witness hs hf hss hhe hhf hef
  let B := weakCentralizer A h e
  have hc : ∀ b ∈ B, h*b = b*h := fun b hb => sub_eq_zero.mp hb.2.1
  obtain ⟨z, hz, hp, q, hq, ht⟩ := positive_trace_projection B hc
    (fun p hpb => grading_projection_trace hs.2.2.2.2 (hc p hpb)) ⟨w, ⟨hw, hw0, hw1⟩, hw2⟩
  obtain ⟨y, hy, hyc, hty⟩ := descended_tests hs hz.1
    (c := 0) (by rw [hc z hz, sub_self, zero_smul])
  rw [zero_smul, sub_eq_zero] at hyc
  have hy' := weak_descent hs hz hy hyc hty
  have hyt : tr (h*y) = (q : K) := by
    rw [trace_mul_comm, hty h hr ⟨q, (trace_mul_comm K z h).trans ht⟩,
      trace_mul_comm, ht]
  refine ⟨y, hy, hy', q, hq, hyt, ?_⟩
  have hyD := transpose_weak hs hd hy hy'
  have hyd := (hd.2.2.1 _ hy).1
  have hzD : tr (z * D y) = -(q : K) := by
    have htr := (hd.2.2.1 _ (R.mul_mem hy hr)).2.2
    rw [hd.2.2.2 _ hy _ hr, hd.1, neg_mul, map_neg, trace_mul_comm K y, hyt] at htr
    rw [hp _ hyD, ← htr, neg_neg]
  rw [trace_mul_comm, hty _ hyd ⟨-q, by rw [Rat.cast_neg, hzD]⟩, hzD]

end
end TruthMines.Results.LefschetzPrimitiveLifting

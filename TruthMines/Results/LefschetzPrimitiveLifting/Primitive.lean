module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
public import TruthMines.Results.LefschetzPrimitiveLifting.Polar

/-!
# From the trace obstruction to primitive representatives

Left multiplication by a grading sign exchanges the commutator with
the anticommutator. The trace test works even for ambient lifts.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] {C : Subalgebra K (End K U)} {H E F x y s : End K U}

omit [FiniteDimensional K U] in
theorem null_mul (hs : s ∈ C) (hx : x ∈ traceAnnihilator C) :
    s * x ∈ traceAnnihilator C := by
  intro y hy
  rw [mul_assoc, trace_mul_comm, mul_assoc]
  exact hx _ (C.mul_mem hy hs)

omit [FiniteDimensional K U] in
theorem signed_bracket (hse : s * E = -(E * s)) (x : End K U) :
    ⁅E, s * x⁆ = -s * plusAction E x ∧ plusAction E (s * x) = -s * ⁅E, x⁆ := by
  have he : E * s = -(s * E) := by rw [hse, neg_neg]
  change E * (s*x) - (s*x) * E = -s * (E*x + x*E) ∧
    E * (s*x) + (s*x) * E = -s * (E*x - x*E)
  simp only [← mul_assoc, he, mul_add, mul_sub, neg_mul]
  constructor <;> abel

omit [FiniteDimensional K U] in
theorem signed_weight (hsh : s * H = H * s) (hx : ⁅H, x⁆ = 0) : ⁅H, s * x⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero] at hx ⊢
  rw [← mul_assoc, ← hsh, mul_assoc, hx, mul_assoc]

omit [FiniteDimensional K U] in
theorem signed_primitive (hs : s ∈ C) (hsh : s * H = H * s) (hse : s * E = -(E * s))
    (hx : x ∈ C) (hx0 : ⁅H, x⁆ = 0) (hx1 : ⁅E, x⁆ ∈ traceAnnihilator C) :
    s * x ∈ numericalPrimitive C H E := by
  refine ⟨⟨C.mul_mem hs hx, signed_weight hsh hx0⟩, ?_⟩
  change plusAction E (s*x) ∈ traceAnnihilator C
  rw [(signed_bracket hse x).2]
  exact null_mul (C.neg_mem hs) hx1

omit [FiniteDimensional K U] in
theorem unsigned_lift (hs : s ∈ C) (hse : s * E = -(E * s)) (hx : x ∈ ambientLifts C E) :
    ∃ y, ⁅E, y⁆ = 0 ∧ s * x - y ∈ traceAnnihilator C := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨s*a, ?_, ?_⟩
  · rw [(signed_bracket hse a).1, mem_ker.mp ha, mul_zero]
  · rw [mul_add, add_sub_cancel_left]
    exact null_mul hs hb

theorem radical_lift [CharZero K] (hh : H ∈ C) (he : E ∈ C) (hf : F ∈ C)
    (hhe : ⁅H, E⁆ = (2 : K) • E) (hhf : ⁅H, F⁆ = (-2 : K) • F) (hef : ⁅E, F⁆ = H)
    (hx : x ∈ C) (hx0 : ⁅H, x⁆ = 0) (hx1 : ⁅E, x⁆ ∈ traceAnnihilator C) :
    ∃ y, ⁅E, y⁆ = 0 ∧ x - y ∈ traceAnnihilator C := by
  have art : IsArtinianRing C := isArtinian_of_tower K (inferInstance : IsArtinian K C)
  let h : C := ⟨H, hh⟩
  let e : C := ⟨E, he⟩
  let f : C := ⟨F, hf⟩
  let z : C := ⟨x, hx⟩
  have j : ⁅e, z⁆ ∈ Ring.jacobson C :=
    mem_jacobson_of_trace C.val (fun _ _ h => Subtype.ext h) _ fun b => hx1 b b.2
  obtain ⟨y, _, hy, hy'⟩ := exact_primitive_lift
    (show ⁅h, e⁆ = (2 : K) • e from Subtype.ext hhe)
    (show ⁅h, f⁆ = (-2 : K) • f from Subtype.ext hhf)
    (show ⁅e, f⁆ = h from Subtype.ext hef) IsSemiprimaryRing.isNilpotent
    (show ⁅h, z⁆ = 0 from Subtype.ext hx0) j
  exact ⟨y.val, congrArg Subtype.val hy, fun a ha => trace_of_mem_jacobson C.val hy' ⟨a, ha⟩⟩

theorem zero_defect [CharZero K] (hh : H ∈ C) (he : E ∈ C) (hf : F ∈ C)
    (hhe : ⁅H, E⁆ = (2 : K) • E) (hhf : ⁅H, F⁆ = (-2 : K) • F) (hef : ⁅E, F⁆ = H)
    (hs : s ∈ C) (hss : s * s = 1) (hsh : s * H = H * s) (hse : s * E = -(E * s)) :
    liftingDefect C H E = 0 := by
  have hl : numericalPrimitive C H E ≤ ambientLifts C E := by
    rintro x ⟨⟨hx, hx0⟩, hx1⟩
    have hr : ⁅E, s*x⁆ ∈ traceAnnihilator C := by
      rw [(signed_bracket hse x).1]
      exact null_mul (C.neg_mem hs) hx1
    obtain ⟨y, hy, hy'⟩ := radical_lift hh he hf hhe hhf hef (C.mul_mem hs hx)
      (signed_weight hsh hx0) hr
    refine Submodule.mem_sup.mpr ⟨s*y, ?_, s*(s*x-y), null_mul hs hy', ?_⟩
    · rw [LinearMap.mem_ker, (signed_bracket hse y).2, hy, mul_zero]
    · rw [mul_sub, ← mul_assoc, hss, one_mul, add_sub_cancel]
  have hz : (numericalPrimitive C H E).map (ambientLifts C E).mkQ = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
    exact (show numericalPrimitive C H E ≤ (ambientLifts C E).mkQ.ker by
      rwa [Submodule.ker_mkQ])
  rw [liftingDefect, hz, finrank_bot]

theorem trace_witness [CharZero K] (hh : H ∈ C) (he : E ∈ C) (hn : F ∉ C)
    (hss : H.IsSemisimple) (hhe : ⁅H, E⁆ = (2 : K) • E)
    (hhf : ⁅H, F⁆ = (-2 : K) • F) (hef : ⁅E, F⁆ = H) :
    ∃ z ∈ C, ⁅H, z⁆ = 0 ∧ ⁅E, z⁆ ∈ traceAnnihilator C ∧ trace K U (H*z) ≠ 0 := by
  have art : IsArtinianRing C := isArtinian_of_tower K (inferInstance : IsArtinian K C)
  let h : C := ⟨H, hh⟩
  let e : C := ⟨E, he⟩
  have hw : ⁅h, e⁆ = (2 : K) • e := Subtype.ext hhe
  by_contra! none
  have hi : Function.Injective C.val := fun _ _ h => Subtype.ext h
  obtain ⟨b, hb, hb'⟩ := approximation C.val hi (h := h) hss hw (by
    intro z hz hz'
    exact none z.val z.property (congrArg Subtype.val hz) (fun y hy => hz' ⟨y, hy⟩))
  obtain ⟨a, ha⟩ := lowering_of_approximation C.val (b := F) hw hb hb'
    IsSemiprimaryRing.isNilpotent hhf hef
  exact hn (ha ▸ (show C.val a ∈ C from a.property))

end
end TruthMines.Results.LefschetzPrimitiveLifting

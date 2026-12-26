module

public import TruthMines.Results.LefschetzPrimitiveLifting.Operators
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

variable [CharZero K] [Module ℚ U] [IsScalarTower ℚ K U]

theorem radical_lift (hh : H ∈ C) (he : E ∈ C) (hf : F ∈ C)
    (hhe : ⁅H, E⁆ = (2 : K) • E) (hhf : ⁅H, F⁆ = (-2 : K) • F) (hef : ⁅E, F⁆ = H)
    (hx : x ∈ C) (hx0 : ⁅H, x⁆ = 0) (hx1 : ⁅E, x⁆ ∈ traceAnnihilator C)
    {N : Subalgebra ℚ (End K U)} (hen : E ∈ N) (hfn : F ∈ N) (hxn : x ∈ N) :
    ∃ y ∈ N, y ∈ C ∧ ⁅H, y⁆ = 0 ∧ ⁅E, y⁆ = 0 ∧ x - y ∈ traceAnnihilator C := by
  have art : IsArtinianRing C := isArtinian_of_tower K (inferInstance : IsArtinian K C)
  let h : C := ⟨H, hh⟩
  let e : C := ⟨E, he⟩
  let f : C := ⟨F, hf⟩
  let z : C := ⟨x, hx⟩
  have j : ⁅e, z⁆ ∈ Ring.jacobson C :=
    mem_jacobson_of_trace C.val (fun _ _ h => Subtype.ext h) _ fun b => hx1 b b.2
  obtain ⟨y, hyn, hy0, hy, hy'⟩ := exact_primitive_lift (R := N.comap (C.val.restrictScalars ℚ))
    (show ⁅h, e⁆ = (2 : K) • e from Subtype.ext hhe)
    (show ⁅h, f⁆ = (-2 : K) • f from Subtype.ext hhf)
    (show ⁅e, f⁆ = h from Subtype.ext hef) IsSemiprimaryRing.isNilpotent hen hfn
    (show z ∈ N.comap (C.val.restrictScalars ℚ) from hxn)
    (show ⁅h, z⁆ = 0 from Subtype.ext hx0) j
  exact ⟨y.val, hyn, y.property, congrArg Subtype.val hy0, congrArg Subtype.val hy,
    fun a ha => trace_of_mem_jacobson C.val hy' ⟨a, ha⟩⟩

theorem zero_defect (hh : H ∈ C) (he : E ∈ C) (hf : F ∈ C)
    (hhe : ⁅H, E⁆ = (2 : K) • E) (hhf : ⁅H, F⁆ = (-2 : K) • F) (hef : ⁅E, F⁆ = H)
    (hs : s ∈ C) (hss : s * s = 1) (hsh : s * H = H * s) (hse : s * E = -(E * s)) :
    internalRepair C H E F s := by
  rintro N hsn hen hfn x hxn ⟨⟨hx, hx0⟩, hx1⟩
  have hr : ⁅E, s*x⁆ ∈ traceAnnihilator C := by
    rw [(signed_bracket hse x).1]
    exact null_mul (C.neg_mem hs) hx1
  obtain ⟨y, hyn, hyc, hy0, hy, hy'⟩ := radical_lift hh he hf hhe hhf hef (C.mul_mem hs hx)
    (signed_weight hsh hx0) hr hen hfn (N.mul_mem hsn hxn)
  refine ⟨s*y, N.mul_mem hsn hyn, C.mul_mem hs hyc, sub_eq_zero.mp (signed_weight hsh hy0), ?_, ?_⟩
  · rw [(signed_bracket hse y).2, hy, mul_zero]
  · have hp := null_mul hs hy'
    rwa [mul_sub, ← mul_assoc, hss, one_mul] at hp

end
end TruthMines.Results.LefschetzPrimitiveLifting

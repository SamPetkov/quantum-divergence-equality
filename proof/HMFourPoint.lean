import HMFrom22

/-! Four equally spaced arguments detect the entire equality exception. -/
noncomputable section
namespace HMResidual
open Matrix Filter MeasureTheory Topology
open scoped ComplexOrder

local notation "I" => Set.Ioo (0 : ℝ) 1

/-- Minus the forward third difference. This sign gives a positive
quantity for every nonquadratic function in the represented class. -/
def fourPoint (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f x - 3 * f (x + h) + 3 * f (x + 2*h) - f (x + 3*h)

private theorem inv_third_difference {A H : ℝ} (ha : 0 < A) (hh : 0 < H) :
    0 < A⁻¹ - 3 * (A + H)⁻¹ + 3 * (A + 2*H)⁻¹ - (A + 3*H)⁻¹ := by
  have he : A⁻¹ - 3 * (A + H)⁻¹ + 3 * (A + 2*H)⁻¹ - (A + 3*H)⁻¹ =
      6 * H^3 / (A * (A + H) * (A + 2*H) * (A + 3*H)) := by
    field_simp
    ring
  rw [he]
  positivity

private theorem fourPoint_kernel_pos {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (b : I) :
    0 < fourPoint (fun y ↦ scalarTerm y b) x h := by
  let q := 1 - (b : ℝ)
  have hq : 0 < q := sub_pos.mpr b.2.2
  have hb : (0 : ℝ) < b := b.2.1
  let A := q * x + (b : ℝ)
  let H := q * h
  have ha : 0 < A := by unfold A; positivity
  have hv : 0 < H := by unfold H; positivity
  have step (y : ℝ) (hy : 0 ≤ y) :
      q^2 * scalarTerm y b = q * y + (b : ℝ) - 2 + (q * y + (b : ℝ))⁻¹ := by
    have hu : 0 < q * y + (b : ℝ) := by positivity
    change q^2 * ((y-1)^2 / (q * y + (b : ℝ))) = _
    field_simp
    unfold q
    ring
  have he : q^2 * fourPoint (fun y ↦ scalarTerm y b) x h =
      A⁻¹ - 3 * (A + H)⁻¹ + 3 * (A + 2*H)⁻¹ - (A + 3*H)⁻¹ := by
    have e1 : q * (x + h) + (b : ℝ) = A + H := by unfold A H; ring
    have e2 : q * (x + 2*h) + (b : ℝ) = A + 2*H := by unfold A H; ring
    have e3 : q * (x + 3*h) + (b : ℝ) = A + 3*H := by unfold A H; ring
    unfold fourPoint
    rw [mul_sub, mul_add, mul_sub, mul_left_comm (q^2) 3, mul_left_comm (q^2) 3,
      step x hx, step _ (by positivity), step _ (by positivity), step _ (by positivity),
      e1, e2, e3]
    change A - 2 + A⁻¹ - _ + _ - _ = _
    ring
  exact pos_of_mul_pos_right (he.symm ▸ inv_third_difference ha hv : 0 < q^2 *
    fourPoint (fun y ↦ scalarTerm y b) x h) (sq_nonneg q)

variable {f : ℝ → ℝ} {μ : Measure I} {a c d x h : ℝ}

theorem fourPoint_pos_of_measure_ne_zero (hf : represented f μ a c d)
    (hx : 0 ≤ x) (hh : 0 < h) (hne : μ ≠ 0) : 0 < fourPoint f x h := by
  obtain ⟨i0, e0⟩ := hf x hx
  obtain ⟨i1, e1⟩ := hf (x + h) (by positivity)
  obtain ⟨i2, e2⟩ := hf (x + 2*h) (by positivity)
  obtain ⟨i3, e3⟩ := hf (x + 3*h) (by positivity)
  let g (b : I) := fourPoint (fun y ↦ scalarTerm y b) x h
  have hi : Integrable g μ :=
    ((i0.sub (i1.const_mul 3)).add (i2.const_mul 3)).sub i3
  have hs : Function.support g = Set.univ :=
    Set.eq_univ_of_forall (fun b ↦ (fourPoint_kernel_pos hx hh b).ne')
  have hp : 0 < ∫ b, g b ∂μ :=
    (integral_pos_iff_support_of_nonneg (f := g) (fun b ↦ (fourPoint_kernel_pos hx hh b).le)
      hi).mpr (by rw [hs]; exact Measure.measure_univ_pos.mpr hne)
  suffices he : fourPoint f x h = ∫ b, g b ∂μ by rwa [he]
  unfold g fourPoint
  have j1 : Integrable (fun b : I ↦ scalarTerm x b - 3 * scalarTerm (x+h) b) μ :=
    i0.sub (i1.const_mul 3)
  have j2 : Integrable (fun b : I ↦ scalarTerm x b - 3 * scalarTerm (x+h) b +
      3 * scalarTerm (x+2*h) b) μ := j1.add (i2.const_mul 3)
  dsimp only
  rw [integral_sub j2 i3,
    integral_add j1 (i2.const_mul 3), integral_sub i0 (i1.const_mul 3),
    integral_const_mul, integral_const_mul, e0, e1, e2, e3]
  ring

theorem fourPoint_zero_of_quadratic (hf : quadraticOnHalfLine f) (hx : 0 ≤ x)
    (hh : 0 < h) : fourPoint f x h = 0 := by
  obtain ⟨a, c, d, he⟩ := hf
  unfold fourPoint
  rw [he x hx, he _ (by positivity), he _ (by positivity), he _ (by positivity)]
  ring

/-- The exception in the comparison can be checked at any four equally
spaced points on the nonnegative axis. -/
theorem fourPoint_zero_iff (hf : represented f μ a c d) (hx : 0 ≤ x) (hh : 0 < h) :
    fourPoint f x h = 0 ↔ quadraticOnHalfLine f := by
  refine ⟨fun hz ↦ ?_, fun hq ↦ fourPoint_zero_of_quadratic hq hx hh⟩
  have hm : μ = 0 := by
    by_contra hn
    exact (fourPoint_pos_of_measure_ne_zero hf hx hh hn).ne' hz
  exact ⟨a, c, d, polynomial_of_zero_measure hf hm⟩

theorem quadratic_iff_measure_zero (hf : represented f μ a c d) :
    quadraticOnHalfLine f ↔ μ = 0 := by
  refine ⟨fun hq ↦ ?_, fun hm ↦ ⟨a, c, d, polynomial_of_zero_measure hf hm⟩⟩
  by_contra hn
  exact (fourPoint_pos_of_measure_ne_zero hf (le_refl 0) zero_lt_one hn).ne'
    (fourPoint_zero_of_quadratic hq (le_refl 0) zero_lt_one)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
  {e : ℕ → ℝ} {s m : ℝ}

/-- In the supported case, a fixed four-point test replaces the
quantifier over all nonnegative arguments in the equality condition. -/
theorem standard_maximal_fourPoint (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : ∀ v : ι → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hf : represented f μ a c d) (hx : 0 ≤ x) (hh : 0 < h) :
    let U := supportFrame hσ
    let S := standardValue (compress_psd U hρ).isHermitian
      (supportFrame_posDef hσ).isHermitian f
    let M := traceValue (compress_psd U hρ) (supportFrame_posDef hσ) f
    S ≤ M ∧ (S = M ↔ ρ * σ = σ * ρ ∨ fourPoint f x h = 0) := by
  rw [fourPoint_zero_iff hf hx hh]
  exact standard_maximal hρ hσ hs hf

theorem arbitrary_finite_fourPoint (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hf : represented f μ a c d) (hx : 0 ≤ x) (hh : 0 < h)
    (he : ∀ n : ℕ, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hlim : let U := supportFrame (hρ.add hσ)
            finiteLimits (compress_psd U hρ) (compress_psd U hσ) f he s m) :
    s ≤ m ∧ (s = m ↔ ρ * σ = σ * ρ ∨ fourPoint f x h = 0) := by
  rw [fourPoint_zero_iff hf hx hh]
  exact arbitrary_finite hρ hσ hf he he0 hlim

end HMResidual

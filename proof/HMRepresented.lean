import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Spectral sums of a scalar function presented by its positive measure. -/
open MeasureTheory
namespace HMResidual

local notation "I" => Set.Ioo (0 : ℝ) 1

/-- Resolvent kernel in the convention of the paper. -/
noncomputable def scalarTerm (x b : ℝ) : ℝ := (x-1)^2 / ((1-b)*x+b)

/-- In this convention the affine and quadratic parts are unrestricted here.
    Operator convexity provides a nonnegative quadratic coefficient. -/
def represented (f : ℝ → ℝ) (μ : Measure I) (a c d : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    Integrable (fun b : I ↦ scalarTerm x b) μ ∧
    f x = a + c*x + d*(x-1)^2 + ∫ b : I, scalarTerm x b ∂μ

/-- A zero representing measure leaves a quadratic polynomial on the half line. -/
theorem polynomial_of_zero_measure {f : ℝ → ℝ} {μ : Measure I} {a c d : ℝ}
    (hf : represented f μ a c d) (h : μ = 0) :
    ∀ x : ℝ, 0 ≤ x → f x = a + c*x + d*(x-1)^2 := by
  intro x hx
  simpa only [h, integral_zero_measure, add_zero] using (hf x hx).2

/-- Apply the representation to a finite weighted list. The response function
    k can be written either as a sum or in matrix form. -/
theorem sum_represented {κ : Type*} [Fintype κ]
    {f : ℝ → ℝ} {μ : Measure I} {a c d : ℝ}
    (hf : represented f μ a c d) (w r : κ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (k : ℝ → ℝ)
    (key : ∀ b : ℝ, 0 < b → b ≤ 1 → k b = ∑ i, w i * scalarTerm (r i) b) :
    Integrable (fun b : I ↦ k b) μ ∧
    ∑ i, w i * f (r i) =
      a * (∑ i, w i) + c * (∑ i, w i * r i) + d * k 1 + ∫ b : I, k b ∂μ := by
  let g : κ → I → ℝ := fun i b ↦ w i * scalarTerm (r i) b
  have hi (i : κ) (_ : i ∈ Finset.univ) : Integrable (g i) μ :=
    ((hf (r i) (hr i)).1).const_mul (w i)
  have he : (fun b : I ↦ k b) = fun b : I ↦ ∑ i, g i b :=
    funext fun b ↦ key b b.2.1 b.2.2.le
  constructor
  · rw [he]
    exact integrable_finsetSum _ hi
  · have hInt : (∫ b : I, k b ∂μ) = ∑ i, ∫ b : I, g i b ∂μ := by
      exact (congrArg (fun z : I → ℝ ↦ ∫ b, z b ∂μ) he).trans (integral_finsetSum _ hi)
    rw [hInt, key 1 zero_lt_one le_rfl]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hf (r i) (hr i)).2]
    dsimp only [g]
    rw [integral_const_mul]
    have hi1 : scalarTerm (r i) 1 = (r i - 1)^2 := by simp [scalarTerm]
    rw [hi1]
    ring

end HMResidual

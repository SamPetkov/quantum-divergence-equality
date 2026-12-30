import HMStrict
import Mathlib.Topology.Instances.Matrix

/-!
Regularization on the joint support. The maximal kernel uses the inverse of
the weighted sum. Neither input need be invertible on its own.
-/
open Matrix Filter Topology
namespace HMResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A common scalar shift does not affect commutation. -/
theorem regularized_commute_iff (ρ σ : Matrix ι ι ℂ) (t : ℝ) :
    (ρ + t • (1 : Matrix ι ι ℂ)) * (σ + t • (1 : Matrix ι ι ℂ)) =
    (σ + t • (1 : Matrix ι ι ℂ)) * (ρ + t • (1 : Matrix ι ι ℂ)) ↔ ρ * σ = σ * ρ := by
  have expand (A B : Matrix ι ι ℂ) :
      (A + t • (1 : Matrix ι ι ℂ)) * (B + t • (1 : Matrix ι ι ℂ)) =
        A * B + (t • (A + B) + t • t • (1 : Matrix ι ι ℂ)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_add]
    abel
  rw [expand ρ σ, expand σ ρ, add_comm σ ρ, add_left_inj]

/-- The maximal kernel is continuous under arbitrary common real shifts
tending to zero, provided the limiting weighted sum is invertible. -/
theorem maximal_tendsto {ρ σ : Matrix ι ι ℂ} {b : ℝ} (h : IsUnit ((1-b) • ρ + b • σ))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n ↦ maximal (ρ + e n • (1 : Matrix ι ι ℂ))
      (σ + e n • (1 : Matrix ι ι ℂ)) b) atTop (𝓝 (maximal ρ σ b)) := by
  have shift (A : Matrix ι ι ℂ) :
      Tendsto (fun n ↦ A + e n • (1 : Matrix ι ι ℂ)) atTop (𝓝 A) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := A)).add (he.smul_const (1 : Matrix ι ι ℂ))
  have hi := continuousAt_matrix_inv ((1-b) • ρ + b • σ) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero)
  have hm := ((shift ρ).const_smul (1-b)).add ((shift σ).const_smul b)
  have hd := (shift ρ).sub (shift σ)
  have ht : Continuous (fun A : Matrix ι ι ℂ ↦ A.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (ht.tendsto _).comp ((hd.mul (hi.tendsto.comp hm)).mul hd)

end HMResidual

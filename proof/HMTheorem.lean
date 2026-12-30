import HMRestriction
import HMConnect

/-! Standard and maximal divergences on the support of the reference state. -/
open Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace HMResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
  {f : ℝ → ℝ} {μ : Measure (Set.Ioo (0 : ℝ) 1)} {a c d : ℝ}

/-- The classical scalar representation is the only assumption on f.
The two inputs can both be singular and need not be normalized. -/
theorem standard_maximal (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : ∀ x : ι → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0)
    (hf : represented f μ a c d) :
    let U := supportFrame hσ
    let S := standardValue (compress_psd U hρ).isHermitian
      (supportFrame_posDef hσ).isHermitian f
    let M := traceValue (compress_psd U hρ) (supportFrame_posDef hσ) f
    S ≤ M ∧ (S = M ↔ ρ * σ = σ * ρ ∨ quadraticOnHalfLine f) := by
  dsimp only
  rw [← canonical_eq_trace]
  exact comparison_on_support hρ hσ hs hf

end HMResidual

import HMRegular
import HMHalfLine

/-! Feed the positive-argument version of Hiai and Mosonyi (2.2)
directly into both comparison theorems. -/

noncomputable section
namespace HMResidual
open Matrix Filter MeasureTheory Topology
open scoped ComplexOrder

local notation "T" => Set.Ici (0 : ℝ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
  {f : ℝ → ℝ} {η : Measure T} {b d s m : ℝ} {e : ℕ → ℝ}

/-- The comparison when the support of ρ is contained in the support of σ.
The measure in the hypothesis lives on the closed half-line. -/
theorem standard_maximal_of_hm22 (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : ∀ x : ι → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0)
    (hcont : ContinuousWithinAt f T 0)
    (hint : Integrable (fun t : T ↦ (1 + (t : ℝ))⁻¹) η)
    (hrep : ∀ x : ℝ, 0 < x →
      f x = f 1 + b * (x - 1) + d * (x - 1)^2 +
        ∫ t : T, (x - 1)^2 / (x + (t : ℝ)) ∂η) :
    let U := supportFrame hσ
    let S := standardValue (compress_psd U hρ).isHermitian
      (supportFrame_posDef hσ).isHermitian f
    let M := traceValue (compress_psd U hρ) (supportFrame_posDef hσ) f
    S ≤ M ∧ (S = M ↔ ρ * σ = σ * ρ ∨ quadraticOnHalfLine f) :=
  standard_maximal hρ hσ hs (represented_of_hm22 hcont hint hrep)

/-- Arbitrary supports, assuming the two finite regularized limits. -/
theorem arbitrary_finite_of_hm22 (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hcont : ContinuousWithinAt f T 0)
    (hint : Integrable (fun t : T ↦ (1 + (t : ℝ))⁻¹) η)
    (hrep : ∀ x : ℝ, 0 < x →
      f x = f 1 + b * (x - 1) + d * (x - 1)^2 +
        ∫ t : T, (x - 1)^2 / (x + (t : ℝ)) ∂η)
    (he : ∀ n : ℕ, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hlim : let U := supportFrame (hρ.add hσ)
            finiteLimits (compress_psd U hρ) (compress_psd U hσ) f he s m) :
    s ≤ m ∧ (s = m ↔ ρ * σ = σ * ρ ∨ quadraticOnHalfLine f) :=
  arbitrary_finite hρ hσ (represented_of_hm22 hcont hint hrep) he he0 hlim

end HMResidual

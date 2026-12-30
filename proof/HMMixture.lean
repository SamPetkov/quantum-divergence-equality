import HMJoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Comparison in the measure representation. The measure can have arbitrary
support in the open interval. The common addend covers the polynomial part.
Integrability is required because the real Bochner integral is otherwise
defined to be zero. No normalization of the two matrices is assumed.
-/

open Matrix MeasureTheory
open scoped ComplexOrder
namespace HMResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
local notation "I" => Set.Ioo (0 : ℝ) 1

/-- An arbitrary positive mixture with positive mass retains strict comparison. -/
theorem mixture_strict (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : (ρ + σ).PosDef) (hne : ρ * σ ≠ σ * ρ)
    (μ : Measure I) (hm : 0 < μ Set.univ)
    (hp : Integrable (fun b : I ↦ petz hρ.isHermitian hσ.isHermitian b) μ)
    (hq : Integrable (fun b : I ↦ maximal ρ σ b) μ) (c : ℝ) :
    c + (∫ b : I, petz hρ.isHermitian hσ.isHermitian b ∂μ) <
      c + (∫ b : I, maximal ρ σ b ∂μ) := by
  let g : I → ℝ := fun b ↦ maximal ρ σ b - petz hρ.isHermitian hσ.isHermitian b
  have pos (b : I) : 0 < g b :=
    sub_pos.mpr (strict_joint hρ hσ b.2.1 b.2.2
      (KernelEquality.joint_invertible hρ hσ hs b.2.1 b.2.2) hne)
  have suppt : Function.support g = Set.univ :=
    Set.eq_univ_of_forall (fun b ↦ (pos b).ne')
  apply add_lt_add_right
  rw [← sub_pos, ← integral_sub hq hp]
  exact (integral_pos_iff_support_of_nonneg (f := g) (fun b ↦ (pos b).le)
    (hq.sub hp)).mpr (by rw [suppt]; exact hm)

/-- In the common integral representation the only other equality case is
    the absence of all interior mass. -/
theorem mixture_eq_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : (ρ + σ).PosDef) (μ : Measure I)
    (hp : Integrable (fun b : I ↦ petz hρ.isHermitian hσ.isHermitian b) μ)
    (hq : Integrable (fun b : I ↦ maximal ρ σ b) μ) (c : ℝ) :
    c + (∫ b : I, petz hρ.isHermitian hσ.isHermitian b ∂μ) =
      c + (∫ b : I, maximal ρ σ b ∂μ) ↔ ρ * σ = σ * ρ ∨ μ = 0 := by
  constructor
  · intro eq
    by_cases hc : ρ * σ = σ * ρ
    · exact Or.inl hc
    right
    by_contra hm
    have hu : 0 < μ Set.univ := Measure.measure_univ_pos.mpr hm
    exact (mixture_strict hρ hσ hs hc μ hu hp hq c).ne eq
  · rintro (hc | rfl)
    · have h (b : I) : petz hρ.isHermitian hσ.isHermitian b = maximal ρ σ b :=
        ((joint_iff hρ hσ b.2.1 b.2.2
          ((KernelEquality.joint_sum_posdef_iff hρ hσ).mp hs)).mpr hc).symm
      exact congrArg (c + ·) (integral_congr_ae (Filter.Eventually.of_forall h))
    · simp

end HMResidual

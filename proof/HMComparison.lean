import HMMixture
import HMRepresented
import HMStandard
import HMMaximal
import HMQuadratic
import HMCongruence

/-!
Comparison of spectral definitions for a function given by the
positive integral representation on the half line.
-/
open MeasureTheory Matrix
open scoped ComplexOrder
noncomputable section
namespace HMResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
local notation "I" => Set.Ioo (0 : ℝ) 1

/-- Standard divergence from the two, generally distinct, spectral resolutions. -/
def standardValue (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  ∑ k, mass hρ hσ k * f (ratio hρ hσ k)

/-- Trace of the perspective in a common congruence, where σ = BBᴴ. -/
def perspectiveValue (B : Matrix ι ι ℂ) (r : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  (trace (B * diagonal (fun i ↦ (f (r i) : ℂ)) * Bᴴ)).re

variable {f : ℝ → ℝ} {μ : Measure I} {a c d : ℝ}

/-- The two spectral evaluations have the same polynomial part and their
    remaining terms are integrals of the two resolvents. -/
theorem spectral_reduction (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hf : represented f μ a c d)
    {B : Matrix ι ι ℂ} {r : ι → ℝ}
    (hB : IsUnit B) (hr : ∀ i, 0 ≤ r i)
    (hs : σ = B * Bᴴ) (hp : ρ = B * diagonal (fun i ↦ (r i : ℂ)) * Bᴴ) :
    let common := a * σ.trace.re + c * ρ.trace.re + d * maximal ρ σ 1
    Integrable (fun b : I ↦ petz hρ.isHermitian hσ.isHermitian b) μ ∧
    Integrable (fun b : I ↦ maximal ρ σ b) μ ∧
    standardValue hρ.isHermitian hσ.isHermitian f =
      common + (∫ b : I, petz hρ.isHermitian hσ.isHermitian b ∂μ) ∧
    perspectiveValue B r f = common + (∫ b : I, maximal ρ σ b ∂μ) := by
  have ps := sum_represented hf (mass hρ.isHermitian hσ.isHermitian)
    (ratio hρ.isHermitian hσ.isHermitian) (ratio_nonneg hρ hσ)
    (petz hρ.isHermitian hσ.isHermitian) (fun _ h k ↦ petz_eq_sum hρ hσ h k)
  have pm := sum_represented hf (fun i ↦ ((Bᴴ * B) i i).re) r hr
    (maximal ρ σ) (fun _ h k ↦ maximal_eq_sum hB hr hs hp h k)
  rw [sum_mass hρ hσ, sum_mass_ratio hρ hσ, quadratic_endpoint hρ hσ] at ps
  rw [maximal_mass hs, maximal_mean hp] at pm
  exact ⟨ps.1, pm.1, ps.2, (maximal_trace B (fun i ↦ f (r i))).trans pm.2⟩

/-- Equality holds precisely for commuting pairs or vanishing interior mass. -/
theorem spectral_equality_iff (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hf : represented f μ a c d)
    {B : Matrix ι ι ℂ} {r : ι → ℝ}
    (hB : IsUnit B) (hr : ∀ i, 0 ≤ r i)
    (hs : σ = B * Bᴴ) (hp : ρ = B * diagonal (fun i ↦ (r i : ℂ)) * Bᴴ) :
    standardValue hρ.isHermitian hσ.isHermitian f = perspectiveValue B r f ↔
      ρ * σ = σ * ρ ∨ μ = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := spectral_reduction hρ hσ hf hB hr hs hp
  rw [h₃, h₄]
  exact mixture_eq_iff hρ hσ.posSemidef (PosDef.posSemidef_add hρ hσ) μ h₁ h₂ _

/-- All choices of the common congruence give the same answer. -/
theorem perspective_independent (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hf : represented f μ a c d)
    {B C : Matrix ι ι ℂ} {r s : ι → ℝ}
    (hB : IsUnit B) (hr : ∀ i, 0 ≤ r i)
    (hs : σ = B * Bᴴ) (hp : ρ = B * diagonal (fun i ↦ (r i : ℂ)) * Bᴴ)
    (hC : IsUnit C) (ht : ∀ i, 0 ≤ s i)
    (hs' : σ = C * Cᴴ) (hp' : ρ = C * diagonal (fun i ↦ (s i : ℂ)) * Cᴴ) :
    perspectiveValue B r f = perspectiveValue C s f := by
  exact (spectral_reduction hρ hσ hf hB hr hs hp).2.2.2.trans
    (spectral_reduction hρ hσ hf hC ht hs' hp').2.2.2.symm

/-- Use a common congruence supplied by positivity alone. -/
def canonicalValue (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (f : ℝ → ℝ) : ℝ :=
  perspectiveValue (simultaneous_congruence hρ hσ).choose
    (simultaneous_congruence hρ hσ).choose_spec.choose f

/-- "Quadratic" here includes affine functions and constants. -/
def quadraticOnHalfLine (f : ℝ → ℝ) : Prop :=
  ∃ a c d : ℝ, ∀ x : ℝ, 0 ≤ x → f x = a + c*x + d*(x-1)^2

/-- Strict comparison needs no lower bound on the number of atoms. -/
theorem strict_comparison (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hf : represented f μ a c d) (hn : ¬ quadraticOnHalfLine f)
    (hc : ρ * σ ≠ σ * ρ) :
    standardValue hρ.isHermitian hσ.isHermitian f < canonicalValue hρ hσ f := by
  obtain ⟨hB,hr,hs,hp⟩ := (simultaneous_congruence hρ hσ).choose_spec.choose_spec
  obtain ⟨h₁,h₂,h₃,h₄⟩ := spectral_reduction hρ hσ hf hB hr hs hp
  have hm : μ ≠ 0 := fun h ↦ hn ⟨a,c,d,polynomial_of_zero_measure hf h⟩
  unfold canonicalValue
  rw [h₃, h₄]
  exact mixture_strict hρ hσ.posSemidef (PosDef.posSemidef_add hρ hσ) hc μ
    (Measure.measure_univ_pos.mpr hm) h₁ h₂ _

/-- Classification of equality for every function with the indicated
    representation, including the zero measure and singular first state. -/
theorem comparison_iff (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hf : represented f μ a c d) :
    standardValue hρ.isHermitian hσ.isHermitian f = canonicalValue hρ hσ f ↔
      ρ * σ = σ * ρ ∨ quadraticOnHalfLine f := by
  obtain ⟨hB,hr,hs,hp⟩ := (simultaneous_congruence hρ hσ).choose_spec.choose_spec
  have he := spectral_equality_iff hρ hσ hf hB hr hs hp
  constructor
  · intro h
    rcases he.mp h with hc|hz
    · exact Or.inl hc
    · exact Or.inr ⟨a,c,d,polynomial_of_zero_measure hf hz⟩
  · rintro (hc | ⟨p,q,z,h⟩)
    · exact he.mpr (Or.inl hc)
    · have hzero : represented f 0 p q z := by
        intro x hx
        refine ⟨integrable_zero_measure, ?_⟩
        simp only [integral_zero_measure, add_zero, h x hx]
      exact (spectral_equality_iff hρ hσ hzero hB hr hs hp).mpr (Or.inr rfl)

theorem comparison (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hf : represented f μ a c d) :
    standardValue hρ.isHermitian hσ.isHermitian f ≤ canonicalValue hρ hσ f := by
  by_cases h : ρ * σ = σ * ρ ∨ quadraticOnHalfLine f
  · exact ((comparison_iff hρ hσ hf).mpr h).le
  · exact (strict_comparison hρ hσ hf (fun hn ↦ h (.inr hn)) (fun hc ↦ h (.inl hc))).le

end HMResidual

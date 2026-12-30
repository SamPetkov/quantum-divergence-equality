import HMFrom22
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A direct comparison for x log x, with no classical integral representation
or operator-convexity theorem as an input. -/

noncomputable section
namespace HMResidual
open Matrix Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal

local notation "I" => Set.Ioo (0 : ℝ) 1

attribute [local instance] Measure.Subtype.measureSpace

/-- The measure with density b on the open unit interval. -/
def entropyMeasure : Measure I :=
  (volume : Measure I).withDensity (fun b ↦ ENNReal.ofReal (b : ℝ))

private theorem weighted_entropy_integral {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun b : ℝ ↦ b * scalarTerm x b) volume 0 1 ∧
    (∫ b : ℝ in (0 : ℝ)..1, b * scalarTerm x b) = x * Real.log x - (x - 1) := by
  have hp (b : ℝ) (hb : b ∈ Set.uIcc (0 : ℝ) 1) : 0 < (1 - b) * x + b := by
    rw [Set.uIcc_of_le zero_le_one] at hb
    rcases hb.2.eq_or_lt with rfl | h
    · norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hx) hb.1
  have hi : IntervalIntegrable (fun b : ℝ ↦ b * scalarTerm x b) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold scalarTerm
    have hd : Continuous (fun b : ℝ ↦ (1-b) * x + b) := by fun_prop
    exact continuousOn_id.mul
      (continuousOn_const.div hd.continuousOn (fun b hb ↦ (hp b hb).ne'))
  let F (b : ℝ) := -(x - 1) * b - x * Real.log ((1 - b) * x + b)
  have hD (b : ℝ) (hb : b ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt F (b * scalarTerm x b) b := by
    have h := ((((hasDerivAt_id' b).const_sub 1).mul_const x).add
      (hasDerivAt_id' b)).log (hp b hb).ne'
    have h' := ((hasDerivAt_id' b).const_mul (-(x - 1))).sub (h.const_mul x)
    convert h' using 1
    simp only [scalarTerm, Pi.add_apply]
    have hpos := hp b hb
    simp only [div_eq_mul_inv]
    linear_combination (1 - x) * mul_inv_cancel₀ hpos.ne'
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi]
  simp [F]
  ring

/-- An elementary integral with density b represents x log x.
At zero, b times the kernel is identically one on the open interval. -/
theorem represented_entropy : represented (fun x ↦ x * Real.log x) entropyMeasure (-1) 1 0 := by
  intro x hx
  have hm : Measurable (fun b : I ↦ ENNReal.ofReal (b : ℝ)) := by fun_prop
  have hfin : ∀ᵐ b : I ∂volume, ENNReal.ofReal (b : ℝ) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  unfold entropyMeasure
  rw [integrable_withDensity_iff_integrable_smul' hm hfin,
    integral_withDensity_eq_integral_toReal_smul hm hfin]
  have ht (b : I) : (ENNReal.ofReal (b : ℝ)).toReal = (b : ℝ) :=
    ENNReal.toReal_ofReal b.2.1.le
  simp only [ht,
    smul_eq_mul]
  rcases hx.eq_or_lt with rfl | hx
  · have hid (b : I) : (b : ℝ) * scalarTerm 0 b = 1 := by
      have hb : (0 : ℝ) < b := b.2.1
      simp [scalarTerm, hb.ne']
    simp only [hid]
    have hi : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) I volume :=
      integrableOn_const (by simp)
    constructor
    · exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hi
    · rw [integral_subtype measurableSet_Ioo (fun _ : ℝ ↦ (1 : ℝ))]
      simp
  · obtain ⟨hi, hv⟩ := weighted_entropy_integral hx
    constructor
    · exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi)
    · rw [integral_subtype measurableSet_Ioo (fun b : ℝ ↦ b * scalarTerm x b),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hv]
      ring

theorem entropy_not_quadratic : ¬quadraticOnHalfLine (fun x ↦ x * Real.log x) := by
  rintro ⟨a, c, d, h⟩
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h4 := h (2^2) (by norm_num)
  dsimp only at h0 h1 h2 h4
  rw [Real.log_pow] at h4
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  norm_num at h0 h1 h2 h4
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

/-- For x log x, equality characterizes commutation. -/
theorem entropy_comparison (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : ∀ x : ι → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0) :
    let U := supportFrame hσ
    let f := fun x : ℝ ↦ x * Real.log x
    let S := standardValue (compress_psd U hρ).isHermitian
      (supportFrame_posDef hσ).isHermitian f
    let M := traceValue (compress_psd U hρ) (supportFrame_posDef hσ) f
    S ≤ M ∧ (S = M ↔ ρ * σ = σ * ρ) := by
  simpa only [entropy_not_quadratic, or_false] using
    standard_maximal hρ hσ hs represented_entropy

end HMResidual
